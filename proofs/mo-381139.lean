import OMAStatements.S_mo_381139
import Mathlib.Topology.Homotopy.Lifting

open Set Topology Metric Filter

namespace OMA.Grid

abbrev S := ℝ × unitInterval

structure Tile where
  k : ℤ
  x : Bool
  y : Fin 3
  deriving DecidableEq

def dx (i : Tile) : ℕ := i.x.toNat
def dy (i : Tile) : ℕ := if i.y = 2 then 1 else 0
def dim (i : Tile) := dx i + dy i
abbrev Cell (n : ℕ) := {i : Tile // dim i = n}

lemma hasX (i : Tile) (h : i.x = true) : 0 < dim i := by simp [dim, dx, h]
lemma hasY (i : Tile) (h : i.y = 2) : dx i < dim i := by simp [dim, dy, h]

noncomputable def clamp (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 t), le_max_left .., max_le zero_le_one (min_le_left ..)⟩

lemma clamp_val {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (clamp t : ℝ) = t := by
  dsimp [clamp]
  rw [min_eq_right h1, max_eq_right h0]

noncomputable def fx (i : Tile) (t : Fin (dim i) → ℝ) : ℝ :=
  if h : i.x = true then i.k + (t ⟨0, hasX i h⟩ + 1)/2 else i.k

noncomputable def fy (i : Tile) (t : Fin (dim i) → ℝ) : ℝ :=
  if h : i.y = 2 then (t ⟨dx i, hasY i h⟩ + 1)/2 else i.y.val

noncomputable def forward (i : Tile) (t : Fin (dim i) → ℝ) : S := (fx i t, clamp (fy i t))
noncomputable def backward (i : Tile) (z : S) (j : Fin (dim i)) : ℝ :=
  if j.val < dx i then 2 * (z.1 - i.k) - 1 else 2 * (z.2 : ℝ) - 1

lemma forward_cont (i : Tile) : Continuous (forward i) := by
  apply Continuous.prodMk
  · unfold fx
    split <;> fun_prop
  · apply Continuous.subtype_mk
    unfold fy
    split <;> fun_prop

lemma backward_cont (i : Tile) : Continuous (backward i) := by
  apply continuous_pi
  intro j
  unfold backward
  split <;> fun_prop

def inside (s : Bool) (a z b : ℝ) : Prop := if s then a < z ∧ z < b else a ≤ z ∧ z ≤ b

def domain (s : Bool) (n : ℕ) : Set (Fin n → ℝ) := if s then ball 0 1 else closedBall 0 1

lemma dom {n : ℕ} (s : Bool) (t : Fin n → ℝ) : t ∈ domain s n ↔ ∀ j, inside s (-1) (t j) 1 := by
  cases s
  · simp only [domain, Bool.false_eq_true, ↓reduceIte, inside, Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    simp [Real.norm_eq_abs, abs_le]
  · simp only [domain, ↓reduceIte, inside, Metric.mem_ball, dist_zero_right]
    rw [pi_norm_lt_iff zero_lt_one]
    simp [Real.norm_eq_abs, abs_lt]

lemma fy_bounds (i : Tile) {t : Fin (dim i) → ℝ} (ht : t ∈ closedBall 0 1) :
    0 ≤ fy i t ∧ fy i t ≤ 1 := by
  unfold fy
  split
  · rename_i h
    have hh := (dom false _).mp ht ⟨dx i, hasY i h⟩
    change -1 ≤ _ ∧ _ ≤ 1 at hh
    constructor <;> linarith [hh.1, hh.2]
  · rename_i h
    have hy : i.y.val ≤ 1 := by
      have := i.y.isLt
      have : i.y.val ≠ 2 := by intro hn; exact h (Fin.ext hn)
      omega
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast hy⟩

lemma forward_y (i : Tile) {t : Fin (dim i) → ℝ} (ht : t ∈ closedBall 0 1) :
    ((forward i t).2 : ℝ) = fy i t := clamp_val (fy_bounds i ht).1 (fy_bounds i ht).2

lemma jx (i : Tile) {j : Fin (dim i)} (h : j.val < dx i) : ∃ hx : i.x = true, (⟨0, hasX i hx⟩ : Fin (dim i)) = j := by
  have hx : i.x = true := by cases hh : i.x <;> simp_all [dx]
  refine ⟨hx, Fin.ext ?_⟩
  change 0 = j.val
  simp [dx, hx] at h
  omega

lemma jy (i : Tile) {j : Fin (dim i)} (h : ¬ j.val < dx i) : ∃ hy : i.y = 2, (⟨dx i, hasY i hy⟩ : Fin (dim i)) = j := by
  have hy : i.y = 2 := by
    by_contra hn
    have := j.isLt
    simp [dim, dy, hn] at this
    omega
  refine ⟨hy, Fin.ext ?_⟩
  change dx i = j.val
  have := j.isLt
  simp [dim, dy, hy] at this
  omega

lemma backward_forward (i : Tile) {t : Fin (dim i) → ℝ} (ht : t ∈ closedBall 0 1) :
    backward i (forward i t) = t := by
  funext j
  unfold backward
  split
  · rename_i h
    obtain ⟨hx, hj⟩ := jx i h
    change 2 * (fx i t - i.k) - 1 = t j
    rw [fx, dif_pos hx, hj]
    ring
  · rename_i h
    obtain ⟨hy, hj⟩ := jy i h
    rw [forward_y i ht, fy, dif_pos hy, hj]
    ring

def xb (s : Bool) (i : Tile) (r : ℝ) : Prop :=
  if i.x then inside s i.k r (i.k+1) else r = i.k

def yb (s : Bool) (i : Tile) (r : ℝ) : Prop :=
  if i.y = 2 then inside s 0 r 1 else r = i.y.val

def rect (s : Bool) (i : Tile) : Set S := {z | xb s i z.1 ∧ yb s i z.2}

lemma fx_iff (s : Bool) (i : Tile) (t : Fin (dim i) → ℝ) (h : t ∈ domain s (dim i)) : xb s i (fx i t) := by
  unfold xb fx
  split
  · rename_i hx
    have hj := (dom s t).mp h ⟨0, hasX i hx⟩
    cases s <;> simp only [inside, Bool.false_eq_true, ↓reduceIte] at hj ⊢ <;>
      constructor <;> linarith [hj.1, hj.2]
  · rfl

lemma fy_iff (s : Bool) (i : Tile) (t : Fin (dim i) → ℝ) (h : t ∈ domain s (dim i)) : yb s i (fy i t) := by
  unfold yb fy
  split
  · rename_i hy
    have hj := (dom s t).mp h ⟨dx i, hasY i hy⟩
    cases s <;> simp only [inside, Bool.false_eq_true, ↓reduceIte] at hj ⊢ <;>
      constructor <;> linarith [hj.1, hj.2]
  · rfl

lemma rep (s : Bool) (i : Tile) (z : S) (hx : xb s i z.1) (hy : yb s i z.2) :
    ∃ t ∈ domain s (dim i), forward i t = z := by
  refine ⟨backward i z, ?_, ?_⟩
  · apply (dom _ _).mpr
    intro j
    unfold backward
    split
    · rename_i hj
      obtain ⟨h, _⟩ := jx i hj
      unfold xb at hx
      rw [if_pos h] at hx
      cases s <;> simp only [inside, Bool.false_eq_true, ↓reduceIte] at hx ⊢ <;>
        constructor <;> linarith [hx.1, hx.2]
    · rename_i hj
      obtain ⟨h, _⟩ := jy i hj
      unfold yb at hy
      rw [if_pos h] at hy
      cases s <;> simp only [inside, Bool.false_eq_true, ↓reduceIte] at hy ⊢ <;>
        constructor <;> linarith [hy.1, hy.2]
  · apply Prod.ext
    · change fx i (backward i z) = z.1
      unfold fx
      split
      · rename_i h
        have ht : 0 < dx i := by simp [dx, h]
        simp only [backward]
        rw [if_pos ht]
        ring
      · rename_i h
        have hh : z.1 = (i.k : ℝ) := by simpa [xb, h] using hx
        exact hh.symm
    · apply Subtype.ext
      change (clamp (fy i (backward i z)) : ℝ) = z.2.val
      suffices hh : fy i (backward i z) = z.2.val by
        rw [hh, clamp_val z.2.prop.1 z.2.prop.2]
      unfold fy
      split
      · simp only [backward, lt_irrefl, ↓reduceIte]
        ring
      · rename_i h
        have hh : z.2.val = (i.y.val : ℝ) := by simpa [yb, h] using hy
        exact hh.symm

lemma rect_eq (s : Bool) (i : Tile) : forward i '' domain s (dim i) = rect s i := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hc : t ∈ closedBall 0 1 := by
      cases s
      · exact ht
      · exact ball_subset_closedBall ht
    exact ⟨fx_iff s i t ht, (forward_y i hc).symm ▸ fy_iff s i t ht⟩
  · intro h
    exact rep s i z h.1 h.2

noncomputable def tag (z : S) : Tile :=
  ⟨⌊z.1⌋, !(decide (z.1 = (⌊z.1⌋ : ℤ))), if z.2.val = 0 then 0 else if z.2.val = 1 then 1 else 2⟩

lemma tag_open (z : S) : z ∈ rect true (tag z) := by
  constructor
  · change xb true (tag z) z.1
    by_cases h : z.1 = (⌊z.1⌋ : ℤ)
    · have hd : (tag z).x = false := by
        change (!(decide (z.1 = (⌊z.1⌋ : ℤ)))) = false
        rw [decide_eq_true h]
        rfl
      simp only [xb, hd, Bool.false_eq_true, ↓reduceIte]
      exact h
    · have hx : (⌊z.1⌋ : ℝ) < z.1 := lt_of_le_of_ne (Int.floor_le z.1) (Ne.symm h)
      have hh : (⌊z.1⌋ : ℝ) < z.1 ∧ z.1 < (⌊z.1⌋ : ℝ) + 1 := ⟨hx, Int.lt_floor_add_one z.1⟩
      simpa [xb, tag, h, inside] using hh
  · change yb true (tag z) z.2.val
    have h : 0 ≤ z.2.val ∧ z.2.val ≤ 1 := z.2.prop
    by_cases h0 : z.2.val = 0
    · simp [yb, tag, h0]
    · by_cases h1 : z.2.val = 1
      · simp [yb, tag, h1]
      · have hh : 0 < z.2.val ∧ z.2.val < 1 := ⟨lt_of_le_of_ne h.1 (Ne.symm h0), lt_of_le_of_ne h.2 h1⟩
        simpa [yb, tag, h0, h1, inside] using hh

lemma xclose (i : Tile) (z : S) (h : z ∈ rect false i) : (i.k : ℝ) ≤ z.1 ∧ z.1 ≤ i.k + 1 := by
  have hx := h.1
  unfold xb at hx
  split at hx
  · exact hx
  · rw [hx]
    constructor <;> linarith

lemma xopen (i : Tile) (z : S) (h : z ∈ rect true i) : (tag z).k = i.k ∧ (tag z).x = i.x := by
  have hx := h.1
  unfold xb at hx
  split at hx
  · rename_i ht
    have hh : (i.k:ℝ) < z.1 ∧ z.1 < i.k+1 := hx
    have hk : ⌊z.1⌋ = i.k := Int.floor_eq_iff.mpr ⟨hh.1.le, hh.2⟩
    have hn : z.1 ≠ (i.k : ℝ) := ne_of_gt hh.1
    simp [tag, hk, hn, ht]
  · rename_i ht
    have hb : i.x = false := Bool.eq_false_of_not_eq_true ht
    simp [tag, hx, hb]

lemma yfixed (s : Bool) (i : Tile) (z : S) (h : yb s i z.2.val) (hy : i.y ≠ 2) : (tag z).y = i.y := by
  have hh : z.2.val = (i.y.val : ℝ) := by simpa [yb, hy] using h
  have H : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases H i.y with H | H | H
  · have h0 : z.2.val = 0 := by simpa [H] using hh
    simp [tag, h0, H]
  · have h1 : z.2.val = 1 := by simpa [H] using hh
    simp [tag, h1, H]
  · contradiction

lemma yopen (i : Tile) (z : S) (h : z ∈ rect true i) : (tag z).y = i.y := by
  by_cases hy : i.y = 2
  · have hh : 0 < z.2.val ∧ z.2.val < 1 := by simpa [yb, hy, inside] using h.2
    simp [tag, hy, hh.1.ne', hh.2.ne]
  · exact yfixed true i z h.2 hy

lemma tile_eq (i j : Tile) (hk : i.k = j.k) (hx : i.x = j.x) (hy : i.y = j.y) : i = j := by
  cases i
  cases j
  cases hk
  cases hx
  cases hy
  rfl

lemma tag_eq (i : Tile) (z : S) (h : z ∈ rect true i) : tag z = i :=
  tile_eq _ _ (xopen i z h).1 (xopen i z h).2 (yopen i z h)

lemma from_closed (i : Tile) (z : S) (h : z ∈ rect false i) :
    dx (tag z) ≤ dx i ∧ dy (tag z) ≤ dy i := by
  constructor
  · cases hx : i.x
    · have hh : z.1 = (i.k:ℝ) := by simpa [xb, hx] using h.1
      simp [dx, tag, hh, hx]
    · cases hz : (tag z).x <;> simp [dx, hx, hz]
  · by_cases hy : i.y = 2
    · by_cases hz : (tag z).y = 2 <;> simp [dy, hy, hz]
    · simp [dy, hy, yfixed false i z h.2 hy]

lemma open_of_eq_dim (i : Tile) (z : S) (h : z ∈ rect false i) (he : dim (tag z) = dim i) : z ∈ rect true i := by
  have hh := from_closed i z h
  have hx : dx (tag z) = dx i := by dsimp [dim] at he; omega
  have hy : dy (tag z) = dy i := by dsimp [dim] at he; omega
  constructor
  · cases hi : i.x
    · simpa [xb, hi] using h.1
    · have htag : (tag z).x = true := by cases hz : (tag z).x <;> simp_all [dx]
      have not_int (k : ℤ) : z.1 ≠ (k : ℝ) := by
        intro hz
        simp [tag, hz] at htag
      have hc := xclose i z h
      have hn : z.1 ≠ (i.k : ℝ) + 1 := by
        simpa using not_int (i.k + 1)
      simpa [xb, hi, inside] using And.intro (lt_of_le_of_ne hc.1 (Ne.symm (not_int i.k))) (lt_of_le_of_ne hc.2 hn)
  · by_cases hi : i.y = 2
    · have htag : (tag z).y = 2 := by by_contra ht; simp [dy, hi, ht] at hy
      have h0 : z.2.val ≠ 0 := by intro hz; simp [tag, hz] at htag
      have h1 : z.2.val ≠ 1 := by intro hz; simp [tag, hz] at htag
      have hc : 0 ≤ z.2.val ∧ z.2.val ≤ 1 := z.2.prop
      simpa [yb, hi, inside] using And.intro (lt_of_le_of_ne hc.1 (Ne.symm h0)) (lt_of_le_of_ne hc.2 h1)
    · simpa [yb, hi] using h.2

lemma frontier_dim (i : Tile) {t : Fin (dim i) → ℝ} (ht : t ∈ sphere 0 1) :
    dim (tag (forward i t)) < dim i := by
  have htc := sphere_subset_closedBall ht
  have hz : forward i t ∈ rect false i := by
    rw [← rect_eq]
    exact mem_image_of_mem _ htc
  have hh := from_closed i _ hz
  by_contra! hn
  have he : dim (tag (forward i t)) = dim i := by dsimp [dim] at hn ⊢; omega
  have hp := open_of_eq_dim i _ hz he
  rw [← rect_eq] at hp
  obtain ⟨u, hu, heq⟩ := hp
  have hub : u ∈ ball (0 : Fin (dim i) → ℝ) 1 := hu
  have he' := congrArg (backward i) heq
  rw [backward_forward i (ball_subset_closedBall hub), backward_forward i htc] at he'
  rw [he', Metric.mem_ball, Metric.mem_sphere.mp ht] at hub
  exact (lt_irrefl _) hub

noncomputable def piece (i : Tile) : PartialEquiv (Fin (dim i) → ℝ) S where
  toFun := forward i
  invFun := backward i
  source := ball 0 1
  target := forward i '' ball 0 1
  map_source' _ hx := mem_image_of_mem _ hx
  map_target' z := by
    rintro ⟨t, ht, rfl⟩
    simpa only [backward_forward i (ball_subset_closedBall ht)] using ht
  left_inv' _ ht := backward_forward i (ball_subset_closedBall ht)
  right_inv' z := by
    rintro ⟨t, ht, rfl⟩
    rw [backward_forward i (ball_subset_closedBall ht)]

noncomputable def param (n : ℕ) (i : Cell n) : PartialEquiv (Fin n → ℝ) S := by
  rcases i with ⟨i,rfl⟩
  exact piece i

lemma param_img (s : Bool) (n : ℕ) (i : Cell n) : param n i '' domain s n = rect s i.val := by
  rcases i with ⟨i,rfl⟩
  exact rect_eq s i

def topCell (k : ℤ) : Cell 2 := ⟨⟨k,true,2⟩, rfl⟩

lemma coverTop (z : S) : z ∈ rect false (topCell ⌊z.1⌋).val := by
  have h : z ∈ rect false ⟨⌊z.1⌋,true,2⟩ :=
    ⟨⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩, z.2.prop⟩
  exact h

lemma topLocal : LocallyFinite (fun k : ℤ => rect false (topCell k).val) := by
  intro z
  let U : Set S := Prod.fst ⁻¹' Ioo (z.1 - 1) (z.1 + 1)
  refine ⟨U, (isOpen_Ioo.preimage continuous_fst).mem_nhds ?_, ?_⟩
  · change z.1 - 1 < z.1 ∧ z.1 < z.1 + 1
    constructor <;> linarith
  · apply (Set.finite_Icc (a := ⌊z.1⌋-2) (b := ⌊z.1⌋+2)).subset
    rintro k ⟨w, hw, hu⟩
    have hh := xclose _ _ hw
    change (k:ℝ) ≤ w.1 ∧ w.1 ≤ (k:ℝ)+1 at hh
    change z.1-1 < w.1 ∧ w.1 < z.1+1 at hu
    have hL := Int.floor_le z.1
    have hR := Int.lt_floor_add_one z.1
    refine ⟨?_,?_⟩
    · exact_mod_cast (show (⌊z.1⌋:ℝ)-2 ≤ (k:ℝ) by linarith [hh.2,hu.1])
    · exact_mod_cast (show (k:ℝ) ≤ (⌊z.1⌋:ℝ)+2 by linarith [hh.1,hu.2])

noncomputable def candidates (k : ℤ) (m : ℕ) : Finset (Cell m) := by
  classical
  exact (((Finset.Icc k (k+1)).product ((Finset.univ : Finset Bool).product (Finset.univ : Finset (Fin 3)))).image
    (fun a => Tile.mk a.1 a.2.1 a.2.2)).subtype (fun i => dim i = m)

lemma cand_mem (k : ℤ) (m : ℕ) (i : Cell m) (h : k ≤ i.val.k ∧ i.val.k ≤ k+1) : i ∈ candidates k m := by
  unfold candidates
  rw [Finset.mem_subtype, Finset.mem_image]
  exact ⟨(i.val.k,i.val.x,i.val.y), by simp [h.1,h.2], by cases i.val; rfl⟩

noncomputable def cw : CWComplex (univ : Set S) where
  cell := Cell
  map := param
  source_eq n i := by rcases i with ⟨i,rfl⟩; rfl
  continuousOn n i := by rcases i with ⟨i,rfl⟩; exact (forward_cont i).continuousOn
  continuousOn_symm n i := by rcases i with ⟨i,rfl⟩; exact (backward_cont i).continuousOn
  pairwiseDisjoint' := by
    rintro ⟨n,i⟩ _ ⟨m,j⟩ _ hn
    change Disjoint (param n i '' domain true n) (param m j '' domain true m)
    rw [param_img, param_img, Set.disjoint_left]
    intro z hi hj
    have hi' := tag_eq i.val z hi
    have hj' := tag_eq j.val z hj
    apply hn
    rcases i with ⟨i,rfl⟩
    rcases j with ⟨j,rfl⟩
    have he : i = j := hi'.symm.trans hj'
    subst j
    rfl
  mapsTo' n i := by
    rcases i with ⟨i,rfl⟩
    use candidates i.k
    intro t ht
    let z := forward i t
    let j := tag z
    have hd : dim j < dim i := frontier_dim i ht
    have hz : z ∈ rect false i := by
      rw [← rect_eq]
      exact mem_image_of_mem _ (sphere_subset_closedBall ht)
    have hxx := xclose i z hz
    have hkk : i.k ≤ j.k ∧ j.k ≤ i.k+1 := by
      change i.k ≤ ⌊z.1⌋ ∧ ⌊z.1⌋ ≤ i.k+1
      constructor
      · exact Int.le_floor.mpr hxx.1
      · have hr : z.1 ≤ ((i.k+1 : ℤ) : ℝ) := by exact_mod_cast hxx.2
        simpa using Int.floor_mono hr
    let jj : Cell (dim j) := ⟨j,rfl⟩
    refine mem_iUnion.mpr ⟨dim j, mem_iUnion.mpr ⟨hd, mem_iUnion.mpr ⟨jj, mem_iUnion.mpr ⟨cand_mem _ _ _ hkk, ?_⟩⟩⟩⟩
    have hO : z ∈ param (dim j) jj '' domain true (dim j) := by
      rw [param_img]
      exact tag_open z
    exact image_mono ball_subset_closedBall hO
  closed' A _ hA := by
    have he : (⋃ k : ℤ, A ∩ rect false (topCell k).val) = A := by
      ext z
      simp only [mem_iUnion, mem_inter_iff]
      exact ⟨fun ⟨_,h,_⟩ => h, fun h => ⟨⌊z.1⌋,h,coverTop z⟩⟩
    rw [← he]
    refine (topLocal.subset fun _ => inter_subset_right).isClosed_iUnion fun k => ?_
    rw [← param_img false 2 (topCell k)]
    exact hA 2 (topCell k)
  union' := by
    apply eq_univ_of_forall
    intro z
    refine mem_iUnion.mpr ⟨2, mem_iUnion.mpr ⟨topCell ⌊z.1⌋, ?_⟩⟩
    exact param_img false 2 _ ▸ coverTop z

end OMA.Grid

namespace OMA.Reeb

abbrev E := {z : ℝ × ℝ // 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ 0 < z.1 + z.2}

noncomputable def pt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x + y) : E := ⟨(x,y),hx,hy,h⟩

noncomputable def act (n : ℤ) (z : E) : E :=
  pt (2 ^ n * z.val.1) (2 ^ (-n) * z.val.2)
    (mul_nonneg (zpow_pos (by norm_num : (0:ℝ) < 2) _).le z.prop.1)
    (mul_nonneg (zpow_pos (by norm_num : (0:ℝ) < 2) _).le z.prop.2.1) (by
    have hp (m : ℤ) : (0 : ℝ) < 2 ^ m := zpow_pos (by norm_num) m
    by_cases hh : 0 < z.val.1
    · exact add_pos_of_pos_of_nonneg (mul_pos (hp _) hh) (mul_nonneg (hp _).le z.prop.2.1)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (hp _).le z.prop.1)
        (mul_pos (hp _) (by linarith [z.prop.2.2])))

noncomputable instance : AddAction ℤ E where
  vadd := act
  zero_vadd z := by
    apply Subtype.ext
    change ((2:ℝ)^ (0:ℤ) * z.val.1, (2:ℝ)^ (-(0:ℤ)) * z.val.2) = z.val
    simp
  add_vadd n m z := by
    apply Subtype.ext
    change ((2:ℝ)^(n+m)*z.val.1, (2:ℝ)^(-(n+m))*z.val.2) =
      ((2:ℝ)^n*((2:ℝ)^m*z.val.1), (2:ℝ)^(-n)*((2:ℝ)^(-m)*z.val.2))
    simp [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), mul_assoc, mul_left_comm]

lemma act_cont (n : ℤ) : Continuous (act n) := by
  apply Continuous.subtype_mk
  exact (continuous_const.mul (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_const.mul (continuous_snd.comp continuous_subtype_val))

abbrev B := Quotient (AddAction.orbitRel ℤ E)
noncomputable def p : E → B := Quotient.mk _

lemma peq {a b : E} : p a = p b ↔ ∃ n : ℤ, act n b = a := Quotient.eq

lemma small (a b : ℝ) (ha : 0 < a) (n : ℤ)
    (hb : 3*a/4 < b ∧ b < 5*a/4) (hc : 3*a/4 < 2^n*b ∧ 2^n*b < 5*a/4) : n = 0 := by
  have aux (k : ℤ) (hk : 1 ≤ k) : (2 : ℝ) ≤ 2 ^ k := by
    simpa using zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
  by_contra hn
  rcases lt_or_gt_of_ne hn with hh | hh
  · have he := aux (-n) (by omega)
    rw [zpow_neg] at he
    have hp : 0 < (2:ℝ)^n := zpow_pos (by norm_num) _
    have hh' : 2 * (2:ℝ)^n ≤ 1 := by
      simpa [div_eq_mul_inv, mul_comm] using (le_div_iff₀ hp).mp (show (2:ℝ) ≤ 1 / 2^n by simpa using he)
    have hm := mul_le_mul_of_nonneg_right hh' (by linarith [hb.1] : 0 ≤ b)
    nlinarith [hc.1, hb.2]
  · have hm := mul_le_mul_of_nonneg_right (aux n (by omega)) (by linarith [hb.1] : 0 ≤ b)
    linarith [hc.2, hb.1]

lemma cov : IsCoveringMap p := by
  have H : IsAddQuotientCoveringMap p ℤ := by
    apply (isAddQuotientCoveringMap_iff p ℤ).2
    refine ⟨isQuotientMap_quotient_mk', ⟨act_cont⟩, ?_, ?_⟩
    · intro a b
      exact Quotient.eq
    · intro a
      have prop := a.prop
      have h : 0 < a.val.1 ∨ 0 < a.val.2 := by
        by_contra! H
        linarith [H.1, H.2, prop.2.2]
      rcases h with h | h
      · let f : E → ℝ := fun x => x.val.1
        let U := f ⁻¹' Ioo (3 * f a / 4) (5 * f a / 4)
        refine ⟨U, IsOpen.mem_nhds (isOpen_Ioo.preimage (continuous_fst.comp continuous_subtype_val)) ?_, ?_⟩
        · change 3 * a.val.1 / 4 < a.val.1 ∧ a.val.1 < 5 * a.val.1 / 4
          constructor <;> linarith
        · intro n hn
          obtain ⟨_, ⟨b, hb, rfl⟩, hc⟩ := hn
          exact small _ _ h n hb hc
      · let f : E → ℝ := fun x => x.val.2
        let U := f ⁻¹' Ioo (3 * f a / 4) (5 * f a / 4)
        refine ⟨U, IsOpen.mem_nhds (isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val)) ?_, ?_⟩
        · change 3 * a.val.2 / 4 < a.val.2 ∧ a.val.2 < 5 * a.val.2 / 4
          constructor <;> linarith
        · intro n hn
          obtain ⟨_, ⟨b, hb, rfl⟩, hc⟩ := hn
          have := small _ _ h (-n) hb hc
          omega
  exact H.isCoveringMap

noncomputable def ax (a : ℝ) (ha : 0 < a) : E := pt a 0 ha.le le_rfl (by simpa)
noncomputable def ay : E := pt 0 1 le_rfl zero_le_one (by norm_num)

lemma axes {Z : Type*} [TopologicalSpace Z] [T2Space Z] (f : B → Z) (hf : Continuous f)
    (a : ℝ) (ha : 0 < a) : f (p (ax a ha)) = f (p ay) := by
  let q (n : ℕ) : ℝ := (1/2) ^ n
  have hq (n : ℕ) : 0 < q n := pow_pos (by norm_num : (0:ℝ) < 1/2) _
  let u (n : ℕ) : E := pt a (q n) ha.le (hq n).le (add_pos ha (hq n))
  let v (n : ℕ) : E := pt (q n * a) 1 (mul_nonneg (hq n).le ha.le) zero_le_one
    (add_pos (mul_pos (hq n) ha) zero_lt_one)
  have hq0 : Tendsto q atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hu : Tendsto u atTop (𝓝 (ax a ha)) := by
    apply tendsto_subtype_rng.mpr
    exact tendsto_const_nhds.prodMk_nhds hq0
  have hv : Tendsto v atTop (𝓝 ay) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n : ℕ => (q n * a, (1:ℝ))) atTop (𝓝 (0,1))
    simpa using (hq0.mul_const a).prodMk_nhds (tendsto_const_nhds (x := (1:ℝ)))
  have huv : ∀ n, p (u n) = p (v n) := by
    intro n
    apply peq.mpr
    refine ⟨n, ?_⟩
    apply Subtype.ext
    change ((2:ℝ)^(n:ℤ)*(q n*a), (2:ℝ)^(-(n:ℤ))*1) = (a, q n)
    have hpow : q n = ((2:ℝ)^n)⁻¹ := by simp [q, one_div, inv_pow]
    have hn : (2:ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
    simp [zpow_neg, hpow, hn]
  apply tendsto_nhds_unique ((hf.comp cov.continuous).continuousAt.tendsto.comp hu)
  have hv' := ((hf.comp cov.continuous).continuousAt.tendsto.comp hv)
  exact hv'.congr (fun n => (congrArg f (huv n)).symm)

noncomputable def path : C(unitInterval, E) where
  toFun t := ax (1 + (t:ℝ)) (by linarith [t.prop.1])
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.add continuous_subtype_val).prodMk continuous_const

lemma path_eq : p (path 0) = p (path 1) := by
  symm
  apply peq.mpr
  refine ⟨1, ?_⟩
  apply Subtype.ext
  change ((2:ℝ)^(1:ℤ)*(1+0), (2:ℝ)^(-(1:ℤ))*0) = (1+1,0)
  norm_num

lemma path_ne : path 0 ≠ path 1 := by
  intro h
  have hh := congrArg (fun e : E => e.val.1) h
  change (1:ℝ)+0 = 1+1 at hh
  norm_num at hh

lemma notT2 : ¬ T2Space B := by
  intro h
  letI := h
  have he : p (ax 1 zero_lt_one) = p ay := axes id continuous_id _ _
  obtain ⟨n, hn⟩ := peq.mp he
  have hz := congrArg (fun e : E => e.val.1) hn
  change (2:ℝ)^n * 0 = 1 at hz
  norm_num at hz

lemma notHE {Z : Type*} [TopologicalSpace Z] [T2Space Z] :
    ¬ Nonempty (ContinuousMap.HomotopyEquiv B Z) := by
  rintro ⟨e⟩
  let K := e.left_inv.some.symm
  let H : C(unitInterval × unitInterval, B) :=
    ⟨fun ta => K (ta.1, p (path ta.2)),
      K.toContinuousMap.continuous.comp (continuous_fst.prodMk
        (cov.continuous.comp (path.continuous.comp continuous_snd)))⟩
  have h0 (a : unitInterval) : H (0,a) = p (path a) := K.apply_zero _
  have h1 (a : unitInterval) : H (1,a) = e.invFun (e.toFun (p (path a))) := K.apply_one _
  let F := cov.liftHomotopy H path h0
  have lifts (t a : unitInterval) : p (F (t,a)) = H (t,a) := congr_fun (cov.liftHomotopy_lifts H path h0) _
  have e1 (a b : unitInterval) : F (1,a) = F (1,b) := by
    apply cov.const_of_comp (g := fun s : unitInterval => F (1,s))
      (F.continuous.comp (continuous_const.prodMk continuous_id)) _ a b
    intro s t
    rw [lifts, lifts, h1, h1]
    have he (v : unitInterval) : e.toFun (p (path v)) = e.toFun (p ay) :=
      axes e.toFun e.toFun.continuous (1 + (v:ℝ)) (by linarith [v.prop.1])
    rw [he s, he t]
  have e2 : (fun s : unitInterval => F (s,0)) = (fun s : unitInterval => F (s,1)) := by
    apply cov.eq_of_comp_eq
      (F.continuous.comp (continuous_id.prodMk continuous_const))
      (F.continuous.comp (continuous_id.prodMk continuous_const)) _ 1 (e1 0 1)
    ext s
    change p (F (s,0)) = p (F (s,1))
    rw [lifts, lifts]
    change K (s, p (path 0)) = K (s, p (path 1))
    rw [path_eq]
  apply path_ne
  simpa only [F, IsCoveringMap.liftHomotopy_zero] using congr_fun e2 0

noncomputable def chart : (ℝ × unitInterval) ≃ₜ E where
  toFun z := pt (Real.exp z.1 * (1 - z.2.val)) (Real.exp z.1 * z.2.val)
    (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr z.2.prop.2))
    (mul_nonneg (Real.exp_pos _).le z.2.prop.1) (by nlinarith [Real.exp_pos z.1])
  invFun e := (Real.log (e.val.1 + e.val.2),
    ⟨e.val.2 / (e.val.1 + e.val.2), div_nonneg e.prop.2.1 e.prop.2.2.le,
      (div_le_one e.prop.2.2).2 (by linarith [e.prop.1])⟩)
  left_inv z := by
    have he : Real.exp z.1 * (1 - z.2.val) + Real.exp z.1 * z.2.val = Real.exp z.1 := by ring
    apply Prod.ext
    · change Real.log (Real.exp z.1 * (1 - z.2.val) + Real.exp z.1 * z.2.val) = z.1
      rw [he, Real.log_exp]
    · apply Subtype.ext
      change Real.exp z.1 * z.2.val / (Real.exp z.1 * (1-z.2.val) + Real.exp z.1 * z.2.val) = z.2.val
      rw [he]
      field_simp [Real.exp_ne_zero]
  right_inv e := by
    apply Subtype.ext
    apply Prod.ext
    · change Real.exp (Real.log (e.val.1 + e.val.2)) * (1 - e.val.2 / (e.val.1 + e.val.2)) = e.val.1
      rw [Real.exp_log e.prop.2.2]
      field_simp [ne_of_gt e.prop.2.2]
      ring
    · change Real.exp (Real.log (e.val.1 + e.val.2)) * (e.val.2 / (e.val.1 + e.val.2)) = e.val.2
      rw [Real.exp_log e.prop.2.2]
      field_simp [ne_of_gt e.prop.2.2]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((Real.continuous_exp.comp continuous_fst).mul (continuous_const.sub (continuous_subtype_val.comp continuous_snd))).prodMk
      ((Real.continuous_exp.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := by
    have hx : Continuous (fun e : E => e.val.1) := continuous_fst.comp continuous_subtype_val
    have hy : Continuous (fun e : E => e.val.2) := continuous_snd.comp continuous_subtype_val
    refine ((hx.add hy).log fun e => ne_of_gt e.prop.2.2).prodMk ?_
    apply Continuous.subtype_mk
    exact hy.div (hx.add hy) fun e => ne_of_gt e.prop.2.2

lemma surj : Function.Surjective (p ∘ chart) :=
  (isQuotientMap_quotient_mk' (s := AddAction.orbitRel ℤ E)).surjective.comp chart.surjective

lemma cov' : IsCoveringMap (p ∘ chart) := (IsCoveringMap.comp_homeomorph_iff chart).2 cov

end OMA.Reeb

universe u v w
namespace OMA

noncomputable def liftParam {X : Type} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWComplex (univ : Set X)] (e : X ≃ₜ Y) (n : ℕ)
    (i : ULift.{u} (RelCWComplex.cell (univ : Set X) n)) : PartialEquiv (Fin n → ℝ) Y :=
  (RelCWComplex.map (C := (univ : Set X)) n i.down).transEquiv e.toEquiv

lemma liftImg {X : Type} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWComplex (univ : Set X)] (e : X ≃ₜ Y) (n : ℕ)
    (i : ULift.{u} (RelCWComplex.cell (univ : Set X) n)) (s : Set (Fin n → ℝ)) :
    liftParam e n i '' s = e '' (RelCWComplex.map (C := (univ : Set X)) n i.down '' s) := by
  rw [liftParam, PartialEquiv.coe_transEquiv, image_image]
  rfl

noncomputable def liftCW {X : Type} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWComplex (univ : Set X)] (e : X ≃ₜ Y) : CWComplex (univ : Set Y) where
  cell n := ULift.{u} (RelCWComplex.cell (univ : Set X) n)
  map := liftParam e
  source_eq n i := by
    rw [liftParam, PartialEquiv.transEquiv_source, RelCWComplex.source_eq]
  continuousOn n i := by
    rw [liftParam, PartialEquiv.coe_transEquiv]
    exact e.continuous.comp_continuousOn (RelCWComplex.continuousOn n i.down)
  continuousOn_symm n i := by
    simp only [liftParam, PartialEquiv.transEquiv_target, PartialEquiv.coe_transEquiv_symm]
    exact (RelCWComplex.continuousOn_symm n i.down).comp e.symm.continuous.continuousOn (fun _ h => h)
  pairwiseDisjoint' := by
    rintro ⟨n,i⟩ _ ⟨m,j⟩ _ hne
    change Disjoint (liftParam e n i '' ball 0 1) (liftParam e m j '' ball 0 1)
    rw [liftImg, liftImg, disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain rfl : y = x := e.injective hxy
    have hne' : (⟨n,i.down⟩ : Σ n, RelCWComplex.cell (univ : Set X) n) ≠ ⟨m,j.down⟩ := by
      intro h
      let f (a : Σ n, RelCWComplex.cell (univ : Set X) n) : Σ n, ULift.{u} (RelCWComplex.cell (univ : Set X) n) :=
        ⟨a.1, ULift.up a.2⟩
      exact hne (congrArg f h)
    exact disjoint_left.mp (CWComplex.pairwiseDisjoint (C := (univ : Set X)) (mem_univ _) (mem_univ _) hne') hx hy
  mapsTo' n i := by
    obtain ⟨I,hI⟩ := CWComplex.mapsTo n i.down
    let up (m : ℕ) : RelCWComplex.cell (univ : Set X) m ↪ ULift.{u} (RelCWComplex.cell (univ : Set X) m) :=
      ⟨ULift.up, fun _ _ h => congrArg ULift.down h⟩
    refine ⟨fun m => (I m).map (up m), ?_⟩
    intro t ht
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hI ht)
    obtain ⟨hmn, hm⟩ := mem_iUnion.mp hm
    obtain ⟨j,hj⟩ := mem_iUnion.mp hm
    obtain ⟨hjI, hj⟩ := mem_iUnion.mp hj
    refine mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨hmn,mem_iUnion.mpr ⟨up m j,mem_iUnion.mpr ⟨Finset.mem_map.mpr ⟨j,hjI,rfl⟩,?_⟩⟩⟩⟩
    rw [liftImg]
    exact mem_image_of_mem e hj
  closed' A _ hA := by
    have hh : IsClosed (e ⁻¹' A) := by
      apply CWComplex.closed' (e ⁻¹' A) (subset_univ _)
      intro n i
      have hc := (hA n (ULift.up i)).preimage e.continuous
      rwa [liftImg, preimage_inter, preimage_image_eq _ e.injective] at hc
    have hs := e.isClosedMap _ hh
    rwa [image_preimage_eq _ e.surjective] at hs
  union' := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    have hx : x ∈ ⋃ n, ⋃ i : RelCWComplex.cell (univ : Set X) n, RelCWComplex.closedCell n i := by
      rw [CWComplex.union (C := (univ : Set X))]
      exact mem_univ _
    obtain ⟨n,hx⟩ := mem_iUnion.mp hx
    obtain ⟨i,hx⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨ULift.up i,?_⟩⟩
    rw [liftImg]
    exact mem_image_of_mem e hx

lemma build {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [ConnectedSpace X]
    [T2Space X] [CWComplex (univ : Set X)] (p : X → Y) (surj : Function.Surjective p) (cov : IsCoveringMap p)
    (nt : ¬ T2Space Y)
    (nh : ∀ (Z : Type w) [TopologicalSpace Z] [T2Space Z], ¬ Nonempty (ContinuousMap.HomotopyEquiv Y Z)) :
    ∃ (X' : Type u) (Y' : Type v) (tX : TopologicalSpace X') (tY : TopologicalSpace Y') (q : X' → Y'),
      letI : TopologicalSpace X' := tX
      letI : TopologicalSpace Y' := tY
      ConnectedSpace X' ∧ S_mo_381139.HasCWStructure X' ∧ ConnectedSpace Y' ∧ Function.Surjective q ∧ IsCoveringMap q ∧
      ¬ S_mo_381139.HasCWStructure Y' ∧
      ¬ (∃ (Z : Type w) (tZ : TopologicalSpace Z),
        letI : TopologicalSpace Z := tZ
        S_mo_381139.HasCWStructure Z ∧ Nonempty (ContinuousMap.HomotopyEquiv Y' Z)) := by
  let ex : X ≃ₜ ULift.{u} X := Homeomorph.ulift.symm
  let ey : Y ≃ₜ ULift.{v} Y := Homeomorph.ulift.symm
  let q : ULift.{u} X → ULift.{v} Y := ey ∘ (p ∘ ex.symm)
  have cq : IsCoveringMap q := (cov.comp_homeomorph ex.symm).homeomorph_comp ey
  have sq : Function.Surjective q := ey.surjective.comp (surj.comp ex.symm.surjective)
  haveI : ConnectedSpace (ULift.{u} X) := ex.surjective.connectedSpace ex.continuous
  refine ⟨ULift.{u} X,ULift.{v} Y,inferInstance,inferInstance,q,inferInstance,
    ⟨inferInstance,⟨liftCW ex⟩⟩, sq.connectedSpace cq.continuous,sq,cq,?_,?_⟩
  · intro hn
    letI := hn.1
    exact nt ey.isEmbedding.t2Space
  · rintro ⟨Z,tZ,hZ,⟨he⟩⟩
    letI : TopologicalSpace Z := tZ
    letI : T2Space Z := hZ.1
    exact nh Z ⟨ey.toHomotopyEquiv.trans he⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_381139.main := by
  letI : CWComplex (univ : Set OMA.Grid.S) := OMA.Grid.cw
  exact OMA.build (OMA.Reeb.p ∘ OMA.Reeb.chart) OMA.Reeb.surj OMA.Reeb.cov' OMA.Reeb.notT2
    (fun _ => OMA.Reeb.notHE)
