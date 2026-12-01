import OMAStatements.S_mo_150888

namespace Src.S_mo_150888

open unitInterval

def F : Set (ContinuousMap I I) :=
  {f | StrictMono (fun x : I => f x) ∧ f 0 = 0 ∧ f 1 = 1}

noncomputable def h (a x : ℝ) : ℝ :=
  x + a * x * (1 - x)

def A (n : ℕ) : Set ↥F :=
  {f | ∃ a : List ↥(Set.Icc (-1 : ℝ) 1), a.length = n ∧
    ∀ x : I, (f.val x : ℝ) = a.foldl (fun y b => h (b : ℝ) y) (x : ℝ)}

def Claim : Prop := ¬ Dense (⋃ n : ℕ, ⋃ _ : 0 < n, A n) 

end Src.S_mo_150888

open unitInterval

namespace Src.S_mo_150888

noncomputable def CR (x0 x1 x2 x3 : ℝ) : ℝ :=
  ((x2 - x0) * (x3 - x1)) / ((x3 - x0) * (x2 - x1))

lemma hD_pos {a u v : ℝ} (ha1 : -1 ≤ a) (ha2 : a ≤ 1)
    (hu0 : 0 ≤ u) (hv1 : v ≤ 1) (huv : u < v) :
    0 < 1 + a * (1 - u - v) := by
  have hs1 : 0 < u + v := by nlinarith
  have hs2 : u + v < 2 := by nlinarith
  have habs1 : |1 - u - v| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have haa : |a| ≤ 1 := abs_le.mpr ⟨ha1, ha2⟩
  have hmul : |a * (1 - u - v)| < 1 := by
    calc
      |a * (1 - u - v)| = |a| * |1 - u - v| := abs_mul _ _
      _ ≤ 1 * |1 - u - v| := mul_le_mul_of_nonneg_right haa (abs_nonneg _)
      _ = |1 - u - v| := one_mul _
      _ < 1 := habs1
  have := abs_lt.mp hmul
  linarith

lemma h_lt {a u v : ℝ} (ha1 : -1 ≤ a) (ha2 : a ≤ 1)
    (hu0 : 0 ≤ u) (hv1 : v ≤ 1) (huv : u < v) :
    h a u < h a v := by
  have hfac := hD_pos ha1 ha2 hu0 hv1 huv
  have hdecomp : h a v - h a u = (v - u) * (1 + a * (1 - u - v)) := by
    unfold h
    ring
  have hp := mul_pos (sub_pos.mpr huv) hfac
  linarith

lemma h_le {a u v : ℝ} (ha1 : -1 ≤ a) (ha2 : a ≤ 1)
    (hu0 : 0 ≤ u) (hv1 : v ≤ 1) (huv : u ≤ v) :
    h a u ≤ h a v := by
  rcases eq_or_lt_of_le huv with heq | hlt
  · rw [heq]
  · exact le_of_lt (h_lt ha1 ha2 hu0 hv1 hlt)

lemma h_zero (a : ℝ) : h a 0 = 0 := by
  unfold h
  ring

lemma h_one (a : ℝ) : h a 1 = 1 := by
  unfold h
  ring

lemma h_mem {a x : ℝ} (ha1 : -1 ≤ a) (ha2 : a ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ h a x ∧ h a x ≤ 1 := by
  constructor
  · have := h_le ha1 ha2 (le_refl 0) hx1 hx0
    rwa [h_zero] at this
  · have := h_le ha1 ha2 hx0 (le_refl 1) hx1
    rwa [h_one] at this

lemma CR_contract {a x0 x1 x2 x3 : ℝ} (ha1 : -1 ≤ a) (ha2 : a ≤ 1)
    (hx0 : 0 ≤ x0) (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) (hx3 : x3 ≤ 1) :
    CR (h a x0) (h a x1) (h a x2) (h a x3) ≤ CR x0 x1 x2 x3 := by
  have hx1m : 0 ≤ x1 := le_trans hx0 (le_of_lt h01)
  have hx2m : 0 ≤ x2 := le_trans hx1m (le_of_lt h12)
  have hx01' : x0 < x2 := lt_trans h01 h12
  have hx13' : x1 < x3 := lt_trans h12 h23
  have hx03' : x0 < x3 := lt_trans hx01' h23
  have hd02 : h a x2 - h a x0 = (x2 - x0) * (1 + a * (1 - x0 - x2)) := by unfold h; ring
  have hd13 : h a x3 - h a x1 = (x3 - x1) * (1 + a * (1 - x1 - x3)) := by unfold h; ring
  have hd03 : h a x3 - h a x0 = (x3 - x0) * (1 + a * (1 - x0 - x3)) := by unfold h; ring
  have hd12 : h a x2 - h a x1 = (x2 - x1) * (1 + a * (1 - x1 - x2)) := by unfold h; ring
  have hD02 : 0 < 1 + a * (1 - x0 - x2) := hD_pos ha1 ha2 hx0 (le_trans (le_of_lt h23) hx3) hx01'
  have hD13 : 0 < 1 + a * (1 - x1 - x3) := hD_pos ha1 ha2 hx1m hx3 hx13'
  have hD03 : 0 < 1 + a * (1 - x0 - x3) := hD_pos ha1 ha2 hx0 hx3 hx03'
  have hD12 : 0 < 1 + a * (1 - x1 - x2) := hD_pos ha1 ha2 hx1m (le_trans (le_of_lt h23) hx3) h12
  have hy03 : 0 < h a x3 - h a x0 := by
    rw [hd03]; exact mul_pos (sub_pos.mpr hx03') hD03
  have hy12 : 0 < h a x2 - h a x1 := by
    rw [hd12]; exact mul_pos (sub_pos.mpr h12) hD12
  have hx03p : 0 < x3 - x0 := sub_pos.mpr hx03'
  have hx12p : 0 < x2 - x1 := sub_pos.mpr h12
  have hDid : (1 + a * (1 - x0 - x3)) * (1 + a * (1 - x1 - x2)) -
      (1 + a * (1 - x0 - x2)) * (1 + a * (1 - x1 - x3)) =
      a ^ 2 * (x1 - x0) * (x3 - x2) := by ring
  have hDle : (1 + a * (1 - x0 - x2)) * (1 + a * (1 - x1 - x3)) ≤
      (1 + a * (1 - x0 - x3)) * (1 + a * (1 - x1 - x2)) := by
    have hnn : 0 ≤ a ^ 2 * (x1 - x0) * (x3 - x2) :=
      mul_nonneg (mul_nonneg (sq_nonneg a) (sub_pos.mpr h01).le) (sub_pos.mpr h23).le
    linarith [hDid]
  have hA : 0 < (x2 - x0) * (x3 - x1) := mul_pos (sub_pos.mpr hx01') (sub_pos.mpr hx13')
  have hB : 0 < (x3 - x0) * (x2 - x1) := mul_pos hx03p hx12p
  have hmain := mul_le_mul_of_nonneg_left hDle (mul_nonneg hA.le hB.le)
  unfold CR
  rw [div_le_div_iff₀ (mul_pos hy03 hy12) (mul_pos hx03p hx12p)]
  rw [hd02, hd13, hd03, hd12]
  nlinarith [hmain]

lemma fold_CR_le (l : List ↥(Set.Icc (-1 : ℝ) 1)) :
    ∀ x0 x1 x2 x3 : ℝ, 0 ≤ x0 → x0 < x1 → x1 < x2 → x2 < x3 → x3 ≤ 1 →
      CR (l.foldl (fun y b => h (b : ℝ) y) x0)
          (l.foldl (fun y b => h (b : ℝ) y) x1)
          (l.foldl (fun y b => h (b : ℝ) y) x2)
          (l.foldl (fun y b => h (b : ℝ) y) x3) ≤ CR x0 x1 x2 x3 := by
  induction l with
  | nil =>
      intro x0 x1 x2 x3 _ _ _ _ _
      simp
  | cons b bs ih =>
      intro x0 x1 x2 x3 hx0 h01 h12 h23 hx3
      have hb := b.2
      rw [Set.mem_Icc] at hb
      have hz0 := h_mem hb.1 hb.2 hx0 (le_trans (le_of_lt (lt_trans h01 (lt_trans h12 h23))) hx3)
      have hz3 := h_mem hb.1 hb.2 (le_trans hx0 (le_of_lt (lt_trans h01 (lt_trans h12 h23)))) hx3
      have hz01 := h_lt hb.1 hb.2 hx0 (le_trans (le_of_lt (lt_trans h12 h23)) hx3) h01
      have hz12 := h_lt hb.1 hb.2 (le_trans hx0 (le_of_lt h01)) (le_trans (le_of_lt h23) hx3) h12
      have hz23 := h_lt hb.1 hb.2 (le_trans hx0 (le_of_lt (lt_trans h01 h12))) hx3 h23
      have hstep := CR_contract hb.1 hb.2 hx0 h01 h12 h23 hx3
      have iht := ih (h b x0) (h b x1) (h b x2) (h b x3) hz0.1 hz01 hz12 hz23 hz3.2
      simpa [List.foldl_cons] using le_trans iht hstep


noncomputable def sqrtF : ContinuousMap I I :=
  { toFun := fun x => ⟨Real.sqrt x, by
      have hx := x.2
      rw [Set.mem_Icc] at hx
      exact Set.mem_Icc.mpr ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hx.2⟩⟩,
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact Real.continuous_sqrt.comp continuous_subtype_val }

lemma sqrtF_mem : sqrtF ∈ F := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    apply Subtype.mk_lt_mk.mpr
    exact Real.sqrt_lt_sqrt x.2.1 hxy
  · apply Subtype.ext
    change Real.sqrt (0 : ℝ) = 0
    exact Real.sqrt_zero
  · apply Subtype.ext
    change Real.sqrt (1 : ℝ) = 1
    exact Real.sqrt_one

noncomputable def sqrtG : ↥F := ⟨sqrtF, sqrtF_mem⟩

def p0 : I := 0
noncomputable def p1 : I := ⟨1 / 16, by norm_num⟩
noncomputable def p2 : I := ⟨1 / 4, by norm_num⟩
def p3 : I := 1

noncomputable def score (g : ↥F) : ℝ :=
  CR (g.1 p0 : ℝ) (g.1 p1 : ℝ) (g.1 p2 : ℝ) (g.1 p3 : ℝ)

lemma score_continuous : Continuous score := by
  unfold score CR
  have hev : ∀ p : I, Continuous (fun g : ↥F => ((g.1 p : I) : ℝ)) := by
    intro p
    exact continuous_subtype_val.comp ((continuous_eval_const p).comp continuous_subtype_val)
  have hne : ∀ g : ↥F, ((g.1 p3 : ℝ) - (g.1 p0 : ℝ)) * ((g.1 p2 : ℝ) - (g.1 p1 : ℝ)) ≠ 0 := by
    intro g
    have hstrict := g.2.1
    have hend0 := g.2.2.1
    have hend1 := g.2.2.2
    have h01 : (p0 : I) < p1 := by
      apply Subtype.mk_lt_mk.mpr
      norm_num [p0, p1]
    have h12 : (p1 : I) < p2 := by
      apply Subtype.mk_lt_mk.mpr
      norm_num [p1, p2]
    have h13 : (p1 : I) < p3 := lt_trans h12 (by
      apply Subtype.mk_lt_mk.mpr
      norm_num [p2, p3])
    have h03 : (p0 : I) < p3 := lt_trans h01 h13
    have hs12 : (g.1 p1 : ℝ) < g.1 p2 := by
      have := hstrict h12
      exact Subtype.mk_lt_mk.mp this
    have hs03 : (g.1 p0 : ℝ) < g.1 p3 := by
      have := hstrict h03
      exact Subtype.mk_lt_mk.mp this
    exact mul_ne_zero (sub_ne_zero.mpr (ne_of_lt hs03).symm) (sub_ne_zero.mpr (ne_of_lt hs12).symm)
  exact (((hev p2).sub (hev p0)).mul ((hev p3).sub (hev p1))).div
    (((hev p3).sub (hev p0)).mul ((hev p2).sub (hev p1))) hne

lemma score_sqrtG : score sqrtG = 3 / 2 := by
  have hs1 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  have hs2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  unfold score CR sqrtG sqrtF p0 p1 p2 p3
  simp [hs1, hs2]
  norm_num

lemma CR_points : CR (0 : ℝ) (1 / 16) (1 / 4) 1 = 5 / 4 := by
  unfold CR
  norm_num


lemma score_le_of_mem {g : ↥F} (hg : g ∈ ⋃ n : ℕ, ⋃ _ : 0 < n, A n) :
    score g ≤ 5 / 4 := by
  rw [Set.mem_iUnion] at hg
  obtain ⟨n, hn⟩ := hg
  rw [Set.mem_iUnion] at hn
  obtain ⟨hpos, hgA⟩ := hn
  obtain ⟨a, hlen, hf⟩ := hgA
  have hp0 := hf p0
  have hp1 := hf p1
  have hp2 := hf p2
  have hp3 := hf p3
  have hCR := fold_CR_le a (p0 : ℝ) (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)
    (by norm_num [p0]) (by norm_num [p0, p1]) (by norm_num [p1, p2]) (by norm_num [p2, p3]) (by norm_num [p3])
  rw [← hp0, ← hp1, ← hp2, ← hp3] at hCR
  have hpts : CR (p0 : ℝ) (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) = 5 / 4 := by
    norm_num [p0, p1, p2, p3, CR]
  rw [hpts] at hCR
  exact hCR

end Src.S_mo_150888

open Src.S_mo_150888

theorem Task.claim_holds : Src.S_mo_150888.Claim := by
  dsimp [Src.S_mo_150888.Claim]
  intro hdense
  let U : Set ↥F := score ⁻¹' Set.Ioi (11 / 8 : ℝ)
  have hUopen : IsOpen U := isOpen_Ioi.preimage score_continuous
  have hUne : U.Nonempty := by
    refine ⟨sqrtG, ?_⟩
    change (11 / 8 : ℝ) < score sqrtG
    rw [score_sqrtG]
    norm_num
  obtain ⟨g, hgU, hgUnion⟩ := dense_iff_inter_open.mp hdense U hUopen hUne
  have hle := score_le_of_mem hgUnion
  have hgt : (11 / 8 : ℝ) < score g := hgU
  linarith

namespace Src.S_mo_150888

lemma fold_continuous (l : List ↥(Set.Icc (-1 : ℝ) 1)) :
    Continuous (fun y : ℝ => l.foldl (fun y b => h (b : ℝ) y) y) := by
  induction l with
  | nil => exact continuous_id
  | cons b bs ih =>
      have hb : Continuous (fun y : ℝ => h (b : ℝ) y) := by
        unfold h
        fun_prop
      exact ih.comp hb

lemma fold_mem (l : List ↥(Set.Icc (-1 : ℝ) 1)) :
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      0 ≤ l.foldl (fun y b => h (b : ℝ) y) x ∧ l.foldl (fun y b => h (b : ℝ) y) x ≤ 1 := by
  induction l with
  | nil => intro x hx0 hx1; exact ⟨hx0, hx1⟩
  | cons b bs ih =>
      intro x hx0 hx1
      have hz := h_mem b.2.1 b.2.2 hx0 hx1
      exact ih _ hz.1 hz.2

lemma fold_lt (l : List ↥(Set.Icc (-1 : ℝ) 1)) :
    ∀ x y : ℝ, 0 ≤ x → y ≤ 1 → x < y →
      l.foldl (fun y b => h (b : ℝ) y) x < l.foldl (fun y b => h (b : ℝ) y) y := by
  induction l with
  | nil => intro x y _ _ hxy; exact hxy
  | cons b bs ih =>
      intro x y hx0 hy1 hxy
      have hzx := h_mem b.2.1 b.2.2 hx0 (le_trans hxy.le hy1)
      have hzy := h_mem b.2.1 b.2.2 (le_trans hx0 hxy.le) hy1
      exact ih _ _ hzx.1 hzy.2 (h_lt b.2.1 b.2.2 hx0 hy1 hxy)

lemma fold_zero (l : List ↥(Set.Icc (-1 : ℝ) 1)) :
    l.foldl (fun y b => h (b : ℝ) y) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      change bs.foldl (fun y b => h (b : ℝ) y) (h (b : ℝ) 0) = 0
      rw [h_zero]
      exact ih

lemma fold_one (l : List ↥(Set.Icc (-1 : ℝ) 1)) :
    l.foldl (fun y b => h (b : ℝ) y) 1 = 1 := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      change bs.foldl (fun y b => h (b : ℝ) y) (h (b : ℝ) 1) = 1
      rw [h_one]
      exact ih

noncomputable def foldMap (l : List ↥(Set.Icc (-1 : ℝ) 1)) : ContinuousMap I I :=
  { toFun := fun x => ⟨l.foldl (fun y b => h (b : ℝ) y) (x : ℝ),
      Set.mem_Icc.mpr (fold_mem l x x.2.1 x.2.2)⟩,
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact (fold_continuous l).comp continuous_subtype_val }

lemma foldMap_mem (l : List ↥(Set.Icc (-1 : ℝ) 1)) : foldMap l ∈ F := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    apply Subtype.mk_lt_mk.mpr
    exact fold_lt l x y x.2.1 y.2.2 hxy
  · apply Subtype.ext
    exact fold_zero l
  · apply Subtype.ext
    exact fold_one l

lemma dense_of_upstream
    (H : ∀ f : ℝ → ℝ,
      ContinuousOn f (Set.Icc 0 1) → StrictMonoOn f (Set.Icc 0 1) →
      Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) → f 0 = 0 → f 1 = 1 →
      ∀ ε : ℝ, 0 < ε →
        ∃ a : List (Set.Icc (-1 : ℝ) 1),
          ∀ x ∈ Set.Icc (0 : ℝ) 1, |OMA.S_mo_150888.evalParams a x - f x| < ε) :
    Dense (⋃ n : ℕ, ⋃ _ : 0 < n, A n) := by
  rw [Metric.dense_iff]
  intro g r hr
  let f : ℝ → ℝ := fun x => (g.1 (Set.projIcc 0 1 zero_le_one x) : ℝ)
  have hfc : Continuous f :=
    continuous_subtype_val.comp (g.1.continuous.comp continuous_projIcc)
  have hfx : ∀ x : I, f x = (g.1 x : ℝ) := by
    intro x
    change (g.1 (Set.projIcc 0 1 zero_le_one (x : ℝ)) : ℝ) = (g.1 x : ℝ)
    rw [Set.projIcc_val]
  have hmono : StrictMonoOn f (Set.Icc 0 1) := by
    intro x hx y hy hxy
    change (g.1 (Set.projIcc 0 1 zero_le_one x) : ℝ) < (g.1 (Set.projIcc 0 1 zero_le_one y) : ℝ)
    rw [Set.projIcc_of_mem _ hx, Set.projIcc_of_mem _ hy]
    exact Subtype.mk_lt_mk.mp (g.2.1 (Subtype.mk_lt_mk.mpr hxy))
  have hmaps : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) := fun x _ =>
    (g.1 (Set.projIcc 0 1 zero_le_one x)).2
  have hf0 : f 0 = 0 := by
    have := hfx 0
    rw [g.2.2.1] at this
    exact this
  have hf1 : f 1 = 1 := by
    have := hfx 1
    rw [g.2.2.2] at this
    exact this
  obtain ⟨a, ha⟩ := H f hfc.continuousOn hmono hmaps hf0 hf1 r hr
  let b0 : ↥(Set.Icc (-1 : ℝ) 1) := ⟨0, by norm_num⟩
  let a' : List ↥(Set.Icc (-1 : ℝ) 1) := b0 :: a
  have hfold : ∀ x : ℝ, a'.foldl (fun y b => h (b : ℝ) y) x =
      OMA.S_mo_150888.evalParams a x := by
    intro x
    change a.foldl (fun y b => h (b : ℝ) y) (h 0 x) = _
    have h0 : h 0 x = x := by unfold h; ring
    rw [h0]
    rfl
  let φ : ↥F := ⟨foldMap a', foldMap_mem a'⟩
  refine ⟨φ, ?_, ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, ContinuousMap.dist_lt_iff hr]
    intro x
    rw [Subtype.dist_eq, Real.dist_eq]
    change |a'.foldl (fun y b => h (b : ℝ) y) (x : ℝ) - (g.1 x : ℝ)| < r
    rw [hfold, ← hfx]
    exact ha x x.2
  · rw [Set.mem_iUnion₂]
    exact ⟨a'.length, Nat.succ_pos _, a', rfl, fun x => rfl⟩

end Src.S_mo_150888

theorem OMA.solution : type_of% @OMA.S_mo_150888.main := by
  intro H
  exact Task.claim_holds (Src.S_mo_150888.dense_of_upstream H)
