import OMAStatements.S_mo_291580

namespace Snow
open Matrix Finset Filter
open scoped BigOperators ENNReal Topology

abbrev VecB (n : ℕ) := Fin n → ZMod 2
abbrev BMat (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 2)

lemma mat_neg {n : ℕ} (A : BMat n) : -A = A := by
  ext i j
  change -(A i j) = A i j
  generalize A i j = a
  fin_cases a <;> rfl

lemma mat_double {n : ℕ} (A : BMat n) : A + A = 0 := by
  nth_rw 1 [← mat_neg A]
  exact neg_add_cancel A

set_option maxHeartbeats 2000000 in
lemma rank_add_bound {n : ℕ} (A B : BMat n) : (A+B).rank ≤ A.rank+B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  let S := LinearMap.range A.mulVecLin
  let T := LinearMap.range B.mulVecLin
  have h : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤ S ⊔ T := LinearMap.range_add_le _ _
  calc
    _ ≤ Module.finrank (ZMod 2) ↥(S ⊔ T) := Submodule.finrank_mono h
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank S T

lemma rank_zero_iff {n : ℕ} (A : BMat n) : A.rank = 0 ↔ A = 0 := by
  simp only [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  constructor
  · intro h
    ext i j
    have hh := congrFun (LinearMap.congr_fun h (Pi.single j 1)) i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite] using hh
  · rintro rfl
    simp

abbrev Space := Option (Σ n : ℕ, BMat (n+1))
def point (n : ℕ) (A : BMat (n+1)) : Space := some ⟨n,A⟩
def prefixSize (n : ℕ) : ℕ := 1 + ∑ k ∈ range n, Fintype.card (BMat (k+1))

lemma prefixSize_step (n : ℕ) : prefixSize (n+1) = prefixSize n + Fintype.card (BMat (n+1)) := by
  simp [prefixSize, sum_range_succ, add_assoc]

lemma prefixSize_growth (n : ℕ) : n+1 ≤ prefixSize n := by
  induction n with
  | zero => simp [prefixSize]
  | succ n ih =>
    have h : 0 < Fintype.card (BMat (n+1)) := Fintype.card_pos
    rw [prefixSize_step]
    omega

lemma prefixSize_pos (n : ℕ) : (0 : ℝ) < prefixSize n := by
  exact_mod_cast (Nat.zero_lt_succ n).trans_le (prefixSize_growth n)

lemma prefixSize_mono : Monotone prefixSize := by
  apply monotone_nat_of_le_succ
  intro n
  rw [prefixSize_step]
  omega

noncomputable def height (n : ℕ) : ℝ := 1 / (prefixSize (n+1) : ℝ)
lemma height_pos (n : ℕ) : 0 < height n := one_div_pos.mpr (prefixSize_pos _)
lemma height_anti : Antitone height := by
  intro i j hij
  exact one_div_le_one_div_of_le (prefixSize_pos _) (by exact_mod_cast prefixSize_mono (Nat.succ_le_succ hij))

lemma height_small (a : ℝ) (ha : 0 < a) : ∃ n, height n < a := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1/a)
  use n
  have hN : (1/a) < (prefixSize (n+1) : ℝ) := hn.trans_le (by exact_mod_cast (show n ≤ prefixSize (n+1) by have := prefixSize_growth (n+1); omega))
  exact (div_lt_iff₀ (prefixSize_pos _)).2 (by linarith [(div_lt_iff₀ ha).1 hN])

noncomputable def stretch (n : ℕ) : ℝ := height n / (n+1)
lemma stretch_pos (n : ℕ) : 0 < stretch n := by unfold stretch; positivity [height_pos n]
noncomputable def inDist {n : ℕ} (A B : BMat (n+1)) : ℝ := stretch n * ((A-B).rank : ℝ)
lemma inDist_nonneg {n : ℕ} (A B : BMat (n+1)) : 0 ≤ inDist A B := by unfold inDist; positivity [stretch_pos n]
lemma inDist_le {n : ℕ} (A B : BMat (n+1)) : inDist A B ≤ height n := by
  calc
    _ ≤ stretch n * ((n+1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast Matrix.rank_le_width (A-B)) (stretch_pos n).le
    _ = _ := by unfold stretch; push_cast; field_simp

noncomputable def glueDist : Space → Space → ℝ
  | none, none => 0
  | none, some ⟨i,_⟩ => height i
  | some ⟨i,_⟩, none => height i
  | some ⟨i,A⟩, some ⟨j,B⟩ => if h : j=i then inDist A (h ▸ B) else max (height i) (height j)

@[simp] lemma glue_same (n : ℕ) (A B : BMat (n+1)) : glueDist (point n A) (point n B) = inDist A B := by
  simp [glueDist, point]
@[simp] lemma glue_diff (i j : ℕ) (A : BMat (i+1)) (B : BMat (j+1)) (h : i ≠ j) : glueDist (point i A) (point j B) = max (height i) (height j) := by
  simp [glueDist, point, Ne.symm h]

lemma inDist_tri {n : ℕ} (a b c : BMat (n+1)) : inDist a c ≤ inDist a b + inDist b c := by
  unfold inDist
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (stretch_pos n).le
  exact_mod_cast (show (a-c).rank ≤ (a-b).rank + (b-c).rank by
    rw [show a-c = (a-b)+(b-c) by abel]
    exact rank_add_bound _ _)

lemma glue_tri (x y z : Space) : glueDist x z ≤ glueDist x y + glueDist y z := by
  rcases x with _|⟨i,a⟩ <;> rcases y with _|⟨j,b⟩ <;> rcases z with _|⟨k,c⟩
  · change (0:ℝ) ≤ 0+0; norm_num
  · change height k ≤ 0 + height k; simp
  · change (0:ℝ) ≤ height j + height j; positivity [height_pos j]
  · change height k ≤ height j + glueDist (point j b) (point k c)
    by_cases hjk : j=k
    · subst k; rw [glue_same]; linarith [inDist_nonneg b c]
    · rw [glue_diff _ _ _ _ hjk]; linarith [height_pos j, le_max_right (height j) (height k)]
  · change height i ≤ height i + 0; simp
  · change glueDist (point i a) (point k c) ≤ height i + height k
    by_cases hik : i=k
    · subst k; rw [glue_same]; linarith [inDist_le a c, height_pos i]
    · rw [glue_diff _ _ _ _ hik, max_le_iff]; constructor <;> linarith [height_pos i, height_pos k]
  · change height i ≤ glueDist (point i a) (point j b) + height j
    by_cases hij : i=j
    · subst j; rw [glue_same]; linarith [inDist_nonneg a b]
    · rw [glue_diff _ _ _ _ hij]; linarith [height_pos j, le_max_left (height i) (height j)]
  · change glueDist (point i a) (point k c) ≤ glueDist (point i a) (point j b) + glueDist (point j b) (point k c)
    by_cases hij : i=j
    · subst j
      by_cases hik : i=k
      · subst k; simpa only [glue_same] using inDist_tri a b c
      · rw [glue_diff _ _ _ _ hik, glue_diff _ _ _ _ hik, glue_same]; linarith [inDist_nonneg a b]
    · by_cases hjk : j=k
      · subst k; rw [glue_diff _ _ _ _ hij, glue_diff _ _ _ _ hij, glue_same]; linarith [inDist_nonneg b c]
      · rw [glue_diff _ _ _ _ hij, glue_diff _ _ _ _ hjk]
        by_cases hik : i=k
        · subst k; rw [glue_same]; linarith [inDist_le a c, le_max_left (height i) (height j), le_max_right (height j) (height i), height_pos i]
        · rw [glue_diff _ _ _ _ hik, max_le_iff]; constructor <;> linarith [le_max_left (height i) (height j), le_max_right (height j) (height k), height_pos i, height_pos k]

noncomputable instance spaceMetric : MetricSpace Space where
  dist := glueDist
  dist_triangle := glue_tri
  dist_self x := by
    rcases x with _|⟨i,a⟩
    · rfl
    · change glueDist (point i a) (point i a) = 0
      simp [inDist]
  dist_comm x y := by
    rcases x with _|⟨i,a⟩ <;> rcases y with _|⟨j,b⟩
    · rfl
    · rfl
    · rfl
    · change glueDist (point i a) (point j b) = glueDist (point j b) (point i a)
      by_cases hh : i=j
      · subst j; simp only [glue_same, inDist, sub_eq_add_neg, mat_neg]; rw [add_comm a b]
      · simp [glue_diff, hh, Ne.symm hh, max_comm]
  eq_of_dist_eq_zero {x y} := by
    rcases x with _|⟨i,a⟩ <;> rcases y with _|⟨j,b⟩
    · rintro _; rfl
    · intro h; exact ((height_pos j).ne' h).elim
    · intro h; exact ((height_pos i).ne' h).elim
    · change glueDist (point i a) (point j b) = 0 → _
      by_cases hh : i=j
      · subst j; rw [glue_same]; intro h
        have hh := (mul_eq_zero.mp h).resolve_left (stretch_pos i).ne'
        have ha : a=b := sub_eq_zero.mp ((rank_zero_iff (a-b)).1 (by exact_mod_cast hh))
        rw [ha]
      · rw [glue_diff _ _ _ _ hh]; intro h
        exact ((lt_of_lt_of_le (height_pos i) (le_max_left _ _)).ne' h).elim

lemma dist_none (i : ℕ) (A : BMat (i+1)) : dist (point i A) none = height i := rfl
lemma dist_same (i : ℕ) (A B : BMat (i+1)) : dist (point i A) (point i B) = stretch i * ((A-B).rank : ℝ) := glue_same i A B
lemma dist_max (i j : ℕ) (A : BMat (i+1)) (B : BMat (j+1)) : dist (point i A) (point j B) ≤ max (height i) (height j) := by
  change glueDist (point i A) (point j B) ≤ _
  by_cases h : i=j
  · subst j; simpa only [glue_same, max_self] using inDist_le A B
  · rw [glue_diff _ _ _ _ h]

abbrev initial (n : ℕ) := Σ i : Fin n, BMat (i.val+1)
def initialPoint {n : ℕ} (p : initial n) : Space := point p.1 p.2
lemma initial_card (n : ℕ) : Fintype.card (initial n) + 1 = prefixSize n := by
  unfold initial prefixSize
  rw [Fintype.card_sigma, Fin.sum_univ_eq_sum_range (fun k : ℕ => Fintype.card (BMat (k+1))) n, add_comm]

lemma space_compact : CompactSpace Space := by
  classical
  refine ⟨isCompact_of_finite_subcover ?_⟩
  intro ι U hU hUC
  have hall : ∀ x : Space, ∃ i, x ∈ U i := fun x => Set.mem_iUnion.1 (hUC (Set.mem_univ x))
  choose k hk using hall
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp (hU (k none)) none (hk none)
  obtain ⟨n, hn⟩ := height_small r hr
  let t : Finset ι := insert (k none) (Finset.univ.image fun p : initial n => k (initialPoint p))
  refine ⟨t, ?_⟩
  intro x hx
  rcases x with _|⟨i,A⟩
  · exact Set.mem_iUnion₂.2 ⟨k none, mem_insert_self _ _, hk none⟩
  · by_cases hi : i < n
    · refine Set.mem_iUnion₂.2 ⟨k (point i A), mem_insert_of_mem ?_, hk (point i A)⟩
      exact Finset.mem_image.2 ⟨⟨⟨i,hi⟩,A⟩, Finset.mem_univ _, rfl⟩
    · refine Set.mem_iUnion₂.2 ⟨k none, mem_insert_self _ _, hrU ?_⟩
      exact show dist (point i A) none < r by rw [dist_none]; exact (height_anti (by omega)).trans_lt hn

def tail (n : ℕ) : Set Space := {x | match x with | none => True | some ⟨i,_⟩ => n ≤ i}
lemma tail_diam (n : ℕ) : Metric.ediam (tail n) ≤ ENNReal.ofReal (height n) := by
  apply Metric.ediam_le_of_forall_dist_le
  intro x hx y hy
  rcases x with _|⟨i,A⟩ <;> rcases y with _|⟨j,B⟩
  · rw [dist_self]; exact (height_pos n).le
  · change dist none (point j B) ≤ height n
    rw [dist_comm, dist_none]; exact height_anti hy
  · change dist (point i A) none ≤ height n
    rw [dist_none]; exact height_anti hx
  · change dist (point i A) (point j B) ≤ height n
    exact (dist_max i j A B).trans (max_le (height_anti hx) (height_anti hy))

lemma space_cover (ε : ℝ) (hε : ε ∈ Set.Ioo (0:ℝ) 1) : OMA.S_mo_291580.diameterCoveringNumber Space ε ≤ ENNReal.ofReal (1/ε) := by
  classical
  have hex : ∃ n, height n ≤ ε := by
    obtain ⟨n, h⟩ := height_small ε hε.1
    exact ⟨n, h.le⟩
  let n := Nat.find hex
  have hn : height n ≤ ε := Nat.find_spec hex
  have hN : (prefixSize n : ℝ) ≤ 1/ε := by
    cases h : n with
    | zero =>
      simpa [prefixSize] using (le_div_iff₀ hε.1).2 (by simpa using hε.2.le : (1:ℝ)*ε≤1)
    | succ m =>
      have hm : ε < height m := lt_of_not_ge (Nat.find_min hex (by change m < n; omega))
      rw [height] at hm
      apply (le_div_iff₀ hε.1).2
      rw [mul_comm]
      exact ((lt_div_iff₀ (prefixSize_pos (m+1))).1 hm).le
  let F : Finset (Set Space) := insert (tail n) (Finset.univ.image fun p : initial n => ({initialPoint p} : Set Space))
  have hF : F.card ≤ prefixSize n := calc
    _ ≤ (Finset.univ.image fun p : initial n => ({initialPoint p} : Set Space)).card + 1 := Finset.card_insert_le _ _
    _ ≤ Fintype.card (initial n) + 1 := Nat.add_le_add_right (Finset.card_image_le.trans_eq Finset.card_univ) 1
    _ = _ := initial_card _
  unfold OMA.S_mo_291580.diameterCoveringNumber
  refine (sInf_le (a := (F.card : ENNReal)) ?_).trans ?_
  · refine ⟨F, rfl, ?_, ?_⟩
    · apply Set.eq_univ_of_forall
      intro x
      rw [Set.mem_sUnion]
      rcases x with _|⟨i,A⟩
      · exact ⟨tail n, mem_insert_self _ _, trivial⟩
      · by_cases h : i < n
        · refine ⟨{point i A}, mem_insert_of_mem ?_, rfl⟩
          exact mem_image.2 ⟨⟨⟨i,h⟩,A⟩, Finset.mem_univ _, rfl⟩
        · exact ⟨tail n, mem_insert_self _ _, show n ≤ i by omega⟩
    · intro s hs
      rcases mem_insert.1 hs with rfl|hs
      · exact (tail_diam n).trans (ENNReal.ofReal_le_ofReal hn)
      · obtain ⟨p, _, rfl⟩ := mem_image.1 hs
        simp
  · rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal ((by exact_mod_cast hF : (F.card : ℝ) ≤ prefixSize n).trans hN)

lemma space_dimension : OMA.S_mo_291580.packingDimension Space < ⊤ := by
  unfold OMA.S_mo_291580.packingDimension
  apply lt_of_le_of_lt (b := (1 : EReal)) _ (EReal.coe_lt_top 1)
  refine Filter.limsup_le_of_le ⟨⊥, fun _ _ => bot_le⟩ ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ∈ Set.Ioo (0:ℝ) 1)
  have ht : 1 < 1/ε := (lt_div_iff₀ hε.1).2 (by simpa using hε.2)
  have hl : 0 < Real.log (1/ε) := Real.log_pos ht
  have hm : max 1 (OMA.S_mo_291580.diameterCoveringNumber Space ε) ≤ ENNReal.ofReal (1/ε) :=
    max_le (by simpa using ENNReal.ofReal_le_ofReal ht.le) (space_cover ε hε)
  have hlog : ENNReal.log (ENNReal.ofReal (1/ε)) = (Real.log (1/ε) : EReal) := by
    rw [ENNReal.log_ofReal (1/ε)]
    simp [not_le.mpr hε.1]
  calc
    _ ≤ ENNReal.log (ENNReal.ofReal (1/ε)) * ((1 / Real.log (1 / ε) : ℝ) : EReal) :=
      mul_le_mul_of_nonneg_right (ENNReal.log_monotone hm) (by exact_mod_cast (show 0 ≤ 1 / Real.log (1/ε) by positivity))
    _ = 1 := by
      rw [hlog, ← EReal.coe_mul]
      have hh : Real.log (1/ε) * (1/Real.log (1/ε)) = 1 := by field_simp
      rw [hh, EReal.coe_one]

lemma mean_mono {ι : Type} [Fintype ι] {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : (𝔼 i, f i) ≤ 𝔼 i, g i := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

def weight {G : Type} (s : G → G → ℝ) (a z : G) : ℝ := (s a z - 1)^2

def bitSign (x : ZMod 2) : ℝ := if x = 0 then 1 else -1
lemma two_bit (x : ZMod 2) : x = 0 ∨ x = 1 := by decide +revert
lemma bitSign_add (x y : ZMod 2) : bitSign (x+y) = bitSign x * bitSign y := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rcases two_bit x with rfl|rfl <;> rcases two_bit y with rfl|rfl <;> simp [bitSign, h]

def pairing {n : ℕ} (A B : BMat n) : ZMod 2 := ∑ i, ∑ j, A i j * B i j
lemma pairing_add {n : ℕ} (A B C : BMat n) : pairing A (B+C) = pairing A B + pairing A C := by
  simp [pairing, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
lemma pairing_comm {n : ℕ} (A B : BMat n) : pairing A B = pairing B A := by simp [pairing, mul_comm]

def unitVec {n : ℕ} (i : Fin n) : VecB n := Pi.single i 1
lemma pairing_single {n : ℕ} (A : BMat n) (i j : Fin n) :
    pairing A (Matrix.vecMulVec (unitVec i) (unitVec j)) = A i j := by
  classical
  simp [pairing, Matrix.vecMulVec_apply, unitVec, Pi.single_apply, mul_ite, mul_comm]

lemma nonzero_entry {n : ℕ} {A : BMat n} (h : A ≠ 0) : ∃ i j, A i j ≠ 0 := by
  by_contra! hh
  exact h (Matrix.ext fun i j => hh i j)

lemma sign_sum {n : ℕ} (A : BMat n) : (∑ B : BMat n, bitSign (pairing A B)) = if A=0 then (Fintype.card (BMat n) : ℝ) else 0 := by
  classical
  split_ifs with h
  · simp [h, pairing, bitSign]
  · obtain ⟨i,j,hij⟩ := nonzero_entry h
    let C := Matrix.vecMulVec (unitVec i) (unitVec j)
    have hshift := Equiv.sum_comp (Equiv.addRight C) (fun B : BMat n => bitSign (pairing A B))
    change (∑ B : BMat n, bitSign (pairing A (B+C))) = _ at hshift
    have he : bitSign (pairing A C) = -1 := by simp [C, pairing_single, bitSign, hij]
    simp only [pairing_add, bitSign_add, he, mul_neg, mul_one, Finset.sum_neg_distrib] at hshift
    linarith

def charB {n : ℕ} (A B : BMat n) : ℝ := bitSign (pairing A B)
lemma sign_kernel {n : ℕ} (x y : BMat n) :
    (∑ A : BMat n, charB A x * charB A y) = if x = y then (Fintype.card (BMat n) : ℝ) else 0 := by
  simp only [charB, ← bitSign_add, ← pairing_add]
  have h : x+y=0 ↔ x=y := by rw [add_eq_zero_iff_eq_neg, mat_neg]
  simpa only [pairing_comm _ (x+y), h] using sign_sum (x+y)

lemma weight_le {n : ℕ} (A z : BMat n) : weight charB A z ≤ 4 := by
  unfold weight charB bitSign
  split_ifs <;> norm_num

lemma weight_gap {n : ℕ} (A : BMat n) (hA : A ≠ 0) :
    1 ≤ 𝔼 p : VecB n × VecB n, weight charB A (vecMulVec p.1 p.2) := by
  obtain ⟨i,j,hij⟩ := nonzero_entry hA
  let e := unitVec i
  let f := unitVec j
  let w : VecB n × VecB n → ℝ := fun p => weight charB A (vecMulVec p.1 p.2)
  let sh (x y : VecB n) := Equiv.prodCongr (Equiv.addRight x) (Equiv.addRight y)
  have hs (x y : VecB n) : (𝔼 p, w (sh x y p)) = 𝔼 p, w p := Fintype.expect_equiv (sh x y) _ w (fun _ => rfl)
  have hh (u v : VecB n) : 4 ≤ w (u,v) + w (u+e,v) + w (u,v+f) + w (u+e,v+f) := by
    have hr : pairing A (vecMulVec (u+e) (v+f)) - pairing A (vecMulVec (u+e) v) -
        pairing A (vecMulVec u (v+f)) + pairing A (vecMulVec u v) = A i j := by
      simp only [add_vecMulVec, vecMulVec_add, pairing_add]
      rw [show pairing A (vecMulVec e f) = A i j from pairing_single A i j]
      abel
    have hne : pairing A (vecMulVec (u+e) (v+f)) - pairing A (vecMulVec (u+e) v) -
        pairing A (vecMulVec u (v+f)) + pairing A (vecMulVec u v) ≠ 0 := by rw [hr]; exact hij
    dsimp [w, weight, charB, bitSign]
    split_ifs at * <;> norm_num at * <;> simp_all
  change 1 ≤ 𝔼 p, w p
  have hm := mean_mono (f := fun _ => (4:ℝ)) (g := fun p => w p + w (sh e 0 p) + w (sh 0 f p) + w (sh e f p))
    (fun ⟨u,v⟩ => by simpa [sh] using hh u v)
  simp only [Fintype.expect_const, Finset.expect_add_distrib, hs] at hm
  linarith

section Fourier
variable {G H P : Type} [Fintype G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
noncomputable def coeff (s : G → G → ℝ) (f : G → H) (A : G) : H := ∑ x, s A x • f x
lemma parseval [DecidableEq G] (s : G → G → ℝ) (f : G → H)
    (hk : ∀ x y, (∑ A, s A x * s A y) = if x = y then (Fintype.card G : ℝ) else 0) :
    (∑ A, ‖coeff s f A‖^2) = (Fintype.card G : ℝ) * ∑ x, ‖f x‖^2 := by
  classical
  simp only [coeff, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hk]
  simp [ite_mul]

variable [AddCommGroup G]
lemma coeff_diff (s : G → G → ℝ) (f : G → H) (z A : G)
    (hs : ∀ x y, s A (x+y) = s A x * s A y) (hz : z+z=0) :
    coeff s (fun x => f (x+z)-f x) A = (s A z - 1) • coeff s f A := by
  unfold coeff
  simp only [smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul, Finset.smul_sum]
  congr 1
  have hh := Equiv.sum_comp (Equiv.addRight z) (fun x => s A x • f (x+z))
  change (∑ x, s A (x+z) • f (x+z+z)) = _ at hh
  simpa only [add_assoc, hz, add_zero, hs, mul_comm (b := s A z), mul_smul] using hh.symm

noncomputable def energy (f : G → H) (z : G) : ℝ := ∑ x, ‖f (x+z)-f x‖^2
lemma energy_eq [DecidableEq G] (s : G → G → ℝ) (f : G → H) (z : G)
    (hk : ∀ x y, (∑ A, s A x * s A y) = if x = y then (Fintype.card G : ℝ) else 0)
    (hs : ∀ A x y, s A (x+y) = s A x * s A y) (hz : z+z=0) :
    (Fintype.card G : ℝ) * energy f z = ∑ A, weight s A z * ‖coeff s f A‖^2 := by
  rw [energy, ← parseval s (fun x => f (x+z)-f x) hk]
  apply Finset.sum_congr rfl
  intro A hA
  rw [coeff_diff s f z A (hs A) hz, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, weight]

lemma spectral [DecidableEq G] [Fintype P] [Nonempty P] (s : G → G → ℝ) (f : G → H) (z : G) (gen : P → G) (L : ℝ)
    (hk : ∀ x y, (∑ A, s A x * s A y) = if x = y then (Fintype.card G : ℝ) else 0)
    (hs : ∀ A x y, s A (x+y) = s A x * s A y) (hz : ∀ a : G, a+a=0)
    (hw : ∀ A, weight s A z ≤ 4 * (𝔼 p, weight s A (gen p)))
    (h : ∀ x p, ‖f (x+gen p)-f x‖^2 ≤ L) :
    energy f z ≤ 4 * ((Fintype.card G : ℝ) * L) := by
  have he (w : G) := energy_eq s f w hk hs (hz w)
  have hcard : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hcard).1
  rw [he z]
  calc
    _ ≤ ∑ A, (4 * (𝔼 p, weight s A (gen p))) * ‖coeff s f A‖^2 :=
      Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_right (hw A) (sq_nonneg _)
    _ = 4 * (𝔼 p, (Fintype.card G : ℝ) * energy f (gen p)) := by
      simp_rw [he, Finset.expect_sum_comm, ← Finset.expect_mul, Finset.mul_sum, mul_assoc]
    _ ≤ _ := by
      rw [Finset.mul_expect]
      trans (𝔼 _p : P, (Fintype.card G : ℝ) * (4 * ((Fintype.card G : ℝ) * L)))
      · apply mean_mono
        intro p
        have hL : energy f (gen p) ≤ (Fintype.card G : ℝ) * L := by
          unfold energy
          simpa using (Finset.sum_le_sum (g := fun _ : G => L) (s := univ) fun x _ => h x p)
        calc
          _ ≤ 4 * ((Fintype.card G : ℝ) * ((Fintype.card G : ℝ) * L)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hcard.le) (by norm_num)
          _ = _ := by ring
      · simp
end Fourier

lemma matrix_energy {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : BMat n → H) (z : BMat n) (L : ℝ)
    (h : ∀ (x : BMat n) (p : VecB n × VecB n), ‖g (x+vecMulVec p.1 p.2)-g x‖^2 ≤ L) :
    energy g z ≤ 4 * ((Fintype.card (BMat n) : ℝ) * L) := by
  refine spectral charB g z (fun p : VecB n × VecB n => vecMulVec p.1 p.2) L sign_kernel ?_ mat_double ?_ h
  · intro A x y
    exact (congrArg bitSign (pairing_add A x y)).trans (bitSign_add _ _)
  · intro A
    by_cases hA : A=0
    · subst A; simp [weight, charB, pairing, bitSign]
    · exact (weight_le A z).trans (by linarith [weight_gap A hA])

lemma powers_unbounded (a : ℝ) (ha : 0 < a) (b : ℝ) (hb : 0 ≤ b) : ∃ n : ℕ, b < ((n+1 : ℕ) : ℝ) ^ a := by
  obtain ⟨n, hn⟩ := exists_nat_gt (b ^ a⁻¹)
  refine ⟨n, ?_⟩
  have hnn : b ^ a⁻¹ < ((n+1 : ℕ) : ℝ) := hn.trans_le (by exact_mod_cast Nat.le_succ n)
  have h₁ := Real.rpow_lt_rpow (Real.rpow_nonneg hb _) hnn ha
  rwa [← Real.rpow_mul hb, inv_mul_cancel₀ ha.ne', Real.rpow_one] at h₁

lemma factor_bound (r c C a : ℝ) (hr : 0 < r) (hc : 0 < c) (hC : 0 < C)
    (n : ℕ) (h : (c * (r * ((n+1 : ℕ) : ℝ)) ^ a)^2 ≤ 4 * (C * r ^ a)^2) :
    ((n+1 : ℕ) : ℝ) ^ a ≤ 2*C/c := by
  have hh : c * (r * ((n+1 : ℕ) : ℝ)) ^ a ≤ 2 * (C * r ^ a) := by
    apply (sq_le_sq₀ (mul_nonneg hc.le (Real.rpow_nonneg (by positivity) _))
       (mul_nonneg (by norm_num) (mul_nonneg hC.le (Real.rpow_nonneg hr.le _)))).1
    nlinarith only [h]
  rw [Real.mul_rpow hr.le (by positivity)] at hh
  have hpos : 0 < r ^ a := Real.rpow_pos_of_pos hr _
  have hc' : c * ((n+1 : ℕ) : ℝ) ^ a ≤ 2*C := by
    apply (mul_le_mul_iff_left₀ hpos).1
    linarith only [hh]
  exact (le_div_iff₀ hc).2 (by linarith only [hc'])

lemma fibre_bound (f : Space → lp (fun _ : ℕ => ℝ) 2) (c C a : ℝ)
    (hc : 0 < c) (hC : 0 < C) (ha : 0 < a)
    (h : ∀ x y : Space, c * dist x y ^ a ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ C * dist x y ^ a)
    (n : ℕ) : (c * (stretch n * ((n+1 : ℕ) : ℝ)) ^ a)^2 ≤ 4 * (C * stretch n ^ a)^2 := by
  have hr := stretch_pos n
  let g : BMat (n+1) → lp (fun _ : ℕ => ℝ) 2 := fun x => f (point n x)
  have hu (x : BMat (n+1)) (p : VecB (n+1) × VecB (n+1)) :
      ‖g (x + vecMulVec p.1 p.2) - g x‖^2 ≤ (C * stretch n ^ a)^2 := by
    have hh := (h (point n (x+vecMulVec p.1 p.2)) (point n x)).2
    rw [dist_same, add_sub_cancel_left] at hh
    change dist (g (x+vecMulVec p.1 p.2)) (g x) ≤ _ at hh
    rw [dist_eq_norm] at hh
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le (Real.rpow_nonneg hr.le _))).2
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.rpow_le_rpow (mul_nonneg hr.le (Nat.cast_nonneg _)) _ ha.le
    simpa using (mul_le_mul_of_nonneg_left (by exact_mod_cast Matrix.rank_vecMulVec_le p.1 p.2 : ((vecMulVec p.1 p.2).rank : ℝ) ≤ 1) hr.le)
  have hl (x : BMat (n+1)) : (c * (stretch n * ((n+1 : ℕ) : ℝ)) ^ a)^2 ≤ ‖g (x+1)-g x‖^2 := by
    have hh := (h (point n (x+1)) (point n x)).1
    rw [dist_same, add_sub_cancel_left, Matrix.rank_one, Fintype.card_fin] at hh
    change _ ≤ dist (g (x+1)) (g x) at hh
    rw [dist_eq_norm] at hh
    exact (sq_le_sq₀ (mul_nonneg hc.le (Real.rpow_nonneg (mul_nonneg hr.le (Nat.cast_nonneg _)) _)) (norm_nonneg _)).2 hh
  apply (mul_le_mul_iff_right₀ (show 0 < (Fintype.card (BMat (n+1)) : ℝ) by exact_mod_cast Fintype.card_pos)).1
  calc
    _ = ∑ _x : BMat (n+1), (c * (stretch n * ((n+1 : ℕ) : ℝ)) ^ a)^2 := by simp
    _ ≤ ∑ x, ‖g (x+1)-g x‖^2 := Finset.sum_le_sum fun x _ => hl x
    _ ≤ _ := (matrix_energy g 1 _ hu).trans_eq (by ring)

end Snow

theorem OMA.solution : type_of% @OMA.S_mo_291580.main := by
  refine ⟨Snow.Space, Snow.spaceMetric, Snow.space_compact, Snow.space_dimension, ?_⟩
  rintro ⟨f, c, C, a, hc, hC, ha, h⟩
  obtain ⟨n, hn⟩ := Snow.powers_unbounded a ha (2*C/c) (by positivity)
  exact hn.not_ge (Snow.factor_bound _ _ _ _ (Snow.stretch_pos n) hc hC n (Snow.fibre_bound f c C a hc hC ha h n))