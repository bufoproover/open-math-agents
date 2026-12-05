import OMAStatements.S_mo_406482

namespace OMA.GHCounter
open Filter Metric GromovHausdorff

abbrev Four := Fin 4

structure Space (i : Fin 3) where
  label : Four

theorem label_inj (i : Fin 3) : Function.Injective (Space.label (i := i)) := by
  intro x y h
  cases x
  cases y
  cases h
  rfl

instance (i : Fin 3) : Nonempty (Space i) := ⟨⟨0⟩⟩
instance (i : Fin 3) : Finite (Space i) := Finite.of_injective _ (label_inj i)

def edge (p q : ℤ) (x y : Four) : ℤ :=
  if x = y then 0 else
  if x = 0 ∨ y = 0 then
    if x = 1 ∨ y = 1 then 36 else if x = 2 ∨ y = 2 then 22 + p else 22 - p
  else if x = 1 ∨ y = 1 then
    if x = 2 ∨ y = 2 then 29 + q else 29 - q
  else 40

def mat (i : Fin 3) (x y : Four) : ℤ :=
  edge (![2, 1, -1] i) (![0, 2, 2] i) x y

theorem mat_self : ∀ i x, mat i x x = 0 := by decide
theorem mat_comm : ∀ i x y, mat i x y = mat i y x := by decide
theorem mat_tri : ∀ i x y z, mat i x z ≤ mat i x y + mat i y z := by decide
theorem mat_pos : ∀ i x y, x ≠ y → 20 ≤ mat i x y := by decide

noncomputable instance (i : Fin 3) : MetricSpace (Space i) where
  dist x y := mat i x.label y.label
  dist_self x := by exact_mod_cast mat_self i x.label
  dist_comm x y := by exact_mod_cast mat_comm i x.label y.label
  dist_triangle x y z := by exact_mod_cast mat_tri i x.label y.label z.label
  eq_of_dist_eq_zero := by
    intro x y h
    change (mat i x.label y.label : ℝ) = 0 at h
    by_contra hn
    have hh := mat_pos i x.label y.label (fun e => hn (label_inj i e))
    have hp : (20 : ℝ) ≤ (mat i x.label y.label : ℝ) := by exact_mod_cast hh
    linarith

instance (i : Fin 3) : CompactSpace (Space i) := inferInstance

noncomputable def point (i : Fin 3) : GHSpace := toGHSpace (Space i)

def flip (x : Four) : Four := if x = 2 then 3 else if x = 3 then 2 else x

def relabel (i : Fin 3) (x : Four) : Four := if i = 2 then flip x else x

def idxL (i : Fin 3) : Fin 3 := if i = 1 then 1 else 0

def idxR (i : Fin 3) : Fin 3 := if i = 0 then 1 else 2

def cross (i : Fin 3) (x y : Four) : ℤ :=
  min (mat (idxL i) x (relabel i y)) (mat (idxR i) (relabel i x) y) + 1

def matSum (i : Fin 3) : (Four ⊕ Four) → (Four ⊕ Four) → ℤ
  | Sum.inl x, Sum.inl y => mat (idxL i) x y
  | Sum.inr x, Sum.inr y => mat (idxR i) x y
  | Sum.inl x, Sum.inr y => cross i x y
  | Sum.inr x, Sum.inl y => cross i y x

set_option maxHeartbeats 2000000 in
theorem sum_tri : ∀ i x y z, matSum i x z ≤ matSum i x y + matSum i y z := by decide

theorem sum_self : ∀ i x, matSum i x x = 0 := by decide
theorem sum_comm : ∀ i x y, matSum i x y = matSum i y x := by decide
theorem sum_pos : ∀ i x y, x ≠ y → 1 ≤ matSum i x y := by decide
theorem cross_one : ∀ i x, cross i x (relabel i x) = 1 := by decide
theorem relabel_inv : ∀ i x, relabel i (relabel i x) = x := by decide

def lower {i : Fin 3} : Space (idxL i) ⊕ Space (idxR i) → Four ⊕ Four :=
  Sum.map Space.label Space.label

theorem lower_inj (i : Fin 3) : Function.Injective (lower (i := i)) := by
  intro x y h
  cases x <;> cases y <;> simp [lower, Sum.map] at h ⊢
  · exact label_inj _ h
  · exact label_inj _ h

noncomputable def pairMetric (i : Fin 3) : MetricSpace (Space (idxL i) ⊕ Space (idxR i)) where
  dist x y := matSum i (lower x) (lower y)
  dist_self x := by exact_mod_cast sum_self i (lower x)
  dist_comm x y := by exact_mod_cast sum_comm i (lower x) (lower y)
  dist_triangle x y z := by exact_mod_cast sum_tri i (lower x) (lower y) (lower z)
  eq_of_dist_eq_zero := by
    intro x y h
    change (matSum i (lower x) (lower y) : ℝ) = 0 at h
    by_contra hn
    have hh := sum_pos i (lower x) (lower y) (fun e => hn (lower_inj i e))
    have hp : (1 : ℝ) ≤ (matSum i (lower x) (lower y) : ℝ) := by exact_mod_cast hh
    linarith

theorem pair_bound (i : Fin 3) : dist (point (idxL i)) (point (idxR i)) ≤ 1 := by
  letI := pairMetric i
  let l : Space (idxL i) → Space (idxL i) ⊕ Space (idxR i) := Sum.inl
  let r : Space (idxR i) → Space (idxL i) ⊕ Space (idxR i) := Sum.inr
  have hcross (x : Four) : dist (l ⟨x⟩) (r ⟨relabel i x⟩) = 1 := by
    change (cross i x (relabel i x) : ℝ) = 1
    exact_mod_cast cross_one i x
  have hl : Isometry l := isometry_iff_dist_eq.mpr (fun _ _ => rfl)
  have hr : Isometry r := isometry_iff_dist_eq.mpr (fun _ _ => rfl)
  refine (ghDist_le_hausdorffDist hl hr).trans ?_
  apply hausdorffDist_le_of_mem_dist (by norm_num)
  · rintro _ ⟨⟨x⟩, rfl⟩
    exact ⟨r ⟨relabel i x⟩, Set.mem_range_self _, (hcross x).le⟩
  · rintro _ ⟨⟨y⟩, rfl⟩
    refine ⟨l ⟨relabel i y⟩, Set.mem_range_self _, ?_⟩
    rw [dist_comm]
    simpa only [relabel_inv] using (hcross (relabel i y)).le

set_option maxHeartbeats 2000000 in
theorem rigid_cert : ∀ (i : Fin 3) (a b c d : Four),
    (∀ x y : Four, |mat (idxL i) x y - mat (idxR i) (![a,b,c,d] x) (![a,b,c,d] y)| ≤ 2) →
    ∀ x : Four, ![a,b,c,d] x = relabel i x := by decide

theorem rigid {Z : Type} [MetricSpace Z] (i : Fin 3)
    (l : Space (idxL i) → Z) (r : Space (idxR i) → Z)
    (hl : Isometry l) (hr : Isometry r)
    (h : hausdorffDist (Set.range l) (Set.range r) ≤ 1) :
    ∀ x : Four, dist (l ⟨x⟩) (r ⟨relabel i x⟩) < (11 / 10 : ℝ) := by
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (Set.range_nonempty l) (Set.range_nonempty r)
    (isCompact_range hl.continuous).isBounded (isCompact_range hr.continuous).isBounded
  have hmatch (x : Four) : ∃ y : Four, dist (l ⟨x⟩) (r ⟨y⟩) < (11 / 10 : ℝ) := by
    obtain ⟨_, ⟨⟨y⟩, rfl⟩, hy⟩ := exists_dist_lt_of_hausdorffDist_lt
      (Set.mem_range_self (⟨x⟩ : Space (idxL i)))
      (h.trans_lt (by norm_num : (1 : ℝ) < 11 / 10)) hfin
    exact ⟨y, hy⟩
  choose g hg using hmatch
  have hdist (x y : Four) : |mat (idxL i) x y - mat (idxR i) (g x) (g y)| ≤ 2 := by
    let A := mat (idxL i) x y
    let B := mat (idxR i) (g x) (g y)
    have hA : (A : ℝ) = dist (l ⟨x⟩) (l ⟨y⟩) := (hl.dist_eq _ _).symm
    have hB : (B : ℝ) = dist (r ⟨g x⟩) (r ⟨g y⟩) := (hr.dist_eq _ _).symm
    have hx := hg x
    have hy := hg y
    have hAB : (A : ℝ) - (B : ℝ) < 3 := by
      rw [hA, hB]
      have h₁ := dist_triangle (l ⟨x⟩) (r ⟨g x⟩) (l ⟨y⟩)
      have h₂ := dist_triangle (r ⟨g x⟩) (r ⟨g y⟩) (l ⟨y⟩)
      rw [dist_comm (r ⟨g y⟩) (l ⟨y⟩)] at h₂
      linarith
    have hBA : (B : ℝ) - (A : ℝ) < 3 := by
      rw [hA, hB]
      have h₁ := dist_triangle (r ⟨g x⟩) (l ⟨x⟩) (r ⟨g y⟩)
      have h₂ := dist_triangle (l ⟨x⟩) (l ⟨y⟩) (r ⟨g y⟩)
      rw [dist_comm (r ⟨g x⟩) (l ⟨x⟩)] at h₁
      linarith
    have hAB' : A - B < 3 := by exact_mod_cast hAB
    have hBA' : B - A < 3 := by exact_mod_cast hBA
    change |A - B| ≤ 2
    apply abs_le.mpr
    omega
  have hgvec : g = ![g 0, g 1, g 2, g 3] := by
    funext x
    fin_cases x <;> rfl
  have heq := rigid_cert i (g 0) (g 1) (g 2) (g 3) (by rw [← hgvec]; exact hdist)
  intro x
  simpa only [← heq x, ← hgvec] using hg x

theorem no_three {Z : Type} [MetricSpace Z] (f : (i : Fin 3) → Space i → Z)
    (hf : ∀ i, Isometry (f i))
    (hd : ∀ i j, hausdorffDist (Set.range (f i)) (Set.range (f j)) ≤ dist (point i) (point j)) : False := by
  have h (i : Fin 3) := rigid i _ _ (hf (idxL i)) (hf (idxR i)) ((hd _ _).trans (pair_bound i))
  have h01 : dist (f 0 ⟨2⟩) (f 1 ⟨2⟩) < (11 / 10 : ℝ) := h 0 2
  have h12 : dist (f 1 ⟨2⟩) (f 2 ⟨2⟩) < (11 / 10 : ℝ) := h 1 2
  have h02 : dist (f 0 ⟨3⟩) (f 2 ⟨2⟩) < (11 / 10 : ℝ) := h 2 3
  have h₁ := dist_triangle (f 0 ⟨2⟩) (f 1 ⟨2⟩) (f 0 ⟨3⟩)
  have h₂ := dist_triangle (f 1 ⟨2⟩) (f 2 ⟨2⟩) (f 0 ⟨3⟩)
  rw [dist_comm (f 2 ⟨2⟩) (f 0 ⟨3⟩)] at h₂
  have h₃ : dist (f 0 ⟨2⟩) (f 0 ⟨3⟩) = (40 : ℝ) := by
    rw [(hf 0).dist_eq]
    change (mat 0 2 3 : ℝ) = 40
    exact_mod_cast (show mat 0 2 3 = 40 by decide)
  linarith

theorem no_realization {I : Type} {X : I → GHSpace} (j : Fin 3 → I)
    (hj : ∀ i, point i = X (j i)) {Z : Type} [MetricSpace Z]
    (f : (n : I) → (X n).Rep → Z) (hf : ∀ n, Isometry (f n))
    (hd : ∀ n m, hausdorffDist (Set.range (f n)) (Set.range (f m)) = dist (X n) (X m)) : False := by
  have he (i : Fin 3) : Nonempty (Space i ≃ᵢ (X (j i)).Rep) :=
    toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp ((hj i).trans (GHSpace.toGHSpace_rep _).symm)
  let e (i : Fin 3) := Classical.choice (he i)
  let g (i : Fin 3) : Space i → Z := f (j i) ∘ e i
  have hrg (i : Fin 3) : Set.range (g i) = Set.range (f (j i)) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e i x, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := (e i).surjective y
      exact ⟨x, rfl⟩
  refine no_three g (fun i => (hf (j i)).comp (e i).isometry) ?_
  intro i k
  rw [hrg, hrg, hd, hj, hj]

def stage (n : ℕ) : Fin 3 := if h : n < 3 then ⟨n, h⟩ else 0

end OMA.GHCounter

open OMA.GHCounter Filter GromovHausdorff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406482.main) := by
  rintro (hs | hf)
  · let X (n : ℕ) := point (stage n)
    have ht : Tendsto X atTop (nhds (point 0)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
      change point 0 = point (stage n)
      rw [stage, dif_neg (not_lt.mpr hn)]
    obtain ⟨Z, m, f, hi, hd⟩ := hs X (point 0) ht
    letI : MetricSpace Z := m
    refine no_realization Fin.val (fun i => ?_) f hi hd
    change point i = point (stage i.val)
    rw [stage, dif_pos i.isLt]
  · obtain ⟨Z, m, f, hi, hd⟩ := hf 3 point
    letI : MetricSpace Z := m
    exact no_realization id (fun _ => rfl) f hi hd