import OMAStatements.S_mo_324516

open OMA.S_mo_324516 MvPolynomial
open scoped BigOperators nonZeroDivisors
namespace OMA.Subdivision

abbrev src {n : ℕ} (e : Edge n) := e.val.1
abbrev dst {n : ℕ} (e : Edge n) := e.val.2

lemma edge_lt {n : ℕ} (e : Edge n) : (src e).val < (dst e).val := e.property

lemma edge_ne {n : ℕ} (e : Edge n) : src e ≠ dst e := by
  intro h
  have hh := edge_lt e
  rw [h] at hh
  exact lt_irrefl _ hh

def Forkless {n : ℕ} (d : Edge n → ℕ) : Prop :=
  ∀ e f, src e = src f → d e ≠ 0 → d f ≠ 0 → e = f

abbrev Exps (n : ℕ) := Edge n →₀ ℕ
abbrev Normal (n : ℕ) := {d : Exps n // Forkless d}
abbrev Q (K : Type*) [CommRing K] (n : ℕ) (β α : K) := XRing K n ⧸ subdivisionIdeal K n β α

lemma q_smul {K : Type*} [CommRing K] {n : ℕ} (β α a : K) (x : Q K n β α) :
    a • x = Ideal.Quotient.mk (subdivisionIdeal K n β α) (C a) * x :=
  Algebra.smul_def a x

lemma mk_monomial {K : Type*} [CommRing K] {n : ℕ} (β α a : K) (d : Exps n) :
    Ideal.Quotient.mk (subdivisionIdeal K n β α) (monomial d a) =
      a • Ideal.Quotient.mk (subdivisionIdeal K n β α) (monomial d 1) := by
  rw [q_smul, ← map_mul, C_mul_monomial, mul_one]

lemma ordered_fork {n : ℕ} {d : Edge n → ℕ} (h : ¬ Forkless d) :
    ∃ (i j k : Index n) (hij : i.val < j.val) (hjk : j.val < k.val),
      d ⟨(i,j),hij⟩ ≠ 0 ∧ d ⟨(i,k),hij.trans hjk⟩ ≠ 0 := by
  classical
  unfold Forkless at h
  push Not at h
  obtain ⟨⟨⟨i,j⟩,hij⟩,⟨⟨i',k⟩,hik⟩,hi,he,hf,hn⟩ := h
  change i = i' at hi
  subst i'
  have hjk : j.val ≠ k.val := by
    intro h
    have := Subtype.ext (p := fun t : ℕ => 1 ≤ t ∧ t ≤ n) h
    subst k
    exact hn rfl
  rcases lt_or_gt_of_ne hjk with h | h
  · exact ⟨i,j,k,hij,h,he,hf⟩
  · exact ⟨i,k,j,hik,h,hf,he⟩

noncomputable def qm {K : Type*} [CommRing K] {n : ℕ} (β α : K) (d : Exps n) : Q K n β α :=
  Ideal.Quotient.mk _ (monomial d 1)

lemma qm_add {K : Type*} [CommRing K] {n : ℕ} (β α : K) (d e : Exps n) :
    qm β α (d+e) = qm β α d * qm β α e := by
  unfold qm
  rw [← map_mul, monomial_mul, one_mul]

lemma qm_single {K : Type*} [CommRing K] {n : ℕ} (β α : K) (e : Edge n) :
    qm β α (Finsupp.single e 1) = Ideal.Quotient.mk _ (X e) := rfl

lemma qm_rel {K : Type*} [CommRing K] {n : ℕ} (β α : K) (i j k : Index n)
    (hij : i.val < j.val) (hjk : j.val < k.val) :
    qm β α (Finsupp.single ⟨(i,j),hij⟩ 1) * qm β α (Finsupp.single ⟨(i,k),hij.trans hjk⟩ 1) =
    qm β α (Finsupp.single ⟨(i,j),hij⟩ 1) * qm β α (Finsupp.single ⟨(j,k),hjk⟩ 1) -
    qm β α (Finsupp.single ⟨(i,k),hij.trans hjk⟩ 1) * qm β α (Finsupp.single ⟨(j,k),hjk⟩ 1) -
    β • qm β α (Finsupp.single ⟨(i,k),hij.trans hjk⟩ 1) - α • (1 : Q K n β α) := by
  let I := subdivisionIdeal K n β α
  let p : XRing K n := X ⟨(i,j),hij⟩ * X ⟨(j,k),hjk⟩ -
    X ⟨(i,k),hij.trans hjk⟩ * (X ⟨(i,j),hij⟩ + X ⟨(j,k),hjk⟩ + C β) - C α
  have hp : p ∈ I := Ideal.subset_span ⟨i,j,k,hij,hjk,rfl⟩
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr hp
  simp only [p, map_sub, map_mul, map_add] at h
  simp only [qm_single, q_smul, mul_one]
  linear_combination -h

lemma split_exps {n : ℕ} {d : Exps n} {e f : Edge n} (hne : e ≠ f)
    (he : d e ≠ 0) (hf : d f ≠ 0) : ∃ r : Exps n,
    d = r + Finsupp.single e 1 + Finsupp.single f 1 := by
  classical
  refine ⟨d - Finsupp.single e 1 - Finsupp.single f 1, ?_⟩
  ext g
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases hge : e = g <;> by_cases hgf : f = g
  · exact (hne (hge.trans hgf.symm)).elim
  · subst g
    simp [hne.symm]; omega
  · subst g
    simp [hne]; omega
  · simp [hge, hgf]

set_option maxHeartbeats 600000 in
lemma spans {K : Type*} [CommRing K] {n : ℕ} (β α : K) (x : Q K n β α) :
    x ∈ Submodule.span K (Set.range (fun d : Normal n => qm β α d.val)) := by
  classical
  let P : Submodule K (Q K n β α) := Submodule.span K (Set.range (fun d : Normal n => qm β α d.val))
  let w : Edge n → ℕ := fun f => n + 1 - (src f).val
  have hm (d : Exps n) : qm β α d ∈ P := by
    induction d using (measure (Finsupp.weight w : Exps n → ℕ)).wf.induction with
    | h d ih =>
      by_cases hF : Forkless d
      · exact Submodule.subset_span ⟨⟨d,hF⟩,rfl⟩
      obtain ⟨i,j,k,hij,hjk,he,hf⟩ := ordered_fork hF
      let e : Edge n := ⟨(i,j),hij⟩
      let f : Edge n := ⟨(i,k),hij.trans hjk⟩
      let g : Edge n := ⟨(j,k),hjk⟩
      have hn : e ≠ f := by
        intro h
        have h' : j.val = k.val := congrArg (fun a : Edge n => (dst a).val) h
        omega
      obtain ⟨r,hr⟩ := split_exps hn he hf
      let E : Exps n := Finsupp.single e 1
      let F : Exps n := Finsupp.single f 1
      let G : Exps n := Finsupp.single g 1
      change d = r + E + F at hr
      have hw : w e = w f ∧ w g < w e ∧ 0 < w e := by
        change n + 1 - i.val = n + 1 - i.val ∧ n + 1 - j.val < n + 1 - i.val ∧ 0 < n + 1 - i.val
        have := i.property.2
        have := j.property.2
        omega
      have hlt (a : Exps n) (h : Finsupp.weight w a < Finsupp.weight w d) : qm β α a ∈ P := ih a h
      have h₁ : qm β α (r+E+G) ∈ P := by
        apply hlt
        rw [hr]
        simp only [map_add, E, F, G, Finsupp.weight_single, one_smul]
        omega
      have h₂ : qm β α (r+F+G) ∈ P := by
        apply hlt
        rw [hr]
        simp only [map_add, E, F, G, Finsupp.weight_single, one_smul]
        omega
      have h₃ : qm β α (r+F) ∈ P := by
        apply hlt
        rw [hr]
        simp only [map_add, E, F, Finsupp.weight_single, one_smul]
        omega
      have h₄ : qm β α r ∈ P := by
        apply hlt
        rw [hr]
        simp only [map_add, E, F, Finsupp.weight_single, one_smul]
        omega
      have hEq : qm β α d = qm β α (r+E+G) - qm β α (r+F+G) -
          β • qm β α (r+F) - α • qm β α r := by
        rw [hr]
        simp only [qm_add, q_smul]
        have hrel := qm_rel β α i j k hij hjk
        change qm β α E * qm β α F = qm β α E * qm β α G - qm β α F * qm β α G -
          β • qm β α F - α • (1 : Q K n β α) at hrel
        simp only [q_smul, mul_one] at hrel
        linear_combination qm β α r * hrel
      rw [hEq]
      exact P.sub_mem (P.sub_mem (P.sub_mem h₁ h₂) (P.smul_mem β h₃)) (P.smul_mem α h₄)
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk _ p ∈ P
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [mk_monomial]
    exact P.smul_mem a (hm d)
  | add p q hp hq =>
    rw [map_add]
    exact P.add_mem hp hq

lemma get_sum {R M ι : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    (v : ι → M) {x : M} (h : x ∈ Submodule.span R (Set.range v)) :
    ∃ c : ι →₀ R, (∑ i ∈ c.support, c i • v i) = x := by
  rw [← Finsupp.range_linearCombination R] at h
  obtain ⟨c,hc⟩ := h
  exact ⟨c,hc⟩

noncomputable def splitVar {K : Type*} [CommRing K] {σ : Type*} (i : σ) :
    MvPolynomial σ K →+* Polynomial (MvPolynomial σ K) := by
  classical
  exact eval₂Hom (Polynomial.C.comp C) (fun j => if j = i then Polynomial.X else Polynomial.C (X j))

lemma splitVar_X {K : Type*} [CommRing K] {σ : Type*} (i : σ) :
    splitVar (K := K) i (X i) = Polynomial.X := by
  classical
  simp [splitVar]

lemma splitVar_X_other {K : Type*} [CommRing K] {σ : Type*} {i j : σ} (h : j ≠ i) :
    splitVar (K := K) i (X j) = Polynomial.C (X j) := by
  classical
  simp [splitVar, h]

lemma splitVar_C {K : Type*} [CommRing K] {σ : Type*} (i : σ) (a : K) :
    splitVar i (C a) = Polynomial.C (C a) := by simp [splitVar]

lemma splitVar_injective {K : Type*} [CommRing K] {σ : Type*} (i : σ) :
    Function.Injective (splitVar (K := K) i) := by
  classical
  apply Function.LeftInverse.injective (g := Polynomial.evalRingHom (X i))
  have hh : (Polynomial.evalRingHom (X (R := K) i)).comp (splitVar i) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [splitVar_C]
    · intro j
      by_cases h : j = i
      · subst j
        simp [splitVar_X]
      · simp [splitVar_X_other h]
  intro f
  exact DFunLike.congr_fun hh f

lemma diff_regular {K : Type*} [CommRing K] {σ : Type*} {i j : σ} (h : i ≠ j) :
    (X i - X j : MvPolynomial σ K) ∈ nonZeroDivisors _ := by
  apply mem_nonZeroDivisors_of_injective (splitVar_injective i)
  rw [map_sub, splitVar_X, splitVar_X_other h.symm]
  exact (Polynomial.monic_X_sub_C _).mem_nonZeroDivisors

lemma quad_regular {K : Type*} [CommRing K] {σ : Type*} (i : σ) (β α : K) :
    (X i * X i + C β * X i + C α : MvPolynomial σ K) ∈ nonZeroDivisors _ := by
  apply mem_nonZeroDivisors_of_injective (splitVar_injective i)
  simp only [map_add, map_mul, splitVar_X, splitVar_C]
  rw [← pow_two, add_assoc]
  apply Polynomial.Monic.mem_nonZeroDivisors
  apply Polynomial.monic_X_pow_add
  apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
  apply max_lt
  · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by norm_num)
  · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)

noncomputable def num {K : Type*} [CommRing K] {n : ℕ} (β α : K) (e : Edge n) : SRing K n :=
  X (src e) * X (dst e) + C β * X (dst e) + C α

lemma den_regular {K : Type*} [CommRing K] {n : ℕ} (e : Edge n) :
    difference K e ∈ nonZeroDivisors _ := diff_regular (edge_ne e)

noncomputable def factor {K : Type*} [CommRing K] {n : ℕ} (β α : K)
    (e : Edge n) (m r : ℕ) : SRing K n := num β α e ^ r * difference K e ^ (m-r)

lemma prod_regular {R ι : Type*} [CommRing R] {s : Finset ι} {f : ι → R}
    (h : ∀ i ∈ s, f i ∈ nonZeroDivisors R) : (∏ i ∈ s, f i) ∈ nonZeroDivisors R :=
  (nonZeroDivisors R).prod_mem h

noncomputable def mergeVar {K : Type*} [CommRing K] {σ : Type*} (i j : σ) :
    MvPolynomial σ K →+* MvPolynomial σ K := by
  classical
  exact eval₂Hom C (fun z => X (if z = i then j else z))

lemma mergeVar_X_same {K : Type*} [CommRing K] {σ : Type*} (i j : σ) :
    mergeVar (K := K) i j (X i) = X j := by
  classical
  simp [mergeVar]

lemma mergeVar_X_other {K : Type*} [CommRing K] {σ : Type*} {i j z : σ} (h : z ≠ i) :
    mergeVar (K := K) i j (X z) = X z := by
  classical
  simp [mergeVar, h]

lemma mergeVar_C {K : Type*} [CommRing K] {σ : Type*} (i j : σ) (a : K) :
    mergeVar i j (C a) = C a := by simp [mergeVar]

lemma factor_normalize {K : Type*} [CommRing K] {n : ℕ} (β α : K) (e : Edge n)
    {m k r : ℕ} (hr : r ≤ k) (hk : k ≤ m) :
    factor β α e m r = difference K e ^ (m-k) * factor β α e k r := by
  unfold factor
  rw [mul_left_comm, ← pow_add]
  congr 2
  omega

set_option maxHeartbeats 1200000 in
lemma cleared_independent {K : Type*} [CommRing K] {n : ℕ} (β α : K)
    {ι : Type*} (d : ι → Edge n → ℕ) (c : ι → K)
    (s : Finset (Edge n)) (T : Finset ι) (M : Edge n → ℕ)
    (hN : T.Nonempty) (hc : ∀ u ∈ T, c u ≠ 0)
    (hF : ∀ u ∈ T, Forkless (d u))
    (hI : ∀ u ∈ T, ∀ v ∈ T, (∀ e ∈ s, d u e = d v e) → u = v)
    (hM : ∀ u ∈ T, ∀ e ∈ s, d u e ≤ M e) :
    (∑ u ∈ T, C (c u) * ∏ e ∈ s, factor β α e (M e) (d u e)) ≠ 0 := by
  classical
  induction s using Finset.strongInduction generalizing T M with
  | H s ih =>
    intro h
    by_cases hs : s.Nonempty
    swap
    · have hs' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      obtain ⟨u, hu⟩ := hN
      have hT : T = {u} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hu, fun v hv => hI v hv u hu (by simp [hs'])⟩
      have hz : (C (c u) : SRing K n) = 0 := by simpa [hs', hT] using h
      exact hc u hu (by simpa using hz)
    obtain ⟨e, he, hmin⟩ := Finset.exists_min_image s (fun f => (src f).val) hs
    let m : Edge n → ℕ := fun f => T.sup fun u => d u f
    have hm₁ (u) (hu : u ∈ T) (f) : d u f ≤ m f := Finset.le_sup (f := fun u => d u f) hu
    have hm₂ (f) (hf : f ∈ s) : m f ≤ M f := Finset.sup_le fun u hu => hM u hu f hf
    have h' : (∑ u ∈ T, C (c u) * ∏ f ∈ s, factor β α f (m f) (d u f)) = 0 := by
      let P : SRing K n := ∏ f ∈ s, difference K f ^ (M f - m f)
      have hP : P ∈ nonZeroDivisors _ := prod_regular fun f _ => pow_mem (den_regular f) _
      apply (mul_right_mem_nonZeroDivisors_eq_zero_iff hP).mp
      rw [Finset.sum_mul, ← h]
      apply Finset.sum_congr rfl
      intro u hu
      rw [mul_assoc, mul_comm _ P]
      congr 1
      dsimp only [P]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun f hf => (factor_normalize β α f (hm₁ u hu f) (hm₂ f hf)).symm
    by_cases hm : m e = 0
    · let s' := s.erase e
      have hm0 (u) (hu : u ∈ T) : d u e = 0 := by have := hm₁ u hu e; omega
      refine (ih s' (Finset.erase_ssubset he) T m hN hc hF ?_ (fun u hu f _ => hm₁ u hu f)) ?_
      · intro u hu v hv hEq
        apply hI u hu v hv
        intro f hf
        by_cases hfe : f = e
        · subst f
          rw [hm0 u hu, hm0 v hv]
        · exact hEq f (Finset.mem_erase.mpr ⟨hfe,hf⟩)
      · rw [← h']
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.prod_erase s (f := fun f => factor β α f (m f) (d u f)) (a := e) (by simp [factor, hm, hm0 u hu])]
    let i := src e
    let j := dst e
    let g := mergeVar (K := K) i j
    let T' := T.filter fun u => d u e = m e
    let V := s.filter fun f => src f = i
    let W := s.filter fun f => ¬ src f = i
    have heV : e ∈ V := Finset.mem_filter.mpr ⟨he,rfl⟩
    have hT' : T'.Nonempty := by
      obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup T hN (fun u => d u e)
      exact ⟨u, Finset.mem_filter.mpr ⟨hu,hmax.symm⟩⟩
    have hji : j ≠ i := (edge_ne e).symm
    have hD : g (difference K e) = 0 := by
      change g (X i - X j) = 0
      simp only [g, map_sub, mergeVar_X_same, mergeVar_X_other hji, sub_self]
    have hQ : g (num β α e) = X j * X j + C β * X j + C α := by
      change g (X i * X j + C β * X j + C α) = _
      simp only [g, map_add, map_mul, mergeVar_C, mergeVar_X_same, mergeVar_X_other hji]
    have hV (f) (hf : f ∈ V.erase e) : g (difference K f) ∈ nonZeroDivisors _ := by
      obtain ⟨hne, hf⟩ := Finset.mem_erase.mp hf
      have hi : src f = i := (Finset.mem_filter.mp hf).2
      have hj : dst f ≠ j := by
        intro hj
        exact hne (Subtype.ext (Prod.ext hi hj))
      have hni : dst f ≠ i := hi ▸ (edge_ne f).symm
      change g (X (src f) - X (dst f)) ∈ _
      simpa only [g, map_sub, hi, mergeVar_X_same, mergeVar_X_other hni] using
        (diff_regular (K := K) (σ := Index n) hj.symm)
    have hW (f) (hf : f ∈ W) (u : ι) :
        g (factor β α f (m f) (d u f)) = factor β α f (m f) (d u f) := by
      obtain ⟨hf, hi⟩ := Finset.mem_filter.mp hf
      have hj : dst f ≠ i := by
        intro hj
        have h₁ := hmin f hf
        have h₂ := edge_lt f
        have h₃ := congrArg Subtype.val hj
        change (dst f).val = (src e).val at h₃
        omega
      simp only [g, factor, difference, num, map_add, map_mul, map_sub, map_pow,
        mergeVar_C, mergeVar_X_other hi, mergeVar_X_other hj]
    have hmV (u) (hu : u ∈ T') (f) (hf : f ∈ V.erase e) : d u f = 0 := by
      obtain ⟨huT, hEq⟩ := Finset.mem_filter.mp hu
      obtain ⟨hne, hf⟩ := Finset.mem_erase.mp hf
      have hs := (Finset.mem_filter.mp hf).2
      by_contra hn
      exact hne (hF u huT f e hs hn (hEq ▸ hm))
    let P : SRing K n := (X j * X j + C β * X j + C α) ^ m e *
      ∏ f ∈ V.erase e, g (difference K f) ^ m f
    have hP : P ∈ nonZeroDivisors _ :=
      mul_mem (pow_mem (quad_regular j β α) _) (prod_regular fun f hf => pow_mem (hV f hf) _)
    have hsum : (∑ u ∈ T', C (c u) * ∏ f ∈ W, factor β α f (m f) (d u f)) = 0 := by
      apply (mul_right_mem_nonZeroDivisors_eq_zero_iff hP).mp
      rw [Finset.sum_mul]
      have hg := congrArg g h'
      simp only [map_sum, map_mul, map_prod, map_zero, g, mergeVar_C] at hg
      change (∑ u ∈ T, C (c u) * ∏ f ∈ s, g (factor β α f (m f) (d u f))) = 0 at hg
      rw [← hg]
      rw [show T' = T.filter (fun u => d u e = m e) from rfl, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro u hu
      rw [← Finset.prod_filter_mul_prod_filter_not s (fun f => src f = i)]
      change _ = C (c u) * ((∏ f ∈ V, _) * (∏ f ∈ W, _))
      rw [← Finset.mul_prod_erase V _ heV]
      by_cases hx : d u e = m e
      · have hut : u ∈ T' := Finset.mem_filter.mpr ⟨hu,hx⟩
        have hv : (∏ f ∈ V.erase e, g (factor β α f (m f) (d u f))) =
            ∏ f ∈ V.erase e, g (difference K f) ^ m f := by
          apply Finset.prod_congr rfl
          intro f hf
          simp [factor, hmV u hut f hf]
        rw [if_pos hx, hv]
        have heq : g (factor β α e (m e) (d u e)) = (X j * X j + C β * X j + C α) ^ m e := by
          simp [factor, hx, hQ]
        rw [heq, Finset.prod_congr rfl (fun f hf => hW f hf u)]
        dsimp only [P]
        ring
      · rw [if_neg hx]
        have hpos : 0 < m e - d u e := by have := hm₁ u hu e; omega
        simp [factor, hD, zero_pow (Nat.ne_of_gt hpos)]
    have hWs : W ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => by
      have : e ∈ W := heq ▸ he
      exact (Finset.mem_filter.mp this).2 rfl⟩
    refine (ih W hWs T' m hT' ?_ ?_ ?_ ?_) hsum
    · intro u hu
      exact hc u (Finset.mem_filter.mp hu).1
    · intro u hu
      exact hF u (Finset.mem_filter.mp hu).1
    · intro u hu v hv hEq
      apply hI u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1
      intro f hf
      by_cases hi : src f = i
      · by_cases hfe : f = e
        · subst f
          exact (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
        · have hfv : f ∈ V.erase e := Finset.mem_erase.mpr ⟨hfe,Finset.mem_filter.mpr ⟨hf,hi⟩⟩
          rw [hmV u hu f hfv, hmV v hv f hfv]
      · exact hEq f (Finset.mem_filter.mpr ⟨hf,hi⟩)
    · intro u hu f _
      exact hm₁ u (Finset.mem_filter.mp hu).1 f

abbrev L (K : Type*) [CommRing K] (n : ℕ) := Localization (differenceSubmonoid K n)

noncomputable abbrev locMap (K : Type*) [CommRing K] (n : ℕ) : SRing K n →+* L K n := algebraMap _ _

lemma locMap_inj (K : Type*) [CommRing K] (n : ℕ) : Function.Injective (locMap K n) := by
  apply IsLocalization.injective (M := differenceSubmonoid K n) (L K n)
  rw [differenceSubmonoid, Submonoid.closure_le]
  rintro _ ⟨e,rfl⟩
  exact den_regular e

lemma den_mem (K : Type*) [CommRing K] {n : ℕ} (e : Edge n) :
    difference K e ∈ differenceSubmonoid K n :=
  Submonoid.subset_closure (Set.mem_range_self e)

lemma image_mul {K : Type*} [CommRing K] {n : ℕ} (β α : K) (e : Edge n) :
    generatorImage K β α e * locMap K n (difference K e) = locMap K n (num β α e) := by
  unfold generatorImage
  rw [Localization.mk_eq_mk'_apply]
  exact IsLocalization.mk'_spec (L K n) (num β α e) ⟨difference K e, den_mem K e⟩

lemma identity {R : Type*} [CommRing R] (u v w b a x y z : R)
    (hx : x * (u-v) = u*v+b*v+a) (hy : y * (v-w) = v*w+b*w+a)
    (hz : z * (u-w) = u*w+b*w+a) :
    (x*y-z*(x+y+b)-a) * ((u-v)*(v-w)*(u-w)) = 0 := by
  calc
    _ = (x*(u-v))*(y*(v-w))*(u-w) -
        (z*(u-w))*((x*(u-v))*(v-w)+(y*(v-w))*(u-v)+b*(u-v)*(v-w)) -
        a*((u-v)*(v-w)*(u-w)) := by ring
    _ = 0 := by rw [hx, hy, hz]; ring

lemma image_rel {K : Type*} [CommRing K] {n : ℕ} (β α : K) (i j k : Index n)
    (hij : i.val < j.val) (hjk : j.val < k.val) :
    generatorImage K β α ⟨(i,j),hij⟩ * generatorImage K β α ⟨(j,k),hjk⟩ -
    generatorImage K β α ⟨(i,k),hij.trans hjk⟩ *
      (generatorImage K β α ⟨(i,j),hij⟩ + generatorImage K β α ⟨(j,k),hjk⟩ + locMap K n (C β)) -
      locMap K n (C α) = 0 := by
  let f := locMap K n
  have U (e : Edge n) : IsUnit (f (difference K e)) :=
    IsLocalization.map_units (L K n) (⟨difference K e, den_mem K e⟩ : differenceSubmonoid K n)
  have hh (e : Edge n) := image_mul β α e
  simp only [difference, num, map_sub, map_add, map_mul] at U hh
  apply (mul_right_mem_nonZeroDivisors_eq_zero_iff
    ((U ⟨(i,j),hij⟩).mul (U ⟨(j,k),hjk⟩) |>.mul (U ⟨(i,k),hij.trans hjk⟩)).mem_nonZeroDivisors).mp
  exact identity (f (X i)) (f (X j)) (f (X k)) (f (C β)) (f (C α)) _ _ _
    (hh ⟨(i,j),hij⟩) (hh ⟨(j,k),hjk⟩) (hh ⟨(i,k),hij.trans hjk⟩)

noncomputable def ev {K : Type*} [CommRing K] {n : ℕ} (β α : K) : XRing K n →+* L K n :=
  eval₂Hom ((locMap K n).comp C) (generatorImage K β α)

lemma ev_X {K : Type*} [CommRing K] {n : ℕ} (β α : K) (e : Edge n) :
    ev β α (X e) = generatorImage K β α e := by simp [ev]

lemma ev_C {K : Type*} [CommRing K] {n : ℕ} (β α a : K) :
    ev (n := n) β α (C a) = locMap K n (C a) := by simp [ev]

lemma ev_clear {K : Type*} [CommRing K] {n : ℕ} (β α a : K)
    (s : Finset (Edge n)) (d : Exps n) (M : Edge n → ℕ)
    (hd : d.support ⊆ s) (hm : ∀ e ∈ s, d e ≤ M e) :
    ev β α (monomial d a) * locMap K n (∏ e ∈ s, difference K e ^ M e) =
      locMap K n (C a * ∏ e ∈ s, factor β α e (M e) (d e)) := by
  classical
  have hm' : (monomial d a : XRing K n) = C a * ∏ e ∈ s, X e ^ d e := by
    rw [monomial_eq]
    congr 1
    exact Finset.prod_subset hd fun e _ he => by simp [Finsupp.notMem_support_iff.mp he]
  rw [hm']
  simp only [map_mul, ev_C, map_prod, map_pow, ev_X, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro e he
  unfold factor
  simp only [map_mul, map_pow]
  rw [← image_mul β α e, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le (hm e he)]

end OMA.Subdivision

open OMA.Subdivision

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_324516.main := by
  classical
  intro K _ β α n hn
  letI : Algebra K (L K n) := ((locMap K n).comp C).toAlgebra
  let I := subdivisionIdeal K n β α
  let f : XRing K n →ₐ[K] L K n := aeval (generatorImage K β α)
  have hf : f.toRingHom = ev β α := rfl
  have hker : I ≤ RingHom.ker f.toRingHom := by
    rw [hf]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,j,k,hij,hjk,rfl⟩
    change ev β α _ = 0
    simpa only [map_sub, map_mul, map_add, ev_X, ev_C] using image_rel β α i j k hij hjk
  let A : Q K n β α →ₐ[K] L K n := Ideal.Quotient.liftₐ I f hker
  have hmk (p : XRing K n) : A (Ideal.Quotient.mk I p) = ev β α p := rfl
  refine ⟨A, fun e => (hmk (X e)).trans (ev_X β α e), ?_⟩
  intro x y hxy
  apply sub_eq_zero.mp
  have h0 : A (x-y) = 0 := by rw [map_sub, hxy, sub_self]
  obtain ⟨c,hc⟩ := get_sum _ (spans β α (x-y))
  by_contra hz
  have hN : c.support.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    apply hz
    simpa only [h, Finset.sum_empty] using hc.symm
  let T := c.support
  let s := T.biUnion fun u => u.val.support
  let M : Edge n → ℕ := fun e => T.sup fun u => u.val e
  have hS (u : Normal n) (hu : u ∈ T) : u.val.support ⊆ s := by
    intro e he
    exact Finset.mem_biUnion.mpr ⟨u,hu,he⟩
  have hM (u : Normal n) (hu : u ∈ T) (e : Edge n) (_ : e ∈ s) : u.val e ≤ M e :=
    Finset.le_sup (f := fun u : Normal n => u.val e) hu
  have heval : (∑ u ∈ T, ev β α (monomial u.val (c u))) = 0 := by
    rw [← h0, ← hc, map_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [← hmk, mk_monomial]
    rfl
  have hclear : (∑ u ∈ T, C (c u) * ∏ e ∈ s, factor β α e (M e) (u.val e)) = 0 := by
    apply locMap_inj K n
    rw [map_sum, map_zero]
    calc
      _ = (∑ u ∈ T, ev β α (monomial u.val (c u))) *
          locMap K n (∏ e ∈ s, difference K e ^ M e) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun u hu => (ev_clear β α (c u) s u.val M (hS u hu) (hM u hu)).symm
      _ = 0 := by rw [heval, zero_mul]
  refine cleared_independent β α (fun u : Normal n => u.val) c s T M hN
    (fun u hu => Finsupp.mem_support_iff.mp hu) (fun u _ => u.property) ?_ hM hclear
  intro u hu v hv hEq
  apply Subtype.ext
  apply Finsupp.ext
  intro e
  by_cases he : e ∈ s
  · exact hEq e he
  · rw [Finsupp.notMem_support_iff.mp (fun h => he (hS u hu h)),
        Finsupp.notMem_support_iff.mp (fun h => he (hS v hv h))]
