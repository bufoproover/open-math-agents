import OMAStatements.S_mo_391224

open Set MvPolynomial Topology TopologicalSpace
open OMA.S_mo_391224

namespace OMA.Curves391224

variable {K : Type*} [Field K]

def coords {R : Type*} [Semiring R] (p : ℕ) (t : R) : Fin 4 → R :=
  ![t, t ^ (p ^ 3), t ^ (p ^ 3) * t ^ p, t ^ (p ^ 3) * t ^ (p ^ 2)]
def axis {R : Type*} [Zero R] (t : R) : Fin 4 → R := ![t, 0, 0, 0]

lemma span_zeros {n : ℕ} (S : Set (MvPolynomial (Fin n) K)) (v : Fin n → K) :
    v ∈ zeroLocus K (Ideal.span S) ↔ ∀ f ∈ S, eval v f = 0 := by
  constructor
  · intro h f hf
    exact h f (Ideal.subset_span hf)
  · intro h f hf
    exact (Ideal.span_le.mpr (show S ⊆ RingHom.ker (eval v) from h)) hf

lemma eqs (m : ℕ) (v : Fin 4 → K) :
    v ∈ range (coords (m + 1)) ∪ range axis ↔
      v 2 = v 1 * v 0 ^ (m + 1) ∧
      v 3 * v 1 ^ m = v 2 ^ (m + 1) ∧ v 1 ^ (m + 2) = v 3 ^ (m + 1) := by
  have hpow (x : K) : (x ^ (m + 1)) ^ (m + 1) = x ^ ((m + 1) ^ 2) := by
    rw [← pow_mul, pow_two]
  have hcube (x : K) : (x ^ ((m + 1) ^ 2)) ^ (m + 1) = x ^ ((m + 1) ^ 3) := by
    rw [← pow_mul, ← pow_succ]
  constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · simp [coords, mul_pow, hpow, hcube, pow_succ (t ^ ((m + 1) ^ 3)) m,
        pow_succ (t ^ ((m + 1) ^ 3)) (m + 1), mul_assoc, mul_comm]
    · simp [axis]
  · rintro ⟨hz, hw, hy⟩
    by_cases h : v 1 = 0
    · right
      have hz' : v 2 = 0 := by simpa [h] using hz
      have hw' : v 3 = 0 := by simpa [h] using hy.symm
      exact ⟨v 0, by funext i; fin_cases i <;> simp_all [axis]⟩
    · left
      have hw' : v 3 = v 1 * v 0 ^ ((m + 1) ^ 2) := by
        apply mul_right_cancel₀ (pow_ne_zero m h)
        rw [hw, hz, mul_pow, hpow, pow_succ (v 1) m]
        ring
      have hy' : v 1 = v 0 ^ ((m + 1) ^ 3) := by
        apply mul_left_cancel₀ (pow_ne_zero (m + 1) h)
        rw [← pow_succ, hy, hw', mul_pow, hcube]
      refine ⟨v 0, ?_⟩
      funext i
      fin_cases i
      · rfl
      · exact hy'.symm
      · exact (hz.trans (congrArg (· * v 0 ^ (m + 1)) hy')).symm
      · exact (hw'.trans (congrArg (· * v 0 ^ ((m + 1) ^ 2)) hy')).symm

lemma degree_sub {n : ℕ} (f g : MvPolynomial (Fin n) K) (D : ℕ)
    (hf : f.totalDegree ≤ D) (hg : g.totalDegree ≤ D) : (f - g).totalDegree ≤ D := by
  rw [sub_eq_add_neg]
  apply (totalDegree_add _ _).trans
  rw [totalDegree_neg]
  exact max_le hf hg

lemma curve_degree (m : ℕ) :
    definedInDegree (range (coords (R := K) (m + 1)) ∪ range axis) (m + 2) := by
  classical
  let x : MvPolynomial (Fin 4) K := X 0
  let y : MvPolynomial (Fin 4) K := X 1
  let z : MvPolynomial (Fin 4) K := X 2
  let w : MvPolynomial (Fin 4) K := X 3
  refine ⟨{z - y * x ^ (m + 1), w * y ^ m - z ^ (m + 1), y ^ (m + 2) - w ^ (m + 1)}, ?_, ?_⟩
  · intro f hf
    have degpow (i : Fin 4) (a : ℕ) : (X i ^ a : MvPolynomial (Fin 4) K).totalDegree ≤ a := by
      simpa using totalDegree_pow (X i : MvPolynomial (Fin 4) K) a
    have degmul (i j : Fin 4) (a : ℕ) : (X i * X j ^ a : MvPolynomial (Fin 4) K).totalDegree ≤ a + 1 := by
      apply (totalDegree_mul _ _).trans
      simp only [totalDegree_X]
      have := degpow j a
      omega
    simp only [mem_insert_iff, mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact degree_sub _ _ _ (by simp [z]) (degmul 1 0 (m + 1))
    · exact degree_sub _ _ _ ((degmul 3 1 m).trans (by omega)) ((degpow 2 (m + 1)).trans (by omega))
    · exact degree_sub _ _ _ (degpow 1 (m + 2)) ((degpow 3 (m + 1)).trans (by omega))
  · ext v
    rw [span_zeros, eqs]
    simp [x, y, z, w, sub_eq_zero]

lemma eval_param (g : Fin 4 → Polynomial K) (t : K) (f : MvPolynomial (Fin 4) K) :
    (eval₂ Polynomial.C g f).eval t = eval (fun i => (g i).eval t) f := by
  rw [polynomial_eval_eval₂]
  congr 1
  ext a
  simp

lemma eval_coords (p : ℕ) (t : K) :
    (fun i => ((coords p (Polynomial.X : Polynomial K)) i).eval t) = coords p t := by
  funext i
  fin_cases i <;> simp [coords]

lemma eval_axis (t : K) :
    (fun i => ((axis (Polynomial.X : Polynomial K)) i).eval t) = axis t := by
  funext i
  fin_cases i <;> simp [axis]

lemma low_degree [Infinite K] (p : ℕ) (f : MvPolynomial (Fin 4) K)
    (hd : f.totalDegree < p ^ 3) (h : ∀ t : K, eval (coords p t) f = 0) :
    ∀ t : K, eval (axis t) f = 0 := by
  classical
  let T : Polynomial K := Polynomial.X
  have hc : eval₂ Polynomial.C (coords p T) f = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_param, eval_coords, h, Polynomial.eval_zero]
  have ha : eval₂ Polynomial.C (axis T) f = 0 := by
    ext j
    have he (d : Fin 4 →₀ ℕ) (hd' : d ∈ f.support) :
        (Polynomial.C (f.coeff d) * ∏ i : Fin 4, (axis T i) ^ d i).coeff j =
        if j < p ^ 3 then (Polynomial.C (f.coeff d) * ∏ i : Fin 4, (coords p T i) ^ d i).coeff j else 0 := by
      have h0 : d 0 ≤ f.totalDegree := by
        apply le_trans _ (le_totalDegree hd')
        by_cases hh : (0 : Fin 4) ∈ d.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hh
        · simp [Finsupp.notMem_support_iff.mp hh]
      have ec' : (Polynomial.C (f.coeff d) * ∏ i : Fin 4, (coords p T i) ^ d i) =
          Polynomial.monomial (d 0 + p ^ 3 * d 1 + (p ^ 3 + p) * d 2 + (p ^ 3 + p ^ 2) * d 3) (f.coeff d) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp [Fin.prod_univ_four, coords, ← pow_add, ← pow_mul, T]
      rw [ec', Fin.prod_univ_four]
      by_cases h1 : d 1 = 0 <;> by_cases h2 : d 2 = 0 <;> by_cases h3 : d 3 = 0
      all_goals
        simp [axis, h1, h2, h3, T, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
        try (intro hj heq)
        try have l1 := Nat.mul_le_mul_left (p ^ 3) (show 1 ≤ d 1 by omega)
        try have l2 := Nat.mul_le_mul_left (p ^ 3 + p) (show 1 ≤ d 2 by omega)
        try have l3 := Nat.mul_le_mul_left (p ^ 3 + p ^ 2) (show 1 ≤ d 3 by omega)
        omega
    simp only [eval₂_eq', Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at *
    by_cases hj : j < p ^ 3
    · trans ∑ d ∈ f.support, (Polynomial.C (f.coeff d) * ∏ i : Fin 4, (coords p T i) ^ d i).coeff j
      · exact Finset.sum_congr rfl (fun d hd' => by simpa only [if_pos hj] using he d hd')
      · simpa only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] using congrArg (fun q : Polynomial K => q.coeff j) hc
    · exact Finset.sum_eq_zero (fun d hd' => by simpa only [if_neg hj] using he d hd')
  intro t
  rw [← eval_axis t, ← eval_param, ha, Polynomial.eval_zero]

lemma param_cont (g : Fin 4 → Polynomial K) :
    letI := affineZariski K 4
    Continuous (fun t : CofiniteTopology K => fun i => (g i).eval (CofiniteTopology.of.symm t)) := by
  let := affineZariski K 4
  apply continuous_def.mpr
  intro s hs
  change GenerateOpen _ s at hs
  induction hs with
  | basic s hs =>
    rcases hs with ⟨I, rfl⟩
    change IsOpen ((fun t : CofiniteTopology K => fun i => (g i).eval (CofiniteTopology.of.symm t)) ⁻¹' zeroLocus K I)ᶜ
    apply isOpen_compl_iff.mpr
    have eq : (fun t : CofiniteTopology K => fun i => (g i).eval (CofiniteTopology.of.symm t)) ⁻¹' zeroLocus K I =
        ⋂ f : I, {t : CofiniteTopology K | (eval₂ Polynomial.C g (f : MvPolynomial (Fin 4) K)).eval
          (CofiniteTopology.of.symm t) = 0} := by
      ext t
      simp only [mem_preimage, mem_iInter, mem_ofPred_eq, eval_param]
      exact ⟨fun h f => h f.1 f.2, fun h f hf => h ⟨f, hf⟩⟩
    rw [eq]
    apply isClosed_iInter
    intro f
    apply CofiniteTopology.isClosed_iff.mpr
    by_cases h : eval₂ Polynomial.C g (f : MvPolynomial (Fin 4) K) = 0
    · exact Or.inl (by simp [h])
    · right
      exact (Polynomial.finite_setOfPred_isRoot h).preimage CofiniteTopology.of.symm.injective.injOn
  | univ => simp
  | inter s t hs ht ihs iht => exact ihs.inter iht
  | sUnion ss hs ih => rw [preimage_sUnion]; exact isOpen_biUnion ih

lemma cf_irred [Infinite K] : IsIrreducible (univ : Set (CofiniteTopology K)) := by
  refine ⟨univ_nonempty, isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
  intro A B hA hB hab
  rcases CofiniteTopology.isClosed_iff.mp hA with rfl | ha
  · exact Or.inl subset_rfl
  rcases CofiniteTopology.isClosed_iff.mp hB with rfl | hb
  · exact Or.inr subset_rfl
  exact False.elim (infinite_univ.not_finite ((ha.union hb).subset hab))

lemma closed_eqn (S : Set (MvPolynomial (Fin 4) K)) :
    letI := affineZariski K 4
    IsClosed {v : Fin 4 → K | ∀ f ∈ S, eval v f = 0} := by
  let := affineZariski K 4
  have e : {v : Fin 4 → K | ∀ f ∈ S, eval v f = 0} = zeroLocus K (Ideal.span S) :=
    Set.ext fun v => (span_zeros S v).symm
  rw [e, ← isOpen_compl_iff]
  change GenerateOpen (range fun I : Ideal (MvPolynomial (Fin 4) K) => (zeroLocus K I)ᶜ) _
  exact GenerateOpen.basic _ ⟨Ideal.span S, rfl⟩

lemma fst_cont :
    letI := affineZariski K 4
    Continuous (fun v : Fin 4 → K => CofiniteTopology.of (v 0)) := by
  let := affineZariski K 4
  apply continuous_iff_isClosed.mpr
  intro s hs
  rcases CofiniteTopology.isClosed_iff.mp hs with rfl | hs
  · simp
  have ee : (fun v : Fin 4 → K => CofiniteTopology.of (v 0)) ⁻¹' s =
      ⋃ a ∈ s, {v : Fin 4 → K | v 0 = CofiniteTopology.of.symm a} := by
    ext v
    simp only [mem_preimage, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun h => ⟨_, h, (Equiv.symm_apply_apply _ _).symm⟩, fun ⟨a,ha,e⟩ => by
      rw [e, Equiv.apply_symm_apply]
      exact ha⟩
  rw [ee]
  apply hs.isClosed_biUnion
  intro a ha
  let f : MvPolynomial (Fin 4) K := X 0 - C (CofiniteTopology.of.symm a)
  have e : {v : Fin 4 → K | v 0 = CofiniteTopology.of.symm a} =
      {v | ∀ q ∈ ({f} : Set (MvPolynomial (Fin 4) K)), eval v q = 0} := by
    ext v
    simp only [mem_ofPred_eq, mem_singleton_iff, forall_eq]
    change v 0 = CofiniteTopology.of.symm a ↔ eval v (X 0 - C (CofiniteTopology.of.symm a)) = 0
    rw [map_sub, eval_X, eval_C, sub_eq_zero]
  rw [e]
  exact closed_eqn {f}

lemma chart [Infinite K] (g : K → Fin 4 → K) (q : Fin 4 → Polynomial K)
    (he : ∀ t : K, (fun i => (q i).eval t) = g t) (h0 : ∀ t, g t 0 = t)
    (V : Set (Fin 4 → K)) (hV : range g ⊆ V) :
    letI := affineZariski K 4
    IsIrreducible ((Subtype.val : ↥V → Fin 4 → K) ⁻¹' range g) ∧
      topologicalKrullDim ↥((Subtype.val : ↥V → Fin 4 → K) ⁻¹' range g) =
        topologicalKrullDim (CofiniteTopology K) := by
  let := affineZariski K 4
  let A := (Subtype.val : ↥V → Fin 4 → K) ⁻¹' range g
  let F : CofiniteTopology K → ↥V := fun t => ⟨g (CofiniteTopology.of.symm t), hV (mem_range_self _)⟩
  have hc : Continuous F := by
    apply Continuous.subtype_mk
    have e : (fun t : CofiniteTopology K => fun i => (q i).eval (CofiniteTopology.of.symm t)) =
        (fun t => g (CofiniteTopology.of.symm t)) := funext fun t => he _
    change Continuous (fun t => g (CofiniteTopology.of.symm t))
    rw [← e]
    exact param_cont q
  have hr : range F = A := by
    ext v
    constructor
    · rintro ⟨t, rfl⟩
      exact mem_range_self _
    · rintro ⟨t, ht⟩
      exact ⟨CofiniteTopology.of t, Subtype.ext (by simpa [F] using ht)⟩
  refine ⟨?_, ?_⟩
  · simpa only [image_univ, hr] using cf_irred.image F hc.continuousOn
  · let H : CofiniteTopology K ≃ₜ ↥A :=
      { toFun := fun t => ⟨F t, hr ▸ mem_range_self t⟩
        invFun := fun v => CofiniteTopology.of (v.val.val 0)
        left_inv := by intro t; simp [F, h0]
        right_inv := by
          rintro ⟨v, t, ht⟩
          apply Subtype.ext
          apply Subtype.ext
          change g (CofiniteTopology.of.symm (CofiniteTopology.of (v.val 0))) = v.val
          rw [Equiv.symm_apply_apply, ← ht, h0]
        continuous_toFun := hc.subtype_mk _
        continuous_invFun := fst_cont.comp (continuous_subtype_val.comp continuous_subtype_val) }
    exact (H.isHomeomorph.topologicalKrullDim_eq H).symm

lemma graph_closed (p : ℕ) :
    letI := affineZariski K 4
    IsClosed (range (coords (R := K) p)) := by
  let := affineZariski K 4
  let S : Set (MvPolynomial (Fin 4) K) :=
    {X 1 - X 0 ^ (p ^ 3), X 2 - X 0 ^ (p ^ 3) * X 0 ^ p,
      X 3 - X 0 ^ (p ^ 3) * X 0 ^ (p ^ 2)}
  have e : range (coords (R := K) p) = {v | ∀ f ∈ S, eval v f = 0} := by
    ext v
    simp [S, map_sub, sub_eq_zero]
    constructor
    · rintro ⟨t, rfl⟩
      simp [coords]
    · rintro ⟨h1, h2, h3⟩
      exact ⟨v 0, by funext i; fin_cases i <;> simp [coords, h1, h2, h3]⟩
  rw [e]
  exact closed_eqn S

lemma axis_closed :
    letI := affineZariski K 4
    IsClosed (range (axis (R := K))) := by
  let := affineZariski K 4
  let S : Set (MvPolynomial (Fin 4) K) := {X 1, X 2, X 3}
  have e : range (axis (R := K)) = {v | ∀ f ∈ S, eval v f = 0} := by
    ext v
    simp [S]
    constructor
    · rintro ⟨t, rfl⟩
      simp [axis]
    · rintro ⟨h1, h2, h3⟩
      exact ⟨v 0, by funext i; fin_cases i <;> simp [axis, h1, h2, h3]⟩
  rw [e]
  exact closed_eqn S

lemma top_union {X : Type*} [TopologicalSpace X] (C L : Set X)
    (hc : IsClosed C) (hl : IsClosed L) (hcl : ¬ C ⊆ L) (hlc : ¬ L ⊆ C)
    (hirC : IsIrreducible ((Subtype.val : ↥(C ∪ L) → X) ⁻¹' C))
    (hirL : IsIrreducible ((Subtype.val : ↥(C ∪ L) → X) ⁻¹' L))
    (he : topologicalKrullDim ↥((Subtype.val : ↥(C ∪ L) → X) ⁻¹' C) =
      topologicalKrullDim ↥((Subtype.val : ↥(C ∪ L) → X) ⁻¹' L)) :
    topDimensionalComponents (C ∪ L) = {C, L} := by
  let A := (Subtype.val : ↥(C ∪ L) → X) ⁻¹' C
  let B := (Subtype.val : ↥(C ∪ L) → X) ⁻¹' L
  have ha : (Subtype.val : ↥(C ∪ L) → X) '' A = C := by
    ext x
    exact ⟨fun ⟨v, hv, eq⟩ => eq ▸ hv, fun hx => ⟨⟨x, Or.inl hx⟩, hx, rfl⟩⟩
  have hb : (Subtype.val : ↥(C ∪ L) → X) '' B = L := by
    ext x
    exact ⟨fun ⟨v, hv, eq⟩ => eq ▸ hv, fun hx => ⟨⟨x, Or.inr hx⟩, hx, rfl⟩⟩
  have hab : ¬ A ⊆ B := fun h => hcl (by
    simpa only [ha, hb] using image_mono (f := (Subtype.val : ↥(C ∪ L) → X)) h)
  have hba : ¬ B ⊆ A := fun h => hlc (by
    simpa only [ha, hb] using image_mono (f := (Subtype.val : ↥(C ∪ L) → X)) h)
  have hs (U : Set ↥(C ∪ L)) (hu : IsIrreducible U) : U ⊆ A ∨ U ⊆ B :=
    isPreirreducible_iff_isClosed_union_isClosed.mp hu.isPreirreducible A B
      (hc.preimage continuous_subtype_val) (hl.preimage continuous_subtype_val) (fun v _ => v.property)
  have hA : A ∈ irreducibleComponents ↥(C ∪ L) := by
    refine ⟨hirC, fun U hU hAU => ?_⟩
    exact (hs U hU).resolve_right (fun h => hab (hAU.trans h))
  have hB : B ∈ irreducibleComponents ↥(C ∪ L) := by
    refine ⟨hirL, fun U hU hBU => ?_⟩
    exact (hs U hU).resolve_left (fun h => hba (hBU.trans h))
  have hall (U : Set ↥(C ∪ L)) (hU : U ∈ irreducibleComponents ↥(C ∪ L)) : U = A ∨ U = B := by
    rcases hs U hU.1 with h | h
    · exact Or.inl (Subset.antisymm h (hU.2 hirC h))
    · exact Or.inr (Subset.antisymm h (hU.2 hirL h))
  ext Z
  constructor
  · rintro ⟨U, hU, rfl, _⟩
    rcases hall U hU with rfl | rfl
    · rw [ha]; exact Or.inl rfl
    · rw [hb]; exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨A, hA, ha, fun U hU => ?_⟩
      rcases hall U hU with rfl | rfl
      · rfl
      · exact he.ge
    · refine ⟨B, hB, hb, fun U hU => ?_⟩
      rcases hall U hU with rfl | rfl
      · exact he.le
      · rfl

lemma shapes [Infinite K] (p : ℕ) :
    letI := affineZariski K 4
    topDimensionalComponents (range (coords (R := K) p) ∪ range axis) =
      {range (coords p), range axis} := by
  let := affineZariski K 4
  apply top_union _ _ (graph_closed p) axis_closed
  · intro h
    obtain ⟨t, ht⟩ := h (mem_range_self (1 : K))
    have hn := congrFun ht 1
    simp [axis, coords] at hn
  · intro h
    obtain ⟨t, ht⟩ := h (mem_range_self (1 : K))
    have ht0 : t = 1 := congrFun ht 0
    have hn := congrFun ht 1
    simp [axis, coords, ht0] at hn
  · exact (chart _ _ (eval_coords p) (fun _ => rfl) _ subset_union_left).1
  · exact (chart _ _ eval_axis (fun _ => rfl) _ subset_union_right).1
  · exact (chart _ _ (eval_coords p) (fun _ => rfl) _ subset_union_left).2.trans
      (chart _ _ eval_axis (fun _ => rfl) _ subset_union_right).2.symm

universe u

lemma not_bound (b : ℕ → ℕ → ℕ) (hb : ∀ D, b 4 D ≤ 4 * D ^ 2) : ¬ boundHolds.{u} b := by
  rintro ⟨c, hc, h⟩
  let K := AlgebraicClosure (ULift.{u} ℚ)
  let m := 16 * c
  let p := m + 1
  let D := m + 2
  let := affineZariski K 4
  let G : Set (Fin 4 → K) := range (coords p)
  let L : Set (Fin 4 → K) := range axis
  let V := G ∪ L
  have hh : topDimensionalComponents V = {G, L} := shapes p
  have hg : G ∈ topDimensionalComponents V := by rw [hh]; exact Or.inl rfl
  obtain ⟨W, hW, htop⟩ := h K 4 D V G (curve_degree m) hg
  have hGW : G ⊆ W := by
    have hg' : G ∈ topDimensionalComponents (V ∩ W) := by rw [htop]; exact mem_singleton _
    obtain ⟨A, _, e, _⟩ := hg'
    intro v hv
    rw [← e] at hv
    obtain ⟨a, _, rfl⟩ := hv
    exact a.property.2
  have hdeg : c * b 4 D < p ^ 3 := calc
    c * b 4 D ≤ c * (4 * D ^ 2) := Nat.mul_le_mul_left _ (hb _)
    _ ≤ c * (4 * (2 * p) ^ 2) := by
      gcongr
      dsimp [D, p]
      omega
    _ = m * p ^ 2 := by dsimp [m]; ring
    _ < p * p ^ 2 := Nat.mul_lt_mul_of_pos_right (by change m < m + 1; omega) (by positivity)
    _ = p ^ 3 := by ring
  have hLW : L ⊆ W := by
    obtain ⟨S, hS, e⟩ := hW
    rintro v ⟨t, rfl⟩
    rw [e, span_zeros]
    intro f hf
    apply low_degree p f ((hS f hf).trans_lt hdeg) _ t
    intro a
    have ha := hGW (mem_range_self a)
    rw [e, span_zeros] at ha
    exact ha f hf
  have hV : V ∩ W = V := inter_eq_left.mpr (union_subset hGW hLW)
  have hLG : L ≠ G := by
    intro e
    have ha : axis (1 : K) ∈ G := e ▸ mem_range_self (1 : K)
    obtain ⟨t, ht⟩ := ha
    have ht0 : t = 1 := congrFun ht 0
    have hn := congrFun ht 1
    simp [axis, coords, ht0] at hn
  rw [hV, hh] at htop
  have hl : L ∈ ({G, L} : Set (Set (Fin 4 → K))) := Or.inr rfl
  rw [htop] at hl
  exact hLG hl

end OMA.Curves391224

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391224.main) := by
  intro h
  rcases h with h | h
  · exact OMA.Curves391224.not_bound _ (fun D => by omega) h
  · exact OMA.Curves391224.not_bound _ (fun D => le_rfl) h
