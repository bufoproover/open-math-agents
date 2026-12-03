import OMAStatements.S_mo_329976

namespace OMA.MO329976
open Polynomial Ideal

noncomputable def q (R : Type*) [CommRing R] : Polynomial R :=
  X ^ 5 - C (4 : R) * X + C 2

lemma q_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : (q R).map f = q S := by
  simp [q, map_ofNat]

lemma q_degree (R : Type*) [CommRing R] [Nontrivial R] : (q R).degree = 5 := by
  have h : (C (4 : R) * X).degree < (X ^ 5 : Polynomial R).degree := by
    rw [degree_X_pow]
    exact (degree_C_mul_X_le _).trans_lt (by decide)
  have hd : (X ^ 5 - C (4 : R) * X).degree = 5 := by
    rw [degree_sub_eq_left_of_degree_lt h, degree_X_pow]
    rfl
  unfold q
  rw [degree_add_eq_left_of_degree_lt, hd]
  rw [hd]
  exact degree_C_le.trans_lt (by decide)

lemma q_natDegree (R : Type*) [CommRing R] [Nontrivial R] : (q R).natDegree = 5 :=
  natDegree_eq_of_degree_eq_some (q_degree R)

lemma q_monic (R : Type*) [CommRing R] [Nontrivial R] : (q R).Monic := by
  unfold Monic Polynomial.leadingCoeff
  rw [q_natDegree]
  simp [q, coeff_X_pow]

lemma q_irred : Irreducible (q ℚ) := by
  rw [← q_map (Int.castRingHom ℚ), ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast (q_monic ℤ).isPrimitive]
  apply irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)})
  · rw [span_singleton_prime (by decide : (2 : ℤ) ≠ 0), Int.prime_iff_natAbs_prime]
    decide
  · rw [(q_monic ℤ).leadingCoeff, mem_span_singleton]
    decide
  · intro n hn
    rw [q_degree] at hn
    norm_cast at hn
    rw [mem_span_singleton]
    interval_cases n <;> norm_num [q, coeff_X_pow, coeff_C_mul, coeff_X]
  · rw [q_degree]; decide
  · rw [span_singleton_pow, mem_span_singleton]
    norm_num [q, coeff_X_pow]
  · exact (q_monic ℤ).isPrimitive

open Polynomial.Gal

lemma q_real_le : Fintype.card ((q ℚ).rootSet ℝ) ≤ 3 := by
  rw [q, ← one_mul (X ^ 5), ← C_1]
  apply (card_rootSet_le_derivative _).trans
    (Nat.succ_le_succ ((card_rootSet_le_derivative _).trans (Nat.succ_le_succ _)))
  suffices (Polynomial.rootSet (C (20 : ℚ) * X ^ 3) ℝ).Subsingleton by
    norm_num [Fintype.card_le_one_iff_subsingleton, ← mul_assoc, ← C_mul] at *
    exact this
  rw [rootSet_C_mul_X_pow] <;> norm_num

lemma q_real_ge : 2 ≤ Fintype.card ((q ℚ).rootSet ℝ) := by
  classical
  let f : ℝ → ℝ := fun x => aeval x (q ℚ)
  have hf (x : ℝ) : f x = x ^ 5 - 4 * x + 2 := by simp [f,q]
  have hc : ∀ s : Set ℝ, ContinuousOn f s := fun _ => (q ℚ).continuousOn_aeval
  obtain ⟨x, ⟨_, hx1⟩, hx⟩ := intermediate_value_Ico' (show (0 : ℝ) ≤ 1 by norm_num)
    (hc _) (show (0 : ℝ) ∈ Set.Ioc (f 1) (f 0) by norm_num [hf])
  obtain ⟨y, ⟨hy1, _⟩, hy⟩ := intermediate_value_Ioc (show (1 : ℝ) ≤ 2 by norm_num)
    (hc _) (show (0 : ℝ) ∈ Set.Ioc (f 1) (f 2) by norm_num [hf])
  have hxy : x ≠ y := (hx1.trans hy1).ne
  have hsub : ↑({x, y} : Finset ℝ) ⊆ (q ℚ).rootSet ℝ := by
    rw [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨(mem_rootSet_of_ne (q_monic ℚ).ne_zero).2 hx,
      (mem_rootSet_of_ne (q_monic ℚ).ne_zero).2 hy⟩
  convert Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ hsub) using 1
  simp [hxy]

lemma q_complex_card : Fintype.card ((q ℚ).rootSet ℂ) = 5 :=
  (card_rootSet_eq_natDegree q_irred.separable (IsAlgClosed.splits _)).trans (q_natDegree ℚ)

abbrev K := AlgebraicClosure ℚ
abbrev G := K ≃ₐ[ℚ] K
abbrev S := Equiv.Perm (Fin 5)

noncomputable def permHom : G →* S := by
  letI : Fact (((q ℚ).map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  letI : Fact (((q ℚ).map (algebraMap ℚ K)).Splits) := ⟨IsAlgClosed.splits _⟩
  exact (Fintype.equivFinOfCardEq q_complex_card).permCongrHom.toMonoidHom.comp
    ((galActionHom (q ℚ) ℂ).comp (restrict (q ℚ) K))

lemma permHom_surj : Function.Surjective permHom := by
  let _ : Fact (((q ℚ).map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  let _ : Fact (((q ℚ).map (algebraMap ℚ K)).Splits) := ⟨IsAlgClosed.splits _⟩
  let _ : Algebra.IsAlgebraic ℚ K := AlgebraicClosure.isAlgebraic ℚ
  let _ : Normal ℚ K := ⟨fun _ => IsAlgClosed.splits _⟩
  have hp : (q ℚ).natDegree.Prime := by rw [q_natDegree]; decide
  have h1 : Fintype.card ((q ℚ).rootSet ℝ) + 1 ≤ Fintype.card ((q ℚ).rootSet ℂ) := by
    rw [q_complex_card]; have h := q_real_le; omega
  have h2 : Fintype.card ((q ℚ).rootSet ℂ) ≤ Fintype.card ((q ℚ).rootSet ℝ) + 3 := by
    rw [q_complex_card]; have h := q_real_ge; omega
  exact (Fintype.equivFinOfCardEq q_complex_card).permCongrHom.surjective.comp
    ((galActionHom_bijective_of_prime_degree' q_irred hp h1 h2).2.comp (restrict_surjective _ _))

open Equiv Equiv.Perm Subgroup
open scoped commutatorElement

noncomputable def unityAction (n : ℕ) : G →* MulAut (rootsOfUnity n K) where
  toFun σ := σ.toRingEquiv.toMulEquiv.restrictRootsOfUnity n
  map_one' := by ext x; rfl
  map_mul' σ τ := by ext x; rfl

lemma comm_fix_unity (g : G) (hg : g ∈ commutator G) (n : ℕ) (hn : 0 < n)
    (x : K) (hx : x ^ n = 1) : g x = x := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let e := IsCyclic.mulAutMulEquiv (rootsOfUnity n K)
  let f := e.toMonoidHom.comp (unityAction n)
  have hker : commutator G ≤ f.ker := by
    change ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ f.ker
    apply commutator_le.mpr
    intro a _ b _
    rw [MonoidHom.mem_ker, commutatorElement_def]
    simp only [map_mul, map_inv]
    rw [mul_comm (f a) (f b)]
    simp [mul_assoc]
  have hfg : f g = 1 := MonoidHom.mem_ker.mp (hker hg)
  have hg' : unityAction n g = 1 := e.injective (hfg.trans (map_one e).symm)
  have hx0 : x ≠ 0 := by
    intro h
    simp [h, zero_pow hn.ne'] at hx
  let z : rootsOfUnity n K := ⟨Units.mk0 x hx0, (mem_rootsOfUnity' _ _).mpr hx⟩
  have hz := DFunLike.congr_fun hg' z
  exact congrArg (fun t : rootsOfUnity n K => (t.val : K)) hz

lemma comm_apply_agree (g h : G) (hg : g ∈ commutator G) (hh : h ∈ commutator G)
    (r : ℚ) (n : ℕ) (hn : 0 < n) (x : K) (hx : x ^ n = algebraMap ℚ K r) :
    g (h x) = h (g x) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have root_ratio (u : G) : (u x / x) ^ n = 1 := by
    rw [div_pow, ← map_pow, hx, u.commutes, ← hx, div_self (pow_ne_zero n hx0)]
  have h1 := comm_fix_unity g hg n hn (h x / x) (root_ratio h)
  have h2 := comm_fix_unity h hh n hn (g x / x) (root_ratio g)
  have hxg : h x / x * x = h x := div_mul_cancel₀ _ hx0
  have hxh : g x / x * x = g x := div_mul_cancel₀ _ hx0
  calc
    g (h x) = g ((h x / x) * x) := congrArg g hxg.symm
    _ = (h x / x) * g x := by rw [map_mul, h1]
    _ = (g x / x) * h x := by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (h x)]
    _ = h ((g x / x) * x) := by rw [map_mul, h2]
    _ = h (g x) := congrArg h hxh

lemma derived_fix (g : G) (hg : g ∈ derivedSeries G 2) (r : ℚ) (n : ℕ) (hn : 0 < n)
    (x : K) (hx : x ^ n = algebraMap ℚ K r) : g x = x := by
  let H : Subgroup G := MulAction.stabilizer G x
  suffices h : derivedSeries G 2 ≤ H by exact h hg
  rw [show (2 : ℕ) = 1 + 1 by rfl, derivedSeries_succ, derivedSeries_one]
  apply commutator_le.mpr
  intro a ha b hb
  change a (b (a⁻¹ (b⁻¹ x))) = x
  have hy : (a⁻¹ (b⁻¹ x)) ^ n = algebraMap ℚ K r := by
    rw [← map_pow, ← map_pow, hx, (b⁻¹).commutes, (a⁻¹).commutes]
  rw [comm_apply_agree a b ha hb r n hn _ hy]
  simp

def t : S := Equiv.swap 0 1
def u : S := Equiv.swap 1 2
def v : S := Equiv.swap 2 3
def w : S := Equiv.swap 3 4

lemma alt_derived : alternatingGroup (Fin 5) ≤ derivedSeries S 2 := by
  let a : S := ⁅t, u⁆
  let b : S := ⁅v, w⁆
  let c : S := ⁅a, b⁆
  have ha : a ∈ commutator S := commutator_mem_commutator (mem_top _) (mem_top _)
  have hb : b ∈ commutator S := commutator_mem_commutator (mem_top _) (mem_top _)
  have hc : c ∈ derivedSeries S 2 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, derivedSeries_succ, derivedSeries_one]
    exact commutator_mem_commutator ha hb
  have hc3 : c.IsThreeCycle := by
    change c.cycleType = {3}
    unfold c a b t u v w
    decide
  rw [← closure_three_cycles_eq_alternating]
  apply (closure_le _).mpr
  intro x hx
  have hx3 : x.IsThreeCycle := hx
  obtain ⟨k, hk⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr (hc3.trans hx3.symm))
  rw [← hk]
  exact (derivedSeries_normal S 2).conj_mem _ hc _

lemma choice_perm (s : S) : ∃ z : S, z ∈ derivedSeries S 2 ∧ ¬ IsConj s (s * z) := by
  classical
  let a : S := if sign s = 1 then 1 else t
  let b : S := if sign s = 1 then t * u else t * u * v
  have hsign : sign a = sign s ∧ sign b = sign s := by
    rcases Int.units_eq_one_or (sign s) with h | h
    · simp [a,b,h,t,u]
    · simp [a,b,h,t,u,v]
  have ha : a ^ 2 = 1 := by
    unfold a
    split
    · simp
    · exact (by decide : t ^ 2 = 1)
  have hb : b ^ 2 ≠ 1 := by
    unfold b
    split
    · exact (by decide : (t * u) ^ 2 ≠ 1)
    · exact (by decide : (t * u * v) ^ 2 ≠ 1)
  have lift (p : S) (hp : sign p = sign s) (hn : ¬ IsConj s p) :
      ∃ z : S, z ∈ derivedSeries S 2 ∧ ¬ IsConj s (s * z) := by
    refine ⟨s⁻¹ * p, alt_derived (mem_alternatingGroup.mpr ?_), ?_⟩
    · simp [hp]
    · simpa only [mul_inv_cancel_left] using hn
  by_cases hs : s ^ 2 = 1
  · refine lift b hsign.2 fun h => hb ?_
    simpa [hs] using (h.pow 2).symm
  · refine lift a hsign.1 fun h => hs ?_
    simpa [ha] using h.pow 2

end OMA.MO329976

open OMA.MO329976 OMA.S_mo_329976 Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_329976.main := by
  change ¬ ∃ σ : G, σ ≠ 1 ∧ ¬ IsComplexConjugation σ ∧
    (∀ τ : G, AgreeOnRadicals σ τ → IsConj σ τ)
  rintro ⟨σ, _, _, hσ⟩
  obtain ⟨z, hz, hnc⟩ := choice_perm (permHom σ)
  rw [← map_derivedSeries_eq permHom_surj 2] at hz
  obtain ⟨g, hg, hgz⟩ := hz
  have h := hσ (σ * g) (by
    intro r n hn x hx
    change σ x = σ (g x)
    rw [derived_fix g hg r n hn x hx])
  apply hnc
  have hc := permHom.map_isConj h
  rwa [map_mul, hgz] at hc
