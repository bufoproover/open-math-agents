import OMAStatements.S_mo_124968

/-!
# Put positive polynomial in finite intersection of half-spaces

Source: https://mathoverflow.net/questions/124968
Credit: @tbarton16

For natural numbers `n` and `d`, let `V` be the rational vector space of
polynomials in `n` variables of total degree at most `d`, including the zero
polynomial. The variables are indexed by `Fin n`, starting at zero.

For a subset `Φ` of the rational linear dual of `V`, let `N_Φ` consist of the
polynomials `q` in `V` satisfying `0 ≤ φ q` for every `φ ∈ Φ`. This intersection
of closed homogeneous half-spaces is called a nef, of finite type when `Φ` is
finite and of infinite type when `Φ` is infinite.

Let `W` consist of the polynomials in `V` whose values are nonnegative at every
tuple in `ℕⁿ`. The natural numbers include zero, and tuple coordinates are cast
to `ℚ` for evaluation.

The question is whether each `p ∈ W` belongs to a finite-type nef `W' = N_Φ`
with nonempty interior and `W' ⊆ W`. Interior is taken in `V` itself, with the
topology induced by the monomial coefficients in the product of copies of `ℚ`
with its usual topology. Coefficients above the degree bound are identically
zero and do not affect this topology.
-/

namespace Src.S_mo_124968

abbrev V (n d : ℕ) : Type :=
  ↥(MvPolynomial.restrictTotalDegree (Fin n) ℚ d)

noncomputable def coefficientTopology (n d : ℕ) : TopologicalSpace (V n d) :=
  TopologicalSpace.induced
    (fun (q : V n d) (m : Finsupp (Fin n) ℕ) => MvPolynomial.coeff m q.1)
    inferInstance

def nef (n d : ℕ) (Φ : Set (Module.Dual ℚ (V n d))) : Set (V n d) :=
  {q | ∀ φ ∈ Φ, 0 ≤ φ q}

def W (n d : ℕ) : Set (V n d) :=
  {q | ∀ x : Fin n → ℕ, 0 ≤ MvPolynomial.eval (fun i => (x i : ℚ)) q.1}

def Claim : Prop :=
    ∀ (n d : ℕ) (p : V n d), p ∈ W n d →
      ∃ Φ : Set (Module.Dual ℚ (V n d)),
        Φ.Finite ∧
        (@interior (V n d) (coefficientTopology n d) (nef n d Φ)).Nonempty ∧
        p ∈ nef n d Φ ∧ nef n d Φ ⊆ W n d 

end Src.S_mo_124968

namespace Task

open Src.S_mo_124968

noncomputable section

abbrev S (n d : ℕ) : Set (Finsupp (Fin n) ℕ) := {m | (m.sum fun _ e => e) ≤ d}

lemma finite_S (n d : ℕ) : (S n d).Finite := by
  have h := Finsupp.finite_of_degree_le (σ := Fin n) d
  apply h.subset
  intro m hm
  simpa [S, Finsupp.degree_apply, Finsupp.sum] using hm

def b0 (n d : ℕ) : Module.Basis (S n d) ℚ (V n d) :=
  MvPolynomial.basisRestrictSupport ℚ (S n d)

namespace BasisReplace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommGroup M] [Module ℚ M]
variable (b : Module.Basis ι ℚ M) {p : M} {i0 : ι} (hp : b.coord i0 p ≠ 0)

include hp

lemma linearIndependent_update : LinearIndependent ℚ (Function.update b i0 p) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hcoord : b.coord i0 (∑ j, g j • Function.update b i0 p j) = 0 := by
    rw [hg]
    exact map_zero _
  have hcoord' : b.coord i0 (∑ j, g j • Function.update b i0 p j) = g i0 * b.coord i0 p := by
    rw [map_sum]
    rw [Finset.sum_eq_single i0]
    · rw [Function.update_self]
      simp
    · intro j _ hj
      rw [Function.update_of_ne hj]
      have : b.coord i0 (b j) = 0 := by
        have h := b.repr_self_apply j i0
        simpa [Module.Basis.coord_apply, hj] using h
      simp [this]
    · intro h
      exact (h (Finset.mem_univ i0)).elim
  have hgi0 : g i0 = 0 := by
    have := hcoord'.symm.trans hcoord
    exact (mul_eq_zero.mp this).resolve_right hp
  have hg' : ∑ j, g j • b j = 0 := by
    calc
      ∑ j, g j • b j = ∑ j, g j • Function.update b i0 p j := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j = i0
        · subst hj
          rw [hgi0, zero_smul, zero_smul]
        · rw [Function.update_of_ne hj]
      _ = 0 := hg
  exact (Fintype.linearIndependent_iff.mp b.linearIndependent) g hg' i



lemma span_update_eq_top : ⊤ ≤ Submodule.span ℚ (Set.range (Function.update b i0 p)) := by
  classical
  let v := Function.update b i0 p
  have hmem : b i0 ∈ Submodule.span ℚ (Set.range v) := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun j => if j = i0 then (b.coord i0 p)⁻¹ else -(b.coord i0 p)⁻¹ * b.coord j p, ?_⟩
    have hdecomp : (b.coord i0 p) • b i0 + ∑ j ∈ Finset.univ.erase i0, (b.coord j p) • b j = p := by
      have h : ∑ j, (b.coord j p) • b j = p := by
        simpa [Module.Basis.coord_apply] using b.sum_repr p
      rw [← Finset.add_sum_erase Finset.univ (fun j => (b.coord j p) • b j) (Finset.mem_univ i0)] at h
      exact h
    have hsplit : ∑ j, (if j = i0 then (b.coord i0 p)⁻¹ else -(b.coord i0 p)⁻¹ * b.coord j p) • v j =
        (b.coord i0 p)⁻¹ • p + ∑ j ∈ Finset.univ.erase i0, (-(b.coord i0 p)⁻¹ * b.coord j p) • b j := by
      have h := Finset.add_sum_erase Finset.univ
        (fun j => (if j = i0 then (b.coord i0 p)⁻¹ else -(b.coord i0 p)⁻¹ * b.coord j p) • v j) (Finset.mem_univ i0)
      rw [← h]
      congr 1
      · simp [v]
      · apply Finset.sum_congr rfl
        intro j hj
        have hj' : j ≠ i0 := Finset.ne_of_mem_erase hj
        simp [v, hj']
    rw [hsplit]
    have hsum : ∑ j ∈ Finset.univ.erase i0, (-(b.coord i0 p)⁻¹ * b.coord j p) • b j =
        -(b.coord i0 p)⁻¹ • ∑ j ∈ Finset.univ.erase i0, (b.coord j p) • b j := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [mul_smul]
    rw [hsum]
    have hp' : ∑ j ∈ Finset.univ.erase i0, (b.coord j p) • b j = p - (b.coord i0 p) • b i0 :=
      eq_sub_of_add_eq' hdecomp
    rw [hp']
    have hia : (b.repr p i0)⁻¹ * b.repr p i0 = 1 :=
      inv_mul_cancel₀ (by simpa [Module.Basis.coord_apply] using hp)
    simp [smul_sub, smul_smul, hia]
  have hsub : Set.range b ⊆ Submodule.span ℚ (Set.range v) := by
    rintro x ⟨j, rfl⟩
    by_cases hj : j = i0
    · subst hj
      exact hmem
    · apply Submodule.subset_span
      exact ⟨j, by simp [v, Function.update_of_ne hj]⟩
  have hle := Submodule.span_le.mpr hsub
  rwa [b.span_eq] at hle

end BasisReplace

lemma continuous_dual (n d : ℕ) (f : Module.Dual ℚ (V n d)) :
    @Continuous (V n d) ℚ (coefficientTopology n d) _ f := by
  classical
  letI : TopologicalSpace (V n d) := coefficientTopology n d
  letI := (finite_S n d).fintype
  let b := b0 n d
  change Continuous f
  have hcoeff : Continuous (fun q : V n d => fun m => MvPolynomial.coeff m q.1) := by
    change @Continuous (V n d) (Finsupp (Fin n) ℕ → ℚ) (coefficientTopology n d) _ _
    unfold coefficientTopology
    exact continuous_induced_dom
  have hcoord : ∀ i : S n d, Continuous (b.coord i) := by
    intro i
    have hc : ⇑(b.coord i) = (fun q : V n d => MvPolynomial.coeff i.1 q.1) := rfl
    rw [hc]
    exact (continuous_apply i.1).comp hcoeff
  have hsum : Continuous (fun q : V n d => ∑ i, (f (b i) • b.coord i) q) := by
    apply continuous_finsetSum Finset.univ
    intro i _
    exact (hcoord i).const_smul (f (b i))
  have hf := Module.Basis.sum_dual_apply_smul_coord (b := b) f
  have heq : (fun q : V n d => ∑ i, (f (b i) • b.coord i) q) = f := by
    funext q
    have h2 := congrArg (fun g : Module.Dual ℚ (V n d) => g q) hf
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply] using h2
  rwa [heq] at hsum



lemma b0_val (n d : ℕ) (i : S n d) :
    (b0 n d i).1 = MvPolynomial.monomial i.1 1 := by
  classical
  ext m
  by_cases hm : m ∈ S n d
  · have hrepr := (b0 n d).repr_self i
    have happ := congrArg (fun f : S n d →₀ ℚ => f ⟨m, hm⟩) hrepr
    have hc : (b0 n d).coord ⟨m, hm⟩ (b0 n d i) = MvPolynomial.coeff m (b0 n d i).1 := rfl
    have hcoeff : MvPolynomial.coeff m (b0 n d i).1 =
        (Finsupp.single i (1 : ℚ)) ⟨m, hm⟩ := by
      have h2 := happ
      rw [← Module.Basis.coord_apply] at h2
      exact h2
    simpa [MvPolynomial.coeff_monomial, Finsupp.single_apply, Subtype.ext_iff] using hcoeff
  · have hL : MvPolynomial.coeff m (b0 n d i).1 = 0 := by
      by_contra hne
      apply hm
      have hsupp : m ∈ (b0 n d i).1.support := MvPolynomial.mem_support_iff.mpr hne
      have hle := MvPolynomial.le_totalDegree hsupp
      have hdeg : (b0 n d i).1.totalDegree ≤ d :=
        (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (b0 n d i).2
      exact hle.trans hdeg
    have hR : MvPolynomial.coeff m (MvPolynomial.monomial i.1 (1 : ℚ)) = 0 := by
      rw [MvPolynomial.coeff_monomial]
      apply if_neg
      intro h
      apply hm
      rw [← h]
      exact i.2
    rw [hL, hR]

lemma b0_mem_W (n d : ℕ) (i : S n d) : b0 n d i ∈ W n d := by
  intro x
  rw [b0_val n d i, MvPolynomial.eval_monomial]
  exact mul_nonneg zero_le_one (Finset.prod_nonneg fun j _ =>
    pow_nonneg (Nat.cast_nonneg _) _)

lemma exists_basis_replace {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommGroup M]
    [Module ℚ M] (b : Module.Basis ι ℚ M) {p : M} {i0 : ι} (hp : b.coord i0 p ≠ 0) :
    ∃ b' : Module.Basis ι ℚ M, ⇑b' = Function.update b i0 p := by
  exact ⟨Module.Basis.mk (BasisReplace.linearIndependent_update b hp)
    (BasisReplace.span_update_eq_top b hp), Module.Basis.coe_mk _ _⟩

lemma nef_of_basis (n d : ℕ) (b : Module.Basis (S n d) ℚ (V n d))
    (hbW : ∀ i, b i ∈ W n d) (p : V n d) (hp : ∀ i, 0 ≤ b.repr p i) :
    ∃ Φ : Set (Module.Dual ℚ (V n d)),
      Φ.Finite ∧
      (@interior (V n d) (coefficientTopology n d) (nef n d Φ)).Nonempty ∧
      p ∈ nef n d Φ ∧ nef n d Φ ⊆ W n d := by
  classical
  letI : TopologicalSpace (V n d) := coefficientTopology n d
  letI := (finite_S n d).fintype
  refine ⟨Set.range b.dualBasis, Set.finite_range _, ?_, ?_, ?_⟩
  · let U : Set (V n d) := {q | ∀ i, 0 < b.dualBasis i q}
    have hUopen : IsOpen U := by
      have hUeq : U = ⋂ i, {q : V n d | 0 < b.dualBasis i q} := by
        ext q
        simp [U]
      rw [hUeq]
      apply isOpen_iInter_of_finite
      intro i
      exact isOpen_lt continuous_const (continuous_dual n d (b.dualBasis i))
    have hUne : U.Nonempty := by
      refine ⟨∑ i, b i, ?_⟩
      intro i
      have hrepr : b.repr (∑ j, b j) = ∑ j, b.repr (b j) := map_sum _ _ _
      have : b.repr (∑ j, b j) i = 1 := by
        rw [hrepr]
        simp [Module.Basis.repr_self]
      simpa [Module.Basis.dualBasis_apply] using this.symm ▸ zero_lt_one
    have hUsub : U ⊆ nef n d (Set.range b.dualBasis) := by
      intro q hq φ hφ
      rcases hφ with ⟨i, rfl⟩
      exact le_of_lt (hq i)
    exact hUne.mono (interior_maximal hUsub hUopen)
  · intro φ hφ
    rcases hφ with ⟨i, rfl⟩
    simpa [Module.Basis.dualBasis_apply] using hp i
  · intro q hq x
    have hqrepr : ∀ i, 0 ≤ b.repr q i := by
      intro i
      have := hq (b.dualBasis i) ⟨i, rfl⟩
      simpa [Module.Basis.dualBasis_apply] using this
    have hqval : q.1 = ∑ i, b.repr q i • (b i).1 := by
      have h := congrArg Subtype.val (b.sum_repr q).symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
    have heval : MvPolynomial.eval (fun i => (x i : ℚ)) q.1 =
        ∑ i, b.repr q i * MvPolynomial.eval (fun i => (x i : ℚ)) (b i).1 := by
      rw [hqval]
      simp [map_sum, MvPolynomial.smul_eval]
    rw [heval]
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hqrepr i) (hbW i x)

theorem claim_holds : Src.S_mo_124968.Claim := by
  intro n d p hpW
  classical
  letI := (finite_S n d).fintype
  let b := b0 n d
  by_cases hp0 : p = 0
  · apply nef_of_basis n d b (b0_mem_W n d) p
    intro i
    rw [hp0]
    simp
  · have hex : ∃ i, b.coord i p ≠ 0 := by
      by_contra h
      push_neg at h
      exact hp0 (b.forall_coord_eq_zero_iff.mp h)
    obtain ⟨i0, hi0⟩ := hex
    obtain ⟨b', hb'⟩ := exists_basis_replace b hi0
    apply nef_of_basis n d b' ?_ p ?_
    · intro i
      have hbi := congrFun hb' i
      by_cases hi : i = i0
      · subst hi
        rw [hbi, Function.update_self]
        exact hpW
      · rw [hbi, Function.update_of_ne hi]
        exact b0_mem_W n d i
    · intro i
      have hp' : p = b' i0 := by
        have hbi := congrFun hb' i0
        simpa using hbi.symm
      rw [hp', Module.Basis.repr_self]
      by_cases hi : i = i0
      · subst hi
        simp
      · simp [Finsupp.single_apply, hi]

end

end Task

namespace Src.S_mo_124968.Bridge

open Src.S_mo_124968 Task

noncomputable section

lemma sum_eq (n : ℕ) (m : Fin n →₀ ℕ) : (m.sum fun _ e => e) = ∑ i, m i :=
  Finsupp.sum_fintype _ _ (fun _ => rfl)

def toS (n d : ℕ) (a : OMA.S_mo_124968.Exponent n d) : S n d :=
  ⟨Finsupp.equivFunOnFinite.symm (fun i => (a.1 i).val), by
    change ((Finsupp.equivFunOnFinite.symm (fun i => (a.1 i).val)).sum fun _ e => e) ≤ d
    rw [sum_eq]
    simpa using a.2⟩

def ofS (n d : ℕ) (m : S n d) : OMA.S_mo_124968.Exponent n d :=
  ⟨fun i => ⟨m.1 i, Nat.lt_succ_of_le (le_trans
      (Finset.single_le_sum (fun j _ => Nat.zero_le (m.1 j)) (Finset.mem_univ i))
      ((sum_eq n m.1).symm.le.trans m.2))⟩, by
    have h := m.2
    change (m.1.sum fun _ e => e) ≤ d at h
    rw [sum_eq] at h
    simpa using h⟩

def σ (n d : ℕ) : OMA.S_mo_124968.Exponent n d ≃ S n d where
  toFun := toS n d
  invFun := ofS n d
  left_inv a := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    simp [toS, ofS]
  right_inv m := by
    apply Subtype.ext
    ext i
    simp [toS, ofS]

def E (n d : ℕ) : OMA.S_mo_124968.Poly n d ≃ₗ[ℚ] V n d :=
  letI := (finite_S n d).fintype
  (LinearEquiv.funCongrLeft ℚ ℚ (σ n d).symm).trans (b0 n d).equivFun.symm

lemma E_val (n d : ℕ) (p : OMA.S_mo_124968.Poly n d) :
    letI := (finite_S n d).fintype
    (E n d p).1 = ∑ i : S n d, p ((σ n d).symm i) • MvPolynomial.monomial i.1 (1 : ℚ) := by
  letI := (finite_S n d).fintype
  show ((b0 n d).equivFun.symm (fun i => p ((σ n d).symm i))).1 = _
  rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Submodule.coe_smul, b0_val]

lemma E_eval (n d : ℕ) (p : OMA.S_mo_124968.Poly n d) (x : Fin n → ℕ) :
    MvPolynomial.eval (fun i => (x i : ℚ)) (E n d p).1 =
      ∑ a : OMA.S_mo_124968.Exponent n d, p a * (∏ i : Fin n, (x i : ℚ) ^ (a.val i).val) := by
  classical
  letI := (finite_S n d).fintype
  rw [E_val, map_sum]
  symm
  apply Fintype.sum_equiv (σ n d)
  intro a
  rw [MvPolynomial.smul_eval, MvPolynomial.eval_monomial, Finsupp.prod_pow, Equiv.symm_apply_apply]
  simp [σ, toS]

lemma mem_W_iff (n d : ℕ) (p : OMA.S_mo_124968.Poly n d) :
    E n d p ∈ W n d ↔ p ∈ OMA.S_mo_124968.nonnegative n d := by
  classical
  unfold OMA.S_mo_124968.nonnegative
  simp only [W, Set.mem_setOf_eq, E_eval]

lemma continuous_E (n d : ℕ) :
    @Continuous _ (V n d) _ (coefficientTopology n d) (E n d) := by
  letI : TopologicalSpace (V n d) := coefficientTopology n d
  change Continuous (E n d)
  apply continuous_induced_rng.2
  apply continuous_pi
  intro m
  exact LinearMap.continuous_on_pi
    ((MvPolynomial.lcoeff ℚ m).comp
      ((MvPolynomial.restrictTotalDegree (Fin n) ℚ d).subtype.comp (E n d).toLinearMap))

end

end Src.S_mo_124968.Bridge

open Src.S_mo_124968.Bridge in
theorem OMA.solution : type_of% @OMA.S_mo_124968.main := by
  intro n d p hp
  obtain ⟨Φ, hfin, hint, hpΦ, hsub⟩ :=
    Task.claim_holds n d (E n d p) ((mem_W_iff n d p).2 hp)
  have hnef : OMA.S_mo_124968.nef n d
      ((fun φ : Module.Dual ℚ (Src.S_mo_124968.V n d) => φ.comp (E n d).toLinearMap) '' Φ) =
      E n d ⁻¹' Src.S_mo_124968.nef n d Φ := by
    ext q
    simp [OMA.S_mo_124968.nef, Src.S_mo_124968.nef]
  refine ⟨(fun φ : Module.Dual ℚ (Src.S_mo_124968.V n d) => φ.comp (E n d).toLinearMap) '' Φ,
    hfin.image _, ?_, ?_, ?_⟩
  · rw [hnef]
    obtain ⟨v, hv⟩ := hint
    refine ⟨(E n d).symm v, ?_⟩
    apply @preimage_interior_subset_interior_preimage _ _ _
      (Src.S_mo_124968.coefficientTopology n d) _ _ (continuous_E n d)
    simpa using hv
  · rw [hnef]
    exact hpΦ
  · rw [hnef]
    intro q hq
    exact (mem_W_iff n d q).1 (hsub hq)
