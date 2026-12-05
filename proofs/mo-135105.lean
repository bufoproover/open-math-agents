import OMAStatements.S_mo_135105
import Mathlib

/-!
# interpolation with derivative of rational fraction

Source: https://mathoverflow.net/questions/135105
Credit: @tbarton16

Let `P, Q` be coprime complex polynomials, and let `A, B` be coprime
complex polynomials such that `A / B = (P / Q)'` as rational functions.
Both denominators are nonzero polynomials. Set `n = deg A`, where the
degree is finite, so `A` is nonzero. Choose arbitrary distinct complex
nodes `z_i`, indexed by `0 ≤ i ≤ n`, with `Q(z_i) ≠ 0`, and write
`a_i = (P / Q)'(z_i)`.

For every `ε > 0`, must there be a `δ > 0` such that every family of
complex values `ã_i` with `∑_{i=0}^n |a_i - ã_i| < δ` is realized by
complex polynomials `P̃, Q̃` of the same degrees as `P, Q`, respectively,
with combined coefficient error less than `ε`? The coefficient error
sums the absolute differences from index zero through the original
degree of each polynomial. A solution must have `Q̃(z_i) ≠ 0` and
`(P̃ / Q̃)'(z_i) = ã_i` at every node. The rational-function identity
and the interpolation equations are written using the quotient rule
with denominators cleared.
-/

namespace Src.S_mo_135105

open scoped BigOperators

noncomputable def quotientDerivativeNumerator (P Q : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.derivative P * Q - P * Polynomial.derivative Q

def Claim : Prop :=
    ∀ (P Q A B : Polynomial ℂ) (n : ℕ) (z : Fin (n + 1) → ℂ),
      IsCoprime P Q → IsCoprime A B →
      Q ≠ 0 → B ≠ 0 →
      A * Q ^ 2 = B * quotientDerivativeNumerator P Q →
      A.degree = (n : WithBot ℕ) →
      Function.Injective z → (∀ i, Q.eval (z i) ≠ 0) →
      let a : Fin (n + 1) → ℂ := fun i =>
        (quotientDerivativeNumerator P Q).eval (z i) / (Q.eval (z i)) ^ 2
      ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ a₁ : Fin (n + 1) → ℂ, (∑ i, ‖a i - a₁ i‖) < δ →
            ∃ P₁ Q₁ : Polynomial ℂ,
              P₁.degree = P.degree ∧ Q₁.degree = Q.degree ∧
              ((∑ j ∈ Finset.range (P.natDegree + 1), ‖P₁.coeff j - P.coeff j‖) +
                (∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q₁.coeff j - Q.coeff j‖) < ε) ∧
              ∀ i, Q₁.eval (z i) ≠ 0 ∧
                (quotientDerivativeNumerator P₁ Q₁).eval (z i) =
                  a₁ i * (Q₁.eval (z i)) ^ 2 

end Src.S_mo_135105


open Polynomial
open scoped BigOperators

noncomputable section

/-- The denominator in our counterexample. -/
def Q0 : Polynomial ℂ := 1 + X ^ 2 - X ^ 3
/-- The numerator in our counterexample. -/
def P0 : Polynomial ℂ := 1 + X - X ^ 4
/-- The auxiliary polynomial whose roots give the interpolation nodes. -/
def A0 : Polynomial ℂ := X ^ 3 - 1
/-- The Wronskian factor. -/
def W0 : Polynomial ℂ := derivative A0 * Q0 - A0 * derivative Q0
/-- The product whose roots are the nodes. -/
def Z0 : Polynomial ℂ := A0 * W0
/-- The derivative numerator. -/
def N0 : Polynomial ℂ := derivative P0 * Q0 - P0 * derivative Q0

lemma W0_eq : W0 = X ^ 4 + 2 * X := by
  unfold W0 A0 Q0
  simp [derivative_add, derivative_sub, derivative_one, derivative_X, derivative_pow, map_natCast, C_ofNat]
  ring_nf

lemma Z0_eq : Z0 = X * (X ^ 3 - 1) * (X ^ 3 + 2) := by
  unfold Z0
  rw [W0_eq]
  unfold A0
  ring

lemma N0_eq : N0 = X ^ 6 - 2 * X ^ 5 - 2 * X ^ 3 + 2 * X ^ 2 - 2 * X + 1 := by
  unfold N0 P0 Q0
  simp [derivative_add, derivative_sub, derivative_one, derivative_X, derivative_pow, map_natCast, C_ofNat]
  ring_nf

lemma isCoprime_of_no_common_root {p q : Polynomial ℂ}
    (h : ∀ a : ℂ, p.eval a = 0 → q.eval a ≠ 0) : IsCoprime p q := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) (K := ℂ)]
  intro a
  by_cases hp : p.eval a = 0
  · right
    simpa using h a hp
  · left
    simpa using hp

lemma Q0_separable : Q0.Separable := by
  rw [separable_def]
  apply isCoprime_of_no_common_root
  intro a ha
  have hd : (derivative Q0).eval a = a * (2 - 3 * a) := by
    unfold Q0
    simp [derivative_add, derivative_sub, derivative_one, derivative_X, derivative_pow, C_ofNat]
    ring
  intro hderiv
  rw [hd] at hderiv
  rcases mul_eq_zero.mp hderiv with rfl | h23
  · unfold Q0 at ha
    simp at ha
  · have h3 : (3 : ℂ) * a = 2 := by
      linear_combination -h23
    have ha2 : a = 2 / 3 := by
      linear_combination (1 / 3 : ℂ) * h3
    rw [ha2] at ha
    norm_num [Q0] at ha

lemma A0_separable : A0.Separable := by
  rw [separable_def]
  apply isCoprime_of_no_common_root
  intro a ha
  have hd : (derivative A0).eval a = 3 * a ^ 2 := by
    unfold A0
    simp [derivative_sub, derivative_one, derivative_X, derivative_pow, C_ofNat]
  intro hderiv
  rw [hd] at hderiv
  have ha0 : a = 0 := by
    have h3 : (3 : ℂ) ≠ 0 := by norm_num
    have := (mul_eq_zero.mp hderiv).resolve_left h3
    exact (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp this
  subst ha0
  unfold A0 at ha
  simp at ha

/-- The other cubic factor of the nodes polynomial. -/
def C0 : Polynomial ℂ := X ^ 3 + 2

lemma C0_separable : C0.Separable := by
  rw [separable_def]
  apply isCoprime_of_no_common_root
  intro a ha
  have hd : (derivative C0).eval a = 3 * a ^ 2 := by
    unfold C0
    simp [derivative_add, derivative_one, derivative_X, derivative_pow, C_ofNat]
  intro hderiv
  rw [hd] at hderiv
  have ha0 : a = 0 := by
    have h3 : (3 : ℂ) ≠ 0 := by norm_num
    have := (mul_eq_zero.mp hderiv).resolve_left h3
    exact (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp this
  subst ha0
  unfold C0 at ha
  norm_num at ha

lemma X_coprime_A0 : IsCoprime X A0 := by
  apply isCoprime_of_no_common_root
  intro a ha
  simp at ha
  subst ha
  unfold A0
  simp

lemma X_coprime_C0 : IsCoprime X C0 := by
  apply isCoprime_of_no_common_root
  intro a ha
  simp at ha
  subst ha
  unfold C0
  norm_num

lemma A0_coprime_C0 : IsCoprime A0 C0 := by
  apply isCoprime_of_no_common_root
  intro a ha
  have ha3 : a ^ 3 = 1 := by
    have h : a ^ 3 - 1 = 0 := by simpa [A0] using ha
    exact sub_eq_zero.mp h
  intro hc
  have hc3 : a ^ 3 = -2 := by
    have h : a ^ 3 + 2 = 0 := by simpa [C0] using hc
    have := add_eq_zero_iff_eq_neg.mp h
    exact this
  rw [ha3] at hc3
  norm_num at hc3

lemma Z0_eq' : Z0 = X * (A0 * C0) := by
  rw [Z0_eq]
  unfold A0 C0
  ring

lemma Z0_separable : Z0.Separable := by
  rw [Z0_eq']
  have hAC : (A0 * C0).Separable := Separable.mul A0_separable C0_separable A0_coprime_C0
  have hX : IsCoprime X (A0 * C0) := IsCoprime.mul_right X_coprime_A0 X_coprime_C0
  exact Separable.mul separable_X hAC hX

lemma P0_coprime_Q0 : IsCoprime P0 Q0 := by
  refine ⟨1 - X, X ^ 2, ?_⟩
  unfold P0 Q0
  ring

lemma Q0_coprime_N0 : IsCoprime Q0 N0 := by
  apply isCoprime_of_no_common_root
  intro a ha
  have hP : P0.eval a ≠ 0 := by
    rcases aeval_ne_zero_of_isCoprime P0_coprime_Q0 a with hp | hq
    · simpa using hp
    · exfalso
      exact hq (by simpa using ha)
  have hd : (derivative Q0).eval a ≠ 0 := by
    have := Q0_separable.aeval_derivative_ne_zero (x := a) (by simpa using ha)
    simpa using this
  unfold N0
  simp [ha]
  exact ⟨hP, hd⟩

lemma N0_coprime_Q0_sq : IsCoprime N0 (Q0 ^ 2) := by
  exact (Q0_coprime_N0.symm).pow_right

lemma Q0_natDegree : Q0.natDegree = 3 := by
  unfold Q0
  compute_degree!

lemma P0_natDegree : P0.natDegree = 4 := by
  unfold P0
  compute_degree!

lemma N0_natDegree : N0.natDegree = 6 := by
  rw [N0_eq]
  compute_degree!

lemma Z0_natDegree : Z0.natDegree = 7 := by
  rw [Z0_eq]
  compute_degree!

lemma exists_nodes {p : Polynomial ℂ} (hdeg : p.natDegree = 7)
    (hsep : p.Separable) :
    ∃ z : Fin 7 → ℂ, Function.Injective z ∧ (∀ i, p.eval (z i) = 0) ∧
      ∀ a : ℂ, p.eval a = 0 → ∃ i, z i = a := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    norm_num at hdeg
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hcardroots : p.roots.card = 7 := by
    rw [← hsplit.natDegree_eq_card_roots, hdeg]
  have hnodup : p.roots.Nodup := nodup_roots hsep
  have hcard : Fintype.card ↥p.roots.toFinset = 7 := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup, hcardroots]
  let e : ↥p.roots.toFinset ≃ Fin 7 := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => (e.symm i : ℂ), ?_, ?_, ?_⟩
  · intro i j h
    apply e.symm.injective
    exact Subtype.ext h
  · intro i
    have hmem : (e.symm i : ℂ) ∈ p.roots.toFinset := (e.symm i).property
    have hroot : (e.symm i : ℂ) ∈ p.roots := Multiset.mem_toFinset.mp hmem
    exact (mem_roots hp0).mp hroot
  · intro a ha
    have hroot : a ∈ p.roots := (mem_roots hp0).mpr ha
    have hmem : a ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr hroot
    refine ⟨e ⟨a, hmem⟩, ?_⟩
    simp [e]

lemma Z0_coprime_Q0 : IsCoprime Z0 Q0 := by
  apply isCoprime_of_no_common_root
  intro a hz hq
  rw [Z0_eq'] at hz
  simp only [eval_mul, eval_X] at hz
  rcases mul_eq_zero.mp hz with ha0 | hAC
  · subst ha0
    norm_num [Q0] at hq
  · rcases mul_eq_zero.mp hAC with hA | hC
    · have ha3 : a ^ 3 = 1 := by
        have h : a ^ 3 - 1 = 0 := by simpa [A0] using hA
        exact sub_eq_zero.mp h
      have hane : a ≠ 0 := by
        intro h
        rw [h] at ha3
        norm_num at ha3
      have : Q0.eval a = a ^ 2 := by
        unfold Q0
        simp [ha3]
      rw [this] at hq
      exact hane ((pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hq)
    · have ha3 : a ^ 3 = -2 := by
        have h : a ^ 3 + 2 = 0 := by simpa [C0] using hC
        exact add_eq_zero_iff_eq_neg.mp h
      have h2 : a ^ 2 = -3 := by
        have h : 1 + a ^ 2 - a ^ 3 = 0 := by simpa [Q0] using hq
        rw [ha3] at h
        linear_combination h
      have h6a : a ^ 6 = 4 := by
        calc
          a ^ 6 = (a ^ 3) ^ 2 := by ring
          _ = (-2 : ℂ) ^ 2 := by rw [ha3]
          _ = 4 := by norm_num
      have h6b : a ^ 6 = -27 := by
        calc
          a ^ 6 = (a ^ 2) ^ 3 := by ring
          _ = (-3 : ℂ) ^ 3 := by rw [h2]
          _ = -27 := by norm_num
      rw [h6a] at h6b
      norm_num at h6b

/-- The line in the fiber over the nodes. -/
def Pl (t : ℂ) : Polynomial ℂ := P0 + C t * X * A0
/-- The denominator along the line. -/
def Ql (t : ℂ) : Polynomial ℂ := Q0 + C t * A0
/-- The derivative numerator along the line. -/
def Nl (t : ℂ) : Polynomial ℂ := Src.S_mo_135105.quotientDerivativeNumerator (Pl t) (Ql t)

lemma line_identity (t : ℂ) :
    Nl t * Q0 ^ 2 - N0 * Ql t ^ 2 = C t * (2 * Q0 + C t * A0) * Z0 := by
  unfold Nl Pl Ql Src.S_mo_135105.quotientDerivativeNumerator N0 P0 Q0 A0
  rw [Z0_eq]
  simp [derivative_add, derivative_sub, derivative_mul, derivative_one, derivative_X,
    derivative_pow, derivative_C, C_ofNat]
  ring

/-- The slice space: one line parameter and six transverse parameters. -/
abbrev Slice := ℂ × (Fin 6 → ℂ)

/-- The line-parameter coordinate. -/
def sliceFst : Slice →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (Fin 6 → ℂ)
/-- The `i`-th transverse coordinate. -/
def sliceCoord (i : Fin 6) : Slice →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ ℂ (Fin 6 → ℂ))

/-- Linear part of the numerator's value at `z`. -/
def LPz (z : ℂ) : Slice →L[ℂ] ℂ :=
  (z * A0.eval z) • sliceFst + sliceCoord 0 + z • sliceCoord 1 + z ^ 3 • sliceCoord 2
/-- Linear part of the denominator's value at `z`. -/
def LQz (z : ℂ) : Slice →L[ℂ] ℂ :=
  A0.eval z • sliceFst + sliceCoord 3 + z • sliceCoord 4 + z ^ 3 • sliceCoord 5
/-- Linear part of the numerator's derivative at `z`. -/
def LPdz (z : ℂ) : Slice →L[ℂ] ℂ :=
  (A0.eval z + z * (derivative A0).eval z) • sliceFst + sliceCoord 1 +
    (3 * z ^ 2) • sliceCoord 2
/-- Linear part of the denominator's derivative at `z`. -/
def LQdz (z : ℂ) : Slice →L[ℂ] ℂ :=
  (derivative A0).eval z • sliceFst + sliceCoord 4 + (3 * z ^ 2) • sliceCoord 5

/-- The numerator's value function. -/
def Pval (z : ℂ) (x : Slice) : ℂ := P0.eval z + LPz z x
/-- The denominator's value function. -/
def Qval (z : ℂ) (x : Slice) : ℂ := Q0.eval z + LQz z x
/-- The numerator's derivative value function. -/
def Pder (z : ℂ) (x : Slice) : ℂ := (derivative P0).eval z + LPdz z x
/-- The denominator's derivative value function. -/
def Qder (z : ℂ) (x : Slice) : ℂ := (derivative Q0).eval z + LQdz z x
/-- The derivative numerator's value function. -/
def Nval (z : ℂ) (x : Slice) : ℂ := Pder z x * Qval z x - Pval z x * Qder z x
/-- The value function at one node. -/
def Fval (z : ℂ) (x : Slice) : ℂ := Nval z x / Qval z x ^ 2

/-- The derivative of the numerator's derivative numerator. -/
def DNL (z : ℂ) : Slice →L[ℂ] ℂ :=
  (derivative P0).eval z • LQz z + Q0.eval z • LPdz z -
    P0.eval z • LQdz z - (derivative Q0).eval z • LPz z
/-- The derivative of the value function at the base point. -/
def DF (z : ℂ) : Slice →L[ℂ] ℂ :=
  (Q0.eval z ^ 3)⁻¹ •
    (Q0.eval z • DNL z - (2 * N0.eval z) • LQz z)

lemma hasFDerivAt_Fval {z : ℂ} (hz : Q0.eval z ≠ 0) :
    HasFDerivAt (Fval z) (DF z) 0 := by
  have hP : HasFDerivAt (Pval z) (LPz z) 0 := (LPz z).hasFDerivAt.const_add _
  have hQ : HasFDerivAt (Qval z) (LQz z) 0 := (LQz z).hasFDerivAt.const_add _
  have hPd : HasFDerivAt (Pder z) (LPdz z) 0 := (LPdz z).hasFDerivAt.const_add _
  have hQd : HasFDerivAt (Qder z) (LQdz z) 0 := (LQdz z).hasFDerivAt.const_add _
  have hN : HasFDerivAt (Nval z) (DNL z) 0 := by
    have h := (hPd.mul hQ).sub (hP.mul hQd)
    apply h.congr_fderiv
    unfold DNL
    have hq0 : Qval z 0 = Q0.eval z := by simp [Qval]
    have hp0 : Pval z 0 = P0.eval z := by simp [Pval]
    have hpd0 : Pder z 0 = (derivative P0).eval z := by simp [Pder]
    have hqd0 : Qder z 0 = (derivative Q0).eval z := by simp [Qder]
    rw [hq0, hp0, hpd0, hqd0]
    abel
  have hQ2 : HasFDerivAt (fun x => Qval z x ^ 2) ((2 • Qval z 0 ^ (2 - 1)) • LQz z) 0 :=
    hQ.pow 2
  have hne2 : Qval z 0 ^ 2 ≠ 0 := by
    have : Qval z 0 = Q0.eval z := by simp [Qval]
    rw [this]
    exact pow_ne_zero _ hz
  have hInv := (hasFDerivAt_inv hne2).comp 0 hQ2
  have hF := hN.mul hInv
  have hcongr : HasFDerivAt (fun x => Nval z x * (Qval z x ^ 2)⁻¹) (DF z) 0 :=
    hF.congr_fderiv (by
    apply ContinuousLinearMap.ext
    intro x
    have hq0 : Qval z 0 = Q0.eval z := by simp [Qval]
    have hn0 : Nval z 0 = N0.eval z := by
      simp [Nval, Pder, Qval, Pval, Qder, N0, Src.S_mo_135105.quotientDerivativeNumerator]
    unfold DF
    simp [hq0, hn0, ContinuousLinearMap.toSpanSingleton_apply, smul_apply]
    field_simp [hz]
    ring)
  change HasFDerivAt (fun x => Nval z x * (Qval z x ^ 2)⁻¹) (DF z) 0
  exact hcongr

lemma contDiffAt_Fval {z : ℂ} (hz : Q0.eval z ≠ 0) :
    ContDiffAt ℂ 1 (Fval z) 0 := by
  have hQ0 : Qval z 0 ≠ 0 := by simpa [Qval] using hz
  have hLPz : ContDiffAt ℂ 1 (fun x => LPz z x) 0 := (LPz z).contDiff.contDiffAt
  have hLQz : ContDiffAt ℂ 1 (fun x => LQz z x) 0 := (LQz z).contDiff.contDiffAt
  have hLPdz : ContDiffAt ℂ 1 (fun x => LPdz z x) 0 := (LPdz z).contDiff.contDiffAt
  have hLQdz : ContDiffAt ℂ 1 (fun x => LQdz z x) 0 := (LQdz z).contDiff.contDiffAt
  have hP : ContDiffAt ℂ 1 (Pval z) 0 := contDiffAt_const.add hLPz
  have hQ : ContDiffAt ℂ 1 (Qval z) 0 := contDiffAt_const.add hLQz
  have hPd : ContDiffAt ℂ 1 (Pder z) 0 := contDiffAt_const.add hLPdz
  have hQd : ContDiffAt ℂ 1 (Qder z) 0 := contDiffAt_const.add hLQdz
  have hN : ContDiffAt ℂ 1 (Nval z) 0 := (hPd.mul hQ).sub (hP.mul hQd)
  have hQ2 : ContDiffAt ℂ 1 (fun x => Qval z x ^ 2) 0 := hQ.pow 2
  exact hN.div hQ2 (pow_ne_zero _ hQ0)

lemma hasStrictFDerivAt_Fval {z : ℂ} (hz : Q0.eval z ≠ 0) :
    HasStrictFDerivAt (Fval z) (DF z) 0 :=
  (contDiffAt_Fval hz).hasStrictFDerivAt' (hasFDerivAt_Fval hz) one_ne_zero

/-- The value map on all nodes. -/
def Ffull (z : Fin 7 → ℂ) (x : Slice) : Fin 7 → ℂ := fun i => Fval (z i) x
/-- The derivative of the value map. -/
def DFfull (z : Fin 7 → ℂ) : Slice →L[ℂ] (Fin 7 → ℂ) :=
  ContinuousLinearMap.pi (fun i => DF (z i))

lemma hasStrictFDerivAt_Ffull {z : Fin 7 → ℂ} (hz : ∀ i, Q0.eval (z i) ≠ 0) :
    HasStrictFDerivAt (Ffull z) (DFfull z) 0 :=
  hasStrictFDerivAt_pi.2 (fun i => hasStrictFDerivAt_Fval (hz i))

lemma hasFDerivAt_Ffull {z : Fin 7 → ℂ} (hz : ∀ i, Q0.eval (z i) ≠ 0) :
    HasFDerivAt (Ffull z) (DFfull z) 0 :=
  (hasStrictFDerivAt_Ffull hz).hasFDerivAt

/-- The numerator polynomial parametrized by the slice. -/
def sliceP (x : Slice) : Polynomial ℂ :=
  Pl x.1 + C (x.2 0) + C (x.2 1) * X + C (x.2 2) * X ^ 3
/-- The denominator polynomial parametrized by the slice. -/
def sliceQ (x : Slice) : Polynomial ℂ :=
  Ql x.1 + C (x.2 3) + C (x.2 4) * X + C (x.2 5) * X ^ 3

lemma sliceP_eval (x : Slice) (z : ℂ) : (sliceP x).eval z = Pval z x := by
  simp [sliceP, Pl, Pval, LPz, sliceFst, sliceCoord]
  ring

lemma sliceQ_eval (x : Slice) (z : ℂ) : (sliceQ x).eval z = Qval z x := by
  simp [sliceQ, Ql, Qval, LQz, sliceFst, sliceCoord]
  ring

lemma sliceP_derivative_eval (x : Slice) (z : ℂ) :
    (derivative (sliceP x)).eval z = Pder z x := by
  simp [sliceP, Pl, Pder, LPdz, sliceFst, sliceCoord, derivative_add, derivative_mul,
    derivative_X, derivative_pow, derivative_C]
  ring

lemma sliceQ_derivative_eval (x : Slice) (z : ℂ) :
    (derivative (sliceQ x)).eval z = Qder z x := by
  simp [sliceQ, Ql, Qder, LQdz, sliceFst, sliceCoord, derivative_add, derivative_mul,
    derivative_X, derivative_pow, derivative_C]
  ring

lemma sliceN_eval (x : Slice) (z : ℂ) :
    (Src.S_mo_135105.quotientDerivativeNumerator (sliceP x) (sliceQ x)).eval z = Nval z x := by
  simp [Src.S_mo_135105.quotientDerivativeNumerator, Nval, sliceP_derivative_eval,
    sliceQ_eval, sliceP_eval, sliceQ_derivative_eval]

lemma sliceF_eq (x : Slice) (z : ℂ) :
    (Src.S_mo_135105.quotientDerivativeNumerator (sliceP x) (sliceQ x)).eval z /
        (sliceQ x).eval z ^ 2 = Fval z x := by
  rw [sliceN_eval, sliceQ_eval]
  rfl

lemma sliceP_line (t : ℂ) : sliceP (t, 0) = Pl t := by
  simp [sliceP]

lemma sliceQ_line (t : ℂ) : sliceQ (t, 0) = Ql t := by
  simp [sliceQ]

lemma N0_eq_quotient :
    N0 = Src.S_mo_135105.quotientDerivativeNumerator P0 Q0 := rfl

lemma line_fiber {t z : ℂ} (hzQ : Q0.eval z ≠ 0) (hzZ : Z0.eval z = 0)
    (hQt : (Ql t).eval z ≠ 0) :
    Fval z (t, 0) = N0.eval z / Q0.eval z ^ 2 := by
  have hid := congrArg (fun p : Polynomial ℂ => p.eval z) (line_identity t)
  simp [hzZ] at hid
  have hN : Nl t = Src.S_mo_135105.quotientDerivativeNumerator (Pl t) (Ql t) := rfl
  have hF : Fval z (t, 0) = (Nl t).eval z / (Ql t).eval z ^ 2 := by
    rw [← sliceF_eq (t, 0) z, sliceP_line, sliceQ_line, hN]
  rw [hF]
  apply (div_eq_div_iff (pow_ne_zero _ hQt) (pow_ne_zero _ hzQ)).2
  have hsub : (Nl t).eval z * Q0.eval z ^ 2 - N0.eval z * (Ql t).eval z ^ 2 = 0 := by
    simpa [eval_mul, eval_sub, eval_pow] using hid
  exact sub_eq_zero.mp hsub

lemma line_fiber_full {z : Fin 7 → ℂ} {t : ℂ} (hzQ : ∀ i, Q0.eval (z i) ≠ 0)
    (hzZ : ∀ i, Z0.eval (z i) = 0) (hQt : ∀ i, (Ql t).eval (z i) ≠ 0) :
    Ffull z (t, 0) = fun i => N0.eval (z i) / Q0.eval (z i) ^ 2 := by
  funext i
  exact line_fiber (hzQ i) (hzZ i) (hQt i)

/-- The transverse numerator perturbation. -/
def upoly (ds : Fin 6 → ℂ) : Polynomial ℂ := C (ds 0) + C (ds 1) * X + C (ds 2) * X ^ 3
/-- The transverse denominator perturbation. -/
def vpoly (ds : Fin 6 → ℂ) : Polynomial ℂ := C (ds 3) + C (ds 4) * X + C (ds 5) * X ^ 3
/-- The Wronskian numerator of a transverse direction. -/
def rpoly (ds : Fin 6 → ℂ) : Polynomial ℂ := upoly ds * Q0 - vpoly ds * P0
/-- The logarithmic derivative expression whose values give directional derivatives. -/
def Lpoly (ds : Fin 6 → ℂ) : Polynomial ℂ :=
  Q0 * derivative (rpoly ds) - 2 * derivative Q0 * rpoly ds

lemma transverse_identity (ds : Fin 6 → ℂ) :
    Q0 * ((derivative P0) * vpoly ds + Q0 * derivative (upoly ds) -
        P0 * derivative (vpoly ds) - (derivative Q0) * upoly ds) - 2 * N0 * vpoly ds =
      Lpoly ds := by
  unfold Lpoly rpoly N0
  simp [derivative_mul, derivative_sub]
  ring

lemma LPz_transverse (ds : Fin 6 → ℂ) (z : ℂ) : LPz z (0, ds) = (upoly ds).eval z := by
  simp [LPz, sliceFst, sliceCoord, upoly]
  ring

lemma LQz_transverse (ds : Fin 6 → ℂ) (z : ℂ) : LQz z (0, ds) = (vpoly ds).eval z := by
  simp [LQz, sliceFst, sliceCoord, vpoly]
  ring

lemma LPdz_transverse (ds : Fin 6 → ℂ) (z : ℂ) :
    LPdz z (0, ds) = (derivative (upoly ds)).eval z := by
  simp [LPdz, sliceFst, sliceCoord, upoly, derivative_add, derivative_mul, derivative_X,
    derivative_pow, derivative_C]
  ring

lemma LQdz_transverse (ds : Fin 6 → ℂ) (z : ℂ) :
    LQdz z (0, ds) = (derivative (vpoly ds)).eval z := by
  simp [LQdz, sliceFst, sliceCoord, vpoly, derivative_add, derivative_mul, derivative_X,
    derivative_pow, derivative_C]
  ring

lemma DNL_transverse (ds : Fin 6 → ℂ) (z : ℂ) :
    DNL z (0, ds) = ((derivative P0) * vpoly ds + Q0 * derivative (upoly ds) -
      P0 * derivative (vpoly ds) - (derivative Q0) * upoly ds).eval z := by
  unfold DNL
  simp [LQz_transverse, LPdz_transverse, LQdz_transverse, LPz_transverse]

lemma DF_transverse (ds : Fin 6 → ℂ) (z : ℂ) :
    DF z (0, ds) = (Lpoly ds).eval z / Q0.eval z ^ 3 := by
  have hid := congrArg (fun p : Polynomial ℂ => p.eval z) (transverse_identity ds)
  unfold DF
  simp [DNL_transverse, LQz_transverse, div_eq_mul_inv]
  rw [← hid]
  simp [eval_mul, eval_sub]
  ring

lemma Z0_ne_zero : Z0 ≠ 0 := by
  intro h
  have hd := Z0_natDegree
  rw [h, natDegree_zero] at hd
  norm_num at hd

lemma Z0_dvd_of_vanishes {q : Polynomial ℂ} {z : Fin 7 → ℂ}
    (hzall : ∀ a : ℂ, Z0.eval a = 0 → ∃ i, z i = a)
    (hq : ∀ i, q.eval (z i) = 0) : Z0 ∣ q := by
  by_cases hq0 : q = 0
  · rw [hq0]
    exact dvd_zero _
  · apply (IsAlgClosed.splits Z0).dvd_of_roots_le_roots Z0_ne_zero
    apply Multiset.le_iff_count.2
    intro a
    by_cases ha : a ∈ Z0.roots
    · have haev : Z0.eval a = 0 := (mem_roots Z0_ne_zero).mp ha
      obtain ⟨i, rfl⟩ := hzall a haev
      have hmem : z i ∈ q.roots := (mem_roots hq0).mpr (hq i)
      have hcount1 : Multiset.count (z i) Z0.roots = 1 :=
        Multiset.count_eq_one_of_mem (nodup_roots Z0_separable) ha
      have hcount2 : 0 < Multiset.count (z i) q.roots := Multiset.count_pos.mpr hmem
      omega
    · have hzero : Multiset.count a Z0.roots = 0 := Multiset.count_eq_zero_of_notMem ha
      rw [hzero]
      exact Nat.zero_le _

/-- The quotient when dividing the transverse derivative numerator by `Z0`. -/
def Spoly (ds : Fin 6 → ℂ) : Polynomial ℂ :=
  C (-ds 2 + ds 4) + C (3 * ds 5) * X - C (ds 5) * X ^ 2
/-- The remainder when dividing the transverse derivative numerator by `Z0`. -/
def Rpoly (ds : Fin 6 → ℂ) : Polynomial ℂ :=
  C (ds 1 - ds 3 - ds 4) +
    C (-2 * ds 0 - 2 * ds 2 + 4 * ds 3) * X +
    C (3 * ds 0 + 3 * ds 2 - 3 * ds 3 + 3 * ds 4 + 3 * ds 5) * X ^ 2 +
    C (-2 * ds 0 + ds 1 - ds 3 - 3 * ds 4 - 6 * ds 5) * X ^ 3 +
    C (5 * ds 0 - ds 1 + 5 * ds 2 + ds 5) * X ^ 4 +
    C (-3 * ds 0 + 3 * ds 1 - 3 * ds 2 - 6 * ds 5) * X ^ 5 +
    C (-2 * ds 1 + ds 2 + 2 * ds 3 + ds 4 + 6 * ds 5) * X ^ 6

lemma Lpoly_eq_Z0_mul_S_add_R (ds : Fin 6 → ℂ) :
    Lpoly ds = Z0 * Spoly ds + Rpoly ds := by
  unfold Lpoly rpoly upoly vpoly Spoly Rpoly
  rw [Z0_eq]
  unfold Q0 P0
  simp [derivative_add, derivative_sub, derivative_mul, derivative_one, derivative_X,
    derivative_pow, derivative_C, C_ofNat]
  ring

lemma Rpoly_natDegree_lt (ds : Fin 6 → ℂ) : (Rpoly ds).natDegree < 7 := by
  unfold Rpoly
  compute_degree!

lemma Rpoly_eq_zero_of_dvd {ds : Fin 6 → ℂ} (h : Z0 ∣ Lpoly ds) : Rpoly ds = 0 := by
  have hR : Z0 ∣ Rpoly ds := by
    have hS : Z0 ∣ Z0 * Spoly ds := dvd_mul_right _ _
    have hsub : Z0 ∣ Lpoly ds - Z0 * Spoly ds := dvd_sub h hS
    have heq : Lpoly ds - Z0 * Spoly ds = Rpoly ds := by
      rw [Lpoly_eq_Z0_mul_S_add_R]
      abel
    rwa [heq] at hsub
  apply eq_zero_of_dvd_of_natDegree_lt hR
  rw [Z0_natDegree]
  exact Rpoly_natDegree_lt ds


lemma Rpoly_coeff0 (ds : Fin 6 → ℂ) : (Rpoly ds).coeff 0 = ds 1 - ds 3 - ds 4 := by
  unfold Rpoly
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, if_true, if_false]
  simp
lemma Rpoly_coeff1 (ds : Fin 6 → ℂ) :
    (Rpoly ds).coeff 1 = -2 * ds 0 - 2 * ds 2 + 4 * ds 3 := by
  unfold Rpoly
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, if_true, if_false]
  simp
lemma Rpoly_coeff2 (ds : Fin 6 → ℂ) :
    (Rpoly ds).coeff 2 = 3 * ds 0 + 3 * ds 2 - 3 * ds 3 + 3 * ds 4 + 3 * ds 5 := by
  unfold Rpoly
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, if_true, if_false]
  simp
lemma Rpoly_coeff3 (ds : Fin 6 → ℂ) :
    (Rpoly ds).coeff 3 = -2 * ds 0 + ds 1 - ds 3 - 3 * ds 4 - 6 * ds 5 := by
  unfold Rpoly
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, if_true, if_false]
  simp
lemma Rpoly_coeff4 (ds : Fin 6 → ℂ) :
    (Rpoly ds).coeff 4 = 5 * ds 0 - ds 1 + 5 * ds 2 + ds 5 := by
  unfold Rpoly
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, if_true, if_false]
  simp
lemma Rpoly_coeff5 (ds : Fin 6 → ℂ) :
    (Rpoly ds).coeff 5 = -3 * ds 0 + 3 * ds 1 - 3 * ds 2 - 6 * ds 5 := by
  unfold Rpoly
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, if_true, if_false]
  simp

lemma ds_eq_zero_of_Rpoly_eq_zero {ds : Fin 6 → ℂ} (hR : Rpoly ds = 0) :
    ∀ i, ds i = 0 := by
  have h0 : ds 1 - ds 3 - ds 4 = 0 := by
    have h := congrArg (fun p : Polynomial ℂ => p.coeff 0) hR
    simpa [Rpoly_coeff0] using h
  have h1 : -2 * ds 0 - 2 * ds 2 + 4 * ds 3 = 0 := by
    have h := congrArg (fun p : Polynomial ℂ => p.coeff 1) hR
    simpa [Rpoly_coeff1] using h
  have h2 : 3 * ds 0 + 3 * ds 2 - 3 * ds 3 + 3 * ds 4 + 3 * ds 5 = 0 := by
    have h := congrArg (fun p : Polynomial ℂ => p.coeff 2) hR
    simpa [Rpoly_coeff2] using h
  have h3 : -2 * ds 0 + ds 1 - ds 3 - 3 * ds 4 - 6 * ds 5 = 0 := by
    have h := congrArg (fun p : Polynomial ℂ => p.coeff 3) hR
    simpa [Rpoly_coeff3] using h
  have h4 : 5 * ds 0 - ds 1 + 5 * ds 2 + ds 5 = 0 := by
    have h := congrArg (fun p : Polynomial ℂ => p.coeff 4) hR
    simpa [Rpoly_coeff4] using h
  have h5 : -3 * ds 0 + 3 * ds 1 - 3 * ds 2 - 6 * ds 5 = 0 := by
    have h := congrArg (fun p : Polynomial ℂ => p.coeff 5) hR
    simpa [Rpoly_coeff5] using h
  have h1' : ds 0 + ds 2 = 2 * ds 3 := by
    linear_combination (-1 / 2 : ℂ) * h1
  have h2' : ds 3 + ds 4 + ds 5 = 0 := by
    linear_combination (1 / 3 : ℂ) * h2 - h1'
  have h0' : ds 3 + ds 4 = ds 1 := by
    linear_combination -h0
  have h5' : ds 5 = -ds 1 := by
    linear_combination h2' - h0'
  have h5'' : ds 0 + ds 2 = 3 * ds 1 := by
    linear_combination (-1 / 3 : ℂ) * h5 - 2 * h5'
  have h4' : (13 : ℂ) * ds 1 = 0 := by
    linear_combination h4 - 5 * h5'' - h5'
  have hs1 : ds 1 = 0 := by
    rcases mul_eq_zero.mp h4' with h | h
    · norm_num at h
    · exact h
  have hs5 : ds 5 = 0 := by
    rw [hs1, neg_zero] at h5'
    exact h5'
  have hs02 : ds 0 + ds 2 = 0 := by
    rw [hs1, mul_zero] at h5''
    exact h5''
  have hs3 : ds 3 = 0 := by
    rw [hs02] at h1'
    have h2z : (2 : ℂ) * ds 3 = 0 := h1'.symm
    rcases mul_eq_zero.mp h2z with h | h
    · norm_num at h
    · exact h
  have hs4 : ds 4 = 0 := by
    rw [hs3, zero_add] at h0'
    rw [hs1] at h0'
    exact h0'
  have hs0 : ds 0 = 0 := by
    rw [hs1, hs3, hs4, hs5] at h3
    simpa using h3
  have hs2 : ds 2 = 0 := by
    rw [hs0, zero_add] at hs02
    exact hs02
  intro i
  fin_cases i
  · exact hs0
  · exact hs1
  · exact hs2
  · exact hs3
  · exact hs4
  · exact hs5







lemma DFfull_transverse_injective {z : Fin 7 → ℂ} (hzQ : ∀ i, Q0.eval (z i) ≠ 0)
    (hzall : ∀ a : ℂ, Z0.eval a = 0 → ∃ i, z i = a)
    {ds : Fin 6 → ℂ} (h : DFfull z (0, ds) = 0) : ∀ i, ds i = 0 := by
  apply ds_eq_zero_of_Rpoly_eq_zero
  apply Rpoly_eq_zero_of_dvd
  apply Z0_dvd_of_vanishes hzall
  intro i
  have hi := congrFun h i
  simp [DFfull] at hi
  rw [DF_transverse] at hi
  rcases (div_eq_zero_iff.mp hi) with hL | hden
  · exact hL
  · exact absurd hden (pow_ne_zero _ (hzQ i))

/-- The transverse part of the derivative. -/
def Ds (z : Fin 7 → ℂ) : (Fin 6 → ℂ) →L[ℂ] (Fin 7 → ℂ) :=
  (DFfull z).comp (ContinuousLinearMap.inr ℂ ℂ (Fin 6 → ℂ))

lemma Ds_apply (z : Fin 7 → ℂ) (ds : Fin 6 → ℂ) : Ds z ds = DFfull z (0, ds) := rfl

lemma Ds_injective {z : Fin 7 → ℂ} (hzQ : ∀ i, Q0.eval (z i) ≠ 0)
    (hzall : ∀ a : ℂ, Z0.eval a = 0 → ∃ i, z i = a) : Function.Injective (Ds z) := by
  intro ds ds' h
  have h0 : Ds z (ds - ds') = 0 := by
    rw [map_sub, h, sub_self]
  have hall := DFfull_transverse_injective hzQ hzall (ds := ds - ds') (by simpa [Ds_apply] using h0)
  funext i
  have := hall i
  simpa using sub_eq_zero.mp this

lemma exists_projection {z : Fin 7 → ℂ} (hzQ : ∀ i, Q0.eval (z i) ≠ 0)
    (hzall : ∀ a : ℂ, Z0.eval a = 0 → ∃ i, z i = a) :
    ∃ G : (Fin 7 → ℂ) →L[ℂ] (Fin 6 → ℂ), ∃ ℓ : Fin 7 → ℂ,
      (∀ ds, G (Ds z ds) = ds) ∧ G ℓ = 0 ∧ ℓ ≠ 0 := by
  let f := (Ds z).toLinearMap
  have hinj : Function.Injective f := Ds_injective hzQ hzall
  let W := LinearMap.range f
  have hdimW : Module.finrank ℂ W = 6 := by
    rw [LinearMap.finrank_range_of_inj hinj]
    simp [Module.finrank_fintype_fun_eq_card]
  have hdimTot : Module.finrank ℂ (Fin 7 → ℂ) = 7 := by
    simp [Module.finrank_fintype_fun_eq_card]
  have hWne : W ≠ ⊤ := by
    intro htop
    have h7 : Module.finrank ℂ W = 7 := by
      rw [htop, finrank_top]
      exact hdimTot
    omega
  obtain ⟨L, hL⟩ := Submodule.exists_isCompl W
  have hLne : L ≠ ⊥ := by
    intro hbot
    apply hWne
    have hsup := hL.sup_eq_top
    simpa [hbot] using hsup
  obtain ⟨ℓ, hℓL, hℓ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLne
  refine ⟨LinearMap.toContinuousLinearMap (LinearMap.linearProjOfIsCompl L f hinj hL), ℓ, ?_, ?_, hℓ0⟩
  · intro ds
    change LinearMap.linearProjOfIsCompl L f hinj hL (f ds) = ds
    exact LinearMap.linearProjOfIsCompl_apply_left _ _ _ _ _
  · change LinearMap.linearProjOfIsCompl L f hinj hL ℓ = 0
    exact LinearMap.linearProjOfIsCompl_apply_right' _ _ _ _ _ hℓL

/-- The second coordinate of the slice. -/
def sliceSnd : Slice →L[ℂ] (Fin 6 → ℂ) := ContinuousLinearMap.snd ℂ ℂ (Fin 6 → ℂ)
/-- The base values at the nodes. -/
def baseA (z : Fin 7 → ℂ) : Fin 7 → ℂ := fun i => N0.eval (z i) / Q0.eval (z i) ^ 2
/-- The augmented map used to prove local injectivity. -/
def Phi (z : Fin 7 → ℂ) (G : (Fin 7 → ℂ) →L[ℂ] (Fin 6 → ℂ)) (x : Slice) : Slice :=
  (x.1, G (Ffull z x - baseA z))
/-- The derivative of `Phi`. -/
def DPhi (z : Fin 7 → ℂ) (G : (Fin 7 → ℂ) →L[ℂ] (Fin 6 → ℂ)) : Slice →L[ℂ] Slice :=
  sliceFst.prod (G.comp (DFfull z))
/-- The inverse of the derivative of `Phi`. -/
def DPhiInv (z : Fin 7 → ℂ) (G : (Fin 7 → ℂ) →L[ℂ] (Fin 6 → ℂ)) : Slice →L[ℂ] Slice :=
  sliceFst.prod (sliceSnd - sliceFst.smulRight (G (DFfull z (1, 0))))

lemma hasStrictFDerivAt_Phi {z : Fin 7 → ℂ} (hzQ : ∀ i, Q0.eval (z i) ≠ 0)
    (G : (Fin 7 → ℂ) →L[ℂ] (Fin 6 → ℂ)) :
    HasStrictFDerivAt (Phi z G) (DPhi z G) 0 := by
  have hF := hasStrictFDerivAt_Ffull hzQ
  have hsub := hF.sub_const (baseA z)
  have hG := (G.hasStrictFDerivAt).comp 0 hsub
  have hfst := sliceFst.hasStrictFDerivAt (x := (0 : Slice))
  exact hfst.prodMk hG

lemma DFfull_decomp (z : Fin 7 → ℂ) (x : Slice) :
    DFfull z x = x.1 • DFfull z (1, 0) + Ds z x.2 := by
  rcases x with ⟨t, s⟩
  have hx : (t, s) = t • (1, 0) + (0, s) := by simp
  conv_lhs => rw [hx]
  rw [map_add, map_smul, Ds_apply]

lemma DPhiInv_comp_DPhi {z : Fin 7 → ℂ} {G : (Fin 7 → ℂ) →L[ℂ] (Fin 6 → ℂ)}
    (hGDs : ∀ ds, G (Ds z ds) = ds) :
    (DPhiInv z G).comp (DPhi z G) = ContinuousLinearMap.id ℂ Slice := by
  apply ContinuousLinearMap.ext
  intro x
  apply Prod.ext
  · simp [DPhiInv, DPhi, sliceFst]
  · dsimp [DPhiInv, DPhi, sliceSnd, sliceFst]
    have hdecomp := DFfull_decomp z x
    rw [hdecomp]
    simp [hGDs]

lemma DPhi_comp_DPhiInv {z : Fin 7 → ℂ} {G : (Fin 7 → ℂ) →L[ℂ] (Fin 6 → ℂ)}
    (hGDs : ∀ ds, G (Ds z ds) = ds) :
    (DPhi z G).comp (DPhiInv z G) = ContinuousLinearMap.id ℂ Slice := by
  apply ContinuousLinearMap.ext
  intro x
  apply Prod.ext
  · simp [DPhiInv, DPhi, sliceFst]
  · dsimp [DPhiInv, DPhi, sliceSnd, sliceFst]
    rw [DFfull_decomp]
    simp [hGDs]

/-- The derivative of `Phi` as a continuous linear equivalence. -/
noncomputable def DPhiEquiv {z : Fin 7 → ℂ} {G : (Fin 7 → ℂ) →L[ℂ] (Fin 6 → ℂ)}
    (hGDs : ∀ ds, G (Ds z ds) = ds) : Slice ≃L[ℂ] Slice := by
  let f := (DPhi z G).toLinearMap
  let g := (DPhiInv z G).toLinearMap
  have h1 : f.comp g = LinearMap.id := by
    apply LinearMap.ext
    intro x
    simpa [f, g] using ContinuousLinearMap.ext_iff.mp (DPhi_comp_DPhiInv hGDs) x
  have h2 : g.comp f = LinearMap.id := by
    apply LinearMap.ext
    intro x
    simpa [f, g] using ContinuousLinearMap.ext_iff.mp (DPhiInv_comp_DPhi hGDs) x
  exact (LinearEquiv.ofLinearMap f g h1 h2).toContinuousLinearEquivOfContinuous
    (DPhi z G).continuous

lemma DPhiEquiv_apply {z : Fin 7 → ℂ} {G : (Fin 7 → ℂ) →L[ℂ] (Fin 6 → ℂ)}
    (hGDs : ∀ ds, G (Ds z ds) = ds) (x : Slice) :
    DPhiEquiv hGDs x = DPhi z G x := rfl

lemma hasStrictFDerivAt_Phi_equiv {z : Fin 7 → ℂ} (hzQ : ∀ i, Q0.eval (z i) ≠ 0)
    {G : (Fin 7 → ℂ) →L[ℂ] (Fin 6 → ℂ)} (hGDs : ∀ ds, G (Ds z ds) = ds) :
    HasStrictFDerivAt (Phi z G) (DPhiEquiv hGDs : Slice →L[ℂ] Slice) 0 := by
  apply (hasStrictFDerivAt_Phi hzQ G).congr_fderiv
  apply ContinuousLinearMap.ext
  intro x
  rfl

lemma exists_local_inj_ball {z : Fin 7 → ℂ} (hzQ : ∀ i, Q0.eval (z i) ≠ 0)
    {G : (Fin 7 → ℂ) →L[ℂ] (Fin 6 → ℂ)} (hGDs : ∀ ds, G (Ds z ds) = ds) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ Metric.ball (0 : Slice) ρ, ∀ y ∈ Metric.ball (0 : Slice) ρ,
      Phi z G x = Phi z G y → x = y := by
  let e := (hasStrictFDerivAt_Phi_equiv hzQ hGDs).toOpenPartialHomeomorph (Phi z G)
  have hsrc : (0 : Slice) ∈ e.source :=
    (hasStrictFDerivAt_Phi_equiv hzQ hGDs).mem_toOpenPartialHomeomorph_source
  have hopen : IsOpen e.source := e.open_source
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen 0 hsrc
  refine ⟨ρ, hρ, ?_⟩
  intro x hx y hy hxy
  have hxi : x ∈ e.source := hball hx
  have hyi : y ∈ e.source := hball hy
  have hinj : Set.InjOn (Phi z G) e.source := by
    have h := e.injOn
    simpa [e] using h
  exact hinj hxi hyi hxy

lemma exists_Ql_ne_ball {z : Fin 7 → ℂ} (hzQ : ∀ i, Q0.eval (z i) ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ Metric.ball (0 : Slice) ρ, ∀ i, (Ql x.1).eval (z i) ≠ 0 := by
  let rz : Fin 7 → ℝ := fun i => ‖Q0.eval (z i)‖ / (‖A0.eval (z i)‖ + 1)
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ rz Finset.univ_nonempty
  have hQpos : 0 < ‖Q0.eval (z i0)‖ := norm_pos_iff.mpr (hzQ i0)
  have hden : 0 < ‖A0.eval (z i0)‖ + 1 := by
    have := norm_nonneg (A0.eval (z i0))
    linarith
  refine ⟨rz i0, div_pos hQpos hden, ?_⟩
  intro x hx i
  have hxi : ‖x.1‖ < rz i := by
    have hdist0 : dist x 0 < rz i0 := Metric.mem_ball.mp hx
    have hdist : dist x 0 < rz i := lt_of_lt_of_le hdist0 (hi0 i (Finset.mem_univ i))
    have hle : ‖x.1‖ ≤ dist x 0 := by
      rw [dist_zero_right]
      exact norm_fst_le x
    exact lt_of_le_of_lt hle hdist
  have hQi : 0 < ‖Q0.eval (z i)‖ := norm_pos_iff.mpr (hzQ i)
  have hdeni : 0 < ‖A0.eval (z i)‖ + 1 := by
    have := norm_nonneg (A0.eval (z i))
    linarith
  have hlt : ‖x.1‖ * (‖A0.eval (z i)‖ + 1) < ‖Q0.eval (z i)‖ :=
    (lt_div_iff₀ hdeni).mp hxi
  intro hzero
  have hev : (Ql x.1).eval (z i) = Q0.eval (z i) + x.1 * A0.eval (z i) := by
    simp [Ql]
  rw [hev] at hzero
  have hQeq : Q0.eval (z i) = -(x.1 * A0.eval (z i)) := by
    linear_combination hzero
  have hnorm : ‖Q0.eval (z i)‖ = ‖x.1‖ * ‖A0.eval (z i)‖ := by
    rw [hQeq]
    simp
  have hle : ‖x.1‖ * ‖A0.eval (z i)‖ ≤ ‖x.1‖ * (‖A0.eval (z i)‖ + 1) := by
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    linarith
  rw [hnorm] at hlt
  exact (not_lt_of_ge hle) hlt

lemma exists_good_ball {z : Fin 7 → ℂ} (hzQ : ∀ i, Q0.eval (z i) ≠ 0)
    (hzall : ∀ a : ℂ, Z0.eval a = 0 → ∃ i, z i = a)
    {G : (Fin 7 → ℂ) →L[ℂ] (Fin 6 → ℂ)} (hGDs : ∀ ds, G (Ds z ds) = ds) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ x ∈ Metric.ball (0 : Slice) ρ, ∀ y ∈ Metric.ball (0 : Slice) ρ,
        Phi z G x = Phi z G y → x = y) ∧
      (∀ x ∈ Metric.ball (0 : Slice) ρ, ∀ i, (Ql x.1).eval (z i) ≠ 0) := by
  obtain ⟨ρ₁, hρ₁, hinj⟩ := exists_local_inj_ball hzQ hGDs
  obtain ⟨ρ₂, hρ₂, hQl⟩ := exists_Ql_ne_ball hzQ
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, ?_, ?_⟩
  · intro x hx y hy hxy
    apply hinj x _ y _ hxy
    · exact lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _) |> Metric.mem_ball.mpr
    · exact lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _) |> Metric.mem_ball.mpr
  · intro x hx i
    apply hQl x _ i
    exact lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _) |> Metric.mem_ball.mpr

lemma local_fiber {z : Fin 7 → ℂ} (hzQ : ∀ i, Q0.eval (z i) ≠ 0)
    (hzZ : ∀ i, Z0.eval (z i) = 0)
    {G : (Fin 7 → ℂ) →L[ℂ] (Fin 6 → ℂ)}
    {ρ : ℝ}
    (hinj : ∀ x ∈ Metric.ball (0 : Slice) ρ, ∀ y ∈ Metric.ball (0 : Slice) ρ,
      Phi z G x = Phi z G y → x = y)
    (hQl : ∀ x ∈ Metric.ball (0 : Slice) ρ, ∀ i, (Ql x.1).eval (z i) ≠ 0)
    {x : Slice} (hx : x ∈ Metric.ball (0 : Slice) ρ)
    (hG : G (Ffull z x - baseA z) = 0) :
    Ffull z x = baseA z := by
  let y : Slice := (x.1, 0)
  have hy : y ∈ Metric.ball (0 : Slice) ρ := by
    apply Metric.mem_ball.mpr
    have hdist : dist x 0 < ρ := Metric.mem_ball.mp hx
    have hnorm : ‖y‖ ≤ ‖x‖ := by
      have : ‖y‖ = ‖x.1‖ := by simp [y]
      rw [this]
      exact norm_fst_le x
    have hydist : dist y 0 = ‖y‖ := dist_zero_right y
    have hxdist : dist x 0 = ‖x‖ := dist_zero_right x
    rw [hxdist] at hdist
    rw [hydist]
    exact lt_of_le_of_lt hnorm hdist
  have hyval : Ffull z y = baseA z := by
    apply line_fiber_full hzQ hzZ
    intro i
    exact hQl x hx i
  have hxy : Phi z G x = Phi z G y := by
    apply Prod.ext
    · rfl
    · change G (Ffull z x - baseA z) = G (Ffull z y - baseA z)
      rw [hG, hyval]
      simp
  have hxy' : x = y := hinj x hx y hy hxy
  rw [hxy']
  exact hyval

lemma missing_value {z : Fin 7 → ℂ} (hzQ : ∀ i, Q0.eval (z i) ≠ 0)
    (hzZ : ∀ i, Z0.eval (z i) = 0)
    {G : (Fin 7 → ℂ) →L[ℂ] (Fin 6 → ℂ)} {ℓ : Fin 7 → ℂ}
    {ρ : ℝ}
    (hinj : ∀ x ∈ Metric.ball (0 : Slice) ρ, ∀ y ∈ Metric.ball (0 : Slice) ρ,
      Phi z G x = Phi z G y → x = y)
    (hQl : ∀ x ∈ Metric.ball (0 : Slice) ρ, ∀ i, (Ql x.1).eval (z i) ≠ 0)
    (hGDs : ∀ ds, G (Ds z ds) = ds) (hGℓ : G ℓ = 0) (hℓ0 : ℓ ≠ 0)
    {x : Slice} (hx : x ∈ Metric.ball (0 : Slice) ρ) {η : ℂ} (hη : η ≠ 0) :
    Ffull z x ≠ baseA z + η • ℓ := by
  intro h
  have hG : G (Ffull z x - baseA z) = 0 := by
    rw [h]
    simp [hGℓ]
  have hfib := local_fiber hzQ hzZ hinj hQl hx hG
  rw [h] at hfib
  have hsmul : η • ℓ = 0 := by
    simpa using hfib
  rcases smul_eq_zero.mp hsmul with hη0 | hℓ00
  · exact hη hη0
  · exact hℓ0 hℓ00

/-- The leading coefficient used to normalize the denominator. -/
def lamQ (Q₁ : Polynomial ℂ) : ℂ := Q₁.coeff 2
/-- The normalized denominator. -/
def sQpoly (Q₁ : Polynomial ℂ) : Polynomial ℂ := (lamQ Q₁)⁻¹ • Q₁
/-- The constant multiple of the denominator removed from the numerator. -/
def cpoly (P₁ Q₁ : Polynomial ℂ) : ℂ := ((lamQ Q₁)⁻¹ • P₁).coeff 2
/-- The normalized numerator with vanishing quadratic coefficient. -/
def sPpoly (P₁ Q₁ : Polynomial ℂ) : Polynomial ℂ :=
  (lamQ Q₁)⁻¹ • P₁ - cpoly P₁ Q₁ • sQpoly Q₁
/-- The slice coordinates of a nearby pair. -/
def decompSlice (P₁ Q₁ : Polynomial ℂ) : Slice :=
  ((sPpoly P₁ Q₁).coeff 4 + 1,
    ![(sPpoly P₁ Q₁).coeff 0 - 1,
      (sPpoly P₁ Q₁).coeff 1 + (sPpoly P₁ Q₁).coeff 4,
      (sPpoly P₁ Q₁).coeff 3,
      (sQpoly Q₁).coeff 0 + (sPpoly P₁ Q₁).coeff 4,
      (sQpoly Q₁).coeff 1,
      (sQpoly Q₁).coeff 3 - (sPpoly P₁ Q₁).coeff 4])

lemma sQpoly_coeff2 {Q₁ : Polynomial ℂ} (hlam : lamQ Q₁ ≠ 0) :
    (sQpoly Q₁).coeff 2 = 1 := by
  unfold sQpoly lamQ at *
  exact inv_mul_cancel₀ hlam

lemma sPpoly_coeff2 {P₁ Q₁ : Polynomial ℂ} (hlam : lamQ Q₁ ≠ 0) :
    (sPpoly P₁ Q₁).coeff 2 = 0 := by
  simp [sPpoly, cpoly, sQpoly_coeff2 hlam]

lemma sQpoly_natDegree_le {Q₁ : Polynomial ℂ} (hQ : Q₁.natDegree ≤ 3) :
    (sQpoly Q₁).natDegree ≤ 3 :=
  le_trans (natDegree_smul_le _ _) hQ

lemma sPpoly_natDegree_le {P₁ Q₁ : Polynomial ℂ} (hP : P₁.natDegree ≤ 4)
    (hQ : Q₁.natDegree ≤ 3) :
    (sPpoly P₁ Q₁).natDegree ≤ 4 := by
  unfold sPpoly
  apply le_trans (natDegree_sub_le _ _)
  apply max_le
  · exact le_trans (natDegree_smul_le _ _) hP
  · exact le_trans (natDegree_smul_le _ _) (sQpoly_natDegree_le hQ) |>.trans (by norm_num)

lemma sliceP_natDegree_le (x : Slice) : (sliceP x).natDegree ≤ 4 := by
  unfold sliceP Pl P0 A0
  compute_degree!

lemma sliceQ_natDegree_le (x : Slice) : (sliceQ x).natDegree ≤ 3 := by
  unfold sliceQ Ql Q0 A0
  compute_degree!

lemma sliceP_decomp {P₁ Q₁ : Polynomial ℂ} (hlam : lamQ Q₁ ≠ 0)
    (hP : P₁.natDegree ≤ 4) (hQ : Q₁.natDegree ≤ 3) :
    sliceP (decompSlice P₁ Q₁) = sPpoly P₁ Q₁ := by
  ext n
  by_cases hn : n < 5
  · interval_cases n
    · simp [sliceP, decompSlice, Pl, P0, A0, coeff_X_pow_mul', coeff_one, coeff_X, ← pow_succ', coeff_C_mul_X_pow, mul_assoc, mul_sub, mul_add, sub_mul, add_mul]
    · simp [sliceP, decompSlice, Pl, P0, A0, coeff_X_pow_mul', coeff_one, coeff_X, ← pow_succ', coeff_C_mul_X_pow, mul_assoc, mul_sub, mul_add, sub_mul, add_mul]
    · simp [sliceP, decompSlice, Pl, P0, A0, sPpoly_coeff2 hlam, coeff_X_pow_mul', coeff_one, coeff_X, ← pow_succ', coeff_C_mul_X_pow, mul_assoc, mul_sub, mul_add, sub_mul, add_mul]
    · simp [sliceP, decompSlice, Pl, P0, A0, coeff_X_pow_mul', coeff_one, coeff_X, ← pow_succ', coeff_C_mul_X_pow, mul_assoc, mul_sub, mul_add, sub_mul, add_mul]
    · simp [sliceP, decompSlice, Pl, P0, A0, coeff_X_pow_mul', coeff_one, coeff_X, ← pow_succ', coeff_C_mul_X_pow, mul_assoc, mul_sub, mul_add, sub_mul, add_mul]
  · have hn4 : 4 < n := by omega
    have hsP := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (sPpoly_natDegree_le hP hQ) hn4)
    have hslice : (sliceP (decompSlice P₁ Q₁)).coeff n = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (sliceP_natDegree_le _) hn4)
    rw [hsP, hslice]

lemma sliceQ_decomp {P₁ Q₁ : Polynomial ℂ} (hlam : lamQ Q₁ ≠ 0)
    (hP : P₁.natDegree ≤ 4) (hQ : Q₁.natDegree ≤ 3) :
    sliceQ (decompSlice P₁ Q₁) = sQpoly Q₁ := by
  ext n
  by_cases hn : n < 5
  · interval_cases n
    · simp [sliceQ, decompSlice, Ql, Q0, A0, coeff_X_pow_mul', coeff_one, coeff_X, ← pow_succ', coeff_C_mul_X_pow, mul_assoc, mul_sub, mul_add, sub_mul, add_mul]
    · simp [sliceQ, decompSlice, Ql, Q0, A0, coeff_X_pow_mul', coeff_one, coeff_X, ← pow_succ', coeff_C_mul_X_pow, mul_assoc, mul_sub, mul_add, sub_mul, add_mul]
    · simp [sliceQ, decompSlice, Ql, Q0, A0, sQpoly_coeff2 hlam, coeff_X_pow_mul', coeff_one, coeff_X, ← pow_succ', coeff_C_mul_X_pow, mul_assoc, mul_sub, mul_add, sub_mul, add_mul]
    · simp [sliceQ, decompSlice, Ql, Q0, A0, coeff_X_pow_mul', coeff_one, coeff_X, ← pow_succ', coeff_C_mul_X_pow, mul_assoc, mul_sub, mul_add, sub_mul, add_mul]
    · have hsQ := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (sQpoly_natDegree_le hQ)
        (by norm_num : 3 < 4))
      have hslice : (sliceQ (decompSlice P₁ Q₁)).coeff 4 = 0 :=
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (sliceQ_natDegree_le _)
          (by norm_num : 3 < 4))
      rw [hsQ, hslice]
  · have hn3 : 3 < n := by omega
    have hsQ := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (sQpoly_natDegree_le hQ) hn3)
    have hslice : (sliceQ (decompSlice P₁ Q₁)).coeff n = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (sliceQ_natDegree_le _) hn3)
    rw [hsQ, hslice]

lemma quotient_smul_smul (a : ℂ) (P Q : Polynomial ℂ) :
    Src.S_mo_135105.quotientDerivativeNumerator (a • P) (a • Q) =
      a ^ 2 • Src.S_mo_135105.quotientDerivativeNumerator P Q := by
  unfold Src.S_mo_135105.quotientDerivativeNumerator
  rw [derivative_smul, derivative_smul, smul_mul_smul_comm, smul_mul_smul_comm, ← pow_two,
    ← smul_sub]

lemma quotient_add_smul_right (c : ℂ) (P Q : Polynomial ℂ) :
    Src.S_mo_135105.quotientDerivativeNumerator (P + c • Q) Q =
      Src.S_mo_135105.quotientDerivativeNumerator P Q := by
  unfold Src.S_mo_135105.quotientDerivativeNumerator
  rw [derivative_add, derivative_smul]
  have hQQ : derivative Q * Q - Q * derivative Q = 0 := sub_eq_zero.mpr (mul_comm _ _)
  calc
    (derivative P + c • derivative Q) * Q - (P + c • Q) * derivative Q =
        (derivative P * Q - P * derivative Q) + c • (derivative Q * Q - Q * derivative Q) := by
      rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_sub]
      abel
    _ = derivative P * Q - P * derivative Q := by rw [hQQ, smul_zero, add_zero]

lemma P₁_eq_decomp {P₁ Q₁ : Polynomial ℂ} (hlam : lamQ Q₁ ≠ 0) :
    P₁ = lamQ Q₁ • (sPpoly P₁ Q₁ + cpoly P₁ Q₁ • sQpoly Q₁) := by
  unfold sPpoly
  rw [sub_add_cancel, smul_inv_smul₀ hlam]

lemma Q₁_eq_decomp {P₁ Q₁ : Polynomial ℂ} (hlam : lamQ Q₁ ≠ 0) :
    Q₁ = lamQ Q₁ • sQpoly Q₁ := by
  unfold sQpoly
  rw [smul_inv_smul₀ hlam]

lemma quotient_P₁_decomp {P₁ Q₁ : Polynomial ℂ} (hlam : lamQ Q₁ ≠ 0) :
    Src.S_mo_135105.quotientDerivativeNumerator P₁ Q₁ =
      lamQ Q₁ ^ 2 • Src.S_mo_135105.quotientDerivativeNumerator (sPpoly P₁ Q₁) (sQpoly Q₁) := by
  have hP := P₁_eq_decomp (P₁ := P₁) hlam
  have hQ := Q₁_eq_decomp (P₁ := P₁) hlam
  have hN : Src.S_mo_135105.quotientDerivativeNumerator P₁ Q₁ =
      Src.S_mo_135105.quotientDerivativeNumerator
        (lamQ Q₁ • (sPpoly P₁ Q₁ + cpoly P₁ Q₁ • sQpoly Q₁)) (lamQ Q₁ • sQpoly Q₁) := by
    rw [← hP, ← hQ]
  rw [hN, quotient_smul_smul]
  apply congrArg (fun p : Polynomial ℂ => lamQ Q₁ ^ 2 • p)
  exact quotient_add_smul_right _ _ _

lemma value_decomp {P₁ Q₁ : Polynomial ℂ} (hlam : lamQ Q₁ ≠ 0) {z : ℂ}
    (hz : Q₁.eval z ≠ 0) :
    (Src.S_mo_135105.quotientDerivativeNumerator P₁ Q₁).eval z / (Q₁.eval z) ^ 2 =
      (Src.S_mo_135105.quotientDerivativeNumerator (sPpoly P₁ Q₁) (sQpoly Q₁)).eval z /
        (sQpoly Q₁).eval z ^ 2 := by
  have hsQ : (sQpoly Q₁).eval z ≠ 0 := by
    intro h
    apply hz
    rw [Q₁_eq_decomp (P₁ := P₁) hlam]
    simp [h]
  have hQz : Q₁.eval z = lamQ Q₁ * (sQpoly Q₁).eval z := by
    have hQ := Q₁_eq_decomp (P₁ := P₁) hlam
    have := congrArg (fun p : Polynomial ℂ => p.eval z) hQ
    simpa using this
  rw [quotient_P₁_decomp hlam, hQz]
  simp [eval_smul]
  field_simp [hlam, hsQ]

lemma Ffull_decomp {P₁ Q₁ : Polynomial ℂ} (hlam : lamQ Q₁ ≠ 0)
    (hP : P₁.natDegree ≤ 4) (hQ : Q₁.natDegree ≤ 3)
    {z : Fin 7 → ℂ} (i : Fin 7) (hz : Q₁.eval (z i) ≠ 0) :
    Ffull z (decompSlice P₁ Q₁) i =
      (Src.S_mo_135105.quotientDerivativeNumerator P₁ Q₁).eval (z i) / (Q₁.eval (z i)) ^ 2 := by
  change Fval (z i) (decompSlice P₁ Q₁) = _
  rw [← sliceF_eq, sliceP_decomp hlam hP hQ, sliceQ_decomp hlam hP hQ]
  exact (value_decomp hlam hz).symm

/-- Coefficient vectors for the numerator. -/
abbrev PCoeff := Fin 5 → ℂ
/-- Coefficient vectors for the denominator. -/
abbrev QCoeff := Fin 4 → ℂ
/-- The coefficient vector of a numerator. -/
def coeffVecP (P₁ : Polynomial ℂ) : PCoeff := fun j => P₁.coeff j
/-- The coefficient vector of a denominator. -/
def coeffVecQ (Q₁ : Polynomial ℂ) : QCoeff := fun j => Q₁.coeff j
/-- The coefficient vectors of the base pair. -/
def baseVec : PCoeff × QCoeff := (coeffVecP P0, coeffVecQ Q0)
/-- The slice coordinates as a rational function of the coefficients. -/
def decompVec (v : PCoeff × QCoeff) : Slice :=
  let lam := v.2 2
  let c := lam⁻¹ * v.1 2
  let sQ0 := lam⁻¹ * v.2 0
  let sQ1 := lam⁻¹ * v.2 1
  let sQ3 := lam⁻¹ * v.2 3
  let sP0 := lam⁻¹ * v.1 0 - c * sQ0
  let sP1 := lam⁻¹ * v.1 1 - c * sQ1
  let sP3 := lam⁻¹ * v.1 3 - c * sQ3
  let sP4 := lam⁻¹ * v.1 4
  (sP4 + 1, ![sP0 - 1, sP1 + sP4, sP3, sQ0 + sP4, sQ1, sQ3 - sP4])

lemma decompSlice_eq_decompVec {P₁ Q₁ : Polynomial ℂ} (hQ : Q₁.natDegree ≤ 3) :
    decompSlice P₁ Q₁ = decompVec (coeffVecP P₁, coeffVecQ Q₁) := by
  have hQ4 : Q₁.coeff 4 = 0 :=
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ (by norm_num))
  dsimp [decompSlice, decompVec, coeffVecP, coeffVecQ]
  apply Prod.ext
  · simp only [sPpoly, sQpoly, lamQ, coeff_sub, coeff_smul, hQ4, mul_zero, sub_zero, smul_eq_mul]
  · funext i
    fin_cases i
    all_goals simp only [sPpoly, sQpoly, cpoly, lamQ, coeff_sub, coeff_smul, smul_eq_mul, hQ4,
      mul_zero, sub_zero,
      Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

lemma decompVec_base : decompVec baseVec = 0 := by
  unfold decompVec baseVec coeffVecP coeffVecQ
  simp [P0, Q0, coeff_add, coeff_sub, coeff_one, coeff_X, coeff_X_pow]

lemma continuousAt_decompVec : ContinuousAt decompVec baseVec := by
  have h2 : baseVec.2 2 ≠ 0 := by
    simp [baseVec, coeffVecQ, Q0, coeff_add, coeff_sub, coeff_one, coeff_X, coeff_X_pow]
  unfold decompVec
  fun_prop

lemma exists_decompVec_ball {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ Metric.ball baseVec ε, decompVec v ∈ Metric.ball (0 : Slice) ρ := by
  have hcont := continuousAt_decompVec
  have hmem : Metric.ball (0 : Slice) ρ ∈ nhds (decompVec baseVec) := by
    rw [decompVec_base]
    exact Metric.ball_mem_nhds 0 hρ
  have hpre := hcont.preimage_mem_nhds hmem
  rcases Metric.nhds_basis_ball.mem_iff.mp hpre with ⟨ε, hε, hball⟩
  exact ⟨ε, hε, fun v hv => hball hv⟩

lemma dist_coeffVec_lt {P₁ Q₁ : Polynomial ℂ} {ε : ℝ}
    (hE : (∑ j ∈ Finset.range (P0.natDegree + 1), ‖P₁.coeff j - P0.coeff j‖) +
      (∑ j ∈ Finset.range (Q0.natDegree + 1), ‖Q₁.coeff j - Q0.coeff j‖) < ε) :
    dist (coeffVecP P₁, coeffVecQ Q₁) baseVec < ε := by
  have hsumPnonneg : 0 ≤ ∑ j ∈ Finset.range (P0.natDegree + 1), ‖P₁.coeff j - P0.coeff j‖ :=
    Finset.sum_nonneg fun j _ => norm_nonneg _
  have hsumQnonneg : 0 ≤ ∑ j ∈ Finset.range (Q0.natDegree + 1), ‖Q₁.coeff j - Q0.coeff j‖ :=
    Finset.sum_nonneg fun j _ => norm_nonneg _
  have hdistP : dist (coeffVecP P₁) (coeffVecP P0) ≤
      ∑ j ∈ Finset.range (P0.natDegree + 1), ‖P₁.coeff j - P0.coeff j‖ := by
    apply (dist_pi_le_iff hsumPnonneg).2
    intro i
    have hi : (i : ℕ) ∈ Finset.range (P0.natDegree + 1) := by
      rw [P0_natDegree]
      exact Finset.mem_range.mpr i.isLt
    change dist (P₁.coeff (i : ℕ)) (P0.coeff (i : ℕ)) ≤ _
    rw [dist_eq_norm]
    exact Finset.single_le_sum (fun j _ => norm_nonneg (P₁.coeff j - P0.coeff j)) hi
  have hdistQ : dist (coeffVecQ Q₁) (coeffVecQ Q0) ≤
      ∑ j ∈ Finset.range (Q0.natDegree + 1), ‖Q₁.coeff j - Q0.coeff j‖ := by
    apply (dist_pi_le_iff hsumQnonneg).2
    intro i
    have hi : (i : ℕ) ∈ Finset.range (Q0.natDegree + 1) := by
      rw [Q0_natDegree]
      exact Finset.mem_range.mpr i.isLt
    change dist (Q₁.coeff (i : ℕ)) (Q0.coeff (i : ℕ)) ≤ _
    rw [dist_eq_norm]
    exact Finset.single_le_sum (fun j _ => norm_nonneg (Q₁.coeff j - Q0.coeff j)) hi
  change dist (coeffVecP P₁, coeffVecQ Q₁) (coeffVecP P0, coeffVecQ Q0) < ε
  rw [Prod.dist_eq]
  apply max_lt
  · exact lt_of_le_of_lt hdistP (lt_of_le_of_lt (le_add_of_nonneg_right hsumQnonneg) hE)
  · exact lt_of_le_of_lt hdistQ (lt_of_le_of_lt (le_add_of_nonneg_left hsumPnonneg) hE)

lemma lamQ_ne_of_dist {Q₁ : Polynomial ℂ}
    (hdist : dist (coeffVecQ Q₁) (coeffVecQ Q0) < 1) : lamQ Q₁ ≠ 0 := by
  have h2 := dist_le_pi_dist (coeffVecQ Q₁) (coeffVecQ Q0) 2
  have hQ02 : Q0.coeff 2 = 1 := by
    simp [Q0, coeff_add, coeff_sub, coeff_one, coeff_X, coeff_X_pow]
  intro h
  unfold lamQ at h
  have hdist1 : dist (Q₁.coeff 2) (Q0.coeff 2) = 1 := by
    change dist (Q₁.coeff (2 : ℕ)) (Q0.coeff (2 : ℕ)) = 1
    rw [h, hQ02, dist_zero_left]
    simp
  have := lt_of_le_of_lt h2 hdist
  change dist (Q₁.coeff (2 : ℕ)) (Q0.coeff (2 : ℕ)) < 1 at this
  rw [hdist1] at this
  exact lt_irrefl 1 this

lemma lamQ_ne_of_dist_vec {P₁ Q₁ : Polynomial ℂ}
    (hdist : dist (coeffVecP P₁, coeffVecQ Q₁) baseVec < 1) : lamQ Q₁ ≠ 0 := by
  have hQ : dist (coeffVecQ Q₁) (coeffVecQ Q0) ≤ dist (coeffVecP P₁, coeffVecQ Q₁) baseVec := by
    change dist (coeffVecQ Q₁) (coeffVecQ Q0) ≤ dist (coeffVecP P₁, coeffVecQ Q₁) (coeffVecP P0, coeffVecQ Q0)
    rw [Prod.dist_eq]
    exact le_max_right _ _
  exact lamQ_ne_of_dist (lt_of_le_of_lt hQ hdist)

lemma Ffull_eq_baseA_add_smul {P₁ Q₁ : Polynomial ℂ} (hlam : lamQ Q₁ ≠ 0)
    (hP : P₁.natDegree ≤ 4) (hQ : Q₁.natDegree ≤ 3)
    {z : Fin 7 → ℂ} (hQne : ∀ i, Q₁.eval (z i) ≠ 0) {η : ℂ} {ℓ : Fin 7 → ℂ} {a₁ : Fin 7 → ℂ}
    (ha₁ : ∀ i, a₁ i = baseA z i + η * ℓ i)
    (hreal : ∀ i, (Src.S_mo_135105.quotientDerivativeNumerator P₁ Q₁).eval (z i) =
      a₁ i * (Q₁.eval (z i)) ^ 2) :
    Ffull z (decompSlice P₁ Q₁) = baseA z + η • ℓ := by
  funext i
  rw [Ffull_decomp hlam hP hQ i (hQne i)]
  have hval : (Src.S_mo_135105.quotientDerivativeNumerator P₁ Q₁).eval (z i) / (Q₁.eval (z i)) ^ 2 = a₁ i := by
    rw [hreal i]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 (hQne i))
  change _ = (baseA z + η • ℓ) i
  rw [hval, ha₁ i]
  simp [baseA, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

lemma no_realization {z : Fin 7 → ℂ} (hzQ : ∀ i, Q0.eval (z i) ≠ 0)
    (hzZ : ∀ i, Z0.eval (z i) = 0)
    {G : (Fin 7 → ℂ) →L[ℂ] (Fin 6 → ℂ)} {ℓ : Fin 7 → ℂ}
    {ρ : ℝ}
    (hinj : ∀ x ∈ Metric.ball (0 : Slice) ρ, ∀ y ∈ Metric.ball (0 : Slice) ρ,
      Phi z G x = Phi z G y → x = y)
    (hQl : ∀ x ∈ Metric.ball (0 : Slice) ρ, ∀ i, (Ql x.1).eval (z i) ≠ 0)
    (hGDs : ∀ ds, G (Ds z ds) = ds) (hGℓ : G ℓ = 0) (hℓ0 : ℓ ≠ 0)
    {εvec : ℝ}
    (hball : ∀ v ∈ Metric.ball baseVec εvec, decompVec v ∈ Metric.ball (0 : Slice) ρ)
    {P₁ Q₁ : Polynomial ℂ} (hPdeg : P₁.degree = P0.degree) (hQdeg : Q₁.degree = Q0.degree)
    (hdist : dist (coeffVecP P₁, coeffVecQ Q₁) baseVec < min εvec 1)
    {η : ℂ} (hη : η ≠ 0) {a₁ : Fin 7 → ℂ}
    (ha₁ : ∀ i, a₁ i = baseA z i + η * ℓ i)
    (hQne : ∀ i, Q₁.eval (z i) ≠ 0)
    (hreal : ∀ i, (Src.S_mo_135105.quotientDerivativeNumerator P₁ Q₁).eval (z i) =
      a₁ i * (Q₁.eval (z i)) ^ 2) : False := by
  have hdistball : dist (coeffVecP P₁, coeffVecQ Q₁) baseVec < εvec :=
    lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist1 : dist (coeffVecP P₁, coeffVecQ Q₁) baseVec < 1 :=
    lt_of_lt_of_le hdist (min_le_right _ _)
  have hlam : lamQ Q₁ ≠ 0 := lamQ_ne_of_dist_vec hdist1
  have hPnat : P₁.natDegree = 4 := (natDegree_eq_of_degree_eq hPdeg).trans P0_natDegree
  have hQnat : Q₁.natDegree = 3 := (natDegree_eq_of_degree_eq hQdeg).trans Q0_natDegree
  have hx : decompSlice P₁ Q₁ ∈ Metric.ball (0 : Slice) ρ := by
    rw [decompSlice_eq_decompVec (le_of_eq hQnat)]
    exact hball _ (Metric.mem_ball.mpr hdistball)
  have hF := Ffull_eq_baseA_add_smul hlam (le_of_eq hPnat) (le_of_eq hQnat) hQne ha₁ hreal
  exact missing_value hzQ hzZ hinj hQl hGDs hGℓ hℓ0 hx hη hF

theorem Task.claim_fails : ¬ Src.S_mo_135105.Claim := by
  intro hclaim
  obtain ⟨z, hinjz, hzZ, hzall⟩ := exists_nodes Z0_natDegree Z0_separable
  have hzQ : ∀ i, Q0.eval (z i) ≠ 0 := by
    intro i
    rcases aeval_ne_zero_of_isCoprime Z0_coprime_Q0 (z i) with hz0 | hq0
    · exfalso
      apply hz0
      simpa using hzZ i
    · simpa using hq0
  obtain ⟨G, ℓ, hGDs, hGℓ, hℓ0⟩ := exists_projection hzQ hzall
  obtain ⟨ρ, hρ, hinj, hQl⟩ := exists_good_ball hzQ hzall hGDs
  obtain ⟨εvec, hεvec, hball⟩ := exists_decompVec_ball hρ
  have hε : 0 < min εvec 1 := lt_min hεvec zero_lt_one
  have Q0_ne_zero : Q0 ≠ 0 := by
    intro h
    have hdeg := Q0_natDegree
    rw [h, natDegree_zero] at hdeg
    norm_num at hdeg
  have N0_ne_zero : N0 ≠ 0 := by
    intro h
    have hdeg := N0_natDegree
    rw [h, natDegree_zero] at hdeg
    norm_num at hdeg
  have hAB : N0 * Q0 ^ 2 = Q0 ^ 2 * Src.S_mo_135105.quotientDerivativeNumerator P0 Q0 := by
    unfold N0 Src.S_mo_135105.quotientDerivativeNumerator
    ring
  have hA : N0.degree = ((6 : ℕ) : WithBot ℕ) := by
    have hdeg := degree_eq_natDegree N0_ne_zero
    rw [N0_natDegree] at hdeg
    exact hdeg
  have h := hclaim P0 Q0 N0 (Q0 ^ 2) 6 z P0_coprime_Q0 N0_coprime_Q0_sq Q0_ne_zero
    (pow_ne_zero 2 Q0_ne_zero) hAB hA hinjz hzQ
  dsimp at h
  obtain ⟨δ, hδ, hδreal⟩ := h (min εvec 1) hε
  let S : ℝ := ∑ i, ‖ℓ i‖
  have hSnonneg : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  let r : ℝ := δ / (2 * (S + 1))
  have hS1 : 0 < S + 1 := by linarith
  have hr : 0 < r := div_pos hδ (mul_pos (by norm_num) hS1)
  let η : ℂ := (r : ℂ)
  have hη : η ≠ 0 := by
    change (r : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  let a₁ : Fin 7 → ℂ := fun i => baseA z i + η * ℓ i
  have ha₁ : ∀ i, a₁ i = baseA z i + η * ℓ i := fun i => rfl
  have hsum : (∑ i, ‖baseA z i - a₁ i‖) < δ := by
    have hrnorm : ‖η‖ = r := by
      change ‖(r : ℂ)‖ = r
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have hterm : ∀ i, ‖baseA z i - a₁ i‖ = r * ‖ℓ i‖ := by
      intro i
      have hdiff : baseA z i - a₁ i = -(η * ℓ i) := by simp [a₁]
      rw [hdiff, norm_neg, norm_mul, hrnorm]
    calc
      ∑ i, ‖baseA z i - a₁ i‖ = ∑ i, r * ‖ℓ i‖ := Finset.sum_congr rfl (fun i _ => hterm i)
      _ = r * S := by rw [← Finset.mul_sum]
      _ ≤ r * (S + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hr)
      _ = δ / 2 := by
          change δ / (2 * (S + 1)) * (S + 1) = δ / 2
          field_simp [hS1.ne']
      _ < δ := by linarith
  obtain ⟨P₁, Q₁, hPdeg, hQdeg, hE, hreal⟩ := hδreal a₁ hsum
  have hdist : dist (coeffVecP P₁, coeffVecQ Q₁) baseVec < min εvec 1 := dist_coeffVec_lt hE
  exact no_realization hzQ hzZ hinj hQl hGDs hGℓ hℓ0 hball hPdeg hQdeg hdist hη ha₁
    (fun i => (hreal i).1) (fun i => (hreal i).2)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135105.main) := by
  intro hmain
  apply Task.claim_fails
  intro P Q A B n z hPQ hAB hQ hB hrel hdeg hz hzQ a ε hε
  have hn : A.natDegree = n := natDegree_eq_of_degree_eq_some hdeg
  subst hn
  have hA0 : A ≠ 0 := by
    intro h
    rw [h, degree_zero] at hdeg
    exact WithBot.bot_ne_coe hdeg
  have hP0 : P ≠ 0 := by
    rintro rfl
    apply hA0
    have h0 : A * Q ^ 2 = 0 := by
      rw [hrel]
      simp [Src.S_mo_135105.quotientDerivativeNumerator]
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 hQ)
  have hlc : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hP0)
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ((P.natDegree + 1 : ℕ) : ℝ) + ((Q.natDegree + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMdef]; positivity
  obtain ⟨ε', hε'def⟩ : ∃ ε' : ℝ, ε' = min (ε / M) ‖P.leadingCoeff‖ := ⟨_, rfl⟩
  have hε' : 0 < ε' := by rw [hε'def]; exact lt_min (div_pos hε hM) hlc
  have hrel' : A * Q ^ 2 = (derivative P * Q - P * derivative Q) * B := by
    rw [hrel, mul_comm]
    rfl
  obtain ⟨δ, hδ, hδr⟩ := hmain P Q A B hPQ hQ hAB hB hrel' z hz hzQ ε' hε'
  refine ⟨δ, hδ, fun a₁ ha₁ => ?_⟩
  obtain ⟨P₁, Q₁, hQ₁, hPn, hQn, hPc, hQc, hval⟩ :=
    hδr a₁ ((Finset.sum_congr rfl fun i _ => norm_sub_rev _ _).trans_lt ha₁)
  have hP₁ : P₁ ≠ 0 := by
    intro h
    have hc := hPc P.natDegree
    rw [h, coeff_zero, zero_sub, norm_neg] at hc
    exact absurd (hc.trans_le (hε'def ▸ min_le_right _ _)) (lt_irrefl _)
  refine ⟨P₁, Q₁, ?_, ?_, ?_, fun i => ⟨(hval i).1, ?_⟩⟩
  · rw [degree_eq_natDegree hP₁, degree_eq_natDegree hP0, hPn]
  · rw [degree_eq_natDegree hQ₁, degree_eq_natDegree hQ, hQn]
  · have h1 : (∑ j ∈ Finset.range (P.natDegree + 1), ‖P₁.coeff j - P.coeff j‖) <
        ((P.natDegree + 1 : ℕ) : ℝ) * ε' := by
      calc _ < ∑ _j ∈ Finset.range (P.natDegree + 1), ε' :=
            Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩ fun j _ => hPc j
        _ = _ := by simp
    have h2 : (∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q₁.coeff j - Q.coeff j‖) <
        ((Q.natDegree + 1 : ℕ) : ℝ) * ε' := by
      calc _ < ∑ _j ∈ Finset.range (Q.natDegree + 1), ε' :=
            Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩ fun j _ => hQc j
        _ = _ := by simp
    have h3 : ε' ≤ ε / M := hε'def ▸ min_le_left _ _
    calc _ < ((P.natDegree + 1 : ℕ) : ℝ) * ε' + ((Q.natDegree + 1 : ℕ) : ℝ) * ε' := add_lt_add h1 h2
      _ = M * ε' := by rw [hMdef]; ring
      _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_left h3 hM.le
      _ = ε := mul_div_cancel₀ ε hM.ne'
  · have h := (hval i).2
    rw [div_eq_iff (pow_ne_zero 2 (hval i).1)] at h
    exact h
