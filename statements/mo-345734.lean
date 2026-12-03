import Mathlib

/-!
# Fourier series of smooth functions in infinitely many variables

Source: https://mathoverflow.net/questions/345734
Credit: @bufoproover

Let `J` be an arbitrary set, usually countable. For `j ∈ J`, let `t_j` be a
real angle modulo `2πℤ`, correcting the printed `2πiℤ`, and put
`u_j = exp(i t_j)`. Thus a point of the torus is represented by a family
`u : J → Circle`. Frequencies are finitely supported integer families `n`,
and Fourier polynomials are finite complex linear combinations of the
characters `∏ j, u_j ^ n_j`.

For every natural number `N`, including zero, the seminorm of `f` is the
maximum over the torus of the sum of `|∂^[α] f|` over all finitely supported
natural-number multi-indices `α` of total degree `N`. Here `∂^[α]` is the
product of the angle derivatives of orders `α_j`, divided by `∏ j, α_j!`.
On a character this derivative multiplies it by
`∏ j, (i n_j)^α_j / α_j!`. The order-`N` derivatives are stored in an
`ℓ¹` vector with zero entries outside degree `N`. Its norm is the sum in
the seminorm, and uniform convergence over the torus for each `N` gives
the stated seminorm uniformity. Let `C∞((S¹)^J)` be the completion of the
Fourier polynomials for this uniformity.

The question is to describe this completion in terms of its Fourier
coefficients, defined by extension of the polynomial coefficient maps.
The characterization states that the coefficient map is injective and
that its image consists exactly of the families passing the following
test. For each finite `F ⊆ J` and each natural number `k`,
`(1 + ∑ j, |n_j|)^k |a_n|` is bounded over the frequencies supported in `F`,
with the bound allowed to depend on `F` and `k`. For each `F`, let `p_F`
be the Fourier sum over those frequencies, using the positive-exponent
characters above. As `F` ranges over all finite subsets, directed by
inclusion, the net of `p_F` must be Cauchy in every stated seminorm,
computed from the termwise differentiated Fourier sums.
-/

namespace OMA.S_mo_345734

open scoped BigOperators

abbrev Frequency (J : Type*) := J →₀ ℤ

abbrev FourierPolynomial (J : Type*) := Frequency J →₀ ℂ

abbrev JetSpace (J : Type*) :=
  ℕ → UniformFun (J → Circle) (lp (fun _ : J →₀ ℕ => ℂ) 1)

variable {J : Type*}

noncomputable def dividedCharacter
    (n : Frequency J) (α : J →₀ ℕ) (u : J → Circle) : ℂ :=
  (∏ j ∈ n.support, (u j : ℂ) ^ (n j)) *
    (∏ j ∈ α.support,
      (Complex.I * (n j : ℂ)) ^ (α j) / ((α j).factorial : ℂ))

noncomputable def packJets (F : Finset J)
    (D : (J →₀ ℕ) → (J → Circle) → ℂ) : JetSpace J := by
  classical
  exact fun N => UniformFun.ofFun fun u =>
    ∑ α ∈ (F.finsupp (fun _ => Finset.range (N + 1))).filter
        (fun α => (∑ j ∈ α.support, α j) = N),
      (lp.single 1 α (D α u) : lp (fun _ : J →₀ ℕ => ℂ) 1)

noncomputable def polynomialJets (p : FourierPolynomial J) : JetSpace J := by
  classical
  exact packJets (p.support.biUnion (fun n => n.support))
    (fun α u => ∑ n ∈ p.support, p n * dividedCharacter n α u)

noncomputable def polynomialUniformSpace (J : Type*) :
    UniformSpace (FourierPolynomial J) := by
  letI : Fact (1 ≤ (1 : ENNReal)) := ⟨le_rfl⟩
  exact UniformSpace.comap (polynomialJets (J := J))
    (inferInstance : UniformSpace (JetSpace J))

abbrev SmoothCompletion (J : Type*) :=
  @UniformSpace.Completion (FourierPolynomial J) (polynomialUniformSpace J)

noncomputable def fourierCoefficient (f : SmoothCompletion J)
    (n : Frequency J) : ℂ := by
  letI : UniformSpace (FourierPolynomial J) := polynomialUniformSpace J
  exact UniformSpace.Completion.extension (fun p : FourierPolynomial J => p n) f

def rapidOnFinite (a : Frequency J → ℂ) : Prop :=
  ∀ (F : Finset J) (k : ℕ), ∃ C : ℝ, ∀ n : Frequency J, n.support ⊆ F →
    (1 + ∑ j ∈ n.support, ((n j).natAbs : ℝ)) ^ k * ‖a n‖ ≤ C

noncomputable def projectedJets (a : Frequency J → ℂ) (F : Finset J) :
    JetSpace J :=
  packJets F (fun α u =>
    ∑' n : {n : Frequency J // n.support ⊆ F}, a n.1 * dividedCharacter n.1 α u)

def projectionNetCauchy (a : Frequency J → ℂ) : Prop := by
  letI : Fact (1 ≤ (1 : ENNReal)) := ⟨le_rfl⟩
  exact Cauchy (Filter.map (projectedJets a) Filter.atTop)

theorem main : ∀ (J : Type*),
    Function.Injective (fourierCoefficient (J := J)) ∧
      Set.range (fourierCoefficient (J := J)) =
        {a | rapidOnFinite a ∧ projectionNetCauchy a} := by
  sorry

end OMA.S_mo_345734
