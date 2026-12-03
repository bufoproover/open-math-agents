import Mathlib

/-!
# Prove a certain function maps to upper half plane

Source: https://mathoverflow.net/questions/292280
Credit: @bufoproover

Let `a` be a strictly positive real-analytic function on the real line. The
source suggests a decaying exponential weight as an example; no particular
decay rate is imposed. Let `S₁` and `S₂` be the complex and real `L²` spaces
for the measure `a(x) dx`, respectively. Let `M` be a bounded self-adjoint
operator on `S₁`, and set `R(λ) = (M − λ I)⁻¹`. All pairings are in `S₁`,
with real vectors included by the pointwise embedding of `ℝ` into `ℂ`.
The source uses the inner product linear in its first argument, so the
arguments are reversed in the Mathlib inner product.

The diagonal pairing `⟨R(λ) f, f⟩` has strictly positive imaginary part
in the upper half-plane when `f ≠ 0`. The source asks for conditions under
which the same mapping property holds in two cases:

1. For `f ∈ S₂`, when does `⟨R(λ) f, f³⟩` map the upper half-plane into
   itself? This pairing is considered where the pointwise cube belongs to
   `S₂`, represented by an `L²` element agreeing with the cube almost
   everywhere. The motivation is that this term appears in an eigenvalue
   expansion for a perturbed operator.
2. For `f, g ∈ S₂`, when does `⟨R(λ) f, g⟩` map the upper half-plane into
   itself?

In both cases the upper half-plane is open. The necessary and sufficient
condition stated here is that the pairing on that half-plane be the Cauchy
transform, with kernel `(t − λ)⁻¹`, of a nonzero finite positive Borel measure
on `ℝ`. The representing measure is not required to be supported on the
spectrum of `M`; in particular, `M` is not assumed to preserve real-valued
vectors.
-/

namespace OMA.S_mo_292280

open MeasureTheory
open scoped InnerProductSpace

noncomputable def weightedMeasure (a : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (a x))

noncomputable def resolventPair {μ : Measure ℝ}
    (M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (f g : Lp ℝ 2 μ)
    (z : UpperHalfPlane) : ℂ :=
  let j := Complex.ofRealCLM.compLpL 2 μ
  ⟪j g, (-resolvent M (z : ℂ)) (j f)⟫_ℂ

def HasPositiveCauchyMeasure (F : UpperHalfPlane → ℂ) : Prop :=
  ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν ≠ 0 ∧
    ∀ z : UpperHalfPlane, F z = (∫ t : ℝ, ((t : ℂ) - (z : ℂ))⁻¹ ∂ν)

theorem main :
    ∀ (a : ℝ → ℝ), AnalyticOnNhd ℝ a Set.univ → (∀ x : ℝ, 0 < a x) →
      let μ := weightedMeasure a
      ∀ (M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ), IsSelfAdjoint M →
        (∀ f cube : Lp ℝ 2 μ,
          (∀ᵐ x ∂μ, cube x = (f x) ^ 3) →
          let B := resolventPair M f cube
          (∀ z : UpperHalfPlane, 0 < (B z).im) ↔ HasPositiveCauchyMeasure B) ∧
        (∀ f g : Lp ℝ 2 μ,
          let C := resolventPair M f g
          (∀ z : UpperHalfPlane, 0 < (C z).im) ↔ HasPositiveCauchyMeasure C) := by
  sorry

end OMA.S_mo_292280
