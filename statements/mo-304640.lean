import Mathlib

/-!
# Probability bound involving random, convex sets

Source: https://mathoverflow.net/questions/304640
Credit: @bufoproover

Let X, Y, and Z be random vectors in ℝᵈ on a probability space (Ω, H, P),
and suppose Z is measurable with respect to a sub-σ-algebra F of H.
For each real t, let Aₜ(ω) be the closed convex set
{x ∈ ℝᵈ : xᵀ Z(ω) ≤ t}.

Is there a family 𝒞 of Borel sets in ℝᵈ, chosen independently of Z,
such that for each real t the absolute difference between
P(X ∈ Aₜ | F) and P(Y ∈ Aₜ | F) is P-almost surely bounded by the
essential supremum over C ∈ 𝒞 of |P(X ∈ C | F) − P(Y ∈ C | F)|?
In particular, does the bound hold when 𝒞 consists of all sets
{x ∈ ℝᵈ : xᵀ z ≤ b}, with z ranging over ℝᵈ and b over ℝ?

Both questions are stated affirmatively. The coordinates are indexed by
`Fin d` for a natural dimension d. The specified family includes the zero
normal, so it includes both the empty set and the whole space. Membership
of X in Aₜ denotes the event {ω : X(ω) ∈ Aₜ(ω)}, and conditional
probabilities are conditional expectations of real-valued event indicators.
The essential supremum is represented by an F-measurable real-valued
least upper bound in the P-almost-sure order, not by a pointwise supremum
of arbitrary versions. The family is chosen before Z, and the exceptional
null set in the bound may depend on t.

The source illustrates the case d = 1 with Z > 0 almost surely, where
Aₜ is the interval (−∞, t/Z]. Neither restriction is a hypothesis here.
-/

namespace OMA.S_mo_304640

open MeasureTheory
open scoped MeasureTheory

variable {Ω : Type*} [H : MeasurableSpace Ω]

def closedHalfspace {d : ℕ} (z : Fin d → ℝ) (b : ℝ) : Set (Fin d → ℝ) :=
  {x | dotProduct x z ≤ b}

def closedHalfspaces (d : ℕ) : Set (Set (Fin d → ℝ)) :=
  {C | ∃ (z : Fin d → ℝ) (b : ℝ), C = closedHalfspace z b}

noncomputable def conditionalGap (P : Measure Ω) (F : MeasurableSpace Ω)
    (S T : Set Ω) : Ω → ℝ :=
  fun ω =>
    abs (condExp F P (S.indicator (fun _ => (1 : ℝ))) ω -
      condExp F P (T.indicator (fun _ => (1 : ℝ))) ω)

def BoundsRandomHalfspaces {d : ℕ} (P : Measure Ω) (F : MeasurableSpace Ω)
    (X Y : Ω → Fin d → ℝ) (𝒞 : Set (Set (Fin d → ℝ))) : Prop :=
  let upperBound (u : Ω → ℝ) : Prop :=
    ∀ C ∈ 𝒞, conditionalGap (H := H) P F (X ⁻¹' C) (Y ⁻¹' C) ≤ᵐ[P] u
  ∃ g : Ω → ℝ,
    @Measurable Ω ℝ F _ g ∧
    upperBound g ∧
    (∀ u : Ω → ℝ, upperBound u → g ≤ᵐ[P] u) ∧
    ∀ (Z : Ω → Fin d → ℝ), @Measurable Ω (Fin d → ℝ) F _ Z →
      ∀ t : ℝ,
        conditionalGap (H := H) P F {ω | X ω ∈ closedHalfspace (Z ω) t}
          {ω | Y ω ∈ closedHalfspace (Z ω) t} ≤ᵐ[P] g

theorem main :
    ∀ (d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
      (F : MeasurableSpace Ω), F ≤ H →
      ∀ (X Y : Ω → Fin d → ℝ),
        @Measurable Ω (Fin d → ℝ) H _ X →
        @Measurable Ω (Fin d → ℝ) H _ Y →
        (∃ 𝒞 : Set (Set (Fin d → ℝ)),
          (∀ C ∈ 𝒞, MeasurableSet C) ∧ BoundsRandomHalfspaces (H := H) P F X Y 𝒞) ∧
        BoundsRandomHalfspaces (H := H) P F X Y (closedHalfspaces d) := by
  sorry

end OMA.S_mo_304640
