import Mathlib

/-!
# Extremal metric for image of a curve family

Source: https://mathoverflow.net/questions/322509
Credit: @bufoproover

Let U be a domain in ℂ and Γ a curve family in U with finite modulus and
extremal metric ρ. Given a smooth diffeomorphism f from U onto V in ℂ
(the source suggests that C¹ may suffice), can an extremal metric for f(Γ)
be written in terms of f and ρ alone? No quasiconformality assumption is made.

The obstruction is that there are two curve families in the same domain,
both of finite modulus and with the same extremal density, and a single
smooth diffeomorphism such that both image families admit extremal densities
but no pair of their extremal densities agrees almost everywhere on V.

A domain is a nonempty connected open set. Smoothness of f and its inverse
is over ℝ. A curve is a continuous map on a nonempty real interval, with no
restriction on the endpoints of the interval. It is represented by the interval
and a total map whose values off the interval are ignored. The image curve
keeps the same parameter interval and is obtained by postcomposition with f.
Only locally rectifiable curves impose admissibility conditions. Their arc
length measure is zero off the parameter interval and assigns each compact
subinterval the total variation of the curve on that subinterval.

A density on a domain is a Borel function with values in [0, ∞], represented
by a Borel extension to ℂ. It is admissible if its arc length integral is at
least one on every locally rectifiable member of the family. The modulus is
the infimum of the planar Lebesgue integrals of the squared admissible densities
over the domain. An extremal metric is an admissible density attaining this
infimum. Almost-everywhere agreement of image densities is measured using
planar Lebesgue measure restricted to V.
-/

namespace OMA.S_mo_322509

open Set MeasureTheory
open scoped ENNReal ContDiff

abbrev Curve := Set ℝ × (ℝ → ℂ)

def IsCurveFamilyIn (U : Set ℂ) (Γ : Set Curve) : Prop :=
  ∀ c ∈ Γ, c.1.Nonempty ∧ c.1.OrdConnected ∧
    ContinuousOn c.2 c.1 ∧ MapsTo c.2 c.1 U

def IsArcLengthMeasure (c : Curve) (μ : Measure ℝ) : Prop :=
  μ (c.1ᶜ) = 0 ∧
    ∀ a ∈ c.1, ∀ b ∈ c.1, a ≤ b →
      μ (Icc a b) = eVariationOn c.2 (Icc a b)

def Admissible (Γ : Set Curve) (ρ : ℂ → ℝ≥0∞) : Prop :=
  Measurable ρ ∧
    ∀ c ∈ Γ, LocallyBoundedVariationOn c.2 c.1 →
      ∃ μ : Measure ℝ, IsArcLengthMeasure c μ ∧
        1 ≤ (∫⁻ t, ρ (c.2 t) ∂μ)

noncomputable def modulus (U : Set ℂ) (Γ : Set Curve) : ℝ≥0∞ :=
  ⨅ ρ : {ρ : ℂ → ℝ≥0∞ // Admissible Γ ρ},
    ∫⁻ z in U, (ρ.1 z) ^ (2 : ℕ)

def IsExtremal (U : Set ℂ) (Γ : Set Curve) (ρ : ℂ → ℝ≥0∞) : Prop :=
  Admissible Γ ρ ∧ (∫⁻ z in U, (ρ z) ^ (2 : ℕ)) = modulus U Γ

def imageFamily (f : ℂ → ℂ) (Γ : Set Curve) : Set Curve :=
  (fun c : Curve => (c.1, f ∘ c.2)) '' Γ

theorem main :
    ∃ (f : OpenPartialHomeomorph ℂ ℂ) (Γ₁ Γ₂ : Set Curve)
      (ρ σ₁ σ₂ : ℂ → ℝ≥0∞),
      IsConnected f.source ∧
      ContDiffOn ℝ ∞ (f : ℂ → ℂ) f.source ∧
      ContDiffOn ℝ ∞ (f.symm : ℂ → ℂ) f.target ∧
      IsCurveFamilyIn f.source Γ₁ ∧
      IsCurveFamilyIn f.source Γ₂ ∧
      modulus f.source Γ₁ < ⊤ ∧
      modulus f.source Γ₂ < ⊤ ∧
      IsExtremal f.source Γ₁ ρ ∧
      IsExtremal f.source Γ₂ ρ ∧
      IsExtremal f.target (imageFamily f Γ₁) σ₁ ∧
      IsExtremal f.target (imageFamily f Γ₂) σ₂ ∧
      (∀ τ₁ τ₂ : ℂ → ℝ≥0∞,
        IsExtremal f.target (imageFamily f Γ₁) τ₁ →
        IsExtremal f.target (imageFamily f Γ₂) τ₂ →
        ¬ (τ₁ =ᵐ[volume.restrict f.target] τ₂)) := by
  sorry

end OMA.S_mo_322509
