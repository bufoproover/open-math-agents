import Mathlib

/-!
# Integral over quotient of discrete group

Source: https://mathoverflow.net/questions/449939
Credit: @bufoproover

Let Y be a proper metric space. A lattice Γ is a group of bijective isometries
acting properly discontinuously on Y such that the orbit space Y/Γ, with the
quotient topology, is compact. Proper discontinuity means that for any two
compact sets K and L in Y, only finitely many elements of Γ move K to meet L.
The source permits assuming that the action is free; the orbit-sum convention
below also covers actions that are not free.

Fix a Radon measure μ on Y and a continuous real-valued function φ on Y, both
invariant under every bijective isometry of Y. Here μ is a Borel measure, inner
regular by compact sets and finite on compact sets. The normalized integral
presupposes that μ is nonzero.

Use the quotient measure described in the source comments: the finite Borel
measure ν on Y/Γ for which integrating the orbit sum of any compactly supported
continuous real-valued f against ν gives the integral of f against μ. At an
orbit represented by y, the sum is over all γ in Γ and has terms f(γ y).
Thus orbit points are counted with stabilizer multiplicity when the action is
not free. The volume of Y/Γ is the total mass of ν, and the descended value of φ
at an orbit is its value at any representative.

Is the integral of the descended φ divided by this volume independent of Γ?
If not, the source asks whether canonical restrictions give independence.
The statement below expresses the affirmative answer: for the same μ and φ,
any two lattices give equal normalized integrals with their respective
quotient measures.
-/

namespace OMA.S_mo_449939

open MeasureTheory

variable {Y : Type*}

abbrev OrbitSpace (Γ : Subgroup (Equiv.Perm Y)) :=
  Quotient (MulAction.orbitRel (↥Γ) Y)

abbrev OrbitMeasure [TopologicalSpace Y] (Γ : Subgroup (Equiv.Perm Y)) :=
  @Measure (OrbitSpace Γ) (borel (OrbitSpace Γ))

def IsLattice [MetricSpace Y] (Γ : Subgroup (Equiv.Perm Y)) : Prop :=
  IsIsometricSMul (↥Γ) Y ∧
    ProperlyDiscontinuousSMul (↥Γ) Y ∧
    CompactSpace (OrbitSpace Γ)

def IsQuotientMeasure [TopologicalSpace Y] [MeasurableSpace Y]
    (Γ : Subgroup (Equiv.Perm Y)) (μ : Measure Y) (ν : OrbitMeasure Γ) : Prop :=
  letI : MeasurableSpace (OrbitSpace Γ) := borel (OrbitSpace Γ)
  IsFiniteMeasure ν ∧
    ∀ f : CompactlySupportedContinuousMap Y ℝ,
      (∫ q : OrbitSpace Γ, tsum (fun γ : ↥Γ => f (γ • Quotient.out q)) ∂ν) =
        (∫ y : Y, f y ∂μ)

noncomputable def quotientAverage [TopologicalSpace Y] (Γ : Subgroup (Equiv.Perm Y))
    (ν : OrbitMeasure Γ) (φ : Y → ℝ) : ℝ :=
  letI : MeasurableSpace (OrbitSpace Γ) := borel (OrbitSpace Γ)
  (∫ q : OrbitSpace Γ, φ (Quotient.out q) ∂ν) / (ν Set.univ).toReal

theorem main :
    ∀ (Y : Type*) [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] [Measure.InnerRegular μ],
      μ ≠ 0 →
      (∀ e : IsometryEquiv Y Y, MeasurePreserving (fun y => e y) μ μ) →
      ∀ φ : Y → ℝ, Continuous φ →
        (∀ (e : IsometryEquiv Y Y) (y : Y), φ (e y) = φ y) →
        ∀ (Γ₁ Γ₂ : Subgroup (Equiv.Perm Y)), IsLattice Γ₁ → IsLattice Γ₂ →
          ∀ (ν₁ : OrbitMeasure Γ₁) (ν₂ : OrbitMeasure Γ₂),
            IsQuotientMeasure Γ₁ μ ν₁ → IsQuotientMeasure Γ₂ μ ν₂ →
            quotientAverage Γ₁ ν₁ φ = quotientAverage Γ₂ ν₂ φ := by
  sorry

end OMA.S_mo_449939
