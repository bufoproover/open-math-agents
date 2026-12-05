import Mathlib

/-!
# A naive question about the stable solution and Morse index of elliptic PDE

Source: https://mathoverflow.net/questions/455753
Credit: @bufoproover

For −Δu = f(u) in Ω, the source calls u stable if the second variation
Qᵤ(φ) = ∫Ω ‖∇φ‖² dx − ∫Ω f′(u)φ² dx is nonnegative for every
φ in C_c¹(Ω). The Morse index is the supremum of the dimensions of real
linear subspaces of C_c¹(Ω) on which Qᵤ is strictly negative on every
nonzero element. Infinite index means there is a finite-dimensional
negative subspace of dimension at least m for every natural number m.

The post asks whether infinite Morse index can give negativity in every
nonzero test direction and a local energy maximum, and whether replacing
u by v = −u and f by g(s) = −f(−s) interchanges local minima and maxima.
There is always a smooth test direction with positive second variation,
and a local maximum fails already along a single variation line.
Negation preserves the quadratic form, index, and types of extrema.
Local minimality implies stability, but not conversely: the follow-up
asks for a PDE example, and the counterexample below requires lower
energy under arbitrarily small C¹ perturbations.

Here Ω is any nonempty open subset of ℝⁿ, with n positive and coordinates
indexed by Fin n. Integration is with respect to Lebesgue measure.
A solution is understood weakly: u and its weak gradient p are locally
square integrable, f(u) is locally integrable, and the weak gradient and
the equation are tested against smooth compactly supported functions.
No boundary condition is imposed. The derivative f′ at u(x) is required
almost everywhere, with f′(u) locally integrable. All tests are represented
by their zero extensions with compact support contained in Ω.

The post does not specify a topology for energy extrema. Here they are
taken in the uniform C¹ norm on the compactly supported tests: one
neighborhood of zero must work for all perturbations, with no common
compact support prescribed. Smallness means that the sum of the pointwise
norms of the perturbation and its gradient is less than the given radius
everywhere. The separate variation-line test uses the usual topology on ℝ.

Energy is relative to u: the densities at u + φ and at u are subtracted
before integration, so finite total energy is not required. A primitive F
of f need only be defined on an open set of values containing u and the
nearby perturbed values almost everywhere; the relative density need only
be integrable in a C¹ neighborhood of the zero perturbation. The assertion
that Qᵤ is the second variation at the solution is expressed by the
expansion t² Qᵤ(φ)/2 + o(t²) of the relative energy along each tφ.
For the reflected equation the compatible primitive is G(s) = F(−s),
and its relative energy at φ equals the original relative energy at −φ.
-/

namespace OMA.S_mo_455753

open MeasureTheory Filter

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Test {n : ℕ} (Ω : TopologicalSpace.Opens (Eucl n)) :=
  TestFunction Ω ℝ 1

def IsSolution {n : ℕ} (Ω : TopologicalSpace.Opens (Eucl n))
    (f : ℝ → ℝ) (u : Eucl n → ℝ) (p : Eucl n → Eucl n) : Prop :=
  (∀ K : Set (Eucl n), IsCompact K → K ⊆ (Ω : Set (Eucl n)) →
    MemLp u 2 (volume.restrict K) ∧ MemLp p 2 (volume.restrict K)) ∧
  LocallyIntegrableOn (fun x => f (u x)) (Ω : Set (Eucl n)) volume ∧
  ∀ ψ : TestFunction Ω ℝ ⊤,
    ((∫ x in (Ω : Set (Eucl n)), u x • gradient (fun y => ψ y) x ∂volume) =
      -(∫ x in (Ω : Set (Eucl n)), ψ x • p x ∂volume)) ∧
    ((∫ x in (Ω : Set (Eucl n)), inner ℝ (p x) (gradient (fun y => ψ y) x) ∂volume) =
      (∫ x in (Ω : Set (Eucl n)), f (u x) * ψ x ∂volume))

def HasCoefficient {n : ℕ} (Ω : TopologicalSpace.Opens (Eucl n))
    (f : ℝ → ℝ) (u : Eucl n → ℝ) : Prop :=
  (∀ᵐ x ∂(volume.restrict (Ω : Set (Eucl n))), DifferentiableAt ℝ f (u x)) ∧
  LocallyIntegrableOn (fun x => deriv f (u x)) (Ω : Set (Eucl n)) volume

noncomputable def secondVariation {n : ℕ} (Ω : TopologicalSpace.Opens (Eucl n))
    (f : ℝ → ℝ) (u φ : Eucl n → ℝ) : ℝ :=
  (∫ x in (Ω : Set (Eucl n)), ‖gradient φ x‖ ^ 2 ∂volume) -
    (∫ x in (Ω : Set (Eucl n)), deriv f (u x) * (φ x) ^ 2 ∂volume)

def Stable {n : ℕ} (Ω : TopologicalSpace.Opens (Eucl n))
    (f : ℝ → ℝ) (u : Eucl n → ℝ) : Prop :=
  ∀ φ : Test Ω, 0 ≤ secondVariation Ω f u (fun x => φ x)

def IndexAtLeast {n : ℕ} (Ω : TopologicalSpace.Opens (Eucl n))
    (f : ℝ → ℝ) (u : Eucl n → ℝ) (m : ℕ) : Prop :=
  ∃ K : Submodule ℝ (Test Ω),
    FiniteDimensional ℝ K ∧ m ≤ Module.finrank ℝ K ∧
      ∀ φ : Test Ω, φ ∈ K → φ ≠ 0 →
        secondVariation Ω f u (fun x => φ x) < 0

def InfiniteMorseIndex {n : ℕ} (Ω : TopologicalSpace.Opens (Eucl n))
    (f : ℝ → ℝ) (u : Eucl n → ℝ) : Prop :=
  ∀ m : ℕ, IndexAtLeast Ω f u m

def UniformC1Small {n : ℕ} {Ω : TopologicalSpace.Opens (Eucl n)}
    (ε : ℝ) (φ : Test Ω) : Prop :=
  ∀ x : Eucl n, ‖φ x‖ + ‖gradient (fun y => φ y) x‖ < ε

def uniformC1Nhds {n : ℕ} (Ω : TopologicalSpace.Opens (Eucl n)) :
    Filter (Test Ω) :=
  ⨅ (ε : {r : ℝ // 0 < r}),
    Filter.principal {φ : Test Ω | UniformC1Small ε.val φ}

noncomputable def energyDensityChange {n : ℕ} {Ω : TopologicalSpace.Opens (Eucl n)}
    (F : ℝ → ℝ) (u : Eucl n → ℝ) (p : Eucl n → Eucl n) (φ : Test Ω)
    (x : Eucl n) : ℝ :=
  (‖p x + gradient (fun y => φ y) x‖ ^ 2 / 2 - ‖p x‖ ^ 2 / 2) -
    (F (u x + φ x) - F (u x))

noncomputable def energyChange {n : ℕ} (Ω : TopologicalSpace.Opens (Eucl n))
    (F : ℝ → ℝ) (u : Eucl n → ℝ) (p : Eucl n → Eucl n) (φ : Test Ω) : ℝ :=
  ∫ x in (Ω : Set (Eucl n)), energyDensityChange F u p φ x ∂volume

def EnergyAdmissible {n : ℕ} (Ω : TopologicalSpace.Opens (Eucl n))
    (I : Set ℝ) (F : ℝ → ℝ) (u : Eucl n → ℝ) (p : Eucl n → Eucl n)
    (φ : Test Ω) : Prop :=
  (∀ᵐ x ∂(volume.restrict (Ω : Set (Eucl n))), u x ∈ I ∧ u x + φ x ∈ I) ∧
  IntegrableOn (energyDensityChange F u p φ) (Ω : Set (Eucl n)) volume

def HasEnergy {n : ℕ} (Ω : TopologicalSpace.Opens (Eucl n))
    (I : Set ℝ) (f F : ℝ → ℝ) (u : Eucl n → ℝ) (p : Eucl n → Eucl n) : Prop :=
  IsOpen I ∧
  (∀ s ∈ I, HasDerivAt F (f s) s) ∧
  (∀ᶠ φ in uniformC1Nhds Ω, EnergyAdmissible Ω I F u p φ) ∧
  ∀ φ : Test Ω,
    Filter.Tendsto
      (fun t : ℝ => 2 * energyChange Ω F u p (t • φ) / t ^ 2)
      (nhdsWithin (0 : ℝ) {t : ℝ | t ≠ 0})
      (nhds (secondVariation Ω f u (fun x => φ x)))

theorem main :
    (∀ (n : ℕ), 0 < n → ∀ Ω : TopologicalSpace.Opens (Eucl n),
      (Ω : Set (Eucl n)).Nonempty →
      ∀ (f : ℝ → ℝ) (u : Eucl n → ℝ) (p : Eucl n → Eucl n),
      IsSolution Ω f u p → HasCoefficient Ω f u →
      let g : ℝ → ℝ := fun s => -f (-s)
      let v : Eucl n → ℝ := fun x => -u x
      let q : Eucl n → Eucl n := fun x => -p x
      (∃ φ : TestFunction Ω ℝ ⊤, 0 < secondVariation Ω f u (fun x => φ x)) ∧
      (InfiniteMorseIndex Ω f u →
        ¬ (∀ φ : Test Ω, φ ≠ 0 → secondVariation Ω f u (fun x => φ x) < 0)) ∧
      IsSolution Ω g v q ∧ HasCoefficient Ω g v ∧
      (∀ φ : Test Ω,
        secondVariation Ω g v (fun x => φ x) = secondVariation Ω f u (fun x => φ x)) ∧
      (∀ m : ℕ, IndexAtLeast Ω g v m ↔ IndexAtLeast Ω f u m) ∧
      (∀ (I : Set ℝ) (F : ℝ → ℝ), HasEnergy Ω I f F u p →
        let J : Set ℝ := {s : ℝ | -s ∈ I}
        let G : ℝ → ℝ := fun s => F (-s)
        let E := energyChange Ω F u p
        let Eneg := energyChange Ω G v q
        HasEnergy Ω J g G v q ∧
        (∃ φ : Test Ω, ¬ IsLocalMax (fun t : ℝ => E (t • φ)) 0) ∧
        (¬ IsMaxFilter E (uniformC1Nhds Ω) 0) ∧
        (IsMinFilter E (uniformC1Nhds Ω) 0 → Stable Ω f u) ∧
        (∀ φ : Test Ω,
          EnergyAdmissible Ω J G v q φ ↔ EnergyAdmissible Ω I F u p (-φ)) ∧
        (∀ φ : Test Ω, EnergyAdmissible Ω J G v q φ → Eneg φ = E (-φ)) ∧
        (IsMinFilter Eneg (uniformC1Nhds Ω) 0 ↔ IsMinFilter E (uniformC1Nhds Ω) 0) ∧
        (IsMaxFilter Eneg (uniformC1Nhds Ω) 0 ↔ IsMaxFilter E (uniformC1Nhds Ω) 0))) ∧
    (∃ (n : ℕ) (Ω : TopologicalSpace.Opens (Eucl n)) (I : Set ℝ)
        (f F : ℝ → ℝ) (u : Eucl n → ℝ) (p : Eucl n → Eucl n),
      0 < n ∧ (Ω : Set (Eucl n)).Nonempty ∧
      IsSolution Ω f u p ∧ HasCoefficient Ω f u ∧ HasEnergy Ω I f F u p ∧
      Stable Ω f u ∧
      ∀ ε : ℝ, 0 < ε → ∃ φ : Test Ω,
        UniformC1Small ε φ ∧ EnergyAdmissible Ω I F u p φ ∧
          energyChange Ω F u p φ < energyChange Ω F u p 0) := by
  sorry

end OMA.S_mo_455753
