import Mathlib

/-!
# A continuous path between two Sobolev functions

Source: https://mathoverflow.net/questions/225285
Credit: @bufoproover

Let Ω be an open bounded subset of ℝ^N with smooth boundary. Let ω be fixed
in H¹(Ω), and let u₁, u₂ ∈ H¹(Ω) satisfy T[u₁] = T[u₂] = T[ω], where T is
the Sobolev trace operator.

Let V be the set of v ∈ H¹(Ω) with 0 ≤ v ≤ 1 almost everywhere. Define F(u)
as the infimum over v ∈ V of the sum of the integral of |∇u|²v² over Ω and
the integral of |∇v|² + (1 − v)² over Ω.

Does there exist a path a : [0,1] → H¹(Ω) with a(0) = u₁ and a(1) = u₂
that is continuous in the L² norm on all of [0,1] and satisfies, for every
t ∈ (0,1), both T[a(t)] = T[ω] and F(a(t)) ≤ max(F(u₁), F(u₂))?
The source also asks whether, assuming F(u₁) ≤ F(u₂), one can keep F(a(t))
between these two values, but explicitly does not require that lower bound.

Here N is a positive integer and coordinates are indexed by `Fin N`, starting
at zero. Smooth boundary means that local smooth coordinate changes identify
Ω with one side of a hyperplane. Integration is with respect to Lebesgue
measure restricted to Ω. The elements of H¹(Ω) are real L² classes paired
with their L² weak gradients, defined by testing against smooth functions
compactly supported in Ω. Equality of traces is expressed by requiring the
zero extension of the difference to have the zero extension of its weak
gradient as its weak gradient on the whole ambient space. No continuity in
the H¹ norm is required.
-/

namespace OMA.S_mo_225285

open Set MeasureTheory
open scoped ContDiff

abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

variable {N : ℕ}

def SmoothBoundary (Ω : Set (E N)) : Prop :=
  ∀ x ∈ frontier Ω,
    ∃ (e : OpenPartialHomeomorph (E N) (E N)) (n : E N),
      x ∈ e.source ∧ n ≠ 0 ∧
      ContDiffOn ℝ ∞ (⇑e) e.source ∧
      ContDiffOn ℝ ∞ (⇑e.symm) e.target ∧
      (⇑e) '' (Ω ∩ e.source) = {y ∈ e.target | 0 < inner ℝ n y}

noncomputable def domainMeasure (Ω : TopologicalSpace.Opens (E N)) :
    Measure (E N) :=
  volume.restrict (Ω : Set (E N))

def WeakGradientTest (Ω : TopologicalSpace.Opens (E N))
    (u : E N → ℝ) (g : E N → E N) (φ : E N → ℝ) : Prop :=
  ∀ d : E N,
    (∫ x, u x * (fderiv ℝ φ x) d ∂(domainMeasure Ω)) =
      -(∫ x, φ x * inner ℝ (g x) d ∂(domainMeasure Ω))

abbrev H1 (Ω : TopologicalSpace.Opens (E N)) :=
  {p : Lp ℝ 2 (domainMeasure Ω) × Lp (E N) 2 (domainMeasure Ω) //
    ∀ φ : TestFunction Ω ℝ ⊤, WeakGradientTest Ω (⇑p.1) (⇑p.2) (⇑φ)}

def SameTrace {Ω : TopologicalSpace.Opens (E N)} (u w : H1 Ω) : Prop :=
  ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens (E N)) ℝ ⊤,
    WeakGradientTest Ω
      (fun x => u.val.1 x - w.val.1 x)
      (fun x => u.val.2 x - w.val.2 x) (⇑φ)

noncomputable def F {Ω : TopologicalSpace.Opens (E N)} (u : H1 Ω) : ℝ :=
  sInf {r : ℝ | ∃ v : H1 Ω,
    (∀ᵐ x ∂(domainMeasure Ω), 0 ≤ v.val.1 x ∧ v.val.1 x ≤ 1) ∧
    r = (∫ x, ‖u.val.2 x‖ ^ 2 * (v.val.1 x) ^ 2 ∂(domainMeasure Ω)) +
      (∫ x, ‖v.val.2 x‖ ^ 2 + (1 - v.val.1 x) ^ 2 ∂(domainMeasure Ω))}

theorem main :
    ∀ (N : ℕ), 0 < N →
    ∀ (Ω : TopologicalSpace.Opens (E N)),
      Bornology.IsBounded (Ω : Set (E N)) → SmoothBoundary (Ω : Set (E N)) →
      ∀ (w u₁ u₂ : H1 Ω), SameTrace u₁ w → SameTrace u₂ w →
        ∃ a : unitInterval → H1 Ω,
          a 0 = u₁ ∧ a 1 = u₂ ∧
          (∀ t : unitInterval, (t : ℝ) ∈ Ioo 0 1 → SameTrace (a t) w) ∧
          Continuous (fun t => (a t).val.1) ∧
          (∀ t : unitInterval, (t : ℝ) ∈ Ioo 0 1 →
            F (a t) ≤ max (F u₁) (F u₂)) := by
  sorry

end OMA.S_mo_225285
