import Mathlib

/-!
# A spanning set for an annihilator set on a Banach space

Source: https://mathoverflow.net/questions/265361
Credit: @bufoproover

Let `(z n)` be an `H∞`-interpolating sequence in the open complex unit disc,
indexed by all natural numbers starting at zero. Here `H∞` consists of the
bounded holomorphic functions on the disc. Interpolation means that for every
bounded complex sequence `(a n)` there is a single function `g` in `H∞` with
`g (z n) = a n` for every `n`. Holomorphy is expressed by complex
differentiability on the open disc, with no condition outside it.

Let `A` be a complex Banach space of analytic functions on the disc, represented
faithfully by its point evaluations `δ w`, which are continuous complex-linear
functionals. Let `X` be the closed subspace of functions in `A` that vanish at
every `z n`.

Suppose the evaluations at all points of the disc have closed linear span
equal to the continuous dual of `A`, and suppose `f * g` belongs to `A` for
every `f` in `A` and every `g` in `H∞`, with multiplication taken pointwise.
The proposed conclusion is that the annihilator of `X` in the continuous dual
is exactly the closed linear span of the evaluations `δ (z n)`. Both spans
are over `ℂ` and both closures are in the dual norm. The annihilator consists
of the continuous complex-linear functionals whose restriction to `X` is zero.
-/

namespace OMA.S_mo_265361

def HolomorphicOnUnitDisc (f : Complex.UnitDisc → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) ∧
    ∀ w : Complex.UnitDisc, F (w : ℂ) = f w

abbrev HInfinity :=
  {g : BoundedContinuousFunction Complex.UnitDisc ℂ //
    HolomorphicOnUnitDisc (fun w => g w)}

def IsHInfinityInterpolating (z : ℕ → Complex.UnitDisc) : Prop :=
  ∀ a : ℕ → ℂ, Bornology.IsBounded (Set.range a) →
    ∃ g : HInfinity, ∀ n : ℕ, g.1 (z n) = a n

theorem main :
    ∀ (z : ℕ → Complex.UnitDisc) (_ : IsHInfinityInterpolating z)
      (A : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
      (δ : Complex.UnitDisc → StrongDual ℂ A),
      Function.Injective (fun f : A => fun w : Complex.UnitDisc => δ w f) →
      (∀ f : A, HolomorphicOnUnitDisc (fun w => δ w f)) →
      (Submodule.span ℂ (Set.range δ)).topologicalClosure = ⊤ →
      (∀ (f : A) (g : HInfinity), ∃ h : A,
        ∀ w : Complex.UnitDisc, δ w h = δ w f * g.1 w) →
      let X : Submodule ℂ A := ⨅ n : ℕ, (δ (z n)).ker
      {l : StrongDual ℂ A | l.domRestrict X = 0} =
        ↑((Submodule.span ℂ (Set.range (fun n : ℕ => δ (z n)))).topologicalClosure) := by
  sorry

end OMA.S_mo_265361
