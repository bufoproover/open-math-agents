import Mathlib

/-!
# On the Dunford-Pettis property and multiplier algebras

Source: https://mathoverflow.net/questions/456388
Credit: @bufoproover

Let A be a complex C⋆-algebra, not necessarily unital, and let A∗ denote its
continuous complex-linear dual. Identify A with its canonical image in its
bidual A∗∗. In the canonical W⋆-algebra structure on A∗∗, the multiplier algebra
M(A) consists of the elements x such that ax and xa both belong to A for every
a in A. The products ax and xa are represented by the second transposes of
left and right multiplication by a, respectively.

Suppose A∗ has the Dunford-Pettis property. In its sequential formulation,
this says that for sequences yₙ in A∗ and xₙ in A∗∗ tending to zero in
σ(A∗, A∗∗) and σ(A∗∗, A∗∗∗), respectively, xₙ(yₙ) tends to zero.

The question asks whether, under that hypothesis, xₙ(yₙ) also tends to zero
for every sequence yₙ in A∗ tending to zero in σ(A∗, A∗∗) and every sequence
xₙ in M(A) tending to zero in σ(M(A), A∗). The latter topology is the
restriction to M(A) of the weak-star topology of A∗∗: it tests xₙ against every
fixed y in A∗. The pairing is evaluation, with no conjugation. All sequences
are indexed by ℕ starting at zero, with limits as n tends to infinity.
The statement below asserts the affirmative answer.
-/

namespace OMA.S_mo_456388

open Filter
open scoped Topology

noncomputable def multiplierSet (A : Type*) [NonUnitalCStarAlgebra A] :
    Set (StrongDual ℂ (StrongDual ℂ A)) :=
  let mul := ContinuousLinearMap.mul ℂ A
  let precomp := (ContinuousLinearMap.compL ℂ A A ℂ).flip
  let image := Set.range (fun a : A => NormedSpace.inclusionInDoubleDual ℂ A a)
  {x | ∀ a : A,
    x.comp (precomp (mul a)) ∈ image ∧
    x.comp (precomp (mul.flip a)) ∈ image}

def DunfordPettisProperty (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Prop :=
  ∀ (y : ℕ → E) (x : ℕ → StrongDual ℂ E),
    Tendsto (fun n => toWeakSpace ℂ E (y n)) atTop (𝓝 0) →
    Tendsto (fun n => toWeakSpace ℂ (StrongDual ℂ E) (x n)) atTop (𝓝 0) →
    Tendsto (fun n => x n (y n)) atTop (𝓝 0)

theorem main : ∀ (A : Type*) [NonUnitalCStarAlgebra A],
    DunfordPettisProperty (StrongDual ℂ A) →
    ∀ (y : ℕ → StrongDual ℂ A) (x : ℕ → ↥(multiplierSet A)),
      Tendsto (fun n => toWeakSpace ℂ (StrongDual ℂ A) (y n)) atTop (𝓝 0) →
      Tendsto (fun n => (StrongDual.toWeakDual (x n).val : WeakDual ℂ (StrongDual ℂ A)))
        atTop (𝓝 0) →
      Tendsto (fun n => (x n).val (y n)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_456388
