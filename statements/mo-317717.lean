import Mathlib

/-!
# What is the expected minimum total matching distance between two partitions of identically and independently distributed points?

Source: https://mathoverflow.net/questions/317717
Credit: @bufoproover

Place N vehicles and N riders independently and uniformly in the closed unit
square. The labels 1 through N in each sample are represented by `Fin N`.
A permutation π matches rider i to vehicle π(i). Let Z be the minimum, over
all permutations, of the sum of ordinary Euclidean distances of the matched
pairs. The distances are not squared and do not wrap around the boundary.
For N = 0 the unique empty matching has cost zero. The joint law is the
product of 2N copies of Lebesgue measure restricted to the unit square,
which has area one.

The question asks how to derive E(Z) for finite N without using statistical
mechanics. The source does not prescribe a closed form. Here an exact
convergent series of explicitly computable rational terms serves as the
evaluation. For a grid of side m, with integer coordinates 0 through m − 1,
give each edge the floor of its Euclidean length in grid units. For each
integer k from 1 through 2Nm, count the labeled grid configurations in
which every matching has integer cost at least k. Let A(N,m) be the sum
of these counts divided by m^(4N+1). The formula sums the successive
differences A(N,2^(j+1)) − A(N,2^j) for j starting at zero.
-/

namespace OMA.S_mo_317717

open MeasureTheory
open scoped BigOperators

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def unitSquare : Set Plane :=
  {p | ∀ j : Fin 2, p j ∈ Set.Icc (0 : ℝ) 1}

noncomputable def jointLaw (n : ℕ) : Measure ((Fin n ⊕ Fin n) → Plane) :=
  Measure.pi (fun _ : Fin n ⊕ Fin n => (volume : Measure Plane).restrict unitSquare)

noncomputable def matchingCost {n : ℕ} (x : (Fin n ⊕ Fin n) → Plane) : ℝ :=
  Finset.inf' (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (by exact ⟨Equiv.refl (Fin n), Finset.mem_univ _⟩)
    (fun π => ∑ i : Fin n, dist (x (Sum.inl (π i))) (x (Sum.inr i)))

def gridDist {m : ℕ} (a b : Fin m × Fin m) : ℕ :=
  Nat.sqrt (Nat.dist a.1.val b.1.val ^ 2 + Nat.dist a.2.val b.2.val ^ 2)

def gridCount (n m k : ℕ) : ℕ :=
  ((Finset.univ : Finset ((Fin n ⊕ Fin n) → Fin m × Fin m)).filter
    (fun x =>
      (∑ π : Equiv.Perm (Fin n),
        if (∑ i : Fin n, gridDist (x (Sum.inl (π i))) (x (Sum.inr i))) < k
        then (1 : ℕ) else 0) = 0)).card

noncomputable def gridAverage (n m : ℕ) : ℝ :=
  let total : ℕ := ∑ k ∈ Finset.Icc 1 (2 * n * m), gridCount n m k
  (total : ℝ) / (m : ℝ) ^ (4 * n + 1)

theorem main :
    ∀ n : ℕ,
      HasSum (fun j : ℕ => gridAverage n (2 ^ (j + 1)) - gridAverage n (2 ^ j))
        (∫ x, matchingCost x ∂(jointLaw n)) := by
  sorry

end OMA.S_mo_317717
