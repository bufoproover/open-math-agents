import Mathlib

/-!
# Combinatorial models of the refined inverse Eulerian numbers

Source: https://mathoverflow.net/questions/426884
Credit: @bufoproover

The refined Eulerian polynomials of A145271 give a substitution E sending
(c₁, c₂, …) to (b₁, b₂, …): if f(0) = 0 and
1 / f'(x) = 1 + ∑_{k ≥ 1} cₖ x^k/k!, then the compositional inverse
of f is x + ∑_{k ≥ 1} bₖ x^(k+1)/(k+1)!. The substitution E is
L ∘ P, where L is Lagrange inversion in this shifted indexing and P takes
the reciprocal of an exponential generating series with constant term 1.
Both are involutions, so the inverse substitution is P ∘ L.

The question asks for a combinatorial model of the full inverse substitution,
not just its Ward specialization. Take independent indeterminates a₁, a₂, …
over ℚ, with aₖ represented by variable k − 1 in Lean. If
f(x) = x + ∑_{k ≥ 1} aₖ x^(k+1)/(k+1)! and U is its compositional
inverse at zero, the inverse refined Eulerian polynomial of index n is
n! times the coefficient of x^n in 1 / U'(x), equivalently in f'(U(x)).
The index n ranges over all natural numbers, including n = 0.

The signed model uses rooted trees with leaves labeled by Fin n and unordered
children, counted once up to root- and label-preserving isomorphism. The root
is distinguished and is not a labeled leaf. It may have one child, whereas
every nonroot internal vertex has at least two. The root with k children
weighs aₖ, with a₀ = 1; a nonroot internal vertex with d children weighs
−a_{d−1}; a labeled leaf weighs 1. For n = 0 the only tree is the bare root.

A tree is encoded by the family of descendant leaf sets of its nonroot
vertices. These sets are nonempty, include all singletons, and any two are
nested or disjoint. The root children are the maximal sets in the family;
the children of any other vertex are the maximal proper subsets of its set
in the family. The required identity equates the polynomial of index n with
the sum, over these trees, of the products of their vertex weights.
-/

namespace OMA.S_mo_426884

abbrev CoeffRing := MvPolynomial ℕ ℚ

noncomputable def a : ℕ → CoeffRing
  | 0 => 1
  | Nat.succ k => MvPolynomial.X k

noncomputable def inputSeries : PowerSeries CoeffRing :=
  PowerSeries.mk fun
    | 0 => 0
    | 1 => 1
    | Nat.succ (Nat.succ k) =>
        MvPolynomial.C ((Nat.factorial (k + 2) : ℚ)⁻¹) * a (k + 1)

noncomputable def inverseRefinedSeries : PowerSeries CoeffRing := by
  have h : PowerSeries.coeff (R := CoeffRing) 1 inputSeries = 1 := by
    simp [inputSeries]
  letI : Invertible (PowerSeries.coeff (R := CoeffRing) 1 inputSeries) := by
    rw [h]
    exact invertibleOne
  exact (PowerSeries.derivative (R := CoeffRing) inputSeries).subst
    (PowerSeries.substInv inputSeries)

abbrev LeafSet (n : ℕ) := Finset (Fin n)

noncomputable def treeFamilies (n : ℕ) : Finset (Finset (LeafSet n)) := by
  classical
  exact Finset.univ.filter fun T =>
    (∀ A ∈ T, (A : LeafSet n).Nonempty) ∧
    (∀ i : Fin n, ({i} : LeafSet n) ∈ T) ∧
    (∀ A ∈ T, ∀ B ∈ T, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)

abbrev Tree (n : ℕ) := {T // T ∈ treeFamilies n}

noncomputable def childClusters {n : ℕ} (T : Tree n)
    (parent : Option (LeafSet n)) : Finset (LeafSet n) := by
  classical
  let below : LeafSet n → Prop := fun A =>
    match parent with
    | none => True
    | some B => A ⊂ B
  exact T.val.filter fun A =>
    below A ∧ ¬ (∃ B ∈ T.val, below B ∧ A ⊂ B)

noncomputable def vertexWeight {n : ℕ} (T : Tree n)
    (v : Option (LeafSet n)) : CoeffRing :=
  match v with
  | none => a (childClusters T none).card
  | some A =>
      if A.card = 1 then 1 else -(a ((childClusters T (some A)).card - 1))

noncomputable def treeWeight {n : ℕ} (T : Tree n) : CoeffRing :=
  vertexWeight T none * T.val.prod (fun A => vertexWeight T (some A))

theorem main : ∀ n : ℕ,
    (treeFamilies n).attach.sum (treeWeight (n := n)) =
      (Nat.factorial n : CoeffRing) * PowerSeries.coeff (R := CoeffRing) n inverseRefinedSeries := by
  sorry

end OMA.S_mo_426884
