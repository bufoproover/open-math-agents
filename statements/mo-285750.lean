import Mathlib

/-!
# Connection between Gauss's lemma and Zolotarev's lemma

Source: https://mathoverflow.net/questions/285750
Credit: @bufoproover

For an odd prime p and 1 ≤ a ≤ p - 1, Gauss's lemma gives the
Legendre symbol (a/p) as (-1)^k, where k counts the least positive
residues of ax greater than p/2 for 1 ≤ x ≤ (p - 1)/2.
Zolotarev's lemma gives the same symbol as the sign of multiplication
by a modulo p on the labels 1 through p - 1. Thus the lower and upper
halves form an indicator partition for the multiplication permutations.

An indicator partition for a set X of permutations is a pair of
disjoint parts A and B covering all the labels, such that for each
σ in X the sign of σ equals (-1) raised to the size of σ(A) ∩ B.
The parts may be empty and need not have equal size. In Lean the index
i in Fin (p - 1) represents label i.val + 1, and B is the complement of A.

The source asks whether every subgroup G of S_(p - 1) admits an
indicator partition, and more generally which subgroups do. The full
group for p = 5 answers the universal question negatively: a
transposition has odd crossing count exactly when it swaps labels in
opposite parts, and not every pair of labels can lie in opposite parts.
The source also asks about prior work; the theorem addresses the
mathematical classification question.

The classification uses binary linear codes. For each self-orthogonal
code C, meaning that the dot product of any two of its words is zero,
form the space of words x such that the word with coordinates
x(i) + x(σ⁻¹(i)) belongs to C for every σ in G. For each vector of
a basis of this space, form a column indexed by G: its σ-entry is half
the Hamming weight of that difference word, reduced modulo 2. The
weight is even, and the span of the columns does not depend on the
choice of basis. The subgroups admitting an indicator partition are
exactly those for which, for at least one such code C, the column span
contains the vector that is 0 on even permutations and 1 on odd ones.
-/

namespace OMA.S_mo_285750

abbrev BinaryWords (n : ℕ) := Fin n → ZMod 2

def orbitDifference {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    BinaryWords n →ₗ[ZMod 2] BinaryWords n :=
  LinearMap.pi fun i : Fin n =>
    (LinearMap.proj i : BinaryWords n →ₗ[ZMod 2] ZMod 2) +
      LinearMap.proj (σ.symm i)

noncomputable def differenceSpace {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n)))
    (C : Submodule (ZMod 2) (BinaryWords n)) :
    Submodule (ZMod 2) (BinaryWords n) :=
  ⨅ σ : G, C.comap (orbitDifference (σ : Equiv.Perm (Fin n)))

noncomputable def halfWeightColumns {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n)))
    (C : Submodule (ZMod 2) (BinaryWords n)) : Set (G → ZMod 2) :=
  let b := Module.Free.chooseBasis (ZMod 2) (↥(differenceSpace G C))
  Set.range fun j => fun σ : G =>
    ((hammingNorm (orbitDifference (σ : Equiv.Perm (Fin n)) (b j).val) / 2 :
      ℕ) : ZMod 2)

theorem main :
    ∀ (p : ℕ), Nat.Prime p → Odd p →
      ∀ G : Subgroup (Equiv.Perm (Fin (p - 1))),
        (∃ A : Finset (Fin (p - 1)), ∀ σ ∈ G,
          (-1 : ℤ) ^ ((A.map σ.toEmbedding) ∩ (Finset.univ \ A)).card =
            (Equiv.Perm.sign σ : ℤ)) ↔
        (∃ C : Submodule (ZMod 2) (BinaryWords (p - 1)),
          (∀ x ∈ C, ∀ y ∈ C, dotProduct x y = 0) ∧
          (fun σ : G =>
            if (Equiv.Perm.sign (σ : Equiv.Perm (Fin (p - 1))) : ℤ) = -1
            then (1 : ZMod 2) else 0) ∈
              Submodule.span (ZMod 2) (halfWeightColumns G C)) := by
  sorry

end OMA.S_mo_285750
