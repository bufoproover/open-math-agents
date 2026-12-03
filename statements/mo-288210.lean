import Mathlib

/-!
# Collinearity in Enumerations of the Rationals

Source: https://mathoverflow.net/questions/288210
Credit: @bufoproover

Motivated by the No Three-in-a-Line problem on the whole integer lattice,
take a non-redundant enumeration of rationals from either the Stern–Brocot
tree or the Calkin–Wilf tree. Write its k-th fraction as xₖ/yₖ and associate
to it the lattice point Pₖ = (xₖ, yₖ).

For each of the two enumerations, classify the indices k for which Pₖ is
collinear with Pᵢ and Pⱼ for at least one pair i < j < k, and classify the
indices k for which there is exactly one such pair. Distinct pairs count
separately even if they determine the same line. Collinearity is tested by
the vanishing of the integer determinant with rows Pᵢ − Pₖ and Pⱼ − Pₖ.

Both traversals are breadth-first and left to right within each level, with
the root 1/1 at index 0. They enumerate the positive rationals, represented
in lowest terms with positive denominators. For Stern–Brocot, the initial
bounds 0/1 and 1/0 are not enumerated. A node with bounds l and r is their
mediant, and its left and right children have bounds (l, mediant) and
(mediant, r), respectively. For Calkin–Wilf, the left and right children of
a/b are a/(a+b) and (a+b)/b, respectively. Level d starts at index 2^d − 1.
-/

namespace OMA.S_mo_288210

open Matrix

abbrev LatticePoint := ℤ × ℤ

def sternBrocotNode : ℕ → ℕ → LatticePoint → LatticePoint → LatticePoint
  | 0, _, lo, hi => lo + hi
  | d + 1, j, lo, hi =>
      let mid := lo + hi
      if j < 2 ^ d then
        sternBrocotNode d j lo mid
      else
        sternBrocotNode d (j - 2 ^ d) mid hi

def calkinWilfNode : ℕ → ℕ → LatticePoint → LatticePoint
  | 0, _, p => p
  | d + 1, j, (a, b) =>
      if j < 2 ^ d then
        calkinWilfNode d j (a, a + b)
      else
        calkinWilfNode d (j - 2 ^ d) (a + b, b)

def sternBrocot (k : ℕ) : LatticePoint :=
  let d := Nat.log2 (k + 1)
  sternBrocotNode d (k + 1 - 2 ^ d) (0, 1) (1, 0)

def calkinWilf (k : ℕ) : LatticePoint :=
  let d := Nat.log2 (k + 1)
  calkinWilfNode d (k + 1 - 2 ^ d) (1, 1)

noncomputable def earlierPairCount (p : ℕ → LatticePoint) (k : ℕ) : ℕ :=
  let s := Finset.range k
  ((s.product s).filter (fun ij =>
    let u := p ij.1 - p k
    let v := p ij.2 - p k
    ij.1 < ij.2 ∧ Matrix.det !![u.1, u.2; v.1, v.2] = 0)).card

theorem main :
    ∀ k : ℕ,
      (0 < earlierPairCount sternBrocot k ↔ k = 3 ∨ k = 6 ∨ 7 ≤ k) ∧
      (earlierPairCount sternBrocot k = 1 ↔ k = 3 ∨ k = 6 ∨ k = 8) ∧
      (0 < earlierPairCount calkinWilf k ↔ k = 3 ∨ k = 6 ∨ 7 ≤ k) ∧
      (earlierPairCount calkinWilf k = 1 ↔ k = 3 ∨ k = 6 ∨ k = 10) := by
  sorry

end OMA.S_mo_288210
