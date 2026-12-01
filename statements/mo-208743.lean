import Mathlib

/-!
# Evaluate a multiple integral

Source: https://mathoverflow.net/questions/208743
Credit: @bufoproover

For a fixed natural number N ≥ 1, compute the integral of
exp(−∑ᵢ rᵢ²) ∏ᵢⱼ sinh(rᵢ − rⱼ), with the product over 1 ≤ i < j ≤ N,
on the chamber 0 ≤ r_N ≤ ··· ≤ r_1, with respect to product Lebesgue
measure. The n in the displayed integral is taken to be N. Lean coordinate
i represents r_(i+1), and an empty product is 1. The source welcomes a
matrix-theoretic interpretation or one from any other field.

The exact evaluation stated here is π^(N/2) exp(N(N²−1)/12) Pf(B) / 2^(N choose 2),
where N/2 in the exponent of π is real division. With zero-based indices,
let X_i be independent normal variables with mean (N−1−2i)/2 and variance 1/2.
For distinct i and j, entry B_ij is the probability of 0 ≤ X_j ≤ X_i minus
the probability of 0 ≤ X_i ≤ X_j. The diagonal is zero. For odd N, append
a last column with entries Pr(X_i ≥ 0), its negative transpose as the last
row, and a zero corner. For a matrix of size 2m, the Pfaffian is the signed
sum over all permutations, pairing positions 2k and 2k+1 for 0 ≤ k < m,
divided by 2^m m!.
-/

namespace OMA.S_mo_208743

open MeasureTheory
open scoped BigOperators

def chamber (N : ℕ) : Set (Fin N → ℝ) :=
  {r | (∀ i, 0 ≤ r i) ∧ Antitone r}

noncomputable def gaussian (a : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal a (1 / 2)

noncomputable def orderedProbability (a b : ℝ) : ℝ :=
  ((gaussian a).prod (gaussian b)).real
    {xy : ℝ × ℝ | 0 ≤ xy.2 ∧ xy.2 ≤ xy.1}

noncomputable def gaussianMean (N i : ℕ) : ℝ :=
  ((N : ℝ) - 1 - 2 * (i : ℝ)) / 2

noncomputable def probabilityMatrix (N : ℕ) :
    Matrix (Fin (2 * ((N + 1) / 2))) (Fin (2 * ((N + 1) / 2))) ℝ :=
  Matrix.of fun i j =>
    let a := gaussianMean N i.val
    let b := gaussianMean N j.val
    if i.val < N then
      if j.val < N then orderedProbability a b - orderedProbability b a
      else (gaussian a).real (Set.Ici 0)
    else if j.val < N then -((gaussian b).real (Set.Ici 0))
    else 0

noncomputable def pfaffian {m : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin (2 * m)),
    (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) *
      (∏ k : Fin m,
        A (σ ⟨2 * k.val, by have hk := k.isLt; omega⟩)
          (σ ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩))) /
    ((2 : ℝ) ^ m * (Nat.factorial m : ℝ))

def Claim : Prop := ∀ N : ℕ, 1 ≤ N →
    (∫ r in chamber N,
      Real.exp (-(∑ i : Fin N, (r i) ^ 2)) *
        (∏ ij ∈ (Finset.univ.filter fun ij : Fin N × Fin N => ij.1 < ij.2),
          Real.sinh (r ij.1 - r ij.2))
      ∂(Measure.pi (fun _ : Fin N => (volume : Measure ℝ)))) =
    (Real.pi ^ ((N : ℝ) / 2) *
        Real.exp ((N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12) /
        (2 : ℝ) ^ (Nat.choose N 2)) *
      pfaffian (m := (N + 1) / 2) (probabilityMatrix N)


theorem main : Claim := by
  sorry

end OMA.S_mo_208743
