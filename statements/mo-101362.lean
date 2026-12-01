import Mathlib

/-!
# What odd-length binary codes have Hamming weights restricted to be multiples of eight?

Source: https://mathoverflow.net/questions/101362
Credit: @bufoproover

Let G be a binary k by n generator matrix. Its k rows span the linear
[n,k] code C over GF(2). A parity-check matrix H has n − k rows forming
a basis of the dual code, whose words are orthogonal to every row of G
under the coordinate dot product over GF(2).

Suppose n is odd and the Hamming weight of every word of C, not just
each generator row, is divisible by eight. Which minimum distances can
the dual have, and what families of codes realize them? The source lists
the length-eight repetition example for distance two, although its
length is even, and the length-fifteen Reed–Muller example with Hamming
dual for distance three. Its proposed Golay-based example for distance
four actually had dual distance three.

We use ZMod 2 for GF(2) and index the n coordinates by Fin n, starting
at zero. We represent C by its row space, so k is its dimension and
neither row basis needs to be chosen. Hamming weight counts nonzero
coordinates. The dual has minimum distance d exactly when every nonzero
dual word has weight at least d and some nonzero dual word has weight d.
The spectrum is all positive natural numbers, and the family assertion
is that each such distance occurs at arbitrarily large odd lengths.
-/

namespace OMA.S_mo_101362

noncomputable def dualCode {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.BilinForm.orthogonal
    (Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) (ZMod 2))) C

def Claim : Prop :=
    ∀ d N : ℕ,
      (∃ n : ℕ, N ≤ n ∧ Odd n ∧
        ∃ C : Submodule (ZMod 2) (Fin n → ZMod 2),
          (∀ x ∈ C, 8 ∣ hammingNorm x) ∧
          (∀ y ∈ dualCode C, y ≠ 0 → d ≤ hammingNorm y) ∧
          (∃ y ∈ dualCode C, y ≠ 0 ∧ hammingNorm y = d)) ↔ 0 < d


theorem main : Claim := by
  sorry

end OMA.S_mo_101362
