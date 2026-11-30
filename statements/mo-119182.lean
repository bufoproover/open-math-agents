import Mathlib

/-!
# Asymptotics of system of linear equations

Source: https://mathoverflow.net/questions/119182
Credit: @bufoproover

For each integer n ≥ 2, M(p) is defined for 1 ≤ p ≤ n − 1 and N(p) is
defined for 0 ≤ p ≤ n − 2. A solution is a pair of real-valued functions
on these ranges satisfying the following equations, with all coefficients
computed in the reals:

* For 2 ≤ p ≤ n − 1,
  M(p) = 1 + ((n − p − 1)/n) M(n − 1) + (2/n) N(p − 1)
  + ((p − 1)/n) M(p − 1).
* For 1 ≤ p ≤ n − 2,
  N(p) = 1 + ((n − p − 1)/n) M(n − 1) + (p/n) N(p − 1).
* M(1) = 1 + ((n − 2)/n) M(n − 1) + (2/n) N(0).
* N(0) = 1 + ((n − 1)/n) M(n − 1).

For n = 2 the system gives M(1) = 4, and for n = 3 it gives
M(2) = 33/5. The cross-post plots the values up to n = 10000 and reports
a least-squares fit of roughly 0.7 n^1.49 + 301. Computations up to
n = 1000000 suggest the claim to prove: for solutions of this system,
M(n − 1) is Θ(n^(3/2)) as n tends to infinity.

Both functions are stored on `Fin (n - 1)`: index i represents M(i + 1)
for M and N(i) for N. The terminal-value sequence is extended by zero
at n = 0 and n = 1 only to give it domain ℕ for the asymptotic statement.
-/

namespace OMA.S_mo_119182

def IsSolution (n : ℕ) (hn : 2 ≤ n) (M N : Fin (n - 1) → ℝ) : Prop :=
  let last : ℝ := M ⟨n - 2, by omega⟩
  (∀ (p : ℕ) (hlo : 2 ≤ p) (hhi : p ≤ n - 1),
    M ⟨p - 1, by omega⟩ =
      1 + (((n : ℝ) - (p : ℝ) - 1) / (n : ℝ)) * last
        + ((2 : ℝ) / (n : ℝ)) * N ⟨p - 1, by omega⟩
        + (((p : ℝ) - 1) / (n : ℝ)) * M ⟨p - 2, by omega⟩) ∧
  (∀ (p : ℕ) (hlo : 1 ≤ p) (hhi : p ≤ n - 2),
    N ⟨p, by omega⟩ =
      1 + (((n : ℝ) - (p : ℝ) - 1) / (n : ℝ)) * last
        + ((p : ℝ) / (n : ℝ)) * N ⟨p - 1, by omega⟩) ∧
  (M ⟨0, by omega⟩ =
    1 + (((n : ℝ) - 2) / (n : ℝ)) * last
      + ((2 : ℝ) / (n : ℝ)) * N ⟨0, by omega⟩) ∧
  (N ⟨0, by omega⟩ = 1 + (((n : ℝ) - 1) / (n : ℝ)) * last)

def Claim : Prop :=
    ∀ (M N : (n : ℕ) → Fin (n - 1) → ℝ),
      (∀ (n : ℕ) (hn : 2 ≤ n), IsSolution n hn (M n) (N n)) →
      Asymptotics.IsTheta Filter.atTop
        (fun n : ℕ => if hn : 2 ≤ n then M n ⟨n - 2, by omega⟩ else 0)
        (fun n : ℕ => Real.rpow (n : ℝ) (3 / 2 : ℝ))


theorem main : Claim := by
  sorry

end OMA.S_mo_119182
