import Mathlib

/-!
# What does this exponential sum evaluate to?

Source: https://mathoverflow.net/questions/404172
Credit: @bufoproover

For natural numbers k and l, put k' = k / gcd(k,l) and l' = l / gcd(l,k).
Take k' and q to be positive, take h to be a natural number, and let b be
any natural representative of its residue class modulo q. Retain the stated
assumptions gcd(h,l') = gcd(k',l) = gcd(b,q) = 1.

Evaluate the sum S of e(hl'a'/k') over natural numbers a' with
1 ≤ a' ≤ k', gcd(a',k') = 1, and a' congruent to b modulo q, and give a
necessary and sufficient condition for S to be nonzero. Here
e(x) = exp(2πix), and the division in its argument is not natural number
division. The congruence is modulo q itself, not modulo gcd(k',q).

For the evaluation, put z = e(hl'/k'). For each positive divisor d of k'
coprime to q, let r_d be the least positive solution of a' ≡ 0 (mod d)
and a' ≡ b (mod q). It is sought in the inclusive interval [1,dq].
Let N_d = 0 if r_d > k', and otherwise let N_d = 1 + (k' - r_d) / (dq),
using natural number division. The contribution of d is μ(d) z^r_d
times the geometric quotient (1 - z^(dqN_d)) / (1 - z^(dq)), with the
quotient interpreted as N_d when z^(dq) = 1.

The corresponding integer polynomial P is the sum, over the same divisors,
of μ(d) X^r_d times the sum of X^(dqj) for 0 ≤ j < N_d. Empty sums are
zero. The nonvanishing test is that the remainder of P modulo the
cyclotomic polynomial of index k' / gcd(k',hl') is nonzero.
-/

namespace OMA.S_mo_404172

open scoped BigOperators

noncomputable def phase (m k : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (k : ℂ))

theorem main :
    ∀ (h k l q b : ℕ),
      let k' := k / Nat.gcd k l
      let l' := l / Nat.gcd l k
      0 < k' → 0 < q → Nat.Coprime h l' → Nat.Coprime k' l → Nat.Coprime b q →
      let S : ℂ :=
        ∑ a' ∈ (Finset.Icc 1 k').filter
          (fun a' => Nat.Coprime a' k' ∧ Nat.ModEq q a' b),
          phase (h * l' * a') k'
      let z := phase (h * l') k'
      let D := k'.divisors.filter (fun d => Nat.Coprime d q)
      let r (d : ℕ) : ℕ :=
        WithTop.untopD 0
          (((Finset.Icc 1 (d * q)).filter
            (fun a' => Nat.ModEq d a' 0 ∧ Nat.ModEq q a' b)).min)
      let N (d : ℕ) : ℕ :=
        if r d ≤ k' then 1 + (k' - r d) / (d * q) else 0
      let X : Polynomial ℤ := Polynomial.X
      let P : Polynomial ℤ :=
        ∑ d ∈ D, Polynomial.C (ArithmeticFunction.moebius d) * X ^ (r d) *
          (∑ j ∈ Finset.range (N d), X ^ (d * q * j))
      S = (∑ d ∈ D, (ArithmeticFunction.moebius d : ℂ) * z ^ (r d) *
        (if z ^ (d * q) = 1 then (N d : ℂ)
         else (1 - z ^ (d * q * N d)) / (1 - z ^ (d * q)))) ∧
      (S ≠ 0 ↔
        Polynomial.modByMonic P
          (Polynomial.cyclotomic (k' / Nat.gcd k' (h * l')) ℤ) ≠ 0) := by
  sorry

end OMA.S_mo_404172
