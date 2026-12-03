import Mathlib

/-!
# Number of conjugacy classes of cyclic subgroups of order $pq$ of $GL_n(\mathbb{Z}/p\mathbb{Z}) \times GL_m(\mathbb{Z}/q\mathbb{Z})$

Source: https://mathoverflow.net/questions/245325
Credit: @bufoproover

First question: For distinct primes p and q and positive integers m and n,
how many conjugacy classes of cyclic subgroups of order pq are there in
GL_n(ℤ/pℤ) × GL_m(ℤ/qℤ)?

Second question: For a prime p and a positive integer k coprime to p, let m
be the multiplicative order of the residue of p in (ℤ/kℤ)ˣ. For positive n,
how many conjugacy classes of cyclic subgroups of order k are there in
GL_n(ℤ/p^mℤ)? This includes k = 1, for which m = 1.

Matrices of size n are indexed by Fin n. A subgroup has order d if it
has exactly d elements. Two subgroups count as one class exactly when
they are conjugate by an element of the full ambient group.

The statement gives exact finite sums for the two counts. For each
exponent a with 0 ≤ a < d and gcd(a,d) = 1, the summand counts pairs
(g,x) with x of exact order d and g x^a g⁻¹ = x. The sum is divided by
the group order times Euler's totient of d. In the first question the
same exponent acts on both factors. In the second question the sum is
evaluated over GL_n(ℤ/pℤ), while the subgroups being counted are in
GL_n(ℤ/p^mℤ).
-/

namespace OMA.S_mo_245325

open scoped Pointwise

abbrev GLMod (n r : ℕ) :=
  Matrix.GeneralLinearGroup (Fin n) (ZMod r)

abbrev CyclicSubgroupsOfOrder (G : Type*) [Group G] (d : ℕ) :=
  { H : Subgroup G // IsCyclic ↥H ∧ Nat.card ↥H = d }

noncomputable def cyclicConjCount (G : Type*) [Group G] (d : ℕ) : ℕ :=
  Nat.card (Quotient (Setoid.comap
    (fun H : CyclicSubgroupsOfOrder G d => H.val)
    (MulAction.orbitRel (ConjAct G) (Subgroup G))))

noncomputable def powerConjCountFormula (G : Type*) [Group G] (d : ℕ) : ℕ := by
  classical
  exact
    ((Finset.range d).filter (fun a => Nat.Coprime a d)).sum
        (fun a => Nat.card { z : G × G //
          orderOf z.2 = d ∧ z.1 * z.2 ^ a * z.1⁻¹ = z.2 }) /
      (Nat.card G * Nat.totient d)

theorem main :
    (∀ p q m n : ℕ, p.Prime → q.Prime → p ≠ q → 0 < m → 0 < n →
      cyclicConjCount (GLMod n p × GLMod m q) (p * q) =
        powerConjCountFormula (GLMod n p × GLMod m q) (p * q)) ∧
    (∀ (p k n : ℕ), p.Prime → 0 < k → 0 < n → ∀ hkp : k.Coprime p,
      let m := orderOf (ZMod.unitOfCoprime p hkp.symm)
      cyclicConjCount (GLMod n (p ^ m)) k =
        powerConjCountFormula (GLMod n p) k) := by
  sorry

end OMA.S_mo_245325
