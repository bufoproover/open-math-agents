import Mathlib

/-!
# Uniformizer for splitting field of p^{1/p^n} over p-adics

Source: https://mathoverflow.net/questions/230612
Credit: @bufoproover

Find an explicit uniformizer for ℚ_p(ζ_{p^n}, p^{1/p^n}) over ℚ_p.
Here p is any prime, including 2, and n is a positive integer. Set m = p^n.
Take ζ to be any primitive m-th root of unity and α to be any m-th root of p
in the splitting field K of X^m − p over ℚ_p. A uniformizer is an element
of the valuation ring of K that generates its maximal ideal. The valuation
ring is represented by the integral closure of ℤ_p in K.

The explicit construction below uses a finite search over rational
polynomials. Set B = p^(2n+3). For each integer k from 0 through B^(m*m) − 1,
the coefficient of X^i Y^j, for 0 ≤ i,j < m, is the base-B digit of k at
position i*m+j, starting at position zero, divided by p^(2n+1).
Compute the characteristic polynomial of multiplication by this candidate
in ℚ[X,Y]/(X^m − p, Y^m − 1), using the basis X^i Y^j in the same ranges.
Keep only candidates whose nonleading characteristic coefficients all have
p-adic norm less than one and whose constant characteristic coefficient
is nonzero. Choose the candidate for which that constant coefficient has
largest p-adic norm, breaking ties by smallest k and using k = 0 if none
qualifies. The output is the selected polynomial evaluated at X = α
and Y = ζ.
-/

namespace OMA.S_mo_230612

open scoped BigOperators

abbrev K (p n : ℕ) [Fact (Nat.Prime p)] : Type :=
  Polynomial.SplittingField
    (Polynomial.X ^ (p ^ n) - Polynomial.C (p : Padic p))

def radix (p n : ℕ) : ℕ :=
  p ^ (2 * n + 3)

def digit (p n k t : ℕ) : ℕ :=
  (k / radix p n ^ t) % radix p n

noncomputable def candidateCharpoly (p n k : ℕ) : Polynomial ℚ :=
  let m := p ^ n
  let M : Matrix (Fin m × Fin m) (Fin m × Fin m) ℚ :=
    Matrix.of fun r c =>
      let i := (r.1.val + m - c.1.val) % m
      let j := (r.2.val + m - c.2.val) % m
      (digit p n k (i * m + j) : ℚ) * (p : ℚ) ^ ((i + c.1.val) / m) /
        (p : ℚ) ^ (2 * n + 1)
  M.charpoly

noncomputable def selectedIndex (p n : ℕ) [Fact (Nat.Prime p)] : ℕ := by
  classical
  let m := p ^ n
  exact (List.range (radix p n ^ (m * m))).foldl
    (fun best k =>
      let f := candidateCharpoly p n k
      if padicNorm p ((candidateCharpoly p n best).coeff 0) < padicNorm p (f.coeff 0) ∧
          (∀ t : Fin (m * m), padicNorm p (f.coeff t.val) < 1)
      then k else best)
    0

noncomputable def uniformizerCandidate (p n : ℕ) [Fact (Nat.Prime p)]
    (ζ α : K p n) : K p n :=
  let m := p ^ n
  let k := selectedIndex p n
  (∑ i : Fin m, ∑ j : Fin m,
    (digit p n k (i.val * m + j.val) : K p n) * α ^ i.val * ζ ^ j.val) /
    (p : K p n) ^ (2 * n + 1)

theorem main :
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ), 0 < n →
      ∀ (ζ α : K p n), IsPrimitiveRoot ζ (p ^ n) →
        α ^ (p ^ n) = (p : K p n) →
        letI : Algebra (PadicInt p) (K p n) :=
          ((algebraMap (Padic p) (K p n)).comp (PadicInt.subring p).subtype).toAlgebra
        ∃ π : integralClosure (PadicInt p) (K p n),
          (π : K p n) = uniformizerCandidate p n ζ α ∧
            (Ideal.span ({π} : Set (integralClosure (PadicInt p) (K p n)))).IsMaximal := by
  sorry

end OMA.S_mo_230612
