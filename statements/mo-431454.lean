import Mathlib

/-!
# Does a discriminant condition on $f(x,y)$ imply that $f$ is weighted homogeneous?

Source: https://mathoverflow.net/questions/431454
Credit: @bufoproover

Let $f=\sum_{i=0}^n f_i(x)y^i$ be a polynomial in $\mathbb C[x,y]$, with
$f_0,f_n\ne 0$. Here $n$ is the degree in $y$, and $n=0$ is allowed.
Let $\operatorname{Disc}_y(f)\in\mathbb C[x]$ be its discriminant in $y$.
At each $a\in\mathbb C$, its value is obtained by evaluating the degree-$n$
discriminant formula at the coefficients $f_i(a)$, retaining $n$ even
if the leading coefficient vanishes at $a$. For $n=0$ the discriminant is
taken to be $1$.

If $f_0$, $f_n$, and $\operatorname{Disc}_y(f)$ are all nonzero monomials in
$x$, must $f$ be weighted homogeneous? A nonzero monomial means $c x^k$
with $c\in\mathbb C\setminus\{0\}$ and $k\in\mathbb N$, including $k=0$.

The statement asserts the affirmative implication only. Weighted homogeneity
means there are integer weights $w_x,w_y$, not both zero, and an integer
$d$ such that every term $x^j y^i$ with nonzero coefficient has
$w_x j+w_y i=d$. Either weight may be negative or zero. The variable indices
are $0$ for $x$ and $1$ for $y$; in the iterated polynomial ring the outer
variable is $y$.
-/

namespace OMA.S_mo_431454

noncomputable def asPolynomialInY (f : MvPolynomial (Fin 2) ℂ) :
    Polynomial (Polynomial ℂ) :=
  MvPolynomial.eval₂
    ((Polynomial.C : Polynomial ℂ →+* Polynomial (Polynomial ℂ)).comp Polynomial.C)
    (fun i => if i = 0 then Polynomial.C Polynomial.X else Polynomial.X) f

def IsNonzeroMonomial (p : Polynomial ℂ) : Prop :=
  ∃ (k : ℕ) (c : ℂ), c ≠ 0 ∧ p = Polynomial.monomial k c

noncomputable def discY (p : Polynomial (Polynomial ℂ)) : Polynomial ℂ := by
  classical
  exact if p.natDegree = 0 then 1 else Polynomial.discr p

theorem main :
    ∀ f : MvPolynomial (Fin 2) ℂ,
      let p := asPolynomialInY f
      let n := p.natDegree
      p.coeff 0 ≠ 0 →
      p.coeff n ≠ 0 →
      IsNonzeroMonomial (p.coeff 0) →
      IsNonzeroMonomial (p.coeff n) →
      IsNonzeroMonomial (discY p) →
      ∃ (w : Fin 2 → ℤ) (d : ℤ), w ≠ 0 ∧ MvPolynomial.IsWeightedHomogeneous w f d := by
  sorry

end OMA.S_mo_431454
