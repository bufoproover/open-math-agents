import Mathlib

/-!
# Is $X$ closed in $Aut_{\mathbb{C}(t)}(\mathbb{C}(t)[x_1,\ldots, x_n])$?

Source: https://mathoverflow.net/questions/373480
Credit: @bufoproover

Let $K=\mathbb{C}(t)$ and consider the inclusion of $\mathbb{C}$-algebras
$A=\mathbb{C}[t][x_1,\ldots,x_n]\subset B=K[x_1,\ldots,x_n]$ induced by
$\mathbb{C}[t]\subset K$. The number of variables $n$ ranges over the natural
numbers, and `Fin n` indexes the variables, with index $i$ representing $x_{i+1}$.
Let $G=\operatorname{Aut}_{K}(B)$, with no requirement that its elements fix
the origin. In the power series topology (arXiv:1712.01490, p. 2), a basic
neighborhood of $\pi\in G$, for each natural number $d$, consists of the
automorphisms whose images of every variable agree with those under $\pi$ in
all monomial coefficients of total degree at most $d$, including degree zero.
The degree here counts only the exponents of the $x_i$, not those of $t$.

For each fixed $f\in B$, is $X=\{\pi\in G\mid\pi(f)\in A\}$ closed in $G$?

For the second question, identify $\mathcal{A}=\operatorname{Der}_{\mathbb{C}[t]}(A)$
with the derivations in $\mathcal{B}=\operatorname{Der}_{K}(B)$ whose coefficients
in the basis of partial derivatives with respect to the $x_i$ lie in $A$.
These coefficients are the values on the variables. For each fixed
$D\in\mathcal{B}$, is $\mathbf{X}=\{\pi\in G\mid\pi(D)\in\mathcal{A}\}$
closed in the same topology, where $\pi(D)=\pi\circ D\circ\pi^{-1}$?
In both questions membership in $A$ means membership in the range of the
coefficient inclusion. The statement asserts an affirmative answer to both.
-/

namespace OMA.S_mo_373480

abbrev K := RatFunc ℂ
abbrev A (n : ℕ) := MvPolynomial (Fin n) (Polynomial ℂ)
abbrev B (n : ℕ) := MvPolynomial (Fin n) K
abbrev Aut (n : ℕ) := B n ≃ₐ[K] B n

noncomputable def inclusion (n : ℕ) : A n →+* B n :=
  MvPolynomial.map (algebraMap (Polynomial ℂ) K)

def powerSeriesTopology (n : ℕ) : TopologicalSpace (Aut n) :=
  TopologicalSpace.generateFrom
    {s | ∃ (π : Aut n) (d : ℕ),
      s = {σ : Aut n | ∀ (i : Fin n) (m : Fin n →₀ ℕ), Finsupp.degree m ≤ d →
        MvPolynomial.coeff m (σ (MvPolynomial.X i)) =
          MvPolynomial.coeff m (π (MvPolynomial.X i))}}

theorem main : ∀ n : ℕ,
    (∀ f : B n, @IsClosed (Aut n) (powerSeriesTopology n)
      {π | π f ∈ Set.range (inclusion n)}) ∧
    (∀ D : Derivation K (B n) (B n), @IsClosed (Aut n) (powerSeriesTopology n)
      {π | ∀ i : Fin n, π (D (π.symm (MvPolynomial.X i))) ∈ Set.range (inclusion n)}) := by
  sorry

end OMA.S_mo_373480
