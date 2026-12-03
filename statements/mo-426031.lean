import Mathlib

/-!
# Proving that a product of reflections and an orthogonal matrix is in $\mathrm{SO}_*(V)$

Source: https://mathoverflow.net/questions/426031
Credit: @bufoproover

Let $V$ be a finite-dimensional real vector space with a symmetric positive
definite bilinear form $b$, used as its inner product. Let $J$ be a linear
endomorphism with $J^2=-I$; no orthogonality of $J$ is assumed. Write
$P_B=(B-JBJ)/2$. The set $\mathrm{O}_*(V)$ consists of the elements $B$ of
$\mathrm{O}(V)$ for which $P_B$ is invertible.

Take any $A\in\mathrm{O}(V)$, put $n=\dim_{\mathbb R}\ker P_A$, and let
$e_1,\ldots,e_n$ be an orthonormal basis of $\ker((P_A)^t)$. The transpose
is taken in orthonormal coordinates, so it is represented by the adjoint
for $b$. For each $j=1,\ldots,n$, the linear reflection $r_j$ is specified
by $r_j(e_j)=-Je_j$, $r_j(Je_j)=-e_j$, and $r_j(v)=v$ whenever
$b(v,e_j)=b(v,Je_j)=0$.

Let $R=r_1\cdots r_n\in\mathrm{O}(V)$, as in the source. Lean index $i$
in `Fin n` corresponds to $j=i+1$. The product is in increasing index
order from left to right, acts rightmost first, and is the identity when
$n=0$. Prove that $RA\in\mathrm{SO}_*(V)$: the orthogonal map $RA$ has
determinant $+1$ and $P_{RA}=(RA-JRAJ)/2$ is invertible as a real linear
endomorphism. Although the source reports having proved the determinant
claim, it is part of the requested conclusion.
-/

namespace OMA.S_mo_426031

noncomputable def P {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J B : Module.End ℝ V) : Module.End ℝ V :=
  (1 / 2 : ℝ) • (B - J * B * J)

theorem main : ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (J : Module.End ℝ V),
    J * J = -1 →
    ∀ (A : V ≃ₗᵢ[ℝ] V),
      let PA := P J A.toLinearEquiv.toLinearMap
      let n := Module.finrank ℝ (LinearMap.ker PA)
      ∀ (e : OrthonormalBasis (Fin n) ℝ (LinearMap.ker (LinearMap.adjoint PA)))
        (r : Fin n → Module.End ℝ V),
        (∀ j : Fin n,
          let ej : V := ↑(e j)
          r j ej = -(J ej) ∧
            r j (J ej) = -ej ∧
            (∀ v : V, Inner.inner ℝ v ej = 0 →
              Inner.inner ℝ v (J ej) = 0 → r j v = v)) →
        ∀ R : V ≃ₗᵢ[ℝ] V,
          R.toLinearEquiv.toLinearMap = (List.ofFn r).prod →
          let B := (A.trans R).toLinearEquiv.toLinearMap
          LinearMap.det B = 1 ∧ IsUnit (P J B) := by
  sorry

end OMA.S_mo_426031
