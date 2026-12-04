import Mathlib

/-!
# Do these Zariski-dense subgroups of $\operatorname{SO}_{6}(\mathbb C)$ have non-empty intersection with this subset?

Source: https://mathoverflow.net/questions/343168
Credit: @bufoproover

Let $G$ be a finite-index normal subgroup of $\operatorname{SO}_6(\mathbb Z)$.
Use the displayed definition in the source: $\operatorname{SO}_n(k)$ consists of
the invertible matrices $A$ over $k$ satisfying $A^T J_n A = J_n$, with no
separate determinant-one condition. Here $J_n$ is the identity matrix rotated
by 90 degrees, so its ones lie on the anti-diagonal. The transpose is ordinary
transpose, not conjugate transpose. The source presents Zariski density as a
consequence, not as an additional hypothesis on $G$.

Rows and columns in dimension six are indexed from 0 to 5. For nonzero complex
numbers $x$ and $y$, let $e_{x,y}$ have entries $1,x,y,1/y,1/x,1$ in positions
$(0,2),(1,4),(2,5),(3,0),(4,1),(5,3)$, respectively, and zero elsewhere.
The subset $H$ consists of these matrices for all such $x$ and $y$.

Let $B$ be the upper triangular subgroup of $\operatorname{SO}_6(\mathbb C)$;
entries below the diagonal vanish. Is $G \cap B e_{1,1} B$ necessarily nonempty?
The affirmative statement asks for a matrix in $G$ whose entrywise image under
$\mathbb Z \to \mathbb C$ is $b_1 e_{1,1} b_2$ for some $b_1,b_2 \in B$.
It does not ask for a matrix in $G \cap H$.
-/

namespace OMA.S_mo_343168

open scoped Matrix

def J (R : Type*) [CommRing R] : Matrix (Fin 6) (Fin 6) R :=
  Equiv.Perm.permMatrix R (Fin.revPerm (n := 6))

def SO6 (R : Type*) [CommRing R] : Subgroup (Matrix.GeneralLinearGroup (Fin 6) R) where
  carrier := {A | A.val.transpose * J R * A.val = J R}
  one_mem' := by
    change (1 : Matrix (Fin 6) (Fin 6) R).transpose * J R * 1 = J R
    simp
  mul_mem' := by
    intro A C hA hC
    change A.val.transpose * J R * A.val = J R at hA
    change C.val.transpose * J R * C.val = J R at hC
    change (A.val * C.val).transpose * J R * (A.val * C.val) = J R
    rw [Matrix.transpose_mul]
    calc
      _ = C.val.transpose * (A.val.transpose * J R * A.val) * C.val := by
        simp only [mul_assoc]
      _ = J R := by rw [hA, hC]
  inv_mem' := by
    intro A hA
    change A.val.transpose * J R * A.val = J R at hA
    change (A⁻¹).val.transpose * J R * (A⁻¹).val = J R
    have hInv : A.val * (A⁻¹).val = 1 := A.val_inv
    calc
      _ = (A⁻¹).val.transpose * (A.val.transpose * J R * A.val) * (A⁻¹).val := by
        rw [hA]
      _ = (A.val * (A⁻¹).val).transpose * J R * (A.val * (A⁻¹).val) := by
        rw [Matrix.transpose_mul]
        simp only [mul_assoc]
      _ = J R := by simp [hInv]

def B : Set (SO6 ℂ) :=
  {A | Matrix.BlockTriangular A.val.val id}

noncomputable def e (x y : ℂˣ) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, (x : ℂ), 0;
     0, 0, 0, 0, 0, (y : ℂ);
     1 / (y : ℂ), 0, 0, 0, 0, 0;
     0, 1 / (x : ℂ), 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0]

theorem main :
    ∀ (G : Subgroup (SO6 ℤ)), G.Normal → G.FiniteIndex →
      ∃ (g : SO6 ℤ) (_ : g ∈ G) (b₁ b₂ : SO6 ℂ),
        b₁ ∈ B ∧ b₂ ∈ B ∧
          g.val.val.map (fun z : ℤ => (z : ℂ)) =
            b₁.val.val * e 1 1 * b₂.val.val := by
  sorry

end OMA.S_mo_343168
