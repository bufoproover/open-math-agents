import OMAStatements.S_mo_343168

open scoped Matrix
open OMA.S_mo_343168

namespace OMA.Mo343168

abbrev Mat (R : Type*) := Matrix (Fin 6) (Fin 6) R

def roots {R : Type*} [CommRing R] (t : R) : Fin 3 → Mat R :=
  ![!![1,0,0,0,0,0; t,1,0,0,0,0; 0,0,1,0,0,0;
       0,0,0,1,0,0; 0,0,0,0,1,0; 0,0,0,0,-t,1],
    !![1,0,0,0,0,0; 0,1,0,0,0,0; 0,t,1,0,0,0;
       0,0,0,1,0,0; 0,0,0,-t,1,0; 0,0,0,0,0,1],
    !![1,0,0,0,0,0; 0,1,0,0,0,0; 0,0,1,0,0,0;
       0,t,0,1,0,0; 0,0,-t,0,1,0; 0,0,0,0,0,1]]

theorem j_explicit (R : Type*) [CommRing R] : J R =
    !![0,0,0,0,0,1; 0,0,0,0,1,0; 0,0,0,1,0,0;
       0,0,1,0,0,0; 0,1,0,0,0,0; 1,0,0,0,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem j_square (R : Type*) [CommRing R] : J R * J R = 1 := by
  rw [j_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 4000000 in
theorem roots_add {R : Type*} [CommRing R] (t u : R) (k : Fin 3) :
    roots t k * roots u k = roots (t+u) k := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [roots, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 4000000 in
theorem roots_ortho {R : Type*} [CommRing R] (t : R) (k : Fin 3) :
    (roots t k).transpose * J R * roots t k = J R := by
  rw [j_explicit]
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [roots, Matrix.mul_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 2000000 in
theorem roots_zero {R : Type*} [CommRing R] (k : Fin 3) : roots (0 : R) k = 1 := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [roots]

def mkSO {R : Type*} [CommRing R] (A : Mat R)
    (h : A.transpose * J R * A = J R) : SO6 R := by
  have hA : J R * (A.transpose * J R) * A = 1 := by
    rw [mul_assoc, h, j_square]
  exact ⟨⟨A, J R * (A.transpose * J R), mul_eq_one_comm.mp hA, hA⟩, h⟩

def rootZ (k : Fin 3) : SO6 ℤ := mkSO (roots 1 k) (roots_ortho 1 k)

theorem rootZ_pow (k : Fin 3) (n : ℕ) :
    ((rootZ k)^n).val.val = roots (n : ℤ) k := by
  induction n with
  | zero => simpa [pow_zero] using (roots_zero (R := ℤ) k).symm
  | succ n ih =>
    rw [pow_succ]
    change ((rootZ k)^n).val.val * (rootZ k).val.val = _
    rw [ih]
    change roots (n : ℤ) k * roots 1 k = _
    rw [roots_add, Nat.cast_succ]

set_option maxHeartbeats 2000000 in
theorem roots_cast (n : ℕ) (k : Fin 3) :
    (Int.castRingHom ℂ).mapMatrix (roots (n : ℤ) k) = roots (n : ℂ) k := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [roots]

def leftFactor (t s : ℂ) : Mat ℂ :=
  !![s^2,0,0,1,-s,0; 0,-s^2,0,t,0,-s; 0,0,s^2,0,t,-1;
     0,0,0,t^2,0,0; 0,0,0,0,-t^2,0; 0,0,0,0,0,t^2]

def rightFactor (s : ℂ) : Mat ℂ :=
  !![1,s,0,s^2,0,0; 0,1,s,s,-s^2,0; 0,0,1,0,-s,0;
     0,0,0,1,-s,s^2; 0,0,0,0,1,-s; 0,0,0,0,0,1]

set_option maxHeartbeats 4000000 in
theorem left_ortho (t : ℂ) (ht : t ≠ 0) :
    (leftFactor t t⁻¹).transpose * J ℂ * leftFactor t t⁻¹ = J ℂ := by
  rw [j_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leftFactor, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp [ht] <;> ring

set_option maxHeartbeats 4000000 in
theorem right_ortho (s : ℂ) :
    (rightFactor s).transpose * J ℂ * rightFactor s = J ℂ := by
  rw [j_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rightFactor, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem left_tri (t s : ℂ) : Matrix.BlockTriangular (leftFactor t s) id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> (first | rfl | exact False.elim ((by decide : ¬ (id _ < id _)) hij))

theorem right_tri (s : ℂ) : Matrix.BlockTriangular (rightFactor s) id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> (first | rfl | exact False.elim ((by decide : ¬ (id _ < id _)) hij))

theorem e_explicit : e 1 1 =
    !![0,0,1,0,0,0; 0,0,0,0,1,0; 0,0,0,0,0,1;
       1,0,0,0,0,0; 0,1,0,0,0,0; 0,0,0,1,0,0] := by
  simp [e]

set_option maxHeartbeats 4000000 in
theorem factorization (t : ℂ) (ht : t ≠ 0) :
    roots t 2 * roots t 0 * roots t 1 =
      leftFactor t t⁻¹ * e 1 1 * rightFactor t⁻¹ := by
  rw [e_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [roots, leftFactor, rightFactor, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp [ht] <;> ring

end OMA.Mo343168

open OMA.Mo343168

theorem OMA.solution : type_of% @OMA.S_mo_343168.main := by
  intro G hn hf
  let n := G.index
  let t : ℂ := n
  have hn0 : n ≠ 0 := hf.index_ne_zero
  have ht : t ≠ 0 := by
    change (n : ℂ) ≠ 0
    exact_mod_cast hn0
  let b₁ := mkSO (leftFactor t t⁻¹) (left_ortho t ht)
  let b₂ := mkSO (rightFactor t⁻¹) (right_ortho t⁻¹)
  refine ⟨rootZ 2 ^ n * rootZ 0 ^ n * rootZ 1 ^ n,
    G.mul_mem (G.mul_mem (G.pow_index_mem _) (G.pow_index_mem _)) (G.pow_index_mem _),
    b₁, b₂, left_tri t t⁻¹, right_tri t⁻¹, ?_⟩
  change (Int.castRingHom ℂ).mapMatrix
    (((rootZ 2)^n).val.val * ((rootZ 0)^n).val.val * ((rootZ 1)^n).val.val) =
    leftFactor t t⁻¹ * e 1 1 * rightFactor t⁻¹
  simp only [map_mul, rootZ_pow, roots_cast]
  exact factorization t ht
