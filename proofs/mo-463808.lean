import OMAStatements.S_mo_463808

open Matrix

lemma OMA.mo_signed_swap {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℂ)
    (hB : B.conjTranspose = B) :
    let J := fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) 1 (-1) 0
    let K := fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) (-1) 1 0
    J * K = 1 ∧ K * J = 1 ∧
      J * fromBlocks A B C.conjTranspose (-A.conjTranspose) * K =
        -(fromBlocks A B C (-A.conjTranspose)).conjTranspose := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply, fromBlocks_conjTranspose, fromBlocks_neg, hB]

theorem OMA.solution : type_of% @OMA.S_mo_463808.main := by
  intro n d B C hB _ _ μ hμ
  let A := diagonal d
  let N := fromBlocks A B C (-A.conjTranspose)
  let M := fromBlocks A B C.conjTranspose (-A.conjTranspose)
  let J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks 0 1 (-1) 0
  let K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks 0 (-1) 1 0
  obtain ⟨hJK, hKJ, hconj⟩ := OMA.mo_signed_swap A B C hB
  change J * K = 1 at hJK
  change K * J = 1 at hKJ
  change J * M * K = -star N at hconj
  let f := algebraMap ℂ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
  change μ ∈ spectrum ℂ N at hμ
  change -star μ ∈ spectrum ℂ M
  rw [spectrum.mem_iff] at hμ ⊢
  change ¬IsUnit (f μ - N) at hμ
  change ¬IsUnit (f (-star μ) - M)
  intro h
  have hJ : IsUnit J := isUnit_iff_exists.mpr ⟨K, hJK, hKJ⟩
  have hK : IsUnit K := isUnit_iff_exists.mpr ⟨J, hKJ, hJK⟩
  have hscalar : star (f μ) = f (star μ) := by
    dsimp only [f]
    simp only [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
  have hc : J * f (-star μ) = f (-star μ) * J := (Algebra.commutes (-star μ) J).symm
  have he : J * (f (-star μ) - M) * K = -star (f μ - N) := by
    rw [mul_sub, sub_mul, hconj, hc, mul_assoc, hJK, mul_one, star_sub, hscalar, map_neg]
    abel
  have hu := (hJ.mul h).mul hK
  rw [he] at hu
  exact hμ (by simpa using hu.neg.star)
