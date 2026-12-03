import OMAStatements.S_mo_286608

open Matrix Polynomial
open scoped BigOperators Matrix

namespace OMA

lemma moMinor {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (z : ℂ)
    (j : Fin (m+1)) :
    (z • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) - A).adjugate j j =
    (z • (1 : Matrix (Fin m) (Fin m) ℂ) - A.submatrix j.succAbove j.succAbove).det := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul]
  norm_num
  congr 1
  ext a b
  by_cases h : a = b
  · subst b
    simp [Matrix.submatrix_apply]
  · have h' : j.succAbove a ≠ j.succAbove b := fun he => h (Fin.succAbove_right_injective he)
    simp [Matrix.submatrix_apply, h, h']

lemma moPoly {n : Type} [Fintype n] [DecidableEq n] (l : n → ℂ) (k : n) :
    let p := ∏ i : n, (X - C (l i))
    p.IsRoot (l k) ∧ p.derivative.eval (l k) =
      ∏ i ∈ Finset.univ.erase k, (l k - l i) := by
  dsimp only
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
  simp [Polynomial.IsRoot, Polynomial.eval_prod]

lemma moEndpoint {m : ℕ} {A : Matrix (Fin (m+1)) (Fin (m+1)) ℂ}
    (hA : A.IsHermitian) (i : Fin (m+1)) :
    ∃ k, hA.eigenvalues k = hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (m+1)).symm i) := by
  let E : Fin (Fintype.card (Fin (m+1))) ≃ Fin (m+1) :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let t : Fin (Fintype.card (Fin (m+1))) := Fin.cast (Fintype.card_fin (m+1)).symm i
  refine ⟨E t, ?_⟩
  change hA.eigenvalues₀ (E.symm (E t)) = hA.eigenvalues₀ t
  rw [Equiv.symm_apply_apply]

lemma moAdjConj {n : Type} [Fintype n] [DecidableEq n]
    (U V D : Matrix n n ℂ) (hu : U * V = 1) (hv : V * U = 1) :
    (U * D * V).adjugate = U * D.adjugate * V := by
  have hs : U.det * V.det = 1 := by rw [← Matrix.det_mul, hu, Matrix.det_one]
  have aux (B C : Matrix n n ℂ) (hbc : B * C = 1) : B.adjugate = B.det • C := by
    calc
      B.adjugate = B.adjugate * (B * C) := by rw [hbc, mul_one]
      _ = B.det • C := by rw [← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, aux U V hu, aux V U hv,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm V.det, hs, one_smul,
    mul_assoc]

lemma moAdjDiag {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (l : n → ℂ) (k : n)
    (hu : U * star U = 1) (hv : star U * U = 1)
    (A : Matrix n n ℂ) (hA : A = U * diagonal l * star U) (d : ℂ)
    (hd : d = ∏ i ∈ Finset.univ.erase k, (l k - l i)) (j : n) :
    (l k • (1 : Matrix n n ℂ) - A).adjugate j j = d * (U j k * star (U j k)) := by
  have hdiag : l k • (1 : Matrix n n ℂ) - diagonal l = diagonal (fun i => l k - l i) := by
    ext a b
    by_cases h : a = b
    · subst b; simp
    · simp [h]
  have hshift : l k • (1 : Matrix n n ℂ) - A =
      U * diagonal (fun i => l k - l i) * star U := by
    rw [← hdiag, mul_sub, sub_mul, hA, Matrix.mul_smul, Matrix.smul_mul, mul_one, hu]
  have hprod : (fun i => ∏ b ∈ Finset.univ.erase i, (l k - l b)) = Pi.single k d := by
    funext i
    by_cases h : i = k
    · subst i; simpa using hd.symm
    · rw [Pi.single_eq_of_ne h]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩) (sub_self _)
  rw [hshift, moAdjConj _ _ _ hu hv, Matrix.adjugate_diagonal, hprod, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply]
  rw [Finset.sum_eq_single k]
  · rw [Pi.single_eq_same]; ring
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, mul_zero, zero_mul]
  · simp

lemma moEigFlat {m : ℕ} (A U V : Matrix (Fin (m+1)) (Fin (m+1)) ℂ)
    (l : Fin (m+1) → ℂ) (k : Fin (m+1))
    (hu : U * V = 1) (hv : V * U = 1) (hA : A = U * diagonal l * V) :
    (∀ v, Module.End.HasEigenvector (Matrix.toLin' A) (l k) v → ∀ i j, ‖v i‖ = ‖v j‖) ↔
    (∀ i, i ≠ k → l i ≠ l k) ∧ (∀ i j, ‖U i k‖ = ‖U j k‖) := by
  have hcol (i) : V *ᵥ U.col i = Pi.single i 1 := by
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, hv, Matrix.one_mulVec]
  have he (i) : A *ᵥ U.col i = l i • U.col i := by
    rw [hA, ← Matrix.mulVec_mulVec, hcol, ← Matrix.mulVec_mulVec,
      Matrix.diagonal_mulVec_single, mul_one, Matrix.mulVec_single]
    ext j
    change U j i * l i = l i * U j i
    exact mul_comm _ _
  have hc (i) : U.col i ≠ 0 := by
    intro h
    have hh := hcol i
    rw [h, Matrix.mulVec_zero] at hh
    have := congrFun hh i
    simp at this
  have hm (v : Fin (m+1) → ℂ) (a : ℂ) :
      Module.End.HasEigenvector (Matrix.toLin' A) a v ↔ A *ᵥ v = a • v ∧ v ≠ 0 := by
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  constructor
  · intro h
    have hf : ∀ i j, ‖U i k‖ = ‖U j k‖ := h _ ((hm _ _).2 ⟨he k, hc k⟩)
    refine ⟨?_, hf⟩
    intro i hi hil
    have hk0 : U 0 k ≠ 0 := by
      intro h0
      apply hc k
      funext j
      have hj := hf j 0
      rw [h0, norm_zero, norm_eq_zero] at hj
      exact hj
    let w := U 0 i • U.col k - U 0 k • U.col i
    have hw : A *ᵥ w = l k • w := by
      dsimp only [w]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, he, he, hil,
        smul_sub, smul_comm (U 0 i) (l k), smul_comm (U 0 k) (l k)]
    have hwne : w ≠ 0 := by
      intro hz
      have hh := congrFun (congrArg (fun v => V *ᵥ v) hz) i
      simp [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hcol, Pi.single_eq_of_ne hi, hk0] at hh
    have hw0 : w 0 = 0 := by
      change U 0 i * U 0 k - U 0 k * U 0 i = 0
      ring
    apply hwne
    funext j
    have hj := h w ((hm _ _).2 ⟨hw, hwne⟩) j 0
    rw [hw0, norm_zero, norm_eq_zero] at hj
    exact hj
  · rintro ⟨hunique, hflat⟩ v h i j
    let w := V *ᵥ v
    have hvw : U *ᵥ w = v := by rw [show w = V *ᵥ v from rfl, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
    have hdw : diagonal l *ᵥ w = l k • w := by
      have hh := (hm _ _).1 h |>.1
      have hh' := congrArg (fun t => V *ᵥ t) hh
      change V *ᵥ (A *ᵥ v) = V *ᵥ (l k • v) at hh'
      rw [hA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ V U,
        hv, Matrix.one_mulVec, Matrix.mulVec_smul] at hh'
      exact hh'
    have hsingle : w = Pi.single k (w k) := by
      funext b
      by_cases hb : b = k
      · subst b; simp
      · rw [Pi.single_eq_of_ne hb]
        have hh := congrFun hdw b
        rw [Matrix.mulVec_diagonal] at hh
        change l b * w b = l k * w b at hh
        exact (mul_eq_zero.mp (by rw [sub_mul, hh, sub_self] : (l b - l k) * w b = 0)).resolve_left
          (sub_ne_zero.mpr (hunique b hb))
    have heq : v = MulOpposite.op (w k) • U.col k := by
      rw [← hvw, hsingle, Matrix.mulVec_single, Pi.single_eq_same]
    rw [heq]
    change ‖U i k * w k‖ = ‖U j k * w k‖
    rw [norm_mul, norm_mul, hflat i j]

lemma moOne {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (hA : A.IsHermitian)
    (k : Fin (m+1)) :
    let z : ℂ := hA.eigenvalues k
    let d := A.charpoly.derivative.eval z
    (∀ v, Module.End.HasEigenvector (Matrix.toLin' A) z v → ∀ i j, ‖v i‖ = ‖v j‖) ↔
    (A.charpoly.IsRoot z ∧ d ≠ 0 ∧ ∀ j : Fin (m+1),
      (z • (1 : Matrix (Fin m) (Fin m) ℂ) - A.submatrix j.succAbove j.succAbove).det =
        d / ((m + 1 : ℕ) : ℂ)) := by
  let l : Fin (m+1) → ℂ := fun i => hA.eigenvalues i
  let U : Matrix (Fin (m+1)) (Fin (m+1)) ℂ := hA.eigenvectorUnitary
  let d := A.charpoly.derivative.eval (l k)
  change (∀ v, Module.End.HasEigenvector (Matrix.toLin' A) (l k) v → ∀ i j, ‖v i‖ = ‖v j‖) ↔
    (A.charpoly.IsRoot (l k) ∧ d ≠ 0 ∧ ∀ j : Fin (m+1),
      (l k • (1 : Matrix (Fin m) (Fin m) ℂ) - A.submatrix j.succAbove j.succAbove).det =
        d / ((m + 1 : ℕ) : ℂ))
  have hu : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hv : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hdiag : A = U * diagonal l * star U := by
    have hh := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hh
    exact hh
  have hp : A.charpoly = ∏ i, (X - C (l i)) := hA.charpoly_eq
  obtain ⟨hr, hd⟩ : A.charpoly.IsRoot (l k) ∧ d = ∏ i ∈ Finset.univ.erase k, (l k - l i) := by
    simpa only [d, hp] using moPoly l k
  have hnz : d ≠ 0 ↔ ∀ i, i ≠ k → l i ≠ l k := by
    rw [hd, Finset.prod_ne_zero_iff]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, sub_ne_zero]
    exact ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  have hn : (((m + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hnorm (j : Fin (m+1)) : U j k * star (U j k) = ((‖U j k‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj _
  have hsum : ∑ i, (U i k * star (U i k)) = 1 := by
    have hh := congrArg (fun M : Matrix (Fin (m+1)) (Fin (m+1)) ℂ => M k k) hv
    simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, mul_comm] using hh
  have hadj (j : Fin (m+1)) :
      (l k • (1 : Matrix (Fin m) (Fin m) ℂ) - A.submatrix j.succAbove j.succAbove).det =
        d * (U j k * star (U j k)) := by
    rw [← moMinor A (l k) j]
    exact moAdjDiag U l k hu hv A hdiag d hd j
  rw [moEigFlat A U (star U) l k hu hv hdiag]
  constructor
  · rintro ⟨hs, hf⟩
    refine ⟨hr, hnz.mpr hs, fun j => ?_⟩
    have hc : U j k * star (U j k) = 1 / ((m+1 : ℕ) : ℂ) := by
      apply (eq_div_iff hn).2
      have hsame (i : Fin (m+1)) : U i k * star (U i k) = U j k * star (U j k) := by
        rw [hnorm, hnorm, hf i j]
      calc
        _ = ∑ i : Fin (m+1), (U j k * star (U j k)) := by simp [mul_comm]
        _ = _ := by simpa only [hsame] using hsum
    rw [hadj, hc, mul_one_div]
  · rintro ⟨_, hs, hmin⟩
    refine ⟨hnz.mp hs, fun i j => ?_⟩
    have hi := hmin i
    have hj := hmin j
    rw [hadj, hnorm] at hi hj
    have he : (‖U i k‖ ^ 2 : ℝ) = ‖U j k‖ ^ 2 :=
      Complex.ofReal_injective (mul_left_cancel₀ hs (hi.trans hj.symm))
    nlinarith [norm_nonneg (U i k), norm_nonneg (U j k)]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_286608.main := by
  intro m A hA
  dsimp only
  let e : Fin (m+1) → ℝ := fun i => hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (m+1)).symm i)
  have hex (r : ℝ) (hr : r = e 0 ∨ r = e (Fin.last m)) : ∃ k, hA.eigenvalues k = r := by
    rcases hr with h | h
    · rw [h]; exact OMA.moEndpoint hA 0
    · rw [h]; exact OMA.moEndpoint hA (Fin.last m)
  constructor
  · intro h r hr
    obtain ⟨k, hk⟩ := hex r hr
    have hk' := h r hr
    rw [← hk] at hk' ⊢
    exact (OMA.moOne A hA k).mp hk'
  · intro h r hr
    obtain ⟨k, hk⟩ := hex r hr
    have hk' := h r hr
    rw [← hk] at hk' ⊢
    exact (OMA.moOne A hA k).mpr hk'
