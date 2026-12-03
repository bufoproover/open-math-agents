import OMAStatements.S_mo_287928

open Matrix Polynomial
open scoped BigOperators Matrix.Norms.Frobenius

namespace OMA.MO287928

abbrev M := Matrix (Fin 3) (Fin 3) ℝ

def Orth (U : M) : Prop := U.transpose * U = 1 ∧ U * U.transpose = 1

lemma spectral (A : M) (hA : A.IsSymm) :
    ∃ (U : M) (a : Fin 3 → ℝ), Orth U ∧ A = U * diagonal a * U.transpose := by
  have h : A.IsHermitian := by
    change A.conjTranspose = A
    calc
      A.conjTranspose = A.transpose := by ext i j; simp
      _ = A := hA.eq
  let U : M := h.eigenvectorUnitary
  have hs : star U = U.transpose := by ext i j; simp [Matrix.star_apply]
  refine ⟨U, h.eigenvalues, ⟨?_, ?_⟩, ?_⟩
  · rw [← hs]
    exact Unitary.star_mul_self_of_mem h.eigenvectorUnitary.property
  · rw [← hs]
    exact Unitary.mul_star_self_of_mem h.eigenvectorUnitary.property
  · rw [← hs]
    change A = ((h.eigenvectorUnitary : M) * diagonal h.eigenvalues) * star (h.eigenvectorUnitary : M)
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using h.spectral_theorem

lemma poly_conj (U : M) (h : Orth U) (a : Fin 3 → ℝ) :
    (U * diagonal a * U.transpose).charpoly = ∏ i, (X - C (a i)) := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, h.1, one_mul, Matrix.charpoly_diagonal]

lemma norm_sq_sum (D : M) : ‖D‖ ^ 2 = ∑ i, ∑ j, D i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

lemma norm_sq_trace (D : M) : ‖D‖ ^ 2 = (D.transpose * D).trace := by
  rw [norm_sq_sum, Matrix.trace, Finset.sum_comm]
  simp [Matrix.mul_apply, pow_two]

lemma norm_sq_transform (U V D : M) (hU : Orth U) (hV : Orth V) :
    ‖U * D * V‖ ^ 2 = ‖D‖ ^ 2 := by
  rw [norm_sq_trace, norm_sq_trace, Matrix.transpose_mul, Matrix.transpose_mul]
  have h : (V.transpose * (D.transpose * U.transpose)) * (U * D * V) =
      V.transpose * ((D.transpose * D) * V) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.transpose U, hU.1, one_mul]
  rw [h, Matrix.trace_mul_comm, Matrix.mul_assoc, hV.2, mul_one]

lemma orth_tr {U : M} (h : Orth U) : Orth U.transpose := by
  simpa only [Orth, transpose_transpose] using And.intro h.2 h.1

lemma orth_mul {U V : M} (hU : Orth U) (hV : Orth V) : Orth (U * V) := by
  constructor <;> simp only [transpose_mul, ← Matrix.mul_assoc]
  · rw [Matrix.mul_assoc V.transpose, hU.1, mul_one, hV.1]
  · rw [Matrix.mul_assoc U V V.transpose, hV.2, mul_one, hU.2]

lemma col_sq (V : M) (hV : Orth V) (k : Fin 3) : ∑ i, V i k ^ 2 = 1 := by
  have h := congrArg (fun D : M => D k k) hV.1
  simpa [Matrix.mul_apply, pow_two] using h

lemma row_sq (V : M) (hV : Orth V) (i : Fin 3) : ∑ j, V i j ^ 2 = 1 :=
  col_sq V.transpose (orth_tr hV) i

lemma symm_conj (U : M) (a : Fin 3 → ℝ) : (U * diagonal a * U.transpose).IsSymm := by
  change (U * diagonal a * U.transpose).transpose = _
  simp [transpose_mul, Matrix.mul_assoc]

lemma norm_diag (d : Fin 3 → ℝ) : ‖diagonal d‖ ^ 2 = ∑ i, d i ^ 2 := by
  rw [norm_sq_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [diagonal_apply_ne _ (Ne.symm hji)]
  · simp

lemma mult3 (t x y z : ℝ) :
    rootMultiplicity t ((X - C x) * (X - C y) * (X - C z)) =
      (if t = x then 1 else 0) + (if t = y then 1 else 0) + (if t = z then 1 else 0) := by
  classical
  rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero x) (X_sub_C_ne_zero y)) (X_sub_C_ne_zero z)),
    rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero x) (X_sub_C_ne_zero y))]
  simp only [rootMultiplicity_X_sub_C]

lemma repeated (a : Fin 3 → ℝ) (t : ℝ) (h : 2 ≤ rootMultiplicity t (∏ j, (X - C (a j)))) :
    ∃ k : Fin 3, ∀ j : Fin 3, j ≠ k → a j = t := by
  classical
  simp only [Fin.prod_univ_three, mult3] at h
  by_cases h0 : t = a 0 <;> by_cases h1 : t = a 1 <;> by_cases h2 : t = a 2 <;>
    simp_all only [if_true, if_false] <;> try omega
  all_goals first
    | refine ⟨0, ?_⟩; intro j hj; fin_cases j <;> simp_all; done
    | refine ⟨1, ?_⟩; intro j hj; fin_cases j <;> simp_all; done
    | refine ⟨2, ?_⟩; intro j hj; fin_cases j <;> simp_all

lemma exists_label (a : Fin 3 → ℝ) (t : ℝ) (h : 0 < rootMultiplicity t (∏ j, (X - C (a j)))) :
    ∃ i, a i = t := by
  classical
  by_contra hn
  push Not at hn
  simp [Fin.prod_univ_three, mult3, Ne.symm (hn 0), Ne.symm (hn 1), Ne.symm (hn 2)] at h

lemma relabel (a : Fin 3 → ℝ) (x y z : ℝ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hp : (∏ i, (X - C (a i))) = (X - C x) * (X - C y) * (X - C z)) :
    ∃ e : Fin 3 ≃ Fin 3, ∀ i, a (e i) = (![x, y, z] : Fin 3 → ℝ) i := by
  classical
  have hx : 0 < rootMultiplicity x (∏ i, (X - C (a i))) := by simp [hp, mult3, hxy, hxz]
  have hy : 0 < rootMultiplicity y (∏ i, (X - C (a i))) := by simp [hp, mult3, hxy.symm, hyz]
  have hz : 0 < rootMultiplicity z (∏ i, (X - C (a i))) := by simp [hp, mult3, hxz.symm, hyz.symm]
  obtain ⟨i, hi⟩ := exists_label a x hx
  obtain ⟨j, hj⟩ := exists_label a y hy
  obtain ⟨k, hk⟩ := exists_label a z hz
  have hij : i ≠ j := fun h => hxy (hi.symm.trans (h ▸ hj))
  have hik : i ≠ k := fun h => hxz (hi.symm.trans (h ▸ hk))
  have hjk : j ≠ k := fun h => hyz (hj.symm.trans (h ▸ hk))
  let v : Fin 3 → Fin 3 := ![i, j, k]
  have hv : Function.Injective v := by
    intro p q h
    fin_cases p <;> fin_cases q <;> simp_all [v, hij.symm, hik.symm, hjk.symm]
  let e := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)
  refine ⟨e, ?_⟩
  intro l
  change a (v l) = _
  fin_cases l <;> simp [v, hi, hj, hk]

lemma sq_gap (x y : ℝ) (h : |x| ≤ |y|) : x ^ 2 / 2 ≤ y ^ 2 / 2 := by
  rw [← sq_abs x, ← sq_abs y]
  gcongr

lemma all_gaps (a : Fin 3 → ℝ) (e : Fin 3 ≃ Fin 3) (x y z : ℝ)
    (he : ∀ i, a (e i) = (![x, y, z] : Fin 3 → ℝ) i)
    (h1 : |x - y| ≤ |x - z|) (h2 : |x - y| ≤ |y - z|) :
    ∀ i j, i ≠ j → (x - y) ^ 2 / 2 ≤ (a i - a j) ^ 2 / 2 := by
  intro i j hij
  obtain ⟨p, rfl⟩ := e.surjective i
  obtain ⟨q, rfl⟩ := e.surjective j
  have hpq : p ≠ q := fun h => hij (congrArg e h)
  rw [he, he]
  have h1' := sq_gap _ _ h1
  have h2' := sq_gap _ _ h2
  fin_cases p <;> fin_cases q <;> simp at hpq ⊢ <;> nlinarith

lemma gap_arith (a b t : ℝ) : (a - b) ^ 2 / 2 ≤ (t - a) ^ 2 + (t - b) ^ 2 := by
  nlinarith [sq_nonneg (2 * t - a - b)]

lemma weighted_bound (V : M) (hV : Orth V) (a c : Fin 3 → ℝ) (g t : ℝ) (k : Fin 3)
    (hc : ∀ j, j ≠ k → c j = t) (hg : ∀ i j, i ≠ j → g ≤ (a i - a j) ^ 2 / 2) :
    g ≤ ‖V * diagonal c - diagonal a * V‖ ^ 2 := by
  let d : Fin 3 → ℝ := fun i => (t - a i) ^ 2
  let f : Fin 3 → ℝ := fun i => (c k - a i) ^ 2 - d i
  have hrow (i : Fin 3) :
      ∑ j, (V * diagonal c - diagonal a * V) i j ^ 2 = d i + f i * V i k ^ 2 := by
    calc
      _ = ∑ j, (d i * V i j ^ 2 + (if j = k then f i * V i j ^ 2 else 0)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
        by_cases h : j = k
        · subst j
          simp [d, f]
          ring
        · simp [h, hc j h, d]
          ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, row_sq V hV, mul_one]
        simp
  have hgi (i : Fin 3) : g ≤ (∑ j, d j) + f i := by
    have h01 := (hg 0 1 (by decide)).trans (gap_arith (a 0) (a 1) t)
    have h02 := (hg 0 2 (by decide)).trans (gap_arith (a 0) (a 2) t)
    have h12 := (hg 1 2 (by decide)).trans (gap_arith (a 1) (a 2) t)
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp [d, f] <;> linarith [sq_nonneg (c k - a 0), sq_nonneg (c k - a 1), sq_nonneg (c k - a 2)]
  rw [norm_sq_sum]
  simp_rw [hrow]
  calc
    g = ∑ i, g * V i k ^ 2 := by rw [← Finset.mul_sum, col_sq V hV, mul_one]
    _ ≤ ∑ i, ((∑ j, d j) + f i) * V i k ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hgi i) (sq_nonneg _)
    _ = _ := by
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, col_sq V hV, mul_one, ← Finset.sum_add_distrib]

lemma compare_transform (U W : M) (hU : Orth U) (hW : Orth W) (a c : Fin 3 → ℝ) :
    U.transpose * ((W * diagonal c * W.transpose) - (U * diagonal a * U.transpose)) * W =
      (U.transpose * W) * diagonal c - diagonal a * (U.transpose * W) := by
  simp only [mul_sub, sub_mul, Matrix.mul_assoc]
  rw [hW.1, mul_one, ← Matrix.mul_assoc U.transpose U, hU.1, one_mul]

end OMA.MO287928

open OMA.MO287928

theorem OMA.solution : type_of% @OMA.S_mo_287928.main := by
  classical
  intro A0 A dA mu0 nu0 l1 l2 l3 h0 hn h0p heq hA hp h12 h13 h23 hgap1 hgap2
  obtain ⟨U, a, hU, hAd⟩ := spectral A hA
  have hap : (∏ i, (X - C (a i))) = (X - C l1) * (X - C l2) * (X - C l3) := by
    rw [← poly_conj U hU a, ← hAd, hp]
  obtain ⟨e, he⟩ := relabel a l1 l2 l3 h12 h13 h23 hap
  let m := (l1 + l2) / 2
  let b' : Fin 3 → ℝ := ![m, m, l3]
  let b : Fin 3 → ℝ := b' ∘ e.symm
  have hb (i : Fin 3) : b (e i) = b' i := by simp [b]
  let B : M := U * diagonal b * U.transpose
  have hBp : B.charpoly = (X - C m) * (X - C m) * (X - C l3) := by
    change (U * diagonal b * U.transpose).charpoly = _
    rw [poly_conj U hU b, ← e.prod_comp (fun i => X - C (b i))]
    simp [hb, Fin.prod_univ_three, b']
  refine ⟨B, symm_conj U b, ?_, ?_⟩
  · change 2 ≤ rootMultiplicity m B.charpoly
    rw [hBp, mult3]
    simp
  have hnorm : ‖B - A‖ ^ 2 = (l1 - l2) ^ 2 / 2 := by
    change ‖U * diagonal b * U.transpose - A‖ ^ 2 = _
    rw [hAd, ← sub_mul, ← mul_sub, Matrix.diagonal_sub, norm_sq_transform _ _ _ hU (orth_tr hU), norm_diag,
      ← e.sum_comp (fun i => (b i - a i) ^ 2)]
    simp [hb, he, Fin.sum_univ_three, b', m]
    ring
  intro D hD hrep
  obtain ⟨t, ht⟩ := hrep
  obtain ⟨W, c, hW, hDd⟩ := spectral D hD
  rw [hDd, poly_conj W hW c] at ht
  obtain ⟨k, hk⟩ := repeated c t ht
  have hnormD : ‖(U.transpose * W) * diagonal c - diagonal a * (U.transpose * W)‖ ^ 2 = ‖D - A‖ ^ 2 := by
    rw [← compare_transform U W hU hW a c, norm_sq_transform _ _ _ (orth_tr hU) hW, ← hDd, ← hAd]
  rw [hnorm, ← hnormD]
  exact weighted_bound _ (orth_mul (orth_tr hU) hW) a c _ t k hk
    (all_gaps a e l1 l2 l3 he hgap1 hgap2)
