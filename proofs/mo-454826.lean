import OMAStatements.S_mo_454826

open OMA.S_mo_454826
open scoped BigOperators Matrix

namespace OMA

noncomputable def normCov (H D : ℝ) (t s : Set.Ici (0 : ℝ)) : ℝ :=
  r H D t s / (t.val ^ H * s.val ^ H)

lemma normCov_symm (H D : ℝ) (t s : Set.Ici (0 : ℝ)) :
    normCov H D t s = normCov H D s t := by
  unfold normCov r
  rw [abs_sub_comm t.val s.val]
  simp only [Real.rpow_eq_pow]
  congr 1 <;> ring

lemma normCov_diag {H D : ℝ} (hH : 0 < H) (t : Set.Ici (0 : ℝ)) (ht : 0 < t.val) :
    normCov H D t t = 1 + D := by
  have hp := Real.rpow_pos_of_pos ht H
  unfold normCov r
  apply (div_eq_iff (mul_ne_zero hp.ne' hp.ne')).2
  simp only [Real.rpow_eq_pow, sub_self, abs_zero, Real.zero_rpow (show 2 * H ≠ 0 by positivity), sub_zero]
  rw [two_mul H, Real.rpow_add ht]
  ring

lemma normCov_small {H D x y : ℝ} (hH : 0 < H) (hH' : H < 1) (_hD : D < 0)
    (hx : 0 < x) (hx' : x ≤ 1) (hy : 0 < y)
    (h₁ : x ^ H ≤ -D / 4) (h₂ : x ^ (1 - H) ≤ -D / 4) :
    normCov H D ⟨x * y, mul_nonneg hx.le hy.le⟩ ⟨y, hy.le⟩ ≤ D / 2 := by
  have hsub : 0 ≤ 1 - x := sub_nonneg.mpr hx'
  have ha : (1 - x) ^ 2 ≤ (1 - x) ^ (2 * H) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge' hsub (by linarith) (by positivity) (by linarith)
  have hb : 1 - (1 - x) ^ (2 * H) ≤ 2 * x := by
    nlinarith [sq_nonneg x]
  have hxH := Real.rpow_pos_of_pos hx H
  have hyH := Real.rpow_pos_of_pos hy H
  have hc := mul_le_mul_of_nonneg_left h₁ hxH.le
  have hd := mul_le_mul_of_nonneg_left h₂ hxH.le
  have he : x ^ H * x ^ (1 - H) = x := by
    rw [← Real.rpow_add hx, show H + (1 - H) = 1 by ring, Real.rpow_one]
  rw [he] at hd
  have hf : 1 / 2 * (x ^ H * x ^ H + 1 - (1 - x) ^ (2 * H)) + D * x ^ H ≤
      x ^ H * (D / 2) := by
    nlinarith only [hb, hc, hd, mul_nonneg hxH.le (neg_nonneg.mpr _hD.le)]
  unfold normCov r
  change (1 / 2 * ((x * y) ^ (2 * H) + y ^ (2 * H) - |x * y - y| ^ (2 * H)) +
    D * (x * y) ^ H * y ^ H) / ((x * y) ^ H * y ^ H) ≤ D / 2
  have habs : |x * y - y| = (1 - x) * y := by
    rw [abs_of_nonpos (by nlinarith [mul_nonneg hsub hy.le])]
    ring
  rw [habs, Real.mul_rpow hx.le hy.le, Real.mul_rpow hsub hy.le,
    Real.mul_rpow hx.le hy.le, show y ^ (2 * H) = y ^ H * y ^ H by rw [two_mul, Real.rpow_add hy],
    show x ^ (2 * H) = x ^ H * x ^ H by rw [two_mul, Real.rpow_add hx]]
  apply (div_le_iff₀ (by positivity)).2
  convert mul_le_mul_of_nonneg_left hf (mul_nonneg hyH.le hyH.le) using 1 <;> ring

lemma normCov_geom {H D a : ℝ} (hH : 0 < H) (hH' : H < 1) (hD : D < 0)
    (ha : 0 < a) (ha' : a ≤ 1) (h₁ : a ^ H ≤ -D / 4) (h₂ : a ^ (1 - H) ≤ -D / 4)
    {i j : ℕ} (hij : i < j) :
    normCov H D ⟨a ^ j, pow_nonneg ha.le _⟩ ⟨a ^ i, pow_nonneg ha.le _⟩ ≤ D / 2 := by
  let x : ℝ := a ^ (j - i)
  have hx : 0 < x := pow_pos ha _
  have hxa : x ≤ a := by
    simpa only [pow_one] using (pow_le_pow_of_le_one ha.le ha' (show 1 ≤ j - i by omega))
  have hxy : x * a ^ i = a ^ j := by
    rw [show x = a ^ (j - i) from rfl, ← pow_add, Nat.sub_add_cancel hij.le]
  have heq : (⟨x * a ^ i, mul_nonneg hx.le (pow_pos ha i).le⟩ : Set.Ici (0 : ℝ)) =
      ⟨a ^ j, pow_nonneg ha.le j⟩ := Subtype.ext hxy
  rw [← heq]
  exact normCov_small hH hH' hD hx (hxa.trans ha') (pow_pos ha i)
    ((Real.rpow_le_rpow hx.le hxa hH.le).trans h₁)
    ((Real.rpow_le_rpow hx.le hxa (sub_nonneg.mpr hH'.le)).trans h₂)

end OMA

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_454826.main := by
  classical
  intro H D hH hPSD hD
  have hH0 : 0 < H := hH.1
  have hH1 : H < 1 := hH.2
  have hD0 : D < 0 := hD.2
  have hD1 : -1 < D := hD.1
  let p := min H (1 - H)
  have hp : 0 < p := lt_min hH0 (sub_pos.mpr hH1)
  let a : ℝ := (-D / 4) ^ p⁻¹
  have hd : 0 < -D / 4 := by linarith
  have ha : 0 < a := Real.rpow_pos_of_pos hd _
  have ha' : a ≤ 1 := (Real.rpow_lt_one hd.le (by linarith) (inv_pos.mpr hp)).le
  have hap : a ^ p = -D / 4 := Real.rpow_inv_rpow hd.le hp.ne'
  have h₁ : a ^ H ≤ -D / 4 := by
    rw [← hap]
    exact Real.rpow_le_rpow_of_exponent_ge ha ha' (min_le_left ..)
  have h₂ : a ^ (1 - H) ≤ -D / 4 := by
    rw [← hap]
    exact Real.rpow_le_rpow_of_exponent_ge ha ha' (min_le_right ..)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (-D))
  let t (i : Fin n) : Set.Ici (0 : ℝ) := ⟨a ^ i.val, pow_nonneg ha.le _⟩
  have hbound (i j : Fin n) : normCov H D (t i) (t j) ≤ (if i = j then 1 else 0) + D / 2 := by
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [if_neg hij.ne, zero_add, normCov_symm]
      exact normCov_geom hH0 hH1 hD0 ha ha' h₁ h₂ hij
    · rw [if_pos rfl, normCov_diag hH0 _ (pow_pos ha _)]
      linarith
    · rw [if_neg hij.ne', zero_add]
      exact normCov_geom hH0 hH1 hD0 ha ha' h₁ h₂ hij
  let w (i : Fin n) := ((t i).val ^ H)⁻¹
  have hquad := (hPSD n t).dotProduct_mulVec_nonneg w
  have hform : (star w ⬝ᵥ (Matrix.of fun i j => r H D (t i) (t j)) *ᵥ w) =
      ∑ i : Fin n, ∑ j : Fin n, normCov H D (t i) (t j) := by
    simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Pi.star_apply, star_trivial,
      Finset.mul_sum, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [w, normCov, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hform] at hquad
  have hupper : (∑ i : Fin n, ∑ j : Fin n, normCov H D (t i) (t j)) ≤
      (n : ℝ) * (1 + n * (D / 2)) := by
    calc
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ((if i = j then 1 else 0) + D / 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hbound i j
      _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul, mul_add, mul_assoc]
  have hn' := (div_lt_iff₀ (neg_pos.mpr hD0)).mp hn
  have hnpos : (0 : ℝ) < n := lt_trans (div_pos (by norm_num) (neg_pos.mpr hD0)) hn
  have hneg : (n : ℝ) * (1 + n * (D / 2)) < 0 := by
    apply mul_neg_of_pos_of_neg hnpos
    linarith only [hn']
  exact (not_lt_of_ge (hquad.trans hupper)) hneg