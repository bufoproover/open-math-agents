import OMAStatements.S_mo_419174

open MeasureTheory Set
open scoped BigOperators

namespace OMA.GaussV

lemma centerInt (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => x ^ m * Real.exp (-(a / 2) * x ^ 2)) := by
  simpa only [Real.rpow_natCast] using
    (integrable_rpow_mul_exp_neg_mul_sq (b := a / 2) (by positivity)
      (s := (m : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) m]))

lemma centerOdd (r : ℕ) (a : ℝ) :
    (∫ x : ℝ, x ^ (2 * r + 1) * Real.exp (-(a / 2) * x ^ 2)) = 0 := by
  let f : ℝ → ℝ := fun x => x ^ (2 * r + 1) * Real.exp (-(a / 2) * x ^ 2)
  change (∫ x, f x) = 0
  have h := integral_neg_eq_self f (volume : Measure ℝ)
  have hn : (fun x : ℝ => f (-x)) = fun x => -f x := by
    ext x
    simp [f, pow_succ, pow_mul, mul_neg, neg_mul]
  rw [hn, integral_neg] at h
  linarith

lemma gammaHalf (r : ℕ) :
    Real.Gamma ((r : ℝ) + 1 / 2) =
      (Nat.factorial (2 * r) : ℝ) * Real.sqrt Real.pi /
        ((Nat.factorial r : ℝ) * (4 : ℝ) ^ r) := by
  induction r with
  | zero => simpa using Real.Gamma_one_half_eq
  | succ r ih =>
    have he : ((r.succ : ℕ) : ℝ) + 1 / 2 = ((r : ℝ) + 1 / 2) + 1 := by push_cast; ring
    rw [he, Real.Gamma_add_one (by positivity), ih,
      show 2 * r.succ = (2 * r).succ.succ by omega,
      Nat.factorial_succ (2 * r).succ, Nat.factorial_succ (2 * r), Nat.factorial_succ r, pow_succ]
    push_cast
    field_simp
    ring

lemma centerEven (r : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, x ^ (2 * r) * Real.exp (-(a / 2) * x ^ 2)) =
      Real.sqrt (2 * Real.pi / a) *
        ((Nat.factorial (2 * r) : ℝ) / ((Nat.factorial r : ℝ) * (2 * a) ^ r)) := by
  let f : ℝ → ℝ := fun x => x ^ (2 * r) * Real.exp (-(a / 2) * x ^ 2)
  have hf : Integrable f := centerInt (2 * r) ha
  have hneg : (∫ x in Iic (0 : ℝ), f x) = ∫ x in Ioi (0 : ℝ), f x := by
    simpa [f, pow_mul, neg_sq] using (integral_comp_neg_Ioi (0 : ℝ) f).symm
  have hhalf : 2 * (∫ x in Ioi (0 : ℝ), f x) =
      (1 / (a / 2)) ^ ((r : ℝ) + 1 / 2) * Real.Gamma ((r : ℝ) + 1 / 2) := by
    let g : ℝ → ℝ := fun y => y ^ ((r : ℝ) + 1 / 2 - 1) * Real.exp (-(a / 2 * y))
    have hg : (∫ y in Ioi (0 : ℝ), g y) = _ :=
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : (0 : ℝ) < (r : ℝ) + 1 / 2)
        (by positivity : 0 < a / 2)
    rw [← hg, ← integral_comp_rpow_Ioi_of_pos (g := g) (by norm_num : (0 : ℝ) < 2),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx' : 0 < x := hx
    have hp : x * (x ^ (2 : ℝ)) ^ ((r : ℝ) + 1 / 2 - 1) = x ^ (2 * r) := by
      calc
        _ = x ^ (1 : ℝ) * x ^ (2 * ((r : ℝ) + 1 / 2 - 1)) := by
          rw [Real.rpow_one, Real.rpow_mul hx'.le]
        _ = _ := by
          rw [← Real.rpow_add hx', ← Real.rpow_natCast]
          congr 1
          push_cast
          ring
    simp only [g, f, smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_assoc]
    rw [← mul_assoc x, hp, Real.rpow_two, neg_mul]
  change (∫ x, f x) = _
  rw [← integral_add_compl measurableSet_Ioi hf, compl_Ioi, hneg,
    ← two_mul, hhalf, gammaHalf, Real.rpow_add (by positivity), Real.rpow_natCast,
    ← Real.sqrt_eq_rpow]
  have hs : Real.sqrt (1 / (a / 2)) * Real.sqrt Real.pi = Real.sqrt (2 * Real.pi / a) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 1 / (a / 2))]
    congr 1
    ring
  have hb : ((1 / (a / 2)) ^ r : ℝ) / 4 ^ r = ((2 * a) ^ r)⁻¹ := by
    rw [← div_pow, ← inv_pow]
    congr 1
    ring
  calc
    _ = (Real.sqrt (1 / (a / 2)) * Real.sqrt Real.pi) *
      ((Nat.factorial (2 * r) : ℝ) / (Nat.factorial r : ℝ)) * ((1 / (a / 2)) ^ r / 4 ^ r) := by ring
    _ = _ := by rw [hs, hb]; ring

lemma shifted (m : ℕ) {a : ℝ} (b : ℝ) (ha : 0 < a) :
    let w := fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * (a * x ^ 2) + b * x) * x ^ m
    Integrable w ∧ (∫ x, w x) =
      Real.exp (b ^ 2 / (2 * a)) * ∑ k ∈ Finset.range (m + 1),
        ((b / a) ^ (m - k) * (m.choose k : ℝ)) *
          (∫ x : ℝ, x ^ k * Real.exp (-(a / 2) * x ^ 2)) := by
  dsimp only
  let w := fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * (a * x ^ 2) + b * x) * x ^ m
  let g := fun (k : ℕ) (x : ℝ) => x ^ k * Real.exp (-(a / 2) * x ^ 2)
  let c := fun k : ℕ => (b / a) ^ (m - k) * (m.choose k : ℝ)
  let d := Real.exp (b ^ 2 / (2 * a))
  have he (x : ℝ) : w (x + b / a) = d * ∑ k ∈ Finset.range (m + 1), c k * g k x := by
    have h : -(1 / 2 : ℝ) * (a * (x + b / a) ^ 2) + b * (x + b / a) =
        b ^ 2 / (2 * a) + -(a / 2) * x ^ 2 := by field_simp; ring
    dsimp only [w, c, g, d]
    rw [h, Real.exp_add, add_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hg : ∀ k : ℕ, Integrable (fun x => c k * g k x) := fun k => (centerInt k ha).const_mul _
  have hi : Integrable (fun x => w (x + b / a)) := by
    simp_rw [he]
    exact (integrable_finsetSum _ fun k _ => hg k).const_mul _
  constructor
  · simpa only [sub_add_cancel] using hi.comp_sub_right (b / a)
  · change (∫ x, w x) = d * ∑ k ∈ Finset.range (m + 1), c k * (∫ x, g k x)
    rw [← integral_add_right_eq_self w (b / a)]
    simp_rw [he]
    rw [integral_const_mul, integral_finsetSum _ (fun k _ => hg k)]
    simp_rw [integral_const_mul]

lemma sumEven (m : ℕ) (F : ℕ → ℝ) (hodd : ∀ r : ℕ, F (2 * r + 1) = 0) :
    (∑ k ∈ Finset.range (m + 1), F k) = ∑ r ∈ Finset.range (m / 2 + 1), F (2 * r) := by
  calc
    (∑ k ∈ Finset.range (m + 1), F k) =
        ∑ k ∈ (Finset.range (m + 1)).filter (fun k => k % 2 = 0), F k := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs with h
          · rfl
          · have he : 2 * (k / 2) + 1 = k := by omega
            simpa only [he] using hodd (k / 2)
    _ = _ := by
      symm
      refine Finset.sum_bij (fun r _ => 2 * r) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at *
        omega
      · intro i hi j hj h
        omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        refine ⟨k / 2, Finset.mem_range.mpr ?_, ?_⟩ <;> omega
      · intros
        rfl

lemma binomCoeff (m r : ℕ) (μ a : ℝ) (ha : 0 < a) (hr : 2 * r ≤ m) :
    (μ ^ (m - 2 * r) * (m.choose (2 * r) : ℝ)) *
        ((Nat.factorial (2 * r) : ℝ) / ((Nat.factorial r : ℝ) * (2 * a) ^ r)) =
      (Nat.factorial m : ℝ) * μ ^ (m - 2 * r) /
        ((Nat.factorial (m - 2 * r) : ℝ) * (Nat.factorial r : ℝ) * (2 * a) ^ r) := by
  have he := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_mul_factorial_mul_factorial hr)
  push_cast at he
  rw [← he]
  field_simp

lemma raw (m : ℕ) {a : ℝ} (b : ℝ) (ha : 0 < a) :
    (∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * (a * x ^ 2) + b * x) * x ^ m) =
      (Real.sqrt (2 * Real.pi / a) * Real.exp (b ^ 2 / (2 * a))) *
        OMA.S_mo_419174.gaussianRawMoment m (b / a) a := by
  let F (k : ℕ) := ((b / a) ^ (m - k) * (m.choose k : ℝ)) *
    (∫ x : ℝ, x ^ k * Real.exp (-(a / 2) * x ^ 2))
  have ho (r : ℕ) : F (2 * r + 1) = 0 := by
    simp only [F, centerOdd, mul_zero]
  rw [(shifted m b ha).2]
  change Real.exp (b ^ 2 / (2 * a)) * (∑ k ∈ Finset.range (m + 1), F k) = _
  rw [sumEven m F ho, OMA.S_mo_419174.gaussianRawMoment, mul_comm (Real.sqrt _), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  dsimp only [F]
  rw [centerEven r ha, ← mul_left_comm, binomCoeff m r (b / a) a ha]
  exact Nat.le_of_lt_succ (by have := Finset.mem_range.mp hr; omega)

lemma vand {N : ℕ} (x : Fin N → ℝ) :
    (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (x i - x j)) =
    (Matrix.of fun (i j : Fin N) => x i ^ (N - 1 - j.val)).det := by
  have hm : (Matrix.of fun (i j : Fin N) => x i ^ (N - 1 - j.val)) =
      Matrix.projVandermonde 1 x := by
    ext i j
    simp only [Matrix.of_apply, Matrix.projVandermonde_apply, Pi.one_apply, one_pow, one_mul,
      Fin.val_rev]
    rw [Nat.sub_sub, Nat.add_comm 1]
  rw [hm, Matrix.det_projVandermonde]
  refine Finset.prod_congr rfl fun i _ => ?_
  have he : Finset.univ.filter (fun j : Fin N => i < j) = Finset.Ioi i := by
    ext j
    simp
  rw [he]
  simp

lemma detExpand {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    M.det = ∑ σ : Equiv.Perm (Fin N), (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  rfl

lemma detIntegral {N : ℕ} (f : Fin N → Fin N → ℝ → ℝ)
    (hf : ∀ i j, Integrable (f i j)) :
    (∫ x : Fin N → ℝ, (Matrix.of fun i j => f i j (x i)).det) =
      (Matrix.of fun i j => ∫ t : ℝ, f i j t).det := by
  classical
  simp only [detExpand, Matrix.of_apply]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (E := fun _ : Fin N => ℝ)]
  · intro σ _
    apply Integrable.const_mul
    exact Integrable.fintype_prod (fun i => hf i (σ i))

end OMA.GaussV

open OMA.GaussV

theorem OMA.solution : type_of% @OMA.S_mo_419174.main := by
  intro N a b ha
  let w (i : Fin N) (t : ℝ) := Real.exp (-(1 / 2 : ℝ) * (a i * t ^ 2) + b i * t)
  let c (i : Fin N) := Real.sqrt (2 * Real.pi / a i) * Real.exp (b i ^ 2 / (2 * a i))
  let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
    OMA.S_mo_419174.gaussianRawMoment (N - 1 - j.val) (b i / a i) (a i)
  let f (i j : Fin N) (t : ℝ) := w i t * t ^ (N - 1 - j.val)
  have hw (x : Fin N → ℝ) :
      Real.exp (-(1 / 2 : ℝ) * (∑ i, a i * x i ^ 2) + (∑ i, b i * x i)) =
        ∏ i, w i (x i) := by
    simp only [w, ← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  change _ = (∏ i, c i) * M.det
  simp_rw [vand, hw, ← Matrix.det_mul_column]
  change (∫ x : Fin N → ℝ, (Matrix.of fun i j => f i j (x i)).det) = _
  have hf (i j : Fin N) : Integrable (f i j) := (shifted (N - 1 - j.val) (b i) (ha i)).1
  have hm (i j : Fin N) : (∫ t : ℝ, f i j t) = c i * M i j := raw _ (b i) (ha i)
  rw [detIntegral f hf]
  simp_rw [hm]
