import OMAStatements.S_mo_201144

open scoped BigOperators NNReal
open Finset Filter MeasureTheory intervalIntegral OMA.S_mo_201144

namespace OMA.SineSharp

lemma dyadic (k : ℕ) : (2:ℕ)^(k+1) = 2^k + 2^k := by rw [pow_succ]; omega

noncomputable def e (n : ℕ) (x : ℝ) : ℂ := Complex.exp ((↑((n : ℝ) * x) : ℂ) * Complex.I)

@[simp] lemma e_norm (n : ℕ) (x : ℝ) : ‖e n x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma e_add (n m : ℕ) (x : ℝ) : e (n + m) x = e n x * e m x := by
  simp [e, Nat.cast_add, add_mul, Complex.exp_add]

lemma e_im (n : ℕ) (x : ℝ) : (e n x).im = Real.sin ((n : ℝ) * x) := by
  unfold e
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]

lemma e_diff (n : ℕ) (x y : ℝ) : ‖e n x - e n y‖ ≤ (n : ℝ) * |x-y| := by
  have he : e n x - e n y = Complex.exp (Complex.I * (↑((n : ℝ) * (x-y)) : ℂ)) * e n y - e n y := by
    congr 1
    rw [e, e, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he, ← sub_one_mul, norm_mul, e_norm, mul_one, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * |↑n * (x-y) / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = _ := by rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

abbrev Pair := WithLp 2 (ℂ × ℂ)

noncomputable def u (p q : ℂ) : Pair := WithLp.toLp 2 (p,q)

lemma u_sq (p q : ℂ) : ‖u p q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
  rw [u, WithLp.prod_norm_eq_add (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [show (2 : ENNReal).toReal = (2 : ℝ) by norm_num, Real.rpow_two, Real.rpow_two, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

lemma u_fst (p q : ℂ) : ‖p‖ ≤ ‖u p q‖ := by
  nlinarith [u_sq p q, norm_nonneg (u p q), norm_nonneg p, sq_nonneg ‖q‖]

lemma u_snd (p q : ℂ) : ‖q‖ ≤ ‖u p q‖ := by
  nlinarith [u_sq p q, norm_nonneg (u p q), norm_nonneg q, sq_nonneg ‖p‖]

lemma u_add (p q r s : ℂ) : u (p+r) (q+s) = u p q + u r s := rfl

lemma step_norm (p q z : ℂ) : ‖u (p+z*q) (p-z*q)‖ ^ 2 = 2 * (‖p‖ ^ 2 + ‖z‖ ^ 2 * ‖q‖ ^ 2) := by
  rw [u_sq, parallelogram_law_with_norm ℂ, norm_mul, mul_pow]

lemma step_unit (p q z : ℂ) (hz : ‖z‖ = 1) : ‖u (p+z*q) (p-z*q)‖ = Real.sqrt 2 * ‖u p q‖ := by
  have h := step_norm p q z
  rw [hz, one_pow, one_mul, ← u_sq] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [h, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma step_err (q z : ℂ) : ‖u (z*q) (- (z*q))‖ = Real.sqrt 2 * (‖z‖ * ‖q‖) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [u_sq, norm_neg, norm_mul, mul_pow (Real.sqrt 2), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

noncomputable def sgn : ℕ → (ℕ → ℝ) × (ℕ → ℝ)
  | 0 => (fun _ => 1, fun _ => 1)
  | k+1 => (fun j => if j < 2^k then (sgn k).1 j else (sgn k).2 (j-2^k),
             fun j => if j < 2^k then (sgn k).1 j else -(sgn k).2 (j-2^k))

lemma sgn_abs (k : ℕ) : ∀ j, |(sgn k).1 j| = 1 ∧ |(sgn k).2 j| = 1 := by
  induction k with
  | zero => simp [sgn]
  | succ k ih =>
    intro j
    by_cases h : j < 2^k
    · simp [sgn, h, (ih j).1]
    · simp [sgn, h, (ih (j-2^k)).2]

noncomputable def poly : ℕ → ℝ → ℂ × ℂ
  | 0, _ => (1,1)
  | k+1, x => ((poly k x).1 + e (2^k) x * (poly k x).2,
                 (poly k x).1 - e (2^k) x * (poly k x).2)

lemma poly_sum (k : ℕ) (x : ℝ) :
    (poly k x).1 = ∑ j ∈ range (2^k), ((sgn k).1 j : ℂ) * e j x ∧
    (poly k x).2 = ∑ j ∈ range (2^k), ((sgn k).2 j : ℂ) * e j x := by
  induction k with
  | zero => simp [poly, sgn, e]
  | succ k ih =>
    have hL (j : ℕ) (hj : j ∈ range (2^k)) : j < 2^k := mem_range.mp hj
    have hR (j : ℕ) : ¬ 2^k+j < (2:ℕ)^k := by omega
    constructor
    · rw [dyadic, sum_range_add, poly, ih.1, ih.2, mul_sum]
      simp only
      congr 1
      · apply sum_congr rfl
        intro j hj
        simp [sgn, hL j hj]
      · apply sum_congr rfl
        intro j _
        simp [sgn, hR j, e_add, mul_left_comm]
    · rw [dyadic, sum_range_add, poly, ih.1, ih.2, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
      simp only
      congr 1
      · apply sum_congr rfl
        intro j hj
        simp [sgn, hL j hj]
      · apply sum_congr rfl
        intro j _
        simp [sgn, hR j, e_add, mul_left_comm]

noncomputable def sz (k : ℕ) : ℝ := (Real.sqrt 2)^(k+1)

lemma sz_pos (k : ℕ) : 0 < sz k := by unfold sz; positivity

lemma sz_succ (k : ℕ) : sz (k+1) = Real.sqrt 2 * sz k := by
  rw [sz, sz, pow_succ']

lemma poly_norm (k : ℕ) (x : ℝ) : ‖u (poly k x).1 (poly k x).2‖ = sz k := by
  induction k with
  | zero =>
    apply (sq_eq_sq₀ (norm_nonneg _) (sz_pos _).le).mp
    rw [u_sq]
    norm_num [poly, sz, Real.sq_sqrt]
  | succ k ih => rw [poly, step_unit _ _ _ (e_norm _ _), ih, sz_succ]

lemma poly_diff (k : ℕ) (x y : ℝ) :
    ‖u ((poly k x).1 - (poly k y).1) ((poly k x).2 - (poly k y).2)‖ ≤
      sz k * ((2:ℝ)^k - 1) * |x-y| := by
  induction k with
  | zero => simp [poly, u]
  | succ k ih =>
    let p := (poly k x).1
    let q := (poly k x).2
    let v := (poly k y).1
    let w := (poly k y).2
    let z := e (2^k) x
    let t := e (2^k) y
    change ‖u (p+z*q-(v+t*w)) (p-z*q-(v-t*w))‖ ≤ _
    have he : u (p+z*q-(v+t*w)) (p-z*q-(v-t*w)) =
        u ((p-v)+z*(q-w)) ((p-v)-z*(q-w)) + u ((z-t)*w) (-((z-t)*w)) := by
      rw [← u_add]
      congr 1 <;> ring
    have hv : ‖w‖ ≤ sz k := (u_snd _ _).trans_eq (poly_norm k y)
    have hz : ‖z-t‖ ≤ (2:ℝ)^k * |x-y| := by simpa [z,t] using e_diff (2^k) x y
    rw [he]
    calc
      _ ≤ ‖u ((p-v)+z*(q-w)) ((p-v)-z*(q-w))‖ + ‖u ((z-t)*w) (-((z-t)*w))‖ := norm_add_le _ _
      _ ≤ Real.sqrt 2 * (sz k * ((2:ℝ)^k-1) * |x-y|) + Real.sqrt 2 * (((2:ℝ)^k * |x-y|) * sz k) := by
        rw [step_unit _ _ _ (e_norm _ _), step_err]
        gcongr
      _ = _ := by rw [sz_succ, pow_succ]; ring

noncomputable def block (k : ℕ) (x : ℝ) : ℝ := (e (2^k) x * (poly k x).1).im

lemma block_sum (k : ℕ) (x : ℝ) :
    block k x = ∑ j ∈ range (2^k), (sgn k).1 j * Real.sin (((2^k+j : ℕ) : ℝ) * x) := by
  rw [block, (poly_sum k x).1, mul_sum]
  change Complex.imAddGroupHom _ = _
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [show e (2^k) x * (↑((sgn k).1 j) * e j x) = ↑((sgn k).1 j) * e (2^k+j) x by rw [e_add]; ring]
  change (↑((sgn k).1 j) * e (2^k+j) x).im = _
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero, e_im]

lemma block_abs (k : ℕ) (x : ℝ) : |block k x| ≤ sz k := by
  unfold block
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, e_norm, one_mul]
  exact (u_fst _ _).trans_eq (poly_norm _ _)

lemma block_holder (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (k : ℕ) (x y : ℝ) :
    |block k x - block k y| ≤ (2 * sz k * ((2:ℝ)^a)^k) * |x-y| ^ a := by
  have B : |block k x - block k y| ≤ 2 * sz k := by
    linarith [abs_sub (block k x) (block k y), block_abs k x, block_abs k y]
  have L : |block k x - block k y| ≤ 2 * sz k * ((2:ℝ)^k * |x-y|) := by
    let p := (poly k x).1
    let q := (poly k y).1
    let z := e (2^k) x
    let w := e (2^k) y
    have h₁ : ‖p-q‖ ≤ sz k * ((2:ℝ)^k-1) * |x-y| := (u_fst _ _).trans (poly_diff k x y)
    have h₂ : ‖z-w‖ ≤ (2:ℝ)^k * |x-y| := by simpa [z,w] using e_diff (2^k) x y
    have h₃ : ‖q‖ ≤ sz k := (u_fst _ _).trans_eq (poly_norm _ _)
    change |(z*p).im - (w*q).im| ≤ _
    rw [← Complex.sub_im]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [show z*p-w*q = z*(p-q)+(z-w)*q by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, e_norm, one_mul]
    calc
      _ ≤ sz k * ((2:ℝ)^k-1) * |x-y| + (((2:ℝ)^k * |x-y|)*sz k) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sz_pos k).le (abs_nonneg (x-y))]
  have E : (((2:ℝ)^k) * |x-y|) ^ a = ((2:ℝ)^a)^k * |x-y|^a := by
    rw [Real.mul_rpow (by positivity) (abs_nonneg _), ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm (k : ℝ), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
  rw [mul_assoc, ← E]
  have hsz : 0 ≤ 2 * sz k := mul_nonneg (by norm_num) (sz_pos k).le
  by_cases h : (2:ℝ)^k * |x-y| ≤ 1
  · exact L.trans (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one (by positivity) h ha') hsz)
  · apply B.trans
    have h' : 1 ≤ (((2:ℝ)^k) * |x-y|) ^ a := Real.one_le_rpow (le_of_lt (lt_of_not_ge h)) ha
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h' hsz

lemma two_atTop : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop := by
  exact tendsto_atTop_mono (fun n => Nat.lt_two_pow_self (n:=n) |>.le) tendsto_id

lemma dyadic_sum (h : ℕ → ℝ) (hz : h 0 = 0) (k : ℕ) :
    (∑ n ∈ range (2^k), h n) = ∑ j ∈ range k, ∑ l ∈ range (2^j), h (2^j+l) := by
  induction k with
  | zero => simpa using hz
  | succ k ih => rw [dyadic, sum_range_add, ih, sum_range_succ]

lemma nat_to_series {a : ℕ → ℝ} (hz : a 0 = 0) {f : ℝ → ℝ}
    (H : ∀ x, HasSum (fun n => a n * Real.sin ((n:ℝ)*x)) (f x)) : IsSineSeriesSum a f := by
  intro x
  have ht : Tendsto (fun N : ℕ => ∑ n ∈ range (N+1), a n * Real.sin ((n:ℝ)*x)) atTop (nhds (f x)) :=
    (H x).tendsto_sum_nat.comp (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)
  apply ht.congr
  intro N
  refine (sum_subset (fun n hn => mem_range.mpr (by have := (mem_Icc.mp hn).2; omega)) ?_).symm
  intro n hn hn'
  have : n = 0 := by have := mem_range.mp hn; simp only [mem_Icc] at hn'; omega
  simp [this, hz]

noncomputable def coef (s : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else w (Nat.log 2 n) * s (Nat.log 2 n) (n - 2^(Nat.log 2 n))

@[simp] lemma coef_zero (s : ℕ → ℕ → ℝ) (w : ℕ → ℝ) : coef s w 0 = 0 := by simp [coef]

lemma coef_eq (s : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (k j : ℕ) (hj : j < 2^k) :
    coef s w (2^k+j) = w k * s k j := by
  have h : Nat.log 2 (2^k+j) = k := Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [dyadic]; omega)
  simp [coef, h]

lemma coef_abs_eq (s : ℕ → ℕ → ℝ) (hs : ∀ k j, |s k j| = 1) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (k : ℕ) (n : ℕ) (hn : n ∈ Ico (2^k) (2^(k+1))) : |coef s w n| = w k := by
  have h := mem_Ico.mp hn
  have h' : n - 2^k < 2^k := by rw [dyadic] at h; omega
  simpa [Nat.add_sub_of_le h.1, abs_mul, hs, abs_of_nonneg (hw k)] using
    congrArg abs (coef_eq s w k (n-2^k) h')

lemma coef_abs_summable (s : ℕ → ℕ → ℝ) (hs : ∀ k j, |s k j| = 1) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hW : Summable fun k => w k * (2:ℝ)^k) : Summable fun n => |coef s w n| := by
  refine summable_of_sum_range_le (fun n => abs_nonneg _) (c := ∑' k, w k * (2:ℝ)^k) fun N => ?_
  have hsub : range N ⊆ range (2^N) := range_mono (Nat.lt_two_pow_self (n:=N)).le
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => abs_nonneg _)).trans
  rw [dyadic_sum _ (by simp)]
  convert hW.sum_le_tsum (range N) (fun n _ => mul_nonneg (hw n) (by positivity)) using 1
  apply sum_congr rfl
  intro k _
  calc
    _ = ∑ _ ∈ range (2^k), w k := by
      apply sum_congr rfl
      intro j hj
      rw [coef_eq s w k j (mem_range.mp hj), abs_mul, hs, abs_of_nonneg (hw k), mul_one]
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

lemma series_build (s : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (B : ℕ → ℝ → ℝ)
    (hB : ∀ k x, B k x = ∑ j ∈ range (2^k), s k j * Real.sin (((2^k+j : ℕ) : ℝ) * x))
    (hS : Summable fun n => |coef s w n|)
    (hSB : ∀ x, Summable (fun k => w k * B k x)) :
    IsSineSeriesSum (coef s w) (fun x => ∑' k, w k * B k x) := by
  apply nat_to_series (coef_zero s w)
  intro x
  have hX : Summable fun n => coef s w n * Real.sin ((n:ℝ)*x) := by
    apply Summable.of_norm_bounded (g := fun n => |coef s w n|) hS
    intro n
    rw [Real.norm_eq_abs, abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg (coef s w n))
  have ht := hX.hasSum.tendsto_sum_nat.comp two_atTop
  change Tendsto (fun k : ℕ => ∑ n ∈ range (2^k), coef s w n * Real.sin ((n:ℝ)*x)) atTop _ at ht
  have hs : (fun k : ℕ => ∑ n ∈ range (2^k), coef s w n * Real.sin ((n:ℝ)*x)) =
      fun k => ∑ j ∈ range k, w j * B j x := by
    funext k
    rw [dyadic_sum _ (by simp)]
    apply sum_congr rfl
    intro j _
    rw [hB, mul_sum]
    apply sum_congr rfl
    intro l hl
    rw [coef_eq s w j l (mem_range.mp hl), mul_assoc]
  rw [hs] at ht
  have he := tendsto_nhds_unique ht (hSB x).hasSum.tendsto_sum_nat
  rw [← he]
  exact hX.hasSum

lemma from_dist {α C : ℝ≥0} {f : ℝ → ℝ} (h : ∀ x y, dist (f x) (f y) ≤ (C:ℝ) * dist x y ^ (α:ℝ)) : HolderWith C α f := by
  intro x y
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x y)

lemma tsum_holder (α : ℝ≥0) (w : ℕ → ℝ) (B : ℕ → ℝ → ℝ) (D : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hSB : ∀ x, Summable (fun k => w k * B k x)) (hD : Summable (fun k => w k * D k))
    (hB : ∀ k x y, |B k x-B k y| ≤ D k * |x-y|^(α:ℝ)) :
    MemHolder α (fun x => ∑' k, w k * B k x) := by
  refine ⟨⟨max 0 (∑' k, w k * D k), le_max_left _ _⟩, from_dist ?_⟩
  intro x y
  simp only [Real.dist_eq]
  rw [← (hSB x).tsum_sub (hSB y)]
  calc
    _ ≤ ∑' k, (w k * D k) * |x-y|^(α:ℝ) := by
      have hs := (hSB x).sub (hSB y)
      apply le_of_tendsto ((continuous_abs.tendsto _).comp hs.hasSum.tendsto_sum_nat)
      apply Eventually.of_forall
      intro N
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hm (k : ℕ) : |w k * B k x - w k * B k y| ≤ (w k * D k) * |x-y|^(α:ℝ) := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw k), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hB k x y) (hw k)
      exact (sum_le_sum fun k _ => hm k).trans ((hD.mul_right _).sum_le_tsum _ fun k _ => (abs_nonneg _).trans (hm k))
    _ ≤ _ := by
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg _) _)

lemma int_sine (c : ℝ) (n : ℕ) (t : ℝ) (hn : 0 < n) :
    (∫ x in (0:ℝ)..t, c * Real.sin ((n:ℝ)*x)) = c * ((1 - Real.cos ((n:ℝ)*t)) / (n:ℝ)) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ (by exact_mod_cast hn.ne'), integral_sin]
  simp [div_eq_mul_inv, mul_comm]

lemma integral_lower {b : ℕ → ℝ} {g : ℝ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (hs : Summable b) (hg : IsSineSeriesSum b g) (k : ℕ) (w : ℝ) (hw : 0 ≤ w)
    (hblock : ∀ n ∈ Ico (2^k) (2^(k+1)), b n = w) :
    w / 2 ≤ ∫ x in (0:ℝ)..(Real.pi / (2 * (2:ℝ)^k)), g x := by
  let t : ℝ := Real.pi / (2 * (2:ℝ)^k)
  let F : ℕ → ℝ → ℝ := fun N x => ∑ n ∈ Icc 1 N, b n * Real.sin ((n:ℝ)*x)
  have Fcont (N : ℕ) : Continuous (F N) := by unfold F; fun_prop
  have hf : Tendsto (fun N => ∫ x in (0:ℝ)..t, F N x) atTop (nhds (∫ x in (0:ℝ)..t, g x)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ∑' n, b n)
    · exact Eventually.of_forall fun N => (Fcont N).aestronglyMeasurable
    · apply Eventually.of_forall
      intro N
      apply Eventually.of_forall
      intro x _
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun n _ => ?_).trans (hs.sum_le_tsum _ fun n _ => hb n)
      rw [abs_mul, abs_of_nonneg (hb n)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ((n:ℝ)*x)) (hb n)
    · exact continuous_const.intervalIntegrable _ _
    · exact Eventually.of_forall fun x _ => hg x
  apply ge_of_tendsto hf
  filter_upwards [eventually_ge_atTop (2^(k+1) : ℕ)] with N hN
  have hmono : Ico (2^k) (2^(k+1)) ⊆ Icc 1 N := by
    intro n hn
    have h := mem_Ico.mp hn
    have hp : (0:ℕ) < 2^k := by positivity
    exact mem_Icc.mpr ⟨le_trans (by omega) h.1, h.2.le.trans hN⟩
  have hterm (n : ℕ) (hn : 1 ≤ n) :
      (∫ x in (0:ℝ)..t, b n * Real.sin ((n:ℝ)*x)) = b n * ((1 - Real.cos ((n:ℝ)*t)) / (n:ℝ)) :=
    int_sine _ _ _ (by omega)
  change w / 2 ≤ ∫ x in (0:ℝ)..t, ∑ n ∈ Icc 1 N, b n * Real.sin ((n:ℝ)*x)
  rw [intervalIntegral.integral_finsetSum (by intro n hn; apply Continuous.intervalIntegrable; fun_prop)]
  calc
    w/2 = ∑ n ∈ Ico (2^k) (2^(k+1)), w / (2 * (2:ℝ)^k) := by
      simp [Nat.card_Ico, dyadic, nsmul_eq_mul]
      have hh : (2:ℝ)^k ≠ 0 := by positivity
      field_simp
    _ ≤ ∑ n ∈ Ico (2^k) (2^(k+1)), ∫ x in (0:ℝ)..t, b n * Real.sin ((n:ℝ)*x) := by
      apply sum_le_sum
      intro n hn
      have h := mem_Ico.mp hn
      have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n from (mem_Icc.mp (hmono hn)).1)
      have hl : (2:ℝ)^k ≤ n := by exact_mod_cast h.1
      have hu : (n:ℝ) ≤ 2*(2:ℝ)^k := by exact_mod_cast (show n ≤ 2*2^k by rw [mul_comm, ← pow_succ]; exact h.2.le)
      have ht : 0 < 2 * (2:ℝ)^k := by positivity
      have hpi := Real.pi_pos
      have h₁ : Real.pi / 2 ≤ (n:ℝ)*t := by
        dsimp [t]
        rw [← mul_div_assoc, le_div_iff₀ ht]
        nlinarith [mul_nonneg (sub_nonneg.mpr hl) hpi.le]
      have h₂ : (n:ℝ)*t ≤ Real.pi := by
        dsimp [t]
        rw [← mul_div_assoc, div_le_iff₀ ht, mul_comm Real.pi]
        exact mul_le_mul_of_nonneg_right hu hpi.le
      have hc : Real.cos ((n:ℝ)*t) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le h₁ (by linarith)
      rw [hterm n (mem_Icc.mp (hmono hn)).1, hblock n hn, div_eq_mul_inv w]
      apply mul_le_mul_of_nonneg_left _ hw
      calc
        (2 * (2:ℝ)^k)⁻¹ ≤ (n:ℝ)⁻¹ := (inv_le_inv₀ ht hpos).2 hu
        _ ≤ (1 - Real.cos ((n:ℝ)*t)) / (n:ℝ) := by
          rw [← one_div]
          exact div_le_div_of_nonneg_right (by linarith) hpos.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hmono (by
      intro n hn _
      rw [hterm n (mem_Icc.mp hn).1]
      exact mul_nonneg (hb n) (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity)))

lemma integral_upper {b : ℕ → ℝ} {g : ℝ → ℝ} {β C : ℝ≥0}
    (hg : IsSineSeriesSum b g) (hG : HolderWith C β g) {t : ℝ} (ht : 0 < t) :
    (∫ x in (0:ℝ)..t, g x) ≤ (C:ℝ) * t ^ ((β:ℝ)+1) := by
  have hz : 0 = g 0 := by simpa using hg (0:ℝ)
  have hU : ‖∫ x in (0:ℝ)..t, g x‖ ≤ ((C:ℝ) * t ^ (β:ℝ)) * |t - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le ht.le] at hx
    have hxt := Set.mem_Ioc.mp hx
    have hd := hG.dist_le x 0
    simp only [Real.dist_eq, ← hz, sub_zero, abs_of_nonneg hxt.1.le] at hd
    rw [Real.norm_eq_abs]
    exact hd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hxt.1.le hxt.2 β.coe_nonneg) C.coe_nonneg)
  calc
    _ ≤ ‖∫ x in (0:ℝ)..t, g x‖ := le_abs_self _
    _ ≤ _ := hU
    _ = _ := by rw [sub_zero, abs_of_nonneg ht.le, mul_assoc, Real.rpow_add ht, Real.rpow_one]

lemma radd (x y : ℝ) : (2:ℝ)^x * (2:ℝ)^y = (2:ℝ)^(x+y) :=
  (Real.rpow_add (by norm_num) x y).symm

noncomputable def wt (d : ℝ) (k : ℕ) := ((2:ℝ)^(-(d+1)))^k

lemma wt_pos (d : ℝ) (k : ℕ) : 0 < wt d k := by unfold wt; positivity

lemma geo (v : ℝ) (h : v < 0) : Summable fun k : ℕ => ((2:ℝ)^v)^k := by
  apply summable_geometric_of_lt_one (by positivity)
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) h

lemma mass (d : ℝ) (hd : 0 < d) : Summable fun k => wt d k * (2:ℝ)^k := by
  convert geo (-d) (by linarith) using 1
  funext k
  calc
    wt d k * (2:ℝ)^k = (((2:ℝ)^(-(d+1))) * (2:ℝ)^(1:ℝ))^k := by rw [Real.rpow_one, mul_pow, wt]
    _ = _ := by rw [radd, show -(d+1)+1 = -d by ring]

lemma norms (α d : ℝ) (hd : α - 1/2 < d) :
    Summable fun k => wt d k * (2 * sz k * ((2:ℝ)^α)^k) := by
  have he : (fun k : ℕ => wt d k * (2 * sz k * ((2:ℝ)^α)^k)) =
      (fun k : ℕ => (2 * Real.sqrt 2) * (((2:ℝ)^(α-d-1/2))^k)) := by
    funext k
    calc
      _ = (2 * Real.sqrt 2) * (((2:ℝ)^(-(d+1)) * (2:ℝ)^(1/2:ℝ) * (2:ℝ)^α)^k) := by
        rw [wt, sz, pow_succ', Real.sqrt_eq_rpow]
        simp only [mul_pow]
        ring
      _ = _ := by rw [radd, radd, show -(d+1)+(1/2:ℝ)+α = α-d-1/2 by ring]
  rw [he]
  exact (geo (α-d-1/2) (by linarith)).mul_left (2 * Real.sqrt 2)

lemma impossible (d β C : ℝ) (h : d < β)
    (H : ∀ k : ℕ, wt d k / 2 ≤ C * (Real.pi / (2 * (2:ℝ)^k))^(β+1)) : False := by
  let c := (Real.pi/2)^(β+1)
  let v := (2:ℝ)^(-(β+1))
  have hv (k : ℕ) : 0 < v^k := by unfold v; positivity
  have hvw (k : ℕ) : wt d k = ((2:ℝ)^(β-d))^k * v^k := by
    rw [wt, ← mul_pow]
    dsimp [v]
    rw [radd, show β - d + -(β + 1) = -(d+1) by ring]
  have ht (k : ℕ) : (Real.pi / (2 * (2:ℝ)^k))^(β+1) = c * v^k := by
    rw [← div_div, Real.div_rpow (by positivity) (by positivity)]
    dsimp [c, v]
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_pow, div_eq_mul_inv]
    congr 2
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm (k:ℝ), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
  have hb (k : ℕ) : ((2:ℝ)^(β-d))^k ≤ 2*C*c := by
    have hk := H k
    rw [hvw k, ht k] at hk
    apply le_of_mul_le_mul_right _ (hv k)
    nlinarith only [hk]
  have hlim : Tendsto (fun k : ℕ => ((2:ℝ)^(β-d))^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num) (sub_pos.mpr h))
  rcases (hlim.eventually (eventually_gt_atTop (2*C*c))).exists with ⟨k,hk⟩
  exact (not_lt_of_ge (hb k)) hk

end OMA.SineSharp

open OMA.SineSharp

theorem OMA.solution : type_of% @OMA.S_mo_201144.main := by
  intro α _ hα' h
  rcases h with ⟨β, hb, _, hab, H⟩
  have hbR : (0:ℝ) < (β:ℝ) := by exact_mod_cast hb
  obtain ⟨d, hd, hdb⟩ := exists_between (max_lt hbR hab)
  have hd0 : 0 < d := (le_max_left _ _).trans_lt hd
  have hda : (α:ℝ) - 1/2 < d := (le_max_right _ _).trans_lt hd
  let s : ℕ → ℕ → ℝ := fun k => (sgn k).1
  have hs : ∀ k j, |s k j| = 1 := fun k j => (sgn_abs k j).1
  have hw (k : ℕ) : 0 ≤ wt d k := (wt_pos d k).le
  have hS := coef_abs_summable s hs (wt d) hw (mass d hd0)
  have hf (x : ℝ) : Summable fun k => wt d k * block k x := by
    have hN : Summable fun k => wt d k * (2 * sz k) := by
      simpa only [Real.rpow_zero, one_pow, mul_one] using norms 0 d (by linarith)
    apply Summable.of_norm_bounded hN
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw k)]
    exact mul_le_mul_of_nonneg_left ((block_abs k x).trans (by linarith [sz_pos k])) (hw k)
  obtain ⟨g, hg, hG⟩ := H _ _ (series_build s (wt d) block block_sum hS hf)
    (tsum_holder α (wt d) block (fun k => 2 * sz k * ((2:ℝ)^(α:ℝ))^k) hw hf (norms α d hda)
      (block_holder α α.coe_nonneg (by exact_mod_cast hα'.le)))
  apply impossible d β (nnHolderNorm β g) hdb
  intro k
  exact (integral_lower (fun n => abs_nonneg _) hS hg k _ (hw k) (coef_abs_eq s hs (wt d) hw k)).trans
    (integral_upper hg hG.holderWith (by positivity))
