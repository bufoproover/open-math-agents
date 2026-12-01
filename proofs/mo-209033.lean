import OMAStatements.S_mo_209033

/-!
# Are there infinitely many zeros of $\chi(s)+ \dfrac{2^{s}- 2^{2s-1}}{2^{s}-1}$ on the critical line?

Source: https://mathoverflow.net/questions/209033
Credit: @tbarton16

Let $\chi(s)=2^s\pi^{s-1}\sin(\pi s/2)\Gamma(1-s)$, the factor in the
functional equation $\zeta(s)=\chi(s)\zeta(1-s)$. The question asks whether
$\chi(s)+(2^s-2^{2s-1})/(2^s-1)=0$ has infinitely many zeros on the critical
line. This is the finite Euler product with only the first prime, $p_1=2$.

The critical line consists of all complex numbers with real part $1/2$,
with no restriction on the imaginary part. Powers use the real logarithms
of the positive bases $2$ and $\pi$. On this line, $\Gamma(1-s)$ has no pole
and $2^s-1$ is nonzero because $|2^s|=\sqrt{2}$. Zeros are counted as
distinct complex points, not with multiplicity.
-/

namespace Src.S_mo_209033

noncomputable def chi (s : ℂ) : ℂ :=
  Complex.cpow 2 s * Complex.cpow (Real.pi : ℂ) (s - 1) *
    Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.Gamma (1 - s)

def Claim : Prop :=
    Set.Infinite {s : ℂ | s.re = 1 / 2 ∧
      chi s + (Complex.cpow 2 s - Complex.cpow 2 (2 * s - 1)) /
        (Complex.cpow 2 s - 1) = 0} 

end Src.S_mo_209033

open Complex Real Filter Topology
open scoped BigOperators

namespace Src.S_mo_209033

/-- The logarithm of the `n`-th Euler approximant to `Γ(s)`. -/
noncomputable def eulerW (s : ℂ) (n : ℕ) : ℂ :=
  s * (Real.log (n : ℝ) : ℂ) + (Real.log (n.factorial : ℝ) : ℂ) -
    ∑ j ∈ Finset.range (n + 1), Complex.log (s + j)

/-- The derivative of the successive Euler logarithm difference. -/
noncomputable def eulerD' (s : ℂ) (n : ℕ) : ℂ :=
  (Real.log (1 + 1 / ((n : ℝ) + 1)) : ℂ) - (s + ((n : ℂ) + 2))⁻¹

/-- Successive difference of Euler logarithms, starting from index one. -/
noncomputable def eulerD (s : ℂ) (n : ℕ) : ℂ :=
  eulerW s (n + 2) - eulerW s (n + 1)

/-- The derivative of the Euler logarithm of `Γ(s)`. -/
noncomputable def eulerL' (s : ℂ) : ℂ :=
  -s⁻¹ - (s + 1)⁻¹ + ∑' n : ℕ, eulerD' s n

/-- The logarithm of `Γ(s)` furnished by Euler's product. -/
noncomputable def eulerL (s : ℂ) : ℂ :=
  eulerW s 1 + ∑' n : ℕ, eulerD s n

lemma one_add_div_ne_zero {s : ℂ} (hs : 0 < s.re) {m : ℝ} (hm : 0 < m) :
    (1 : ℂ) + s / (m : ℂ) ≠ 0 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  intro h
  have hz : s + (m : ℂ) = 0 := by
    calc
      s + (m : ℂ) = (m : ℂ) + s := by ring
      _ = 1 * (m : ℂ) + (s / (m : ℂ)) * (m : ℂ) := by
        rw [one_mul, div_mul_cancel₀ _ hm']
      _ = (1 + s / (m : ℂ)) * (m : ℂ) := by ring
      _ = 0 := by rw [h, zero_mul]
  have hre := congrArg Complex.re hz
  simp only [add_re, ofReal_re, zero_re] at hre
  linarith

lemma log_add_ofReal {s : ℂ} (hs : 0 < s.re) {m : ℝ} (hm : 0 < m) :
    Complex.log (s + (m : ℂ)) = (Real.log m : ℂ) + Complex.log (1 + s / (m : ℂ)) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hne := one_add_div_ne_zero hs hm
  have h := Complex.log_ofReal_mul hm hne
  have hprod : (m : ℂ) * (1 + s / (m : ℂ)) = s + (m : ℂ) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hm']
    ring
  rw [hprod] at h
  exact h

lemma log_succ_sub {m : ℝ} (hm : 0 < m) :
    Real.log (m + 1) - Real.log m = Real.log (1 + 1 / m) := by
  rw [← Real.log_div (by linarith : m + 1 ≠ 0) hm.ne']
  congr 1
  field_simp


lemma eulerW_succ_sub_of_pos {s : ℂ} (hs : 0 < s.re) {m : ℕ} (hm : 0 < m) :
    eulerW s (m + 1) - eulerW s m =
      s * (Real.log (1 + 1 / (m : ℝ)) : ℂ) - Complex.log (1 + s / ((m : ℂ) + 1)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1R : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hlog := log_add_ofReal hs hm1R
  have hfact : Real.log (((m + 1).factorial : ℕ) : ℝ) =
      Real.log ((m : ℝ) + 1) + Real.log ((m.factorial : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    congr 1
    push_cast
    ring
  have hratio := log_succ_sub hmR
  have hlog' : Complex.log (s + ((m : ℂ) + 1)) =
      (Real.log ((m : ℝ) + 1) : ℂ) + Complex.log (1 + s / ((m : ℂ) + 1)) := by
    convert hlog using 2 <;> push_cast <;> ring
  unfold eulerW
  rw [Finset.sum_range_succ]
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hcastc : ((m + 1 : ℕ) : ℂ) = (m : ℂ) + 1 := by push_cast; ring
  rw [hcast, hcastc]
  rw [hfact, hlog']
  have hcomb : s * (Real.log ((m : ℝ) + 1) : ℂ) - s * (Real.log (m : ℝ) : ℂ) =
      s * (Real.log (1 + 1 / (m : ℝ)) : ℂ) := by
    rw [← mul_sub, ← ofReal_sub, ← hratio]
  simp only [ofReal_add]
  linear_combination hcomb

lemma eulerD_eq {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    eulerD s n =
      s * (Real.log (1 + 1 / ((n : ℝ) + 1)) : ℂ) - Complex.log (1 + s / ((n : ℂ) + 2)) := by
  rw [eulerD, eulerW_succ_sub_of_pos hs (Nat.succ_pos n)]
  congr 2 <;> push_cast <;> ring

lemma exp_eulerW {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : 1 ≤ n) :
    Complex.exp (eulerW s n) = Complex.GammaSeq s n := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnR.ne'
  have hlogn : (Real.log (n : ℝ) : ℂ) = Complex.log (n : ℂ) :=
    Complex.ofReal_log hnR.le
  have hpow : Complex.exp (s * (Real.log (n : ℝ) : ℂ)) = (n : ℂ) ^ s := by
    rw [hlogn, Complex.cpow_def_of_ne_zero hnC, mul_comm]
  have hfact : Complex.exp (Real.log (n.factorial : ℝ) : ℂ) = (n.factorial : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast Nat.factorial_pos n)]
    norm_cast
  have hne : ∀ j ∈ Finset.range (n + 1), s + (j : ℂ) ≠ 0 := by
    intro j hj hzero
    have := congrArg Complex.re hzero
    simp only [add_re, zero_re] at this
    have hjnonneg : (0 : ℝ) ≤ (j : ℝ) := by positivity
    have : s.re + (j : ℝ) = 0 := by simpa using this
    linarith
  have hprod : ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)) =
      ∏ j ∈ Finset.range (n + 1), Complex.exp (Complex.log (s + j)) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Complex.exp_log (hne j hj)]
  have hsum : Complex.exp (-∑ j ∈ Finset.range (n + 1), Complex.log (s + j)) =
      (∏ j ∈ Finset.range (n + 1), (s + j))⁻¹ := by
    rw [hprod, ← Complex.exp_sum, ← Complex.exp_neg]
  unfold eulerW
  rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_add, hpow, hfact, hsum,
    Complex.GammaSeq, div_eq_mul_inv]

lemma eulerW_eq_add_sum (s : ℂ) (n : ℕ) :
    eulerW s (n + 1) = eulerW s 1 + ∑ k ∈ Finset.range n, eulerD s k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    rw [eulerD, add_sub_cancel]

lemma ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  intro h
  rw [h] at hz
  simp at hz

lemma norm_log_one_add_sub_self_le_sq {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := by
  have h := Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hz one_half_lt_one)
  have hpos : (0 : ℝ) < 1 - ‖z‖ := by linarith
  have hhalf : (1 / 2 : ℝ) ≤ 1 - ‖z‖ := by linarith
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hhalf
    norm_num at this ⊢
    exact this
  calc
    ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := h
    _ ≤ ‖z‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖z‖ ^ 2 := by ring

lemma real_log_one_add_sub_self_le {r : ℝ} (hr : 0 ≤ r) (hr2 : r ≤ 1 / 2) :
    |Real.log (1 + r) - r| ≤ r ^ 2 := by
  have hz : ‖(r : ℂ)‖ ≤ 1 / 2 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] using hr2
  have h := norm_log_one_add_sub_self_le_sq hz
  have hcast : (1 : ℂ) + (r : ℂ) = ((1 + r : ℝ) : ℂ) := by push_cast; ring
  have hlog : Complex.log (1 + (r : ℂ)) = (Real.log (1 + r) : ℂ) := by
    rw [hcast, ← Complex.ofReal_log (by linarith : (0 : ℝ) ≤ 1 + r)]
  rw [hlog, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] using h

lemma hasDerivAt_eulerD {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    HasDerivAt (fun z => eulerD z n) (eulerD' s n) s := by
  have hm : ((n : ℂ) + 2) ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact_mod_cast this.ne'
  have hre : 0 < (1 + s / ((n : ℂ) + 2)).re := by
    have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hre2 : 0 < ((n : ℂ) + 2).re := by simpa using this
    -- re(s/m) = (s.re*m.re + s.im*m.im)/|m|² ; m real positive so = s.re/m
    have hmR : (0 : ℝ) < (n : ℝ) + 2 := this
    have hdiv : (s / ((n : ℂ) + 2)).re = s.re / ((n : ℝ) + 2) := by
      have hcast : ((n : ℂ) + 2) = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, div_re, normSq_ofReal, ofReal_re, ofReal_im]
      simp [hmR.ne']
      field_simp [hmR.ne']
    rw [add_re, one_re, hdiv]
    have : 0 < s.re / ((n : ℝ) + 2) := div_pos hs hmR
    linarith
  have hslit : (1 + s / ((n : ℂ) + 2)) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hf : HasDerivAt (fun z => 1 + z / ((n : ℂ) + 2)) (((n : ℂ) + 2)⁻¹) s := by
    simpa using ((hasDerivAt_id s).div_const ((n : ℂ) + 2)).const_add 1
  have hlog := (Complex.hasDerivAt_log hslit).comp s hf
  have hlin : HasDerivAt (fun z => z * (Real.log (1 + 1 / ((n : ℝ) + 1)) : ℂ))
      (Real.log (1 + 1 / ((n : ℝ) + 1)) : ℂ) s := by
    simpa using (hasDerivAt_id s).mul_const (Real.log (1 + 1 / ((n : ℝ) + 1)) : ℂ)
  -- rewrite eulerD using eulerD_eq near s? eulerD is difference of W, not syntactically D_eq.
  -- We prove derivative of the explicit expression and transfer by eulerD_eq locally.
  have heq : (fun z => eulerD z n) =ᶠ[𝓝 s]
      (fun z => z * (Real.log (1 + 1 / ((n : ℝ) + 1)) : ℂ) -
        Complex.log (1 + z / ((n : ℂ) + 2))) := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact eulerD_eq hz n
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  have hlog' : HasDerivAt (fun z => Complex.log (1 + z / ((n : ℂ) + 2)))
      ((1 + s / ((n : ℂ) + 2))⁻¹ * ((n : ℂ) + 2)⁻¹) s := by
    simpa [Function.comp_def] using hlog
  have hmR : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hprod : (1 + s / ((n : ℂ) + 2)) * ((n : ℂ) + 2) = s + ((n : ℂ) + 2) := by
    field_simp [hm]
    ring
  have hderiv_eq : (1 + s / ((n : ℂ) + 2))⁻¹ * ((n : ℂ) + 2)⁻¹ = (s + ((n : ℂ) + 2))⁻¹ := by
    calc
      (1 + s / ((n : ℂ) + 2))⁻¹ * ((n : ℂ) + 2)⁻¹ =
          ((1 + s / ((n : ℂ) + 2)) * ((n : ℂ) + 2))⁻¹ := (mul_inv _ _).symm
      _ = (s + ((n : ℂ) + 2))⁻¹ := by rw [hprod]
  have hlog'' := hlog'.congr_deriv hderiv_eq
  exact hlin.sub hlog''


lemma euler_bounds_of {R : ℝ} (hR : 0 ≤ R) {s : ℂ} (hs : 0 < s.re)
    (hnorm : ‖s‖ ≤ R) {n : ℕ} (hmge : 2 ≤ (n : ℝ) + 1) (hMge : 2 * R ≤ (n : ℝ) + 2) :
    ‖eulerD' s n‖ ≤ 4 * (1 + R + R ^ 2) / ((n : ℝ) + 1) ^ 2 ∧
      ‖eulerD s n‖ ≤ 4 * (1 + R + R ^ 2) / ((n : ℝ) + 1) ^ 2 := by
  let m : ℝ := (n : ℝ) + 1
  let M : ℝ := (n : ℝ) + 2
  have hmpos : 0 < m := by linarith
  have hMpos : 0 < M := by linarith
  have hMm : m ≤ M := by linarith
  have hMeq : M = m + 1 := by ring
  have hMc : ((n : ℂ) + 2) = (M : ℂ) := by dsimp [M]; push_cast; ring
  have hmc : ((n : ℝ) + 1) = m := rfl
  have hRle : R ≤ M / 2 := by linarith
  have hA : 0 ≤ 1 + R + R ^ 2 := by nlinarith [sq_nonneg R]
  -- basic complex nonzero facts
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hmpos.ne'
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  have hsMpos : 0 < (s + (M : ℂ)).re := by
    have : (s + (M : ℂ)).re = s.re + M := by simp
    rw [this]
    linarith
  have hsMC : s + (M : ℂ) ≠ 0 := ne_zero_of_re_pos hsMpos
  -- logarithm term bound
  have hr0 : 0 ≤ 1 / m := by positivity
  have hr2 : 1 / m ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hmge
  have hreal := real_log_one_add_sub_self_le hr0 hr2
  have hlogbound : ‖(Real.log (1 + 1 / m) : ℂ) - ((1 / m : ℝ) : ℂ)‖ ≤ 1 / m ^ 2 := by
    have hcast : ((Real.log (1 + 1 / m) : ℝ) : ℂ) - ((1 / m : ℝ) : ℂ) =
        ((Real.log (1 + 1 / m) - 1 / m : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    simpa [div_pow] using hreal
  -- fraction term bound
  have hfracR : (1 / m : ℝ) - M⁻¹ = 1 / (m * M) := by
    field_simp [hmpos.ne', hMpos.ne']
    rw [hMeq]
    ring
  have hfracbound : ‖((1 / m : ℝ) : ℂ) - ((M : ℝ) : ℂ)⁻¹‖ ≤ 1 / m ^ 2 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      hfracR, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (m * M))]
    apply one_div_le_one_div_of_le (sq_pos_of_pos hmpos)
    nlinarith [hMm, hmpos]
  -- norm of s + M is at least M/2
  have hnormM : ‖(M : ℂ)‖ = M := by
    simpa using abs_of_nonneg hMpos.le
  have hnormsum : M / 2 ≤ ‖s + (M : ℂ)‖ := by
    have h := norm_add_le (s + (M : ℂ)) (-s)
    have hsum : (s + (M : ℂ)) + (-s) = (M : ℂ) := by ring
    rw [hsum, hnormM, norm_neg] at h
    linarith
  -- term involving s / (M * (s+M))
  have hterm3 : ‖s / ((M : ℂ) * (s + (M : ℂ)))‖ ≤ 2 * R / m ^ 2 := by
    have hhalfpos : 0 < M / 2 := by linarith
    have hden : M ^ 2 / 2 ≤ M * ‖s + (M : ℂ)‖ := by
      have := mul_le_mul_of_nonneg_left hnormsum hMpos.le
      nlinarith
    have hdiv := div_le_div₀ hR hnorm (half_pos (sq_pos_of_pos hMpos)) hden
    -- hdiv : ‖s‖ / (M*‖s+M‖) ≤ R / (M²/2)
    have hnormdiv : ‖s / ((M : ℂ) * (s + (M : ℂ)))‖ = ‖s‖ / (M * ‖s + (M : ℂ)‖) := by
      rw [norm_div, norm_mul, hnormM]
    rw [hnormdiv]
    calc
      ‖s‖ / (M * ‖s + (M : ℂ)‖) ≤ R / (M ^ 2 / 2) := hdiv
      _ = 2 * R / M ^ 2 := by field_simp [hMpos.ne']
      _ ≤ 2 * R / m ^ 2 := by
        apply div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hR) (sq_pos_of_pos hmpos)
        exact (sq_le_sq₀ hmpos.le hMpos.le).mpr hMm
  -- decompose D'
  have hD'decomp : eulerD' s n =
      ((Real.log (1 + 1 / m) : ℂ) - ((1 / m : ℝ) : ℂ)) +
        (((1 / m : ℝ) : ℂ) - ((M : ℝ) : ℂ)⁻¹) +
          s / ((M : ℂ) * (s + (M : ℂ))) := by
    unfold eulerD'
    rw [hMc]
    dsimp [m]
    field_simp [hMC, hsMC]
    ring
  -- decompose D
  have hDdecomp : eulerD s n =
      s * ((Real.log (1 + 1 / m) : ℂ) - ((1 / m : ℝ) : ℂ)) +
        s * (((1 / m : ℝ) : ℂ) - ((M : ℝ) : ℂ)⁻¹) -
          (Complex.log (1 + s / (M : ℂ)) - s * (M : ℂ)⁻¹) := by
    rw [eulerD_eq hs n, hMc]
    dsimp [m]
    ring
  -- bound for complex log error
  have hznorm : ‖s / (M : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, hnormM]
    rw [div_le_iff₀ hMpos]
    -- ‖s‖ ≤ M/2
    linarith [hRle, hnorm]
  have hE := norm_log_one_add_sub_self_le_sq hznorm
  have hEbound : ‖Complex.log (1 + s / (M : ℂ)) - s * (M : ℂ)⁻¹‖ ≤ R ^ 2 / m ^ 2 := by
    have h1 : ‖s‖ / M ≤ R / m := by
      apply div_le_div₀ hR hnorm hmpos hMm
    have h2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ‖s‖ / M) h1 2
    rw [div_pow, div_pow] at h2
    have hzsq : ‖s / (M : ℂ)‖ ^ 2 ≤ R ^ 2 / m ^ 2 := by
      rw [norm_div, hnormM, div_pow]
      exact h2
    rw [div_eq_mul_inv] at hE
    exact hE.trans hzsq
  -- assemble D'
  have hD'bound : ‖eulerD' s n‖ ≤ 4 * (1 + R + R ^ 2) / m ^ 2 := by
    rw [hD'decomp]
    calc
      ‖((Real.log (1 + 1 / m) : ℂ) - ((1 / m : ℝ) : ℂ)) +
          (((1 / m : ℝ) : ℂ) - ((M : ℝ) : ℂ)⁻¹) + s / ((M : ℂ) * (s + (M : ℂ)))‖ ≤
          ‖(Real.log (1 + 1 / m) : ℂ) - ((1 / m : ℝ) : ℂ)‖ +
            ‖((1 / m : ℝ) : ℂ) - ((M : ℝ) : ℂ)⁻¹‖ +
              ‖s / ((M : ℂ) * (s + (M : ℂ)))‖ := by
            exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 1 / m ^ 2 + 1 / m ^ 2 + 2 * R / m ^ 2 :=
            add_le_add (add_le_add hlogbound hfracbound) hterm3
      _ ≤ 4 * (1 + R + R ^ 2) / m ^ 2 := by
            rw [← add_div, ← add_div]
            apply div_le_div_of_nonneg_right _ (sq_nonneg m)
            nlinarith [hR, sq_nonneg R]
  -- assemble D
  have hDbound : ‖eulerD s n‖ ≤ 4 * (1 + R + R ^ 2) / m ^ 2 := by
    rw [hDdecomp]
    calc
      ‖s * ((Real.log (1 + 1 / m) : ℂ) - ((1 / m : ℝ) : ℂ)) +
          s * (((1 / m : ℝ) : ℂ) - ((M : ℝ) : ℂ)⁻¹) -
            (Complex.log (1 + s / (M : ℂ)) - s * (M : ℂ)⁻¹)‖ ≤
          ‖s * ((Real.log (1 + 1 / m) : ℂ) - ((1 / m : ℝ) : ℂ))‖ +
            ‖s * (((1 / m : ℝ) : ℂ) - ((M : ℝ) : ℂ)⁻¹)‖ +
              ‖Complex.log (1 + s / (M : ℂ)) - s * (M : ℂ)⁻¹‖ := by
            exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ R / m ^ 2 + R / m ^ 2 + R ^ 2 / m ^ 2 := by
            refine add_le_add (add_le_add ?_ ?_) hEbound
            · rw [norm_mul]
              calc
                ‖s‖ * ‖(Real.log (1 + 1 / m) : ℂ) - ((1 / m : ℝ) : ℂ)‖ ≤
                    R * (1 / m ^ 2) :=
                  mul_le_mul hnorm hlogbound (norm_nonneg _) hR
                _ = R / m ^ 2 := by ring
            · rw [norm_mul]
              calc
                ‖s‖ * ‖((1 / m : ℝ) : ℂ) - ((M : ℝ) : ℂ)⁻¹‖ ≤ R * (1 / m ^ 2) :=
                  mul_le_mul hnorm hfracbound (norm_nonneg _) hR
                _ = R / m ^ 2 := by ring
      _ ≤ 4 * (1 + R + R ^ 2) / m ^ 2 := by
            rw [← add_div, ← add_div]
            apply div_le_div_of_nonneg_right _ (sq_nonneg m)
            nlinarith [hR, sq_nonneg R]
  exact ⟨hD'bound, hDbound⟩

lemma exists_euler_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ s : ℂ, 0 < s.re → ‖s‖ ≤ R → ∀ n ≥ N,
      ‖eulerD' s n‖ ≤ C / ((n : ℝ) + 1) ^ 2 ∧
        ‖eulerD s n‖ ≤ C / ((n : ℝ) + 1) ^ 2 := by
  have hM : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have e1 := hM.eventually (eventually_ge_atTop (2 * R))
  have e2 := hm.eventually (eventually_ge_atTop (2 : ℝ))
  rcases eventually_atTop.mp (e1.and e2) with ⟨N, hN⟩
  refine ⟨4 * (1 + R + R ^ 2), by nlinarith [sq_nonneg R], N, ?_⟩
  intro s hs hnorm n hn
  exact euler_bounds_of hR hs hnorm (hN n hn).2 (hN n hn).1

lemma hasDerivAt_eulerW_one {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (fun z => eulerW z 1) (-s⁻¹ - (s + 1)⁻¹) s := by
  have hslit : s ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hs)
  have hs1 : 0 < (s + 1).re := by simpa using add_pos_of_pos_of_nonneg hs (by norm_num)
  have hs1lit : s + 1 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hs1)
  have hlog : HasDerivAt (fun z => Complex.log z) s⁻¹ s := Complex.hasDerivAt_log hslit
  have hlog1 := (Complex.hasDerivAt_log hs1lit).comp s ((hasDerivAt_id s).add_const 1)
  have hlog1' : HasDerivAt (fun z => Complex.log (z + 1)) (s + 1)⁻¹ s := by
    simpa [Function.comp_def] using hlog1
  have hfun : (fun z => eulerW z 1) = ((-Complex.log) - (fun z => Complex.log (z + 1))) := by
    funext z
    simp [eulerW, Finset.sum_range_succ, Pi.sub_apply, Pi.neg_apply]
    ring
  rw [hfun]
  exact hlog.neg.sub hlog1'


lemma summable_const_div_nat_succ_sq (C : ℝ) :
    Summable (fun n : ℕ => C / ((n : ℝ) + 1) ^ 2) := by
  have h := (summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left C
  have h2 := (summable_nat_add_iff 1).mpr h
  apply h2.congr
  intro n
  push_cast
  simp [div_eq_mul_inv]

lemma hasDerivAt_eulerL {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt eulerL (eulerL' s) s := by
  set r := s.re / 2 with hrdef
  have hr : 0 < r := half_pos hs
  set R := ‖s‖ + r with hRdef
  have hR : 0 ≤ R := by positivity
  rcases exists_euler_bound R hR with ⟨C, hC, N, hN⟩
  have hmem : ∀ y ∈ Metric.ball s r, 0 < y.re ∧ ‖y‖ ≤ R := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hnormsub : ‖y - s‖ < r := hy
    have hre : |y.re - s.re| ≤ ‖y - s‖ := by
      have := abs_re_le_norm (y - s)
      simpa using this
    have hre2 : s.re - r < y.re := by
      have := abs_lt.mp (lt_of_le_of_lt hre hnormsub)
      linarith
    have hrepos : 0 < y.re := by
      have : s.re - r = s.re / 2 := by rw [hrdef]; ring
      linarith
    have hynorm : ‖y‖ ≤ R := by
      have h := norm_add_le s (y - s)
      have : s + (y - s) = y := by ring
      rw [this] at h
      linarith [hnormsub.le]
    exact ⟨hrepos, hynorm⟩
  have hden : ∀ k : ℕ, ((k : ℝ) + 1) ^ 2 ≤ (((N + k : ℕ) : ℝ) + 1) ^ 2 := by
    intro k
    apply pow_le_pow_left₀ (by positivity)
    have : (k : ℝ) + 1 ≤ ((N + k : ℕ) : ℝ) + 1 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) N]
    exact this
  have hboundD : ∀ k : ℕ, ‖eulerD s (N + k)‖ ≤ C / ((k : ℝ) + 1) ^ 2 := by
    intro k
    have hNk := hN s hs (by linarith [hRdef] : ‖s‖ ≤ R) (N + k) (Nat.le_add_right N k)
    exact hNk.2.trans (div_le_div_of_nonneg_left hC (sq_pos_of_pos (by positivity)) (hden k))
  have hboundD' : ∀ k : ℕ, ‖eulerD' s (N + k)‖ ≤ C / ((k : ℝ) + 1) ^ 2 := by
    intro k
    have hNk := hN s hs (by linarith [hRdef] : ‖s‖ ≤ R) (N + k) (Nat.le_add_right N k)
    exact hNk.1.trans (div_le_div_of_nonneg_left hC (sq_pos_of_pos (by positivity)) (hden k))
  have hu : Summable (fun k : ℕ => C / ((k : ℝ) + 1) ^ 2) := summable_const_div_nat_succ_sq C
  have hg0 : Summable (fun k : ℕ => eulerD s (N + k)) := Summable.of_norm_bounded hu hboundD
  have hg' : ∀ k y, y ∈ Metric.ball s r → ‖eulerD' y (N + k)‖ ≤ C / ((k : ℝ) + 1) ^ 2 := by
    intro k y hy
    have hmy := hmem y hy
    have hNk := hN y hmy.1 hmy.2 (N + k) (Nat.le_add_right N k)
    exact hNk.1.trans (div_le_div_of_nonneg_left hC (sq_pos_of_pos (by positivity)) (hden k))
  have hg : ∀ k y, y ∈ Metric.ball s r →
      HasDerivAt (fun z => eulerD z (N + k)) (eulerD' y (N + k)) y := by
    intro k y hy
    exact hasDerivAt_eulerD (hmem y hy).1 (N + k)
  have hpre : IsPreconnected (Metric.ball s r) := (convex_ball s r).isPreconnected
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball hpre hg hg'
    (Metric.mem_ball_self hr) hg0 (Metric.mem_ball_self hr)
  have hfin : HasDerivAt (∑ n ∈ Finset.range N, (fun z => eulerD z n))
      (∑ n ∈ Finset.range N, eulerD' s n) s := by
    apply HasDerivAt.sum
    intro n hn
    exact hasDerivAt_eulerD hs n
  have hcomb := (hasDerivAt_eulerW_one hs).add (hfin.add htsum)
  -- summability of full series at points of the ball
  have hsz : ∀ z ∈ Metric.ball s r, Summable (fun n => eulerD z n) := by
    intro z hz
    have hmy := hmem z hz
    apply Summable.of_norm_bounded_eventually_nat (summable_const_div_nat_succ_sq C)
    filter_upwards [eventually_atTop.mpr ⟨N, fun n hn => hn⟩] with n hn
    have := (hN z hmy.1 hmy.2 n hn).2
    -- denominator differs: C/((n:ℝ)+1)^2 exactly
    exact this
  -- wait: eventually bound uses C / ((n:ℝ)+1)^2, matches
  have hsd' : Summable (fun n => eulerD' s n) := by
    apply Summable.of_norm_bounded_eventually_nat (summable_const_div_nat_succ_sq C)
    filter_upwards [eventually_atTop.mpr ⟨N, fun n hn => hn⟩] with n hn
    exact (hN s hs (by linarith [hRdef] : ‖s‖ ≤ R) n hn).1
  have heq : eulerL =ᶠ[𝓝 s]
      ((fun z => eulerW z 1) + ((∑ n ∈ Finset.range N, (fun z => eulerD z n)) +
        (fun z => ∑' k, eulerD z (N + k)))) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with z hz
    have hzsum := hsz z hz
    have hsplit := hzsum.sum_add_tsum_nat_add N
    have htail : (∑' k, eulerD z (N + k)) = ∑' k, eulerD z (k + N) := by
      apply tsum_congr
      intro k
      rw [Nat.add_comm]
    have hfun : ((fun z => eulerW z 1) + ((∑ n ∈ Finset.range N, (fun z => eulerD z n)) +
        (fun z => ∑' k, eulerD z (N + k)))) z =
        eulerW z 1 + ((∑ n ∈ Finset.range N, eulerD z n) + ∑' k, eulerD z (N + k)) := by
      simp [Pi.add_apply, Finset.sum_apply]
    rw [hfun]
    unfold eulerL
    rw [← hsplit, htail]
  have hder : (-s⁻¹ - (s + 1)⁻¹) + ((∑ n ∈ Finset.range N, eulerD' s n) +
      ∑' k, eulerD' s (N + k)) = eulerL' s := by
    have hsplit := hsd'.sum_add_tsum_nat_add N
    have htail : (∑' k, eulerD' s (N + k)) = ∑' k, eulerD' s (k + N) := by
      apply tsum_congr
      intro k
      rw [Nat.add_comm]
    unfold eulerL'
    rw [← hsplit, htail]
  exact (hcomb.congr_of_eventuallyEq heq).congr_deriv hder


lemma summable_eulerD {s : ℂ} (hs : 0 < s.re) : Summable (fun n => eulerD s n) := by
  rcases exists_euler_bound ‖s‖ (norm_nonneg s) with ⟨C, hC, N, hN⟩
  apply Summable.of_norm_bounded_eventually_nat (summable_const_div_nat_succ_sq C)
  filter_upwards [eventually_atTop.mpr ⟨N, fun n hn => hn⟩] with n hn
  exact (hN s hs le_rfl n hn).2

lemma summable_eulerD' {s : ℂ} (hs : 0 < s.re) : Summable (fun n => eulerD' s n) := by
  rcases exists_euler_bound ‖s‖ (norm_nonneg s) with ⟨C, hC, N, hN⟩
  apply Summable.of_norm_bounded_eventually_nat (summable_const_div_nat_succ_sq C)
  filter_upwards [eventually_atTop.mpr ⟨N, fun n hn => hn⟩] with n hn
  exact (hN s hs le_rfl n hn).1

lemma exp_eulerL {s : ℂ} (hs : 0 < s.re) :
    Complex.exp (eulerL s) = Complex.Gamma s := by
  have hsz := summable_eulerD hs
  have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range n, eulerD s k = eulerW s (n + 1) - eulerW s 1 := by
    intro n
    have h := eulerW_eq_add_sum s n
    rw [h]
    ring
  have hlim : Tendsto (fun n => ∑ k ∈ Finset.range n, eulerD s k) atTop
      (𝓝 (∑' n, eulerD s n)) := hsz.hasSum.tendsto_sum_nat
  have hlimW : Tendsto (fun n => eulerW s (n + 1)) atTop
      (𝓝 (eulerW s 1 + ∑' n, eulerD s n)) := by
    have h := hlim.const_add (eulerW s 1)
    apply h.congr'
    filter_upwards with n
    rw [hpart n]
    ring
  have hexp : Tendsto (fun n => Complex.exp (eulerW s (n + 1))) atTop
      (𝓝 (Complex.exp (eulerW s 1 + ∑' n, eulerD s n))) :=
    (Complex.continuous_exp.tendsto _).comp hlimW
  have hGS : Tendsto (fun n => Complex.GammaSeq s (n + 1)) atTop (𝓝 (Complex.Gamma s)) :=
    (Complex.GammaSeq_tendsto_Gamma s).comp (tendsto_add_atTop_nat 1)
  have heq : (fun n => Complex.exp (eulerW s (n + 1))) = fun n => Complex.GammaSeq s (n + 1) := by
    funext n
    exact exp_eulerW hs (Nat.le_add_left 1 n)
  rw [heq] at hexp
  have huniq := tendsto_nhds_unique hexp hGS
  unfold eulerL
  exact huniq


lemma conj_eulerW {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    eulerW ((starRingEnd ℂ) s) n = (starRingEnd ℂ) (eulerW s n) := by
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (starRingEnd ℂ) (Complex.log (s + (j : ℂ))) =
        Complex.log ((starRingEnd ℂ) s + (j : ℂ)) := by
    intro j hj
    have hre : 0 < (s + (j : ℂ)).re := by
      have : (s + (j : ℂ)).re = s.re + (j : ℝ) := by simp
      rw [this]
      have : (0 : ℝ) ≤ (j : ℝ) := by positivity
      linarith
    have harg : (s + (j : ℂ)).arg ≠ Real.pi := by
      intro h
      have := (Complex.arg_eq_pi_iff.mp h).1
      rw [show (s + (j : ℂ)).re = s.re + (j : ℝ) by simp] at this
      have : (0 : ℝ) ≤ (j : ℝ) := by positivity
      linarith
    have h := Complex.log_conj (s + (j : ℂ)) harg
    have hconj : (starRingEnd ℂ) (s + (j : ℂ)) = (starRingEnd ℂ) s + (j : ℂ) := by
      simp
    rw [hconj] at h
    exact h.symm
  unfold eulerW
  simp only [map_sub, map_add, map_mul, conj_ofReal, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact (hterm j hj).symm

lemma conj_eulerD {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    eulerD ((starRingEnd ℂ) s) n = (starRingEnd ℂ) (eulerD s n) := by
  unfold eulerD
  rw [conj_eulerW hs, conj_eulerW hs, map_sub]

lemma conj_eulerD' {s : ℂ} (n : ℕ) :
    eulerD' ((starRingEnd ℂ) s) n = (starRingEnd ℂ) (eulerD' s n) := by
  unfold eulerD'
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ _
  simp [map_sub, map_inv₀, h2]

lemma conj_eulerL {s : ℂ} (hs : 0 < s.re) :
    eulerL ((starRingEnd ℂ) s) = (starRingEnd ℂ) (eulerL s) := by
  unfold eulerL
  rw [map_add, conj_eulerW hs, Complex.conj_tsum]
  congr 1
  apply tsum_congr
  intro n
  exact conj_eulerD hs n

lemma conj_eulerL' {s : ℂ} (_hs : 0 < s.re) :
    eulerL' ((starRingEnd ℂ) s) = (starRingEnd ℂ) (eulerL' s) := by
  unfold eulerL'
  rw [map_add, map_sub, map_neg, map_inv₀, map_inv₀, map_add, map_one,
    Complex.conj_tsum]
  congr 1
  apply tsum_congr
  intro n
  exact conj_eulerD' n


lemma chi_eq {s : ℂ} (hsin : Complex.sin (Real.pi * s / 2) ≠ 0)
    (hΓ : Complex.Gamma (s / 2) ≠ 0) :
    chi s = (Real.pi : ℂ) ^ (s - 1 / 2 : ℂ) * Complex.Gamma ((1 - s) / 2) /
      Complex.Gamma (s / 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2s : (2 : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have hsqrtR : (0 : ℝ) < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt : ((√Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsqrtR.ne'
  have hdupl := Complex.Gamma_mul_Gamma_add_half ((1 - s) / 2)
  have h2 : 2 * ((1 - s) / 2) = 1 - s := by ring
  have h3 : 1 - (1 - s) = s := by ring
  have h4 : (1 - s) / 2 + 1 / 2 = 1 - s / 2 := by ring
  rw [h2, h3, h4] at hdupl
  have href := Complex.Gamma_mul_Gamma_one_sub (s / 2)
  have h5 : (Real.pi : ℂ) * (s / 2) = Real.pi * s / 2 := by ring
  rw [h5] at href
  have h2Γ : (2 : ℂ) ^ s * Complex.Gamma (1 - s) =
      Complex.Gamma ((1 - s) / 2) * Complex.Gamma (1 - s / 2) / √Real.pi := by
    rw [hdupl]
    field_simp [hsqrt]
  have hsinΓ : Complex.sin (Real.pi * s / 2) *
      (Complex.Gamma (s / 2) * Complex.Gamma (1 - s / 2)) = Real.pi := by
    rw [href]
    field_simp [hsin]
  have hsqrt_eq : ((√Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
  have hpi_alg : (Real.pi : ℂ) ^ (s - 1 : ℂ) * Real.pi / √Real.pi =
      (Real.pi : ℂ) ^ (s - 1 / 2 : ℂ) := by
    rw [hsqrt_eq]
    calc
      (Real.pi : ℂ) ^ (s - 1 : ℂ) * Real.pi / (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ)
          = (Real.pi : ℂ) ^ (s - 1 : ℂ) *
            ((Real.pi : ℂ) ^ (1 : ℂ) / (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) := by
              rw [Complex.cpow_one]; ring
      _ = (Real.pi : ℂ) ^ (s - 1 : ℂ) *
            (Real.pi : ℂ) ^ ((1 : ℂ) - ((1 / 2 : ℝ) : ℂ)) := by
              rw [← Complex.cpow_sub _ _ hpi]
      _ = (Real.pi : ℂ) ^ (s - 1 : ℂ) * (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
            congr 2
            push_cast
            ring
      _ = (Real.pi : ℂ) ^ ((s - 1 : ℂ) + ((1 / 2 : ℝ) : ℂ)) := by
            rw [← Complex.cpow_add _ _ hpi]
      _ = (Real.pi : ℂ) ^ (s - 1 / 2 : ℂ) := by
            congr 1
            push_cast
            ring
  unfold chi
  rw [eq_div_iff hΓ]
  calc
    (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1 : ℂ) * Complex.sin (Real.pi * s / 2) *
        Complex.Gamma (1 - s) * Complex.Gamma (s / 2)
        = (Real.pi : ℂ) ^ (s - 1 : ℂ) * ((2 : ℂ) ^ s * Complex.Gamma (1 - s)) *
            Complex.sin (Real.pi * s / 2) * Complex.Gamma (s / 2) := by ring
    _ = (Real.pi : ℂ) ^ (s - 1 : ℂ) *
          (Complex.Gamma ((1 - s) / 2) * Complex.Gamma (1 - s / 2) / √Real.pi) *
            Complex.sin (Real.pi * s / 2) * Complex.Gamma (s / 2) := by rw [h2Γ]
    _ = (Real.pi : ℂ) ^ (s - 1 : ℂ) / √Real.pi * Complex.Gamma ((1 - s) / 2) *
          (Complex.sin (Real.pi * s / 2) *
            (Complex.Gamma (s / 2) * Complex.Gamma (1 - s / 2))) := by ring
    _ = (Real.pi : ℂ) ^ (s - 1 : ℂ) / √Real.pi * Complex.Gamma ((1 - s) / 2) * Real.pi := by
          rw [hsinΓ]
    _ = ((Real.pi : ℂ) ^ (s - 1 : ℂ) * Real.pi / √Real.pi) * Complex.Gamma ((1 - s) / 2) := by
          ring
    _ = (Real.pi : ℂ) ^ (s - 1 / 2 : ℂ) * Complex.Gamma ((1 - s) / 2) := by rw [hpi_alg]


lemma log_div_sub_ge {m : ℝ} (hm : 1 < m) :
    -(1 / (4 * m ^ 2)) ≤ Real.log (m / (m - 1)) - (m + 1 / 4) / m ^ 2 := by
  have hmpos : 0 < m := by linarith
  have hsub : 0 < 1 - 1 / m := by
    rw [sub_pos, div_lt_one hmpos]
    exact hm
  have hlog := Real.log_le_sub_one_of_pos hsub
  have hlog' : 1 / m ≤ -Real.log (1 - 1 / m) := by
    have : (1 - 1 / m) - 1 = -(1 / m) := by ring
    rw [this] at hlog
    linarith
  have hdiv : m / (m - 1) = (1 - 1 / m)⁻¹ := by
    field_simp [hmpos.ne', (by linarith : (m - 1 : ℝ) ≠ 0)]
  rw [hdiv, Real.log_inv]
  have hsplit : (m + 1 / 4) / m ^ 2 = 1 / m + (1 / 4) / m ^ 2 := by
    field_simp [hmpos.ne']
  rw [hsplit]
  have h14 : (1 / 4) / m ^ 2 = 1 / (4 * m ^ 2) := by ring
  rw [h14]
  linarith

lemma re_eulerD'_ge {s : ℂ} (hs : s.re = 1 / 4) (n : ℕ) :
    -(1 / (4 * ((n : ℝ) + 2) ^ 2)) ≤ (eulerD' s n).re := by
  have hm : (1 : ℝ) < (n : ℝ) + 2 := by
    have : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith
  set m := (n : ℝ) + 2 with hmdef
  have hmpos : 0 < m := by linarith
  have hre : (s + ((n : ℂ) + 2)).re = m + 1 / 4 := by
    have h : (s + ((n : ℂ) + 2)).re = s.re + ((n : ℝ) + 2) := by
      simp
    rw [h, hs]
    ring
  have him : (s + ((n : ℂ) + 2)).im = s.im := by simp
  have hnorm : m ^ 2 ≤ Complex.normSq (s + ((n : ℂ) + 2)) := by
    rw [Complex.normSq_apply, hre, him]
    have him2 : 0 ≤ s.im * s.im := mul_self_nonneg _
    nlinarith [hmpos.le]
  have hnum : 0 ≤ (s + ((n : ℂ) + 2)).re := by
    rw [hre]
    linarith [hmpos.le]
  have hfrac : (s + ((n : ℂ) + 2)).re / Complex.normSq (s + ((n : ℂ) + 2)) ≤
      (m + 1 / 4) / m ^ 2 := by
    rw [hre]
    exact div_le_div_of_nonneg_left (by linarith [hmpos.le]) (sq_pos_of_pos hmpos) hnorm
  have hlog : Real.log (1 + 1 / ((n : ℝ) + 1)) = Real.log (m / (m - 1)) := by
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hm' : m - 1 = (n : ℝ) + 1 := by rw [hmdef]; ring
    have harg : 1 + 1 / ((n : ℝ) + 1) = m / (m - 1) := by
      rw [hm', hmdef]
      field_simp [hn1]
      ring
    rw [harg]
  have ha := log_div_sub_ge hm
  unfold eulerD'
  rw [sub_re, ofReal_re, Complex.inv_re, hlog]
  linarith [ha, hfrac]


lemma sum_log_one_add_div (N : ℕ) :
    ∑ n ∈ Finset.range N, Real.log (1 + 1 / ((n : ℝ) + 1)) = Real.log ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN2 : (0 : ℝ) < 1 + 1 / ((N : ℝ) + 1) := by positivity
    rw [← Real.log_mul hN.ne' hN2.ne']
    congr 1
    push_cast
    field_simp [hN.ne']

lemma summable_inv_sq_add_two :
    Summable (fun n : ℕ => 1 / (4 * ((n : ℝ) + 2) ^ 2)) := by
  have h := (summable_nat_add_iff 1).mpr (summable_const_div_nat_succ_sq (1 / 4 : ℝ))
  apply h.congr
  intro n
  have h2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
  push_cast
  rw [h2, div_div]


lemma re_eulerL'_lower {u : ℝ} (hu : 4 ≤ u) :
    (1 / 2) * Real.log u - (6 + ∑' n : ℕ, 1 / (4 * ((n : ℝ) + 2) ^ 2)) ≤
      (eulerL' ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)).re := by
  set s := (1 / 4 : ℂ) + (u : ℂ) * Complex.I with hsdef
  have hu0 : 0 < u := by linarith
  have hs_re : s.re = 1 / 4 := by simp [s]
  have hs_im : s.im = u := by simp [s]
  have hs_pos : 0 < s.re := by rw [hs_re]; norm_num
  have hsqrtu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hsqrt_le_self : Real.sqrt u ≤ u := by
    apply (Real.sqrt_le_left hu0.le).mpr
    nlinarith [hu0]
  set N := Nat.floor (Real.sqrt u) with hNdef
  have hNle : (N : ℝ) ≤ Real.sqrt u := Nat.floor_le (Real.sqrt_nonneg u)
  have hNin : (N : ℝ) ≤ u := hNle.trans hsqrt_le_self
  have hN3 : (N : ℝ) + 3 ≤ 4 * u := by nlinarith [hNin, hu0]
  have hN0 : 0 ≤ (N : ℝ) := by positivity
  have hprod : (N : ℝ) * ((N : ℝ) + 3) ≤ 4 * u ^ 2 := by
    have h1 := mul_le_mul hNin hN3 (by linarith [hN0]) (by linarith [hu0])
    nlinarith [h1]
  have hdiv : (N : ℝ) * ((N : ℝ) + 3) / u ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos hu0)]
    exact hprod
  have hN1lt : Real.sqrt u < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlogN : (1 / 2) * Real.log u ≤ Real.log ((N : ℝ) + 1) := by
    have h := Real.log_le_log hsqrtu (le_of_lt hN1lt)
    rw [Real.log_sqrt hu0.le] at h
    linarith [h]
  -- termwise bound for inverse real parts
  have hterm : ∀ n ∈ Finset.range N,
      (s + ((n : ℂ) + 2)).re / Complex.normSq (s + ((n : ℂ) + 2)) ≤ (N + 3) / u ^ 2 := by
    intro n hn
    have hnlt : n < N := Finset.mem_range.mp hn
    have hnR : (n : ℝ) < N := by exact_mod_cast hnlt
    have hre_w : (s + ((n : ℂ) + 2)).re = (n : ℝ) + 2 + 1 / 4 := by
      simp [s]
      ring
    have him_w : (s + ((n : ℂ) + 2)).im = u := by simp [s]
    have hden : u ^ 2 ≤ Complex.normSq (s + ((n : ℂ) + 2)) := by
      rw [Complex.normSq_apply, him_w]
      have := sq_nonneg (s + ((n : ℂ) + 2)).re
      nlinarith
    have hnumle : (s + ((n : ℂ) + 2)).re ≤ (N : ℝ) + 3 := by
      rw [hre_w]
      linarith
    have hN3pos : 0 ≤ (N : ℝ) + 3 := by positivity
    exact div_le_div₀ hN3pos hnumle (sq_pos_of_pos hu0) hden
  have hsumInv : ∑ n ∈ Finset.range N,
      (s + ((n : ℂ) + 2)).re / Complex.normSq (s + ((n : ℂ) + 2)) ≤ 4 := by
    calc
      ∑ n ∈ Finset.range N,
          (s + ((n : ℂ) + 2)).re / Complex.normSq (s + ((n : ℂ) + 2))
          ≤ ∑ _n ∈ Finset.range N, (N + 3) / u ^ 2 := Finset.sum_le_sum hterm
      _ = (N : ℝ) * ((N + 3) / u ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (N : ℝ) * ((N : ℝ) + 3) / u ^ 2 := by ring
      _ ≤ 4 := hdiv
  have hReD : ∀ n : ℕ, (eulerD' s n).re =
      Real.log (1 + 1 / ((n : ℝ) + 1)) -
        (s + ((n : ℂ) + 2)).re / Complex.normSq (s + ((n : ℂ) + 2)) := by
    intro n
    unfold eulerD'
    rw [sub_re, ofReal_re, Complex.inv_re]
  have hsumReD : ∑ n ∈ Finset.range N, (eulerD' s n).re =
      Real.log ((N : ℝ) + 1) -
        ∑ n ∈ Finset.range N,
          (s + ((n : ℂ) + 2)).re / Complex.normSq (s + ((n : ℂ) + 2)) := by
    rw [← sum_log_one_add_div N, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hReD n]
  have hsumReD_ge : (1 / 2) * Real.log u - 4 ≤ ∑ n ∈ Finset.range N, (eulerD' s n).re := by
    rw [hsumReD]
    linarith [hlogN, hsumInv]
  -- tail bounds
  have hbtail : Summable (fun k : ℕ => 1 / (4 * (((N + k : ℕ) : ℝ) + 2) ^ 2)) := by
    have h := (summable_nat_add_iff N).mpr summable_inv_sq_add_two
    apply h.congr
    intro k
    rw [Nat.add_comm]
  have hsd := summable_eulerD' hs_pos
  have ht2 : Summable (fun k : ℕ => eulerD' s (N + k)) := by
    have h := (summable_nat_add_iff N).mpr hsd
    apply h.congr
    intro k
    rw [Nat.add_comm]
  have hre_tail : Summable (fun k : ℕ => (eulerD' s (N + k)).re) := by
    simpa using Complex.reCLM.summable ht2
  have htail_ge : -∑' k : ℕ, 1 / (4 * (((N + k : ℕ) : ℝ) + 2) ^ 2) ≤
      ∑' k : ℕ, (eulerD' s (N + k)).re := by
    have hble : ∀ k : ℕ, -(1 / (4 * (((N + k : ℕ) : ℝ) + 2) ^ 2)) ≤
        (eulerD' s (N + k)).re := fun k => re_eulerD'_ge hs_re (N + k)
    have hbneg : Summable (fun k : ℕ => -(1 / (4 * (((N + k : ℕ) : ℝ) + 2) ^ 2))) :=
      hbtail.neg
    have h := Summable.tsum_le_tsum hble hbneg hre_tail
    rwa [tsum_neg] at h
  have htail_b_le : ∑' k : ℕ, 1 / (4 * (((N + k : ℕ) : ℝ) + 2) ^ 2) ≤
      ∑' n : ℕ, 1 / (4 * ((n : ℝ) + 2) ^ 2) := by
    have hK := summable_inv_sq_add_two.sum_add_tsum_nat_add N
    have htail_eq : (∑' k : ℕ, 1 / (4 * (((N + k : ℕ) : ℝ) + 2) ^ 2)) =
        ∑' k : ℕ, 1 / (4 * (((k + N : ℕ) : ℝ) + 2) ^ 2) := by
      apply tsum_congr
      intro k
      rw [Nat.add_comm]
    have hfin : 0 ≤ ∑ n ∈ Finset.range N, 1 / (4 * ((n : ℝ) + 2) ^ 2) := by
      apply Finset.sum_nonneg
      intro n hn
      positivity
    rw [htail_eq]
    linarith [hK, hfin]
  have htail_ge2 : -(∑' n : ℕ, 1 / (4 * ((n : ℝ) + 2) ^ 2)) ≤
      ∑' k : ℕ, (eulerD' s (N + k)).re := by
    linarith [htail_ge, htail_b_le]
  have hRe_summable : Summable (fun n : ℕ => (eulerD' s n).re) := by
    simpa using Complex.reCLM.summable hsd
  have hsplit := hRe_summable.sum_add_tsum_nat_add N
  have htail_eq2 : (∑' k : ℕ, (eulerD' s (N + k)).re) =
      ∑' k : ℕ, (eulerD' s (k + N)).re := by
    apply tsum_congr
    intro k
    rw [Nat.add_comm]
  have hsum_ge : (1 / 2) * Real.log u - 4 - (∑' n : ℕ, 1 / (4 * ((n : ℝ) + 2) ^ 2)) ≤
      ∑' n : ℕ, (eulerD' s n).re := by
    rw [← hsplit, ← htail_eq2]
    linarith [hsumReD_ge, htail_ge2]
  -- bounds for the two polar terms
  have habs_s : |(s⁻¹).re| ≤ 1 := by
    have h := Complex.abs_re_le_norm s⁻¹
    rw [norm_inv] at h
    have hnorm : u ≤ ‖s‖ := by
      have := Complex.abs_im_le_norm s
      rw [hs_im, abs_of_nonneg (by linarith : (0 : ℝ) ≤ u)] at this
      exact this
    have hinv : 1 / ‖s‖ ≤ 1 / u := one_div_le_one_div_of_le hu0 hnorm
    have h' : |(s⁻¹).re| ≤ 1 / ‖s‖ := by simpa [one_div] using h
    calc
      |(s⁻¹).re| ≤ 1 / ‖s‖ := h'
      _ ≤ 1 / u := hinv
      _ ≤ 1 := by rw [div_le_one hu0]; linarith
  have habs_s1 : |((s + 1)⁻¹).re| ≤ 1 := by
    have h := Complex.abs_re_le_norm (s + 1)⁻¹
    rw [norm_inv] at h
    have him1 : (s + 1).im = u := by simp [s]
    have hnorm : u ≤ ‖s + 1‖ := by
      have := Complex.abs_im_le_norm (s + 1)
      rw [him1, abs_of_nonneg (by linarith : (0 : ℝ) ≤ u)] at this
      exact this
    have hinv : 1 / ‖s + 1‖ ≤ 1 / u := one_div_le_one_div_of_le hu0 hnorm
    have h' : |((s + 1)⁻¹).re| ≤ 1 / ‖s + 1‖ := by simpa [one_div] using h
    calc
      |((s + 1)⁻¹).re| ≤ 1 / ‖s + 1‖ := h'
      _ ≤ 1 / u := hinv
      _ ≤ 1 := by rw [div_le_one hu0]; linarith
  have hneg : -2 ≤ -(s⁻¹).re - ((s + 1)⁻¹).re := by
    have h1 := abs_le.mp habs_s
    have h2 := abs_le.mp habs_s1
    linarith
  have hLre : (eulerL' s).re =
      -(s⁻¹).re - ((s + 1)⁻¹).re + ∑' n : ℕ, (eulerD' s n).re := by
    unfold eulerL'
    rw [add_re, sub_re]
    congr 1
    have := Complex.reCLM.map_tsum hsd
    simpa using this
  calc
    (1 / 2) * Real.log u - (6 + ∑' n : ℕ, 1 / (4 * ((n : ℝ) + 2) ^ 2))
        = -2 + ((1 / 2) * Real.log u - 4 - (∑' n : ℕ, 1 / (4 * ((n : ℝ) + 2) ^ 2))) := by
          ring
    _ ≤ -(s⁻¹).re - ((s + 1)⁻¹).re + ∑' n : ℕ, (eulerD' s n).re := by
          linarith [hneg, hsum_ge]
    _ = (eulerL' s).re := hLre.symm


noncomputable def theta (t : ℝ) : ℝ :=
  t * Real.log Real.pi - 2 * (eulerL ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)).im

lemma hasDerivAt_theta (t : ℝ) :
    HasDerivAt theta (Real.log Real.pi -
      (eulerL' ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)).re) t := by
  have hcast : HasDerivAt (fun t : ℝ => ((t / 2 : ℝ) : ℂ)) (1 / 2 : ℂ) t := by
    have h := (hasDerivAt_id t).div_const 2
    have := HasDerivAt.ofReal_comp h
    simpa using this
  have hmul : HasDerivAt (fun t : ℝ => ((t / 2 : ℝ) : ℂ) * Complex.I)
      ((1 / 2 : ℂ) * Complex.I) t := hcast.mul_const _
  have hadd : HasDerivAt (fun t : ℝ => (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)
      ((1 / 2 : ℂ) * Complex.I) t := hmul.const_add _
  have hre : 0 < ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I).re := by simp
  have hL := hasDerivAt_eulerL hre
  have hcomp : HasDerivAt (fun t : ℝ => eulerL ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I))
      (((1 / 2 : ℂ) * Complex.I) • eulerL' ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)) t := by
    have := HasDerivAt.scomp t hL hadd
    simpa [Function.comp_def] using this
  have him : HasDerivAt (fun t : ℝ => (eulerL ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)).im)
      (((1 / 2 : ℂ) * Complex.I) • eulerL' ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)).im t := by
    have := (Complex.imCLM.hasFDerivAt
      (x := eulerL ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I))).comp_hasDerivAt t hcomp
    simpa [Function.comp_def] using this
  have hval : (((1 / 2 : ℂ) * Complex.I) •
        eulerL' ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)).im =
      (eulerL' ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)).re / 2 := by
    have h1 : ((1 / 2 : ℂ) * Complex.I) •
          eulerL' ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I) =
        ((1 / 2 : ℝ) : ℂ) * (Complex.I *
          eulerL' ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)) := by
      simp [smul_eq_mul]
      ring
    rw [h1, Complex.im_ofReal_mul, Complex.I_mul_im]
    ring
  have hlin : HasDerivAt (fun t : ℝ => t * Real.log Real.pi) (Real.log Real.pi) t := by
    simpa using (hasDerivAt_id t).mul_const (Real.log Real.pi)
  have htheta := hlin.sub (him.const_mul 2)
  have hderiv : Real.log Real.pi -
        2 * (((1 / 2 : ℂ) * Complex.I) •
          eulerL' ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)).im =
      Real.log Real.pi -
        (eulerL' ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)).re := by
    rw [hval]
    ring
  unfold theta
  exact htheta.congr_deriv hderiv


lemma sin_ne_zero_of_re_half {s : ℂ} (hs : s.re = 1 / 2) :
    Complex.sin (Real.pi * s / 2) ≠ 0 := by
  intro h
  rcases Complex.sin_eq_zero_iff.mp h with ⟨k, hk⟩
  rw [mul_comm (k : ℂ) (Real.pi : ℂ)] at hk
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsk : s / 2 = (k : ℂ) := by
    have h2 : (Real.pi : ℂ) * (s / 2) = Real.pi * k := by rw [← hk]; ring
    exact mul_left_cancel₀ hpi h2
  have hre : s.re / 2 = (k : ℝ) := by
    have := congrArg Complex.re hsk
    simpa using this
  rw [hs] at hre
  have hk4 : (k : ℝ) = 1 / 4 := by linarith
  have hm : ((4 * k : ℤ) : ℝ) = 1 := by push_cast; linarith
  have hmz : (4 * k : ℤ) = 1 := by exact_mod_cast hm
  omega

lemma chi_eq_exp {t : ℝ} :
    chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
      Complex.exp (Complex.I *
        ((t * Real.log Real.pi - 2 * (eulerL (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / 2)).im : ℝ) : ℂ)) := by
  set s := (1 / 2 : ℂ) + (t : ℂ) * Complex.I with hsdef
  have hsre : s.re = 1 / 2 := by simp [s]
  have hsin : Complex.sin (Real.pi * s / 2) ≠ 0 := sin_ne_zero_of_re_half hsre
  have hΓpos : 0 < (s / 2).re := by simp [s]
  have hΓ : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hΓpos
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [chi_eq hsin hΓ]
  have hsub : s - 1 / 2 = (t : ℂ) * Complex.I := by simp [s]
  have hπ : (Real.pi : ℂ) ^ (s - 1 / 2 : ℂ) =
      Complex.exp ((Real.log Real.pi : ℂ) * ((t : ℂ) * Complex.I)) := by
    rw [Complex.cpow_def_of_ne_zero hpi, ← Complex.ofReal_log Real.pi_pos.le, hsub]
  have hexp := exp_eulerL hΓpos
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ _
  have hconjhalf : (1 - s) / 2 = (starRingEnd ℂ) (s / 2) := by
    apply Complex.ext_iff.mpr
    constructor
    · simp [s, h2]
      norm_num
    · simp [s, h2]
  have hΓconj : Complex.Gamma ((1 - s) / 2) = (starRingEnd ℂ) (Complex.Gamma (s / 2)) := by
    rw [hconjhalf, Complex.Gamma_conj]
  have hratio : Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2) =
      Complex.exp ((starRingEnd ℂ) (eulerL (s / 2)) - eulerL (s / 2)) := by
    rw [hΓconj, ← hexp, ← Complex.exp_conj, ← Complex.exp_sub]
  rw [hπ, mul_div_assoc, hratio, ← Complex.exp_add]
  congr 1
  have him : (starRingEnd ℂ) (eulerL (s / 2)) - eulerL (s / 2) =
      -((2 * (eulerL (s / 2)).im : ℝ) : ℂ) * Complex.I := by
    have h := Complex.sub_conj (eulerL (s / 2))
    calc
      (starRingEnd ℂ) (eulerL (s / 2)) - eulerL (s / 2)
          = -(eulerL (s / 2) - (starRingEnd ℂ) (eulerL (s / 2))) := by ring
      _ = -((2 * (eulerL (s / 2)).im : ℝ) : ℂ) * Complex.I := by rw [h]; ring
  rw [him]
  push_cast
  ring


lemma half_eq {t : ℝ} :
    ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / 2 =
      (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext_iff.mpr
  constructor
  · simp
    norm_num
  · simp

lemma theta_eq (t : ℝ) :
    theta t = t * Real.log Real.pi -
      2 * (eulerL (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / 2)).im := by
  unfold theta
  rw [half_eq]

lemma chi_eq_exp_theta {t : ℝ} :
    chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
      Complex.exp (Complex.I * (theta t : ℂ)) := by
  rw [chi_eq_exp, theta_eq]


noncomputable def Ncf (t : ℝ) : ℂ :=
  1 - (2 : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1)

noncomputable def Fphase (t : ℝ) : ℝ :=
  2 * (Complex.log (Ncf t)).im

lemma Ncf_re_pos {t : ℝ} : 0 < (Ncf t).re := by
  have hnorm : ‖(2 : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1)‖ =
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    congr 1
    simp
    norm_num
  have hlt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hre : (Ncf t).re = 1 - ((2 : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1)).re := by
    simp [Ncf]
  have hrele : ((2 : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1)).re ≤
      ‖(2 : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1)‖ := Complex.re_le_norm _
  rw [hnorm] at hrele
  rw [hre]
  linarith

lemma conj_Ncf {t : ℝ} :
    (starRingEnd ℂ) (Ncf t) =
      1 - (2 : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
  have harg : (2 : ℂ).arg ≠ Real.pi := by
    have h2r : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2r, Complex.arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact ne_of_lt Real.pi_pos
  have h := Complex.cpow_conj 2 (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1) harg
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ _
  rw [h2] at h
  have hs : (starRingEnd ℂ) (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1) =
      -((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
    apply Complex.ext_iff.mpr
    constructor
    · simp
      norm_num
    · simp
  unfold Ncf
  rw [map_sub, map_one, ← h, hs]

lemma fraction_eq_Ncf_div_conj {t : ℝ} :
    ((2 : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) -
        (2 : ℂ) ^ (2 * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1)) /
      ((2 : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1) =
        Ncf t / (starRingEnd ℂ) (Ncf t) := by
  set s := (1 / 2 : ℂ) + (t : ℂ) * Complex.I with hsdef
  have h2s : (2 : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have hnum : (2 : ℂ) ^ s - (2 : ℂ) ^ (2 * s - 1) = (2 : ℂ) ^ s * Ncf t := by
    unfold Ncf
    rw [← hsdef, mul_sub, mul_one, ← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
    congr 1
    ring
  have hden : (2 : ℂ) ^ s - 1 = (2 : ℂ) ^ s * (starRingEnd ℂ) (Ncf t) := by
    rw [conj_Ncf, ← hsdef, mul_sub, mul_one,
      ← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
    congr 1
    have hzero : s + -s = 0 := by ring
    rw [hzero, Complex.cpow_zero]
  rw [hnum, hden, mul_div_mul_left _ _ h2s]

lemma Ncf_div_conj_eq_exp {t : ℝ} :
    Ncf t / (starRingEnd ℂ) (Ncf t) =
      Complex.exp (Complex.I * (Fphase t : ℂ)) := by
  have hpos := Ncf_re_pos (t := t)
  have hne : Ncf t ≠ 0 := ne_zero_of_re_pos hpos
  have hcne : (starRingEnd ℂ) (Ncf t) ≠ 0 := by
    intro h
    apply hne
    have := congrArg (starRingEnd ℂ) h
    simpa using this
  have harg : (Ncf t).arg ≠ Real.pi := by
    intro h
    have := (Complex.arg_eq_pi_iff.mp h).1
    linarith [hpos]
  have hlogconj : Complex.log ((starRingEnd ℂ) (Ncf t)) =
      (starRingEnd ℂ) (Complex.log (Ncf t)) := Complex.log_conj (Ncf t) harg
  have hN : Ncf t = Complex.exp (Complex.log (Ncf t)) := (Complex.exp_log hne).symm
  have hcN : (starRingEnd ℂ) (Ncf t) =
      Complex.exp (Complex.log ((starRingEnd ℂ) (Ncf t))) := (Complex.exp_log hcne).symm
  calc
    Ncf t / (starRingEnd ℂ) (Ncf t)
        = Complex.exp (Complex.log (Ncf t)) /
            Complex.exp (Complex.log ((starRingEnd ℂ) (Ncf t))) := by rw [← hN, ← hcN]
    _ = Complex.exp (Complex.log (Ncf t) - Complex.log ((starRingEnd ℂ) (Ncf t))) := by
          rw [← Complex.exp_sub]
    _ = Complex.exp (Complex.log (Ncf t) - (starRingEnd ℂ) (Complex.log (Ncf t))) := by
          rw [hlogconj]
    _ = Complex.exp (Complex.I * (Fphase t : ℂ)) := by
          congr 1
          unfold Fphase
          have h := Complex.sub_conj (Complex.log (Ncf t))
          rw [h]
          push_cast
          ring

lemma fraction_eq_exp {t : ℝ} :
    ((2 : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) -
        (2 : ℂ) ^ (2 * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1)) /
      ((2 : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1) =
        Complex.exp (Complex.I * (Fphase t : ℂ)) := by
  rw [fraction_eq_Ncf_div_conj, Ncf_div_conj_eq_exp]

lemma abs_Fphase_le {t : ℝ} : |Fphase t| ≤ 2 * Real.pi := by
  unfold Fphase
  have h1 := Complex.neg_pi_lt_log_im (Ncf t)
  have h2 := Complex.log_im_le_pi (Ncf t)
  rw [abs_le]
  constructor <;> linarith


lemma theta_tendsto_atBot : Tendsto theta atTop atBot := by
  set C := 6 + ∑' n : ℕ, 1 / (4 * ((n : ℝ) + 2) ^ 2) with hCdef
  set T := max 8 (2 * Real.exp (2 * (Real.log Real.pi + C + 1))) with hTdef
  have hT8 : 8 ≤ T := le_max_left _ _
  have hTexp : 2 * Real.exp (2 * (Real.log Real.pi + C + 1)) ≤ T := le_max_right _ _
  have hderiv_le : ∀ t : ℝ, T ≤ t → deriv theta t ≤ -1 := by
    intro t htT
    have ht8 : 8 ≤ t := hT8.trans htT
    have hu : 4 ≤ t / 2 := by linarith
    have hbound := re_eulerL'_lower hu
    have hder : deriv theta t = Real.log Real.pi -
        (eulerL' ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)).re :=
      (hasDerivAt_theta t).deriv
    have hlog : 2 * (Real.log Real.pi + C + 1) ≤ Real.log (t / 2) := by
      have hpos : 0 < Real.exp (2 * (Real.log Real.pi + C + 1)) := Real.exp_pos _
      have h1 : Real.exp (2 * (Real.log Real.pi + C + 1)) ≤ t / 2 := by
        have := hTexp.trans htT
        linarith
      have := Real.log_le_log hpos h1
      rwa [Real.log_exp] at this
    rw [hder]
    linarith [hbound, hlog]
  have hdiff : Differentiable ℝ theta := fun x => (hasDerivAt_theta x).differentiableAt
  have htheta_le : ∀ t ≥ T, theta t ≤ theta T - (t - T) := by
    intro t ht
    have hconv : Convex ℝ (Set.Ici T) := convex_Ici T
    have hle : ∀ x ∈ interior (Set.Ici T), deriv theta x ≤ -1 := by
      intro x hx
      rw [interior_Ici] at hx
      exact hderiv_le x (le_of_lt hx)
    have h := hconv.image_sub_le_mul_sub_of_deriv_le hdiff.continuous.continuousOn
      hdiff.differentiableOn hle T (le_refl T) t ht ht
    linarith [h]
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [eventually_atTop.mpr ⟨max T (theta T - b + T), fun t ht => ht⟩] with t ht
  have hT : T ≤ t := le_trans (le_max_left _ _) ht
  have hbig : theta T - b + T ≤ t := le_trans (le_max_right _ _) ht
  have := htheta_le t hT
  linarith

noncomputable def Gphase (t : ℝ) : ℝ :=
  theta t - Fphase t - Real.pi

lemma Gphase_tendsto_atBot : Tendsto Gphase atTop atBot := by
  have hGle : ∀ t : ℝ, Gphase t ≤ theta t + Real.pi := by
    intro t
    have h := (abs_le.mp (abs_Fphase_le (t := t))).1
    unfold Gphase
    linarith
  have hthetaπ : Tendsto (fun t : ℝ => theta t + Real.pi) atTop atBot :=
    tendsto_atBot_add_const_right atTop Real.pi theta_tendsto_atBot
  exact tendsto_atBot_mono hGle hthetaπ

lemma eq_iff_Gphase {t : ℝ} :
    chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) +
        ((2 : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) -
            (2 : ℂ) ^ (2 * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1)) /
          ((2 : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1) = 0 ↔
      ∃ k : ℤ, Gphase t = (k : ℝ) * (2 * Real.pi) := by
  have hneg : -Complex.exp (Complex.I * (Fphase t : ℂ)) =
      Complex.exp (Complex.I * ((Fphase t + Real.pi : ℝ) : ℂ)) := by
    calc
      -Complex.exp (Complex.I * (Fphase t : ℂ))
          = Complex.exp (Real.pi * Complex.I) * Complex.exp (Complex.I * (Fphase t : ℂ)) := by
            rw [Complex.exp_pi_mul_I]; ring
      _ = Complex.exp (Real.pi * Complex.I + Complex.I * (Fphase t : ℂ)) := by
            rw [← Complex.exp_add]
      _ = Complex.exp (Complex.I * ((Fphase t + Real.pi : ℝ) : ℂ)) := by
            congr 1
            push_cast
            ring
  constructor
  · intro h
    have hchi : chi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
        -(((2 : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) -
            (2 : ℂ) ^ (2 * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1)) /
          ((2 : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1)) :=
      eq_neg_of_add_eq_zero_left h
    rw [chi_eq_exp_theta, fraction_eq_exp, hneg] at hchi
    rcases Complex.exp_eq_exp_iff_exists_int.mp hchi with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hk2 : Complex.I * (theta t : ℂ) =
        Complex.I * ((Fphase t + Real.pi + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      rw [hk]
      push_cast
      ring
    have hcancel := mul_left_cancel₀ hI hk2
    have hre : theta t = Fphase t + Real.pi + (k : ℝ) * (2 * Real.pi) := by
      exact_mod_cast hcancel
    unfold Gphase
    linarith [hre]
  · intro ⟨k, hk⟩
    rw [chi_eq_exp_theta, fraction_eq_exp]
    have hEq : Complex.exp (Complex.I * (theta t : ℂ)) =
        Complex.exp (Complex.I * ((Fphase t + Real.pi : ℝ) : ℂ)) := by
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      refine ⟨k, ?_⟩
      have hG : theta t = Fphase t + Real.pi + (k : ℝ) * (2 * Real.pi) := by
        unfold Gphase at hk
        linarith [hk]
      rw [hG]
      push_cast
      ring
    rw [hEq, ← hneg]
    exact neg_add_cancel _


lemma continuous_Gphase : Continuous Gphase := by
  have hdiff : Differentiable ℝ theta := fun x => (hasDerivAt_theta x).differentiableAt
  have hcast : Continuous (fun t : ℝ => (t : ℂ)) := continuous_ofReal
  have hmul : Continuous (fun t : ℝ => (t : ℂ) * Complex.I) := hcast.mul continuous_const
  have hadd : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add hmul
  have hsub : Continuous (fun t : ℝ => ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1) :=
    hadd.sub continuous_const
  have hslit2 : ∀ _a : ℝ, (2 : ℂ) ∈ Complex.slitPlane := fun _ =>
    Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  have hNcf : Continuous Ncf := by
    unfold Ncf
    exact continuous_const.sub (Continuous.cpow continuous_const hsub hslit2)
  have hslitN : ∀ t : ℝ, Ncf t ∈ Complex.slitPlane := fun t =>
    Complex.mem_slitPlane_iff.mpr (Or.inl (Ncf_re_pos (t := t)))
  have hF : Continuous Fphase := by
    unfold Fphase
    exact (Complex.continuous_im.comp (hNcf.clog hslitN)).const_mul 2
  exact (hdiff.continuous.sub hF).sub continuous_const

lemma exists_Gphase_eq {b : ℝ} (hb : b ≤ Gphase 0) : ∃ t : ℝ, Gphase t = b := by
  have hev := tendsto_atBot.mp Gphase_tendsto_atBot b
  rcases eventually_atTop.mp hev with ⟨T0, hT0⟩
  set T := max 0 T0 with hTdef
  have hT : T0 ≤ T := le_max_right _ _
  have hTnonneg : 0 ≤ T := le_max_left _ _
  have hGT : Gphase T ≤ b := hT0 T hT
  have hmem := intermediate_value_Icc' hTnonneg continuous_Gphase.continuousOn ⟨hGT, hb⟩
  rcases hmem with ⟨t, _htIcc, htb⟩
  exact ⟨t, htb⟩


lemma zeros_infinite :
    Set.Infinite {s : ℂ | s.re = 1 / 2 ∧
      chi s + (Complex.cpow 2 s - Complex.cpow 2 (2 * s - 1)) /
        (Complex.cpow 2 s - 1) = 0} := by
  have h2π : 0 < 2 * Real.pi := by positivity
  set G0 := Gphase 0 with hG0def
  set k0 : ℤ := ⌊G0 / (2 * Real.pi)⌋ with hk0def
  have hk0 : (k0 : ℝ) ≤ G0 / (2 * Real.pi) := Int.floor_le _
  have hbound : ∀ n : ℕ, ((k0 - n : ℤ) : ℝ) * (2 * Real.pi) ≤ G0 := by
    intro n
    have hk : ((k0 - n : ℤ) : ℝ) ≤ (k0 : ℝ) := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) := by positivity
      push_cast
      linarith
    have hle := hk.trans hk0
    have hmul := mul_le_mul_of_nonneg_right hle h2π.le
    rwa [div_mul_cancel₀ _ (ne_of_gt h2π)] at hmul
  have hex : ∀ n : ℕ, ∃ t : ℝ, Gphase t = ((k0 - n : ℤ) : ℝ) * (2 * Real.pi) :=
    fun n => exists_Gphase_eq (hbound n)
  set tf : ℕ → ℝ := fun n => Classical.choose (hex n) with htfdef
  have htf : ∀ n : ℕ, Gphase (tf n) = ((k0 - n : ℤ) : ℝ) * (2 * Real.pi) :=
    fun n => Classical.choose_spec (hex n)
  have htf_inj : Function.Injective tf := by
    intro n m h
    have hG : Gphase (tf n) = Gphase (tf m) := by rw [h]
    rw [htf n, htf m] at hG
    have hkm : ((k0 - n : ℤ) : ℝ) = ((k0 - m : ℤ) : ℝ) :=
      mul_right_cancel₀ (ne_of_gt h2π) hG
    have hkz : (k0 - n : ℤ) = (k0 - m : ℤ) := by exact_mod_cast hkm
    have hnz : (n : ℤ) = (m : ℤ) := by linarith
    exact_mod_cast hnz
  apply Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => (1 / 2 : ℂ) + (tf n : ℂ) * Complex.I)
  · intro n m h
    have him : tf n = tf m := by
      have := congrArg Complex.im h
      simpa using this
    exact htf_inj him
  · intro n
    constructor
    · simp
    · apply (eq_iff_Gphase (t := tf n)).mpr
      exact ⟨k0 - n, htf n⟩

end Src.S_mo_209033

theorem Task.claim_holds : Src.S_mo_209033.Claim :=
  Src.S_mo_209033.zeros_infinite

namespace Src.S_mo_209033.Bridge

lemma mem_iff (s : ℂ) :
    (s.re = 1 / 2 ∧
      (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2) *
          Complex.Gamma (1 - s) +
        ((2 : ℂ) ^ s - (2 : ℂ) ^ (2 * s - 1)) / ((2 : ℂ) ^ s - 1) = 0) ↔
    (s.re = 1 / 2 ∧
      Src.S_mo_209033.chi s + (Complex.cpow 2 s - Complex.cpow 2 (2 * s - 1)) /
        (Complex.cpow 2 s - 1) = 0) := Iff.rfl

end Src.S_mo_209033.Bridge

theorem OMA.solution : type_of% @OMA.S_mo_209033.main := by
  have h := Task.claim_holds
  unfold Src.S_mo_209033.Claim at h
  convert h using 1
  ext s
  exact Src.S_mo_209033.Bridge.mem_iff s
