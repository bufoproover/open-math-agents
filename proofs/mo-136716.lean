import OMAStatements.S_mo_136716

/-!
# geometric inequality

Source: https://mathoverflow.net/questions/136716
Credit: @tbarton16

Let `n` be a positive integer, and let `A₁, …, Aₙ` be points on the unit
circle centered at `O`. Suppose that the sum of the displacement vectors
from `O` to the points is zero. Let `AᵢAⱼ` denote Euclidean distance.
Define `S₁` as `1/n` times the sum of `A₁Aⱼ` over `2 ≤ j ≤ n`, and `S*`
as `1/n²` times the sum of `AᵢAⱼ` over `1 ≤ i < j ≤ n`.
The conjectured inequality is `S₁ + S* ≤ 2`; the source notes that a
smaller bound may be possible.

The center `O` is translated to the origin. Index `k` in `Fin n`
represents `Aₖ₊₁`, so the first sum excludes index `0`. The second sum
counts each pair of indices with `i < j` once. The points need not be
distinct, and empty sums are zero.
-/

namespace Src.S_mo_136716

def Claim : Prop :=
    ∀ (n : ℕ) (hn : 0 < n) (A : Fin n → EuclideanSpace ℝ (Fin 2))
      (hunit : ∀ i, ‖A i‖ = 1) (hsum : Finset.sum Finset.univ A = 0),
      let a₁ : Fin n := ⟨0, hn⟩
      let S₁ : ℝ :=
        (1 / (n : ℝ)) *
          Finset.sum (Finset.univ.erase a₁) (fun j => dist (A a₁) (A j))
      let Sstar : ℝ :=
        (1 / (n : ℝ) ^ 2) *
          Finset.sum
            ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2))
            (fun p => dist (A p.1) (A p.2))
      S₁ + Sstar ≤ 2 

end Src.S_mo_136716

namespace Task

lemma scalar_H {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < 5 / 4 - (7 / 3) * (1 / Real.pi) - 2 * s +
      (3 / 2 + (32 / 15) * (1 / Real.pi)) * s ^ 2 - (32 / 15) * (1 / Real.pi) * s ^ 4 := by
  set r : ℝ := 1 / Real.pi
  have hrpos : 0 < r := by
    exact one_div_pos.mpr Real.pi_pos
  have hrR : r < 2000 / 6283 := by
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpos : (0 : ℝ) < 3.1415 := by norm_num
    have h := one_div_lt_one_div_of_lt hpos hpi
    have heq : (1 : ℝ) / 3.1415 = 2000 / 6283 := by norm_num
    rw [heq] at h
    exact h
  -- abbreviations
  set C0 : ℝ := 5 / 4 - (7 / 3) * r
  set C2 : ℝ := 3 / 2 + (32 / 15) * r
  set C4 : ℝ := -(32 / 15) * r
  have hC4 : C4 < 0 := by
    dsimp [C4]
    nlinarith [hrpos]
  -- tangent point
  set a : ℝ := 29 / 50
  -- q bound
  have hq : s ^ 2 + 2 * a * s + 3 * a ^ 2 ≤ 1 + 2 * a + 3 * a ^ 2 := by
    have hfac : (1 + 2 * a + 3 * a ^ 2) - (s ^ 2 + 2 * a * s + 3 * a ^ 2) =
        (1 - s) * (1 + s + 2 * a) := by ring
    have hnon : 0 ≤ (1 - s) * (1 + s + 2 * a) := by
      apply mul_nonneg (by linarith) (by dsimp [a]; nlinarith)
    linarith [hfac, hnon]
  -- Q bound
  have hQ : 0 < C2 + C4 * (1 + 2 * a + 3 * a ^ 2) := by
    have hform : C2 + C4 * (1 + 2 * a + 3 * a ^ 2) = 3 / 2 - (43384 / 9375) * r := by
      dsimp [C2, C4, a]
      ring
    have hRpos : 0 < 2000 / 6283 - r := sub_pos.mpr hrR
    have hbound : (0 : ℝ) < 3 / 2 - (43384 / 9375) * (2000 / 6283) := by norm_num
    have hcoeff : 0 < (43384 / 9375 : ℝ) := by norm_num
    have hmul := mul_pos hcoeff hRpos
    have hMval : 3 / 2 - (43384 / 9375) * r =
        (3 / 2 - (43384 / 9375) * (2000 / 6283)) + (43384 / 9375) * (2000 / 6283 - r) := by ring
    rw [hform, hMval]
    exact add_pos hbound hmul
  -- remainder coefficient nonneg
  have hQs : 0 ≤ C2 + C4 * (s ^ 2 + 2 * a * s + 3 * a ^ 2) := by
    have hmul : C4 * (1 + 2 * a + 3 * a ^ 2) ≤ C4 * (s ^ 2 + 2 * a * s + 3 * a ^ 2) := by
      exact mul_le_mul_of_nonpos_left hq hC4.le
    linarith [hQ]
  -- tangent derivative negative
  have hHp : -2 + 2 * C2 * a + 4 * C4 * a ^ 3 < 0 := by
    have hform : -2 + 2 * C2 * a + 4 * C4 * a ^ 3 = -13 / 50 + (189776 / 234375) * r := by
      dsimp [C2, C4, a]
      ring
    have hRpos : 0 < 2000 / 6283 - r := sub_pos.mpr hrR
    have hbound : (-13 / 50 + (189776 / 234375) * (2000 / 6283) : ℝ) < 0 := by norm_num
    have hcoeff : 0 < (189776 / 234375 : ℝ) := by norm_num
    have hmul := mul_pos hcoeff hRpos
    have hMval : -13 / 50 + (189776 / 234375) * r =
        (-13 / 50 + (189776 / 234375) * (2000 / 6283)) - (189776 / 234375) * (2000 / 6283 - r) := by ring
    rw [hform, hMval]
    exact sub_neg_of_lt (lt_trans hbound hmul)
  -- tangent lower bound M positive
  have hM : 0 < (C0 - 2 * a + C2 * a ^ 2 + C4 * a ^ 4) +
      (-2 + 2 * C2 * a + 4 * C4 * a ^ 3) * (1 - a) := by
    have hform : (C0 - 2 * a + C2 * a ^ 2 + C4 * a ^ 4) +
        (-2 + 2 * C2 * a + 4 * C4 * a ^ 3) * (1 - a) =
        2427 / 5000 - (8888789 / 5859375) * r := by
      dsimp [C0, C2, C4, a]
      ring
    have hRpos : 0 < 2000 / 6283 - r := sub_pos.mpr hrR
    have hbound : (0 : ℝ) < 2427 / 5000 - (8888789 / 5859375) * (2000 / 6283) := by norm_num
    have hcoeff : 0 < (8888789 / 5859375 : ℝ) := by norm_num
    have hmul := mul_pos hcoeff hRpos
    have hMval : 2427 / 5000 - (8888789 / 5859375) * r =
        (2427 / 5000 - (8888789 / 5859375) * (2000 / 6283)) + (8888789 / 5859375) * (2000 / 6283 - r) := by ring
    rw [hform, hMval]
    exact add_pos hbound hmul
  -- Taylor identity
  have hTaylor :
      (C0 - 2 * s + C2 * s ^ 2 + C4 * s ^ 4) =
        (C0 - 2 * a + C2 * a ^ 2 + C4 * a ^ 4) +
          (-2 + 2 * C2 * a + 4 * C4 * a ^ 3) * (s - a) +
          (s - a) ^ 2 * (C2 + C4 * (s ^ 2 + 2 * a * s + 3 * a ^ 2)) := by
    dsimp [C0, C2, C4]
    ring
  -- remainder nonneg
  have hrem : 0 ≤ (s - a) ^ 2 * (C2 + C4 * (s ^ 2 + 2 * a * s + 3 * a ^ 2)) := by
    exact mul_nonneg (sq_nonneg _) hQs
  -- tangent comparison since derivative negative and s ≤ 1
  have htan : (-2 + 2 * C2 * a + 4 * C4 * a ^ 3) * (1 - a) ≤
      (-2 + 2 * C2 * a + 4 * C4 * a ^ 3) * (s - a) := by
    apply mul_le_mul_of_nonpos_left _ hHp.le
    linarith
  -- combine
  have hge : C0 - 2 * a + C2 * a ^ 2 + C4 * a ^ 4 +
      (-2 + 2 * C2 * a + 4 * C4 * a ^ 3) * (1 - a) ≤
      C0 - 2 * s + C2 * s ^ 2 + C4 * s ^ 4 := by
    linarith [hTaylor, hrem, htan]
  -- goal is exactly H with r unfolded
  dsimp [C0, C2, C4] at hge ⊢
  linarith [hge, hM]

open AddCircle
open scoped ComplexConjugate

noncomputable def Kfun : C(AddCircle (1:ℝ), ℂ) :=
  ContinuousMap.mk (AddCircle.liftIco 1 0 (fun t => ((2*Real.sin (Real.pi*t):ℝ):ℂ))) (by
    apply liftIco_zero_continuous
    · simp [Real.sin_pi]
    · fun_prop)
lemma Kfun_coe (d : ℝ) :
    Kfun ((d : AddCircle (1:ℝ))) = ((2 * |Real.sin (Real.pi * d)| : ℝ) : ℂ) := by
  have ht : Kfun ((d : AddCircle (1:ℝ))) =
      ((2 * Real.sin (Real.pi * toIcoMod one_pos 0 d) : ℝ) : ℂ) := by
    simp [Kfun, liftIco, equivIco]
  rw [ht]
  have hmem := toIcoMod_mem_Ico one_pos 0 d
  have hsin : 0 ≤ Real.sin (Real.pi * toIcoMod one_pos 0 d) := by
    apply Real.sin_nonneg_of_mem_Icc
    constructor
    · exact mul_nonneg Real.pi_nonneg hmem.1
    · have hlt : toIcoMod one_pos 0 d < 1 := by simpa using hmem.2
      have hle : Real.pi * toIcoMod one_pos 0 d ≤ Real.pi * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt hlt) Real.pi_nonneg
      simpa using hle
  have hsub := toIcoMod_sub_self one_pos 0 d
  -- hsub : toIcoMod ... - d = -toIcoDiv ... • 1
  set k := toIcoDiv one_pos 0 d
  have htd : toIcoMod one_pos 0 d = d - k := by
    have hsub2 : toIcoMod one_pos 0 d - d = -(k : ℝ) := by
      simpa [k, zsmul_one] using hsub
    linarith
  have hper : Real.sin (Real.pi * toIcoMod one_pos 0 d) =
      (-1) ^ k * Real.sin (Real.pi * d) := by
    rw [htd]
    have heq : Real.pi * (d - k) = Real.pi * d - k * Real.pi := by ring
    rw [heq]
    exact Real.sin_sub_int_mul_pi _ _
  have habs : |Real.sin (Real.pi * toIcoMod one_pos 0 d)| =
      |Real.sin (Real.pi * d)| := by
    rw [hper, abs_mul]
    simp
  have hreal : 2 * Real.sin (Real.pi * toIcoMod one_pos 0 d) =
      2 * |Real.sin (Real.pi * d)| := by
    rw [← abs_of_nonneg hsin, habs]
  exact congrArg _ hreal



lemma fourierCoeffOn_sin {hab : (0:ℝ) < 0 + 1} {m : ℤ} (hm : m ≠ 0) :
    fourierCoeffOn hab (fun t => ((2 * Real.sin (Real.pi * t) : ℝ) : ℂ)) m =
      (((-4 / (Real.pi * (4 * (m : ℝ) ^ 2 - 1))) : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun t => ((2 * Real.sin (Real.pi * t) : ℝ) : ℂ)
  let f' : ℝ → ℂ := fun t => ((2 * Real.pi * Real.cos (Real.pi * t) : ℝ) : ℂ)
  let f'' : ℝ → ℂ := fun t => ((-2 * Real.pi ^ 2 * Real.sin (Real.pi * t) : ℝ) : ℂ)
  show fourierCoeffOn hab f m = _
  have hfcont : ContinuousOn f (Set.uIcc 0 (0 + 1)) := by
    exact (by fun_prop : Continuous f).continuousOn
  have hder : ∀ x ∈ Set.Ioo (min 0 (0 + 1)) (max 0 (0 + 1)), HasDerivAt f (f' x) x := by
    intro x hx
    have hr : HasDerivAt (fun y : ℝ => 2 * Real.sin (Real.pi * y)) (2 * Real.pi * Real.cos (Real.pi * x)) x := by
      have h := ((hasDerivAt_id x).const_mul Real.pi).sin
      have h2 := h.const_mul 2
      simpa [mul_assoc, mul_comm, mul_left_comm] using h2
    exact hr.ofReal_comp
  have hf'int : IntervalIntegrable f' MeasureTheory.volume 0 (0 + 1) := by
    exact (by fun_prop : Continuous f').intervalIntegrable 0 (0 + 1)
  have h1 := fourierCoeffOn_of_hasDerivAt_Ioo hab hm hfcont hder hf'int
  -- simplify boundary values
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 0 := by simp [f, Real.sin_pi]
  have hfourier : fourier (-m) ((0:ℝ) : AddCircle (1:ℝ)) = 1 := by simp
  simp only [hf0, hf1, hfourier, sub_zero, zero_sub, mul_zero, one_mul, Complex.ofReal_one, Complex.ofReal_zero] at h1
  -- h1 : c = 1 / (-2π I m) * (- coeff f' m)
  have hf'cont : ContinuousOn f' (Set.uIcc 0 (0 + 1)) := (by fun_prop : Continuous f').continuousOn
  have hder' : ∀ x ∈ Set.Ioo (min 0 (0 + 1)) (max 0 (0 + 1)), HasDerivAt f' (f'' x) x := by
    intro x hx
    have hr : HasDerivAt (fun y : ℝ => 2 * Real.pi * Real.cos (Real.pi * y)) (-2 * Real.pi ^ 2 * Real.sin (Real.pi * x)) x := by
      have h0 := ((hasDerivAt_id x).const_mul Real.pi).cos.const_mul (2 * Real.pi)
      have hval : (2 * Real.pi) * (-Real.sin (Real.pi * x) * (Real.pi * 1)) =
          -2 * Real.pi ^ 2 * Real.sin (Real.pi * x) := by ring
      dsimp at h0
      rwa [hval] at h0
    exact hr.ofReal_comp
  have hf''int : IntervalIntegrable f'' MeasureTheory.volume 0 (0 + 1) := by
    exact (by fun_prop : Continuous f'').intervalIntegrable 0 (0 + 1)
  have h2 := fourierCoeffOn_of_hasDerivAt_Ioo hab hm hf'cont hder' hf''int
  have hf'0 : f' 0 = ((2 * Real.pi : ℝ) : ℂ) := by simp [f']
  have hf'1 : f' 1 = ((-2 * Real.pi : ℝ) : ℂ) := by simp [f', Real.cos_pi]
  simp only [hf'0, hf'1, hfourier, one_mul, sub_zero, Complex.ofReal_one, Complex.ofReal_zero, ← Complex.ofReal_sub] at h2
  -- f'' = -π² f pointwise
  have hff : f'' = fun t => -((Real.pi : ℂ) ^ 2) * f t := by
    funext t
    simp [f'', f]
    ring
  have hcoeff'' : fourierCoeffOn hab f'' m =
      -((Real.pi : ℂ) ^ 2) * fourierCoeffOn hab f m := by
    rw [hff]
    exact fourierCoeffOn.const_mul _ _ _ _
  rw [hcoeff''] at h2
  have h1' := h1
  rw [h2] at h1'
  norm_num at h1'
  simp only [hf1, hf'1, hfourier, mul_zero, sub_zero, zero_sub, one_mul,
    Complex.ofReal_zero] at h1'
  push_cast at h1'
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp at h1'

  ring_nf at h1'
  rw [hI2] at h1'
  have hlin : (Real.pi : ℂ) * (4 * (m : ℂ) ^ 2 - 1) * fourierCoeffOn hab f m = -4 := by
    ring_nf at h1' ⊢
    linear_combination h1'
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hden : (Real.pi : ℂ) * (4 * (m : ℂ) ^ 2 - 1) ≠ 0 := by
    apply mul_ne_zero hpiC
    intro h
    have hreal : (4 * (m : ℝ) ^ 2 - 1) = 0 := by exact_mod_cast h
    have h1m : (1:ℝ) ≤ (m:ℝ) ^ 2 := by
      have ha := Int.one_le_abs hm
      have ha' : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast ha
      nlinarith [abs_nonneg (m:ℝ), sq_abs (m:ℝ)]
    linarith
  have hcast : (((-4 / (Real.pi * (4 * (m : ℝ) ^ 2 - 1))) : ℝ) : ℂ) =
      -4 / ((Real.pi : ℂ) * (4 * (m : ℂ) ^ 2 - 1)) := by
    push_cast
    ring
  rw [hcast]
  apply (eq_div_iff hden).mpr
  rw [mul_comm]
  exact hlin


lemma coeff_zero :
    fourierCoeff (T := 1) (f := Kfun) 0 =
      (((-4 / (Real.pi * (4 * ((0:ℤ):ℝ) ^ 2 - 1))) : ℝ) : ℂ) := by
  have hK : (Kfun : AddCircle (1:ℝ) → ℂ) =
      AddCircle.liftIco 1 0 (fun t => ((2 * Real.sin (Real.pi * t) : ℝ) : ℂ)) := rfl
  rw [hK, fourierCoeff_liftIco_eq]
  rw [fourierCoeffOn_eq_integral]
  have hint : ∫ x in (0:ℝ)..1, 2 * Real.sin (Real.pi * x) = 4 / Real.pi := by
    let f : ℝ → ℝ := fun x => -(2 / Real.pi) * Real.cos (Real.pi * x)
    have hd : ∀ x : ℝ, HasDerivAt f (2 * Real.sin (Real.pi * x)) x := by
      intro x
      have hcos : HasDerivAt (fun y : ℝ => Real.cos (Real.pi * y)) (-Real.pi * Real.sin (Real.pi * x)) x := by
        have h := ((hasDerivAt_id x).const_mul Real.pi).cos
        simpa [mul_comm] using h
      have hc := hcos.const_mul (-(2 / Real.pi))
      have hval : -(2 / Real.pi) * (-Real.pi * Real.sin (Real.pi * x)) = 2 * Real.sin (Real.pi * x) := by
        field_simp [Real.pi_ne_zero]
      rwa [hval] at hc
    have hderiv : deriv f = fun x => 2 * Real.sin (Real.pi * x) := funext fun x => (hd x).deriv
    have hcont : ContinuousOn (fun x => 2 * Real.sin (Real.pi * x)) (Set.uIcc 0 1) := by fun_prop
    have := intervalIntegral.integral_deriv_eq_sub' f hderiv (fun x _ => (hd x).differentiableAt) hcont
    rw [this]
    simp [f, Real.cos_pi]
    ring
  rw [show (0:ℝ) + 1 - 0 = 1 by norm_num, show (0:ℝ) + 1 = 1 by norm_num, one_div_one, one_smul]
  simp only [neg_zero, fourier_zero, one_smul]
  rw [intervalIntegral.integral_ofReal, hint]
  congr 1
  norm_num


lemma fourierCoeff_Kfun (m : ℤ) :
    fourierCoeff (T := 1) (f := Kfun) m =
      (((-4 / (Real.pi * (4 * (m : ℝ) ^ 2 - 1))) : ℝ) : ℂ) := by
  by_cases hm : m = 0
  · subst hm
    exact coeff_zero
  · have hK : (Kfun : AddCircle (1:ℝ) → ℂ) =
        AddCircle.liftIco 1 0 (fun t => ((2 * Real.sin (Real.pi * t) : ℝ) : ℂ)) := rfl
    rw [hK, fourierCoeff_liftIco_eq]
    exact fourierCoeffOn_sin hm


lemma summable_fourierCoeff_Kfun :
    Summable (fourierCoeff (T := 1) (f := Kfun)) := by
  have hbound : ∀ m : ℤ, m ≠ 0 →
      ‖fourierCoeff (T := 1) (f := Kfun) m‖ ≤
        (4 / (3 * Real.pi)) * (1 / (m : ℝ) ^ 2) := by
    intro m hm
    rw [fourierCoeff_Kfun, Complex.norm_real, Real.norm_eq_abs]
    have hπ := Real.pi_pos
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hm2pos : 0 < (m : ℝ) ^ 2 := sq_pos_of_ne_zero hmR
    have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have ha := Int.one_le_abs hm
      have ha' : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast ha
      nlinarith [abs_nonneg (m : ℝ), sq_abs (m : ℝ)]
    have hdenpos : 0 < Real.pi * (4 * (m : ℝ) ^ 2 - 1) := by
      apply mul_pos hπ
      linarith
    have h34 : 3 * Real.pi * (m : ℝ) ^ 2 ≤ Real.pi * (4 * (m : ℝ) ^ 2 - 1) := by
      have : 3 * (m : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 - 1 := by linarith
      calc
        3 * Real.pi * (m : ℝ) ^ 2 = Real.pi * (3 * (m : ℝ) ^ 2) := by ring
        _ ≤ Real.pi * (4 * (m : ℝ) ^ 2 - 1) := mul_le_mul_of_nonneg_left this hπ.le
    have hcpos : 0 < 3 * Real.pi * (m : ℝ) ^ 2 := by positivity
    have hrewrite : -4 / (Real.pi * (4 * (m : ℝ) ^ 2 - 1)) =
        -(4 / (Real.pi * (4 * (m : ℝ) ^ 2 - 1))) := neg_div _ _
    rw [hrewrite, abs_neg, abs_of_nonneg (le_of_lt (div_pos (by norm_num) hdenpos))]
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) hcpos h34
    have heq : (4:ℝ) / (3 * Real.pi * (m : ℝ) ^ 2) =
        (4 / (3 * Real.pi)) * (1 / (m : ℝ) ^ 2) := by
      field_simp
    rwa [heq] at hdiv
  apply Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left _)
  rw [Filter.eventually_cofinite]
  apply Set.Finite.subset (Set.finite_singleton (0 : ℤ))
  intro m hm
  by_contra h
  apply hm
  apply hbound m
  simpa using h


lemma fourier_sub_apply (m : ℤ) (x y : AddCircle (1:ℝ)) :
    fourier m (x - y) = fourier m x * conj (fourier m y) := by
  change ((toCircle (m • (x - y)) : Circle) : ℂ) = _
  rw [zsmul_sub, sub_eq_add_neg, toCircle_add, toCircle_neg]
  change ((toCircle (m • x) * (toCircle (m • y))⁻¹ : Circle) : ℂ) = _
  rw [Circle.coe_mul, Circle.coe_inv_eq_conj]
  rfl

lemma hasSum_fourier_Kfun (d : ℝ) :
    HasSum (fun m : ℤ => fourierCoeff (T := 1) (f := Kfun) m • fourier m ((d : AddCircle (1:ℝ))))
      (Kfun (d : AddCircle (1:ℝ))) :=
  has_pointwise_sum_fourier_series_of_summable summable_fourierCoeff_Kfun _


lemma sum_product_dist_eq_two_mul {n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∑ p ∈ (Finset.univ : Finset (Fin n)).product Finset.univ, dist (A p.1) (A p.2) =
      2 * ∑ p ∈ ((Finset.univ : Finset (Fin n)).product Finset.univ).filter
          (fun p => p.1 < p.2), dist (A p.1) (A p.2) := by
  classical
  let P : Finset (Fin n × Fin n) := Finset.univ.product Finset.univ
  let F : Finset (Fin n × Fin n) := P.filter (fun p => p.1 < p.2)
  let G : Finset (Fin n × Fin n) := P.filter (fun p => p.2 < p.1)
  let Δ : Finset (Fin n × Fin n) := P.filter (fun p => p.1 = p.2)
  have hcomp : P.filter (fun p => ¬ p.1 < p.2) = Δ ∪ G := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Δ, G]
    constructor
    · rintro ⟨hpP, hp⟩
      by_cases hEq : p.1 = p.2
      · exact Or.inl ⟨hpP, hEq⟩
      · exact Or.inr ⟨hpP, lt_of_le_of_ne (le_of_not_gt hp) (fun h => hEq h.symm)⟩
    · rintro (⟨hpP, hEq⟩ | ⟨hpP, hlt⟩)
      · exact ⟨hpP, by simp [hEq]⟩
      · exact ⟨hpP, not_lt_of_gt hlt⟩
  have hdisj : Disjoint Δ G := by
    apply Finset.disjoint_left.mpr
    intro p hpΔ hpG
    simp only [Δ, G, Finset.mem_filter] at hpΔ hpG
    exact lt_irrefl _ (hpΔ.2 ▸ hpG.2)
  have hΔ : ∑ p ∈ Δ, dist (A p.1) (A p.2) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    simp only [Δ, Finset.mem_filter] at hp
    rw [hp.2, dist_self]
  have hswap : ∑ p ∈ G, dist (A p.1) (A p.2) = ∑ p ∈ F, dist (A p.1) (A p.2) := by
    apply Finset.sum_bij (fun p _ => (p.2, p.1))
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        (Finset.mem_filter.mp hp).2⟩
    · intro p hp q hq h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, (Finset.mem_filter.mp hp).2⟩, rfl⟩
    · intro p hp
      exact dist_comm _ _
  have hsplit := Finset.sum_filter_add_sum_filter_not P (fun p => p.1 < p.2)
    (fun p => dist (A p.1) (A p.2))
  rw [← hsplit]
  change ∑ p ∈ F, dist (A p.1) (A p.2) + ∑ p ∈ P.filter (fun p => ¬ p.1 < p.2),
      dist (A p.1) (A p.2) = 2 * ∑ p ∈ F, dist (A p.1) (A p.2)
  rw [hcomp, Finset.sum_union hdisj, hΔ, hswap, zero_add]
  ring

lemma exists_fourier_one (w : ℂ) (hw : ‖w‖ = 1) :
    ∃ t : ℝ, fourier 1 (t : AddCircle (1:ℝ)) = w := by
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff w).mp hw
  refine ⟨θ / (2 * Real.pi), ?_⟩
  rw [fourier_coe_apply, ← hθ]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

lemma norm_fourier (m : ℤ) (x : AddCircle (1:ℝ)) : ‖fourier m x‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

set_option maxHeartbeats 1000000 in
theorem claim_holds : Src.S_mo_136716.Claim := by
  intro n hn A hunit hsum
  dsimp
  set a₁ : Fin n := ⟨0, hn⟩ with ha₁
  set S1 : ℝ := (1 / (n : ℝ)) * ∑ j ∈ Finset.univ.erase a₁, dist (A a₁) (A j) with hS1def
  set Sstar : ℝ := (1 / (n : ℝ) ^ 2) *
    ∑ p ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)),
      dist (A p.1) (A p.2) with hSstardef
  let z : Fin n → ℂ := fun i => ⟨A i 0, A i 1⟩
  have hcoord : ∀ j : Fin 2, (∑ i, A i) j = ∑ i, A i j := by
    intro j
    change ((∑ i, A i).ofLp j) = ∑ i, (A i).ofLp j
    rw [WithLp.ofLp_sum]
    exact Finset.sum_apply j _ _
  have hznorm : ∀ i, ‖z i‖ = 1 := by
    intro i
    have hA : ‖A i‖ ^ 2 = 1 := by rw [hunit i, one_pow]
    have hE := EuclideanSpace.real_norm_sq_eq (A i)
    rw [Fin.sum_univ_two] at hE
    have hzsq : ‖z i‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change (A i 0) * (A i 0) + (A i 1) * (A i 1) = 1
      nlinarith [hA, hE]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hzsq)
  have hdist : ∀ i j, dist (A i) (A j) = ‖z i - z j‖ := by
    intro i j
    apply (sq_eq_sq₀ dist_nonneg (norm_nonneg _)).mp
    have hE := EuclideanSpace.real_norm_sq_eq (A i - A j)
    rw [dist_eq_norm, hE, Fin.sum_univ_two]
    change ((A i - A j) 0) ^ 2 + ((A i - A j) 1) ^ 2 = ‖z i - z j‖ ^ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [z, sq]
  let w : Fin n → ℂ := fun i => z i / z a₁
  have hza : z a₁ ≠ 0 := by
    intro h
    have := hznorm a₁
    rw [h, norm_zero] at this
    norm_num at this
  have hw_unit : ∀ i, ‖w i‖ = 1 := by
    intro i
    dsimp [w]
    rw [norm_div, hznorm i, hznorm a₁, div_one]
  have hsumj : ∀ j : Fin 2, ∑ i, A i j = 0 := by
    intro j
    rw [← hcoord j, hsum]
    rfl
  have hzsum : ∑ i, z i = 0 := by
    apply Complex.ext
    · change (∑ i, z i).re = (0 : ℂ).re
      rw [Complex.re_sum]
      exact hsumj 0
    · change (∑ i, z i).im = (0 : ℂ).im
      rw [Complex.im_sum]
      exact hsumj 1
  have hwsum : ∑ i, w i = 0 := by
    have hw' : ∀ i, w i = z i * (z a₁)⁻¹ := fun i => div_eq_mul_inv _ _
    rw [Finset.sum_congr rfl (fun i _ => hw' i), ← Finset.sum_mul, hzsum, zero_mul]
  have hangles : ∀ i, ∃ t : ℝ, fourier 1 (t : AddCircle (1:ℝ)) = w i :=
    fun i => exists_fourier_one _ (hw_unit i)
  choose t ht using hangles
  have hcoe : ∀ i j, ((t i - t j : ℝ) : AddCircle (1:ℝ)) =
      (t i : AddCircle (1:ℝ)) - (t j : AddCircle (1:ℝ)) := by
    intro i j
    simp
  have hdistK : ∀ i j, dist (A i) (A j) = 2 * |Real.sin (Real.pi * (t i - t j))| := by
    intro i j
    have hzi : z i = w i * z a₁ := by
      dsimp [w]
      rw [div_mul_cancel₀ (z i) hza]
    have hzj : z j = w j * z a₁ := by
      dsimp [w]
      rw [div_mul_cancel₀ (z j) hza]
    have hdiff : z i - z j = (w i - w j) * z a₁ := by
      rw [hzi, hzj]
      ring
    have hnorm : ‖z i - z j‖ = ‖w i - w j‖ := by
      rw [hdiff, norm_mul, hznorm a₁, mul_one]
    rw [hdist i j, hnorm]
    have hwi : w i = fourier 1 (t i : AddCircle (1:ℝ)) := (ht i).symm
    have hwj : w j = fourier 1 (t j : AddCircle (1:ℝ)) := (ht j).symm
    have hfac : fourier 1 (t j : AddCircle (1:ℝ)) *
        (fourier 1 ((t i - t j : ℝ) : AddCircle (1:ℝ)) - 1) = w i - w j := by
      rw [hwi, hwj, hcoe i j, fourier_sub_apply]
      have hmul : fourier 1 (t j : AddCircle (1:ℝ)) * conj (fourier 1 (t j : AddCircle (1:ℝ))) = 1 := by
        rw [Complex.mul_conj', norm_fourier]
        simp
      calc
        fourier 1 (t j : AddCircle (1:ℝ)) * (fourier 1 (t i : AddCircle (1:ℝ)) *
            conj (fourier 1 (t j : AddCircle (1:ℝ))) - 1)
            = fourier 1 (t i : AddCircle (1:ℝ)) * (fourier 1 (t j : AddCircle (1:ℝ)) *
                conj (fourier 1 (t j : AddCircle (1:ℝ)))) - fourier 1 (t j : AddCircle (1:ℝ)) := by ring
        _ = fourier 1 (t i : AddCircle (1:ℝ)) - fourier 1 (t j : AddCircle (1:ℝ)) := by
              rw [hmul, mul_one]
    rw [← hfac, norm_mul, norm_fourier, one_mul]
    have hfourier1 : fourier 1 ((t i - t j : ℝ) : AddCircle (1:ℝ)) =
        Complex.exp (Complex.I * ((2 * Real.pi * (t i - t j) : ℝ) : ℂ)) := by
      rw [fourier_coe_apply]
      congr 1
      push_cast
      ring
    rw [hfourier1]
    have hnormsub := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * (t i - t j))
    rw [hnormsub]
    have harg : (2 * Real.pi * (t i - t j)) / 2 = Real.pi * (t i - t j) := by ring
    rw [harg]
    change ‖(2 * Real.sin (Real.pi * (t i - t j)) : ℝ)‖ = _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hKcast : ∀ i j, ((dist (A i) (A j) : ℝ) : ℂ) = Kfun ((t i - t j : ℝ) : AddCircle (1:ℝ)) := by
    intro i j
    rw [Kfun_coe, hdistK i j]
  let S : ℤ → ℂ := fun m => ∑ i, fourier m (t i : AddCircle (1:ℝ))
  let P : Finset (Fin n × Fin n) := Finset.univ ×ˢ Finset.univ
  have hfacsum : ∀ m, ∑ p ∈ P, fourier m ((t p.1 - t p.2 : ℝ) : AddCircle (1:ℝ)) =
      S m * conj (S m) := by
    intro m
    change ∑ p ∈ (Finset.univ ×ˢ Finset.univ), fourier m ((t p.1 - t p.2 : ℝ) : AddCircle (1:ℝ)) =
      S m * conj (S m)
    rw [Finset.sum_product]
    have hconj : conj (S m) = ∑ j, conj (fourier m (t j : AddCircle (1:ℝ))) := by
      change conj (∑ i, fourier m (t i : AddCircle (1:ℝ))) = _
      exact map_sum (starRingEnd ℂ) _ _
    rw [hconj, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hcoe i j, fourier_sub_apply]
  have hinner : ∀ m, ∑ p ∈ P, fourierCoeff (T := 1) (f := Kfun) m •
      fourier m ((t p.1 - t p.2 : ℝ) : AddCircle (1:ℝ)) =
        fourierCoeff (T := 1) (f := Kfun) m * ((‖S m‖ : ℂ) ^ 2) := by
    intro m
    rw [← Finset.smul_sum, hfacsum m, Complex.mul_conj', smul_eq_mul]
  have hSnorm : ∀ m, ‖S m‖ ≤ (n : ℝ) := by
    intro m
    calc
      ‖S m‖ ≤ ∑ i, ‖fourier m (t i : AddCircle (1:ℝ))‖ := norm_sum_le _ _
      _ = ∑ i, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro i _
            exact norm_fourier m _
      _ = n := by simp
  have hsumm : Summable (fun m => fourierCoeff (T := 1) (f := Kfun) m * ((‖S m‖ : ℂ) ^ 2)) := by
    apply Summable.of_norm_bounded (summable_fourierCoeff_Kfun.norm.mul_left ((n : ℝ) ^ 2))
    intro m
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hS2 : ‖S m‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (hSnorm m) 2
    calc
      ‖fourierCoeff (T := 1) (f := Kfun) m‖ * ‖S m‖ ^ 2 ≤
          ‖fourierCoeff (T := 1) (f := Kfun) m‖ * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hS2 (norm_nonneg _)
      _ = (n : ℝ) ^ 2 * ‖fourierCoeff (T := 1) (f := Kfun) m‖ := mul_comm _ _
  let D : ℝ := ∑ p ∈ P, dist (A p.1) (A p.2)
  have hDcast : ((D : ℝ) : ℂ) = ∑ p ∈ P, ((dist (A p.1) (A p.2) : ℝ) : ℂ) := by
    change ((∑ p ∈ P, dist (A p.1) (A p.2) : ℝ) : ℂ) = _
    rw [Complex.ofReal_sum]
  have hKsum : ∑ p ∈ P, Kfun ((t p.1 - t p.2 : ℝ) : AddCircle (1:ℝ)) =
      ∑ p ∈ P, ((dist (A p.1) (A p.2) : ℝ) : ℂ) := by
    apply Finset.sum_congr rfl
    intro p _
    exact (hKcast p.1 p.2).symm
  have htsum : ∑ p ∈ P, Kfun ((t p.1 - t p.2 : ℝ) : AddCircle (1:ℝ)) =
      ∑' m, ∑ p ∈ P, fourierCoeff (T := 1) (f := Kfun) m •
        fourier m ((t p.1 - t p.2 : ℝ) : AddCircle (1:ℝ)) := by
    rw [Summable.tsum_finsetSum (fun p _ => (hasSum_fourier_Kfun (t p.1 - t p.2)).summable)]
    apply Finset.sum_congr rfl
    intro p _
    exact (hasSum_fourier_Kfun (t p.1 - t p.2)).tsum_eq.symm
  have hDCc : ((D : ℝ) : ℂ) = ∑' m, fourierCoeff (T := 1) (f := Kfun) m * ((‖S m‖ : ℂ) ^ 2) := by
    rw [hDcast, ← hKsum, htsum]
    apply tsum_congr
    intro m
    exact hinner m
  have hDre : D = ∑' m : ℤ, (-4 / (Real.pi * (4 * (m : ℝ) ^ 2 - 1))) * ‖S m‖ ^ 2 := by
    have h := congrArg Complex.re hDCc
    simp only [Complex.ofReal_re] at h
    rw [Complex.re_tsum hsumm] at h
    rw [h]
    apply tsum_congr
    intro m
    rw [fourierCoeff_Kfun, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hS0 : S 0 = (n : ℂ) := by
    change ∑ i, fourier 0 (t i : AddCircle (1:ℝ)) = (n : ℂ)
    simp
  have hS0norm : ‖S 0‖ = (n : ℝ) := by
    rw [hS0]
    simp
  have hcnonpos : ∀ m : ℤ, m ≠ 0 → -4 / (Real.pi * (4 * (m : ℝ) ^ 2 - 1)) ≤ 0 := by
    intro m hm
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have ha := Int.one_le_abs hm
      have ha' : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast ha
      nlinarith [abs_nonneg (m : ℝ), sq_abs (m : ℝ)]
    have hden : 0 < Real.pi * (4 * (m : ℝ) ^ 2 - 1) := by
      apply mul_pos Real.pi_pos
      linarith
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hden.le
  have hSneg : ∀ m : ℤ, S (-m) = conj (S m) := by
    intro m
    change ∑ i, fourier (-m) (t i : AddCircle (1:ℝ)) = conj (∑ i, fourier m (t i : AddCircle (1:ℝ)))
    calc
      ∑ i, fourier (-m) (t i : AddCircle (1:ℝ)) =
          ∑ i, conj (fourier m (t i : AddCircle (1:ℝ))) := by
        apply Finset.sum_congr rfl
        intro i _
        exact fourier_neg
      _ = conj (∑ i, fourier m (t i : AddCircle (1:ℝ))) := (map_sum (starRingEnd ℂ) _ _).symm
  let f : ℤ → ℝ := fun m => (-4 / (Real.pi * (4 * (m : ℝ) ^ 2 - 1))) * ‖S m‖ ^ 2
  have hff : Summable f := by
    apply Complex.summable_ofReal.mp
    apply hsumm.congr
    intro m
    dsimp [f]
    rw [fourierCoeff_Kfun, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  let sFin : Finset ℤ := {0, 2, -2}
  let g : ℤ → ℝ := fun m => if m ∈ sFin then f m else 0
  have hfg : Summable g := by
    apply summable_of_ne_finset_zero (s := sFin)
    intro m hm
    simp [g, hm]
  have hle : ∀ m, f m ≤ g m := by
    intro m
    by_cases hm : m ∈ sFin
    · simp [g, hm]
    · have hm0 : m ≠ 0 := by
        intro h
        apply hm
        simp [sFin, h]
      dsimp [g, f]
      simp only [hm, if_false]
      exact mul_nonpos_of_nonpos_of_nonneg (hcnonpos m hm0) (sq_nonneg _)
  have htsumle := Summable.tsum_le_tsum hle hff hfg
  have hgsum : ∑' m, g m = ∑ m ∈ sFin, f m := by
    have h : ∑' m, g m = ∑ m ∈ sFin, g m := by
      apply tsum_eq_sum
      intro m hm
      simp [g, hm]
    rw [h]
    apply Finset.sum_congr rfl
    intro m hm
    simp [g, hm]
  have hssum : ∑ m ∈ sFin, f m = f 0 + f 2 + f (-2) := by
    dsimp [sFin]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hc0 : -4 / (Real.pi * (4 * (0 : ℝ) ^ 2 - 1)) = 4 / Real.pi := by
    rw [show (4 * (0 : ℝ) ^ 2 - 1) = -1 by norm_num, mul_neg, mul_one, neg_div_neg_eq]
  have hf0 : f 0 = (4 / Real.pi) * (n : ℝ) ^ 2 := by
    dsimp [f]
    have hcast : ((0 : ℤ) : ℝ) = 0 := by norm_num
    rw [hcast, hc0, hS0norm]
  have hfneg : f (-2) = f 2 := by
    dsimp [f]
    have hnorm : ‖S (-2)‖ = ‖S 2‖ := by
      rw [hSneg 2, Complex.norm_conj]
    rw [hnorm]
    norm_num
  have hfin : ∑ m ∈ sFin, f m =
      (4 / Real.pi) * (n : ℝ) ^ 2 + 2 * (-4 / (Real.pi * (4 * (2 : ℝ) ^ 2 - 1))) * ‖S 2‖ ^ 2 := by
    rw [hssum, hf0, hfneg]
    dsimp [f]
    have hcast2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
    rw [hcast2]
    ring
  have hDbound : D ≤
      (4 / Real.pi) * (n : ℝ) ^ 2 + 2 * (-4 / (Real.pi * (4 * (2 : ℝ) ^ 2 - 1))) * ‖S 2‖ ^ 2 := by
    calc
      D = ∑' m, f m := by
        dsimp [f]
        exact hDre
      _ ≤ ∑' m, g m := htsumle
      _ = ∑ m ∈ sFin, f m := hgsum
      _ = _ := hfin
  have hcoeff2 : 2 * (-4 / (Real.pi * (4 * (2 : ℝ) ^ 2 - 1))) = -8 / (15 * Real.pi) := by
    have h15 : (4 * (2 : ℝ) ^ 2 - 1) = 15 := by norm_num
    rw [h15]
    ring
  have hDbound' : D ≤ (4 / Real.pi) * (n : ℝ) ^ 2 - (8 / (15 * Real.pi)) * ‖S 2‖ ^ 2 := by
    rw [hcoeff2] at hDbound
    have hrewrite : (4 / Real.pi) * (n : ℝ) ^ 2 + -8 / (15 * Real.pi) * ‖S 2‖ ^ 2 =
        (4 / Real.pi) * (n : ℝ) ^ 2 - (8 / (15 * Real.pi)) * ‖S 2‖ ^ 2 := by ring
    rwa [hrewrite] at hDbound
  have hnormsub : ∀ x : ℝ, ‖fourier 1 (x : AddCircle (1:ℝ)) - 1‖ =
      2 * |Real.sin (Real.pi * x)| := by
    intro x
    have hf : fourier 1 (x : AddCircle (1:ℝ)) =
        Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
      rw [fourier_coe_apply]
      congr 1
      push_cast
      ring
    rw [hf, Complex.norm_exp_I_mul_ofReal_sub_one]
    have harg : (2 * Real.pi * x) / 2 = Real.pi * x := by ring
    rw [harg]
    change ‖(2 * Real.sin (Real.pi * x) : ℝ)‖ = _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hw1 : w a₁ = 1 := by
    dsimp [w]
    exact div_self hza
  have hdist0 : ∀ j, dist (A a₁) (A j) = 2 * |Real.sin (Real.pi * t j)| := by
    intro j
    have hzj : z j = w j * z a₁ := by
      dsimp [w]
      rw [div_mul_cancel₀ (z j) hza]
    have hdiff : z a₁ - z j = (1 - w j) * z a₁ := by
      calc
        z a₁ - z j = z a₁ - w j * z a₁ := by rw [hzj]
        _ = (1 - w j) * z a₁ := by ring
    rw [hdist a₁ j, hdiff, norm_mul, hznorm a₁, mul_one]
    have hwi : w j = fourier 1 (t j : AddCircle (1:ℝ)) := (ht j).symm
    rw [hwi]
    have hneg : (1 : ℂ) - fourier 1 (t j : AddCircle (1:ℝ)) =
        -(fourier 1 (t j : AddCircle (1:ℝ)) - 1) := by ring
    rw [hneg, norm_neg, hnormsub]
  have hpoint : ∀ j, dist (A a₁) (A j) + (4 / (15 * Real.pi)) * Real.cos (4 * Real.pi * t j) ≤
      (2 - 31 / (15 * Real.pi)) - (3 / 4) * Real.cos (2 * Real.pi * t j) := by
    intro j
    set s : ℝ := |Real.sin (Real.pi * t j)| with hsdef
    have hs0 : 0 ≤ s := abs_nonneg _
    have hs1 : s ≤ 1 := Real.abs_sin_le_one _
    have hs2 : s ^ 2 = (Real.sin (Real.pi * t j)) ^ 2 := by
      rw [hsdef, sq_abs]
    have hs4 : s ^ 4 = (Real.sin (Real.pi * t j)) ^ 4 := by
      calc
        s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = ((Real.sin (Real.pi * t j)) ^ 2) ^ 2 := by rw [hs2]
        _ = (Real.sin (Real.pi * t j)) ^ 4 := by ring
    have hcos2 : Real.cos (2 * Real.pi * t j) = 1 - 2 * (Real.sin (Real.pi * t j)) ^ 2 := by
      have harg : 2 * Real.pi * t j = 2 * (Real.pi * t j) := by ring
      rw [harg, Real.cos_two_mul_eq_one_sub]
    have hcos4 : Real.cos (4 * Real.pi * t j) =
        1 - 8 * (Real.sin (Real.pi * t j)) ^ 2 + 8 * (Real.sin (Real.pi * t j)) ^ 4 := by
      have harg : 4 * Real.pi * t j = 2 * (2 * Real.pi * t j) := by ring
      rw [harg, Real.cos_two_mul_eq_one_sub]
      have hsin2 : Real.sin (2 * Real.pi * t j) =
          2 * Real.sin (Real.pi * t j) * Real.cos (Real.pi * t j) := by
        have harg2 : 2 * Real.pi * t j = 2 * (Real.pi * t j) := by ring
        rw [harg2, Real.sin_two_mul]
      rw [hsin2]
      have hcos2sq : (Real.cos (Real.pi * t j)) ^ 2 = 1 - (Real.sin (Real.pi * t j)) ^ 2 := by
        have h := Real.sin_sq_add_cos_sq (Real.pi * t j)
        linarith
      rw [show (2 * Real.sin (Real.pi * t j) * Real.cos (Real.pi * t j)) ^ 2 =
          4 * (Real.sin (Real.pi * t j)) ^ 2 * (Real.cos (Real.pi * t j)) ^ 2 by ring, hcos2sq]
      ring
    rw [hdist0 j, hcos4, hcos2, ← hs2, ← hs4]
    have hH : 0 ≤ 5 / 4 - (7 / 3) * (1 / Real.pi) - 2 * s +
        (3 / 2 + (32 / 15) * (1 / Real.pi)) * s ^ 2 - (32 / 15) * (1 / Real.pi) * s ^ 4 :=
      (scalar_H hs0 hs1).le
    have h4 : (4 : ℝ) / (15 * Real.pi) = (4 / 15) * (1 / Real.pi) := by
      field_simp
    have h31 : (31 : ℝ) / (15 * Real.pi) = (31 / 15) * (1 / Real.pi) := by
      field_simp
    rw [h4, h31]
    have hdiff : (2 - (31 / 15) * (1 / Real.pi) - (3 / 4) * (1 - 2 * s ^ 2)) -
        (2 * s + (4 / 15) * (1 / Real.pi) * (1 - 8 * s ^ 2 + 8 * s ^ 4)) =
        5 / 4 - (7 / 3) * (1 / Real.pi) - 2 * s +
          (3 / 2 + (32 / 15) * (1 / Real.pi)) * s ^ 2 - (32 / 15) * (1 / Real.pi) * s ^ 4 := by
      ring
    have hgoal : 0 ≤ (2 - (31 / 15) * (1 / Real.pi) - (3 / 4) * (1 - 2 * s ^ 2)) -
        (2 * s + (4 / 15) * (1 / Real.pi) * (1 - 8 * s ^ 2 + 8 * s ^ 4)) := by
      rw [hdiff]
      exact hH
    linarith
  let μ : ℤ → ℂ := fun m => Complex.ofReal (1 / (n : ℝ)) * S m
  have hμre : ∀ m, (μ m).re = (S m).re / (n : ℝ) := by
    intro m
    dsimp [μ]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hn0 : (n : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt hn)
    field_simp [hn0]
  have hResum2 : ∑ j, Real.cos (4 * Real.pi * t j) = (S 2).re := by
    change _ = (∑ j, fourier 2 (t j : AddCircle (1:ℝ))).re
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hf2 : fourier 2 (t j : AddCircle (1:ℝ)) =
        Complex.exp (((4 * Real.pi * t j : ℝ) : ℂ) * Complex.I) := by
      rw [fourier_coe_apply]
      congr 1
      push_cast
      ring
    rw [hf2, Complex.exp_ofReal_mul_I_re]
  have hResum1 : ∑ j, Real.cos (2 * Real.pi * t j) = (S 1).re := by
    change _ = (∑ j, fourier 1 (t j : AddCircle (1:ℝ))).re
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hf1 : fourier 1 (t j : AddCircle (1:ℝ)) =
        Complex.exp (((2 * Real.pi * t j : ℝ) : ℂ) * Complex.I) := by
      rw [fourier_coe_apply]
      congr 1
      push_cast
      ring
    rw [hf1, Complex.exp_ofReal_mul_I_re]
  have hS1zero : S 1 = 0 := by
    change ∑ j, fourier 1 (t j : AddCircle (1:ℝ)) = 0
    calc
      ∑ j, fourier 1 (t j : AddCircle (1:ℝ)) = ∑ j, w j := by
        apply Finset.sum_congr rfl
        intro j _
        exact ht j
      _ = 0 := hwsum
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hsum2 : ∑ j, Real.cos (4 * Real.pi * t j) = (n : ℝ) * (μ 2).re := by
    rw [hResum2, hμre 2]
    field_simp [hn0]
  have hsum1 : ∑ j, Real.cos (2 * Real.pi * t j) = 0 := by
    rw [hResum1, hS1zero]
    simp
  have hsumpoint := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpoint j)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hsumpoint
  rw [hsum2, hsum1, mul_zero, sub_zero] at hsumpoint
  have hS1dist : ∑ j, dist (A a₁) (A j) = ∑ j ∈ Finset.univ.erase a₁, dist (A a₁) (A j) := by
    have h := Finset.sum_erase_add Finset.univ (fun j => dist (A a₁) (A j)) (Finset.mem_univ a₁)
    rw [dist_self, add_zero] at h
    exact h.symm
  have hdiv : (∑ j, dist (A a₁) (A j) + (4 / (15 * Real.pi)) * ((n : ℝ) * (μ 2).re)) / n ≤
      2 - 31 / (15 * Real.pi) := by
    apply (div_le_iff₀ hnR).mpr
    have hmul : (2 - 31 / (15 * Real.pi)) * (n : ℝ) = (n : ℝ) * 2 - (n : ℝ) * (31 / (15 * Real.pi)) := by ring
    linarith [hsumpoint, hmul]
  have hS1ineq : S1 + (4 / (15 * Real.pi)) * (μ 2).re ≤ 2 - 31 / (15 * Real.pi) := by
    have h1 : (1 / (n : ℝ)) * (∑ j, dist (A a₁) (A j)) + (4 / (15 * Real.pi)) * (μ 2).re =
        (∑ j, dist (A a₁) (A j) + (4 / (15 * Real.pi)) * ((n : ℝ) * (μ 2).re)) / n := by
      field_simp [hn0]
    rw [hS1def, ← hS1dist, h1]
    exact hdiv
  have hDP : D = ∑ p ∈ (Finset.univ : Finset (Fin n)).product Finset.univ, dist (A p.1) (A p.2) := by
    change ∑ p ∈ (Finset.univ ×ˢ Finset.univ), dist (A p.1) (A p.2) = _
    rw [← Finset.product_eq_sprod]
  have hD2 : D = 2 * ∑ p ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)),
      dist (A p.1) (A p.2) := by
    rw [hDP]
    exact sum_product_dist_eq_two_mul A
  have hμnorm : ‖μ 2‖ ^ 2 = ‖S 2‖ ^ 2 / (n : ℝ) ^ 2 := by
    dsimp [μ]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0:ℝ) < 1 / (n : ℝ)), mul_pow, one_div_pow]
    ring
  have hcomp : ‖μ 2 - Complex.ofReal (-1 / 2 : ℝ)‖ ^ 2 = ‖μ 2‖ ^ 2 + (μ 2).re + 1 / 4 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, ← Complex.normSq_eq_norm_sq]
    have hx : Complex.normSq (Complex.ofReal (-1 / 2 : ℝ)) = 1 / 4 := by
      rw [Complex.normSq_ofReal]
      ring
    rw [hx]
    have hre : (μ 2 * conj (Complex.ofReal (-1 / 2 : ℝ))).re = -(1 / 2) * (μ 2).re := by
      rw [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      ring
    rw [hre]
    ring
  have hn2 : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hnR
  have h2n2 : 0 < 2 * (n : ℝ) ^ 2 := by positivity
  have hdiv2 := div_le_div_of_nonneg_right hDbound' h2n2.le
  have hrhs : ((4 / Real.pi) * (n : ℝ) ^ 2 - (8 / (15 * Real.pi)) * ‖S 2‖ ^ 2) / (2 * (n : ℝ) ^ 2) =
      2 / Real.pi - (4 / (15 * Real.pi)) * (‖S 2‖ ^ 2 / (n : ℝ) ^ 2) := by
    field_simp [hn0, Real.pi_ne_zero]
    ring
  rw [hrhs, ← hμnorm] at hdiv2
  have hSstar' : Sstar = D / (2 * (n : ℝ) ^ 2) := by
    rw [hSstardef, hD2]
    field_simp [hn0]
  have hSstarbound : Sstar ≤ 2 / Real.pi - (4 / (15 * Real.pi)) * ‖μ 2‖ ^ 2 := by
    rw [hSstar']
    exact hdiv2
  have hS1ineq' : S1 ≤ (2 - 31 / (15 * Real.pi)) - (4 / (15 * Real.pi)) * (μ 2).re := by
    linarith [hS1ineq]
  have hcalc1 : S1 + Sstar ≤
      ((2 - 31 / (15 * Real.pi)) - (4 / (15 * Real.pi)) * (μ 2).re) +
        (2 / Real.pi - (4 / (15 * Real.pi)) * ‖μ 2‖ ^ 2) :=
    add_le_add hS1ineq' hSstarbound
  have hcalc2 : ((2 - 31 / (15 * Real.pi)) - (4 / (15 * Real.pi)) * (μ 2).re) +
        (2 / Real.pi - (4 / (15 * Real.pi)) * ‖μ 2‖ ^ 2) =
      2 - (4 / (15 * Real.pi)) * ‖μ 2 - Complex.ofReal (-1 / 2 : ℝ)‖ ^ 2 := by
    rw [hcomp]
    field_simp [Real.pi_ne_zero]
    ring
  have hnonneg : 0 ≤ (4 / (15 * Real.pi)) * ‖μ 2 - Complex.ofReal (-1 / 2 : ℝ)‖ ^ 2 := by
    apply mul_nonneg _ (sq_nonneg _)
    apply div_nonneg (by norm_num)
    exact mul_nonneg (by norm_num) Real.pi_pos.le
  rw [hcalc2] at hcalc1
  linarith [hnonneg]

end Task

namespace Src.S_mo_136716.Bridge

noncomputable def toE : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

lemma dist_toE (a b : ℂ) : dist (toE a) (toE b) = ‖a - b‖ := by
  rw [LinearIsometryEquiv.dist_map, dist_eq_norm]

lemma norm_toE (a : ℂ) : ‖toE a‖ = ‖a‖ := LinearIsometryEquiv.norm_map _ _

lemma sum_toE {n : ℕ} (z : Fin n → ℂ) : ∑ i, toE (z i) = toE (∑ i, z i) :=
  (map_sum toE z Finset.univ).symm

lemma sum_erase_zero {n : ℕ} (z : Fin (n + 1) → ℂ) :
    ∑ j, ‖z 0 - z j‖ = ∑ j ∈ Finset.univ.erase 0, ‖z 0 - z j‖ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), sub_self, norm_zero, zero_add]

lemma sum_pairs {n : ℕ} (z : Fin n → ℂ) :
    (∑ i, ∑ j, if i < j then ‖z i - z j‖ else 0) =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
        ‖z p.1 - z p.2‖ := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]

end Src.S_mo_136716.Bridge

open Src.S_mo_136716.Bridge in
theorem OMA.solution : type_of% @OMA.S_mo_136716.main := by
  intro n z hz hsum
  have h := Task.claim_holds (n + 1) (Nat.succ_pos n) (fun i => toE (z i))
    (fun i => by rw [norm_toE, hz]) (by rw [sum_toE, hsum, map_zero])
  simp only [dist_toE] at h
  have h0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 := rfl
  simp only [h0] at h
  rw [sum_erase_zero, sum_pairs]
  push_cast at h
  rw [div_eq_mul_one_div, mul_comm, div_eq_mul_one_div _ (((n : ℝ) + 1) ^ 2), mul_comm _ (1 / _)]
  exact h
