import OMAStatements.S_mo_152319

namespace Src.S_mo_152319

def triangle : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ≤ p.1}

def Claim : Prop :=
    ∀ a b : ℝ, 1 < a → 1 < b →
      ∃ φ : ℝ × ℝ → ℝ,
        ContDiffOn ℝ 1 φ triangle ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, φ (x, x) = 0) ∧
        (∀ p ∈ triangle, p.2 < p.1 →
          φ p =
            a / (p.1 - p.2) *
              MeasureTheory.integral
                (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc p.2 p.1))
                (fun s : ℝ => φ (s, p.2)) +
            b / (p.1 - p.2) *
              MeasureTheory.integral
                (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc p.2 p.1))
                (fun s : ℝ => φ (p.1, s))) ∧
        (∃ p ∈ triangle, φ p ≠ 0) ∧
        ¬ (∃ C : ℝ, ∀ p ∈ triangle,
          φ p = C * Real.rpow (p.1 - p.2) (a + b - 1)) 

end Src.S_mo_152319


open Real MeasureTheory intervalIntegral

theorem Task.claim_holds : Src.S_mo_152319.Claim := by
  intro a b ha hb
  set r := a + b - 1 with hr
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hr0 : 0 < r := lt_trans zero_lt_one hr1
  have hr20 : (0:ℝ) < r + 2 := by linarith
  have hr10 : (0:ℝ) < r + 1 := by linarith
  refine ⟨fun q : ℝ × ℝ => (q.1 - q.2) ^ r * (b * q.1 + a * q.2), ?_, ?_, ?_, ?_, ?_⟩
  · have hsub : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => q.1 - q.2) Src.S_mo_152319.triangle :=
      contDiffOn_fst.sub contDiffOn_snd
    have hpow : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => (q.1 - q.2) ^ r) Src.S_mo_152319.triangle :=
      hsub.rpow_const_of_le (by exact_mod_cast (le_of_lt hr1))
    have hlin : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => b * q.1 + a * q.2) Src.S_mo_152319.triangle :=
      (contDiffOn_const.mul contDiffOn_fst).add (contDiffOn_const.mul contDiffOn_snd)
    exact hpow.mul hlin
  · intro x hx
    simp [Real.zero_rpow (ne_of_gt hr0)]
  · intro p hpT hlt
    obtain ⟨hxI, hyI, hle⟩ := hpT
    dsimp
    have hI : (∫ s in Set.Ioc p.2 p.1, (s - p.2) ^ r * (b * s + a * p.2)) =
        p.2 * (p.1 - p.2) ^ (r + 1) + b * (p.1 - p.2) ^ (r + 2) / (r + 2) := by
      rw [← intervalIntegral.integral_of_le hle]
      have hderiv : ∀ s ∈ Set.uIcc p.2 p.1,
          HasDerivAt (fun t:ℝ => b * (t - p.2) ^ (r + 2) / (r + 2) + p.2 * (t - p.2) ^ (r + 1))
            ((s - p.2) ^ r * (b * s + a * p.2)) s := by
        intro s hs
        have hbase : HasDerivAt (fun t:ℝ => t - p.2) 1 s := (hasDerivAt_id s).sub_const p.2
        have h2 := ((hbase.rpow_const (p := r + 2) (Or.inr (le_of_lt (by linarith : (1:ℝ) < r + 2)))).const_mul b).div_const (r + 2)
        have h1 := (hbase.rpow_const (p := r + 1) (Or.inr (le_of_lt (by linarith : (1:ℝ) < r + 1)))).const_mul p.2
        have hF := h2.add h1
        have hs0 : 0 ≤ s - p.2 := by
          have hs' := hs
          rw [Set.uIcc_of_le hle] at hs'
          exact sub_nonneg.mpr hs'.1
        have hadd : (s - p.2) ^ (r + 1) = (s - p.2) ^ r * (s - p.2) :=
          Real.rpow_add_one' hs0 (ne_of_gt hr10)
        have hexp2 : r + 2 - 1 = r + 1 := by ring
        have hexp1 : r + 1 - 1 = r := by ring
        have hrab : r + 1 = a + b := by dsimp [r]; ring
        apply hF.congr_deriv
        rw [hexp2, hexp1, hadd]
        field_simp [ne_of_gt hr20]
        rw [hrab]
        ring
      have hint : IntervalIntegrable (fun s => (s - p.2) ^ r * (b * s + a * p.2)) volume p.2 p.1 := by
        apply Continuous.intervalIntegrable
        exact ((continuous_id.sub continuous_const).rpow_const (fun _ => Or.inr hr0.le)).mul
          ((continuous_const.mul continuous_id).add continuous_const)
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      rw [hFTC]
      have hz1 : (p.2 - p.2) ^ (r + 2) = 0 := by
        simp [Real.zero_rpow (ne_of_gt hr20)]
      have hz2 : (p.2 - p.2) ^ (r + 1) = 0 := by
        simp [Real.zero_rpow (ne_of_gt hr10)]
      rw [hz1, hz2]
      ring
    have hJ : (∫ s in Set.Ioc p.2 p.1, (p.1 - s) ^ r * (b * p.1 + a * s)) =
        p.1 * (p.1 - p.2) ^ (r + 1) - a * (p.1 - p.2) ^ (r + 2) / (r + 2) := by
      rw [← intervalIntegral.integral_of_le hle]
      have hderiv : ∀ s ∈ Set.uIcc p.2 p.1,
          HasDerivAt (fun t:ℝ => -p.1 * (p.1 - t) ^ (r + 1) + a * (p.1 - t) ^ (r + 2) / (r + 2))
            ((p.1 - s) ^ r * (b * p.1 + a * s)) s := by
        intro s hs
        have hbase : HasDerivAt (fun t:ℝ => p.1 - t) (-1) s :=
          (hasDerivAt_id s).const_sub p.1
        have h1 := (hbase.rpow_const (p := r + 1) (Or.inr (le_of_lt (by linarith : (1:ℝ) < r + 1)))).const_mul (-p.1)
        have h2 := ((hbase.rpow_const (p := r + 2) (Or.inr (le_of_lt (by linarith : (1:ℝ) < r + 2)))).const_mul a).div_const (r + 2)
        have hF := h1.add h2
        have hs0 : 0 ≤ p.1 - s := by
          have hs' := hs
          rw [Set.uIcc_of_le hle] at hs'
          exact sub_nonneg.mpr hs'.2
        have hadd : (p.1 - s) ^ (r + 1) = (p.1 - s) ^ r * (p.1 - s) :=
          Real.rpow_add_one' hs0 (ne_of_gt hr10)
        have hexp2 : r + 2 - 1 = r + 1 := by ring
        have hexp1 : r + 1 - 1 = r := by ring
        have hrab : r + 1 = a + b := by dsimp [r]; ring
        apply hF.congr_deriv
        rw [hexp2, hexp1, hadd]
        field_simp [ne_of_gt hr20]
        rw [hrab]
        ring
      have hint : IntervalIntegrable (fun s => (p.1 - s) ^ r * (b * p.1 + a * s)) volume p.2 p.1 := by
        apply Continuous.intervalIntegrable
        exact ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hr0.le)).mul
          (continuous_const.add (continuous_const.mul continuous_id))
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      rw [hFTC]
      have hz1 : (p.1 - p.1) ^ (r + 2) = 0 := by
        simp [Real.zero_rpow (ne_of_gt hr20)]
      have hz2 : (p.1 - p.1) ^ (r + 1) = 0 := by
        simp [Real.zero_rpow (ne_of_gt hr10)]
      rw [hz1, hz2]
      ring
    rw [hI, hJ]
    have hd : (p.1 - p.2) ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
    have h1 : (p.1 - p.2) ^ (r + 1) = (p.1 - p.2) ^ r * (p.1 - p.2) :=
      Real.rpow_add_one hd r
    have h2 : (p.1 - p.2) ^ (r + 2) = (p.1 - p.2) ^ r * (p.1 - p.2) * (p.1 - p.2) := by
      have hs : r + 2 = (r + 1) + 1 := by ring
      rw [hs, Real.rpow_add_one hd, h1]
    rw [h1, h2]
    field_simp [hd, ne_of_gt hr20]
    ring
  · refine ⟨(1, 0), ?_, ?_⟩
    · simp [Src.S_mo_152319.triangle]
    · simp [Real.one_rpow, ne_of_gt (lt_trans zero_lt_one hb)]
  · intro hC
    obtain ⟨C, hC⟩ := hC
    have h10 : ((1 : ℝ), (0 : ℝ)) ∈ Src.S_mo_152319.triangle := by simp [Src.S_mo_152319.triangle]
    have h12 : ((1 : ℝ), (1 / 2 : ℝ)) ∈ Src.S_mo_152319.triangle := by
      refine ⟨?_, ?_, ?_⟩ <;> norm_num
    have e1 := hC (1, 0) h10
    have e2 := hC (1, 1 / 2) h12
    dsimp at e1 e2
    simp [Real.one_rpow] at e1
    have hdpos : (0:ℝ) < (1:ℝ) - 1/2 := by norm_num
    have hdne : ((1:ℝ) - 1/2) ^ r ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hdpos r)
    have e2' : b * 1 + a * (1 / 2) = C := by
      apply mul_right_cancel₀ hdne
      rw [mul_comm (b * 1 + a * (1 / 2)) (((1:ℝ) - 1 / 2) ^ r)]
      exact e2
    have : a = 0 := by linarith
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_152319.main := by
  intro a b ha hb
  obtain ⟨φ, hC, hdiag, heq, -, hfam⟩ := Task.claim_holds a b ha hb
  have hT : Src.S_mo_152319.triangle = {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1} := by
    ext p
    simp only [Src.S_mo_152319.triangle, Set.mem_setOf_eq, Set.mem_Icc]
    constructor
    · rintro ⟨⟨_, h1⟩, ⟨h2, _⟩, h3⟩
      exact ⟨h2, h3, h1⟩
    · rintro ⟨h2, h3, h1⟩
      exact ⟨⟨le_trans h2 h3, h1⟩, ⟨h2, le_trans h3 h1⟩, h3⟩
  refine ⟨fun x y => φ (x, y), ?_, ?_, ?_, ?_⟩
  · rw [← hT]
    exact hC
  · intro x hx0 hx1
    exact hdiag x ⟨hx0, hx1⟩
  · intro x y hy hyx hx1
    rcases eq_or_lt_of_le hyx with h | h
    · subst h
      simp [hdiag y ⟨hy, hx1⟩]
    · have hp : (x, y) ∈ Src.S_mo_152319.triangle := by
        rw [hT]
        exact ⟨hy, hyx, hx1⟩
      have := heq (x, y) hp h
      simp only at this
      show φ (x, y) = _
      rw [this, intervalIntegral.integral_of_le hyx, intervalIntegral.integral_of_le hyx]
  · rintro ⟨C, hCf⟩
    apply hfam
    refine ⟨C, fun p hp => ?_⟩
    rw [hT] at hp
    obtain ⟨h2, h3, h1⟩ := hp
    exact hCf p.1 p.2 h2 h3 h1
