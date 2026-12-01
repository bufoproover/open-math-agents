import OMAStatements.S_mo_183058

namespace Src.S_mo_183058

open MeasureTheory

def Claim : Prop :=
    ∀ (w : ℝ → ℝ),
      IntegrableOn w (Set.Icc (0 : ℝ) 1) →
      (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ w t) →
      (∫ t in Set.Icc (0 : ℝ) 1, w t) = 1 →
      let m : ℕ → ℝ := fun n => ∫ t in Set.Icc (0 : ℝ) 1, t ^ n * w t
      Summable (fun k : ℕ =>
        (m (2 * k) - 2 * m (2 * k + 1) + m (2 * k + 2)) / m (2 * k + 1)) ↔
      Summable (fun n : ℕ => (1 - m (n + 1) / m n) ^ (2 : ℕ)) 

end Src.S_mo_183058


open MeasureTheory

private noncomputable def ratio (m : ℕ → ℝ) (n : ℕ) : ℝ := m (n + 1) / m n
private noncomputable def deficit (m : ℕ → ℝ) (n : ℕ) : ℝ := 1 - ratio m n

private lemma moment_series_iff (m : ℕ → ℝ)
    (hmpos : ∀ n, 0 < m n)
    (hmdec : ∀ n, m (n + 1) ≤ m n)
    (hmlog : ∀ n, m (n + 1) ^ 2 ≤ m n * m (n + 2)) :
    Summable (fun k : ℕ => (m (2 * k) - 2 * m (2 * k + 1) + m (2 * k + 2)) / m (2 * k + 1)) ↔
      Summable (fun n : ℕ => deficit m n ^ (2 : ℕ)) := by
  have hrpos : ∀ n, 0 < ratio m n := fun n => div_pos (hmpos _) (hmpos _)
  have hrle : ∀ n, ratio m n ≤ 1 := fun n => (div_le_one (hmpos n)).2 (hmdec n)
  have hdn : ∀ n, 0 ≤ deficit m n := fun n => sub_nonneg.2 (hrle n)
  have hrmono : ∀ n, ratio m n ≤ ratio m (n + 1) := by
    intro n
    unfold ratio
    rw [div_le_div_iff₀ (hmpos n) (hmpos (n + 1))]
    have h := hmlog n
    rw [pow_two] at h
    nlinarith
  have hdmono : ∀ n, deficit m (n + 1) ≤ deficit m n := by
    intro n
    unfold deficit
    exact sub_le_sub_left (hrmono n) 1
  have hA : ∀ k : ℕ,
      (m (2 * k) - 2 * m (2 * k + 1) + m (2 * k + 2)) / m (2 * k + 1) =
        deficit m (2 * k) ^ 2 / ratio m (2 * k) + (deficit m (2 * k) - deficit m (2 * k + 1)) := by
    intro k
    have h0 := ne_of_gt (hmpos (2 * k))
    have h1 := ne_of_gt (hmpos (2 * k + 1))
    dsimp [deficit, ratio]
    field_simp
    ring
  have hdropnn : ∀ k : ℕ, 0 ≤ deficit m (2 * k) - deficit m (2 * k + 1) := fun k =>
    sub_nonneg.2 (hdmono (2 * k))
  have hdropbound : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, (deficit m (2 * k) - deficit m (2 * k + 1)) ≤ deficit m 0 - deficit m (2 * K) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ]
        have hmono := hdmono (2 * K + 1)
        -- deficit (2K+2) ≤ deficit (2K+1)
        have h2 : 2 * (K + 1) = 2 * K + 2 := by omega
        rw [h2]
        have hmono2 : deficit m (2 * K + 2) ≤ deficit m (2 * K + 1) := hdmono (2 * K + 1)
        -- from ih: sum ≤ d0 - d(2K); add d(2K)-d(2K+1) gives d0-d(2K+1) ≤ d0-d(2K+2)
        have : ∑ k ∈ Finset.range K, (deficit m (2 * k) - deficit m (2 * k + 1)) +
            (deficit m (2 * K) - deficit m (2 * K + 1)) ≤ deficit m 0 - deficit m (2 * K + 2) := by
          calc
            _ ≤ (deficit m 0 - deficit m (2 * K)) + (deficit m (2 * K) - deficit m (2 * K + 1)) := by
              exact add_le_add_left ih _
            _ = deficit m 0 - deficit m (2 * K + 1) := by ring
            _ ≤ deficit m 0 - deficit m (2 * K + 2) := by
              exact sub_le_sub_left hmono2 _
        exact this
  have hdrop : Summable (fun k : ℕ => deficit m (2 * k) - deficit m (2 * k + 1)) := by
    apply summable_of_sum_range_le hdropnn
    intro K
    exact (hdropbound K).trans (sub_le_self _ (hdn _))
  have hpnn : ∀ k : ℕ, 0 ≤ deficit m (2 * k) ^ 2 / ratio m (2 * k) := fun k =>
    div_nonneg (sq_nonneg _) (le_of_lt (hrpos _))
  constructor
  · intro hAsum
    have hpsum : Summable (fun k : ℕ => deficit m (2 * k) ^ 2 / ratio m (2 * k)) := by
      apply Summable.of_nonneg_of_le hpnn _ hAsum
      intro k
      rw [hA k]
      exact le_add_of_nonneg_right (hdropnn k)
    have heven : Summable (fun k : ℕ => deficit m (2 * k) ^ 2) := by
      apply Summable.of_nonneg_of_le (fun k => sq_nonneg _) _ hpsum
      intro k
      have ha := sq_nonneg (deficit m (2 * k))
      have hr := hrle (2 * k)
      have hr0 := hrpos (2 * k)
      rw [le_div_iff₀ hr0]
      exact mul_le_of_le_one_right ha hr
    have hodd : Summable (fun k : ℕ => deficit m (2 * k + 1) ^ 2) := by
      apply Summable.of_nonneg_of_le (fun k => sq_nonneg _) _ heven
      intro k
      exact pow_le_pow_left₀ (hdn _) (hdmono _) 2
    exact heven.even_add_odd hodd
  · intro hall
    have heven : Summable (fun k : ℕ => deficit m (2 * k) ^ 2) := by
      have h := hall.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ) : Function.Injective (fun k : ℕ => 2 * k))
      simpa [Function.comp_def] using h
    -- eventually deficit at even indices is small, so ratio is bounded below
    have htend : Filter.Tendsto (fun k : ℕ => deficit m (2 * k) ^ 2) Filter.atTop (nhds 0) :=
      heven.tendsto_atTop_zero
    have hev : ∀ᶠ k : ℕ in Filter.atTop, deficit m (2 * k) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ 2 := by norm_num
      exact (htend.eventually (gt_mem_nhds hpos)).mono fun k hk => le_of_lt hk
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    have hpsum : Summable (fun k : ℕ => deficit m (2 * k) ^ 2 / ratio m (2 * k)) := by
      apply Summable.of_norm_bounded_eventually_nat (heven.mul_left 2)
      filter_upwards [Filter.eventually_atTop.2 ⟨N, hN⟩] with k hk
      have hle := hk
      have hd0 := hdn (2 * k)
      have hdsmall : deficit m (2 * k) ≤ 1 / 2 := by
        nlinarith [hle, hd0]
      have hrge : (1 / 2 : ℝ) ≤ ratio m (2 * k) := by
        dsimp [deficit] at hdsmall
        linarith [hdsmall]
      have hdiv := div_le_div_of_nonneg_left (sq_nonneg (deficit m (2 * k))) (by norm_num : (0:ℝ) < 1/2) hrge
      have hpk := hpnn k
      rw [Real.norm_of_nonneg hpk]
      calc
        deficit m (2 * k) ^ 2 / ratio m (2 * k) ≤ deficit m (2 * k) ^ 2 / (1 / 2) := hdiv
        _ = 2 * deficit m (2 * k) ^ 2 := by ring
    have hsum := hpsum.add hdrop
    simpa [hA] using hsum

theorem Task.claim_holds : Src.S_mo_183058.Claim := by
  intro w hw hnonneg hwin
  dsimp only
  let m : ℕ → ℝ := fun n => ∫ t in Set.Icc 0 1, t ^ n * w t
  have hm_eq : ∀ n, m n = ∫ t in Set.Icc 0 1, t ^ n * w t := fun n => rfl
  change (Summable fun k => (m (2 * k) - 2 * m (2 * k + 1) + m (2 * k + 2)) / m (2 * k + 1)) ↔
    Summable (fun n => deficit m n ^ (2 : ℕ))
  have hint : ∀ n, IntegrableOn (fun t : ℝ => t ^ n * w t) (Set.Icc 0 1) volume := by
    intro n
    exact hw.continuousOn_mul (continuous_pow n).continuousOn isCompact_Icc
  have hnn : ∀ n, 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] (fun t : ℝ => t ^ n * w t) := by
    intro n
    filter_upwards [hnonneg, ae_restrict_mem measurableSet_Icc] with t htw htmem
    exact mul_nonneg (pow_nonneg htmem.1 n) htw
  have hmpos : ∀ n, 0 < m n := by
    intro n
    by_contra hle
    have hmnn : 0 ≤ m n := setIntegral_nonneg_of_ae_restrict (hnn n)
    have hm0 : m n = 0 := le_antisymm (not_lt.mp hle) hmnn
    have hz : (fun t : ℝ => t ^ n * w t) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (hnn n) (hint n)).1 hm0
    have hne : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ≠ 0 :=
      ae_restrict_of_ae (Measure.ae_ne volume 0)
    have hwzero : w =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 0 := by
      filter_upwards [hz, hne] with t ht htne
      have hp : t ^ n ≠ 0 := pow_ne_zero n htne
      have ht0 : t ^ n * w t = 0 := ht
      exact (mul_eq_zero.1 ht0).resolve_left hp
    have hwi0 : ∫ t in Set.Icc 0 1, w t = 0 := integral_eq_zero_of_ae hwzero
    exact zero_ne_one (hwi0.symm.trans hwin)
  have hmdec : ∀ n, m (n + 1) ≤ m n := by
    intro n
    apply integral_mono_ae (hint (n + 1)) (hint n)
    filter_upwards [hnonneg, ae_restrict_mem measurableSet_Icc] with t htw htmem
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one htmem.1 htmem.2 (Nat.le_succ n)) htw
  have hmlog : ∀ n, m (n + 1) ^ 2 ≤ m n * m (n + 2) := by
    intro n
    have hm0 := hmpos n
    have hne0 := ne_of_gt hm0
    let c : ℝ := - m (n + 1) / m n
    have hquad_nonneg : 0 ≤ ∫ t in Set.Icc 0 1, t ^ n * (t + c) ^ 2 * w t := by
      apply setIntegral_nonneg_of_ae_restrict
      filter_upwards [hnonneg, ae_restrict_mem measurableSet_Icc] with t htw htmem
      exact mul_nonneg (mul_nonneg (pow_nonneg htmem.1 n) (sq_nonneg _)) htw
    have heq : (fun t : ℝ => t ^ n * (t + c) ^ 2 * w t) =
        (fun t : ℝ => t ^ (n + 2) * w t + (2 * c) * (t ^ (n + 1) * w t) + c ^ 2 * (t ^ n * w t)) := by
      funext t
      rw [pow_add, pow_add]
      ring
    have hAint := hint (n + 2)
    have hBint := (hint (n + 1)).const_mul (2 * c)
    have hCint := (hint n).const_mul (c ^ 2)
    have hInt : ∫ t in Set.Icc 0 1, t ^ n * (t + c) ^ 2 * w t =
        m (n + 2) + 2 * c * m (n + 1) + c ^ 2 * m n := by
      rw [heq]
      calc
        ∫ t in Set.Icc 0 1, (t ^ (n + 2) * w t + (2 * c) * (t ^ (n + 1) * w t) + c ^ 2 * (t ^ n * w t)) =
            (∫ t in Set.Icc 0 1, (t ^ (n + 2) * w t + (2 * c) * (t ^ (n + 1) * w t))) +
              ∫ t in Set.Icc 0 1, c ^ 2 * (t ^ n * w t) :=
          integral_add (hAint.add hBint) hCint
        _ = ((∫ t in Set.Icc 0 1, t ^ (n + 2) * w t) +
              ∫ t in Set.Icc 0 1, (2 * c) * (t ^ (n + 1) * w t)) +
              ∫ t in Set.Icc 0 1, c ^ 2 * (t ^ n * w t) := by
          rw [integral_add hAint hBint]
        _ = m (n + 2) + 2 * c * m (n + 1) + c ^ 2 * m n := by
          rw [integral_const_mul, integral_const_mul, ← hm_eq, ← hm_eq, ← hm_eq]
    have hquad : 0 ≤ m (n + 2) + 2 * c * m (n + 1) + c ^ 2 * m n := hInt ▸ hquad_nonneg
    have hc : c = - m (n + 1) / m n := rfl
    rw [hc] at hquad
    field_simp at hquad
    nlinarith [hm0]
  exact moment_series_iff m hmpos hmdec hmlog

namespace Src.S_mo_183058.Bridge

lemma moment_eq (w : ℝ → ℝ) (k : ℕ) :
    OMA.S_mo_183058.moment w k = ∫ t in Set.Icc (0 : ℝ) 1, t ^ k * w t := by
  unfold OMA.S_mo_183058.moment
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

lemma deficit_sq_summable (w : ℝ → ℝ) (c C : ℝ) (hc : 0 < c)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, c ≤ w x ∧ w x ≤ C)
    (hw : IntervalIntegrable w volume 0 1) :
    Summable (fun n : ℕ =>
      (1 - OMA.S_mo_183058.moment w (n + 1) / OMA.S_mo_183058.moment w n) ^ (2 : ℕ)) := by
  have hC : 0 < C := lt_of_lt_of_le hc
    ((hb 0 ⟨le_rfl, zero_le_one⟩).1.trans (hb 0 ⟨le_rfl, zero_le_one⟩).2)
  have hI : ∀ n : ℕ, IntervalIntegrable (fun x => x ^ n * w x) volume 0 1 := fun n =>
    hw.continuousOn_mul (continuous_pow n).continuousOn
  have hP : ∀ n : ℕ, IntervalIntegrable (fun x : ℝ => x ^ n) volume 0 1 := fun n =>
    (continuous_pow n).intervalIntegrable 0 1
  have hpow : ∀ n : ℕ, ∫ x in (0 : ℝ)..1, x ^ n = 1 / ((n : ℝ) + 1) := by
    intro n
    rw [integral_pow]
    simp
  have hlow : ∀ n : ℕ, c / ((n : ℝ) + 1) ≤ OMA.S_mo_183058.moment w n := by
    intro n
    have h := intervalIntegral.integral_mono_on zero_le_one ((hP n).const_mul c) (hI n)
      (fun x hx => by
        have h1 := (hb x hx).1
        have h2 : 0 ≤ x ^ n := pow_nonneg hx.1 n
        nlinarith)
    rw [intervalIntegral.integral_const_mul, hpow] at h
    unfold OMA.S_mo_183058.moment
    calc c / ((n : ℝ) + 1) = c * (1 / ((n : ℝ) + 1)) := by ring
      _ ≤ _ := h
  have hdiff : ∀ n : ℕ, OMA.S_mo_183058.moment w n - OMA.S_mo_183058.moment w (n + 1) ≤
      C / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    intro n
    unfold OMA.S_mo_183058.moment
    rw [← intervalIntegral.integral_sub (hI n) (hI (n + 1))]
    have h := intervalIntegral.integral_mono_on zero_le_one ((hI n).sub (hI (n + 1)))
      (((hP n).sub (hP (n + 1))).const_mul C)
      (fun x hx => by
        have h1 := (hb x hx).2
        have h2 : 0 ≤ x ^ n * (1 - x) := mul_nonneg (pow_nonneg hx.1 n) (by linarith [hx.2])
        have h3 : x ^ (n + 1) = x ^ n * x := pow_succ x n
        rw [h3]
        nlinarith)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hP n) (hP (n + 1)),
      hpow, hpow] at h
    refine h.trans (le_of_eq ?_)
    push_cast
    field_simp
    ring
  have hdec : ∀ n : ℕ, OMA.S_mo_183058.moment w (n + 1) ≤ OMA.S_mo_183058.moment w n := by
    intro n
    unfold OMA.S_mo_183058.moment
    apply intervalIntegral.integral_mono_on zero_le_one (hI (n + 1)) (hI n)
    intro x hx
    have h1 := (hb x hx).1
    have h2 : x ^ (n + 1) ≤ x ^ n := pow_le_pow_of_le_one hx.1 hx.2 (Nat.le_succ n)
    exact mul_le_mul_of_nonneg_right h2 (hc.le.trans h1)
  have hS : Summable (fun n : ℕ => (C / c) ^ 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) hS
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hCc : 0 < C / c := div_pos hC hc
  have hmpos : 0 < OMA.S_mo_183058.moment w n := lt_of_lt_of_le (div_pos hc hN) (hlow n)
  have hd0 : 0 ≤ 1 - OMA.S_mo_183058.moment w (n + 1) / OMA.S_mo_183058.moment w n :=
    sub_nonneg.2 ((div_le_one hmpos).2 (hdec n))
  have hd1 : 1 - OMA.S_mo_183058.moment w (n + 1) / OMA.S_mo_183058.moment w n ≤
      C / c * (1 / ((n : ℝ) + 1)) := by
    rw [one_sub_div hmpos.ne', div_le_iff₀ hmpos]
    calc _ ≤ C / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := hdiff n
      _ ≤ C / (((n : ℝ) + 1) * ((n : ℝ) + 1)) :=
          div_le_div_of_nonneg_left hC.le (by positivity) (by nlinarith)
      _ = C / c * (1 / ((n : ℝ) + 1)) * (c / ((n : ℝ) + 1)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlow n) (mul_pos hCc (by positivity)).le
  calc (1 - OMA.S_mo_183058.moment w (n + 1) / OMA.S_mo_183058.moment w n) ^ 2
      ≤ (C / c * (1 / ((n : ℝ) + 1))) ^ 2 := pow_le_pow_left₀ hd0 hd1 2
    _ = (C / c) ^ 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
        push_cast
        rw [mul_pow, one_div_pow]

end Src.S_mo_183058.Bridge

open Src.S_mo_183058.Bridge in
theorem OMA.solution : type_of% @OMA.S_mo_183058.main := by
  intro w c C hc hb hw hone
  have hI : IntegrableOn w (Set.Icc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hw
  have hnn : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ w t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hc.le.trans (hb t ht).1
  have htot : (∫ t in Set.Icc (0 : ℝ) 1, w t) = 1 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hone]
  have key := Task.claim_holds w hI hnn htot
  simp only [← moment_eq] at key
  exact key.2 (deficit_sq_summable w c C hc hb hw)
