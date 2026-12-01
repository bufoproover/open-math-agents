import OMAStatements.S_mo_137610

namespace Src.S_mo_137610

open Filter

def LocalCoefficientBounds (a b : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R →
    ∃ K : ℝ, 0 < K ∧
      (∀ x ∈ Metric.ball (0 : ℝ) R, ∀ y ∈ Metric.ball (0 : ℝ) R,
        |a x - a y| + |b x - b y| ≤ K * |x - y|) ∧
      (∀ x ∈ Metric.ball (0 : ℝ) R, |a x| + |b x| ≤ K * (1 + |x|))

noncomputable def generator (a b V : ℝ → ℝ) (x : ℝ) : ℝ :=
  a x * deriv V x + (b x ^ 2 / 2) * iteratedDeriv 2 V x

def IsLyapunovWitness (a b V : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 V ∧
    (∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, generator a b V x ≤ c * V x) ∧
    Tendsto V (cocompact ℝ) atTop

def HasPolynomialGrowth (V : ℝ → ℝ) : Prop :=
  ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧
    (∀ᶠ x in cocompact ℝ, V x ≤ C * (1 + |x|) ^ n)

def Claim : Prop :=
    ∃ a b : ℝ → ℝ,
      LocalCoefficientBounds a b ∧
      (∃ V : ℝ → ℝ, IsLyapunovWitness a b V) ∧
      ¬ (∃ V : ℝ → ℝ, IsLyapunovWitness a b V ∧ HasPolynomialGrowth V) 

end Src.S_mo_137610


open Filter
open Real
open scoped ContDiff
open MeasureTheory
open Src.S_mo_137610

namespace SlowConcave

noncomputable def Bseq (V : ℝ → ℝ) (n : ℕ) : ℝ :=
  sSup (V '' Metric.closedBall (0 : ℝ) (n : ℝ))

noncomputable def Cseq (V : ℝ → ℝ) : ℕ → ℝ
  | 0 => |Bseq V 0|
  | n + 1 => max (Cseq V n) |Bseq V (n + 1)|

noncomputable def Aseq (V : ℝ → ℝ) : ℕ → ℝ
  | 0 => Cseq V 0 + 1
  | n + 1 => 2 * Aseq V n + Cseq V (n + 1) + (n : ℝ) + 2

noncomputable def Lseq (V : ℝ → ℝ) (n : ℕ) : ℝ := Aseq V (n + 1) - Aseq V n

noncomputable def gseq (V : ℝ → ℝ) (n : ℕ) : ℝ := 1 / Lseq V n

noncomputable def dseq (V : ℝ → ℝ) (n : ℕ) : ℝ := gseq V n - gseq V (n + 1)

noncomputable def Gfun (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  gseq V 0 - ∑' k : ℕ, dseq V k * smoothTransition (t - Aseq V (k + 1) + 1)

noncomputable def Phifun (V : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, Gfun V s


variable {V : ℝ → ℝ}

lemma Cseq_nonneg : ∀ n : ℕ, 0 ≤ Cseq V n := by
  intro n
  induction n with
  | zero => exact abs_nonneg _
  | succ n ih => exact le_trans ih (le_max_left _ _)

lemma Cseq_mono : Monotone (Cseq V) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_max_left _ _

lemma Cseq_ge_abs (n : ℕ) : |Bseq V n| ≤ Cseq V n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

lemma Aseq_ge_one : ∀ n : ℕ, 1 ≤ Aseq V n := by
  intro n
  induction n with
  | zero =>
      have h := Cseq_nonneg (V := V) 0
      unfold Aseq
      linarith
  | succ n ih =>
      have h := Cseq_nonneg (V := V) (n + 1)
      have hn : (0 : ℝ) ≤ n := by positivity
      unfold Aseq
      linarith

lemma Aseq_succ_eq (n : ℕ) : Aseq V (n + 1) = 2 * Aseq V n + Cseq V (n + 1) + (n : ℝ) + 2 := rfl

lemma Lseq_eq (n : ℕ) : Lseq V n = Aseq V n + Cseq V (n + 1) + (n : ℝ) + 2 := by
  unfold Lseq
  rw [Aseq_succ_eq]
  ring

lemma Lseq_ge_three (n : ℕ) : 3 ≤ Lseq V n := by
  have hA := Aseq_ge_one (V := V) n
  have hC := Cseq_nonneg (V := V) (n + 1)
  have hn : (0 : ℝ) ≤ n := by positivity
  rw [Lseq_eq]
  linarith

lemma Lseq_lt_succ (n : ℕ) : Lseq V n < Lseq V (n + 1) := by
  have hC := Cseq_mono (V := V) (Nat.le_succ (n + 1))
  have hL := Lseq_ge_three (V := V) n
  have hA : Aseq V (n + 1) = Aseq V n + Lseq V n := by
    unfold Lseq
    ring
  rw [Lseq_eq] at hL
  rw [Lseq_eq (n + 1), hA, Lseq_eq n]
  have hn : (0 : ℝ) ≤ n := by positivity
  push_cast
  linarith

lemma Lseq_strictMono : StrictMono (Lseq V) :=
  strictMono_nat_of_lt_succ (Lseq_lt_succ (V := V))

lemma Aseq_lt_succ (n : ℕ) : Aseq V n < Aseq V (n + 1) := by
  have h := Lseq_ge_three (V := V) n
  unfold Lseq at h
  linarith

lemma Aseq_strictMono : StrictMono (Aseq V) :=
  strictMono_nat_of_lt_succ (Aseq_lt_succ (V := V))

lemma Aseq_mono : Monotone (Aseq V) := Aseq_strictMono.monotone

lemma Aseq_lower (n : ℕ) : Aseq V 0 + 3 * (n : ℝ) ≤ Aseq V n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hL := Lseq_ge_three (V := V) n
      unfold Lseq at hL
      push_cast
      linarith

lemma Aseq_tendsto : Tendsto (Aseq V) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - Aseq V 0) / 3)
  refine ⟨n, fun m hm => ?_⟩
  have h1 := Aseq_lower (V := V) m
  have h2 : (n : ℝ) ≤ m := by exact_mod_cast hm
  have h3 : (b - Aseq V 0) / 3 < n := hn
  linarith

lemma Cseq_le_Aseq (n : ℕ) : Cseq V n ≤ Aseq V n := by
  induction n with
  | zero =>
      unfold Aseq
      linarith [abs_nonneg (Bseq V 0)]
  | succ n ih =>
      have hA := Aseq_ge_one (V := V) n
      have hn : (0 : ℝ) ≤ n := by positivity
      rw [Aseq_succ_eq]
      linarith

lemma abs_Bseq_le_Aseq (n : ℕ) : |Bseq V n| ≤ Aseq V n :=
  le_trans (Cseq_ge_abs n) (Cseq_le_Aseq n)


lemma Bseq_upper {V : ℝ → ℝ} (hV : Continuous V) (n : ℕ) {x : ℝ}
    (hx : x ∈ Metric.closedBall (0 : ℝ) (n : ℝ)) : V x ≤ Bseq V n := by
  have hcomp : IsCompact (V '' Metric.closedBall (0 : ℝ) (n : ℝ)) :=
    (isCompact_closedBall _ _).image hV
  exact le_csSup hcomp.bddAbove (Set.mem_image_of_mem V hx)

lemma Bseq_le_Aseq (n : ℕ) : Bseq V n ≤ Aseq V n :=
  le_trans (le_abs_self _) (abs_Bseq_le_Aseq n)


lemma Lseq_pos (n : ℕ) : 0 < Lseq V n :=
  lt_of_lt_of_le (by norm_num) (Lseq_ge_three n)

lemma gseq_pos (n : ℕ) : 0 < gseq V n :=
  one_div_pos.mpr (Lseq_pos n)

lemma gseq_strictAnti : StrictAnti (gseq V) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact one_div_lt_one_div_of_lt (Lseq_pos n) (Lseq_lt_succ n)

lemma gseq_antitone : Antitone (gseq V) := gseq_strictAnti.antitone

lemma dseq_pos (n : ℕ) : 0 < dseq V n :=
  sub_pos.mpr (gseq_strictAnti (Nat.lt_succ_self n))

lemma dseq_nonneg (n : ℕ) : 0 ≤ dseq V n := (dseq_pos n).le

lemma G_eq_of_lt {t : ℝ} {N : ℕ} (ht : t < Aseq V (N + 1) - 1) :
    Gfun V t = gseq V 0 - ∑ k ∈ Finset.range N,
      dseq V k * smoothTransition (t - Aseq V (k + 1) + 1) := by
  unfold Gfun
  congr 1
  apply tsum_eq_sum
  intro k hk
  have hkN : N ≤ k := by
    simpa using hk
  have hA : Aseq V (N + 1) ≤ Aseq V (k + 1) :=
    Aseq_mono (Nat.succ_le_succ hkN)
  have hlt : t - Aseq V (k + 1) + 1 < 0 := by linarith
  rw [smoothTransition.zero_of_nonpos hlt.le, mul_zero]

lemma exists_N_of_lt (t : ℝ) : ∃ N : ℕ, t < Aseq V (N + 1) - 1 := by
  have h := Aseq_tendsto (V := V)
  rw [tendsto_atTop_atTop] at h
  obtain ⟨N, hN⟩ := h (t + 2)
  refine ⟨N, ?_⟩
  have h2 := hN (N + 1) (Nat.le_succ N)
  have hmono := Aseq_mono (V := V) (Nat.le_succ N)
  linarith

lemma G_eq_finite (t : ℝ) : ∃ N : ℕ, Gfun V t = gseq V 0 - ∑ k ∈ Finset.range N,
      dseq V k * smoothTransition (t - Aseq V (k + 1) + 1) :=
  ⟨(exists_N_of_lt (V := V) t).choose, G_eq_of_lt (V := V) (exists_N_of_lt (V := V) t).choose_spec⟩

lemma sum_range_dseq (N : ℕ) : ∑ k ∈ Finset.range N, dseq V k = gseq V 0 - gseq V N := by
  unfold dseq
  exact Finset.sum_range_sub' (fun k => gseq V k) N


lemma G_pos (t : ℝ) : 0 < Gfun V t := by
  obtain ⟨N, hN⟩ := exists_N_of_lt (V := V) t
  rw [G_eq_of_lt hN]
  have hsum : ∑ k ∈ Finset.range N,
        dseq V k * smoothTransition (t - Aseq V (k + 1) + 1) ≤
      ∑ k ∈ Finset.range N, dseq V k := by
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_of_le_one_right (dseq_nonneg k) (smoothTransition.le_one _)
  rw [sum_range_dseq] at hsum
  have hg := gseq_pos (V := V) N
  linarith

lemma G_antitone : Antitone (Gfun V) := by
  intro s t hst
  obtain ⟨N, hN⟩ := exists_N_of_lt (V := V) t
  have hsN : s < Aseq V (N + 1) - 1 := lt_of_le_of_lt hst hN
  rw [G_eq_of_lt hsN, G_eq_of_lt hN]
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (dseq_nonneg k)
  apply smoothTransition.monotone
  linarith

lemma G_contDiff : ContDiff ℝ 2 (Gfun V) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  obtain ⟨N, hN⟩ := exists_N_of_lt (V := V) t
  have hfin : ContDiffAt ℝ 2 (fun s : ℝ => gseq V 0 - ∑ k ∈ Finset.range N,
        dseq V k * smoothTransition (s - Aseq V (k + 1) + 1)) t := by
    apply ContDiffAt.sub contDiffAt_const
    apply ContDiffAt.sum
    intro k hk
    fun_prop
  apply hfin.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hN] with s hs
  exact G_eq_of_lt hs

lemma G_continuous : Continuous (Gfun V) := G_contDiff.continuous

lemma G_deriv_nonpos (t : ℝ) : deriv (Gfun V) t ≤ 0 :=
  G_antitone.deriv_nonpos


lemma G_on_interval {s : ℝ} {n : ℕ} (hs : s ∈ Set.Icc (Aseq V n) (Aseq V (n + 1))) :
    Gfun V s = gseq V n - dseq V n * smoothTransition (s - Aseq V (n + 1) + 1) := by
  have hL := Lseq_ge_three (V := V) (n + 1)
  unfold Lseq at hL
  have hlt : s < Aseq V ((n + 1) + 1) - 1 := by
    have hs2 := hs.2
    linarith
  have hloc := G_eq_of_lt (V := V) (N := n + 1) hlt
  rw [hloc, Finset.sum_range_succ]
  have hS : ∀ k ∈ Finset.range n, smoothTransition (s - Aseq V (k + 1) + 1) = 1 := by
    intro k hk
    have hklt := Finset.mem_range.mp hk
    have hAj : Aseq V (k + 1) ≤ Aseq V n :=
      Aseq_mono (Nat.succ_le_iff.mpr hklt)
    have hge : (1 : ℝ) ≤ s - Aseq V (k + 1) + 1 := by
      have hs1 := hs.1
      linarith
    exact smoothTransition.one_of_one_le hge
  have hsum : ∑ k ∈ Finset.range n,
        dseq V k * smoothTransition (s - Aseq V (k + 1) + 1) = gseq V 0 - gseq V n := by
    rw [← sum_range_dseq (V := V) n]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hS k hk, mul_one]
  rw [hsum]
  ring

lemma G_le_on_interval {s : ℝ} {n : ℕ} (hs : s ∈ Set.Icc (Aseq V n) (Aseq V (n + 1))) :
    Gfun V s ≤ gseq V n := by
  rw [G_on_interval hs]
  have hd := dseq_nonneg (V := V) n
  have hS := smoothTransition.nonneg (s - Aseq V (n + 1) + 1)
  nlinarith

lemma G_eq_on_subinterval {s : ℝ} {n : ℕ}
    (hs : s ∈ Set.Icc (Aseq V n) (Aseq V (n + 1) - 1)) : Gfun V s = gseq V n := by
  have hsI : s ∈ Set.Icc (Aseq V n) (Aseq V (n + 1)) := by
    have hL := Lseq_ge_three (V := V) n
    unfold Lseq at hL
    exact ⟨hs.1, by linarith [hs.2]⟩
  rw [G_on_interval hsI]
  have harg : s - Aseq V (n + 1) + 1 ≤ 0 := by linarith [hs.2]
  rw [smoothTransition.zero_of_nonpos harg, mul_zero, sub_zero]


lemma Phifun_hasDerivAt (t : ℝ) : HasDerivAt (Phifun V) (Gfun V t) t := by
  unfold Phifun
  exact intervalIntegral.integral_hasDerivAt_right
    (G_continuous.intervalIntegrable _ _)
    (G_continuous.stronglyMeasurableAtFilter _ _)
    G_continuous.continuousAt

lemma Phifun_deriv : deriv (Phifun V) = Gfun V :=
  funext fun t => (Phifun_hasDerivAt t).deriv

lemma Phifun_differentiable : Differentiable ℝ (Phifun V) :=
  fun t => (Phifun_hasDerivAt t).differentiableAt

lemma Phifun_contDiff : ContDiff ℝ 2 (Phifun V) := by
  change ContDiff ℝ ((1 : ℕ∞ω) + 1) (Phifun V)
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨Phifun_differentiable, by simp, ?_⟩
  rw [Phifun_deriv]
  exact G_contDiff.of_le (by norm_num)

lemma Phifun_mono : Monotone (Phifun V) := by
  apply monotone_of_deriv_nonneg Phifun_differentiable
  intro t
  rw [Phifun_deriv]
  exact (G_pos t).le

lemma Phifun_concave_ineq {t : ℝ} (ht : 0 ≤ t) : t * Gfun V t ≤ Phifun V t := by
  unfold Phifun
  have h : (∫ s in (0 : ℝ)..t, (fun _ => Gfun V t) s) ≤
      ∫ s in (0 : ℝ)..t, Gfun V s :=
    intervalIntegral.integral_mono_on ht intervalIntegrable_const
      (G_continuous.intervalIntegrable _ _)
      (fun s hs => G_antitone hs.2)
  simpa using h

lemma Phifun_zero : Phifun V 0 = 0 := by
  unfold Phifun
  simp


lemma Phifun_sub_eq (a b : ℝ) :
    Phifun V b - Phifun V a = ∫ s in a..b, Gfun V s := by
  unfold Phifun
  exact intervalIntegral.integral_interval_sub_left
    (G_continuous.intervalIntegrable _ _) (G_continuous.intervalIntegrable _ _)

lemma increment_lower (n : ℕ) :
    (2 : ℝ) / 3 ≤ Phifun V (Aseq V (n + 1)) - Phifun V (Aseq V n) := by
  rw [Phifun_sub_eq]
  have hL := Lseq_ge_three (V := V) n
  have hLp := Lseq_pos (V := V) n
  have hAB : Aseq V n ≤ Aseq V (n + 1) - 1 := by
    unfold Lseq at hL
    linarith
  have hf : 0 ≤ᵐ[volume.restrict (Set.Ioc (Aseq V n) (Aseq V (n + 1)))] Gfun V := by
    filter_upwards with s
    exact (G_pos s).le
  have hfi : IntervalIntegrable (Gfun V) volume (Aseq V n) (Aseq V (n + 1)) :=
    G_continuous.intervalIntegrable _ _
  have hsub := intervalIntegral.integral_mono_interval (le_refl (Aseq V n)) hAB
    (by linarith) hf hfi
  have hconst : ∫ s in Aseq V n..Aseq V (n + 1) - 1, Gfun V s =
      ((Aseq V (n + 1) - 1) - Aseq V n) * gseq V n := by
    rw [intervalIntegral.integral_congr (fun s hs =>
      G_eq_on_subinterval (by rwa [Set.uIcc_of_le hAB] at hs))]
    simp
  have hdist : (Aseq V (n + 1) - 1) - Aseq V n = Lseq V n - 1 := by
    unfold Lseq
    ring
  have h1 : (1 : ℝ) / Lseq V n ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) hL
  have h2 : (Lseq V n - 1) * gseq V n = 1 - 1 / Lseq V n := by
    unfold gseq
    field_simp [hLp.ne']
  rw [hdist] at hconst
  linarith

lemma increment_upper (n : ℕ) :
    Phifun V (Aseq V (n + 1)) - Phifun V (Aseq V n) ≤ 1 := by
  rw [Phifun_sub_eq]
  have hAB : Aseq V n ≤ Aseq V (n + 1) := Aseq_mono (Nat.le_succ n)
  have h : (∫ s in Aseq V n..Aseq V (n + 1), Gfun V s) ≤
      ∫ s in Aseq V n..Aseq V (n + 1), (fun _ => gseq V n) s :=
    intervalIntegral.integral_mono_on hAB
      (G_continuous.intervalIntegrable _ _) intervalIntegrable_const
      (fun s hs => G_le_on_interval hs)
  have hLp := Lseq_pos (V := V) n
  have hAsub : Aseq V (n + 1) - Aseq V n ≠ 0 := by
    unfold Lseq at hLp
    exact hLp.ne'
  have h3 : (Aseq V (n + 1) - Aseq V n) * gseq V n = 1 := by
    unfold gseq Lseq
    simpa [one_div] using mul_inv_cancel₀ hAsub
  have hsimp : (∫ s in Aseq V n..Aseq V (n + 1), (fun _ => gseq V n) s) =
      (Aseq V (n + 1) - Aseq V n) * gseq V n := by
    simp
  rw [hsimp] at h
  linarith

lemma Phifun_A_lower (n : ℕ) : (2 : ℝ) / 3 * n ≤ Phifun V (Aseq V n) := by
  induction n with
  | zero =>
      have hA := Aseq_ge_one (V := V) 0
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..Aseq V 0, Gfun V s :=
        intervalIntegral.integral_nonneg (le_trans (by norm_num) hA)
          (fun s hs => (G_pos s).le)
      simpa [Phifun] using hnn
  | succ n ih =>
      have h := increment_lower (V := V) n
      push_cast
      linarith

lemma Phifun_A_upper (n : ℕ) : Phifun V (Aseq V n) ≤ Phifun V (Aseq V 0) + n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h := increment_upper (V := V) n
      push_cast
      linarith


lemma Phifun_tendsto : Tendsto (Phifun V) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt (b * 3 / 2)
  refine ⟨Aseq V n, fun t ht => ?_⟩
  have hmono := Phifun_mono (V := V) ht
  have hlow := Phifun_A_lower (V := V) n
  have hnn : b ≤ (2 : ℝ) / 3 * n := by linarith
  linarith

lemma Phifun_growth (hV : Continuous V) (x : ℝ) :
    Phifun V (V x) ≤ Phifun V (Aseq V 0) + (|x| + 1) := by
  let n := ⌈|x|⌉₊
  have habs : |x| ≤ (n : ℝ) := Nat.le_ceil _
  have hx : x ∈ Metric.closedBall (0 : ℝ) (n : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact habs
  have hVle := Bseq_upper hV n hx
  have hVA := le_trans hVle (Bseq_le_Aseq n)
  have hmono := Phifun_mono (V := V) hVA
  have hupper := Phifun_A_upper (V := V) n
  have hnlt := Nat.ceil_lt_add_one (abs_nonneg x)
  have hnle : (n : ℝ) ≤ |x| + 1 := le_of_lt hnlt
  linarith


lemma exists_poly_witness {a b V : ℝ → ℝ} (hVcd : ContDiff ℝ 2 V)
    (hVtop : Tendsto V (cocompact ℝ) atTop) (hVnn : ∀ x, 0 ≤ V x)
    {c : ℝ} (hc : 0 < c) (hgen : ∀ x, generator a b V x ≤ c * V x) :
    ∃ W : ℝ → ℝ, IsLyapunovWitness a b W ∧ HasPolynomialGrowth W := by
  refine ⟨Phifun V ∘ V, ?_, ?_⟩
  · refine ⟨Phifun_contDiff.comp hVcd, ⟨c, hc, ?_⟩, Phifun_tendsto.comp hVtop⟩
    intro x
    have hgen' : a x * deriv V x + b x ^ 2 / 2 * iteratedDeriv 2 V x ≤ c * V x := hgen x
    have hφ' : 0 ≤ deriv (Phifun V) (V x) := by
      rw [Phifun_deriv]
      exact (G_pos _).le
    have hφ'' : iteratedDeriv 2 (Phifun V) (V x) ≤ 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, Phifun_deriv]
      exact G_deriv_nonpos _
    have hWderiv : deriv (Phifun V ∘ V) x = deriv (Phifun V) (V x) * deriv V x :=
      deriv_comp x Phifun_differentiable.differentiableAt
        ((hVcd.differentiable (by norm_num)).differentiableAt)
    have hWiter : iteratedDeriv 2 (Phifun V ∘ V) x =
        (deriv V x) ^ 2 * iteratedDeriv 2 (Phifun V) (V x) +
          iteratedDeriv 2 V x * deriv (Phifun V) (V x) := by
      have h := iteratedDeriv_scomp_two (g := Phifun V) (f := V) (x := x)
        Phifun_contDiff.contDiffAt hVcd.contDiffAt
      simpa [smul_eq_mul] using h
    unfold generator
    rw [hWderiv, hWiter]
    have h1 : deriv (Phifun V) (V x) *
        (a x * deriv V x + b x ^ 2 / 2 * iteratedDeriv 2 V x) ≤
        deriv (Phifun V) (V x) * (c * V x) :=
      mul_le_mul_of_nonneg_left hgen' hφ'
    have h2 : b x ^ 2 / 2 * ((deriv V x) ^ 2 * iteratedDeriv 2 (Phifun V) (V x)) ≤ 0 := by
      have hb : 0 ≤ b x ^ 2 / 2 := by positivity
      have hsq : 0 ≤ (deriv V x) ^ 2 := sq_nonneg _
      exact mul_nonpos_of_nonneg_of_nonpos hb
        (mul_nonpos_of_nonneg_of_nonpos hsq hφ'')
    have hconc : V x * deriv (Phifun V) (V x) ≤ Phifun V (V x) := by
      have h := Phifun_concave_ineq (V := V) (hVnn x)
      rwa [← Phifun_deriv] at h
    have h3 : deriv (Phifun V) (V x) * (c * V x) ≤ c * Phifun V (V x) := by
      have h4 : c * (V x * deriv (Phifun V) (V x)) ≤ c * Phifun V (V x) :=
        mul_le_mul_of_nonneg_left hconc hc.le
      calc deriv (Phifun V) (V x) * (c * V x)
          = c * (V x * deriv (Phifun V) (V x)) := by ring
        _ ≤ c * Phifun V (V x) := h4
    have hLHS : a x * (deriv (Phifun V) (V x) * deriv V x) +
          b x ^ 2 / 2 * ((deriv V x) ^ 2 * iteratedDeriv 2 (Phifun V) (V x) +
            iteratedDeriv 2 V x * deriv (Phifun V) (V x)) =
        deriv (Phifun V) (V x) *
            (a x * deriv V x + b x ^ 2 / 2 * iteratedDeriv 2 V x) +
          b x ^ 2 / 2 * ((deriv V x) ^ 2 * iteratedDeriv 2 (Phifun V) (V x)) := by ring
    rw [hLHS]
    have hcomp : (Phifun V ∘ V) x = Phifun V (V x) := rfl
    rw [hcomp]
    linarith
  · refine ⟨1, |Phifun V (Aseq V 0)| + 1, by positivity,
      Filter.Eventually.of_forall fun x => ?_⟩
    have hg := Phifun_growth (V := V) hVcd.continuous x
    have habs : Phifun V (Aseq V 0) ≤ |Phifun V (Aseq V 0)| := le_abs_self _
    have habs_nonneg : 0 ≤ |Phifun V (Aseq V 0)| := abs_nonneg _
    have hone : (1 : ℝ) ≤ 1 + |x| := by linarith [abs_nonneg x]
    have hmul : |Phifun V (Aseq V 0)| ≤ |Phifun V (Aseq V 0)| * (1 + |x|) :=
      le_mul_of_one_le_right habs_nonneg hone
    calc (Phifun V ∘ V) x = Phifun V (V x) := rfl
      _ ≤ Phifun V (Aseq V 0) + (|x| + 1) := hg
      _ = Phifun V (Aseq V 0) + (1 + |x|) := by ring
      _ ≤ |Phifun V (Aseq V 0)| + (1 + |x|) := by linarith
      _ ≤ |Phifun V (Aseq V 0)| * (1 + |x|) + (1 + |x|) := by linarith
      _ = (|Phifun V (Aseq V 0)| + 1) * (1 + |x|) := by ring
      _ = (|Phifun V (Aseq V 0)| + 1) * (1 + |x|) ^ 1 := by simp

end SlowConcave

theorem Task.claim_fails : ¬ Src.S_mo_137610.Claim := by
  intro h
  rcases h with ⟨a, b, hcoeff, ⟨V, hwit⟩, hno⟩
  rcases hwit with ⟨hVcd, ⟨c, hc, hgen⟩, hVtop⟩
  have hbdd : ∃ m : ℝ, ∀ x, m ≤ V x := by
    have hev := hVtop.eventually (eventually_ge_atTop (0 : ℝ))
    rw [Filter.eventually_iff_exists_mem] at hev
    obtain ⟨s, hs, hsub⟩ := hev
    obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.mp hs
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · refine ⟨0, fun x => ?_⟩
      apply hsub
      apply hKs
      simp [hKe]
    · obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hKne hVcd.continuous.continuousOn
      refine ⟨min (V x0) 0, fun x => ?_⟩
      by_cases hxK : x ∈ K
      · exact le_trans (min_le_left _ _) (hmin hxK)
      · have hout : 0 ≤ V x := by
          apply hsub
          apply hKs
          exact hxK
        exact le_trans (min_le_right _ _) hout
  obtain ⟨m, hm⟩ := hbdd
  let d := max 0 (-m)
  have hd0 : 0 ≤ d := le_max_left _ _
  have hdm : -m ≤ d := le_max_right _ _
  let V' : ℝ → ℝ := fun x => V x + d
  have hV'cd : ContDiff ℝ 2 V' := hVcd.add contDiff_const
  have hV'top : Tendsto V' (cocompact ℝ) atTop :=
    tendsto_atTop_mono (fun x => le_add_of_nonneg_right hd0) hVtop
  have hV'nn : ∀ x, 0 ≤ V' x := by
    intro x
    have := hm x
    dsimp [V']
    linarith
  have hV'gen : ∀ x, generator a b V' x ≤ c * V' x := by
    intro x
    have hgen' : a x * deriv V x + b x ^ 2 / 2 * iteratedDeriv 2 V x ≤ c * V x := hgen x
    have hxle : V x ≤ V' x := le_add_of_nonneg_right hd0
    have hcV : c * V x ≤ c * V' x := mul_le_mul_of_nonneg_left hxle hc.le
    have hderiv : deriv V' x = deriv V x := deriv_add_const _
    have hiter : iteratedDeriv 2 V' x = iteratedDeriv 2 V x := by
      have heq : (fun z => V z + d) = (fun z => d + V z) :=
        funext fun z => add_comm _ _
      change iteratedDeriv 2 (fun z => V z + d) x = _
      rw [heq]
      exact iteratedDeriv_const_add (f := V) (n := 2) (x := x) (c := d) (by norm_num)
    dsimp [generator]
    rw [hderiv, hiter]
    linarith
  obtain ⟨W, hW, hWg⟩ := SlowConcave.exists_poly_witness hV'cd hV'top hV'nn hc hV'gen
  exact hno ⟨W, hW, hWg⟩

namespace Src.S_mo_137610.Bridge

lemma eventually_cocompact_iff {p : ℝ → Prop} :
    (∀ᶠ x in cocompact ℝ, p x) ↔ ∃ R : ℝ, ∀ x : ℝ, R < |x| → p x := by
  rw [cocompact_eq_atBot_atTop, ← comap_abs_atTop, Filter.eventually_comap, Filter.eventually_atTop]
  constructor
  · rintro ⟨R, hR⟩
    exact ⟨R, fun x hx => hR |x| hx.le x rfl⟩
  · rintro ⟨R, hR⟩
    exact ⟨R + 1, fun r hr x hx => hR x (by rw [hx]; linarith)⟩

lemma tendsto_cocompact_iff {V : ℝ → ℝ} :
    Tendsto V (cocompact ℝ) atTop ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x : ℝ, R < |x| → M ≤ V x := by
  rw [Filter.tendsto_atTop]
  exact forall_congr' fun M => eventually_cocompact_iff (p := fun x => M ≤ V x)

lemma iteratedDeriv_two_eq (V : ℝ → ℝ) : iteratedDeriv 2 V = deriv (deriv V) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

lemma isLyapunov_iff (a b V : ℝ → ℝ) :
    OMA.S_mo_137610.IsLyapunov a b V ↔ IsLyapunovWitness a b V := by
  unfold OMA.S_mo_137610.IsLyapunov IsLyapunovWitness generator
  rw [iteratedDeriv_two_eq, tendsto_cocompact_iff]

lemma localCoefficientBounds_of {a b : ℝ → ℝ}
    (h : ∀ R : ℝ, 0 < R → ∃ K : ℝ,
      (∀ x y : ℝ, |x| < R → |y| < R → |a x - a y| + |b x - b y| ≤ K * |x - y|) ∧
      (∀ x : ℝ, |x| < R → |a x| + |b x| ≤ K * (1 + |x|))) :
    LocalCoefficientBounds a b := by
  intro R hR
  obtain ⟨K, h1, h2⟩ := h R hR
  refine ⟨max K 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun x hx y hy => ?_, fun x hx => ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx hy
    calc |a x - a y| + |b x - b y| ≤ K * |x - y| := h1 x y hx hy
      _ ≤ max K 1 * |x - y| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    calc |a x| + |b x| ≤ K * (1 + |x|) := h2 x hx
      _ ≤ max K 1 * (1 + |x|) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [abs_nonneg x])

end Src.S_mo_137610.Bridge

open Src.S_mo_137610.Bridge in
theorem OMA.solution : type_of% @OMA.S_mo_137610.main := by
  intro a b hab hV
  obtain ⟨V, hV⟩ := hV
  obtain ⟨W, hW, n, C, hC, hev⟩ : ∃ W : ℝ → ℝ, IsLyapunovWitness a b W ∧ HasPolynomialGrowth W := by
    by_contra hno
    exact Task.claim_fails
      ⟨a, b, localCoefficientBounds_of hab, ⟨V, (isLyapunov_iff a b V).1 hV⟩, hno⟩
  refine ⟨W, (isLyapunov_iff a b W).2 hW, ?_⟩
  obtain ⟨hWcd, -, hWtop⟩ := hW
  have hev2 : ∀ᶠ x in cocompact ℝ, |W x| ≤ C * (1 + |x|) ^ n := by
    filter_upwards [hev, hWtop.eventually (eventually_ge_atTop 0)] with x h1 h2
    rwa [abs_of_nonneg h2]
  obtain ⟨R, hR⟩ := eventually_cocompact_iff.1 hev2
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : ℝ) R).exists_bound_of_continuousOn hWcd.continuous.continuousOn
  have hD : 0 ≤ max C (max M 0) := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨n, max C (max M 0), fun x => ?_⟩
  have hpow : 1 ≤ (1 + |x|) ^ n := one_le_pow₀ (by linarith [abs_nonneg x])
  by_cases hx : R < |x|
  · exact (hR x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hxb : x ∈ Metric.closedBall (0 : ℝ) R := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      linarith
    have hMx := hM x hxb
    rw [Real.norm_eq_abs] at hMx
    calc |W x| ≤ M := hMx
      _ ≤ max C (max M 0) := le_trans (le_max_left _ _) (le_max_right _ _)
      _ ≤ max C (max M 0) * (1 + |x|) ^ n := le_mul_of_one_le_right hD hpow
