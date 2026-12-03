import OMAStatements.S_mo_390702

open OMA.S_mo_390702
open Filter Topology

namespace HahnCounterexample

abbrev PosRat := {q : ℚ // 0 < q}

noncomputable def smallExponent (n : ℕ) : PosRat :=
  ⟨(1 / 2 : ℚ) ^ n, by positivity⟩

lemma smallExponent_le (n : ℕ) : (smallExponent n).val ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma smallExponent_injective : Function.Injective smallExponent := by
  intro m n h
  have hs : StrictAnti (fun n : ℕ => (1 / 2 : ℚ) ^ n) :=
    pow_right_strictAnti₀ (by norm_num) (by norm_num)
  exact hs.injective (congrArg Subtype.val h)

noncomputable def pnatEquiv : ℕ ≃ PNat where
  toFun := Nat.succPNat
  invFun n := (n : ℕ) - 1
  left_inv n := by simp
  right_inv n := by
    apply Subtype.ext
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt n.property)

noncomputable def posEnum : ℕ ≃ PosRat := by
  classical
  let s : Set PosRat := Set.range smallExponent
  letI : DecidablePred s := Classical.decPred s
  have hInf : Infinite (↑sᶜ) := by
    let g : ℕ → ↑sᶜ := fun n =>
      ⟨⟨(n : ℚ) + 2, by positivity⟩, by
        rintro ⟨m, hm⟩
        have hn : (0 : ℚ) ≤ n := by positivity
        have he : (smallExponent m).val = (n : ℚ) + 2 := congrArg Subtype.val hm
        linarith [smallExponent_le m]⟩
    exact Infinite.of_injective g (by
      intro m n h
      have he : (m : ℚ) + 2 = (n : ℚ) + 2 := congrArg (fun x : ↑sᶜ => x.val.val) h
      exact_mod_cast (add_right_cancel he))
  let e : ℕ ≃ ↑sᶜ := Classical.choice inferInstance
  exact Equiv.natSumNatEquivNat.symm.trans
    (((Equiv.ofInjective smallExponent smallExponent_injective).sumCongr e).trans (Equiv.sumCompl s))

lemma posEnum_even (n : ℕ) : posEnum (2 * n) = smallExponent n := by
  have h : Equiv.natSumNatEquivNat (Sum.inl n) = 2 * n := by simp
  unfold posEnum
  simp only [Equiv.trans_apply]
  rw [← h, Equiv.symm_apply_apply]
  rfl

noncomputable def f : Enumeration := pnatEquiv.symm.trans posEnum

lemma f_even (n : ℕ) : f (Nat.succPNat (2 * n)) = smallExponent n := by
  change posEnum (pnatEquiv.symm (pnatEquiv (2 * n))) = _
  rw [Equiv.symm_apply_apply, posEnum_even]

noncomputable def a (n : ℕ) : ℂ := (-1 : ℂ) ^ n * (1 / ((n : ℂ) + 1))

lemma norm_a (n : ℕ) : ‖a n‖ = 1 / ((n : ℝ) + 1) := by
  have h : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
  simp [a, norm_pow, h]

lemma alternating_limit : ∃ L : ℂ,
    Tendsto (fun N : ℕ => (Finset.range N).sum a) atTop (𝓝 L) := by
  have ha : Antitone (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    intro m n h
    dsimp
    gcongr
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨L, hL⟩ := ha.tendsto_alternating_series_of_tendsto_zero ht
  refine ⟨(L : ℂ), ?_⟩
  change Tendsto (fun N : ℕ => (Finset.range N).sum
    (fun n : ℕ => (-1 : ℂ) ^ n * (1 / ((n : ℂ) + 1)))) atTop (𝓝 (L : ℂ))
  simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hL

noncomputable def w (z : ℂ) (n : ℕ) : ℂ := z ^ ((smallExponent n).val : ℂ)

lemma pow_error_summable (z : ℂ) (hz : z ≠ 0) :
    Summable (fun n => a n * (w z n - 1)) := by
  let u : ℕ → ℂ := fun n => Complex.log z * (1 / 2 : ℂ) ^ n
  have hu (n : ℕ) : ‖u n‖ = ‖Complex.log z‖ * (1 / 2 : ℝ) ^ n := by
    simp [u, norm_pow]
  have hw (n : ℕ) : w z n = Complex.exp (u n) := by
    rw [w, Complex.cpow_def_of_ne_zero hz]
    simp [u, smallExponent]
  have hg : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  have hu0 : Tendsto (fun n => ‖u n‖) atTop (𝓝 0) := by
    simp only [hu]
    simpa using tendsto_const_nhds.mul hg.tendsto_atTop_zero
  refine (hg.mul_left (2 * ‖Complex.log z‖)).of_norm_bounded_eventually_nat ?_
  filter_upwards [hu0.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn
  have h := Complex.locally_lipschitz_exp (r := 1) zero_le_one le_rfl 0 (u n) (by simpa using hn)
  have hh : ‖Complex.exp (u n) - 1‖ ≤ 2 * ‖u n‖ := by
    simpa [one_add_one_eq_two] using h
  have ha : ‖a n‖ ≤ 1 := by
    rw [norm_a, div_le_iff₀ (by positivity)]
    simp
  calc
    ‖a n * (w z n - 1)‖ ≤ ‖w z n - 1‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ha
    _ ≤ 2 * ‖u n‖ := by rwa [hw]
    _ = (2 * ‖Complex.log z‖) * (1 / 2 : ℝ) ^ n := by rw [hu, mul_assoc]

lemma compressed_limit (z : ℂ) (hz : z ≠ 0) : ∃ L : ℂ,
    Tendsto (fun N : ℕ => (Finset.range N).sum (fun n => a n * w z n)) atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := alternating_limit
  obtain ⟨M, hM⟩ := pow_error_summable z hz
  refine ⟨L + M, ?_⟩
  convert hL.add hM.tendsto_sum_nat using 1
  ext N
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  ring

noncomputable def c (n : PNat) : ℂ :=
  let k := (n : ℕ) - 1
  if k % 2 = 0 then a (k / 2) else 0

lemma term_eq (z : ℂ) (k : ℕ) :
    seriesTerm f c z (Nat.succPNat k) =
      if k % 2 = 0 then a (k / 2) * w z (k / 2) else 0 := by
  by_cases h : k % 2 = 0
  · have hk : k = 2 * (k / 2) := by omega
    have hf : f (Nat.succPNat k) = smallExponent (k / 2) := by rw [← f_even, ← hk]
    simp [seriesTerm, c, h, hf, w]
  · simp [seriesTerm, c, h]

lemma sum_insert_zero (b : ℕ → ℂ) (N : ℕ) :
    (Finset.range N).sum (fun k => if k % 2 = 0 then b (k / 2) else 0) =
      (Finset.range ((N + 1) / 2)).sum b := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : N % 2 = 0
    · rw [if_pos h, show (N + 1 + 1) / 2 = (N + 1) / 2 + 1 by omega,
        Finset.sum_range_succ, show N / 2 = (N + 1) / 2 by omega]
    · rw [if_neg h, add_zero, show (N + 1 + 1) / 2 = (N + 1) / 2 by omega]

lemma convergence_eq : convergenceSet f c = Complex.slitPlane := by
  ext z
  constructor
  · exact fun h => h.1
  · intro hz
    refine ⟨hz, ?_⟩
    obtain ⟨L, hL⟩ := compressed_limit z (Complex.slitPlane_ne_zero hz)
    have hT : Tendsto (fun N : ℕ => (N + 1) / 2) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop (2 * b)] with N hN
      omega
    refine ⟨L, ?_⟩
    have he (N : ℕ) := sum_insert_zero (fun n => a n * w z n) N
    simpa only [Function.comp_def, term_eq, ← he] using hL.comp hT

lemma not_absolute_at_one : (1 : ℂ) ∉ absoluteConvergenceSet f c := by
  intro h
  have hi : Function.Injective (fun n : ℕ => Nat.succPNat (2 * n)) := by
    intro m n hmn
    have hh := congrArg (fun k : PNat => (k : ℕ)) hmn
    simp at hh
    omega
  have hs := h.2.comp_injective hi
  have he (n : ℕ) : ‖seriesTerm f c 1 (Nat.succPNat (2 * n))‖ = 1 / ((n : ℝ) + 1) := by
    simp [term_eq, w, norm_a]
  simp only [Function.comp_def, he] at hs
  apply Real.not_summable_one_div_natCast
  exact (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add] using hs)

end HahnCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390702.main) := by
  intro h
  have hi : (1 : ℂ) ∈ interior (convergenceSet HahnCounterexample.f HahnCounterexample.c) := by
    rw [HahnCounterexample.convergence_eq, Complex.isOpen_slitPlane.interior_eq]
    exact Complex.one_mem_slitPlane
  have hb := (h.1 _ _ ⟨1, hi⟩).1 ⟨interior_subset hi, HahnCounterexample.not_absolute_at_one⟩
  exact hb.2 hi