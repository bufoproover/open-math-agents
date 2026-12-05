import OMAStatements.S_mo_180445

namespace Src.S_mo_180445

open MeasureTheory
open scoped BigOperators

def Claim : Prop :=
    ∀ (α β : ℝ), 0 < α → 0 < β → ∀ N : ℕ,
      ∃ n : ℕ, N < n ∧
        ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧
          ENNReal.ofReal (1 / Real.rpow (n : ℝ) β) <
            ((volume : Measure ℝ).restrict (Set.Icc 0 1))
              {u : ℝ | Real.rpow (Real.log (n : ℝ)) α ≤
                ‖∑ k : Fin n, x k *
                  Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I *
                    (u : ℂ) * (k.val : ℂ) ^ (2 : ℕ))‖} 

end Src.S_mo_180445

open MeasureTheory
open scoped BigOperators

theorem Task.claim_holds : Src.S_mo_180445.Claim := by
  intro α β hα hβ N
  -- Choose K with K*β > 2.
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / β)
  have hβ2 : (0:ℝ) < 2 / β := div_pos (by norm_num) hβ
  have hKposR : (0:ℝ) < K := lt_trans hβ2 hK
  have hKne : K ≠ 0 := by exact_mod_cast ne_of_gt hKposR
  have hKβ : 2 < (K:ℝ) * β := (div_lt_iff₀ hβ).mp hK
  have hExp : 0 < (K:ℝ) * β - 2 := sub_pos.2 hKβ
  -- Eventually facts in m.
  have hP1 : ∀ᶠ m:ℕ in Filter.atTop, N < m ^ K :=
    (Filter.tendsto_pow_atTop hKne).eventually_gt_atTop N
  have hP4 : ∀ᶠ m:ℕ in Filter.atTop, 6 < (m:ℝ) ^ ((K:ℝ) * β - 2) :=
    ((tendsto_rpow_atTop hExp).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 6
  have hhalf : (0:ℝ) < 1 / 2 := by norm_num
  have hlo : (fun x:ℝ => (K:ℝ) ^ α * Real.log x ^ α) =o[Filter.atTop]
      (fun x:ℝ => x ^ (1 / 2 : ℝ)) :=
    (isLittleO_log_rpow_rpow_atTop α hhalf).const_mul_left _
  have hP3 : ∀ᶠ m:ℕ in Filter.atTop,
      ‖(K:ℝ) ^ α * Real.log (m:ℝ) ^ α‖ ≤ (1 / 2) * ‖(m:ℝ) ^ (1 / 2 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually (hlo.bound hhalf)
  have hge : ∀ᶠ m:ℕ in Filter.atTop, 1 ≤ m := Filter.eventually_ge_atTop 1
  have hall := ((hP1.and hge).and hP4).and hP3
  obtain ⟨m, ⟨⟨hNlt, hm1⟩, hpow6⟩, hbnd⟩ := hall.exists
  -- Set up n, m real facts.
  set n := m ^ K with hn_def
  have hmn : m ≤ n := le_self_pow₀ hm1 hKne
  have hmR1 : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hmR0 : (0:ℝ) ≤ m := le_trans (by norm_num) hmR1
  have hmnR : (0:ℝ) < m := lt_of_lt_of_le (by norm_num) hmR1
  have hmne : (m:ℝ) ≠ 0 := ne_of_gt hmnR
  have hnR : (n:ℝ) = (m:ℝ) ^ K := by rw [hn_def, Nat.cast_pow]
  have hlogn : Real.log (n:ℝ) = (K:ℝ) * Real.log (m:ℝ) := by rw [hnR, Real.log_pow]
  have hsqrtpos : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.2 hmnR
  have hcsqrt : (m:ℝ) * (Real.sqrt (m:ℝ))⁻¹ = Real.sqrt (m:ℝ) := by
    calc (m:ℝ) * (Real.sqrt (m:ℝ))⁻¹ = (Real.sqrt (m:ℝ)) ^ 2 * (Real.sqrt (m:ℝ))⁻¹ := by
            rw [Real.sq_sqrt hmR0]
      _ = Real.sqrt (m:ℝ) := by rw [pow_two, mul_inv_cancel_right₀ hsqrtpos.ne']
  -- (log n)^α ≤ √m / 2
  have hlogle : Real.log (n:ℝ) ^ α ≤ Real.sqrt (m:ℝ) / 2 := by
    have hnn : 0 ≤ (K:ℝ) ^ α * Real.log (m:ℝ) ^ α :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hKposR) _)
        (Real.rpow_nonneg (Real.log_nonneg hmR1) _)
    have hrnn : 0 ≤ (m:ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hmR0 _
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hrnn] at hbnd
    have hKmul : ((K:ℝ) * Real.log (m:ℝ)) ^ α = (K:ℝ) ^ α * Real.log (m:ℝ) ^ α :=
      Real.mul_rpow (le_of_lt hKposR) (Real.log_nonneg hmR1)
    calc Real.log (n:ℝ) ^ α = (K:ℝ) ^ α * Real.log (m:ℝ) ^ α := by rw [hlogn, hKmul]
      _ ≤ (1 / 2) * (m:ℝ) ^ (1 / 2 : ℝ) := hbnd
      _ = Real.sqrt (m:ℝ) / 2 := by rw [Real.sqrt_eq_rpow]; ring
  -- 6 m² < n^β
  have hnβ : (n:ℝ) ^ β = (m:ℝ) ^ ((K:ℝ) * β) := by
    rw [hnR, ← Real.rpow_natCast (m:ℝ) K, ← Real.rpow_mul hmR0]
  have hmul : (m:ℝ) ^ ((K:ℝ) * β - 2) * (m:ℝ) ^ (2:ℝ) = (m:ℝ) ^ ((K:ℝ) * β) := by
    rw [← Real.rpow_add hmnR]
    congr 1
    ring
  have h6m : 6 * (m:ℝ) ^ 2 < (n:ℝ) ^ β := by
    have h2pos : 0 < (m:ℝ) ^ (2:ℝ) := Real.rpow_pos_of_pos hmnR _
    have hlt := mul_lt_mul_of_pos_right hpow6 h2pos
    rw [hmul, Real.rpow_two] at hlt
    rwa [hnβ]
  -- δ interval half-width.
  set δ := (6 * (m:ℝ) ^ 2)⁻¹ with hδdef
  have h6pos : 0 < 6 * (m:ℝ) ^ 2 := by positivity
  have hδpos : 0 < δ := inv_pos.2 h6pos
  have hδle1 : δ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    have hm2 : (1:ℝ) ≤ (m:ℝ) ^ 2 := one_le_pow₀ hmR1
    nlinarith
  have hδsub : Set.Icc (0:ℝ) δ ⊆ Set.Icc 0 1 := fun u hu => ⟨hu.1, le_trans hu.2 hδle1⟩
  -- reciprocal inequality for the threshold probability.
  have hrec : 1 / (n:ℝ) ^ β < δ := by
    rw [hδdef]
    simpa only [one_div] using one_div_lt_one_div_of_lt h6pos h6m
  -- The vector.
  set c := (Real.sqrt (m:ℝ))⁻¹ with hcdef
  have hcpos : 0 < c := inv_pos.2 hsqrtpos
  have hc2 : c ^ 2 = (m:ℝ)⁻¹ := by rw [hcdef, inv_pow, Real.sq_sqrt hmR0]
  refine ⟨n, hNlt, WithLp.toLp 2 (fun k : Fin n => if k.val < m then (c:ℂ) else 0), ?_, ?_⟩
  · -- norm = 1
    rw [EuclideanSpace.norm_eq]
    have hpw : ∀ k : Fin n,
        ‖(WithLp.toLp 2 (fun k : Fin n => if k.val < m then (c:ℂ) else 0)).ofLp k‖ ^ 2 =
          (if k.val < m then c ^ 2 else 0) := by
      intro k
      by_cases hk : k.val < m
      · simp [hk, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hcpos)]
      · simp [hk]
    have hrange : ∑ k : Fin n, (if k.val < m then c ^ 2 else 0) =
        ∑ i ∈ Finset.range n, (if i < m then c ^ 2 else 0) :=
      Fin.sum_univ_eq_sum_range (fun i => if i < m then c ^ 2 else 0) n
    have hsplit : ∑ i ∈ Finset.range n, (if i < m then c ^ 2 else 0) =
        ∑ i ∈ Finset.range m, (if i < m then c ^ 2 else 0) := by
      have h := Finset.sum_range_add_sum_Ico (fun i => if i < m then c ^ 2 else 0) hmn
      have hz : ∑ i ∈ Finset.Ico m n, (if i < m then c ^ 2 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have him : ¬ i < m := not_lt.2 (Finset.mem_Ico.1 hi).1
        simp [him]
      rw [← h, hz, add_zero]
    have hsumm : ∑ i ∈ Finset.range m, (if i < m then c ^ 2 else 0) = (m:ℝ) * (c ^ 2) := by
      have hcon : ∀ i ∈ Finset.range m, (if i < m then c ^ 2 else 0) = c ^ 2 := by
        intro i hi
        simp [Finset.mem_range.1 hi]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hmc2 : (m:ℝ) * (c ^ 2) = 1 := by rw [hc2, mul_inv_cancel₀ hmne]
    have hsq : ∑ k : Fin n, ‖(WithLp.toLp 2 (fun k : Fin n => if k.val < m then (c:ℂ) else 0)).ofLp k‖ ^ 2 = 1 := by
      calc ∑ k : Fin n, ‖(WithLp.toLp 2 (fun k : Fin n => if k.val < m then (c:ℂ) else 0)).ofLp k‖ ^ 2
          = ∑ k : Fin n, (if k.val < m then c ^ 2 else 0) := Finset.sum_congr rfl (fun k _ => hpw k)
        _ = ∑ i ∈ Finset.range n, (if i < m then c ^ 2 else 0) := hrange
        _ = ∑ i ∈ Finset.range m, (if i < m then c ^ 2 else 0) := hsplit
        _ = (m:ℝ) * (c ^ 2) := hsumm
        _ = 1 := hmc2
    rw [hsq, Real.sqrt_one]
  · -- event has large measure
    have hmeas : (volume : Measure ℝ).restrict (Set.Icc 0 1) (Set.Icc (0:ℝ) δ) =
        ENNReal.ofReal δ := by
      rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.2 hδsub, Real.volume_Icc,
        sub_zero]
    have hlt : ENNReal.ofReal (1 / (n:ℝ) ^ β) < ENNReal.ofReal δ :=
      ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hrec, hδpos⟩
    refine lt_of_lt_of_le hlt ?_
    rw [← hmeas]
    apply measure_mono
    intro u hu
    -- u ∈ Icc 0 δ; show it belongs to the event.
    dsimp
    -- Phase bounds.
    have hπ2 : 0 ≤ 2 * Real.pi := mul_nonneg (by norm_num) Real.pi_nonneg
    have hθ0 : ∀ i : ℕ, 0 ≤ 2 * Real.pi * u * (i:ℝ) ^ 2 := by
      intro i
      exact mul_nonneg (mul_nonneg hπ2 hu.1) (sq_nonneg _)
    have hδeq : 2 * Real.pi * δ * (m:ℝ) ^ 2 = Real.pi / 3 := by
      rw [hδdef]
      have hm0 : (m:ℝ) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hmnR)
      field_simp [hm0]
      ring
    have hθle : ∀ i : ℕ, i < m → 2 * Real.pi * u * (i:ℝ) ^ 2 ≤ Real.pi / 3 := by
      intro i him
      have hiR : (i:ℝ) ≤ m := by exact_mod_cast (le_of_lt him)
      have hi0 : (0:ℝ) ≤ (i:ℝ) := by exact_mod_cast Nat.zero_le i
      have hsq2 : (i:ℝ) ^ 2 ≤ (m:ℝ) ^ 2 := pow_le_pow_left₀ hi0 hiR 2
      have h1 : 2 * Real.pi * u ≤ 2 * Real.pi * δ := mul_le_mul_of_nonneg_left hu.2 hπ2
      have h2 : 2 * Real.pi * u * (i:ℝ) ^ 2 ≤ 2 * Real.pi * δ * (i:ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have h3 : 2 * Real.pi * δ * (i:ℝ) ^ 2 ≤ 2 * Real.pi * δ * (m:ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq2 (mul_nonneg hπ2 (le_of_lt hδpos))
      exact le_trans h2 (le_trans h3 (le_of_eq hδeq))
    have hcos : ∀ i : ℕ, i < m → (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * u * (i:ℝ) ^ 2) := by
      intro i him
      have hle := Real.cos_le_cos_of_nonneg_of_le_pi (hθ0 i)
        (div_le_self Real.pi_nonneg (by norm_num : (1:ℝ) ≤ 3)) (hθle i him)
      rwa [Real.cos_pi_div_three] at hle
    have harg : ∀ i : ℕ, (2:ℂ) * (Real.pi:ℂ) * Complex.I * (u:ℂ) * (i:ℂ) ^ 2 =
        ((2 * Real.pi * u * (i:ℝ) ^ 2 : ℝ):ℂ) * Complex.I := by
      intro i
      push_cast
      ring
    have hterm : ∀ i : ℕ, i < m → c / 2 ≤
        ((c:ℂ) * Complex.exp ((2:ℂ) * (Real.pi:ℂ) * Complex.I * (u:ℂ) * (i:ℂ) ^ 2)).re := by
      intro i him
      rw [harg i, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      have hle := mul_le_mul_of_nonneg_left (hcos i him) (le_of_lt hcpos)
      calc c / 2 = c * (1 / 2) := by ring
        _ ≤ c * Real.cos (2 * Real.pi * u * (i:ℝ) ^ 2) := hle
    -- The finitely supported chirp.
    set F : ℕ → ℂ := fun i => if i < m then
        (c:ℂ) * Complex.exp ((2:ℂ) * (Real.pi:ℂ) * Complex.I * (u:ℂ) * (i:ℂ) ^ 2) else 0 with hFdef
    have hF : ∀ k : Fin n,
        (WithLp.toLp 2 (fun k : Fin n => if k.val < m then (c:ℂ) else 0)) k *
            Complex.exp ((2:ℂ) * (Real.pi:ℂ) * Complex.I * (u:ℂ) * (k.val:ℂ) ^ 2) = F k.val := by
      intro k
      by_cases hk : k.val < m
      · simp [hFdef, hk]
      · simp [hFdef, hk]
    have hsumrange : ∑ k : Fin n,
          (WithLp.toLp 2 (fun k : Fin n => if k.val < m then (c:ℂ) else 0)) k *
            Complex.exp ((2:ℂ) * (Real.pi:ℂ) * Complex.I * (u:ℂ) * (k.val:ℂ) ^ 2) =
        ∑ i ∈ Finset.range n, F i := by
      have h1 : ∑ k : Fin n,
            (WithLp.toLp 2 (fun k : Fin n => if k.val < m then (c:ℂ) else 0)) k *
              Complex.exp ((2:ℂ) * (Real.pi:ℂ) * Complex.I * (u:ℂ) * (k.val:ℂ) ^ 2) =
          ∑ k : Fin n, F k.val := Finset.sum_congr rfl (fun k _ => hF k)
      have h2 : ∑ k : Fin n, F k.val = ∑ i ∈ Finset.range n, F i :=
        Fin.sum_univ_eq_sum_range F n
      exact h1.trans h2
    have hsplit : ∑ i ∈ Finset.range n, F i = ∑ i ∈ Finset.range m, F i := by
      have h := Finset.sum_range_add_sum_Ico F hmn
      have hz : ∑ i ∈ Finset.Ico m n, F i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have him : ¬ i < m := not_lt.2 (Finset.mem_Ico.1 hi).1
        simp [hFdef, him]
      rw [← h, hz, add_zero]
    have htotal : ∑ k : Fin n,
          (WithLp.toLp 2 (fun k : Fin n => if k.val < m then (c:ℂ) else 0)) k *
            Complex.exp ((2:ℂ) * (Real.pi:ℂ) * Complex.I * (u:ℂ) * (k.val:ℂ) ^ 2) =
        ∑ i ∈ Finset.range m, F i := hsumrange.trans hsplit
    have hFre : ∀ i ∈ Finset.range m, c / 2 ≤ (F i).re := by
      intro i hi
      have him := Finset.mem_range.1 hi
      have hFi : F i = (c:ℂ) * Complex.exp ((2:ℂ) * (Real.pi:ℂ) * Complex.I * (u:ℂ) * (i:ℂ) ^ 2) := by
        simp [hFdef, him]
      rw [hFi]
      exact hterm i him
    have hsumre : ∑ i ∈ Finset.range m, c / 2 ≤ ∑ i ∈ Finset.range m, (F i).re :=
      Finset.sum_le_sum hFre
    have hsumconst : ∑ i ∈ Finset.range m, c / 2 = Real.sqrt (m:ℝ) / 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc (m:ℝ) * (c / 2) = ((m:ℝ) * c) / 2 := by ring
        _ = Real.sqrt (m:ℝ) / 2 := by rw [hcdef, hcsqrt]
    have hre : (∑ i ∈ Finset.range m, F i).re = ∑ i ∈ Finset.range m, (F i).re :=
      Complex.re_sum _ _
    have hlower : Real.sqrt (m:ℝ) / 2 ≤ (∑ i ∈ Finset.range m, F i).re := by
      rw [hre]
      exact le_trans (le_of_eq hsumconst.symm) hsumre
    rw [htotal]
    exact le_trans hlogle (le_trans hlower (Complex.re_le_norm _))

namespace Src.S_mo_180445

open MeasureTheory

/-- The vector `y` violates the merged decay bound with exponents `α` and `β` in its dimension. -/
def Bad {n : ℕ} (y : Fin n → ℂ) (α β : ℝ) : Prop :=
  ENNReal.ofReal (((n : ℝ) ^ β)⁻¹) <
    volume {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧
      (Real.log (n : ℝ)) ^ α ≤ ‖OMA.S_mo_180445.chirp y u‖}

theorem one_le_log {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by linarith)]
  have he := Real.exp_one_lt_d9
  norm_num at he
  linarith

/-- Violating the bound for larger `α` and smaller `β` implies violating it for smaller `α`, larger `β`. -/
theorem bad_mono {n : ℕ} (y : Fin n → ℂ) {α β α' β' : ℝ} (hn : 3 ≤ n)
    (hα : α ≤ α') (hβ : β' ≤ β) (h : Bad y α' β') : Bad y α β := by
  unfold Bad at h ⊢
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog := one_le_log hn
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le h (measure_mono ?_))
  · apply ENNReal.ofReal_le_ofReal
    apply inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
    exact Real.rpow_le_rpow_of_exponent_le hn1 hβ
  · intro u hu
    exact ⟨hu.1, le_trans (Real.rpow_le_rpow_of_exponent_le hlog hα) hu.2⟩

/-- Our claim, restated with the merged definitions. -/
theorem claim_bad (h : Claim) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∃ y : Fin n → ℂ, ∑ k : Fin n, ‖y k‖ ^ 2 = 1 ∧ Bad y α β := by
  obtain ⟨n, hn, x, hx, hlt⟩ := h α β hα hβ N
  refine ⟨n, hn, fun k => x k, ?_, ?_⟩
  · rw [EuclideanSpace.norm_eq] at hx
    exact Real.sqrt_eq_one.1 hx
  · unfold Bad
    rw [Measure.restrict_apply' measurableSet_Icc] at hlt
    have hsum : ∀ u : ℝ, OMA.S_mo_180445.chirp (fun k => x k) u = ∑ k : Fin n, x k *
        Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (k.val : ℂ) ^ (2 : ℕ)) := by
      intro u
      unfold OMA.S_mo_180445.chirp
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      push_cast
      ring
    have hset : {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧
        (Real.log (n : ℝ)) ^ α ≤ ‖OMA.S_mo_180445.chirp (fun k => x k) u‖} =
        {u : ℝ | Real.rpow (Real.log (n : ℝ)) α ≤
          ‖∑ k : Fin n, x k *
            Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I *
              (u : ℂ) * (k.val : ℂ) ^ (2 : ℕ))‖} ∩ Set.Icc 0 1 := by
      ext u
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, hsum, Real.rpow_eq_pow]
      exact and_comm
    rw [hset, ← one_div]
    exact hlt

end Src.S_mo_180445

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180445.main) := by
  classical
  intro H
  have hC := Src.S_mo_180445.claim_bad Task.claim_holds
  -- `P n j`: some unit vector in dimension `n` violates the bound with exponents `j` and `1 / j`.
  let P : ℕ → ℕ → Prop := fun n j =>
    ∃ y : Fin n → ℂ, ∑ k : Fin n, ‖y k‖ ^ 2 = 1 ∧ Src.S_mo_180445.Bad y (j : ℝ) ((j : ℝ)⁻¹)
  let J : ℕ → ℕ := fun n => Nat.findGreatest (P n) n
  have hfam : ∀ n : ℕ, ∃ y : Fin n → ℂ, (0 < n → ∑ k : Fin n, ‖y k‖ ^ 2 = 1) ∧
      (P n (J n) → Src.S_mo_180445.Bad y (J n : ℝ) ((J n : ℝ)⁻¹)) := by
    intro n
    by_cases hP : P n (J n)
    · obtain ⟨y, hy1, hyb⟩ := hP
      exact ⟨y, fun _ => hy1, fun _ => hyb⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨fun _ => 0, fun h => absurd h (lt_irrefl 0), fun h => absurd h hP⟩
      · refine ⟨fun k => if k = ⟨0, hn⟩ then 1 else 0, fun _ => ?_, fun h => absurd h hP⟩
        have hk : ∀ k : Fin n, ‖(if k = ⟨0, hn⟩ then (1 : ℂ) else 0)‖ ^ 2 =
            if k = ⟨0, hn⟩ then (1 : ℝ) else 0 := by
          intro k
          split_ifs <;> simp
        rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_ite_eq']
        simp
  choose x hx using hfam
  obtain ⟨α, β, hα, hβ, N, hN⟩ := H x fun n hn => (hx n).1 hn
  obtain ⟨j, hj⟩ := exists_nat_gt (max α β⁻¹)
  have hαj : α < (j : ℝ) := lt_of_le_of_lt (le_max_left _ _) hj
  have hjpos : (0 : ℝ) < j := lt_trans hα hαj
  have hβj : (j : ℝ)⁻¹ < β := inv_lt_of_inv_lt₀ hβ (lt_of_le_of_lt (le_max_right _ _) hj)
  obtain ⟨n, hn, y, hy1, hyb⟩ := hC (j : ℝ) ((j : ℝ)⁻¹) hjpos (inv_pos.2 hjpos) (max N (max j 3))
  have hNn : N ≤ n := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn)
  have hjn : j ≤ n := le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have h3n : 3 ≤ n := le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  have hPj : P n j := ⟨y, hy1, hyb⟩
  have hjJ : j ≤ J n := Nat.le_findGreatest hjn hPj
  have hPJ : P n (J n) := Nat.findGreatest_spec hjn hPj
  have hjJR : (j : ℝ) ≤ J n := by exact_mod_cast hjJ
  have hbad := Src.S_mo_180445.bad_mono (x n) h3n (le_trans (le_of_lt hαj) hjJR)
    (le_trans (inv_anti₀ hjpos hjJR) (le_of_lt hβj)) ((hx n).2 hPJ)
  exact absurd (hN n hNn) (not_le.2 hbad)
