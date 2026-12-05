import OMAStatements.S_mo_424553

open scoped BigOperators
open OMA.S_mo_424553 Finset Filter Asymptotics

namespace OMA

lemma tuple_overlap {n m : ℕ} (hm : 0 < m) (x : Fin m → Fin n) (δ : ℝ)
    (net : Finset (Dist n)) (hn : Cover n (1 - δ) net) :
    ∃ q ∈ net, δ ≤ ∑ j : Fin m, min ((m : ℝ)⁻¹) (q.val (x j)) := by
  classical
  let a : ℝ := (m : ℝ)⁻¹
  have ha : 0 ≤ a := by positivity
  let f : Fin n → ℝ := fun i => ∑ j : Fin m, if x j = i then a else 0
  have hf₀ (i : Fin n) : 0 ≤ f i := sum_nonneg fun j _ => by split <;> positivity
  have hf₁ : ∑ i, f i = 1 := by
    unfold f
    rw [sum_comm]
    simp [a, nsmul_eq_mul, Nat.ne_of_gt hm]
  let p : Dist n := ⟨f, hf₀, hf₁⟩
  obtain ⟨q, hq, hpq⟩ := hn p
  refine ⟨q, hq, ?_⟩
  have hq₀ (i : Fin n) : 0 ≤ q.val i := q.property.1 i
  have hq₁ : ∑ i, q.val i = 1 := q.property.2
  have habs (i : Fin n) : |f i - q.val i| = f i + q.val i - 2 * min (f i) (q.val i) := by
    rcases le_total (f i) (q.val i) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  have hov : δ ≤ ∑ i, min (f i) (q.val i) := by
    change (∑ i, |f i - q.val i|) / 2 ≤ 1 - δ at hpq
    simp only [habs, sum_sub_distrib, sum_add_distrib, ← mul_sum, hf₁, hq₁] at hpq
    linarith
  refine hov.trans ?_
  calc
    (∑ i, min (f i) (q.val i)) ≤ ∑ i : Fin n, ∑ j : Fin m, if x j = i then min a (q.val i) else 0 := by
      apply sum_le_sum
      intro i _
      by_cases h : a ≤ q.val i
      · simpa only [min_eq_left h] using (min_le_left (f i) (q.val i))
      by_cases hx : ∃ j : Fin m, x j = i
      · obtain ⟨j, hj⟩ := hx
        refine (min_le_right _ _).trans ?_
        have hs := single_le_sum (s := (univ : Finset (Fin m))) (f := fun l => if x l = i then min a (q.val i) else 0)
          (fun l _ => by split <;> simp [ha, hq₀]) (mem_univ j)
        simpa [hj, min_eq_right (le_of_not_ge h)] using hs
      · have he : f i = 0 := by simp [f, not_exists.mp hx]
        simp [he, min_eq_left (hq₀ i), not_exists.mp hx]
    _ = _ := by rw [sum_comm]; simp [a]

lemma weights_lower {n m r : ℕ} (hm : 0 < m) (B : ℝ) (hB : 1 ≤ B)
    (q : Dist n) (x : Fin m → Fin n)
    (hx : ((r : ℝ) + 1) / m ≤ ∑ j : Fin m, min ((m : ℝ)⁻¹) (q.val (x j))) :
    B ^ r ≤ ∏ j : Fin m, (1 + B * (m : ℝ)^2 * q.val (x j)) := by
  classical
  let a : ℝ := (m : ℝ)⁻¹
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have ha : 0 < a := inv_pos.mpr hmR
  have he : (m : ℝ) * a = 1 := mul_inv_cancel₀ hmR.ne'
  let P : Fin m → Prop := fun j => a^2 ≤ q.val (x j)
  let s : Finset (Fin m) := univ.filter P
  have hupper : (∑ j : Fin m, min a (q.val (x j))) ≤ ((s.card : ℝ) + 1) * a := by
    calc
      _ ≤ ∑ j : Fin m, ((if P j then a else 0) + a^2) := by
        apply sum_le_sum
        intro j _
        by_cases hj : P j
        · simp only [if_pos hj]
          exact (min_le_left _ _).trans (le_add_of_nonneg_right (sq_nonneg a))
        · simp only [if_neg hj, zero_add]
          exact (min_le_right _ _).trans (le_of_not_ge hj)
      _ = _ := by
        rw [sum_add_distrib, sum_ite]
        simp only [sum_const_zero, add_zero, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
        change (s.card : ℝ) * a + (m : ℝ) * a^2 = ((s.card : ℝ) + 1) * a
        calc
          _ = (s.card : ℝ) * a + ((m : ℝ) * a) * a := by ring
          _ = _ := by rw [he]; ring
  have hcard : r ≤ s.card := by
    have hh := hx.trans hupper
    rw [div_eq_mul_inv] at hh
    change ((r : ℝ) + 1) * a ≤ ((s.card : ℝ) + 1) * a at hh
    have hh' := (mul_le_mul_iff_of_pos_right ha).mp hh
    exact_mod_cast (show (r : ℝ) ≤ (s.card : ℝ) by linarith)
  calc
    B ^ r ≤ B ^ s.card := pow_le_pow_right₀ hB hcard
    _ = ∏ j : Fin m, (if P j then B else 1) := by
      rw [prod_ite]
      simp [s]
    _ ≤ _ := by
      apply Finset.prod_le_prod
      · intro j _
        split <;> linarith
      · intro j _
        have hb : 0 ≤ B := by linarith
        by_cases hj : P j
        · rw [if_pos hj]
          have h := mul_le_mul_of_nonneg_left (show a^2 ≤ q.val (x j) from hj) (show 0 ≤ B * (m : ℝ)^2 by positivity)
          have he' : B * (m : ℝ)^2 * a^2 = B := by
            calc
              _ = B * ((m : ℝ) * a)^2 := by ring
              _ = _ := by simp [he]
          rw [he'] at h
          linarith
        · rw [if_neg hj]
          exact le_add_of_nonneg_right (mul_nonneg (by positivity) (q.property.1 _))

lemma weights_upper {n m : ℕ} (hm : 0 < m) (B : ℝ) (hB : 0 ≤ B)
    (hs : B * (m : ℝ)^3 ≤ n) (q : Dist n) :
    (∑ x : Fin m → Fin n, ∏ j : Fin m, (1 + B * (m : ℝ)^2 * q.val (x j))) ≤ (n : ℝ)^m * Real.exp 1 := by
  classical
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [← Fintype.sum_pow (fun i : Fin n => 1 + B * (m : ℝ)^2 * q.val i) m]
  have he : (∑ i : Fin n, (1 + B * (m : ℝ)^2 * q.val i)) = (n : ℝ) + B * (m : ℝ)^2 := by
    have hq : ∑ i, q.val i = 1 := q.property.2
    rw [sum_add_distrib, ← mul_sum, hq]
    simp
  rw [he]
  have hs' : B * (m : ℝ)^2 ≤ (n : ℝ) / m := by
    apply (le_div_iff₀ hmR).2
    calc
      _ = B * (m : ℝ)^3 := by ring
      _ ≤ _ := hs
  calc
    _ ≤ ((n : ℝ) * Real.exp ((m : ℝ)⁻¹)) ^ m := by
      apply pow_le_pow_left₀ (by positivity)
      calc
        _ ≤ (n : ℝ) + (n : ℝ) / m := add_le_add_right hs' _
        _ = (n : ℝ) * ((m : ℝ)⁻¹ + 1) := by rw [div_eq_mul_inv]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_inv_cancel₀ hmR.ne']

lemma scale_bounds (α : ℝ) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ (n : ℝ) ^ (1/4 : ℝ) ∧
      ((r : ℝ) + 1) / m ≤ 1 / Real.log (n : ℝ) ^ α := by
  have hl := (isLittleO_log_rpow_rpow_atTop α (show (0 : ℝ) < 1 / 4 by norm_num)).bound
    (show (0 : ℝ) < 1 / (2 * ((r : ℝ) + 1)) by positivity)
  have hr := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop 2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hl, tendsto_natCast_atTop_atTop.eventually hr,
    eventually_ge_atTop 3] with n hn hb hn3
  refine ⟨hn3, ?_⟩
  let B : ℝ := (n : ℝ) ^ (1/4 : ℝ)
  have hB : 0 ≤ B := by positivity
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hL : 0 < Real.log (n : ℝ) ^ α := Real.rpow_pos_of_pos hlog _
  have hn' : ((r : ℝ) + 1) * Real.log (n : ℝ) ^ α ≤ B / 2 := by
    change ‖Real.log (n : ℝ) ^ α‖ ≤ (1 / (2 * ((r : ℝ) + 1))) * ‖B‖ at hn
    rw [Real.norm_of_nonneg hL.le, Real.norm_of_nonneg hB, one_div, inv_mul_eq_div] at hn
    have hh := (le_div_iff₀ (show (0 : ℝ) < 2 * ((r : ℝ) + 1) by positivity)).1 hn
    linarith only [show (Real.log (n : ℝ) ^ α) * (2 * ((r : ℝ) + 1)) = 2 * (((r : ℝ) + 1) * Real.log (n : ℝ) ^ α) by ring, hh]
  have hfloor : B / 2 ≤ (⌊B⌋₊ : ℝ) := by
    have h := Nat.lt_floor_add_one B
    change 2 ≤ B at hb
    linarith
  have hm : 0 < ⌊B⌋₊ := by
    have hh := hn'.trans hfloor
    exact_mod_cast (show 0 < (⌊B⌋₊ : ℝ) from (mul_pos (by positivity) hL).trans_le hh)
  refine ⟨⌊B⌋₊, hm, Nat.floor_le hB, ?_⟩
  have hmR : 0 < (⌊B⌋₊ : ℝ) := by exact_mod_cast hm
  apply (div_le_div_iff₀ hmR hL).2
  simpa only [one_mul] using hn'.trans hfloor

lemma scale_dominates (r : ℕ) (d : ℕ) (hr : 4 * (d : ℝ) < (r : ℝ)) :
    ∀ᶠ n : ℕ in atTop, Real.exp 1 * (n : ℝ) ^ d ≤ ((n : ℝ) ^ (1/4 : ℝ)) ^ r := by
  have he : 0 < (r : ℝ) / 4 - d := by linarith
  have h := ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (Real.exp 1)
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  change Real.exp 1 ≤ (n : ℝ) ^ ((r : ℝ) / 4 - d) at hn
  calc
    _ ≤ (n : ℝ) ^ ((r : ℝ) / 4 - d) * (n : ℝ) ^ d := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast (n : ℝ) d, ← Real.rpow_add hnR, ← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
      congr 1
      ring

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_424553.main := by
  classical
  intro α _ d
  obtain ⟨r, hr⟩ := exists_nat_gt (4 * (d : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((OMA.scale_bounds α r).and (OMA.scale_dominates r d hr))
  refine ⟨N, ?_⟩
  intro n hn net hnet
  obtain ⟨⟨hn3, m, hm, hmB, hδ⟩, hgrowth⟩ := hN n hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  rw [Real.rpow_neg hlog, ← one_div] at hnet
  let B : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hB : 1 ≤ B := by
    apply Real.one_le_rpow
    · exact_mod_cast (show 1 ≤ n by omega)
    · norm_num
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hscale : B * (m : ℝ)^3 ≤ n := by
    calc
      _ ≤ B * B^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmB 3) hB0
      _ = B^4 := by ring
      _ = _ := by
        dsimp only [B]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
        norm_num
  let W (q : Dist n) (x : Fin m → Fin n) : ℝ :=
    ∏ j : Fin m, (1 + B * (m : ℝ)^2 * q.val (x j))
  have hW (q : Dist n) (x : Fin m → Fin n) : 0 ≤ W q x := by
    apply prod_nonneg
    intro j _
    have := q.property.1 (x j)
    positivity
  have hcover (x : Fin m → Fin n) : B^r ≤ ∑ q ∈ net, W q x := by
    obtain ⟨q, hq, hclose⟩ := OMA.tuple_overlap hm x _ net hnet
    exact (OMA.weights_lower hm B hB q x (hδ.trans hclose)).trans (single_le_sum (fun z _ => hW z x) hq)
  have htotal : (n : ℝ)^m * B^r ≤ (net.card : ℝ) * ((n : ℝ)^m * Real.exp 1) := by
    calc
      _ = ∑ _x : Fin m → Fin n, B^r := by simp [nsmul_eq_mul]
      _ ≤ ∑ x : Fin m → Fin n, ∑ q ∈ net, W q x := sum_le_sum (fun x _ => hcover x)
      _ = ∑ q ∈ net, ∑ x : Fin m → Fin n, W q x := sum_comm
      _ ≤ ∑ _q ∈ net, (n : ℝ)^m * Real.exp 1 := sum_le_sum (fun q _ => OMA.weights_upper hm B hB0 hscale q)
      _ = _ := by simp [nsmul_eq_mul]
  have hmain : B^r ≤ Real.exp 1 * (net.card : ℝ) := by
    apply (mul_le_mul_iff_of_pos_left (pow_pos hnR m)).mp
    calc
      _ ≤ (net.card : ℝ) * ((n : ℝ)^m * Real.exp 1) := htotal
      _ = _ := by ring
  have hfinal := (mul_le_mul_iff_of_pos_left (Real.exp_pos 1)).mp (hgrowth.trans hmain)
  exact_mod_cast hfinal