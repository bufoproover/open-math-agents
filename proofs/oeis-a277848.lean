import OMAStatements.S_oeis_a277848

open OMA.S_oeis_a277848

lemma oma277848_head (k : ℕ) : a (k + 1) = (terms k).headD 0 := by
  simp [a]

lemma oma277848_step (k : ℕ) :
    a (k + 2) =
      if 2 ≤ Nat.floor (Real.log (a (k + 1) : ℝ)) ∧
          Nat.floor (Real.log (a (k + 1) : ℝ)) ∉ terms k
      then Nat.floor (Real.log (a (k + 1) : ℝ))
      else a (k + 1) ^ 2 := by
  rw [show k + 2 = (k + 1) + 1 by omega, oma277848_head, oma277848_head]
  rfl

lemma oma277848_seen (k m : ℕ) : m ∈ terms k ↔
    ∃ j ≤ k, a (j + 1) = m := by
  induction k with
  | zero => simp [terms, oma277848_head, eq_comm]
  | succ k ih =>
    have he : next (terms k) = a (k + 2) := by
      rw [show k + 2 = (k + 1) + 1 by omega, oma277848_head]
      rfl
    rw [terms, List.mem_cons, he, ih]
    constructor
    · rintro (h | ⟨j, hj, hjm⟩)
      · exact ⟨k + 1, le_rfl, h.symm⟩
      · exact ⟨j, by omega, hjm⟩
    · rintro ⟨j, hj, hjm⟩
      by_cases h : j = k + 1
      · subst j
        exact Or.inl hjm.symm
      · exact Or.inr ⟨j, by omega, hjm⟩

lemma oma277848_lower (k : ℕ) : 2 ≤ a (k + 1) := by
  induction k with
  | zero => simp [oma277848_head, terms]
  | succ k ih =>
    rw [show k.succ + 1 = k + 2 by omega, oma277848_step]
    split
    · exact (by assumption : _ ∧ _).1
    · exact ih.trans (by nlinarith)

lemma oma277848_candidate (k : ℕ)
    (h : 2 ≤ Nat.floor (Real.log (a (k + 1) : ℝ))) :
    ∃ j, a (j + 1) = Nat.floor (Real.log (a (k + 1) : ℝ)) := by
  by_cases hm : Nat.floor (Real.log (a (k + 1) : ℝ)) ∈ terms k
  · obtain ⟨j, _, hj⟩ := (oma277848_seen _ _).1 hm
    exact ⟨j, hj⟩
  · refine ⟨k + 1, ?_⟩
    change a (k + 2) = _
    rw [oma277848_step, if_pos ⟨h, hm⟩]

lemma oma277848_cover (s : Finset ℕ) : ∃ K : ℕ, ∀ m ∈ s,
    (∃ j, a (j + 1) = m) → ∃ j ≤ K, a (j + 1) = m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert b s hb ih =>
    obtain ⟨K, hK⟩ := ih
    by_cases h : ∃ j, a (j + 1) = b
    · obtain ⟨i, hi⟩ := h
      refine ⟨max K i, ?_⟩
      intro m hm hocc
      rcases Finset.mem_insert.1 hm with rfl | hm
      · exact ⟨i, le_max_right _ _, hi⟩
      · obtain ⟨j, hj, he⟩ := hK m hm hocc
        exact ⟨j, hj.trans (le_max_left _ _), he⟩
    · refine ⟨K, ?_⟩
      intro m hm hocc
      rcases Finset.mem_insert.1 hm with rfl | hm
      · exact (h hocc).elim
      · exact hK m hm hocc

lemma oma277848_unbounded (B : ℕ) : ∃ k, B < a (k + 1) := by
  by_contra! hB
  obtain ⟨K, hK⟩ := oma277848_cover (Finset.range (B + 1))
  have hs (j : ℕ) (hj : K ≤ j) : a (j + 2) = a (j + 1) ^ 2 := by
    rw [oma277848_step]
    apply if_neg
    intro h
    have he : a (j + 2) = Nat.floor (Real.log (a (j + 1) : ℝ)) := by
      rw [oma277848_step, if_pos h]
    have hm : Nat.floor (Real.log (a (j + 1) : ℝ)) ∈ Finset.range (B + 1) := by
      rw [← he, Finset.mem_range]
      exact Nat.lt_succ_of_le (hB (j + 1))
    obtain ⟨i, hi, hie⟩ := hK _ hm ⟨j + 1, he⟩
    exact h.2 ((oma277848_seen _ _).2 ⟨i, hi.trans hj, hie⟩)
  have hg (i : ℕ) : i < a (K + i + 1) := by
    induction i with
    | zero => simpa using (lt_of_lt_of_le (by decide : 0 < 2) (oma277848_lower K))
    | succ i ih =>
      rw [show K + i.succ + 1 = (K + i) + 2 by omega, hs (K + i) (by omega)]
      have hl := oma277848_lower (K + i)
      have ht : a (K + i + 1) < a (K + i + 1) ^ 2 := by nlinarith
      omega
  exact (not_lt_of_ge (hB (K + B))) (hg B)

lemma oma277848_growth (k : ℕ) : Real.log (a (k + 2) : ℝ) ≤
    2 * Real.log (a (k + 1) : ℝ) := by
  have hk : (2 : ℝ) ≤ a (k + 1) := by exact_mod_cast oma277848_lower k
  have hp : (0 : ℝ) < a (k + 1) := by linarith
  rw [oma277848_step]
  split
  · rename_i h
    have hc : (2 : ℝ) ≤ Nat.floor (Real.log (a (k + 1) : ℝ)) := by
      exact_mod_cast h.1
    have hl := Nat.floor_le (Real.log_natCast_nonneg (a (k + 1)))
    have hlt := Real.log_le_sub_one_of_pos hp
    have hle : (Nat.floor (Real.log (a (k + 1) : ℝ)) : ℝ) ≤ a (k + 1) := by
      linarith
    have hlog := Real.log_le_log (by linarith : (0 : ℝ) < Nat.floor (Real.log (a (k + 1) : ℝ))) hle
    linarith [Real.log_natCast_nonneg (a (k + 1))]
  · rw [Nat.cast_pow, Real.log_pow]
    norm_num

lemma oma277848_cross (n : ℕ) (hn : 2 ≤ n) : ∃ k,
    Real.exp (n : ℝ) ≤ (Nat.floor (Real.log (a (k + 1) : ℝ)) : ℝ) ∧
    (Nat.floor (Real.log (a (k + 1) : ℝ)) : ℝ) < Real.exp ((n : ℝ) + 1) := by
  classical
  have hr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have he : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he4 : (4 : ℝ) < Real.exp (n : ℝ) := by
    calc
      (4 : ℝ) = 2 * 2 := by norm_num
      _ < Real.exp 1 * Real.exp 1 := by
        exact mul_self_lt_mul_self (by norm_num) (by linarith)
      _ = Real.exp (1 + 1) := (Real.exp_add _ _).symm
      _ ≤ Real.exp n := Real.exp_le_exp.mpr (by linarith)
  have hex : ∃ k, Real.exp (n : ℝ) + 1 ≤ Real.log (a (k + 1) : ℝ) := by
    obtain ⟨B, hB⟩ := exists_nat_gt (Real.exp (Real.exp (n : ℝ) + 1))
    obtain ⟨k, hk⟩ := oma277848_unbounded B
    have hk' : (B : ℝ) < a (k + 1) := by exact_mod_cast hk
    have hp : (0 : ℝ) < a (k + 1) := (Real.exp_pos _).trans (hB.trans hk')
    exact ⟨k, (Real.le_log_iff_exp_le hp).2 (hB.trans hk').le⟩
  have hmin := Nat.find_spec hex
  cases h : Nat.find hex with
  | zero =>
    rw [h, oma277848_head] at hmin
    change Real.exp (n : ℝ) + 1 ≤ Real.log 2 at hmin
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  | succ k =>
    have hp : Real.log (a (k + 1) : ℝ) < Real.exp (n : ℝ) + 1 := by
      exact lt_of_not_ge (Nat.find_min hex (by omega : k < Nat.find hex))
    have hc : Real.exp (n : ℝ) + 1 ≤ Real.log (a (k + 2) : ℝ) := by
      simpa [h] using hmin
    refine ⟨k + 1, ?_, ?_⟩
    · have hf := Nat.lt_floor_add_one (Real.log (a (k + 2) : ℝ))
      change Real.exp (n : ℝ) ≤ (Nat.floor (Real.log (a (k + 2) : ℝ)) : ℝ)
      linarith
    · have htop : 2 * (Real.exp (n : ℝ) + 1) < Real.exp ((n : ℝ) + 1) := by
        rw [Real.exp_add]
        have hm := mul_pos (sub_pos.mpr he) (Real.exp_pos (n : ℝ))
        linarith
      have hlog := (oma277848_growth k).trans_lt (by linarith : 2 * Real.log (a (k + 1) : ℝ) < 2 * (Real.exp (n : ℝ) + 1))
      exact (Nat.floor_le (Real.log_natCast_nonneg _)).trans_lt (hlog.trans htop)

theorem OMA.solution : type_of% @OMA.S_oeis_a277848.main := by
  intro n hn
  obtain ⟨k, hk₁, hk₂⟩ := oma277848_cross n hn
  let c := Nat.floor (Real.log (a (k + 1) : ℝ))
  change Real.exp (n : ℝ) ≤ (c : ℝ) at hk₁
  change (c : ℝ) < Real.exp ((n : ℝ) + 1) at hk₂
  have hr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 2 ≤ c := by
    have he : (2 : ℝ) < Real.exp (n : ℝ) := Real.exp_one_gt_two.trans_le (Real.exp_le_exp.mpr (by linarith))
    exact_mod_cast he.le.trans hk₁
  obtain ⟨j, hj⟩ := oma277848_candidate k hc
  change a (j + 1) = c at hj
  have hp : (0 : ℝ) < c := (Real.exp_pos _).trans_le hk₁
  have hf : Nat.floor (Real.log (c : ℝ)) = n := by
    apply (Nat.floor_eq_iff (Real.log_natCast_nonneg c)).2
    exact ⟨(Real.le_log_iff_exp_le hp).2 hk₁, (Real.log_lt_iff_lt_exp hp).2 hk₂⟩
  have hfj : Nat.floor (Real.log (a (j + 1) : ℝ)) = n := by
    rw [hj]
    exact hf
  obtain ⟨i, hi⟩ := oma277848_candidate j (hfj.symm ▸ hn)
  exact ⟨i + 1, by omega, hi.trans hfj⟩
