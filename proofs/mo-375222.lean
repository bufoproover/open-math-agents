import OMAStatements.S_mo_375222

namespace OMA

lemma grouping_dyadic_step {r : ℝ} (hr : r < 1) (n : ℕ)
    (hn : (1 / 2 : ℝ) ^ n ≤ r) :
    ∃ i < n, (1 / 2 : ℝ) ^ (i + 1) ≤ r ∧ r < (1 / 2 : ℝ) ^ i := by
  induction n with
  | zero => simp at hn; linarith
  | succ n ih =>
    by_cases h : (1 / 2 : ℝ) ^ n ≤ r
    · obtain ⟨i, hi, h₁, h₂⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, h₁, h₂⟩
    · exact ⟨n, Nat.lt_succ_self n, hn, lt_of_not_ge h⟩

lemma grouping_pair_obstruction {r : ℝ} (hr : 0 < r) {a b x y : ℂ}
    (ha : dist a x ≤ r) (hb : dist b y ≤ r)
    (hsep : x ≠ y → (7 : ℝ) * r ≤ dist x y)
    (hlo : 2 * r < dist a b) (hhi : dist a b ≤ 4 * r) : False := by
  by_cases h : x = y
  · subst y
    have ht := dist_triangle a x b
    rw [dist_comm x b] at ht
    linarith
  · have ht := dist_triangle x a y
    have hu := dist_triangle a b y
    rw [dist_comm x a] at ht
    have hs := hsep h
    linarith

lemma grouping_real_dist (a b : ℝ) : dist (a : ℂ) (b : ℂ) = |a - b| := by
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

lemma grouping_exponential_seven {d : ℕ → ℝ} (hd : S_mo_375222.IsGroupingSequence 7 d) :
    ∀ k : ℕ, 1 ≤ k → d k ≤ 2 * (1 / 2 : ℝ) ^ k := by
  classical
  rcases hd with ⟨_, hanti, hbounds, hgroup⟩
  intro k hk
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, by omega⟩
  have hpow (i : ℕ) : 0 < (1 / 2 : ℝ) ^ i := by positivity
  let p (i : ℕ) : ℂ := ((-1 + 2 * (1 / 2 : ℝ) ^ i : ℝ) : ℂ)
  let S : Finset ℂ := insert (-1) ((Finset.range n).image p)
  have hmem : (-1 : ℂ) ∈ S := Finset.mem_insert_self _ _
  have hsc : S.card ≤ n + 1 := calc
    _ ≤ ((Finset.range n).image p).card + 1 := Finset.card_insert_le _ _
    _ ≤ n + 1 := by simpa using Nat.succ_le_succ (Finset.card_image_le (s := Finset.range n) (f := p))
  have hdisc : ∀ z ∈ S, z ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simp [Metric.mem_closedBall]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      have hi : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hp := hpow i
      dsimp only [p]
      rw [Metric.mem_closedBall, ← Complex.ofReal_zero, grouping_real_dist, sub_zero, abs_le]
      constructor <;> linarith
  by_contra! h
  have hl : (1 / 2 : ℝ) ^ n ≤ d (n + 1) := by
    rw [pow_succ] at h
    linarith
  obtain ⟨T, hsub, hne, hs, hc⟩ := hgroup S ⟨-1, hmem⟩ hdisc
  have ht : 1 ≤ T.card := Finset.card_pos.mpr hne
  have htn : T.card ≤ n + 1 := (Finset.card_le_card hsub).trans hsc
  have hle : d (n + 1) ≤ d T.card := hanti.antitoneOn ht (by simp) htn
  obtain ⟨i, hi, hlow, hhigh⟩ := grouping_dyadic_step (hbounds _ ht).2 n (hl.trans hle)
  have hpS : p i ∈ S := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
  obtain ⟨x, ⟨hxT, hx⟩, _⟩ := hc (-1) hmem
  obtain ⟨y, ⟨hyT, hy⟩, _⟩ := hc (p i) hpS
  have hdist : dist (-1 : ℂ) (p i) = 2 * (1 / 2 : ℝ) ^ i := by
    dsimp only [p]
    rw [← Complex.ofReal_one, ← Complex.ofReal_neg, grouping_real_dist]
    rw [show -1 - (-1 + 2 * (1 / 2 : ℝ) ^ i) = -(2 * (1 / 2 : ℝ) ^ i) by ring, abs_neg, abs_of_nonneg (by positivity)]
  apply grouping_pair_obstruction (hbounds _ ht).1 hx hy (hs x hxT y hyT)
  · rw [hdist]; linarith
  · rw [hdist]; rw [pow_succ] at hlow; linarith

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375222.main) := by
  intro h
  obtain ⟨d, hd, hne⟩ := h.1 7 (by norm_num)
  exact hne ⟨2, 1 / 2, by norm_num, by norm_num, by norm_num, OMA.grouping_exponential_seven hd⟩
