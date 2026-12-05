import OMAStatements.S_oeis_a342786

namespace OMA.S_oeis_a342786

lemma card_step (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    ((Finset.range (n + 1)).filter p).card =
      ((Finset.range n).filter p).card + if p n then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : p n
  · have hh : n ∉ (Finset.range n).filter p := by simp
    simp [h, Finset.card_insert_of_notMem hh]
  · simp [h]

lemma rank_formulas (n : ℕ) : sp (n + 1) = n - n / 3 ∧ tp (n + 1) = n / 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases ih with ⟨hs, ht⟩
    unfold sp at hs ⊢
    unfold tp at ht ⊢
    rw [card_step sMem (n + 1), card_step tMem (n + 1), hs, ht]
    by_cases h : (n + 1) % 3 = 0
    · have hs' : ¬ sMem (n + 1) := by simp [sMem, h]
      have ht' : tMem (n + 1) := by simp [tMem, h]
      simp only [if_neg hs', if_pos ht']
      omega
    · have hs' : sMem (n + 1) := by simp [sMem, h]
      have ht' : ¬ tMem (n + 1) := by simp [tMem, h]
      simp only [if_pos hs', if_neg ht']
      omega

lemma word_zero : w 0 = [] := by rw [w]

lemma word_one_prefix (k : ℕ) : w (3 * (k + 1)) = 1 :: w k := by
  cases k with
  | zero =>
    change w 3 = 1 :: w 0
    simp [w]
  | succ k =>
    let j := 3 * (k + 1 + 1)
    change w j = 1 :: w (k + 1)
    have hj : j - 2 + 2 = j := by dsimp [j]; omega
    have h3 : j ≠ 3 := by dsimp [j]; omega
    have hs : ¬ sMem j := by unfold sMem; dsimp [j]; omega
    have ht : tp j = k + 1 := by
      have he := (rank_formulas (j - 1)).2
      rw [show j - 1 + 1 = j by dsimp [j]; omega] at he
      rw [he]
      dsimp [j]
      omega
    conv_lhs => rw [← hj, w, hj]
    simp [h3, hs, ht]

lemma word_zero_prefix (k : ℕ) : w (k + 1 + k / 2) = 0 :: w k := by
  cases k with
  | zero =>
    change w 1 = 0 :: w 0
    simp [w]
  | succ k =>
    let j := k + 1 + 1 + (k + 1) / 2
    change w j = 0 :: w (k + 1)
    have hj : j - 2 + 2 = j := by dsimp [j]; omega
    have h3 : j ≠ 3 := by dsimp [j]; omega
    have hs : sMem j := by unfold sMem; dsimp [j]; omega
    have ht : sp j = k + 1 := by
      have he := (rank_formulas (j - 1)).1
      rw [show j - 1 + 1 = j by dsimp [j]; omega] at he
      rw [he]
      dsimp [j]
      omega
    conv_lhs => rw [← hj, w, hj]
    simp [h3, hs, ht]

lemma word_split (j : ℕ) (hj : 0 < j) : ∃ k < j,
    (j = 3 * (k + 1) ∧ w j = 1 :: w k) ∨
    (j = k + 1 + k / 2 ∧ w j = 0 :: w k) := by
  by_cases h : j % 3 = 0
  · let k := (j - 1) / 3
    have he : j = 3 * (k + 1) := by dsimp [k]; omega
    exact ⟨k, by dsimp [k]; omega, Or.inl ⟨he, he.symm ▸ word_one_prefix k⟩⟩
  · let k := j - 1 - (j - 1) / 3
    have he : j = k + 1 + k / 2 := by dsimp [k]; omega
    exact ⟨k, by dsimp [k]; omega, Or.inr ⟨he, he.symm ▸ word_zero_prefix k⟩⟩

def wordIndex : List ℕ → ℕ
  | [] => 0
  | d :: l => if d = 1 then 3 * (wordIndex l + 1) else wordIndex l + 1 + wordIndex l / 2

lemma word_props (j : ℕ) : wordIndex (w j) = j ∧ ∀ d ∈ w j, d < 2 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h0 : j = 0
    · simp [h0, word_zero, wordIndex]
    rcases word_split j (by omega) with ⟨k, hk, h⟩
    rcases ih k hk with ⟨hi, hb⟩
    rcases h with ⟨hj, hw⟩ | ⟨hj, hw⟩
    · rw [hw]
      exact ⟨by simpa [wordIndex, hi] using hj.symm, by simpa using hb⟩
    · rw [hw]
      exact ⟨by simpa [wordIndex, hi] using hj.symm, by simpa using hb⟩

lemma word_injective : Function.Injective w := by
  intro i j h
  simpa only [(word_props i).1, (word_props j).1] using congrArg wordIndex h

lemma word_cover (l : List ℕ) : (∀ d ∈ l, d < 2) → ∃ k, w k = l := by
  induction l with
  | nil => exact fun _ => ⟨0, word_zero⟩
  | cons d l ih =>
    intro h
    have hd := h d (List.mem_cons_self ..)
    obtain ⟨k, hk⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have he : d = 0 ∨ d = 1 := by omega
    rcases he with rfl | rfl
    · exact ⟨k + 1 + k / 2, by rw [word_zero_prefix, hk]⟩
    · exact ⟨3 * (k + 1), by rw [word_one_prefix, hk]⟩

lemma digits_head (n : ℕ) (hn : n ≠ 0) : ∃ l, (Nat.digits 2 n).reverse = 1 :: l := by
  let D := Nat.digits 2 n
  have hD : D ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hlt : D.getLast hD < 2 := Nat.digits_lt_base (by decide) (List.getLast_mem hD)
  have hnz : D.getLast hD ≠ 0 := Nat.getLast_digit_ne_zero 2 hn
  have hlast : D.getLast hD = 1 := by omega
  have hsplit : D = D.dropLast ++ [1] := by
    have h := List.dropLast_concat_getLast hD
    rw [hlast] at h
    exact h.symm
  refine ⟨D.dropLast.reverse, ?_⟩
  change D.reverse = _
  conv_lhs => rw [hsplit]
  simp [List.reverse_append]

lemma digits_exists (l : List ℕ) (hl : ∀ d ∈ l, d < 2) :
    ∃ n, 1 ≤ n ∧ (Nat.digits 2 n).reverse = 1 :: l := by
  let D := l.reverse ++ [1]
  have hd : ∀ d ∈ D, d < 2 := by
    intro d h
    simp only [D, List.mem_append, List.mem_reverse, List.mem_singleton] at h
    rcases h with h | rfl
    · exact hl d h
    · decide
  have hlast : ∀ h : D ≠ [], D.getLast h ≠ 0 := by
    intro h
    simp [D]
  have he := Nat.digits_ofDigits 2 (by decide) D hd hlast
  have hn : 1 ≤ Nat.ofDigits 2 D := by
    by_contra hh
    have h0 : Nat.ofDigits 2 D = 0 := by omega
    rw [h0, Nat.digits_zero] at he
    simp [D] at he
  exact ⟨Nat.ofDigits 2 D, hn, by rw [he]; simp [D, List.reverse_append]⟩

lemma position_of_match {n j : ℕ} (hj : 1 ≤ j) (hw : w j = (Nat.digits 2 n).reverse) :
    a n = j := by
  have h := Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ w m = (Nat.digits 2 n).reverse}) ⟨j, hj, hw⟩
  change 1 ≤ a n ∧ w (a n) = (Nat.digits 2 n).reverse at h
  exact word_injective (h.2.trans hw.symm)

lemma position_exists (n : ℕ) (hn : 1 ≤ n) :
    ∃ k, a n = 3 * (k + 1) ∧ w (a n) = (Nat.digits 2 n).reverse := by
  obtain ⟨l, hl⟩ := digits_head n (by omega)
  have hb : ∀ d ∈ l, d < 2 := by
    intro d hd
    have hm : d ∈ (Nat.digits 2 n).reverse := by
      rw [hl]
      exact List.mem_cons_of_mem _ hd
    exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hm)
  obtain ⟨k, hk⟩ := word_cover l hb
  have hw : w (3 * (k + 1)) = (Nat.digits 2 n).reverse := by rw [word_one_prefix, hk, hl]
  have ha := position_of_match (by omega) hw
  exact ⟨k, ha, ha.symm ▸ hw⟩

end OMA.S_oeis_a342786

open OMA.S_oeis_a342786

theorem OMA.solution : type_of% @OMA.S_oeis_a342786.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n / 3
    obtain ⟨k, hk, _⟩ := position_exists n hn
    omega
  · intro n hn m hm h
    change 1 ≤ n at hn
    change 1 ≤ m at hm
    change a n / 3 = a m / 3 at h
    obtain ⟨k, hk, hnw⟩ := position_exists n hn
    obtain ⟨l, hl, hmw⟩ := position_exists m hm
    have he : a n = a m := by omega
    rw [he] at hnw
    apply @Nat.digits.injective 2 n m
    simpa only [List.reverse_reverse] using congrArg List.reverse (hnw.symm.trans hmw)
  · intro k hk
    change 1 ≤ k at hk
    obtain ⟨n, hn, hd⟩ := digits_exists (w (k - 1)) (word_props (k - 1)).2
    have hw : w (3 * k) = (Nat.digits 2 n).reverse := by
      rw [hd, ← word_one_prefix, show k - 1 + 1 = k by omega]
    have ha := position_of_match (by omega) hw
    refine ⟨n, hn, ?_⟩
    change a n / 3 = k
    omega
