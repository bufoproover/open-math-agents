import OMAStatements.S_oeis_a342793

namespace OMA.S_oeis_a342793

def rankWord : List Bool → ℕ
  | [] => 0
  | false :: t => (3 * rankWord t + 2) / 2
  | true :: t => 3 * rankWord t + 3

lemma rank_w (r : ℕ) : rankWord (w r) = r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero => rw [w, rankWord]
    | succ k =>
      rw [w]
      split
      · rw [rankWord, ih (k / 3) (by omega)]
        omega
      · rename_i hm
        rw [rankWord, ih (k - k / 3) (by omega)]
        have hk : k % 3 < 2 := by
          by_contra! hh
          have he : k % 3 = 2 := by omega
          exact hm (by rw [Nat.add_mod k 1 3, he])
        omega

lemma w_rank (t : List Bool) : w (rankWord t) = t := by
  induction t with
  | nil => rw [rankWord, w]
  | cons b t ih =>
    cases b <;> simp only [rankWord]
    · let x := rankWord t
      let k := (3 * x + 2) / 2 - 1
      change w ((3 * x + 2) / 2) = _
      have hk : (3 * x + 2) / 2 = k + 1 := by dsimp [k]; omega
      have hm : (k + 1) % 3 ≠ 0 := by omega
      have ht : k - k / 3 = x := by omega
      rw [hk, w, if_neg hm, ht, ih]
    · let x := rankWord t
      change w ((3 * x + 2) + 1) = _
      have hm : (3 * x + 2 + 1) % 3 = 0 := by omega
      have ht : (3 * x + 2) / 3 = x := by omega
      rw [w, if_pos hm, ht, ih]

def readBits : List Bool → ℕ
  | [] => 0
  | b :: t => Nat.bit b (readBits t)

lemma readBits_bits (n : ℕ) : readBits n.bits = n := by
  refine Nat.binaryRec' (motive := fun x => readBits x.bits = x) ?_ ?_ n
  · rw [Nat.zero_bits, readBits]
  · intro b k hk ih
    rw [Nat.bits_append_bit k b hk, readBits, ih]

lemma leading_bit (n : ℕ) (hn : 1 ≤ n) : ∃ t, n.bits.reverse = true :: t := by
  revert hn
  refine Nat.binaryRecFromOne
    (motive := fun x => 1 ≤ x → ∃ t : List Bool, x.bits.reverse = true :: t) ?_ ?_ ?_ n
  · omega
  · intro _
    exact ⟨[], by simp⟩
  · intro b k hk ih _
    obtain ⟨t, ht⟩ := ih (by omega)
    rw [Nat.bits_append_bit k b (by omega), List.reverse_cons, ht]
    exact ⟨t ++ [b], rfl⟩

lemma bits_readBits (t : List Bool) :
    1 ≤ readBits (t ++ [true]) ∧ (readBits (t ++ [true])).bits = t ++ [true] := by
  induction t with
  | nil => simp [readBits]
  | cons b t ih =>
    obtain ⟨hp, he⟩ := ih
    change 1 ≤ Nat.bit b (readBits (t ++ [true])) ∧
      (Nat.bit b (readBits (t ++ [true]))).bits = b :: (t ++ [true])
    constructor
    · cases b <;> simp only [Nat.bit_false_apply, Nat.bit_true_apply] <;> omega
    · rw [Nat.bits_append_bit _ _ (by omega), he]

lemma binary_word (t : List Bool) : ∃ n : ℕ, 1 ≤ n ∧ n.bits.reverse = true :: t := by
  obtain ⟨hp, hb⟩ := bits_readBits t.reverse
  refine ⟨_, hp, ?_⟩
  rw [hb, ← List.reverse_cons, List.reverse_reverse]

lemma position_eq (n r : ℕ) (hr : 1 ≤ r) (hw : w r = n.bits.reverse) : A342786 n = r := by
  have hs : {m : ℕ | 1 ≤ m ∧ w m = n.bits.reverse} = {r} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hm
      have h := congrArg rankWord (hm.2.trans hw.symm)
      simpa only [rank_w] using h
    · rintro rfl
      exact ⟨hr, hw⟩
  unfold A342786
  rw [hs, csInf_singleton]

lemma a_spec (n : ℕ) (hn : 1 ≤ n) : 1 ≤ a n ∧ w (3 * a n) = n.bits.reverse := by
  obtain ⟨t, ht⟩ := leading_bit n hn
  have hw := w_rank (true :: t)
  rw [rankWord] at hw
  have hh := position_eq n (3 * rankWord t + 3) (by omega) (hw.trans ht.symm)
  have ha : a n = rankWord t + 1 := by
    unfold a
    rw [hh]
    omega
  have hmul : 3 * a n = 3 * rankWord t + 3 := by omega
  exact ⟨by omega, hmul ▸ (hw.trans ht.symm)⟩

end OMA.S_oeis_a342793

open OMA.S_oeis_a342793

theorem OMA.solution : type_of% @OMA.S_oeis_a342793.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    exact (a_spec n hn).1
  · intro n hn m hm he
    have h := (a_spec n hn).2.symm.trans (congrArg (fun k => w (3 * k)) he) |>.trans (a_spec m hm).2
    have hb := congrArg (fun t : List Bool => readBits t.reverse) h
    simpa only [List.reverse_reverse, readBits_bits] using hb
  · intro m hm
    change 1 ≤ m at hm
    obtain ⟨n, hn, hb⟩ := binary_word (w (m - 1))
    have hw := w_rank (true :: w (m - 1))
    rw [rankWord, rank_w] at hw
    have he : 3 * (m - 1) + 3 = 3 * m := by omega
    rw [he] at hw
    have hh := position_eq n (3 * m) (by omega) (hw.trans hb.symm)
    refine ⟨n, hn, ?_⟩
    change A342786 n / 3 = m
    rw [hh]
    omega
