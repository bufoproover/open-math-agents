import OMAStatements.S_oeis_a373321

namespace OMA.S_oeis_a373321

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem localWeights : ∀ d : Fin 1000,
    (threeDigits d true).sum ≤ 490 ∧ (group (fun _ => String.ofList []) d 1).sum ≤ 490 := by
  decide

lemma sumLettersAux (l : List Char) :
    (l.map (fun c => min 26 (c.toNat - 64))).sum ≤ 26 * l.length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h : min 26 (c.toNat - 64) ≤ 26 := min_le_left _ _
    omega

lemma sumLetters (s : String) : (letters s).sum ≤ 26 * s.length := by
  simpa [letters, String.length_toList] using sumLettersAux s.toList

lemma groupLow (scale : ℕ → String) (d : ℕ) (hd : d < 1000) :
    (group scale d 0).sum ≤ 490 ∧ (group scale d 1).sum ≤ 490 := by
  have h := localWeights ⟨d, hd⟩
  constructor
  · by_cases hz : d = 0
    · simp [group, hz]
    · simpa [group, hz] using h.1
  · simpa [group] using h.2

lemma groupBound (scale : ℕ → String) (hs : ∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1))
    (d k : ℕ) (hd : d < 1000) : (group scale d k).sum ≤ 1000 * (k + 1) := by
  rcases k with _ | _ | k
  · have h := (groupLow scale d hd).1
    omega
  · change (group scale d 1).sum ≤ 2000
    exact (groupLow scale d hd).2.trans (by decide)
  · by_cases hz : d = 0
    · simp [group, hz]
    have h : (threeDigits d true).sum ≤ 490 := (localWeights ⟨d, hd⟩).1
    have hl := sumLetters (scale (k + 2))
    have hlen := hs (k + 2) (by omega)
    have he : (if d = 1 then [] else [19] : List ℕ).sum ≤ 19 := by
      split <;> decide
    simp only [group, if_neg hz, List.sum_append]
    omega

lemma spellingBound (scale : ℕ → String) (hs : ∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1))
    (n k : ℕ) : (spelling scale n k).sum ≤ 2000 * (k + 1) * n := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases hz : n = 0
    · simp [hz, spelling]
    rw [spelling, if_neg hz, List.sum_append]
    have hr := ih (n / 1000) (Nat.div_lt_self (by omega) (by decide : 1 < 1000)) (k + 1)
    have hg := groupBound scale hs (n % 1000) k (Nat.mod_lt _ (by decide))
    calc
      _ ≤ 2000 * (k + 1 + 1) * (n / 1000) + 1000 * (k + 1) := add_le_add hr hg
      _ ≤ 2000 * (2 * (k + 1)) * (n / 1000) + 2000 * (k + 1) := by
        gcongr <;> omega
      _ = 2000 * (k + 1) * (2 * (n / 1000) + 1) := by ring
      _ ≤ _ := by gcongr; omega

lemma spellingLt (scale : ℕ → String) (hs : ∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1))
    (n : ℕ) (hn : 1000 ≤ n) : (spelling scale n 0).sum < n := by
  rw [spelling, if_neg (show n ≠ 0 by omega), List.sum_append]
  rw [spelling, if_neg (show n / 1000 ≠ 0 by omega), List.sum_append]
  change (spelling scale (n / 1000 / 1000) 2).sum +
    (group scale (n / 1000 % 1000) 1).sum + (group scale (n % 1000) 0).sum < n
  have h₀ := (groupLow scale (n % 1000) (Nat.mod_lt _ (by decide))).1
  have h₁ := (groupLow scale (n / 1000 % 1000) (Nat.mod_lt _ (by decide))).2
  have h₂ := spellingBound scale hs (n / 1000 / 1000) 2
  omega

def cutTest (n : ℕ) : Bool :=
  let l := threeDigits n true
  (List.range (l.length + 1)).any fun i => Nat.dist (l.take i).sum (l.drop i).sum == n

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem smallChecks : (List.range 1000).all (fun n => (n == 0) || (cutTest n == listed.contains n)) = true := by
  decide

lemma smallCase (scale : ℕ → String) (n : ℕ) (hp : 0 < n) (hn : n < 1000) :
    (∃ i ≤ (spelling scale n 0).length,
      Nat.dist ((spelling scale n 0).take i).sum ((spelling scale n 0).drop i).sum = n) ↔ n ∈ listed := by
  have hnz : n ≠ 0 := by omega
  have hdiv : n / 1000 = 0 := by omega
  have hspell : spelling scale n 0 = threeDigits n true := by
    rw [spelling, if_neg hnz, hdiv, Nat.mod_eq_of_lt hn, spelling]
    simp [group, hnz]
  have h := List.all_eq_true.mp smallChecks n (List.mem_range.mpr hn)
  simp only [Bool.or_eq_true, beq_iff_eq, hnz, false_or] at h
  have hcut : cutTest n = true ↔
      ∃ i ≤ (threeDigits n true).length,
        Nat.dist ((threeDigits n true).take i).sum ((threeDigits n true).drop i).sum = n := by
    simp only [cutTest, List.any_eq_true, List.mem_range, beq_iff_eq, Nat.lt_succ_iff]
  rw [hspell, ← hcut, h, List.contains_iff_mem]

lemma cutBound (l : List ℕ) (i : ℕ) : Nat.dist (l.take i).sum (l.drop i).sum ≤ l.sum := by
  have h : (l.take i).sum + (l.drop i).sum = l.sum := by
    rw [← List.sum_append, List.take_append_drop]
  unfold Nat.dist
  omega

end OMA.S_oeis_a373321

open OMA.S_oeis_a373321

theorem OMA.solution : type_of% @OMA.S_oeis_a373321.main := by
  intro scale hs n hp
  by_cases hn : n < 1000
  · exact smallCase scale n hp hn
  · have hw := spellingLt scale hs n (by omega)
    constructor
    · rintro ⟨i, _, hi⟩
      have hb := cutBound (spelling scale n 0) i
      omega
    · intro hm
      simp only [listed, List.mem_cons, List.not_mem_nil, or_false] at hm
      omega
