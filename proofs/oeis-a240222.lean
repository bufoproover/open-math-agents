import OMAStatements.S_oeis_a240222
import Mathlib.Data.Nat.GCD.Basic

namespace OMA.S_oeis_a240222

lemma oma_run_ud (w : List Step) (m : ℕ) :
    run (Step.u :: Step.d :: w) m =
      if m % 2 = 1 then run w ((3 * m + 1) / 2) else none := by
  by_cases h : m % 2 = 1
  · have h' : (3 * m + 1) % 2 = 0 := by omega
    simp [run, step, h, h']
  · simp [run, step, h]

lemma oma_run_udd (w : List Step) (m : ℕ) :
    (run (Step.u :: Step.d :: Step.d :: w) m).isSome ↔
      ∃ t : ℕ, m = 1 + 4 * t ∧ (run w (1 + 3 * t)).isSome := by
  rw [oma_run_ud]
  by_cases hu : m % 2 = 1
  · rw [if_pos hu]
    by_cases hd : ((3 * m + 1) / 2) % 2 = 0
    · have hm : m = 1 + 4 * (m / 4) := by omega
      have he : (3 * m + 1) / 2 / 2 = 1 + 3 * (m / 4) := by omega
      simp only [run, step, if_pos hd, Option.bind, he]
      exact ⟨fun h => ⟨m / 4, hm, h⟩, fun ⟨t, ht, h⟩ => by
        have ht' : t = m / 4 := by omega
        simpa only [ht'] using h⟩
    · simp [run, step, hd]
      intro t ht
      omega
  · simp [hu]
    intro t ht
    omega

lemma oma_run_words (n m : ℕ) :
    (run ((List.replicate n [Step.u, Step.d, Step.d]).flatten ++ [Step.u, Step.d]) m).isSome ↔
      ∃ k : ℕ, m = 1 + 2 ^ (2 * n + 1) * k := by
  induction n generalizing m with
  | zero =>
      change (run (Step.u :: Step.d :: []) m).isSome ↔ ∃ k : ℕ, m = 1 + 2 * k
      rw [oma_run_ud]
      by_cases h : m % 2 = 1
      · simp [h, run]
        exact ⟨m / 2, by omega⟩
      · simp [h]
        intro k hk
        omega
  | succ n ih =>
      change (run (Step.u :: Step.d :: Step.d ::
          ((List.replicate n [Step.u, Step.d, Step.d]).flatten ++ [Step.u, Step.d])) m).isSome ↔ _
      rw [oma_run_udd]
      simp only [ih]
      have hp : (2 : ℕ) ^ (2 * (n + 1) + 1) = 4 * 2 ^ (2 * n + 1) := by
        rw [show 2 * (n + 1) + 1 = 2 + (2 * n + 1) by omega, pow_add]
        rfl
      rw [hp]
      constructor
      · rintro ⟨t, rfl, j, hj⟩
        have hd : 2 ^ (2 * n + 1) ∣ 3 * t := ⟨j, Nat.add_left_cancel hj⟩
        have hc : Nat.Coprime (2 ^ (2 * n + 1)) 3 :=
          (by decide : Nat.Coprime 2 3).pow_left _
        obtain ⟨k, hk⟩ := hc.dvd_of_dvd_mul_left hd
        exact ⟨k, by rw [hk, Nat.mul_assoc]⟩
      · rintro ⟨k, rfl⟩
        exact ⟨2 ^ (2 * n + 1) * k, by rw [Nat.mul_assoc], 3 * k, by rw [Nat.mul_left_comm 3]⟩

end OMA.S_oeis_a240222

open OMA.S_oeis_a240222

theorem OMA.solution : type_of% @OMA.S_oeis_a240222.main := by
  intro n hn m
  cases n with
  | zero => omega
  | succ n =>
      have h₁ : n + 1 - 1 = n := by omega
      have h₂ : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      simpa only [Follows, word, M, h₁, h₂] using oma_run_words n m
