import OMAStatements.S_oeis_a105403
import Mathlib.NumberTheory.LucasPrimality

namespace SmoothGap
open OMA.S_oeis_a105403

abbrev p : ℕ := 17156653171081601
abbrev q : ℕ := 17156653171081759

lemma factorBound (n : ℕ) (h : gpf n = 79) {r : ℕ} (hr : r.Prime) (hd : r ∣ n) (hn : n ≠ 0) : r ≤ 79 := by
  rw [← h]
  exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hr, hd, hn⟩)

lemma gpf_p : gpf (p - 1) = 79 := by
  decide +kernel

lemma gpf_q : gpf (q - 1) = 79 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma p_prime : p.Prime := by
  apply lucas_primality p (3 : ZMod p)
  · reduce_mod_char
  · intro r hr hd
    have hb := factorBound (p-1) gpf_p hr hd (by decide)
    interval_cases r <;> norm_num at hr <;> norm_num at hd
    all_goals (reduce_mod_char; decide)

set_option maxHeartbeats 1000000 in
lemma q_prime : q.Prime := by
  apply lucas_primality q (3 : ZMod q)
  · reduce_mod_char
  · intro r hr hd
    have hb := factorBound (q-1) gpf_q hr hd (by decide)
    interval_cases r <;> norm_num at hr <;> norm_num at hd
    all_goals (reduce_mod_char; decide)

def trialDivisor (t : ℕ) : ℕ :=
  ([3,5,7,11,13,17,19,23,29,31,37,41,53,59,67,79,101,103,157,337,463,1361,
    2129,3023,22433,23993,45131,91583,121763,3294541,8503283].find? (fun d => t % d == 0)).getD 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma gapCertificate : ∀ j : Fin 78,
    let t := p + 2 + 2 * j.val
    let d := trialDivisor t
    1 < d ∧ d < t ∧ t % d = 0 := by
  decide +kernel

lemma noPrimeBetween {t : ℕ} (hl : p < t) (hu : t < q) (ht : t.Prime) : False := by
  have hodd : t % 2 = 1 := by
    by_contra h
    have hd : 2 ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
    have he := ht.eq_one_or_self_of_dvd 2 hd
    unfold p at hl
    omega
  let j : Fin 78 := ⟨(t - (p + 2)) / 2, by dsimp [p,q] at hl hu ⊢; omega⟩
  have hj : p + 2 + 2 * j.val = t := by dsimp [p,j] at hl ⊢; omega
  have hc := gapCertificate j
  dsimp only at hc
  rw [hj] at hc
  have he := ht.eq_one_or_self_of_dvd (trialDivisor t) (Nat.dvd_of_mod_eq_zero hc.2.2)
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma smallBound : Nat.nth Nat.Prime 216 < 1400 := by
  apply Nat.nth_lt_of_lt_count
  decide +kernel
end SmoothGap

open OMA.S_oeis_a105403 SmoothGap in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a105403.main) := by
  intro h
  let i := Nat.count Nat.Prime p
  let j := Nat.count Nat.Prime q
  have hi : Nat.nth Nat.Prime i = p := Nat.nth_count p_prime
  have hj : Nat.nth Nat.Prime j = q := Nat.nth_count q_prime
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hij : i < j := by
    apply mono.lt_iff_lt.mp
    rw [hi, hj]
    decide
  have hlo : p < Nat.nth Nat.Prime (i+1) := by
    rw [← hi]
    exact mono (Nat.lt_succ_self i)
  have hup : Nat.nth Nat.Prime (i+1) ≤ q := by
    rw [← hj]
    exact mono.monotone (Nat.succ_le_of_lt hij)
  have hn : Nat.nth Nat.Prime (i+1) = q := by
    refine le_antisymm hup (le_of_not_gt ?_)
    intro ht
    exact noPrimeBetween hlo ht (Nat.prime_nth_prime (i+1))
  have hib : 216 < i := by
    apply mono.lt_iff_lt.mp
    rw [hi]
    exact smallBound.trans (by decide)
  have hmem : i+1 ∈ {n : ℕ | 1 ≤ n ∧ gpf (prime n - 1) = gpf (prime (n+1) - 1)} := by
    refine ⟨by omega, ?_⟩
    simp only [prime, Nat.add_sub_cancel, hi, hn, gpf_p, gpf_q]
  rw [h] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  omega
