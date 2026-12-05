import OMAStatements.S_mo_490637

open scoped BigOperators
open Finset

namespace OMA.Mo490637

def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => sumTo f m + f (m+1)

lemma sumTo_eq (f : ℕ → ℕ) (m : ℕ) : sumTo f m = ∑ k ∈ Icc 1 m, f k := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih =>
    have hs : Icc 1 (m+1) = insert (m+1) (Icc 1 m) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [sumTo, ih, hs, sum_insert (by simp), add_comm]

def bin (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

lemma bin_eq (n k : ℕ) : bin n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

def total (m t : ℕ) : ℕ := sumTo (fun k => bin (2*k-1) k * bin (t-2*k) k) m

def checks : ℕ → Bool
  | 0 => true
  | i+1 => decide (total ((i+7)/3) (i+7) ≤ 2 * total ((i+7)/3) (i+6)) && checks i

lemma checks_sound (b i : ℕ) (hi : i < b) (hc : checks b = true) :
    total ((i+7)/3) (i+7) ≤ 2 * total ((i+7)/3) (i+6) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [checks, Bool.and_eq_true] at hc
    by_cases he : i = b
    · subst i
      exact of_decide_eq_true hc.1
    · exact ih (by omega) hc.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma checks_verified : checks 144 = true := by decide

lemma cast_total (m t : ℕ) : (total m t : ℚ) =
    ∑ k ∈ Icc 1 m, OMA.S_mo_490637.w k * ((t-2*k).choose k : ℚ) := by
  simp only [total, sumTo_eq, Nat.cast_sum, Nat.cast_mul, bin_eq, OMA.S_mo_490637.w]

end OMA.Mo490637

open OMA.Mo490637 OMA.S_mo_490637 in
theorem OMA.solution : type_of% @OMA.S_mo_490637.main := by
  intro n hn
  have hn' := Finset.mem_Icc.mp hn
  have hi : n-7 < 144 := by omega
  have h := checks_sound 144 (n-7) hi checks_verified
  rw [show n-7+7 = n by omega, show n-7+6 = n-1 by omega] at h
  have hq : (total (n/3) n : ℚ) ≤ 2 * (total (n/3) (n-1) : ℚ) := by
    exact_mod_cast h
  rw [cast_total, cast_total] at hq
  have hm : 1 ∈ Icc 1 (n/3) := by
    apply mem_Icc.mpr
    omega
  have hd : 0 < ∑ k ∈ Icc 1 (n/3), w k := by
    apply lt_of_lt_of_le (b := w 1)
    · norm_num [w]
    · exact single_le_sum (fun k _ => by unfold w; positivity) hm
  unfold E
  rw [← mul_div_assoc]
  exact (div_le_div_iff_of_pos_right hd).2 hq