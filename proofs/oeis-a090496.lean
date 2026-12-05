import OMAStatements.S_oeis_a090496

open Finset
open OMA.S_oeis_a090496

namespace OMA.BernoulliFiber

noncomputable def regular (p : ℕ) [Fact p.Prime] : Subring ℚ :=
  (Rat.padicValuation p).valuationSubring.toSubring

lemma mem_regular (p : ℕ) [Fact p.Prime] (x : ℚ) : x ∈ regular p ↔ ¬ p ∣ x.den :=
  (Valuation.mem_valuationSubring_iff _ _).trans Rat.padicValuation_le_one_iff

lemma nat_mem (p : ℕ) [Fact p.Prime] (a : ℕ) : (a : ℚ) ∈ regular p := by simp

lemma frac_mem (p : ℕ) [Fact p.Prime] (a : ℤ) (d : ℕ) (h : ¬ p ∣ d) :
    (a : ℚ) / d ∈ regular p := by
  rw [mem_regular]
  intro h'
  have he : (a : ℚ) / d = Rat.divInt a (d : ℤ) := by simp [Rat.divInt_eq_div]
  have hd := Rat.den_dvd a (d : ℤ)
  rw [← he] at hd
  exact h (h'.trans (by exact_mod_cast hd))

lemma scale_mem (p : ℕ) [Fact p.Prime] (x : ℚ) :
    x / (p : ℚ) ∈ regular p ↔ (p : ℤ) ∣ x.num := by
  have hp : p.Prime := Fact.out
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  constructor
  · intro hx
    generalize hy : x / (p : ℚ) = y at hx
    have he : x = (p : ℚ) * y := by rw [← hy]; field_simp
    have H : (x.num : ℚ) * y.den = (p : ℚ) * y.num * x.den := by
      have hx' := Rat.num_div_den x
      have hy' := Rat.num_div_den y
      rw [div_eq_iff (by exact_mod_cast x.den_nz)] at hx'
      rw [div_eq_iff (by exact_mod_cast y.den_nz)] at hy'
      rw [hx', hy', he]
      ring
    have H' : x.num * (y.den : ℤ) = (p : ℤ) * y.num * x.den := by exact_mod_cast H
    have hxmul : (p : ℤ) ∣ x.num * (y.den : ℤ) := by rw [H', mul_assoc]; exact dvd_mul_right _ _
    have hprime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    exact (hprime.dvd_mul.mp hxmul).resolve_right (by exact_mod_cast (mem_regular p y).mp hx)
  · rintro ⟨a, ha⟩
    have hxd : ¬ p ∣ x.den := by
      intro hd
      apply Nat.not_coprime_of_dvd_of_dvd hp.one_lt _ hd x.reduced
      rw [← Int.natCast_dvd, ha]
      exact dvd_mul_right _ _
    have H : x / (p : ℚ) = (a : ℚ) / x.den := by
      conv_lhs => rw [← Rat.num_div_den x, ha, Int.cast_mul, Int.cast_natCast]
      field_simp [hpq]
    rw [H]
    exact frac_mem p a x.den hxd

lemma bern_mem (p : ℕ) [Fact p.Prime] (hp2 : 2 < p) (i : ℕ) :
    (p : ℚ) * bernoulli i ∈ regular p := by
  have hp : p.Prime := Fact.out
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases Nat.even_or_odd i with ⟨k, hk⟩ | hodd
  · rw [show i = 2 * k by omega]
    obtain ⟨a, ha⟩ := Bernoulli.vonStaudt_clausen k
    have ha' : (a : ℚ) = bernoulli (2*k) + ∑ q ∈ (range (2*k+2)).filter (fun q => q.Prime ∧ q-1 ∣ 2*k), (1:ℚ)/q := ha
    have he : bernoulli (2*k) = (a : ℚ) - ∑ q ∈ (range (2*k+2)).filter (fun q => q.Prime ∧ q-1 ∣ 2*k), (1:ℚ)/q := by linarith only [ha']
    have ham : (a : ℚ) ∈ regular p := by simp
    rw [he, mul_sub, mul_sum]
    refine (regular p).sub_mem ((regular p).mul_mem (nat_mem p p) ham) (sum_mem ?_)
    intro q hq
    have hqp := (mem_filter.mp hq).2.1
    by_cases h : p = q
    · subst q
      simp [hpq, (regular p).one_mem]
    · rw [← mul_div_assoc, mul_one]
      exact frac_mem p (p : ℤ) q (fun hd => h ((hqp.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one))
  · by_cases hi : i = 1
    · subst i
      rw [bernoulli_one, neg_div, mul_neg, ← mul_div_assoc, mul_one]
      apply (regular p).neg_mem
      exact frac_mem p (p : ℤ) 2 (fun hd => (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hd))
    · rw [bernoulli_eq_zero_of_odd hodd (by have := hodd.pos; omega), mul_zero]
      exact (regular p).zero_mem

lemma faulhaber_mem (p m : ℕ) [Fact p.Prime] (hp2 : 2 < p) (hm : Even m) (hm4 : 4 ≤ m)
    (hd : ¬ p ∣ m+1) :
    ((∑ k ∈ range p, (k : ℚ)^m) - (p : ℚ)*bernoulli m) / (p : ℚ)^2 ∈ regular p := by
  have hp : p.Prime := Fact.out
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hinv : (1 : ℚ) / (m+1 : ℕ) ∈ regular p := frac_mem p 1 (m+1) hd
  rw [sum_range_pow, sum_range_succ, Nat.choose_succ_self_right]
  have E : bernoulli m * ((m + 1 : ℕ) : ℚ) * (p : ℚ) ^ (m + 1 - m) / (m + 1) = (p : ℚ) * bernoulli m := by
    rw [show m+1-m=1 by omega, pow_one, Nat.cast_add, Nat.cast_one]
    have hh : (m : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  rw [E, add_sub_cancel_right, Finset.sum_div]
  apply sum_mem
  intro i hi
  have hit := mem_range.mp hi
  by_cases he : i+1=m
  · have hodd : Odd i := by obtain ⟨j,hj⟩ := hm; exact ⟨j-1, by omega⟩
    simp [bernoulli_eq_zero_of_odd hodd (by omega), (regular p).zero_mem]
  · have hs : m+1-i = (m-i-2)+3 := by omega
    rw [hs, pow_add]
    have Eq : bernoulli i * (((m + 1).choose i : ℕ) : ℚ) * ((p : ℚ)^(m-i-2) * (p : ℚ)^3) / (m + 1) / (p : ℚ)^2 =
        ((p : ℚ) * bernoulli i) * (((m+1).choose i : ℕ) : ℚ) * (p : ℚ)^(m-i-2) * (1 / ((m+1 : ℕ) : ℚ)) := by
      push_cast
      have hh : (m : ℚ) + 1 ≠ 0 := by positivity
      field_simp
    rw [Eq]
    exact (regular p).mul_mem ((regular p).mul_mem ((regular p).mul_mem (bern_mem p hp2 i) (nat_mem p _)) ((regular p).pow_mem (nat_mem p p) _)) hinv

lemma nat_square_mem (p a : ℕ) [Fact p.Prime] : (a : ℚ)/(p : ℚ)^2 ∈ regular p ↔ p^2 ∣ a := by
  have hp : p.Prime := Fact.out
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ht (b : ℕ) : (b : ℚ)/(p : ℚ) ∈ regular p ↔ p ∣ b := by
    rw [scale_mem, Rat.num_natCast, Int.natCast_dvd_natCast]
  by_cases ha : p ∣ a
  · obtain ⟨k, rfl⟩ := ha
    have E : ((p*k : ℕ) : ℚ)/(p : ℚ)^2 = (k : ℚ)/(p : ℚ) := by push_cast; field_simp
    rw [E, ht, pow_two, Nat.mul_dvd_mul_iff_left hp.pos]
  · constructor
    · intro H
      exfalso
      apply ha
      apply (ht a).mp
      convert (regular p).mul_mem (nat_mem p p) H using 1
      field_simp
    · intro H
      exact (ha ((dvd_mul_right p p).trans (by simpa [pow_two] using H))).elim

lemma criterion (p n : ℕ) [Fact p.Prime] (hp2 : 2 < p) (hn : 2 ≤ n)
    (hd : ¬ p ∣ 2*n) (hd1 : ¬ p ∣ 2*n+1) :
    p ∣ N1 n ↔ p^2 ∣ (∑ k ∈ range p, k^(2*n)) := by
  have hp : p.Prime := Fact.out
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hnq : (2 : ℚ) * n ≠ 0 := by positivity
  let S : ℕ := ∑ k ∈ range p, k^(2*n)
  have H := faulhaber_mem p (2*n) hp2 ⟨n, by omega⟩ (by omega) hd1
  have E : (S : ℚ)/(p : ℚ)^2 - bernoulli (2*n)/(p : ℚ) ∈ regular p := by
    convert H using 1
    simp only [S, Nat.cast_sum, Nat.cast_pow]
    field_simp
  have H1 : bernoulli (2*n)/(p : ℚ) ∈ regular p ↔ (S : ℚ)/(p : ℚ)^2 ∈ regular p := by
    constructor
    · intro h
      simpa only [sub_add_cancel] using (regular p).add_mem E h
    · intro h
      simpa only [sub_sub_cancel] using (regular p).sub_mem h E
  have hinv : (1 : ℚ)/(2*(n : ℚ)) ∈ regular p := by
    simpa using frac_mem p 1 (2*n) hd
  have hmem : (2 : ℚ)*(n : ℚ) ∈ regular p := by simpa using nat_mem p (2*n)
  unfold N1
  rw [← Int.natCast_dvd, ← scale_mem, ← nat_square_mem, ← H1]
  constructor
  · intro h
    convert (regular p).mul_mem hmem h using 1
    field_simp
  · intro h
    convert (regular p).mul_mem hinv h using 1
    field_simp

def modPow (q a : ℕ) : ℕ → ℕ → ℕ
| 0, _ => 1
| f+1, n =>
  let x := modPow q a f (n / 2)
  if n % 2 = 0 then x * x % q else x * x * a % q

lemma modPow_spec (q a f n : ℕ) (hn : n < 2^f) : modPow q a f n ≡ a^n [MOD q] := by
  induction f generalizing n with
  | zero =>
    have : n = 0 := by simp at hn; omega
    subst n
    simp [modPow, Nat.ModEq]
  | succ f ih =>
    have hdiv : n / 2 < 2^f := by rw [pow_succ] at hn; omega
    have H := ih (n / 2) hdiv
    rw [modPow]
    split_ifs with h
    · have E : a^n = a^(n/2)*a^(n/2) := by
        rw [← pow_add]
        congr 1
        omega
      rw [E]
      exact (Nat.mod_modEq _ _).trans (H.mul H)
    · have E : a^n = a^(n/2)*a^(n/2)*a := by
        rw [← pow_add, ← pow_succ]
        congr 1
        omega
      rw [E]
      exact (Nat.mod_modEq _ _).trans ((H.mul H).mul (Nat.ModEq.refl _))

def powerSum (q m : ℕ) : ℕ → ℕ
| 0 => 0
| k+1 => (powerSum q m k + modPow q k 15 m) % q

lemma powerSum_spec (q m k : ℕ) (hm : m < 2^15) : powerSum q m k ≡ (∑ j ∈ range k, j^m) [MOD q] := by
  induction k with
  | zero => simp [powerSum, Nat.ModEq]
  | succ k ih =>
    rw [powerSum, sum_range_succ]
    exact (Nat.mod_modEq _ _).trans (ih.add (modPow_spec q k 15 m hm))

lemma powerSum_dvd (q m k : ℕ) (hq : 0 < q) (hm : m < 2^15) : q ∣ (∑ j ∈ range k, j^m) ↔ powerSum q m k = 0 := by
  have H := powerSum_spec q m k hm
  change powerSum q m k % q = _ at H
  have hb : powerSum q m k < q := by cases k <;> simp [powerSum, hq, Nat.mod_lt]
  rw [Nat.mod_eq_of_lt hb] at H
  rw [H, Nat.dvd_iff_mod_eq_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma numerical : powerSum (157^2) 9578 157 = 0 ∧ powerSum (157^2) 17114 157 = 0 ∧
    powerSum (61^2) 9578 61 ≠ 0 ∧ powerSum (109^2) 17114 109 ≠ 0 := by
  decide +kernel

lemma q_pair (n r : ℕ) (hnd : 2*n-1 = 157*r) (hr : r.Prime)
    (hh : 157 ∣ N1 n) (hh' : ¬ r ∣ N1 n) : q n = 157 := by
  have hcop : (N1 n).Coprime r := (hr.coprime_iff_not_dvd.mpr hh').symm
  rw [q, hnd, Nat.gcd_comm (N1 n) (157*r), hcop.symm.gcd_mul_right_cancel, Nat.gcd_comm]
  exact Nat.gcd_eq_right hh

lemma computed (p n : ℕ) [Fact p.Prime] (hp : 2 < p) (hn : 2 ≤ n) (hm : 2*n < 2^15)
    (hd : ¬ p ∣ 2*n) (hd1 : ¬ p ∣ 2*n+1) :
    p ∣ N1 n ↔ powerSum (p^2) (2*n) p = 0 := by
  have hprime : p.Prime := Fact.out
  exact (criterion p n hp hn hd hd1).trans (powerSum_dvd _ _ _ (pow_pos hprime.pos _) hm)

end OMA.BernoulliFiber

open OMA.BernoulliFiber

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a090496.main) := by
  intro h
  have : Fact (Nat.Prime 157) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 61) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 109) := ⟨by norm_num⟩
  have h1 : q 4789 = 157 := by
    apply q_pair 4789 61 (by decide) Fact.out
    · exact (computed 157 4789 (by decide) (by decide) (by decide) (by decide) (by decide)).mpr numerical.1
    · exact fun hd => numerical.2.2.1 ((computed 61 4789 (by decide) (by decide) (by decide) (by decide) (by decide)).mp hd)
  have h2 : q 8557 = 157 := by
    apply q_pair 8557 109 (by decide) Fact.out
    · exact (computed 157 8557 (by decide) (by decide) (by decide) (by decide) (by decide)).mpr numerical.2.1
    · exact fun hd => numerical.2.2.2 ((computed 109 8557 (by decide) (by decide) (by decide) (by decide) (by decide)).mp hd)
  obtain ⟨n₀, hr⟩ := h 157 Fact.out
  obtain ⟨k, hk⟩ := hr 4789 h1
  obtain ⟨l, hl⟩ := hr 8557 h2
  change 4789 = n₀ + 12246 * k at hk
  change 8557 = n₀ + 12246 * l at hl
  omega
