import OMAStatements.S_oeis_a210210

namespace APCheck

open Nat Finset

def copies (u w : Nat) : Nat → Nat
  | 0 => u
  | t+1 => let v := copies u w t; v ||| (v <<< (w * (1 <<< t)))

lemma copies_bit {u w : Nat} (hu : u < 2^w) (t i : Nat) :
    (copies u w t).testBit i = if i < w * 2^t then u.testBit (i % w) else false := by
  induction t generalizing i with
  | zero =>
    simp only [copies, pow_zero, Nat.mul_one]
    split
    · rw [Nat.mod_eq_of_lt (by assumption)]
    · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega)))
  | succ t ih =>
    rw [copies, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, pow_succ]
    simp only [Nat.shiftLeft_eq, Nat.one_mul, ← Nat.mul_assoc]
    set b := w * 2 ^ t with hb
    by_cases h : i < b
    · simp [h, show ¬i ≥ b by omega, show i < b * 2 by omega]
    · have he : (i-b) % w = i % w := by
        calc
          _ = (i-b+b) % w := by rw [hb, Nat.add_mul_mod_self_left]
          _ = _ := by rw [Nat.sub_add_cancel (by omega : b ≤ i)]
      simp [h,he, show i ≥ b by omega,
        show (i-b < b) = (i < b * 2) from propext ⟨by omega, by omega⟩]

def marks (a w d : Nat) : Nat :=
  let r := a % d
  let pad := d*d-a
  ((copies 1 d (((w+r)/d).log2+1) >>> (r+pad)) <<< pad)

lemma marks_bit {a w d i : Nat} (hd : 0 < d) (hi : i < w) :
    (marks a w d).testBit i = true ↔ d*d ≤ a+i ∧ d ∣ a+i := by
  simp only [marks, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq]
  have hsize : i + a%d < d * 2^(((w+a%d)/d).log2+1) := by
    have hlt := Nat.lt_log2_self (n := (w+a%d)/d)
    have hh := (Nat.div_lt_iff_lt_mul hd).mp hlt
    rw [Nat.mul_comm] at hh
    omega
  have aux (h : i ≥ d*d-a) :
      (copies 1 d (((w+a%d)/d).log2+1)).testBit (a%d+(d*d-a)+(i-(d*d-a))) = true ↔ d ∣ a+i := by
    rw [show a%d+(d*d-a)+(i-(d*d-a)) = i+a%d by omega,
      copies_bit (Nat.one_lt_two_pow (by omega)), if_pos hsize,
      Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.dvd_iff_mod_eq_zero]
    simp [Nat.add_comm, Nat.add_mod_mod]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨by omega, (aux h).mp h'⟩
  · rintro ⟨h,h'⟩
    exact ⟨by omega, (aux (by omega)).mpr h'⟩

def combine (a w : Nat) : List Nat → Nat
  | [] => 0
  | d::ds => marks a w d ||| combine a w ds

lemma combine_bit {a w i : Nat} (hi : i < w) (ds : List Nat) (hp : ∀ d ∈ ds, 0 < d) :
    (combine a w ds).testBit i = true ↔ ∃ d ∈ ds, d*d ≤ a+i ∧ d ∣ a+i := by
  induction ds with
  | nil => simp [combine]
  | cons d ds ih =>
    rw [combine, Nat.testBit_or, Bool.or_eq_true, marks_bit (hp d (by simp)) hi,
      ih (fun e he => hp e (by simp [he]))]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨e, he, h⟩)
      · exact ⟨d, Or.inl rfl, h⟩
      · exact ⟨e, Or.inr he, h⟩
    · rintro ⟨e, rfl | he, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨e, he, h⟩

def baseSieve (a w : Nat) (ds : List Nat) : Nat :=
  let low := if a = 0 then 3 else if a = 1 then 1 else 0
  ((1 <<< w)-1) ^^^ ((combine a w ds ||| low) &&& ((1 <<< w)-1))

lemma baseSieve_bit {a w i b : Nat} {ds : List Nat} (hi : i < w) (hm : a+i < b^2)
    (hd : ∀ d ∈ ds, 2 ≤ d) (hc : ∀ d < b, d.Prime → d ∈ ds) :
    (baseSieve a w ds).testBit i = true ↔ (a+i).Prime := by
  have hsmall : (if a = 0 then (3:Nat) else if a = 1 then 1 else 0).testBit i = true ↔ a+i < 2 := by
    split
    · subst a
      rw [show (3:Nat) = 2^2-1 by decide]
      simp only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq, Nat.zero_add]
    · split
      · subst a
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
        omega
      · simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
        omega
  simp only [baseSieve, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, Nat.shiftLeft_eq,
    Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]
  rw [show ∀ z : Bool, (true ^^ z) = true ↔ ¬ z = true by decide,
    Bool.or_eq_true, hsmall, combine_bit hi ds (fun d h => by have := hd d h; omega)]
  constructor
  · intro h
    by_contra hn
    have hl : 2 ≤ a+i := by omega
    let d := (a+i).minFac
    have hp : d.Prime := Nat.minFac_prime (by omega)
    have hs : d^2 ≤ a+i := Nat.minFac_sq_le_self (by omega : 0 < a+i) hn
    have hb : d < b := by
      by_contra! hh
      exact (not_le_of_gt hm) (le_trans (Nat.pow_le_pow_left hh 2) hs)
    exact h (Or.inl ⟨d, hc d hb hp, by simpa [pow_two] using hs, Nat.minFac_dvd _⟩)
  · intro hp h
    rcases h with ⟨d, hmem, hsq, hdiv⟩ | h
    · have hl := hd d hmem
      have he : d = a+i := (hp.eq_one_or_self_of_dvd d hdiv).resolve_left (by omega)
      nlinarith
    · exact (not_lt_of_ge hp.two_le) h

def divisors : List Nat :=
  (List.range 5000).filter (baseSieve 0 5000 ((List.range 69).map (·+2))).testBit

lemma divisors_mem {d : Nat} : d ∈ divisors ↔ d < 5000 ∧ d.Prime := by
  simp only [divisors, List.mem_filter, List.mem_range]
  apply and_congr_right
  intro hd
  simpa only [Nat.zero_add] using (baseSieve_bit (a := 0) (w := 5000) (i := d) (b := 71)
    hd (by omega) (by
      intro j hj
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hj
      omega) (by
      intro j hj hp
      exact List.mem_map.mpr ⟨j-2, List.mem_range.mpr (by have := hp.two_le; omega),
        Nat.sub_add_cancel hp.two_le⟩))

def sieve (a w : Nat) : Nat := baseSieve a w divisors

lemma sieve_bit {a w i : Nat} (hi : i < w) (ha : a+i < 5000^2) :
    (sieve a w).testBit i = true ↔ (a+i).Prime :=
  baseSieve_bit hi ha (fun _ h => (divisors_mem.mp h).2.two_le)
    (fun _ h hp => divisors_mem.mpr ⟨h,hp⟩)

def digit (w x i : Nat) : Nat := (x >>> (w*i)) % (1 <<< w)

lemma digit_test (w x i b : Nat) : (digit w x i).testBit b =
    (decide (b < w) && x.testBit (w*i+b)) := by
  simp [digit, Nat.shiftLeft_eq, Nat.add_comm]

lemma digit_shift (w x i j : Nat) : digit w (x >>> (w*i)) j = digit w x (i+j) := by
  simp [digit, Nat.shiftRight_add, Nat.mul_add]

lemma digit_lt (w x i : Nat) : digit w x i < 2^w := by
  simp only [digit, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_lt _ (by positivity)

lemma digit_add {w x y : Nat} (h : ∀ i, digit w x i + digit w y i < 2^w) (i : Nat) :
    digit w (x+y) i = digit w x i + digit w y i := by
  induction i generalizing x y with
  | zero =>
    have h0 := h 0
    simp only [digit, Nat.mul_zero, Nat.shiftRight_zero, Nat.shiftLeft_eq, Nat.one_mul] at h0 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 := h 0
    simp only [digit, Nat.mul_zero, Nat.shiftRight_zero, Nat.shiftLeft_eq, Nat.one_mul] at h0
    have hs : (x+y) >>> w = (x >>> w)+(y >>> w) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.add_div (by positivity : 0 < 2^w), if_neg (by omega : ¬ 2^w ≤ x % (2^w) + y % (2^w)), Nat.add_zero]
    simp only [Nat.add_comm i 1, ← digit_shift w _ 1]
    simp only [Nat.mul_one, hs]
    apply ih
    intro j
    have ha (z : Nat) := digit_shift w z 1 j
    simp only [Nat.mul_one] at ha
    rw [ha, ha]
    exact h (1+j)

def laneMask (w t : Nat) : Nat := copies ((1 <<< w)-1) (2*w) t

lemma digit_mask {w t x i : Nat} (hw : 0 < w) :
    digit (2*w) (x &&& laneMask w t) i = if i < 2^t then digit w x (2*i) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [digit_test, Nat.testBit_and, laneMask, Nat.shiftLeft_eq, Nat.one_mul]
  rw [copies_bit (u := 2^w-1) (by
    have hp : 0 < (2:Nat)^w := by positivity
    have hle := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : w ≤ 2*w)
    omega), Nat.testBit_two_pow_sub_one]
  by_cases hb : b < 2*w
  · have hmod : ((2*w)*i+b) % (2*w) = b := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    have he : ((2*w)*i+b < (2*w)*2^t) ↔ i < 2^t := by
      constructor
      · intro h
        by_contra! hc
        have := Nat.mul_le_mul_left (2*w) hc
        omega
      · intro h
        have hm := Nat.mul_le_mul_left (2*w) (Nat.succ_le_of_lt h)
        rw [Nat.mul_succ] at hm
        omega
    simp only [he, hmod, hb, decide_true, Bool.true_and]
    by_cases h : i < 2^t <;> by_cases h' : b < w <;>
      simp [h, h', digit_test, Nat.mul_assoc, Nat.mul_left_comm]
  · have hb' : ¬ b < w := by omega
    by_cases hi : i < 2^t <;> simp [hb, hb', hi, digit_test]

lemma laneMask_lt {w x i t : Nat} (hw : 0 < w) : digit (2*w) (x &&& laneMask w t) i < 2^w := by
  rw [digit_mask hw]
  split
  · apply digit_lt
  · positivity

def packed : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | k+1, t, z =>
    let w := 1 <<< k
    let x := packed k (t+1) z
    let m := laneMask w t
    (x &&& m) + ((x >>> w) &&& m)

lemma packed_digit (k t x i : Nat) (hi : i < 2^t) :
    digit (2^k) (packed k t x) i = ∑ b ∈ range (2^k), (x.testBit (2^k*i+b)).toNat := by
  induction k generalizing t i with
  | zero =>
    simp only [packed, pow_zero, sum_range_one, Nat.one_mul, Nat.add_zero]
    apply Nat.eq_of_testBit_eq
    intro b
    rw [digit_test, Nat.testBit_bool_toNat]
    cases b <;> cases h : x.testBit i <;> simp [h]
  | succ k ih =>
    have h0 : 2*i < 2^(t+1) := by rw [pow_succ]; omega
    have h1 : 2*i+1 < 2^(t+1) := by rw [pow_succ]; omega
    have hw : 0 < 2^k := by positivity
    simp only [packed, Nat.shiftLeft_eq, Nat.one_mul]
    rw [show 2^(k+1) = 2 * 2^k by rw [pow_succ, Nat.mul_comm]]
    rw [digit_add (fun j => by
      have ha := laneMask_lt (x := packed k (t+1) x) (i := j) (t := t) hw
      have hb := laneMask_lt (x := packed k (t+1) x >>> 2^k) (i := j) (t := t) hw
      rw [show (2:Nat)^(2*2^k) = 2^(2^k)*2^(2^k) by rw [two_mul, pow_add]]
      have hp : 2 ≤ (2:Nat)^(2^k) := Nat.pow_le_pow_right (n := 2) (by decide) hw
      have hh := Nat.mul_le_mul_right (2^(2^k)) hp
      omega)]
    rw [digit_mask hw, digit_mask hw, if_pos hi, if_pos hi]
    have hs := digit_shift (2^k) (packed k (t+1) x) 1 (2*i)
    rw [Nat.mul_one, Nat.add_comm 1] at hs
    rw [hs, ih _ _ h0, ih _ _ h1, two_mul (2^k), Finset.sum_range_add]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> congr 2 <;> ring

def total (w : Nat) : Nat → Nat → Nat
  | 0, a => digit w a 0
  | h+1, a => total w h a + total w h (a >>> (w*(1 <<< h)))

def checks (w : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, a, _, c, p, q, r => decide (p + digit w a 0 + (r+digit w c 0) < 2*q)
  | h+1, a, b, c, p, q, r =>
    let s := w*(1 <<< h)
    checks w h a b c p q r &&
      checks w h (a >>> s) (b >>> s) (c >>> s)
        (p+total w h a) (q+total w h b) (r+total w h c)

def pref (w a j : Nat) : Nat := ∑ i ∈ range j, digit w a i

lemma pref_split (w a i j : Nat) :
    pref w a (i+j) = pref w a i + pref w (a >>> (w*i)) j := by
  simp only [pref, Finset.sum_range_add, digit_shift]

lemma total_eq (w h a : Nat) : total w h a = pref w a (2^h) := by
  induction h generalizing a with
  | zero => simp [total, pref]
  | succ h ih =>
    simp only [total, Nat.shiftLeft_eq, Nat.one_mul, ih, pow_succ, Nat.mul_two, pref_split]

lemma check_spec (w h a b c p q r : Nat) (hc : checks w h a b c p q r = true)
    (j : Nat) (hj : j < 2^h) :
    p + pref w a (j+1) + (r+pref w c (j+1)) < 2*(q+pref w b j) := by
  induction h generalizing a b c p q r j with
  | zero =>
    have he : j = 0 := by simpa using hj
    subst j
    simpa [checks, pref] using hc
  | succ h ih =>
    simp only [checks, Nat.shiftLeft_eq, Nat.one_mul, Bool.and_eq_true, total_eq] at hc
    rw [pow_succ, Nat.mul_two] at hj
    by_cases h' : j < 2^h
    · exact ih a b c p q r hc.1 j h'
    · have he : j = 2^h+(j-2^h) := by omega
      have he' : j+1 = 2^h+(j-2^h+1) := by omega
      have hh := ih _ _ _ _ _ _ hc.2 (j-2^h) (by omega)
      have hx (x : Nat) := (congrArg (pref w x) he').trans (pref_split w x _ _)
      have hy := (congrArg (pref w b) he).trans (pref_split w b _ _)
      rw [hx a, hx c, hy]
      omega

def word (j : Nat) : Nat := packed 9 9 (sieve (262144*j) 262144)

def cert (j : Nat) : Nat := ([0, 23000, 43390, 62946, 82025, 100786, 119268, 137524, 155611, 173514, 191308, 209014, 226549, 244069, 261378,
    278737, 295947, 313085, 330177, 347259, 364195, 381113, 397906, 414771, 431502, 448182, 464881, 481615, 498177,
    514705, 531252, 547712, 564163, 580619, 597016, 613334, 629686, 646005, 662226, 678426, 694716, 710976, 727128,
    743287, 759401, 775549, 791652, 807738, 823749, 839845, 855732, 871735, 887642, 903648, 919552, 935512, 951351, 967230, 983029,
    998840, 1014733, 1030567, 1046324, 1062101, 1077871, 1093705, 1109376, 1125209, 1140879, 1156532, 1172267, 1187884,
    1203569, 1219173, 1234798, 1250343, 1266011, 1281651, 1297106, 1312746, 1328230, 1343756, 1359382, 1374873, 1390439,
    1405839, 1421284, 1436785, 1452313, 1467772] : List Nat)[j]!

lemma count_succ (a : Nat) : a.succ.primeCounting' = a.primeCounting' + if a.Prime then 1 else 0 :=
  Nat.count_succ _ _

lemma count_range (a b : Nat) :
    (a+b).primeCounting' = a.primeCounting' + ∑ i ∈ range b, if (a+i).Prime then 1 else 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    calc
      _ = (a+b).primeCounting' + (if (a+b).Prime then 1 else 0) := count_succ (a+b)
      _ = _ := by rw [ih, Finset.sum_range_succ, Nat.add_assoc]

lemma word_digit (s j : Nat) (hs : s < 89) (hj : j < 512) :
    (262144*s+512*(j+1)).primeCounting' = (262144*s+512*j).primeCounting' + digit 512 (word s) j := by
  have hd := packed_digit 9 9 (sieve (262144*s) 262144) j hj
  change digit 512 (word s) j = ∑ i ∈ range 512, ((sieve (262144*s) 262144).testBit (512*j+i)).toNat at hd
  rw [hd, show 262144*s+512*(j+1) = (262144*s+512*j)+512 by omega, count_range]
  refine congrArg (fun u : Nat => (262144*s+512*j).primeCounting' + u) ?_
  apply Finset.sum_congr rfl
  intro i hi
  have hib := Finset.mem_range.mp hi
  have hp := sieve_bit (a := 262144*s) (w := 262144) (i := 512*j+i) (by omega) (by omega)
  rw [Nat.add_assoc]
  cases hb : (sieve (262144*s) 262144).testBit (512*j+i)
  · exact if_neg (fun h => by rw [hb] at hp; exact Bool.false_ne_true (hp.mpr h))
  · exact if_pos (hp.mp hb)

lemma word_pref (s j : Nat) (hs : s < 89) (hj : j ≤ 512) :
    (262144*s+512*j).primeCounting' = (262144*s).primeCounting' + pref 512 (word s) j := by
  induction j with
  | zero => simp [pref]
  | succ j ih =>
    rw [word_digit s j hs (by omega), ih (by omega)]
    simp only [pref, Finset.sum_range_succ, Nat.add_assoc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma cert_next (s : Nat) (hs : s < 89) : cert s + total 512 9 (word s) = cert (s+1) := by
  interval_cases s <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma checked (s : Nat) (hs : s < 79) :
    checks 512 9 (word s) (word (s+5)) (word (s+10)) (cert s) (cert (s+5)) (cert (s+10)) = true := by
  interval_cases s <;> decide +kernel

lemma cert_eq (s : Nat) (hs : s ≤ 89) : cert s = (262144*s).primeCounting' := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hc := cert_next s (by omega)
    rw [total_eq, ih (by omega)] at hc
    rw [← hc, Nat.mul_succ]
    have hh := word_pref s 512 (by omega) (by decide)
    change (262144*s+262144).primeCounting' = _ at hh
    exact hh.symm

lemma count_lt (p : Nat) (hp : p < 20709376) :
    (p+2*1310720).primeCounting + p.primeCounting < 2*(p+1310720).primeCounting := by
  let s := p/262144
  let j := (p%262144)/512
  have hs : s < 79 := by dsimp [s]; omega
  have hj : j < 512 := by dsimp [j]; omega
  have hh := check_spec 512 9 _ _ _ _ _ _ (checked s hs) j hj
  rw [cert_eq s (by omega), cert_eq (s+5) (by omega), cert_eq (s+10) (by omega),
    ← word_pref s (j+1) (by omega) (by omega),
    ← word_pref (s+5) j (by omega) (by omega),
    ← word_pref (s+10) (j+1) (by omega) (by omega)] at hh
  have h0 := Nat.monotone_primeCounting' (show p+1 ≤ 262144*s+512*(j+1) by dsimp [s,j]; omega)
  have h1 := Nat.monotone_primeCounting' (show 262144*(s+5)+512*j ≤ p+1310720+1 by dsimp [s,j]; omega)
  have h2 := Nat.monotone_primeCounting' (show p+2*1310720+1 ≤ 262144*(s+10)+512*(j+1) by dsimp [s,j]; omega)
  simp only [Nat.primeCounting_eq_primeCounting'_succ]
  rw [Nat.add_comm] at hh
  exact lt_of_le_of_lt (Nat.add_le_add h2 h0) (lt_of_lt_of_le hh (Nat.mul_le_mul_left 2 h1))

lemma sub_ne {u v w : Nat} (h0 : u ≤ v) (h1 : v ≤ w) (h2 : w+u < 2*v) : w-v ≠ v-u := by
  omega

lemma bound (k : Nat) (hk : k ≤ 1310720) : Nat.nth Nat.Prime (k-1) < 20709376 := by
  by_contra! hb
  have hm := Nat.monotone_primeCounting' hb
  change (20709376 : Nat).primeCounting' ≤ (Nat.nth Nat.Prime (k-1)).primeCounting' at hm
  have he : cert 79 = (20709376 : Nat).primeCounting' := cert_eq 79 (by decide)
  have hc : cert 79 = 1312746 := by decide
  rw [Nat.primeCounting'_nth_eq, ← he, hc] at hm
  omega

lemma no_match (k : Nat) (hk : k ≤ 1310720) :
    let p := Nat.nth Nat.Prime (k-1)
    (p+2*1310720).primeCounting - (p+1310720).primeCounting ≠
      (p+1310720).primeCounting - p.primeCounting := by
  dsimp only
  generalize hp : Nat.nth Nat.Prime (k-1) = p
  exact sub_ne (Nat.monotone_primeCounting (by omega : p ≤ p+1310720))
    (Nat.monotone_primeCounting (by omega : p+1310720 ≤ p+2*1310720))
    (count_lt p (hp ▸ bound k hk))

end APCheck

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a210210.main) := by
  intro h
  obtain ⟨k, _, hk, heq, _⟩ := h 1310720 (by decide)
  exact APCheck.no_match k hk heq