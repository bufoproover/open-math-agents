import OMAStatements.S_mo_435062

open Finset Filter ArithmeticFunction OMA.S_mo_435062
open scoped BigOperators
namespace OMA

lemma lambda_pos {d : ℕ} (hd : d ≠ 0) : 0 < carmichael d := by
  letI : NeZero d := ⟨hd⟩
  rw [carmichael_eq_exponent hd]
  exact (Monoid.ExponentExists.of_finite : Monoid.ExponentExists (ZMod d)ˣ).exponent_pos

lemma root_bound {d i : ℕ} (hd : d ≠ 0) (hid : i ∣ carmichael d) :
    solutionCount d i * (carmichael d / i) ≤ d := by
  classical
  letI : NeZero d := ⟨hd⟩
  obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent (Monoid.ExponentExists.of_finite : Monoid.ExponentExists (ZMod d)ˣ)
  rw [← carmichael_eq_exponent hd] at hg
  have hg' : orderOf (g ^ i) = carmichael d / i := by
    rw [orderOf_pow, hg, Nat.gcd_eq_right hid]
  let s := (Icc 1 d).filter (fun x : ℕ => Nat.ModEq d (x ^ i) 1)
  have hm (x : s) : ((x.val : ℕ) : ZMod d) ^ i = 1 := by
    have h := (mem_filter.mp x.property).2
    simpa using (ZMod.natCast_eq_natCast_iff (x.val ^ i) 1 d).2 h
  let F : s × Fin (carmichael d / i) → ZMod d :=
    fun v => (v.1.val : ZMod d) * (g : ZMod d) ^ v.2.val
  have hF : Function.Injective F := by
    intro x y h
    change (x.1.val : ZMod d) * (g : ZMod d) ^ x.2.val =
      (y.1.val : ZMod d) * (g : ZMod d) ^ y.2.val at h
    have hpow := congrArg (fun z : ZMod d => z ^ i) h
    simp only [mul_pow, hm, one_mul, ← pow_mul] at hpow
    have hpow' : (g ^ i) ^ x.2.val = (g ^ i) ^ y.2.val := by
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm] using hpow
    have hk := pow_inj_mod.mp hpow'
    rw [hg', Nat.mod_eq_of_lt x.2.isLt, Nat.mod_eq_of_lt y.2.isLt] at hk
    have hx : 1 ≤ x.1.val ∧ x.1.val ≤ d := mem_Icc.mp (mem_filter.mp x.1.property).1
    have hy : 1 ≤ y.1.val ∧ y.1.val ≤ d := mem_Icc.mp (mem_filter.mp y.1.property).1
    rw [hk] at h
    have hc : (x.1.val : ZMod d) = (y.1.val : ZMod d) :=
      (Units.mul_right_inj (g ^ y.2.val)).mp (by simpa [mul_comm] using h)
    have hsub : ((x.1.val - 1 : ℕ) : ZMod d) = ((y.1.val - 1 : ℕ) : ZMod d) := by
      simpa [Nat.cast_sub hx.1, Nat.cast_sub hy.1] using congrArg (fun z : ZMod d => z - 1) hc
    have hp := (ZMod.natCast_eq_natCast_iff' _ _ d).mp hsub
    rw [Nat.mod_eq_of_lt (by omega : x.1.val - 1 < d), Nat.mod_eq_of_lt (by omega : y.1.val - 1 < d)] at hp
    exact Prod.ext (Subtype.ext (by omega)) (Fin.ext hk)
  simpa [s, solutionCount] using Fintype.card_le_of_injective F hF

lemma root_bound_real {d i : ℕ} (hd : d ≠ 0) (hi : 0 < i) (hid : i ∣ carmichael d) :
    (solutionCount d i : ℝ) / i ≤ (d : ℝ) / carmichael d := by
  have h : (solutionCount d i : ℝ) * (↑(carmichael d / i) : ℝ) ≤ d := by exact_mod_cast root_bound hd hid
  have h' : (↑(carmichael d / i) : ℝ) * i = carmichael d := by exact_mod_cast Nat.div_mul_cancel hid
  apply (le_div_iff₀ (by exact_mod_cast lambda_pos hd : 0 < (carmichael d : ℝ))).2
  calc
    (solutionCount d i : ℝ) / i * carmichael d = (solutionCount d i : ℝ) * (↑(carmichael d / i) : ℝ) := by
      rw [← h']
      have hi' : (i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
      field_simp
    _ ≤ d := h

lemma divisors_sqrt (n : ℕ) : n.divisors.card ≤ 2 * (n.sqrt + 1) := by
  classical
  let F : n.divisors → Fin (n.sqrt+1) × Bool := fun d =>
    if h : d.val ≤ n.sqrt then
      (⟨d.val, Nat.lt_succ_of_le h⟩, false)
    else
      (⟨n / d.val, by
        have hm := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors d.property)
        have hs := Nat.lt_succ_sqrt n
        by_contra! hbad
        have h2 : n.sqrt + 1 ≤ d.val := by omega
        have := Nat.mul_le_mul hbad h2
        rw [hm] at this
        nlinarith⟩, true)
  have hinj : Function.Injective F := by
    intro x y h
    have hxm := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors x.property)
    have hym := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors y.property)
    have hn := (Nat.mem_divisors.mp x.property).2
    have hx' : 0 < n / x.val := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hxm; exact hn hxm.symm
    apply Subtype.ext
    by_cases h1 : x.val ≤ n.sqrt <;> by_cases h2 : y.val ≤ n.sqrt <;>
      simp [F, h1, h2, Fin.ext_iff] at h
    · exact congrArg Subtype.val h
    · rw [← h] at hym
      exact Nat.eq_of_mul_eq_mul_left hx' (hxm.trans hym.symm)
  simpa [mul_comm] using Fintype.card_le_of_injective F hinj

lemma divisor_sum_bound {d N : ℕ} (hd : 0 < d) (hdN : d ≤ N)
    (hlog : (4/5 : ℝ) * Real.log (N : ℝ) ≤ Real.log (carmichael d : ℝ)) :
    weightedCount d ≤ 4 * (carmichael d : ℝ) ^ (3/4 : ℝ) := by
  let m := carmichael d
  have hpos : 0 < m := lambda_pos hd.ne'
  have hm : 0 < (m : ℝ) := by exact_mod_cast hpos
  have hN : 0 < (N : ℝ) := by exact_mod_cast hd.trans_le hdN
  have H : (N : ℝ) ≤ (m : ℝ) ^ (5/4 : ℝ) := by
    apply (Real.log_le_log_iff hN (Real.rpow_pos_of_pos hm _)).mp
    rw [Real.log_rpow hm]
    linarith
  have S : (m.sqrt : ℝ) ≤ (m : ℝ) ^ (1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast (show m.sqrt ^ 2 ≤ m by simpa [pow_two] using Nat.sqrt_le m)
  have S' : 1 ≤ (m : ℝ) ^ (1/2 : ℝ) := Real.one_le_rpow (by exact_mod_cast hpos) (by norm_num)
  have hsum : weightedCount d ≤ (m.divisors.card : ℝ) * ((d : ℝ) / m) := by
    unfold weightedCount
    have h (i : ℕ) (hi : i ∈ m.divisors) : (solutionCount d i : ℝ) / i ≤ (d : ℝ) / m := by
      have hid := Nat.dvd_of_mem_divisors hi
      have hip : 0 < i := by
        by_contra! HH
        have hz : i = 0 := by omega
        rw [hz, zero_dvd_iff] at hid
        exact hpos.ne' hid
      exact root_bound_real hd.ne' hip hid
    simpa using (sum_le_sum h)
  calc
    _ ≤ _ := hsum
    _ ≤ (4 * (m : ℝ) ^ (1/2 : ℝ)) * ((m : ℝ) ^ (5/4 : ℝ) / m) := by
      have hu : (m.divisors.card : ℝ) ≤ 2 * ((m.sqrt : ℝ) + 1) := by exact_mod_cast divisors_sqrt m
      have hu' : (m.divisors.card : ℝ) ≤ 4 * (m : ℝ) ^ (1/2 : ℝ) := by linarith
      exact mul_le_mul hu' (div_le_div_of_nonneg_right ((by exact_mod_cast hdN : (d : ℝ) ≤ N).trans H) hm.le) (by positivity) (by positivity)
    _ = _ := by
      change _ = 4 * (m : ℝ) ^ (3/4 : ℝ)
      rw [← mul_div_assoc, mul_assoc, ← Real.rpow_add hm, mul_div_assoc]
      conv_lhs => arg 2; arg 2; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_sub hm]
      norm_num

lemma nat_log_prod {α : Type*} (s : Finset α) (a : α → ℕ) (ha : ∀ p ∈ s, a p ≠ 0) :
    Real.log ((s.prod a : ℕ) : ℝ) = ∑ p ∈ s, Real.log (a p) := by
  rw [Nat.cast_prod, Real.log_prod]
  exact fun p hp => by exact_mod_cast ha p hp

lemma gcd_finsetlcm_dvd {α : Type*} (s : Finset α) (a : α → ℕ) (m : ℕ) :
    m.gcd (s.lcm a) ∣ s.prod (fun p => m.gcd (a p)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.lcm_insert, Finset.prod_insert hp]
    have h : lcm (a p) (s.lcm a) ∣ a p * s.lcm a := lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    exact (gcd_dvd_gcd (dvd_refl m) h).trans ((gcd_mul_dvd_mul_gcd _ _ _).trans (Nat.mul_dvd_mul_left _ ih))

lemma lcm_log_bound {α : Type*} (s : Finset α) (a : α → ℕ) (B : ℝ) (hB : 0 ≤ B)
    (ha : ∀ p ∈ s, a p ≠ 0)
    (h : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Real.log ((Nat.gcd (a p) (a q) : ℕ) : ℝ) ≤ B) :
    (∑ p ∈ s, Real.log (a p)) ≤ Real.log ((s.lcm a : ℕ) : ℝ) + (s.card : ℝ)^2 * B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs q (hq : q ∈ s) := ha q (mem_insert_of_mem hq)
    have h' q (hq : q ∈ s) r (hr : r ∈ s) hqr := h q (mem_insert_of_mem hq) r (mem_insert_of_mem hr) hqr
    have hpos : a p ≠ 0 := ha p (mem_insert_self _ _)
    have hspos : s.lcm a ≠ 0 := Finset.lcm_ne_zero_iff.mpr hs
    have hg q (hq : q ∈ s) : Nat.gcd (a p) (a q) ≠ 0 := by simp [hpos]
    have hprod : s.prod (fun q => Nat.gcd (a p) (a q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hg
    have H : Real.log (Nat.gcd (a p) (s.lcm a)) ≤ (s.card : ℝ) * B := by
      calc
        _ ≤ Real.log ((s.prod (fun q => Nat.gcd (a p) (a q)) : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hpos))
            (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hprod) (gcd_finsetlcm_dvd s a (a p)))
        _ = _ := nat_log_prod s _ hg
        _ ≤ ∑ _q ∈ s, B := sum_le_sum fun q hq => h p (mem_insert_self _ _) q (mem_insert_of_mem hq) (by aesop)
        _ = _ := by simp
    have he : Real.log (a p) + Real.log ((s.lcm a : ℕ) : ℝ) =
        Real.log ((lcm (a p) (s.lcm a) : ℕ) : ℝ) + Real.log (Nat.gcd (a p) (s.lcm a)) := by
      rw [← Real.log_mul (by exact_mod_cast hpos) (by exact_mod_cast hspos),
        ← Real.log_mul (by exact_mod_cast Nat.lcm_ne_zero hpos hspos)
          (by exact_mod_cast (Nat.gcd_pos_of_pos_left (s.lcm a) (Nat.pos_of_ne_zero hpos)).ne')]
      congr 1
      exact_mod_cast (Nat.lcm_mul_gcd (a p) (s.lcm a)).symm
    rw [sum_insert hp, Finset.lcm_insert, card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one]
    have hCB : 0 ≤ (s.card : ℝ) * B := by positivity
    linarith [ih hs h']

lemma carmichael_is_prime {p : ℕ} (hp : p.Prime) : carmichael p = p - 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [carmichael_eq_exponent hp.ne_zero, IsCyclic.iff_exponent_eq_card.mp (inferInstance : IsCyclic (ZMod p)ˣ),
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]

lemma harmonic_eq (N : ℕ) : (∑ n ∈ Ioc 0 N, (1 : ℝ) / n) = (harmonic N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_Ioc_succ_top (Nat.zero_le n), ih, harmonic_succ]; push_cast; rw [one_div]

lemma harmonic_bound (N : ℕ) (hN : 1 ≤ N) : (∑ n ∈ Ioc 0 N, (1 : ℝ) / n) ≤ 1 + Real.log N := by
  rw [harmonic_eq]
  simpa using harmonic_floor_le_one_add_log (N : ℝ) (by exact_mod_cast hN)

lemma tail_sq (N R : ℕ) (hR : 0 < R) :
    (∑ a ∈ Ioc R N, (1 : ℝ) / (a : ℝ)^2) ≤ 1 / (R : ℝ) := by
  by_cases h : R ≤ N
  · simpa only [one_div] using (sum_Ioc_inv_sq_le_sub (α := ℝ) hR.ne' h).trans (sub_le_self _ (by positivity))
  · rw [Ioc_eq_empty (by omega)]
    simp

lemma multiples_bound (N a : ℕ) :
    (((Ioc 0 N).filter fun n => a ∣ n).card : ℝ) ≤ (N : ℝ) / a := by
  rw [Nat.Ioc_filter_dvd_card_eq_div]
  exact Nat.cast_div_le (α := ℝ)

lemma finset_union_count {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (u : Finset β) (h : ∀ x ∈ u, ∃ a ∈ s, x ∈ t a) :
    (u.card : ℝ) ≤ ∑ a ∈ s, ((t a).card : ℝ) := by
  rw [← Nat.cast_sum]
  exact_mod_cast (card_le_card (fun x hx => mem_biUnion.mpr (h x hx))).trans card_biUnion_le

noncomputable def cut (N : ℕ) (P : ℕ → Prop) : Finset ℕ := by
  classical
  exact (Ioc 0 N).filter P

lemma mem_cut {N n : ℕ} {P : ℕ → Prop} : n ∈ cut N P ↔ 0 < n ∧ n ≤ N ∧ P n := by
  classical
  simp [cut, and_assoc]

lemma sq_bad (N R : ℕ) (hR : 0 < R) :
    ((cut N (fun n => ∃ a ∈ Ioc R N, a^2 ∣ n)).card : ℝ) ≤ N / (R : ℝ) := by
  classical
  refine (finset_union_count (Ioc R N) (fun a => (Ioc 0 N).filter fun n => a^2 ∣ n) _ ?_).trans ?_
  · intro n hn
    obtain ⟨hp,hl,a,ha,had⟩ := mem_cut.mp hn
    exact ⟨a, ha, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp,hl⟩, had⟩⟩
  calc
    _ ≤ ∑ a ∈ Ioc R N, (N : ℝ) * ((1 : ℝ) / (a : ℝ)^2) := by
      apply sum_le_sum
      intro a ha
      have hcast : (↑(a ^ 2 : ℕ) : ℝ) = (a : ℝ)^2 := Nat.cast_pow a 2
      rw [← div_eq_mul_one_div, ← hcast]
      exact multiples_bound N (a^2)
    _ ≤ _ := by
      rw [← mul_sum, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (tail_sq N R hR) (by positivity)

noncomputable def pairBad (N R : ℕ) : Finset ℕ :=
  cut N (fun n => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n ∧ R < (p-1).gcd (q-1))

set_option maxHeartbeats 1000000 in
lemma pair_bad_bound (N R : ℕ) (hN : 0 < N) (hR : 0 < R) :
    ((pairBad N R).card : ℝ) ≤ (N : ℝ) * (1 + Real.log N)^2 / R := by
  classical
  let D (k a b : ℕ) := (Ioc 0 N).filter fun n => ((k*a+1)*(k*b+1)) ∣ n
  let B (k a : ℕ) := (Ioc 0 N).biUnion (D k a)
  let A (k : ℕ) := (Ioc 0 N).biUnion (B k)
  refine (finset_union_count (Ioc R N) A _ ?_).trans ?_
  · intro n hn
    unfold pairBad at hn
    obtain ⟨hnpos, hnle, p,q,hp,hq,hne,hpn,hqn,hg⟩ := mem_cut.mp hn
    let k := (p-1).gcd (q-1)
    have hk : 0 < k := lt_of_le_of_lt R.zero_le hg
    change R < k at hg
    have hple := (Nat.le_of_dvd hnpos hpn).trans hnle
    have hqle := (Nat.le_of_dvd hnpos hqn).trans hnle
    have hkp : k ∣ p - 1 := Nat.gcd_dvd_left _ _
    have hkq : k ∣ q - 1 := Nat.gcd_dvd_right _ _
    obtain ⟨a,ha⟩ := hkp
    obtain ⟨b,hb⟩ := hkq
    have hpa : p = k*a+1 := by have := hp.two_le; omega
    have hqb : q = k*b+1 := by have := hq.two_le; omega
    have apos : 0 < a := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hpa; exact hp.ne_one hpa
    have bpos : 0 < b := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hqb; exact hq.ne_one hqb
    have hkl := Nat.le_mul_of_pos_right k apos
    have hal := Nat.le_mul_of_pos_left a hk
    have hbl := Nat.le_mul_of_pos_left b hk
    refine ⟨k, mem_Ioc.mpr ⟨hg, by omega⟩, mem_biUnion.mpr ⟨a, mem_Ioc.mpr ⟨apos, by omega⟩,
      mem_biUnion.mpr ⟨b, mem_Ioc.mpr ⟨bpos, by omega⟩, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hnpos,hnle⟩, ?_⟩⟩⟩⟩
    rw [← hpa, ← hqb]
    exact (hp.coprime_iff_not_dvd.mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))).mul_dvd_of_dvd_of_dvd hpn hqn
  · calc
      _ ≤ ∑ k ∈ Ioc R N, ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N,
          ((N : ℝ) * ((1 : ℝ) / (k : ℝ)^2) * (1 / (a : ℝ))) * (1 / (b : ℝ)) := by
        apply sum_le_sum
        intro k hk
        refine (finset_union_count (Ioc 0 N) (B k) (A k) (fun _ => mem_biUnion.mp)).trans ?_
        apply sum_le_sum
        intro a ha
        refine (finset_union_count (Ioc 0 N) (D k a) (B k a) (fun _ => mem_biUnion.mp)).trans ?_
        apply sum_le_sum
        intro b hb
        refine (multiples_bound N _).trans ?_
        push_cast
        have kp : (0 : ℝ) < k := by exact_mod_cast (R.zero_le.trans_lt (mem_Ioc.mp hk).1)
        have ap : (0 : ℝ) < a := by exact_mod_cast (mem_Ioc.mp ha).1
        have bp : (0 : ℝ) < b := by exact_mod_cast (mem_Ioc.mp hb).1
        have ht : 0 < (k : ℝ)^2 * a * b := by positivity
        have Half : (N : ℝ) / (((k : ℝ)*a+1)*((k : ℝ)*b+1)) ≤ (N : ℝ) / ((k : ℝ)^2*a*b) := by
          apply div_le_div_of_nonneg_left (by positivity) ht
          nlinarith [mul_nonneg kp.le ap.le, mul_nonneg kp.le bp.le]
        refine Half.trans_eq ?_
        field_simp
      _ = (N : ℝ) * (∑ k ∈ Ioc R N, (1 : ℝ) / (k : ℝ)^2) * (∑ a ∈ Ioc 0 N, (1 : ℝ) / a)^2 := by
        simp only [mul_assoc]
        simp_rw [← mul_sum]
        simp_rw [← sum_mul]
        ring
      _ ≤ _ := by
        rw [div_eq_mul_inv, mul_right_comm (N : ℝ), ← one_div]
        gcongr
        · exact harmonic_bound N hN
        · exact tail_sq N R hR

lemma log_primes_bound (m : ℕ) (hm : 0 < m) :
    (∑ p ∈ (Ioc 0 m).filter Nat.Prime, Real.log (p : ℝ) / p) ≤ 2 * Real.log m := by
  let s := (Ioc 0 m).filter Nat.Prime
  have hp (p) (h : p ∈ s) : p.Prime := (mem_filter.mp h).2
  have hp' (p) (h : p ∈ s) : p ≤ m := (mem_Ioc.mp (mem_filter.mp h).1).2
  have hfac (p) (h : p ∈ s) : m / p ≤ m.factorial.factorization p := by
    have Hpow : p ^ 1 ≤ m := by simpa using hp' p h
    have hlog := (Nat.le_log_iff_pow_le (hp p h).one_lt hm.ne').mpr Hpow
    rw [Nat.factorization_factorial (hp p h) (Nat.lt_succ_self (Nat.log p m))]
    simpa using (single_le_sum (f := fun i => m / p^i) (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le hlog⟩))
  have hsub : s ⊆ m.factorial.primeFactors := by
    intro p h
    exact Nat.mem_primeFactors.mpr ⟨hp p h, Nat.dvd_factorial (hp p h).pos (hp' p h), m.factorial_ne_zero⟩
  have hterm (p) (h : p ∈ s) : (m : ℝ) ≤ 2 * (m / p : ℕ) * p := by
    exact_mod_cast (show m ≤ 2 * (m / p) * p from by
      have H := Nat.mod_add_div m p
      have H' := Nat.mod_lt m (hp p h).pos
      have H'' := Nat.div_pos (hp' p h) (hp p h).pos
      have Hp := Nat.mul_le_mul_left p H''
      nlinarith)
  have logfacle : Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log m := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow m)
  apply (le_of_mul_le_mul_left ?_ (by exact_mod_cast hm : 0 < (m : ℝ)))
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ s, 2 * (m.factorial.factorization p : ℝ) * Real.log p := by
      apply sum_le_sum
      intro p hpS
      have ppos : 0 < (p : ℝ) := by exact_mod_cast (hp p hpS).pos
      have logp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hp p hpS).one_lt.le)
      rw [← mul_div_assoc, div_le_iff₀ ppos]
      have h' : ((m / p : ℕ) : ℝ) ≤ m.factorial.factorization p := by exact_mod_cast hfac p hpS
      calc
        (m : ℝ) * Real.log p ≤ (2 * (m / p : ℕ) * p) * Real.log p := mul_le_mul_of_nonneg_right (hterm p hpS) logp
        _ ≤ _ := by
          calc
            _ ≤ (2 * (m.factorial.factorization p : ℝ) * p) * Real.log p := by gcongr
            _ = _ := by ring
    _ ≤ ∑ p ∈ m.factorial.primeFactors, 2 * (m.factorial.factorization p : ℝ) * Real.log p :=
      sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
        exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
    _ = 2 * Real.log (m.factorial : ℝ) := by
      rw [Real.log_nat_eq_sum_factorization]
      change _ = 2 * ∑ p ∈ m.factorial.primeFactors, (m.factorial.factorization p : ℝ) * Real.log p
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ _ := by linarith

noncomputable def smallWeight (m n : ℕ) : ℝ :=
  ∑ p ∈ ((Ioc 0 m).filter Nat.Prime).filter (fun p => p ∣ n), Real.log (p : ℝ)

lemma smallWeight_nonneg (m n : ℕ) : 0 ≤ smallWeight m n := by
  apply sum_nonneg
  intro p hp
  exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2.one_lt.le)

lemma smallWeight_sum (m N : ℕ) (hm : 0 < m) :
    (∑ n ∈ Ioc 0 N, smallWeight m n) ≤ (N : ℝ) * (2 * Real.log m) := by
  classical
  let s := (Ioc 0 m).filter Nat.Prime
  change (∑ n ∈ Ioc 0 N, ∑ p ∈ s.filter (fun p => p ∣ n), Real.log (p : ℝ)) ≤ _
  conv_lhs => arg 2; intro n; rw [sum_filter]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := fun p : ℕ => (N : ℝ) * (Real.log (p : ℝ) / p)) ?_) ?_
  · intro p hp
    have hp' : p.Prime := (mem_filter.mp hp).2
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
    have H : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := Nat.cast_div_le
    calc
      _ ≤ ((N : ℝ) / p) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right H (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le))
      _ = _ := by ring
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (log_primes_bound m hm) (by positivity)

lemma small_bad_bound (m N : ℕ) (T : ℝ) (hm : 0 < m) (hT : 0 < T) :
    ((cut N (fun n => T < smallWeight m n)).card : ℝ) ≤ (N : ℝ) * (2 * Real.log m) / T := by
  classical
  unfold cut
  apply (le_div_iff₀ hT).2
  rw [← nsmul_eq_mul, ← sum_const]
  apply le_trans (sum_le_sum (g := smallWeight m) (fun n h => (mem_filter.mp h).2.le))
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => smallWeight_nonneg m n)).trans (smallWeight_sum m N hm)

set_option maxHeartbeats 1000000 in
lemma good_log_lambda {N n m R : ℕ} {δ η : ℝ}
    (hN : 1 < N) (hn : 0 < n) (hnN : n ≤ N) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hηδ : η ≤ δ^2 / 100) (hη' : η ≤ 1/100)
    (hm : m = ⌊(N : ℝ) ^ δ⌋₊) (hR : R = ⌊(N : ℝ) ^ η⌋₊)
    (hbig : Real.log (2 : ℝ) / δ ≤ Real.log (N : ℝ) / 100)
    (hlower : (9/10 : ℝ) * Real.log (N : ℝ) ≤ Real.log (n : ℝ))
    (hsq : ∀ b ∈ Ioc R N, ¬ b^2 ∣ n)
    (hsmall : smallWeight m n ≤ Real.log (N : ℝ) / 100)
    (hpair : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p ∣ n → q ∣ n → (p-1).gcd (q-1) ≤ R) :
    (4/5 : ℝ) * Real.log (N : ℝ) ≤ Real.log (carmichael n : ℝ) := by
  classical
  have Npos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have Lpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  obtain ⟨a,b,ha,hb,he,hsf⟩ := Nat.sq_mul_squarefree_of_pos hn
  have had : a ∣ n := he ▸ dvd_mul_left a (b^2)
  have hbd : b^2 ∣ n := he ▸ dvd_mul_right (b^2) a
  have hbN : b ≤ N := (Nat.le_of_dvd hn ((dvd_pow_self b (by decide : (2 : ℕ) ≠ 0)).trans hbd)).trans hnN
  have hbR : b ≤ R := by by_contra! hh; exact hsq b (mem_Ioc.mpr ⟨hh,hbN⟩) hbd
  have hblog : Real.log (b : ℝ) ≤ η * Real.log (N : ℝ) := by
    rw [← Real.log_rpow Npos]
    exact Real.log_le_log (by exact_mod_cast hb) ((by exact_mod_cast hbR : (b : ℝ) ≤ R).trans (by rw [hR]; exact Nat.floor_le (by positivity)))
  let s := a.primeFactors.filter (m < ·)
  have ap (p : ℕ) (hp : p ∈ a.primeFactors) := Nat.prime_of_mem_primeFactors hp
  have ad (p : ℕ) (hp : p ∈ a.primeFactors) : p ∣ n := (Nat.dvd_of_mem_primeFactors hp).trans had
  have sp (p : ℕ) (hp : p ∈ s) := ap p (mem_filter.mp hp).1
  have sd (p : ℕ) (hp : p ∈ s) := ad p (mem_filter.mp hp).1
  have alog : Real.log (a : ℝ) = ∑ p ∈ a.primeFactors, Real.log (p : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization]
    change (∑ p ∈ a.primeFactors, (a.factorization p : ℝ) * Real.log (p : ℝ)) = _
    apply sum_congr rfl
    intro p hp
    rw [Nat.factorization_eq_one_of_squarefree hsf (ap p hp) (Nat.dvd_of_mem_primeFactors hp)]
    simp
  have hasplit : Real.log (a : ℝ) = (∑ p ∈ s, Real.log (p : ℝ)) +
      (∑ p ∈ a.primeFactors.filter (· ≤ m), Real.log (p : ℝ)) := by
    rw [alog, ← sum_filter_add_sum_filter_not (s := a.primeFactors) (p := (m < ·)) (f := fun p => Real.log (p : ℝ))]
    congr 2
    ext p
    simp [not_lt]
  have hsm : (∑ p ∈ a.primeFactors.filter (· ≤ m), Real.log (p : ℝ)) ≤ Real.log (N : ℝ) / 100 := by
    unfold smallWeight at hsmall
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) hsmall
    · intro p hp
      obtain ⟨hp, hpm⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨(ap p hp).pos,hpm⟩, ap p hp⟩, ad p hp⟩
    · intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2.one_lt.le)
  have hsum : (∑ p ∈ s, Real.log (p : ℝ)) ≤ Real.log (N : ℝ) := by
    have hb0 : 0 ≤ ∑ p ∈ a.primeFactors.filter (· ≤ m), Real.log (p : ℝ) := by
      apply sum_nonneg
      intro p hp
      exact Real.log_nonneg (by exact_mod_cast (ap p (mem_filter.mp hp).1).one_lt.le)
    refine (le_add_of_nonneg_right hb0).trans ?_
    rw [← hasplit]
    exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (Nat.le_of_dvd hn had).trans hnN)
  have hcnt : (s.card : ℝ) ≤ 1 / δ := by
    have H : (s.card : ℝ) * (δ * Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum (g := fun p : ℕ => Real.log (p : ℝ)) ?_).trans hsum
      intro p hp
      rw [← Real.log_rpow Npos]
      apply Real.log_le_log (by positivity)
      have hp' : m < p := (mem_filter.mp hp).2
      exact (Nat.lt_of_floor_lt (hm ▸ hp')).le
    apply (le_div_iff₀ hδ).2
    apply (le_of_mul_le_mul_right ?_ Lpos)
    simpa [mul_assoc] using H
  have hshift (p : ℕ) (hp : p ∈ s) : Real.log (p : ℝ) ≤ Real.log (↑(p-1) : ℝ) + Real.log 2 := by
    have H : 0 < (↑(p-1) : ℝ) := by have := (sp p hp).two_le; exact_mod_cast (show 0 < p-1 by omega)
    rw [← Real.log_mul H.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.log_le_log (by exact_mod_cast (sp p hp).pos) (by exact_mod_cast (show p ≤ (p-1)*2 by have := (sp p hp).two_le; omega))
  have hshiftSum : (∑ p ∈ s, Real.log (p : ℝ)) ≤ (∑ p ∈ s, Real.log (↑(p-1) : ℝ)) + Real.log (N : ℝ) / 100 := by
    refine (sum_le_sum hshift).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    apply add_le_add_right
    refine (mul_le_mul_of_nonneg_right hcnt (Real.log_nonneg (by norm_num))).trans ?_
    rwa [one_div, mul_comm, ← div_eq_mul_inv]
  let a' (p : ℕ) := p - 1
  have hne (p) (hp : p ∈ s) : a' p ≠ 0 := by dsimp [a']; have := (sp p hp).two_le; omega
  have lpos : s.lcm a' ≠ 0 := Finset.lcm_ne_zero_iff.mpr hne
  have hdvd : s.lcm a' ∣ carmichael n := by
    apply Finset.lcm_dvd
    intro p hp
    change p - 1 ∣ carmichael n
    rw [← carmichael_is_prime (sp p hp)]
    exact carmichael_dvd (sd p hp)
  have hcoll (p) (hp : p ∈ s) (q) (hq : q ∈ s) (hpq : p ≠ q) :
      Real.log ((Nat.gcd (a' p) (a' q) : ℕ) : ℝ) ≤ η * Real.log (N : ℝ) := by
    rw [← Real.log_rpow Npos]
    apply Real.log_le_log (by exact_mod_cast Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (hne p hp)))
    exact (by exact_mod_cast hpair p q (sp p hp) (sp q hq) hpq (sd p hp) (sd q hq) : (↑((p-1).gcd (q-1)) : ℝ) ≤ R).trans (by rw [hR]; exact Nat.floor_le (by positivity))
  have hs2 : (s.card : ℝ)^2 * (η * Real.log (N : ℝ)) ≤ Real.log (N : ℝ) / 100 := by
    calc
      _ ≤ (1 / δ)^2 * (δ^2 / 100 * Real.log (N : ℝ)) := by gcongr
      _ = _ := by field_simp
  have H := lcm_log_bound s a' (η * Real.log (N : ℝ)) (by positivity) hne hcoll
  have hLam : Real.log ((s.lcm a' : ℕ) : ℝ) ≤ Real.log (carmichael n : ℝ) := by
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero lpos) (by exact_mod_cast Nat.le_of_dvd (lambda_pos hn.ne') hdvd)
  have hblog' : Real.log (b : ℝ) ≤ Real.log (N : ℝ) / 100 := by nlinarith [mul_le_mul_of_nonneg_right hη' Lpos.le]
  have hlogn : Real.log (n : ℝ) = 2 * Real.log (b : ℝ) + Real.log (a : ℝ) := by
    rw [← he, Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  change (∑ p ∈ s, Real.log (↑(p-1) : ℝ)) ≤ _ at H
  linarith

lemma log_rpow_ratio (η : ℝ) (hη : 0 < η) : Tendsto (fun N : ℕ => (1 + Real.log (N : ℝ))^2 / (⌊(N : ℝ)^η⌋₊ : ℝ)) atTop (nhds 0) := by
  have hp : Tendsto (fun N : ℕ => (N : ℝ)^η) atTop atTop := (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  have hf := (tendsto_nat_floor_div_atTop (R := ℝ)).comp hp
  have h1 : Tendsto (fun N : ℕ => (1 + Real.log (N : ℝ)) / (N : ℝ)^(η/2)) atTop (nhds 0) := by
    have hlog := (isLittleO_log_rpow_atTop (show 0 < η/2 by positivity)).tendsto_div_nhds_zero
    have hpow : Tendsto (fun x : ℝ => x^(η/2)) atTop atTop := tendsto_rpow_atTop (by positivity)
    have hone : Tendsto (fun x : ℝ => 1 / x^(η/2)) atTop (nhds 0) := by
      simp only [one_div]
      exact hpow.inv_tendsto_atTop
    have HH : Tendsto (fun x : ℝ => 1 / x^(η/2) + Real.log x / x^(η/2)) atTop (nhds 0) := by
      simpa only [zero_add] using hone.add hlog
    simpa only [← add_div, Function.comp_def] using HH.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 : Tendsto (fun N : ℕ => (1 + Real.log (N : ℝ))^2 / (N : ℝ)^η) atTop (nhds 0) := by
    convert h1.pow 2 using 1
    · ext N
      rw [div_pow, ← Real.rpow_mul_natCast (by positivity)]
      norm_num
    · norm_num
  have h3 : Tendsto (fun N : ℕ => ((1 + Real.log (N : ℝ))^2 / (N : ℝ)^η) / ((⌊(N : ℝ)^η⌋₊ : ℝ) / (N : ℝ)^η)) atTop (nhds 0) := by
    rw [← zero_div (1 : ℝ)]
    exact h2.div hf one_ne_zero
  apply h3.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hpos : (0 : ℝ) < (N : ℝ)^η := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  rw [div_div_div_cancel_right₀ hpos.ne']

lemma small_d_ratio : Tendsto (fun N : ℕ => (N : ℝ)^(9/10 : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  have H := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/10 : ℝ))).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change (N : ℝ)^(-(1/10) : ℝ) = _
  conv_rhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
  rw [← Real.rpow_sub hn]
  norm_num

lemma small_d_count (N : ℕ) : ((cut N (fun n => (n : ℝ) < (N : ℝ)^(9/10 : ℝ))).card : ℝ) ≤ (N : ℝ)^(9/10 : ℝ) := by
  have H : cut N (fun n => (n : ℝ) < (N : ℝ)^(9/10 : ℝ)) ⊆ Ioc 0 ⌊(N : ℝ)^(9/10 : ℝ)⌋₊ := by
    intro n hn
    obtain ⟨h0, _, hb⟩ := mem_cut.mp hn
    exact mem_Ioc.mpr ⟨h0, Nat.le_floor hb.le⟩
  have H' := card_le_card H
  rw [Nat.card_Ioc, Nat.sub_zero] at H'
  exact (by exact_mod_cast H' : _ ≤ (⌊(N : ℝ)^(9/10 : ℝ)⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))

set_option maxHeartbeats 1200000 in
lemma bad_density : Tendsto (fun N : ℕ => ((cut N (fun n => 4 * (carmichael n : ℝ)^(3/4 : ℝ) < weightedCount n)).card : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  classical
  let P (n : ℕ) := 4 * (carmichael n : ℝ)^(3/4 : ℝ) < weightedCount n
  change Tendsto (fun N : ℕ => ((cut N P).card : ℝ) / (N : ℝ)) atTop (nhds 0)
  apply Metric.tendsto_nhds.2
  intro e he
  let δ : ℝ := min 1 (e / 1000)
  let η : ℝ := δ^2 / 100
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδe : δ ≤ e / 1000 := min_le_right _ _
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1/100 := by dsimp [η]; nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbige := hL.eventually_ge_atTop (100 * (Real.log 2 / δ))
  have hlim := (Metric.tendsto_nhds.1 (log_rpow_ratio η hη)) (e/4) (by positivity)
  have hlim' := (Metric.tendsto_nhds.1 small_d_ratio) (e/4) (by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hbige, hlim, hlim'] with N hN hbig htail hshort
  let R := ⌊(N : ℝ)^η⌋₊
  let m := ⌊(N : ℝ)^δ⌋₊
  let L := Real.log (N : ℝ)
  have hNz : 0 < N := by omega
  have hnp : (0 : ℝ) < N := by exact_mod_cast hNz
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hm : 0 < m := Nat.le_floor (by simpa using Real.one_le_rpow hn1 hδ.le)
  have hR : 0 < R := Nat.le_floor (by simpa using Real.one_le_rpow hn1 hη.le)
  have hLp : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let A := cut N (fun n => (n : ℝ) < (N : ℝ)^(9/10 : ℝ))
  let B := cut N (fun n => ∃ a ∈ Ioc R N, a^2 ∣ n)
  let D := cut N (fun n => L / 100 < smallWeight m n)
  have hsub : cut N P ⊆ A ∪ B ∪ D ∪ pairBad N R := by
    intro n hn
    obtain ⟨hp,hu,hp'⟩ := mem_cut.mp hn
    by_contra hh
    simp only [mem_union, not_or] at hh
    obtain ⟨⟨⟨hA,hB⟩,hD⟩,hE⟩ := hh
    have hlo : (N : ℝ)^(9/10 : ℝ) ≤ n := le_of_not_gt (fun hlo => hA (mem_cut.mpr ⟨hp,hu,hlo⟩))
    have hlo' : (9/10 : ℝ) * L ≤ Real.log (n : ℝ) := by
      rw [show L = Real.log (N : ℝ) from rfl, ← Real.log_rpow hnp]
      exact Real.log_le_log (by positivity) hlo
    have hsq a (ha : a ∈ Ioc R N) (had : a^2 ∣ n) : False := hB (mem_cut.mpr ⟨hp,hu,a,ha,had⟩)
    have hsm : smallWeight m n ≤ L / 100 := le_of_not_gt (fun hb => hD (mem_cut.mpr ⟨hp,hu,hb⟩))
    have hpa (p q : ℕ) (pP : p.Prime) (qP : q.Prime) (hne : p ≠ q) (pd : p ∣ n) (qd : q ∣ n) : (p-1).gcd (q-1) ≤ R := by
      by_contra! hb
      exact hE (mem_cut.mpr ⟨hp,hu,p,q,pP,qP,hne,pd,qd,hb⟩)
    have HG := good_log_lambda (N := N) (n := n) (m := m) (R := R) (by omega) hp hu hδ hη.le le_rfl hη1 rfl rfl (by linarith) hlo' hsq hsm hpa
    exact (not_lt_of_ge (divisor_sum_bound hp hu HG)) hp'
  have hcount : ((cut N P).card : ℝ) ≤ (A.card : ℝ) + B.card + D.card + (pairBad N R).card := by
    have H := (card_le_card hsub).trans (card_union_le _ _)
    exact_mod_cast H.trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
  have hMlog : Real.log (m : ℝ) ≤ δ * L := by
    rw [show L = Real.log (N : ℝ) from rfl, ← Real.log_rpow hnp]
    exact Real.log_le_log (by exact_mod_cast hm) (Nat.floor_le (by positivity))
  have hDbound : (D.card : ℝ) ≤ (N : ℝ) * (200 * δ) := by
    refine (small_bad_bound m N (L / 100) hm (by positivity)).trans ?_
    apply (div_le_iff₀ (show 0 < L / 100 by positivity)).2
    have H := mul_le_mul_of_nonneg_left hMlog hnp.le
    nlinarith
  have hRterm : (1 : ℝ) / (R : ℝ) ≤ (1 + L)^2 / (R : ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg L]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have htotal : ((cut N P).card : ℝ) / N ≤ (N : ℝ)^(9/10 : ℝ) / N + 2 * ((1 + L)^2 / (R : ℝ)) + 200 * δ := by
    calc
      _ ≤ ((A.card : ℝ) + B.card + D.card + (pairBad N R).card) / N := div_le_div_of_nonneg_right hcount hnp.le
      _ ≤ ((N : ℝ)^(9/10 : ℝ) + N / (R : ℝ) + N * (200 * δ) + N * (1 + L)^2 / R) / N := by
        apply div_le_div_of_nonneg_right _ hnp.le
        exact add_le_add (add_le_add (add_le_add (small_d_count N) (sq_bad N R hR)) hDbound) (pair_bad_bound N R hNz hR)
      _ ≤ _ := by
        have eqn : ((N : ℝ)^(9/10 : ℝ) + N / (R : ℝ) + N * (200 * δ) + N * (1 + L)^2 / R) / N =
            (N : ℝ)^(9/10 : ℝ) / N + 1 / (R : ℝ) + 200 * δ + (1 + L)^2 / (R : ℝ) := by
          have hRp : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
          field_simp
        rw [eqn]
        linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at htail hshort
  change (1 + L)^2 / (R : ℝ) < e / 4 at htail
  linarith
end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_435062.main := by
  classical
  refine ⟨3/4, by norm_num, by norm_num, 4, by norm_num, ?_⟩
  let P (n : ℕ) := 4 * (carmichael n : ℝ)^(3/4 : ℝ) < weightedCount n
  have H : Tendsto (fun N : ℕ => 1 - ((cut N P).card : ℝ) / (N : ℝ)) atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub bad_density
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hi : Icc 1 N = Ioc 0 N := by ext n; simp [Nat.succ_le_iff]
  have hc : ((cut N P).card : ℝ) + ((cut N (fun n => ¬ P n)).card : ℝ) = N := by
    have hc' : (cut N P).card + (cut N (fun n => ¬ P n)).card = (Ioc 0 N).card := by
      unfold cut
      exact @Finset.card_filter_add_card_filter_not ℕ (Ioc 0 N) P (fun n => Classical.propDecidable (P n)) (fun n => Classical.propDecidable (¬ P n))
    rw [Nat.card_Ioc, Nat.sub_zero] at hc'
    exact_mod_cast hc'
  have hp : (fun n => ¬ P n) = (fun n => weightedCount n ≤ 4 * (carmichael n : ℝ)^(3/4 : ℝ)) := by
    funext n
    exact propext not_lt
  rw [← hp]
  unfold proportion
  rw [hi]
  change 1 - ((cut N P).card : ℝ) / (N : ℝ) = ((cut N (fun n => ¬ P n)).card : ℝ) / (N : ℝ)
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp
  linarith