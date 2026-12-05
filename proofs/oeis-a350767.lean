import OMAStatements.S_oeis_a350767
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace OA350
open OMA.S_oeis_a350767
abbrev T := d

lemma t_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : T (p^e) = e+1 := by
  change (p^e).divisors.card = _
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

lemma t_prime {p : ℕ} (hp : p.Prime) : T p = 2 := by simpa using t_pow hp 1

lemma t_mul {m n : ℕ} (h : m.Coprime n) : T (m*n) = T m * T n := by
  simp only [d, ← ArithmeticFunction.sigma_zero_apply]
  exact (ArithmeticFunction.isMultiplicative_sigma (k := 0)).map_mul_of_coprime h

lemma t_pos {m : ℕ} (h : 0 < m) : 0 < T m :=
  Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, h.ne'⟩⟩

lemma t_two_le {m : ℕ} (h : 1 < m) : 2 ≤ T m := by
  have h0 := t_pos (by omega : 0 < m)
  have h1 : T m ≠ 1 := fun he => (ne_of_gt h) ((Nat.divisors_card_eq_one_iff m).mp he)
  omega

lemma factor_dvd_t {m p : ℕ} (hm : m ≠ 0) (hp : p ∈ m.primeFactors) : m.factorization p + 1 ∣ T m := by
  change _ ∣ m.divisors.card
  rw [Nat.card_divisors hm]
  exact Finset.dvd_prod_of_mem _ hp

lemma t_sq {m : ℕ} (hm : m ≠ 0) (ho : ¬ 2 ∣ T m) : ∃ s : ℕ, m = s*s := by
  have he (p : ℕ) (hp : p ∈ m.primeFactors) : m.factorization p = 2 * (m.factorization p / 2) := by
    have hn : ¬ 2 ∣ m.factorization p + 1 := fun hd => ho (hd.trans (factor_dvd_t hm hp))
    omega
  use ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
  rw [← Finset.prod_mul_distrib]
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := (Nat.prod_factorization_pow_eq_self hm).symm
    _ = _ := Finset.prod_congr rfl (fun p hp => by rw [← pow_add]; congr 1; have := he p hp; omega)

lemma t_large_factor {m r : ℕ} (hm : m ≠ 0) (hr : r.Prime) (hd : r ∣ T m) :
    ∃ p : ℕ, p.Prime ∧ p^(r-1) ∣ m := by
  change r ∣ m.divisors.card at hd
  rw [Nat.card_divisors hm] at hd
  obtain ⟨p, hp, hpd⟩ := (hr.prime.dvd_finsetProd_iff (fun p => m.factorization p + 1)).mp hd
  have hle := Nat.le_of_dvd (Nat.succ_pos (m.factorization p)) hpd
  have hprime := (Nat.mem_primeFactors.mp hp).1
  exact ⟨p, hprime, (hprime.pow_dvd_iff_le_factorization hm).mpr (by omega)⟩

lemma factor_eq {m e : ℕ} (hm : m ≠ 0) (h : 2^e ∣ m) (hn : ¬ 2^(e+1) ∣ m) : m.factorization 2 = e := by
  have hl : e ≤ m.factorization 2 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm).mp h
  have hh : ¬ e+1 ≤ m.factorization 2 := fun hh => hn ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm).mpr hh)
  omega

lemma t_even_large {m : ℕ} (hm : 2 < m) (h : m % 4 = 2) : 2 ∣ T m ∧ 2 < T m := by
  have he : m.factorization 2 = 1 := factor_eq (by omega) (by norm_num; omega) (by norm_num; omega)
  have hp : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, by omega⟩
  have hd := factor_dvd_t (by omega : m ≠ 0) hp
  rw [he] at hd
  refine ⟨hd, ?_⟩
  have ha : ({1, 2, m} : Finset ℕ) ⊆ m.divisors := by
    intro d hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨by omega, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hc : ({1, 2, m} : Finset ℕ).card ≤ T m := Finset.card_le_card ha
  change 3 ≤ T m
  simpa [Finset.card_insert_of_notMem, show 2 ≠ m by omega, show 1 ≠ m by omega] using hc

lemma small_not_sq {e k : ℕ} (he : 6 ≤ e) (hk : 0 < k) (hd : 2^e ∣ k)
    (hle : k ≤ 3 * 2^e) : ¬ ∃ s : ℕ, k+1 = s*s := by
  rintro ⟨s, hs⟩
  let P : ℕ := 2^(e-2)
  have hP : 16 ≤ P := by
    exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega : 4 ≤ e-2)
  have heq : 2^e = 4*P := by
    conv_lhs => rw [show e = 2+(e-2) by omega, pow_add]
    rfl
  obtain ⟨m, hm⟩ := hd
  have hm3 : m ≤ 3 := by
    rw [hm, Nat.mul_comm 3] at hle
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℕ)^e)).mp hle
  have hodd : s % 2 = 1 := by
    have h := congrArg (fun n : ℕ => n % 2) hs
    change (k+1)%2 = (s*s)%2 at h
    rw [hm, heq] at h
    have hs' := Nat.mul_mod s s 2
    have hm' : (4*P*m+1)%2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod (4*P), Nat.mul_mod 4]
      simp
    rw [hm', hs'] at h
    by_contra hn
    have : s%2 = 0 := by omega
    simp [this] at h
  let u := s/2
  have hu : s = 2*u+1 := by dsimp [u]; omega
  have hprod : P*m = u*(u+1) := by
    rw [hm, heq, hu] at hs
    nlinarith only [hs]
  have hd' : P ∣ u*(u+1) := ⟨m, hprod.symm⟩
  have hbig : P ≤ u+1 := by
    by_cases hh : 2 ∣ u
    · have hc : (u+1).Coprime P := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ u+1)).symm.pow_right _
      have hd'' : P ∣ u := hc.symm.dvd_of_dvd_mul_right hd'
      have hup : 0 < u := by
        by_contra! hz
        have : u = 0 := by omega
        rw [hu, this] at hs
        omega
      exact (Nat.le_of_dvd hup hd'').trans (Nat.le_succ _)
    · have hc : u.Coprime P := (Nat.prime_two.coprime_iff_not_dvd.mpr hh).symm.pow_right _
      exact Nat.le_of_dvd (by omega) (hc.symm.dvd_of_dvd_mul_left hd')
  have hu3 : 3 < u := by omega
  have hlt := Nat.mul_lt_mul_of_pos_right hu3 (by omega : 0 < u+1)
  have hle' := Nat.mul_le_mul_left 3 hbig
  have hmle := Nat.mul_le_mul_left P hm3
  nlinarith only [hprod, hlt, hle', hmle]

lemma pow_bound {p e : ℕ} (hp : 3 ≤ p) (he : 6 ≤ e) : 3 * 2^e < p^e := by
  have hpow : (2:ℕ)^(e-4) ≤ 3^(e-4) := Nat.pow_le_pow_left (by decide) _
  have hpos : 0 < (2:ℕ)^(e-4) := by positivity
  calc
    3 * 2^e = 48 * 2^(e-4) := by
      rw [show (2:ℕ)^e = 2^4 * 2^(e-4) by rw [← pow_add]; congr 1; omega]
      ring
    _ < 81 * 2^(e-4) := Nat.mul_lt_mul_of_pos_right (by decide) hpos
    _ ≤ 81 * 3^(e-4) := Nat.mul_le_mul_left _ hpow
    _ = 3^e := by change 3^4 * 3^(e-4) = _; rw [← pow_add]; congr 1; omega
    _ ≤ p^e := Nat.pow_le_pow_left hp _

lemma lt_pow_two (e : ℕ) : e < 2^e := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ]
    have h : 0 < (2:ℕ)^e := by positivity
    omega

lemma t_composite_example (d B : ℕ) (hd : 1 < d) : ∃ k > B, T k = d ∧ (k+1) % 4 = 2 := by
  obtain ⟨q, hqB, hq, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq B (q := 4) (a := 1) (by decide) (by decide)
  refine ⟨q^(d-1), hqB.trans_le (le_self_pow hq.pos (by omega)), ?_, ?_⟩
  · rw [t_pow hq]; omega
  · have hh := (hmod.pow (d-1)).add (Nat.ModEq.refl (n := 4) 1)
    simpa [Nat.ModEq] using hh

lemma t_prime_example (d B : ℕ) (hd : 1 < d) : ∃ p > B, p.Prime ∧ (2*d) ∣ T (p+1) := by
  let e := 2*d-1
  let Q : ℕ := 2^e
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hQe : 2 ∣ Q := (pow_dvd_pow 2 (by dsimp [e]; omega : 1 ≤ e))
  have hc : (Q-1).Coprime (2^(e+1)) := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ Q-1)).symm.pow_right _
  obtain ⟨p, hpB, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq B (by positivity : 2^(e+1) ≠ 0) hc
  refine ⟨p, hpB, hp, ?_⟩
  have h := hmod.add (Nat.ModEq.refl (n := 2^(e+1)) 1)
  rw [show Q-1+1 = Q by omega] at h
  have heq : 2^(e+1) = 2*Q := by dsimp [Q]; rw [pow_succ, mul_comm]
  rw [heq] at h
  change (p+1) % (2*Q) = Q % (2*Q) at h
  have hh : (p+1) % (2*Q) = Q := h.trans (Nat.mod_eq_of_lt (by omega))
  have hdv : Q ∣ p+1 := ⟨2*((p+1)/(2*Q))+1, by
    have hv := Nat.mod_add_div (p+1) (2*Q)
    rw [hh] at hv
    nlinarith only [hv]⟩
  have hnd : ¬ 2*Q ∣ p+1 := by
    rw [Nat.dvd_iff_mod_eq_zero, hh]
    omega
  have hf := factor_eq (Nat.succ_ne_zero p) hdv (by rwa [heq])
  have hf' : (p+1).factorization 2 + 1 = 2*d := by dsimp [e] at hf; omega
  have hpf : 2 ∈ (p+1).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hQe.trans hdv, by omega⟩
  rw [← hf']
  exact factor_dvd_t (Nat.succ_ne_zero p) hpf

def Rel (c d : ℕ) : Prop := d ≠ c ∧ (c ∣ d ∨ d ∣ c)

lemma rel_of_dvd {c d : ℕ} (h : c ∣ d) (hl : c < d) : Rel c d :=
  ⟨hl.ne.symm, Or.inl h⟩

lemma rel_rev {c d : ℕ} (h : Rel c d) : Rel d c := ⟨h.1.symm, h.2.symm⟩

lemma rel_dvd {c d : ℕ} (h : Rel c d) : c ∣ d ∨ d ∣ c := h.2

def Eligible (x : ℕ) (S : Finset ℕ) (k : ℕ) : Prop := 0 < k ∧ k ∉ S ∧ Rel (T (x+1)) (T k)

lemma eligible_exists (x : ℕ) (S : Finset ℕ) : ∃ k, Eligible x S k := by
  let c := T (x+1)
  have hc : 0 < c := t_pos (Nat.succ_pos x)
  obtain ⟨p, hp, hpS⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  let e := 2*c-1
  have he : e ≠ 0 := by dsimp [e]; omega
  have hcount : T (p^e) = 2*c := by rw [t_pow hpS]; dsimp [e]; omega
  refine ⟨p^e, pow_pos hpS.pos _, ?_, ?_⟩
  · intro h
    have hb : p^e ≤ S.sup id := Finset.le_sup (f := id) h
    have hh : p ≤ p^e := le_self_pow (by have := hpS.two_le; omega) he
    omega
  · change Rel c (T (p^e))
    rw [hcount]
    exact rel_of_dvd ⟨2, by omega⟩ (by omega)

def Greedy (b : ℕ → ℕ) : Prop := ∀ n, IsLeast {k | Eligible (b n) ((Finset.range (n+1)).image b) k} (b (n+1))

noncomputable abbrev seq (n : ℕ) : ℕ := (terms n).headD 0

lemma used (n : ℕ) : (terms n).toFinset = (Finset.range (n+1)).image seq := by
  classical
  induction n with
  | zero => simp [terms, seq]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.image_insert, ← ih]
    simp [terms, seq]

lemma length_terms (n : ℕ) : (terms n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

lemma a_eq (n : ℕ) : a (n+1) = seq n := by
  unfold a
  rw [Nat.add_sub_cancel, List.getD_reverse _ (by rw [length_terms]; omega), length_terms]
  cases n <;> simp [terms]

lemma seq_greedy : Greedy seq := by
  intro n
  rw [← used]
  have he : {k | Eligible (seq n) (terms n).toFinset k} =
      {k : ℕ | 0 < k ∧ k ∉ terms n ∧ d k ≠ d ((terms n).headD 0 + 1) ∧
        (d ((terms n).headD 0 + 1) ∣ d k ∨ d k ∣ d ((terms n).headD 0 + 1))} := by
    ext k
    simp [Eligible, Rel]
  have hh : {k | Eligible (seq n) (terms n).toFinset k}.Nonempty := eligible_exists _ _
  have hnext : seq (n+1) = sInf {k | Eligible (seq n) (terms n).toFinset k} := by
    rw [he]
    rfl
  rw [hnext]
  exact ⟨Nat.sInf_mem hh, fun _ hk => Nat.sInf_le hk⟩

lemma inject {b : ℕ → ℕ} (hg : Greedy b) : Function.Injective b := by
  apply Function.Injective.of_lt_imp_ne
  intro i j hij he
  obtain ⟨n, rfl⟩ : ∃ n, j = n+1 := ⟨j-1, by omega⟩
  exact (hg n).1.2.1 (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hij, he⟩)

lemma bpos {b : ℕ → ℕ} (hb : b 0 = 1) (hg : Greedy b) (n : ℕ) : 0 < b n := by
  cases n with
  | zero => simp [hb]
  | succ n => exact (hg n).1.1

lemma ordered {b : ℕ → ℕ} (hb : b 0 = 1) (hg : Greedy b) {i j : ℕ}
    (hij : i < j) (ht : T (b i) = T (b j)) : b i < b j := by
  cases i with
  | zero =>
    have hn := (inject hg).ne hij.ne
    have hh := bpos hb hg j
    rw [hb] at hn ⊢
    omega
  | succ i =>
    have hh : Eligible (b i) ((Finset.range (i+1)).image b) (b j) := by
      refine ⟨bpos hb hg j, ?_, ?_⟩
      · intro h
        obtain ⟨k, hk, he⟩ := Finset.mem_image.mp h
        have he' := inject hg he
        have hk' := Finset.mem_range.mp hk
        omega
      · rw [← ht]
        exact (hg i).1.2.2
    exact lt_of_le_of_ne ((hg i).2 hh) ((inject hg).ne hij.ne)

lemma eventually_gt {b : ℕ → ℕ} (hg : Greedy b) (k : ℕ) : ∃ N, ∀ n ≥ N, k < b n :=
  Filter.eventually_atTop.mp ((inject hg).nat_tendsto_atTop.eventually_gt_atTop k)

lemma no_rel {b : ℕ → ℕ} (hg : Greedy b) {k : ℕ} (hk : 0 < k) (hom : ∀ n, b n ≠ k) :
    ∃ N, ∀ n ≥ N, ¬ Rel (T (b n+1)) (T k) := by
  obtain ⟨N, hN⟩ := eventually_gt hg k
  refine ⟨N, fun n hn hr => ?_⟩
  have hx : Eligible (b n) ((Finset.range (n+1)).image b) k :=
    ⟨hk, fun hm => by obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm; exact hom i hi, hr⟩
  exact (not_le_of_gt (hN (n+1) (by omega))) ((hg n).2 hx)

lemma omitted_classes {b : ℕ → ℕ} (hg : Greedy b) {p : ℕ} (hp : p.Prime) (hom : ∀ n, b n ≠ p)
    (d : ℕ) (hd : 1 < d) : ∃ k, 0 < k ∧ T k = d ∧ ∀ n, b n ≠ k := by
  obtain ⟨N, hN⟩ := no_rel hg hp.pos hom
  obtain ⟨k, hk, hkd, hmod⟩ := t_composite_example d (max 1 ((Finset.range N).sup b)) hd
  have hk1 : 1 < k := lt_of_le_of_lt (le_max_left ..) hk
  refine ⟨k, by omega, hkd, fun n hn => ?_⟩
  by_cases h : n < N
  · have hh := Finset.le_sup (f := b) (Finset.mem_range.mpr h)
    exact (not_le_of_gt hk) (hn ▸ hh |>.trans (le_max_right ..))
  · have hh := hN n (by omega)
    rw [t_prime hp, hn] at hh
    obtain ⟨hdv, hlt⟩ := t_even_large (by omega) hmod
    exact hh (rel_rev (rel_of_dvd hdv hlt))

lemma late_no_dvd {b : ℕ → ℕ} (hg : Greedy b) {p : ℕ} (hp : p.Prime) (hom : ∀ n, b n ≠ p)
    (d : ℕ) (hd : 1 < d) : ∃ N, ∀ n ≥ N, ¬ d ∣ T (b n+1) := by
  obtain ⟨u, hu, htu, hmu⟩ := omitted_classes hg hp hom d hd
  obtain ⟨v, hv, htv, hmv⟩ := omitted_classes hg hp hom (2*d) (by omega)
  obtain ⟨U, hU⟩ := no_rel hg hu hmu
  obtain ⟨V, hV⟩ := no_rel hg hv hmv
  refine ⟨max U V, fun n hn hdvd => ?_⟩
  have he := hU n ((le_max_left ..).trans hn)
  have hf := hV n ((le_max_right ..).trans hn)
  rw [htu] at he
  rw [htv] at hf
  have hl : d ≤ T (b n+1) := Nat.le_of_dvd (t_pos (Nat.succ_pos (b n))) hdvd
  by_cases hh : d = T (b n+1)
  · rw [← hh] at hf
    exact hf (rel_of_dvd ⟨2, by omega⟩ (by omega))
  · exact he (rel_rev (rel_of_dvd hdvd (lt_of_le_of_ne hl hh)))

lemma all_primes {b : ℕ → ℕ} (hb : b 0 = 1) (hg : Greedy b) {p : ℕ} (hp : p.Prime) : ∃ n, b n = p := by
  classical
  by_contra! hom
  obtain ⟨N, hN⟩ := late_no_dvd hg hp hom 2 (by decide)
  have hsquare (i : ℕ) (hi : N ≤ i) : ∃ s : ℕ, b i+1 = s*s :=
    t_sq (Nat.succ_ne_zero _) (hN i hi)
  let B := (Finset.range N).sup b
  have hall (d : ℕ) : ∃ M, ∀ i ≥ M, 1 < d → ¬ d ∣ T (b i+1) := by
    by_cases hd : 1 < d
    · obtain ⟨M, hM⟩ := late_no_dvd hg hp hom d hd
      exact ⟨M, fun i hi _ => hM i hi⟩
    · exact ⟨0, fun _ _ h => (hd h).elim⟩
  choose M hM using hall
  let n := max N ((Finset.range (B+8)).sup M)
  have hn : N ≤ n := le_max_left ..
  let t := T (b n+1)
  have ht : 2 ≤ t := t_two_le (by have := bpos hb hg n; omega)
  let r := t.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega : t ≠ 1)
  have hrt : r ∣ t := Nat.minFac_dvd _
  have hrlarge : B+8 ≤ r := by
    by_contra! hx
    have hh := (Finset.le_sup (f := M) (Finset.mem_range.mpr hx)).trans (le_max_right N _)
    exact hM r n hh hr.one_lt hrt
  let e := r-1
  have he : 6 ≤ e := by dsimp [e]; omega
  have heq : e+1 = r := by dsimp [e]; omega
  have hB : B < (2:ℕ)^e := (show B ≤ e by dsimp [e]; omega).trans_lt (lt_pow_two e)
  have hunused (k : ℕ) (hk : (2:ℕ)^e ≤ k) (hk' : k ≤ 3*2^e) (hd : 2^e ∣ k) :
      k ∉ (Finset.range (n+1)).image b := by
    intro hm
    obtain ⟨i, hi, hi'⟩ := Finset.mem_image.mp hm
    by_cases h : i < N
    · have hh : b i ≤ B := Finset.le_sup (f := b) (Finset.mem_range.mpr h)
      omega
    · have hh := hsquare i (by omega)
      rw [hi'] at hh
      exact small_not_sq he (lt_of_le_of_lt (Nat.zero_le B) (hB.trans_le hk)) hd hk' hh
  have hrle : r ≤ t := Nat.le_of_dvd (by omega) hrt
  have hout : b (n+1) ≤ 3*2^e := by
    by_cases hh : r = t
    · have hc : Nat.Coprime 3 (2^e) := (by decide : Nat.Coprime 3 2).pow_right _
      have hcnt : T (3*2^e) = 2*r := by
        rw [t_mul hc, t_prime (by decide : Nat.Prime 3), t_pow Nat.prime_two, heq]
      have hk : (2:ℕ)^e ≤ 3*2^e := by omega
      apply (hg n).2
      refine ⟨lt_of_le_of_lt (Nat.zero_le B) (hB.trans_le hk), hunused _ hk le_rfl (dvd_mul_left _ _), ?_⟩
      change Rel t (T (3*2^e))
      rw [hcnt, ← hh]
      exact rel_of_dvd ⟨2, by omega⟩ (by have := hr.two_le; omega)
    · have hk : (2:ℕ)^e ≤ 3*2^e := by omega
      have hg' : Eligible (b n) ((Finset.range (n+1)).image b) (2^e) := by
        refine ⟨by positivity, hunused _ le_rfl hk dvd_rfl, ?_⟩
        change Rel t (T (2^e))
        rw [t_pow Nat.prime_two, heq]
        exact rel_rev (rel_of_dvd hrt (by omega))
      exact ((hg n).2 hg').trans hk
  have hval : 1 < b (n+1) := by
    have hh := (inject hg).ne (show n+1 ≠ 0 by omega)
    rw [hb] at hh
    have := bpos hb hg (n+1)
    omega
  let c := T (b (n+1))
  have hc : 2 ≤ c := t_two_le hval
  have hf : ∃ s : ℕ, s.Prime ∧ r ≤ s ∧ s ∣ c := by
    have hh : Rel t c := (hg n).1.2.2
    rcases rel_dvd hh with h | h
    · exact ⟨r, hr, le_rfl, hrt.trans h⟩
    · have hs : c.minFac.Prime := Nat.minFac_prime (by omega : c ≠ 1)
      exact ⟨c.minFac, hs, Nat.minFac_le_of_dvd hs.two_le ((Nat.minFac_dvd c).trans h), Nat.minFac_dvd c⟩
  obtain ⟨s, hs, hrs, hsd⟩ := hf
  obtain ⟨q, hq, hqd⟩ := t_large_factor (by omega : b (n+1) ≠ 0) hs hsd
  have hqd' : q^e ∣ b (n+1) := (pow_dvd_pow q (by dsimp [e]; omega : e ≤ s-1)).trans hqd
  have hq2 : q = 2 := by
    by_contra hne
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    exact (not_lt_of_ge ((Nat.le_of_dvd (by omega) hqd').trans hout)) (pow_bound hq3 he)
  subst q
  exact small_not_sq he (by omega) hqd' hout (hsquare (n+1) (by omega))

lemma all_positive {b : ℕ → ℕ} (hb : b 0 = 1) (hg : Greedy b) {k : ℕ} (hk : 0 < k) : ∃ n, b n = k := by
  by_cases hk1 : k = 1
  · exact ⟨0, hb.trans hk1.symm⟩
  by_contra! hom
  obtain ⟨N, hN⟩ := no_rel hg hk hom
  let d := T k
  have hd : 1 < d := t_two_le (by omega)
  obtain ⟨p, hpB, hp, hpd⟩ := t_prime_example d ((Finset.range N).sup b) hd
  obtain ⟨n, hn⟩ := all_primes hb hg hp
  have hnN : N ≤ n := by
    by_contra! h
    have hh := Finset.le_sup (f := b) (Finset.mem_range.mpr h)
    omega
  have hh := hN n hnN
  rw [hn] at hh
  have hdv : d ∣ T (p+1) := (dvd_mul_left d 2).trans hpd
  have hle : 2*d ≤ T (p+1) := Nat.le_of_dvd (t_pos (Nat.succ_pos p)) hpd
  exact hh (rel_rev (rel_of_dvd hdv ((show d < 2*d by omega).trans_le hle)))
end OA350

open OA350 OMA.S_oeis_a350767

theorem OMA.solution : type_of% @OMA.S_oeis_a350767.main := by
  have hb : seq 0 = 1 := rfl
  have ha (n : ℕ) (hn : 1 ≤ n) : a n = seq (n-1) := by
    have h : n-1+1 = n := by omega
    simpa only [h] using a_eq (n-1)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    rw [ha n hn]
    exact bpos hb seq_greedy _
  · intro i hi j hj h
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    rw [ha i hi, ha j hj] at h
    have he := inject seq_greedy h
    omega
  · intro k hk
    change 1 ≤ k at hk
    obtain ⟨i, hi⟩ := all_positive hb seq_greedy hk
    exact ⟨i+1, Nat.succ_pos i, (a_eq i).trans hi⟩
  · intro m n hm hmn h
    have hn : 1 ≤ n := by omega
    rw [ha m hm, ha n hn] at h ⊢
    exact ordered hb seq_greedy (show m-1 < n-1 by omega) h