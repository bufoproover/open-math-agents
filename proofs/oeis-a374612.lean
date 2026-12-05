import OMAStatements.S_oeis_a374612

open OMA.S_oeis_a374612

namespace OMA.A374612Proof

def candidates (N : ℕ) : Set ℕ := {m | 1 ≤ m ∧ m ∉ tab N ∧ Ok (tab N) m}

lemma tab_step (N : ℕ) : tab (N + 1) = tab N ++ [sInf (candidates N)] := by
  rw [tab]
  rfl

lemma tab_len (N : ℕ) : (tab N).length = N + 3 := by
  induction N with
  | zero => rfl
  | succ N ih => rw [tab_step, List.length_append, ih]; rfl

lemma tab_index_stable {N M k : ℕ} (hNM : N ≤ M) (hk : k < (tab N).length) :
    (tab M).getD k 0 = (tab N).getD k 0 := by
  induction M with
  | zero =>
    have : N = 0 := by omega
    subst N
    rfl
  | succ M ih =>
    by_cases he : N = M + 1
    · subst N
      rfl
    · have h : N ≤ M := by omega
      have hh : k < (tab M).length := by rw [tab_len] at hk ⊢; omega
      rw [tab_step, List.getD_append _ _ _ _ hh, ih h]

lemma tab_index (N k : ℕ) (hk : k < (tab N).length) : (tab N).getD k 0 = a (k + 1) := by
  unfold a
  rw [Nat.add_sub_cancel]
  rcases le_total N k with h | h
  · exact (tab_index_stable h hk).symm
  · apply tab_index_stable h
    rw [tab_len]
    omega

lemma a_initial (n : ℕ) (hp : 0 < n) (hn : n ≤ 3) : a n = n := by
  interval_cases n
  · exact (tab_index 0 0 (by decide)).symm
  · exact (tab_index 0 1 (by decide)).symm
  · exact (tab_index 0 2 (by decide)).symm

lemma a_step (N : ℕ) : a (N + 4) = sInf (candidates N) := by
  have hk : N + 3 < (tab (N + 1)).length := by rw [tab_len]; omega
  change a (N + 3 + 1) = _
  rw [← tab_index (N + 1) (N + 3) hk, tab_step, List.getD_append_right]
  · simp [tab_len, List.getD]
  · rw [tab_len]

lemma tab_last (N : ℕ) : (tab N).getLastD 0 = a (N + 3) := by
  cases N with
  | zero => rw [a_initial 3 (by decide) (by decide)]; rfl
  | succ N =>
    rw [show N.succ + 3 = N + 4 by omega, a_step, tab_step]
    simp

lemma tab_mem (N m : ℕ) : m ∈ tab N ↔ ∃ i, 0 < i ∧ i < N + 4 ∧ a i = m := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, he⟩
    have hb := hk
    rw [tab_len] at hb
    exact ⟨k + 1, by omega, by omega, (tab_index N k hk).symm.trans ((List.getD_eq_getElem _ _ hk).trans he)⟩
  · rintro ⟨i, hi, hin, he⟩
    have hk : i - 1 < (tab N).length := by rw [tab_len]; omega
    refine ⟨i - 1, hk, ?_⟩
    rw [← List.getD_eq_getElem _ 0 hk, tab_index N (i - 1) hk, show i - 1 + 1 = i by omega, he]

lemma tab_earlier (N m : ℕ) : m ∈ (tab N).dropLast ↔ ∃ i, 0 < i ∧ i < N + 3 ∧ a i = m := by
  cases N with
  | zero =>
    change m ∈ [1, 2] ↔ ∃ i, 0 < i ∧ i < 3 ∧ a i = m
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨1, by decide, by decide, a_initial 1 (by decide) (by decide)⟩
      · exact ⟨2, by decide, by decide, a_initial 2 (by decide) (by decide)⟩
    · rintro ⟨i, hi, hn, he⟩
      rw [a_initial i hi (by omega)] at he
      omega
  | succ N => rw [tab_step, List.dropLast_concat, tab_mem]

def Eligible (b : ℕ → ℕ) (n m : ℕ) : Prop :=
  0 < m ∧ (∀ i, 0 < i → i < n → m ≠ b i) ∧ Nat.Coprime m (b (n - 1)) ∧
    ∃ j, 0 < j ∧ j < n - 1 ∧ Nat.Coprime (b j) (b (n - 1)) ∧ 1 < Nat.gcd m (b j)

lemma candidates_iff (N m : ℕ) : m ∈ candidates N ↔ Eligible a (N + 4) m := by
  change (1 ≤ m ∧ m ∉ tab N ∧ Ok (tab N) m) ↔ _
  unfold Eligible Ok
  rw [tab_mem, tab_last, show N + 4 - 1 = N + 3 by omega]
  constructor
  · rintro ⟨hm, hu, hc, t, ht, htc, hg⟩
    obtain ⟨j, hj, hjn, rfl⟩ := (tab_earlier N t).mp ht
    exact ⟨hm, fun i hi hin he => hu ⟨i, hi, hin, he.symm⟩, hc.symm,
      j, hj, hjn, htc, hg⟩
  · rintro ⟨hm, hu, hc, j, hj, hjn, hjc, hg⟩
    exact ⟨hm, fun ⟨i, hi, hin, he⟩ => hu i hi hin he.symm, hc.symm,
      a j, (tab_earlier N _).mpr ⟨j, hj, hjn, rfl⟩, hjc, hg⟩

def Good (b : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, 0 < n → n ≤ 3 → b n = n) ∧
  (∀ n : ℕ, 3 < n → IsLeast {m : ℕ | Eligible b n m} (b n))

lemma bound_prefix (b : ℕ → ℕ) (n : ℕ) : ∃ B, ∀ i < n, b i < B := by
  induction n with
  | zero => exact ⟨0, by omega⟩
  | succ n ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B (b n + 1), fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    · exact lt_of_lt_of_le (hB i hlt) (le_max_left _ _)

lemma gcd_gt_of_dvd_pos {p x y : ℕ} (hp : 1 < p) (hm : 0 < x)
    (hx : p ∣ x) (hy : p ∣ y) : 1 < Nat.gcd x y := by
  exact hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y hm) (Nat.dvd_gcd hx hy))

lemma exists_eligible {b : ℕ → ℕ} {n : ℕ} (hn : 3 < n)
    (hu : 1 < b (n - 2)) (hv : 0 < b (n - 1))
    (hcop : Nat.Coprime (b (n - 2)) (b (n - 1))) : ∃ m, Eligible b n m := by
  obtain ⟨B, hB⟩ := bound_prefix b n
  obtain ⟨q, hqB, hq⟩ := Nat.exists_infinite_primes B
  have hqc : Nat.Coprime q (b (n - 1)) := hq.coprime_iff_not_dvd.mpr fun hd =>
    (hB (n - 1) (by omega)).not_ge (hqB.trans (Nat.le_of_dvd hv hd))
  have hm : 0 < b (n - 2) * q := Nat.mul_pos (by omega) hq.pos
  refine ⟨b (n - 2) * q, hm, ?_, hcop.mul_left hqc, n - 2, by omega, by omega, hcop, ?_⟩
  · intro i _ hi heq
    have hle := Nat.le_of_dvd hm (dvd_mul_left q (b (n - 2)))
    have hlt := hB i hi
    omega
  · exact gcd_gt_of_dvd_pos hu hm (dvd_mul_right _ _) (dvd_refl _)

lemma a_least_of_nonempty (N : ℕ) (hex : ∃ m, Eligible a (N + 4) m) :
    IsLeast {m : ℕ | Eligible a (N + 4) m} (a (N + 4)) := by
  obtain ⟨m, hm⟩ := hex
  have hne : (candidates N).Nonempty := ⟨m, (candidates_iff N m).mpr hm⟩
  rw [a_step]
  exact ⟨(candidates_iff N _).mp (Nat.sInf_mem hne),
    fun k hk => Nat.sInf_le ((candidates_iff N k).mpr hk)⟩

lemma a_good : Good a := by
  refine ⟨a_initial, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have prev (i : ℕ) (hi : 1 < i) (hin : i < n) : 1 < a i := by
      by_cases hsmall : i ≤ 3
      · simpa [a_initial i (by omega) hsmall] using hi
      · obtain ⟨hm, hne, _⟩ := (ih i hin (by omega)).1
        have h := hne 1 (by omega) (by omega)
        rw [a_initial 1 (by omega) (by omega)] at h
        omega
    have hcop : Nat.Coprime (a (n - 2)) (a (n - 1)) := by
      by_cases hh : n - 1 ≤ 3
      · have he : n = 4 := by omega
        subst n
        rw [a_initial 2 (by omega) (by omega), a_initial 3 (by omega) (by omega)]
        decide
      · exact ((ih (n - 1) (by omega) (by omega)).1.2.2.1).symm
    have hex := exists_eligible hn (prev (n - 2) (by omega) (by omega))
      (by have := prev (n - 1) (by omega) (by omega); omega) hcop
    have he : n - 4 + 4 = n := by omega
    apply (he ▸ a_least_of_nonempty (n - 4) (by simpa only [he] using hex))

lemma good_pos {b : ℕ → ℕ} (hb : Good b) {i : ℕ} (hi : 0 < i) : 0 < b i := by
  by_cases h : i ≤ 3
  · rwa [hb.1 i hi h]
  · exact (hb.2 i (by omega)).1.1

lemma good_inj {b : ℕ → ℕ} (hb : Good b) : Set.InjOn b (Set.Ioi 0) := by
  have aux (i j : ℕ) (hi : 0 < i) (hij : i < j) : b j ≠ b i := by
    by_cases h : j ≤ 3
    · rw [hb.1 j (by omega) h, hb.1 i hi (by omega)]
      omega
    · exact (hb.2 j (by omega)).1.2.1 i hi hij
  intro i hi j hj he
  change 0 < i at hi
  change 0 < j at hj
  rcases lt_trichotomy i j with h | h | h
  · exact (aux i j hi h he.symm).elim
  · exact h
  · exact (aux j i hj h he).elim

lemma good_large {b : ℕ → ℕ} (hb : Good b) (B : ℕ) :
    ∃ N, ∀ i, 0 < i → N ≤ i → B < b i := by
  classical
  induction B with
  | zero => exact ⟨0, fun _ hi _ => good_pos hb hi⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ j, 0 < j ∧ b j = B + 1
    · obtain ⟨j, hj, he⟩ := h
      refine ⟨max N (j + 1), fun i hi hin => ?_⟩
      have hlt := hN i hi ((le_max_left _ _).trans hin)
      have hji := (le_max_right N (j + 1)).trans hin
      have hne : b i ≠ B + 1 := fun hh => by
        have hEq := good_inj hb hi hj (hh.trans he.symm)
        omega
      omega
    · refine ⟨N, fun i hi hin => ?_⟩
      have hlt := hN i hi hin
      have hne : b i ≠ B + 1 := fun hh => h ⟨i, hi, hh⟩
      omega

lemma good_witness {b : ℕ → ℕ} (hb : Good b) {n : ℕ} (hn : 3 < n) :
    ∃ j r, 0 < j ∧ j < n - 1 ∧ Nat.Coprime (b j) (b (n - 1)) ∧
      Nat.Prime r ∧ r ∣ b n ∧ r ∣ b j := by
  obtain ⟨j, hj, hjn, hc, hg⟩ := (hb.2 n hn).1.2.2.2
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
  exact ⟨j, r, hj, hjn, hc, hr, hd.trans (Nat.gcd_dvd_left _ _), hd.trans (Nat.gcd_dvd_right _ _)⟩

lemma good_prime_unbounded {b : ℕ → ℕ} (hb : Good b) (B : ℕ) :
    ∃ q, B ≤ q ∧ Nat.Prime q ∧ ∃ i, 0 < i ∧ q ∣ b i := by
  classical
  by_contra! habs
  obtain ⟨q, hqB, hq⟩ := Nat.exists_infinite_primes B
  obtain ⟨N, hN⟩ := good_large hb (B * q)
  let n := N + 4
  have hn : 3 < n := by dsimp [n]; omega
  obtain ⟨j, r, hj, hjn, hjc, hr, _, hrj⟩ := good_witness hb hn
  have hrB : r < B := lt_of_not_ge fun hh => habs r hh hr j hj hrj
  have hm : 0 < r * q := Nat.mul_pos hr.pos hq.pos
  have hqc := hq.coprime_iff_not_dvd.mpr (habs q hqB hq (n - 1) (by omega))
  have hrc : Nat.Coprime r (b (n - 1)) := hjc.coprime_dvd_left hrj
  have hel : Eligible b n (r * q) := by
    refine ⟨hm, ?_, hrc.mul_left hqc, j, hj, hjn, hjc,
      gcd_gt_of_dvd_pos hr.one_lt hm (dvd_mul_right _ _) hrj⟩
    intro i hi _ he
    exact habs q hqB hq i hi (he ▸ dvd_mul_left q r)
  have hle : b n ≤ r * q := (hb.2 n hn).2 hel
  have hle' : r * q ≤ B * q := Nat.mul_le_mul_right q hrB.le
  exact (hN n (by omega) (by dsimp [n]; omega)).not_ge (hle.trans hle')

lemma good_prime_often {b : ℕ → ℕ} (hb : Good b) {p : ℕ} (hp : Nat.Prime p) (N : ℕ) :
    ∃ i, 0 < i ∧ N ≤ i ∧ p ∣ b i := by
  classical
  by_contra! habs
  let K := max N 4
  have hNK : N ≤ K := le_max_left _ _
  have hK4 : 4 ≤ K := le_max_right _ _
  obtain ⟨B, hB⟩ := bound_prefix b (K + 1)
  let u := p ^ (B + 1)
  have hBu : B < u := (Nat.lt_succ_self B).trans (Nat.lt_pow_self hp.one_lt)
  have hpu : p ∣ u := by dsimp [u]; rw [pow_succ]; exact dvd_mul_left _ _
  obtain ⟨q, hqU, hq, ihit⟩ := good_prime_unbounded hb (u + 1)
  let n := Nat.find ihit
  have hn := Nat.find_spec ihit
  change 0 < n ∧ q ∣ b n at hn
  have hKn : K < n := by
    by_contra! hh
    have hval := hB n (by omega)
    have hdiv := Nat.le_of_dvd (good_pos hb hn.1) hn.2
    omega
  have hn3 : 3 < n := by omega
  have hfirst (i : ℕ) (hi : 0 < i) (hin : i < n) : ¬ q ∣ b i := by
    intro h
    exact hin.not_ge (Nat.find_min' ihit ⟨hi, h⟩)
  obtain ⟨j, r, hj, hjn, hjc, hr, hrn, hrj⟩ := good_witness hb hn3
  obtain ⟨t, ht⟩ := hn.2
  have htp : 0 < t := by
    have hpos := good_pos hb hn.1
    rw [ht] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  have hrt : r ∣ t := by
    rw [ht] at hrn
    rcases hr.dvd_mul.mp hrn with hrq | hrt
    · have he := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
      exact (hfirst j hj (by omega) (he ▸ hrj)).elim
    · exact hrt
  have htC : Nat.Coprime t (b (n - 1)) :=
    (hb.2 n hn3).1.2.2.1.coprime_dvd_left ⟨q, by simpa [Nat.mul_comm] using ht⟩
  have huC : Nat.Coprime u (b (n - 1)) :=
    (Nat.coprime_pow_left_iff (by omega) _ _).mpr
      (hp.coprime_iff_not_dvd.mpr (habs (n - 1) (by omega) (by omega)))
  have hm : 0 < u * t := Nat.mul_pos (by omega) htp
  have hel : Eligible b n (u * t) := by
    refine ⟨hm, ?_, huC.mul_left htC, j, hj, hjn, hjc,
      gcd_gt_of_dvd_pos hr.one_lt hm (hrt.trans (dvd_mul_left _ _)) hrj⟩
    intro i hi _ he
    by_cases hik : i ≤ K
    · have hv := hB i (by omega)
      have hh := Nat.le_of_dvd hm (dvd_mul_right u t)
      omega
    · exact habs i hi (by omega) (he ▸ hpu.trans (dvd_mul_right u t))
  have hlt : u * t < b n := ht.symm ▸ Nat.mul_lt_mul_of_pos_right (by omega : u < q) htp
  exact hlt.not_ge ((hb.2 n hn3).2 hel)

lemma good_prime_value {b : ℕ → ℕ} (hb : Good b) {p : ℕ} (hp : Nat.Prime p) :
    ∃ i, 0 < i ∧ b i = p := by
  classical
  by_contra! habs
  obtain ⟨N, hN⟩ := good_large hb p
  obtain ⟨i, hi, hiN, hdiv⟩ := good_prime_often hb hp (max N 3)
  have hi3 : 3 ≤ i := (le_max_right _ _).trans hiN
  have hin : N ≤ i := (le_max_left _ _).trans hiN
  have hc : Nat.Coprime (b i) (b (i + 1)) := by
    simpa using ((hb.2 (i + 1) (by omega)).1.2.2.1).symm
  have hpC : Nat.Coprime p (b (i + 1)) := hc.coprime_dvd_left hdiv
  have hel : Eligible b (i + 2) p := by
    have he : i + 2 - 1 = i + 1 := by omega
    refine ⟨hp.pos, fun j hj _ h => habs j hj h.symm, he ▸ hpC, i, hi,
      by omega, he ▸ hc, gcd_gt_of_dvd_pos hp.one_lt hp.pos (dvd_refl _) hdiv⟩
  exact (hN (i + 2) (by omega) (by omega)).not_ge ((hb.2 (i + 2) (by omega)).2 hel)

lemma good_value {b : ℕ → ℕ} (hb : Good b) {m : ℕ} (hm : 0 < m) :
    ∃ i, 0 < i ∧ b i = m := by
  classical
  by_cases h : m = 1
  · exact ⟨1, by omega, (hb.1 1 (by omega) (by omega)).trans h.symm⟩
  by_contra! habs
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd h
  obtain ⟨j, hj, hje⟩ := good_prime_value hb hp
  obtain ⟨N, hN⟩ := good_large hb m
  let K := max (max N (j + 1)) 4
  have hK4 : 4 ≤ K := le_max_right _ _
  have hNK : N ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hjK : j + 1 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨B, hB⟩ := bound_prefix b K
  obtain ⟨q, hqB, hq⟩ := Nat.exists_infinite_primes (max B (m + 1))
  have hBq : B ≤ q := (le_max_left _ _).trans hqB
  have hmq : m < q := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hqB)
  obtain ⟨i, hi, hie⟩ := good_prime_value hb hq
  have hKi : K ≤ i := by
    by_contra! hh
    exact (hB i hh).not_ge (hie.symm ▸ hBq)
  have hc : Nat.Coprime m (b i) := by
    rw [hie]
    exact (hq.coprime_iff_not_dvd.mpr fun hd => hmq.not_ge (Nat.le_of_dvd hm hd)).symm
  have hjc : Nat.Coprime (b j) (b i) := hc.coprime_dvd_left (hje.symm ▸ hpm)
  have hel : Eligible b (i + 1) m := by
    unfold Eligible
    rw [Nat.add_sub_cancel]
    exact ⟨hm, fun k hk _ h => habs k hk h.symm, hc, j, hj, by omega, hjc,
      gcd_gt_of_dvd_pos hp.one_lt hm hpm (hje.symm ▸ dvd_refl p)⟩
  exact (hN (i + 1) (by omega) (by omega)).not_ge ((hb.2 (i + 1) (by omega)).2 hel)

end OMA.A374612Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a374612.main := by
  constructor
  · intro i j hi hj he
    exact OMA.A374612Proof.good_inj OMA.A374612Proof.a_good hi hj he
  · intro m hm
    exact OMA.A374612Proof.good_value OMA.A374612Proof.a_good hm
