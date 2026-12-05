import OMAStatements.S_mo_232399

open OMA.S_mo_232399
open scoped BigOperators

lemma mo_nth_mono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma mo_nth_prime (n : ℕ) : (Nat.nth Nat.Prime n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n

lemma mo_avoid (T : Finset ℕ) (p : ℕ) (hp : 0 < p) (h : T.card < p) :
    ∃ a : ℕ, ∀ j ∈ T, ¬ p ∣ a + j := by
  classical
  let : NeZero p := ⟨hp.ne'⟩
  let g : ℕ → ZMod p := fun j => -(j : ZMod p)
  have hF : (T.image g).card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    exact lt_of_le_of_lt (Finset.card_image_le (s := T) (f := g)) h
  have hex : ∃ a : ZMod p, a ∉ T.image g := by
    by_contra! hnone
    exact (not_le_of_gt hF) (Finset.card_le_card (fun a _ => hnone a))
  obtain ⟨a, ha⟩ := hex
  refine ⟨a.val, fun j hj hd => ?_⟩
  have hz := (ZMod.natCast_eq_zero_iff (a.val + j) p).2 hd
  rw [Nat.cast_add, ZMod.natCast_zmod_val, add_eq_zero_iff_eq_neg] at hz
  exact ha (Finset.mem_image.mpr ⟨j, hj, hz.symm⟩)

lemma mo_kill (p j : ℕ) (hp : 0 < p) (hj : j < p) :
    ∃ a : ℕ, p ∣ a + j ∧ ∀ i : ℕ, i < p → i ≠ j → ¬ p ∣ a + i := by
  let : NeZero p := ⟨hp.ne'⟩
  let a : ZMod p := -(j : ZMod p)
  refine ⟨a.val, (ZMod.natCast_eq_zero_iff _ _).1 ?_, fun i hi hij hd => ?_⟩
  · simp [a, Nat.cast_add]
  · have hz := (ZMod.natCast_eq_zero_iff (a.val + i) p).2 hd
    rw [Nat.cast_add, ZMod.natCast_zmod_val] at hz
    change -(j : ZMod p) + (i : ZMod p) = 0 at hz
    have e : (i : ZMod p) = (j : ZMod p) := by linear_combination hz
    exact hij (by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using congrArg ZMod.val e)

lemma mo_pattern (T : Finset ℕ) (L B : ℕ) (hT : T ⊆ Finset.Icc 1 L)
    (hB : T.card ≤ B) (h3 : 3 ≤ B)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ B → ∀ j ∈ T, j % p = 1) :
    ∃ Y : ℕ, ∀ y ≥ Y, ∃ t : ℕ, t + L ≤ 3 * primeProduct y ∧
      ∀ j ∈ Finset.Icc 1 L, chi y (t + j) = if j ∈ T then 1 else 0 := by
  classical
  let K := fun j : ℕ => Nat.nth Nat.Prime (L + j + B + 1)
  have hKL (j : ℕ) : L < K j :=
    lt_of_lt_of_le (show L < L + j + B + 1 by omega) (mo_nth_mono.id_le _)
  have hKB (j : ℕ) : B < K j :=
    lt_of_lt_of_le (show B < L + j + B + 1 by omega) (mo_nth_mono.id_le _)
  have hKi : Function.Injective K := by
    intro i j h
    have e := mo_nth_mono.injective h
    omega
  have hex : ∀ p : ℕ, ∃ a : ℕ, p.Prime →
      (p ≤ B → a = 0) ∧ (∀ j ∈ T, ¬ p ∣ a + j) ∧
      (∀ j ∈ Finset.Icc 1 L, j ∉ T → K j = p → p ∣ a + j) := by
    intro p
    by_cases hp : p.Prime
    · by_cases hpb : p ≤ B
      · refine ⟨0, fun _ => ⟨fun _ => rfl, ?_, ?_⟩⟩
        · intro j hj hd
          have e : j % p = 0 := Nat.dvd_iff_mod_eq_zero.mp (by simpa using hd)
          have := hsmall p hp hpb j hj
          omega
        · intro j _ _ e
          have := hKB j
          omega
      · by_cases he : ∃ j ∈ Finset.Icc 1 L, j ∉ T ∧ K j = p
        · obtain ⟨j, hj, hjT, hjp⟩ := he
          have hpL : L < p := hjp ▸ hKL j
          obtain ⟨a, haj, ha⟩ := mo_kill p j hp.pos (lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 hpL)
          refine ⟨a, fun _ => ⟨fun h => (hpb h).elim, ?_, ?_⟩⟩
          · intro i hi
            exact ha i (lt_of_le_of_lt (Finset.mem_Icc.mp (hT hi)).2 hpL) (fun e => hjT (e ▸ hi))
          · intro i _ _ e
            rwa [hKi (e.trans hjp.symm)]
        · obtain ⟨a, ha⟩ := mo_avoid T p hp.pos (lt_of_le_of_lt hB (lt_of_not_ge hpb))
          exact ⟨a, fun _ => ⟨fun h => (hpb h).elim, ha, fun j hj hn heq => (he ⟨j, hj, hn, heq⟩).elim⟩⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose a ha using hex
  refine ⟨K L, fun y hy => ?_⟩
  have hLy : L ≤ y := (hKL L).le.trans hy
  have h3y : 3 ≤ y := h3.trans ((hKB L).le.trans hy)
  let s := (Finset.range (y + 1)).filter Nat.Prime
  have hs (p : ℕ) : p ∈ s ↔ p ≤ y ∧ p.Prime := by simp [s]
  have hnz : ∀ p ∈ s, p ≠ 0 := fun p h => ((hs p).1 h).2.ne_zero
  have hpw : (↑s : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes ((hs p).1 hp).2 ((hs q).1 hq).2).2 hpq
  let t := Nat.chineseRemainderOfFinset a id s hnz hpw
  have ht : t.val < primeProduct y := Nat.chineseRemainderOfFinset_lt_prod a id hnz hpw
  have hprod : primeProduct y = primorial y := rfl
  have hc (p : ℕ) (hp : p.Prime) (hpy : p ≤ y) (j : ℕ) :
      (t.val + j ≡ a p + j [MOD p]) := (t.property p ((hs p).2 ⟨hpy, hp⟩)).add (Nat.ModEq.refl j)
  refine ⟨t.val, ?_, fun j hj => ?_⟩
  · have hL := hLy.trans (le_primorial_self (n := y))
    rw [← hprod] at hL
    omega
  · by_cases hjT : j ∈ T
    · have hcp : (t.val + j).Coprime (primeProduct y) := by
        apply Nat.coprime_of_dvd
        intro p hp hjd hpd
        rw [hprod] at hpd
        have hpy := hp.dvd_primorial_iff.mp hpd
        exact (ha p hp).2.1 j hjT (((hc p hp hpy j).dvd_iff dvd_rfl).mp hjd)
      have e := hc 3 Nat.prime_three h3y j
      rw [(ha 3 Nat.prime_three).1 h3, zero_add] at e
      change (t.val + j) % 3 = j % 3 at e
      have e3 := e.trans (hsmall 3 Nat.prime_three h3 j hjT)
      have hg : Nat.gcd (t.val + j) (primeProduct y) = 1 := hcp
      simp [chi, hjT, hg, e3]
    · have hk : (K j).Prime := mo_nth_prime _
      have hkY : K j ≤ K L := by
        apply mo_nth_mono.monotone
        have := (Finset.mem_Icc.mp hj).2
        omega
      have hky := hkY.trans hy
      have hd : K j ∣ t.val + j := ((hc _ hk hky j).dvd_iff dvd_rfl).mpr ((ha _ hk).2.2 j hj hjT rfl)
      have hm : K j ∣ primeProduct y := hprod ▸ hk.dvd_primorial_iff.mpr hky
      have hg : Nat.gcd (t.val + j) (primeProduct y) ≠ 1 :=
        Nat.not_coprime_of_dvd_of_dvd hk.one_lt hd hm
      simp [chi, hjT, hg]

lemma mo_icc (a b : ℕ) : Finset.Icc a b = Finset.Ico a (b + 1) := by
  ext i
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

lemma mo_interval (y t L : ℕ) (ht : t + L ≤ 3 * primeProduct y) :
    (∑ j ∈ Finset.Icc 1 L, chi y (t + j)).natAbs ≤ 2 * maxAbsSum y := by
  have hS (x : ℕ) (hx : x ≤ 3 * primeProduct y) :
      (characterSum y x).natAbs ≤ maxAbsSum y :=
    Finset.le_sup (f := fun z => (characterSum y z).natAbs) (Finset.mem_range.mpr (by omega))
  have he : (∑ j ∈ Finset.Icc 1 L, chi y (t + j)) = characterSum y (t + L) - characterSum y t := by
    simp only [characterSum, mo_icc]
    rw [Finset.sum_Ico_add]
    rw [show 1 + t = t + 1 by omega, show L + 1 + t = t + L + 1 by omega]
    have h := Finset.sum_Ico_consecutive (chi y) (show 1 ≤ t + 1 by omega)
      (show t + 1 ≤ t + L + 1 by omega)
    omega
  rw [he]
  have htri : (characterSum y (t + L) - characterSum y t).natAbs ≤
      (characterSum y (t + L)).natAbs + (characterSum y t).natAbs := by
    simpa [sub_eq_add_neg] using Int.natAbs_add_le (characterSum y (t + L)) (-characterSum y t)
  have h1 := hS t (by omega)
  have h2 := hS (t+L) ht
  omega

lemma mo_eventually (k : ℕ) : ∃ b : ℕ, ∀ y ≥ b, k ≤ 2 * maxAbsSum y := by
  classical
  let B := k + 3
  let D := B.factorial
  let L := 1 + k * D
  let g := fun i : ℕ => 1 + i * D
  let T := (Finset.range k).image g
  have hD : 0 < D := Nat.factorial_pos _
  have hi : Function.Injective g := by
    intro i j h
    have e : i * D = j * D := by
      change 1 + i * D = 1 + j * D at h
      omega
    exact Nat.eq_of_mul_eq_mul_right hD e
  have hcard : T.card = k := by
    simp [T, Finset.card_image_of_injective _ hi]
  have hT : T ⊆ Finset.Icc 1 L := by
    intro j hj
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hj
    have e := Nat.mul_le_mul_right D (le_of_lt (Finset.mem_range.mp hi'))
    exact Finset.mem_Icc.mpr ⟨by simp [g], Nat.add_le_add_left e 1⟩
  have hsmall (p : ℕ) (hp : p.Prime) (hpB : p ≤ B) (j : ℕ) (hj : j ∈ T) : j % p = 1 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    have hpd : p ∣ D := Nat.dvd_factorial hp.pos hpB
    have hd : p ∣ i * D := dvd_mul_of_dvd_right hpd _
    change (1 + i * D) % p = 1
    rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hd, add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt hp.one_lt]
  obtain ⟨b, hb⟩ := mo_pattern T L B hT (by rw [hcard]; omega) (by omega) hsmall
  refine ⟨b, fun y hy => ?_⟩
  obtain ⟨t, ht, ht'⟩ := hb y hy
  have he : (∑ j ∈ Finset.Icc 1 L, chi y (t+j)) = (k : ℤ) := by
    calc
      _ = ∑ j ∈ Finset.Icc 1 L, (if j ∈ T then 1 else 0 : ℤ) := Finset.sum_congr rfl ht'
      _ = ∑ j ∈ T, (if j ∈ T then 1 else 0 : ℤ) := (Finset.sum_subset hT (by aesop)).symm
      _ = k := by simp [hcard]
  have h := mo_interval y t L ht
  simpa only [he, Int.natAbs_natCast] using h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232399.main) := by
  rintro ⟨M, hM⟩
  obtain ⟨b, hb⟩ := mo_eventually (2 * M)
  obtain ⟨y, _, hy, hyM⟩ := hM b
  have := hb y hy
  omega
