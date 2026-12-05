import OMAStatements.S_oeis_a380760

open OMA.S_oeis_a380760

lemma oma_gap_extension (r P S : ℕ) (hgap : P = S + r) (hP : 3 ≤ P)
    (hmod : P % 25 = 5 ∨ P % 25 = 20) :
    ∃ u : Multiset ℕ, (∀ a ∈ u, 2 ≤ a) ∧
      P * u.prod = S + (u.map (fun a => a ^ 2)).sum ∧
      ((P * u.prod) % 25 = 5 ∨ (P * u.prod) % 25 = 20) := by
  induction r generalizing P S with
  | zero =>
    refine ⟨0, by simp, ?_, ?_⟩
    · simpa using hgap
    · simpa using hmod
  | succ r ih =>
    let a := P - 1
    have ha : 2 ≤ a := by dsimp [a]; omega
    have he : P = a + 1 := by dsimp [a]; omega
    have hgap' : P * a = (S + a ^ 2) + r := calc
      P * a = (a+1) * a := congrArg (fun x => x*a) he
      _ = a^2 + a := by ring
      _ = _ := by omega
    have hP' : 3 ≤ P * a := by
      have hh := Nat.mul_le_mul_left P (show 1 ≤ a by omega)
      simp only [Nat.mul_one] at hh
      omega
    have hmod' : P * a % 25 = 5 ∨ P * a % 25 = 20 := by
      rw [Nat.mul_mod P a 25]
      rcases hmod with h | h
      · have h' : a % 25 = 4 := by omega
        rw [h, h']; decide
      · have h' : a % 25 = 19 := by omega
        rw [h, h']; decide
    obtain ⟨u, hu, hs, hm⟩ := ih (P * a) (S + a^2) hgap' hP' hmod'
    refine ⟨a ::ₘ u, ?_, ?_, ?_⟩
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact hu x hx
    · simpa only [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, mul_assoc,
        add_assoc] using hs
    · simpa only [Multiset.prod_cons, mul_assoc] using hm

lemma oma_not_tower (k m e : ℕ) (hm : 2 ≤ m) (he : 1 ≤ e)
    (hk : k % 25 = 5 ∨ k % 25 = 20) : k ≠ m ^ (m ^ e) := by
  intro h
  have h5 : 5 ∣ k := by
    apply Nat.dvd_of_mod_eq_zero
    omega
  have hd : 5 ∣ m := (show Nat.Prime 5 by decide).dvd_of_dvd_pow (h ▸ h5)
  have hn : 2 ≤ m^e := by
    calc
      2 ≤ m := hm
      _ = m^1 := (pow_one _).symm
      _ ≤ m^e := Nat.pow_le_pow_right (by omega) he
  have h25 : 25 ∣ k := by
    rw [h]
    exact dvd_trans (pow_dvd_pow_of_dvd hd 2) (pow_dvd_pow m hn)
  have h0 := Nat.mod_eq_zero_of_dvd h25
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380760.main) := by
  intro h
  obtain ⟨u, hu, hs, hm⟩ := oma_gap_extension 58 180 122 (by decide) (by decide) (by decide)
  let k := 180 * u.prod
  let v : Multiset ℕ := 9 ::ₘ 5 ::ₘ 4 ::ₘ 0
  let w : Multiset ℕ := 10 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 0
  have hvw : v + u ≠ w + u := by
    intro hh
    have hc := congrArg Multiset.card hh
    simp [v, w] at hc
  have hv : Matching k (v + u) := by
    refine ⟨?_, ?_, ?_, 2, le_rfl, ?_⟩
    · simp [v]
    · intro a ha
      rcases Multiset.mem_add.mp ha with ha | ha
      · simp [v] at ha
        omega
      · exact hu a ha
    · simp [v, k, ← mul_assoc]
    · simpa [v, k, Multiset.map_add, Multiset.sum_add, ← add_assoc] using hs.symm
  have hw : Matching k (w + u) := by
    refine ⟨?_, ?_, ?_, 2, le_rfl, ?_⟩
    · simp [w]
    · intro a ha
      rcases Multiset.mem_add.mp ha with ha | ha
      · simp [w] at ha
        omega
      · exact hu a ha
    · simp [w, k, ← mul_assoc]
    · simpa [w, k, Multiset.map_add, Multiset.sum_add, ← add_assoc] using hs.symm
  obtain ⟨b, c, e, f, hb, hc, hbc, he, hf, hkb, hkc⟩ := (h k).mp ⟨v + u, w + u, hvw, hv, hw⟩
  exact oma_not_tower k b e hb he hm hkb
