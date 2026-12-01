import OMAStatements.S_mo_159681

namespace Src.S_mo_159681

noncomputable def rho (f : MvPolynomial (Fin 3) ℤ) (m : ℕ) [NeZero m] : ℕ := by
  classical
  exact Fintype.card
    {a : Fin 3 → ZMod m // MvPolynomial.eval₂ (Int.castRingHom (ZMod m)) a f = 0}

def Claim : Prop :=
    ∀ (f : MvPolynomial (Fin 3) ℤ) (d : ℕ),
      Irreducible f → f.IsHomogeneous d → 2 ≤ d →
        ∃ C : ℝ, 0 < C ∧
          ∀ (p k : ℕ) (hp : Nat.Prime p), 3 ≤ k →
            (↑(@rho f (p ^ k) ⟨pow_ne_zero k hp.ne_zero⟩) : ℝ) ≤
              C * (p : ℝ) ^ (3 * k - 3 : ℕ) 

end Src.S_mo_159681


namespace Task

open MvPolynomial

noncomputable def f : MvPolynomial (Fin 3) ℤ := X 0 ^ 3 * X 2 + X 1 ^ 4

lemma f_hom : f.IsHomogeneous 4 := by
  unfold f
  have h0 : (X (R := ℤ) (0 : Fin 3) ^ 3).IsHomogeneous 3 := isHomogeneous_X_pow 0 3
  have h2 : (X (R := ℤ) (2 : Fin 3)).IsHomogeneous 1 := isHomogeneous_X ℤ 2
  have h02 := h0.mul h2
  have h1 : (X (R := ℤ) (1 : Fin 3) ^ 4).IsHomogeneous 4 := isHomogeneous_X_pow 1 4
  exact h02.add h1

lemma f_irred : Irreducible f := by
  unfold f
  apply irreducible_mul_X_add
  · exact pow_ne_zero 3 (X_ne_zero 0)
  · intro h
    have h2 := vars_pow (X (R := ℤ) (0 : Fin 3)) 3 h
    simp [vars_X] at h2
  · intro h
    have h2 := vars_pow (X (R := ℤ) (1 : Fin 3)) 4 h
    simp [vars_X] at h2
  · have hX : IsRelPrime (X (R := ℤ) (0 : Fin 3)) (X (R := ℤ) (1 : Fin 3)) := by
      rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (X_ne_zero 0)]
      intro d hd0 hd1 hdprime
      have assoc := hdprime.irreducible.associated_of_dvd
        (X_prime (R := ℤ) (σ := Fin 3) (i := 0)).irreducible hd0
      have hdvd : X (R := ℤ) (0 : Fin 3) ∣ X (R := ℤ) (1 : Fin 3) := assoc.dvd'.trans hd1
      have h01 := (X_dvd_X (R := ℤ) (i := 0) (j := 1)).mp hdvd
      exact absurd h01 (by decide)
    exact hX.pow

def φ (p : ℕ) (i : Fin (p^2) × Fin (p^2) × Fin (p^3)) : Fin 3 → ZMod (p^3) :=
  ![(p : ZMod (p^3)) * (i.1.val : ZMod (p^3)),
    (p : ZMod (p^3)) * (i.2.1.val : ZMod (p^3)),
    (i.2.2.val : ZMod (p^3))]

lemma φ_inj (p : ℕ) (hp : Nat.Prime p) : Function.Injective (φ p) := by
  intro i i' h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [φ] at h0 h1 h2
  have e0 : i.1.val = i'.1.val := by
    have hm := (ZMod.natCast_eq_natCast_iff (p * i.1.val) (p * i'.1.val) (p^3)).mp
      (by simpa [← Nat.cast_mul] using h0)
    have hc := Nat.ModEq.mul_left_cancel' hp.ne_zero (by simpa [pow_succ, mul_comm] using hm)
    exact Nat.ModEq.eq_of_lt_of_lt hc (by simpa [pow_two] using i.1.isLt)
      (by simpa [pow_two] using i'.1.isLt)
  have e1 : i.2.1.val = i'.2.1.val := by
    have hm := (ZMod.natCast_eq_natCast_iff (p * i.2.1.val) (p * i'.2.1.val) (p^3)).mp
      (by simpa [← Nat.cast_mul] using h1)
    have hc := Nat.ModEq.mul_left_cancel' hp.ne_zero (by simpa [pow_succ, mul_comm] using hm)
    exact Nat.ModEq.eq_of_lt_of_lt hc (by simpa [pow_two] using i.2.1.isLt)
      (by simpa [pow_two] using i'.2.1.isLt)
  have e2 : i.2.2.val = i'.2.2.val := by
    have hm := (ZMod.natCast_eq_natCast_iff i.2.2.val i'.2.2.val (p^3)).mp h2
    exact Nat.ModEq.eq_of_lt_of_lt hm i.2.2.isLt i'.2.2.isLt
  exact Prod.ext (Fin.ext e0) (Prod.ext (Fin.ext e1) (Fin.ext e2))

def φS (p : ℕ) (i : Fin (p^2) × Fin (p^2) × Fin (p^3)) :
    {a : Fin 3 → ZMod (p^3) // MvPolynomial.eval₂ (Int.castRingHom (ZMod (p^3))) a f = 0} :=
  ⟨φ p i, by
    have h3 : ((p : ZMod (p^3)) ^ 3) = 0 := by
      rw [← Nat.cast_pow]
      exact ZMod.natCast_self (p^3)
    have h4 : ((p : ZMod (p^3)) ^ 4) = 0 := by
      have hs : ((p : ZMod (p^3)) ^ 4) = (p : ZMod (p^3)) ^ 3 * p := by rw [← pow_succ]
      rw [hs, h3, zero_mul]
    have h0 : (((p : ZMod (p^3)) * (i.1.val : ZMod (p^3))) ^ 3) = 0 := by
      rw [mul_pow, h3, zero_mul]
    have h1 : (((p : ZMod (p^3)) * (i.2.1.val : ZMod (p^3))) ^ 4) = 0 := by
      rw [mul_pow, h4, zero_mul]
    simp [f, φ, h0, h1]⟩

lemma rho_ge (p : ℕ) (hp : Nat.Prime p) :
    p^7 ≤ @Src.S_mo_159681.rho f (p^3) ⟨pow_ne_zero 3 hp.ne_zero⟩ := by
  classical
  have : NeZero (p^3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  have hρ : @Src.S_mo_159681.rho f (p^3) ⟨pow_ne_zero 3 hp.ne_zero⟩ =
      Fintype.card {a : Fin 3 → ZMod (p^3) //
        MvPolynomial.eval₂ (Int.castRingHom (ZMod (p^3))) a f = 0} := rfl
  rw [hρ]
  have hcard := Fintype.card_le_of_injective (φS p)
    (fun i i' h => φ_inj p hp (Subtype.ext_iff.mp h))
  have hD : Fintype.card (Fin (p^2) × Fin (p^2) × Fin (p^3)) = p^7 := by
    simp [Fintype.card_prod, Fintype.card_fin, ← pow_add]
  rwa [hD] at hcard

theorem claim_fails : ¬ Src.S_mo_159681.Claim := by
  intro hClaim
  obtain ⟨C, hCpos, hCb⟩ := hClaim f 4 f_irred f_hom (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt C
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes n
  have hCp : C < (p : ℝ) := lt_of_lt_of_le hn (by exact_mod_cast hnp)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hbound := hCb p 3 hp (le_refl 3)
  have hlow : (p : ℝ)^7 ≤ (@Src.S_mo_159681.rho f (p^3) ⟨pow_ne_zero 3 hp.ne_zero⟩ : ℝ) := by
    exact_mod_cast rho_ge p hp
  have h6 : 3 * 3 - 3 = 6 := rfl
  have hmain : (p : ℝ)^7 ≤ C * (p : ℝ)^6 := le_trans hlow (by simpa [h6] using hbound)
  have hmul : (p : ℝ)^6 * p ≤ (p : ℝ)^6 * C := by
    calc
      (p : ℝ)^6 * p = (p : ℝ)^7 := by ring
      _ ≤ C * (p : ℝ)^6 := hmain
      _ = (p : ℝ)^6 * C := by ring
  have hpC : (p : ℝ) ≤ C := le_of_mul_le_mul_left hmul (pow_pos hpR 6)
  exact not_lt.mpr hpC hCp

end Task

namespace Src.S_mo_159681

theorem rho_eq (f : MvPolynomial (Fin 3) ℤ) (m : ℕ) [NeZero m] :
    rho f m = OMA.S_mo_159681.rho f m := by
  classical
  let e : Fin m ≃ ZMod m :=
    { toFun := fun x => ((x.val : ℕ) : ZMod m)
      invFun := fun a => ⟨a.val, ZMod.val_lt a⟩
      left_inv := fun x => by
        apply Fin.ext
        simp [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]
      right_inv := fun a => ZMod.natCast_zmod_val a }
  have key : ∀ v : Fin 3 → Fin m,
      ((m : ℤ) ∣ MvPolynomial.eval (fun i => ((v i).val : ℤ)) f) ↔
        MvPolynomial.eval₂ (Int.castRingHom (ZMod m)) (fun i => e (v i)) f = 0 := by
    intro v
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := MvPolynomial.hom_eval₂ f (RingHom.id ℤ) (Int.castRingHom (ZMod m))
      (fun i => ((v i).val : ℤ))
    rw [RingHom.comp_id] at h
    simp only [eq_intCast, Int.cast_natCast] at h
    rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, h]
    exact Iff.rfl
  unfold rho OMA.S_mo_159681.rho
  rw [← Nat.card_eq_fintype_card]
  symm
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) e) key)

end Src.S_mo_159681

theorem OMA.solution : type_of% @OMA.S_mo_159681.main := by
  intro h
  apply Task.claim_fails
  intro f d hf hd hd2
  obtain ⟨C, hC, hb⟩ := h f d hf hd hd2
  refine ⟨C, hC, fun p k hp hk => ?_⟩
  have := hb p k hp hk
  rw [← @Src.S_mo_159681.rho_eq f (p ^ k) ⟨pow_ne_zero k hp.ne_zero⟩] at this
  exact this
