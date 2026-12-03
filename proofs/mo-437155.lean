import OMAStatements.S_mo_437155

namespace OMA.S_mo_437155

open Polynomial

lemma twoCircles {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {z : ℂ}
    {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0)
    (h₁ : z ^ d = (x : ℂ) ^ d)
    (h₂ : ((↑(x + y) : ℂ) - z) ^ e = (y : ℂ) ^ e) : z = (x : ℂ) := by
  have hA : Complex.normSq z = x * x := by
    apply (pow_left_inj₀ (Complex.normSq_nonneg _) (mul_nonneg hx.le hx.le) hd).mp
    simpa only [map_pow, Complex.normSq_ofReal] using congrArg Complex.normSq h₁
  have hB : Complex.normSq ((↑(x + y) : ℂ) - z) = y * y := by
    apply (pow_left_inj₀ (Complex.normSq_nonneg _) (mul_nonneg hy.le hy.le) he).mp
    simpa only [map_pow, Complex.normSq_ofReal] using congrArg Complex.normSq h₂
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_sub] at hA hB
  have hp : (x + y) * (z.re - x) = 0 := by nlinarith only [hA, hB]
  have hr : z.re = x := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (by positivity))
  have hi : z.im = 0 := by
    rw [hr] at hA
    nlinarith only [hA]
  exact Complex.ext hr hi

lemma rationalRadical {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (a b s : ℚ)
    (ha : x ^ d = (a : ℝ)) (hb : y ^ e = (b : ℝ)) (hs : x + y = (s : ℝ)) :
    ∃ q : ℚ, (q : ℝ) = x := by
  classical
  have haC : (x : ℂ) ^ d = (a : ℂ) := by exact_mod_cast ha
  have hbC : (y : ℂ) ^ e = (b : ℂ) := by exact_mod_cast hb
  have hsC : (s : ℂ) = ((x + y : ℝ) : ℂ) := by exact_mod_cast hs.symm
  have hsub : (s : ℂ) - (x : ℂ) = (y : ℂ) := by rw [hsC, Complex.ofReal_add, add_sub_cancel_left]
  let A : ℚ[X] := X ^ d - C a
  let B : ℚ[X] := (C s - X) ^ e - C b
  have hA : aeval (x : ℂ) A = 0 := by simp [A, haC]
  have hB : aeval (x : ℂ) B = 0 := by simp [B, hsub, hbC]
  have hint : IsIntegral ℚ (x : ℂ) := ⟨A, monic_X_pow_sub_C a hd, hA⟩
  let f := minpoly ℚ (x : ℂ)
  have hf : f ≠ 0 := minpoly.ne_zero hint
  have hfdA : f ∣ A := minpoly.dvd ℚ (x : ℂ) hA
  have hfdB : f ∣ B := minpoly.dvd ℚ (x : ℂ) hB
  have hroot : ∀ z ∈ f.rootSet ℂ, z = (x : ℂ) := by
    intro z hz
    have hz0 := (mem_rootSet_of_ne hf).mp hz
    have hzA := map_dvd (aeval z) hfdA
    have hzB := map_dvd (aeval z) hfdB
    rw [hz0, zero_dvd_iff] at hzA hzB
    apply twoCircles hx hy hd he
    · simpa [A, haC, sub_eq_zero] using hzA
    · simpa [B, hbC, ← hsC, sub_eq_zero] using hzB
  have hsplit : (f.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hcard : Fintype.card (f.rootSet ℂ) = f.natDegree :=
    card_rootSet_eq_natDegree (minpoly.irreducible hint).separable hsplit
  have hle : Fintype.card (f.rootSet ℂ) ≤ 1 := by
    apply Fintype.card_le_one_iff.mpr
    intro u v
    exact Subtype.ext ((hroot u u.property).trans (hroot v v.property).symm)
  rw [hcard] at hle
  have hpos : 0 < f.natDegree := minpoly.natDegree_pos hint
  have hdeg : f.natDegree = 1 := by omega
  obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.mp hdeg
  exact ⟨q, by simpa using congrArg Complex.re hq⟩

lemma rpow_den_nat (m : ℕ) (t : ℚ) (ht : 0 ≤ t) :
    (Real.rpow (m : ℝ) (t : ℝ)) ^ t.den = (m : ℝ) ^ t.num.toNat := by
  have hnum : 0 ≤ t.num := Rat.num_nonneg.mpr ht
  have hd : (t.den : ℝ) ≠ 0 := by exact_mod_cast t.den_nz
  have hcast : (t : ℝ) * (t.den : ℝ) = (t.num.toNat : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ hd]
    exact_mod_cast (Int.toNat_of_nonneg hnum).symm
  change (((m : ℝ) ^ (t : ℝ)) ^ t.den) = (m : ℝ) ^ t.num.toNat
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg m), hcast, Real.rpow_natCast]

lemma exponentGrid (m : ℕ) (hm : 1 < m) :
    ∃ D : ℕ, 0 < D ∧ ∀ t : ℚ, 0 ≤ t →
      (∃ q : ℚ, (q : ℝ) = Real.rpow (m : ℝ) (t : ℝ)) →
      ∃ j : ℤ, t = (j : ℚ) / (D : ℚ) := by
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hD : 0 < m.factorization p := hp.factorization_pos_of_dvd (by omega) hpm
  refine ⟨m.factorization p, hD, ?_⟩
  rintro t ht ⟨q, hq⟩
  have hreal := rpow_den_nat m t ht
  rw [← hq] at hreal
  have hrat : q ^ t.den = (m : ℚ) ^ t.num.toNat := by exact_mod_cast hreal
  have hden : q.den ^ t.den = 1 := by simpa using congrArg Rat.den hrat
  have hden1 : q.den = 1 := Nat.pow_left_injective t.den_nz (hden.trans (one_pow _).symm)
  have hqi : (q.num : ℚ) = q := (Rat.den_eq_one_iff q).mp hden1
  have hqpos : 0 < (q : ℝ) := hq ▸ Real.rpow_pos_of_pos (by positivity) _
  have hqn : 0 ≤ q.num := Rat.num_nonneg.mpr (show 0 ≤ q by exact_mod_cast hqpos.le)
  have hqn' : (q.num.toNat : ℚ) = (q.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hqn
  have hnat : q.num.toNat ^ t.den = m ^ t.num.toNat := by
    rw [← hqi, ← hqn'] at hrat
    exact_mod_cast hrat
  have hf := congrArg (fun n : ℕ => n.factorization p) hnat
  have heq : t.den * q.num.toNat.factorization p = t.num.toNat * m.factorization p := by
    simpa only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id] using hf
  refine ⟨(q.num.toNat.factorization p : ℤ), ?_⟩
  have hd : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
  have hDq : (m.factorization p : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hnum : 0 ≤ t.num := Rat.num_nonneg.mpr ht
  have htR : (t : ℝ) = (t.num : ℝ) / (t.den : ℝ) := Rat.cast_def t
  calc
    t = (t.num : ℚ) / (t.den : ℚ) := by exact_mod_cast htR
    _ = (((q.num.toNat.factorization p : ℕ) : ℤ) : ℚ) / (m.factorization p : ℚ) := by
      apply (div_eq_div_iff hd hDq).mpr
      have hc : (t.den : ℚ) * (q.num.toNat.factorization p : ℚ) = (t.num.toNat : ℚ) * (m.factorization p : ℚ) := by exact_mod_cast heq
      have htn : (t.num.toNat : ℚ) = (t.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnum
      rw [htn] at hc
      simpa [mul_comm] using hc.symm

end OMA.S_mo_437155

open OMA.S_mo_437155

theorem OMA.solution : type_of% @OMA.S_mo_437155.main := by
  classical
  intro m n hm hn
  have hm' : 1 < m.toNat := by omega
  have hn' : 1 < n.toNat := by omega
  obtain ⟨D, hD, hgridD⟩ := exponentGrid m.toNat hm'
  obtain ⟨E, hE, hgridE⟩ := exponentGrid n.toNat hn'
  let w : Fin 2 → ℚ := fun i => if i = 0 then (D : ℚ)⁻¹ else (E : ℚ)⁻¹
  have hw : ∀ i, IsUnit (w i) := by
    intro i
    apply isUnit_iff_ne_zero.mpr
    fin_cases i <;> simp [w, hD.ne', hE.ne']
  refine ⟨0, (Pi.basisFun ℚ (Fin 2)).isUnitSMul hw, ?_⟩
  intro p hp
  obtain ⟨hp0, hp1, k, hk⟩ := hp
  have hmR : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ m))
  have hnR : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ n))
  let x := Real.rpow (m.toNat : ℝ) (p 0 : ℝ)
  let y := Real.rpow (n.toNat : ℝ) (p 1 : ℝ)
  have hx : 0 < x := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < m.toNat by omega)) _
  have hy : 0 < y := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n.toNat by omega)) _
  have ha : x ^ (p 0).den = (((m.toNat ^ (p 0).num.toNat : ℕ) : ℚ) : ℝ) := by simpa [x] using rpow_den_nat m.toNat (p 0) hp0
  have hb : y ^ (p 1).den = (((n.toNat ^ (p 1).num.toNat : ℕ) : ℚ) : ℝ) := by simpa [y] using rpow_den_nat n.toNat (p 1) hp1
  have hs : x + y = ((((m * n + 1) * k : ℤ) : ℚ) : ℝ) := by
    simpa [x, y, hmR, hnR] using hk
  obtain ⟨i, hi⟩ := hgridD (p 0) hp0 (rationalRadical hx hy (p 0).den_nz (p 1).den_nz _ _ _ ha hb hs)
  obtain ⟨j, hj⟩ := hgridE (p 1) hp1 (rationalRadical hy hx (p 1).den_nz (p 0).den_nz _ _ _ hb ha ((add_comm y x).trans hs))
  refine ⟨i, j, ?_⟩
  funext l
  simp only [zero_add, Pi.add_apply, Module.Basis.isUnitSMul_apply, Pi.basisFun_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases l <;> simp [w, hi, hj, div_eq_mul_inv]
