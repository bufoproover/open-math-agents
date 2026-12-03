import OMAStatements.S_mo_223510

open IsDedekindDomain NumberField WeierstrassCurve Polynomial
namespace OMA.S_mo_223510

abbrev K0 := FractionRing GaussianInt

noncomputable def gaussLin : GaussianInt ≃ₗ[ℤ] ℤ × ℤ where
  toFun x := (x.re, x.im)
  invFun x := ⟨x.1, x.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  map_add' x y := rfl
  map_smul' z x := by
    change ((z • x).re, (z • x).im) = _
    rw [zsmul_eq_mul]
    change (((z : GaussianInt) * x).re, ((z : GaussianInt) * x).im) = _
    simp [Zsqrtd.re_mul, Zsqrtd.im_mul]

instance : Algebra.IsIntegral ℤ GaussianInt where
  isIntegral x := by
    refine ⟨X ^ 2 - C (2 * x.re) * X + C (x.re ^ 2 + x.im ^ 2), ?_, ?_⟩
    · monicity!
    · change aeval x (X ^ 2 - C (2 * x.re) * X + C (x.re ^ 2 + x.im ^ 2)) = 0
      rw [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, aeval_C]
      ext <;> simp [pow_two, Zsqrtd.re_add, Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

lemma gaussRank : Module.finrank ℚ K0 = 2 := by
  letI : Algebra ℤ K0 := Ring.toIntAlgebra K0
  have : IsScalarTower ℤ ℚ K0 := by
    refine IsScalarTower.of_algebraMap_eq (R := ℤ) (S := ℚ) (A := K0) ?_
    intro z
    change (z : K0) = (algebraMap ℚ K0) (z : ℚ)
    rw [map_intCast]
  have : IsScalarTower ℤ GaussianInt K0 := by
    refine IsScalarTower.of_algebraMap_eq (R := ℤ) (S := GaussianInt) (A := K0) ?_
    intro z
    change (z : K0) = (algebraMap GaussianInt K0) (z : GaussianInt)
    rw [map_intCast]
  rw [IsFractionRing.finrank_eq ℤ ℚ GaussianInt K0]
  simpa [Module.finrank_prod] using gaussLin.finrank_eq

instance : NumberField K0 where
  to_charZero := inferInstance
  to_finiteDimensional := Module.finite_of_finrank_pos (by rw [gaussRank]; decide)

lemma gaussCN : classNumber K0 = 1 := by
  apply classNumber_eq_one_iff.mpr
  have : IsIntegralClosure GaussianInt ℤ K0 := inferInstance
  let e : RingOfIntegers K0 ≃+* GaussianInt := RingOfIntegers.equiv GaussianInt
  exact IsPrincipalIdealRing.of_surjective e.symm e.symm.surjective

lemma gaussSqrt : ∃ y : K0, y ^ 2 = -9 := by
  refine ⟨algebraMap GaussianInt K0 (⟨0, 3⟩ : GaussianInt), ?_⟩
  rw [← map_pow, show (⟨0, 3⟩ : GaussianInt) ^ 2 = -9 by decide, map_neg, map_ofNat]

def E0 : WeierstrassCurve ℚ := ⟨0,0,0,0,-9⟩

lemma E0_delta : E0.Δ = -(2:ℚ)^4 * 3^7 := by
  norm_num [E0, Δ, b₂, b₄, b₆, b₈]

instance : E0.IsElliptic where
  isUnit := by rw [E0_delta]; norm_num

lemma E0_j : E0.j = 0 := by
  simp [WeierstrassCurve.j, c₄, b₂, b₄, E0]

lemma E0_three (K : Type) [Field K] [CharZero K] [DecidableEq K] (y : K) (hy : y^2 = -9) :
    ∃ P : (E0.baseChange K).toAffine.Point, addOrderOf P = 3 := by
  let W := (E0.baseChange K).toAffine
  have he : W.Equation 0 y := by
    rw [Affine.equation_iff]
    simpa [W, E0, WeierstrassCurve.baseChange, WeierstrassCurve.map] using hy
  have hy0 : y ≠ 0 := by intro h; rw [h] at hy; norm_num at hy
  have hyneg : y ≠ W.negY 0 y := by
    simp [W, E0, WeierstrassCurve.baseChange, WeierstrassCurve.map, Affine.negY]
    intro H
    apply hy0
    linear_combination (1/2 : K) * H
  have hn : W.Nonsingular 0 y := by
    rw [Affine.nonsingular_iff]
    refine ⟨he, Or.inr ?_⟩
    simpa [W, E0, WeierstrassCurve.baseChange, WeierstrassCurve.map, Affine.negY] using hyneg
  let P : W.Point := .some 0 y hn
  have hd : P + P = -P := by
    dsimp [P]
    rw [Affine.Point.add_self_of_Y_ne hyneg]
    simp [W, E0, WeierstrassCurve.baseChange, WeierstrassCurve.map, Affine.slope,
      Affine.negY, Affine.addX, Affine.addY, Affine.negAddY]
  refine ⟨P, ?_⟩
  have h3 : 3 • P = 0 := by rw [show 3 = 2 + 1 by decide, add_nsmul, two_nsmul, one_nsmul, hd, neg_add_cancel]
  rcases (Nat.dvd_prime (show Nat.Prime 3 by decide)).mp (addOrderOf_dvd_of_nsmul_eq_zero h3) with h | h
  · have hn1 := addOrderOf_nsmul_eq_zero P
    rw [h, one_nsmul] at hn1
    change Affine.Point.some 0 y hn = Affine.Point.zero at hn1
    cases hn1
  · exact h

instance : Fact (Nat.Prime 2) := ⟨by decide⟩
instance : Fact (Nat.Prime 3) := ⟨by decide⟩

lemma v3nine : padicValRat 3 9 = 2 := by
  rw [show (9:ℚ) = ↑((3:ℕ)^2) by norm_num, padicValRat.of_nat, padicValNat.prime_pow]
  rfl

lemma v2nine : padicValRat 2 (-9) = 0 := by
  rw [padicValRat.neg, show (9:ℚ) = (9:ℕ) by norm_num, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd (by decide)]
  rfl

lemma v_ne_y_zero (x y : ℚ) (h : y^2 = x^3 - 9) : y ≠ 0 := by
  intro hy
  have hx : x^3 = 9 := by rw [hy] at h; nlinarith
  have hv := congrArg (padicValRat 3) hx
  rw [padicValRat.pow, v3nine] at hv
  norm_num at hv
  omega

lemma v_two_pos_den {x : ℚ} (h : 0 ≤ padicValRat 2 x) : ¬ 2 ∣ x.den := by
  intro hd
  have hn : ¬ (2 : ℤ) ∣ x.num := by
    intro h
    have h2 : 2 ∣ x.num.natAbs := by exact_mod_cast (Int.dvd_natAbs.mpr h)
    have ha := Nat.dvd_gcd h2 hd
    rw [x.reduced.gcd_eq_one] at ha
    norm_num at ha
  change 0 ≤ (padicValInt 2 x.num : ℤ) - (padicValNat 2 x.den : ℤ) at h
  rw [padicValInt.eq_zero_of_not_dvd hn] at h
  have ha := one_le_padicValNat_of_dvd (show x.den ≠ 0 from x.den_nz) hd
  omega

lemma v_two_pos_num {x : ℚ} (h : 0 < padicValRat 2 x) : (2 : ℤ) ∣ x.num := by
  by_contra hn
  change 0 < (padicValInt 2 x.num : ℤ) - (padicValNat 2 x.den : ℤ) at h
  rw [padicValInt.eq_zero_of_not_dvd hn] at h
  omega

lemma v_two_y_unit {y : ℚ} (hy : y ≠ 0) (h : padicValRat 2 y = 0) : ¬ (2 : ℤ) ∣ y.num := by
  intro hn
  have hd := v_two_pos_den (le_of_eq h.symm)
  change (padicValInt 2 y.num : ℤ) - (padicValNat 2 y.den : ℤ) = 0 at h
  rw [padicValNat.eq_zero_of_not_dvd hd] at h
  have hnum : y.num ≠ 0 := by simpa using hy
  have hdiv : 2 ∣ y.num.natAbs := by exact_mod_cast (Int.dvd_natAbs.mpr hn)
  have ha := one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hnum) hdiv
  change (padicValNat 2 y.num.natAbs : ℤ) - 0 = 0 at h
  omega

lemma v_two_x_nonpos (x y : ℚ) (h : y^2 = x^3 - 9) : padicValRat 2 x ≤ 0 := by
  have hy := v_ne_y_zero x y h
  have hx : x ≠ 0 := by intro he; rw [he] at h; nlinarith [sq_nonneg y]
  by_contra! hp
  have hx3 : padicValRat 2 (x^3) = 3 * padicValRat 2 x := by rw [padicValRat.pow]; norm_num
  have hys : (-9 : ℚ) + x^3 = y^2 := by linarith
  have hvy' := padicValRat.add_eq_of_lt (hys ▸ (pow_ne_zero 2 hy)) (by norm_num : (-9 : ℚ) ≠ 0)
    (pow_ne_zero 3 hx) (by rw [v2nine, hx3]; omega)
  rw [hys, v2nine, padicValRat.pow] at hvy'
  norm_num at hvy'
  have hvy : padicValRat 2 y = 0 := by omega
  have hxd := v_two_pos_den hp.le
  have hyd := v_two_pos_den (le_of_eq hvy.symm)
  have hxn := v_two_pos_num hp
  have hyn := v_two_y_unit hy hvy
  have hxy : y.num^2 * (x.den : ℤ)^3 = x.num^3 * (y.den : ℤ)^2 - 9 * (x.den : ℤ)^3 * (y.den : ℤ)^2 := by
    have hh : ((y.num : ℚ) / (y.den : ℚ)) ^ 2 = ((x.num : ℚ) / (x.den : ℚ)) ^ 3 - 9 := by simpa only [Rat.num_div_den] using h
    field_simp at hh
    have hi : y.num^2 * (x.den : ℤ)^3 = (y.den : ℤ)^2 * (x.num^3 - (x.den : ℤ)^3 * 9) := by exact_mod_cast hh
    linear_combination hi
  have hz := congrArg (Int.castRingHom (ZMod 4)) hxy
  simp only [map_sub, map_mul, map_pow, map_ofNat, map_natCast] at hz
  let f := ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)
  have haux : ∀ a b c d : ZMod 4, f a = 0 → f b ≠ 0 → f c ≠ 0 → f d ≠ 0 →
      b^2 * c^3 ≠ a^3 * d^2 - 9 * c^3 * d^2 := by decide
  apply haux (x.num : ZMod 4) (y.num : ZMod 4) (x.den : ZMod 4) (y.den : ZMod 4) _ _ _ _ ?_
  · rw [map_intCast]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hxn
  · rw [map_intCast]; exact fun h => hyn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
  · rw [map_natCast]; exact fun h => hxd ((ZMod.natCast_eq_zero_iff _ _).1 h)
  · rw [map_natCast]; exact fun h => hyd ((ZMod.natCast_eq_zero_iff _ _).1 h)
  · exact hz

def score (P : E0.toAffine.Point) : ℤ := match P with
  | .zero => 0
  | .some x _ _ => padicValRat 2 x

lemma dbl (P : E0.toAffine.Point) (hP : P ≠ 0) : P + P ≠ 0 ∧ score (P + P) < score P := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y hn =>
    have h : y^2 = x^3 - 9 := by
      have he := hn
      rw [Affine.nonsingular_iff, Affine.equation_iff] at he
      simpa [E0, sub_eq_add_neg] using he.1
    have hy := v_ne_y_zero x y h
    have hxpos : 0 < x := by
      by_contra! hl
      have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hl
      nlinarith [sq_nonneg y]
    have hx := hxpos.ne'
    have hxy : y ≠ E0.toAffine.negY x y := by
      simp [E0, Affine.negY]; intro H; apply hy; linarith
    rw [Affine.Point.add_self_of_Y_ne hxy]
    constructor
    · intro h; cases h
    change padicValRat 2 (E0.toAffine.addX x x (E0.toAffine.slope x x y y)) < padicValRat 2 x
    have hxx : E0.toAffine.addX x x (E0.toAffine.slope x x y y) = (x^4 + 72*x)/(4*y^2) := by
      have yy : y ≠ -y := by intro H; apply hy; linarith
      simp [E0, Affine.addX, Affine.slope, Affine.negY, yy]
      field_simp
      linear_combination -32 * h
    rw [hxx]
    have hxv := v_two_x_nonpos x y h
    have hx3 : padicValRat 2 (x^3) = 3 * padicValRat 2 x := by rw [padicValRat.pow]; norm_num
    have hyv := padicValRat.min_le_padicValRat_add (p := 2) (q := x^3) (r := -9) (by rw [← sub_eq_add_neg, ← h]; exact pow_ne_zero _ hy)
    rw [← sub_eq_add_neg, ← h, hx3, v2nine, min_eq_left (by omega), padicValRat.pow] at hyv
    have hnumer : x^4 + 72*x ≠ 0 := by positivity
    have v72 : padicValRat 2 72 = 3 := by
      rw [show (72 : ℚ) = (8:ℚ)*9 by norm_num, padicValRat.mul (by norm_num) (by norm_num)]
      have h9 : padicValRat 2 9 = 0 := by simpa only [padicValRat.neg] using v2nine
      rw [h9, show (8:ℚ) = ↑((2:ℕ)^3) by norm_num, padicValRat.of_nat, padicValNat.prime_pow]
      rfl
    have h4 : padicValRat 2 4 = 2 := by
      rw [show (4:ℚ) = ↑((2:ℕ)^2) by norm_num, padicValRat.of_nat, padicValNat.prime_pow]; rfl
    rw [padicValRat.div hnumer (by positivity),
        padicValRat.add_eq_of_lt hnumer (pow_ne_zero _ hx) (mul_ne_zero (by norm_num) hx),
        padicValRat.mul (by norm_num) (pow_ne_zero _ hy), h4, padicValRat.pow, padicValRat.pow]
    · norm_num at hyv ⊢; omega
    · rw [padicValRat.pow, padicValRat.mul (by norm_num) hx, v72]; norm_num; omega

lemma no_prime (P : E0.toAffine.Point) (h : Nat.Prime (addOrderOf P)) : False := by
  have hP : P ≠ 0 := by rintro rfl; exact Nat.not_prime_one (by simpa using h)
  have hfin : IsOfFinAddOrder P := addOrderOf_pos_iff.mp h.pos
  have : Finite (AddSubgroup.zmultiples P) := Finite.of_equiv (Fin (addOrderOf P)) (finEquivZMultiples hfin)
  let f (n : ℕ) : AddSubgroup.zmultiples P := ⟨2^n • P, ⟨((2^n : ℕ) : ℤ), natCast_zsmul _ _⟩⟩
  have hstep (n : ℕ) : (f (n+1)).val = (f n).val + (f n).val := by
    change 2^(n+1) • P = (2^n • P) + (2^n • P)
    rw [pow_succ, mul_nsmul, two_nsmul]
  have hn (n : ℕ) : (f n).val ≠ 0 := by
    induction n with
    | zero => simpa [f] using hP
    | succ n ih => rw [hstep]; exact (dbl _ ih).1
  have hs : StrictAnti (fun n => score (f n).val) := strictAnti_nat_of_succ_lt fun n => by
    change score (f (n+1)).val < score (f n).val
    rw [hstep]; exact (dbl _ (hn n)).2
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  exact hij (hs.injective (congrArg (fun z : AddSubgroup.zmultiples P => score z.val) he))

lemma obstruction_common (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (RingOfIntegers L)) (n : ℤ)
    (h2 : Valued.v (2 : w.adicCompletion L) = 1)
    (h3 : Valued.v (3 : w.adicCompletion L) = WithZero.exp n)
    (h : GoodReductionAt w (E0.baseChange L)) : (3 : ℤ) ∣ n := by
  obtain ⟨W,C,hW,hCW⟩ := h
  have he := congrArg WeierstrassCurve.Δ hCW
  rw [variableChange_Δ, map_Δ] at he
  have hΔ : ((E0.baseChange L).baseChange (w.adicCompletion L)).Δ = -(2 : w.adicCompletion L)^4 * 3^7 := by
    simp [WeierstrassCurve.baseChange, E0_delta, map_ofNat]
  rw [hΔ] at he
  let V : Valuation (w.adicCompletion L) (WithZero (Multiplicative ℤ)) := Valued.v
  have hh := congrArg V he
  change V (_ * _) = V (W.Δ : w.adicCompletion L) at hh
  have hu : V (W.Δ : w.adicCompletion L) = 1 :=
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp hW.isUnit
  have hc0 : V ((↑C.u⁻¹) : w.adicCompletion L) ≠ 0 := by simp [V]
  simp only [map_mul, map_pow, Valuation.map_neg, show V 2 = 1 from h2, show V 3 = _ from h3, one_pow, one_mul, hu] at hh
  rw [← WithZero.exp_log hc0, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero] at hh
  have zz := WithZero.exp_injective hh
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at zz
  omega

abbrev p3 : Ideal ℤ := Ideal.span ({3} : Set ℤ)

instance : p3.IsPrime := Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0) |>.mpr (Int.prime_iff_natAbs_prime.mpr (by decide))

lemma p3ne : p3 ≠ ⊥ := by simp [p3]

instance : p3.IsMaximal := Ideal.IsPrime.isMaximal inferInstance p3ne

noncomputable abbrev h3Z : HeightOneSpectrum ℤ := ⟨p3, inferInstance, p3ne⟩

lemma h3Zval3 : h3Z.intValuation 3 = WithZero.exp (-1) :=
  h3Z.intValuation_singleton (by norm_num) rfl

lemma h3Zval2 : h3Z.intValuation 2 = 1 := by
  apply h3Z.intValuation_eq_one_iff.mpr
  change (2 : ℤ) ∉ Ideal.span ({3} : Set ℤ)
  norm_num [Ideal.mem_span_singleton]

lemma completion_val (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (RingOfIntegers L)) (m : ℕ) :
    (Valued.v : Valuation (w.adicCompletion L) (WithZero (Multiplicative ℤ))) (m : w.adicCompletion L) = w.intValuation (m : RingOfIntegers L) := by
  simpa only [map_natCast] using (w.valuedAdicCompletion_eq_valuation (K := L) (m : RingOfIntegers L)).trans (w.valuation_of_algebraMap (K := L) (m : RingOfIntegers L))

lemma local_dvd (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (v : HeightOneSpectrum (RingOfIntegers K)) [v.asIdeal.LiesOver p3]
    (w : HeightOneSpectrum (RingOfIntegers L)) [w.asIdeal.LiesOver v.asIdeal]
    (h : GoodReductionAt w (E0.baseChange L)) :
    (3 : ℤ) ∣ (p3.ramificationIdx' v.asIdeal : ℤ) * (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) := by
  have hK2 : v.intValuation 2 = 1 := by simpa [h3Zval2] using (h3Z.intValuation_liesOver v 2).symm
  have hL2 : Valued.v (2 : w.adicCompletion L) = 1 := by
    rw [show (2 : w.adicCompletion L) = ((2:ℕ) : w.adicCompletion L) by rfl, completion_val L w 2]
    rw [show ((2 : ℕ) : RingOfIntegers L) = 2 by rfl]
    simpa only [map_ofNat, hK2, one_pow] using (v.intValuation_liesOver w 2).symm
  have hK3 : v.intValuation 3 = (WithZero.exp (-1 : ℤ)) ^ p3.ramificationIdx' v.asIdeal := by
    simpa [h3Zval3] using (h3Z.intValuation_liesOver v 3).symm
  have hL3 : Valued.v (3 : w.adicCompletion L) = WithZero.exp (-((p3.ramificationIdx' v.asIdeal : ℤ) * (v.asIdeal.ramificationIdx' w.asIdeal : ℤ))) := by
    rw [show (3 : w.adicCompletion L) = ((3:ℕ) : w.adicCompletion L) by rfl, completion_val L w 3]
    have ht := (v.intValuation_liesOver w 3).symm
    rw [map_ofNat, hK3, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul] at ht
    rw [show ((3 : ℕ) : RingOfIntegers L) = 3 by rfl, ht]
    congr 1
    simp; ring
  exact dvd_neg.mp (obstruction_common L w _ hL2 hL3 h)

lemma prime_nonzero {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [FaithfulSMul A B]
    {p : Ideal A} {P : Ideal B} (hp : p ≠ ⊥) (hP : P.LiesOver p) : P ≠ ⊥ := by
  intro he
  apply hp
  calc
    p = P.under A := hP.over
    _ = (⊥ : Ideal B).comap (algebraMap A B) := by rw [he]
    _ = ⊥ := Ideal.comap_bot_of_injective (algebraMap A B) (FaithfulSMul.algebraMap_injective A B)

lemma p3above (K : Type) [Field K] [NumberField K] : ∃ v : HeightOneSpectrum (RingOfIntegers K), v.asIdeal.LiesOver p3 := by
  obtain ⟨P, hp, hP⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := RingOfIntegers K) p3
  exact ⟨⟨P, hp, prime_nonzero p3ne hP⟩, hP⟩

lemma eK_small (K : Type) [Field K] [NumberField K] (hn : Module.finrank ℚ K = 2)
    (v : HeightOneSpectrum (RingOfIntegers K)) [hv : v.asIdeal.LiesOver p3] :
    ¬ 3 ∣ p3.ramificationIdx' v.asIdeal := by
  have hle := Ideal.ramificationIdx_le_finrank (RingOfIntegers K) ℚ K (p := p3) v.asIdeal
  rw [hn] at hle
  have hpos : 0 < p3.ramificationIdx' v.asIdeal := by
    by_contra! hh
    have hz : p3.ramificationIdx' v.asIdeal = 0 := by omega
    have ht := h3Z.intValuation_liesOver v (3 : ℤ)
    rw [show h3Z.asIdeal = p3 by rfl, hz, pow_zero] at ht
    have hm : (algebraMap ℤ (RingOfIntegers K)) 3 ∈ v.asIdeal := by
      change (3 : ℤ) ∈ v.asIdeal.under ℤ
      rw [← hv.over]
      exact Ideal.subset_span (Set.mem_singleton 3)
    exact (ne_of_lt ((v.intValuation_lt_one_iff_mem _).mpr hm)) ht.symm
  omega

lemma global_dvd (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    (v : HeightOneSpectrum (RingOfIntegers K))
    (h : ∀ w : HeightOneSpectrum (RingOfIntegers L), w.asIdeal.LiesOver v.asIdeal → 3 ∣ v.asIdeal.ramificationIdx' w.asIdeal) :
    3 ∣ Module.finrank K L := by
  classical
  rw [← Ideal.sum_ramification_inertia (RingOfIntegers L) K L v.ne_bot]
  apply Finset.dvd_sum
  intro P hP
  have hp := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (RingOfIntegers L)).mp hP
  exact dvd_mul_of_dvd_left (h ⟨P, hp.1, prime_nonzero v.ne_bot hp.2⟩ hp.2) _

end OMA.S_mo_223510

open OMA.S_mo_223510

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2000 in
theorem OMA.solution : type_of% @OMA.S_mo_223510.main := by
  classical
  intro h
  obtain ⟨v, hv⟩ := p3above K0
  obtain ⟨y, hy⟩ := gaussSqrt
  obtain ⟨P, hP⟩ := @E0_three K0 inferInstance inferInstance (Classical.decEq K0) y hy
  have hj : (algebraMap K0 (v.adicCompletion K0) (algebraMap ℚ K0 E0.j)) ∈ v.adicCompletionIntegers K0 := by
    rw [E0_j, map_zero, map_zero]
    exact (v.adicCompletionIntegers K0).zero_mem
  obtain ⟨L, hL, hKL, hfin, _, hcop, hgood⟩ := h K0 gaussRank gaussCN 3 (by decide) (by decide) v hv E0 hj no_prime ⟨P, Or.inl hP⟩
  letI := hL
  letI := hKL
  letI := hfin
  letI : NumberField L := NumberField.of_module_finite K0 L
  have hd : 3 ∣ Module.finrank K0 L := by
    apply global_dvd K0 L v
    intro w hw
    have hz := local_dvd K0 L v w (hgood w hw)
    have hn : 3 ∣ p3.ramificationIdx' v.asIdeal * v.asIdeal.ramificationIdx' w.asIdeal := by exact_mod_cast hz
    exact ((show Nat.Prime 3 by decide).dvd_mul.mp hn).resolve_left (eK_small K0 gaussRank v)
  have he := Nat.dvd_gcd (dvd_refl 3) hd
  rw [hcop.gcd_eq_one] at he
  norm_num at he
