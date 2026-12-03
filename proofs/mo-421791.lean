import OMAStatements.S_mo_421791

namespace OMA.Aux421791
open WeierstrassCurve Polynomial
open scoped Polynomial.Bivariate

noncomputable def G (K : Type*) [Field K] : MvPolynomial (Fin 2) K :=
  (MvPolynomial.X 0 * MvPolynomial.X 1 - 3)^2 - 4*(MvPolynomial.X 0 + MvPolynomial.X 1) + 12

lemma G_eval {K : Type*} [Field K] (x w : K) :
    MvPolynomial.eval ![x,w] (G K) = (x*w-3)^2 - 4*(x+w) + 12 := by
  simp [G]

noncomputable def eqv : MvPolynomial (Fin 2) ℂ ≃+* ℂ[X][Y] :=
  (MvPolynomial.finSuccEquiv ℂ 1).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingEquiv)

lemma G_poly : eqv (G ℂ) =
    C (X^2) * X^2 + C ((-6:ℂ[X])*X-4)*X + C ((21:ℂ[X])-4*X) := by
  unfold G
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  have h0 : eqv (MvPolynomial.X 0) = (X : ℂ[X][Y]) := by
    simp [eqv, MvPolynomial.finSuccEquiv]
  have h1 : eqv (MvPolynomial.X 1) = C (X : ℂ[X]) := by
    simp [eqv, MvPolynomial.finSuccEquiv, show finSuccEquiv 1 (1 : Fin 2) = some 0 from rfl]
  rw [h0, h1]
  simp only [map_ofNat, map_neg]
  ring

lemma oddCubic (s : RatFunc ℂ) : s^2 ≠ (RatFunc.X-1)^3 + 2 := by
  intro h
  have hmap := RatFunc.algebraMap_injective (K := ℂ)
  let m := algebraMap ℂ[X] (RatFunc ℂ)
  have hs : m s.denom ≠ 0 := by simpa [m] using hmap.ne s.denom_ne_zero
  have hp : s.num^2 = ((X-1)^3+2) * s.denom^2 := by
    apply hmap
    simp only [map_mul, map_add, map_pow, map_sub, map_one, map_ofNat, RatFunc.algebraMap_X]
    have hh : (m s.num / m s.denom)^2 = (RatFunc.X-1)^3+2 := by rwa [RatFunc.num_div_denom]
    rw [div_pow, div_eq_iff (pow_ne_zero _ hs)] at hh
    exact hh
  have hdeg' : ((X:ℂ[X])-1).natDegree = 1 := by
    simpa using natDegree_X_sub_C (1:ℂ)
  have hdeg : (((X:ℂ[X])-1)^3+2).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp [hdeg']
  have hne : ((X:ℂ[X])-1)^3+2 ≠ 0 := by intro hh; simp [hh] at hdeg
  have hsn : s.num ≠ 0 := by
    intro hh
    simp [hh, hne, s.denom_ne_zero] at hp
  have hn := congrArg natDegree hp
  rw [natDegree_mul hne (pow_ne_zero _ s.denom_ne_zero), natDegree_pow, natDegree_pow, hdeg] at hn
  omega

lemma coeffsat (a b c : ℂ[X]) :
    (C a * X^2 + C b * X + C c : ℂ[X][Y]).coeff 1 = b ∧
    (C a * X^2 + C b * X + C c : ℂ[X][Y]).coeff 2 = a := by
  simp [coeff_add, C_mul_X_pow_eq_monomial, coeff_monomial, coeff_C]

set_option maxHeartbeats 2000000 in
lemma G_irr : Irreducible (G ℂ) := by
  classical
  have he : Irreducible (eqv (G ℂ)) ↔ Irreducible (G ℂ) := MulEquiv.irreducible_iff (f := eqv.toMulEquiv)
  apply he.mp
  rw [G_poly]
  let p : ℂ[X][Y] := C (X^2) * X^2 + C ((-6:ℂ[X])*X-4)*X + C ((21:ℂ[X])-4*X)
  change Irreducible p
  have hp : p.IsPrimitive := by
    rintro r ⟨s, hs⟩
    have hf (i : ℕ) : r ∣ p.coeff i := ⟨s.coeff i, by rw [hs, coeff_C_mul]⟩
    have he := coeffsat (X^2) ((-6:ℂ[X])*X-4) ((21:ℂ[X])-4*X)
    change p.coeff 1 = (-6:ℂ[X])*X-4 ∧ p.coeff 2 = X^2 at he
    have h1 := he.1 ▸ hf 1
    have h2 := he.2 ▸ hf 2
    have hc : C (3/2:ℂ) * 2 = (3:ℂ[X]) := by
      rw [← C_ofNat, ← map_mul]
      norm_num [C_ofNat]
    have hid : 9 * (X:ℂ[X])^2 + (C (3/2:ℂ)*X - 1) * ((-6:ℂ[X])*X-4) = 4 := by
      linear_combination (-3 * X^2 - 2 * X) * hc
    have h4 : r ∣ (4:ℂ[X]) := by
      rw [← hid]
      exact dvd_add (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
    exact isUnit_of_dvd_unit h4 (by rw [← C_ofNat]; exact isUnit_C.mpr (by norm_num))
  rw [hp.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℂ)]
  let q := Polynomial.map (algebraMap ℂ[X] (RatFunc ℂ)) p
  change Irreducible q
  have hq : q = C (RatFunc.X^2)*X^2 + C (-6*RatFunc.X-4)*X + C (21-4*RatFunc.X) := by
    simp [q,p, map_ofNat]
  have hdeg : q.natDegree = 2 := by
    rw [hq]
    compute_degree!
    all_goals simp [RatFunc.X_ne_zero]
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide)
  intro r hr
  simp [hq, IsRoot.def] at hr
  apply oddCubic ((2*RatFunc.X^2*r - (6*RatFunc.X+4))/4)
  linear_combination (RatFunc.X^2/4)*hr

lemma constOfAlg (a : RatFunc ℂ) (ha : IsAlgebraic ℂ a) : ∃ c : ℂ, a = RatFunc.C c := by
  let D := IntermediateField.adjoin ℂ ({a}:Set (RatFunc ℂ))
  have : FiniteDimensional ℂ D := IntermediateField.adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp ha)
  have hD := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic D
  have hin : a ∈ D := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  rw [hD, IntermediateField.mem_bot] at hin
  obtain ⟨c,hc⟩ := hin
  exact ⟨c,hc.symm⟩

lemma fltRat (a b : RatFunc ℂ) (h : a^3 + b^3 = 1) : ∃ u v : ℂ, a = RatFunc.C u ∧ b = RatFunc.C v := by
  have constCube (t : RatFunc ℂ) (ht : t^3=1) : ∃ c : ℂ, t = RatFunc.C c := by
    apply constOfAlg
    use X^3 - 1
    constructor
    · exact sub_ne_zero.mpr (by intro e; have := congrArg natDegree e; simp at this)
    · simp [ht]
  by_cases ha : a = 0
  · obtain ⟨v,hv⟩ := constCube b (by simpa [ha] using h)
    exact ⟨0,v,by simpa using ha,hv⟩
  by_cases hb : b = 0
  · obtain ⟨u,hu⟩ := constCube a (by simpa [hb] using h)
    exact ⟨u,0,hu,by simpa using hb⟩
  let A := a.num * b.denom
  let B := b.num * a.denom
  let D := a.denom * b.denom
  let m := algebraMap ℂ[X] (RatFunc ℂ)
  have mne {p : ℂ[X]} (hp : p ≠ 0) : m p ≠ 0 := by simpa [m] using (RatFunc.algebraMap_injective (K := ℂ)).ne hp
  have hD : D ≠ 0 := mul_ne_zero a.denom_ne_zero b.denom_ne_zero
  have ea : m A / m D = a := by
    rw [← RatFunc.num_div_denom a]
    dsimp [A, D]
    rw [map_mul, map_mul, mul_div_mul_right _ _ (mne b.denom_ne_zero)]
  have eb : m B / m D = b := by
    rw [← RatFunc.num_div_denom b]
    dsimp [B, D]
    rw [mul_comm a.denom b.denom, map_mul, map_mul, mul_div_mul_right _ _ (mne a.denom_ne_zero)]
  have ee : A^3 + B^3 = D^3 := by
    apply RatFunc.algebraMap_injective (K := ℂ)
    change m _ = m _
    rw [map_add, map_pow, map_pow, map_pow]
    rw [← ea, ← eb, div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero _ (mne hD)), one_mul] at h
    exact h
  obtain ⟨d,p,q,r, ⟨hAp,hBq,hDr⟩, ⟨hp,hq,hr⟩⟩ :=
    fermatLastTheoremWith'_polynomial (k:=ℂ) (n:=3) (by decide) (by norm_num)
      A B D (mul_ne_zero (RatFunc.num_ne_zero ha) b.denom_ne_zero)
      (mul_ne_zero (RatFunc.num_ne_zero hb) a.denom_ne_zero) hD ee
  obtain ⟨u, -, rfl⟩ := Polynomial.isUnit_iff.mp hp
  obtain ⟨v, -, rfl⟩ := Polynomial.isUnit_iff.mp hq
  obtain ⟨w, -, rfl⟩ := Polynomial.isUnit_iff.mp hr
  have hd : d ≠ 0 := by intro hed; exact hD (by rw [hDr, hed, mul_zero])
  refine ⟨u/w,v/w,?_ ,?_⟩
  · rw [← ea,hAp,hDr,map_mul,map_mul,mul_div_mul_right _ _ (mne hd)]
    simp [m, map_div₀]
  · rw [← eb,hBq,hDr,map_mul,map_mul,mul_div_mul_right _ _ (mne hd)]
    simp [m, map_div₀]

lemma noRat (a b : RatFunc ℂ) (ha : ∀ c : ℂ, a ≠ RatFunc.C c)
    (h : b^2 = a^3 + 2) : False := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (k:=ℂ) (-6) (n:=2) (by decide)
  obtain ⟨k,hk⟩ := IsAlgClosed.exists_pow_nat_eq (k:=ℂ) (6*s) (n:=3) (by decide)
  have hs0 : s ≠ 0 := by intro he; norm_num [he] at hs
  have hk0 : k ≠ 0 := by intro he; simp [he, hs0] at hk
  have ha0 : a ≠ 0 := by simpa using ha 0
  have hs' : (RatFunc.C s)^2 = (-6 : RatFunc ℂ) := by rw [← map_pow, hs, map_neg, map_ofNat]
  have hk' : (RatFunc.C k)^3 = 6 * RatFunc.C s := by rw [← map_pow, hk, map_mul, map_ofNat]
  have mne {x : ℂ} (hx : x ≠ 0) : RatFunc.C x ≠ 0 := by
    intro he
    have hh := congrArg RatFunc.num he
    simp [hx] at hh
  have hh : ((RatFunc.C s + b)/(RatFunc.C k*a))^3 + ((RatFunc.C s-b)/(RatFunc.C k*a))^3 = 1 := by
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero _ (mul_ne_zero (mne hk0) ha0)), one_mul]
    rw [mul_pow, hk']
    linear_combination 6 * RatFunc.C s * h + 2 * RatFunc.C s * hs'
  obtain ⟨u,v,hu,hv⟩ := fltRat _ _ hh
  have he : (RatFunc.C s + b)/(RatFunc.C k*a) + (RatFunc.C s-b)/(RatFunc.C k*a) = RatFunc.C (u+v) := by
    rw [hu, hv, map_add]
  rw [← add_div, div_eq_iff (mul_ne_zero (mne hk0) ha0)] at he
  have huv0 : u+v ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at he
    apply mne hs0
    linear_combination (1/2 : RatFunc ℂ)*he
  apply ha ((s+s)/((u+v)*k))
  rw [map_div₀, eq_div_iff (mne (mul_ne_zero huv0 hk0)), map_mul]
  calc
    _ = RatFunc.C (u+v)*(RatFunc.C k*a) := by ring
    _ = RatFunc.C s + b + (RatFunc.C s-b) := he.symm
    _ = RatFunc.C (s+s) := by rw [map_add]; ring

set_option maxHeartbeats 2000000 in
lemma notRational : ¬ OMA.S_mo_421791.IsRational (G ℂ) := by
  intro hr
  let I : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {G ℂ}
  let A := MvPolynomial (Fin 2) ℂ ⧸ I
  let K := FractionRing A
  let p : MvPolynomial (Fin 2) ℂ →+* K := (algebraMap A K).comp (Ideal.Quotient.mk I)
  let : Algebra ℂ K := (p.comp MvPolynomial.C).toAlgebra
  obtain ⟨e : K ≃ₐ[ℂ] RatFunc ℂ⟩ := hr
  have hprime : I.IsPrime := (Ideal.span_singleton_prime G_irr.ne_zero).mpr G_irr.prime
  have hd : IsDomain A := Ideal.Quotient.isDomain I
  let q := e.toRingHom.comp p
  let a := q (MvPolynomial.X 0)
  let w := q (MvPolynomial.X 1)
  have hG : q (G ℂ) = 0 := by
    have hin : G ℂ ∈ I := Ideal.subset_span (Set.mem_singleton _)
    change e (algebraMap A K (Ideal.Quotient.mk I (G ℂ))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hin, map_zero, map_zero]
  have hw : (a*w-3)^2 - 4*(a+w)+12 = 0 := by
    simpa only [G,map_add,map_mul,map_pow,map_sub,map_ofNat, a,w] using hG
  apply noRat (a-1) (1 + (3*a-w*a^2)/2)
  · intro c hc
    have hc' : a = RatFunc.C (c+1) := by rw [map_add,map_one]; linear_combination hc
    have hcc : RatFunc.C (c+1) = e (p (MvPolynomial.C (c+1))) := (e.commutes (c+1)).symm
    rw [hcc] at hc'
    have heq := e.injective hc'
    have heq' := (IsFractionRing.injective A K) heq
    have hab : MvPolynomial.X 0 - MvPolynomial.C (c+1) ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub]
      exact sub_eq_zero.mpr heq'
    have hz (x y : ℂ) (hy : MvPolynomial.eval ![x,y] (G ℂ) = 0) : x = c+1 := by
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hab
      have hh := congrArg (MvPolynomial.eval ![x,y]) ht
      simp [hy] at hh
      exact sub_eq_zero.mp hh
    have hz1 := hz 0 (21/4) (by rw [G_eval]; norm_num)
    have hz2 := hz (21/4) 0 (by rw [G_eval]; norm_num)
    have hn : (21/4:ℂ) ≠ 0 := by norm_num
    exact hn (hz2.trans hz1.symm)
  · linear_combination a^2/4 * hw

noncomputable def E0 : Affine ℚ := ⟨0,0,0,0,2⟩
noncomputable abbrev E (K : Type*) [Field K] [CharZero K] : Affine K := E0.baseChange K

lemma nons {K : Type*} [Field K] [CharZero K] {x y : K}
    (h : y ^ 2 = x ^ 3 + 2) : (E K).Nonsingular x y := by
  rw [Affine.nonsingular_iff]
  simp [E, E0, WeierstrassCurve.baseChange, WeierstrassCurve.map, Affine.equation_iff]
  constructor
  · linear_combination h
  · by_cases hx : x = 0
    · right
      intro hy
      have hy' : y = 0 := by linear_combination (1 / 2 : K) * hy
      simp [hx, hy'] at h
    · exact Or.inl hx

noncomputable def pt {K : Type*} [Field K] [CharZero K] {x y : K}
    (h : y ^ 2 = x ^ 3 + 2) : (E K).Point :=
  Affine.Point.some x y (nons h)

noncomputable def Q (K : Type*) [Field K] [CharZero K] : (E K).Point :=
  pt (x := -1) (y := 1) (by norm_num)

lemma pt_def {K : Type*} [Field K] [CharZero K] {x y : K} (h : (E K).Nonsingular x y) :
    y^2 = x^3 + 2 := by
  have hh := h.1
  rw [Affine.equation_iff] at hh
  simp [E, E0, WeierstrassCurve.baseChange, WeierstrassCurve.map] at hh
  linear_combination hh

lemma double {K : Type*} [Field K] [CharZero K] [DecidableEq K] {x y : K}
    (h : y ^ 2 = x ^ 3 + 2) (hy : y ≠ 0) :
    ∃ (y' : K) (h' : y' ^ 2 = ((3*x^2/(2*y))^2 - 2*x)^3 + 2),
      pt h + pt h = pt h' := by
  have hny : y ≠ -y := by
    intro hh
    apply hy
    linear_combination (1 / 2 : K) * hh
  have hny' : y ≠ (E K).negY x y := by
    simpa [E, E0, WeierstrassCurve.baseChange, WeierstrassCurve.map, Affine.negY] using hny
  have hs : (E K).slope x x y y = 3*x^2/(2*y) := by
    simp [Affine.slope, E, E0, WeierstrassCurve.baseChange, WeierstrassCurve.map, Affine.negY, hny, ← two_mul y]
  have hX : (E K).addX x x ((E K).slope x x y y) = (3*x^2/(2*y))^2 - 2*x := by
    rw [hs]; simp [E, E0, WeierstrassCurve.baseChange, WeierstrassCurve.map, Affine.addX]; ring
  have hd := Affine.Point.add_self_of_Y_ne (h₁ := nons h) hny'
  let x₀ := (E K).addX x x ((E K).slope x x y y)
  let y₀ := (E K).addY x x y ((E K).slope x x y y)
  have hh : (E K).Nonsingular x₀ y₀ := Affine.nonsingular_add (nons h) (nons h) (fun he => hny' he.2)
  have hx₀ : x₀ = (3*x^2/(2*y))^2 - 2*x := hX
  have he : pt h + pt h = pt (pt_def hh) := hd
  use y₀
  generalize (3*x^2/(2*y))^2 - 2*x = X at hx₀ ⊢
  subst X
  exact ⟨pt_def hh, he⟩

lemma padicStep {x y : ℚ} (h : y ^ 2 = x ^ 3 + 2) (hx : padicValRat 2 x < 0) :
    y ≠ 0 ∧ padicValRat 2 ((3*x^2/(2*y))^2 - 2*x) = padicValRat 2 x - 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have h₂ : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide)
  have h₃ : padicValRat 2 (3 : ℚ) = 0 := by
    change padicValRat 2 (↑(3:ℕ)) = 0
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by decide : ¬2 ∣ 3)]
    rfl
  have hlt : padicValRat 2 (x ^ 3) < padicValRat 2 2 := by rw [padicValRat.pow, h₂]; omega
  have hxy0 : x ^ 3 + 2 ≠ 0 := by
    intro he
    have he' : x ^ 3 = -2 := by linarith
    rw [he', padicValRat.neg] at hlt
    exact (lt_irrefl _ hlt)
  have hy0 : y ≠ 0 := by intro he; simp [he] at h; exact hxy0 h.symm
  have hyv : 2 * padicValRat 2 y = 3 * padicValRat 2 x := by
    have hv := padicValRat.add_eq_of_lt hxy0 (pow_ne_zero _ hx0) (by norm_num) hlt
    rw [← h, padicValRat.pow, padicValRat.pow] at hv
    simpa using hv
  let s := (3*x^2/(2*y))^2
  have hs : padicValRat 2 s = padicValRat 2 x - 2 := by
    dsimp [s]
    rw [padicValRat.pow, padicValRat.div (mul_ne_zero (by norm_num) (pow_ne_zero _ hx0)) (mul_ne_zero (by norm_num) hy0), padicValRat.mul (by norm_num) (pow_ne_zero _ hx0), padicValRat.mul (by norm_num) hy0, padicValRat.pow, h₂, h₃]
    omega
  have ht : padicValRat 2 (-(2*x)) = 1 + padicValRat 2 x := by
    rw [padicValRat.neg, padicValRat.mul (by norm_num) hx0, h₂]
  have hst : padicValRat 2 s < padicValRat 2 (-(2*x)) := by omega
  have hs0 : s ≠ 0 := pow_ne_zero _ (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hx0)) (mul_ne_zero (by norm_num) hy0))
  have hsum : s + -(2*x) ≠ 0 := by
    intro he
    have he' : s = 2*x := by linarith
    rw [he', padicValRat.neg] at hst
    exact lt_irrefl _ hst
  rw [sub_eq_add_neg]
  exact ⟨hy0, (padicValRat.add_eq_of_lt hsum hs0 (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hx0)) hst).trans hs⟩

lemma Qsteps (n : ℕ) : ∃ (x y : ℚ) (h : y^2 = x^3+2),
    (2^(n+1):ℕ) • Q ℚ = pt h ∧ padicValRat 2 x = -2 - 2*(n:ℤ) := by
  induction n with
  | zero =>
    have hh : (1:ℚ)^2 = (-1)^3 + 2 := by norm_num
    obtain ⟨y,h,e⟩ := double hh (by norm_num)
    simp only [show (2:ℕ)^(0+1) = 2 by decide, two_nsmul]
    refine ⟨_,y,h,e,?_⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    norm_num
    rw [show (17/4:ℚ) = 17*(2^2)⁻¹ by norm_num, padicValRat.mul (by norm_num) (by norm_num), padicValRat.inv, padicValRat.pow]
    have h₂ : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide)
    have h17 : padicValRat 2 (17 : ℚ) = 0 := by
      change padicValRat 2 (↑(17:ℕ)) = 0
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by decide : ¬2 ∣ 17)]
      rfl
    norm_num [h17,h₂]
  | succ n ih =>
    obtain ⟨x,y,h,e,hv⟩ := ih
    have hn := padicStep h (by omega)
    obtain ⟨y',h',e'⟩ := double h hn.1
    refine ⟨_,y',h',?_,by rw [hn.2,hv]; omega⟩
    calc
      _ = (2:ℕ) • (((2:ℕ)^(n+1)) • Q ℚ) := by rw [← mul_nsmul]; congr 1
      _ = pt h' := by rw [e,two_nsmul,e']

lemma Qinf (n : ℕ) (hn : n ≠ 0) : n • Q ℚ ≠ 0 := by
  intro hz
  let f : ℕ → Fin n := fun i => ⟨2^(i+1) % n,Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have he' := congrArg (fun k : Fin n => k.val • Q ℚ) he
  change (2^(i+1) % n) • Q ℚ = (2^(j+1) % n) • Q ℚ at he'
  have simpMod (k : ℕ) : (k % n) • Q ℚ = k • Q ℚ := by
    conv_rhs => rw [← Nat.mod_add_div k n, add_nsmul, mul_nsmul, hz, nsmul_zero, add_zero]
  simp only [simpMod] at he'
  obtain ⟨x,y,hx,ex,hvx⟩ := Qsteps i
  obtain ⟨w,z,hw,ew,hvw⟩ := Qsteps j
  rw [ex,ew,pt,pt] at he'
  injection he' with hh
  subst w
  omega

noncomputable def act {K M : Type*} [Field K] [Field M] [CharZero K] [CharZero M]
    [DecidableEq K] [DecidableEq M] (f : K →ₐ[ℚ] M) : (E K).Point →+ (E M).Point :=
  Affine.Point.map (W' := E0) f

lemma act_Q {K M : Type*} [Field K] [Field M] [CharZero K] [CharZero M]
    [DecidableEq K] [DecidableEq M] (f : K →ₐ[ℚ] M) : act f (Q K) = Q M := by
  change Affine.Point.some (f (-1)) (f 1) _ = Affine.Point.some (-1) 1 _
  simp only [map_neg, map_one]

noncomputable def xp {K : Type*} [Field K] [CharZero K] (p : (E K).Point) : Option K :=
  match p with
  | .zero => none
  | .some x _ _ => some x

lemma xp_eq {K : Type*} [Field K] [CharZero K] (p q : (E K).Point) (h : xp p = xp q) :
    p = q ∨ p = -q := by
  cases p <;> cases q
  · exact Or.inl rfl
  · cases h
  · cases h
  · exact Affine.Point.X_eq_iff.mp (Option.some.inj h)

lemma xp_act {K M : Type*} [Field K] [Field M] [CharZero K] [CharZero M]
    [DecidableEq K] [DecidableEq M] (f : K →ₐ[ℚ] M) (p : (E K).Point) :
    xp (act f p) = (xp p).map f := by cases p <;> rfl

lemma addQ {K : Type*} [Field K] [CharZero K] [DecidableEq K] {x w : K}
    (h : (x*w-3)^2 - 4*(x+w) + 12 = 0) (hx : x ≠ 0) :
    ∃ (h' : (1+(3*x-w*x^2)/2)^2 = (x-1)^3 + 2), xp (pt h' + Q K) = some (w-1) := by
  have h' : (1+(3*x-w*x^2)/2)^2 = (x-1)^3 + 2 := by
    linear_combination x^2 / 4 * h
  refine ⟨h', ?_⟩
  have hX : x - 1 ≠ (-1 : K) := by intro he; apply hx; linear_combination he
  rw [pt, Q, pt, Affine.Point.add_of_X_ne hX]
  change some ((E K).addX _ _ _) = some _
  congr 1
  have hs : (E K).slope (x-1) (-1) (1+(3*x-w*x^2)/2) 1 = (3-w*x)/2 := by
    simp [Affine.slope, hX]
    field_simp
  rw [hs]
  simp [E, E0, WeierstrassCurve.baseChange, WeierstrassCurve.map, Affine.addX]
  linear_combination (1 / 4 : K) * h

noncomputable abbrev L := ↥(algebraicClosure ℚ ℂ)

lemma wantsGalois : IsGalois ℚ L := by
  have : IsAlgClosure ℚ L := algebraicClosure.isAlgClosure ℚ ℂ
  infer_instance

set_option maxHeartbeats 2000000 in
lemma fieldmem (z w : L) (h : ∀ σ : L ≃ₐ[ℚ] L, σ z = z → σ w = w) :
    (w : ℂ) ∈ IntermediateField.adjoin (⊥ : IntermediateField ℚ ℂ) ({(z : ℂ)} : Set ℂ) := by
  let S := IntermediateField.adjoin ℚ ({z} : Set L)
  have : IsGalois ℚ L := wantsGalois
  have hw : w ∈ S := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup S]
    intro σ
    exact h σ.val (σ.property ⟨z, IntermediateField.subset_adjoin _ _ (Set.mem_singleton z)⟩)
  let V : L →ₐ[ℚ] ℂ := { toRingHom := (algebraicClosure ℚ ℂ).toSubfield.subtype, commutes' := fun r => by simp }
  have hh : (w : ℂ) ∈ S.map V := ⟨w, hw, rfl⟩
  rw [show S = IntermediateField.adjoin ℚ ({z}:Set L) from rfl, IntermediateField.adjoin_map, Set.image_singleton] at hh
  exact (show IntermediateField.adjoin ℚ ({(z:ℂ)} : Set ℂ) ≤
    (IntermediateField.adjoin (⊥ : IntermediateField ℚ ℂ) ({(z:ℂ)} : Set ℂ)).restrictScalars ℚ from
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)))) hh

lemma fieldfinite (x : L) : (Set.range fun σ : L ≃ₐ[ℚ] L => σ x).Finite := by
  have : Algebra.IsAlgebraic ℚ L := (show IsAlgClosure ℚ L from algebraicClosure.isAlgClosure ℚ ℂ).isAlgebraic
  have : IsAlgClosed L := (show IsAlgClosure ℚ L from algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have he := Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) L x
  have hs : (Set.range fun σ : L →ₐ[ℚ] L => σ x).Finite := by
    rw [he]; exact Multiset.finite_toSet _
  exact hs.subset (by rintro _ ⟨σ,rfl⟩; exact ⟨σ.toAlgHom,rfl⟩)

lemma act_mul [DecidableEq L] (s t : L ≃ₐ[ℚ] L) (p : (E L).Point) :
    act (s*t).toAlgHom p = act s.toAlgHom (act t.toAlgHom p) := by cases p <;> rfl

lemma zero_of_repeat {A : Type*} [AddCommGroup A] (B : A) {m n : ℕ}
    (hne : m ≠ n) (e : m • B = n • B) : ∃ k : ℕ, k ≠ 0 ∧ k • B = 0 := by
  wlog hm : m ≤ n generalizing m n
  · exact this hne.symm e.symm (by omega)
  have hd : n - m ≠ 0 := by omega
  have hh : (n-m) • B + m • B = 0 + m • B := by
    rw [← add_nsmul, Nat.sub_add_cancel hm, zero_add, e]
  exact ⟨_,hd,add_right_cancel hh⟩

lemma orbit [DecidableEq L] {x y : L} (hp : (E L).Nonsingular x y) (B : (E L).Point)
    (s t : L ≃ₐ[ℚ] L) (hsQ : act s.toAlgHom B = B) (htQ : act t.toAlgHom B = B)
    (hsP : act s.toAlgHom (.some x y hp) = -(.some x y hp))
    (htP : act t.toAlgHom (.some x y hp) = -(.some x y hp) - 2 • B) :
    ∃ n : ℕ, n ≠ 0 ∧ n • B = 0 := by
  let P := Affine.Point.some x y hp
  have hst : act (s*t).toAlgHom P = P - 2 • B := by
    rw [act_mul, htP, map_sub, map_neg, map_nsmul, hsP, hsQ, neg_neg]
  have hq : act (s*t).toAlgHom B = B := by rw [act_mul, htQ, hsQ]
  have hpow (n : ℕ) : act ((s*t)^n).toAlgHom P = P - (2*n) • B := by
    induction n with
    | zero => simp; rfl
    | succ n ih =>
      rw [pow_succ', act_mul, ih, map_sub, map_nsmul, hst, hq, Nat.mul_succ, add_nsmul]
      abel
  let tx := Set.range fun σ : L ≃ₐ[ℚ] L => σ x
  let ty := Set.range fun σ : L ≃ₐ[ℚ] L => σ y
  have : Finite tx := (fieldfinite x).to_subtype
  have : Finite ty := (fieldfinite y).to_subtype
  let fn : ℕ → tx × ty := fun n => (⟨_, ⟨(s*t)^n,rfl⟩⟩,⟨_, ⟨(s*t)^n,rfl⟩⟩)
  obtain ⟨m,n,hmn,he⟩ := Finite.exists_ne_map_eq_of_infinite fn
  have ex := congrArg (fun k : tx × ty => k.1.val) he
  have ey := congrArg (fun k : tx × ty => k.2.val) he
  change ((s*t)^m) x = ((s*t)^n) x at ex
  change ((s*t)^m) y = ((s*t)^n) y at ey
  have e : act ((s*t)^m).toAlgHom P = act ((s*t)^n).toAlgHom P := by
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    exact Affine.Point.some.injEq .. |>.mpr ⟨ex,ey⟩
  rw [hpow, hpow] at e
  exact zero_of_repeat B (by omega : 2*m ≠ 2*n) (sub_right_inj.mp e)

lemma QinfL [DecidableEq L] (n : ℕ) (hn : n ≠ 0) : n • Q L ≠ 0 := by
  intro he
  let f : ℚ →ₐ[ℚ] L := { toRingHom := Rat.castHom L, commutes' := fun r => by simp }
  have ee : Function.Injective (act f) := Affine.Point.map_injective _
  have hQ : act f (Q ℚ) = Q L := act_Q f
  apply Qinf n hn
  apply ee
  rw [map_nsmul, hQ, he, map_zero]

set_option maxHeartbeats 4000000 in
lemma G_fields (z w : ℂ) (h : MvPolynomial.eval ![z,w] (G ℂ) = 0)
    (hz : IsAlgebraic ℚ z) (hw : IsAlgebraic ℚ w) :
    z ∈ IntermediateField.adjoin (⊥ : IntermediateField ℚ ℂ) ({w} : Set ℂ) ∨
    w ∈ IntermediateField.adjoin (⊥ : IntermediateField ℚ ℂ) ({z} : Set ℂ) := by
  classical
  by_cases h0 : z = 0
  · exact Or.inl (h0 ▸ zero_mem _)
  let x : L := ⟨z, mem_algebraicClosure_iff.mpr hz⟩
  let v : L := ⟨w, mem_algebraicClosure_iff.mpr hw⟩
  have hh : (x*v-3)^2 - 4*(x+v) + 12 = 0 := by
    let m : L →+* ℂ := (algebraicClosure ℚ ℂ).toSubfield.subtype
    apply m.injective
    simp only [map_pow,map_sub,map_mul,map_add,map_ofNat,map_zero]
    rw [G_eval] at h
    exact h
  have hx : x ≠ 0 := fun he => h0 (congrArg Subtype.val he)
  obtain ⟨hP,hV⟩ := addQ hh hx
  let P := pt hP
  have hxP : xp P = some (x-1) := rfl
  have hvP : xp (P+Q L) = some (v-1) := hV
  by_contra! hn
  obtain ⟨s,hs,hs'⟩ : ∃ σ : L ≃ₐ[ℚ] L, σ x = x ∧ σ v ≠ v := by
    by_contra! he
    exact hn.2 (fieldmem x v he)
  obtain ⟨t,ht,ht'⟩ : ∃ σ : L ≃ₐ[ℚ] L, σ v = v ∧ σ x ≠ x := by
    by_contra! he
    exact hn.1 (fieldmem v x he)
  have hsx : xp (act s.toAlgHom P) = xp P := by
    rw [xp_act, hxP]
    change some (s (x-1)) = some (x-1)
    rw [map_sub, map_one, hs]
  have htV : xp (act t.toAlgHom (P+Q L)) = xp (P+Q L) := by
    rw [xp_act, hvP]
    change some (t (v-1)) = some (v-1)
    rw [map_sub, map_one, ht]
  have hsP : act s.toAlgHom P = -P := by
    rcases xp_eq _ _ hsx with he | he
    · exfalso
      apply hs'
      have hh' : xp (act s.toAlgHom (P+Q L)) = xp (P+Q L) := by rw [map_add, he, act_Q]
      rw [xp_act, hvP] at hh'
      have hsub : s (v-1) = v-1 := Option.some.inj hh'
      simpa using hsub
    · exact he
  have htP : act t.toAlgHom P = -P - 2 • Q L := by
    rcases xp_eq _ _ htV with he | he
    · exfalso
      apply ht'
      rw [map_add, act_Q] at he
      have he' := add_right_cancel he
      have hh' := congrArg xp he'
      rw [xp_act, hxP] at hh'
      have hsub : t (x-1) = x-1 := Option.some.inj hh'
      simpa using hsub
    · rw [map_add, act_Q] at he
      apply eq_sub_iff_add_eq.mpr
      rw [two_nsmul, ← add_assoc, he]
      abel
  obtain ⟨n,hn,hz⟩ := orbit (nons hP) (Q L) s t (act_Q _) (act_Q _) hsP htP
  exact QinfL n hn hz

end OMA.Aux421791

open OMA.Aux421791 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421791.main) := by
  intro h
  let F : IntermediateField ℚ ℂ := ⊥
  have hf : FiniteDimensional ℚ F := by
    apply Module.Finite.of_surjective (Algebra.linearMap ℚ F)
    intro a
    obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp a.property
    exact ⟨c, Subtype.ext hc⟩
  have hn : NumberField F := {to_charZero := inferInstance, to_finiteDimensional := hf}
  have he : MvPolynomial.map (algebraMap F ℂ) (G F) = G ℂ := by simp [G, map_ofNat]
  have hc := @h F hn (G F)
  dsimp only at hc
  rw [he] at hc
  exact notRational (hc G_irr G_fields)
