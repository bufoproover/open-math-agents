import OMAStatements.S_mo_107828

namespace Mo107828
open IntermediateField

def rep (K : IntermediateField ℚ ℂ) : Submonoid ℕ where
  carrier := {m | ∃ z : K, (z : ℂ) * star (z : ℂ) = (m : ℂ)}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a*b, ?_⟩
    push_cast
    rw [star_mul, ← ha, ← hb]; ring

lemma odd_suffices {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (ho : Odd (orderOf (q : ZMod p))) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) : q ∈ rep ℚ⟮ζ⟯ := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨d, hd⟩ := ho
  let F := GaloisField q (2*d+1)
  letI : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = q^(2*d+1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card q _ (by omega)
  have hcon : (q : ZMod p)^(2*d+1) = 1 := hd ▸ pow_orderOf_eq_one _
  have hdvd : p ∣ Fintype.card F - 1 := by
    rw [hcard, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hq.pos), Nat.cast_one, Nat.cast_pow, hcon, sub_self]
  obtain ⟨χ,hχ⟩ := MulChar.exists_mulChar_orderOf F hdvd hζ
  have hχ₁ : χ ≠ 1 := by rintro rfl; simpa [eq_comm, hp.ne_one] using hχ
  have hχ₂ : χ * χ ≠ 1 := by
    intro he
    have := orderOf_dvd_of_pow_eq_one (show χ ^ 2 = 1 by simpa [pow_two] using he)
    rw [hχ] at this
    have := Nat.le_of_dvd (by decide : 0 < 2) this
    have := hp.two_le
    omega
  have hpow : χ ^ p = 1 := hχ ▸ pow_orderOf_eq_one _
  let J := jacobiSum χ χ
  have hJ : J ∈ ℚ⟮ζ⟯ := by
    have hl : Algebra.adjoin ℤ {ζ} ≤ (ℚ⟮ζ⟯.toSubalgebra.restrictScalars ℤ) := Algebra.adjoin_le (IntermediateField.subset_adjoin ℚ {ζ})
    exact hl (jacobiSum_mem_algebraAdjoin_of_pow_eq_one hpow hpow hζ)
  have hc : ∀ a : F, (χ⁻¹) a = star (χ a) := by
    intro a
    by_cases ha : a = 0
    · simp [ha, MulChar.map_zero]
    obtain ⟨j,-,hj⟩ := MulChar.exists_apply_eq_pow hpow hζ ha
    rw [MulChar.inv_apply_eq_inv', hj, star_pow, ← inv_pow, Complex.inv_eq_conj (hζ.norm'_eq_one hp.ne_zero)]
    rfl
  have hstar : star J = jacobiSum χ⁻¹ χ⁻¹ := by simp [J, jacobiSum, hc, star_sum]
  have hh := jacobiSum_mul_jacobiSum_inv (F := F) (F' := ℂ) (by simp [F, ringChar.eq F q, Ne.symm hq.ne_zero]) hχ₁ hχ₁ hχ₂
  refine ⟨(⟨J,hJ⟩ : ℚ⟮ζ⟯) / (q : ℚ⟮ζ⟯)^d, ?_⟩
  change (J / (q : ℂ)^d) * star (J / (q : ℂ)^d) = _
  rw [star_div₀, star_pow, star_natCast, div_mul_div_comm, hstar, hh, hcard]
  push_cast
  field_simp [show (q : ℂ) ≠ 0 by exact_mod_cast hq.ne_zero]
  ring

lemma prod_rep {K : IntermediateField ℚ ℂ} {p : ℕ} {m : ℤ} (hm : 0 < m) (hnp : ¬ (p : ℤ) ∣ m) (he : ∀ q : ℕ, q.Prime → q ≠ p → Even (orderOf (q : ZMod p)) → Even (padicValInt q m)) (ho : ∀ q : ℕ, q.Prime → Odd (orderOf (q : ZMod p)) → q ∈ rep K) : ∃ z : K, (z : ℂ) * star (z : ℂ) = (m : ℂ) := by
  have h0 : m.natAbs ≠ 0 := by simp [hm.ne']
  have hh : m.natAbs ∈ rep K := by
    rw [← Nat.prod_factorization_pow_eq_self h0]
    apply Submonoid.prod_mem
    intro q hq
    obtain ⟨hpr,hd,-⟩ := Nat.mem_primeFactors.mp hq
    by_cases h : Even (orderOf (q : ZMod p))
    · have hne : q ≠ p := by rintro rfl; apply hnp; rw [←Int.natAbs_of_nonneg hm.le]; exact_mod_cast hd
      obtain ⟨a,ha⟩ := he q hpr hne h
      change padicValNat q m.natAbs = a + a at ha
      rw [← Nat.factorization_def _ hpr, ha] at *
      exact ⟨(q : K)^a, by simp [pow_add]⟩
    · exact (rep K).pow_mem (ho q hpr (Nat.not_even_iff_odd.mp h)) _
  obtain ⟨z,hz⟩ := hh
  refine ⟨z,hz.trans ?_⟩
  simpa only [Int.cast_natCast] using congrArg (fun i : ℤ => (i : ℂ)) (Int.natAbs_of_nonneg hm.le)

section
open IsCyclotomicExtension.Rat IsDedekindDomain NumberField HeightOneSpectrum WithZero
open scoped Pointwise

lemma val_stable {K : Type*} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) (s : Gal(K/ℚ)) (hs : s • w.asIdeal = w.asIdeal) (x : K) : w.valuation K (s x) = w.valuation K x := by
  have hi (a : 𝓞 K) : w.intValuation (s • a) = w.intValuation a := by
    by_cases ha : a = 0
    · simp [ha]
    have hb : s • a ≠ 0 := by intro h; apply ha; simpa using congrArg (s⁻¹ • ·) h
    have H (n : ℕ) : s • a ∈ w.asIdeal ^ n ↔ a ∈ w.asIdeal ^ n := by
      conv_lhs => rw [← hs, ← smul_pow']
      exact Ideal.smul_mem_pointwise_smul_iff
    simp_rw [← intValuation_le_pow_iff_mem, intValuation_eq_exp_neg_multiplicity w hb, intValuation_eq_exp_neg_multiplicity w ha, WithZero.exp_le_exp] at H
    rw [intValuation_eq_exp_neg_multiplicity w hb, intValuation_eq_exp_neg_multiplicity w ha]
    congr 3
    apply le_antisymm <;> first | simpa using (H _).mp (by rfl) | simpa using (H _).mpr (by rfl)
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  rw [map_div₀, map_div₀, map_div₀]
  congr 1 <;> change w.valuation K (algebraMap (𝓞 K) K (s • _)) = _ <;> simpa only [valuation_of_algebraMap] using hi _

lemma int_val_eq {q : ℕ} [Fact q.Prime] (v : HeightOneSpectrum ℤ) (hv : v.asIdeal = Ideal.span {(q : ℤ)}) {m : ℤ} (hm : m ≠ 0) : v.intValuation m = WithZero.exp (-(padicValInt q m : ℤ)) := by
  have H (n : ℕ) := intValuation_le_pow_iff_mem v m n
  simp_rw [intValuation_eq_exp_neg_multiplicity v hm, WithZero.exp_le_exp, hv, Ideal.span_singleton_pow, Ideal.mem_span_singleton, padicValInt_dvd_iff] at H
  rw [intValuation_eq_exp_neg_multiplicity v hm,hv]
  congr 3
  apply le_antisymm <;> first | simpa [hm] using (H _).mp (by rfl) | simpa using (H _).mpr (Or.inr le_rfl)

lemma invol {p : ℕ} [Fact p.Prime] {a : (ZMod p)ˣ} (ha : orderOf a = 2) : a = -1 := by
  have h : (a : ZMod p)^2 = 1 := congrArg Units.val (show a^2 = 1 from ha ▸ pow_orderOf_eq_one a)
  rcases sq_eq_one_iff.mp h with h | h
  · have he : a = 1 := Units.ext h
    simp [he] at ha
  · exact Units.ext h

lemma invol_mem {p : ℕ} [Fact p.Prime] {a b : (ZMod p)ˣ} (ha : orderOf a = 2) (hb : Even (orderOf b)) : a ∈ Subgroup.zpowers b := by
  obtain ⟨d,hd⟩ := hb
  have hpos := orderOf_pos b
  have hpow : (b ^ d)^2 = 1 := by rw [← pow_mul, show d*2 = orderOf b by omega, pow_orderOf_eq_one]
  have hne : b ^ d ≠ 1 := by
    intro he
    have h := orderOf_dvd_of_pow_eq_one he
    have := Nat.le_of_dvd (by omega : d > 0) h
    omega
  have htwo : orderOf (b^d) = 2 := by
    have := orderOf_dvd_of_pow_eq_one hpow
    rcases (Nat.dvd_prime Nat.prime_two).mp this with h | h
    · exact (hne (orderOf_eq_one_iff.mp h)).elim
    · exact h
  rw [invol ha, ← invol htwo]
  exact Subgroup.npow_mem_zpowers b d

lemma necessity {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] (s : Gal(K/ℚ)) (hs : orderOf s = 2) (hne : q ≠ p) (he : Even (orderOf (q : ZMod p))) {m : ℤ} (hm : m ≠ 0) (x : K) (hx : x * s x = m) : Even (padicValInt q m) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  let I := Ideal.span {(q : ℤ)}
  have hI : I ≠ ⊥ := by simpa [I, Ideal.span_singleton_eq_bot] using hq.ne_zero
  haveI : I.IsMaximal := Ideal.IsPrime.isMaximal ((Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hq)) hI
  obtain ⟨P,hP,hPI⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) I
  let v : HeightOneSpectrum ℤ := ⟨I, inferInstance, hI⟩
  let w : HeightOneSpectrum (𝓞 K) := ⟨P, inferInstance, Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩
  haveI : w.asIdeal.LiesOver v.asIdeal := hPI
  have hcop := (Nat.coprime_primes hq hp).mpr hne
  have hmem : (galEquivZMod p K) s ∈ Subgroup.zpowers (ZMod.unitOfCoprime q hcop) := by
    apply invol_mem
    · rw [MulEquiv.orderOf_eq,hs]
    · rw [← orderOf_units]; exact he
  rw [← galEquivZMod_stabilizer p K q P hcop] at hmem
  obtain ⟨u,hu,hue⟩ := hmem
  have := (galEquivZMod p K).injective hue
  subst u
  have eqv := val_stable w s hu x
  have hram := ramificationIdx_eq_of_not_dvd (m := p) q K P (by simpa [Nat.prime_dvd_prime_iff_eq hq hp] using hne)
  have eqm := intValuation_liesOver v w m
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ v.ne_bot, hram, pow_one, int_val_eq (q := q) v rfl hm] at eqm
  have H := congrArg (w.valuation K) hx
  rw [map_mul, eqv, ← map_intCast (algebraMap (𝓞 K) K), valuation_of_algebraMap] at H
  change _ = w.intValuation (algebraMap ℤ _ m) at H
  rw [← eqm] at H
  have hn : x ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hx
    exact hm (by exact_mod_cast hx.symm)
  have hlog := congrArg WithZero.log H
  rw [WithZero.log_exp, WithZero.log_mul (by simp [hn]) (by simp [hn])] at hlog
  exact ⟨(-(w.valuation K x).log).toNat, by omega⟩
end

lemma ratio {K : IntermediateField ℚ ℂ} {m : ℤ} (hm : m ≠ 0) {z₀ : K} (h₀ : (z₀ : ℂ) * star (z₀ : ℂ) = m) (z : K) : (z : ℂ) * star (z : ℂ) = m ↔ ∃ (u : K) (ε : ℤ), u ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧ (z : ℂ) = (ε : ℂ) * (z₀ : ℂ) * (u : ℂ) / star (u : ℂ) := by
  have h₀' : (z₀ : ℂ) ≠ 0 := by intro hz; rw [hz,zero_mul] at h₀; exact hm (by exact_mod_cast h₀.symm)
  constructor
  · intro hz
    let t := z / z₀
    have he : (t : ℂ) * star (t : ℂ) = 1 := by
      change ((z : ℂ) / z₀) * star ((z : ℂ) / z₀) = _
      rw [star_div₀, div_mul_div_comm, h₀, hz, div_self (by exact_mod_cast hm)]
    have hz' : (z : ℂ) = (z₀ : ℂ) * (t : ℂ) := by change _ = _ * (_ / _); field_simp
    by_cases ht : 1 + t = 0
    · refine ⟨1,-1,one_ne_zero,Or.inr rfl,?_⟩
      have h : (1 : ℂ) + (t : ℂ) = 0 := by exact_mod_cast ht
      simp [hz']; linear_combination (z₀ : ℂ) * h
    · refine ⟨1+t,1,ht,Or.inl rfl, ?_⟩
      have hn : (1 : ℂ) + (t : ℂ) ≠ 0 := by exact_mod_cast ht
      push_cast
      apply (eq_div_iff ((map_ne_zero (starRingEnd ℂ)).2 hn)).2
      rw [hz',map_add,map_one]
      change (t : ℂ) * (starRingEnd ℂ) (t : ℂ) = 1 at he
      linear_combination (z₀ : ℂ) * he
  · rintro ⟨u,ε,hu,hε,hz⟩
    have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu
    have hsu := (map_ne_zero (starRingEnd ℂ)).2 hu'
    change (z₀ : ℂ) * (starRingEnd ℂ) (z₀ : ℂ) = _ at h₀
    rcases hε with rfl | rfl <;> rw [hz,←h₀] <;> simp [star_div₀, star_mul] <;> field_simp [hsu] <;> ring

lemma cn (x : ℂ) : x * star x = ((‖x‖^2 : ℝ) : ℂ) := by rw [Complex.sq_norm]; exact Complex.mul_conj _

lemma equal_odd {K : IntermediateField ℚ ℂ} [NumberField K] [IsGalois ℚ K] {p : ℕ} (hp : 2 < p) (σ s : Gal(K/ℚ)) (hσ : Subgroup.zpowers σ = ⊤) (hs : ∀ (τ : Gal(K/ℚ)) (x : K), (τ (s x) : ℂ) = star (τ x : ℂ)) (z : K) : (∀ r : ℕ, r ≤ p-2 → ‖(z : ℂ)‖ = ‖((σ^r) z : ℂ)‖) ↔ ∃ a : ℚ, (z : ℂ) * star (z : ℂ) = a := by
  let y := z * s z
  have H (τ : Gal(K/ℚ)) : (τ y : ℂ) = ((‖(τ z : ℂ)‖^2 : ℝ) : ℂ) := by rw [←cn, ←hs τ z]; exact congrArg Subtype.val (map_mul τ z (s z))
  have H1 : (y : ℂ) = (z : ℂ) * star (z : ℂ) := by simpa only [AlgEquiv.one_apply, ←cn] using H 1
  constructor
  · intro h
    have he : σ y = y := by
      apply Subtype.ext
      have ht := h 1 (by omega)
      rw [pow_one] at ht
      rw [H,H1,cn,ht]
    have hsub : Subgroup.zpowers σ ≤ MulAction.stabilizer Gal(K/ℚ) y := Subgroup.zpowers_le.mpr he
    rw [hσ] at hsub
    obtain ⟨a,ha⟩ := Algebra.IsInvariant.isInvariant (A := ℚ) (G := Gal(K/ℚ)) y (fun τ => hsub (show τ ∈ ⊤ from trivial))
    exact ⟨a, H1.symm.trans (congrArg Subtype.val ha.symm)⟩
  · rintro ⟨a,ha⟩ r -
    have hy : y = (a : K) := Subtype.ext (H1.trans ha)
    have eq := H (σ^r)
    rw [hy, map_ratCast] at eq
    rw [cn] at ha
    have hsq : ‖(z : ℂ)‖^2 = ‖((σ^r) z : ℂ)‖^2 := Complex.ofReal_injective (ha.trans eq)
    nlinarith [norm_nonneg (z : ℂ), norm_nonneg ((σ^r) z : ℂ)]
end Mo107828

open IntermediateField NumberField IsCyclotomicExtension.Rat Mo107828

theorem OMA.solution : type_of% @OMA.S_mo_107828.main := by
  intro k hk p hp ζ hζ K σ hσ m modulus fixedSquare
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsCyclotomicExtension {p} ℚ K := by
    haveI := hζ.adjoin_isCyclotomicExtension ℚ
    apply IsCyclotomicExtension.equiv {p} ℚ (Algebra.adjoin ℚ {ζ})
    have hi : IsIntegral ℚ ζ := (hζ.isIntegral hp.pos).tower_top
    exact Subalgebra.equivOfEq _ K.toSubalgebra (adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic).symm
  haveI : NumberField K := IsCyclotomicExtension.numberField {p} ℚ K
  haveI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  have hnp : ¬ (p : ℤ) ∣ m := by
    intro h
    have h1 : (p : ℤ) ∣ 1 := (dvd_add_right (dvd_mul_left (p : ℤ) k)).mp h
    exact hp.not_dvd_one (by exact_mod_cast h1)
  have hm : m ≠ 0 := by rintro h; exact hnp (h ▸ dvd_zero _)
  have allrat (h : p=2) (z : K) : ∃ a : ℚ, (z : ℂ) = a := by
    have hz := z.property
    change (z : ℂ) ∈ ℚ⟮ζ⟯ at hz
    have hb : ℚ⟮ζ⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr (by rw [(h ▸ hζ : IsPrimitiveRoot ζ 2).eq_neg_one_of_two_right]; exact neg_mem (one_mem _))
    rw [hb] at hz
    obtain ⟨a,ha⟩ := hz
    exact ⟨a,ha.symm⟩
  have conjdata (hp2 : p ≠ 2) : ∃ s : Gal(K/ℚ), orderOf s = 2 ∧ ∀ (τ : Gal(K/ℚ)) (x : K), (τ (s x) : ℂ) = star (τ x : ℂ) := by
    haveI : IsCMField K := isCMField K (S := {p}) ⟨p,rfl,by have := hp.two_le; omega⟩
    refine ⟨(IsCMField.complexConj K).restrictScalars ℚ, ?_,fun τ x => IsCMField.complexEmbedding_complexConj K (K.val.toRingHom.comp τ.toRingEquiv.toRingHom) x⟩
    exact (orderOf_injective (AlgEquiv.restrictScalarsHom ℚ) (AlgEquiv.restrictScalars_injective ℚ) _).trans (IsCMField.orderOf_complexConj K)
  have eqmod (z : K) : (∀ r : ℕ, r ≤ p-2 → modulus z 0 = modulus z r) ↔ ∃ a : ℚ, (z : ℂ) * star (z : ℂ) = a := by
    by_cases h : p=2
    · obtain ⟨a,ha⟩ := allrat h z
      constructor
      · intro _; exact ⟨a*a, by simp [ha]⟩
      · intro _ r hr
        rw [show r = 0 by omega]
    · obtain ⟨s,_,hs⟩ := conjdata h
      simpa only [modulus,pow_zero,AlgEquiv.one_apply] using equal_odd (by have := hp.two_le; omega : 2 < p) σ s hσ hs z
  have fs (z : K) : fixedSquare z ↔ (z : ℂ) * star (z : ℂ) = (m : ℂ) := by
    rw [cn]
    constructor
    · intro h
      have H := h 0 (Nat.zero_le _)
      simpa [modulus] using congrArg Complex.ofReal H
    · intro h r hr
      have h' : (z : ℂ) * star (z : ℂ) = ((m : ℚ) : ℂ) := by rw [cn,h]; norm_cast
      rw [← (eqmod z).mpr ⟨_,h'⟩ r hr]
      have hsq : ‖(z : ℂ)‖^2 = (m : ℝ) := Complex.ofReal_injective (by simpa only [Complex.ofReal_intCast] using h)
      simpa only [modulus,pow_zero,AlgEquiv.one_apply] using hsq
  refine ⟨eqmod, ?_, ?_⟩
  · simp_rw [fs]
    split_ifs with h
    · constructor
      · rintro ⟨z,hz⟩
        obtain ⟨a,ha⟩ := allrat h z
        refine Rat.isSquare_intCast_iff.mp ⟨a,?_⟩
        rw [ha] at hz
        exact_mod_cast (show (m : ℂ) = (a : ℂ) * a by simpa using hz.symm)
      · rintro ⟨a,ha⟩; exact ⟨(a : K),by simp [ha]⟩
    · constructor
      · rintro ⟨x,hx⟩
        obtain ⟨s,hs,hs'⟩ := conjdata h
        have he : x * s x = (m : K) := by
          apply Subtype.ext
          change (x : ℂ) * (s x : ℂ) = (m : ℂ)
          rw [show (s x : ℂ) = star (x : ℂ) from hs' 1 x,hx]
        have hsq : ‖(x : ℂ)‖^2 = (m : ℝ) := Complex.ofReal_injective (by simpa only [←cn,Complex.ofReal_intCast] using hx)
        have hnn : (0 : ℝ) ≤ m := hsq ▸ sq_nonneg _
        refine ⟨lt_of_le_of_ne (by exact_mod_cast hnn) hm.symm,?_⟩
        intro q hq hne hev
        haveI : Fact q.Prime := ⟨hq⟩
        exact necessity s hs hne hev hm x he
      · rintro ⟨hpos,hev⟩
        exact prod_rep hpos hnp hev (fun _ hq ho => odd_suffices hp h hq ho hζ)
  · intro z₀ h₀ z
    exact (fs z).trans (ratio hm ((fs z₀).mp h₀) z)