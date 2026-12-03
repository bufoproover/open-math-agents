import OMAStatements.S_mo_369684

namespace OMA.Mo369684
open Polynomial
noncomputable abbrev PS := PowerSeries ℚ
noncomputable abbrev LS := LaurentSeries ℚ
noncomputable def incl : PS →+* LS := algebraMap PS LS
lemma incl_inj : Function.Injective incl := IsFractionRing.injective PS LS
noncomputable def ee : PS := PowerSeries.exp ℚ
noncomputable def zp : Polynomial ℚ := X * (X + (1+1))
noncomputable def zz : PS := (zp : PS)
noncomputable def gens : Fin 2 → LS := ![incl zz, incl ee]
noncomputable def ff : IntermediateField ℚ LS := IntermediateField.adjoin ℚ (Set.range gens)
noncomputable abbrev ar := ff.toSubring.comap incl
noncomputable def z : ar := ⟨zz, IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩⟩
noncomputable def f : ar := ⟨ee, IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩⟩
noncomputable def red : ar →+* ℚ := PowerSeries.constantCoeff.comp ar.subtype
lemma zz_def : zz = PowerSeries.X * (PowerSeries.X + (1+1)) := by simp [zz, zp]
lemma zz_unit : IsUnit (PowerSeries.X + (1+1) : PS) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp only [map_add, PowerSeries.constantCoeff_X, map_one, zero_add]
  exact isUnit_iff_ne_zero.mpr (by norm_num)
lemma zz_ne : zz ≠ 0 := by
  rw [zz_def]
  exact mul_ne_zero PowerSeries.X_ne_zero zz_unit.ne_zero
lemma zz_order : zz.order = 1 := by
  rw [zz_def, PowerSeries.order_mul, PowerSeries.order_X, PowerSeries.order_zero_of_unit zz_unit, add_zero]
lemma red_z : red z = 0 := by change PowerSeries.constantCoeff zz = 0; simp [zz_def]
noncomputable def const : ℚ →+* ar := PowerSeries.C.codRestrict ar (fun c => by
  change incl (PowerSeries.C c) ∈ ff
  simp [incl, ← PowerSeries.algebraMap_eq])
noncomputable instance : Algebra ℚ ar := const.toAlgebra
lemma red_surj : Function.Surjective red := fun a => ⟨const a, PowerSeries.constantCoeff_C a⟩
lemma count_ar : Countable ar := by
  let alg : Algebra ℚ LS := inferInstance
  have : CharZero LS := ⟨fun m n h => Nat.cast_injective (show (m : ℚ) = n from
    (algebraMap ℚ LS).injective (by simpa only [map_natCast] using h))⟩
  let _ : Algebra ℚ LS := alg
  let F := Subfield.closure (Set.range gens)
  let G : @IntermediateField ℚ LS _ _ alg := {
    F with
    algebraMap_mem' := fun q => by
      change (algebraMap ℚ LS) q ∈ F
      have hr := DFunLike.congr_fun (RingHom.ext_rat (algebraMap ℚ LS) (Rat.castHom LS)) q
      rw [hr]
      change (q : LS) ∈ F
      have h : F.subtype (q : F) ∈ F := (q : F).2
      simpa only [map_ratCast] using h }
  have hle : ff ≤ G := IntermediateField.adjoin_le_iff.mpr Subfield.subset_closure
  have : Countable F := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max _).trans (max_le (Cardinal.mk_le_aleph0_iff.mpr (Set.finite_range gens).countable) le_rfl)
  exact Function.Injective.countable (f := fun a : ar => (⟨incl a.1, hle a.2⟩ : F))
    (fun a b h => Subtype.ext (incl_inj (congrArg (fun v : F => v.1) h)))
lemma ar_dvd (a : ar) (n : ℕ) (hd : zz ^ n ∣ a.1) : z ^ n ∣ a := by
  obtain ⟨c, hc⟩ := hd
  have hz : incl (zz ^ n) ≠ 0 := map_ne_zero_iff incl incl_inj |>.2 (pow_ne_zero _ zz_ne)
  have hc' : incl c = incl a.1 / incl (zz ^ n) := by
    apply (eq_div_iff hz).mpr
    rw [mul_comm, ← incl.map_mul, ← hc]
  exact ⟨⟨c, show incl c ∈ ff by rw [hc', map_pow]; exact ff.div_mem a.2 (ff.pow_mem z.2 n)⟩, Subtype.ext hc⟩
lemma red_eq_zero (a : ar) : red a = 0 ↔ z ∣ a := by
  constructor
  · intro ha
    have h := PowerSeries.X_dvd_iff.mpr (show PowerSeries.constantCoeff a.1 = 0 from ha)
    apply (pow_one z ▸ ar_dvd a 1 ?_)
    rw [pow_one, zz_def, mul_comm, IsUnit.mul_left_dvd zz_unit]
    exact h
  · rintro ⟨b, rfl⟩; rw [map_mul, red_z, zero_mul]
lemma ar_unit (a : ar) : IsUnit a ↔ red a ≠ 0 := by
  constructor
  · exact fun h => (h.map red).ne_zero
  · intro h
    obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.mk0 _ h)
    have hinv : incl (↑u⁻¹ : PS) = (incl a.1)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← incl.map_mul]
      exact (congrArg (fun w : PS => incl ((↑u⁻¹ : PS) * w)) hu.symm).trans (by simp)
    rw [isUnit_iff_exists_inv]
    exact ⟨⟨↑u⁻¹, show incl (↑u⁻¹ : PS) ∈ ff by rw [hinv]; exact ff.inv_mem a.2⟩,
      Subtype.ext ((congrArg (fun w : PS => w * ↑u⁻¹) hu.symm).trans (Units.mul_inv u))⟩
lemma ar_ker : RingHom.ker red = Ideal.span {z} := by ext a; exact (red_eq_zero a).trans Ideal.mem_span_singleton.symm
instance : IsDiscreteValuationRing ar := by
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  have hzne : z ≠ 0 := fun h => zz_ne (congrArg Subtype.val h)
  have : (Ideal.span ({z} : Set ar)).IsMaximal := ar_ker ▸ RingHom.ker_isMaximal_of_surjective red red_surj
  refine ⟨z, Ideal.irreducible_of_isMaximal_span_singleton hzne inferInstance, ?_⟩
  intro a ha
  let n := a.1.order.toNat
  have hneq : a.1 ≠ 0 := fun h => ha (Subtype.ext h)
  have hfin : (↑n : ℕ∞) = a.1.order := ENat.natCast_toNat ((PowerSeries.order_finite_iff_ne_zero.mpr hneq).ne)
  have hdiv : zz ^ n ∣ a.1 := by
    rw [zz_def, mul_pow, mul_comm, IsUnit.mul_left_dvd (zz_unit.pow n)]
    exact PowerSeries.X_pow_order_dvd
  obtain ⟨b, hb⟩ := ar_dvd a n hdiv
  have hbunit : IsUnit b := (ar_unit b).mpr (by
    intro hc
    obtain ⟨c,hc⟩ := (red_eq_zero b).mp hc
    have hr : a.1 = zz ^ (n+1) * c.1 := by
      have h := congrArg Subtype.val (hb.trans (congrArg (fun w : ar => z ^ n * w) hc))
      simpa [pow_succ, mul_assoc, z] using h
    have ht := congrArg PowerSeries.order hr
    rw [PowerSeries.order_mul, PowerSeries.order_pow, zz_order, nsmul_one, ← hfin] at ht
    have hle : (↑(n+1) : ℕ∞) ≤ ↑n := ht ▸ le_self_add
    exact (Nat.not_succ_le_self n) (by exact_mod_cast hle))
  obtain ⟨u, hu⟩ := hbunit
  exact ⟨n, ⟨u, hu ▸ hb.symm⟩⟩
lemma oddOrder (p q : PS) (h : p^2 = zz*q^2) : p=0 ∧ q=0 := by
  by_cases hp : p=0
  · refine ⟨hp, ?_⟩
    rw [hp, zero_pow (by decide), eq_comm, mul_eq_zero] at h
    by_contra hq
    exact pow_ne_zero 2 hq (h.resolve_left zz_ne)
  · have hq : q ≠ 0 := by intro he; simp [he, hp] at h
    have he := congrArg PowerSeries.order h
    rw [PowerSeries.order_mul, PowerSeries.order_pow, PowerSeries.order_pow, zz_order] at he
    have hpf := ENat.natCast_toNat ((PowerSeries.order_finite_iff_ne_zero.mpr hp).ne)
    have hqf := ENat.natCast_toNat ((PowerSeries.order_finite_iff_ne_zero.mpr hq).ne)
    rw [← hpf, ← hqf] at he
    simp only [two_nsmul] at he
    have he' : p.order.toNat + p.order.toNat = 1 + (q.order.toNat + q.order.toNat) := by exact_mod_cast he
    omega

lemma derivTerm (p : Polynomial ℚ) (i : ℕ) : PowerSeries.derivative ℚ ((p : PS) * ee ^ i) =
      ((Polynomial.derivative p + (i : ℚ) • p : Polynomial ℚ) : PS) * ee ^ i := by
  simp only [Derivation.leibniz, PowerSeries.derivative_coe, PowerSeries.derivative_pow,
    ee, PowerSeries.derivative_exp, Polynomial.coe_add, Polynomial.coe_smul, smul_eq_mul]
  by_cases hi : i = 0
  · simp [hi]
  · have hh : i - 1 + 1 = i := by omega
    rw [mul_assoc, ← pow_succ, hh]
    simp only [PowerSeries.smul_eq_C_mul, map_natCast]
    ring
lemma derivScalar {p : Polynomial ℚ} {q : ℚ} (hq : q ≠ 0)
    (h : Polynomial.derivative p = q • p) : p = 0 := by
  by_contra hp
  have hdeg := Polynomial.degree_derivative_lt hp
  rw [h, ← Polynomial.C_mul', Polynomial.degree_mul, Polynomial.degree_C hq, zero_add] at hdeg
  exact (lt_irrefl _) hdeg
lemma expRelation (n : ℕ) (p : ℕ → Polynomial ℚ)
    (hp : ∑ i ∈ Finset.range n, (p i : PS) * ee ^ i = 0) : ∀ i < n, p i = 0 := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    suffices h : ∀ d (p : ℕ → Polynomial ℚ), (p n).natDegree ≤ d →
        (∑ i ∈ Finset.range (n+1), (p i : PS) * ee ^ i = 0) → ∀ i < n+1, p i = 0 from h _ p le_rfl hp
    intro d
    induction d using Nat.strong_induction_on with
    | h d ihd =>
      intro p hdp hp
      let q : ℕ → Polynomial ℚ := fun i => Polynomial.derivative (p i) + ((i : ℚ) - n) • p i
      have qrel : ∑ i ∈ Finset.range (n+1), (q i : PS) * ee ^ i = 0 := by
        have h := congrArg (PowerSeries.derivative ℚ) hp
        rw [map_sum, map_zero] at h
        simp_rw [derivTerm] at h
        have hz := congrArg (fun b : PS => PowerSeries.C (n : ℚ) * b) hp
        simp only [Finset.mul_sum, mul_zero] at hz
        rw [← sub_eq_zero.mpr (h.trans hz.symm), ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        simp only [q, Polynomial.coe_add, sub_smul, Polynomial.coe_sub, Polynomial.coe_smul, PowerSeries.smul_eq_C_mul]
        ring
      have hqn : q n = Polynomial.derivative (p n) := by simp [q]
      have hqzero : ∀ i < n+1, q i = 0 := by
        by_cases hnz : q n = 0
        · have hh : ∑ i ∈ Finset.range n, (q i : PS) * ee ^ i = 0 := by
            simpa [Finset.sum_range_succ, hnz] using qrel
          intro i hi
          by_cases hni : i < n
          · exact ih q hh i hni
          · obtain rfl : i = n := by omega
            exact hnz
        · have hnd : (p n).natDegree ≠ 0 := by
            intro hdeg
            exact hnz (by rw [hqn, Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.derivative_C])
          have hlt : (q n).natDegree < d := (hqn ▸ Polynomial.natDegree_derivative_lt hnd).trans_le hdp
          exact ihd _ hlt q le_rfl qrel
      have hbelow : ∀ i < n, p i = 0 := by
        intro i hi
        have hqi := hqzero i (by omega)
        apply derivScalar (q := (n : ℚ) - i) (sub_ne_zero.mpr (by exact_mod_cast hi.ne.symm))
        dsimp [q] at hqi
        rwa [← sub_eq_zero, ← neg_sub (i : ℚ) n, neg_smul, sub_neg_eq_add]
      have hnzero : p n = 0 := by
        have hz : ∑ i ∈ Finset.range n, (p i : PS) * ee ^ i = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          simp [hbelow i (Finset.mem_range.mp hi)]
        rw [Finset.sum_range_succ, hz, zero_add] at hp
        have hee : ee ≠ 0 := (PowerSeries.isUnit_exp ℚ).ne_zero
        exact Polynomial.coe_injective ℚ (by simpa only [Polynomial.coe_zero] using (mul_eq_zero.mp hp).resolve_right (pow_ne_zero _ hee))
      intro i hi
      by_cases hlt : i < n
      · exact hbelow i hlt
      · simpa [show i = n by omega] using hnzero
noncomputable def pe : Polynomial (Polynomial ℚ) →+* PS := Polynomial.eval₂RingHom (algebraMap (Polynomial ℚ) PS) ee
lemma pe_inj : Function.Injective pe := by
  rw [RingHom.injective_iff_ker_eq_bot]
  apply le_antisymm _ bot_le
  intro p hp
  change p = 0
  change Polynomial.eval₂ (algebraMap (Polynomial ℚ) PS) ee p = 0 at hp
  rw [Polynomial.eval₂_eq_sum_range] at hp
  apply Polynomial.ext
  intro i
  by_cases hi : i < p.natDegree+1
  · rw [Polynomial.coeff_zero]
    exact expRelation _ p.coeff hp i hi
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega)]
noncomputable def reflPoly : Polynomial ℚ →+* Polynomial ℚ := Polynomial.compRingHom (-X - (1+1))
noncomputable def inPoly : Fin 2 → Polynomial (Polynomial ℚ) := ![C zp, X]
lemma pe_C (p : Polynomial ℚ) : pe (C p) = (p : PS) := Polynomial.eval₂_C _ _
lemma eval_comp (r : MvPolynomial (Fin 2) ℚ) : incl (pe (MvPolynomial.aeval inPoly r)) = MvPolynomial.aeval gens r := by
  have h : (incl.comp pe).comp (MvPolynomial.aeval (R := ℚ) inPoly).toRingHom = (MvPolynomial.aeval (R := ℚ) gens).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [pe_C, incl, ← PowerSeries.algebraMap_eq]
    · intro i
      fin_cases i <;> simp [inPoly, gens, pe, zz, show ∀ p : Polynomial ℚ, (algebraMap (Polynomial ℚ) PS) p = (p : PS) from fun _ => rfl]
  exact DFunLike.congr_fun h r
lemma X_notin : incl (PowerSeries.X : PS) ∉ ff := by
  intro h
  obtain ⟨r, s, hs⟩ := (IntermediateField.mem_adjoin_range_iff ℚ gens _).mp h
  have hq : incl (PowerSeries.X : PS) ≠ 0 := (map_ne_zero_iff incl incl_inj).2 PowerSeries.X_ne_zero
  have hden : MvPolynomial.aeval gens s ≠ 0 := by
    intro hz
    rw [hz, div_zero] at hs
    exact hq hs
  have hps : (PowerSeries.X : PS) * pe (MvPolynomial.aeval inPoly s) = pe (MvPolynomial.aeval inPoly r) := by
    apply incl_inj
    rw [map_mul, eval_comp, eval_comp]
    exact (eq_div_iff hden).mp hs
  have heq : C X * MvPolynomial.aeval inPoly s = MvPolynomial.aeval inPoly r := by
    apply pe_inj
    rw [map_mul, pe_C, Polynomial.coe_X]
    exact hps
  let m := Polynomial.mapRingHom reflPoly
  have hfix (r : MvPolynomial (Fin 2) ℚ) : m (MvPolynomial.aeval inPoly r) = MvPolynomial.aeval inPoly r := by
    have h : m.comp (MvPolynomial.aeval (R := ℚ) inPoly).toRingHom = (MvPolynomial.aeval (R := ℚ) inPoly).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [m, reflPoly]
      · intro i; fin_cases i <;> simp [m, inPoly, reflPoly, zp] <;> ring
    exact DFunLike.congr_fun h r
  have hrefl : C (-X - (1+1)) * MvPolynomial.aeval inPoly s = MvPolynomial.aeval inPoly r := by
    have h := congrArg m heq
    rw [map_mul, hfix, hfix] at h
    simpa [m, reflPoly] using h
  have hdiff : (C X - C (-X - (1+1))) * MvPolynomial.aeval inPoly s = 0 := by rw [sub_mul, heq, hrefl, sub_self]
  have hne : (C X - C (-X - (1+1)) : Polynomial (Polynomial ℚ)) ≠ 0 := by
    intro hh
    have hz : (X : Polynomial ℚ) = -X - (1+1) := Polynomial.C_injective (sub_eq_zero.mp hh)
    have hzz := congrArg (fun p : Polynomial ℚ => p.coeff 1) hz
    norm_num [Polynomial.coeff_sub, Polynomial.coeff_add] at hzz
  apply hden
  rw [← eval_comp, (mul_eq_zero.mp hdiff).resolve_left hne, map_zero, map_zero]
lemma rigid (D : ar → ar) (ha : ∀ x y, D (x+y) = D x + D y)
    (hm : ∀ x y, D (x*y) = x * D y + y * D x) : D z = 0 := by
  have hzero : D 0 = 0 := by simpa using ha 0 0
  have hone : D 1 = 0 := by simpa using hm 1 1
  let DD : ar →+ ar := {toFun := D, map_zero' := hzero, map_add' := ha}
  have hconst (c : ℚ) : D (const c) = 0 := by
    have hsc : const c = c • (1 : ar) := by rw [Algebra.smul_def, mul_one]; rfl
    rw [hsc]
    exact (map_rat_smul DD c (1 : ar)).trans (by change c • D 1 = 0; simp [hone])
  let diff : ar → PS := fun a => (D a).1 * PowerSeries.derivative ℚ zz - PowerSeries.derivative ℚ a.1 * (D z).1
  have hdiff (a : ar) : ∃ b : ar, diff a = zz * diff b := by
    let c := red a
    have hsub : red (a - const c) = 0 := by rw [map_sub, show red (const c) = c from PowerSeries.constantCoeff_C c, sub_self]
    obtain ⟨b,hb⟩ := (red_eq_zero _).mp hsub
    have he : a = const c + z*b := by rw [← hb]; abel
    refine ⟨b, ?_⟩
    unfold diff
    rw [he, ha, hm, hconst, zero_add]
    change (zz * (D b).1 + b.1 * (D z).1) * PowerSeries.derivative ℚ zz -
      PowerSeries.derivative ℚ (PowerSeries.C c + zz * b.1) * (D z).1 = _
    rw [map_add, PowerSeries.derivative_C, zero_add, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  have hd : ∀ (n : ℕ) (a : ar), (PowerSeries.X : PS) ^ n ∣ diff a := by
    intro n
    induction n with
    | zero => intro a; simp
    | succ n ih =>
      intro a
      obtain ⟨b,hb⟩ := hdiff a
      obtain ⟨v,hv⟩ := ih b
      refine ⟨(PowerSeries.X + (1+1)) * v, ?_⟩
      rw [hb, zz_def, hv, pow_succ]
      ring
  have h : diff f = 0 := by
    apply PowerSeries.ext
    intro n
    exact (PowerSeries.X_pow_dvd_iff.mp (hd (n+1) f)) n (by omega) |>.trans (by simp)
  have hrel : (D f).1 * PowerSeries.derivative ℚ zz = PowerSeries.exp ℚ * (D z).1 := by
    have hh := sub_eq_zero.mp h
    change (D f).1 * PowerSeries.derivative ℚ zz = PowerSeries.derivative ℚ (PowerSeries.exp ℚ) * (D z).1 at hh
    rwa [PowerSeries.derivative_exp] at hh
  by_contra hne
  have hnez : (D z).1 ≠ 0 := fun h => hne (Subtype.ext h)
  have hnef : (D f).1 ≠ 0 := by
    intro hh
    rw [hh, zero_mul] at hrel
    exact mul_ne_zero (PowerSeries.isUnit_exp ℚ).ne_zero hnez hrel.symm
  rw [zz_def, Derivation.leibniz, map_add, map_add, PowerSeries.derivative_X, Derivation.map_one_eq_zero, add_zero, add_zero] at hrel
  simp only [smul_eq_mul, mul_one] at hrel
  have hL := congrArg incl hrel
  simp only [map_mul, map_add, map_one] at hL
  have h2 : (2 : LS) ≠ 0 := by
    have hh := (map_ne_zero_iff (algebraMap ℚ LS) (algebraMap ℚ LS).injective).mpr (by norm_num : (2:ℚ) ≠ 0)
    simpa only [map_ofNat] using hh
  have hsolve : incl PowerSeries.X = (incl f.1 * incl (D z).1 / incl (D f).1 - 2) / 2 := by
    have hd : incl (D f).1 ≠ 0 := (map_ne_zero_iff incl incl_inj).2 hnef
    rw [eq_div_iff h2, eq_sub_iff_add_eq, eq_div_iff hd]
    change (incl PowerSeries.X * 2 + 2) * incl (D f).1 = incl (PowerSeries.exp ℚ) * incl (D z).1
    linear_combination hL
  apply X_notin
  rw [hsolve]
  have hh : (2 : LS) ∈ ff := by simpa only [one_add_one_eq_two] using ff.add_mem ff.one_mem ff.one_mem
  exact ff.div_mem (ff.sub_mem (ff.div_mem (ff.mul_mem f.2 (D z).2) (D f).2) hh) hh

lemma seriesUncountable : ¬ Countable PS := by
  intro h
  obtain ⟨g, hg⟩ := exists_surjective_nat PS
  obtain ⟨n, hn⟩ := hg (PowerSeries.mk fun n => PowerSeries.coeff n (g n) + 1)
  have he := congrArg (PowerSeries.coeff n) hn
  simp at he
lemma killsX {S : Type*} [CommRing S] [IsDomain S] [Countable S] (f : PS →+* S) : f PowerSeries.X = 0 := by
  by_contra hx
  apply seriesUncountable
  apply Function.Injective.countable (f := f)
  rw [RingHom.injective_iff_ker_eq_bot]
  apply le_antisymm _ bot_le
  intro g hg
  change g = 0
  by_contra hne
  have hu : IsUnit g.divXPowOrder := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    apply IsUnit.mk0
    exact mt PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.mp hne
  have hz : f g = 0 := hg
  rw [← PowerSeries.X_pow_order_mul_divXPowOrder (f := g), map_mul, map_pow] at hz
  exact (mul_ne_zero (pow_ne_zero _ hx) (hu.map f).ne_zero) hz
lemma restrictSurj {S : Type*} [CommRing S] [IsDomain S] [Countable S] [Algebra ℚ S]
    (f : MvPowerSeries (Fin 2) S →+* S) (hf : Function.Surjective f) : Function.Surjective (f.comp MvPowerSeries.C) := by
  intro a
  obtain ⟨b, rfl⟩ := hf a
  refine ⟨MvPowerSeries.constantCoeff b, ?_⟩
  let c := b - MvPowerSeries.C (MvPowerSeries.constantCoeff b)
  have hc : MvPowerSeries.constantCoeff c = 0 := by simp [c]
  let hsubst : MvPowerSeries.HasSubst (fun _ : Unit => c) := MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => hc)
  let sub : PS →ₐ[ℚ] MvPowerSeries (Fin 2) S := MvPowerSeries.substAlgHom hsubst
  have hs : sub PowerSeries.X = c := MvPowerSeries.substAlgHom_X hsubst ()
  have hkill := killsX (f.comp sub.toRingHom)
  change f (sub PowerSeries.X) = 0 at hkill
  rw [hs, show f c = f b - f (MvPowerSeries.C (MvPowerSeries.constantCoeff b)) by simp [c], sub_eq_zero] at hkill
  exact hkill.symm
lemma endPow {S : Type*} [CommRing S] (f : S →+* S) (n : ℕ) (x : S) : (f ^ (n+1)) x = f ((f^n) x) := by rw [pow_succ']; rfl
lemma injEnd {S : Type*} [CommRing S] [IsNoetherianRing S] (f : S →+* S) (hf : Function.Surjective f) : Function.Injective f := by
  have hmono : Monotone (fun n : ℕ => RingHom.ker (f ^ n)) := by
    apply monotone_nat_of_le_succ
    intro n x hx
    change (f ^ (n+1)) x = 0
    change (f ^ n) x = 0 at hx
    rw [endPow, hx, map_zero]
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition ⟨_, hmono⟩
  have heq : RingHom.ker (f ^ n) = RingHom.ker (f ^ (n+1)) := hn (n+1) (by omega)
  apply (RingHom.injective_iff_ker_eq_bot f).2
  apply le_antisymm _ bot_le
  intro x hx
  have hs : ∀ n : ℕ, Function.Surjective (f ^ n) := by
    intro n
    induction n with
    | zero => exact fun a => ⟨a, rfl⟩
    | succ n ih =>
      intro a
      obtain ⟨b, hb⟩ := hf a
      obtain ⟨c, hc⟩ := ih b
      exact ⟨c, by rw [endPow, hc, hb]⟩
  obtain ⟨y, hy⟩ := hs n x
  have hy' : y ∈ RingHom.ker (f ^ (n+1)) := by change (f ^ (n+1)) y = 0; rw [endPow, hy]; exact hx
  rw [← heq] at hy'
  exact hy.symm.trans (show (f ^ n) y = 0 from hy')
lemma sectionExistence {S T : Type*} [CommRing S] [IsDomain S] [Countable S] [IsNoetherianRing S] [Algebra ℚ S] [CommRing T]
    (p : T →+* S) (hp : Function.Surjective p) (e : T ≃+* MvPowerSeries (Fin 2) S) : ∃ s : S →+* T, p.comp s = RingHom.id S := by
  let g := e.symm.toRingHom.comp MvPowerSeries.C
  have hg : Function.Surjective (p.comp g) := restrictSurj (p.comp e.symm.toRingHom) (hp.comp e.symm.surjective)
  let u := RingEquiv.ofBijective (p.comp g) ⟨injEnd _ hg, hg⟩
  exact ⟨g.comp u.symm.toRingHom, RingHom.ext fun x => u.apply_symm_apply x⟩

open QuadraticAlgebra
universe v
variable {A : Type v} {B U : Type*} [CommRing A] [CommRing B] [CommRing U]
noncomputable def qmap {a : A} {b : B} (f : A →+* B) (hf : f a = b) : QuadraticAlgebra A a 0 →+* QuadraticAlgebra B b 0 where
  toFun v := ⟨f v.re, f v.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [hf]
lemma qmap_surj {a : A} {b : B} {f : A →+* B} (h : Function.Surjective f) (e : f a = b) : Function.Surjective (qmap f e) := by
  intro v
  obtain ⟨c, hc⟩ := h v.re
  obtain ⟨d, hd⟩ := h v.im
  exact ⟨⟨c,d⟩, QuadraticAlgebra.ext hc hd⟩
lemma qmap_ker {a : A} {b : B} (f : A →+* B) (hf : f a = b) :
    RingHom.ker (qmap f hf) = Ideal.map (algebraMap A (QuadraticAlgebra A a 0)) (RingHom.ker f) := by
  apply le_antisymm
  · intro v hv
    have hv' : qmap f hf v = 0 := hv
    have hr : v.re ∈ RingHom.ker f := congrArg QuadraticAlgebra.re hv'
    have hi : v.im ∈ RingHom.ker f := congrArg QuadraticAlgebra.im hv'
    let j := algebraMap A (QuadraticAlgebra A a 0)
    have he : v = j v.re + omega * j v.im := by ext <;> simp [j]
    rw [he]
    exact Ideal.add_mem _ (Ideal.mem_map_of_mem _ hr) (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hi))
  · rw [Ideal.map_le_iff_le_comap]
    intro v hv
    change qmap f hf (algebraMap A (QuadraticAlgebra A a 0) v) = 0
    ext <;> simp [qmap, show f v = 0 from hv]
noncomputable def qred (a : A) (f : A →+* ℚ) (hf : f a = 0) : QuadraticAlgebra A a 0 →+* ℚ where
  toFun v := f v.re
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp
  map_mul' x y := by simp [hf]
lemma qred_surj (a : A) (f : A →+* ℚ) (hf : f a = 0) (hs : Function.Surjective f) : Function.Surjective (qred a f hf) := by
  intro b
  obtain ⟨c, rfl⟩ := hs b
  exact ⟨⟨c,0⟩, rfl⟩
lemma qunit (a : A) (f : A →+* ℚ) (hf : f a = 0) (hu : ∀ x, IsUnit x ↔ f x ≠ 0)
    (v : QuadraticAlgebra A a 0) : IsUnit v ↔ qred a f hf v ≠ 0 := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, hu]
  change f v.norm ≠ 0 ↔ f v.re ≠ 0
  simp [QuadraticAlgebra.norm_def, hf]
lemma qlocal (g : U →+* ℚ) (hu : ∀ x, IsUnit x ↔ g x ≠ 0) : IsLocalRing U := by
  have := g.domain_nontrivial
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  simp only [hu, map_sub, map_one]
  by_cases h : g a = 0 <;> simp [h]
lemma qmax [IsLocalRing U] (g : U →+* ℚ) (hu : ∀ x, IsUnit x ↔ g x ≠ 0) :
    IsLocalRing.maximalIdeal U = RingHom.ker g := by
  ext x
  change ¬ IsUnit x ↔ g x = 0
  simp [hu]
lemma qnoeth (a : A) [IsNoetherianRing A] : IsNoetherianRing (QuadraticAlgebra A a 0) := by
  have : Module.Finite A (QuadraticAlgebra A a 0) := Module.Finite.of_basis (QuadraticAlgebra.basis a 0)
  exact IsNoetherianRing.of_finite A _
lemma csurj : Function.Surjective (PowerSeries.constantCoeff (R := A)) := fun x => ⟨PowerSeries.C x, by simp⟩
lemma cker : RingHom.ker (PowerSeries.constantCoeff (R := A)) = Ideal.span {PowerSeries.X} := by
  ext v
  exact PowerSeries.X_dvd_iff.symm.trans Ideal.mem_span_singleton.symm
lemma cunit (g : A →+* ℚ) (hu : ∀ x, IsUnit x ↔ g x ≠ 0) (v : PowerSeries A) :
    IsUnit v ↔ (g.comp PowerSeries.constantCoeff) v ≠ 0 := PowerSeries.isUnit_iff_constantCoeff.trans (hu _)
lemma ckercomp (g : A →+* B) (s : Set A) (hs : RingHom.ker g = Ideal.span s) :
    RingHom.ker (g.comp PowerSeries.constantCoeff) = Ideal.span (insert PowerSeries.X (PowerSeries.C '' s)) := by
  apply le_antisymm
  · intro v hv
    have hcv : PowerSeries.constantCoeff v ∈ Ideal.span s := by rw [← hs]; exact hv
    have hdiff : v - PowerSeries.C (PowerSeries.constantCoeff v) ∈ Ideal.span ({PowerSeries.X} : Set (PowerSeries A)) := by
      rw [← cker]
      simp [RingHom.mem_ker]
    rw [show (Ideal.span (insert PowerSeries.X (PowerSeries.C '' s))) =
        Ideal.span {PowerSeries.X} ⊔ Ideal.map PowerSeries.C (Ideal.span s) by rw [Ideal.map_span, Ideal.span_insert, sup_comm]]
    exact Submodule.mem_sup.mpr ⟨_, hdiff, _, Ideal.mem_map_of_mem _ hcv, sub_add_cancel _ _⟩
  · apply Ideal.span_le.mpr
    intro v hv
    rcases hv with h | ⟨w, hw, h⟩
    · subst v; simp [RingHom.mem_ker]
    · subst v
      have hw' : w ∈ RingHom.ker g := hs ▸ Ideal.subset_span hw
      simpa [RingHom.mem_ker] using hw'
lemma dims (f : A →+* B) (hs : Function.Surjective f) [IsLocalRing A] [IsNoetherianRing A] [Nontrivial B]
    (v : A) (hv : v ∈ nonZeroDivisors A) (hk : RingHom.ker f = Ideal.span {v}) : ringKrullDim A = ringKrullDim B + 1 := by
  have hm : v ∈ IsLocalRing.maximalIdeal A := IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top f) (hk.symm ▸ Ideal.subset_span (by simp))
  have hd := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hv hm
  rw [← hk, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hs)] at hd
  exact hd.symm
lemma Xreg : (PowerSeries.X : PowerSeries A) ∈ nonZeroDivisors (PowerSeries A) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro a h
  apply PowerSeries.mul_X_injective
  simpa using h
lemma qreg {a v : A} (hv : v ∈ nonZeroDivisors A) :
    (algebraMap A (QuadraticAlgebra A a 0)) v ∈ nonZeroDivisors (QuadraticAlgebra A a 0) := by
  rw [mem_nonZeroDivisors_iff_right] at hv ⊢
  intro s hs
  have hr := congrArg QuadraticAlgebra.re hs
  have hi := congrArg QuadraticAlgebra.im hs
  exact QuadraticAlgebra.ext (hv _ (by simpa [mul_comm] using hr)) (hv _ (by simpa [mul_comm] using hi))
lemma regular_of_span [IsNoetherianRing U] [IsLocalRing U] {d : ℕ}
    (p : Fin d → U) (h : Ideal.span (Set.range p) = IsLocalRing.maximalIdeal U)
    (hd : ringKrullDim U = ↑d) : IsRegularLocalRing U := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [hd, ← h]
  have hsp := Submodule.spanFinrank_span_le_ncard_of_finite (R := U) (Set.finite_range p)
  have hr : (Set.range p).ncard ≤ d := by simpa using (Set.ncard_image_le (s := Set.univ) (f := p))
  exact_mod_cast hsp.trans hr
lemma kercomp {f : A →+* B} {g : B →+* U} (hs : Function.Surjective f)
    {x : A} (hk : RingHom.ker f = Ideal.span {x}) (y : A)
    (hg : RingHom.ker g = Ideal.span {f y}) : RingHom.ker (g.comp f) = Ideal.span {x,y} := by
  apply le_antisymm
  · intro a ha
    have hz : f a ∈ RingHom.ker g := ha
    rw [hg, Ideal.mem_span_singleton] at hz
    obtain ⟨b, hb⟩ := hz
    obtain ⟨c, hc⟩ := hs b
    have hdiff : a - y*c ∈ RingHom.ker f := by change f (a - y*c) = 0; rw [map_sub, map_mul, hc, hb, sub_self]
    rw [hk] at hdiff
    have hsubset : Ideal.span ({x} : Set A) ≤ Ideal.span {x,y} := Ideal.span_mono (by simp)
    rw [← sub_add_cancel a (y*c)]
    exact Ideal.add_mem _ (hsubset hdiff) (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  · apply Ideal.span_le.mpr
    have hx : f x = 0 := show x ∈ RingHom.ker f from hk.symm ▸ Ideal.subset_span (by simp)
    have hy : g (f y) = 0 := show f y ∈ RingHom.ker g from hg.symm ▸ Ideal.subset_span (by simp)
    intro a ha
    rcases (show a = x ∨ a = y by simpa using ha) with rfl | rfl
    · change g (f a) = 0; rw [hx, map_zero]
    · exact hy
lemma tker {a : A} (g : A →+* ℚ) (hg : g a = 0) (hker : ∀ v, g v = 0 ↔ a ∣ v) : RingHom.ker (qred a g hg) = Ideal.span {omega} := by
  ext v
  rw [Ideal.mem_span_singleton]
  change g v.re = 0 ↔ _
  rw [hker]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨⟨v.im,c⟩, QuadraticAlgebra.ext (by simpa using hc) (by simp)⟩
  · rintro ⟨c,hc⟩
    exact ⟨c.im, by simpa using congrArg QuadraticAlgebra.re hc⟩
lemma qdomain {a : A} [IsDomain A] (hk : ∀ p q : A, p ^ 2 = a * q ^ 2 → p = 0 ∧ q = 0) : IsDomain (QuadraticAlgebra A a 0) := by
  apply (isDomain_iff_noZeroDivisors_and_nontrivial _).2
  refine ⟨⟨fun {v w} h => ?_⟩, inferInstance⟩
  have hmul : (v*w).norm = v.norm*w.norm := by simp [QuadraticAlgebra.norm_def]; ring
  have hn := congrArg QuadraticAlgebra.norm h
  rw [hmul, QuadraticAlgebra.norm_zero, mul_eq_zero] at hn
  have hzero (s : QuadraticAlgebra A a 0) (hs : s.norm = 0) : s = 0 := by
    have h : s.re ^ 2 = a * s.im ^ 2 := by simpa [QuadraticAlgebra.norm_def, sub_eq_zero, pow_two, mul_assoc] using hs
    exact QuadraticAlgebra.ext (hk _ _ h).1 (hk _ _ h).2
  exact hn.imp (hzero _) (hzero _)
noncomputable def truncDual (A : Type*) [CommRing A] : PowerSeries A →+* TrivSqZeroExt A A where
  toFun v := TrivSqZeroExt.inl (PowerSeries.constantCoeff v) + TrivSqZeroExt.inr (PowerSeries.coeff 1 v)
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [PowerSeries.coeff_one_mul, TrivSqZeroExt.snd_mul, smul_eq_mul, mul_comm, add_comm]
noncomputable def dq (z : A) : TrivSqZeroExt A A := TrivSqZeroExt.inl z + TrivSqZeroExt.inr 1
abbrev Thick (z : A) := QuadraticAlgebra (TrivSqZeroExt A A) (dq z) 0
noncomputable def thickRed (z : A) : Thick z →+* QuadraticAlgebra A z 0 := qmap (TrivSqZeroExt.fstHom A A A).toRingHom (by simp [dq])
lemma noThickSection (z : A) (g : A →+* ℚ) (hz : g z = 0)
    (rigid : ∀ (D : A → A), (∀ x y, D (x+y) = D x + D y) → (∀ x y, D (x*y) = x * D y + y * D x) → D z = 0) :
    ¬ ∃ s : QuadraticAlgebra A z 0 →+* Thick z, (thickRed z).comp s = RingHom.id _ := by
  rintro ⟨s, hs⟩
  let j : A →+* QuadraticAlgebra A z 0 := algebraMap _ _
  have sre (v : QuadraticAlgebra A z 0) : (s v).re.fst = v.re := by
    exact congrArg (fun k : QuadraticAlgebra A z 0 →+* QuadraticAlgebra A z 0 => (k v).re) hs
  have sim (v : QuadraticAlgebra A z 0) : (s v).im.fst = v.im := by
    exact congrArg (fun k : QuadraticAlgebra A z 0 →+* QuadraticAlgebra A z 0 => (k v).im) hs
  let D : A → A := fun x => (s (j x)).re.snd
  have dadd (x y : A) : D (x + y) = D x + D y := by simp [D]
  have dmul (x y : A) : D (x * y) = x * D y + y * D x := by
    simp [D, QuadraticAlgebra.re_mul, TrivSqZeroExt.snd_mul, sre, sim, j, smul_eq_mul]
    ring
  have hD := rigid D dadd dmul
  let t : QuadraticAlgebra A z 0 := omega
  have ht : t * t = j z := by simp [t, j, omega_mul_omega_eq_algebraMap]
  have hts : s t * s t = s (j z) := by rw [← map_mul, ht]
  have h := congrArg (fun b : Thick z => g b.re.snd) hts
  simp [QuadraticAlgebra.re_mul, TrivSqZeroExt.snd_mul, sre, sim, t, dq, smul_eq_mul, hz] at h
  change (1 : ℚ) = g (D z) at h
  simp [hD] at h
lemma thickKer {z : A} (f : B →+* Thick z) (I : Ideal B)
    (h : ∀ x ∈ I, (f x).re.fst = 0 ∧ (f x).im.fst = 0) : I ^ 2 ≤ RingHom.ker f := by
  rw [pow_two]
  apply Ideal.mul_le.mpr
  intro a ha b hb
  have hra := (h a ha).1
  have hia := (h a ha).2
  have hrb := (h b hb).1
  have hib := (h b hb).2
  change f (a*b) = 0
  rw [map_mul]
  apply QuadraticAlgebra.ext <;> apply TrivSqZeroExt.ext <;>
    simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, TrivSqZeroExt.snd_mul, hra, hia, hrb, hib]
lemma bridge {S T : Type*} [CommRing S] [CommRing T] (I : Ideal U)
    (r : U →+* T) (p : T →+* S) (hker : RingHom.ker (p.comp r) = I)
    (hle : I^2 ≤ RingHom.ker r) (hs : Function.Surjective (p.comp r)) :
    ∃ (_e : U ⧸ I ≃+* S) (t : AdicCompletion I U →+* T), Function.Surjective (p.comp t) := by
  let q : U ⧸ I^2 →+* T := Ideal.Quotient.lift _ r hle
  let t := q.comp (AdicCompletion.evalₐ I 2).toRingHom
  refine ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hs), t, ?_⟩
  intro s
  obtain ⟨u, hu⟩ := hs s
  refine ⟨AdicCompletion.of I U u, ?_⟩
  change p (q (AdicCompletion.evalₐ I 2 (AdicCompletion.of I U u))) = s
  rw [AdicCompletion.evalₐ_of]
  exact hu
noncomputable def psMap (e : A ≃+* B) : MvPowerSeries (Fin 2) A ≃+* MvPowerSeries (Fin 2) B :=
  { MvPowerSeries.map e.toRingHom with
    invFun := MvPowerSeries.map e.symm.toRingHom
    left_inv := fun a => by ext n; simp
    right_inv := fun b => by ext n; simp }
lemma rangeThree {U : Type*} (x y t : U) : Set.range (![x,y,t] : Fin 3 → U) = {x,y,t} := by
  ext a
  constructor
  · rintro ⟨i,rfl⟩; fin_cases i <;> simp
  · intro ha
    rcases (show a = x ∨ a = y ∨ a = t by simpa using ha) with rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
noncomputable def pz (z : A) : PowerSeries A := PowerSeries.C z + PowerSeries.X
abbrev Mid (z : A) := QuadraticAlgebra (PowerSeries A) (pz z) 0
abbrev RR (z : A) := PowerSeries (Mid z)
noncomputable def xx (z : A) : Mid z := (algebraMap (PowerSeries A) (Mid z)) PowerSeries.X

set_option maxHeartbeats 4000000 in
lemma package (z : A) [IsNoetherianRing A] [Algebra ℚ A] [IsDomain A] [Countable A]
    (g : A →+* ℚ) (hs : Function.Surjective g) (hu : ∀ a, IsUnit a ↔ g a ≠ 0)
    (hz : g z = 0) (hdv : ∀ a, g a = 0 ↔ z ∣ a)
    (hpd : ∀ p q : A, p ^ 2 = z * q ^ 2 → p = 0 ∧ q = 0)
    (rig : ∀ (D : A → A), (∀ x y, D (x+y) = D x + D y) → (∀ x y, D (x*y) = x * D y + y * D x) → D z = 0)
    (hh : ∀ R : Type v, ∀ [CommRing R] [Algebra ℚ R] [IsNoetherianRing R] [IsLocalRing R] [IsRegularLocalRing R],
      ∀ x y t : R, ringKrullDim R = 3 → Ideal.span ({x,y,t} : Set R) = IsLocalRing.maximalIdeal R →
      Nonempty (AdicCompletion (Ideal.span ({x,y} : Set R)) R ≃+* MvPowerSeries (Fin 2) (R ⧸ Ideal.span ({x,y} : Set R)))) : False := by
  let S := QuadraticAlgebra A z 0
  let M := Mid z
  let R := RR z
  have : IsDomain S := qdomain hpd
  have : Countable S := Function.Injective.countable (f := fun a : S => (a.re,a.im)) (fun a b h => QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have : IsNoetherianRing S := qnoeth z
  have : IsNoetherianRing M := qnoeth (pz z)
  let qs : S →+* ℚ := qred z g hz
  have : IsLocalRing S := qlocal qs (qunit z g hz hu)
  have hts : (omega : S) ≠ 0 := by intro he; have h := congrArg QuadraticAlgebra.im he; simp at h
  have dimS : ringKrullDim S = 1 := by
    rw [dims qs (qred_surj z g hz hs) omega (mem_nonZeroDivisors_iff_ne_zero.mpr hts) (tker g hz hdv), ringKrullDim_eq_zero_of_field, zero_add]
  let c : PowerSeries A →+* A := PowerSeries.constantCoeff
  have hc : c (pz z) = z := by simp [c, pz]
  let proj : M →+* S := qmap c hc
  have hp : Function.Surjective proj := qmap_surj csurj hc
  have hker : RingHom.ker proj = Ideal.span {xx z} := by
    rw [show proj = qmap c hc from rfl, qmap_ker, show RingHom.ker c = Ideal.span {PowerSeries.X} from cker, Ideal.map_span]
    simp [xx]
  have htmap : proj (omega : M) = (omega : S) := by ext <;> simp [proj, qmap]
  let gm : M →+* ℚ := qs.comp proj
  have hmU (v : M) : IsUnit v ↔ gm v ≠ 0 := by
    have hz' : (g.comp c) (pz z) = 0 := by simp [hc, hz]
    exact qunit (pz z) (g.comp c) hz' (cunit g hu) v
  have : IsLocalRing M := qlocal gm hmU
  have : IsLocalRing R := inferInstanceAs (IsLocalRing (PowerSeries M))
  have : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing (PowerSeries M))
  have dimM : ringKrullDim M = 2 := by rw [dims proj hp (xx z) (qreg Xreg) hker, dimS]; norm_num
  have hkM : RingHom.ker gm = Ideal.span {xx z, (omega : M)} := kercomp hp hker _ (by rw [htmap]; exact tker g hz hdv)
  let x : R := PowerSeries.C (xx z)
  let y : R := PowerSeries.X
  let t : R := PowerSeries.C omega
  let I : Ideal R := Ideal.span {x,y}
  have dR : ringKrullDim R = 3 := by rw [dims (PowerSeries.constantCoeff (R := M)) csurj PowerSeries.X Xreg cker, dimM]; norm_num
  have hmax : Ideal.span ({x,y,t} : Set R) = IsLocalRing.maximalIdeal R := by
    rw [qmax (gm.comp PowerSeries.constantCoeff) (cunit gm hmU), ckercomp gm _ hkM]
    congr 1
    simp [x,y,t, Set.image_insert_eq, Set.insert_comm]
  have hd : ringKrullDim R = (↑(3 : ℕ) : WithBot ℕ∞) := by simpa using dR
  let p : Fin 3 → R := ![x,y,t]
  have : IsRegularLocalRing R := regular_of_span p (by dsimp [p]; rw [rangeThree]; exact hmax) hd
  let _ : Algebra ℚ R := ((PowerSeries.C (R := M)).comp ((algebraMap (PowerSeries A) M).comp ((PowerSeries.C (R := A)).comp (algebraMap ℚ A)))).toAlgebra
  let _ : Algebra ℚ S := ((algebraMap A S).comp (algebraMap ℚ A)).toAlgebra
  obtain ⟨e⟩ := hh R x y t dR hmax
  have htr : truncDual A (pz z) = dq z := by apply TrivSqZeroExt.ext <;> simp [truncDual,pz,dq]
  let r : R →+* Thick z := (qmap (truncDual A) htr).comp PowerSeries.constantCoeff
  have heval : (thickRed z).comp r = proj.comp PowerSeries.constantCoeff := by
    ext1 a
    apply QuadraticAlgebra.ext <;> simp [thickRed, r, proj, qmap, truncDual, c]
  have hi : RingHom.ker ((thickRed z).comp r) = I := by
    rw [heval, ckercomp proj _ hker]
    congr 1
    simp [x,y,Set.pair_comm]
  obtain ⟨eqv,j,hj⟩ := bridge I r (thickRed z) hi (thickKer r I (by
    intro a ha
    have he : thickRed z (r a) = 0 := show a ∈ RingHom.ker ((thickRed z).comp r) by rwa [hi]
    exact ⟨congrArg QuadraticAlgebra.re he, congrArg QuadraticAlgebra.im he⟩)) (by rw [heval]; exact hp.comp csurj)
  have e' : AdicCompletion I R ≃+* MvPowerSeries (Fin 2) S := e.trans (psMap eqv)
  obtain ⟨j',hj'⟩ := sectionExistence ((thickRed z).comp j) hj e'
  exact noThickSection z g hz rig ⟨j.comp j', hj'⟩
end OMA.Mo369684

open OMA.Mo369684
set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369684.main) := by
  intro h
  have hh : ∀ R : Type u_2, ∀ [CommRing R] [Algebra ℚ R] [IsNoetherianRing R] [IsLocalRing R] [IsRegularLocalRing R],
      ∀ x y t : R, ringKrullDim R = 3 → Ideal.span ({x,y,t} : Set R) = IsLocalRing.maximalIdeal R →
      Nonempty (AdicCompletion (Ideal.span ({x,y} : Set R)) R ≃+* MvPowerSeries (Fin 2) (R ⧸ Ideal.span ({x,y} : Set R))) := by
    intro R _ _ _ _ _ x y t hd hg
    let K := ULift.{u_1} ℚ
    have : CharZero K := ⟨fun m n h => Nat.cast_injective (show (m : ℚ) = n from congrArg ULift.down h)⟩
    let _ : Algebra K R := ((algebraMap ℚ R).comp (ULift.ringEquiv : K ≃+* ℚ).toRingHom).toAlgebra
    apply h K R 3 (by omega) (by simpa using hd) x y
    exact ⟨![x,y,t], (rangeThree x y t).symm ▸ hg, 0, 1, by decide, rfl, rfl⟩
  let A := ULift.{u_2} (↥ar)
  let e : A ≃+* ar := ULift.ringEquiv
  have : IsDomain A := Function.Injective.isDomain e.toRingHom e.injective
  have : Countable ar := count_ar
  have : Countable A := Function.Injective.countable e.injective
  have : IsNoetherianRing A := isNoetherianRing_of_surjective (↥ar) A e.symm.toRingHom e.symm.surjective
  let _ : Algebra ℚ A := (e.symm.toRingHom.comp const).toAlgebra
  let g := red.comp e.toRingHom
  let w : A := e.symm z
  apply package w g (red_surj.comp e.surjective) _ _ _ _ _ hh
  · intro a
    exact (isUnit_map_iff e a).symm.trans (ar_unit (e a))
  · exact red_z
  · intro a
    change red (e a) = 0 ↔ w ∣ a
    rw [red_eq_zero, ← e.apply_symm_apply z, map_dvd_iff e]
  · intro a b he
    have hz : (e a).1 ^ 2 = zz * (e b).1 ^ 2 := congrArg (fun q : A => (e q).1) he
    obtain ⟨ha,hb⟩ := oddOrder _ _ hz
    exact ⟨e.injective (Subtype.ext ha), e.injective (Subtype.ext hb)⟩
  · intro D ha hm
    let d := fun a : ar => e (D (e.symm a))
    have hd := rigid d (by intro a b; simp [d, ha]) (by intro a b; simp [d, hm])
    exact e.injective hd