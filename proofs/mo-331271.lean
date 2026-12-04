import OMAStatements.S_mo_331271

open AlgebraicGeometry CategoryTheory
open Algebra TensorProduct
universe u
namespace OMA

lemma pidMax {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (I : Ideal R) [I.IsPrime] (h : I ≠ ⊥) : I.IsMaximal := IsPrime.to_maximal_ideal h

lemma liftIndep {R B C ι : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing B] [IsDomain B] [Algebra R B] [CommRing C]
    (hinj : Function.Injective (algebraMap R B))
    (I : Ideal R) (hI : I ≠ ⊤) (hI0 : I ≠ ⊥)
    [Algebra (R ⧸ I) C] (f : B →+* C)
    (hf : f.comp (algebraMap R B) = (algebraMap (R ⧸ I) C).comp (Ideal.Quotient.mk _))
    (x : ι → B) (h : AlgebraicIndependent (R ⧸ I) (f ∘ x)) : AlgebraicIndependent R x := by
  classical
  let p := Submodule.IsPrincipal.generator I
  have he : Ideal.span {p} = I := Submodule.IsPrincipal.span_singleton_generator I
  have hp : ¬ IsUnit p := by
    intro hu
    exact hI (he ▸ Ideal.span_singleton_eq_top.mpr hu)
  have hp0 : p ≠ 0 := by
    intro hu
    exact hI0 (he ▸ (by simp [hu] : Ideal.span {p} = ⊥))
  have hw : WellFounded (DvdNotUnit (α := MvPolynomial ι R)) := wellFounded_dvdNotUnit
  rw [algebraicIndependent_iff_ker_eq_bot]
  apply le_antisymm _ bot_le
  intro a ha
  change MvPolynomial.aeval x a = 0 at ha
  change a = 0
  induction a using hw.induction with
  | h a ih =>
    by_contra hn
    have ee : (MvPolynomial.aeval (f ∘ x)).toRingHom.comp (MvPolynomial.map (Ideal.Quotient.mk I)) = f.comp (MvPolynomial.aeval x).toRingHom := by
      ext i
      · change (MvPolynomial.aeval (f ∘ x)) (MvPolynomial.map _ (MvPolynomial.C i)) = f (MvPolynomial.aeval x (MvPolynomial.C i))
        simpa only [RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.aeval_C] using (RingHom.congr_fun hf i).symm
      · simp
    have hh : (MvPolynomial.aeval (f ∘ x)) (MvPolynomial.map (Ideal.Quotient.mk I) a) = 0 := by
      change ((MvPolynomial.aeval (f ∘ x)).toRingHom.comp _) a = 0
      rw [ee]
      change f (MvPolynomial.aeval x a) = 0
      rw [ha, map_zero]
    have h0 : MvPolynomial.map (Ideal.Quotient.mk I) a = 0 := h (hh.trans (map_zero _).symm)
    have hm : a ∈ Ideal.span {MvPolynomial.C p} := by
      apply MvPolynomial.mem_ideal_of_coeff_mem_ideal
      intro m
      have hc := congrArg (MvPolynomial.coeff m) h0
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem, ← he] at hc
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hc
      exact Ideal.mem_span_singleton.mpr ⟨MvPolynomial.C d, by rw [hd, map_mul]⟩
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hm
    have hb0 : MvPolynomial.aeval x b = 0 := by
      rw [hb, map_mul, MvPolynomial.aeval_C] at ha
      exact (mul_eq_zero.mp ha).resolve_left (fun he => hp0 (hinj (he.trans (map_zero _).symm)))
    have hlt : DvdNotUnit b a := ⟨fun he => hn (by simp [hb, he]), MvPolynomial.C p,
      fun hu => hp (by simpa using hu.map (MvPolynomial.eval fun _ => 0)), by simpa [mul_comm] using hb⟩
    exact hn (by rw [hb, ih b hlt hb0, mul_zero])

lemma aiStep {R B C ι : Type*} [CommRing R] [CommRing B] [CommRing C] [IsDomain B]
    [Algebra R B] [Algebra R C] (f : B →ₐ[R] C) {x : ι → B}
    (h : AlgebraicIndependent R (f ∘ x)) {y : B} (hy : y ≠ 0) (hy' : f y = 0) :
    AlgebraicIndependent R (fun a : Option ι => a.elim y x) := by
  have hcomp : (MvPolynomial.aeval (f ∘ x)) = f.comp (MvPolynomial.aeval x) := by ext; simp
  have hx : AlgebraicIndependent R x := by
    change Function.Injective (MvPolynomial.aeval (f ∘ x)) at h
    rw [hcomp] at h
    exact Function.Injective.of_comp h
  apply (AlgebraicIndependent.option_iff_transcendental hx y).mpr
  let D := Algebra.adjoin R (Set.range x)
  have hf : Function.Injective (f ∘ (Subtype.val : D → B)) := by
    intro a b hab
    obtain ⟨a', ha'⟩ := hx.aevalEquiv.surjective a
    obtain ⟨b', hb'⟩ := hx.aevalEquiv.surjective b
    rw [← ha', ← hb'] at hab ⊢
    apply congrArg hx.aevalEquiv
    apply h
    rw [hcomp]
    exact hab
  intro halg
  obtain ⟨g, hg, hgy⟩ := halg
  obtain ⟨i, hi, hi'⟩ := Ideal.exists_coeff_ne_zero_mem_comap_of_root_mem
    (I := RingHom.ker f.toRingHom) (f := algebraMap D B) hy (show y ∈ RingHom.ker f.toRingHom from hy') hg hgy
  apply hi
  apply hf
  change f ((algebraMap D B) (g.coeff i)) = f 0
  rw [map_zero]
  exact hi'

lemma aiStepPrime {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {P Q : PrimeSpectrum A} (hle : P < Q) (e : P.asIdeal.under R = Q.asIdeal.under R)
    {n : ℕ} {x : Fin n → A ⧸ Q.asIdeal}
    (hx : AlgebraicIndependent (R ⧸ Q.asIdeal.under R) x) :
    ∃ x' : Fin (n + 1) → A ⧸ P.asIdeal, AlgebraicIndependent (R ⧸ P.asIdeal.under R) x' := by
  classical
  let K := R ⧸ P.asIdeal.under R
  let : Algebra K (A ⧸ Q.asIdeal) := Ideal.Quotient.algebraQuotientOfLEComap e.le
  have hx' : AlgebraicIndependent K x := by
    let j := Ideal.quotientEquivAlgOfEq R e
    refine AlgebraicIndependent.of_ringHom_of_comp_eq j (RingHom.id _) hx j.injective ?_
    ext a
    change (algebraMap (R ⧸ Q.asIdeal.under R) (A ⧸ Q.asIdeal)) (j (Ideal.Quotient.mk _ a)) = _
    rw [Ideal.quotientEquivAlgOfEq_mk]
    rfl
  let f : (A ⧸ P.asIdeal) →ₐ[K] (A ⧸ Q.asIdeal) :=
    { toRingHom := Ideal.Quotient.factor hle.le
      commutes' := by
        intro a
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        rfl }
  have fs : Function.Surjective f := Ideal.Quotient.factor_surjective hle.le
  choose z hz using fun i => fs (x i)
  have hzx : (f ∘ z) = x := funext hz
  obtain ⟨a, haQ, haP⟩ := SetLike.exists_of_lt (show P.asIdeal < Q.asIdeal from hle)
  have hy : Ideal.Quotient.mk P.asIdeal a ≠ 0 := fun he => haP (Ideal.Quotient.eq_zero_iff_mem.mp he)
  have hy' : f (Ideal.Quotient.mk P.asIdeal a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr haQ
  have h := aiStep f (hzx.symm ▸ hx') hy hy'
  exact ⟨_, h.comp (finSuccEquiv n) (finSuccEquiv n).injective⟩

lemma aiJump {R A : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing A] [Algebra R A]
    {P Q : PrimeSpectrum A} (hle : P < Q) (e : P.asIdeal.under R = ⊥) (ne : Q.asIdeal.under R ≠ ⊥)
    {n : ℕ} {x : Fin n → A ⧸ Q.asIdeal} (hx : AlgebraicIndependent (R ⧸ Q.asIdeal.under R) x) :
    ∃ y : Fin n → A ⧸ P.asIdeal, AlgebraicIndependent (R ⧸ P.asIdeal.under R) y := by
  let f := Ideal.Quotient.factor (show P.asIdeal ≤ Q.asIdeal from hle.le)
  choose y hy using fun i => (Ideal.Quotient.factor_surjective hle.le) (x i)
  have hy' : f ∘ y = x := funext hy
  have hr : Function.Injective (algebraMap R (A ⧸ P.asIdeal)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change Ideal.Quotient.mk P.asIdeal (algebraMap R A x) = 0 at hx
    have hm' : algebraMap R A x ∈ P.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hx
    have hm : x ∈ P.asIdeal.under R := hm'
    rw [e] at hm
    exact hm
  have h := liftIndep hr (Q.asIdeal.under R) Ideal.IsPrime.ne_top' ne f rfl y (hy'.symm ▸ hx)
  exact ⟨y, AlgebraicIndependent.ringHom_of_comp_eq (Ideal.Quotient.mk _) (RingHom.id _) h
    Ideal.Quotient.mk_surjective Function.injective_id rfl⟩

lemma chainIndep {R A : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing A] [Algebra R A] (s : LTSeries (PrimeSpectrum A)) : ∃ n : ℕ,
      s.length ≤ n + 1 ∧ (s.head.asIdeal.under R = s.last.asIdeal.under R → s.length ≤ n) ∧
      ∃ x : Fin n → A ⧸ s.head.asIdeal, AlgebraicIndependent (R ⧸ s.head.asIdeal.under R) x := by
  induction s using RelSeries.inductionOn with
  | singleton P =>
    refine ⟨0, by simp, by simp, (fun _ => 0), ?_⟩
    exact algebraicIndependent_empty_type_iff.mpr Ideal.algebraMap_quotient_injective
  | cons s P h ih =>
    have hlt : P < s.head := h
    have hPQ : P.asIdeal.under R ≤ s.head.asIdeal.under R := Ideal.comap_mono hlt.le
    have hQL : s.head.asIdeal.under R ≤ s.last.asIdeal.under R := Ideal.comap_mono (LTSeries.head_le s (Fin.last _))
    obtain ⟨n, hn, hn', x, hx⟩ := ih
    by_cases e : P.asIdeal.under R = s.head.asIdeal.under R
    · obtain ⟨y, hy⟩ := aiStepPrime hlt e hx
      simp only [RelSeries.cons_length, RelSeries.head_cons, RelSeries.last_cons]
      exact ⟨n + 1, by omega, fun he => Nat.succ_le_succ (hn' (e.symm.trans he)), y, hy⟩
    · have hP : P.asIdeal.under R = ⊥ := by
        by_contra hnP
        exact e (Ideal.IsMaximal.eq_of_le (pidMax _ hnP) Ideal.IsPrime.ne_top' hPQ)
      have hQ : s.head.asIdeal.under R ≠ ⊥ := fun he => e (hP.trans he.symm)
      have hQL' := Ideal.IsMaximal.eq_of_le (pidMax _ hQ) Ideal.IsPrime.ne_top' hQL
      obtain ⟨y, hy⟩ := aiJump hlt hP hQ hx
      simp only [RelSeries.cons_length, RelSeries.head_cons, RelSeries.last_cons]
      exact ⟨n, Nat.succ_le_succ (hn' hQL'), fun he => (e (he.trans hQL'.symm)).elim, y, hy⟩

lemma capRank {R A : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing A] [IsDomain A] [Algebra R A] (hRA : Function.Injective (algebraMap R A))
    (d : ℕ) (hbound : ∀ (n : ℕ) (x : Fin n → A), AlgebraicIndependent R x → n ≤ d) :
    ringKrullDim A ≤ d + 1 ∧ ((∀ P : PrimeSpectrum A, P.asIdeal.under R = ⊥) → ringKrullDim A ≤ d) := by
  have h : ∀ s : LTSeries (PrimeSpectrum A), s.length ≤ d + 1 ∧
      ((∀ P : PrimeSpectrum A, P.asIdeal.under R = ⊥) → s.length ≤ d) := by
    intro s
    have hT : ∃ t : LTSeries (PrimeSpectrum A), t.head = ⊥ ∧ s.length ≤ t.length := by
      by_cases hs : s.head = ⊥
      · exact ⟨s, hs, le_rfl⟩
      · exact ⟨s.cons ⊥ (bot_lt_iff_ne_bot.mpr hs), by simp, by simp⟩
    obtain ⟨t, ht, hst⟩ := hT
    obtain ⟨n, hn, hn', x, hx⟩ := chainIndep (R := R) t
    have hb : t.head.asIdeal = ⊥ := congrArg PrimeSpectrum.asIdeal ht
    have hq : t.head.asIdeal.under R = ⊥ := by
      change Ideal.comap (algebraMap R A) t.head.asIdeal = ⊥
      rw [hb, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hRA]
    have ha : AlgebraicIndependent R x := by
      refine AlgebraicIndependent.of_ringHom_of_comp_eq (Ideal.Quotient.mk _) (RingHom.id _) hx ?_ rfl
      rw [RingHom.injective_iff_ker_eq_bot, Ideal.mk_ker, hq]
    let y : Fin n → A := fun i => (Ideal.Quotient.mk_surjective (x i)).choose
    have hy : (Ideal.Quotient.mk t.head.asIdeal) ∘ y = x := funext fun i => (Ideal.Quotient.mk_surjective (x i)).choose_spec
    have hy' : AlgebraicIndependent R y :=
      AlgebraicIndependent.of_ringHom_of_comp_eq (RingHom.id R) (Ideal.Quotient.mk _) (hy.symm ▸ ha) Function.injective_id rfl
    have hn'' := hbound n y hy'
    exact ⟨hst.trans (by omega), fun hu => hst.trans ((hn' ((hu _).trans (hu _).symm)).trans hn'')⟩
  constructor
  · change Order.krullDim (PrimeSpectrum A) ≤ _
    rw [Order.krullDim]
    apply iSup_le
    intro s
    exact_mod_cast (h s).1
  · intro hu
    change Order.krullDim (PrimeSpectrum A) ≤ _
    rw [Order.krullDim]
    apply iSup_le
    intro s
    exact_mod_cast (h s).2 hu

lemma integralUpDim {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.IsIntegral R B] [FaithfulSMul R B] : ringKrullDim R ≤ ringKrullDim B := by
  change Order.krullDim (PrimeSpectrum R) ≤ _
  rw [Order.krullDim]
  apply iSup_le
  intro l
  obtain ⟨P, -, hP, hP'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal (⊥ : Ideal B) (by
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective R B)]
    exact bot_le)
  have : P.LiesOver l.head.asIdeal := ⟨hP'.symm⟩
  obtain ⟨L, hlen, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  rw [← hlen]
  exact Order.le_krullDim_iff.mpr ⟨L, rfl⟩

lemma normalizedField {K B : Type u} [Field K] [CommRing B] [IsDomain B] [Algebra K B]
    [Algebra.FiniteType K B] : ∃ n : ℕ, Algebra.trdeg K B = n ∧ (n : WithBot ℕ∞) ≤ ringKrullDim B := by
  obtain ⟨n, f, hi, hf⟩ := exists_finite_inj_algHom_of_fg K B
  let T := MvPolynomial (Fin n) K
  let : Algebra T B := f.toRingHom.toAlgebra
  have : IsScalarTower K T B := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have : FaithfulSMul K T := inferInstance
  have : FaithfulSMul T B := (faithfulSMul_iff_algebraMap_injective T B).mpr hi
  have : Module.Finite T B := hf
  have : Algebra.IsIntegral T B := Algebra.IsIntegral.of_finite T B
  have hd := trdeg_add_eq K T (A := B)
  rw [trdeg_eq_zero (R := T) (A := B), add_zero, MvPolynomial.trdeg_of_isDomain] at hd
  refine ⟨n, by simpa using hd.symm, le_trans ?_ (integralUpDim (R := T))⟩
  simpa [T, ringKrullDim_eq_zero_of_field] using (ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R := K) (Fin n))

lemma finiteFiberOfQuot {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] (a : A) (ha : a ∈ p)
    [Module.Finite A (B ⧸ Ideal.span {algebraMap A B a})] :
    Module.Finite p.ResidueField (p.Fiber B) := by
  let F := p.Fiber B
  let I : Ideal B := Ideal.span {algebraMap A B a}
  let C := B ⧸ I
  have hI : I ≤ RingHom.ker ((Algebra.TensorProduct.includeRight : B →ₐ[A] F).toRingHom) := by
    apply Ideal.span_le.mpr
    intro b hb
    obtain rfl : b = algebraMap A B a := hb
    change (Algebra.TensorProduct.includeRight : B →ₐ[A] F) (algebraMap A B a) = 0
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A p.ResidueField F,
      Ideal.algebraMap_residueField_eq_zero.mpr ha, map_zero]
  let j : C →ₐ[A] F := Ideal.Quotient.liftₐ I Algebra.TensorProduct.includeRight hI
  let e : p.Fiber C →ₐ[p.ResidueField] F := Algebra.TensorProduct.lift (Algebra.ofId _ _) j (fun _ _ => Commute.all _ _)
  have he : Function.Surjective e := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul x y =>
      refine ⟨x ⊗ₜ[A] (Ideal.Quotient.mk I y), ?_⟩
      rw [show e = Algebra.TensorProduct.lift (Algebra.ofId _ _) j _ from rfl, Algebra.TensorProduct.lift_tmul]
      change (x ⊗ₜ[A] (1:B)) * ((1:p.ResidueField) ⊗ₜ[A] y) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add _ _ _⟩
  exact Module.Finite.of_surjective e.toLinearMap he

lemma zmtAlgebraic {B T : Type*} [CommRing B] [CommRing T] [IsDomain B] [IsDomain T]
    [Algebra T B] {q : Ideal B} (h : Algebra.ZariskisMainProperty T q) : Algebra.IsAlgebraic T B := by
  obtain ⟨r, hr, hir, hmul⟩ := Algebra.zariskisMainProperty_iff.mp h
  have hr0 : r ≠ 0 := fun hr0 => hr (hr0 ▸ q.zero_mem)
  constructor
  intro x
  obtain ⟨m, hm⟩ := hmul x
  let K := FractionRing B
  let j : B →ₐ[T] K := IsScalarTower.toAlgHom T B K
  have h1 : IsAlgebraic T (j (r ^ m * x)) := (hm.map j).isAlgebraic
  have h2 : IsAlgebraic T (j (r ^ m)) := ((hir.pow m).map j).isAlgebraic
  have hn : j (r ^ m) ≠ 0 := fun h => (pow_ne_zero m hr0) ((IsFractionRing.injective B K) (h.trans (map_zero j).symm))
  have h3 := IsAlgebraic.mul h1 (IsAlgebraic.inv h2)
  rw [map_mul, mul_comm (j (r ^ m)), mul_assoc, mul_inv_cancel₀ hn, mul_one] at h3
  obtain ⟨g, hg, hgx⟩ := h3
  refine ⟨g, hg, IsFractionRing.injective B K ?_⟩
  have he : Polynomial.aeval (j x) = j.comp (Polynomial.aeval x) := by ext; simp
  rw [he] at hgx
  change j (Polynomial.aeval x g) = j 0
  rw [map_zero]
  exact hgx

lemma zmtOfFiniteQuot {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] (q : Ideal B) [q.IsPrime] (a : A) (ha : algebraMap A B a ∈ q)
    [Module.Finite A (B ⧸ Ideal.span {algebraMap A B a})] :
    Algebra.ZariskisMainProperty A q := by
  let p := q.under A
  have : q.LiesOver p := ⟨rfl⟩
  have : Module.Finite p.ResidueField (p.Fiber B) := finiteFiberOfQuot p a ha
  let q' : PrimeSpectrum B := ⟨q, inferInstance⟩
  let p' : PrimeSpectrum A := ⟨p, inferInstance⟩
  let Q : PrimeSpectrum (p.Fiber B) := PrimeSpectrum.preimageEquivFiber A B p' ⟨q', rfl⟩
  have hQ : Ideal.comap (Algebra.TensorProduct.includeRight : B →ₐ[A] p.Fiber B).toRingHom Q.asIdeal = q := by
    have he := (PrimeSpectrum.preimageEquivFiber A B p').symm_apply_apply ⟨q', rfl⟩
    exact congrArg (fun t => t.val.asIdeal) he
  have : Algebra.QuasiFiniteAt A q := Algebra.QuasiFiniteAt.of_quasiFiniteAt_residueField p q Q.asIdeal hQ
  exact Algebra.ZariskisMainProperty.of_finiteType q

lemma normalizedSpecial {R B : Type u} [CommRing R] [CommRing B] [IsDomain R]
    [IsPrincipalIdealRing R] [IsDomain B] [Algebra R B] [FaithfulSMul R B] [Algebra.FiniteType R B]
    (q : Ideal B) [q.IsPrime] (hq : q.under R ≠ ⊥) :
    ∃ n : ℕ, Algebra.trdeg R B = n ∧ (n : WithBot ℕ∞) + 1 ≤ ringKrullDim B := by
  let I := q.under R
  have hm : I.IsMaximal := pidMax I hq
  let r := Submodule.IsPrincipal.generator I
  have he : Ideal.span {r} = I := Submodule.IsPrincipal.span_singleton_generator I
  have hr : r ∈ I := he ▸ Ideal.mem_span_singleton_self _
  let K := R ⧸ I
  let : Field K := Ideal.Quotient.field I
  let J := Ideal.span {algebraMap R B r}
  have hJ : J ≤ q := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hr)
  let C := B ⧸ J
  have : Nontrivial C := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' hJ)
  have hIJ : I ≤ J.under R := by
    rw [← he]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self _))
  let : Algebra K C := Ideal.Quotient.algebraQuotientOfLEComap hIJ
  have : IsScalarTower R K C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType K C := Algebra.FiniteType.of_restrictScalars_finiteType R K C
  obtain ⟨n, g, gi, gf⟩ := exists_finite_inj_algHom_of_fg K C
  let V := MvPolynomial (Fin n) K
  let : Algebra V C := g.toRingHom.toAlgebra
  have : IsScalarTower K V C := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  have : Module.Finite V C := gf
  have : FaithfulSMul V C := (faithfulSMul_iff_algebraMap_injective V C).mpr gi
  have : Algebra.IsIntegral V C := Algebra.IsIntegral.of_finite V C
  have hd : (n : WithBot ℕ∞) ≤ ringKrullDim C := by
    refine le_trans ?_ (integralUpDim (R := V))
    simpa [V, ringKrullDim_eq_zero_of_field] using (ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R := K) (Fin n))
  have hxd : AlgebraicIndependent K (g ∘ (MvPolynomial.X : Fin n → V)) := AlgebraicIndependent.map' (MvPolynomial.algebraicIndependent_X (Fin n) K) gi
  choose x hx using fun i : Fin n => (Ideal.Quotient.mk_surjective (I := J)) (g (MvPolynomial.X i))
  let T := MvPolynomial (Fin n) R
  let j : T →ₐ[R] B := MvPolynomial.aeval x
  let : Algebra T B := j.toRingHom.toAlgebra
  have : IsScalarTower R T B := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  have : Algebra.FiniteType T B := Algebra.FiniteType.of_restrictScalars_finiteType R T B
  have jinj : Function.Injective j := by
    have eqx : (Ideal.Quotient.mk J) ∘ x = g ∘ (MvPolynomial.X : Fin n → V) := funext hx
    exact liftIndep (FaithfulSMul.algebraMap_injective R B) I hm.ne_top hq (Ideal.Quotient.mk J) rfl x (eqx.symm ▸ hxd)
  have : FaithfulSMul T B := (faithfulSMul_iff_algebraMap_injective T B).mpr jinj
  have hC : algebraMap T B (MvPolynomial.C r) = algebraMap R B r := j.commutes r
  let : Algebra T V := (MvPolynomial.map (Ideal.Quotient.mk I) : T →+* V).toAlgebra
  have : IsScalarTower T V C := by
    apply IsScalarTower.of_algebraMap_eq'
    change (Ideal.Quotient.mk J).comp j.toRingHom = g.toRingHom.comp (MvPolynomial.map (Ideal.Quotient.mk I))
    ext a
    · change (Ideal.Quotient.mk J) (j (MvPolynomial.C a)) = g (MvPolynomial.map _ (MvPolynomial.C a))
      rw [MvPolynomial.map_C]
      change (Ideal.Quotient.mk J) (j (MvPolynomial.C a)) = g (algebraMap K V (Ideal.Quotient.mk I a))
      rw [g.commutes, show j (MvPolynomial.C a) = algebraMap R B a from MvPolynomial.aeval_C _ _]
      rfl
    · change (Ideal.Quotient.mk J) (j (MvPolynomial.X a)) = g (MvPolynomial.map _ (MvPolynomial.X a))
      rw [MvPolynomial.map_X, show j (MvPolynomial.X a) = x a from MvPolynomial.aeval_X _ _]
      exact hx a
  have : Module.Finite T V := Module.Finite.of_surjective (Algebra.ofId T V).toLinearMap
    (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective)
  have : Module.Finite T C := Module.Finite.trans V C
  have : Module.Finite T (B ⧸ Ideal.span {algebraMap T B (MvPolynomial.C r)}) := by
    rw [hC]
    exact ‹Module.Finite T C›
  have : Algebra.IsAlgebraic T B := zmtAlgebraic (zmtOfFiniteQuot q (MvPolynomial.C r) (hC.symm ▸ hr))
  have ht := trdeg_add_eq R T (A := B)
  rw [trdeg_eq_zero (R := T) (A := B), add_zero, MvPolynomial.trdeg_of_isDomain] at ht
  have hr0 : r ≠ 0 := by
    intro h
    apply hq
    change I = ⊥
    rw [← he, h]
    simp
  have hnr : algebraMap R B r ≠ 0 := fun h => hr0 ((FaithfulSMul.algebraMap_injective R B) (h.trans (map_zero _).symm))
  have hda : (n : WithBot ℕ∞) + 1 ≤ ringKrullDim C + 1 := by gcongr
  exact ⟨n, by simpa using ht.symm, hda.trans
    (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hnr))⟩

lemma boundIndep {R A B : Type*} [CommRing R] [IsDomain R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (j : A →ₐ[R] B) (hi : Function.Injective j)
    {d : ℕ} (hd : Algebra.trdeg R B = d) (n : ℕ) (x : Fin n → A)
    (hx : AlgebraicIndependent R x) : n ≤ d := by
  have h := (hx.map' hi).lift_cardinalMk_le_trdeg
  rw [hd] at h
  simpa using h

lemma compareField {K A B : Type u} [Field K] [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K B] (j : A →ₐ[K] B)
    (hi : Function.Injective j) : ringKrullDim A ≤ ringKrullDim B := by
  obtain ⟨n, hn, hd⟩ := normalizedField (K := K) (B := B)
  refine ((capRank (FaithfulSMul.algebraMap_injective K A) n (boundIndep j hi hn)).2 ?_).trans hd
  intro P
  exact Ideal.eq_bot_of_prime _

lemma compareSpecial {R A B : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra R A] [Algebra R B] [Algebra.FiniteType R B] (j : A →ₐ[R] B)
    (hi : Function.Injective j) (hRB : Function.Injective (algebraMap R B))
    (hr : ∃ r : R, r ≠ 0 ∧ ¬IsUnit (algebraMap R B r)) : ringKrullDim A ≤ ringKrullDim B := by
  obtain ⟨r, hr, hn⟩ := hr
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).mpr hRB
  obtain ⟨q, hq, hrq⟩ := Ideal.exists_le_maximal (Ideal.span {algebraMap R B r}) (fun he => hn (Ideal.span_singleton_eq_top.mp he))
  have hq' : q.under R ≠ ⊥ := fun he => hr (show r ∈ (⊥ : Ideal R) from he ▸ hrq (Ideal.mem_span_singleton_self _))
  obtain ⟨n, hn', hd⟩ := normalizedSpecial q hq'
  have hRA : Function.Injective (algebraMap R A) := by
    intro x y h
    apply hRB
    rw [← j.commutes x, ← j.commutes y, h]
  exact (capRank hRA n (boundIndep j hi hn')).1.trans hd

lemma chart (X : Scheme) (x : X) : ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U := by
  obtain ⟨U, hU, hx, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
    (show x ∈ (⊤ : X.Opens) from trivial)
  exact ⟨U, hx, hU⟩

lemma chartNonunit {X : Scheme} (a : X.presheaf.obj (Opposite.op ⊤)) (ha : ¬ IsUnit a) :
    ∃ U : X.Opens, IsAffineOpen U ∧ Nonempty U ∧
      ¬ IsUnit ((X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom a) := by
  have he : ∃ x : X, x ∉ X.basicOpen a := by
    by_contra! he
    apply ha
    apply X.toLocallyRingedSpace.toRingedSpace.isUnit_of_isUnit_germ ⊤ a
    intro x hx
    exact (X.mem_basicOpen_top a x).mp (he x)
  obtain ⟨x, hx⟩ := he
  obtain ⟨U, hxU, hU⟩ := chart X x
  refine ⟨U, hU, ⟨⟨x, hxU⟩⟩, ?_⟩
  intro hu
  apply hx
  have h' := X.basicOpen_of_isUnit hu
  rw [X.basicOpen_res] at h'
  exact (show x ∈ U ⊓ X.basicOpen a from h'.symm ▸ hxU).2

lemma chartDim {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U) :
    ringKrullDim (X.presheaf.obj (Opposite.op U)) ≤ topologicalKrullDim X := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact (hU.isoSpec.inv ≫ U.ι).isOpenEmbedding.isInducing.topologicalKrullDim_le

lemma fieldCase {R A B K : Type u} [CommRing R] [CommRing A] [CommRing B] [Field K]
    [IsDomain A] [IsDomain B] [Algebra R A] [Algebra R B] [Algebra R K]
    (i : A →ₐ[R] B) (hi : Function.Injective i) (f : K →+* A)
    (hf : f.comp (algebraMap R K) = algebraMap R A) [Algebra.FiniteType R B] :
    ringKrullDim A ≤ ringKrullDim B := by
  let : Algebra K A := f.toAlgebra
  let : Algebra K B := (i.toRingHom.comp f).toAlgebra
  have : IsScalarTower R K B := by
    apply IsScalarTower.of_algebraMap_eq'
    change algebraMap R B = i.toRingHom.comp (f.comp (algebraMap R K))
    exact hf.symm ▸ i.comp_algebraMap.symm
  have : Algebra.FiniteType K B := Algebra.FiniteType.of_restrictScalars_finiteType R K B
  exact compareField (⟨i.toRingHom, fun _ => rfl⟩ : A →ₐ[K] B) hi

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_331271.main := by
  intro R _ _ _ hR X _ f _
  classical
  let A := ↥(X.presheaf.obj (Opposite.op ⊤))
  have : Nonempty ↥(⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  have : IsDomain A := inferInstance
  let a : R →+* A := f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  let : Algebra R A := a.toAlgebra
  have hchart : ∀ (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U],
      let i := (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom
      letI : Algebra R ↥(X.presheaf.obj (Opposite.op U)) := (i.comp a).toAlgebra
      Algebra.FiniteType R ↥(X.presheaf.obj (Opposite.op U)) ∧ Function.Injective i := by
    intro U hU _ i
    let hle : U ≤ (TopologicalSpace.Opens.map f.base).obj (⊤ : (Spec (CommRingCat.of R)).Opens) := by simp
    let e := (Scheme.ΓSpecIso (CommRingCat.of R)).inv
    have h := f.finiteType_appLE (isAffineOpen_top _) hU hle
    have hh := h.comp (RingHom.FiniteType.of_surjective e.hom (ConcreteCategory.bijective_of_isIso e).surjective)
    exact ⟨hh, map_injective_of_isIntegral X _⟩
  have reduceField : ∀ (K : Type _) [Field K] [Algebra R K] (g : K →+* A),
      g.comp (algebraMap R K) = a → ringKrullDim A ≤ topologicalKrullDim X := by
    intro K _ _ g hg
    obtain ⟨U, hxU, hU⟩ := OMA.chart X (Classical.arbitrary X)
    have : Nonempty U := ⟨⟨_, hxU⟩⟩
    let B := ↥(X.presheaf.obj (Opposite.op U))
    have : IsDomain B := inferInstance
    let i := (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom
    let : Algebra R B := (i.comp a).toAlgebra
    obtain ⟨hf, hi⟩ := hchart U hU
    let j : A →ₐ[R] B := ⟨i, fun _ => rfl⟩
    exact (OMA.fieldCase j hi g hg).trans (OMA.chartDim hU)
  by_cases hinj : Function.Injective a
  · by_cases hu : ∀ r : R, r ≠ 0 → IsUnit (a r)
    · let g : FractionRing R →+* A := IsLocalization.lift (M := nonZeroDivisors R)
        (fun s => hu s.1 (mem_nonZeroDivisors_iff_ne_zero.mp s.2))
      apply reduceField (FractionRing R) g
      exact IsLocalization.lift_comp _
    · push Not at hu
      obtain ⟨r, hr, hr'⟩ := hu
      obtain ⟨U, hU, hUn, hbad⟩ := OMA.chartNonunit (a r) hr'
      let B := ↥(X.presheaf.obj (Opposite.op U))
      have : IsDomain B := inferInstance
      let i := (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom
      let : Algebra R B := (i.comp a).toAlgebra
      obtain ⟨hf, hi⟩ := hchart U hU
      let j : A →ₐ[R] B := ⟨i, fun _ => rfl⟩
      exact (OMA.compareSpecial j hi (hi.comp hinj) ⟨r, hr, hbad⟩).trans (OMA.chartDim hU)
  · let p := RingHom.ker a
    have : p.IsPrime := RingHom.ker_isPrime a
    have hp : p ≠ ⊥ := fun he => hinj ((RingHom.injective_iff_ker_eq_bot _).mpr he)
    have : p.IsMaximal := OMA.pidMax p hp
    let : Field (R ⧸ p) := Ideal.Quotient.field p
    apply reduceField (R ⧸ p) (Ideal.Quotient.lift p a (fun _ h => h))
    rfl
