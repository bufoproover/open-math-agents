import OMAStatements.S_mo_331379

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OMA.S_mo_331379

namespace OMA.Aux331
open RingTheory.Sequence
open scoped Pointwise
universe u

noncomputable abbrev Sec (R : CommRingCat.{u}) (U : (Spec R).Opens) := ↑((Spec R).presheaf.obj (Opposite.op U))
abbrev Pt {R : CommRingCat.{u}} {U : (Spec R).Opens} (x : U) : PrimeSpectrum R := x.1

lemma mem_nv {R : CommRingCat.{u}} {U : (Spec R).Opens} {a : R} :
    a ∈ nonvanishing R U ↔ ∀ x : U, a ∉ (Pt x).asIdeal := by
  simp only [nonvanishing, Submonoid.mem_iInf]
  rfl

lemma reg_zero {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] (x : A) :
    IsSMulRegular M x ↔ ∀ a : M, x • a = 0 → a = 0 := by
  constructor
  · intro h a ha
    exact h (ha.trans (smul_zero _).symm)
  · intro h a b hab
    change x • a = x • b at hab
    apply sub_eq_zero.mp
    exact h (a-b) (by rw [smul_sub, hab, sub_self])

lemma span_mul_mem {A : Type*} [CommRing A] (x : A) :
    (x • (⊤ : Submodule A A)) = (Ideal.span {x} : Submodule A A) := by
  ext a
  rw [Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_singleton]
  simp [dvd_def, smul_eq_mul, eq_comm]

lemma reg_div {A : Type*} [CommRing A] (x y : A) :
    IsSMulRegular (A ⧸ Ideal.span {x}) y ↔ (∀ a : A, x ∣ y * a → x ∣ a) := by
  rw [reg_zero]
  let I : Ideal A := Ideal.span {x}
  change (∀ a : A ⧸ I, y • a = 0 → a = 0) ↔ _
  have hq (a : A) : Ideal.Quotient.mk I a = 0 ↔ x ∣ a :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hm (a : A) : y • Ideal.Quotient.mk I a = Ideal.Quotient.mk I (y*a) :=
    (Submodule.Quotient.mk_smul I y a).symm
  constructor
  · intro h a ha
    exact (hq _).mp (h _ ((hm _).trans ((hq _).mpr ha)))
  · intro h a ha
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hm] at ha
    exact (hq _).mpr (h _ ((hq _).mp ha))

lemma weak_pair {A : Type*} [CommRing A] (x y : A) :
    IsWeaklyRegular A [x,y] ↔
    (∀ a : A, x * a = 0 → a = 0) ∧ (∀ a : A, x ∣ y * a → x ∣ a) := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff, reg_zero]
  unfold QuotSMulTop
  rw [span_mul_mem]
  exact and_congr_right' (reg_div x y)

lemma max_mem {R : Type*} [CommRing R] (p : PrimeSpectrum R) (a : R) :
    algebraMap R (Localization.AtPrime p.asIdeal) a ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal) ↔ a ∈ p.asIdeal := by
  change a ∈ Ideal.under R (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)) ↔ _
  exact Iff.of_eq (congrArg (fun I : Ideal R => a ∈ I)
    (IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime p.asIdeal) p.asIdeal))

lemma numer {R : Type*} [CommRing R] (p : PrimeSpectrum R) (z : Localization.AtPrime p.asIdeal)
    (hz : z ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)) :
    ∃ a ∈ p.asIdeal, ∃ d : p.asIdeal.primeCompl, z * algebraMap R (Localization.AtPrime p.asIdeal) (d : R) =
      algebraMap R (Localization.AtPrime p.asIdeal) a := by
  obtain ⟨⟨a,d⟩, h⟩ := IsLocalization.surj p.asIdeal.primeCompl z
  refine ⟨a, (max_mem p a).mp ?_, d, h⟩
  rw [← h]
  exact Ideal.mul_mem_right _ _ hz

lemma pair_num {R : Type*} [CommRing R] (p : PrimeSpectrum R) (h : ¬ depthAtMostOne p) :
    ∃ x ∈ p.asIdeal, ∃ y ∈ p.asIdeal,
      let A := Localization.AtPrime p.asIdeal
      let f := algebraMap R A
      (∀ a : A, f x * a = 0 → a = 0) ∧ (∀ a : A, f x ∣ f y * a → f x ∣ a) := by
  classical
  unfold depthAtMostOne at h
  obtain ⟨u,v,hu,hv,hreg⟩ := not_not.mp h
  obtain ⟨x,hx,d,hd⟩ := numer p u hu
  obtain ⟨y,hy,e,he⟩ := numer p v hv
  obtain ⟨h₁,h₂⟩ := (weak_pair _ _).mp hreg.toIsWeaklyRegular
  refine ⟨x,hx,y,hy,?_,?_⟩
  · intro a ha
    rw [← hd, mul_right_comm] at ha
    exact h₁ a ((IsLocalization.map_units _ d).mul_right_cancel (ha.trans (zero_mul _).symm))
  · intro a ha
    rw [← hd, ← he, mul_right_comm v] at ha
    have hdvd : u ∣ v*a := (IsLocalization.map_units _ e).dvd_mul_right.mp ((dvd_mul_right u _).trans ha)
    rw [← hd]
    exact (IsLocalization.map_units _ d).mul_right_dvd.mpr (h₂ _ hdvd)

lemma socle {A M : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    (h : ∀ x ∈ IsLocalRing.maximalIdeal A, ¬ IsSMulRegular M x) :
    ∃ m : M, m ≠ 0 ∧ ∀ x ∈ IsLocalRing.maximalIdeal A, x • m = 0 := by
  classical
  have hs : (↑(IsLocalRing.maximalIdeal A) : Set A) ⊆ ⋃ p ∈ associatedPrimes A M, (p : Set A) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    intro x hx
    specialize h x hx
    rw [reg_zero] at h
    push Not at h
    obtain ⟨m, hm, hn⟩ := h
    exact ⟨m, hn, hm⟩
  obtain ⟨P, hP, hle⟩ := (Ideal.subset_union_prime_finite (associatedPrimes.finite A M)
    (⊤ : Ideal A) ⊤ (fun i hi _ _ => (show IsAssociatedPrime i M from hi).isPrime)).mp hs
  have he : IsLocalRing.maximalIdeal A = P :=
    (IsLocalRing.maximalIdeal.isMaximal A).eq_of_le
      (show IsAssociatedPrime P M from hP).isPrime.ne_top hle
  obtain ⟨hp, m, hm⟩ := isAssociatedPrime_iff.mp (show IsAssociatedPrime P M from hP)
  refine ⟨m, ?_, fun x hx => ?_⟩
  · intro hz
    apply hp.one_notMem
    rw [hm, Submodule.mem_colon]
    simp [hz]
  · rw [he, hm, Submodule.mem_colon] at hx
    simpa using hx m (Set.mem_singleton m)

lemma clearIdeal {R : Type*} [CommRing R] [IsNoetherianRing R] (S : Submonoid R) (I J : Ideal R)
    (h : ∀ a ∈ I, ∃ t : S, (t : R) * a ∈ J) : ∃ t : S, ∀ a ∈ I, (t : R) * a ∈ J := by
  classical
  obtain ⟨s, hs⟩ := I.fg_of_isNoetherianRing
  have hg (a : s) : ∃ t : S, (t : R) * (a : R) ∈ J := h a (hs ▸ Submodule.subset_span a.2)
  choose t ht using hg
  let d : S := ∏ a : s, t a
  have hh : I ≤ J.colon ({(d : R)} : Set R) := by
    rw [← hs, Ideal.span_le]
    intro b hb
    change b ∈ J.colon ({(d : R)} : Set R)
    rw [Submodule.mem_colon]
    intro c hc
    obtain rfl := Set.mem_singleton_iff.mp hc
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun a : s => t a) (Finset.mem_univ (⟨b,hb⟩ : s))
    change d = t ⟨b,hb⟩ * e at he
    rw [he]
    simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using J.mul_mem_left (e : R) (ht ⟨b,hb⟩)
  exact ⟨d, fun a ha => by simpa [Submodule.mem_colon, smul_eq_mul, mul_comm] using hh ha⟩

lemma clear_ann {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsNoetherianRing R]
    (S : Submonoid R) [IsLocalization S A] (x : R)
    (hx : ∀ a : A, algebraMap R A x * a = 0 → a = 0) :
    ∃ t : S, ∀ a : R, x * a = 0 → (t : R) * a = 0 := by
  let I := (⊥ : Ideal R).colon {x}
  have hI (a : R) : a ∈ I ↔ x * a = 0 := by simp [I, Submodule.mem_colon, smul_eq_mul, mul_comm]
  obtain ⟨t, ht⟩ := clearIdeal S I ⊥ (fun a ha => by
    apply (IsLocalization.map_eq_zero_iff S A a).mp
    apply hx
    rw [← map_mul, (hI a).mp ha, map_zero])
  exact ⟨t, fun a ha => ht a ((hI a).mpr ha)⟩

lemma dvd_clear {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (S : Submonoid R) [IsLocalization S A] (x c : R)
    (h : algebraMap R A x ∣ algebraMap R A c) : ∃ t : S, x ∣ (t : R) * c := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨⟨a,d⟩, h⟩ := IsLocalization.surj S z
  have eq : algebraMap R A (c * (d : R)) = algebraMap R A (x*a) := by
    rw [map_mul, map_mul, hz, mul_assoc, h]
  obtain ⟨e, he⟩ := (IsLocalization.eq_iff_exists S A).mp eq
  refine ⟨e*d, (e : R)*a, ?_⟩
  calc
    ((e*d : S) : R) * c = (e : R) * (c * (d : R)) := by change ((e : R) * (d : R)) * c = _; ring
    _ = (e : R) * (x*a) := he
    _ = x * ((e : R) * a) := by ring

lemma ann_transfer {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (S : Submonoid R) [IsLocalization S A] (x t : R) (h : ∀ a, x*a=0 → t*a=0)
    (z : A) (hz : algebraMap R A x * z = 0) : algebraMap R A t * z = 0 := by
  let f := algebraMap R A
  obtain ⟨⟨a,d⟩, ha⟩ := IsLocalization.surj S z
  change z * f (d : R) = f a at ha
  have hxa : f (x*a) = 0 := by
    change f x * z = 0 at hz
    rw [map_mul, ← ha, ← mul_assoc, hz, zero_mul]
  obtain ⟨b,hb⟩ := (IsLocalization.map_eq_zero_iff S A _).mp hxa
  have hta : f (t*a) = 0 := (IsLocalization.map_eq_zero_iff S A _).mpr ⟨b, by
    have h' := h ((b : R)*a) (by simpa [mul_left_comm, mul_assoc] using hb)
    simpa [mul_left_comm, mul_assoc] using h'⟩
  apply (IsLocalization.map_units A d).mul_right_cancel
  change (f t * z) * f d = 0 * f d
  rw [mul_assoc, ha, ← map_mul, hta, zero_mul]

abbrev ann {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (m : M) : Ideal R := (⊥ : Submodule R M).colon {m}
lemma mem_ann {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (m : M) (r : R) :
    r ∈ ann (R := R) m ↔ r • m = 0 := by simp [ann, Submodule.mem_colon]

lemma max_ann {R M : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    (S : Submonoid R) (h : ∃ m : M, ∀ s : S, (s : R) • m ≠ 0) :
    ∃ m : M, (ann (R := R) m).IsPrime ∧ ∀ s : S, (s : R) ∉ ann (R := R) m := by
  classical
  let P (I : Ideal R) := ∃ m : M, I = ann (R := R) m ∧ ∀ s : S, (s : R) ∉ I
  have he : ∃ I, P I := by
    obtain ⟨m, hm⟩ := h
    exact ⟨ann m, m, rfl, fun s hs => hm s ((mem_ann _ _).mp hs)⟩
  obtain ⟨I, hI, hmax⟩ := wellFounded_gt.has_min P he
  obtain ⟨m, rfl, hm⟩ := hI
  have le_ann (b : R) : ann (R := R) m ≤ ann (R := R) (b • m) := by
    intro r hr
    rw [mem_ann, smul_comm, (mem_ann _ _).mp hr, smul_zero]
  have eq_ann (b : R) (hb : ∀ s : S, (s : R) ∉ ann (R := R) (b • m)) :
      ann (R := R) m = ann (R := R) (b • m) := by
    by_contra hn
    exact hmax _ ⟨_, rfl, hb⟩ (lt_of_le_of_ne (le_ann b) hn)
  have sat (s : S) (b : R) (hb : (s : R) * b ∈ ann (R := R) m) : b ∈ ann (R := R) m := by
    rw [eq_ann (s : R) (fun t ht => hm (t*s) (by
      rw [mem_ann] at ht ⊢
      exact (mul_smul _ _ _).trans ht))]
    rw [mem_ann, ← mul_smul, mul_comm]
    exact (mem_ann _ _).mp hb
  refine ⟨m, ⟨?_, ?_⟩, hm⟩
  · intro ht
    exact hm 1 (by simp [ht])
  · intro a b hab
    by_cases hb : b ∈ ann (R := R) m
    · exact Or.inr hb
    · left
      rw [eq_ann b (fun s hs => hb (sat s b ((mem_ann _ _).mpr ((mul_smul _ _ _).trans ((mem_ann _ _).mp hs))))), mem_ann, ← mul_smul]
      exact (mem_ann _ _).mp hab

lemma denom_at {R : CommRingCat.{u}} [IsNoetherianRing R] {U : (Spec R).Opens}
    (s : Sec R U) (q : U) : ∃ d : R, d ∉ (Pt q).asIdeal ∧
      ∃ a : R, restrictGlobal R U d * s = restrictGlobal R U a := by
  obtain ⟨g, hq, hU, b, hb⟩ := StructureSheaf.exists_const (M := R) U s q.1 q.2
  let G := restrictGlobal R U g
  have he : (Spec R).basicOpen G = PrimeSpectrum.basicOpen g := by
    change (Spec R).basicOpen ((ConcreteCategory.hom ((Spec R).presheaf.map (Opens.leTop U).op))
      ((ConcreteCategory.hom (Scheme.ΓSpecIso R).inv) g)) = _
    rw [Scheme.basicOpen_res, basicOpen_eq_of_affine]
    exact inf_eq_right.mpr hU
  have hres (V : (Spec R).Opens) (e : V ≤ U) (hV : V = PrimeSpectrum.basicOpen g) :
      (ConcreteCategory.hom ((Spec R).presheaf.map e.hom.op)) (G * s) =
      (ConcreteCategory.hom ((Spec R).presheaf.map e.hom.op)) (restrictGlobal R U b) := by
    subst V
    apply Subtype.ext
    funext x
    have hb' := congrArg (fun z => z.1 x) hb
    change LocalizedModule.mk b ⟨g, x.2⟩ = s.1 ⟨x.1, hU x.2⟩ at hb'
    let p : PrimeSpectrum R := x.1
    change (algebraMap R (Localization.AtPrime p.asIdeal)) g * s.1 ⟨x.1, hU x.2⟩ =
      (algebraMap R (Localization.AtPrime p.asIdeal)) b
    rw [← hb']
    change _ * Localization.mk b _ = _
    rw [Localization.mk_eq_mk', mul_comm]
    exact IsLocalization.mk'_spec _ _ _
  let : NoetherianSpace (Spec R) := inferInstanceAs (NoetherianSpace (PrimeSpectrum R))
  obtain ⟨n, hn⟩ := exists_of_res_eq_of_qcqs (s := G)
    (NoetherianSpace.isCompact U.carrier) (by
      intro A B hA hB hAc hBc hBc' hBc''
      exact NoetherianSpace.isCompact (A ∩ B))
    (hres _ ((Spec R).basicOpen_le G) he)
  refine ⟨g ^ (n+1), (Pt q).asIdeal.primeCompl.pow_mem hq _, g ^ n * b, ?_⟩
  rw [map_mul, map_pow, map_pow, pow_succ, mul_assoc]
  exact hn

lemma glue_div {R : CommRingCat.{u}} {U : (Spec R).Opens} (p : PrimeSpectrum R) (x c t : R)
    (hU : ∀ q : U, ∃ d ∈ p.asIdeal, d ∉ (Pt q).asIdeal)
    (h : ∀ d ∈ p.asIdeal, x ∣ d * c)
    (ht : ∀ a, x * a = 0 → t * a = 0) :
    ∃ s : Sec R U, restrictGlobal R U x * s = restrictGlobal R U (t*c) := by
  classical
  choose d hdp hd using hU
  have ha (q : U) : ∃ a, d q * c = x * a := h _ (hdp q)
  choose a ha using ha
  have comp (q r : U) : d r * (t * a q) = d q * (t * a r) := by
    have hz : x * (d r * a q - d q * a r) = 0 := by
      linear_combination -d r * ha q + d q * ha r
    linear_combination ht _ hz
  let v (q : U) : StructureSheaf.Localizations R (Pt q) := LocalizedModule.mk (t*a q) ⟨d q, hd q⟩
  have hv : (StructureSheaf.isLocallyFraction R R).pred v := by
    intro q
    let D : Opens (PrimeSpectrum R) := PrimeSpectrum.basicOpen (d q)
    let V : (Spec R).Opens := U ⊓ D
    refine ⟨V, ⟨q.2, hd q⟩, homOfLE inf_le_left, t*a q, d q, ?_⟩
    intro r
    let r' : U := ⟨r.1, r.2.1⟩
    refine ⟨r.2.2, ?_⟩
    change LocalizedModule.mk (t*a r') ⟨d r',hd r'⟩ = LocalizedModule.mk (t*a q) ⟨d q,r.2.2⟩
    apply LocalizedModule.mk_eq.mpr
    refine ⟨1, ?_⟩
    simpa [Submonoid.smul_def, smul_eq_mul] using comp r' q
  refine ⟨⟨v,hv⟩, Subtype.ext (funext fun q => ?_)⟩
  let A := Localization.AtPrime (Pt q).asIdeal
  let f := algebraMap R A
  let D : (Pt q).asIdeal.primeCompl := ⟨d q,hd q⟩
  change f x * Localization.mk (t*a q) D = f (t*c)
  rw [Localization.mk_eq_mk']
  apply (IsLocalization.map_units A D).mul_right_cancel
  rw [mul_assoc, IsLocalization.mk'_spec, ← map_mul, ← map_mul]
  congr 1
  linear_combination -t * ha q

set_option maxHeartbeats 800000 in
lemma necessary (R : CommRingCat.{u}) [IsNoetherianRing R] (h : computesSections R)
    (p : PrimeSpectrum R) (hp : depthAtMostOne p) :
    ∃ a : R, (Ideal.span {a}).radical = p.asIdeal := by
  classical
  let U : (Spec R).Opens := ⟨(PrimeSpectrum.zeroLocus (p.asIdeal : Set R))ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩
  let f := restrictGlobal R U
  let : Algebra R (Sec R U) := f.toAlgebra
  let S := nonvanishing R U
  have : IsLocalization S (Sec R U) := h U
  let A := Localization.AtPrime p.asIdeal
  let g := algebraMap R A
  have hU (q : U) : ∃ d ∈ p.asIdeal, d ∉ (Pt q).asIdeal := by
    have hq : ¬ p.asIdeal ≤ (Pt q).asIdeal := q.2
    by_contra! hd
    exact hq (fun a ha => hd a ha)
  by_contra hn
  have hdis (s : S) : (s : R) ∉ p.asIdeal := by
    intro hs
    apply hn
    refine ⟨s, le_antisymm ?_ ?_⟩
    · have hle : Ideal.span ({(s : R)} : Set R) ≤ p.asIdeal := Ideal.span_le.mpr (by simpa using hs)
      exact (Ideal.radical_mono hle).trans_eq p.isPrime.radical
    · apply (PrimeSpectrum.zeroLocus_subset_zeroLocus_iff _ _).mp
      intro q hq
      by_contra hq'
      have hqu : (show (Spec R) from q) ∈ U := hq'
      exact (mem_nv.mp s.2 ⟨q,hqu⟩) (hq (Ideal.subset_span (Set.mem_singleton _)))
  have hu (s : S) : IsUnit (g (s : R)) := IsLocalization.map_units A (⟨s,hdis s⟩ : p.asIdeal.primeCompl)
  let F : Sec R U →+* A := IsLocalization.lift hu
  have hF (a : R) : F (f a) = g a := IsLocalization.lift_eq hu a
  have inj_p (c : R) (hc : ∀ r ∈ p.asIdeal, g (r*c) = 0) : g c = 0 := by
    obtain ⟨t,ht⟩ := clearIdeal p.asIdeal.primeCompl p.asIdeal ((⊥ : Ideal R).colon ({c} : Set R)) (fun r hr => by
      obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl A (r*c)).mp (hc r hr)
      exact ⟨s, by simpa [Submodule.mem_colon, smul_eq_mul, mul_assoc] using hs⟩)
    have hz : f ((t : R)*c) = 0 := by
      apply Subtype.ext
      funext q
      let Q := Localization.AtPrime (Pt q).asIdeal
      let fq := algebraMap R Q
      change fq ((t : R)*c) = 0
      obtain ⟨d,hd,hd'⟩ := hU q
      apply (IsLocalization.map_eq_zero_iff (Pt q).asIdeal.primeCompl Q _).mpr
      exact ⟨⟨d,hd'⟩, by simpa [Submodule.mem_colon, smul_eq_mul, mul_assoc, mul_left_comm] using ht d hd⟩
    have hgc := congrArg F hz
    change F (f _) = F 0 at hgc
    rw [hF, map_zero, map_mul, mul_comm] at hgc
    exact (IsLocalization.map_units A t).mul_right_cancel (hgc.trans (zero_mul _).symm)
  have div_p (x c : R) (hx : ∀ a : A, g x*a=0 → a=0)
      (hc : ∀ r ∈ p.asIdeal, g x ∣ g (r*c)) : g x ∣ g c := by
    obtain ⟨t,ht⟩ := clearIdeal p.asIdeal.primeCompl p.asIdeal ((Ideal.span {x}).colon ({c} : Set R)) (fun r hr => by
      obtain ⟨s,hs⟩ := dvd_clear p.asIdeal.primeCompl x (r*c) (hc r hr)
      exact ⟨s, by simpa [Submodule.mem_colon, smul_eq_mul, Ideal.mem_span_singleton, mul_assoc] using hs⟩)
    obtain ⟨e,he⟩ := clear_ann p.asIdeal.primeCompl x hx
    obtain ⟨b,hb⟩ := glue_div p x ((t : R)*c) e hU (fun r hr => by
      simpa [Submodule.mem_colon, smul_eq_mul, Ideal.mem_span_singleton, mul_assoc, mul_left_comm] using ht r hr) he
    have eq := congrArg F hb
    change F (f x * b) = F (f _) at eq
    rw [map_mul, hF, hF, map_mul, map_mul] at eq
    have hd : g x ∣ (g c * g (t : R)) * g (e : R) := ⟨F b, by simpa [mul_comm, mul_left_comm, mul_assoc] using eq.symm⟩
    exact (IsLocalization.map_units A t).dvd_mul_right.mp ((IsLocalization.map_units A e).dvd_mul_right.mp hd)
  have e1 : ∃ x ∈ IsLocalRing.maximalIdeal A, IsSMulRegular A x := by
    by_contra! he
    obtain ⟨z,hz,hz'⟩ := socle he
    obtain ⟨⟨c,d⟩,hd⟩ := IsLocalization.surj p.asIdeal.primeCompl z
    change z * g (d : R) = g c at hd
    apply hz
    have hzero : g c = 0 := inj_p c (fun r hr => by
      have eq : g r * z = 0 := hz' (g r) ((max_mem p r).mpr hr)
      rw [map_mul, ← hd, ← mul_assoc, eq, zero_mul])
    exact (IsLocalization.map_units A d).mul_right_cancel ((hd.trans hzero).trans (zero_mul _).symm)
  obtain ⟨z,hz,hreg⟩ := e1
  obtain ⟨x,hxp,d,hd⟩ := numer p z hz
  have hx (a : A) (ha : g x * a = 0) : a = 0 := by
    change z * g (d : R) = g x at hd
    rw [← hd, mul_right_comm] at ha
    exact (reg_zero z).mp hreg a ((IsLocalization.map_units A d).mul_right_cancel (ha.trans (zero_mul _).symm))
  have e2 : ∃ y ∈ IsLocalRing.maximalIdeal A, IsSMulRegular (A ⧸ Ideal.span {g x}) y := by
    by_contra! he
    obtain ⟨q,hq,hq'⟩ := socle he
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨⟨c,d⟩,hd⟩ := IsLocalization.surj p.asIdeal.primeCompl a
    change a * g (d : R) = g c at hd
    let I : Ideal A := Ideal.span {g x}
    apply hq
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    apply (IsLocalization.map_units A d).dvd_mul_right.mp
    rw [hd]
    apply div_p x c hx
    intro r hr
    have hzero : Ideal.Quotient.mk I (g r * a) = 0 := hq' (g r) ((max_mem p r).mpr hr)
    have hv := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
    rw [map_mul, ← hd, ← mul_assoc]
    exact dvd_mul_of_dvd_left hv _
  obtain ⟨y,hy,hyreg⟩ := e2
  apply hp
  refine ⟨g x, y, (max_mem p x).mpr hxp, hy, ?_⟩
  apply IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal
  · intro r hr
    have hxy : r = g x ∨ r = y := by simpa using hr
    rcases hxy with rfl | rfl
    · exact (max_mem p x).mpr hxp
    · exact hy
  · exact (weak_pair _ _).mpr ⟨hx, (reg_div _ _).mp hyreg⟩

set_option maxHeartbeats 800000 in
lemma sufficient (R : CommRingCat.{u}) [IsNoetherianRing R]
    (H : ∀ p : PrimeSpectrum R, depthAtMostOne p → ∃ a : R, (Ideal.span {a}).radical = p.asIdeal) : computesSections R := by
  classical
  intro U
  let B : Type u := Sec R U
  let f := restrictGlobal R U
  let : Algebra R B := f.toAlgebra
  let S := nonvanishing R U
  have hit (p : PrimeSpectrum R) (hp : depthAtMostOne p) (hU : ∀ q : U, ¬ p.asIdeal ≤ (Pt q).asIdeal) :
      ∃ s : S, (s : R) ∈ p.asIdeal := by
    obtain ⟨a,ha⟩ := H p hp
    have hmem : a ∈ (Ideal.span ({a} : Set R)).radical := Ideal.le_radical (Ideal.subset_span (Set.mem_singleton _))
    refine ⟨⟨a, mem_nv.mpr (fun q hq => hU q ?_)⟩, ha ▸ hmem⟩
    have hle : Ideal.span ({a} : Set R) ≤ (Pt q).asIdeal := Ideal.span_le.mpr (by simpa using hq)
    exact ha ▸ (Ideal.radical_mono hle).trans_eq (Pt q).isPrime.radical
  have ker (a : R) (ha : f a = 0) : ∃ t : S, (t : R) * a = 0 := by
    by_contra! hbad
    let K := (Algebra.linearMap R B).ker
    have hb : ∃ z : K, ∀ t : S, (t : R) • z ≠ 0 := by
      refine ⟨⟨a,ha⟩, fun t ht => hbad t ?_⟩
      exact congrArg Subtype.val ht
    obtain ⟨z,hz,hd⟩ := max_ann S hb
    let p : PrimeSpectrum R := ⟨ann (R := R) z,hz⟩
    have hcond (r : R) : r ∈ p.asIdeal ↔ r * (z : R) = 0 := by
      rw [show p.asIdeal = ann (R := R) z from rfl, mem_ann]
      exact ⟨fun h => congrArg Subtype.val h, fun h => by apply Subtype.ext; exact h⟩
    have dep : depthAtMostOne p := by
      by_contra hn
      obtain ⟨x,hx,y,hy,hr,hry⟩ := pair_num p hn
      let A := Localization.AtPrime p.asIdeal
      let g := algebraMap R A
      have hza : g (z : R) = 0 := hr _ (by change g x * g (z : R) = 0; rw [← map_mul, (hcond _).mp hx, map_zero])
      obtain ⟨t,ht⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl A _).mp hza
      exact t.2 ((hcond _).mpr ht)
    obtain ⟨s,hs⟩ := hit p dep (fun q hle => by
      have eq : f (z : R) = 0 := z.2
      have eq' := congrArg (fun b : Sec R U => b.1 q) eq
      let A := Localization.AtPrime (Pt q).asIdeal
      change algebraMap R A (z : R) = 0 at eq'
      obtain ⟨t,ht⟩ := (IsLocalization.map_eq_zero_iff (Pt q).asIdeal.primeCompl A _).mp eq'
      exact t.2 (hle ((hcond _).mpr ht)))
    exact hd s hs
  have surj (b : B) : ∃ t : S, ∃ a : R, f (t : R) * b = f a := by
    by_contra! hbad
    let Im := (Algebra.linearMap R B).range
    let Q := B ⧸ Im
    let q : B →ₗ[R] Q := Im.mkQ
    have hcond (b : B) (r : R) : r ∈ ann (R := R) (q b) ↔ ∃ a : R, f r * b = f a := by
      rw [mem_ann, ← map_smul, show q (r • b) = Submodule.Quotient.mk (r • b) from rfl, Submodule.Quotient.mk_eq_zero]
      change f r * b ∈ (Algebra.linearMap R B).range ↔ _
      rw [LinearMap.mem_range]
      exact exists_congr (fun a => eq_comm)
    have hb : ∃ w : Q, ∀ t : S, (t : R) • w ≠ 0 := ⟨q b, fun t ht => by
      obtain ⟨a,ha⟩ := (hcond _ _).mp ((mem_ann _ _).mpr ht)
      exact hbad t a ha⟩
    obtain ⟨w,hw,hd⟩ := max_ann S hb
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective Im w
    let p : PrimeSpectrum R := ⟨ann (R := R) (q v),hw⟩
    haveI : p.asIdeal.IsPrime := p.isPrime
    have hp (r : R) : r ∈ p.asIdeal ↔ ∃ a : R, f r * v = f a := hcond v r
    have dep : depthAtMostOne p := by
      by_contra hn
      obtain ⟨x,hx,y,hy,hr,hry⟩ := pair_num p hn
      obtain ⟨a,ha⟩ := (hp _).mp hx
      obtain ⟨b,hb⟩ := (hp _).mp hy
      have hz : f (y*a - x*b) = 0 := by
        rw [map_sub, map_mul, map_mul, ← ha, ← hb]
        ring
      obtain ⟨s,hs⟩ := ker _ hz
      let A := Localization.AtPrime p.asIdeal
      let g := algebraMap R A
      have eq : g y * g a = g x * g b := by
        apply sub_eq_zero.mp
        rw [← map_mul, ← map_mul, ← map_sub]
        exact (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl A _).mpr ⟨⟨s, hd s⟩, hs⟩
      have hdiv : g x ∣ g a := hry _ ⟨g b,eq⟩
      obtain ⟨d,c,hc⟩ := dvd_clear p.asIdeal.primeCompl x a hdiv
      obtain ⟨t,ht⟩ := clear_ann p.asIdeal.primeCompl x hr
      have hz' : f x * (f (d : R)*v - f c) = 0 := by
        rw [mul_sub, mul_left_comm, ha, ← map_mul, ← map_mul, hc, sub_self]
      have ht' : f (t : R) * (f (d : R)*v - f c) = 0 := by
        apply Subtype.ext
        funext z
        have eqz := congrArg (fun b : Sec R U => b.1 z) hz'
        exact ann_transfer (Pt z).asIdeal.primeCompl x t ht _ eqz
      have htd : ((t*d : p.asIdeal.primeCompl) : R) ∈ p.asIdeal := (hp _).mpr ⟨(t : R)*c, by
        change f ((t : R) * d) * v = f ((t : R)*c)
        rw [map_mul, map_mul, mul_assoc]
        apply sub_eq_zero.mp
        rwa [← mul_sub]⟩
      exact (t*d).2 htd
    obtain ⟨s,hs⟩ := hit p dep (fun z hle => by
      obtain ⟨r,hr,a,ha⟩ := denom_at v z
      exact hr (hle ((hp _).mpr ⟨a,ha⟩)))
    exact hd s hs
  refine ⟨?_, ?_, ?_⟩
  · intro s
    let b : B := StructureSheaf.const (1 : R) (s : R) U (fun q hq => mem_nv.mp s.2 ⟨q,hq⟩)
    refine IsUnit.of_mul_eq_one b ?_
    apply Subtype.ext
    funext z
    let A := Localization.AtPrime (Pt z).asIdeal
    let e : (Pt z).asIdeal.primeCompl := ⟨s, mem_nv.mp s.2 z⟩
    change algebraMap R A (s : R) * Localization.mk 1 e = 1
    rw [Localization.mk_eq_mk', mul_comm, IsLocalization.mk'_spec, map_one]
  · intro b
    obtain ⟨t,a,ha⟩ := surj b
    exact ⟨(a,t), (mul_comm _ _).trans ha⟩
  · intro a b hab
    change f a = f b at hab
    obtain ⟨t,ht⟩ := ker (a-b) (by rw [map_sub, hab, sub_self])
    exact ⟨t, sub_eq_zero.mp (by rwa [← mul_sub])⟩

end OMA.Aux331

theorem OMA.solution : type_of% @OMA.S_mo_331379.main := by
  intro R hR
  exact ⟨fun h p hp => OMA.Aux331.necessary R h p hp, OMA.Aux331.sufficient R⟩