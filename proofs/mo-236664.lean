import OMAStatements.S_mo_236664
open AlgebraicGeometry CategoryTheory OMA.S_mo_236664 MvPolynomial
open scoped Classical Topology
namespace Hartogs
section Divisor
variable {R : CommRingCat.{0}} [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
lemma singleOrd (x : Spec R) (hx : Order.coheight x = 1) : ∃ a : ↥(Spec R).functionField, a ≠ 0 ∧ ∀ y : Spec R, Scheme.ord a y = if y = x then 1 else 0 := by
  have xp : x.asIdeal.IsPrime := x.isPrime
  have hh := (idealHeight_eq_coheight R x).trans hx
  obtain ⟨a, ham, hpa⟩ := xp.exists_mem_prime_of_ne_bot (Ideal.ne_bot_of_height_eq_one hh)
  have ha := Ideal.eq_span_singleton_of_height_eq_one hh ham hpa
  have hn : algebraMap R (Spec R).functionField a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr hpa.ne_zero
  refine ⟨_,hn, fun y => ?_⟩
  let T := ↥((Spec R).presheaf.stalk y)
  letI : Algebra R T := StructureSheaf.stalkAlgebra _ _
  have yp : y.asIdeal.IsPrime := y.isPrime
  have loc : IsLocalization.AtPrime T y.asIdeal := StructureSheaf.IsLocalization.to_stalk _ _
  let m := algebraMap R T
  have ht : algebraMap T (Spec R).functionField (m a) = algebraMap R (Spec R).functionField a := by
    exact congrArg (fun f : R ⟶ (Spec R).functionField => f.hom a) (StructureSheaf.toStalk_stalkSpecializes (genericPoint_specializes y))
  have hm : m a ≠ 0 := fun h => hn (by rw [← ht,h,map_zero])
  by_cases hy : Order.coheight y = 1
  · haveI : Ring.KrullDimLE 1 T := krullDimLE_of_coheight_le hy.le
    rw [Scheme.ord_eq_iff hy hn, ← ht, Scheme.ordHom, Ring.ordFrac_eq_ord _ hm]
    by_cases hxy : y = x
    · rw [if_pos hxy]
      have hmap := IsLocalization.AtPrime.map_eq_maximalIdeal y.asIdeal T
      have hsp : Ideal.span {m a} = IsLocalRing.maximalIdeal T := by
        have hay : y.asIdeal = Ideal.span {a} := hxy ▸ ha
        simpa [hay, Ideal.map_span, m] using hmap
      have hmax : (Ideal.span {m a}).IsMaximal := hsp ▸ inferInstance
      have hlen : Ring.ord T (m a) = 1 := by
        rw [Ring.ord, Module.length_eq_one_iff, isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective (S := T ⧸ Ideal.span {m a}) Ideal.Quotient.mk_surjective]
        letI := Ideal.Quotient.field (Ideal.span {m a})
        infer_instance
      exact Ring.ordMonoidWithZeroHom_eq_coe T (mem_nonZeroDivisors_iff_ne_zero.mpr hm) (n := 1) hlen
    · rw [if_neg hxy]
      have hnot : a ∉ y.asIdeal := by
        intro hay
        have hspan := Ideal.eq_span_singleton_of_height_eq_one ((idealHeight_eq_coheight R y).trans hy) hay hpa
        exact hxy (PrimeSpectrum.ext (hspan.trans ha.symm))
      have hu := IsLocalization.map_units T (⟨a, hnot⟩ : y.asIdeal.primeCompl)
      exact Ring.ordMonoidWithZeroHom_eq_coe T (mem_nonZeroDivisors_iff_ne_zero.mpr hm) (n := 0) (Ring.ord_of_isUnit hu)
  · have hnxy : y ≠ x := fun e => hy (e ▸ hx)
    rw [Scheme.ord_eq_zero_of_coheight_neq_one hy, if_neg hnxy]
lemma trivialClass : HasTrivialWeilClassGroup (Spec R) := by
  intro D hD
  have hf : (Function.support D).Finite := by
    choose t ht hfin using fun x => D.supportLocallyFiniteWithinDomain x (Set.mem_univ x)
    obtain ⟨F,hF⟩ := CompactSpace.elim_nhds_subcover t ht
    apply (F.finite_toSet.biUnion fun x _ => hfin x).subset
    intro x hx
    obtain ⟨i, hi, hx'⟩ : ∃ i ∈ F, x ∈ t i := by simpa [← Set.mem_iUnion₂] using hF.ge (Set.mem_univ x)
    exact Set.mem_iUnion₂.mpr ⟨i,hi,hx',hx⟩
  let F := hf.toFinset
  have hF (x : Spec R) : x ∈ F ↔ D x ≠ 0 := Set.Finite.mem_toFinset _
  have ex (x : Spec R) (h : x ∈ F) := singleOrd x (by
    by_contra hh
    exact (hF x).mp h (hD x (by simpa [ringKrullDim_stalk_eq_coheight] using hh)))
  choose a hn ha using ex
  let b (x : Spec R) := if h : x ∈ F then a x h ^ D x else 1
  have hb (x : Spec R) : b x ≠ 0 := by
    by_cases h : x ∈ F
    · simpa only [b, dif_pos h] using zpow_ne_zero (D x) (hn x h)
    · simp [b,h]
  have hn' : ∏ x ∈ F, b x ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x _ => hb x)
  refine ⟨_,hn',fun y => ?_⟩
  by_cases hy : Order.coheight y = 1
  · rw [Scheme.ord_eq_iff hy hn', map_prod, Finset.prod_eq_single y]
    · by_cases h : y ∈ F
      · have he := (Scheme.ord_eq_iff hy (hn y h)).mp (ha y h y)
        simp [b,h,map_zpow₀,he, ← WithZero.coe_zpow]
        change D y • (1 : ℤ) = D y
        simp
      · simp [b,h,not_ne_iff.mp (h ∘ (hF y).mpr)]
    · intro x hx hxy
      have he := (Scheme.ord_eq_iff hy (hn x hx)).mp (ha x hx y)
      simp [b,hx,map_zpow₀,he,hxy.symm]
    · intro h; simp [b,h]
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one hy, hD y (by simpa [ringKrullDim_stalk_eq_coheight] using hy)]
end Divisor
abbrev I := Fin 3
abbrev J := Bool ⊕ (Bool × I)
abbrev P (σ : Type) := MvPolynomial σ ℂ
abbrev A := P I
abbrev B := P J
noncomputable abbrev s (k : Bool) : B := X (.inl k)
noncomputable abbrev v (k : Bool) (i : I) : B := X (.inr (k,i))
noncomputable def phi : A →+* B := (aeval (R := ℂ) (fun i => s false * v false i + s true * v true i)).toRingHom
noncomputable def coord {σ : Type} (F : Finset σ) : Ideal (P σ) := Ideal.span (X '' (F : Set σ))
lemma memcoord {σ : Type} (F : Finset σ) (i : σ) : X i ∈ coord F ↔ i ∈ F := by
  rw [coord, mem_ideal_span_X_image]; simp [support_X, Finsupp.single_apply]
lemma coordprime {σ : Type} (F : Finset σ) : (coord F).IsPrime := by
  let f : P σ →+* P σ := (aeval (R := ℂ) fun i => if i ∈ F then 0 else X i).toRingHom
  let q := Ideal.Quotient.mk (coord F)
  have eq : q.comp f = q := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [f,q]
    · intro i; by_cases hi : i ∈ F
      · simp [f,q,hi,Ideal.Quotient.eq_zero_iff_mem.mpr ((memcoord _ _).mpr hi)]
      · simp [f,q,hi]
  have eq' : coord F = RingHom.ker f := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩; simp [RingHom.mem_ker, f, show i ∈ F from hi]
    · intro a ha
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q a = 0
      rw [← RingHom.congr_fun eq a, RingHom.comp_apply, (RingHom.mem_ker.mp ha), map_zero]
  rw [eq']; exact RingHom.ker_isPrime f
lemma heightcoord {σ : Type} (F : Finset σ) [Finite σ] : (coord F).height = F.card := by
  have hp := coordprime F
  apply le_antisymm
  · apply (Ideal.height_le_spanRank_toENat (coord F) hp.ne_top).trans
    rw [coord, ← Finset.coe_image]
    have h : (Ideal.span ((F.image X : Finset (P σ)) : Set (P σ))).spanRank ≤ (F.image (X (R := ℂ))).card := by
      simpa using Submodule.spanRank_span_le_card (R := P σ) ((F.image X : Finset (P σ)) : Set (P σ))
    exact (Cardinal.toENat.monotone' h).trans (by simpa using (show (↑(F.image (X (R := ℂ))).card : ℕ∞) ≤ F.card by exact_mod_cast Finset.card_image_le))
  · clear hp
    induction F using Finset.induction_on with
    | empty => simp
    | insert i F hi ih =>
      have hp' := coordprime (insert i F)
      have hp := coordprime F
      have hlt : coord F < coord (insert i F) := by
        refine lt_of_le_of_ne (Ideal.span_mono <| Set.image_mono <| by simp) ?_
        intro e
        exact hi ((memcoord F i).mp (e ▸ (memcoord _ i).mpr (Finset.mem_insert_self ..)))
      have hh := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      exact le_trans (add_le_add ih le_rfl) hh
lemma heightBound {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.HasGoingDown R S] (Q : Ideal S) [Q.IsPrime] {n : ℕ} (h : Q.height ≤ n) : (Q.under R).height ≤ n := by
  induction n generalizing Q with
  | zero =>
    apply Ideal.height_le_iff.mpr
    intro p hp hlt
    obtain ⟨P,hPQ,hP,hPp⟩ := Ideal.exists_ideal_lt_liesOver_of_lt Q hlt
    simpa using (Ideal.height_le_iff.mp h P hP hPQ)
  | succ n ih =>
    apply Ideal.height_le_iff.mpr
    intro p hp hlt
    obtain ⟨P,hPQ,hP,hPp⟩ := Ideal.exists_ideal_lt_liesOver_of_lt Q hlt
    have h1 := Ideal.height_le_iff.mp h P hP hPQ
    have h2 : P.height ≤ n := ENat.lt_natCast_add_one_iff.mp (by simpa using h1)
    rw [hPp.over]
    exact (ih P h2).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
noncomputable abbrev F : Finset J := {.inl false,.inl true}
lemma notflat : ¬ phi.Flat := by
  intro h
  letI := phi.toAlgebra
  haveI : Module.Flat A B := h
  have hp := coordprime F
  have hle : coord (Finset.univ : Finset I) ≤ (coord F).under A := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    change phi (X i) ∈ coord F
    simp only [phi, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ((memcoord F _).mpr (by simp))) (Ideal.mul_mem_right _ _ ((memcoord F _).mpr (by simp)))
  have hh := Ideal.height_mono hle
  have hd := heightBound (R := A) (coord F) (heightcoord F).le
  have bad := hh.trans hd
  norm_num [heightcoord,F] at bad
abbrev D := MvPolynomial (Bool ⊕ I) A
noncomputable abbrev t (k : Bool) : D := X (.inl k)
noncomputable abbrev w (i : I) : D := X (.inr i)
noncomputable def incl (k : Bool) : D →+* B := eval₂Hom phi (Sum.elim s (v (!k)))
noncomputable abbrev L (k : Bool) := Localization.Away (t k)
noncomputable abbrev M (k : Bool) := Localization.Away (s k)
noncomputable abbrev l (k : Bool) := algebraMap D (L k)
noncomputable abbrev m (k : Bool) := algebraMap B (M k)
noncomputable def par (k : Bool) : B →+* L k := eval₂Hom (((l k).comp C).comp C)
  (Sum.elim (fun j => l k (t j)) (fun (j,i) => if j = k then
    IsLocalization.Away.invSelf (t k) * (l k (C (X i)) - l k (t (!k) * w i)) else l k (w i)))
lemma parphi (k : Bool) : (par k).comp phi = (l k).comp C := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [phi,par]
  · intro i; cases k <;> simp [par,phi,← mul_assoc,IsLocalization.Away.mul_invSelf]
lemma parincl (k : Bool) : (par k).comp (incl k) = l k := by
  apply MvPolynomial.ringHom_ext
  · intro c; simpa [incl] using RingHom.congr_fun (parphi k) c
  · rintro (j|i) <;> simp [incl,par]
lemma polySmooth {R σ : Type} [CommRing R] [Finite σ] : (C : R →+* MvPolynomial σ R).Smooth := by
  apply RingHom.smooth_algebraMap.mpr
  constructor <;> infer_instance
lemma isoChart (k : Bool) : ((m k).comp phi).Smooth := by
  let f : L k →+* M k := IsLocalization.Away.lift (t k) (g := (m k).comp (incl k)) (by simpa [incl] using (IsLocalization.Away.algebraMap_isUnit (s k) : IsUnit (m k (s k))))
  let g : M k →+* L k := IsLocalization.Away.lift (s k) (g := par k) (by simpa [par] using (IsLocalization.Away.algebraMap_isUnit (t k) : IsUnit (l k (t k))))
  have fl (x : D) : f (l k x) = m k (incl k x) := IsLocalization.Away.lift_eq ..
  have gm (x : B) : g (m k x) = par k x := IsLocalization.Away.lift_eq ..
  have gf : g.comp f = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (.powers (t k))
    apply RingHom.ext; intro x
    simpa only [RingHom.comp_apply,RingHom.id_apply,fl,gm] using RingHom.congr_fun (parincl k) x
  have finv : f (IsLocalization.Away.invSelf (t k)) * m k (s k) = 1 := by
    rw [mul_comm]
    have h := congrArg f (IsLocalization.Away.mul_invSelf (S := L k) (t k))
    rw [map_mul,fl,map_one] at h
    simpa [incl] using h
  have ifp : f.comp (par k) = m k := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [par,fl,incl,phi]
    · rintro (j|⟨j,i⟩)
      · simp [par,fl,incl]
      · cases k <;> cases j <;> simp [par,fl,incl,phi,← mul_assoc,finv]
  have fg : f.comp g = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (.powers (s k))
    apply RingHom.ext; intro x
    simpa only [RingHom.comp_apply,RingHom.id_apply,gm] using RingHom.congr_fun ifp x
  have h1 : Function.LeftInverse g f := fun x => RingHom.congr_fun gf x
  have h2 : Function.RightInverse g f := fun x => RingHom.congr_fun fg x
  have hcomp : (m k).comp phi = f.comp ((l k).comp C) := by apply RingHom.ext; intro x; simp [fl,incl]
  rw [hcomp]
  have hloc : (l k).Smooth := RingHom.Smooth.holdsForLocalizationAway _ (t k)
  exact (polySmooth.comp hloc).comp (RingHom.Smooth.of_bijective ⟨h1.injective,h2.surjective⟩)
noncomputable abbrev S (R : Type) [CommRing R] := Spec (CommRingCat.of R)
noncomputable abbrev U := S B
noncomputable abbrev Y := S A
noncomputable abbrev smap {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) : S T ⟶ S R := Spec.map (CommRingCat.ofHom f)
lemma mapcomp {R T H : Type} [CommRing R] [CommRing T] [CommRing H] (f : R →+* T) (g : T →+* H) : smap g ≫ smap f = smap (g.comp f) := (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm
noncomputable abbrev W (k : Bool) : U.Opens := PrimeSpectrum.basicOpen (s k)
noncomputable def V : U.Opens := ⨆ k, W k
noncomputable abbrev g := smap phi
lemma smoothV : Smooth (V.ι ≫ g) := by
  let W' (k : Bool) : V.toScheme.Opens := V.ι ⁻¹ᵁ W k
  have : IsZariskiLocalAtSource @Smooth.{0} := HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth)
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth.{0}) W'
  · apply top_unique; rintro x _
    apply TopologicalSpace.Opens.mem_iSup.mpr
    obtain ⟨k,hk⟩ := TopologicalSpace.Opens.mem_iSup.mp (show x.val ∈ ⨆ k, W k from x.property)
    exact ⟨k,hk⟩
  intro k
  have h : IsOpenImmersion (smap (m k)) := by infer_instance
  have hr : Set.range (smap (m k)) = (W k : Set U) := PrimeSpectrum.localization_away_comap_range _ _
  let j := (W' k).ι ≫ V.ι
  have hsub : Set.range j ⊆ Set.range (smap (m k)) := by
    rw [hr]; rintro _ ⟨x,rfl⟩; exact x.property
  have hj := IsOpenImmersion.lift_fac (smap (m k)) j hsub
  have hj' : Smooth (smap (m k) ≫ g) := by
    rw [mapcomp]; exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (isoChart k)
  change Smooth ((W' k).ι ≫ V.ι ≫ g)
  rw [← Category.assoc, ← show IsOpenImmersion.lift (smap (m k)) j hsub ≫ smap (m k) = (W' k).ι ≫ V.ι from hj, Category.assoc]
  infer_instance
lemma surj : Surjective (V.ι ≫ g) := by
  let psi : B →+* A := (aeval (R := ℂ) (Sum.elim (fun k : Bool => if k then 0 else 1) (fun (_,i) => X i))).toRingHom
  have eq : psi.comp phi = RingHom.id A := by apply MvPolynomial.ringHom_ext <;> intro x <;> simp [psi,phi]
  constructor
  intro y
  let x : U := PrimeSpectrum.comap psi y
  have hx : x ∈ V := by
    apply TopologicalSpace.Opens.mem_iSup.mpr
    refine ⟨false,?_⟩
    change psi (s false) ∉ y.asIdeal
    simpa [psi] using y.isPrime.one_notMem
  refine ⟨⟨x,hx⟩, ?_⟩
  change PrimeSpectrum.comap (psi.comp phi) y = _
  rw [eq]; rfl
lemma cod (x : U) (h : x ∉ V) : 2 ≤ ringKrullDim ↥(U.presheaf.stalk x) := by
  have hs (k : Bool) : s k ∈ x.asIdeal := by
    by_contra hn
    exact h (TopologicalSpace.Opens.mem_iSup.mpr ⟨k,hn⟩)
  have hle : coord F ≤ x.asIdeal := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    simp [F] at hi
    rcases hi with rfl|rfl <;> apply hs
  rw [ringKrullDim_stalk_eq_coheight, ← idealHeight_eq_coheight]
  have hh := Ideal.height_mono hle
  norm_num [heightcoord,F] at hh
  exact WithBot.coe_le_coe.mpr hh
lemma geom : HasNonflatExtension (fun T => T = Y) := by
  let y := smap (C : ℂ →+* A)
  have sy : Smooth y := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr polySmooth
  have su : Smooth (smap (C : ℂ →+* B)) := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr polySmooth
  have eq : g ≫ y = smap (C : ℂ →+* B) := by rw [mapcomp]; congr 1; apply RingHom.ext; simp [phi]
  refine ⟨U,Y,g ≫ y,y,V,V.ι ≫ g,g ≫ Y.toSpecΓ,inferInstance,inferInstance,eq ▸ su,⟨inferInstance,inferInstance⟩,inferInstance,sy,⟨inferInstance,inferInstance,trivialClass⟩,rfl,cod,Category.assoc ..,smoothV,surj,(Category.assoc ..).symm,?_⟩
  intro h
  have h' : Flat (g ≫ Y.toSpecΓ ≫ inv Y.toSpecΓ) := inferInstanceAs (Flat ((g ≫ Y.toSpecΓ) ≫ inv Y.toSpecΓ))
  simp at h'
  exact notflat h'
lemma weaken {P Q : Scheme.{0} → Prop} (h : ∀ Y, P Y → Q Y) : HasNonflatExtension P → HasNonflatExtension Q := by
  rintro ⟨U,Y,u,y,V,f,g,hU,cU,sU,qY,cY,sY,cl,t,rest⟩
  exact ⟨U,Y,u,y,V,f,g,hU,cU,sU,qY,cY,sY,cl,h Y t,rest⟩
end Hartogs
open Hartogs

theorem OMA.solution : type_of% @OMA.S_mo_236664.main := by
  refine ⟨weaken (fun _ _ => True.intro) geom, weaken ?_ geom, weaken ?_ geom⟩
  · rintro _ rfl; infer_instance
  · rintro _ rfl
    exact ⟨inferInstance,(Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance⟩