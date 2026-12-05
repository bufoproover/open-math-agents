import OMAStatements.S_mo_265564

open Polynomial Ideal IsLocalRing
namespace OMA.Mo265564

lemma two_gen {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (h : I.spanFinrank = 2) : ∃ a b : R, I = Ideal.span {a} ⊔ Ideal.span {b} := by
  classical
  have hf : (I : Submodule R R).FG := I.fg_of_isNoetherianRing
  have hs : (I : Submodule R R).generators.ncard = 2 :=
    (Submodule.FG.generators_ncard hf).trans h
  obtain ⟨a,b,_,he⟩ := Set.ncard_eq_two.mp hs
  have hh := (I : Submodule R R).span_generators
  rw [he] at hh
  change Ideal.span ({a,b} : Set R) = I at hh
  exact ⟨a, b, by rw [← hh, ← Set.singleton_union, Ideal.span_union]⟩

lemma not_principal {R : Type*} [CommRing R] (I : Ideal R)
    (h : I.spanFinrank = 2) : ¬ I.IsPrincipal := by
  rintro ⟨a, ha⟩
  have hh := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_singleton a)
  rw [show Submodule.span R ({a} : Set R) = (I : Submodule R R) from ha.symm, h] at hh
  simp at hh

lemma singleton_le {R : Type*} [CommRing R] {a : R} {I : Ideal R} :
    Ideal.span {a} ≤ I ↔ a ∈ I := by rw [Ideal.span_le, Set.singleton_subset_iff]; rfl

lemma replace_gen {R : Type*} [CommRing R] [IsLocalRing R] {a b x : R}
    (h : maximalIdeal R = Ideal.span {a} ⊔ Ideal.span {b})
    (hx : x ∈ maximalIdeal R) (hx2 : x ∉ (maximalIdeal R)^2) :
    ∃ y : R, maximalIdeal R = Ideal.span {y} ⊔ Ideal.span {x} := by
  have ha : a ∈ maximalIdeal R := singleton_le.mp (h ▸ le_sup_left)
  have hb : b ∈ maximalIdeal R := singleton_le.mp (h ▸ le_sup_right)
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (h ▸ hx)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hu
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hv
  have reduce {a b r s : R} (hb : b ∈ maximalIdeal R)
      (h : maximalIdeal R = Ideal.span {a} ⊔ Ideal.span {b})
      (he : a*r + b*s = x) (hr : IsUnit r) :
      maximalIdeal R = Ideal.span {b} ⊔ Ideal.span {x} := by
    apply le_antisymm _ (sup_le (singleton_le.mpr hb) (singleton_le.mpr hx))
    rw [h, sup_le_iff, singleton_le]
    refine ⟨?_, le_sup_left⟩
    let J := Ideal.span ({b} : Set R) ⊔ Ideal.span ({x} : Set R)
    have h1 : x ∈ J := singleton_le.mp le_sup_right
    have h2 : b*s ∈ J := J.mul_mem_right s (singleton_le.mp le_sup_left : b ∈ J)
    have he' : x - b*s = a*r := by rw [← he, add_sub_cancel_right]
    have h3 := J.sub_mem h1 h2
    rw [he'] at h3
    exact (J.mul_unit_mem_iff_mem hr).mp h3
  by_cases hr : r ∈ maximalIdeal R
  · have hs : s ∉ maximalIdeal R := by
      intro hs
      apply hx2
      rw [← huv, pow_two]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul ha hr) (Ideal.mul_mem_mul hb hs)
    exact ⟨a, reduce ha (h.trans (sup_comm _ _)) ((add_comm _ _).trans huv) (notMem_maximalIdeal.mp hs)⟩
  · exact ⟨b, reduce hb h huv (notMem_maximalIdeal.mp hr)⟩

lemma local_data {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (f : R →+* S) (hf : Function.Surjective f) (P : Ideal S) [P.IsPrime] :
    ∃ g : Localization.AtPrime (P.comap f) →+* Localization.AtPrime P,
      Function.Surjective g ∧ RingHom.ker g =
        (RingHom.ker f).map (algebraMap R (Localization.AtPrime (P.comap f))) := by
  let Q := P.comap f
  let g := Localization.localRingHom Q P f rfl
  refine ⟨g, ?_, ?_⟩
  · intro z
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    obtain ⟨a, ha⟩ := hf x
    obtain ⟨b, hb⟩ := hf (s : S)
    let t : Q.primeCompl := ⟨b, by
      change f b ∉ P
      rw [hb]
      exact s.property⟩
    refine ⟨IsLocalization.mk' _ a t, ?_⟩
    rw [show g = Localization.localRingHom Q P f rfl from rfl, Localization.localRingHom_mk', ha]
    congr 1
    exact Subtype.ext hb
  · ext z
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl z
    rw [RingHom.mem_ker, show g = Localization.localRingHom Q P f rfl from rfl,
      Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff,
      IsLocalization.mk'_mem_map_algebraMap_iff]
    have cancel {b : S} (hb : b ∉ P) (h : b * f x = 0) : f x = 0 :=
      (mul_eq_zero.mp h).resolve_left (fun hz => hb (hz ▸ P.zero_mem))
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨1, Q.primeCompl.one_mem, ?_⟩
      simpa [RingHom.mem_ker] using cancel b.property hb
    · rintro ⟨b, hb, he⟩
      have he' : f b * f x = 0 := by simpa [RingHom.mem_ker] using he
      have hx := cancel (show f b ∉ P from hb) he'
      exact ⟨1, by simp [hx]⟩

lemma local_princ {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    (g : R →+* S) (hg : Function.Surjective g) {x : R}
    (hk : RingHom.ker g = Ideal.span {x}) :
    (maximalIdeal S).IsPrincipal ↔ ∃ y : R, maximalIdeal R = Ideal.span {y} ⊔ Ideal.span {x} := by
  have hl : RingHom.ker g ≤ maximalIdeal R := le_maximalIdeal (RingHom.ker_ne_top g)
  have hm : (maximalIdeal R).map g = maximalIdeal S := by
    have hh := (maximalIdeal.isMaximal R).map_of_surjective_of_ker_le hg hl
    exact IsLocalRing.eq_maximalIdeal hh
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := hg y
    refine ⟨z, ?_⟩
    have he : (maximalIdeal R).map g = (Ideal.span {z}).map g := by
      rw [hm, Ideal.map_span, Set.image_singleton]
      exact hy
    rw [Ideal.map_eq_iff_sup_ker_eq_of_surjective g hg, sup_eq_left.mpr hl, hk] at he
    exact he
  · rintro ⟨y, hy⟩
    refine ⟨g y, ?_⟩
    have hz : (Ideal.span {x}).map g = ⊥ := (Ideal.map_eq_bot_iff_le_ker g).mpr hk.ge
    rw [← hm, hy, Ideal.map_sup, hz, sup_bot_eq, Ideal.map_span, Set.image_singleton]

lemma nak_data {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {x y : R} (h : maximalIdeal R = Ideal.span {y} ⊔ Ideal.span {x})
    (hx : x ∈ (maximalIdeal R)^2) : (maximalIdeal R).IsPrincipal := by
  refine ⟨y, le_antisymm ?_ (h ▸ le_sup_left)⟩
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (maximalIdeal R).fg_of_isNoetherianRing
    (IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal R))
  change maximalIdeal R ≤ Ideal.span {y} ⊔ maximalIdeal R * maximalIdeal R
  nth_rw 1 [h]
  rw [sup_le_iff, ← pow_two]
  exact ⟨le_sup_left, le_trans (singleton_le.mpr hx) le_sup_right⟩

lemma int_not_field : ¬ IsField ℤ := by
  have hn : ¬ IsUnit (2 : ℤ) := by norm_num [Int.isUnit_iff]
  intro h
  let := h.toField
  exact hn (isUnit_iff_ne_zero.mpr (by norm_num))

lemma dim_data (m : Polynomial ℤ) (hm : m.Monic) [IsDomain (AdjoinRoot m)]
    (P : Ideal (AdjoinRoot m)) [P.IsPrime] (hP : P ≠ ⊥) : P.IsMaximal := by
  let : Module.Finite ℤ (AdjoinRoot m) := hm.finite_adjoinRoot
  let : Algebra.IsIntegral ℤ (AdjoinRoot m) := inferInstance
  apply Ideal.IsIntegral.isMaximal_of_isMaximal_comap (R := ℤ)
  apply Ring.DimensionLEOne.maximalOfPrime
  · exact Ideal.IsIntegral.comap_ne_bot ℤ hP
  · infer_instance

lemma height_data (m : Polynomial ℤ) (hm : m.Monic) (P : Ideal (AdjoinRoot m)) [P.IsMaximal] :
    (P.comap (AdjoinRoot.mk m)).height = 2 := by
  let : Module.Finite ℤ (AdjoinRoot m) := hm.finite_adjoinRoot
  let : Algebra.IsIntegral ℤ (AdjoinRoot m) := inferInstance
  have h : (P.comap (algebraMap ℤ (AdjoinRoot m))).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  let M := P.comap (AdjoinRoot.mk m)
  let : M.IsMaximal := Ideal.comap_isMaximal_of_surjective _ AdjoinRoot.mk_surjective
  let q := M.comap Polynomial.C
  let : q.IsMaximal := h
  let : M.LiesOver q := ⟨rfl⟩
  rw [show (P.comap (AdjoinRoot.mk m)).height = M.height from rfl,
    Polynomial.height_eq_height_add_one q M,
    IsPrincipalIdealRing.height_eq_one_of_isMaximal q int_not_field]
  norm_num

lemma rank_data (M : Ideal (Polynomial ℤ)) [M.IsMaximal] (h : M.height = 2) :
    (maximalIdeal (Localization.AtPrime M)).spanFinrank = 2 := by
  have h1 := (inferInstance : IsRegularLocalRing (Localization.AtPrime M)).spanFinrank_maximalIdeal
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height M _, h] at h1
  exact_mod_cast h1

lemma ker_root (m : Polynomial ℤ) : RingHom.ker (AdjoinRoot.mk m) = Ideal.span {m} :=
  Ideal.mk_ker

lemma criterion (m : Polynomial ℤ) (hm : m.Monic) [IsDomain (AdjoinRoot m)]
    (P : Ideal (AdjoinRoot m)) [P.IsMaximal] :
    (maximalIdeal (Localization.AtPrime P)).IsPrincipal ↔
      m ∉ (P.comap (AdjoinRoot.mk m)) ^ 2 := by
  let M := P.comap (AdjoinRoot.mk m)
  let : M.IsMaximal := Ideal.comap_isMaximal_of_surjective _ AdjoinRoot.mk_surjective
  let R := Localization.AtPrime M
  let x := algebraMap (Polynomial ℤ) R m
  obtain ⟨g, hg, hk⟩ := local_data (AdjoinRoot.mk m) AdjoinRoot.mk_surjective P
  rw [ker_root, Ideal.map_span, Set.image_singleton] at hk
  have hx : x ∈ maximalIdeal R := by
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff R M m).mpr
    exact Ideal.ker_le_comap (AdjoinRoot.mk m) (by rw [ker_root]; exact Ideal.mem_span_singleton_self m)
  have he : x ∈ (maximalIdeal R)^2 ↔ m ∈ M^2 := by
    change m ∈ Ideal.under (Polynomial ℤ) (maximalIdeal R ^ 2) ↔ m ∈ M ^ 2
    rw [IsLocalization.AtPrime.under_maximalIdeal_pow M R 2]
  have hr := rank_data M (height_data m hm P)
  rw [local_princ g hg hk]
  constructor
  · rintro ⟨y, hy⟩ h
    exact not_principal _ hr (nak_data hy (he.mpr h))
  · intro h
    obtain ⟨a,b,hab⟩ := two_gen _ hr
    exact replace_gen hab hx (fun h' => h (he.mp h'))

lemma polynomial_criterion (m : Polynomial ℤ) (hm : m.Monic) (hi : Irreducible m) :
    IsDedekindDomain (AdjoinRoot m) ↔ ∀ M : Ideal (Polynomial ℤ), M.IsMaximal → m ∉ M ^ 2 := by
  let : (Ideal.span {m}).IsPrime := (Ideal.span_singleton_prime hi.ne_zero).mpr
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hi)
  let : IsDomain (AdjoinRoot m) := Ideal.Quotient.isDomain _
  constructor
  · intro hd M hM hsq
    have hmM : m ∈ M := by
      rw [pow_two] at hsq
      exact Ideal.mul_le_left hsq
    let f := AdjoinRoot.mk m
    have hf : Function.Surjective f := AdjoinRoot.mk_surjective
    have hker : RingHom.ker f ≤ M := by
      change RingHom.ker (AdjoinRoot.mk m) ≤ M
      rw [ker_root]
      exact singleton_le.mpr hmM
    let P := M.map f
    let : P.IsMaximal := hM.map_of_surjective_of_ker_le hf hker
    have he : P.comap (AdjoinRoot.mk m) = M := by
      change Ideal.comap f (Ideal.map f M) = M
      rw [Ideal.comap_map_of_surjective' f hf, sup_eq_left.mpr hker]
    have hp := maximalIdeal_isPrincipal_of_isDedekindDomain (Localization.AtPrime P)
    exact (criterion m hm P).mp hp (he.symm ▸ hsq)
  · intro h
    let : Ring.DimensionLEOne (AdjoinRoot m) := ⟨fun {P} hP hp => dim_data m hm P hP⟩
    let : IsIntegrallyClosed (AdjoinRoot m) := IsIntegrallyClosed.of_localization_maximal (fun P _ inst => by
      have hc := (criterion m hm P).mpr
        (h _ (Ideal.comap_isMaximal_of_surjective _ AdjoinRoot.mk_surjective))
      let : IsPrincipalIdealRing (Localization.AtPrime P) :=
        ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (Localization.AtPrime P)).out 4 0).mp hc
      infer_instance)
    exact {}

end OMA.Mo265564

theorem OMA.solution : type_of% @OMA.S_mo_265564.main := by
  intro K _ _
  infer_instance
