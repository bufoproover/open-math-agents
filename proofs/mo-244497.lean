import OMAStatements.S_mo_244497

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Topology
open scoped TensorProduct

namespace OMA.InfiniteCharts

universe u

lemma separated_of_cover {X Y : Scheme.{u}} [IsAffine Y] (f : X ⟶ Y) (cov : X.OpenCover)
    [∀ i, IsAffine (cov.X i)]
    (h : ∀ i j, IsClosedImmersion (pullback.mapDesc (cov.f i) (cov.f j) f)) : IsSeparated f := by
  let Q : AffineTargetMorphismProperty := fun X _ g => IsAffine X ∧ Function.Surjective g.appTop
  have : HasAffineProperty @IsClosedImmersion Q := IsClosedImmersion.hasAffineProperty
  have : Q.IsLocal := HasAffineProperty.isLocal_affineProperty (Q := Q) @IsClosedImmersion
  rw [IsSeparated.isSeparated_eq_diagonal_isClosedImmersion]
  apply (HasAffineProperty.diagonal_iff (Q := Q) @IsClosedImmersion).mp
  apply AffineTargetMorphismProperty.diagonal_of_openCover_source (Q := Q) f cov
  intro i j
  exact (HasAffineProperty.iff_of_isAffine (Q := Q)).mp (h i j)

section
variable {U V : Scheme.{u}} (j : ℕ → (V ⟶ U))
variable [ho : ∀ n, IsOpenImmersion (j n)]

noncomputable abbrev diagram : WidePushoutShape ℕ ⥤ Scheme.{u} :=
  WidePushoutShape.wideSpan V (fun _ => U) j

instance arrowsOpen {i l : WidePushoutShape ℕ} (f : i ⟶ l) : IsOpenImmersion ((diagram j).map f) := by
  change WidePushoutShape.Hom i l at f
  cases f with
  | id i => change IsOpenImmersion (𝟙 ((diagram j).obj i)); infer_instance
  | init n => exact ho n

noncomputable abbrev Z := colimit (diagram j)
noncomputable abbrev chart (n : ℕ) : U ⟶ Z j := colimit.ι (diagram j) (some n)
noncomputable abbrev head : V ⟶ Z j := colimit.ι (diagram j) none

instance chartOpen (n : ℕ) : IsOpenImmersion (chart j n) := by
  have h := (Scheme.IsLocallyDirected.openCover (diagram j)).map_prop (some n)
  rw [Scheme.IsLocallyDirected.openCover_f] at h
  exact h

@[simp] lemma j_chart (n : ℕ) : j n ≫ chart j n = head j := colimit.w (diagram j) (.init n)

lemma j_chart_apply (n : ℕ) (a : V) : chart j n (j n a) = head j a := by
  rw [← Scheme.Hom.comp_apply, j_chart]

lemma covered (z : Z j) : ∃ (n : ℕ) (a : U), chart j n a = z := by
  obtain ⟨_ | n, a, ha⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (diagram j) z
  · exact ⟨0, j 0 a, (j_chart_apply j 0 a).trans ha⟩
  · exact ⟨n, a, ha⟩

noncomputable def cover : (Z j).OpenCover :=
  Scheme.Cover.mkOfCovers ℕ (fun _ => U) (chart j) (covered j) (fun n => chartOpen j n)

lemma eq_of_distinct {m n : ℕ} (hmn : m ≠ n) {a b : U} (h : chart j m a = chart j n b) :
    ∃ c : V, j m c = a ∧ j n c = b := by
  obtain ⟨i, fi, fj, c, hc, hd⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (diagram j)).mp h
  change WidePushoutShape.Hom i (some m) at fi
  change WidePushoutShape.Hom i (some n) at fj
  cases fi with
  | id => cases fj; exact (hmn rfl).elim
  | init => cases fj; exact ⟨c, hc, hd⟩

noncomputable def overlap (m n : ℕ) : V ⟶ pullback (chart j m) (chart j n) :=
  pullback.lift (j m) (j n) (by simp)

lemma overlap_iso {m n : ℕ} (hmn : m ≠ n) : IsIso (overlap j m n) := by
  have hc : IsOpenImmersion (overlap j m n ≫ pullback.fst _ _) := by
    simp only [overlap, pullback.lift_fst]; exact ho m
  have hop := IsOpenImmersion.of_comp (overlap j m n) (pullback.fst (chart j m) (chart j n))
  refine (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨hop, ⟨?_⟩⟩
  intro z
  have h := congrArg (fun f : pullback (chart j m) (chart j n) ⟶ Z j => f z)
    (pullback.condition (f := chart j m) (g := chart j n))
  simp only [Scheme.Hom.comp_apply] at h
  obtain ⟨a, ha, -⟩ := eq_of_distinct j hmn h
  refine ⟨a, (pullback.fst (chart j m) (chart j n)).isOpenEmbedding.injective ?_⟩
  simpa only [← Scheme.Hom.comp_apply, overlap, pullback.lift_fst] using ha

lemma notCompact (a : U) (ha : ∀ n, a ∉ Set.range (j n)) : ¬ CompactSpace (Z j) := by
  intro h
  let s (n : ℕ) : Set (Z j) := Set.range (chart j n)
  have hs : Set.univ ⊆ ⋃ n, s n := by
    intro z hz
    obtain ⟨n, p, hp⟩ := covered j z
    exact Set.mem_iUnion.mpr ⟨n, p, hp⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover s
    (fun n => (chart j n).isOpenEmbedding.isOpen_range) hs
  let n := t.sup id + 1
  have hn : n ∉ t := fun hn => Nat.not_succ_le_self _ (Finset.le_sup (f := id) hn)
  obtain ⟨m, hm, p, hp⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (chart j n a)))
  have hmn : n ≠ m := fun e => hn (e ▸ hm)
  obtain ⟨c, hc, -⟩ := eq_of_distinct j hmn hp.symm
  exact ha n ⟨c, hc⟩

lemma irreducible (a : V) (ha : ∀ n, IsGenericPoint (j n a) (Set.univ : Set U)) :
    IrreducibleSpace (Z j) := by
  have h : IsGenericPoint (head j a) (Set.univ : Set (Z j)) := by
    change closure {head j a} = Set.univ
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨n, y, rfl⟩ := covered j z
    have hi := (ha n).image (chart j n).continuous
    rw [j_chart_apply] at hi
    change closure {head j a} = _ at hi
    rw [hi]
    exact subset_closure ⟨y, Set.mem_univ _, rfl⟩
  have : PreirreducibleSpace (Z j) := ⟨h.isIrreducible.isPreirreducible⟩
  exact ⟨⟨head j a⟩⟩

noncomputable def glue {S : Scheme.{u}} (v : U ⟶ S) (w : V ⟶ S) (h : ∀ n, j n ≫ v = w) : Z j ⟶ S :=
  colimit.desc _ (WidePushoutShape.mkCocone w (fun _ => v) h)

lemma glue_chart {S : Scheme.{u}} (v : U ⟶ S) (w : V ⟶ S) (h : ∀ n, j n ≫ v = w) (n : ℕ) :
    chart j n ≫ glue j v w h = v := colimit.ι_desc _ _

lemma same_closed {S : Scheme.{u}} (v : U ⟶ S) [IsSeparated v] (f : Z j ⟶ S)
    (n : ℕ) (hn : chart j n ≫ f = v) : IsClosedImmersion (pullback.mapDesc (chart j n) (chart j n) f) := by
  rw [show pullback.mapDesc (chart j n) (chart j n) f =
    pullback.fst (chart j n) (chart j n) ≫ pullback.diagonal (chart j n ≫ f) by
      apply pullback.hom_ext
      · simp [pullback.mapDesc, pullback.map, pullback.lift_fst]
      · simp [pullback.mapDesc, pullback.map, pullback.lift_snd, fst_eq_snd_of_mono_eq (chart j n)]]
  have h : IsSeparated (chart j n ≫ f) := hn ▸ (inferInstance : IsSeparated v)
  infer_instance

lemma distinct_closed {S : Scheme.{u}} (v : U ⟶ S) (f : Z j ⟶ S)
    (m n : ℕ) (hmn : m ≠ n) (hm : chart j m ≫ f = v) (hn : chart j n ≫ f = v)
    (e : j m ≫ v = j n ≫ v) (h : IsClosedImmersion (pullback.lift (j m) (j n) e)) :
    IsClosedImmersion (pullback.mapDesc (chart j m) (chart j n) f) := by
  have : IsIso (overlap j m n) := overlap_iso j hmn
  apply (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion (overlap j m n) _).mp
  have aux (v₁ v₂ : U ⟶ S) (h₁ : v₁ = v) (h₂ : v₂ = v) (e' : j m ≫ v₁ = j n ≫ v₂) :
      IsClosedImmersion (pullback.lift (j m) (j n) e') := by
    subst v₁ v₂
    exact h
  have e' : j m ≫ (chart j m ≫ f) = j n ≫ (chart j n ≫ f) := by rw [hm, hn, e]
  rw [show overlap j m n ≫ pullback.mapDesc (chart j m) (chart j n) f =
    pullback.lift (j m) (j n) e' by
      apply pullback.hom_ext
      · simp [overlap, pullback.mapDesc, pullback.map, pullback.lift_fst]
      · simp [overlap, pullback.mapDesc, pullback.map, pullback.lift_snd]]
  exact aux _ _ hm hn e'

end

noncomputable abbrev sp (R : Type u) [CommRing R] := Spec (CommRingCat.of R)

noncomputable abbrev structMap (k R : Type u) [Field k] [CommRing R] [Algebra k R] : sp R ⟶ sp k :=
  Spec.map (CommRingCat.ofHom (algebraMap k R))

section
variable {k A B : Type u} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

noncomputable abbrev sm (a : A →ₐ[k] B) : sp B ⟶ sp A := Spec.map (CommRingCat.ofHom a.toRingHom)

lemma sp_comp (a : A →ₐ[k] B) : sm a ≫ structMap k A = structMap k B := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  exact a.commutes z

noncomputable def joint (a b : A →ₐ[k] B) : A ⊗[k] A →ₐ[k] B :=
  Algebra.TensorProduct.lift a b (fun _ _ => Commute.all _ _)

set_option maxHeartbeats 900000 in
lemma closed (a b : A →ₐ[k] B) (h : Function.Surjective (joint a b)) :
    IsClosedImmersion (pullback.lift (sm a) (sm b) (by rw [sp_comp, sp_comp] :
      sm a ≫ structMap k A = sm b ≫ structMap k A)) := by
  let e := pullbackSpecIso k A A
  have hx : pullback.lift (sm a) (sm b) (by rw [sp_comp, sp_comp] :
      sm a ≫ structMap k A = sm b ≫ structMap k A) =
      Spec.map (CommRingCat.ofHom (joint a b).toRingHom) ≫ e.inv := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc]
      change _ = _ ≫ ((pullbackSpecIso k A A).inv ≫ pullback.fst (structMap k A) (structMap k A))
      rw [pullbackSpecIso_inv_fst, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      change a x = joint a b (x ⊗ₜ[k] (1 : A))
      simp [joint, Algebra.TensorProduct.lift_tmul]
    · rw [pullback.lift_snd, Category.assoc]
      change _ = _ ≫ ((pullbackSpecIso k A A).inv ≫ pullback.snd (structMap k A) (structMap k A))
      rw [pullbackSpecIso_inv_snd, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      change b x = joint a b ((1 : A) ⊗ₜ[k] x)
      simp [joint, Algebra.TensorProduct.lift_tmul]
  rw [hx]
  have := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (joint a b).toRingHom) h
  infer_instance
end

section
variable (k : Type u) [Field k]

abbrev A := Polynomial (Polynomial k)
abbrev B := Polynomial (LaurentPolynomial k)

noncomputable def x : A k := C (X : Polynomial k)
noncomputable def incl : A k →+* B k := Polynomial.mapRingHom Polynomial.toLaurent

noncomputable def shift (n : ℕ) : B k ≃ₐ[LaurentPolynomial k] B k :=
  algEquivAevalXAddC (LaurentPolynomial.T (-(n + 1 : ℤ)))

noncomputable def ringMap (n : ℕ) : A k →+* B k := (shift k n).toRingEquiv.toRingHom.comp (incl k)

@[simp] lemma ringMap_C (n : ℕ) (a : Polynomial k) : ringMap k n (C a) = C (Polynomial.toLaurent a) := by
  simp [ringMap, incl, shift]

@[simp] lemma ringMap_X (n : ℕ) : ringMap k n X = X + C (LaurentPolynomial.T (-(n + 1 : ℤ))) := by
  simp [ringMap, incl, shift]

noncomputable instance polyAlg : Algebra (A k) (B k) := Polynomial.algebra _ _

instance loc : IsLocalization.Away (x k) (B k) := by
  change IsLocalization (Submonoid.powers (C (X : Polynomial k))) (B k)
  simpa only [Submonoid.map_powers] using
    (Polynomial.isLocalization (Submonoid.powers (X : Polynomial k)) (LaurentPolynomial k))

noncomputable def rm (n : ℕ) : A k →ₐ[k] B k where
  toRingHom := ringMap k n
  commutes' a := by
    change ringMap k n (C (C a)) = C (algebraMap k (LaurentPolynomial k) a)
    rw [ringMap_C]
    simp

noncomputable def j (n : ℕ) : sp (B k) ⟶ sp (A k) := sm (rm k n)

lemma j_eq (n : ℕ) : j k n = Spec.map (shift k n).toRingEquiv.toCommRingCatIso.hom ≫
    Spec.map (CommRingCat.ofHom (algebraMap (A k) (B k))) := by
  rw [← Spec.map_comp]
  rfl

instance j_open (n : ℕ) : IsOpenImmersion (j k n) := by
  rw [j_eq]
  have := IsOpenImmersion.of_isLocalization (S := B k) (x k)
  infer_instance

lemma T_nat (n : ℕ) : LaurentPolynomial.T (n : ℤ) = Polynomial.toLaurent ((X : Polynomial k) ^ n) :=
  (LaurentPolynomial.algebraMap_X_pow n).symm

lemma T_inv (n : ℕ) : (C (LaurentPolynomial.T (n : ℤ)) : B k) * (C (LaurentPolynomial.T (- (n : ℤ)))) = 1 := by
  rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel]
  simp

lemma range_all {R : Type u} [CommRing R] (g : R →+* B k) (m n : ℕ) (hmn : m < n)
    (hm : ∀ a, ringMap k m a ∈ g.range) (hn : ∀ a, ringMap k n a ∈ g.range) : Function.Surjective g := by
  let S := g.range
  have hp (i : ℕ) : (C (LaurentPolynomial.T (i : ℤ)) : B k) ∈ S := by
    rw [T_nat k, ← ringMap_C k n]
    exact hn _
  have d := S.sub_mem (hn X) (hm X)
  rw [ringMap_X, ringMap_X, add_sub_add_left_eq_sub] at d
  have e := S.mul_mem (hp n) d
  rw [mul_sub, ← map_mul, ← map_mul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add] at e
  have e₁ : (n : ℤ) + -((n : ℤ) + 1) = -1 := by omega
  have e₂ : (n : ℤ) + -((m : ℤ) + 1) = ((n - (m + 1) : ℕ) : ℤ) := by omega
  rw [e₁, e₂] at e
  have hv : (C (LaurentPolynomial.T (-1)) : B k) ∈ S := by
    convert S.add_mem e (hp (n - (m + 1))) using 1
    abel
  have hvp (i : ℕ) : (C (LaurentPolynomial.T (-(i : ℤ))) : B k) ∈ S := by
    induction i with
    | zero => simp
    | succ i ih =>
      convert S.mul_mem ih hv using 1
      rw [← map_mul, ← LaurentPolynomial.T_add]
      congr 2
      omega
  intro z
  let a := (shift k n).symm z
  let s := IsLocalization.Away.sec (x k) a
  have hs := congrArg (shift k n) (IsLocalization.Away.sec_spec (x k) a)
  change (shift k n) (a * incl k (x k ^ s.2)) = (shift k n) (incl k s.1) at hs
  rw [map_mul, AlgEquiv.apply_symm_apply] at hs
  change z * ringMap k n (x k ^ s.2) = ringMap k n s.1 at hs
  rw [x, ← map_pow, ringMap_C, ← T_nat] at hs
  have hz : z ∈ S := by
    have hh := S.mul_mem (hn s.1) (hvp s.2)
    rw [← hs, mul_assoc, T_inv, mul_one] at hh
    exact hh
  exact hz

lemma joint_surj {m n : ℕ} (h : m ≠ n) : Function.Surjective (joint (rm k m) (rm k n)) := by
  let g := (joint (rm k m) (rm k n)).toRingHom
  have hm (a : A k) : ringMap k m a ∈ g.range := by
    refine ⟨a ⊗ₜ[k] 1, ?_⟩
    change joint (rm k m) (rm k n) (a ⊗ₜ[k] 1) = _
    simp only [joint, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  have hn (a : A k) : ringMap k n a ∈ g.range := by
    refine ⟨1 ⊗ₜ[k] a, ?_⟩
    change joint (rm k m) (rm k n) (1 ⊗ₜ[k] a) = _
    simp only [joint, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact range_all k g m n hlt hm hn
  · exact range_all k g n m hlt hn hm

lemma inj (n : ℕ) : Function.Injective (ringMap k n) := by
  apply (shift k n).injective.comp
  exact Polynomial.map_injective _ Polynomial.toLaurent_injective

lemma j_generic (n : ℕ) : IsGenericPoint (j k n (⊥ : PrimeSpectrum (B k))) (Set.univ : Set (sp (A k))) := by
  change closure {PrimeSpectrum.comap (ringMap k n) ⊥} = Set.univ
  have h : PrimeSpectrum.comap (ringMap k n) ⊥ = ⊥ := by
    apply PrimeSpectrum.ext
    ext z
    change ringMap k n z ∈ (⊥ : Ideal (B k)) ↔ z ∈ (⊥ : Ideal (A k))
    simp only [Ideal.mem_bot]
    rw [← map_zero (ringMap k n), (inj k n).eq_iff]
  rw [h, PrimeSpectrum.closure_singleton, PrimeSpectrum.asIdeal_bot]
  ext p
  simp

noncomputable def origin : PrimeSpectrum (A k) :=
  PrimeSpectrum.comap ((evalRingHom (0 : k)).comp (evalRingHom (0 : Polynomial k))) ⊥

lemma origin_not (n : ℕ) : (origin k : sp (A k)) ∉ Set.range (j k n) := by
  rintro ⟨p, hp⟩
  have h₁ : x k ∈ (origin k).asIdeal := by
    change ((evalRingHom (0 : k)).comp (evalRingHom (0 : Polynomial k))) (x k) ∈ (⊥ : Ideal k)
    simp [x]
  rw [← hp] at h₁
  change ringMap k n (x k) ∈ (p : PrimeSpectrum (B k)).asIdeal at h₁
  have hu : IsUnit (ringMap k n (x k)) := by
    apply (IsLocalization.map_units (B k) ⟨x k, Submonoid.mem_powers _⟩).map (shift k n).toRingEquiv.toMonoidHom
  exact (p : PrimeSpectrum (B k)).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h₁ hu)

lemma ft : LocallyOfFiniteType (structMap k (A k)) := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (Q := RingHom.FiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr (Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType k (Polynomial k))
    (inferInstance : Algebra.FiniteType (Polynomial k) (A k)))

noncomputable def structureMap : Z (j k) ⟶ sp k :=
  glue (j k) (structMap k (A k)) (structMap k (B k)) (fun n => sp_comp (rm k n))

lemma chart_structureMap (n : ℕ) : chart (j k) n ≫ structureMap k = structMap k (A k) :=
  glue_chart (j k) _ _ _ n

set_option maxHeartbeats 1000000 in
lemma sep : IsSeparated (structureMap k) := by
  let cov := cover (j k)
  have (i : cov.I₀) : IsAffine (cov.X i) := inferInstanceAs (IsAffine (sp (A k)))
  apply separated_of_cover (structureMap k) cov
  intro m n
  change IsClosedImmersion (pullback.mapDesc (chart (j k) m) (chart (j k) n) (structureMap k))
  by_cases h : m = n
  · subst n
    exact same_closed (j k) (structMap k (A k)) (structureMap k) m (chart_structureMap k m)
  · exact distinct_closed (j k) (structMap k (A k)) (structureMap k) m n h
      (chart_structureMap k m) (chart_structureMap k n) _ (closed (rm k m) (rm k n) (joint_surj k h))

lemma lft : LocallyOfFiniteType (structureMap k) := by
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType) (Q := RingHom.FiniteType)
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType) (cover (j k))).mpr
  intro n
  let i : ℕ := n
  change LocallyOfFiniteType (chart (j k) i ≫ structureMap k)
  exact (chart_structureMap k i).symm ▸ ft k

end
end OMA.InfiniteCharts

open OMA.InfiniteCharts

set_option maxHeartbeats 700000 in
theorem OMA.solution : type_of% @OMA.S_mo_244497.main := by
  intro k hk
  let := hk
  refine ⟨Z (j k), structureMap k, irreducible (j k) (⊥ : PrimeSpectrum (B k)) (j_generic k), sep k, lft k, ?_⟩
  intro h
  have := h.2
  exact notCompact (j k) (origin k) (origin_not k) (QuasiCompact.compactSpace_of_compactSpace (structureMap k))