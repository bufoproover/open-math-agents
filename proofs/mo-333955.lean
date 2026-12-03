import OMAStatements.S_mo_333955

open CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators DirectSum

universe u v w

namespace OMA

def torP : ObjectProperty AddCommGrpCat.{u} := fun A => ∀ x : A, ∃ n : ℕ, 0 < n ∧ n • x = 0
abbrev Tor := torP.FullSubcategory

lemma tor_mono {A B : AddCommGrpCat.{u}} (f : A ⟶ B) [Mono f] (h : torP B) : torP A := by
  intro x
  obtain ⟨n, hn, he⟩ := h (f x)
  exact ⟨n, hn, (AddCommGrpCat.mono_iff_injective f).1 inferInstance (by simpa using he)⟩

lemma tor_epi {A B : AddCommGrpCat.{u}} (f : A ⟶ B) [Epi f] (h : torP A) : torP B := by
  intro x
  obtain ⟨y, rfl⟩ := (AddCommGrpCat.epi_iff_surjective f).1 inferInstance x
  obtain ⟨n, hn, he⟩ := h y
  exact ⟨n, hn, by rw [← map_nsmul, he, map_zero]⟩

instance : torP.{u}.IsClosedUnderSubobjects where
  prop_of_mono f hf h := by let := hf; exact tor_mono f h

instance : torP.{u}.IsClosedUnderQuotients where
  prop_of_epi f hf h := by let := hf; exact tor_epi f h

instance : torP.{u}.ContainsZero where
  exists_zero := ⟨AddCommGrpCat.of PUnit.{u+1}, (AddCommGrpCat.isZero_iff_subsingleton).2 inferInstance,
    fun _ => ⟨1, Nat.one_pos, Subsingleton.elim _ _⟩⟩

lemma tor_limit {K : Type v} [Category.{w} K] [Fintype K] {F : K ⥤ AddCommGrpCat.{u}}
    {c : Cone F} (hc : IsLimit c) (h : ∀ k, torP (F.obj k)) : torP c.pt := by
  classical
  intro x
  choose n hn hz using fun k => h k (c.π.app k x)
  refine ⟨∏ k, n k, Finset.prod_pos (fun k _ => hn k), ?_⟩
  let hc' := isLimitOfPreserves (forget AddCommGrpCat.{u}) hc
  apply (Types.isLimitEquivSections hc').injective
  apply Subtype.ext
  funext k
  simp only [Types.isLimitEquivSections_apply]
  change c.π.app k ((∏ j, n j) • x) = c.π.app k 0
  rw [map_nsmul, map_zero]
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ k)
  rw [hm, mul_nsmul, hz k, nsmul_zero]

instance : torP.{u}.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape K := by
    classical
    intro hK
    let : Fintype K := Fintype.ofFinite _
    let : Fintype (Discrete K) := Fintype.ofEquiv K ⟨Discrete.mk, Discrete.as, fun _ => rfl, fun _ => rfl⟩
    constructor
    rintro _ ⟨d⟩
    exact tor_limit d.isLimit d.prop_diag_obj

instance : Abelian Tor.{u} := inferInstance

instance (K : Type u) [SmallCategory K] [IsFiltered K] : torP.{u}.IsClosedUnderColimitsOfShape K where
  colimitsOfShape_le := by
    rintro _ ⟨d⟩ x
    let c := Cocone.mk _ d.ι
    obtain ⟨k, y, hy⟩ := Types.jointly_surjective_of_isColimit (isColimitOfPreserves (forget AddCommGrpCat.{u}) (show IsColimit c from d.isColimit)) x
    change c.ι.app k y = x at hy
    obtain ⟨n, hn, hz⟩ := d.prop_diag_obj k y
    exact ⟨n, hn, by rw [← hy, ← map_nsmul, hz, map_zero]⟩

instance (K : Type u) [SmallCategory K] [IsFiltered K] : HasExactColimitsOfShape K Tor.{u} := by
  let I := torP.{u}.ι
  let : I.PreservesMonomorphisms := torP.{u}.preservesMonomorphisms_ι_of_isNormalEpiCategory
  let : Functor.PreservesMonomorphisms (colim (J := K) (C := Tor.{u})) := by
    constructor
    intro X Y f hf
    let e := preservesColimitNatIso I (J := K)
    have hh : Mono ((colim (J := K) (C := AddCommGrpCat.{u})).map (((Functor.whiskeringRight K Tor.{u} AddCommGrpCat.{u}).obj I).map f)) := inferInstance
    apply I.mono_of_mono_map
    apply mono_of_mono_fac (e.hom.naturality f)
  exact hasExactColimitsOfShape_of_preservesMono Tor K

instance : HasFilteredColimitsOfSize.{u,u} Tor.{u} where
  HasColimitsOfShape := by intros; infer_instance

instance : AB5OfSize.{u,u} Tor.{u} where
  ofShape := by intros; infer_instance

lemma exists_cyclic (A : Tor.{u}) (x : A.obj) : ∃ (n : ℕ) (_hn : 0 < n) (f : ULift.{u} (ZMod n) →+ A.obj), f (ULift.up 1) = x := by
  obtain ⟨n, hn, hz⟩ := A.property x
  let f := ZMod.lift n ⟨zmultiplesHom A.obj x, by simpa using hz⟩
  refine ⟨n, hn, f.comp AddEquiv.ulift.toAddMonoidHom, ?_⟩
  change f 1 = x
  simpa [f] using ZMod.lift_coe n (⟨zmultiplesHom A.obj x, by simpa using hz⟩ : {f : ℤ →+ A.obj // f n = 0}) 1

lemma torZmod (n : ℕ) (hn : 0 < n) : torP (AddCommGrpCat.of (ULift.{u} (ZMod n))) := by
  intro x
  refine ⟨n, hn, ULift.ext _ _ ?_⟩
  change n • x.down = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

instance torSep : HasSeparator Tor.{u} := by
  classical
  let B := fun n : ℕ => ULift.{u} (ZMod (n+1))
  let G : Tor.{u} := ⟨AddCommGrpCat.of (⨁ n, B n), by
    intro x
    change ∃ n : ℕ, 0 < n ∧ n • (x : ⨁ j, B j) = 0
    induction x using DirectSum.induction_on with
    | zero => exact ⟨1, Nat.one_pos, by simp⟩
    | of n y =>
      obtain ⟨m, hm, hz⟩ := torZmod (n+1) (Nat.succ_pos _) y
      exact ⟨m, hm, by rw [← map_nsmul, hz, map_zero]⟩
    | add x y hx hy =>
      obtain ⟨n, hn, hx⟩ := hx
      obtain ⟨m, hm, hy⟩ := hy
      exact ⟨n*m, Nat.mul_pos hn hm, by rw [nsmul_add, mul_nsmul, hx, nsmul_zero, mul_comm, mul_nsmul, hy, nsmul_zero, zero_add]⟩⟩
  refine ⟨G, ?_⟩
  intro A C f g h
  apply torP.{u}.ι.map_injective
  ext x
  obtain ⟨n, hn, p, hp⟩ := exists_cyclic A x
  obtain ⟨n, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  let r := DirectSum.component ℤ ℕ B n
  let t : G ⟶ A := ObjectProperty.homMk (AddCommGrpCat.ofHom (p.comp r.toAddMonoidHom))
  have hh := congrArg (fun z : G ⟶ C => z.hom (DirectSum.of B n (ULift.up 1))) (h G ((ObjectProperty.singleton_iff G G).2 rfl) t)
  change f.hom (p (r (DirectSum.of B n (ULift.up 1)))) = g.hom (p (r (DirectSum.of B n (ULift.up 1)))) at hh
  have hr : r (DirectSum.of B n (ULift.up 1)) = ULift.up 1 := by
    change (DFinsupp.single n (ULift.up 1) : Π₀ i, B i) n = ULift.up 1
    exact DFinsupp.single_eq_same
  rwa [hr, hp] at hh

instance : IsGrothendieckAbelian.{u} Tor.{u} where
  locallySmall := inferInstance
  hasFilteredColimitsOfSize := inferInstance
  ab5OfSize := inferInstance
  hasSeparator := inferInstance

instance torLiftCat : Category.{u} (ULift.{v} Tor.{u}) := uliftCategory Tor

noncomputable instance torLiftPre : Preadditive (ULift.{v} Tor.{u}) :=
  Preadditive.ofFullyFaithful (ULift.equivalence (C := Tor.{u})).symm.fullyFaithfulFunctor

noncomputable instance torLiftAb : Abelian (ULift.{v} Tor.{u}) := by
  let e : Tor.{u} ≌ ULift.{v} Tor.{u} := ULift.equivalence
  have : e.functor.Additive := e.symm.additive_inverse_of_FullyFaithful
  have : HasFiniteProducts (ULift.{v} Tor.{u}) := e.functor.hasFiniteProducts_of_additive_of_essSurj
  exact abelianOfEquivalence e.inverse

instance torLiftGA : IsGrothendieckAbelian.{u} (ULift.{v} Tor.{u}) :=
  IsGrothendieckAbelian.of_equivalence ULift.equivalence

lemma tor_nsmul {A : Tor.{u}} (n : ℕ) : (n • 𝟙 A : A ⟶ A) = ObjectProperty.homMk (AddCommGrpCat.ofHom (n • AddMonoidHom.id A.obj)) := by
  let I := torP.{u}.ι
  apply I.map_injective
  rw [I.map_nsmul, I.map_id]
  rfl

instance : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩
noncomputable def tq : Tor.{u} := ⟨AddCommGrpCat.of (ULift.{u} (AddCircle (1 : ℚ))), by
  intro x
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) x.down
  have h := (AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div (p := (1:ℚ)) (a := a)).2 ⟨a, by simp⟩
  refine ⟨addOrderOf (a : AddCircle (1:ℚ)), addOrderOf_pos_iff.mpr h, ULift.ext _ _ ?_⟩
  change addOrderOf (a : AddCircle (1:ℚ)) • x.down = 0
  rw [← ha]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_refl _)⟩

lemma tq_div (n : ℕ) (hn : 0 < n) : Epi (n • 𝟙 tq.{u}) := by
  rw [tor_nsmul]
  apply torP.{u}.ι.epi_of_epi_map
  apply (AddCommGrpCat.epi_iff_surjective _).2
  intro x
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) x.down
  refine ⟨ULift.up ((a / n : ℚ) : AddCircle (1:ℚ)), ULift.ext _ _ ?_⟩
  change n • ((a / n : ℚ) : AddCircle (1:ℚ)) = x.down
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt hn))]
  exact ha

lemma tq_ne : (𝟙 tq.{u} : tq.{u} ⟶ tq.{u}) ≠ 0 := by
  intro h
  have hh := congrArg (fun f : tq.{u} ⟶ tq.{u} => (f.hom (ULift.up ((1/2 : ℚ) : AddCircle (1:ℚ)))).down) h
  change ((1/2 : ℚ) : AddCircle (1:ℚ)) = 0 at hh
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).1 hh
  have hz' : (z : ℚ) = 1/2 := by simpa [zsmul_eq_mul] using hz
  have hz0 : 0 < z := by exact_mod_cast (show 0 < (z:ℚ) by linarith)
  have hz1 : (1:ℚ) ≤ z := by exact_mod_cast (show (1:ℤ) ≤ z by omega)
  linarith

lemma tor_zero_of_mono (A : Tor.{u}) (h : ∀ n : ℕ, 0 < n → Mono (n • 𝟙 A)) : 𝟙 A = 0 := by
  let I := torP.{u}.ι
  let : I.PreservesMonomorphisms := torP.{u}.preservesMonomorphisms_ι_of_isNormalEpiCategory
  apply I.map_injective
  ext x
  obtain ⟨n, hn, hx⟩ := A.property x
  have := h n hn
  have hm : Mono (I.map (n • 𝟙 A)) := inferInstance
  have hf := (AddCommGrpCat.mono_iff_injective _).1 hm
  apply hf
  change I.map (n • 𝟙 A) x = I.map (n • 𝟙 A) 0
  rw [tor_nsmul]
  exact hx.trans (map_zero _).symm

lemma forgetFilteredSmall : PreservesFilteredColimitsOfSize.{0,0} (forget AddCommGrpCat.{u}) := by
  apply preservesFilteredColimitsOfSize_shrink

def bSub (A : AddCommGrpCat.{u}) (n : ℕ) : AddSubgroup A := (n.factorial • AddMonoidHom.id A).ker

lemma bMono (A : AddCommGrpCat.{u}) : Monotone (bSub A) := by
  intro n m h x hx
  change n.factorial • x = 0 at hx
  change m.factorial • x = 0
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial h
  rw [hk, mul_nsmul, hx, nsmul_zero]

def bSeq (A : Tor.{u}) : ℕ ⥤ Tor.{u} where
  obj n := ⟨AddCommGrpCat.of (bSub A.obj n), fun x => ⟨n.factorial, Nat.factorial_pos _, Subtype.ext x.property⟩⟩
  map f := ObjectProperty.homMk (AddCommGrpCat.ofHom (AddSubgroup.inclusion (bMono A.obj (leOfHom f))))

def bCoc (A : Tor.{u}) : Cocone (bSeq A) where
  pt := A
  ι := { app := fun n => ObjectProperty.homMk (AddCommGrpCat.ofHom (bSub A.obj n).subtype), naturality := by intros; rfl }

lemma bBound (A : Tor.{u}) (n : ℕ) : n.factorial • 𝟙 ((bSeq A).obj n) = 0 := by
  rw [tor_nsmul]
  apply torP.{u}.ι.map_injective
  ext x
  exact Subtype.ext x.property

noncomputable def bCol (A : Tor.{u}) : IsColimit (bCoc A) := by
  let I := torP.{u}.ι
  let U := forget AddCommGrpCat.{u}
  have := forgetFilteredSmall.{u}
  apply isColimitOfReflects I
  letI : ReflectsColimit (bSeq A ⋙ I) U := reflectsColimit_of_reflectsIsomorphisms _ _
  apply isColimitOfReflects U
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    change A.obj at x
    obtain ⟨n, hn, hz⟩ := A.property x
    refine ⟨n, ⟨x, ?_⟩, rfl⟩
    change n.factorial • x = 0
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hn (le_refl n)
    rw [hk, mul_nsmul, hz, nsmul_zero]
  · intro i x y h
    refine ⟨i, 𝟙 i, ?_⟩
    exact congrArg (ConcreteCategory.hom (((bSeq A ⋙ I) ⋙ U).map (𝟙 i))) (Subtype.ext h)

lemma descPres {K : Type*} [Category K] {P : Type*} [Category P] {S : Type*} [Category S]
    {A : Type*} [Category A] (L : P ⥤ S) (W : S ⥤ P) (T : S ⥤ A)
    [HasColimitsOfShape K P] [PreservesColimitsOfShape K L] [PreservesColimitsOfShape K (L ⋙ T)] (e : W ⋙ L ≅ 𝟭 S) :
    PreservesColimitsOfShape K T where
  preservesColimit {F} := by
    let d := colimit.cocone (F ⋙ W)
    let eF : (F ⋙ W) ⋙ L ≅ F := Functor.isoWhiskerLeft F e
    let c := (Cocone.precompose eF.inv).obj (L.mapCocone d)
    have hc : IsColimit c := (IsColimit.precomposeInvEquiv eF _).2 (isColimitOfPreserves L (colimit.isColimit (F ⋙ W)))
    refine ⟨fun {c'} hc' => ⟨?_⟩⟩
    have hd : IsColimit ((L ⋙ T).mapCocone d) := isColimitOfPreserves (L ⋙ T) (colimit.isColimit (F ⋙ W))
    have ht := (IsColimit.precomposeInvEquiv (Functor.isoWhiskerRight eF T) _).2 hd
    have ht' : IsColimit (T.mapCocone c) := IsColimit.ofIsoColimit ht (Cocone.ext (Iso.refl _) (by
      intro j
      simp [c, Functor.map_comp]))
    exact IsColimit.ofIsoColimit ht' ((Cocone.functoriality F T).mapIso (hc.uniqueUpToIso hc'))

lemma eqAdd {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    [HasZeroObject C] [HasZeroObject D] [HasBinaryProducts C] (e : C ≌ D) : e.functor.Additive :=
  e.functor.additive_of_preserves_binary_products

section
variable {D : Type u} [SmallCategory D] {J : GrothendieckTopology D}

instance shModPres (R : Sheaf J RingCat.{u}) (K : Type) [SmallCategory K] :
    PreservesColimitsOfShape K (SheafOfModules.toSheaf.{u} R) := by
  let α := 𝟙 R.obj
  let a := PresheafOfModules.sheafificationAdjunction.{u} α
  let L := PresheafOfModules.sheafification.{u} α
  let T := SheafOfModules.toSheaf.{u} R
  have : PreservesColimitsOfShape K (L ⋙ T) := by
    exact inferInstanceAs (PreservesColimitsOfShape K (PresheafOfModules.toPresheaf.{u} R.obj ⋙ presheafToSheaf J AddCommGrpCat.{u}))
  exact descPres L _ T (asIso a.counit)

lemma shSep (M : Sheaf J AddCommGrpCat.{u}) {U : D} (S : Sieve U) (hs : S ∈ J U) (x y : M.obj.obj (op U))
    (h : ∀ ⦃V : D⦄ ⦃f : V ⟶ U⦄, S f → M.obj.map f.op x = M.obj.map f.op y) : x = y := by
  let G := sheafCompose J (forget AddCommGrpCat.{u})
  exact ((G.obj M).property.isSheafFor S hs).isSeparatedFor.ext h

lemma nsApply {M : Sheaf J AddCommGrpCat.{u}} (n : ℕ) (X : Dᵒᵖ) (x : M.obj.obj X) :
    (n • 𝟙 M : M ⟶ M).hom.app X x = n • x := by
  let F := sheafToPresheaf J AddCommGrpCat.{u} ⋙ (evaluation Dᵒᵖ AddCommGrpCat.{u}).obj X
  change F.map (n • 𝟙 M) x = n • x
  rw [F.map_nsmul, F.map_id]
  rfl

lemma shIdZero (M : Sheaf J AddCommGrpCat.{u}) (h : ∀ U (x : M.obj.obj (op U)), x = 0) : 𝟙 M = 0 := by
  apply (sheafToPresheaf J AddCommGrpCat.{u}).map_injective
  ext U x
  exact h (unop U) x

lemma shZeroApply (M : Sheaf J AddCommGrpCat.{u}) (h : 𝟙 M = 0) (U : D) (x : M.obj.obj (op U)) : x = 0 := by
  exact congrArg (fun f : M ⟶ M => f.hom.app (op U) x) h

lemma locCol {K : Type} [SmallCategory K] [IsFiltered K] {F : K ⥤ Sheaf J AddCommGrpCat.{u}}
    {c : Cocone F} (hc : IsColimit c)
    (hb : ∀ k, ∃ n : ℕ, 0 < n ∧ n • 𝟙 (F.obj k) = 0) (U : D) (x : c.pt.obj.obj (op U)) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : D⦄ ⦃f : V ⟶ U⦄, S f → ∃ n : ℕ, 0 < n ∧ n • (c.pt.obj.map f.op x) = 0 := by
  let W := sheafToPresheaf J AddCommGrpCat.{u}
  let L := presheafToSheaf J AddCommGrpCat.{u}
  let a := sheafificationAdjunction J AddCommGrpCat.{u}
  let G := F ⋙ W
  let P := colimit G
  let e : (F ⋙ W) ⋙ L ≅ F := Functor.isoWhiskerLeft F (asIso a.counit)
  let s := (Cocone.precompose e.inv).obj (L.mapCocone (colimit.cocone G))
  have hs : IsColimit s := (IsColimit.precomposeInvEquiv e _).2 (isColimitOfPreserves L (colimit.isColimit G))
  let q : L.obj P ≅ c.pt := (Cocone.forget F).mapIso (hs.uniqueUpToIso hc)
  let p : P ⟶ c.pt.obj := toSheafify J P ≫ W.map q.hom
  have hl : Presheaf.IsLocallySurjective J p := by dsimp only [p]; infer_instance
  have hp (k : K) : colimit.ι G k ≫ p = (c.ι.app k).hom := by
    have hcomp := (hs.uniqueUpToIso hc).hom.w k
    change e.inv.app k ≫ L.map (colimit.ι G k) ≫ q.hom = c.ι.app k at hcomp
    have hcomp' : L.map (colimit.ι G k) ≫ q.hom = a.counit.app (F.obj k) ≫ c.ι.app k := by
      rw [← hcomp]
      simp [e]
    have hnat : colimit.ι G k ≫ a.unit.app P = a.unit.app (G.obj k) ≫ W.map (L.map (colimit.ι G k)) :=
      a.unit.naturality (colimit.ι G k)
    change colimit.ι G k ≫ a.unit.app P ≫ W.map q.hom = W.map (c.ι.app k)
    rw [← Category.assoc, hnat, Category.assoc, ← W.map_comp, hcomp', W.map_comp, ← Category.assoc]
    have htri : a.unit.app (G.obj k) ≫ W.map (a.counit.app (F.obj k)) = 𝟙 (G.obj k) := a.right_triangle_components _
    rw [htri]
    exact Category.id_comp _
  refine ⟨Presheaf.imageSieve p x, Presheaf.imageSieve_mem J p x, ?_⟩
  intro V f hf
  obtain ⟨y, hy⟩ := hf
  let ev := (evaluation Dᵒᵖ AddCommGrpCat.{u}).obj (op V)
  have := forgetFilteredSmall.{u}
  let hcol := isColimitOfPreserves (forget AddCommGrpCat.{u}) (isColimitOfPreserves ev (colimit.isColimit G))
  obtain ⟨k, z, hz⟩ := Types.jointly_surjective_of_isColimit hcol y
  obtain ⟨n, hn, hbn⟩ := hb k
  refine ⟨n, hn, ?_⟩
  change (colimit.ι G k).app (op V) z = y at hz
  change p.app (op V) y = c.pt.obj.map f.op x at hy
  have he : (c.ι.app k).hom.app (op V) z = c.pt.obj.map f.op x := by
    rw [← hy, ← hz]
    exact congrArg (fun g : G.obj k ⟶ c.pt.obj => g.app (op V) z) (hp k).symm
  change ↑((F.obj k).obj.obj (op V)) at z
  have hz0 : n • z = 0 := by
    have hh : (n • 𝟙 (F.obj k) : F.obj k ⟶ F.obj k).hom.app (op V) z = 0 :=
      congrArg (fun g : F.obj k ⟶ F.obj k => g.hom.app (op V) z) hbn
    rwa [nsApply] at hh
  rw [← he, ← map_nsmul, hz0, map_zero]

lemma locTor (F : Tor.{u} ⥤ Sheaf J AddCommGrpCat.{u}) [F.Additive] [PreservesColimitsOfShape ℕ F]
    (A : Tor.{u}) (U : D) (x : (F.obj A).obj.obj (op U)) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : D⦄ ⦃f : V ⟶ U⦄, S f → ∃ n : ℕ, 0 < n ∧ n • ((F.obj A).obj.map f.op x) = 0 := by
  apply locCol (isColimitOfPreserves F (bCol A)) _ U x
  intro k
  refine ⟨k.factorial, Nat.factorial_pos _, ?_⟩
  change k.factorial • 𝟙 (F.obj ((bSeq A).obj k)) = 0
  simpa only [F.map_nsmul, F.map_id, F.map_zero] using F.congr_map (bBound A k)

lemma modDiv {R : Sheaf J RingCat.{u}} (M : SheafOfModules.{u} R) (n : ℕ) [Epi (n • 𝟙 M)] {U : D} (x : M.val.obj (op U)) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : D⦄ ⦃f : V ⟶ U⦄, S f → ∃ y : M.val.obj (op V), n • y = M.val.map f.op x := by
  let F := SheafOfModules.toSheaf R
  have : PreservesColimitsOfShape WalkingSpan F := shModPres R WalkingSpan
  have : F.PreservesEpimorphisms := preservesEpimorphisms_of_preservesColimitsOfShape F
  have h : Sheaf.IsLocallySurjective (F.map (n • 𝟙 M)) := (Sheaf.isLocallySurjective_iff_epi' _ _).2 inferInstance
  let φ := (F.map (n • 𝟙 M)).hom
  refine ⟨Presheaf.imageSieve φ x, Presheaf.imageSieve_mem J φ x, ?_⟩
  intro V f hf
  obtain ⟨y, hy⟩ := hf
  refine ⟨y, ?_⟩
  change (F.map (n • 𝟙 M)).hom.app (op V) y = (F.obj M).obj.map f.op x at hy
  rw [F.map_nsmul, F.map_id, nsApply] at hy
  exact hy

lemma botCover (J : GrothendieckTopology D) {U : D} (A : AddCommGrpCat.{u}) (a : A) (ha : a ≠ 0)
    (h : (toSheafify J ((Functor.const Dᵒᵖ).obj A)).app (op U) a = 0) : (⊥ : Sieve U) ∈ J U := by
  let P := (Functor.const Dᵒᵖ).obj A
  let p := toSheafify J P
  have h' : p.app (op U) a = p.app (op U) 0 := by simpa using h
  have hh := Presheaf.equalizerSieve_mem J p a 0 h'
  have he : Presheaf.equalizerSieve (F := P) (X := op U) a 0 = ⊥ := by
    apply le_antisymm _ bot_le
    intro V f hf
    exact (ha (by exact hf)).elim
  rw [he] at hh
  exact hh

noncomputable def ratSheaf (J : GrothendieckTopology D) : Sheaf J AddCommGrpCat.{u} :=
  (presheafToSheaf J AddCommGrpCat.{u}).obj ((Functor.const Dᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℚ)))

lemma ratPresMono (n : ℕ) (hn : 0 < n) : Mono (n • 𝟙 (ratSheaf J)) := by
  let A := AddCommGrpCat.of (ULift.{u} ℚ)
  let F := (Functor.const Dᵒᵖ : AddCommGrpCat.{u} ⥤ _) ⋙ presheafToSheaf J AddCommGrpCat.{u}
  have : Mono (n • 𝟙 A) := by
    apply (AddCommGrpCat.mono_iff_injective _).2
    intro x y h
    have hh : (n : ℚ) * x.down = (n : ℚ) * y.down := by
      have he : n • x.down = n • y.down := congrArg ULift.down h
      simpa [nsmul_eq_mul] using he
    exact ULift.ext _ _ (mul_left_cancel₀ (by exact_mod_cast Nat.ne_of_gt hn) hh)
  have h : Mono (F.map (n • 𝟙 A)) := inferInstance
  change Mono (n • 𝟙 (F.obj A))
  simpa only [F.map_nsmul, F.map_id] using h

lemma torNotAb (e : Tor.{u} ≌ Sheaf J AddCommGrpCat.{u}) : False := by
  let M := ratSheaf J
  let G := e.inverse
  have : G.Additive := eqAdd e.symm
  have h : 𝟙 (G.obj M) = 0 := by
    apply tor_zero_of_mono
    intro n hn
    have := ratPresMono (J := J) n hn
    have hh : Mono (G.map (n • 𝟙 M)) := inferInstance
    simpa only [G.map_nsmul, G.map_id] using hh
  have hz : 𝟙 M = 0 := G.map_injective (by simpa only [G.map_id, G.map_zero] using h)
  have hc (U : D) : (⊥ : Sieve U) ∈ J U := by
    let A := AddCommGrpCat.of (ULift.{u} ℚ)
    let a : A := ULift.up 1
    exact botCover J A a (by intro h; have : (1 : ℚ) = 0 := congrArg ULift.down h; norm_num at this)
      (shZeroApply M hz U _)
  have : e.functor.Additive := eqAdd e
  apply tq_ne.{u}
  apply e.functor.map_injective
  rw [e.functor.map_id, e.functor.map_zero]
  apply shIdZero
  intro U x
  exact shSep _ ⊥ (hc U) x 0 (by intro V f hf; exact hf.elim)

lemma torNotMod {R : Sheaf J RingCat.{u}} (e : Tor.{u} ≌ SheafOfModules.{u} R) : False := by
  let F := e.functor
  let T := SheafOfModules.toSheaf.{u} R
  let N := SheafOfModules.unit R
  let A := e.inverse.obj N
  let i : (F ⋙ T).obj A ≅ T.obj N := T.mapIso (e.counitIso.app N)
  let M := F.obj tq.{u}
  have : F.Additive := eqAdd e
  have hd (n : ℕ) (hn : 0 < n) : Epi (n • 𝟙 M) := by
    have := tq_div.{u} n hn
    have hh : Epi (F.map (n • 𝟙 tq.{u})) := inferInstance
    simpa only [F.map_nsmul, F.map_id] using hh
  have hchar (U : D) : ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : D⦄ ⦃f : V ⟶ U⦄, S f →
      ∃ n : ℕ, 0 < n ∧ n • (1 : R.obj.obj (op V)) = 0 := by
    let a : (T.obj N).obj.obj (op U) := (1 : R.obj.obj (op U))
    obtain ⟨S, hs, hS⟩ := locTor (F ⋙ T) A U (i.inv.hom.app (op U) a)
    refine ⟨S, hs, ?_⟩
    intro V f hf
    obtain ⟨n, hn, hh⟩ := hS hf
    refine ⟨n, hn, ?_⟩
    have he := congrArg (fun y => i.hom.hom.app (op V) y) hh
    rw [map_nsmul, map_zero] at he
    have hnat := NatTrans.naturality_apply i.inv.hom f.op a
    have h' : n • (T.obj N).obj.map f.op a = 0 := by
      rw [← hnat] at he
      have hi : i.hom.hom.app (op V) (i.inv.hom.app (op V) ((T.obj N).obj.map f.op a)) = (T.obj N).obj.map f.op a :=
        congrArg (fun g : T.obj N ⟶ T.obj N => g.hom.app (op V) ((T.obj N).obj.map f.op a)) i.inv_hom_id
      rwa [hi] at he
    change n • R.obj.map f.op (1 : R.obj.obj (op U)) = 0 at h'
    rwa [map_one] at h'
  have hz : 𝟙 (T.obj M) = 0 := by
    apply shIdZero
    intro U x
    obtain ⟨S, hs, hS⟩ := hchar U
    apply shSep (T.obj M) S hs x 0
    intro V f hf
    obtain ⟨n, hn, hc⟩ := hS hf
    have := hd n hn
    obtain ⟨S', hs', hS'⟩ := modDiv M n (U := V) (M.val.map f.op x)
    rw [map_zero]
    apply shSep (T.obj M) S' hs'
    intro W g hg
    obtain ⟨y, hy⟩ := hS' hg
    have hh : (n : R.obj.obj (op W)) = 0 := by
      have h0 : (n : R.obj.obj (op V)) = 0 := by simpa [nsmul_eq_mul] using hc
      simpa using congrArg (fun r => R.obj.map g.op r) h0
    have hy0 : n • y = 0 := by rw [← Nat.cast_smul_eq_nsmul (R.obj.obj (op W)) n y, hh, zero_smul]
    rw [map_zero]
    exact hy.symm.trans hy0
  apply tq_ne.{u}
  apply (F ⋙ T).map_injective
  rw [(F ⋙ T).map_id, (F ⋙ T).map_zero]
  exact hz

end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_333955.main := by
  unfold OMA.S_mo_333955.NoUniversalSheafRepresentations
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨D, d, J, ⟨e⟩⟩ := h (ULift OMA.Tor)
    let := d
    exact OMA.torNotAb (ULift.equivalence.trans e)
  · intro h
    obtain ⟨D, d, J, R, ⟨e⟩⟩ := h (ULift OMA.Tor)
    let := d
    exact OMA.torNotMod (ULift.equivalence.trans e)
  · intro h
    obtain ⟨D, d, J, R, _, ⟨e⟩⟩ := h (ULift OMA.Tor)
    let := d
    exact OMA.torNotMod (ULift.equivalence.trans e)
