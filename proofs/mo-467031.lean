import OMAStatements.S_mo_467031

open CategoryTheory Limits OMA.S_mo_467031
open scoped ZeroObject
universe u v
namespace Telescope

lemma gradedQuotient {A k : Type*} [Field k] [Ring A] [Algebra k A]
    {G : ℤ → Submodule k A} {U V W : RightModule A} (d : U ⟶ V) (q : V ⟶ W)
    (p : ℤ → AddSubgroup U) (r : ℤ → AddSubgroup V) (hp : IsRightGrading G p) (hr : IsRightGrading G r)
    (hd : PreservesGrading p r d) (he : Function.Exact d q) (hq : Function.Surjective q) :
    IsRightGrading G (fun s => (r s).map q.hom.toAddMonoidHom) := by
  classical
  let S (s : ℤ) := (r s).map q.hom.toAddMonoidHom
  let D (s : ℤ) : p s →+ r s := {
    toFun := fun x => ⟨d x, hd s x x.property⟩
    map_zero' := Subtype.ext (map_zero d.hom)
    map_add' := fun _ _ => Subtype.ext (map_add d.hom ..) }
  let Q (s : ℤ) : r s →+ S s := {
    toFun := fun x => ⟨q x, ⟨x, x.property, rfl⟩⟩
    map_zero' := Subtype.ext (map_zero q.hom)
    map_add' := fun _ _ => Subtype.ext (map_add q.hom ..) }
  have cD : (DirectSum.coeAddMonoidHom r).comp (DirectSum.map D) =
      d.hom.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom p) := by
    apply DirectSum.addHom_ext
    intro i x
    simp [D]
  have cQ : (DirectSum.coeAddMonoidHom S).comp (DirectSum.map Q) =
      q.hom.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom r) := by
    apply DirectSum.addHom_ext
    intro i x
    simp [Q]
  have sur : Function.Surjective (DirectSum.map Q) := (DirectSum.map_surjective _).2 (by
    intro i x
    obtain ⟨y, hy, hxy⟩ := x.property
    exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change Function.Injective (DirectSum.coeAddMonoidHom S)
    apply (AddMonoidHom.ker_eq_bot_iff _).1
    apply le_antisymm _ bot_le
    intro x (hx : DirectSum.coeAddMonoidHom S x = 0)
    obtain ⟨y, rfl⟩ := sur x
    have hy : q (DirectSum.coeAddMonoidHom r y) = 0 := by
      rwa [← AddMonoidHom.comp_apply, cQ] at hx
    obtain ⟨z, hz⟩ := (he _).mp hy
    obtain ⟨w, hw⟩ := hp.1.2 z
    have hwy : DirectSum.map D w = y := hr.1.1 (by
      change ((DirectSum.coeAddMonoidHom r).comp (DirectSum.map D)) w = _
      rw [cD, AddMonoidHom.comp_apply, hw]
      exact hz)
    change DirectSum.map Q y = 0
    rw [← hwy, ← AddMonoidHom.comp_apply, ← DirectSum.map_comp]
    have hzero (i : ℤ) : (Q i).comp (D i) = 0 := by
      ext x
      change q (d x) = 0
      exact (he _).2 ⟨x, rfl⟩
    have hzmap : DirectSum.map (fun i => (Q i).comp (D i)) = 0 := by
      apply DirectSum.addHom_ext
      intro i x
      simp [hzero]
    rw [hzmap]
    rfl
  · change Function.Surjective (DirectSum.coeAddMonoidHom S)
    intro x
    obtain ⟨y, rfl⟩ := hq x
    obtain ⟨z, rfl⟩ := hr.1.2 y
    exact ⟨DirectSum.map Q z, DFunLike.congr_fun cQ z⟩
  · intro i j a x ha hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨MulOpposite.op a • y, hr.2 i j a y ha hy, map_smul q.hom _ _⟩

section
variable {A : Type*} [Ring A] {U V W : RightModule A}
noncomputable def terms (U V : RightModule A) : ℕ → RightModule A
  | 0 => V
  | 1 => U
  | _ + 2 => 0
noncomputable def diff (d : U ⟶ V) : (j : ℕ) → terms U V (j+1) ⟶ terms U V j
  | 0 => d
  | _+1 => 0
noncomputable abbrev two (d : U ⟶ V) : ChainComplex (RightModule A) ℕ :=
  ChainComplex.of (terms U V) (diff d) (by rintro (_|n) <;> exact zero_comp)
lemma two_d (d : U ⟶ V) (i : ℕ) : (two d).d (i+1) i = diff d i := ChainComplex.of_d ..
noncomputable def aug (d : U ⟶ V) (q : V ⟶ W) (h : d ≫ q = 0) : two d ⟶ (ChainComplex.single₀ _).obj W :=
  ((two d).toSingle₀Equiv W).symm ⟨q, by rw [two_d]; exact h⟩
lemma aug_eq (d : U ⟶ V) (q : V ⟶ W) (h : d ≫ q = 0) : (aug d q h).f 0 = q := by
  exact ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
noncomputable def res (d : U ⟶ V) (q : V ⟶ W) (h : d ≫ q = 0)
    [Projective U] [Projective V] (hs : (ShortComplex.mk d q h).ShortExact) : ProjectiveResolution W where
  complex := two d
  projective := by
    rintro (_ | _ | j)
    · change Projective V; infer_instance
    · change Projective U; infer_instance
    · change Projective (0 : RightModule A); infer_instance
  π := aug d q h
  quasiIso := by
    apply (quasiIso_iff _).mpr
    intro i
    cases i with
    | zero =>
      apply (ChainComplex.quasiIsoAt₀_iff _).2
      let C := (two d).sc' 1 0 0
      let D := ((ChainComplex.single₀ _).obj W).sc' 1 0 0
      let φ : C ⟶ D := (HomologicalComplex.shortComplexFunctor' _ _ 1 0 0).map (aug d q h)
      have hf : C.f = d := two_d d 0
      have hg : C.g = 0 := (two d).shape 0 0 (by decide)
      have hf' : D.f = 0 := HomologicalComplex.single_obj_d (c := ComplexShape.down ℕ) ..
      have hg' : D.g = 0 := HomologicalComplex.single_obj_d (c := ComplexShape.down ℕ) ..
      let c : CokernelCofork C.f := CokernelCofork.ofπ q (by rwa [hf])
      let c' : CokernelCofork D.f := CokernelCofork.ofπ (𝟙 D.X₂) (by simp [hf'])
      let liftC {Z : RightModule A} (s : C.X₂ ⟶ Z) (e : C.f ≫ s = 0) : CokernelCofork d :=
        CokernelCofork.ofπ s (by
          change d ≫ s = 0
          exact (congrArg (fun f => f ≫ s) hf).symm.trans e)
      have fac {Z : RightModule A} (s : C.X₂ ⟶ Z) (e : C.f ≫ s = 0) :
          q ≫ hs.gIsCokernel.desc (liftC s e) = s := by
        exact hs.gIsCokernel.fac (liftC s e) WalkingParallelPair.one
      have hc : IsColimit c := by
        let hq : Epi q := hs.epi_g
        dsimp [c]
        refine CokernelCofork.IsColimit.ofπ _ _ (fun s e => hs.gIsCokernel.desc (liftC s e)) fac ?_
        intro Z s e m hm
        exact (cancel_epi q).1 (hm.trans (fac s e).symm)
      have hc' : IsColimit c' := CokernelCofork.IsColimit.ofπ _ _ (fun s _ => s) (by simp) (by simp)
      have hh : φ.τ₂ ≫ c'.π = c.π ≫ 𝟙 W := by
        exact congrArg (fun x : V ⟶ W => x ≫ 𝟙 W) (aug_eq d q h)
      let data := ShortComplex.HomologyMapData.ofIsColimitCokernelCofork φ hg c hc hg' c' hc' (𝟙 W) hh
      apply (ShortComplex.quasiIso_iff_isIso_homologyMap' φ _ _).2
      rw [data.homologyMap'_eq]
      change IsIso (𝟙 W)
      infer_instance
    | succ i =>
      apply (quasiIsoAt_iff_exactAt' _ _ (by
        exact HomologicalComplex.ExactAt.of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)))).2
      cases i with
      | zero =>
        have hf : (ComplexShape.down ℕ).Rel 2 1 := rfl
        have hg : (ComplexShape.down ℕ).Rel 1 0 := rfl
        rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (ComplexShape.prev_eq' _ hf) (ComplexShape.next_eq' _ hg)]
        apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
        change ((two d).d 2 1).hom.range = ((two d).d 1 0).hom.ker
        rw [two_d d 0, two_d d 1]
        change (0 : _ →ₗ[Aᵐᵒᵖ] U).range = d.hom.ker
        rw [LinearMap.range_zero, LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective _).1 hs.mono_f)]
      | succ i =>
        apply HomologicalComplex.ExactAt.of_isZero
        change IsZero (0 : RightModule A)
        exact isZero_zero _

lemma extTwo {k : Type*} [Field k] [Algebra k A] (G : ℤ → Submodule k A)
    (d : U ⟶ V) (q : V ⟶ W) (h : d ≫ q = 0)
    [Projective U] [Projective V] (hs : (ShortComplex.mk d q h).ShortExact)
    (p : ℤ → AddSubgroup U) (r : ℤ → AddSubgroup V) (m : ℤ → AddSubgroup W)
    (hp : IsRightGrading G p) (hr : IsRightGrading G r)
    (hd : PreservesGrading p r d) (hq : PreservesGrading r m q)
    (he : ∀ t f, HomogeneousToRegular G p t f →
      ∃ g, HomogeneousToRegular G r t g ∧ d ≫ g = f) (i : ℕ) (hi : i ≠ 0) : GradedExtVanishes G m i := by
  let pieces : (j : ℕ) → ℤ → AddSubgroup ((res d q h hs).complex.X j)
    | 0 => r
    | 1 => p
    | _+2 => fun _ => ⊤
  have hz (j : ℕ) : IsZero ((res d q h hs).complex.X (j+2)) := isZero_zero _
  refine ⟨res d q h hs, pieces, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _ | j)
    · exact hr
    · exact hp
    · change IsRightGrading G (fun _ => (⊤ : AddSubgroup ((0 : RightModule A))))
      have : Subsingleton ((0 : RightModule A)) := ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
      constructor
      · exact ⟨Function.injective_of_subsingleton _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
      · simp
  · intro j
    change PreservesGrading (pieces (j+1)) (pieces j) ((two d).d (j+1) j)
    rw [two_d]
    cases j with
    | zero => exact hd
    | succ j =>
      intro s x hx
      have ez : (0 : ((res d q h hs).complex.X (j+2) : Type _) →ₗ[Aᵐᵒᵖ] ((res d q h hs).complex.X (j+1) : Type _)) x = 0 := rfl
      exact ez.symm ▸ (pieces (j+1) s).zero_mem
  · have hh : (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 W).hom = (𝟙 W) := by
      exact congrArg Iso.hom (ChainComplex.single₀ObjXSelf W)
    have haug : resolutionAugmentation (res d q h hs) = q :=
      (congrArg₂ (fun (f : V ⟶ W) (g : W ⟶ W) => f ≫ g) (aug_eq d q h) hh).trans (Category.comp_id q)
    exact haug.symm ▸ hq
  · cases i with
    | zero => exact (hi rfl).elim
    | succ i =>
      cases i with
      | zero =>
        intro t f hf _
        obtain ⟨g, hg, eg⟩ := he t f hf
        refine ⟨g, hg, ?_⟩
        change (two d).d 1 0 ≫ g = f
        rw [two_d]; exact eg
      | succ j =>
        intro t f hf _
        have hzero : f = 0 := (hz j).eq_of_src _ _
        subst f
        exact ⟨0, fun s x hx => by simp, comp_zero⟩
end

abbrev K := ULift.{u} ℚ
abbrev B := ULift.{v} (AddMonoidAlgebra ℚ ℕ)
abbrev R := (B.{v})ᵐᵒᵖ
noncomputable instance : Algebra K.{u} B.{v} := ULift.algebra' ℚ B.{v}
noncomputable abbrev baseGrade (s : ℤ) : Submodule ℚ (AddMonoidAlgebra ℚ ℕ) :=
  AddMonoidAlgebra.gradeBy ℚ (Nat.castAddMonoidHom ℤ) s
noncomputable def G (s : ℤ) : @Submodule K.{u} B.{v} _ _ Algebra.toModule where
  carrier := {b | b.down ∈ baseGrade s}
  zero_mem' := (baseGrade s).zero_mem
  add_mem' := fun ha hb => (baseGrade s).add_mem ha hb
  smul_mem' := fun c _ hb => (baseGrade s).smul_mem c.down hb

lemma memG (s : ℤ) (b : B.{v}) : b ∈ G.{u,v} s ↔ b.down ∈ baseGrade s := Iff.rfl
noncomputable instance : SetLike.GradedMonoid G.{u,v} where
  one_mem := by rw [memG]; exact SetLike.one_mem_graded (A := baseGrade)
  mul_mem := by
    intro i j a b ha hb
    rw [memG] at ha hb ⊢
    exact SetLike.mul_mem_graded ha hb

lemma internalTransfer {ι U V : Type*} [DecidableEq ι] [AddCommGroup U] [AddCommGroup V]
    {S T : Type*} [SetLike S U] [SetLike T V] [AddSubmonoidClass S U] [AddSubmonoidClass T V]
    (p : ι → S) (q : ι → T) (e : U ≃+ V) (h : ∀ i x, x ∈ p i ↔ e x ∈ q i)
    (hq : DirectSum.IsInternal q) : DirectSum.IsInternal p := by
  let f (i : ι) : ↥(p i) →+ ↥(q i) := {
    toFun := fun x => ⟨e x, (h i x).mp x.property⟩
    map_zero' := Subtype.ext (map_zero e)
    map_add' := fun _ _ => Subtype.ext (map_add e ..) }
  have hf : ∀ i, Function.Bijective (f i) := by
    intro i
    constructor
    · intro x y he
      exact Subtype.ext (e.injective (congrArg Subtype.val he))
    · intro y
      exact ⟨⟨e.symm y, (h i _).mpr (by simp [y.property])⟩, Subtype.ext (e.apply_symm_apply _)⟩
  have hc : (DirectSum.coeAddMonoidHom q).comp (DirectSum.map f) =
      e.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom p) := by
    apply DirectSum.addHom_ext
    intro i x
    simp [f]
  have hb := hq.comp (show Function.Bijective (DirectSum.map f) from
    ⟨(DirectSum.map_injective f).2 (fun i => (hf i).1), (DirectSum.map_surjective f).2 (fun i => (hf i).2)⟩)
  change Function.Bijective ((DirectSum.coeAddMonoidHom q).comp (DirectSum.map f)) at hb
  rw [hc] at hb
  exact ⟨fun _ _ hh => hb.1 (congrArg e hh), fun x => by
    obtain ⟨y, hy⟩ := hb.2 (e x)
    exact ⟨y, e.injective hy⟩⟩

noncomputable instance : GradedAlgebra G.{u,v} :=
  (internalTransfer G.{u,v} baseGrade ULift.ringEquiv.toAddEquiv memG.{u,v}
    (DirectSum.Decomposition.isInternal baseGrade)).gradedAlgebra

lemma gneg (s : ℤ) (hs : s < 0) : G.{u,v} s = ⊥ := by
  apply le_antisymm _ bot_le
  intro b hb
  rw [memG, AddMonoidAlgebra.mem_gradeBy_iff] at hb
  change b = 0
  apply ULift.ext
  apply AddMonoidAlgebra.ext
  ext j
  change b.down.coeff j = 0
  by_contra hj
  have hx := hb (Finsupp.mem_support_iff.mpr hj)
  change (j : ℤ) = s at hx
  omega

lemma gfin (j : ℕ) : FiniteDimensional K.{u} (G.{u,v} (j : ℤ)) := by
  let f : G.{u,v} (j : ℤ) →ₗ[K.{u}] K.{u} := {
    toFun := fun a => ⟨a.val.down.coeff j⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  apply FiniteDimensional.of_injective f
  rw [← LinearMap.ker_eq_bot]
  apply le_antisymm _ bot_le
  intro b (hb : f b = 0)
  change b = 0
  apply Subtype.ext
  apply ULift.ext
  apply AddMonoidAlgebra.ext
  ext m
  change b.val.down.coeff m = 0
  by_cases h : m = j
  · subst m
    exact congrArg ULift.down hb
  · by_contra hm
    have hh := (AddMonoidAlgebra.mem_gradeBy_iff ..).1 ((memG ..).1 b.property)
      (Finsupp.mem_support_iff.mpr hm)
    change (m : ℤ) = (j : ℤ) at hh
    omega

noncomputable abbrev F (ι : Type) : RightModule B.{v} := ModuleCat.of R.{v} (ι →₀ R.{v})
noncomputable def fg {ι : Type} (w : ι → ℤ) (s : ℤ) : AddSubgroup (F.{v} ι) where
  carrier := {x | ∀ i, MulOpposite.unop (x i) ∈ G.{0,v} (s - w i)}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' := fun ha hb i => Submodule.add_mem _ (ha i) (hb i)
  neg_mem' := fun hx i => Submodule.neg_mem _ (hx i)

noncomputable def coeffs {ι : Type} : F.{v} ι ≃+ AddMonoidAlgebra ℚ (ι × ℕ) :=
  (Finsupp.mapRange.addEquiv (MulOpposite.opAddEquiv.symm.trans
    (ULift.ringEquiv.toAddEquiv.trans (AddMonoidAlgebra.coeffAddEquiv)))).trans
    (Finsupp.curryAddEquiv.symm.trans AddMonoidAlgebra.coeffAddEquiv.symm)

lemma coeffs_apply {ι : Type} (x : F.{v} ι) (i : ι) (j : ℕ) :
    (coeffs x).coeff (i,j) = (MulOpposite.unop (x i)).down.coeff j := by
  simp [coeffs, Finsupp.mapRange.addEquiv]
  rfl

lemma fgInternal {ι : Type} [AddMonoid ι] (w : ι →+ ℤ) : DirectSum.IsInternal (fg.{v} w) := by
  let w' : ι × ℕ →+ ℤ := w.comp (AddMonoidHom.fst _ _) + (Nat.castAddMonoidHom ℤ).comp (AddMonoidHom.snd _ _)
  refine internalTransfer (fg w) (AddMonoidAlgebra.gradeBy ℚ w') coeffs ?_ (AddMonoidAlgebra.gradeBy.isInternal w')
  intro s x
  rw [AddMonoidAlgebra.mem_gradeBy_iff]
  constructor
  · rintro hx ⟨i,j⟩ hp
    have hpc := Finsupp.mem_support_iff.mp hp
    rw [coeffs_apply] at hpc
    have h := (AddMonoidAlgebra.mem_gradeBy_iff ..).1 ((memG ..).1 (hx i)) (Finsupp.mem_support_iff.mpr hpc)
    change (j : ℤ) = s - w i at h
    change w i + (j : ℤ) = s
    omega
  · intro h i
    apply (memG ..).2
    apply (AddMonoidAlgebra.mem_gradeBy_iff ..).2
    intro j hj
    have hh : (coeffs x).coeff (i,j) ≠ 0 := by
      rw [coeffs_apply]
      exact Finsupp.mem_support_iff.mp hj
    have hp := h (a := (i,j)) (Finsupp.mem_support_iff.mpr hh)
    change w i + (j : ℤ) = s at hp
    change (j : ℤ) = s - w i
    omega

lemma fgGrading {ι : Type} [AddMonoid ι] (w : ι →+ ℤ) : IsRightGrading G.{u,v} (fg.{v} w) := by
  refine ⟨fgInternal w, ?_⟩
  intro r s a x ha hx i
  change MulOpposite.unop (x i) * a ∈ G.{0,v} (s + r - w i)
  have hh : a ∈ G.{0,v} r := (memG.{0,v} ..).2 ((memG.{u,v} ..).1 ha)
  rw [show s+r-w i = s-w i+r by omega]
  exact SetLike.mul_mem_graded (hx i) hh

noncomputable def gen {ι : Type} (j : ι) : F.{v} ι := Finsupp.single j 1
noncomputable def X : R.{v} := MulOpposite.op ⟨AddMonoidAlgebra.single 1 1⟩
noncomputable def delta : F.{v} ℕ ⟶ F.{v} ℤ :=
  ModuleCat.ofHom (Finsupp.linearCombination R.{v} (fun j => gen (-(j : ℤ)) - X • gen (-(j+1 : ℤ))))

@[simp] lemma delta_gen (j : ℕ) : delta.{v} (gen j) = gen (-(j : ℤ)) - X • gen (-(j+1 : ℤ)) := by
  simp [delta, gen]

lemma sing_smul {ι : Type} (j : ι) (a : R.{v}) : (Finsupp.single j a : F.{v} ι) = a • gen j := by
  change Finsupp.single j a = a • Finsupp.single j (1 : R.{v})
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

lemma delta_step (b : F.{v} ℕ) (n : ℕ) : (delta b) (-(n : ℤ)) = b n - (if n = 0 then 0 else b (n-1) * X) := by
  induction b using Finsupp.induction_linear with
  | zero => split <;> simp
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply, hx, hy]
    split <;> simp only [add_mul, sub_zero] <;> abel
  | single i a =>
    rw [sing_smul, map_smul, delta_gen]
    simp only [Finsupp.smul_apply, smul_sub, Finsupp.sub_apply, smul_eq_mul, gen, Finsupp.single_apply]
    have h₁ : (-(i:ℤ) = -(n:ℤ)) ↔ i = n := by omega
    by_cases hn : n = 0
    · have h₂ : -(i+1:ℤ) ≠ -(n:ℤ) := by omega
      simp only [h₁, if_neg h₂, if_pos hn, mul_zero, sub_zero]
    · have h₂ : (-(i+1:ℤ) = -(n:ℤ)) ↔ i = n-1 := by omega
      simp only [h₁, h₂, if_neg hn]
      split <;> simp

lemma injectDelta : Function.Injective delta.{v} := by
  change Function.Injective delta.hom
  rw [← LinearMap.ker_eq_bot]
  apply le_antisymm _ bot_le
  intro b (hb : delta b = 0)
  change b = 0
  ext n
  change b n = 0
  induction n with
  | zero => simpa [hb] using (delta_step b 0).symm
  | succ n ih => simpa [hb, ih] using (delta_step b (n+1)).symm

noncomputable abbrev M : RightModule B.{v} := ModuleCat.of R.{v} ((F.{v} ℤ) ⧸ delta.{v}.hom.range)
noncomputable def q : F.{v} ℤ ⟶ M.{v} := ModuleCat.ofHom delta.{v}.hom.range.mkQ
lemma dq : delta.{v} ≫ q.{v} = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change delta.hom.range.mkQ (delta.hom x) = 0
  exact (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ _)
lemma seq : (ShortComplex.mk delta.{v} q.{v} dq).ShortExact := by
  apply ShortComplex.ShortExact.mk'
  · apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
    exact (Submodule.ker_mkQ _).symm
  · exact (ModuleCat.mono_iff_injective delta).2 injectDelta
  · exact (ModuleCat.epi_iff_surjective q).2 (Submodule.mkQ_surjective _)

noncomputable def cf (m : ℕ) : R.{v} →+ ℚ :=
  (Finsupp.applyAddHom m).comp (AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom.comp
    (ULift.ringEquiv.toAddMonoidHom.comp MulOpposite.opAddEquiv.symm.toAddMonoidHom))
lemma cf_eq (m : ℕ) (a : R.{v}) : cf m a = a.unop.down.coeff m := rfl

lemma cf_mulX_zero (a : R.{v}) : cf 0 (X * a) = 0 := by
  rw [cf_eq]
  change (a.unop.down * AddMonoidAlgebra.single 1 1).coeff 0 = 0
  exact AddMonoidAlgebra.coeff_mul_single_of_forall_add_ne 1 _ (by intro n; omega)
lemma cf_mulX_succ (a : R.{v}) (j : ℕ) : cf (j+1) (X * a) = cf j a := by
  rw [cf_eq, cf_eq]
  change (a.unop.down * AddMonoidAlgebra.single 1 1).coeff (j+1) = _
  simp

lemma noExtend (g : F.{v} ℤ ⟶ RightRegular B.{v})
    (hg : ∀ j : ℕ, g (delta (gen j)) = 1) : False := by
  let a (j : ℕ) : R.{v} := g (gen (-(j : ℤ)))
  have ha (j : ℕ) : a j = 1 + X * a (j+1) := by
    have h := hg j
    rw [delta_gen, map_sub, map_smul] at h
    have hh : g (gen (-(j+1 : ℤ))) = a (j+1) := by simp [a]
    rw [hh] at h
    exact sub_eq_iff_eq_add.mp h
  have hc (i j : ℕ) : cf i (a j) = 1 := by
    induction i generalizing j with
    | zero => rw [ha, map_add, cf_mulX_zero, add_zero, cf_eq]; exact AddMonoidAlgebra.coeff_one_zero
    | succ i ih =>
      rw [ha, map_add, cf_mulX_succ, ih]
      have hh : cf (i+1) (1 : R.{v}) = 0 := by simp [cf_eq, AddMonoidAlgebra.one_def]
      rw [hh, zero_add]
  have hor : ∀ i : ℕ, i ∈ (a 0).unop.down.coeff.support := by
    intro i
    apply Finsupp.mem_support_iff.mpr
    rw [← cf_eq, hc]
    exact one_ne_zero
  have h := hor ((a 0).unop.down.coeff.support.sup id + 1)
  have hle := Finset.le_sup (f := id) h
  exact Nat.not_succ_le_self _ hle

lemma notProj : ¬ Projective M.{v} := by
  intro h
  let s := seq.{v}.splittingOfProjective
  let f : F.{v} ℕ ⟶ RightRegular B.{v} := ModuleCat.ofHom (Finsupp.linearCombination _ (fun _ => 1))
  apply noExtend (s.r ≫ f)
  intro j
  change ((delta ≫ s.r) ≫ f) (gen j) = 1
  have hh : delta ≫ s.r = 𝟙 _ := s.f_r
  rw [hh, Category.id_comp]
  simp [f, gen]

abbrev wn : ℕ →+ ℤ := -(Nat.castAddMonoidHom ℤ)
abbrev wz : ℤ →+ ℤ := AddMonoidHom.id ℤ

lemma gen_grade {ι : Type} (w : ι → ℤ) (j : ι) : gen.{v} j ∈ fg w (w j) := by
  classical
  intro i
  change (Finsupp.single j (1 : R.{v}) i).unop ∈ G.{0,v} (w j - w i)
  by_cases h : i = j
  · subst i
    simpa using (SetLike.one_mem_graded (A := G.{0,v}))
  · simp [Ne.symm h]

lemma x_grade : X.{v}.unop ∈ G.{u,v} 1 := by
  exact (memG.{u,v} _ _).2 (AddMonoidAlgebra.single_mem_gradeBy (Nat.castAddMonoidHom ℤ) 1 1)

lemma deltaPres : PreservesGrading (fg.{v} wn) (fg.{v} wz) delta.{v} := by
  intro s b hb
  have hr (j : ℕ) : delta.{v} (gen j) ∈ fg wz (wn j) := by
    rw [delta_gen]
    apply AddSubgroup.sub_mem
    · exact gen_grade wz (-(j:ℤ))
    · have hh := (fgGrading.{0,v} wz).2 1 (-(j+1:ℤ)) _ _ x_grade (gen_grade wz (-(j+1:ℤ)))
      change X • gen (-(j+1:ℤ)) ∈ fg wz (-(j+1:ℤ)+1) at hh
      rw [show -(j+1:ℤ)+1 = wn j by simp [wn]] at hh
      exact hh
  change Finsupp.linearCombination R.{v} _ b ∈ fg wz s
  rw [Finsupp.linearCombination_apply]
  apply AddSubgroup.sum_mem
  intro j _
  have hh := (fgGrading.{0,v} wz).2 (s-wn j) (wn j) (b j).unop _ (hb j) (hr j)
  rw [show wn j + (s-wn j) = s by omega, delta_gen] at hh
  exact hh

lemma homVals {ι : Type} (w : ι → ℤ) (t : ℤ) (a : ι → R.{v})
    (ha : ∀ i, (a i).unop ∈ G.{u,v} (w i + t)) :
    HomogeneousToRegular G.{u,v} (fg w) t (ModuleCat.ofHom (Finsupp.linearCombination R a)) := by
  intro s b hb
  change (Finsupp.linearCombination R a b).unop ∈ G.{u,v} (s+t)
  rw [Finsupp.linearCombination_apply]
  change MulOpposite.opAddEquiv.symm (∑ i ∈ b.support, b i • a i) ∈ _
  rw [map_sum]
  apply Submodule.sum_mem
  intro j _
  change (a j).unop * (b j).unop ∈ G.{u,v} (s+t)
  have hbj : (b j).unop ∈ G.{u,v} (s-w j) := (memG.{u,v} ..).2 ((memG.{0,v} ..).1 (hb j))
  rw [show s+t = w j+t+(s-w j) by omega]
  exact SetLike.mul_mem_graded (ha j) hbj

lemma gradedExtend (t : ℤ) (f : F.{v} ℕ ⟶ RightRegular B.{v})
    (hf : HomogeneousToRegular G.{u,v} (fg wn) t f) :
    ∃ g : F.{v} ℤ ⟶ RightRegular B.{v}, HomogeneousToRegular G.{u,v} (fg wz) t g ∧ delta ≫ g = f := by
  let a (j : ℕ) : R.{v} := f (gen j)
  have ha (j : ℕ) : (a j).unop ∈ G.{u,v} (-(j:ℤ)+t) := hf (wn j) _ (gen_grade wn j)
  let N := t.toNat + 1
  have haz (j : ℕ) (hj : N ≤ j) : a j = 0 := by
    have hh := ha j
    rw [gneg _ (by dsimp [N] at hj; omega)] at hh
    apply MulOpposite.unop_injective
    simpa using hh
  let b : ℕ → ℕ → R.{v} := fun m => Nat.rec (fun _ => 0) (fun _ c j => a j + X * c (j+1)) m
  have b0 (j : ℕ) : b 0 j = 0 := rfl
  have bs (m j : ℕ) : b (m+1) j = a j + X * b m (j+1) := rfl
  have bst (m j : ℕ) (h : N ≤ j+m) : b (m+1) j = b m j := by
    induction m generalizing j with
    | zero => rw [bs, b0, b0, haz j (by omega), mul_zero, add_zero]
    | succ m ih => rw [bs (m+1) j, bs m j, ih (j+1) (by omega)]
  have bg (m j : ℕ) : (b m j).unop ∈ G.{u,v} (-(j:ℤ)+t) := by
    induction m generalizing j with
    | zero => exact Submodule.zero_mem _
    | succ m ih =>
      rw [bs, MulOpposite.unop_add]
      apply Submodule.add_mem _ (ha j)
      change (b m (j+1)).unop * X.unop ∈ _
      rw [show -(j:ℤ)+t = -((j+1:ℕ):ℤ)+t+1 by omega]
      exact SetLike.mul_mem_graded (ih (j+1)) x_grade.{u,v}
  let c (i : ℤ) := if i ≤ 0 then b N i.natAbs else 0
  have hc (i : ℤ) : (c i).unop ∈ G.{u,v} (wz i+t) := by
    dsimp [c]
    split
    · rename_i h
      have h' : -(i.natAbs:ℤ) + t = i + t := by omega
      simpa only [h'] using bg N i.natAbs
    · exact Submodule.zero_mem _
  have hci (j : ℕ) : c (-(j:ℤ)) = b N j := by simp [c]
  refine ⟨ModuleCat.ofHom (Finsupp.linearCombination R c), homVals wz t c hc, ?_⟩
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro j r
  rw [sing_smul, map_smul, map_smul]
  congr 1
  change (ModuleCat.ofHom (Finsupp.linearCombination R c)) (delta (gen j)) = a j
  rw [delta_gen, map_sub, map_smul]
  change (Finsupp.linearCombination R c (gen (-(j:ℤ)))) - X * (Finsupp.linearCombination R c (gen (-(j+1:ℤ)))) = a j
  simp only [gen, Finsupp.linearCombination_single, one_smul]
  rw [hci, show -(j+1:ℤ) = -((j+1:ℕ):ℤ) by omega, hci]
  exact sub_eq_iff_eq_add.mpr ((bst N j (by omega)).symm.trans (bs N j))

noncomputable def mGrade (s : ℤ) : AddSubgroup M.{v} := (fg wz s).map q.hom.toAddMonoidHom

lemma mGrading : IsRightGrading G.{u,v} mGrade.{v} := by
  apply gradedQuotient delta q _ _ (fgGrading wn) (fgGrading wz) deltaPres _ (Submodule.mkQ_surjective _)
  intro x
  change (delta.hom.range.mkQ x = 0) ↔ x ∈ delta.hom.range
  exact Submodule.Quotient.mk_eq_zero _

lemma extV (i : ℕ) (hi : i ≠ 0) : GradedExtVanishes G.{u,v} mGrade.{v} i := by
  have : Projective (F.{v} ℕ) := by infer_instance
  have : Projective (F.{v} ℤ) := by infer_instance
  exact extTwo G.{u,v} delta q dq seq _ _ mGrade (fgGrading wn) (fgGrading wz) deltaPres
    (fun s x hx => ⟨x, hx, rfl⟩) gradedExtend i hi

lemma finitePd : projectiveDimension M.{v} < ⊤ := by
  have : Projective (F.{v} ℕ) := by infer_instance
  have : Projective (F.{v} ℤ) := by infer_instance
  have hh : HasProjectiveDimensionLE M.{v} 1 := seq.hasProjectiveDimensionLT_X₃ 1
    (show HasProjectiveDimensionLT (F.{v} ℕ) 1 by infer_instance)
    (show HasProjectiveDimensionLT (F.{v} ℤ) 2 by infer_instance)
  exact lt_top_iff_ne_top.mpr ((projectiveDimension_ne_top_iff (X := M)).mpr ⟨1, hh⟩)

lemma notZero : ¬ IsZero M.{v} := by
  intro hh
  have : HasProjectiveDimensionLT M.{v} 0 := hh.hasProjectiveDimensionLT_zero
  exact notProj (projective_iff_hasProjectiveDimensionLT_one.mpr (hasProjectiveDimensionLT_of_ge M 0 1 (by omega)))

end Telescope

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467031.main) := by
  intro h
  have he := h Telescope.G Telescope.gneg Telescope.gfin Telescope.M Telescope.mGrade Telescope.mGrading
    Telescope.notZero Telescope.finitePd 0 Telescope.extV
  change projectiveDimension Telescope.M = 0 at he
  exact Telescope.notProj ((projectiveDimension_eq_zero_iff (X := Telescope.M)).mp he).1
