import OMAStatements.S_mo_319665

open CategoryTheory Category MonoidalCategory Limits HomologicalComplex
open scoped HomologicalComplex
open OMA.S_mo_319665

namespace DgExample
noncomputable section
universe u v
abbrev B := ULift.{v} Bool

section
variable {V : Type*} [Category V] [MonoidalCategory V] [HasZeroMorphisms V] (T : V)

def A : B.{v} → B.{v} → V
  | ⟨false⟩, ⟨false⟩ | ⟨true⟩, ⟨true⟩ => 𝟙_ V
  | _, _ => T

def aid (x : B.{v}) : 𝟙_ V ⟶ A T x x := by
  rcases x with ⟨_|_⟩ <;> exact 𝟙 _

def ac : (x y z : B.{v}) → A T x y ⊗ A T y z ⟶ A T x z
  | ⟨false⟩, ⟨false⟩, ⟨false⟩ | ⟨true⟩, ⟨true⟩, ⟨true⟩ => (λ_ _).hom
  | ⟨false⟩, ⟨false⟩, ⟨true⟩ | ⟨true⟩, ⟨true⟩, ⟨false⟩ => (λ_ _).hom
  | ⟨false⟩, ⟨true⟩, ⟨true⟩ | ⟨true⟩, ⟨false⟩, ⟨false⟩ => (ρ_ _).hom
  | ⟨false⟩, ⟨true⟩, ⟨false⟩ | ⟨true⟩, ⟨false⟩, ⟨true⟩ => 0

abbrev enr (wz : ∀ {X Y : V} (Z : V), (0 : X ⟶ Y) ▷ Z = 0)
    (zw : ∀ {X Y : V} (Z : V), Z ◁ (0 : X ⟶ Y) = 0) : EnrichedCategory V B.{v} where
  Hom := A T
  id := aid T
  comp := ac T
  id_comp x y := by
    rcases x with ⟨_|_⟩ <;> rcases y with ⟨_|_⟩ <;> simp [aid, ac, A]
  comp_id x y := by
    rcases x with ⟨_|_⟩ <;> rcases y with ⟨_|_⟩ <;> simp [aid, ac, A, unitors_equal]
  assoc a b c d := by
    rcases a with ⟨_|_⟩ <;> rcases b with ⟨_|_⟩ <;> rcases c with ⟨_|_⟩ <;>
      rcases d with ⟨_|_⟩ <;> simp only [ac, A]
    all_goals first | (solve | monoidal) | skip
    all_goals
      change (α_ T T T).inv ≫ (0 : T ⊗ T ⟶ 𝟙_ V) ▷ T ≫ (λ_ T).hom =
        T ◁ (0 : T ⊗ T ⟶ 𝟙_ V) ≫ (ρ_ T).hom
      rw [wz T, zw T]
      simp
end

variable (k : Type u) [Field k]

abbrev I := 𝟙_ (Cochains k)
abbrev K := ModuleCat.of k k
abbrev M := ModuleCat.of k (k × k)

def D : Cochains k where
  X _ := M k
  d i j := if i = -1 ∧ j = 0 then 𝟙 _ else 0
  shape i j h := by
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      exact (h (by decide)).elim
    · rfl
  d_comp_d' i j l _ _ := by
    split_ifs <;> simp_all

set_option maxHeartbeats 1200000 in
lemma tz {X Y X' Y' : Cochains k} (f : X ⟶ X') (g : Y ⟶ Y') (h : f = 0 ∨ g = 0) :
    f ⊗ₘ g = 0 := by
  apply HomologicalComplex.Hom.ext
  funext j
  change (mapBifunctorMap f g (curriedTensor (ModuleCat k)) (ComplexShape.up ℤ)).f j = _
  apply mapBifunctor.hom_ext
  intro i l e
  rcases h with rfl | rfl <;> simp [ι_mapBifunctorMap]

instance dg : EnrichedCategory (Cochains k) B.{v} :=
  enr (D k) (fun _ ↦ tz k _ _ (Or.inl rfl)) (fun _ ↦ tz k _ _ (Or.inr rfl))

lemma unitDiff (i j : ℤ) : (I k).d i j = 0 := by
  apply single_obj_d

lemma unitZero (i : ℤ) (hi : i ≠ 0) : IsZero ((I k).X i) := by
  apply isZero_single_obj_X _ _ _ _ hi

lemma unit_ext {T : Cochains k} {f g : I k ⟶ T} (h : f.f 0 = g.f 0) : f = g := by
  apply from_single_hom_ext h

lemma unit_homotopy {f g : I k ⟶ I k} (h : Homotopy f g) : f = g := by
  apply unit_ext
  simpa [dNext, prevD, unitDiff] using h.comm 0

lemma off_homotopy (f g : I k ⟶ D k) : Nonempty (Homotopy f g) := by
  refine ⟨{ hom := fun i j ↦ if i = 0 ∧ j = -1 then f.f i - g.f i else 0
            zero := ?_, comm := ?_ }⟩
  · intro i j h
    by_cases e : i = 0 ∧ j = -1
    · obtain ⟨rfl, rfl⟩ := e
      exact (h (by decide)).elim
    · exact if_neg e
  · intro i
    by_cases hi : i = 0
    · subst i
      have hp : (ComplexShape.up ℤ).prev 0 = -1 := ComplexShape.prev_eq' _ (by decide)
      change f.f 0 = ((I k).d 0 _ ≫ _) + (_ ≫ (D k).d _ 0) + g.f 0
      rw [unitDiff, zero_comp, hp]
      simp only [D, and_self, if_true, comp_id]
      exact ((congrArg (· + g.f 0) (zero_add (f.f 0 - g.f 0))).trans (sub_add_cancel _ _)).symm
    · exact (unitZero k i hi).eq_of_src _ _

abbrev Z := CycleCat k B.{v}
abbrev R := boundaryRel k B.{v}
abbrev Q := CategoryTheory.Quotient.functor (R.{u,v} k)

def z {X Y : Z.{u,v} k} : X ⟶ Y :=
  ForgetEnrichment.homOf (Cochains k) 0

lemma cross_zero {X Y : Z.{u,v} k} (h : X ≠ Y) (f : X ⟶ Y) (g : Y ⟶ X) :
    f ≫ g = z k := by
  change B.{v} at X Y
  rcases X with ⟨_|_⟩ <;> rcases Y with ⟨_|_⟩
  all_goals try exact (h rfl).elim
  all_goals
    change ((λ_ (I k)).inv ≫ ((show I k ⟶ D k from f) ⊗ₘ (show I k ⟶ D k from g))) ≫
      (0 : D k ⊗ D k ⟶ I k) = 0
    exact comp_zero

lemma rel_iff {X Y : Z.{u,v} k} (f g : X ⟶ Y) : R k f g ↔ (X = Y → f = g) := by
  change B.{v} at X Y
  rcases X with ⟨_|_⟩ <;> rcases Y with ⟨_|_⟩
  all_goals first | (refine ⟨fun h _ ↦ unit_homotopy k h.some, fun h ↦ ?_⟩; cases h rfl; exact ⟨Homotopy.refl _⟩) | (refine ⟨fun _ h ↦ ?_, fun _ ↦ off_homotopy k f g⟩; cases h)

instance cong : Congruence (R.{u,v} k) where
  equivalence := by
    intro X Y
    constructor
    · intro f; exact (rel_iff k _ _).2 (fun _ ↦ rfl)
    · intro f g h; exact (rel_iff k _ _).2 (fun e ↦ ((rel_iff k _ _).1 h e).symm)
    · intro f g l h₁ h₂; exact (rel_iff k _ _).2 (fun e ↦ ((rel_iff k _ _).1 h₁ e).trans ((rel_iff k _ _).1 h₂ e))
  comp_left := by
    intro X Y T f g g' h
    apply (rel_iff k _ _).2
    intro e
    subst T
    by_cases hXY : X = Y
    · rw [(rel_iff k _ _).1 h hXY.symm]
    · rw [cross_zero k hXY, cross_zero k hXY]
  comp_right := by
    intro X Y T f f' g h
    apply (rel_iff k _ _).2
    intro e
    subst T
    by_cases hXY : X = Y
    · rw [(rel_iff k _ _).1 h hXY]
    · rw [cross_zero k hXY, cross_zero k hXY]

def unitVal (f : I k ⟶ I k) : k :=
  (show K k ⟶ K k from f.f 0).hom 1

lemma linearAtOne {f g : k →ₗ[k] k} (h : f 1 = g 1) : f = g := by
  apply LinearMap.ext
  intro x
  calc
    f x = f (x • (1 : k)) := by rw [smul_eq_mul, mul_one]
    _ = g (x • (1 : k)) := by rw [map_smul, map_smul, h]
    _ = g x := by rw [smul_eq_mul, mul_one]

lemma unitVal_inj : Function.Injective (unitVal k) := by
  intro f g h
  apply unit_ext
  exact ModuleCat.hom_ext (linearAtOne k h)

lemma q_inj {X : Z.{u,v} k} {f g : X ⟶ X} (h : (Q k).map f = (Q k).map g) : f = g :=
  (rel_iff k _ _).1 ((CategoryTheory.Quotient.functor_map_eq_iff (R k) f g).1 h) rfl

lemma w_iso : W k B.{v} ≤ MorphismProperty.isomorphisms (Z.{u,v} k) := by
  intro X Y f hf
  let : IsIso ((Q k).map f) := hf
  obtain ⟨g, hg⟩ := (Q k).map_surjective (inv ((Q k).map f))
  have h₁ : f ≫ g = 𝟙 X := q_inj k (by rw [Functor.map_comp, hg, IsIso.hom_inv_id, (Q k).map_id])
  have h₂ : g ≫ f = 𝟙 Y := q_inj k (by rw [Functor.map_comp, hg, IsIso.inv_hom_id, (Q k).map_id])
  exact ⟨⟨g, h₁, h₂⟩⟩

lemma Z_small (X : Z.{u,v} k) : ∃ F : (X ⟶ X) → k, Function.Injective F := by
  change B.{v} at X
  rcases X with ⟨_|_⟩ <;> exact ⟨unitVal k, unitVal_inj k⟩

lemma H_small (U V : HZero k B.{v}) : ∃ F : (U ⟶ V) → k, Function.Injective F := by
  rcases U with ⟨X⟩
  rcases V with ⟨Y⟩
  change ∃ F : ((Q k).obj X ⟶ (Q k).obj Y) → k, Function.Injective F
  by_cases e : X = Y
  · subst Y
    obtain ⟨F, hf⟩ := Z_small k X
    refine ⟨fun f ↦ F ((Q k).preimage f), ?_⟩
    intro f g h
    simpa using congrArg ((Q k).map) (hf h)
  · refine ⟨fun _ ↦ 0, ?_⟩
    intro f g _
    obtain ⟨f, rfl⟩ := (Q k).map_surjective f
    obtain ⟨g, rfl⟩ := (Q k).map_surjective g
    exact CategoryTheory.Quotient.sound (R k) ((rel_iff k f g).2 (fun he ↦ (e he).elim))

def mulVec (a : k × k) : K k ⟶ M k :=
  ModuleCat.ofHom ((LinearMap.id : k →ₗ[k] k).smulRight a)

def toD (a : k × k) : I k ⟶ D k :=
  mkHomFromSingle (K := D k) (j := 0) (mulVec k a) (fun _ _ ↦ by
    change mulVec k a ≫ (0 : M k ⟶ M k) = 0
    exact comp_zero)

lemma toD_inj : Function.Injective (toD k) := by
  intro a b h
  have he := congrArg (fun f : I k ⟶ D k ↦ f.f 0) h
  simp only [toD, mkHomFromSingle_f] at he
  change (singleObjXSelf (ComplexShape.up ℤ) 0 (K k)).hom ≫ mulVec k a =
    (singleObjXSelf (ComplexShape.up ℤ) 0 (K k)).hom ≫ mulVec k b at he
  have hm : mulVec k a = mulVec k b := (cancel_epi _).mp he
  have hv := congrArg (fun f : K k ⟶ M k ↦ f.hom 1) hm
  simpa [mulVec] using hv

abbrev b₀ : B.{v} := ⟨false⟩
abbrev b₁ : B.{v} := ⟨true⟩

lemma impossible (E : Z.{u,v} (ULift.{u} (ZMod 2)) ≌ HZero (ULift.{u} (ZMod 2)) B.{v}) : False := by
  let k := ULift.{u} (ZMod 2)
  let X : Z.{u,v} k := b₀
  let Y : Z.{u,v} k := b₁
  obtain ⟨F, hF⟩ := H_small k (E.functor.obj X) (E.functor.obj Y)
  let L : k × k → k := fun a ↦ F (E.functor.map (X := X) (Y := Y) (toD k a))
  have hL : Function.Injective L := fun a b h ↦ toD_inj k (E.functor.map_injective (hF h))
  let G : (ZMod 2) × (ZMod 2) → ZMod 2 := fun a ↦ (L (⟨a.1⟩, ⟨a.2⟩)).down
  have hG : Function.Injective G := by
    intro a b h
    have he := hL (ULift.ext _ _ h)
    exact Prod.ext (congrArg (fun x : k × k ↦ x.1.down) he) (congrArg (fun x : k × k ↦ x.2.down) he)
  have hc := Fintype.card_le_of_injective G hG
  simp [ZMod.card] at hc

end
end DgExample

open DgExample in
theorem OMA.solution : type_of% @OMA.S_mo_319665.main := by
  intro h
  let k := ULift (ZMod 2)
  obtain ⟨e⟩ := h k B
  let L := 𝟭 (Z k)
  let : L.IsLocalization (W k B) := Functor.IsLocalization.for_id _ (w_iso k)
  exact impossible ((Localization.equivalenceFromModel L (W k B)).symm.trans e)
