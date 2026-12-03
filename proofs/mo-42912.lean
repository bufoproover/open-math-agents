import OMAStatements.S_mo_42912

open CategoryTheory MonoidalCategory
open scoped BigOperators

namespace OMA.Mo42912

universe u

-- Take two independent samples from a barycentric weight vector.
noncomputable def pairWeight {A B : Type} [Fintype A] [Fintype B]
    (x : stdSimplex ℝ A) (y : stdSimplex ℝ B) : stdSimplex ℝ (A × B) := by
  refine ⟨fun p => x.val p.1 * y.val p.2, ?_, ?_⟩
  · intro p
    exact mul_nonneg (x.property.1 _) (y.property.1 _)
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, y.property.2, mul_one]
    exact x.property.2

lemma map_apply {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (f : A → B)
    (x : stdSimplex ℝ A) (b : B) :
    (stdSimplex.map f x).val b = ∑ a ∈ Finset.univ.filter (fun a => f a = b), x.val a :=
  FunOnFinite.linearMap_apply_apply ℝ ℝ f x.val b

lemma map_pair {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (x y : stdSimplex ℝ A) :
    stdSimplex.map (Prod.map f f) (pairWeight x y) =
      pairWeight (stdSimplex.map f x) (stdSimplex.map f y) := by
  apply Subtype.ext
  funext p
  rcases p with ⟨b, c⟩
  rw [map_apply]
  change (∑ a ∈ Finset.univ.filter (fun a : A × A => Prod.map f f a = (b, c)),
    x.val a.1 * y.val a.2) = (stdSimplex.map f x).val b * (stdSimplex.map f y).val c
  rw [Finset.sum_finset_product _ (Finset.univ.filter (fun a => f a = b))
    (fun _ => Finset.univ.filter (fun a => f a = c)) (by rintro ⟨a, a'⟩; simp [Prod.ext_iff]),
    map_apply, map_apply, Finset.sum_mul]
  simp_rw [Finset.mul_sum]

noncomputable def transform {A : Type} [Fintype A] (q : A × A → A)
    (x : stdSimplex ℝ A) : stdSimplex ℝ A := stdSimplex.map q (pairWeight x x)

lemma continuous_transform {A : Type} [Fintype A] (q : A × A → A) :
    Continuous (transform q) := by
  apply (stdSimplex.continuous_map q).comp
  apply Continuous.subtype_mk
  exact continuous_pi fun p => ((continuous_apply p.1).comp continuous_subtype_val).mul
    ((continuous_apply p.2).comp continuous_subtype_val)

lemma transform_natural {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (q : A × A → A) (r : B × B → B) (f : A → B)
    (h : f ∘ q = r ∘ Prod.map f f) (x : stdSimplex ℝ A) :
    stdSimplex.map f (transform q x) = transform r (stdSimplex.map f x) := by
  unfold transform
  rw [stdSimplex.map_comp_apply, h, ← stdSimplex.map_comp_apply, map_pair]

noncomputable def operation (q : (n : SimplexCategory) →
    Fin (n.len + 1) × Fin (n.len + 1) → Fin (n.len + 1))
    (hq : ∀ {n m : SimplexCategory} (f : n ⟶ m),
      (f.toOrderHom : Fin (n.len + 1) → Fin (m.len + 1)) ∘ q n =
      q m ∘ Prod.map f.toOrderHom f.toOrderHom) :
    SimplexCategory.toTop.{u} ⟶ SimplexCategory.toTop.{u} where
  app n := TopCat.ofHom ⟨fun x => ULift.up (transform (q n) x.down),
    continuous_uliftUp.comp ((continuous_transform _).comp continuous_uliftDown)⟩
  naturality n m f := by
    ext x : 1
    exact congrArg ULift.up (transform_natural (q n) (q m) f.toOrderHom (hq f) x.down).symm

noncomputable def minOp : SimplexCategory.toTop.{u} ⟶ SimplexCategory.toTop.{u} :=
  operation (fun _ p => min p.1 p.2) (by
    intro n m f
    funext p
    exact f.toOrderHom.monotone.map_min)

noncomputable def maxOp : SimplexCategory.toTop.{u} ⟶ SimplexCategory.toTop.{u} :=
  operation (fun _ p => max p.1 p.2) (by
    intro n m f
    funext p
    exact f.toOrderHom.monotone.map_max)

lemma min_zero (x : stdSimplex ℝ (Fin 2)) :
    (transform (fun p => min p.1 p.2) x).val 0 = 1 - (x.val 1)^2 := by
  rw [transform, map_apply, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, pairWeight]
  have h : x.val 0 + x.val 1 = 1 := by simpa only [Fin.sum_univ_two] using x.property.2
  simp
  nlinarith

lemma max_one (x : stdSimplex ℝ (Fin 2)) :
    (transform (fun p => max p.1 p.2) x).val 1 = 1 - (x.val 0)^2 := by
  rw [transform, map_apply, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, pairWeight]
  have h : x.val 0 + x.val 1 = 1 := by simpa only [Fin.sum_univ_two] using x.property.2
  simp
  nlinarith

lemma max_zero (x : stdSimplex ℝ (Fin 2)) :
    (transform (fun p => max p.1 p.2) x).val 0 = (x.val 0)^2 := by
  rw [transform, map_apply, Finset.sum_filter, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, pairWeight, pow_two]

lemma noncommute : (minOp.{u} ≫ maxOp.{u}) ≠ (maxOp.{u} ≫ minOp.{u}) := by
  intro h
  let mid : stdSimplex ℝ (Fin 2) :=
    ⟨fun _ => 1 / 2, fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hh := congrArg (fun k : SimplexCategory.toTop.{u} ⟶ SimplexCategory.toTop.{u} =>
    ((k.app (SimplexCategory.mk 1)) (ULift.up mid)).down.val (0 : Fin 2)) h
  change (transform (fun p => max p.1 p.2) (transform (fun p => min p.1 p.2) mid)).val 0 =
    (transform (fun p => min p.1 p.2) (transform (fun p => max p.1 p.2) mid)).val 0 at hh
  rw [max_zero, min_zero, min_zero, max_one] at hh
  norm_num [mid] at hh

noncomputable def forgetUnit :
    OMA.S_mo_42912.simplexTensor.{u}.obj (𝟙_ TopCat.{u}) ≅ SimplexCategory.toTop.{u} where
  hom := Functor.whiskerLeft SimplexCategory.toTop (rightUnitorNatIso TopCat.{u}).hom
  inv := Functor.whiskerLeft SimplexCategory.toTop (rightUnitorNatIso TopCat.{u}).inv
  hom_inv_id := by ext : 1; exact (ρ_ (SimplexCategory.toTop.obj _)).hom_inv_id
  inv_hom_id := by ext : 1; exact (ρ_ (SimplexCategory.toTop.obj _)).inv_hom_id

lemma unit_composition {C : Type*} [Category* C] [MonoidalCategory C]
    (f g : 𝟙_ C ⟶ 𝟙_ C) : f ≫ g = g ≫ f := by
  have h := tensorHom_comp_tensorHom f (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) g
  have h' := tensorHom_comp_tensorHom (𝟙 (𝟙_ C)) g f (𝟙 (𝟙_ C))
  simp only [Category.comp_id, Category.id_comp, tensorHom_id, id_tensorHom] at h h'
  apply (cancel_epi (λ_ (𝟙_ C)).hom).1
  calc
    (λ_ (𝟙_ C)).hom ≫ f ≫ g = (f ▷ 𝟙_ C) ≫ (𝟙_ C ◁ g) ≫ (λ_ (𝟙_ C)).hom := by
      rw [← Category.assoc, unitors_equal, ← rightUnitor_naturality, Category.assoc,
        ← unitors_equal, ← leftUnitor_naturality]
    _ = (𝟙_ C ◁ g) ≫ (f ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
      rw [← Category.assoc, h, ← h', Category.assoc]
    _ = (λ_ (𝟙_ C)).hom ≫ g ≫ f := by
      rw [unitors_equal, rightUnitor_naturality, ← unitors_equal, ← Category.assoc,
        leftUnitor_naturality, Category.assoc]

lemma commute_of_unit_iso {C : Type*} [Category* C] [MonoidalCategory C]
    {X : C} (i : 𝟙_ C ≅ X) (f g : X ⟶ X) : f ≫ g = g ≫ f := by
  have h := unit_composition (i.hom ≫ f ≫ i.inv) (i.hom ≫ g ≫ i.inv)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    using congrArg (fun k => i.inv ≫ k ≫ i.hom) h

end OMA.Mo42912

theorem OMA.solution : type_of% @OMA.S_mo_42912.main := by
  rintro ⟨M, S, ⟨F⟩⟩
  letI := M
  letI := S
  letI := F
  exact OMA.Mo42912.noncommute (OMA.Mo42912.commute_of_unit_iso
    (Functor.Monoidal.εIso OMA.S_mo_42912.simplexTensor ≪≫ OMA.Mo42912.forgetUnit) _ _)
