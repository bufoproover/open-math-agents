import OMAStatements.S_mo_269059

open CategoryTheory Limits MonoidalCategory
open CategoryTheory.Monad.MonadicityInternal
open OMA.S_mo_269059

namespace OMA.Operadic

universe v u w

structure CQ {V : Type*} [Category V] {A B Q : V} (f g : A ⟶ B) (p : B ⟶ Q) where
  comm : f ≫ p = g ≫ p
  colim : IsColimit (Cofork.ofπ p comm)

noncomputable def CQ.map {V W : Type*} [Category V] [Category W] {A B Q : V}
    {f g : A ⟶ B} {p : B ⟶ Q} (h : CQ f g p) (F : V ⥤ W)
    [PreservesColimit (parallelPair f g) F] : CQ (F.map f) (F.map g) (F.map p) where
  comm := by rw [← F.map_comp, ← F.map_comp, h.comm]
  colim := isColimitCoforkMapOfIsColimit F _ h.colim

section Tensor
variable {V : Type*} [Category V] [MonoidalCategory V]

theorem tensor_assoc_map {A B C D E F Z : V}
    (f : A ⟶ B) (g : D ⟶ E) (h : B ⟶ C) (k : E ⟶ F) (l : C ⊗ F ⟶ Z) :
    (f ⊗ₘ g) ≫ (h ⊗ₘ k) ≫ l = ((f ≫ h) ⊗ₘ (g ≫ k)) ≫ l := by
  rw [← Category.assoc, tensorHom_comp_tensorHom]

noncomputable def tensorCQ [MonoidalClosed V] (hR : ∀ X : V, (tensorRight X).IsLeftAdjoint)
    {A B Q A' B' Q' : V} {f g : A ⟶ B} {p : B ⟶ Q}
    {f' g' : A' ⟶ B'} {p' : B' ⟶ Q'} (c : CQ f g p) (c' : CQ f' g' p')
    (r : B ⟶ A) (rf : r ≫ f = 𝟙 B) (rg : r ≫ g = 𝟙 B)
    (r' : B' ⟶ A') (rf' : r' ≫ f' = 𝟙 B') (rg' : r' ≫ g' = 𝟙 B') :
    CQ (f ⊗ₘ f') (g ⊗ₘ g') (p ⊗ₘ p') := by
  letI (X : V) : (tensorRight X).IsLeftAdjoint := hR X
  have c₁ (X : V) : CQ (f ▷ X) (g ▷ X) (p ▷ X) := c.map (tensorRight X)
  have c₂ (X : V) : CQ (X ◁ f') (X ◁ g') (X ◁ p') := c'.map (tensorLeft X)
  refine ⟨by simp only [tensorHom_comp_tensorHom, c.comm, c'.comm], ?_⟩
  refine Cofork.IsColimit.mk' _ (fun u => ?_)
  have h₁ : (f ▷ B') ≫ u.π = (g ▷ B') ≫ u.π := by
    have h := congrArg (fun k => (𝟙 A ⊗ₘ r') ≫ k) u.condition
    simpa only [tensor_assoc_map, Category.id_comp, rf', rg', tensorHom_id] using h
  have h₂ : (B ◁ f') ≫ u.π = (B ◁ g') ≫ u.π := by
    have h := congrArg (fun k => (r ⊗ₘ 𝟙 A') ≫ k) u.condition
    simpa only [tensor_assoc_map, Category.id_comp, rf, rg, id_tensorHom] using h
  let d := Cofork.IsColimit.desc' (c₁ B').colim u.π h₁
  have hd : (p ▷ B') ≫ d.val = u.π := d.property
  have h₃ : (Q ◁ f') ≫ d.val = (Q ◁ g') ≫ d.val := by
    have : Epi (p ▷ A') := Cofork.IsColimit.epi (c₁ A').colim
    apply (cancel_epi (p ▷ A')).1
    simpa only [← tensorHom_id, ← id_tensorHom, tensor_assoc_map, Category.id_comp,
      Category.comp_id] using
      (show (B ◁ f') ≫ (p ▷ B') ≫ d.val = (B ◁ g') ≫ (p ▷ B') ≫ d.val by rw [hd, h₂])
  let d' := Cofork.IsColimit.desc' (c₂ Q).colim d.val h₃
  have hd' : (Q ◁ p') ≫ d'.val = d.val := d'.property
  refine ⟨d'.val, ?_, ?_⟩
  · change (p ⊗ₘ p') ≫ d'.val = u.π
    rw [MonoidalCategory.tensorHom_def p p', Category.assoc, hd', hd]
  · intro m hm
    have : Epi (p ▷ B') := Cofork.IsColimit.epi (c₁ B').colim
    have : Epi (Q ◁ p') := Cofork.IsColimit.epi (c₂ Q).colim
    apply (cancel_epi (Q ◁ p')).1
    apply (cancel_epi (p ▷ B')).1
    change (p ⊗ₘ p') ≫ m = u.π at hm
    rw [← Category.assoc, ← MonoidalCategory.tensorHom_def p p', hm, hd', hd]

abbrev P (V : Type*) [Category V] [MonoidalCategory V] := tensorPowFunctor V

noncomputable def powCQ [MonoidalClosed V] (hR : ∀ X : V, (tensorRight X).IsLeftAdjoint)
    {A B Q : V} {f g : A ⟶ B} {p : B ⟶ Q} (c : CQ f g p)
    (r : B ⟶ A) (rf : r ≫ f = 𝟙 B) (rg : r ≫ g = 𝟙 B) (n : ℕ) :
    CQ ((P V n).map f) ((P V n).map g) ((P V n).map p) := by
  induction n with
  | zero => exact ⟨rfl, isColimitIdCofork rfl⟩
  | succ n ih =>
    change CQ ((P V n).map f ⊗ₘ f) ((P V n).map g ⊗ₘ g) ((P V n).map p ⊗ₘ p)
    refine tensorCQ hR ih c ((P V n).map r) ?_ ?_ r rf rg
    · rw [← (P V n).map_comp, rf, (P V n).map_id]
    · rw [← (P V n).map_comp, rg, (P V n).map_id]

theorem split_nat {X Y : V} (f : X ⟶ Y) (p m : ℕ) :
    (P V (p + m)).map f ≫ splitTensorPow Y p m =
      splitTensorPow X p m ≫ ((P V p).map f ⊗ₘ (P V m).map f) := by
  induction m with
  | zero =>
    change (P V p).map f ≫ (ρ_ (tensorPow Y p)).inv =
      (ρ_ (tensorPow X p)).inv ≫ ((P V p).map f ⊗ₘ 𝟙 (𝟙_ V))
    rw [tensorHom_id, rightUnitor_inv_naturality]
  | succ m ih =>
    change ((P V (p+m)).map f ⊗ₘ f) ≫
      ((splitTensorPow Y p m ⊗ₘ 𝟙 Y) ≫ (α_ (tensorPow Y p) (tensorPow Y m) Y).hom) =
      ((splitTensorPow X p m ⊗ₘ 𝟙 X) ≫ (α_ (tensorPow X p) (tensorPow X m) X).hom) ≫
        ((P V p).map f ⊗ₘ ((P V m).map f ⊗ₘ f))
    rw [Category.assoc, ← associator_naturality, tensor_assoc_map, tensor_assoc_map, ih]
    simp only [Category.comp_id, Category.id_comp]

theorem insert_nat {X Y : V} (f : X ⟶ Y) (p m : ℕ)
    (a : tensorPow X m ⟶ X) (b : tensorPow Y m ⟶ Y)
    (h : (P V m).map f ≫ b = a ≫ f) (q : ℕ) :
    (P V (p+m+q)).map f ≫ insertTensorMap p m b q =
      insertTensorMap p m a q ≫ (P V (p+1+q)).map f := by
  induction q with
  | zero =>
    change (P V (p+m)).map f ≫ (splitTensorPow Y p m ≫ (𝟙 (tensorPow Y p) ⊗ₘ b)) =
      (splitTensorPow X p m ≫ (𝟙 (tensorPow X p) ⊗ₘ a)) ≫ ((P V p).map f ⊗ₘ f)
    rw [← Category.assoc, split_nat]
    simp only [Category.assoc, tensorHom_comp_tensorHom, h, Category.comp_id, Category.id_comp]
  | succ q ih =>
    change ((P V (p+m+q)).map f ⊗ₘ f) ≫ (insertTensorMap p m b q ⊗ₘ 𝟙 Y) =
      (insertTensorMap p m a q ⊗ₘ 𝟙 X) ≫ ((P V (p+1+q)).map f ⊗ₘ f)
    simp only [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, ih]

end Tensor

section Operad
variable {V : Type*} [Category V] [MonoidalCategory V] {O : ℕ → Type*} {e : O 1} {s : Insertion O}

instance opCat : Category (OperadAlgebra V e s) := operadAlgebraCategory V e s

theorem opReflects : (forgetOperad V e s).ReflectsIsomorphisms := by
  constructor
  intro A B f hf
  have hf' : IsIso (f.val : A.1 ⟶ B.1) := hf
  let i : A.1 ≅ B.1 := asIso (f.val : A.1 ⟶ B.1)
  let g : B ⟶ A := ⟨i.inv, by
    intro n x
    change (P V n).map i.inv ≫ A.2.val n x = B.2.val n x ≫ i.inv
    have hh : (P V n).map i.hom ≫ B.2.val n x = A.2.val n x ≫ i.hom := f.property n x
    have : IsIso i.hom := i.isIso_hom
    apply (cancel_epi ((P V n).map i.hom)).1
    rw [← Category.assoc, ← (P V n).map_comp, i.hom_inv_id,
        (P V n).map_id, Category.id_comp, ← Category.assoc, hh, Category.assoc,
        i.hom_inv_id, Category.comp_id]⟩
  exact ⟨⟨g, Subtype.ext i.hom_inv_id, Subtype.ext i.inv_hom_id⟩⟩

set_option maxHeartbeats 500000 in
noncomputable def liftOp {A B : OperadAlgebra V e s} {f g : A ⟶ B} {Q : V} {k : B.1 ⟶ Q}
    (c : CQ f.val g.val k)
    (cs : ∀ n, CQ ((P V n).map f.val) ((P V n).map g.val) ((P V n).map k)) :
    Σ Z : OperadAlgebra V e s, Σ π : B ⟶ Z, CQ f g π × CQ f.val g.val π.val := by
  have w (n : ℕ) (x : O n) : (P V n).map f.val ≫ (B.2.val n x ≫ k) =
      (P V n).map g.val ≫ (B.2.val n x ≫ k) := by
    rw [← Category.assoc, ← Category.assoc, f.property, g.property, Category.assoc,
      Category.assoc, c.comm]
  let b (n : ℕ) (x : O n) : tensorPow Q n ⟶ Q :=
    (Cofork.IsColimit.desc' (cs n).colim (B.2.val n x ≫ k) (w n x)).val
  have hb (n : ℕ) (x : O n) : (P V n).map k ≫ b n x = B.2.val n x ≫ k :=
    (Cofork.IsColimit.desc' (cs n).colim (B.2.val n x ≫ k) (w n x)).property
  have ep (n : ℕ) : Epi ((P V n).map k) := Cofork.IsColimit.epi (cs n).colim
  have he : b 1 e = (λ_ Q).hom := by
    have := ep 1
    apply (cancel_epi ((P V 1).map k)).1
    rw [hb, B.2.property.1]
    change (λ_ B.1).hom ≫ k = (𝟙 (𝟙_ V) ⊗ₘ k) ≫ (λ_ Q).hom
    rw [id_tensorHom, leftUnitor_naturality]
  have hs (p q m : ℕ) (x : O (p+1+q)) (y : O m) :
      b (p+m+q) (s p q m x y) = insertTensorMap p m (b m y) q ≫ b (p+1+q) x := by
    have := ep (p+m+q)
    apply (cancel_epi ((P V (p+m+q)).map k)).1
    rw [hb, B.2.property.2, Category.assoc, ← hb (p+1+q) x, ← Category.assoc,
      ← insert_nat k p m _ _ (hb m y) q, Category.assoc]
  let Z : OperadAlgebra V e s := ⟨Q, ⟨b, he, hs⟩⟩
  let π : B ⟶ Z := ⟨k, hb⟩
  refine ⟨Z, π, ⟨⟨Subtype.ext c.comm, ?_⟩, c⟩⟩
  refine Cofork.IsColimit.mk' _ (fun u => ?_)
  have hu : f.val ≫ u.π.val = g.val ≫ u.π.val := congrArg Subtype.val u.condition
  let d := Cofork.IsColimit.desc' c.colim u.π.val hu
  have hd : k ≫ d.val = u.π.val := d.property
  let l : Z ⟶ u.pt := ⟨d.val, by
    intro n x
    change (P V n).map d.val ≫ u.pt.2.val n x = b n x ≫ d.val
    have := ep n
    apply (cancel_epi ((P V n).map k)).1
    rw [← Category.assoc, ← (P V n).map_comp, hd, u.π.property,
      ← Category.assoc, hb, Category.assoc, hd]⟩
  refine ⟨l, Subtype.ext hd, ?_⟩
  intro a ha
  apply Subtype.ext
  have : Epi k := Cofork.IsColimit.epi c.colim
  exact (cancel_epi k).1 ((congrArg Subtype.val ha).trans hd.symm)

end Operad

theorem liftEM {C : Type u} [Category.{v} C] (T : Monad C)
    {A B : T.Algebra} (f g : A ⟶ B) [T.forget.IsSplitPair f g] :
    HasCoequalizer f g ∧ Nonempty (PreservesColimit (parallelPair f g) T.forget) := by
  let : CreatesColimit (parallelPair f g) T.forget :=
    Monad.createsGSplitCoequalizersOfMonadic T.forget f g
  have : HasColimit (parallelPair f g ⋙ T.forget) := by
    rw [hasColimit_iff_of_iso (diagramIsoParallelPair _)]
    exact inferInstanceAs (HasCoequalizer (T.forget.map f) (T.forget.map g))
  exact ⟨hasColimit_of_created _ T.forget, ⟨inferInstance⟩⟩

theorem beck {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [R.ReflectsIsomorphisms]
    (h : ∀ {A B : D} (f g : A ⟶ B) [IsReflexivePair f g] [R.IsSplitPair f g],
      HasCoequalizer f g ∧ Nonempty (PreservesColimit (parallelPair f g) R)) :
    (Monad.comparison adj).IsEquivalence := by
  let ha (A : adj.toMonad.Algebra) :
      HasCoequalizer (L.map A.a) (adj.counit.app (L.obj A.A)) := (h _ _).1
  let hp (A : adj.toMonad.Algebra) :
      PreservesColimit (parallelPair (L.map A.a) (adj.counit.app (L.obj A.A))) R :=
    Classical.choice (h _ _).2
  have hu (A : adj.toMonad.Algebra) : IsIso ((comparisonAdjunction adj).unit.app A) := by
    apply @isIso_of_reflects_iso _ _ _ _ _ _ _ (Monad.forget adj.toMonad) ?_ _
    change IsIso ((comparisonAdjunction adj).unit.app A).f
    rw [comparisonAdjunction_unit_f]
    exact (IsColimit.coconePointUniqueUpToIso (Monad.beckCoequalizer A)
      (unitColimitOfPreservesCoequalizer A)).isIso_hom
  have hc (Y : D) : IsIso ((comparisonAdjunction adj).counit.app Y) := by
    let A := (Monad.comparison adj).obj Y
    let : PreservesColimit (parallelPair (L.map (R.map (adj.counit.app Y)))
        (adj.counit.app (L.obj (R.obj Y)))) R := hp A
    let : HasCoequalizer (L.map (R.map (adj.counit.app Y)))
        (adj.counit.app (L.obj (R.obj Y))) := ha A
    let : ReflectsColimit (parallelPair (L.map (R.map (adj.counit.app Y)))
        (adj.counit.app (L.obj (R.obj Y)))) R := reflectsColimit_of_reflectsIsomorphisms _ R
    rw [comparisonAdjunction_counit_app]
    exact (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
      (counitCoequalizerOfReflectsCoequalizer adj Y)).isIso_hom
  exact (comparisonAdjunction adj).toEquivalence.isEquivalence_inverse

end OMA.Operadic

open OMA.Operadic

set_option maxHeartbeats 700000 in
theorem OMA.solution : type_of% @OMA.S_mo_269059.main := by
  intro C _ T _ _ hR O e s _
  dsimp only
  intro L adj
  have : (forgetOperad T.Algebra e s).ReflectsIsomorphisms := opReflects
  apply beck adj
  intro A B f g hfg hsplit
  have hS : T.forget.IsSplitPair f.val g.val := hsplit
  obtain ⟨hc, ⟨hp⟩⟩ := liftEM T f.val g.val
  let k := coequalizer.π f.val g.val
  have c : CQ f.val g.val k := ⟨coequalizer.condition _ _, coequalizerIsCoequalizer _ _⟩
  obtain ⟨r, rf, rg⟩ := IsReflexivePair.common_section f g
  have rf' : r.val ≫ f.val = 𝟙 B.1 := congrArg Subtype.val rf
  have rg' : r.val ≫ g.val = 𝟙 B.1 := congrArg Subtype.val rg
  obtain ⟨Z, p, cp, cq⟩ := liftOp c (powCQ hR c r.val rf' rg')
  have cq' := cq.map T.forget
  exact ⟨⟨⟨_, cp.colim⟩⟩, ⟨preservesColimit_of_preserves_colimit_cocone cp.colim
    ((isColimitMapCoconeCoforkEquiv (forgetOperad T.Algebra e s ⋙ T.forget) cp.comm).symm cq'.colim)⟩⟩
