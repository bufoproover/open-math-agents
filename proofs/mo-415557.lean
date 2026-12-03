import OMAStatements.S_mo_415557

open CategoryTheory CategoryTheory.Idempotents
universe u v w z
namespace OMA.CatCompletion

structure Cut {D : Type u} [Category.{v} D] {X : D} (e : X ⟶ X) where
  pt : D
  i : pt ⟶ X
  p : X ⟶ pt
  ip : i ≫ p = 𝟙 pt
  pi : p ≫ i = e
@[simp] lemma Cut.ip_assoc {D : Type u} [Category.{v} D] {X Y : D} {e : X ⟶ X}
    (s : Cut e) (f : s.pt ⟶ Y) : s.i ≫ s.p ≫ f = f := by rw [← Category.assoc, s.ip, Category.id_comp]
lemma Cut.pi_assoc {D : Type u} [Category.{v} D] {X Y : D} {e : X ⟶ X}
    (s : Cut e) (f : X ⟶ Y) : s.p ≫ s.i ≫ f = e ≫ f := by rw [← Category.assoc, s.pi]
def Cut.one {D : Type u} [Category.{v} D] (X : D) : Cut (𝟙 X) :=
  ⟨X, 𝟙 X, 𝟙 X, by simp, by simp⟩
def Cut.change {D : Type u} [Category.{v} D] {X : D} {e f : X ⟶ X} (s : Cut e) (h : e = f) : Cut f :=
  ⟨s.pt, s.i, s.p, s.ip, s.pi.trans h⟩
def Cut.sub {D : Type u} [Category.{v} D] {X : D} {e : X ⟶ X} (s : Cut e)
    {f : s.pt ⟶ s.pt} (t : Cut f) : Cut (s.p ≫ f ≫ s.i) :=
  ⟨t.pt, t.i ≫ s.i, s.p ≫ t.p, by simp only [Category.assoc, s.ip_assoc, t.ip],
    by simp only [Category.assoc, t.pi_assoc]⟩

def UniquePair (D : Type u) [Category.{v} D] : Prop :=
  ∀ {X Y : D} (i j : Y ⟶ X) (p q : X ⟶ Y),
    i ≫ p = 𝟙 Y → j ≫ q = 𝟙 Y → i = j ∧ p = q
def Closed (D : Type u) [Category.{v} D] : Prop :=
  ∀ {X Y Z : D} (i : Y ⟶ X) (p : X ⟶ Y) (j : Z ⟶ X) (q : X ⟶ Z),
    i ≫ p = 𝟙 Y → j ≫ q = 𝟙 Z →
    (p ≫ i ≫ q ≫ j) ≫ (p ≫ i ≫ q ≫ j) = p ≫ i ≫ q ≫ j →
    Nonempty (Cut (p ≫ i ≫ q ≫ j))
def Local : ObjectProperty Cat.{v,u} := fun D => Skeletal D ∧ UniquePair D ∧ Closed D

lemma uniqueOfFaithful {A : Type u} {B : Type w} [Category.{v} A] [Category.{z} B]
    (F : A ⥤ B) [F.Faithful] (h : UniquePair B) : UniquePair A := by
  intro X Y i j p q hi hj
  have h' := h (F.map i) (F.map j) (F.map p) (F.map q)
    (by simp only [← F.map_comp, hi, F.map_id]) (by simp only [← F.map_comp, hj, F.map_id])
  exact ⟨F.map_injective h'.1, F.map_injective h'.2⟩
lemma cutLift {A : Type u} {B : Type w} [Category.{v} A] [Category.{z} B]
    (F : A ⥤ B) [F.Full] [F.Faithful] {X Y : A} {e : X ⟶ X}
    (s : Cut (F.map e)) (a : F.obj Y ≅ s.pt) : Nonempty (Cut e) := by
  refine ⟨⟨Y, F.preimage (a.hom ≫ s.i), F.preimage (s.p ≫ a.inv), ?_, ?_⟩⟩
  · apply F.map_injective
    simp [Category.assoc, ← Category.assoc s.i, s.ip]
  · apply F.map_injective
    simp [Category.assoc, s.pi]
lemma closedOfEquiv {A : Type u} {B : Type w} [Category.{v} A] [Category.{z} B]
    (F : A ⥤ B) [F.IsEquivalence] (h : Closed B) : Closed A := by
  intro X Y Z i p j q hi hj he
  obtain ⟨s⟩ : Nonempty (Cut (F.map (p ≫ i ≫ q ≫ j))) := by
    simpa only [F.map_comp] using h (F.map i) (F.map p) (F.map j) (F.map q)
      (by simp only [← F.map_comp, hi, F.map_id]) (by simp only [← F.map_comp, hj, F.map_id])
      (by simp only [← F.map_comp, he])
  exact cutLift F s (F.objObjPreimageIso s.pt)
lemma functorRigid {A : Type u} {B : Type w} [Category.{v} A] [Category.{z} B] {F G : A ⥤ B}
    (hs : Skeletal B) (hu : UniquePair B) (e : F ≅ G) : F = G := by
  have h X := hs (Nonempty.intro (e.app X))
  refine CategoryTheory.Functor.ext_of_iso e h (fun X => ?_)
  let a := e.app X
  change a.hom = _
  have hh : eqToHom (h X) ≫ eqToHom (h X).symm = 𝟙 (F.obj X) := by simp
  exact (hu a.hom (eqToHom (h X)) a.inv (eqToHom (h X).symm) a.hom_inv_id hh).1

structure Retr {A : Type u} {B : Type w} [Category.{v} A] [Category.{z} B]
    (H : A ⥤ B) (X : B) where
  pt : A
  i : X ⟶ H.obj pt
  p : H.obj pt ⟶ X
  ip : i ≫ p = 𝟙 X
@[simp] lemma Retr.ip_assoc {A : Type u} {B : Type w} [Category.{v} A] [Category.{z} B]
    {H : A ⥤ B} {X Y : B} (r : Retr H X) (f : X ⟶ Y) : r.i ≫ r.p ≫ f = f := by
  rw [← Category.assoc, r.ip, Category.id_comp]
noncomputable def extendIso {A : Type u} {B : Type w} {D : Type*}
    [Category.{v} A] [Category.{z} B] [Category D] (H : A ⥤ B) [H.Full] (r : ∀ X, Retr H X)
    {F G : B ⥤ D} (a : H ⋙ F ≅ H ⋙ G) : F ≅ G := by
  have nat {J K : B ⥤ D} (b : H ⋙ J ⟶ H ⋙ K) {X Y : B} (f : X ⟶ Y) :
      J.map f ≫ J.map (r Y).i ≫ b.app (r Y).pt ≫ K.map (r Y).p =
        (J.map (r X).i ≫ b.app (r X).pt ≫ K.map (r X).p) ≫ K.map f := by
    have hb := b.naturality (H.preimage ((r X).p ≫ f ≫ (r Y).i))
    simp only [Functor.comp_map, Functor.map_preimage] at hb
    have hh := congrArg (fun t => J.map (r X).i ≫ t ≫ K.map (r Y).p) hb
    simp only [Category.assoc, ← J.map_comp_assoc, Retr.ip_assoc, ← K.map_comp] at hh ⊢
    simpa only [← Category.assoc (r Y).i, (r Y).ip, Category.comp_id] using hh
  have cancellation {J K : B ⥤ D} (b : H ⋙ J ≅ H ⋙ K) (X : B) :
      (J.map (r X).i ≫ b.hom.app (r X).pt ≫ K.map (r X).p) ≫
        K.map (r X).i ≫ b.inv.app (r X).pt ≫ J.map (r X).p = 𝟙 (J.obj X) := by
    have hb := b.hom.naturality (H.preimage ((r X).p ≫ (r X).i))
    simp only [Functor.comp_map, Functor.map_preimage] at hb
    have hb' := congrArg (fun t => t ≫ b.inv.app (r X).pt ≫ J.map (r X).p) hb
    simp only [Category.assoc] at hb'
    simp only [Category.assoc, ← K.map_comp_assoc, ← hb']
    have hi : b.hom.app (r X).pt ≫ b.inv.app (r X).pt = 𝟙 _ := (b.app (r X).pt).hom_inv_id
    simp only [← Category.assoc (b.hom.app _), hi, Category.id_comp, ← J.map_comp]
    rw [Category.assoc (r X).p, Retr.ip_assoc, (r X).ip, J.map_id]
  refine ⟨⟨fun X => F.map (r X).i ≫ a.hom.app (r X).pt ≫ G.map (r X).p, fun _ _ f => nat a.hom f⟩,
    ⟨fun X => G.map (r X).i ≫ a.inv.app (r X).pt ≫ F.map (r X).p, fun _ _ f => nat a.inv f⟩, ?_, ?_⟩
  · ext X
    exact cancellation a X
  · ext X
    exact cancellation a.symm X

structure Request {B : Type w} [Category.{z} B] (X Y Z : B) where
  i : Y ⟶ X
  p : X ⟶ Y
  j : Z ⟶ X
  q : X ⟶ Z
  ip : i ≫ p = 𝟙 Y
  jq : j ≫ q = 𝟙 Z
  idem : (p ≫ i ≫ q ≫ j) ≫ (p ≫ i ≫ q ≫ j) = p ≫ i ≫ q ≫ j
def Request.e {B : Type w} [Category.{z} B] {X Y Z : B} (r : Request X Y Z) := r.p ≫ r.i ≫ r.q ≫ r.j
lemma Request.same {B : Type w} [Category.{z} B] {X Y Z : B} (h : UniquePair B)
    (r s : Request X Y Z) : r.e = s.e := by
  obtain ⟨hi, hp⟩ := h r.i s.i r.p s.p r.ip s.ip
  obtain ⟨hj, hq⟩ := h r.j s.j r.q s.q r.jq s.jq
  simp only [Request.e, hi, hp, hj, hq]
noncomputable def Request.answer {B : Type w} [Category.{z} B] (cl : Closed B) {X Y Z : B}
    (r : Request X Y Z) : Cut r.e := Classical.choice (cl r.i r.p r.j r.q r.ip r.jq r.idem)
noncomputable def nextPt {B : Type w} [Category.{z} B] (cl : Closed B) (X Y Z : B) : B := by
  classical
  exact if h : Nonempty (Request X Y Z) then ((Classical.choice h).answer cl).pt else X
lemma nextPt_cut {B : Type w} [Category.{z} B] (cl : Closed B) (un : UniquePair B) {X Y Z : B}
    (r : Request X Y Z) : ∃ s : Cut r.e, s.pt = nextPt cl X Y Z := by
  classical
  unfold nextPt
  rw [dif_pos (Nonempty.intro r)]
  let t := Classical.choice (Nonempty.intro r)
  exact ⟨(t.answer cl).change (Request.same un t r), rfl⟩
inductive Word (A : Type u) where
  | leaf : A → Word A
  | node : Word A → Word A → Word A → Word A
section
variable {A : Type u} {B : Type w} [Category.{v} A] [Category.{z} B]
variable (H : A ⥤ B) (cl : Closed B)
noncomputable def interp : Word A → B
  | .leaf a => H.obj a
  | .node x y z => nextPt cl (interp x) (interp y) (interp z)
abbrev SmallModel := InducedCategory B (interp H cl)
noncomputable abbrev forgetModel : SmallModel H cl ⥤ B := inducedFunctor (interp H cl)
noncomputable def intoModel : A ⥤ SmallModel H cl where
  obj := Word.leaf
  map f := InducedCategory.homMk (H.map f)
  map_id X := by ext; apply H.map_id
  map_comp f g := by ext; apply H.map_comp
instance [H.Full] : (intoModel H cl).Full where
  map_surjective := by
    intro X Y f
    obtain ⟨g, hg⟩ := H.map_surjective ((forgetModel H cl).map f)
    exact ⟨g, (forgetModel H cl).map_injective hg⟩
lemma closedModel (un : UniquePair B) : Closed (SmallModel H cl) := by
  intro X Y Z i p j q hi hj he
  let F := forgetModel H cl
  let r : Request (F.obj X) (F.obj Y) (F.obj Z) :=
    ⟨F.map i, F.map p, F.map j, F.map q,
      by simp only [← F.map_comp, hi, F.map_id],
      by simp only [← F.map_comp, hj, F.map_id],
      by simp only [← F.map_comp, he]⟩
  obtain ⟨s, hs⟩ := nextPt_cut cl un r
  let s' := s.change (show r.e = F.map (p ≫ i ≫ q ≫ j) by simp only [r, Request.e, F.map_comp])
  have a : F.obj (Word.node X Y Z) ≅ s'.pt := eqToIso hs.symm
  exact cutLift F s' a
noncomputable def retrModel (r : ∀ X, Retr H X) (X : SmallModel H cl) : Retr (intoModel H cl) X := by
  let s := r ((forgetModel H cl).obj X)
  refine ⟨s.pt, InducedCategory.homMk s.i, InducedCategory.homMk s.p, ?_⟩
  apply (forgetModel H cl).map_injective
  exact s.ip
end

-- Keep only morphism distinctions detectable by maps to the local categories.
def rel (C : Cat.{v,u}) : HomRel C := fun _ _ f g =>
  ∀ (D : Cat.{v,u}), Local D → ∀ F : C ⥤ D, F.map f = F.map g
instance (C : Cat.{v,u}) : Congruence (rel C) where
  comp_left := by
    intro X Y Z f g h hfg D hD F
    simp only [Functor.map_comp, hfg D hD F]
  comp_right := by
    intro X Y Z f g h hfg D hD F
    simp only [Functor.map_comp, hfg D hD F]
  equivalence := by
    intro X Y
    constructor
    · intro f D hD F; rfl
    · intro f g h D hD F; exact (h D hD F).symm
    · intro f g h hfg hgh D hD F; exact (hfg D hD F).trans (hgh D hD F)
abbrev Q (C : Cat.{v,u}) := CategoryTheory.Quotient (rel C)
abbrev qfun (C : Cat.{v,u}) : C ⥤ Q C := CategoryTheory.Quotient.functor (rel C)
def eval {C D : Cat.{v,u}} (hD : Local D) (F : C ⥤ D) : Q C ⥤ D :=
  CategoryTheory.Quotient.lift _ F (fun _ _ _ _ h => h D hD F)
lemma eval_ext {C : Cat.{v,u}} {X Y : Q C} (f g : X ⟶ Y)
    (h : ∀ (D : Cat.{v,u}) (hD : Local D) (F : C ⥤ D),
      (eval hD F).map f = (eval hD F).map g) : f = g := by
  cases X with | mk X =>
  cases Y with | mk Y =>
  obtain ⟨f, rfl⟩ := (qfun C).map_surjective f
  obtain ⟨g, rfl⟩ := (qfun C).map_surjective g
  apply CategoryTheory.Quotient.sound
  intro D hD F
  exact h D hD F

-- Split only idempotents for which the evaluations admit extensions.
def good (C : Cat.{v,u}) : ObjectProperty (Karoubi (Q C)) := fun P =>
  ∀ (D : Cat.{v,u}) (hD : Local D) (F : C ⥤ D), Nonempty (Cut ((eval hD F).map P.p))
abbrev Good (C : Cat.{v,u}) := (good C).FullSubcategory
def base (C : Cat.{v,u}) : Q C ⥤ Good C := (good C).lift (toKaroubi (Q C)) (by
  intro X D hD F
  simpa using (show Nonempty (Cut (𝟙 ((eval hD F).obj X))) from ⟨Cut.one _⟩))
instance (C : Cat.{v,u}) : (base C).Full where
  map_surjective := by
    intro X Y f
    obtain ⟨g, hg⟩ := (toKaroubi (Q C)).map_surjective ((good C).ι.map f)
    exact ⟨g, (good C).ι.map_injective hg⟩
def baseRetr {C : Cat.{v,u}} (P : Good C) : Retr (base C) P :=
  ⟨P.obj.X, ObjectProperty.homMk P.obj.decompId_i, ObjectProperty.homMk P.obj.decompId_p,
    (good C).ι.map_injective P.obj.decompId.symm⟩
noncomputable def chosen {C D : Cat.{v,u}} (hD : Local D) (F : C ⥤ D) (P : Good C) :
    Cut ((eval hD F).map P.obj.p) := Classical.choice (P.property D hD F)
noncomputable def liftEval {C D : Cat.{v,u}} (hD : Local D) (F : C ⥤ D) : Good C ⥤ D where
  obj P := (chosen hD F P).pt
  map {P R} f := (chosen hD F P).i ≫ (eval hD F).map ((good C).ι.map f).f ≫ (chosen hD F R).p
  map_id P := by
    let s := chosen hD F P
    change s.i ≫ (eval hD F).map P.obj.p ≫ s.p = 𝟙 s.pt
    simp only [← s.pi_assoc, s.ip_assoc, s.ip]
  map_comp {P R S} f g := by
    let E := eval hD F
    let a := (good C).ι.map f
    let b := (good C).ι.map g
    let s := chosen hD F P
    let t := chosen hD F R
    let r := chosen hD F S
    change s.i ≫ E.map (a.f ≫ b.f) ≫ r.p = (s.i ≫ E.map a.f ≫ t.p) ≫ t.i ≫ E.map b.f ≫ r.p
    have h : (eval hD F).map R.obj.p ≫ E.map b.f ≫ r.p = E.map b.f ≫ r.p := by
      change E.map ((good C).ι.obj R).p ≫ E.map b.f ≫ r.p = _
      rw [← E.map_comp_assoc, Karoubi.p_comp b]
    simp only [Category.assoc, t.pi_assoc, h, E.map_comp]
lemma recover {C D : Cat.{v,u}} (hD : Local D) (F : C ⥤ D) {P R : Good C} (f : P ⟶ R) :
    (chosen hD F P).p ≫ (liftEval hD F).map f ≫ (chosen hD F R).i =
    (eval hD F).map ((good C).ι.map f).f := by
  let E := eval hD F
  let a := (good C).ι.map f
  let s := chosen hD F P
  let t := chosen hD F R
  change s.p ≫ (s.i ≫ E.map a.f ≫ t.p) ≫ t.i = E.map a.f
  simp only [Category.assoc, s.pi_assoc, t.pi]
  change E.map ((good C).ι.obj P).p ≫ E.map a.f ≫ E.map ((good C).ι.obj R).p = _
  rw [← E.map_comp, Karoubi.comp_p a, ← E.map_comp, Karoubi.p_comp a]
lemma uniqueGood (C : Cat.{v,u}) : UniquePair (Good C) := by
  intro X Y i j p q hi hj
  have aux {P R : Good C} (f g : P ⟶ R)
      (hh : ∀ (D : Cat.{v,u}) (hD : Local D) (F : C ⥤ D), (liftEval hD F).map f = (liftEval hD F).map g) : f = g := by
    apply (good C).ι.map_injective
    apply Karoubi.Hom.ext
    apply eval_ext
    intro D hD F
    rw [← recover hD F f, ← recover hD F g, hh D hD F]
  have hh (D : Cat.{v,u}) (hD : Local D) (F : C ⥤ D) :=
    hD.2.1 ((liftEval hD F).map i) ((liftEval hD F).map j) ((liftEval hD F).map p) ((liftEval hD F).map q)
      (by simp only [← (liftEval hD F).map_comp, hi, (liftEval hD F).map_id])
      (by simp only [← (liftEval hD F).map_comp, hj, (liftEval hD F).map_id])
  exact ⟨aux i j (fun D hD F => (hh D hD F).1), aux p q (fun D hD F => (hh D hD F).2)⟩
lemma closedGood (C : Cat.{v,u}) : Closed (Good C) := by
  intro X Y Z i p j q hi hj he
  let e := p ≫ i ≫ q ≫ j
  let e' := (good C).ι.map e
  have he' : e'.f ≫ e'.f = e'.f := congrArg (fun t => ((good C).ι.map t).f) he
  let K : Karoubi (Q C) := ⟨X.obj.X, e'.f, he'⟩
  have hk : good C K := by
    intro D hD F
    let E := liftEval hD F
    let s := chosen hD F X
    obtain ⟨t⟩ : Nonempty (Cut (E.map e)) := by
      simpa only [e, Functor.map_comp] using hD.2.2 (E.map i) (E.map p) (E.map j) (E.map q)
        (by rw [← E.map_comp, hi, E.map_id]) (by rw [← E.map_comp, hj, E.map_id])
        (by simp only [← E.map_comp]; exact congrArg E.map he)
    exact ⟨(s.sub t).change (recover hD F e)⟩
  refine ⟨⟨⟨K, hk⟩, ObjectProperty.homMk ⟨e'.f, ?_⟩, ObjectProperty.homMk ⟨e'.f, ?_⟩, ?_, ?_⟩⟩
  · change e'.f ≫ e'.f ≫ ((good C).ι.obj X).p = e'.f
    rw [Karoubi.comp_p e', he']
  · change ((good C).ι.obj X).p ≫ e'.f ≫ e'.f = e'.f
    rw [he', Karoubi.p_comp e']
  · apply (good C).ι.map_injective
    exact Karoubi.Hom.ext he'
  · apply (good C).ι.map_injective
    exact Karoubi.Hom.ext he'
noncomputable def evalIso {C D : Cat.{v,u}} (hD : Local D) (F : C ⥤ D) :
    base C ⋙ liftEval hD F ≅ eval hD F := by
  let E := eval hD F
  let s (X : Q C) := chosen hD F ((base C).obj X)
  have sp (X : Q C) : (s X).p ≫ (s X).i = 𝟙 (E.obj X) :=
    (s X).pi.trans (E.map_id X)
  refine NatIso.ofComponents (fun X => ⟨(s X).i, (s X).p, (s X).ip, sp X⟩) ?_
  intro X Y f
  change ((s X).i ≫ E.map f ≫ (s Y).p) ≫ (s Y).i = (s X).i ≫ E.map f
  exact (Category.assoc (s X).i (E.map f ≫ (s Y).p) (s Y).i).trans
    (congrArg (fun t => (s X).i ≫ t)
      ((Category.assoc (E.map f) (s Y).p (s Y).i).trans
        ((congrArg (fun t => E.map f ≫ t) (sp Y)).trans (Category.comp_id (E.map f)))))

abbrev M (C : Cat.{v,u}) := SmallModel (base C) (closedGood C)
noncomputable abbrev Ref (C : Cat.{v,u}) : Cat.{v,u} := Cat.of (Skeleton (M C))
lemma localRef (C : Cat.{v,u}) : Local (Ref C) := by
  refine ⟨skeleton_skeletal _, ?_, ?_⟩
  · exact uniqueOfFaithful (fromSkeleton (M C)) (uniqueOfFaithful (forgetModel _ _) (uniqueGood C))
  · exact closedOfEquiv (fromSkeleton (M C)) (closedModel _ _ (uniqueGood C))
noncomputable abbrev eta (C : Cat.{v,u}) : C ⥤ Ref C :=
  (qfun C ⋙ intoModel (base C) (closedGood C)) ⋙ toSkeletonFunctor (M C)
instance (C : Cat.{v,u}) : (eta C).Full where
  map_surjective := by
    intro X Y f
    let T := toSkeletonFunctor (M C)
    let I := intoModel (base C) (closedGood C)
    change T.obj (I.obj ((qfun C).obj X)) ⟶ T.obj (I.obj ((qfun C).obj Y)) at f
    haveI : (toSkeletonFunctor (M C)).Full := (skeletonEquivalence (M C)).full_inverse
    obtain ⟨g, hg⟩ := (toSkeletonFunctor (M C)).map_surjective f
    obtain ⟨h, hh⟩ := (intoModel (base C) (closedGood C)).map_surjective g
    obtain ⟨k, hk⟩ := (qfun C).map_surjective h
    exact ⟨k, (congrArg T.map ((congrArg I.map hk).trans hh)).trans hg⟩
noncomputable def etaRetr (C : Cat.{v,u}) (Y : Ref C) : Retr (eta C) Y := by
  have hY : (toSkeletonFunctor (M C)).obj ((fromSkeleton (M C)).obj Y) = Y := toSkeleton_fromSkeleton_obj Y
  rw [← hY]
  let T := toSkeletonFunctor (M C)
  let r := retrModel (base C) (closedGood C) baseRetr ((fromSkeleton (M C)).obj Y)
  refine ⟨r.pt.as, T.map r.i, T.map r.p, ?_⟩
  exact (T.map_comp r.i r.p).symm.trans ((congrArg T.map r.ip).trans (T.map_id _))
lemma universal (C D : Cat.{v,u}) (hD : Local D) : Function.Bijective (fun G : Ref C ⥤ D => eta C ⋙ G) := by
  constructor
  · intro F G h
    exact functorRigid hD.1 hD.2.1 (extendIso (eta C) (etaRetr C) (eqToIso h))
  · intro F
    let K := forgetModel (base C) (closedGood C) ⋙ liftEval hD F
    refine ⟨fromSkeleton (M C) ⋙ K, ?_⟩
    apply functorRigid hD.1 hD.2.1
    have s : toSkeletonFunctor (M C) ⋙ fromSkeleton (M C) ≅ 𝟭 (M C) := (skeletonEquivalence (M C)).counitIso
    exact (qfun C ⋙ intoModel (base C) (closedGood C)).isoWhiskerLeft (Functor.isoWhiskerRight s K) ≪≫
      (qfun C).isoWhiskerLeft (evalIso hD F) ≪≫ eqToIso (CategoryTheory.Quotient.lift_spec _ _ _)

lemma reflect : ∃ (L : Cat.{v,u} ⥤ (Local.{u,v}).FullSubcategory), Nonempty (L ⊣ (Local.{u,v}).ι) := by
  classical
  let R (C : Cat.{v,u}) : Local.FullSubcategory := ⟨Ref C, localRef C⟩
  let e (C : Cat.{v,u}) (D : (Local.{u,v}).FullSubcategory) : (R C ⟶ D) ≃ (C ⟶ Local.ι.obj D) :=
    Equiv.ofBijective (fun g => (eta C).toCatHom ≫ Local.ι.map g) (by
      constructor
      · intro f g h
        apply Local.ι.map_injective
        apply Cat.Hom.ext
        exact (universal C D.obj D.property).1 (congrArg Cat.Hom.toFunctor h)
      · intro f
        obtain ⟨g, hg⟩ := (universal C D.obj D.property).2 f.toFunctor
        refine ⟨ObjectProperty.homMk g.toCatHom, ?_⟩
        exact Cat.Hom.ext hg)
  have he (X : Cat.{v,u}) (Y Y' : (Local.{u,v}).FullSubcategory) (g : Y ⟶ Y') (h : R X ⟶ Y) :
      e X Y' (h ≫ g) = e X Y h ≫ Local.ι.map g := by
    let t : X ⟶ Local.ι.obj (R X) := (eta X).toCatHom
    change t ≫ Local.ι.map (h ≫ g) = (t ≫ Local.ι.map h) ≫ Local.ι.map g
    rw [Local.ι.map_comp]
    exact (Category.assoc t _ _).symm
  exact ⟨Adjunction.leftAdjointOfEquiv e he, ⟨Adjunction.adjunctionOfEquivLeft e he⟩⟩

-- Subsets with partial identities, and composition by intersection.
def Ex := ULift.{u} (Set Bool)
def Span (X Y : Ex.{u}) := ULift.{v} {s : Set Bool // s ⊆ X.down ∧ s ⊆ Y.down}
def spanVal {X Y : Ex.{u}} (f : Span.{u,v} X Y) : Set Bool := f.down.val
lemma span_ext {X Y : Ex.{u}} {f g : Span.{u,v} X Y} (h : spanVal f = spanVal g) : f = g := by
  cases f; cases g; congr 1; exact Subtype.ext h
instance : Category.{v} Ex.{u} where
  Hom := Span.{u,v}
  id X := ⟨⟨X.down, Set.Subset.rfl, Set.Subset.rfl⟩⟩
  comp f g := ⟨⟨spanVal f ∩ spanVal g, Set.inter_subset_left.trans f.down.property.1,
    Set.inter_subset_right.trans g.down.property.2⟩⟩
  id_comp f := span_ext (Set.inter_eq_right.mpr f.down.property.1)
  comp_id f := span_ext (Set.inter_eq_left.mpr f.down.property.2)
  assoc _ _ _ := span_ext (Set.inter_assoc _ _ _)
abbrev exampleCat : Cat.{v,u} := Cat.of Ex.{u}
lemma exampleLocal : Local (exampleCat.{u,v}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y h
    obtain ⟨a⟩ := h
    apply ULift.ext
    have h₁ := congrArg (fun f => spanVal.{u,v} f) a.hom_inv_id
    have h₂ := congrArg (fun f => spanVal.{u,v} f) a.inv_hom_id
    exact h₁.symm.trans ((Set.inter_comm _ _).trans h₂)
  · intro X Y i j p q hi hj
    have eq {a : Y ⟶ X} {b : X ⟶ Y} (h : a ≫ b = 𝟙 Y) :
        spanVal.{u,v} a = Y.down ∧ spanVal.{u,v} b = Y.down := by
      have h' : spanVal a ∩ spanVal b = Y.down := congrArg (fun f => spanVal.{u,v} f) h
      exact ⟨Set.Subset.antisymm a.down.property.1 (h' ▸ Set.inter_subset_left),
        Set.Subset.antisymm b.down.property.2 (h' ▸ Set.inter_subset_right)⟩
    exact ⟨span_ext ((eq hi).1.trans (eq hj).1.symm), span_ext ((eq hi).2.trans (eq hj).2.symm)⟩
  · intro X Y Z i p j q _ _ _
    let e : X ⟶ X := p ≫ i ≫ q ≫ j
    exact ⟨⟨⟨spanVal e⟩, ⟨⟨spanVal e, Set.Subset.rfl, e.down.property.2⟩⟩,
      ⟨⟨spanVal e, e.down.property.1, Set.Subset.rfl⟩⟩,
      span_ext (Set.inter_self _), span_ext (Set.inter_self _)⟩⟩
abbrev inhabitedObjects : ObjectProperty Ex.{u} := fun X => X.down.Nonempty
abbrev Start : Cat.{v,u} := Cat.of (inhabitedObjects.{u,v}).FullSubcategory
abbrev Incl : Start.{u,v} ⥤ exampleCat.{u,v} := (inhabitedObjects.{u,v}).ι
abbrev whole : Start.{u,v} := ⟨⟨Set.univ⟩, ⟨true, trivial⟩⟩
abbrev yes : Start.{u,v} := ⟨⟨{true}⟩, ⟨true, rfl⟩⟩
abbrev no : Start.{u,v} := ⟨⟨{false}⟩, ⟨false, rfl⟩⟩
def inWhole {X : Start.{u,v}} : X ⟶ whole := ObjectProperty.homMk ⟨⟨X.obj.down, Set.Subset.rfl, Set.subset_univ _⟩⟩
def outWhole {X : Start.{u,v}} : whole ⟶ X := ObjectProperty.homMk ⟨⟨X.obj.down, Set.subset_univ _, Set.Subset.rfl⟩⟩
lemma retractWhole (X : Start.{u,v}) : inWhole ≫ outWhole = 𝟙 X := by
  apply (inhabitedObjects.{u,v}).ι.map_injective
  exact span_ext (Set.inter_self X.obj.down)
def bad : whole.{u,v} ⟶ whole := (outWhole : whole ⟶ yes) ≫ inWhole ≫ (outWhole : whole ⟶ no) ≫ inWhole
lemma bad_zero : spanVal.{u,v} (Incl.map bad) = ∅ := by
  change ({true} : Set Bool) ∩ ({true} ∩ ({false} ∩ {false})) = ∅
  ext b
  cases b <;> simp
lemma bad_idem : bad.{u,v} ≫ bad = bad := by
  apply (inhabitedObjects.{u,v}).ι.map_injective
  exact span_ext (Set.inter_self (spanVal (Incl.map bad)))
lemma witness {L : Cat.{v,u} ⥤ (Local.{u,v}).FullSubcategory} (a : L ⊣ (Local.{u,v}).ι) :
    ¬ Function.Surjective (a.unit.app Start).toFunctor.obj := by
  let D := L.obj (Start.{u,v})
  let E : Start.{u,v} ⥤ D.obj := (a.unit.app (Start.{u,v})).toFunctor
  let f : Start.{u,v} ⟶ exampleCat.{u,v} := Incl.toCatHom
  let V : (Local.{u,v}).FullSubcategory := ⟨exampleCat, exampleLocal⟩
  let g := (a.homEquiv (Start.{u,v}) V).symm f
  let G : D.obj ⥤ exampleCat.{u,v} := ((Local.{u,v}).ι.map g).toFunctor
  have hG : E ⋙ G = Incl := by
    have h := (a.homEquiv (Start.{u,v}) V).apply_symm_apply f
    rw [a.homEquiv_apply] at h
    exact congrArg Cat.Hom.toFunctor h
  obtain ⟨s⟩ : Nonempty (Cut (E.map bad)) := by
    simpa only [bad, E.map_comp] using D.property.2.2
      (E.map (inWhole : yes ⟶ whole)) (E.map outWhole) (E.map (inWhole : no ⟶ whole)) (E.map outWhole)
      ((E.map_comp _ _).symm.trans ((congrArg E.map (retractWhole yes)).trans (E.map_id _)))
      ((E.map_comp _ _).symm.trans ((congrArg E.map (retractWhole no)).trans (E.map_id _)))
      (by simp only [← E.map_comp]; exact congrArg E.map bad_idem)
  have h1 : spanVal.{u,v} (G.map s.i) ∩ spanVal (G.map s.p) = (G.obj s.pt).down := by
    have h := congrArg (fun t => spanVal.{u,v} (G.map t)) s.ip
    rw [G.map_comp, G.map_id] at h
    exact h
  have h2 : spanVal.{u,v} (G.map s.p) ∩ spanVal (G.map s.i) = ∅ := by
    have h := congrArg (fun t => spanVal.{u,v} (G.map t)) s.pi
    rw [G.map_comp] at h
    have h' : spanVal.{u,v} (G.map (E.map bad)) = spanVal (Incl.map bad) :=
      congrArg (fun H : Start.{u,v} ⥤ exampleCat.{u,v} => spanVal.{u,v} (H.map bad)) hG
    exact h.trans (h'.trans bad_zero)
  have he : (G.obj s.pt).down = ∅ := h1.symm.trans ((Set.inter_comm _ _).trans h2)
  intro hs
  obtain ⟨X,hX⟩ := hs s.pt
  have h' := congrArg (fun H : Start.{u,v} ⥤ exampleCat.{u,v} => (H.obj X).down) hG
  change E.obj X = s.pt at hX
  change (G.obj (E.obj X)).down = X.obj.down at h'
  rw [hX, he] at h'
  have hne : X.obj.down.Nonempty := X.property
  exact Set.not_nonempty_empty (h'.symm ▸ hne)
end OMA.CatCompletion

theorem OMA.solution : type_of% @OMA.S_mo_415557.main := by
  obtain ⟨L, ⟨a⟩⟩ := OMA.CatCompletion.reflect
  exact ⟨OMA.CatCompletion.Local, L, a, OMA.CatCompletion.Start, ⟨OMA.CatCompletion.whole⟩,
    OMA.CatCompletion.witness a⟩
