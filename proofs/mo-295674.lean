import OMAStatements.S_mo_295674
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite
open OMA.S_mo_295674
namespace OMA295674
abbrev A := FintypeCat.Skeleton.{0}
abbrev one : A := FintypeCat.Skeleton.mk 1
abbrev B (n : A) := ULift.{0} (Fin n.len)
abbrev J : A ⥤ Type := coyoneda.obj (op one)
abbrev V (n : A) := one ⟶ n
abbrev pt : B one := ⟨(0 : Fin 1)⟩
theorem pt_eq (a : B one) : pt = a := by
  change (⟨(0 : Fin 1)⟩ : ULift (Fin 1)) = a
  exact Subsingleton.elim _ _
def oneTerminal : IsTerminal one :=
  IsTerminal.ofUniqueHom (fun _ _ => pt) (fun _ f => funext fun x => (pt_eq (f x)).symm)
def ve (n : A) : V n ≃ B n where
  toFun i := i pt
  invFun b := fun _ => b
  left_inv i := funext fun a => congrArg i (pt_eq a)
  right_inv _ := rfl
instance : Subsingleton (V one) := ⟨fun f g => funext fun x => (pt_eq (f x)).symm.trans (pt_eq (g x))⟩
def arr {n m : A} (f : V n → V m) : n ⟶ m := fun i => ve m (f ((ve n).symm i))
@[simp] theorem arr_apply {n m : A} (f : V n → V m) (x : V n) : x ≫ arr f = f x := by
  apply (ve m).injective
  change ve m (f ((ve n).symm (ve n x))) = _
  simp
@[simp] theorem arr_jmap {n m : A} (f : n ⟶ m) : arr (asFunction (J.map f)) = f := by
  funext b
  rfl
@[simp] theorem arr_id (n : A) : arr (id : V n → V n) = 𝟙 n := arr_jmap (𝟙 n)
theorem ar_ext {n m : A} {f g : n ⟶ m} (he : ∀ i : V n, i ≫ f = i ≫ g) : f = g := by
  funext x
  exact congrFun (he ((ve n).symm x)) pt
@[simp] theorem arr_comp {n m k : A} (f : V n → V m) (g : V m → V k) : arr (g ∘ f) = arr f ≫ arr g := by
  apply ar_ext
  intro i
  rw [← Category.assoc, arr_apply, arr_apply, arr_apply]
  rfl

noncomputable def veFinite (X : Type) [Fintype X] : V (FintypeCat.Skeleton.mk (Fintype.card X)) ≃ X :=
  ((ve _).trans Equiv.ulift).trans (Fintype.equivFin X).symm
noncomputable instance (n : A) : Fintype (V n) := Fintype.ofEquiv (B n) (ve n).symm
abbrev mf (F : Type ⥤ Type) {X Y : Type} (f : X → Y) := asFunction (F.map (TypeCat.ofHom f))
@[simp] theorem mf_id (F : Type ⥤ Type) {X : Type} (a : F.obj X) : mf F id a = a :=
  congrArg (fun f : F.obj X ⟶ F.obj X => asFunction f a) (F.map_id X)
@[simp] theorem mf_comp (F : Type ⥤ Type) {X Y Z : Type} (f : X → Y) (g : Y → Z) (a : F.obj X) :
    mf F g (mf F f a) = mf F (g ∘ f) a :=
  (congrArg (fun k : F.obj X ⟶ F.obj Z => asFunction k a) (F.map_comp (TypeCat.ofHom f) (TypeCat.ofHom g))).symm

theorem cover (F : Type ⥤ Type) {X K : Type} [Fintype K] (x : K → X) :
    ∃ (n : A) (f : V n → X) (g : K → V n), (∀ i, f (g i) = x i) ∧ Function.Injective (mf F f) := by
  classical
  by_cases h : Nonempty X
  · let p := h.some
    let s := insert p (Finset.univ.image x)
    let e := veFinite (↥s)
    let f := fun i => (e i).1
    let g := fun i => e.symm ⟨x i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (Finset.mem_univ i))⟩
    haveI : Nonempty (V (FintypeCat.Skeleton.mk (Fintype.card (↥s)))) := ⟨e.symm ⟨p, Finset.mem_insert_self _ _⟩⟩
    have hf : Function.Injective f := fun _ _ he => e.injective (Subtype.ext he)
    obtain ⟨r, hr⟩ := hf.hasLeftInverse
    refine ⟨_, f, g, fun i => congrArg Subtype.val (e.apply_symm_apply _), ?_⟩
    exact (show Function.LeftInverse (mf F r) (mf F f) by
      intro a
      rw [mf_comp, show r ∘ f = id from funext hr, mf_id]).injective
  · letI : IsEmpty X := not_nonempty_iff.mp h
    letI : Fintype X := Fintype.ofIsEmpty
    let e := veFinite X
    refine ⟨_, e, e.symm ∘ x, fun i => e.apply_symm_apply _, ?_⟩
    exact (show Function.LeftInverse (mf F e.symm) (mf F e) by
      intro a
      rw [mf_comp, show (e.symm : X → _) ∘ e = id from funext e.symm_apply_apply, mf_id]).injective

abbrev atX {C : Type*} [Category C] {F G : C ⥤ Type} (e : F ⟶ G) (X : C) := asFunction (e.app X)
abbrev Support (F : Type ⥤ Type) := ∀ (X : Type) (a : F.obj X),
  ∃ (n : A) (f : V n → X) (b : F.obj (V n)), mf F f b = a
structure Rep (F : Type ⥤ Type) {X : Type} (a : F.obj X) where
  n : A
  f : V n → X
  b : F.obj (V n)
  eqn : mf F f b = a
noncomputable def rep {F : Type ⥤ Type} (h : Support F) {X : Type} (a : F.obj X) : Rep F a :=
  ⟨(h X a).choose, (h X a).choose_spec.choose, (h X a).choose_spec.choose_spec.choose,
    (h X a).choose_spec.choose_spec.choose_spec⟩
theorem family {F : Type ⥤ Type} (h : Support F) {X K : Type} [Fintype K] (x : K → F.obj X) :
    ∃ (n : A) (f : V n → X) (b : K → F.obj (V n)), ∀ i, mf F f (b i) = x i := by
  classical
  let r := fun i => rep h (x i)
  obtain ⟨n,f,g,hg,_⟩ := cover F (fun z : Sigma (fun i : K => V (r i).n) => (r z.1).f z.2)
  refine ⟨n,f,fun i => mf F (fun j => g ⟨i,j⟩) (r i).b, fun i => ?_⟩
  rw [mf_comp, show f ∘ (fun j => g ⟨i,j⟩) = (r i).f from funext fun j => hg ⟨i,j⟩, (r i).eqn]
theorem suppComp {F G : Type ⥤ Type} (hF : Support F) (hG : Support G) : Support (F ⋙ G) := by
  intro X a
  obtain ⟨n,f,b,rfl⟩ := hG (F.obj X) a
  obtain ⟨m,g,c,hc⟩ := family hF f
  refine ⟨m,g,mf G c b,?_⟩
  change mf G (mf F g) (mf G c b) = mf G f b
  rw [mf_comp, show mf F g ∘ c = f from funext hc]
theorem natApply {F G : Type ⥤ Type} (e : F ⟶ G) {X Y : Type} (f : X → Y) (a : F.obj X) :
    atX e Y (mf F f a) = mf G f (atX e X a) :=
  congrArg (fun k : F.obj X ⟶ G.obj Y => asFunction k a) (e.naturality (TypeCat.ofHom f))
theorem finNat {F G : Type ⥤ Type} (e : J ⋙ F ⟶ J ⋙ G) {n m : A} (f : V n → V m) (a : F.obj (V n)) :
    atX e m (mf F f a) = mf G f (atX e n a) := by
  have hf : J.map (arr f) = TypeCat.ofHom f := ConcreteCategory.hom_ext _ _ (arr_apply f)
  have he := e.naturality (arr f)
  change F.map (J.map (arr f)) ≫ e.app m = e.app n ≫ G.map (J.map (arr f)) at he
  rw [hf] at he
  exact congrArg (fun k : F.obj (V n) ⟶ G.obj (V m) => asFunction k a) he
theorem repValue {F G : Type ⥤ Type} (e : J ⋙ F ⟶ J ⋙ G) {X : Type} {a : F.obj X} (r s : Rep F a) :
    mf G r.f (atX e r.n r.b) = mf G s.f (atX e s.n s.b) := by
  obtain ⟨n,f,g,hg,hi⟩ := cover F (Sum.elim r.f s.f)
  let u := g ∘ Sum.inl
  let v := g ∘ Sum.inr
  have hu : f ∘ u = r.f := funext fun i => hg (.inl i)
  have hv : f ∘ v = s.f := funext fun i => hg (.inr i)
  have hb : mf F u r.b = mf F v s.b := hi (by rw [mf_comp, mf_comp, hu, hv, r.eqn, s.eqn])
  have he := congrArg (atX e n) hb
  rw [finNat e u, finNat e v] at he
  simpa only [mf_comp, hu, hv] using congrArg (mf G f) he
noncomputable def extendFun {F G : Type ⥤ Type} (h : Support F) (e : J ⋙ F ⟶ J ⋙ G)
    (X : Type) (a : F.obj X) : G.obj X :=
  let r := rep h a
  mf G r.f (atX e r.n r.b)
@[simp] theorem extendFun_apply {F G : Type ⥤ Type} (h : Support F) (e : J ⋙ F ⟶ J ⋙ G)
    {X : Type} (n : A) (f : V n → X) (b : F.obj (V n)) :
    extendFun h e X (mf F f b) = mf G f (atX e n b) :=
  repValue e _ ⟨n,f,b,rfl⟩
noncomputable def extend {F G : Type ⥤ Type} (h : Support F) (e : J ⋙ F ⟶ J ⋙ G) : F ⟶ G where
  app X := TypeCat.ofHom (extendFun h e X)
  naturality := by
    intro X Y f
    apply ConcreteCategory.hom_ext
    intro a
    obtain ⟨n,g,b,rfl⟩ := h X a
    change extendFun h e Y (mf F (asFunction f) (mf F g b)) = mf G (asFunction f) (extendFun h e X (mf F g b))
    rw [mf_comp, extendFun_apply, extendFun_apply, mf_comp]
theorem extend_app {F G : Type ⥤ Type} (h : Support F) (e : J ⋙ F ⟶ J ⋙ G) (n : A) :
    (extend h e).app (V n) = e.app n := by
  apply ConcreteCategory.hom_ext
  intro a
  change extendFun h e (V n) a = _
  have he := extendFun_apply h e n id a
  simpa only [mf_id] using he
theorem nt_ext {F G : Type ⥤ Type} (h : Support F) {e d : F ⟶ G}
    (he : ∀ n : A, e.app (V n) = d.app (V n)) : e = d := by
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro a
  obtain ⟨n,g,b,rfl⟩ := h X a
  change atX e X (mf F g b) = atX d X (mf F g b)
  rw [natApply, natApply]
  exact congrArg (fun k : F.obj (V n) ⟶ G.obj (V n) => mf G g (asFunction k b)) (he n)
theorem makeComonad (F : Type ⥤ Type) (ε : F ⟶ 𝟭 Type) (δ : F ⟶ F ⋙ F)
    (h : ∀ X, ComonadLawsAt F ε δ X) : IsComonadOn F ε δ := by
  let G : CategoryTheory.Comonad Type := {
    toFunctor := F
    ε := ε
    δ := δ
    left_counit := fun X => (h X).1
    right_counit := fun X => (h X).2.1
    coassoc := fun X => (h X).2.2 }
  exact ⟨G,rfl,HEq.rfl,HEq.rfl⟩

theorem copres {F : Type ⥤ Type} (h : Support F) : FiniteCoPresentation J F := by
  constructor
  · intro e d
    let e' : J ⋙ F ⟶ J ⋙ 𝟭 Type := {app := e.app, naturality := e.naturality}
    refine ⟨(extend h e', extend h d), fun n => ⟨extend_app h e' n, extend_app h d n⟩, ?_⟩
    intro p hp
    exact Prod.ext (nt_ext h fun n => (hp n).1.trans (extend_app h e' n).symm)
      (nt_ext h fun n => (hp n).2.trans (extend_app h d n).symm)
  · intro ε δ
    constructor
    · intro hl
      let q₁ : F ⟶ F := δ ≫ (show F ⋙ F ⟶ F from whiskerLeft F ε)
      let q₂ : F ⟶ F := δ ≫ (show F ⋙ F ⟶ F from whiskerRight ε F)
      have h₁ : q₁ = 𝟙 F := nt_ext h (fun n => (hl n).1)
      have h₂ : q₂ = 𝟙 F := nt_ext h (fun n => (hl n).2.1)
      have h₃ : δ ≫ whiskerRight δ F ≫ (Functor.associator F F F).hom = δ ≫ whiskerLeft F δ := nt_ext h (fun n => by
        simpa only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, Functor.associator_hom_app, Category.comp_id] using (hl n).2.2)
      apply makeComonad F ε δ
      intro X
      refine ⟨congrArg (fun q : F ⟶ F => q.app X) h₁, congrArg (fun q : F ⟶ F => q.app X) h₂, ?_⟩
      simpa using congrArg (fun q : F ⟶ F ⋙ F ⋙ F => q.app X) h₃
    · rintro ⟨G, hF, he, hd⟩
      subst F
      cases he
      cases hd
      exact fun n => ⟨G.left_counit _,G.right_counit _,G.coassoc _⟩

section
variable [Category.{0} TheoryObjects.{0}] (I : Aᵒᵖ ⥤ TheoryObjects.{0})
abbrev C (X : Type) := coend (termDiagram I one X)
noncomputable def tm {X : Type} {n : A} (a : Operation I one n) (x : V n → X) : C I X :=
  asFunction (coend.ι (termDiagram I one X) n) (a,x)
theorem tm_rel {X : Type} {n m : A} (f : n ⟶ m) (a : Operation I one n) (x : V m → X) :
    tm I a (fun i => x (i ≫ f)) = tm I (I.map f.op ≫ a) x :=
  congrArg (fun g : (Operation I one n × (V m → X)) ⟶ C I X => asFunction g (a,x)) (coend.condition (termDiagram I one X) f)
noncomputable def elimC {X Y : Type} (k : ∀ n : A, Operation I one n → (V n → X) → Y)
    (hk : ∀ {n m : A} (f : n ⟶ m) (a : Operation I one n) (x : V m → X),
      k n a (fun i => x (i ≫ f)) = k m (I.map f.op ≫ a) x) : C I X → Y :=
  asFunction (coend.desc (F := termDiagram I one X) (fun n => TypeCat.ofHom fun p => k n p.1 p.2) (by
    intro n m f
    apply ConcreteCategory.hom_ext
    rintro ⟨a,x⟩
    exact hk f a x))
@[simp] theorem elim_tm {X Y : Type} (k : ∀ n : A, Operation I one n → (V n → X) → Y) (hk)
    {n : A} (a : Operation I one n) (x : V n → X) : elimC I k hk (tm I a x) = k n a x := by
  unfold elimC tm
  exact congrArg (fun f : (Operation I one n × (V n → X)) ⟶ Y => asFunction f (a,x)) (coend.ι_desc (F := termDiagram I one X) _ _ n)
theorem tm_ext {X Y : Type} (f g : C I X → Y)
    (h : ∀ (n : A) (a : Operation I one n) (x : V n → X), f (tm I a x) = g (tm I a x)) : f = g := by
  have he : TypeCat.ofHom f = TypeCat.ofHom g := coend.hom_ext (fun j => ConcreteCategory.hom_ext _ _ (fun p => h j p.1 p.2))
  exact funext fun y => ConcreteCategory.congr_hom he y
theorem tm_surj {X : Type} (t : C I X) : ∃ (n : A) (a : Operation I one n) (x : V n → X), tm I a x = t := by
  let f : C I X → Prop := fun t => ∃ (n : A) (a : Operation I one n) (x : V n → X), tm I a x = t
  have he : f = fun _ => True := tm_ext I _ _ (fun n a x => eq_true ⟨n,a,x,rfl⟩)
  change f t
  simp [he]
noncomputable def cmap {X Y : Type} (f : X → Y) : C I X → C I Y :=
  elimC I (fun _ a x => tm I a (f ∘ x)) (fun a b x => tm_rel I a b (f ∘ x))
@[simp] theorem cmap_tm {X Y : Type} (f : X → Y) {n : A} (a : Operation I one n) (x : V n → X) :
    cmap I f (tm I a x) = tm I a (f ∘ x) := elim_tm I _ _ _ _
noncomputable abbrev F : Type ⥤ Type where
  obj X := C I X
  map f := TypeCat.ofHom (cmap I (asFunction f))
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro a
    obtain ⟨n,b,x,rfl⟩ := tm_surj I a
    exact cmap_tm I id b x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    obtain ⟨n,b,x,rfl⟩ := tm_surj I a
    change cmap I (asFunction g ∘ asFunction f) (tm I b x) = cmap I (asFunction g) (cmap I (asFunction f) (tm I b x))
    simp only [cmap_tm]
    rfl
theorem suppF : Support (F I) := by
  intro X a
  obtain ⟨n,b,x,rfl⟩ := tm_surj I a
  exact ⟨n,x,tm I b id,cmap_tm I x b id⟩

def varInj (n : A) (i : Fin n.len) : V n := (ve n).symm ⟨i⟩
noncomputable def varCofan (n : A) : IsColimit (Cofan.mk n (varInj n)) := by
  refine Cofan.IsColimit.mk _ (fun s b => s.inj b.down pt) ?_ ?_
  · intro s i
    funext b
    change s.inj i pt = s.inj i b
    rw [pt_eq b]
  · intro s f hf
    funext b
    exact congrFun (hf b.down) pt
noncomputable def lim (h : IsLawvere I) (n : A) : IsLimit
    (Fan.mk (f := fun _ : Fin n.len => I.obj (op one)) (I.obj (op n)) (fun i => I.map (varInj n i).op)) :=
  (h.2 n.len _ n _ ⟨varCofan n⟩).some
noncomputable def tuple (h : IsLawvere I) {m n : A} (x : V n → Operation I one m) : I.obj (op m) ⟶ I.obj (op n) :=
  (lim I h n).lift (Fan.mk (I.obj (op m)) (fun i => x (varInj n i)))
@[simp] theorem tuple_proj (h : IsLawvere I) {m n : A} (x : V n → Operation I one m) (i : V n) :
    tuple I h x ≫ I.map i.op = x i := by
  have he : varInj n (ve n i).down = i := (ve n).symm_apply_apply i
  have hf : tuple I h x ≫ I.map (varInj n (ve n i).down).op = x (varInj n (ve n i).down) :=
    (lim I h n).fac _ (Discrete.mk (ve n i).down)
  simpa only [he] using hf
theorem tuple_ext (h : IsLawvere I) {m n : A} {a b : I.obj (op m) ⟶ I.obj (op n)}
    (he : ∀ i : V n, a ≫ I.map i.op = b ≫ I.map i.op) : a = b :=
  (lim I h n).hom_ext (fun j => he (varInj n j.as))
@[simp] theorem tuple_self (h : IsLawvere I) {m n : A} (b : I.obj (op m) ⟶ I.obj (op n)) :
    tuple I h (fun i => b ≫ I.map i.op) = b := tuple_ext I h (fun i => tuple_proj I h _ i)
theorem tuple_pre (h : IsLawvere I) {l m n : A} (u : I.obj (op l) ⟶ I.obj (op m)) (b : V n → Operation I one m) :
    tuple I h (fun i => u ≫ b i) = u ≫ tuple I h b := by
  apply tuple_ext I h
  intro i
  simp only [Category.assoc, tuple_proj]
theorem tuple_change (h : IsLawvere I) {m n k : A} (b : V k → Operation I one m) (f : n ⟶ k) :
    tuple I h (fun i => b (i ≫ f)) = tuple I h b ≫ I.map f.op := by
  apply tuple_ext I h
  intro i
  rw [tuple_proj, Category.assoc, ← I.map_comp]
  exact (tuple_proj I h b (i ≫ f)).symm

noncomputable def ev (m : A) : C I (V m) → Operation I one m :=
  elimC I (fun _ a x => I.map (arr x).op ≫ a) (by
    intro n k f a x
    change I.map (arr (x ∘ asFunction (J.map f))).op ≫ a = _
    rw [arr_comp, arr_jmap]
    change I.map ((arr x).op ≫ f.op) ≫ a = _
    rw [I.map_comp, Category.assoc])
@[simp] theorem ev_tm {m n : A} (a : Operation I one n) (x : V n → V m) :
    ev I m (tm I a x) = I.map (arr x).op ≫ a := elim_tm I _ _ _ _
@[simp] theorem ev_id {m : A} (a : Operation I one m) : ev I m (tm I a id) = a := by simp only [ev_tm, arr_id, op_id, I.map_id, Category.id_comp]
theorem tm_ev (m : A) (t : C I (V m)) : tm I (ev I m t) id = t := by
  obtain ⟨n,a,x,rfl⟩ := tm_surj I t
  rw [ev_tm, ← tm_rel]
  exact congrArg (tm I a) (funext (arr_apply x))
theorem ev_map {n m : A} (f : n ⟶ m) (t : C I (V n)) :
    ev I m (cmap I (asFunction (J.map f)) t) = I.map f.op ≫ ev I n t := by
  obtain ⟨k,a,x,rfl⟩ := tm_surj I t
  rw [cmap_tm, ev_tm, ev_tm, arr_comp, arr_jmap]
  change I.map (f.op ≫ (arr x).op) ≫ a = _
  rw [I.map_comp, Category.assoc]

noncomputable def mulFin (h : IsLawvere I) (m : A) : C I (C I (V m)) → C I (V m) :=
  elimC I (fun _ a x => tm I (tuple I h (ev I m ∘ x) ≫ a) id) (by
    intro n k f a x
    change tm I (tuple I h (fun i => (ev I m ∘ x) (i ≫ f)) ≫ a) id = _
    rw [tuple_change I h (ev I m ∘ x) f, Category.assoc])
@[simp] theorem mulFin_tm (h : IsLawvere I) (m : A) {n : A} (a : Operation I one n) (x : V n → C I (V m)) :
    mulFin I h m (tm I a x) = tm I (tuple I h (ev I m ∘ x) ≫ a) id := elim_tm I _ _ _ _
noncomputable def mulNT (h : IsLawvere I) : J ⋙ (F I ⋙ F I) ⟶ J ⋙ F I where
  app m := TypeCat.ofHom (mulFin I h m)
  naturality := by
    intro m n f
    apply ConcreteCategory.hom_ext
    intro t
    change C I (C I (V m)) at t
    obtain ⟨k,a,x,rfl⟩ := tm_surj I t
    let u : V m → V n := asFunction (J.map f)
    change mulFin I h n (cmap I (cmap I u) (tm I a x)) = cmap I u (mulFin I h m (tm I a x))
    simp only [cmap_tm, mulFin_tm]
    have he : ev I n ∘ (cmap I u ∘ x) = fun i => I.map f.op ≫ ev I m (x i) := funext fun i => ev_map I f (x i)
    rw [he, tuple_pre I h, Category.assoc]
    exact (tm_rel I f _ id).symm
noncomputable def μ (h : IsLawvere I) : F I ⋙ F I ⟶ F I := extend (suppComp (suppF I) (suppF I)) (mulNT I h)
noncomputable def η : 𝟭 Type ⟶ F I where
  app X := TypeCat.ofHom fun x => tm I (𝟙 (I.obj (op one))) (fun _ => x)
  naturality := by
    intro X Y f
    apply ConcreteCategory.hom_ext
    intro x
    exact (cmap_tm I (asFunction f) _ _).symm
noncomputable abbrev muval (h : IsLawvere I) {X : Type} (t : C I (C I X)) : C I X := atX (μ I h) X t
@[simp] theorem μ_tm (h : IsLawvere I) {X : Type} {m n : A} (a : Operation I one n) (b : I.obj (op m) ⟶ I.obj (op n)) (x : V m → X) :
    muval I h (tm I a (fun i => tm I (b ≫ I.map i.op) x)) = tm I (b ≫ a) x := by
  let y : V n → C I (V m) := fun i => tm I (b ≫ I.map i.op) id
  have hm := extendFun_apply (suppComp (suppF I) (suppF I)) (mulNT I h) m x (tm I a y)
  change muval I h (cmap I (cmap I x) (tm I a y)) = cmap I x (mulFin I h m (tm I a y)) at hm
  have h₁ : cmap I x ∘ y = fun i => tm I (b ≫ I.map i.op) x := funext fun i => cmap_tm I x _ id
  have h₂ : ev I m ∘ y = fun i => b ≫ I.map i.op := funext fun i => ev_id I _
  simpa only [cmap_tm,mulFin_tm,h₁,h₂,Function.comp_id,tuple_self] using hm

theorem common {X K : Type} [Fintype K] (y : K → C I X) :
    ∃ (m : A) (x : V m → X) (b : K → Operation I one m), ∀ i, tm I (b i) x = y i := by
  obtain ⟨m,x,c,hc⟩ := family (suppF I) y
  refine ⟨m,x,ev I m ∘ c, fun i => ?_⟩
  change tm I (ev I m (c i)) x = y i
  have he : cmap I x (tm I (ev I m (c i)) id) = tm I (ev I m (c i)) x := cmap_tm I x _ id
  rw [← he, tm_ev]
  exact hc i

noncomputable def theoryMonad (h : IsLawvere I) : CategoryTheory.Monad Type where
  toFunctor := F I
  μ := μ I h
  η := η I
  assoc X := by
    apply ConcreteCategory.hom_ext
    intro t
    change C I (C I (C I X)) at t
    change muval I h (cmap I (muval I h) t) = muval I h (muval I h t)
    obtain ⟨k,a,z,rfl⟩ := tm_surj I t
    obtain ⟨n,y,c,hc⟩ := common I z
    obtain ⟨m,x,b,hb⟩ := common I y
    let d := tuple I h c
    let e := tuple I h b
    let y' : V n → C I X := fun j => tm I (e ≫ I.map j.op) x
    have hz : z = fun i => tm I (d ≫ I.map i.op) y' := by
      funext i
      simp only [d,e,y',tuple_proj,hb]
      exact (hc i).symm
    have hz' : (muval I h ∘ fun i : V k => tm I (d ≫ I.map i.op) y') =
        fun i : V k => tm I ((e ≫ d) ≫ I.map i.op) x := by
      funext i
      change muval I h (tm I (d ≫ I.map i.op) (fun j : V n => tm I (e ≫ I.map j.op) x)) = _
      rw [μ_tm, Category.assoc]
    rw [hz, cmap_tm, μ_tm I h (X := C I X), hz']
    change muval I h (tm I a (fun i : V k => tm I ((e ≫ d) ≫ I.map i.op) x)) =
      muval I h (tm I (d ≫ a) (fun j : V n => tm I (e ≫ I.map j.op) x))
    rw [μ_tm, μ_tm, Category.assoc]
  left_unit X := by
    apply ConcreteCategory.hom_ext
    intro t
    change C I X at t
    obtain ⟨n,a,x,rfl⟩ := tm_surj I t
    change muval I h (tm I (𝟙 (I.obj (op one))) (fun _ => tm I a x)) = tm I a x
    have ha : (fun _ : V one => tm I a x) = fun i => tm I (a ≫ I.map i.op) x := by
      funext i
      rw [show i = 𝟙 one from Subsingleton.elim _ _, op_id, I.map_id, Category.comp_id]
    rw [ha, μ_tm, Category.comp_id]
  right_unit X := by
    apply ConcreteCategory.hom_ext
    intro t
    change C I X at t
    obtain ⟨n,a,x,rfl⟩ := tm_surj I t
    change muval I h (cmap I (fun u : X => tm I (𝟙 (I.obj (op one))) (fun _ => u)) (tm I a x)) = tm I a x
    rw [cmap_tm]
    have he : (fun u : X => tm I (𝟙 (I.obj (op one))) (fun _ => u)) ∘ x = fun i => tm I ((𝟙 (I.obj (op n))) ≫ I.map i.op) x := by
      funext i
      change tm I (𝟙 (I.obj (op one))) (fun _ => x i) = _
      rw [Category.id_comp, ← Category.comp_id (I.map i.op), ← tm_rel]
      apply congrArg (tm I (𝟙 (I.obj (op one))))
      funext j
      rw [show j = 𝟙 one from Subsingleton.elim _ _, Category.id_comp]
    rw [he, μ_tm, Category.id_comp]

theorem theoryPresents (h : IsLawvere I) : PresentsMonad I one (theoryMonad I h) := by
  refine ⟨fun _ => Equiv.refl _, ?_, ?_, ?_⟩
  · intro X Y f n a x
    exact cmap_tm I (asFunction f) a x
  · intros; rfl
  · intro X m n a b x
    exact μ_tm I h a b x
end

def wunit {X : Type} (a : X) : Word X := ⟨[a], by simp⟩
def wmap {X Y : Type} (f : X → Y) (a : Word X) : Word Y :=
  ⟨a.1.map f, by simpa using a.2⟩
def wbind {X Y : Type} (a : Word X) (f : X → Word Y) : Word Y :=
  ⟨a.1.flatMap (fun x => (f x).1), by
    rcases a with ⟨_ | ⟨x,xs⟩, h⟩
    · exact (h rfl).elim
    · rw [List.flatMap_cons]
      exact fun he => (f x).2 (List.append_eq_nil_iff.mp he).1⟩
@[simp] theorem wmap_val {X Y : Type} (f : X → Y) (a : Word X) : (wmap f a).1 = a.1.map f := rfl
@[simp] theorem wbind_val {X Y : Type} (f : X → Word Y) (a : Word X) : (wbind a f).1 = a.1.flatMap (fun x => (f x).1) := rfl
@[simp] theorem wunit_val {X : Type} (a : X) : (wunit a).1 = [a] := rfl
@[simp] theorem wunit_bind {X Y : Type} (x : X) (f : X → Word Y) : wbind (wunit x) f = f x := by
  apply Subtype.ext
  simp only [wbind_val, wunit_val, List.flatMap_cons, List.flatMap_nil, List.append_nil]
theorem list_single {X Y : Type} (f : X → Y) (l : List X) : l.flatMap (fun x => [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_cons, ih]; rfl
@[simp] theorem wbind_unit {X : Type} (a : Word X) : wbind a wunit = a := by
  apply Subtype.ext
  exact (list_single id a.1).trans (List.map_id a.1)
theorem wbind_assoc {X Y Z : Type} (a : Word X) (f : X → Word Y) (g : Y → Word Z) :
    wbind (wbind a f) g = wbind a (fun x => wbind (f x) g) := by
  apply Subtype.ext
  simp only [wbind_val, List.flatMap_assoc]
theorem wmap_bind {X Y Z : Type} (g : Y → Z) (a : Word X) (f : X → Word Y) :
    wmap g (wbind a f) = wbind a (fun x => wmap g (f x)) := by
  apply Subtype.ext
  simp only [wmap_val, wbind_val, List.map_flatMap]
theorem wbind_map {X Y Z : Type} (f : X → Y) (a : Word X) (g : Y → Word Z) :
    wbind (wmap f a) g = wbind a (g ∘ f) := by
  apply Subtype.ext
  simp only [wmap_val, wbind_val, List.flatMap_map, Function.comp_def]
theorem wbind_singleton {X Y : Type} (f : X → Y) (a : Word X) : wbind a (wunit ∘ f) = wmap f a :=
  Subtype.ext (list_single f a.1)
theorem wmap_comp {X Y Z : Type} (f : X → Y) (g : Y → Z) (a : Word X) : wmap g (wmap f a) = wmap (g ∘ f) a :=
  Subtype.ext List.map_map
abbrev WF : Type ⥤ Type where
  obj := Word
  map f := TypeCat.ofHom (wmap (asFunction f))
  map_id _ := ConcreteCategory.hom_ext _ _ fun a => Subtype.ext (List.map_id a.1)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun a => (wmap_comp (asFunction f) (asFunction g) a).symm

def wη : 𝟭 Type ⟶ WF where
  app X := TypeCat.ofHom (@wunit X)
  naturality := by intros; rfl

def wμ : WF ⋙ WF ⟶ WF where
  app X := TypeCat.ofHom (fun (a : Word (Word X)) => wbind a id)
  naturality := by
    intro X Y f
    apply ConcreteCategory.hom_ext
    intro a
    change Word (Word X) at a
    change wbind (wmap (wmap (asFunction f)) a) id = wmap (asFunction f) (wbind a id)
    rw [wbind_map, wmap_bind]
    rfl

abbrev WT : CategoryTheory.Monad Type where
  toFunctor := WF
  η := wη
  μ := wμ
  assoc X := by
    apply ConcreteCategory.hom_ext
    intro a
    change Word (Word (Word X)) at a
    change wbind (wmap (fun b => wbind b id) a) id = wbind (wbind a id) id
    rw [wbind_map, wbind_assoc]
    rfl
  left_unit X := by
    apply ConcreteCategory.hom_ext
    intro a
    exact wunit_bind _ _
  right_unit X := by
    apply ConcreteCategory.hom_ext
    intro a
    change Word X at a
    change wbind (wmap wunit a) id = a
    rw [wbind_map]
    exact wbind_unit a

def wh {X : Type} (a : Word X) : X := a.1.head a.2
def tails {X : Type} : List X → List (Word X)
  | [] => []
  | a :: l => ⟨a :: l, List.cons_ne_nil _ _⟩ :: tails l

def wd {X : Type} (a : Word X) : Word (Word X) := ⟨tails a.1, by
  rcases a with ⟨_ | ⟨x,xs⟩, h⟩
  · exact (h rfl).elim
  · simp [tails]⟩
theorem tails_formula {X : Type} (l : List X) : (tails l).map Subtype.val = (List.range l.length).map (fun i => l.drop i) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, tails, List.map_cons, ih]
    rfl
theorem wh_head {X : Type} (a : Word X) : some (wh a) = a.1.head? := by
  rcases a with ⟨_ | ⟨x,xs⟩, h⟩
  · exact (h rfl).elim
  · rfl
theorem wh_map {X Y : Type} (f : X → Y) (a : Word X) : wh (wmap f a) = f (wh a) := by
  rcases a with ⟨_ | ⟨x,xs⟩, h⟩
  · exact (h rfl).elim
  · rfl
theorem tails_map {X Y : Type} (f : X → Y) (xs : List X) : tails (xs.map f) = (tails xs).map (wmap f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, tails, ih]; rfl
theorem wh_wd {X : Type} (a : Word X) : wh (wd a) = a := by
  rcases a with ⟨_ | ⟨x,xs⟩, h⟩
  · exact (h rfl).elim
  · rfl
theorem tails_wh {X : Type} (xs : List X) : (tails xs).map wh = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x :: List.map wh (tails xs) = _
    rw [ih]
theorem tails_coassoc {X : Type} (xs : List X) : (tails xs).map wd = tails (tails xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change wd ⟨x :: xs, _⟩ :: (tails xs).map wd = ⟨tails (x :: xs), _⟩ :: tails (tails xs)
    rw [ih]
    rfl
def wε : WF ⟶ 𝟭 Type where
  app X := TypeCat.ofHom (@wh X)
  naturality := by
    intro X Y f
    apply ConcreteCategory.hom_ext
    intro a
    exact wh_map (asFunction f) a
def wδ : WF ⟶ WF ⋙ WF where
  app X := TypeCat.ofHom (@wd X)
  naturality := by
    intro X Y f
    apply ConcreteCategory.hom_ext
    intro a
    change wd (wmap (asFunction f) a) = wmap (wmap (asFunction f)) (wd a)
    exact Subtype.ext (tails_map (asFunction f) a.1)
def WC : CategoryTheory.Comonad Type where
  toFunctor := WF
  ε := wε
  δ := wδ
  left_counit X := by
    apply ConcreteCategory.hom_ext
    intro a
    exact wh_wd a
  right_counit X := by
    apply ConcreteCategory.hom_ext
    intro a
    change wmap wh (wd a) = a
    exact Subtype.ext (tails_wh a.1)
  coassoc X := by
    apply ConcreteCategory.hom_ext
    intro a
    change wmap wd (wd a) = wd (wd a)
    exact Subtype.ext (tails_coassoc a.1)
theorem WT_tails : HasTailsStructure WT := by
  refine ⟨wε,wδ,⟨WC,rfl,HEq.rfl,HEq.rfl⟩,fun _ => Equiv.refl _, ?_, ?_, ?_, ?_, ?_⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · exact fun _ => wh_head
  · exact fun _ a => tails_formula a.1

noncomputable def pack {k : ℕ} {n : Fin k → A} {p : A} {j : ∀ i, n i ⟶ p}
    (h : IsColimit (Cofan.mk p j)) : (Sigma fun i => V (n i)) ≃ V p := by
  let e := veFinite (Sigma fun i => V (n i))
  let g : (Sigma fun i => V (n i)) → V p := fun z => z.2 ≫ j z.1
  let r : p ⟶ _ := Cofan.IsColimit.desc h (fun i => arr (fun x => e.symm ⟨i,x⟩))
  have hr (i : Fin k) (x : V (n i)) : g ⟨i,x⟩ ≫ r = e.symm ⟨i,x⟩ := by
    change (x ≫ j i) ≫ r = _
    rw [Category.assoc]
    have hh : j i ≫ r = arr (fun x => e.symm ⟨i,x⟩) := Cofan.IsColimit.fac h _ i
    rw [hh, arr_apply]
  refine ⟨g,fun x => e (x ≫ r),fun z => ?_,fun x => ?_⟩
  · rcases z with ⟨i,x⟩
    exact (congrArg e (hr i x)).trans (e.apply_symm_apply _)
  · have eqid : r ≫ arr (g ∘ e) = 𝟙 p := by
      apply Cofan.IsColimit.hom_ext h
      intro i
      change j i ≫ (r ≫ arr (g ∘ e)) = j i ≫ 𝟙 p
      apply ar_ext
      intro y
      rw [← Category.assoc y, ← Category.assoc y]
      change g ⟨i,y⟩ ≫ (r ≫ arr (g ∘ e)) = g ⟨i,y⟩ ≫ 𝟙 p
      rw [← Category.assoc (g ⟨i,y⟩) r, arr_apply]
      change g (e (g ⟨i,y⟩ ≫ r)) = g ⟨i,y⟩ ≫ 𝟙 p
      rw [hr, e.apply_symm_apply, Category.comp_id]
    have hh := congrArg (fun f : p ⟶ p => x ≫ f) eqid
    rw [← Category.assoc, arr_apply, Category.comp_id] at hh
    exact hh
theorem pack_apply {k : ℕ} {n : Fin k → A} {p : A} {j : ∀ i, n i ⟶ p}
    (h : IsColimit (Cofan.mk p j)) (i : Fin k) (x : V (n i)) : pack h ⟨i,x⟩ = x ≫ j i := rfl

abbrev vars (m : TheoryObjects.{0}) := V (unop (show Aᵒᵖ from m))
instance sgCat : Category.{0} TheoryObjects.{0} where
  Hom m n := vars n → Word (vars m)
  id _ := wunit
  comp f g := fun i => wbind (g i) f
  id_comp f := funext fun i => wbind_unit (f i)
  comp_id f := funext fun i => wunit_bind i f
  assoc f g h := funext fun i => (wbind_assoc (h i) g f).symm

abbrev SG : Aᵒᵖ ⥤ TheoryObjects.{0} where
  obj m := m
  map f := fun i => wunit (i ≫ f.unop)
  map_id m := by
    funext i
    change wunit (i ≫ 𝟙 m.unop) = wunit i
    rw [Category.comp_id]
  map_comp f g := by
    funext i
    change wunit (i ≫ (g.unop ≫ f.unop)) = wbind (wunit (i ≫ g.unop)) (fun j => wunit (j ≫ f.unop))
    rw [wunit_bind, Category.assoc]
theorem sg_words : IsSemigroupTheory SG one := by
  exact ⟨fun _ _ => Equiv.refl _, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
theorem sg_lawvere : IsLawvere SG := by
  refine ⟨fun _ => rfl, ?_⟩
  intro k n p j ⟨h⟩
  let e := pack h
  refine ⟨Fan.IsLimit.mk _ (fun s x => s.proj (e.symm x).1 (e.symm x).2) ?_ ?_⟩
  · intro s i
    funext x
    change V (n i) at x
    change wbind (wunit (x ≫ j i)) (fun y => s.proj (e.symm y).1 (e.symm y).2) = s.proj i x
    rw [wunit_bind]
    have hx : x ≫ j i = e ⟨i,x⟩ := (pack_apply h i x).symm
    rw [hx, e.symm_apply_apply]
  · intro s f hf
    funext x
    change V p at x
    obtain ⟨i,y,hy⟩ : ∃ i y, e ⟨i,y⟩ = x := by
      exact ⟨(e.symm x).1,(e.symm x).2,e.apply_symm_apply x⟩
    subst x
    rw [e.symm_apply_apply]
    have hh := congrFun (hf i) y
    change wbind (wunit (y ≫ j i)) f = s.proj i y at hh
    rw [wunit_bind] at hh
    exact hh

noncomputable def wordEval (X : Type) : C SG X → Word X :=
  elimC SG (fun _ a x => wmap x (a (𝟙 one))) (by
    intro n m f a x
    change wmap (fun i => x (i ≫ f)) (a (𝟙 one)) = wmap x (wbind (a (𝟙 one)) (fun i => wunit (i ≫ f)))
    rw [show (fun i : V n => wunit (i ≫ f)) = wunit ∘ (fun i => i ≫ f) from rfl, wbind_singleton, wmap_comp]
    rfl)
@[simp] theorem wordEval_tm {X : Type} {n : A} (a : Operation SG one n) (x : V n → X) :
    wordEval X (tm SG a x) = wmap x (a (𝟙 one)) := elim_tm SG _ _ _ _
theorem wordSurj (X : Type) : Function.Surjective (wordEval X) := by
  intro w
  let n := FintypeCat.Skeleton.mk w.1.length
  let x : V n → X := fun i => w.1[(ve n i).down.val]'((ve n i).down.isLt)
  let z : List (V n) := List.ofFn (fun i : Fin w.1.length => (ve n).symm ⟨i⟩)
  have hz : z.map x = w.1 := by
    dsimp only [z]
    rw [List.map_ofFn]
    refine (congrArg List.ofFn ?_).trans (List.ofFn_getElem (xs := w.1))
    funext i
    simp only [Function.comp_apply, x, Equiv.apply_symm_apply]
  have hn : z ≠ [] := by
    intro h
    rw [h] at hz
    exact w.2 hz.symm
  refine ⟨tm SG (n := n) (fun _ => ⟨z,hn⟩) x, ?_⟩
  rw [wordEval_tm]
  exact Subtype.ext hz
theorem wordInj (X : Type) : Function.Injective (wordEval X) := by
  intro t s he
  obtain ⟨n,a,x,rfl⟩ := tm_surj SG t
  obtain ⟨m,b,y,rfl⟩ := tm_surj SG s
  obtain ⟨l,f,g,hg,hi⟩ := cover WF (Sum.elim x y)
  let u : n ⟶ l := arr (g ∘ Sum.inl)
  let v : m ⟶ l := arr (g ∘ Sum.inr)
  have hx : x = fun i => f (i ≫ u) := by
    funext i
    change x i = f (i ≫ arr (g ∘ Sum.inl))
    rw [arr_apply]
    exact (hg (.inl i)).symm
  have hy : y = fun i => f (i ≫ v) := by
    funext i
    change y i = f (i ≫ arr (g ∘ Sum.inr))
    rw [arr_apply]
    exact (hg (.inr i)).symm
  rw [hx,hy,tm_rel,tm_rel] at he ⊢
  rw [wordEval_tm,wordEval_tm] at he
  have hh : (SG.map u.op ≫ a) (𝟙 one) = (SG.map v.op ≫ b) (𝟙 one) := hi he
  have eqab : SG.map u.op ≫ a = SG.map v.op ≫ b := by
    funext i
    change V one at i
    rw [show i = 𝟙 one from Subsingleton.elim _ _]
    exact hh
  rw [eqab]

noncomputable def wordEquiv (X : Type) : C SG X ≃ Word X := Equiv.ofBijective _ ⟨wordInj X, wordSurj X⟩
theorem wordPresents : PresentsMonad SG one WT := by
  refine ⟨wordEquiv, ?_, ?_, ?_⟩
  · intro X Y f n a x
    change wmap (asFunction f) (wordEval X (tm SG a x)) = wordEval Y (tm SG a (asFunction f ∘ x))
    rw [wordEval_tm,wordEval_tm,wmap_comp]
  · intro X x
    change wunit x = wordEval X (tm SG (𝟙 (SG.obj (op one))) (fun _ => x))
    rw [wordEval_tm]
    rfl
  · intro X m n a b x
    change wbind (wordEval (Word X) (tm SG a (fun i => wordEval X (tm SG (b ≫ SG.map i.op) x)))) id = wordEval X (tm SG (b ≫ a) x)
    simp only [wordEval_tm, wbind_map]
    change wbind (a (𝟙 one)) (fun i => wmap x (wbind (wunit (𝟙 one ≫ i)) b)) = wmap x (wbind (a (𝟙 one)) b)
    simp only [Category.id_comp,wunit_bind,wmap_bind]
end OMA295674

theorem OMA.solution : type_of% @OMA.S_mo_295674.main := by
  intro
  refine ⟨OMA295674.one, ⟨OMA295674.oneTerminal⟩, ?_, ?_⟩
  · intro c I h
    exact ⟨OMA295674.theoryMonad I h, OMA295674.theoryPresents I h, OMA295674.copres (OMA295674.suppF I)⟩
  · exact ⟨OMA295674.sgCat, OMA295674.SG, OMA295674.WT, OMA295674.sg_lawvere, OMA295674.sg_words, OMA295674.wordPresents, OMA295674.WT_tails⟩
