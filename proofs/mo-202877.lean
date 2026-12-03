import OMAStatements.S_mo_202877

open CategoryTheory OMA.S_mo_202877

namespace OMA

abbrev OneCat (M : MonCat.{0}) := Cat.of (SingleObj (M : Type))

structure Lab (C : Cat.{0,0}) (M : MonCat.{0}) where
  rel : {X Y : C} → (X ⟶ Y) → M → Prop
  total : ∀ {X Y} (f : X ⟶ Y), ∃ a, rel f a
  ident : ∀ X, rel (𝟙 X) 1
  comp : ∀ {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z} {a b : M}, rel f a → rel g b → rel (f ≫ g) (b * a)
  sep : ∀ {X Y} {f g : X ⟶ Y} {a : M}, rel f a → rel g a → f = g

lemma Lab.toDiv {C : Cat.{0,0}} {M : MonCat.{0}} (r : Lab C M) : CategoryDivides C (OneCat M) := by
  let E := ULift.{0} C
  let : Category E := {
    Hom := fun X Y => {p : (X.down ⟶ Y.down) × M // r.rel p.1 p.2}
    id := fun X => ⟨(𝟙 X.down, 1), r.ident _⟩
    comp := fun f g => ⟨(f.1.1 ≫ g.1.1, g.1.2 * f.1.2), r.comp f.2 g.2⟩
    id_comp := by intros; apply Subtype.ext; apply Prod.ext <;> simp
    comp_id := by intros; apply Subtype.ext; apply Prod.ext <;> simp
    assoc := by intros; apply Subtype.ext; apply Prod.ext <;> simp [Category.assoc, mul_assoc] }
  let q : Cat.of E ⥤ C := { obj := ULift.down, map := fun f => f.1.1 }
  let i : Cat.of E ⥤ OneCat M := {
    obj := fun _ => SingleObj.star (M : Type)
    map := fun f => f.1.2
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }
  refine ⟨Cat.of E, q, i, ⟨?_, fun X => ⟨⟨X⟩, rfl⟩⟩, ?_, ?_⟩
  · rintro ⟨X⟩ ⟨Y⟩ h
    cases h
    rfl
  · intro X Y f
    obtain ⟨g, hg⟩ := r.total f
    exact ⟨⟨(f,g),hg⟩, rfl⟩
  · rintro X Y ⟨⟨f,a⟩,hf⟩ ⟨⟨g,b⟩,hg⟩ h
    change a = b at h
    subst b
    cases r.sep hf hg
    rfl

lemma Lab.pull {C D : Cat.{0,0}} {M : MonCat.{0}} (h : CategoryDivides C D)
    (r : Lab D M) : Nonempty (Lab C M) := by
  obtain ⟨E,q,i,hq,hfull,hi⟩ := h
  classical
  let e := Equiv.ofBijective q.obj hq
  let t : ∀ X : C, q.obj (e.symm X) = X := e.apply_symm_apply
  let liftHom : ∀ {X Y : C}, (X ⟶ Y) → (q.obj (e.symm X) ⟶ q.obj (e.symm Y)) :=
    fun {X Y} f => eqToHom (t X) ≫ f ≫ eqToHom (t Y).symm
  have lid (X : C) : liftHom (𝟙 X) = 𝟙 _ := by simp [liftHom]
  have lcomp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
      liftHom (f ≫ g) = liftHom f ≫ liftHom g := by simp [liftHom, Category.assoc]
  have linj {X Y : C} (f g : X ⟶ Y) (h : liftHom f = liftHom g) : f = g := by
    have hh := congrArg (fun k => eqToHom (t X).symm ≫ k ≫ eqToHom (t Y)) h
    simpa [liftHom, Category.assoc] using hh
  refine ⟨⟨fun {X Y} f a => ∃ k : e.symm X ⟶ e.symm Y, q.map k = liftHom f ∧ r.rel (i.map k) a, ?_, ?_, ?_, ?_⟩⟩
  · intro X Y f
    obtain ⟨k,hk⟩ := hfull (e.symm X) (e.symm Y) (liftHom f)
    obtain ⟨a,ha⟩ := r.total (i.map k)
    exact ⟨a,k,hk,ha⟩
  · intro X
    refine ⟨𝟙 _, ?_, ?_⟩
    · rw [q.map_id, lid]
    · rw [i.map_id]; exact r.ident _
  · rintro X Y Z f g a b ⟨k,hk,ha⟩ ⟨l,hl,hb⟩
    refine ⟨k ≫ l, ?_, ?_⟩
    · rw [q.map_comp,hk,hl,lcomp]
    · rw [i.map_comp]; exact r.comp ha hb
  · rintro X Y f g a ⟨k,hk,ha⟩ ⟨l,hl,hb⟩
    have hkl := hi _ _ (r.sep ha hb)
    exact linj f g (hk.symm.trans (hkl ▸ hl))

def labOne (M : MonCat.{0}) : Lab (OneCat M) M where
  rel f a := (f : M) = a
  total f := ⟨f,rfl⟩
  ident _ := rfl
  comp := fun h j => congrArg₂ (· * ·) j h
  sep := fun h j => h.trans j.symm

def labProd {C D : Cat.{0,0}} {M N : MonCat.{0}} (r : Lab C M) (s : Lab D N) :
    Lab (Cat.of (C × D)) (MonCat.of (M × N)) where
  rel f a := r.rel f.1 a.1 ∧ s.rel f.2 a.2
  total f := by obtain ⟨a,ha⟩ := r.total f.1; obtain ⟨b,hb⟩ := s.total f.2; exact ⟨(a,b),ha,hb⟩
  ident _ := ⟨r.ident _,s.ident _⟩
  comp h j := ⟨r.comp h.1 j.1,s.comp h.2 j.2⟩
  sep h j := Prod.ext (r.sep h.1 j.1) (s.sep h.2 j.2)

lemma oneFinite (M : MonCat.{0}) (h : Finite (M : Type)) : IsFiniteCategory (OneCat M) := by
  refine ⟨?_, fun X Y => h⟩
  change Finite (SingleObj (M : Type))
  infer_instance

lemma catProdFinite {C D : Cat.{0,0}} (hC : IsFiniteCategory C) (hD : IsFiniteCategory D) :
    IsFiniteCategory (Cat.of (C × D)) := by
  have := hC.1
  have := hD.1
  have h : Finite (C × D) := inferInstance
  refine ⟨h, ?_⟩
  intro X Y
  have := hC.2 X.1 Y.1
  have := hD.2 X.2 Y.2
  change Finite ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2))
  infer_instance

lemma oneGlobal {V : Set MonCat.{0}} {M : MonCat.{0}} (hm : M ∈ V) : OneCat M ∈ global V :=
  fun _ _ hs => hs ⟨M,hm,rfl⟩

lemma globalLab {V : Set MonCat.{0}} (hV : IsMonoidPseudovariety V) {C : Cat.{0,0}}
    (hc : C ∈ global V) : IsFiniteCategory C ∧ ∃ M ∈ V, Nonempty (Lab C M) := by
  let U : Set Cat.{0,0} := {C | IsFiniteCategory C ∧ ∃ M ∈ V, Nonempty (Lab C M)}
  have gen (M : MonCat.{0}) (hm : M ∈ V) : OneCat M ∈ U :=
    ⟨oneFinite M (hV.2.1 _ hm), M, hm, ⟨labOne M⟩⟩
  apply hc U
  · refine ⟨?_, fun _ h => h.1, ?_, ?_⟩
    · obtain ⟨M,hm⟩ := hV.1; exact ⟨_,gen M hm⟩
    · rintro C D ⟨_,M,hm,⟨r⟩⟩ hC hCD
      exact ⟨hC,M,hm,r.pull hCD⟩
    · rintro C D ⟨hc,M,hm,⟨r⟩⟩ ⟨hd,N,hn,⟨s⟩⟩
      exact ⟨catProdFinite hc hd,_,hV.2.2.2 _ _ hm hn,⟨labProd r s⟩⟩
  · rintro X ⟨M,hm,rfl⟩; exact gen M hm

lemma oneMonoidDiv {M N : MonCat.{0}} (h : MonoidDivides M N) : CategoryDivides (OneCat M) (OneCat N) := by
  obtain ⟨S,q,hq⟩ := h
  apply Lab.toDiv
  refine ⟨fun f a => ∃ x : S, (x : N) = a ∧ q x = (f : M), ?_, ?_, ?_, ?_⟩
  · intro X Y f; obtain ⟨x,hx⟩ := hq f; exact ⟨x,x,rfl,hx⟩
  · intro X; exact ⟨1,rfl,map_one q⟩
  · rintro X Y Z f g a b ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
    exact ⟨y*x,rfl,(q.map_mul y x).trans (congrArg₂ (· * ·) hy hx)⟩
  · rintro X Y f g a ⟨x,hx,xf⟩ ⟨y,hy,yg⟩
    have e : x = y := Subtype.ext (hx.trans hy.symm)
    exact xf.symm.trans (e ▸ yg)

lemma oneProdDiv (M N : MonCat.{0}) :
    CategoryDivides (OneCat (MonCat.of (M × N))) (Cat.of (OneCat M × OneCat N)) := by
  let j : OneCat (MonCat.of (M × N)) ⥤ Cat.of (OneCat M × OneCat N) := {
    obj := fun _ => (SingleObj.star (M : Type), SingleObj.star (N : Type))
    map := fun f => f
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }
  exact ⟨_,𝟭 _,j,Function.bijective_id,fun _ _ => Function.surjective_id,fun _ _ => Function.injective_id⟩

lemma monoDivTop {M N : MonCat.{0}} (f : N →* M) (h : Function.Surjective f) : MonoidDivides M N :=
  ⟨⊤, f.comp (⊤ : Submonoid N).subtype, fun x => by obtain ⟨y,rfl⟩ := h x; exact ⟨⟨y,trivial⟩,rfl⟩⟩

lemma monoPi {V : Set MonCat.{0}} (hV : IsMonoidPseudovariety V) (I : Type) [Finite I]
    (M : I → MonCat.{0}) (h : ∀ i, M i ∈ V) : MonCat.of (∀ i, M i) ∈ V := by
  classical
  revert M h
  apply Finite.induction_empty_option (P := fun I => ∀ (M : I → MonCat.{0}), (∀ i, M i ∈ V) → MonCat.of (∀ i, M i) ∈ V)
  · intro A B e ih M hm
    have hh := ih (M ∘ e) (fun i => hm (e i))
    have : Finite (∀ i : A, M (e i)) := hV.2.1 _ hh
    let eqv : (∀ i : A, M (e i)) ≃ (∀ i : B, M i) := Equiv.piCongrLeft (fun i : B => (M i : Type)) e
    have : Finite (∀ i : B, M i) := Finite.of_surjective _ eqv.surjective
    let q : (∀ i : A, M (e i)) →* (∀ i : B, M i) := {
      toFun := eqv
      map_one' := eqv.symm.injective (by simp [eqv]; rfl)
      map_mul' := fun x y => eqv.symm.injective (by funext i; simp [eqv, Pi.mul_apply]) }
    exact hV.2.2.1 _ _ hh inferInstance (monoDivTop q eqv.surjective)
  · intro M hm
    obtain ⟨B,hB⟩ := hV.1
    exact hV.2.2.1 _ B hB inferInstance (monoDivTop 1 (fun x => ⟨1,Subsingleton.elim _ _⟩))
  · intro A _ ih M hm
    have hh := ih (fun i => M (some i)) (fun i => hm (some i))
    have hi (i : Option A) : Finite (M i : Type) := hV.2.1 _ (hm i)
    let e : (∀ i : Option A, M i) ≃ (M none × (∀ i : A, M (some i))) := Equiv.piOptionEquivProd
    let q : (M none × (∀ i : A, M (some i))) →* (∀ i : Option A, M i) := {
      toFun := e.symm
      map_one' := by funext i; cases i <;> rfl
      map_mul' := by intro x y; funext i; cases i <;> rfl }
    exact hV.2.2.1 _ _ (hV.2.2.2 _ _ (hm none) hh) inferInstance (monoDivTop q e.symm.surjective)

def oneAction (M N : MonCat.{0}) (a : N →* Monoid.End M) : OneCat N ⥤ Cat.{0,0} where
  obj := fun _ => OneCat M
  map := fun f => (a f).toFunctor.toCatHom
  map_id := by intro X; change (a 1).toFunctor.toCatHom = _; rw [map_one]; rfl
  map_comp := by intro X Y Z f g; change N at f g; change (a (g*f)).toFunctor.toCatHom = _; rw [map_mul]; rfl

lemma grothMonoDiv {K M N : MonCat.{0}} (a : N →* Monoid.End M) (e : K ≃ M × N)
    (h1 : e 1 = (1,1)) (hm : ∀ x y : K, e (x*y) = ((e x).1 * a (e x).2 (e y).1,(e x).2*(e y).2)) :
    CategoryDivides (OneCat K) (Cat.of (Grothendieck (oneAction M N a))) := by
  let O : Grothendieck (oneAction M N a) := ⟨SingleObj.star (N : Type), SingleObj.star (M : Type)⟩
  let j : OneCat K ⥤ Cat.of (Grothendieck (oneAction M N a)) := {
    obj := fun _ => O
    map := fun k => ⟨(e k).2, (e k).1⟩
    map_id := by
      intro X
      apply Grothendieck.ext _ _ (congrArg Prod.snd h1)
      change (e 1).1 * (1 : M) = 1
      rw [mul_one, h1]
    map_comp := by
      intro X Y Z f g
      change K at f g
      apply Grothendieck.ext _ _ (congrArg Prod.snd (hm g f))
      change (e (g*f)).1 * (1 : M) = (e g).1 * (a (e g).2 (e f).1) * 1
      simp only [mul_one, hm] }
  refine ⟨OneCat K, 𝟭 _, j, Function.bijective_id, fun _ _ => Function.surjective_id, ?_⟩
  intro X Y f g he
  apply e.injective
  exact Prod.ext (congrArg (fun h : Grothendieck.Hom O O => (h.fiber : M)) he)
    (congrArg (fun h : Grothendieck.Hom O O => (h.base : N)) he)

lemma Lab.eqLabel {C : Cat.{0,0}} {M : MonCat.{0}} (r : Lab C M) {X Y : C} (h : X = Y) :
    r.rel (eqToHom h) 1 := by cases h; exact r.ident _

lemma Lab.mapCongr {C D : Cat.{0,0}} {M : MonCat.{0}} (r : Lab D M) {G H : C ⥤ D}
    (e : G = H) {X Y : C} (f : X ⟶ Y) {a : M} (h : r.rel (G.map f) a) : r.rel (H.map f) a := by
  cases e; exact h

def SD (M N : MonCat.{0}) (_a : N →* Monoid.End M) := M × N

instance (M N : MonCat.{0}) (a : N →* Monoid.End M) : Monoid (SD M N a) where
  one := (1,1)
  mul x y := (x.1 * a x.2 y.1, x.2 * y.2)
  one_mul x := by change (1 * a 1 x.1, 1*x.2) = x; cases x; simp
  mul_one x := by change (x.1 * a x.2 1, x.2*1) = x; cases x; simp
  mul_assoc x y z := by
    change ((x.1 * a x.2 y.1) * a (x.2*y.2) z.1, (x.2*y.2)*z.2) =
      (x.1 * a x.2 (y.1 * a y.2 z.1), x.2*(y.2*z.2))
    simp [mul_assoc]

lemma sdSpec (M N : MonCat.{0}) (a : N →* Monoid.End M) :
    IsMonoidSemidirectProduct (MonCat.of (SD M N a)) M N := ⟨a, Equiv.refl _, rfl, fun _ _ => rfl⟩

section Upper
variable {D : Cat.{0,0}} (F : D ⥤ Cat.{0,0}) {N : MonCat.{0}} (r : Lab D N)
variable {M : D → MonCat.{0}} (l : ∀ d, Lab (F.obj d) (M d))

abbrev Shift (N : MonCat.{0}) {D : Cat.{0,0}} (M : D → MonCat.{0}) :=
  MonCat.of (∀ d : D, N → M d)

def shiftAct (N : MonCat.{0}) {D : Cat.{0,0}} (M : D → MonCat.{0}) : N →* Monoid.End (Shift N M) where
  toFun n := { toFun := fun p d s => p d (s*n), map_one' := rfl, map_mul' := fun _ _ => rfl }
  map_one' := by ext p d s; change p d (s * 1) = p d s; rw [mul_one]
  map_mul' n m := by ext p d s; change p d (s * (n*m)) = p d (s*n*m); rw [mul_assoc]

-- A coordinate records a label for the fiber arrow transported along a suffix.
def groveRel {X Y : Grothendieck F} (f : X ⟶ Y) (p : SD (Shift N M) N (shiftAct N M)) : Prop :=
  r.rel f.base p.2 ∧ ∀ (z : D) (s : N) (h : Y.base ⟶ z), r.rel h s →
    (l z).rel ((F.map h).toFunctor.map f.fiber) (p.1 z s)

lemma groveTotal {X Y : Grothendieck F} (f : X ⟶ Y) : ∃ p, groveRel F r l f p := by
  classical
  obtain ⟨a,ha⟩ := r.total f.base
  let q (z : D) (s : N) : M z := if h : ∃ k : Y.base ⟶ z, r.rel k s then
    ((l z).total ((F.map h.choose).toFunctor.map f.fiber)).choose else 1
  refine ⟨(q,a), ha, ?_⟩
  intro z s k hk
  change (l z).rel ((F.map k).toFunctor.map f.fiber) (q z s)
  dsimp only [q]
  split
  · rename_i h
    have e := r.sep h.choose_spec hk
    rw [← e]
    exact ((l z).total ((F.map h.choose).toFunctor.map f.fiber)).choose_spec
  · rename_i hn
    exact (hn ⟨k,hk⟩).elim

lemma groveIdent (X : Grothendieck F) : groveRel F r l (𝟙 X) 1 := by
  refine ⟨r.ident _, ?_⟩
  intro z s h hh
  change (l z).rel ((F.map h).toFunctor.map (Grothendieck.id X).fiber) 1
  simp only [Grothendieck.id, eqToHom_map]
  exact (l z).eqLabel _

lemma groveComp {X Y Z : Grothendieck F} {f : X ⟶ Y} {g : Y ⟶ Z} {a b}
    (ha : groveRel F r l f a) (hb : groveRel F r l g b) : groveRel F r l (f ≫ g) (b*a) := by
  refine ⟨r.comp ha.1 hb.1, ?_⟩
  intro z s h hh
  have hf := ha.2 z (s*b.2) (g.base ≫ h) (r.comp hb.1 hh)
  have hg := hb.2 z s h hh
  have eh : (F.map (g.base ≫ h)).toFunctor = (F.map g.base).toFunctor ⋙ (F.map h).toFunctor := by
    rw [F.map_comp, Cat.Hom.comp_toFunctor]
  have hf' := (l z).mapCongr eh f.fiber hf
  have hc := (l z).comp hf' hg
  change (l z).rel ((F.map h).toFunctor.map (Grothendieck.comp f g).fiber) (b.1 z s * a.1 z (s*b.2))
  simp only [Grothendieck.comp, Functor.map_comp, eqToHom_map]
  simpa only [mul_one, Functor.comp_map] using (l z).comp ((l z).eqLabel _) hc

lemma groveSep {X Y : Grothendieck F} {f g : X ⟶ Y} {a}
    (ha : groveRel F r l f a) (hb : groveRel F r l g a) : f = g := by
  have e := r.sep ha.1 hb.1
  change Grothendieck.Hom X Y at f g
  cases f; cases g
  dsimp at e
  subst_vars
  have h := (l Y.base).sep (ha.2 Y.base 1 (𝟙 _) (r.ident _)) (hb.2 Y.base 1 (𝟙 _) (r.ident _))
  have ei : (F.map (𝟙 Y.base)).toFunctor = 𝟭 _ := by rw [F.map_id]; rfl
  have hinj : ∀ {A B : F.obj Y.base} (x y : A ⟶ B),
      (F.map (𝟙 Y.base)).toFunctor.map x = (F.map (𝟙 Y.base)).toFunctor.map y → x = y := by
    rw [ei]; exact fun _ _ h => h
  cases hinj _ _ h
  rfl

lemma groveFinite (hd : IsFiniteCategory D) (hf : ∀ d, IsFiniteCategory (F.obj d)) :
    IsFiniteCategory (Cat.of (Grothendieck F)) := by
  have := hd.1
  have (d : D) := (hf d).1
  refine ⟨Finite.of_injective (fun X : Grothendieck F => (⟨X.base,X.fiber⟩ : Σ d : D, F.obj d)) ?_, ?_⟩
  · rintro ⟨x,y⟩ ⟨z,w⟩ h
    cases h
    rfl
  · intro X Y
    have := hd.2 X.base Y.base
    have (g : X.base ⟶ Y.base) := (hf Y.base).2 ((F.map g).toFunctor.obj X.fiber) Y.fiber
    refine Finite.of_injective (fun g : X ⟶ Y => (⟨g.base,g.fiber⟩ : Σ b : X.base ⟶ Y.base, (F.map b).toFunctor.obj X.fiber ⟶ Y.fiber)) ?_
    intro x y h
    change Grothendieck.Hom X Y at x y
    cases x; cases y; cases h; rfl

lemma groveDiv (rb : Lab D N) (lf : ∀ d, Lab (F.obj d) (M d)) :
    CategoryDivides (Cat.of (Grothendieck F)) (OneCat (MonCat.of (SD (Shift N M) N (shiftAct N M)))) :=
  Lab.toDiv ⟨fun f a => groveRel F rb lf f a, fun f => groveTotal F rb lf f,
    groveIdent F rb lf, fun hf hg => groveComp F rb lf hf hg, fun hf hg => groveSep F rb lf hf hg⟩
end Upper
end OMA

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_202877.main := by
  classical
  intro V W hV hW
  apply Set.ext
  intro C
  constructor
  · intro hc U hU hu
    let P : Set MonCat.{0} := {K | Finite (K : Type) ∧ OneCat K ∈ U}
    have gen {K M N : MonCat.{0}} (hm : M ∈ V) (hn : N ∈ W)
        (hs : IsMonoidSemidirectProduct K M N) : K ∈ P := by
      obtain ⟨a,e,h1,hmul⟩ := hs
      have := hV.2.1 M hm
      have := hW.2.1 N hn
      have hk : Finite (K : Type) := Finite.of_injective _ e.injective
      have hg : Cat.of (Grothendieck (oneAction M N a)) ∈ U :=
        hu ⟨_,oneGlobal hn,oneAction M N a,fun _ => oneGlobal hm,rfl⟩
      exact ⟨hk,hU.2.2.1 _ _ hg (oneFinite K hk) (grothMonoDiv a e h1 hmul)⟩
    have hP : IsMonoidPseudovariety P := by
      refine ⟨?_, fun _ h => h.1, ?_, ?_⟩
      · obtain ⟨M,hm⟩ := hV.1
        obtain ⟨N,hn⟩ := hW.1
        exact ⟨_,gen hm hn (sdSpec M N 1)⟩
      · intro M N hn hm hd
        exact ⟨hm,hU.2.2.1 _ _ hn.2 (oneFinite M hm) (oneMonoidDiv hd)⟩
      · intro M N hm hn
        have := hm.1
        have := hn.1
        have hf : Finite (M × N) := inferInstance
        exact ⟨hf,hU.2.2.1 _ _ (hU.2.2.2 _ _ hm.2 hn.2) (oneFinite _ hf) (oneProdDiv M N)⟩
    apply hc U hU
    rintro X ⟨K,hK,rfl⟩
    exact (hK P hP (by rintro K ⟨M,hm,N,hn,hs⟩; exact gen hm hn hs)).2
  · intro hc U hU hu
    apply hc U hU
    rintro X ⟨D,hD,F,hF,rfl⟩
    obtain ⟨hd,N,hn,⟨r⟩⟩ := globalLab hW hD
    have hf (d : D) := globalLab hV (hF d)
    have hex (d : D) : ∃ M ∈ V, Nonempty (Lab (F.obj d) M) := (hf d).2
    choose M hm hl using hex
    let l (d : D) : Lab (F.obj d) (M d) := Classical.choice (hl d)
    have := hd.1
    have := hW.2.1 _ hn
    have hshift : Shift N M ∈ V := monoPi hV D _ (fun d => monoPi hV N (fun _ => M d) (fun _ => hm d))
    have hsd : MonCat.of (SD (Shift N M) N (shiftAct N M)) ∈ monoidStar V W :=
      fun _ _ hs => hs ⟨_,hshift,N,hn,sdSpec _ _ _⟩
    exact hU.2.2.1 _ _ (hu ⟨_,hsd,rfl⟩) (groveFinite F hd (fun d => (hf d).1)) (groveDiv F r l)