import OMAStatements.S_mo_303854

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.SmallObject HomotopicalAlgebra

namespace OMA.GraphExample

open WalkingParallelPair WalkingParallelPairHom

abbrev Gr := WalkingParallelPair ⥤ Type
abbrev E (X : Gr) := X.obj zero
abbrev Vt (X : Gr) := X.obj one
abbrev src (X : Gr) : E X → Vt X := X.map left
abbrev tgt (X : Gr) : E X → Vt X := X.map right

def graph {A B : Type} (s t : A → B) : Gr := parallelPair (↾s) (↾t)

def gh {X Y : Gr} (e : E X → E Y) (v : Vt X → Vt Y)
    (hs : ∀ a, v (src X a) = src Y (e a))
    (ht : ∀ a, v (tgt X a) = tgt Y (e a)) : X ⟶ Y :=
  parallelPairHomMk (↾e) (↾v) (by ext a; exact hs a) (by ext a; exact ht a)

theorem gext {X Y : Gr} (f g : X ⟶ Y)
    (he : ∀ a, f.app zero a = g.app zero a) (hv : ∀ a, f.app one a = g.app one a) : f = g := by
  apply NatTrans.ext
  funext j
  cases j
  · apply ConcreteCategory.hom_injective
    exact TypeCat.Fun.ext (funext he)
  · apply ConcreteCategory.hom_injective
    exact TypeCat.Fun.ext (funext hv)

theorem src_n {X Y : Gr} (f : X ⟶ Y) (a : E X) :
    f.app one (src X a) = src Y (f.app zero a) :=
  congrArg (fun k : E X ⟶ Vt Y => k a) (f.naturality left)

theorem tgt_n {X Y : Gr} (f : X ⟶ Y) (a : E X) :
    f.app one (tgt X a) = tgt Y (f.app zero a) :=
  congrArg (fun k : E X ⟶ Vt Y => k a) (f.naturality right)

def emptyGraph : Gr := graph (id : Empty → Empty) id
def vertex : Gr := graph (fun x : Empty => x.elim : Empty → Unit) (fun x => x.elim)
def loop : Gr := graph (id : Unit → Unit) id
def twoLoops : Gr := graph (id : Bool → Bool) id

def fromEmpty (X : Gr) : emptyGraph ⟶ X :=
  gh (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim)

theorem empty_ext {X : Gr} (f g : emptyGraph ⟶ X) : f = g :=
  gext f g (fun x => x.elim) (fun x => x.elim)

def vhom {X : Gr} (v : Vt X) : vertex ⟶ X := gh (fun x => x.elim) (fun _ => v)
  (fun x => x.elim) (fun x => x.elim)

def lhom {X : Gr} (e : E X) (h : src X e = tgt X e) : loop ⟶ X :=
  gh (fun _ => e) (fun _ => src X e) (fun _ => rfl) (fun _ => h)

theorem loop_eq {X : Gr} (f : loop ⟶ X) :
    src X (f.app zero ()) = tgt X (f.app zero ()) :=
  (src_n f ()).symm.trans (tgt_n f ())

theorem lext {X : Gr} (f g : loop ⟶ X) (h : f.app zero () = g.app zero ()) : f = g :=
  gext f g (fun ⟨⟩ => h) (fun ⟨⟩ => (src_n f ()).trans ((congrArg (src X) h).trans (src_n g ()).symm))

theorem vext {X : Gr} (f g : vertex ⟶ X) (h : f.app one () = g.app one ()) : f = g :=
  gext f g (fun x => x.elim) (fun ⟨⟩ => h)

theorem hasLoop_iff (X : Gr) : Nonempty (loop ⟶ X) ↔ ∃ e : E X, src X e = tgt X e :=
  ⟨fun ⟨f⟩ => ⟨_, loop_eq f⟩, fun ⟨e,h⟩ => ⟨lhom e h⟩⟩

def iv : emptyGraph ⟶ vertex := fromEmpty _
def il : emptyGraph ⟶ loop := fromEmpty _
def jl (b : Bool) : loop ⟶ twoLoops := gh (fun _ => b) (fun _ => b) (fun _ => rfl) (fun _ => rfl)

def mix {X : Gr} (f g : loop ⟶ X) : twoLoops ⟶ X :=
  gh (fun (b : Bool) => Bool.rec (f.app zero ()) (g.app zero ()) b)
     (fun (b : Bool) => Bool.rec (f.app one ()) (g.app one ()) b)
     (fun (b : Bool) => by cases b; exact src_n f (); exact src_n g ())
     (fun (b : Bool) => by cases b; exact tgt_n f (); exact tgt_n g ())

def ifam (b : Bool) : emptyGraph ⟶ if b then loop else vertex := by
  cases b
  · exact iv
  · exact il
def jfam (b : Bool) : (if b then loop else emptyGraph) ⟶ if b then twoLoops else vertex := by
  cases b
  · exact iv
  · exact jl false
def I : MorphismProperty Gr := ofHoms ifam
def J : MorphismProperty Gr := ofHoms jfam

instance : I.IsSmall.{0} := inferInstanceAs (ofHoms ifam).IsSmall
instance : J.IsSmall.{0} := inferInstanceAs (ofHoms jfam).IsSmall

lemma pres_initial {K : Type} [SmallCategory K] [IsFiltered K] (D : K ⥤ Gr) :
    PreservesColimit D (coyoneda.obj (Opposite.op emptyGraph)) where
  preserves {c} _ := ⟨by
    apply Types.FilteredColimit.isColimitOf'
    · intro x
      obtain ⟨j⟩ := IsFiltered.nonempty (C := K)
      exact ⟨j, fromEmpty _, empty_ext _ _⟩
    · intro j x y _
      exact ⟨j, 𝟙 j, empty_ext _ _⟩⟩

lemma pres_loop {K : Type} [SmallCategory K] [IsFiltered K] (D : K ⥤ Gr) :
    PreservesColimit D (coyoneda.obj (Opposite.op loop)) where
  preserves {c} hc := ⟨by
    have he := isColimitOfPreserves ((evaluation WalkingParallelPair Type).obj zero) hc
    have hv := isColimitOfPreserves ((evaluation WalkingParallelPair Type).obj one) hc
    apply Types.FilteredColimit.isColimitOf'
    · intro (x : loop ⟶ c.pt)
      obtain ⟨i, a, ha⟩ := Types.jointly_surjective_of_isColimit he (x.app zero ())
      change (c.ι.app i).app zero a = x.app zero () at ha
      have huv : (c.ι.app i).app one (src (D.obj i) a) = (c.ι.app i).app one (tgt (D.obj i) a) := by
        rw [src_n, tgt_n, ha]
        exact loop_eq x
      obtain ⟨j, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff' hv _ _).mp huv
      change (D.map u).app one (src (D.obj i) a) = (D.map u).app one (tgt (D.obj i) a) at hu
      rw [src_n, tgt_n] at hu
      refine ⟨j, lhom _ hu, ?_⟩
      change x = lhom _ hu ≫ c.ι.app j
      apply lext
      change x.app zero () = (c.ι.app j).app zero ((D.map u).app zero a)
      rw [← ha]
      exact (congrArg (fun m : D.obj i ⟶ c.pt => m.app zero a) (c.w u)).symm
    · intro i (x : loop ⟶ D.obj i) (y : loop ⟶ D.obj i) h
      change x ≫ c.ι.app i = y ≫ c.ι.app i at h
      have hxy : (c.ι.app i).app zero (x.app zero ()) = (c.ι.app i).app zero (y.app zero ()) :=
        congrArg (fun m : loop ⟶ c.pt => m.app zero ()) h
      obtain ⟨j, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff' he _ _).mp hxy
      exact ⟨j, u, lext _ _ hu⟩⟩

open Cardinal in
lemma small_arg (P : MorphismProperty Gr) [P.IsSmall.{0}]
    (h : ∀ {A B : Gr} (f : A ⟶ B), P f → A = emptyGraph ∨ A = loop) :
    P.HasSmallObjectArgument.{0} := by
  have : Fact (ℵ₀ : Cardinal.{0}).IsRegular := ⟨isRegular_aleph0⟩
  letI : OrderBot (ℵ₀ : Cardinal.{0}).ord.ToType := orderBotAleph0OrdToType
  refine ⟨⟨ℵ₀, inferInstance, inferInstance, ?_⟩⟩
  refine { preservesColimit := ?_ }
  intro A B X Y i hi f hf
  rcases h i hi with rfl | rfl
  · exact pres_initial _
  · exact pres_loop _

instance : I.HasSmallObjectArgument.{0} := small_arg I (by
  rintro _ _ _ ⟨b⟩
  exact Or.inl rfl)
instance : J.HasSmallObjectArgument.{0} := small_arg J (by
  rintro _ _ _ ⟨b⟩
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl)

theorem rlp_initial {B X Y : Gr} (p : X ⟶ Y) (i : emptyGraph ⟶ B) :
    HasLiftingProperty i p ↔ Function.Surjective (fun x : B ⟶ X => x ≫ p) := by
  constructor
  · intro hp g
    let sq : CommSq (fromEmpty X) i p g := ⟨empty_ext _ _⟩
    exact ⟨sq.lift, sq.fac_right⟩
  · intro hp
    constructor
    intro f g sq
    obtain ⟨l, hl⟩ := hp g
    exact ⟨⟨l, empty_ext _ _, hl⟩⟩

theorem rlp_mix {X Y : Gr} (p : X ⟶ Y) :
    HasLiftingProperty (jl false) p ↔
      (Nonempty (loop ⟶ X) → Function.Surjective (fun x : loop ⟶ X => x ≫ p)) := by
  constructor
  · rintro hp ⟨f⟩ g
    let sq : CommSq f (jl false) p (mix (f ≫ p) g) := ⟨by apply lext; rfl⟩
    refine ⟨jl true ≫ sq.lift, ?_⟩
    change (jl true ≫ sq.lift) ≫ p = g
    rw [Category.assoc, sq.fac_right]
    apply lext
    rfl
  · intro hp
    constructor
    intro f g sq
    obtain ⟨l, hl⟩ := hp ⟨f⟩ (jl true ≫ g)
    refine ⟨⟨mix f l, lext _ _ rfl, ?_⟩⟩
    apply gext
    · intro b
      cases b
      · exact congrArg (fun k : loop ⟶ Y => k.app zero ()) sq.w
      · exact congrArg (fun k : loop ⟶ Y => k.app zero ()) hl
    · intro b
      cases b
      · exact congrArg (fun k : loop ⟶ Y => k.app one ()) sq.w
      · exact congrArg (fun k : loop ⟶ Y => k.app one ()) hl

theorem i_iff {X Y : Gr} (p : X ⟶ Y) : I.rlp p ↔
    Function.Surjective (fun x : vertex ⟶ X => x ≫ p) ∧
    Function.Surjective (fun x : loop ⟶ X => x ≫ p) := by
  constructor
  · intro h
    exact ⟨(rlp_initial p iv).1 (h iv ⟨false⟩), (rlp_initial p il).1 (h il ⟨true⟩)⟩
  · rintro ⟨hv, hl⟩ _ _ _ ⟨b⟩
    cases b
    · exact (rlp_initial p iv).2 hv
    · exact (rlp_initial p il).2 hl

theorem j_iff {X Y : Gr} (p : X ⟶ Y) : J.rlp p ↔
    Function.Surjective (fun x : vertex ⟶ X => x ≫ p) ∧
    (Nonempty (loop ⟶ X) → Function.Surjective (fun x : loop ⟶ X => x ≫ p)) := by
  constructor
  · intro h
    exact ⟨(rlp_initial p iv).1 (h iv ⟨false⟩), (rlp_mix p).1 (h (jl false) ⟨true⟩)⟩
  · rintro ⟨hv, hl⟩ _ _ _ ⟨b⟩
    cases b
    · exact (rlp_initial p iv).2 hv
    · exact (rlp_mix p).2 hl

def W : MorphismProperty Gr := fun X Y _ => Nonempty (loop ⟶ X) ↔ Nonempty (loop ⟶ Y)

instance : W.HasTwoOutOfThreeProperty where
  comp_mem _ _ h k := h.trans k
  of_postcomp _ _ h k := k.trans h.symm
  of_precomp _ _ h k := h.symm.trans k

theorem trivialFib : J.rlp ⊓ W = I.rlp := by
  ext X Y p
  change (J.rlp p ∧ W p) ↔ I.rlp p
  rw [i_iff, j_iff]
  constructor
  · rintro ⟨⟨hv,hl⟩,hw⟩
    exact ⟨hv, fun g => hl (hw.mpr ⟨g⟩) g⟩
  · rintro ⟨hv, hl⟩
    exact ⟨⟨hv, fun _ => hl⟩, ⟨fun ⟨f⟩ => ⟨f ≫ p⟩, fun ⟨g⟩ => (hl g).elim fun f _ => ⟨f⟩⟩⟩

theorem j_llp_weak {X Y : Gr} {f : X ⟶ Y} (hf : J.rlp.llp f) : W f := by
  refine ⟨fun ⟨g⟩ => ⟨g ≫ f⟩, ?_⟩
  intro hy
  by_contra hx
  let Z := graph (fun a : E X => some (src X a)) (fun a => some (tgt X a))
  let a : X ⟶ Z := gh id some (fun _ => rfl) (fun _ => rfl)
  let p : Z ⟶ loop := gh (fun _ => ()) (fun _ => ()) (fun _ => rfl) (fun _ => rfl)
  let b : Y ⟶ loop := gh (fun _ => ()) (fun _ => ()) (fun _ => rfl) (fun _ => rfl)
  have hz : ¬ Nonempty (loop ⟶ Z) := by
    rw [hasLoop_iff] at hx ⊢
    rintro ⟨e, he⟩
    exact hx ⟨e, Option.some.inj he⟩
  have hp : J.rlp p := (j_iff p).2 ⟨fun g => ⟨vhom none, vext _ _ (Subsingleton.elim (α := Unit) _ _)⟩,
    fun h => (hz h).elim⟩
  have := hf p hp
  let sq : CommSq a f p b := ⟨gext _ _ (fun _ => rfl) (fun _ => rfl)⟩
  exact hz (hy.elim fun g => ⟨g ≫ sq.lift⟩)

theorem trivialCof : I.rlp.llp ⊓ W = J.rlp.llp := by
  apply le_antisymm
  · intro X Y f hf
    have h := factorizationData J.rlp.llp J.rlp f
    have hw : W h.p := W.of_precomp h.i h.p (j_llp_weak h.hi) (by rw [h.fac]; exact hf.2)
    have hp : I.rlp h.p := by rw [← trivialFib]; exact ⟨h.hp, hw⟩
    have := hf.1 h.p hp
    exact of_retract (RetractArrow.ofLeftLiftingProperty h.fac) h.hi
  · intro X Y f hf
    refine ⟨fun A B p hp => hf p ?_, j_llp_weak hf⟩
    rw [← trivialFib] at hp
    exact hp.1

instance : CategoryWithWeakEquivalences Gr := ⟨W⟩
instance : CategoryWithFibrations Gr := ⟨J.rlp⟩
instance : CategoryWithCofibrations Gr := ⟨I.rlp.llp⟩

theorem generatedWfs (P : MorphismProperty Gr) [P.HasSmallObjectArgument.{0}] :
    P.rlp.llp.IsWeakFactorizationSystem P.rlp where
  rlp := rlp_llp_rlp P
  llp := rfl

instance : ModelCategory Gr := by
  haveI : (weakEquivalences Gr).HasTwoOutOfThreeProperty := inferInstanceAs W.HasTwoOutOfThreeProperty
  haveI : (cofibrations Gr).IsWeakFactorizationSystem (trivialFibrations Gr) := by
    change I.rlp.llp.IsWeakFactorizationSystem (J.rlp ⊓ W)
    rw [trivialFib]
    exact generatedWfs I
  haveI : (trivialCofibrations Gr).IsWeakFactorizationSystem (fibrations Gr) := by
    change (I.rlp.llp ⊓ W).IsWeakFactorizationSystem J.rlp
    rw [trivialCof]
    exact generatedWfs J
  exact ModelCategory.mk' Gr

open Opposite

abbrev D0 := SimplexCategory.mk 0
abbrev D1 := SimplexCategory.mk 1

def edge : Gr := graph (fun _ : Unit => false) (fun _ => true)

def endpt (n : SimplexCategory) (b : Bool) : n ⟶ D1 :=
  SimplexCategory.const n D1 (if b then 1 else 0)

lemma endpt_inj (n : SimplexCategory) : Function.Injective (endpt n) := by
  intro a b h
  have hh := SimplexCategory.congr_toOrderHom_apply h 0
  cases a <;> cases b <;> first | rfl | exact False.elim ((by decide : (0 : Fin 2) ≠ 1) hh) | exact False.elim ((by decide : (1 : Fin 2) ≠ 0) hh)

def enlarged (n : SimplexCategory) : Gr := graph (fun _ : Unit => endpt n false) (fun _ => endpt n true)

def F : SimplicialObject Gr := (Functor.const _).obj edge

def G : SimplicialObject Gr where
  obj n := enlarged n.unop
  map f := gh id (fun g => f.unop ≫ g) (fun _ => rfl) (fun _ => rfl)
  map_id n := by
    apply gext
    · intro a; rfl
    · intro (a : n.unop ⟶ D1)
      change 𝟙 n.unop ≫ a = a
      simp
  map_comp {n m k} f g := by
    apply gext
    · intro a; rfl
    · intro (a : n.unop ⟶ D1)
      change (g.unop ≫ f.unop) ≫ a = g.unop ≫ f.unop ≫ a
      exact Category.assoc _ _ _

def ν : F ⟶ G where
  app n := gh id (endpt n.unop) (fun _ => rfl) (fun _ => rfl)
  naturality := by
    intro n m f
    apply gext
    · intro a; rfl
    · intro (b : Bool); rfl

theorem edge_has_no_loop : ¬ Nonempty (loop ⟶ edge) := by
  rw [hasLoop_iff]
  rintro ⟨e, h⟩
  exact Bool.false_ne_true h

theorem obj_has_no_loop (n : SimplexCategoryᵒᵖ) : ¬ Nonempty (loop ⟶ G.obj n) := by
  rw [hasLoop_iff]
  rintro ⟨e, h⟩
  exact Bool.false_ne_true (endpt_inj _ h)

lemma level_cof (n : SimplexCategoryᵒᵖ) : I.rlp.llp (ν.app n) := by
  classical
  intro X Y p hp
  constructor
  intro a b sq
  have surj : Function.Surjective (fun x : Vt X => p.app one x) := by
    intro y
    obtain ⟨l, hl⟩ := (i_iff p).1 hp |>.1 (vhom y)
    exact ⟨l.app one (), congrArg (fun k : vertex ⟶ Y => k.app one ()) hl⟩
  let lv : Vt (G.obj n) → Vt X := fun v =>
    if h : ∃ i : Bool, endpt n.unop i = v then a.app one h.choose
    else (surj (b.app one v)).choose
  have hleft (i : Bool) : lv (endpt n.unop i) = a.app one i := by
    have h : ∃ j : Bool, endpt n.unop j = endpt n.unop i := ⟨i, rfl⟩
    dsimp only [lv]
    rw [dif_pos h, endpt_inj _ h.choose_spec]
  have hright (v : Vt (G.obj n)) : p.app one (lv v) = b.app one v := by
    by_cases h : ∃ i : Bool, endpt n.unop i = v
    · obtain ⟨i, hi⟩ := h
      change endpt n.unop i = v at hi
      rw [← hi, hleft]
      exact congrArg (fun k : F.obj n ⟶ Y => k.app one i) sq.w
    · dsimp only [lv]
      rw [dif_neg h]
      exact (surj (b.app one v)).choose_spec
  let l : G.obj n ⟶ X := gh (fun e => a.app zero e) lv
    (fun e => (hleft false).trans (src_n a e)) (fun e => (hleft true).trans (tgt_n a e))
  refine ⟨⟨l, gext _ _ (fun _ => rfl) hleft, gext _ _ ?_ hright⟩⟩
  intro e
  exact congrArg (fun k : F.obj n ⟶ Y => k.app zero e) sq.w

theorem level_trivial (n : SimplexCategoryᵒᵖ) : Cofibration (ν.app n) ∧ WeakEquivalence (ν.app n) :=
  ⟨(cofibration_iff _).2 (level_cof n), (weakEquivalence_iff _).2
    ⟨fun h => (edge_has_no_loop h).elim, fun h => (obj_has_no_loop n h).elim⟩⟩

theorem colim_no_loop (cF : Cocone F) (hF : IsColimit cF) : ¬ Nonempty (loop ⟶ cF.pt) := by
  let c : Cocone F := ⟨edge, 𝟙 _⟩
  rintro ⟨f⟩
  exact edge_has_no_loop ⟨f ≫ hF.desc c⟩

theorem colim_loop (cG : Cocone G) : Nonempty (loop ⟶ cG.pt) := by
  let i := cG.ι.app (op D0)
  let j := cG.ι.app (op D1)
  have h (b : Bool) : i.app one (endpt D0 b) = j.app one (𝟙 D1) := by
    have w := cG.w (endpt D0 b).op
    have hw := congrArg (fun k : G.obj (op D1) ⟶ cG.pt => k.app one (𝟙 D1)) w
    change i.app one (endpt D0 b ≫ 𝟙 D1) = j.app one (𝟙 D1) at hw
    simpa only [Category.comp_id] using hw
  exact ⟨lhom (i.app zero ()) ((src_n i ()).symm.trans (((h false).trans (h true).symm).trans (tgt_n i ())))⟩

end OMA.GraphExample

open OMA.GraphExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303854.main) := by
  intro h
  have hh := h Gr F G ν level_trivial (colimit.cocone F) (colimit.cocone G)
    (colimit.isColimit F) (colimit.isColimit G)
  have hw := (weakEquivalence_iff _).1 hh
  change (Nonempty (loop ⟶ (colimit.cocone F).pt) ↔
    Nonempty (loop ⟶ (colimit.cocone G).pt)) at hw
  exact colim_no_loop _ (colimit.isColimit F) (hw.mpr (colim_loop _))
