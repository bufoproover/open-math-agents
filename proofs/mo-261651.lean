import OMAStatements.S_mo_261651

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

namespace DiamondModel

abbrev D := Fin 2 × Fin 2

def P.{v,u} : Type u := let _ := ULift.{v} D; ULift.{u} D

universe v w u t

def val (x : P.{v,u}) : D := (show ULift.{u} D from x).down

def point (x : D) : P.{v,u} := ULift.up x

lemma val_inj {x y : P.{v,u}} (h : val x = val y) : x = y := congrArg point h

instance : Category.{v} P.{v,u} where
  Hom x y := ULift.{v} (PLift (val x ≤ val y))
  id _ := ⟨⟨le_rfl⟩⟩
  comp f g := ⟨⟨f.down.down.trans g.down.down⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance (x y : P.{v,u}) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton (ULift.{v} (PLift (val x ≤ val y))))

def arr {x y : P.{v,u}} (h : val x ≤ val y) : x ⟶ y := ⟨⟨h⟩⟩

lemma ord {x y : P.{v,u}} (f : x ⟶ y) : val x ≤ val y := f.down.down

instance : HasFiniteLimits P.{v,u} := by
  constructor
  intro J _ _
  constructor
  intro F
  refine ⟨⟨{
    cone := { pt := point (Finset.univ.inf (fun j => val (F.obj j)))
              π := { app := fun j => arr (Finset.inf_le (Finset.mem_univ j))
                     naturality := by intros; apply Subsingleton.elim } }
    isLimit := { lift := fun s => arr (Finset.le_inf (fun j _ => ord (s.π.app j)))
                 fac := by intros; apply Subsingleton.elim
                 uniq := by intros; apply Subsingleton.elim } }⟩⟩

instance : HasFiniteColimits P.{v,u} := by
  constructor
  intro J _ _
  constructor
  intro F
  refine ⟨⟨{
    cocone := { pt := point (Finset.univ.sup (fun j => val (F.obj j)))
                ι := { app := fun j => arr (Finset.le_sup (f := fun j => val (F.obj j)) (Finset.mem_univ j))
                       naturality := by intros; apply Subsingleton.elim } }
    isColimit := { desc := fun s => arr (Finset.sup_le (fun j _ => ord (s.ι.app j)))
                   fac := by intros; apply Subsingleton.elim
                   uniq := by intros; apply Subsingleton.elim } }⟩⟩

lemma thinRetracts (Q : MorphismProperty P.{v,u}) : Q.IsStableUnderRetracts := by
  constructor
  intro a b c d f g h hg
  have hac : a = c := val_inj (le_antisymm (ord h.i.left) (ord h.r.left))
  have hbd : b = d := val_inj (le_antisymm (ord h.i.right) (ord h.r.right))
  subst c d
  rwa [Subsingleton.elim f g]

structure Spec (K : Type*) where
  key : D → K
  cof : D → D → Prop
  refl : ∀ x, cof x x
  eq_of_triv : ∀ {x y}, x ≤ y → cof x y → key x = key y → x = y
  lift : ∀ {a b x y}, a ≤ x → b ≤ y → cof a b → key x = key y → b ≤ x
  factor : ∀ {x y}, x ≤ y → ∃ z, x ≤ z ∧ z ≤ y ∧ cof x z ∧ key z = key y

abbrev Spec.model (s : Spec K) : ModelCategory P.{v,u} where
  categoryWithFibrations := ⟨⊤⟩
  categoryWithCofibrations := ⟨fun x y _ => s.cof (val x) (val y)⟩
  categoryWithWeakEquivalences := ⟨fun x y _ => s.key (val x) = s.key (val y)⟩
  cm2 := {
    comp_mem := fun _ _ h k => Eq.trans h k
    of_postcomp := fun _ _ h k => Eq.trans k (Eq.symm h)
    of_precomp := fun _ _ h k => Eq.trans (Eq.symm h) k }
  cm3a := thinRetracts _
  cm3b := thinRetracts _
  cm3c := thinRetracts _
  cm4a := by
    intro a b x y i p hi hw hp
    have e : a = b := val_inj (s.eq_of_triv (ord i) hi.mem hw.mem)
    subst b
    refine ⟨fun {f} {g} sq => CommSq.HasLift.mk' ?_⟩
    exact { l := f, fac_left := Subsingleton.elim _ _, fac_right := Subsingleton.elim _ _ }
  cm4b := by
    intro a b x y i p hi hp hw
    refine ⟨fun {f} {g} sq => CommSq.HasLift.mk' ?_⟩
    exact { l := arr (s.lift (ord f) (ord g) hi.mem hw.mem)
            fac_left := Subsingleton.elim _ _
            fac_right := Subsingleton.elim _ _ }
  cm5a := by
    constructor
    intro x y f
    exact ⟨{ Z := x, i := 𝟙 x, p := f, fac := Subsingleton.elim _ _,
             hi := ⟨s.refl _, rfl⟩, hp := trivial }⟩
  cm5b := by
    constructor
    intro x y f
    obtain ⟨z, hx, hy, hc, hw⟩ := s.factor (ord f)
    exact ⟨{ Z := point z, i := arr hx, p := arr hy, fac := Subsingleton.elim _ _,
             hi := hc, hp := ⟨trivial, hw⟩ }⟩

def specA : Spec (Fin 2) where
  key := Prod.snd
  cof x y := x.1 = y.1
  refl _ := rfl
  eq_of_triv _ h k := Prod.ext h k
  lift ha hb hc hw := ⟨hc ▸ ha.1, hw ▸ hb.2⟩
  factor {x y} h := ⟨(x.1, y.2), ⟨le_rfl, h.2⟩, ⟨h.1, le_rfl⟩, rfl, rfl⟩

def bKey (x : D) : D := if x.2 = 0 then (0, 0) else x

lemma bKey_eq {x y : D} : bKey x = bKey y ↔ x = y ∨ (x.2 = 0 ∧ y.2 = 0) := by
  by_cases hx : x.2 = 0 <;> by_cases hy : y.2 = 0
  · simp [bKey, hx, hy]
  · have hxy : x ≠ y := fun h => hy (h ▸ hx)
    simp [bKey, hx, hy, hxy, Prod.ext_iff, Ne.symm hy]
  · have hxy : x ≠ y := fun h => hx (h.symm ▸ hy)
    simp [bKey, hx, hy, hxy, Prod.ext_iff]
  · simp [bKey, hx, hy]

def specB : Spec D where
  key := bKey
  cof x y := x.1 = y.1 ∨ y.2 ≠ 0
  refl _ := Or.inl rfl
  eq_of_triv _ h k := by
    rcases bKey_eq.mp k with e | ⟨hx, hy⟩
    · exact e
    · exact Prod.ext (h.resolve_right (not_not_intro hy)) (hx.trans hy.symm)
  lift ha hb hc hw := by
    rcases bKey_eq.mp hw with e | ⟨hx, hy⟩
    · exact e.symm ▸ hb
    · have hb0 := le_antisymm (hy ▸ hb.2) (Fin.zero_le _)
      have e := hc.resolve_right (not_not_intro hb0)
      exact ⟨e ▸ ha.1, by rw [hb0, hx]⟩
  factor {x y} h := by
    by_cases hy : y.2 = 0
    · have hx := le_antisymm (hy ▸ h.2) (Fin.zero_le _)
      exact ⟨x, le_rfl, h, Or.inl rfl, bKey_eq.mpr (Or.inr ⟨hx, hy⟩)⟩
    · exact ⟨y, h, le_rfl, Or.inr hy, rfl⟩

def F.{v₁,u₁,v₂,u₂} : P.{v₁,u₁} ⥤ P.{v₂,u₂} where
  obj x := point (val x)
  map f := ⟨⟨f.down.down⟩⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def adj : F.{v,u,w,t} ⊣ F.{w,t,v,u} where
  unit := { app := fun _ => arr le_rfl, naturality := by intros; apply Subsingleton.elim }
  counit := { app := fun _ => arr le_rfl, naturality := by intros; apply Subsingleton.elim }
  left_triangle_components _ := Subsingleton.elim _ _
  right_triangle_components _ := Subsingleton.elim _ _

lemma pushVal {a b c d : P.{v,u}} {f : b ⟶ a} {g : b ⟶ c} {i : a ⟶ d} {j : c ⟶ d}
    (h : IsPushout f g i j) : val d = val a ⊔ val c := by
  refine le_antisymm ?_ (sup_le (ord i) (ord j))
  exact ord (h.desc (W := point (val a ⊔ val c)) (arr le_sup_left) (arr le_sup_right)
    (Subsingleton.elim _ _))

lemma proper : @OMA.S_mo_261651.IsLeftProper P.{v,u} _ specA.model := by
  intro x y i hi
  constructor
  intro z d j k g h hg
  change (val x).2 = (val z).2 at hg
  change (val y).2 = (val d).2
  rw [pushVal h]
  change (val y).2 = (val y).2 ⊔ (val z).2
  rw [← hg, sup_eq_left.mpr (ord i).2]

abbrev aD : D := (1, 0)
abbrev bD : D := (0, 0)
abbrev cD : D := (0, 1)

lemma bad (f : (point bD : P.{v,u}) ⟶ point aD) (g : (point bD : P.{v,u}) ⟶ point cD) :
    ¬ @OMA.S_mo_261651.IsHomotopyPushout P.{v,u} _ specB.model _ _ _ f g := by
  intro h
  obtain ⟨a', b', c', f', g', pa, pb, pc, hcof, hf, hg, hpa, hpb, hpc, _, _, k, _, _, hk⟩ := h
  have eb : val b' = bD := le_antisymm (ord pb) bot_le
  have hcKey : bKey (val c') = bKey cD := hpc.mem
  have ec : val c' = cD := (bKey_eq.mp hcKey).resolve_right (by
    intro e
    exact (by decide : cD.2 ≠ 0) e.2)
  have ha0 : (val a').2 = 0 := le_antisymm (ord pa).2 (Fin.zero_le _)
  have hcfa : (val b').1 = (val a').1 ∨ (val a').2 ≠ 0 := hf.mem
  have ea : val a' = bD := Prod.ext (by
    rw [eb] at hcfa
    exact (hcfa.resolve_right (not_not_intro ha0)).symm) ha0
  have hkey : bKey (val (pushout f' g')) = bKey (val (pushout f g)) := hk.mem
  rw [pushVal (IsPushout.of_hasPushout f' g'), pushVal (IsPushout.of_hasPushout f g), ea, ec] at hkey
  exact (by decide : bKey (bD ⊔ cD) ≠ bKey (aD ⊔ cD)) hkey

end DiamondModel

open DiamondModel in
theorem OMA.solution : type_of% @OMA.S_mo_261651.main := by
  intro h
  have e := @h P P inferInstance inferInstance specA.model specB.model F F adj
  have hc := e (by intro x y f hf; exact Or.inl hf) (by
    intro x y f hf
    change (val x).1 = (val y).1 ∧ (val x).2 = (val y).2 at hf
    exact ⟨Or.inl hf.1, congrArg bKey (Prod.ext hf.1 hf.2)⟩) proper
    (point aD) (point bD) (point cD) (by exact ⟨⟨by decide⟩⟩) (by exact ⟨⟨by decide⟩⟩)
    (by exact @Cofibration.mk _ _ _ _ _ (specA.model.categoryWithCofibrations) rfl)
  exact bad _ _ hc
