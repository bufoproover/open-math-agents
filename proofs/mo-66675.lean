import OMAStatements.S_mo_66675

open CategoryTheory Limits MonoidalCategory

namespace WeakInv

inductive Shape where
  | unit
  | ints
  | fork
  | prod (X Y : Shape)

abbrev El : Shape → Type
  | .unit => Unit
  | .ints => ℤ
  | .fork => Option Bool
  | .prod X Y => El X × El Y

abbrev R : (X : Shape) → El X → El X → Prop
  | .unit, _, _ => True
  | .ints, x, y => (x : ℤ) ≤ (y : ℤ)
  | .fork, x, y => x = none ∨ x = y
  | .prod X Y, x, y => R X x.1 y.1 ∧ R Y x.2 y.2

lemma antiR (X : Shape) {x y : El X} (h : R X x y) (k : R X y x) : x = y := by
  induction X with
  | unit => exact Subsingleton.elim _ _
  | ints => exact le_antisymm h k
  | fork =>
    rcases h with h | h
    · rcases k with k | k
      · exact h.trans k.symm
      · exact k.symm
    · exact h
  | prod X Y ihX ihY => exact Prod.ext (ihX h.1 k.1) (ihY h.2 k.2)

structure Obj (ord : Bool) : Type 1 where
  code : Shape

structure Arr {ord : Bool} (X Y : Obj ord) where
  fn : El X.code → El Y.code
  mono : ord = true → ∀ {a b}, R X.code a b → R Y.code (fn a) (fn b)

lemma arr_ext {ord : Bool} {X Y : Obj ord} {f g : Arr X Y}
    (h : ∀ a, f.fn a = g.fn a) : f = g := by
  cases f
  cases g
  congr
  exact funext h

instance cat (ord : Bool) : LargeCategory (Obj ord) where
  Hom := Arr
  id _ := ⟨id, fun _ {_ _} h => h⟩
  comp f g := ⟨g.fn ∘ f.fn, fun ho {_ _} h => g.mono ho (f.mono ho h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev proj1 {ord : Bool} (X Y : Obj ord) : (⟨.prod X.code Y.code⟩ : Obj ord) ⟶ X :=
  ⟨Prod.fst, fun _ {_ _} h => h.1⟩

abbrev proj2 {ord : Bool} (X Y : Obj ord) : (⟨.prod X.code Y.code⟩ : Obj ord) ⟶ Y :=
  ⟨Prod.snd, fun _ {_ _} h => h.2⟩

abbrev pairing {ord : Bool} {X Y Z : Obj ord} (f : Z ⟶ X) (g : Z ⟶ Y) :
    Z ⟶ (⟨.prod X.code Y.code⟩ : Obj ord) :=
  ⟨fun x => (f.fn x, g.fn x), fun ho {_ _} h => ⟨f.mono ho h, g.mono ho h⟩⟩

abbrev bin {ord : Bool} (X Y : Obj ord) : BinaryFan X Y :=
  BinaryFan.mk (proj1 X Y) (proj2 X Y)

def binLimit {ord : Bool} (X Y : Obj ord) : IsLimit (bin X Y) :=
  BinaryFan.isLimitMk (fun s => pairing s.fst s.snd) (fun _ => rfl) (fun _ => rfl)
    (by
      intro s m h₁ h₂
      apply arr_ext
      intro a
      exact Prod.ext (congrArg (fun f => Arr.fn f a) h₁) (congrArg (fun f => Arr.fn f a) h₂))

abbrev unitObj (ord : Bool) : Obj ord := ⟨.unit⟩

abbrev toUnitArr {ord : Bool} (X : Obj ord) : X ⟶ unitObj ord :=
  ⟨fun _ => (), fun _ {_ _} _ => trivial⟩

def termLimit (ord : Bool) : IsTerminal (unitObj ord) :=
  IsTerminal.ofUniqueHom toUnitArr (fun _ _ => arr_ext (fun _ => Subsingleton.elim _ _))

instance cart (ord : Bool) : CartesianMonoidalCategory (Obj ord) :=
  CartesianMonoidalCategory.ofChosenFiniteProducts ⟨_, termLimit ord⟩
    (fun X Y => ⟨bin X Y, binLimit X Y⟩)

def S : Obj true ⥤ Obj false where
  obj X := ⟨X.code⟩
  map f := ⟨f.fn, by simp⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : S.Faithful where
  map_injective h := by
    have hh := congrArg Arr.fn h
    exact arr_ext (fun a => congrFun hh a)

instance : PreservesFiniteProducts S := by
  letI : PreservesLimitsOfShape (Discrete WalkingPair) S := ⟨fun {K} => by
    letI : PreservesLimit (pair (K.obj ⟨.left⟩) (K.obj ⟨.right⟩)) S :=
      preservesLimit_of_preserves_limit_cone (binLimit _ _)
        ((isLimitMapConeBinaryFanEquiv S (proj1 _ _) (proj2 _ _)).symm (binLimit _ _))
    exact preservesLimit_of_iso_diagram S (diagramIsoPair K).symm⟩
  letI : PreservesLimit (Functor.empty (Obj true)) S :=
    preservesLimit_of_preserves_limit_cone (termLimit true)
      ((isLimitMapConeEmptyConeEquiv S (unitObj true)).symm (termLimit false))
  letI := preservesLimitsOfShape_pempty_of_preservesTerminal S
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _

abbrev Z : Obj true := ⟨.ints⟩
abbrev V : Obj true := ⟨.fork⟩

abbrev addHom : (Z ⊗ Z) ⟶ Z :=
  ⟨fun p => (p.1 : ℤ) + p.2, fun _ {_ _} h => add_le_add h.1 h.2⟩

abbrev zeroHom : (𝟙_ (Obj true)) ⟶ Z :=
  ⟨fun _ => (0 : ℤ), fun _ {_ _} _ => le_rfl⟩

instance : MonObj Z where
  one := zeroHom
  mul := addHom
  one_mul := by
    apply arr_ext
    intro x
    exact zero_add x.2
  mul_one := by
    apply arr_ext
    intro x
    exact add_zero x.1
  mul_assoc := by
    apply arr_ext
    intro x
    exact add_assoc x.1.1 x.1.2 x.2

open OMA.S_mo_66675 CartesianMonoidalCategory

lemma inverse_iff (j : S.obj Z ⟶ S.obj Z) :
    (letI : S.Monoidal := Functor.Monoidal.ofChosenFiniteProducts S
     letI : MonObj (S.obj Z) := S.monObjObj Z
     IsGroupInverse (S.obj Z) j) ↔ ∀ x : ℤ, (j.fn x : ℤ) = -x := by
  letI : S.Monoidal := Functor.Monoidal.ofChosenFiniteProducts S
  letI : MonObj (S.obj Z) := S.monObjObj Z
  change IsGroupInverse (S.obj Z) j ↔ _
  have hm : Functor.LaxMonoidal.μ S Z Z = 𝟙 (S.obj (Z ⊗ Z)) := by
    apply arr_ext
    intro p
    apply Prod.ext
    · exact congrArg (fun f => Arr.fn f p) (Functor.Monoidal.μ_fst S Z Z)
    · exact congrArg (fun f => Arr.fn f p) (Functor.Monoidal.μ_snd S Z Z)
  have hadd : MonObj.mul (X := S.obj Z) = S.map addHom := by
    change Functor.LaxMonoidal.μ S Z Z ≫ S.map addHom = S.map addHom
    rw [hm]
    rfl
  unfold IsGroupInverse
  rw [hadd]
  constructor
  · intro h x
    have hx := congrArg (fun f : S.obj Z ⟶ S.obj Z => Arr.fn f x) h.1
    change Int.add (j.fn x) x = (0 : ℤ) at hx
    exact eq_neg_of_add_eq_zero_left hx
  · intro h
    constructor <;> apply arr_ext <;> intro x <;> change ℤ at x
    · exact (congrArg (fun a : ℤ => a + x) (h x)).trans (neg_add_cancel x)
    · exact (congrArg (fun a : ℤ => x + a) (h x)).trans (add_neg_cancel x)

lemma virtualG : IsDVirtualGroupObject S Z := by
  unfold IsDVirtualGroupObject
  refine ⟨⟨fun x : ℤ => -x, by simp⟩, ?_⟩
  exact (inverse_iff _).2 (fun _ => rfl)

abbrev point (X : Shape) : El X :=
  match X with
  | .unit => ()
  | .ints => 0
  | .fork => none
  | .prod X Y => (point X, point Y)

lemma bottom_or_inf (X : Shape) :
    (∃ b : El X, ∀ x, R X b x) ∨ ∃ f : ℤ → El X, Function.Injective f := by
  induction X with
  | unit => exact Or.inl ⟨(), fun _ => trivial⟩
  | ints => exact Or.inr ⟨id, Function.injective_id⟩
  | fork => exact Or.inl ⟨none, fun _ => Or.inl rfl⟩
  | prod X Y ihX ihY =>
    rcases ihX with ⟨a, ha⟩ | ⟨f, hf⟩
    · rcases ihY with ⟨b, hb⟩ | ⟨g, hg⟩
      · exact Or.inl ⟨(a,b), fun x => ⟨ha x.1, hb x.2⟩⟩
      · exact Or.inr ⟨fun n => (a, g n), fun _ _ h => hg (congrArg Prod.snd h)⟩
    · exact Or.inr ⟨fun n => (f n, point Y), fun _ _ h => hf (congrArg Prod.fst h)⟩

section Transport

variable {F : Obj true ⥤ Obj true} (e : (F ⋙ S) ≅ S)

abbrev bij (X : Obj true) : El (F.obj X).code ≃ El X.code where
  toFun := (e.hom.app X).fn
  invFun := (e.inv.app X).fn
  left_inv a := by
    have hh := congrArg Arr.fn (e.app X).hom_inv_id
    exact congrFun hh a
  right_inv a := by
    have hh := congrArg Arr.fn (e.app X).inv_hom_id
    exact congrFun hh a

abbrev Q (X : Obj true) (a b : El X.code) : Prop :=
  R (F.obj X).code ((bij e X).symm a) ((bij e X).symm b)

lemma antiQ {X : Obj true} {a b : El X.code} (h : Q e X a b) (k : Q e X b a) : a = b :=
  (bij e X).symm.injective (antiR _ h k)

lemma bij_natural {X Y : Obj true} (f : Arr X Y) (a : El X.code) :
    (F.map f).fn ((bij e X).symm a) = (bij e Y).symm (f.fn a) := by
  have h := congrArg Arr.fn (e.inv.naturality f)
  exact (congrFun h a).symm

lemma mapQ {X Y : Obj true} (f : Arr X Y) {a b : El X.code} (h : Q e X a b) :
    Q e Y (f.fn a) (f.fn b) := by
  have hh := (F.map f).mono rfl h
  change R (F.obj Y).code ((F.map f).fn ((bij e X).symm a)) ((F.map f).fn ((bij e X).symm b)) at hh
  rw [bij_natural e f a, bij_natural e f b] at hh
  exact hh

lemma hasBottom : ∃ b : Option Bool, ∀ x : Option Bool, Q e V b x := by
  rcases bottom_or_inf (F.obj V).code with ⟨b, hb⟩ | ⟨f, hf⟩
  · refine ⟨bij e V b, fun x => ?_⟩
    change R _ ((bij e V).symm (bij e V b)) ((bij e V).symm x)
    rw [Equiv.symm_apply_apply]
    exact hb _
  · letI : Finite ℤ := Finite.of_injective _ ((bij e V).injective.comp hf)
    exact (not_finite ℤ).elim

end Transport

abbrev sw : V ⟶ V :=
  ⟨Option.map Bool.not, by
    intro _ a b h
    rcases h with h | h
    · exact Or.inl (congrArg (Option.map Bool.not) h)
    · exact Or.inr (congrArg (Option.map Bool.not) h)⟩

abbrev step : V ⟶ Z :=
  ⟨(fun a : Option Bool => if a = none then (0 : ℤ) else 1), by
    intro _ a b h
    change a = none ∨ a = b at h
    rcases h with rfl | rfl
    · cases b with
      | none => decide
      | some t => cases t <;> decide
    · exact le_rfl⟩

section Transport

variable {F : Obj true ⥤ Obj true} (e : (F ⋙ S) ≅ S)

lemma keepsStep : Q e Z (0 : ℤ) (1 : ℤ) := by
  obtain ⟨b, hb⟩ := hasBottom e
  have hs : ∀ x : Option Bool, sw.fn (sw.fn x) = x := by
    intro x
    cases x with
    | none => rfl
    | some t => cases t <;> rfl
  have hfix : sw.fn b = b := by
    apply antiQ e (X := V)
    · have hh := mapQ e sw (hb (sw.fn b))
      rw [hs] at hh
      exact hh
    · exact hb _
  have hnone : b = none := by
    cases b with
    | none => rfl
    | some t => cases t <;> cases hfix
  rw [hnone] at hb
  exact mapQ e step (hb (some false))

lemma notLift (i : Arr Z (F.obj Z)) (hi : ∀ x : ℤ, (bij e Z) (i.fn x) = -x) : False := by
  have he (x : ℤ) : i.fn x = (bij e Z).symm (-x) := by
    rw [← hi, Equiv.symm_apply_apply]
  have hh := i.mono rfl (a := (-1 : ℤ)) (b := (0 : ℤ)) (by decide)
  rw [he, he] at hh
  have hh' : Q e Z (1 : ℤ) (0 : ℤ) := hh
  have h := antiQ e (keepsStep e) hh'
  exact (by decide : (0 : ℤ) ≠ 1) h

end Transport

end WeakInv

open WeakInv in
theorem OMA.solution : type_of% @OMA.S_mo_66675.main := by
  intro h
  obtain ⟨F, e, i, hi⟩ := h (Obj true) (Obj false) S Z virtualG
  exact notLift e i ((inverse_iff (S.map i ≫ e.hom.app Z)).1 hi)
