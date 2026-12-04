import Mathlib

/-!
# (Co)Monad extension of Lawvere Theories

Source: https://mathoverflow.net/questions/295674
Credit: @bufoproover

Take the opposite of the skeleton of finite sets and all functions. A Lawvere
theory is a small category L with finite products and an identity-on-objects
functor I from that opposite skeleton which strictly preserves the chosen
products. A map of theories is a functor commuting with the two structure
functors, and hence preserving the chosen products. The associated monad has
underlying sets given by the coend of L(n,1) × X^n over finite sets n. Can one
give a theory in the same sense that generates both a monad and a comonad on
Set, describe their units and multiplications, and give such a theory for
Tails? The question points to work by Behrisch, Kerkhoff, and Power.

The arities are Mathlib's skeleton, including arity zero, with n represented
by Fin n, indexed from zero. The singleton arity is denoted by one, and
one ⟶ n in the finite-set skeleton is used as the set of variables of arity n.
The chosen product cones in L are the images of the opposites of the chosen
finite coproduct cones in the skeleton. Set is modeled by Type in a fixed
universe. In the coend, [a,x] denotes an operation a together with an
assignment x of its variables. The unit uses the unary identity operation,
and multiplication uses substitution with the inner terms expressed in a
common arity.

A presentation of the comonad consists of natural finite-arity components
T(n) → n and T(n) → T(T(n)). The required correspondence is that these
extend uniquely as natural transformations, and their extensions form a
comonad exactly when the comonad equations hold at every finite arity.
Both structures are on the same functor; no mixed distributive law is
required by the question's definition of a (co)monad.

The question refers to Tails as an extension of the list monad. Ordinary
lists, whose theory is that of monoids, cannot have a counit on Set: the
empty list at the empty set would have to map to an element of the empty
set. Thus the Tails example uses nonempty finite lists and the theory of
semigroups. The arrows n → m are m-tuples of nonempty words in the n
variables, with composition by substitution. The unit makes a singleton,
multiplication concatenates, the counit takes the first element, and
comultiplication lists the nonempty suffixes in order from longest to
shortest, including the original list.
-/

namespace OMA.S_mo_295674

open CategoryTheory CategoryTheory.Limits Opposite

abbrev Arity := FintypeCat.Skeleton

def TheoryObjects := Arityᵒᵖ

variable [Category.{0} TheoryObjects]

def IsLawvere (I : Arityᵒᵖ ⥤ TheoryObjects) : Prop :=
  (∀ n : Arityᵒᵖ, I.obj n = (show TheoryObjects from n)) ∧
  ∀ (k : ℕ) (n : Fin k → Arity) (p : Arity) (j : ∀ i, n i ⟶ p),
    Nonempty (IsColimit (Cofan.mk p j)) →
      Nonempty (IsLimit (Fan.mk (f := fun i => I.obj (op (n i)))
        (I.obj (op p)) (fun i => I.map (j i).op)))

abbrev Operation (I : Arityᵒᵖ ⥤ TheoryObjects) (one n : Arity) :=
  I.obj (op n) ⟶ I.obj (op one)

abbrev asFunction {X Y : Type} (f : X ⟶ Y) : X → Y :=
  fun x => ConcreteCategory.hom f x

noncomputable def termSlice (I : Arityᵒᵖ ⥤ TheoryObjects)
    (one : Arity) (X : Type) (n : Arityᵒᵖ) : Arity ⥤ Type where
  obj m := Operation I one m × ((one ⟶ n.unop) → X)
  map f := TypeCat.ofHom fun p => (I.map f.op ≫ p.1, p.2)
  map_id m := by
    change
      TypeCat.ofHom (fun p : Operation I one m × ((one ⟶ n.unop) → X) =>
        (I.map (𝟙 (op m)) ≫ p.1, p.2)) =
      TypeCat.ofHom (fun p : Operation I one m × ((one ⟶ n.unop) → X) => p)
    simp
  map_comp {m k l} f g := by
    change
      TypeCat.ofHom (fun p : Operation I one m × ((one ⟶ n.unop) → X) =>
        (I.map (g.op ≫ f.op) ≫ p.1, p.2)) =
      TypeCat.ofHom (fun p : Operation I one m × ((one ⟶ n.unop) → X) =>
        (I.map g.op ≫ (I.map f.op ≫ p.1), p.2))
    simp only [Functor.map_comp, Category.assoc]

noncomputable def termDiagram (I : Arityᵒᵖ ⥤ TheoryObjects)
    (one : Arity) (X : Type) : Arityᵒᵖ ⥤ Arity ⥤ Type where
  obj n := termSlice I one X n
  map f :=
    { app := fun _ => TypeCat.ofHom fun p => (p.1, fun i => p.2 (i ≫ f.unop))
      naturality := by intros; rfl }
  map_id n := by
    apply NatTrans.ext
    funext m
    change
      TypeCat.ofHom (fun p : Operation I one m × ((one ⟶ n.unop) → X) =>
        (p.1, fun i => p.2 (i ≫ 𝟙 n.unop))) =
      TypeCat.ofHom (fun p : Operation I one m × ((one ⟶ n.unop) → X) => p)
    simp
  map_comp {n k l} f g := by
    apply NatTrans.ext
    funext m
    change
      TypeCat.ofHom (fun p : Operation I one m × ((one ⟶ n.unop) → X) =>
        (p.1, fun i => p.2 (i ≫ (g.unop ≫ f.unop)))) =
      TypeCat.ofHom (fun p : Operation I one m × ((one ⟶ n.unop) → X) =>
        (p.1, fun i => p.2 ((i ≫ g.unop) ≫ f.unop)))
    simp only [Category.assoc]

def PresentsMonad (I : Arityᵒᵖ ⥤ TheoryObjects) (one : Arity)
    (T : CategoryTheory.Monad Type) : Prop :=
  ∃ e : ∀ X : Type, coend (termDiagram I one X) ≃ T.obj X,
    let term := fun (X : Type) (n : Arity) (a : Operation I one n)
        (x : (one ⟶ n) → X) =>
      e X (asFunction (coend.ι (termDiagram I one X) n) (a, x))
    (∀ (X Y : Type) (f : X ⟶ Y) (n : Arity) (a : Operation I one n)
        (x : (one ⟶ n) → X),
      asFunction (T.map f) (term X n a x) =
        term Y n a (fun i => asFunction f (x i))) ∧
    (∀ (X : Type) (x : X),
      asFunction (T.η.app X) x =
        term X one (𝟙 (I.obj (op one))) (fun _ => x)) ∧
    (∀ (X : Type) (m n : Arity) (a : Operation I one n)
        (b : I.obj (op m) ⟶ I.obj (op n)) (x : (one ⟶ m) → X),
      asFunction (T.μ.app X)
        (term (T.obj X) n a (fun i => term X m (b ≫ I.map i.op) x)) =
          term X m (b ≫ a) x)

def ComonadLawsAt (F : Type ⥤ Type) (ε : F ⟶ 𝟭 Type)
    (δ : F ⟶ F ⋙ F) (X : Type) : Prop :=
  δ.app X ≫ ε.app (F.obj X) = 𝟙 (F.obj X) ∧
  δ.app X ≫ F.map (ε.app X) = 𝟙 (F.obj X) ∧
  δ.app X ≫ F.map (δ.app X) = δ.app X ≫ δ.app (F.obj X)

def IsComonadOn (F : Type ⥤ Type) (ε : F ⟶ 𝟭 Type)
    (δ : F ⟶ F ⋙ F) : Prop :=
  ∃ G : CategoryTheory.Comonad Type,
    G.toFunctor = F ∧ HEq G.ε ε ∧ HEq G.δ δ

def FiniteCoPresentation (J : Arity ⥤ Type) (F : Type ⥤ Type) : Prop :=
  (∀ (e : J ⋙ F ⟶ J) (d : J ⋙ F ⟶ J ⋙ (F ⋙ F)),
    ∃! p : (F ⟶ 𝟭 Type) × (F ⟶ F ⋙ F),
      ∀ n : Arity, p.1.app (J.obj n) = e.app n ∧ p.2.app (J.obj n) = d.app n) ∧
  (∀ (ε : F ⟶ 𝟭 Type) (δ : F ⟶ F ⋙ F),
    (∀ n : Arity, ComonadLawsAt F ε δ (J.obj n)) ↔ IsComonadOn F ε δ)

abbrev Word (X : Type) := {xs : List X // xs ≠ []}

def IsSemigroupTheory (I : Arityᵒᵖ ⥤ TheoryObjects) (one : Arity) : Prop :=
  ∃ w : ∀ m n : Arity,
      (I.obj (op m) ⟶ I.obj (op n)) ≃ ((one ⟶ n) → Word (one ⟶ m)),
    (∀ (m n : Arity) (f : n ⟶ m) (i : one ⟶ n),
      (w m n (I.map f.op) i).1 = [i ≫ f]) ∧
    (∀ (m n k : Arity) (f : I.obj (op m) ⟶ I.obj (op n))
        (g : I.obj (op n) ⟶ I.obj (op k)) (i : one ⟶ k),
      (w m k (f ≫ g) i).1 =
        (w n k g i).1.flatMap (fun j => (w m n f j).1))

def HasTailsStructure (T : CategoryTheory.Monad Type) : Prop :=
  ∃ (ε : T.toFunctor ⟶ 𝟭 Type) (δ : T.toFunctor ⟶ T.toFunctor ⋙ T.toFunctor),
    IsComonadOn T.toFunctor ε δ ∧
    ∃ w : ∀ X : Type, T.obj X ≃ Word X,
      (∀ (X Y : Type) (f : X ⟶ Y) (a : T.obj X),
        (w Y (asFunction (T.map f) a)).1 = (w X a).1.map (asFunction f)) ∧
      (∀ (X : Type) (x : X), (w X (asFunction (T.η.app X) x)).1 = [x]) ∧
      (∀ (X : Type) (a : T.obj (T.obj X)),
        (w X (asFunction (T.μ.app X) a)).1 =
          (w (T.obj X) a).1.flatMap (fun b => (w X b).1)) ∧
      (∀ (X : Type) (a : T.obj X),
        some (asFunction (ε.app X) a) = (w X a).1.head?) ∧
      (∀ (X : Type) (a : T.obj X),
        (w (T.obj X) (asFunction (δ.app X) a)).1.map (fun b => (w X b).1) =
          (List.range (w X a).1.length).map (fun i => (w X a).1.drop i))

theorem main :
    ∃ one : Arity, Nonempty (IsTerminal one) ∧
      (∀ c : Category.{0} TheoryObjects,
        letI : Category.{0} TheoryObjects := c
        ∀ I : Arityᵒᵖ ⥤ TheoryObjects, IsLawvere I →
          ∃ T : CategoryTheory.Monad Type, PresentsMonad I one T ∧
            FiniteCoPresentation (coyoneda.obj (op one)) T.toFunctor) ∧
      (∃ c : Category.{0} TheoryObjects,
        letI : Category.{0} TheoryObjects := c
        ∃ (I : Arityᵒᵖ ⥤ TheoryObjects) (T : CategoryTheory.Monad Type),
          IsLawvere I ∧ IsSemigroupTheory I one ∧
            PresentsMonad I one T ∧ HasTailsStructure T) := by
  sorry

end OMA.S_mo_295674
