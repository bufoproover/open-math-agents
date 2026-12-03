import Mathlib

/-!
# Monadicity of the composite of an operad and a monad

Source: https://mathoverflow.net/questions/269059
Credit: @bufoproover

For a monad T on a category C and a monad T' on T-algebras, the resulting
adjunction between C and T'-algebras need not be monadic in general.
Now let O be a set-theoretic, non-symmetric operad, such as the free monoid
operad, and equip the Eilenberg–Moore category of T with a biclosed monoidal
structure. Thus tensoring on either side with any fixed object has a right
adjoint. If the composite forgetful functor from O-algebras in T-algebras
to C has a left adjoint, is the adjunction monadic? The affirmative statement
is that its comparison functor to the Eilenberg–Moore category of the induced
monad is an equivalence. Existence of the left adjoint is assumed, not asserted.

Arities are all natural numbers, including zero. A single-slot substitution
uses the zero-based slot p, with p inputs before it and q after it. Inserting an
m-ary operation gives arity p + m + q. The operad has a unary identity and
satisfies the two unit laws and associativity for nested and distinct slots,
with no permutation actions.

For an algebra object X, the zeroth tensor power is the tensor unit I and
the successor power is the preceding power tensored with X on the right.
Each n-ary operation acts by a morphism from this tensor power to X.
The unary identity acts by the left unitor I ⊗ X ⟶ X, and substitutions
act by the corresponding composites using the monoidal associator and
unitors. Algebra morphisms commute with every operation.
-/

namespace OMA.S_mo_269059

open CategoryTheory MonoidalCategory

abbrev Insertion (O : ℕ → Type*) :=
  ∀ (p q m : ℕ), O (p + 1 + q) → O m → O (p + m + q)

def reindexOp (O : ℕ → Type*) {i j : ℕ} (h : i = j) (x : O i) : O j :=
  cast (congrArg O h) x

def IsNonsymmetricOperad {O : ℕ → Type*} (e : O 1) (s : Insertion O) : Prop :=
  (∀ (p q : ℕ) (x : O (p + 1 + q)), s p q 1 x e = x) ∧
  (∀ (m : ℕ) (y : O m),
    reindexOp O (j := m) (by omega) (s 0 0 m e y) = y) ∧
  (∀ (p q r t m : ℕ) (x : O (p + 1 + q)) (y : O (r + 1 + t)) (z : O m),
    reindexOp O (j := p + (r + m + t) + q) (by omega)
        (s (p + r) (t + q) m
          (reindexOp O (j := (p + r) + 1 + (t + q)) (by omega)
            (s p q (r + 1 + t) x y)) z) =
      s p q (r + m + t) x (s r t m y z)) ∧
  (∀ (p r q m k : ℕ) (x : O (p + 1 + r + 1 + q)) (y : O m) (z : O k),
    s (p + m + r) q k
        (reindexOp O (j := (p + m + r) + 1 + q) (by omega)
          (s p (r + 1 + q) m
            (reindexOp O (j := p + 1 + (r + 1 + q)) (by omega) x) y)) z =
      reindexOp O (j := (p + m + r) + k + q) (by omega)
        (s p (r + k + q) m
          (reindexOp O (j := p + 1 + (r + k + q)) (by omega)
            (s (p + 1 + r) q k x z)) y))

def tensorPowFunctor (V : Type*) [Category V] [MonoidalCategory V] :
    ℕ → (V ⥤ V)
  | 0 => (CategoryTheory.Functor.const V).obj (𝟙_ V)
  | n + 1 =>
      let F := tensorPowFunctor V n
      let G : V ⥤ (V × V) :=
        { obj := fun X => (F.obj X, X)
          map := fun f => (F.map f, f)
          map_id := fun X => Prod.ext (F.map_id X) rfl
          map_comp := fun f g => Prod.ext (F.map_comp f g) rfl }
      G ⋙ MonoidalCategory.tensor V

variable {V : Type*} [Category V] [MonoidalCategory V]

abbrev tensorPow (X : V) (n : ℕ) : V :=
  (tensorPowFunctor V n).obj X

def splitTensorPow (X : V) (p : ℕ) :
    (m : ℕ) → tensorPow X (p + m) ⟶ (tensorPow X p ⊗ tensorPow X m)
  | 0 => (ρ_ (tensorPow X p)).inv
  | m + 1 =>
      (splitTensorPow X p m ⊗ₘ 𝟙 X) ≫ (α_ (tensorPow X p) (tensorPow X m) X).hom

def insertTensorMap {X : V} (p m : ℕ) (g : tensorPow X m ⟶ X) :
    (q : ℕ) → tensorPow X (p + m + q) ⟶ tensorPow X (p + 1 + q)
  | 0 => splitTensorPow X p m ≫ (𝟙 (tensorPow X p) ⊗ₘ g)
  | q + 1 => insertTensorMap p m g q ⊗ₘ 𝟙 X

abbrev OperadAlgebra (D : Type*) [Category D] [MonoidalCategory D]
    {O : ℕ → Type*} (e : O 1) (s : Insertion O) :=
  Σ X : D, { a : (n : ℕ) → O n → (tensorPow X n ⟶ X) //
    a 1 e = (λ_ X).hom ∧
    ∀ (p q m : ℕ) (x : O (p + 1 + q)) (y : O m),
      a (p + m + q) (s p q m x y) =
        insertTensorMap p m (a m y) q ≫ a (p + 1 + q) x }

abbrev operadAlgebraCategory.{v, u, w} (D : Type u) [Category.{v} D] [MonoidalCategory D]
    {O : ℕ → Type w} (e : O 1) (s : Insertion O) :
    Category.{v} (OperadAlgebra D e s) where
  Hom A B := { f : A.1 ⟶ B.1 // ∀ (n : ℕ) (x : O n),
    (tensorPowFunctor D n).map f ≫ B.2.val n x = A.2.val n x ≫ f }
  id A := ⟨𝟙 A.1, by
    intro n x
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.val ≫ g.val, by
    intro n x
    rw [CategoryTheory.Functor.map_comp, Category.assoc, g.property n x,
      ← Category.assoc, f.property n x, Category.assoc]⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

def forgetOperad (D : Type*) [Category D] [MonoidalCategory D]
    {O : ℕ → Type*} (e : O 1) (s : Insertion O) :
    letI := operadAlgebraCategory D e s
    OperadAlgebra D e s ⥤ D :=
  letI := operadAlgebraCategory D e s
  { obj := fun A => A.1
    map := fun f => Subtype.val f
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

theorem main :
    ∀ {C : Type*} [Category C] (T : CategoryTheory.Monad C)
      [MonoidalCategory T.Algebra] [MonoidalClosed T.Algebra]
      (_hRight : ∀ X : T.Algebra, (tensorRight X).IsLeftAdjoint)
      (O : ℕ → Type*) (e : O 1) (s : Insertion O) (_hO : IsNonsymmetricOperad e s),
      letI := operadAlgebraCategory T.Algebra e s
      let R := forgetOperad T.Algebra e s ⋙ T.forget
      ∀ (L : C ⥤ OperadAlgebra T.Algebra e s) (adj : L ⊣ R),
        (CategoryTheory.Monad.comparison adj).IsEquivalence := by
  sorry

end OMA.S_mo_269059
