import Mathlib

/-!
# Which functions have all the common ∀∃-properties of continuous functions?

Source: https://mathoverflow.net/questions/453830
Credit: @bufoproover

On ℝ with its usual topology, is Conway's base-13 function ∀∃-continuish?
More generally, are the ∀∃-continuish functions exactly the functions with
the intermediate value property on every interval? The statement below gives
the affirmative answers conjectured in the post. ([mathoverflow.net](https://mathoverflow.net/questions/453830/which-functions-have-all-the-common-forall-exists-properties-of-continuous-fu))

For each finite tuple of continuous operations h, keep h fixed and add one
distinguished unary function symbol. A function f is ∀∃-continuish if every
∀∃ sentence true with that symbol interpreted by every continuous map
g : ℝ → ℝ is also true with the symbol interpreted by f. The tuple is indexed
by Fin k, with k allowed to be zero. Each arity is a natural number, including
zero for constants, and the operation's domain has the product topology.
The language has equality and no relation symbols. A ∀∃ sentence has a finite
universal block followed by a finite existential block and a quantifier-free
matrix. Either block may be empty; bound variable indices start at zero at
the outermost quantifier. ([mathoverflow.net](https://mathoverflow.net/questions/453830/which-functions-have-all-the-common-forall-exists-properties-of-continuous-fu))

For Conway's function, use the base-13 digits of the absolute value, taking
the terminating expansion padded with zeros rather than a tail of recurring
12s when there is a choice. Digit 0 in the indexing is the units position,
and indices increase to the right. Ignore the input sign and radix point.
A valid suffix begins with digit 10 or 11, for plus or minus respectively,
then has a possibly empty finite string of digits 0 through 9, then digit
12 for the decimal point, then only digits 0 through 9. Read that suffix
in base 10. The suffix is unique if it exists, and the output is zero if
it does not. ([arxiv.org](https://arxiv.org/html/2103.10249v2))

The intermediate value property means that for every a < b, each value
strictly between f(a) and f(b), in either order, is attained at some
point strictly between a and b.
-/

namespace OMA.S_mo_453830

open FirstOrder

def tupleLanguage {k : ℕ} (a : Fin k → ℕ) : Language where
  Functions n := {i : Fin k // a i = n} ⊕ PLift (n = 1)
  Relations _ := Empty

def tupleStructure {k : ℕ} {a : Fin k → ℕ}
    (h : (i : Fin k) → (Fin (a i) → ℝ) → ℝ)
    (g : ℝ → ℝ) : (tupleLanguage a).Structure ℝ where
  funMap := fun {_} s xs =>
    match s with
    | Sum.inl ⟨i, hi⟩ => h i (fun j => xs (Fin.cast hi j))
    | Sum.inr ⟨hn⟩ => g (xs (Fin.cast hn.symm (0 : Fin 1)))
  RelMap := fun {_} r _ => Empty.elim r

def tupleRealize {k : ℕ} {a : Fin k → ℕ}
    (h : (i : Fin k) → (Fin (a i) → ℝ) → ℝ)
    (g : ℝ → ℝ) (φ : (tupleLanguage a).Sentence) : Prop :=
  letI : (tupleLanguage a).Structure ℝ := tupleStructure (a := a) h g
  φ.Realize ℝ

def allPrefix {L : Language} {α : Type} :
    (n : ℕ) → L.BoundedFormula α n → L.BoundedFormula α 0
  | 0, φ => φ
  | n + 1, φ => allPrefix n φ.all

def IsForallExists {L : Language} {α : Type}
    (φ : L.BoundedFormula α 0) : Prop :=
  ∃ (n : ℕ) (ψ : L.BoundedFormula α n),
    ψ.IsExistential ∧ allPrefix n ψ = φ

def ForallExistsContinuish (f : ℝ → ℝ) : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℕ)
    (h : (i : Fin k) → (Fin (a i) → ℝ) → ℝ),
    (∀ i, Continuous (h i)) →
    ∀ φ : (tupleLanguage a).Sentence, IsForallExists φ →
      (∀ g : ℝ → ℝ, Continuous g → tupleRealize (a := a) h g φ) →
      tupleRealize (a := a) h f φ

noncomputable def digit13 (x : ℝ) (j : ℤ) : ℕ :=
  (Int.floor (|x| * (13 : ℝ) ^ j) % 13).toNat

def ConwayTail (x : ℝ) (s p : ℤ) : Prop :=
  s < p ∧ (digit13 x s = 10 ∨ digit13 x s = 11) ∧ digit13 x p = 12 ∧
    ∀ j : ℤ, s < j → j ≠ p → digit13 x j < 10

noncomputable def conwayBase13 (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ t : ℤ × ℤ, ConwayTail x t.1 t.2 then
    let t := Classical.choose h
    let s := t.1
    let p := t.2
    let whole : ℝ := Finset.sum (Finset.range (p - s - 1).toNat) (fun i =>
      (digit13 x (p - 1 - (i : ℤ)) : ℝ) * (10 : ℝ) ^ i)
    let frac : ℝ := tsum (fun i : ℕ =>
      (digit13 x (p + (i : ℤ) + 1) : ℝ) / (10 : ℝ) ^ (i + 1))
    if digit13 x s = 10 then whole + frac else -(whole + frac)
  else 0

def HasIntermediateValueProperty (f : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a < b →
    Set.Ioo (min (f a) (f b)) (max (f a) (f b)) ⊆ f '' Set.Ioo a b

theorem main :
    ForallExistsContinuish conwayBase13 ∧
      (∀ f : ℝ → ℝ, ForallExistsContinuish f ↔ HasIntermediateValueProperty f) := by
  sorry

end OMA.S_mo_453830
