import Mathlib

/-!
# Can an acyclic set construction scheme be proved in Ackermann set theory?

Source: https://mathoverflow.net/questions/280398
Credit: @bufoproover

Work in the first-order language of membership with equality and a constant
`V` for the class of all sets. Unrestricted quantifiers range over classes,
and a class is a set exactly when it belongs to `V`. Inclusion is non-strict.
A class is transitive if each of its elements is a subclass of it. Membership
in `TC(z)`, the least transitive superclass of `z`, is expressed as membership
in every transitive superclass of `z`.

For a fixed assignment of the parameters, a formula `φ(y)` is reflective if
every `y` satisfying it belongs to `V`. It is transpassing if there are classes
`x` and `z` such that `x` consists of exactly the members of `V` satisfying
`φ`, `z` satisfies `φ`, and `x` is included in `TC(z)`. Neither witness is
required to belong to `V`.

The proposed theory has extensionality, transitivity of `V`, and acyclicity:
no member `x` of `V` belongs to `TC(x)`. Its class comprehension scheme
takes the universal closure, over unrestricted parameters, of the assertion
that if `φ(y)` is reflective then there is a class consisting of exactly the
`y` satisfying `φ`. This scheme allows `V` in `φ`, but the class being
constructed is not free in `φ`.

The acyclic set construction scheme applies to each formula whose free
variables are exactly `y, z₁, …, zₙ` and in which `V` does not occur. For every
assignment of the parameters `z₁, …, zₙ` in `V`, if `φ(y)` is not transpassing,
there must be an `x` in `V` whose elements are exactly the `y` satisfying `φ`.
The distinguished variable `y` is indexed by `none`, and `z₁, …, zₙ` by
`some i` for `i : Fin n` in order, starting at zero. The case `n = 0`
has no parameter restrictions.

Does Ackermann set theory prove every axiom of the proposed theory? In
particular, can it prove that every non-transpassing formula, with the
qualifications above, is reflective? The affirmative statement is expressed
as first-order semantic consequence: every model of Ackermann set theory
satisfies the proposed theory. The Ackermann axioms used here are
extensionality, closure of `V` under elements and subclasses of its members,
regularity for members of `V`, comprehension of the `V`-trace of any formula,
and the reflection scheme. The reflection scheme has the same formula and
parameter restrictions as acyclic set construction, but requires reflectiveness
in place of non-transpassing.
-/

namespace OMA.S_mo_280398

open FirstOrder

def membershipLang : Language where
  Functions := fun _ => Empty
  Relations := fun n => Fin (if n = 2 then 1 else 0)

def classLang : Language where
  Functions := fun n => Fin (if n = 0 then 1 else 0)
  Relations := membershipLang.Relations

def includeMembership : membershipLang →ᴸ classLang where
  onFunction := fun _ f => Empty.elim f
  onRelation := fun _ r => r

abbrev BFormula (n : ℕ) := classLang.BoundedFormula Empty n

abbrev BTerm (n : ℕ) := classLang.Term (Empty ⊕ Fin n)

def bvar {n : ℕ} (i : Fin n) : BTerm n :=
  .var (Sum.inr i)

def weaken {n : ℕ} (t : BTerm n) : BTerm (n + 1) :=
  t.relabel (Sum.map id Fin.castSucc)

def vSymbol : classLang.Functions 0 := by
  change Fin (if (0 : ℕ) = 0 then 1 else 0)
  exact ⟨0, by decide⟩

def memSymbol : classLang.Relations 2 := by
  change Fin (if (2 : ℕ) = 2 then 1 else 0)
  exact ⟨0, by decide⟩

def memF {n : ℕ} (x y : BTerm n) : BFormula n :=
  .rel memSymbol ![x, y]

def inV {n : ℕ} (x : BTerm n) : BFormula n :=
  memF x (.func vSymbol Fin.elim0)

def subF {n : ℕ} (x y : BTerm n) : BFormula n :=
  let a := bvar (Fin.last n)
  ((memF a (weaken x)).imp (memF a (weaken y))).all

def transitiveF {n : ℕ} (x : BTerm n) : BFormula n :=
  let a := bvar (Fin.last n)
  ((memF a (weaken x)).imp (subF a (weaken x))).all

def inTC {n : ℕ} (a z : BTerm n) : BFormula n :=
  let c := bvar (Fin.last n)
  (((subF (weaken z) c) ⊓ transitiveF c).imp (memF (weaken a) c)).all

def allInV : {n : ℕ} → BFormula n → classLang.Sentence
  | 0, φ => φ
  | n + 1, φ => allInV ((inV (bvar (Fin.last n))).imp φ).all

def atVars {n k : ℕ} (φ : classLang.Formula (Option (Fin n)))
    (p : Fin n → Fin k) (y : Fin k) : BFormula k := by
  simpa only [Nat.zero_add, Nat.add_zero] using
    (Language.BoundedFormula.relabel
      (fun i : Option (Fin n) =>
        (Sum.inr (match i with
          | none => y
          | some j => p j) : Empty ⊕ Fin k)) φ)

def usesAllVariables {n : ℕ} (φ : membershipLang.Formula (Option (Fin n))) : Prop :=
  ∀ i, φ.relabel (Sum.inl : Option (Fin n) → Option (Fin n) ⊕ Unit) ≠
    φ.relabel (fun j => if j = i then Sum.inr () else Sum.inl j)

def reflective {n : ℕ} (φ : classLang.Formula (Option (Fin n))) : BFormula n :=
  ((atVars φ Fin.castSucc (Fin.last n)).imp (inV (bvar (Fin.last n)))).all

def collects {n k : ℕ} (φ : classLang.Formula (Option (Fin n)))
    (trace : Bool) (p : Fin n → Fin k) (x : BTerm k) : BFormula k :=
  let y := Fin.last k
  let ψ := atVars φ (Fin.castSucc ∘ p) y
  let rhs := if trace then inV (bvar y) ⊓ ψ else ψ
  ((memF (bvar y) (weaken x)).iff rhs).all

def transpassing {n : ℕ} (φ : classLang.Formula (Option (Fin n))) : BFormula n :=
  let p : Fin n → Fin (n + 2) := Fin.castSucc ∘ Fin.castSucc
  let z := Fin.last (n + 1)
  let x := bvar (Fin.castSucc (Fin.last n))
  let a := bvar (Fin.last (n + 2))
  let h := ((memF a (weaken x)).imp (inTC a (weaken (bvar z)))).all
  (collects φ true p x ⊓ (atVars φ p z ⊓ h)).ex.ex

def existsSetCollecting {n : ℕ} (φ : classLang.Formula (Option (Fin n))) :
    BFormula n :=
  let x := bvar (Fin.last n)
  (inV x ⊓ collects φ false Fin.castSucc x).ex

def extensionality : classLang.Sentence :=
  let same : BFormula 2 := ((memF (bvar 2) (bvar 0) : BFormula 3).iff
    (memF (bvar 2) (bvar 1))).all
  (same.imp (.equal (bvar 0) (bvar 1))).alls

def heredity : classLang.Sentence :=
  let x : BTerm 2 := bvar 0
  let y : BTerm 2 := bvar 1
  ((inV y ⊓ (memF x y ⊔ subF x y)).imp (inV x)).alls

def regularity : classLang.Sentence :=
  let inhabitedClass : BFormula 1 := (memF (bvar 1) (bvar 0) : BFormula 2).ex
  let disjoint : BFormula 2 :=
    ((memF (bvar 2) (bvar 1) : BFormula 3).imp ((memF (bvar 2) (bvar 0)).not)).all
  let hasMinimal : BFormula 1 :=
    ((memF (bvar 1) (bvar 0) : BFormula 2) ⊓ disjoint).ex
  ((inV (bvar 0)).imp (inhabitedClass.imp hasMinimal)).all

def transitivity : classLang.Sentence :=
  transitiveF (n := 0) (.func vSymbol Fin.elim0)

def acyclicity : classLang.Sentence :=
  let x : BTerm 1 := bvar 0
  ((inV x).imp (inTC x x).not).all

def ackermannClassComprehension {n : ℕ} (φ : classLang.Formula (Option (Fin n))) :
    classLang.Sentence :=
  (collects φ true Fin.castSucc (bvar (Fin.last n))).ex.alls

def reflectiveClassComprehension {n : ℕ} (φ : classLang.Formula (Option (Fin n))) :
    classLang.Sentence :=
  ((reflective φ).imp (collects φ false Fin.castSucc (bvar (Fin.last n))).ex).alls

def reflectionInstance {n : ℕ} (φ : membershipLang.Formula (Option (Fin n))) :
    classLang.Sentence :=
  let ψ := includeMembership.onFormula φ
  allInV ((reflective ψ).imp (existsSetCollecting ψ))

def acyclicInstance {n : ℕ} (φ : membershipLang.Formula (Option (Fin n))) :
    classLang.Sentence :=
  let ψ := includeMembership.onFormula φ
  allInV ((transpassing ψ).not.imp (existsSetCollecting ψ))

def ackermann : classLang.Theory :=
  {σ | σ = extensionality ∨ σ = heredity ∨ σ = regularity ∨
    (∃ (n : ℕ) (φ : classLang.Formula (Option (Fin n))),
      σ = ackermannClassComprehension φ) ∨
    (∃ (n : ℕ) (φ : membershipLang.Formula (Option (Fin n))),
      usesAllVariables φ ∧ σ = reflectionInstance φ)}

def acyclicTheory : classLang.Theory :=
  {σ | σ = extensionality ∨ σ = transitivity ∨ σ = acyclicity ∨
    (∃ (n : ℕ) (φ : classLang.Formula (Option (Fin n))),
      σ = reflectiveClassComprehension φ) ∨
    (∃ (n : ℕ) (φ : membershipLang.Formula (Option (Fin n))),
      usesAllVariables φ ∧ σ = acyclicInstance φ)}

theorem main :
    ∀ (M : Type*) [classLang.Structure M] [Nonempty M],
      ackermann.Model M → acyclicTheory.Model M := by
  sorry

end OMA.S_mo_280398
