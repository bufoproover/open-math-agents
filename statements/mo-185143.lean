import Mathlib

/-!
# Does fReR₀ prove the existence of the cartesian product of two sets

Source: https://mathoverflow.net/questions/185143
Credit: @bufoproover

In the first-order language with equality and membership, fReR₀ consists of
extensionality, the existence of an empty set, the existence of the unordered
pair of any two sets, the existence of the union of any set, and the schema of
flat restricted replacement. The schema says that if for every x ∈ a there is
exactly one y satisfying both φ(x,y) and y ⊆ c, then there is a set whose
elements are precisely those y satisfying both conditions for some x ∈ a.
In particular, uniqueness is tested only among the subsets of c.

The schema ranges over all Δ₀ formulas, with any finite number k of extra
set parameters, including zero. A Δ₀ formula is built from atomic formulas
using Boolean connectives and quantifiers restricted to membership in a
set variable other than the variable being bound. The parameters are indexed
by `Fin k`; the two other free-variable slots, indexed by `Fin 2`, stand for
x and y in that order. Each instance is universally closed in a, c, and all
parameters. Bound-variable levels start at zero, with the outermost binder
first. Δ₀ separation is noted in the source as a consequence, not an extra axiom.

The source conjectures that fReR₀ does not prove that for every two sets a and b
there is a set whose members are exactly the ordered pairs (x,y) with x ∈ a
and y ∈ b. Ordered pairs are Kuratowski pairs {{x}, {x,y}}. All set
quantifiers range over the domain of the first-order structure, with no
well-foundedness assumption. Nonderivability is stated as failure of semantic
entailment, which is equivalent by classical first-order soundness and
completeness.
-/

namespace OMA.S_mo_185143

open FirstOrder FirstOrder.Language

def memLanguage : Language where
  Functions := fun _ => Empty
  Relations := fun n => PLift (n = 2)

abbrev BF (α : Type) (n : ℕ) := memLanguage.BoundedFormula α n

def memAtom {α : Type} {n : ℕ} (x y : α ⊕ Fin n) : BF α n :=
  .rel (⟨rfl⟩ : memLanguage.Relations 2)
    (fun i => .var (if i = 0 then x else y))

def eqAtom {α : Type} {n : ℕ} (x y : α ⊕ Fin n) : BF α n :=
  .equal (.var x) (.var y)

def varMem {α : Type} {n : ℕ} (x y : Fin n) : BF α n :=
  memAtom (.inr x) (.inr y)

def varEq {α : Type} {n : ℕ} (x y : Fin n) : BF α n :=
  eqAtom (.inr x) (.inr y)

def memGuard {α : Type} {n : ℕ} (s : α ⊕ Fin n) : BF α (n + 1) :=
  memAtom (.inr (Fin.last n)) (Sum.map id Fin.castSucc s)

def Delta0 {α : Type} {n : ℕ} (φ : BF α n) : Prop :=
  ∀ P : (m : ℕ) → BF α m → Prop,
    (∀ m, P m .falsum) →
    (∀ (m : ℕ) (x y : α ⊕ Fin m), P m (eqAtom x y)) →
    (∀ (m : ℕ) (x y : α ⊕ Fin m), P m (memAtom x y)) →
    (∀ (m : ℕ) (ψ χ : BF α m), P m ψ → P m χ → P m (ψ.imp χ)) →
    (∀ (m : ℕ) (s : α ⊕ Fin m) (ψ : BF α (m + 1)), P (m + 1) ψ →
      P m (.all ((memGuard s).imp ψ))) →
    (∀ (m : ℕ) (s : α ⊕ Fin m) (ψ : BF α (m + 1)), P (m + 1) ψ →
      P m (.ex (memGuard s ⊓ ψ))) →
    P n φ

def subsetFormula {α : Type} {n : ℕ} (x y : Fin n) : BF α n :=
  .all ((memGuard (.inr x)).imp (memGuard (.inr y)))

def pairFormula {n : ℕ} (p x y : Fin n) : BF Empty n :=
  .all ((varMem (Fin.last n) p.castSucc).iff
    (varEq (Fin.last n) x.castSucc ⊔ varEq (Fin.last n) y.castSucc))

def extensionalityAxiom : memLanguage.Sentence :=
  .all (.all ((subsetFormula 0 1 ⊓ subsetFormula 1 0).imp (varEq 0 1)))

def emptySetAxiom : memLanguage.Sentence :=
  .ex (.all ((varMem 1 0).imp .falsum))

def pairingAxiom : memLanguage.Sentence :=
  .all (.all (.ex (pairFormula 2 0 1)))

def unionAxiom : memLanguage.Sentence :=
  let inUnion : BF Empty 3 := .ex (varMem 3 0 ⊓ varMem 2 3)
  .all (.ex (.all ((varMem 2 1).iff inUnion)))

def replacementMatrix {k n : ℕ} (φ : memLanguage.Formula (Fin k ⊕ Fin 2))
    (x y c : Fin n) : BF (Fin k) n :=
  let ρ : (Fin k ⊕ Fin 2) → (Fin k ⊕ Fin n) :=
    Sum.map id (fun i => if i = 0 then x else y)
  let φxy : BF (Fin k) n := by
    simpa only [Nat.add_zero, Nat.zero_add] using BoundedFormula.relabel ρ φ
  φxy ⊓ subsetFormula y c

def replacementAxiom {k : ℕ} (φ : memLanguage.Formula (Fin k ⊕ Fin 2)) :
    memLanguage.Sentence :=
  let uniqueValue : BF (Fin k) 3 :=
    .ex (replacementMatrix (n := 4) φ 2 3 1 ⊓
      BoundedFormula.all ((replacementMatrix (n := 5) φ 2 4 1).imp (varEq 4 3)))
  let inImage : BF (Fin k) 4 :=
    .ex (varMem 4 0 ⊓ replacementMatrix (n := 5) φ 4 3 1)
  let body : BF (Fin k) 2 :=
    (BoundedFormula.all ((varMem 2 0).imp uniqueValue)).imp
      (.ex (.all ((varMem 3 2).iff inImage)))
  (BoundedFormula.relabel (Sum.inr : Fin k → Empty ⊕ Fin k) body).alls

def fReR0 : memLanguage.Theory :=
  {σ | σ = extensionalityAxiom ∨ σ = emptySetAxiom ∨
    σ = pairingAxiom ∨ σ = unionAxiom ∨
    ∃ (k : ℕ) (φ : memLanguage.Formula (Fin k ⊕ Fin 2)),
      Delta0 φ ∧ σ = replacementAxiom φ}

def kuratowskiFormula {n : ℕ} (p x y : Fin n) : BF Empty n :=
  let s : Fin (n + 2) := (Fin.last n).castSucc
  let t : Fin (n + 2) := Fin.last (n + 1)
  .ex (.ex (pairFormula s x.castSucc.castSucc x.castSucc.castSucc ⊓
    pairFormula t x.castSucc.castSucc y.castSucc.castSucc ⊓
    pairFormula p.castSucc.castSucc s t))

def productSentence : memLanguage.Sentence :=
  let inProduct : BF Empty 4 :=
    .ex (.ex (varMem 4 0 ⊓ varMem 5 1 ⊓ kuratowskiFormula 3 4 5))
  .all (.all (.ex (.all ((varMem 3 2).iff inProduct))))

def Claim : Prop := ¬ (fReR0 ⊨ᵇ productSentence)


theorem main : Claim := by
  sorry

end OMA.S_mo_185143
