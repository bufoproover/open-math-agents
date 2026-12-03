import Mathlib

/-!
# Can Heyting arithmetic be axiomatized by strong induction together with some disjunction-free formulas?

Source: https://mathoverflow.net/questions/398493
Credit: @bufoproover

Work in the first-order language of arithmetic with zero, successor, addition,
and multiplication, over intuitionistic first-order logic with equality.
The expression `y < x` abbreviates `∃ z, y + S z = x`, with a fresh `z`.

An almost negatively axiomatized arithmetical theory (ANAAT) has as axioms
all instances of strong induction
`(∀ x, (∀ y, y < x → A(y)) → A(x)) → ∀ x, A(x)`
together with a set of disjunction-free sentences containing the following
seven axioms:
* `∀ x y, S x = S y → x = y`
* `∀ x, S x ≠ 0`
* `∀ x, x ≠ 0 → ∃ y, x = S y`
* `∀ x, x + 0 = x`
* `∀ x y, x + S y = S (x + y)`
* `∀ x, x * 0 = 0`
* `∀ x y, x * S y = x * y + x`

Is there an ANAAT equivalent to Heyting arithmetic? The statement records
the negative answer. Equivalence means having exactly the same derivable
closed sentences. There is no finiteness or effectiveness restriction on
the set of disjunction-free axioms.

Heyting arithmetic is presented by the seven arithmetic axioms above and
ordinary induction, `(A(0) ∧ (∀ x, A(x) → A(S x))) → ∀ x, A(x)`.
Ordinary induction proves the disjunctive predecessor sentence
`∀ x, x = 0 ∨ ∃ y, x = S y`; this is not the third axiom in the ANAAT list.
Both induction schemas range over all formulas, including those with
disjunction and with any finite number of parameters. Instances are
universally closed over their parameters.

Variables use zero-based de Bruijn indices, with index zero referring to
the innermost binder when under a quantifier. In an induction body with
`n` parameter slots, index zero is the induction variable and indices
`1` through `n` are the parameters. A sentence has no free variable.
Disjunction-free means no occurrence of the primitive disjunction
connective anywhere in the formula. Negation abbreviates implication
into falsity. Derivability is the least relation closed under the
intuitionistic natural deduction rules with equality and use of the
given axioms.
-/

namespace OMA.S_mo_398493

def arithmeticLanguage : FirstOrder.Language where
  Functions := fun
    | 0 => Unit
    | 1 => Unit
    | 2 => Bool
    | _ => Empty
  Relations := fun _ => Empty

abbrev ArithTerm := arithmeticLanguage.Term ℕ

def v (i : ℕ) : ArithTerm := .var i

def zeroT : ArithTerm :=
  @FirstOrder.Language.Term.func arithmeticLanguage ℕ 0 () Fin.elim0

def succT (t : ArithTerm) : ArithTerm :=
  @FirstOrder.Language.Term.func arithmeticLanguage ℕ 1 () (fun _ => t)

def addT (s t : ArithTerm) : ArithTerm :=
  @FirstOrder.Language.Term.func arithmeticLanguage ℕ 2 false ![s, t]

def mulT (s t : ArithTerm) : ArithTerm :=
  @FirstOrder.Language.Term.func arithmeticLanguage ℕ 2 true ![s, t]

abbrev FormHead := Option (ArithTerm × ArithTerm) ⊕ (Bool ⊕ Fin 3)

def FormArgs : FormHead → Type
  | .inl _ => Empty
  | .inr (.inl _) => Unit
  | .inr (.inr _) => Bool

abbrev Form := WType FormArgs

def botF : Form := WType.mk (.inl none) Empty.elim

def eqF (s t : ArithTerm) : Form :=
  WType.mk (.inl (some (s, t))) Empty.elim

def quantF (q : Bool) (p : Form) : Form :=
  WType.mk (.inr (.inl q)) (fun _ => p)

def allF (p : Form) : Form := quantF true p

def exF (p : Form) : Form := quantF false p

def binaryF (k : Fin 3) (p q : Form) : Form :=
  WType.mk (.inr (.inr k)) (fun
    | false => p
    | true => q)

def impF (p q : Form) : Form := binaryF 0 p q

def andF (p q : Form) : Form := binaryF 1 p q

def orF (p q : Form) : Form := binaryF 2 p q

def negF (p : Form) : Form := impF p botF

noncomputable def foldForm {α : Type} (f : (k : FormHead) → (FormArgs k → α) → α)
    (p : Form) : α :=
  WType.rec (motive := fun _ => α) (fun k _ ih => f k ih) p

def termScoped (n : ℕ) : ArithTerm → Prop
  | .var i => i < n
  | .func _ ts => ∀ j, termScoped n (ts j)
termination_by structural t => t

def formulaScoped (p : Form) (n : ℕ) : Prop :=
  foldForm (α := ℕ → Prop) (fun k =>
    match k with
    | .inl none => fun _ _ => True
    | .inl (some (s, t)) => fun _ m => termScoped m s ∧ termScoped m t
    | .inr (.inl _) => fun ih m => ih () (m + 1)
    | .inr (.inr _) => fun ih m => ih false m ∧ ih true m) p n

def disjunctionFree (p : Form) : Prop :=
  foldForm (α := Prop) (fun k =>
    match k with
    | .inl _ => fun _ => True
    | .inr (.inl _) => fun ih => ih ()
    | .inr (.inr c) => fun ih => c ≠ 2 ∧ ih false ∧ ih true) p

def liftSub (σ : ℕ → ArithTerm) : ℕ → ArithTerm
  | 0 => v 0
  | i + 1 => FirstOrder.Language.Term.relabel Nat.succ (σ i)

noncomputable def substForm (p : Form) (σ : ℕ → ArithTerm) : Form :=
  foldForm (α := (ℕ → ArithTerm) → Form) (fun k =>
    match k with
    | .inl none => fun _ _ => botF
    | .inl (some (s, t)) => fun _ τ => eqF (s.subst τ) (t.subst τ)
    | .inr (.inl q) => fun ih τ => quantF q (ih () (liftSub τ))
    | .inr (.inr c) => fun ih τ => binaryF c (ih false τ) (ih true τ)) p σ

noncomputable def shiftForm (p : Form) : Form :=
  substForm p (fun i => v (i + 1))

noncomputable def instantiate (p : Form) (t : ArithTerm) : Form :=
  substForm p (fun
    | 0 => t
    | i + 1 => v i)

def ltF (s t : ArithTerm) : Form :=
  exF (eqF (addT (FirstOrder.Language.Term.relabel Nat.succ s) (succT (v 0)))
    (FirstOrder.Language.Term.relabel Nat.succ t))

def logicRules (D : List Form → Form → Prop) : Prop :=
  (∀ Γ p, p ∈ Γ → D Γ p) ∧
  (∀ Γ p, D Γ botF → D Γ p) ∧
  (∀ Γ p q, D (p :: Γ) q → D Γ (impF p q)) ∧
  (∀ Γ p q, D Γ (impF p q) → D Γ p → D Γ q) ∧
  (∀ Γ p q, D Γ p → D Γ q → D Γ (andF p q)) ∧
  (∀ Γ p q, D Γ (andF p q) → D Γ p) ∧
  (∀ Γ p q, D Γ (andF p q) → D Γ q) ∧
  (∀ Γ p q, D Γ p → D Γ (orF p q)) ∧
  (∀ Γ p q, D Γ q → D Γ (orF p q)) ∧
  (∀ Γ p q r, D Γ (orF p q) → D (p :: Γ) r → D (q :: Γ) r → D Γ r) ∧
  (∀ Γ p, D (Γ.map shiftForm) p → D Γ (allF p)) ∧
  (∀ Γ p t, D Γ (allF p) → D Γ (instantiate p t)) ∧
  (∀ Γ p t, D Γ (instantiate p t) → D Γ (exF p)) ∧
  (∀ Γ p q, D Γ (exF p) → D (p :: Γ.map shiftForm) (shiftForm q) → D Γ q) ∧
  (∀ Γ t, D Γ (eqF t t)) ∧
  (∀ Γ p s t, D Γ (eqF s t) → D Γ (instantiate p s) → D Γ (instantiate p t))

def derives (T : Set Form) (p : Form) : Prop :=
  ∀ D : List Form → Form → Prop,
    logicRules D → (∀ Γ q, q ∈ T → D Γ q) → D [] p

def consequences (T : Set Form) : Set Form :=
  {p | formulaScoped p 0 ∧ derives T p}

def robinson : Set Form :=
  let u := v 0
  let w := v 1
  {allF (allF (impF (eqF (succT w) (succT u)) (eqF w u))),
   allF (negF (eqF (succT u) zeroT)),
   allF (impF (negF (eqF u zeroT)) (exF (eqF w (succT u)))),
   allF (eqF (addT u zeroT) u),
   allF (allF (eqF (addT w (succT u)) (succT (addT w u)))),
   allF (eqF (mulT u zeroT) zeroT),
   allF (allF (eqF (mulT w (succT u)) (addT (mulT w u) w)))}

def closeParams : ℕ → Form → Form
  | 0, p => p
  | n + 1, p => allF (closeParams n p)

noncomputable def ordinaryInduction (p : Form) : Form :=
  let step := substForm p (fun
    | 0 => succT (v 0)
    | i + 1 => v (i + 1))
  impF (andF (instantiate p zeroT) (allF (impF p step))) (allF p)

noncomputable def strongInduction (p : Form) : Form :=
  let atY := substForm p (fun
    | 0 => v 0
    | i + 1 => v (i + 2))
  impF (allF (impF (allF (impF (ltF (v 0) (v 1)) atY)) p)) (allF p)

def inductionSchema (instanceOf : Form → Form) : Set Form :=
  {q | ∃ (n : ℕ) (p : Form),
    formulaScoped p (n + 1) ∧ q = closeParams n (instanceOf p)}

def heytingAxioms : Set Form :=
  robinson ∪ inductionSchema ordinaryInduction

theorem main :
    ¬ ∃ D : Set Form,
      robinson ⊆ D ∧
      (∀ p ∈ D, formulaScoped p 0 ∧ disjunctionFree p) ∧
      consequences (inductionSchema strongInduction ∪ D) = consequences heytingAxioms := by
  sorry

end OMA.S_mo_398493
