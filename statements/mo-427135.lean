import Mathlib

/-!
# What algebraic properties are preserved by $\mathbb{N}\leadsto\beta\mathbb{N}$?

Source: https://mathoverflow.net/questions/427135
Credit: @bufoproover

Let `op` be any binary operation on ℕ, with no algebraic axioms. Here ℕ starts
at 0, and βℕ consists of all ultrafilters on ℕ, including the principal ones.
For ultrafilters U and W and a subset A of ℕ, A belongs to the extension of
`op` at (U, W) exactly when {k | {a | op a k ∈ A} ∈ U} ∈ W.

An equational sentence is the universal closure of an equality of two finite
terms in a single binary operation symbol, with no constants. Variables are
indexed by ℕ, and satisfaction means equality under every assignment. Such a
sentence is a β-property if, for every binary operation on ℕ, satisfaction on
ℕ implies satisfaction on βℕ with the extended operation. Associativity is
preserved in this sense, but commutativity is not. Which equational sentences
are β-properties?

The characterization stated here is that the original identity must imply,
over all binary operations on ℕ, some identity obtained by tagging its
variable occurrences. A tagged variable is a pair of the original variable
index and a natural-number tag. Erasing tags must recover the original terms
with their parentheses unchanged. Tags must strictly decrease from left to
right on each side, so no tagged variable repeats on a side and tagged
variables shared by the two sides occur in the same relative order. The
original identity itself may have repeated variables.
-/

namespace OMA.S_mo_427135

noncomputable def liftOp (op : ℕ → ℕ → ℕ) (U W : Ultrafilter ℕ) : Ultrafilter ℕ :=
  W.bind fun k => U.map fun a => op a k

noncomputable def evalTerm {V A : Type} (op : A → A → A)
    (v : V → A) (t : FreeMagma V) : A :=
  letI : Mul A := ⟨op⟩
  FreeMagma.lift v t

def Holds {V A : Type} (op : A → A → A) (s t : FreeMagma V) : Prop :=
  ∀ v : V → A, evalTerm op v s = evalTerm op v t

noncomputable def leafLabels {V : Type} (t : FreeMagma V) : List V :=
  evalTerm List.append (fun x => [x]) t

noncomputable def eraseTags (t : FreeMagma (ℕ × ℕ)) : FreeMagma ℕ :=
  FreeMagma.lift (fun x : ℕ × ℕ => FreeMagma.of x.1) t

theorem main : ∀ s t : FreeMagma ℕ,
    (∀ op : ℕ → ℕ → ℕ, Holds op s t → Holds (liftOp op) s t) ↔
      ∃ u v : FreeMagma (ℕ × ℕ),
        eraseTags u = s ∧
        eraseTags v = t ∧
        (leafLabels u).Pairwise (fun x y => y.2 < x.2) ∧
        (leafLabels v).Pairwise (fun x y => y.2 < x.2) ∧
        (∀ op : ℕ → ℕ → ℕ, Holds op s t → Holds op u v) := by
  sorry

end OMA.S_mo_427135
