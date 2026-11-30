import Mathlib

/-!
# Bipartite independence number

Source: https://mathoverflow.net/questions/141686
Credit: @bufoproover

Let G be a finite simple bipartite graph with a fixed bipartition U, V
covering all vertices and with |U| = |V|. An independent set I is balanced
when |I ∩ U| = |I ∩ V|. The bipartite independence number i_BIP(G), also
denoted α_BIP(G), is the largest total cardinality of such a set. The empty
set is allowed. The exact value for the n-dimensional hypercube Q_n is
known from the work of Ramras and Barber.

Q1. Can the value be determined exactly for another graph? Is there a
nontrivial upper bound, and do these answers change if G is k-regular?
The exact example here is K_{3,3}, with the two summands as its parts.
It is 3-regular, is not a hypercube, and has value zero. For parts of size N
and minimum degree δ, the bound is 2(N − δ). In the positive-degree
regular case there is also the bound N. Subtraction in the first bound
is natural-number subtraction.

Q2. Can the value be determined exactly for the 2m × 2n square grid or
for the 2m × 2n toric square grid? Here m and n are positive integers.
Rows and columns are indexed from zero, with 2m rows and 2n columns.
The even and odd coordinate sums give the two parts. Edges join vertices
that differ by one in a single coordinate, with wraparound in both
coordinates for the toric grid. Coincident edges in a dimension of size
two count as one edge.

An exact recurrence valid for all dimensions in at least one of the two
families counts as an answer to Q2; no closed form or publication claim
is required. The recurrence fixes the first row mask and records the
largest total cardinality for each last row mask and cumulative
even-minus-odd imbalance. Row masks are horizontally independent,
consecutive masks are disjoint, and the final imbalance is zero.
The toric recurrence also checks horizontal wraparound and requires the
last and first masks to be disjoint. An impossible state has value ⊥.
-/

namespace OMA.S_mo_141686

open SimpleGraph

noncomputable def bipartiteIndependenceNumber {A : Type*} [Fintype A]
    (G : SimpleGraph A) (U V : Set A) : ℕ := by
  classical
  let candidates : Finset (Finset A) :=
    Finset.filter
      (fun (I : Finset A) =>
        G.IsIndepSet (↑I : Set A) ∧
          (I.filter fun x => x ∈ U).card = (I.filter fun x => x ∈ V).card)
      (Finset.univ : Finset A).powerset
  exact candidates.sup Finset.card

def completeBipartiteExample : Prop := by
  classical
  let G := completeBipartiteGraph (Fin 3) (Fin 3)
  let U : Set (Fin 3 ⊕ Fin 3) := Set.range Sum.inl
  let V : Set (Fin 3 ⊕ Fin 3) := Set.range Sum.inr
  exact G.IsBipartiteWith U V ∧ U ∪ V = Set.univ ∧ U.ncard = V.ncard ∧
    G.IsRegularOfDegree 3 ∧
    (∀ d : ℕ, Fintype.card (Fin 3 ⊕ Fin 3) ≠ 2 ^ d) ∧
    bipartiteIndependenceNumber G U V = 0

def upperBounds {A : Type*} [Fintype A] (G : SimpleGraph A) (U V : Set A) :
    Prop := by
  classical
  exact bipartiteIndependenceNumber G U V ≤ 2 * (U.ncard - G.minDegree) ∧
    (∀ k : ℕ, 0 < k → G.IsRegularOfDegree k →
      bipartiteIndependenceNumber G U V ≤ U.ncard)

noncomputable def gridAxis (toric : Bool) (s : ℕ) : SimpleGraph (Fin s) :=
  if toric = true ∧ 2 < s then cycleGraph s else pathGraph s

noncomputable def grid (toric : Bool) (h w : ℕ) : SimpleGraph (Fin h × Fin w) :=
  (gridAxis toric h).boxProd (gridAxis toric w)

def rowMasks (toric : Bool) (w : ℕ) : Finset (Finset (Fin w)) :=
  (Finset.univ : Finset (Fin w)).powerset.filter fun S =>
    ∀ i : Fin w, i ∈ S → ∀ j : Fin w, j ∈ S → i ≠ j →
      (if toric = true then (i.val + 1) % w else i.val + 1) ≠ j.val

def rowImbalance {w : ℕ} (r : ℕ) (S : Finset (Fin w)) : ℤ :=
  ((S.filter fun j => (r + j.val) % 2 = 0).card : ℤ) -
    ((S.filter fun j => (r + j.val) % 2 = 1).card : ℤ)

def rowOpt {w : ℕ} (masks : Finset (Finset (Fin w))) (first : Finset (Fin w)) :
    ℕ → Finset (Fin w) → ℤ → WithBot ℕ
  | 0, last, d =>
      if last = first ∧ d = rowImbalance 0 last then (last.card : WithBot ℕ) else ⊥
  | r + 1, last, d =>
      ((masks.filter fun prev => Disjoint prev last).sup fun prev =>
        rowOpt masks first r prev (d - rowImbalance (r + 1) last)) +
          (last.card : WithBot ℕ)

def transferValue (toric : Bool) (h w : ℕ) : WithBot ℕ :=
  let masks := rowMasks toric w
  masks.sup fun first =>
    (masks.filter fun last => toric = false ∨ Disjoint first last).sup fun last =>
      rowOpt masks first (h - 1) last 0

def gridEvaluation (toric : Bool) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    let U : Set (Fin (2 * m) × Fin (2 * n)) :=
      {p | (p.1.val + p.2.val) % 2 = 0}
    (bipartiteIndependenceNumber (grid toric (2 * m) (2 * n)) U Uᶜ : WithBot ℕ) =
      transferValue toric (2 * m) (2 * n)

def Claim : Prop :=
    completeBipartiteExample ∧
    (∀ (A : Type*) [Fintype A] (G : SimpleGraph A) (U V : Set A),
      G.IsBipartiteWith U V → U ∪ V = Set.univ → U.ncard = V.ncard →
      upperBounds G U V) ∧
    (gridEvaluation false ∨ gridEvaluation true)


theorem main : Claim := by
  sorry

end OMA.S_mo_141686
