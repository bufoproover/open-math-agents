import Mathlib

/-!
# Covering lemmas in Hochman's On self-similar sets with overlaps and inverse theorems for entropy

Source: https://mathoverflow.net/questions/328417
Credit: @bufoproover

The first question is whether the example in the post refutes both the
displayed inclusion in the proof of Lemma 3.7 and the conclusion of that
lemma. Take n = 12, m = 3, ℓ = 1, δ = 1/2, I = {0,1,2,3,4,5,6,7,8},
and J = {0,2,4,6,8,10,12}. The greedy construction of Lemma 3.6 repeatedly
selects the least remaining index i and removes the remaining indices
in [i,i+m]. It returns I' = {0,4,8} in this example.

All sets are finite sets of integers. The intervals are closed at both
ends; m denotes the difference of the endpoints, not the number of
integers in a block. A translate S − ℓ is the image under x ↦ x − ℓ.
Cardinalities and lengths in numerical bounds are read as real numbers.
Both I and J lie in [0,n]. Each block starting in I contains two points
of J and meets the density hypothesis. The union of J ∩ [i,i+m−ℓ] over
i in I' is {0,2,4,6,8,10}. For every J' contained in J, the intersection
J' ∩ (J' − ℓ) is empty. It neither contains that union nor attains the
positive lower bound (1−δ−ℓ/m)|I|. Membership in the displayed union
does not require x+ℓ to belong to J.

The second question concerns the marked inequality in the proof of
Lemma 3.8. The index sets I₁ and I₂ are disjoint, and I₁, I₂, J₁ and J₂
lie in [0,n]. For k = 1,2 each block starting in Iₖ contains at least
(1−δ)m points of Jₖ. In the first greedy selection, J₁' consists of
the points of J₁ in the blocks selected from I₁. The expression at the
marked substitution is |I₁| + |I₂| − δ|J₁'|/(1−δ). Even granting the
cited lower bound |J₁'| ≥ (1−δ)|I₁|, substituting it gives an upper bound,
|I₁| + |I₂| − δ|I₁|, not a lower bound. For 0 < δ < 1 the claimed
direction of that substitution holds only at equality. The statement
also records that admissible greedy data can make the expression
strictly smaller even than (1−δ)(|I₁|+|I₂|).
-/

namespace OMA.S_mo_328417

noncomputable def greedyStarts (m : ℤ) : ℕ → Finset ℤ → Finset ℤ
  | 0, _ => ∅
  | fuel + 1, s =>
      if h : s.Nonempty then
        let i := s.min' h
        insert i (greedyStarts m fuel (s \ Finset.Icc i (i + m)))
      else ∅

def lemma37Counterexample : Prop :=
  let n : ℤ := 12
  let m : ℤ := 3
  let ℓ : ℤ := 1
  let δ : ℝ := 1 / 2
  let I : Finset ℤ := Finset.Icc 0 8
  let I' := greedyStarts m I.card I
  let J : Finset ℤ := {0, 2, 4, 6, 8, 10, 12}
  let block := fun i : ℤ => Finset.Icc i (i + m)
  let U := I'.biUnion (fun i => J ∩ Finset.Icc i (i + m - ℓ))
  let bound := (1 - δ - (ℓ : ℝ) / (m : ℝ)) * (I.card : ℝ)
  0 < ℓ ∧ ℓ ≤ m ∧
  I ⊆ Finset.Icc 0 n ∧ J ⊆ Finset.Icc 0 n ∧
  I' = {0, 4, 8} ∧ I' ⊆ I ∧ I ⊆ I'.biUnion block ∧
  (∀ i ∈ I', ∀ j ∈ I', i ≠ j → Disjoint (block i) (block j)) ∧
  (∀ i ∈ I, (block i ∩ J).card = 2 ∧
    (1 - δ) * (m : ℝ) ≤ ((block i ∩ J).card : ℝ)) ∧
  U = {0, 2, 4, 6, 8, 10} ∧
  J ∩ J.image (fun x => x - ℓ) = ∅ ∧
  0 < bound ∧
  (∀ J' : Finset ℤ, J' ⊆ J →
    let A := J' ∩ J'.image (fun x => x - ℓ)
    A ⊆ J ∩ J.image (fun x => x - ℓ) ∧
    ¬ (U ⊆ A) ∧
    ¬ (bound ≤ (A.card : ℝ)))

def lemma38Hypotheses (n m : ℤ) (δ : ℝ) (I₁ I₂ J₁ J₂ : Finset ℤ) : Prop :=
  let ambient := Finset.Icc 0 n
  let block := fun i : ℤ => Finset.Icc i (i + m)
  0 ≤ n ∧ 0 < m ∧ 0 < δ ∧ δ < 1 ∧
  I₁ ⊆ ambient ∧ I₂ ⊆ ambient ∧ J₁ ⊆ ambient ∧ J₂ ⊆ ambient ∧
  Disjoint I₁ I₂ ∧
  (∀ i ∈ I₁, (1 - δ) * (m : ℝ) ≤ ((block i ∩ J₁).card : ℝ)) ∧
  (∀ i ∈ I₂, (1 - δ) * (m : ℝ) ≤ ((block i ∩ J₂).card : ℝ))

noncomputable def greedyPoints (m : ℤ) (I J : Finset ℤ) : Finset ℤ :=
  (greedyStarts m I.card I).biUnion (fun i => J ∩ Finset.Icc i (i + m))

theorem main :
    lemma37Counterexample ∧
    (∀ (n m : ℤ) (δ : ℝ) (I₁ I₂ J₁ J₂ : Finset ℤ),
      lemma38Hypotheses n m δ I₁ I₂ J₁ J₂ →
      let J₁' := greedyPoints m I₁ J₁
      let x : ℝ := J₁'.card
      let total := (I₁.card : ℝ) + (I₂.card : ℝ)
      let L := (1 - δ) * (I₁.card : ℝ)
      let lhs := total - (δ / (1 - δ)) * x
      let rhs := total - δ * (I₁.card : ℝ)
      L ≤ x →
      lhs ≤ rhs ∧ (rhs ≤ lhs ↔ x = L)) ∧
    (∃ (n m : ℤ) (δ : ℝ) (I₁ I₂ J₁ J₂ : Finset ℤ),
      lemma38Hypotheses n m δ I₁ I₂ J₁ J₂ ∧
      let J₁' := greedyPoints m I₁ J₁
      let x : ℝ := J₁'.card
      let total := (I₁.card : ℝ) + (I₂.card : ℝ)
      (1 - δ) * (I₁.card : ℝ) ≤ x ∧
      total - (δ / (1 - δ)) * x < (1 - δ) * total) := by
  sorry

end OMA.S_mo_328417
