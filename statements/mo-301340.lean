import Mathlib

/-!
# Probability of having complete conversion in a box of three different object with interaction rules

Source: https://mathoverflow.net/questions/301340
Credit: @bufoproover

Start with `n₀` objects of each of the types A, B, and C, where `n₀` is
a natural number, and no objects of the other types. At each draw, choose
uniformly from the unordered pairs of distinct individual objects currently
in the box. The two objects may have the same type. The only combining rules
are A + B → AB, B + C → BC, C + A → CA, AB + C → ABC, BC + A → ABC,
and CA + B → ABC. The rules are commutative and irreversible: a combining
pair is removed and replaced by its product, and any other draw leaves the
box unchanged.

The process stops when no pair can combine. What is the probability that
the final box contains exactly `n₀` objects of type ABC and nothing else?
The empty initial box counts as success when `n₀ = 0`.

The count indices 0 through 6 stand for A, B, C, AB, BC, CA, and ABC,
respectively. The rules are indexed from 0 through 5 in the order above.
Terminal states are kept fixed when counting the probability after a given
number of draws. The exact answer is expressed by a rational recurrence
that skips noncombining draws: each enabled rule is weighted by the product
of its two reactant counts, and the weights are normalized by their sum.
Each enabled reaction removes two objects and adds one, so the current
object count bounds the number of reactions remaining.
-/

namespace OMA.S_mo_301340

open scoped BigOperators

abbrev Counts := Fin 7 → ℕ

def rule : Fin 6 → Fin 7 × Fin 7 × Fin 7 :=
  ![(0, 1, 3), (1, 2, 4), (2, 0, 5), (3, 2, 6), (4, 0, 6), (5, 1, 6)]

def objectCount (s : Counts) : ℕ :=
  s 0 + s 1 + s 2 + s 3 + s 4 + s 5 + s 6

def weight (s : Counts) (r : Fin 6) : ℕ :=
  s (rule r).1 * s (rule r).2.1

def totalWeight (s : Counts) : ℕ :=
  ∑ r : Fin 6, weight s r

def react (s : Counts) (r : Fin 6) : Counts := fun i =>
  if i = (rule r).1 ∨ i = (rule r).2.1 then s i - 1
  else if i = (rule r).2.2 then s i + 1
  else s i

def initial (n₀ : ℕ) : Counts :=
  ![n₀, n₀, n₀, 0, 0, 0, 0]

def target (n₀ : ℕ) : Counts :=
  ![0, 0, 0, 0, 0, 0, n₀]

def targetIndicator (t s : Counts) : ℚ :=
  if (List.finRange 7).all (fun i => s i == t i) then 1 else 0

def drawProbability (t : Counts) : ℕ → Counts → ℚ
  | 0, s => targetIndicator t s
  | m + 1, s =>
      let pairs := (objectCount s).choose 2
      if pairs = 0 then targetIndicator t s
      else
        (((pairs - totalWeight s : ℕ) : ℚ) * drawProbability t m s +
          (∑ r : Fin 6, (weight s r : ℚ) * drawProbability t m (react s r))) /
          (pairs : ℚ)

def conversionProbabilityAux (t : Counts) : ℕ → Counts → ℚ
  | 0, s => targetIndicator t s
  | m + 1, s =>
      if totalWeight s = 0 then targetIndicator t s
      else
        (∑ r : Fin 6,
          if weight s r = 0 then 0
          else (weight s r : ℚ) * conversionProbabilityAux t m (react s r)) /
          (totalWeight s : ℚ)

def conversionProbability (t s : Counts) : ℚ :=
  conversionProbabilityAux t (objectCount s) s

theorem main :
    ∀ n₀ : ℕ,
      Filter.Tendsto
        (fun m : ℕ => (drawProbability (target n₀) m (initial n₀) : ℝ))
        Filter.atTop
        (nhds (conversionProbability (target n₀) (initial n₀) : ℝ)) := by
  sorry

end OMA.S_mo_301340
