import Mathlib

/-!
# Functions preserving almost disjoint of partitions

Source: https://mathoverflow.net/questions/362487
Credit: @bufoproover

A family of sequences is almost disjoint if, for every value `j`, the set of
coordinates at which every member of the family has value `j` is finite.
This is a condition on the intersection over the whole family, not a
pairwise condition. For binary sequences the two values are `false` and
`true`, representing 0 and 1.

Use `ℕ → Bool` for Cantor space, with coordinates indexed from zero, the
product topology of the discrete two-point space, and its Borel measurable
structure. A map `Γ` from Cantor space to itself preserves almost disjointness
if the set image of every almost-disjoint family is almost disjoint.

The source asks for a simple analytic proof of the following claim. If `Γ`
is Borel and preserves almost disjointness, there is a subset `P` of a
nonempty clopen set `U` that is dense in `U` and on which `Γ` is bitwise
in the stated sense: there is a cutoff `N` such that for every output
coordinate `n ≥ N`, there are an input coordinate `m` and a unary Boolean
function `g` with `Γ(x)(n) = g(x(m))` for every `x` in `P`.
-/

namespace OMA.S_mo_362487

def AlmostDisjointFamily (A : Set (ℕ → Bool)) : Prop :=
  ∀ j : Bool, Set.Finite {n : ℕ | ∀ x ∈ A, x n = j}

theorem main :
    ∀ Γ : (ℕ → Bool) → (ℕ → Bool),
      Measurable Γ →
      (∀ A : Set (ℕ → Bool),
        AlmostDisjointFamily A → AlmostDisjointFamily (Set.image Γ A)) →
      ∃ (U P : Set (ℕ → Bool)) (N : ℕ),
        U.Nonempty ∧ IsClopen U ∧ P ⊆ U ∧ U ⊆ closure P ∧
          ∀ n : ℕ, N ≤ n →
            ∃ (m : ℕ) (g : Bool → Bool), ∀ x ∈ P, Γ x n = g (x m) := by
  sorry

end OMA.S_mo_362487
