import Mathlib

/-!
# Vanishing of finite difference operators by composition under a cyclic condition

Source: https://mathoverflow.net/questions/209676
Credit: @bufoproover

For every integer `n ≥ 1`, let `f₁, …, fₙ` be real-valued functions on a
common domain `Y`, and let `D₁, …, Dₙ` be finite difference operators on
these functions, interpreted as additive endomorphisms as in the source's
hand expansions. Assume:

1. `Dᵢ fᵢ = 0` for every `i`.
2. `Dᵢ Dⱼ = Dⱼ Dᵢ` for every `i, j`.
3. For every `i` and all functions `g, h`,
   `Dᵢ (g * h) = g * Dᵢ h + h * Dᵢ g + Dᵢ g * Dᵢ h`.
4. For every `m ≥ 1` and every sequence `i₁, …, iₘ` from `{1, …, n}`,
   the product of `D_{iₖ} f_{iₖ₊₁}` for `k = 1, …, m` is zero, where
   `iₘ₊₁ = i₁`. Repeated indices are allowed.

The proposed identity (1) is `D₁ ⋯ Dₙ (f₁ ⋯ fₙ) = 0`. The source treats
`n = 1, 2, 3` by hand and asks whether (1) can be proved automatically
for every positive `n`, for example by expanding with the product rule
and taking the cyclic condition into account.

Function operations and vanishing are pointwise on `Y`. Lean's `Fin n`
indexes `1, …, n` in order, starting at zero. A cyclic sequence is
represented by a head and a possibly empty tail; the closing edge is
included even for a singleton. Composition has `D₁` outermost.

For the automation question, `symbolicCheck` is one uniform finite check.
Writing `Tᵢ = I + Dᵢ`, the product rule makes `Tᵢ` multiplicative, and
expanding the composition gives a signed sum over subsets `s` of the
indices, with sign `(-1)^(n - |s|)`. At a fixed point of evaluation the
table for factor `j` records the value of `fⱼ` after applying the `Tᵢ`
for `i ∈ s`. Each such table is a linear combination of its Boolean
level-set indicators. Passing to an indicator creates no new dependency
edges: at `s`, an edge `i → j` means that inserting `i` changes the
table for factor `j`. The cyclic condition excludes directed cycles
at every `s`, which the check tests by searching for a strictly increasing
rank along every edge. It also tests the diagonal vanishing condition.
For every admissible Boolean table the check computes the expanded
integer sum, interpreting `false` as zero and `true` as one.

Success means that this computation returns `true` for every positive
`n` and is equivalent to the operator identity under (i)–(iv). In
particular, testing Boolean tables loses no necessary cases: an
admissible Boolean table itself gives an operator instance on the cube,
with `Tᵢ` acting by precomposition with insertion of `i`.
-/

namespace OMA.S_mo_209676

open scoped BigOperators

def allFinite {α : Type*} [Fintype α] (p : α → Bool) : Bool :=
  (Finset.univ.filter (fun a => p a = false)).card == 0

def symbolicCheck (n : ℕ) : Bool :=
  allFinite fun (b : Fin n → Finset (Fin n) → Bool) =>
    let diagonal := allFinite fun (s : Finset (Fin n)) =>
      allFinite fun (i : Fin n) => b i (insert i s) == b i s
    let acyclic := allFinite fun (s : Finset (Fin n)) =>
      !(allFinite fun (rank : Fin n → Fin n) =>
        !(allFinite fun (i : Fin n) =>
          allFinite fun (j : Fin n) =>
            (b j (insert i s) == b j s) || decide (rank i < rank j)))
    if diagonal && acyclic then
      (∑ s : Finset (Fin n), (-1 : ℤ) ^ (n - s.card) *
        (∏ j : Fin n, if b j s then (1 : ℤ) else 0)) == 0
    else true

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      symbolicCheck n = true ∧
        (symbolicCheck n = true ↔
          (∀ {Y : Type*} (D : Fin n → AddMonoid.End (Y → ℝ))
            (f : Fin n → Y → ℝ),
            (∀ i, D i (f i) = 0) →
            (∀ i j, Commute (D i) (D j)) →
            (∀ (i : Fin n) (g h : Y → ℝ),
              D i (g * h) = g * D i h + h * D i g + D i g * D i h) →
            (∀ (i : Fin n) (tail : List (Fin n)),
              (List.zipWith (fun j k => D j (f k)) (i :: tail) (tail ++ [i])).prod = 0) →
            (List.ofFn D).prod (∏ i, f i) = 0)) := by
  sorry

end OMA.S_mo_209676
