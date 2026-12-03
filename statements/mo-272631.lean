import Mathlib

/-!
# Zero Range Process: Construction of Feller process by the generator

Source: https://mathoverflow.net/questions/272631
Credit: @bufoproover

For a finite set of sites S, is a bound on the increments of the jump-rate
function g needed to obtain a Feller process, not just on the configurations
with a fixed total number K of particles, but on the space of all
configurations with finitely many particles? The assertion is that no bound
on sup_k |g(k + 1) - g(k)|, with k ranging over the nonnegative integers,
is needed.

A configuration η assigns a nonnegative integer to each site. The sites
are embedded in an additive commutative group to interpret y - x.
The kernel p is doubly stochastic on S and translation invariant in the
sense that pairs with the same displacement have the same kernel entry.
The rate function g is nondecreasing, takes finite nonnegative real
values, and satisfies g(0) = 0. In the displayed generator in the source,
the rate factor f(η(x)) is read as g(η(x)), and the difference of test
function values is read as f(η^{x,y}) - f(η). The sum is over all ordered
pairs x, y in S. The configuration η^{x,y} moves one particle from x to y
and is unchanged if x = y or x is empty.

For every nonnegative integer K, the K-sector consists of configurations
whose occupancies sum to K. On each sector the transition matrices are
the row-stochastic exponentials of the finite generator matrix, whose
columns are obtained by applying the jump formula to the state indicators.
For finite S every configuration has finitely many particles. On this
full discrete configuration space, a solution is a strongly continuous
positive contraction semigroup on the real functions vanishing at
infinity, with the supremum norm, acting on each sector by those
transition matrices. Its generator is the displayed jump formula on
the domain of functions for which the formula also vanishes at infinity;
the generator limit is taken in supremum norm as time decreases to zero.
-/

namespace OMA.S_mo_272631

open scoped BigOperators NNReal ZeroAtInfty

abbrev Config (S : Type*) := S → ℕ

abbrev Sector (S : Type*) [Fintype S] (K : ℕ) :=
  {η : Config S // (∑ x : S, η x) = K}

noncomputable def sectorFintype (S : Type*) [Fintype S] [DecidableEq S]
    (K : ℕ) : Fintype (Sector S K) := by
  let e : Sector S K → (S → Fin (K + 1)) := fun η x =>
    ⟨η.val x, Nat.lt_succ_of_le (calc
      η.val x ≤ ∑ y : S, η.val y :=
        Finset.single_le_sum (f := η.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
      _ = K := η.property)⟩
  refine Fintype.ofInjective e ?_
  intro a b h
  apply Subtype.ext
  funext x
  exact congrArg (fun v : S → Fin (K + 1) => (v x).val) h

def move {S : Type*} [DecidableEq S] (η : Config S) (x y : S) : Config S :=
  if x = y ∨ η x = 0 then η
  else fun z => if z = x then η z - 1 else if z = y then η z + 1 else η z

noncomputable def jumpGenerator {S : Type*} [Fintype S] [DecidableEq S]
    (p : Matrix S S ℝ) (g : ℕ → ℝ≥0) (f : Config S → ℝ) (η : Config S) : ℝ :=
  ∑ x : S, ∑ y : S, p x y * (g (η x) : ℝ) * (f (move η x y) - f η)

noncomputable def sectorGenerator {S : Type*} [Fintype S] [DecidableEq S]
    (p : Matrix S S ℝ) (g : ℕ → ℝ≥0) (K : ℕ) :
    Matrix (Sector S K) (Sector S K) ℝ := by
  classical
  exact Matrix.of fun η ξ =>
    jumpGenerator p g (fun ζ => if ζ = ξ.val then 1 else 0) η.val

theorem main :
    ∀ (S G : Type*) [Fintype S] [DecidableEq S] [AddCommGroup G]
      (site : S ↪ G) (p : Matrix S S ℝ) (g : ℕ → ℝ≥0),
      p ∈ doublyStochastic ℝ S →
      (∀ x y x' y' : S, site y - site x = site y' - site x' → p x y = p x' y') →
      Monotone g →
      g 0 = 0 →
      letI : TopologicalSpace (Config S) := ⊥
      ∃ T : ℝ≥0 → (C₀(Config S, ℝ) →L[ℝ] C₀(Config S, ℝ)),
        (∀ f, T 0 f = f) ∧
        (∀ s t f, T (s + t) f = T s (T t f)) ∧
        (∀ f, Continuous (fun t => T t f)) ∧
        (∀ t f, ‖T t f‖ ≤ ‖f‖) ∧
        (∀ t f, (∀ η, 0 ≤ f η) → ∀ η, 0 ≤ T t f η) ∧
        (∀ (K : ℕ) (t : ℝ≥0),
          letI : Fintype (Sector S K) := sectorFintype S K
          letI : DecidableEq (Sector S K) := Classical.decEq _
          let P : Matrix (Sector S K) (Sector S K) ℝ :=
            NormedSpace.exp ((t : ℝ) • sectorGenerator p g K)
          P ∈ Matrix.rowStochastic ℝ (Sector S K) ∧
            ∀ (f : C₀(Config S, ℝ)) (η : Sector S K),
              T t f η.val = P.mulVec (fun ξ => f ξ.val) η) ∧
        (∀ f h : C₀(Config S, ℝ),
          HasDerivWithinAt (fun t : ℝ => T (Real.toNNReal t) f) h (Set.Ici 0) 0 ↔
            ∀ η : Config S, h η = jumpGenerator p g f η) := by
  sorry

end OMA.S_mo_272631
