import Mathlib

/-!
# Analysis of coefficients for quickly vanishing analytic vector field

Source: https://mathoverflow.net/questions/368982
Credit: @bufoproover

For n = 3 or n = 4, consider a real-analytic vector field u on all of ℝⁿ
with values in ℝⁿ. Its i-th component near the origin is the sum over
j ∈ ℕ₀ⁿ of c i j times ∏ k, xₖ ^ jₖ. The series need only converge locally.
The field must have zero divergence everywhere, and for every multi-index α
and every nonnegative integer K there must be a constant C depending only on
α and K such that ‖∂^α u(x)‖ ≤ C (1 + ‖x‖)^(-K) for all x ∈ ℝⁿ.
Both norms are Euclidean, and coordinates and components are indexed by
`Fin n`, so there are four components when n = 4. The decay requirement
includes α = 0 and K = 0 and is expressed by `SchwartzMap`.

The question asks for necessary and sufficient requirements on the origin
coefficients. The criterion here uses an array a q and a positive cube
radius at every rational center q. The origin array must be c, the open
cubes must cover ℝⁿ, and the component series in powers of x − q must be
summable in their respective cubes. Their sums must agree at every rational
point in each overlap. At each center the formal divergence coefficients
must vanish: for every j, ∑ i, (jᵢ + 1) a q i (j + eᵢ) = 0, where eᵢ is the
i-th unit multi-index. For every α and K, the Euclidean norm of the vector
with components α! a q i α, multiplied by (1 + ‖q‖)^K, must be bounded
uniformly over rational q. Here α! is the product of the coordinate factorials.
-/

namespace OMA.S_mo_368982

open scoped BigOperators

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev MultiIndex (n : ℕ) := Fin n → ℕ
abbrev Coefficients (n : ℕ) := Fin n → MultiIndex n → ℝ
abbrev RationalPoint (n : ℕ) := Fin n → ℚ

noncomputable def realPoint {n : ℕ} (q : RationalPoint n) : Vec n :=
  WithLp.toLp 2 (fun i : Fin n => (q i : ℝ))

def InCube {n : ℕ} (q : Vec n) (r : ℝ) (x : Vec n) : Prop :=
  ∀ k : Fin n, |x.ofLp k - q.ofLp k| < r

noncomputable def seriesTerm {n : ℕ} (c : Coefficients n) (q x : Vec n)
    (i : Fin n) (j : MultiIndex n) : ℝ :=
  c i j * (∏ k : Fin n, (x.ofLp k - q.ofLp k) ^ (j k))

def Realizable {n : ℕ} (c : Coefficients n) : Prop :=
  ∃ u : SchwartzMap (Vec n) (Vec n),
    AnalyticOnNhd ℝ (fun x : Vec n => u x) Set.univ ∧
    (∀ x : Vec n,
      (∑ i : Fin n,
        (fderiv ℝ (fun y : Vec n => u y) x
          (WithLp.toLp 2 (Pi.single i (1 : ℝ)))).ofLp i) = 0) ∧
    (∃ r : ℝ, 0 < r ∧
      ∀ x : Vec n, InCube 0 r x → ∀ i : Fin n,
        HasSum (seriesTerm c 0 x i) ((u x).ofLp i))

def CoefficientCriterion {n : ℕ} (c : Coefficients n) : Prop :=
  ∃ (a : RationalPoint n → Coefficients n) (r : RationalPoint n → ℝ),
    a 0 = c ∧
    (∀ q : RationalPoint n, 0 < r q) ∧
    (∀ x : Vec n, ∃ q : RationalPoint n, InCube (realPoint q) (r q) x) ∧
    (∀ (q : RationalPoint n) (x : Vec n),
      InCube (realPoint q) (r q) x → ∀ i : Fin n,
        Summable (seriesTerm (a q) (realPoint q) x i)) ∧
    (∀ p q z : RationalPoint n,
      InCube (realPoint p) (r p) (realPoint z) →
      InCube (realPoint q) (r q) (realPoint z) →
      ∀ i : Fin n,
        (∑' j, seriesTerm (a p) (realPoint p) (realPoint z) i j) =
        (∑' j, seriesTerm (a q) (realPoint q) (realPoint z) i j)) ∧
    (∀ (q : RationalPoint n) (j : MultiIndex n),
      (∑ i : Fin n, ((j i : ℝ) + 1) * a q i (j + Pi.single i 1)) = 0) ∧
    (∀ (α : MultiIndex n) (K : ℕ), ∃ C : ℝ, ∀ q : RationalPoint n,
      (1 + ‖realPoint q‖) ^ K *
        ‖(WithLp.toLp 2 (fun i : Fin n =>
          (∏ k : Fin n, (Nat.factorial (α k) : ℝ)) * a q i α) : Vec n)‖ ≤ C)

theorem main : ∀ n : ℕ, (n = 3 ∨ n = 4) → ∀ c : Coefficients n,
    Realizable c ↔ CoefficientCriterion c := by
  sorry

end OMA.S_mo_368982
