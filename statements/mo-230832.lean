import Mathlib

/-!
# A quantitative version of Pełczyński's property ($V^{*}$)

Source: https://mathoverflow.net/questions/230832
Credit: @bufoproover

Question 1 asks whether there is a Banach space X with the original
Pełczyński property (V*) but without its quantitative version. The statement
asserts that such a space exists, with the scalar field fixed throughout to
be either real or complex.

Write B_E for the closed unit ball of E. For a bounded subset A of X,
wk_X(A) is the supremum, over the weak-star closure of the canonical image
of A in the continuous bidual X**, of the norm distance to the canonical
image of X. The empty-set supremum in this definition is zero. For an operator
T : Y → X, meaning a continuous linear map, wk_X(T) means wk_X(T(B_Y)).

For an operator S : E → F, uc(S) is the supremum of limsup_n ‖S(x_n)‖
over sequences indexed by the natural numbers starting at zero such that
each x_n belongs to B_E and, for every continuous linear functional f on E,
the scalar series with terms ‖f(x_n)‖ is summable. The unit-ball bound is
on each term separately.

The original property (V*) is stated in operator form: for every Banach
space Y and operator T : Y → X, if the adjoint T* sends every weakly
unconditionally Cauchy series in X* to an unconditionally norm-convergent
series in Y*, then T(B_Y) has compact weak closure in X. Here T* acts by
precomposition with T, and unconditional convergence is convergence of
the net of finite partial sums.

The quantitative property requires one real constant C > 0 such that
wk_X(T) ≤ C · uc(T*) for every Banach space Y and every operator T : Y → X.
A solution is a Banach space with the original property for which no such
constant exists.
-/

namespace OMA.S_mo_230832

variable {𝕜 : Type} [RCLike 𝕜]
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

def WeaklyUnconditionallyCauchy (x : ℕ → X) : Prop :=
  ∀ f : StrongDual 𝕜 X, Summable (fun n => ‖f (x n)‖)

noncomputable def uc (S : X →L[𝕜] Y) : ℝ :=
  sSup {r : ℝ | ∃ x : ℕ → X,
    WeaklyUnconditionallyCauchy (𝕜 := 𝕜) x ∧
    (∀ n, x n ∈ Metric.closedBall (0 : X) 1) ∧
    r = Filter.limsup (fun n => ‖S (x n)‖) Filter.atTop}

def weakStarClosure (A : Set X) : Set (WeakDual 𝕜 (StrongDual 𝕜 X)) :=
  closure ((fun x : X =>
    show WeakDual 𝕜 (StrongDual 𝕜 X) from
      NormedSpace.inclusionInDoubleDual 𝕜 X x) '' A)

noncomputable def wk (A : Set X) : ℝ :=
  sSup {r : ℝ | ∃ z : StrongDual 𝕜 (StrongDual 𝕜 X),
    (show WeakDual 𝕜 (StrongDual 𝕜 X) from z) ∈ weakStarClosure (𝕜 := 𝕜) A ∧
    r = Metric.infDist z (Set.range (fun x : X => NormedSpace.inclusionInDoubleDual 𝕜 X x))}

noncomputable def banachAdjoint (T : Y →L[𝕜] X) :
    StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y :=
  (ContinuousLinearMap.compL 𝕜 Y X 𝕜).flip T

def HasVStar.{u} (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (T : F →L[𝕜] E),
    (∀ f : ℕ → StrongDual 𝕜 E, WeaklyUnconditionallyCauchy (𝕜 := 𝕜) f →
      Summable (fun n => banachAdjoint T (f n))) →
    IsCompact (closure ((fun x : E => toWeakSpace 𝕜 E x) ''
      (T '' Metric.closedBall (0 : F) 1)))

def HasQuantitativeVStar.{u} (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
      (T : F →L[𝕜] E),
      wk (𝕜 := 𝕜) (T '' Metric.closedBall (0 : F) 1) ≤ C * uc (banachAdjoint T)

theorem main :
    ∀ (K : Type) [RCLike K],
      ∃ (E : Type*) (g : NormedAddCommGroup E),
        letI : NormedAddCommGroup E := g
        ∃ s : NormedSpace K E,
          letI : NormedSpace K E := s
          CompleteSpace E ∧ HasVStar (𝕜 := K) E ∧ ¬ HasQuantitativeVStar (𝕜 := K) E := by
  sorry

end OMA.S_mo_230832
