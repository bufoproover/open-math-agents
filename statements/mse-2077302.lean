import Mathlib

/-!
# Property of Solutions to Two Correlated Optimization Problems

Source: https://math.stackexchange.com/questions/2077302/property-of-solutions-to-two-correlated-optimization-problems
Credit: @bufoproover

Fix real parameters `v0 > w0 > 0` and `p > h > 0`. The indices are
`w ∈ [0,w0]` for `X` and `v ∈ [0,v0]` for `Y`, including both endpoints.

At `w`, set `X(w)` to `−∞` if there is no pair consisting of a real
`x ≥ 0` and an index `v ∈ [0,v0]` with finite `Y(v)` such that
`Y(v) + p − v ≤ x ≤ Y(v) + p − h − w`. Otherwise, choose a maximizer
over all real `x ≥ 0` of the integral over `[0,v0]`, divided by `v0`,
of the indicator of `x + v − p − Y(v) ≥ 0` times the positive part
of `Y(v) + p − h − x − w`.

At `v`, set `Y(v)` to `−∞` if there is no pair consisting of a real
`y ≥ 0` and an index `w ∈ [0,w0]` with finite `X(w)` such that
`X(w) − p + h + w ≤ y ≤ X(w) − p + v`. Otherwise, choose a maximizer
over all real `y ≥ 0` of the integral over `[0,w0]`, divided by `w0`,
of the indicator of `y + p − h − X(w) − w ≥ 0` times the positive
part of `X(w) + v − p − y`.

An indicator equals one when its condition holds and zero otherwise.
The positive part of `t` is `max t 0`. The bottom element of `WithBot ℝ`
represents `−∞`; it cannot witness feasibility and contributes zero
to either integrand. Feasibility uses the closed inequalities, not
strict positivity of the payoff. The source does not specify an
integration theory. Here the integrals are Lebesgue interval integrals,
and the payoff integrand must be integrable for every nonnegative trial
action whenever the maximization branch applies. There is no separate
measurability or monotonicity requirement on the selections. A solution
satisfies both equations pointwise, with arbitrary choices among tied
maximizers. Values outside the index intervals are irrelevant.

The truncated-affine conjecture is that nonnegative `a, b, c, d` depending
only on `p, h, v0, w0` give the following formulas for every solution.
Wherever `X(w)` is nonnegative, it equals `c − d*w` for `w ≤ c/d` and
zero for `w > c/d`. Wherever `Y(v)` is nonnegative, it equals zero
for `v ≤ −a/b` and `a + b*v` for `v > −a/b`. Zero slopes are interpreted
by continuous extension as the constants `c` and `a`, respectively.
The stated signs are retained: when `d > 0`, the source's suggested
case `c/d < 0` cannot occur.

The separate nonnegativity question is stated for arbitrary solutions,
without assuming either shape. The action `X(w)` is nonnegative exactly
when some `v ∈ [0,v0]` has `v ≥ h + w` and finite `Y(v) ≥ h + w − p`.
The action `Y(v)` is nonnegative exactly when some `w ∈ [0,w0]` has
`v ≥ h + w` and finite `X(w) ≥ p − v`. These are solution-dependent
criteria. The statement also records that at some admissible parameter
values neither side has a nonnegativity region common to all solutions,
so parameter-only cutoffs cannot answer the question in general.
-/

namespace OMA.S_mse_2077302

open MeasureTheory intervalIntegral

def ValidParameters (p h v0 w0 : ℝ) : Prop :=
  0 < w0 ∧ w0 < v0 ∧ 0 < h ∧ h < p

def sellerFeasible (p h v0 : ℝ) (Y : ℝ → WithBot ℝ) (w : ℝ) : Prop :=
  ∃ v ∈ Set.Icc 0 v0, ∃ y x : ℝ,
    Y v = (y : WithBot ℝ) ∧ 0 ≤ x ∧ y + p - v ≤ x ∧ x ≤ y + p - h - w

def buyerFeasible (p h w0 : ℝ) (X : ℝ → WithBot ℝ) (v : ℝ) : Prop :=
  ∃ w ∈ Set.Icc 0 w0, ∃ x y : ℝ,
    X w = (x : WithBot ℝ) ∧ 0 ≤ y ∧ x - p + h + w ≤ y ∧ y ≤ x - p + v

noncomputable def sellerIntegrand (p h : ℝ) (Y : ℝ → WithBot ℝ)
    (x w v : ℝ) : ℝ :=
  WithBot.recBotCoe (C := fun _ => ℝ) 0
    (fun y =>
      Set.indicator (Set.Ici (0 : ℝ)) (fun _ => (1 : ℝ)) (x + v - p - y) *
        posPart (y + p - h - x - w))
    (Y v)

noncomputable def buyerIntegrand (p h : ℝ) (X : ℝ → WithBot ℝ)
    (y v w : ℝ) : ℝ :=
  WithBot.recBotCoe (C := fun _ => ℝ) 0
    (fun x =>
      Set.indicator (Set.Ici (0 : ℝ)) (fun _ => (1 : ℝ)) (y + p - h - x - w) *
        posPart (x + v - p - y))
    (X w)

noncomputable def sellerPayoff (p h v0 : ℝ) (Y : ℝ → WithBot ℝ)
    (x w : ℝ) : ℝ :=
  (1 / v0) * (∫ v in (0 : ℝ)..v0, sellerIntegrand p h Y x w v)

noncomputable def buyerPayoff (p h w0 : ℝ) (X : ℝ → WithBot ℝ)
    (y v : ℝ) : ℝ :=
  (1 / w0) * (∫ w in (0 : ℝ)..w0, buyerIntegrand p h X y v w)

def IsSolution (p h v0 w0 : ℝ) (X Y : ℝ → WithBot ℝ) : Prop :=
  (∀ w ∈ Set.Icc 0 w0,
    WithBot.recBotCoe (C := fun _ => Prop)
      (¬ sellerFeasible p h v0 Y w)
      (fun x =>
        sellerFeasible p h v0 Y w ∧
        (∀ t : ℝ, 0 ≤ t → IntervalIntegrable (sellerIntegrand p h Y t w) volume 0 v0) ∧
        0 ≤ x ∧ IsMaxOn (fun t => sellerPayoff p h v0 Y t w) (Set.Ici 0) x)
      (X w)) ∧
  (∀ v ∈ Set.Icc 0 v0,
    WithBot.recBotCoe (C := fun _ => Prop)
      (¬ buyerFeasible p h w0 X v)
      (fun y =>
        buyerFeasible p h w0 X v ∧
        (∀ t : ℝ, 0 ≤ t → IntervalIntegrable (buyerIntegrand p h X t v) volume 0 w0) ∧
        0 ≤ y ∧ IsMaxOn (fun t => buyerPayoff p h w0 X t v) (Set.Ici 0) y)
      (Y v))

noncomputable def sellerShape (c d w : ℝ) : ℝ := by
  classical
  exact if d = 0 then c else if w ≤ c / d then c - d * w else 0

noncomputable def buyerShape (a b v : ℝ) : ℝ := by
  classical
  exact if b = 0 then a else if v ≤ -a / b then 0 else a + b * v

def Claim : Prop :=
    (∀ p h v0 w0 : ℝ, ValidParameters p h v0 w0 →
      ∃ a b c d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
        ∀ X Y : ℝ → WithBot ℝ, IsSolution p h v0 w0 X Y →
          (∀ w ∈ Set.Icc 0 w0, ∀ x : ℝ,
            X w = (x : WithBot ℝ) → x = sellerShape c d w) ∧
          (∀ v ∈ Set.Icc 0 v0, ∀ y : ℝ,
            Y v = (y : WithBot ℝ) → y = buyerShape a b v)) ∧
    (∀ p h v0 w0 : ℝ, ValidParameters p h v0 w0 →
      ∀ X Y : ℝ → WithBot ℝ, IsSolution p h v0 w0 X Y →
        (∀ w ∈ Set.Icc 0 w0, 0 ≤ X w ↔
          ∃ v ∈ Set.Icc 0 v0, ∃ y : ℝ,
            Y v = (y : WithBot ℝ) ∧ h + w ≤ v ∧ h + w - p ≤ y) ∧
        (∀ v ∈ Set.Icc 0 v0, 0 ≤ Y v ↔
          ∃ w ∈ Set.Icc 0 w0, ∃ x : ℝ,
            X w = (x : WithBot ℝ) ∧ h + w ≤ v ∧ p - v ≤ x)) ∧
    (∃ p h v0 w0 : ℝ, ValidParameters p h v0 w0 ∧
      (¬ ∃ S : Set ℝ, ∀ X Y : ℝ → WithBot ℝ, IsSolution p h v0 w0 X Y →
        ∀ w ∈ Set.Icc 0 w0, 0 ≤ X w ↔ w ∈ S) ∧
      (¬ ∃ T : Set ℝ, ∀ X Y : ℝ → WithBot ℝ, IsSolution p h v0 w0 X Y →
        ∀ v ∈ Set.Icc 0 v0, 0 ≤ Y v ↔ v ∈ T))


theorem main : Claim := by
  sorry

end OMA.S_mse_2077302
