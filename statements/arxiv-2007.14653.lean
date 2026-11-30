import Mathlib

/-!
# Relations between Abs-Normal NLPs and MPCCs. Part 2: Weak Constraint Qualifications

Source: https://arxiv.org/abs/2007.14653
Credit: @bufoproover

Is the full MPCC Guignard constraint qualification preserved when the
inequalities in the counterpart MPCC of an abs-normal NLP are replaced by
the absolute-value slack reformulation? The affirmative statement is that,
at every feasible point of the original counterpart MPCC satisfying
MPCC-GCQ, the slack counterpart satisfies MPCC-GCQ at every corresponding
feasible lift. This concerns the full feasible sets, not the individual
branch problems.

The dimensions are natural numbers, and each block of coordinates is
indexed by `Fin` of its dimension, starting at zero. The objective is
C^k on the open decision domain, and the three abs-normal constraint maps
are C^k on the product of that domain with the open switching-argument
domain, for an integer k at least one. The switching-argument domain is
invariant under coordinatewise multiplication by signatures with entries
in {-1, 0, 1}. The switching equation uniquely determines the switching
vector for each decision vector in its domain, and the derivative of the
switching map in its second argument is strictly lower triangular.

In the original MPCC, the switching vector is u − v, its coordinatewise
absolute value is u + v, and u and v are nonnegative and complementary
coordinatewise. Each inequality cI ≥ 0 in this MPCC becomes an equality
cI = a + b with a new nonnegative complementary pair a, b; the signed
slack is a − b. Both signs are allowed, and all feasible pairs satisfying
these equations are included in the quantifier over lifts.

MPCC-GCQ at a feasible point means equality of the nonpositive polars
of the contingent tangent cone and the MPCC linearized cone. The polar
is represented in the continuous dual, equivalently by the usual
Euclidean dot product in these finite-dimensional spaces. The linearized
cone differentiates all equalities and imposes derivative inequalities
only for active inequalities. For each complementary pair, the direction
of a zero entry paired with a positive entry must vanish; at a pair of
zeros the two directions must themselves be nonnegative and complementary.
No local or global minimizer is required.
-/

namespace OMA.S_arxiv_2007_14653

abbrev Vec (n : ℕ) := Fin n → ℝ

abbrev MPCCPoint (n s : ℕ) := Vec n × (Vec s × Vec s)

abbrev SlackPoint (n s m : ℕ) := MPCCPoint n s × (Vec m × Vec m)

variable {n s mE mI : ℕ}

def complementary {m : ℕ} (u v : Vec m) : Prop :=
  ∀ i, 0 ≤ u i ∧ 0 ≤ v i ∧ u i * v i = 0

def complementaryDirection {m : ℕ} (u v du dv : Vec m) : Prop :=
  ∀ i,
    (0 < u i → dv i = 0) ∧
    (0 < v i → du i = 0) ∧
    (u i = 0 → v i = 0 →
      0 ≤ du i ∧ 0 ≤ dv i ∧ du i * dv i = 0)

noncomputable def constraintArg (p : MPCCPoint n s) : Vec n × Vec s :=
  (p.1, p.2.1 + p.2.2)

def commonFeasible (D : Set (Vec n × Vec s))
    (cE : Vec n × Vec s → Vec mE) (cZ : Vec n × Vec s → Vec s) :
    Set (MPCCPoint n s) :=
  {p | constraintArg p ∈ D ∧
    cE (constraintArg p) = 0 ∧
    cZ (constraintArg p) = p.2.1 - p.2.2 ∧
    complementary p.2.1 p.2.2}

def originalFeasible (D : Set (Vec n × Vec s))
    (cE : Vec n × Vec s → Vec mE) (cI : Vec n × Vec s → Vec mI)
    (cZ : Vec n × Vec s → Vec s) : Set (MPCCPoint n s) :=
  {p | p ∈ commonFeasible D cE cZ ∧ ∀ i, 0 ≤ cI (constraintArg p) i}

def slackFeasible (D : Set (Vec n × Vec s))
    (cE : Vec n × Vec s → Vec mE) (cI : Vec n × Vec s → Vec mI)
    (cZ : Vec n × Vec s → Vec s) : Set (SlackPoint n s mI) :=
  {p | p.1 ∈ commonFeasible D cE cZ ∧
    cI (constraintArg p.1) = p.2.1 + p.2.2 ∧
    complementary p.2.1 p.2.2}

def commonLinearized (cE : Vec n × Vec s → Vec mE)
    (cZ : Vec n × Vec s → Vec s) (p : MPCCPoint n s) :
    Set (MPCCPoint n s) :=
  {d | fderiv ℝ cE (constraintArg p) (constraintArg d) = 0 ∧
    fderiv ℝ cZ (constraintArg p) (constraintArg d) = d.2.1 - d.2.2 ∧
    complementaryDirection p.2.1 p.2.2 d.2.1 d.2.2}

def originalLinearized (cE : Vec n × Vec s → Vec mE)
    (cI : Vec n × Vec s → Vec mI) (cZ : Vec n × Vec s → Vec s)
    (p : MPCCPoint n s) : Set (MPCCPoint n s) :=
  {d | d ∈ commonLinearized cE cZ p ∧
    ∀ i, cI (constraintArg p) i = 0 →
      0 ≤ fderiv ℝ cI (constraintArg p) (constraintArg d) i}

def slackLinearized (cE : Vec n × Vec s → Vec mE)
    (cI : Vec n × Vec s → Vec mI) (cZ : Vec n × Vec s → Vec s)
    (p : SlackPoint n s mI) : Set (SlackPoint n s mI) :=
  {d | d.1 ∈ commonLinearized cE cZ p.1 ∧
    fderiv ℝ cI (constraintArg p.1) (constraintArg d.1) = d.2.1 + d.2.2 ∧
    complementaryDirection p.2.1 p.2.2 d.2.1 d.2.2}

def negativePolar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) : Set (E →L[ℝ] ℝ) :=
  {l | ∀ d ∈ C, l d ≤ 0}

def mpccGCQ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F L : Set E) (p : E) : Prop :=
  negativePolar (tangentConeAt NNReal F p) = negativePolar L

def Claim : Prop :=
    ∀ (n s mE mI k : ℕ), 1 ≤ k →
    ∀ (Dx : Set (Vec n)) (Dz : Set (Vec s)),
    IsOpen Dx → IsOpen Dz →
    (∀ a ∈ Dz, ∀ σ : Vec s,
      (∀ i, σ i = -1 ∨ σ i = 0 ∨ σ i = 1) →
      (fun i => σ i * a i) ∈ Dz) →
    ∀ (f : Vec n → ℝ) (cE : Vec n × Vec s → Vec mE)
      (cI : Vec n × Vec s → Vec mI) (cZ : Vec n × Vec s → Vec s),
    ContDiffOn ℝ k f Dx →
    ContDiffOn ℝ k cE (Set.prod Dx Dz) →
    ContDiffOn ℝ k cI (Set.prod Dx Dz) →
    ContDiffOn ℝ k cZ (Set.prod Dx Dz) →
    (∀ q ∈ Set.prod Dx Dz, ∀ i j : Fin s, i ≤ j →
      fderiv ℝ cZ q (0, fun l : Fin s => if l = j then 1 else 0) i = 0) →
    (∀ x ∈ Dx, ∃! z : Vec s,
      (fun i => |z i|) ∈ Dz ∧ z = cZ (x, fun i => |z i|)) →
    ∀ p ∈ originalFeasible (Set.prod Dx Dz) cE cI cZ,
      mpccGCQ (originalFeasible (Set.prod Dx Dz) cE cI cZ)
        (originalLinearized cE cI cZ p) p →
      ∀ a b : Vec mI,
        (p, (a, b)) ∈ slackFeasible (Set.prod Dx Dz) cE cI cZ →
        mpccGCQ (slackFeasible (Set.prod Dx Dz) cE cI cZ)
          (slackLinearized cE cI cZ (p, (a, b))) (p, (a, b))

theorem main : Claim := by
  sorry

end OMA.S_arxiv_2007_14653
