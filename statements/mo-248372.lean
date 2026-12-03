import Mathlib

/-!
# Non-invariant Lagrangian on SU(n)

Source: https://mathoverflow.net/questions/248372/non-invariant-lagrangian-on-sun
Credit: @bufoproover

Given G in SU(n), let J(U) be the squared modulus of the trace pairing
Tr(U†G). The Lagrangian is the pairing of the velocity with the gradient
given in the post:
∇J(U) = Tr(G†U) G − Tr(GU†) U G† U.
The pairing in the real-valued Lagrangian is Re Tr(V† ∇J(U)) for velocity V.
The velocity is constrained by U̇(t) = (A + w(t) B) U(t), where A and B
generate the real Lie algebra of traceless skew-Hermitian matrices under
the commutator bracket. Find the stationary curves, or an equation
characterizing them and their controls.

Here n is positive, matrix indices run from 0 to n − 1, and † denotes
conjugate transpose. The action is the integral of the Lagrangian on
[0,T] for arbitrary T > 0. Controls are real and Lebesgue integrable on
this interval. Trajectories take values in SU(n) and satisfy the control
equation pointwise, with one-sided derivatives at the endpoints.

The variation in the post fixes U(0), but the post does not specify
whether U(T) is fixed. Both conventions are stated here. Stationarity
means that the action has derivative zero at parameter zero. With both
endpoints fixed, this is tested on all locally admissible families
through the given control and trajectory that preserve both endpoints.
With only the initial endpoint fixed, it is tested on trajectories
driven by w + ε η for interval-integrable real directions η, preserving
U(0), whenever the family is admissible near ε = 0.

With both endpoints fixed every admissible pair is stationary. With the
terminal endpoint free, the criterion is that the real differential
of J at U(T) annihilate U(T) U(t)† B U(t) for every t in [0,T].
-/

namespace OMA.S_mo_248372

open MeasureTheory
open scoped Matrix.Norms.Frobenius

abbrev MatC (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

def InSU (U : MatC n) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ U.det = 1

def GeneratesSU (A B : MatC n) : Prop :=
  letI : LieRing (MatC n) := LieRing.ofAssociativeRing
  letI : LieAlgebra ℝ (MatC n) := by
    apply @LieAlgebra.ofAssociativeAlgebra <;> infer_instance
  (↑(LieSubalgebra.lieSpan ℝ (MatC n) ({A, B} : Set (MatC n))) : Set (MatC n)) =
    {X : MatC n | X ∈ skewAdjoint (MatC n) ∧ X.trace = 0}

noncomputable def cost (G U : MatC n) : ℝ :=
  Complex.normSq (Matrix.trace (U.conjTranspose * G))

noncomputable def gradientFormula (G U : MatC n) : MatC n :=
  Matrix.trace (G.conjTranspose * U) • G -
    Matrix.trace (G * U.conjTranspose) • (U * G.conjTranspose * U)

def Admissible (T : ℝ) (A B : MatC n) (w : ℝ → ℝ) (U : ℝ → MatC n) : Prop :=
  IntervalIntegrable w volume 0 T ∧
    ∀ t ∈ Set.Icc 0 T,
      InSU (U t) ∧
        HasDerivWithinAt U ((A + w t • B) * U t) (Set.Icc 0 T) t

noncomputable def action (T : ℝ) (G A B : MatC n)
    (w : ℝ → ℝ) (U : ℝ → MatC n) : ℝ :=
  ∫ t in 0..T,
    (Matrix.trace (((A + w t • B) * U t).conjTranspose *
      gradientFormula G (U t))).re

def StationaryFixed (T : ℝ) (G A B : MatC n)
    (w : ℝ → ℝ) (U : ℝ → MatC n) : Prop :=
  ∀ (W : ℝ → ℝ → ℝ) (V : ℝ → ℝ → MatC n),
    Set.EqOn (W 0) w (Set.Icc 0 T) →
    Set.EqOn (V 0) U (Set.Icc 0 T) →
    (∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, |ε| < r →
      Admissible T A B (W ε) (V ε) ∧ V ε 0 = U 0 ∧ V ε T = U T) →
    HasDerivAt (fun ε : ℝ => action T G A B (W ε) (V ε)) 0 0

def StationaryFree (T : ℝ) (G A B : MatC n)
    (w : ℝ → ℝ) (U : ℝ → MatC n) : Prop :=
  ∀ (η : ℝ → ℝ) (V : ℝ → ℝ → MatC n),
    IntervalIntegrable η volume 0 T →
    Set.EqOn (V 0) U (Set.Icc 0 T) →
    (∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, |ε| < r →
      Admissible T A B (fun t => w t + ε * η t) (V ε) ∧ V ε 0 = U 0) →
    HasDerivAt (fun ε : ℝ => action T G A B (fun t => w t + ε * η t) (V ε)) 0 0

theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (G A B : MatC n), InSU G → GeneratesSU A B →
    ∀ (T : ℝ), 0 < T →
    ∀ (w : ℝ → ℝ) (U : ℝ → MatC n), Admissible T A B w U →
      StationaryFixed T G A B w U ∧
        (StationaryFree T G A B w U ↔
          ∀ t ∈ Set.Icc 0 T,
            fderiv ℝ (cost G) (U T) (U T * (U t).conjTranspose * B * U t) = 0) := by
  sorry

end OMA.S_mo_248372
