import Mathlib

/-!
# Nonlocal perimeter of level sets

Source: https://mathoverflow.net/questions/418768
Credit: @bufoproover

Let B be an open Euclidean ball of positive radius in ℝ^N, where N is a
positive integer and the coordinates are indexed by 0 through N − 1.
Let 0 < s < 1, let k < l be real numbers, and let u be a real-valued
function in W^{s,1}(B). Write A = {y ∈ B : u(y) < k} and
D = {x ∈ B : u(x) > l}. Can the integral of 1 / |x − y|^{N+s}, with x
integrated over D and y over A, be bounded above in terms of the two
level-set measures, preferably sharply?

Measure means Lebesgue measure, and the integrals are nonnegative integrals
with respect to product Lebesgue measure on the indicated sets.
Membership in W^{s,1}(B) means L¹ integrability on B and finiteness of
the Gagliardo seminorm, the integral of
|u(x) − u(y)| / |x − y|^{N+s} over B × B. The integrand is set to zero
on the diagonal. Functions are represented by ambient functions, with
only their values on B used; changes on a null set do not affect the
level-set measures or the integrals.

The answer is negative: for each fixed N, B, s, k and l as above, there
is a fixed pair of level-set measures for which the integral exceeds
every finite bound as u varies in W^{s,1}(B).
-/

namespace OMA.S_mo_418768

open MeasureTheory
open scoped ENNReal

def MemFractionalSobolevOne {N : ℕ} (B : Set (EuclideanSpace ℝ (Fin N)))
    (s : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  IntegrableOn u B volume ∧
    lintegral ((volume.restrict B).prod (volume.restrict B))
      (fun z => ENNReal.ofReal
        (|u z.1 - u z.2| / Real.rpow (dist z.1 z.2) ((N : ℝ) + s))) < ⊤

noncomputable def levelInteraction {N : ℕ} (s : ℝ)
    (A D : Set (EuclideanSpace ℝ (Fin N))) : ℝ≥0∞ :=
  lintegral ((volume.restrict A).prod (volume.restrict D))
    (fun z => ENNReal.ofReal (1 / Real.rpow (dist z.2 z.1) ((N : ℝ) + s)))

theorem main :
    ∀ (N : ℕ) (c : EuclideanSpace ℝ (Fin N)) (r s k l : ℝ),
      0 < N → 0 < r → 0 < s → s < 1 → k < l →
      let B := Metric.ball c r
      ∃ a b : ℝ≥0∞, ∀ M : ℝ≥0∞, M < ⊤ →
        ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
          let A := {y ∈ B | u y < k}
          let D := {x ∈ B | u x > l}
          MemFractionalSobolevOne B s u ∧
            volume A = a ∧ volume D = b ∧ M < levelInteraction s A D := by
  sorry

end OMA.S_mo_418768
