import Mathlib

/-!
# Limiting halves of a connected space

Source: https://mathoverflow.net/questions/291783
Credit: @bufoproover

Let X be a connected metric space and U an open subset of X. Let Z be
{0} × closure U, where the closure is taken in X, and give
Y = Z ∪ ({1/n : n = 1, 2, 3, ...} × (X \ U)) the subspace topology from
ℝ × X. The reciprocals are real and are indexed in Lean by n + 1 for n : ℕ.

Must every subset A of Y that is both closed and open in Y and meets Z
contain all of Z? The source notes that the answer is yes when the boundary
of U in X is compact. The statement below gives the negative answer in
general: a counterexample is a clopen subset of Y that meets Z but omits
at least one point of Z.
-/

namespace OMA.S_mo_291783

def Claim : Prop :=
    ¬ (∀ (X : Type*) [MetricSpace X] [ConnectedSpace X] (U : Set X),
      IsOpen U →
      let Z : Set (ℝ × X) := ({0} : Set ℝ) ×ˢ closure U
      let Y : Set (ℝ × X) :=
        Z ∪ (Set.range (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ×ˢ (Set.univ \ U))
      let ZY : Set (↥Y) := Set.preimage (fun y : ↥Y => y.val) Z
      ∀ A : Set (↥Y), IsClopen A → (A ∩ ZY).Nonempty → ZY ⊆ A)


theorem main : Claim := by
  sorry

end OMA.S_mo_291783
