import Mathlib

/-!
# Analytically continuing Euler's partition function

Source: https://mathoverflow.net/questions/290501
Credit: @bufoproover

Let p(k) count the unordered partitions of k into positive integers for
k ≥ 0, with p(0) = 1 from the empty partition, and set p(k) = 0 for k < 0.

Does there exist a holomorphic function P on the open upper half-plane
H = {z ∈ ℂ | Im z > 0} that extends continuously to the whole real axis,
has boundary value p(k) at every integer k, and satisfies
P(z) = ∑_{i=1}^∞ (−1)^(i+1) P(z − gᵢ) for every z ∈ H, where
gᵢ = (3i² − i)/2?

The series is one-sided and must converge pointwise in the order
i = 1, 2, … . In Lean, j starts at 0 and represents i = j + 1.
The equation is imposed only in H. The total function P represents the
continuous extension on the closed upper half-plane; its values below
the real axis are unconstrained.
-/

namespace OMA.S_mo_290501

noncomputable def partitionCount (k : ℤ) : ℤ :=
  if k < 0 then 0 else (Fintype.card (Nat.Partition k.toNat) : ℤ)

theorem main :
    ∃ P : ℂ → ℂ,
      DifferentiableOn ℂ P UpperHalfPlane.upperHalfPlaneSet ∧
      ContinuousOn P (closure UpperHalfPlane.upperHalfPlaneSet) ∧
      (∀ k : ℤ, P (k : ℂ) = (partitionCount k : ℂ)) ∧
      (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
        HasSum
          (fun j : ℕ => (-1 : ℂ) ^ (j + 2) *
            P (z - (pentagonal ((j : ℤ) + 1) : ℂ)))
          (P z) (SummationFilter.conditional ℕ)) := by
  sorry

end OMA.S_mo_290501
