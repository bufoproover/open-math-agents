import Mathlib

/-!
# Paving property

Source: https://mathoverflow.net/questions/299162
Credit: @bufoproover

Let v : ℝ/ℤ → ℝ be the potential and let θ and ω belong to ℝ/ℤ. For
integer sites j and k, the nearest-neighbour Schrödinger matrix H has entry
δ(j,k+1) + δ(j,k−1) + v(θ+jω)δ(j,k), where δ is the Kronecker delta and
jω denotes integer multiplication in the additive circle.

For a finite integer interval I, take H_I to be the compression of H to the
coordinate space indexed by I. For a real energy E, the resolvent G_I is
the inverse of H_I − E Id when that matrix is invertible. Interval length
means the number of sites, and each entry bound ranges over all pairs of
sites in the stated interval, including equal sites.

Fix c > 0. For sufficiently large n, let Δ be an integer interval of length
N > n. Suppose that for each x in Δ there is an integer subinterval Δ' of
length n containing every y in Δ with |x−y| < n/10, where the division is
in ℝ. Suppose the local resolvent exists on each such chosen Δ' and satisfies
|G_Δ'(j,k)| < exp(−c |j−k| + o(n)) for every j and k in Δ'.
The paving property asserts that the resolvent on Δ exists and satisfies
|G_Δ(j,k)| < exp(−(c/2) |j−k| + o(n)) for every j and k in Δ.

The local error is a single real sequence r(n) with r(n)/n tending to zero.
The global error may be a different such sequence. With v, θ, ω, E, c and
the local error fixed, the global error and the threshold for n are uniform
over N, the intervals, and the sites.
-/

namespace OMA.S_mo_299162

noncomputable def shiftedRestriction
    (v : AddCircle (1 : ℝ) → ℝ) (θ ω : AddCircle (1 : ℝ)) (E : ℝ)
    (Δ : Finset ℤ) : Matrix Δ Δ ℝ :=
  (Matrix.of fun (j k : Δ) =>
    (if j.val = k.val + 1 then (1 : ℝ) else 0) +
    (if j.val = k.val - 1 then 1 else 0) +
    (if j = k then v (θ + j.val • ω) else 0)) -
  E • (1 : Matrix Δ Δ ℝ)

def ResolventBound (Δ : Finset ℤ) (A : Matrix Δ Δ ℝ) (c err : ℝ) : Prop :=
  IsUnit A ∧
    ∀ j k : Δ, |(A⁻¹) j k| <
      Real.exp (-c * dist (j.val : ℝ) (k.val : ℝ) + err)

theorem main :
    ∀ (v : AddCircle (1 : ℝ) → ℝ) (θ ω : AddCircle (1 : ℝ)) (E c : ℝ),
    0 < c → ∀ r : ℕ → ℝ,
    Filter.Tendsto (fun n : ℕ => r n / (n : ℝ)) Filter.atTop (nhds (0 : ℝ)) →
    ∃ s : ℕ → ℝ,
      Filter.Tendsto (fun n : ℕ => s n / (n : ℝ)) Filter.atTop (nhds (0 : ℝ)) ∧
      ∃ n₀ : ℕ, ∀ (n N : ℕ) (Δ : Finset ℤ),
        n₀ ≤ n → n < N → Δ.card = N →
        (∃ a b : ℤ, Δ = Finset.Icc a b) →
        (∀ x : Δ, ∃ Δ' : Finset ℤ,
          (∃ a b : ℤ, Δ' = Finset.Icc a b) ∧
          Δ'.card = n ∧ Δ' ⊆ Δ ∧
          (∀ y : Δ, dist (x.val : ℝ) (y.val : ℝ) < (n : ℝ) / 10 → y.val ∈ Δ') ∧
          ResolventBound Δ' (shiftedRestriction v θ ω E Δ') c (r n)) →
        ResolventBound Δ (shiftedRestriction v θ ω E Δ) (c / 2) (s n) := by
  sorry

end OMA.S_mo_299162
