import Mathlib

/-!
# Is Euler-characteristic of a simplicial complex on $n$ vertices and $f$ facets at most $n^{O(\log f)}$?

Source: https://mathoverflow.net/questions/161471
Credit: @bufoproover

Is the Euler characteristic of a finite simplicial complex on $n$ vertices
with $f$ facets at most $n^{O(\log f)}$? A facet is a maximal face under
inclusion. This asks for the weaker bound suggested after David Speyer gave
a counterexample to a bound polynomial in the number of facets alone.

The vertices are labelled $0,\ldots,n-1$, and every singleton is a face.
Only nonempty faces are recorded. A face with $k$ vertices contributes
$(-1)^{k-1}$ to the ordinary Euler characteristic. The bound is on the
signed Euler characteristic, not its absolute value.

The proposed bound asks for one real constant $C>0$, independent of the
complex, such that for every such complex with $n\ge 1$ and $f\ge 1$ the
Euler characteristic is at most $\exp(C\log n\log f)$, with natural
logarithms.
-/

namespace OMA.S_mo_161471

open scoped BigOperators

noncomputable def eulerCharacteristic {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) : ℤ := by
  classical
  exact ∑ s ∈ ((Finset.univ : Finset (Fin n)).powerset.filter (fun s => s ∈ K.faces)),
    (-1 : ℤ) ^ (s.card - 1)

noncomputable def facetCount {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) : ℕ :=
  Set.ncard {s : Finset (Fin n) | Maximal (fun t => t ∈ K.faces) s}

def Claim : Prop :=
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (K : AbstractSimplicialComplex (Fin n)),
        0 < n → 0 < facetCount K →
          (eulerCharacteristic K : ℝ) ≤
            Real.exp (C * Real.log (n : ℝ) * Real.log (facetCount K : ℝ))


theorem main : Claim := by
  sorry

end OMA.S_mo_161471
