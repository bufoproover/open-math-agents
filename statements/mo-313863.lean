import Mathlib

/-!
# Percolation-type question involving phase transition for graded acyclic directed graph

Source: https://mathoverflow.net/questions/313863
Credit: @bufoproover

Arrange `MN` vertices into `M` generations with `N` vertices in each.
Only edges from a generation to the next are allowed, giving `(M - 1)N²`
permissible edges. Keep each of these edges independently with probability
`p ∈ [0, 1]`. Choose a vertex `x` in the first generation and a vertex `y`
in the last generation uniformly, independently of each other and of the
edges. Let `P(p)` be the probability that there is a directed path from
`x` to `y`.

Generations are indexed by `0, …, M - 1` and vertices within a generation
by `0, …, N - 1`, with `N ≥ 1`. A path is a choice of one vertex label in
each generation, starting at `x` and ending at `y`, with a retained edge
between each successive pair.

For fixed `M ≥ 3` and `N` tending to infinity, what is the threshold
for `P(p)` to go from near zero to near one? The conjecture is
`p₀(M,N) = N^(-(M - 2)/(M - 1))`, giving `N^(-1/2)` in the first
nontrivial case `M = 3`. Is this correct, and how can it be proved?
Here a threshold means that for every choice of `p = p(N) ∈ [0, 1]`,
`P(p(N))` tends to zero if `p(N)/p₀(M,N)` tends to zero, and tends
to one if that ratio tends to infinity.
-/

namespace OMA.S_mo_313863

open Filter MeasureTheory
open scoped Topology

abbrev PermissibleEdge (M N : ℕ) := Fin (M - 1) × Fin N × Fin N

noncomputable def connectionProbability (M N : ℕ) (hM : 0 < M)
    (p : Set.Icc (0 : ℝ) 1) : ℝ :=
  letI : MeasurableSpace Bool := ⊤
  letI : MeasurableSpace (Fin N) := ⊤
  let edgeLaw : Measure (PermissibleEdge M N → Bool) :=
    Measure.pi (fun _ : PermissibleEdge M N =>
      ProbabilityTheory.bernoulliMeasure true false p)
  let vertexLaw : Measure (Fin N) := ProbabilityTheory.uniformOn Set.univ
  (edgeLaw.prod (vertexLaw.prod vertexLaw)).real
    {s | ∃ path : Fin M → Fin N,
      path ⟨0, hM⟩ = s.2.1 ∧
      path ⟨M - 1, by omega⟩ = s.2.2 ∧
      ∀ j : Fin (M - 1),
        s.1 (j, path ⟨j.val, by have hj := j.isLt; omega⟩,
          path ⟨j.val + 1, by have hj := j.isLt; omega⟩) = true}

noncomputable def threshold (M N : ℕ) : ℝ :=
  Real.rpow (N : ℝ) (-(((M : ℝ) - 2) / ((M : ℝ) - 1)))

theorem main : ∀ (M : ℕ) (hM : 3 ≤ M) (p : ℕ+ → Set.Icc (0 : ℝ) 1),
    let ratio := fun N : ℕ+ => (p N : ℝ) / threshold M (N : ℕ)
    let prob := fun N : ℕ+ => connectionProbability M (N : ℕ) (by omega) (p N)
    (Tendsto ratio atTop (𝓝 0) → Tendsto prob atTop (𝓝 0)) ∧
      (Tendsto ratio atTop atTop → Tendsto prob atTop (𝓝 1)) := by
  sorry

end OMA.S_mo_313863
