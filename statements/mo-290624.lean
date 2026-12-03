import Mathlib

/-!
# Min/max row-sum distribution of a symmetric matrix of uniform random variables over [0,1] and fixed 1s along diagonal and scattered 1s

Source: https://mathoverflow.net/questions/290624
Credit: @bufoproover

For a positive integer `n`, index the rows and columns by `0, …, n - 1`.
As specified in the body of the question, the diagonal entries are all `0`,
despite the title. For any integer `0 ≤ k ≤ (n² - n)/2`, choose a subset `S`
of exactly `k` cells uniformly from the strict upper triangle, and set those
entries to `1`. Conditional on `S`, fill the other strict upper-triangular
entries independently and uniformly on `[0,1]`. Reflect the upper triangle
across the diagonal to obtain the lower triangle. The model samples a uniform
coordinate for every strict upper-triangular cell independently of `S` and
ignores the coordinates on `S`.

What are the distributions of the minimum and maximum row sums? The source
notes that in a single row the number of selected cells is hypergeometric,
and that conditional on this count the unselected entries sum to an
Irwin–Hall variable (or zero if none remain). The row sums are not independent.

An exact CDF for each extremum counts as a solution. For each real threshold
`t`, the maximum CDF is the average over `S` of the volume in the unit cube
on the unselected cells where, for every row `i`, the sum of the unselected
coordinates incident to `i` is at most `t - d_S(i)`. Here `d_S(i)` counts
selected cells having `i` as either endpoint. The minimum CDF is one minus
the average of the volumes obtained by requiring every such sum to be
strictly greater than `t - d_S(i)`. Empty sums are zero, and the
zero-dimensional unit cube has volume one.
-/

namespace OMA.S_mo_290624

open MeasureTheory ProbabilityTheory
open scoped BigOperators

abbrev UpperCell (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

abbrev FreeCell {n : ℕ} (s : Finset (UpperCell n)) :=
  {e : UpperCell n // e ∉ s}

noncomputable def cubeLaw (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => (volume : Measure ℝ).restrict (Set.Icc 0 1))

noncomputable def sampleMatrix {n : ℕ} (s : Finset (UpperCell n))
    (x : UpperCell n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let entry := fun e : UpperCell n => if e ∈ s then (1 : ℝ) else x e
  Matrix.of fun i j =>
    if hij : i < j then entry ⟨(i, j), hij⟩
    else if hji : j < i then entry ⟨(j, i), hji⟩
    else 0

abbrev incident {n : ℕ} (i : Fin n) (e : UpperCell n) : Prop :=
  e.val.1 = i ∨ e.val.2 = i

def fixedDegree {n : ℕ} (s : Finset (UpperCell n)) (i : Fin n) : ℕ :=
  (s.filter (incident i)).card

noncomputable def freeSum {n : ℕ} (s : Finset (UpperCell n))
    (x : FreeCell s → ℝ) (i : Fin n) : ℝ :=
  ∑ e : FreeCell s, if incident i e.val then x e else 0

theorem main :
    ∀ (n k : ℕ) (hn : 0 < n), k ≤ (n ^ 2 - n) / 2 →
    ∀ t : ℝ,
      letI : MeasurableSpace (Finset (UpperCell n)) := ⊤
      let choices := (Finset.univ : Finset (UpperCell n)).powersetCard k
      let μ := (uniformOn (choices : Set (Finset (UpperCell n)))).prod
        (cubeLaw (UpperCell n))
      let rows : Finset (Fin n) := Finset.univ
      let hrows : rows.Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      let rowSum := fun (ω : Finset (UpperCell n) × (UpperCell n → ℝ)) (i : Fin n) =>
        ∑ j : Fin n, sampleMatrix ω.1 ω.2 i j
      cdf (Measure.map (fun ω => rows.sup' hrows (rowSum ω)) μ) t =
        (∑ s ∈ choices, (cubeLaw (FreeCell s)).real
          {x | ∀ i : Fin n, freeSum s x i ≤ t - (fixedDegree s i : ℝ)}) /
          (choices.card : ℝ) ∧
      cdf (Measure.map (fun ω => rows.inf' hrows (rowSum ω)) μ) t =
        1 - (∑ s ∈ choices, (cubeLaw (FreeCell s)).real
          {x | ∀ i : Fin n, t - (fixedDegree s i : ℝ) < freeSum s x i}) /
          (choices.card : ℝ) := by
  sorry

end OMA.S_mo_290624
