import Mathlib

/-!
# Skorokhod representation for weak convergence of exchangeable arrays

Source: https://mathoverflow.net/questions/325496
Credit: @bufoproover

Fix a positive integer k. Let X be an exchangeable real random array indexed
by the unordered k-element subsets of ℕ, and let Xₙ, for n = 1, 2, ...,
be exchangeable real random arrays with the same index set. Suppose Xₙ
converges to X in finite-dimensional distributions: for every finite set
of array coordinates, the laws of the restrictions converge weakly.

Can the Skorokhod representation be chosen so that, on one common
probability space, the copies Yₙ and Y have the same full array laws as
Xₙ and X respectively, Yₙ converges to Y almost surely in the product
topology, and for every n the array of pairs (Yₙ(e), Y(e)) is exchangeable?
The last requirement is for each pair separately, not for the entire
sequence of copies jointly.

The vertex labels use Lean's ℕ = {0, 1, ...}, while k and n start at 1.
Exchangeability means invariance of the full array law under relabeling
the vertices by any permutation that moves only finitely many vertices.
Almost-sure convergence means convergence at every coordinate on one
event of probability one. No joint law of the original arrays is prescribed.

The source indicates an affirmative answer for k = 1 but gives no
expectation for general k. The statement below is the affirmative
formulation of the general question.
-/

namespace OMA.S_mo_325496

open Filter MeasureTheory ProbabilityTheory

abbrev ArrayIndex (k : ℕ+) : Type :=
  ↥(Set.powersetCard ℕ (k : ℕ))

def Exchangeable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {k : ℕ+} (P : Measure Ω) (X : Ω → ArrayIndex k → E) : Prop :=
  ∀ σ : Equiv.Perm ℕ, Set.Finite {i : ℕ | σ i ≠ i} →
    IdentDistrib
      (fun ω e => X ω (Set.powersetCard.map (k : ℕ) σ.toEmbedding e))
      X P P

theorem main :
    ∀ (k : ℕ+) {Ω : Type*} [mΩ : MeasurableSpace Ω]
      {Ωn : ℕ+ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
      (P : Measure Ω) (Pn : ∀ n, Measure (Ωn n))
      [IsProbabilityMeasure P] [∀ n, IsProbabilityMeasure (Pn n)]
      (X : Ω → ArrayIndex k → ℝ) (Xn : ∀ n, Ωn n → ArrayIndex k → ℝ),
      Measurable X →
      (∀ n, Measurable (Xn n)) →
      Exchangeable (k := k) P X →
      (∀ n, Exchangeable (k := k) (Pn n) (Xn n)) →
      (∀ s : Finset (ArrayIndex k),
        TendstoInDistribution (Ω := Ωn) (m := mn) (m' := mΩ)
          (fun n ω => Set.domRestrict (s : Set (ArrayIndex k)) (Xn n ω))
          atTop
          (fun ω => Set.domRestrict (s : Set (ArrayIndex k)) (X ω))
          Pn P) →
      ∃ (Ω' : Type) (m' : MeasurableSpace Ω') (P' : @ProbabilityMeasure Ω' m')
        (Y : Ω' → ArrayIndex k → ℝ) (Yn : ℕ+ → Ω' → ArrayIndex k → ℝ),
        letI : MeasurableSpace Ω' := m'
        Measurable Y ∧
        (∀ n, Measurable (Yn n)) ∧
        IdentDistrib Y X (P' : Measure Ω') P ∧
        (∀ n, IdentDistrib (Yn n) (Xn n) (P' : Measure Ω') (Pn n)) ∧
        (∀ᶠ ω in ae (P' : Measure Ω'), Tendsto (fun n => Yn n ω) atTop (nhds (Y ω))) ∧
        (∀ n, Exchangeable (k := k) (P' : Measure Ω')
          (fun ω e => (Yn n ω e, Y ω e))) := by
  sorry

end OMA.S_mo_325496
