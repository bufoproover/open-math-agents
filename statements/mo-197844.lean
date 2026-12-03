import Mathlib

/-!
# Extension of Sobolev Functions

Source: https://mathoverflow.net/questions/197844
Credit: @bufoproover

Let n be a positive integer, let D be a convex bounded domain in ℝⁿ⁻¹, and
let A : D → (0, ∞) be Lipschitz. Let Ω be the bounded region consisting of
the points (x', xₙ) with x' in D and 0 ≤ xₙ < A(x'). The bottom face is
included as in the displayed definition of Ω, so Ω is not required to be open
in the ambient space. The domain D is nonempty, open, and connected.

Let u be a real-valued C¹ function on the closure of Ω, vanishing on its
intersection with {xₙ = 0}. Here C¹ on the closure is expressed by
`ContDiffOn`. Let H = {x : ℝⁿ | xₙ > 0}. For a real p > 1 and a real ε > 0,
is there always a function v in W₀^{1,p}(H) that agrees with u Lebesgue
almost everywhere on Ω ∩ H and whose weak gradient g satisfies
∫_{H ∖ Ω} ‖g‖^p dx < ε? The negative answer negates this assertion over
all the stated data.

Lean indexes the coordinates from zero: n = k + 1, the first k coordinates
are indexed by `Fin.castSucc`, and the last coordinate by `Fin.last k`.
The functions u, v, and g are represented by ambient functions, with their
values outside their respective domains irrelevant. All integrals use
Lebesgue measure, and the gradient norm is Euclidean. The weak gradient is
specified by integration by parts in every coordinate against smooth tests
compactly supported in H. The space W₀^{1,p}(H) is the closure of these tests
in the norm given by the sum of the Lᵖ norms of the function and its gradient.
-/

namespace OMA.S_mo_197844

open MeasureTheory
open scoped ENNReal NNReal

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

def horizontal {k : ℕ} (x : Euc (k + 1)) : Euc k :=
  WithLp.toLp 2 (fun i : Fin k => x.ofLp (Fin.castSucc i))

def height {k : ℕ} (x : Euc (k + 1)) : ℝ :=
  x.ofLp (Fin.last k)

def halfSpace (k : ℕ) : Set (Euc (k + 1)) :=
  {x | 0 < height x}

def subgraph {k : ℕ} (D : Set (Euc k)) (A : D → ℝ) :
    Set (Euc (k + 1)) :=
  {x | ∃ hx : horizontal x ∈ D, 0 ≤ height x ∧ height x < A ⟨horizontal x, hx⟩}

def zeroSobolevWithGradient {n : ℕ} (H : Set (Euc n)) (p : ℝ)
    (v : Euc n → ℝ) (g : Euc n → Euc n) : Prop :=
  let μ : Measure (Euc n) := volume.restrict H
  let q := ENNReal.ofReal p
  let Tests := TestFunction (⊤ : TopologicalSpace.Opens (Euc n)) ℝ ⊤
  MemLp v q μ ∧ MemLp g q μ ∧
    (∀ (φ : Tests), tsupport (⇑φ) ⊆ H → ∀ i : Fin n,
      (∫ x, v x * (gradient (⇑φ) x).ofLp i ∂μ) =
        -(∫ x, (g x).ofLp i * φ x ∂μ)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ φ : Tests, tsupport (⇑φ) ⊆ H ∧
      eLpNorm (fun x => φ x - v x) q μ +
        eLpNorm (fun x => gradient (⇑φ) x - g x) q μ < ENNReal.ofReal δ)

theorem main :
    ¬ (∀ (k : ℕ) (D : Set (Euc k)),
      IsOpen D → IsConnected D → Convex ℝ D → Bornology.IsBounded D →
      ∀ (A : D → ℝ), (∀ y : D, 0 < A y) →
        (∃ K : ℝ≥0, LipschitzWith K A) →
        let Ω := subgraph D A
        let H := halfSpace k
        Bornology.IsBounded Ω →
        ∀ (u : Euc (k + 1) → ℝ), ContDiffOn ℝ 1 u (closure Ω) →
          (∀ x ∈ closure Ω, height x = 0 → u x = 0) →
          ∀ p : ℝ, 1 < p → ∀ ε : ℝ, 0 < ε →
            ∃ (v : Euc (k + 1) → ℝ) (g : Euc (k + 1) → Euc (k + 1)),
              zeroSobolevWithGradient H p v g ∧
                (∀ᵐ x ∂(volume.restrict (Ω ∩ H)), v x = u x) ∧
                (∫ x in (H \ Ω), Real.rpow ‖g x‖ p ∂volume) < ε) := by
  sorry

end OMA.S_mo_197844
