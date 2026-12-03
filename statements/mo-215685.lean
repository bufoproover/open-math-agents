import Mathlib

/-!
# Hardy space, Lebesgue space for $p<1$,

Source: https://mathoverflow.net/questions/215685
Credit: @bufoproover

Let $n$ be a positive integer and $0<p<1$. Use real-valued test functions and
distributions on Euclidean $\mathbb R^n$, with coordinates indexed by `Fin n`.
All integrals and almost-everywhere statements use Lebesgue measure.

Let $\rho\in\mathcal D'(\mathbb R^n)$ and suppose that $\varphi*\rho\in L^p$
for every smooth compactly supported test function $\varphi$. For $t>0$ put
$\varphi_t(x)=t^{-n}\varphi(x/t)$ and define
$(\varphi_t*\rho)(x)=\langle\rho,\varphi_t(x-\cdot)\rangle$. The unscaled
convolution is the case $t=1$. Suppose there is a common limit
$\tilde\rho\in L^p$ such that for every test function $\varphi$ of integral
one, $\varphi_t*\rho\to\tilde\rho$ in the $L^p$ quasi-norm as $t\downarrow0$.
The post notes that these convolutions also tend to $\rho$ in the sense of
distributions. This is not a separate hypothesis, and $\tilde\rho$ need not
itself define a distribution.

Must $\rho$ belong to the real Hardy space $H^p$, with $\tilde\rho$ as its
associated function? Here $H^p$ membership means that $\rho$ has a tempered
extension and, for some smooth compactly supported test function $\psi$ of
integral one whose value depends only on the Euclidean norm, the $p$-th power
of $x\mapsto\sup_{t>0}|(\psi_t*\rho)(x)|$ has finite integral. The supremum is
over all positive real scales and may take the value infinity. The tempered
extension agrees with $\rho$ on real test functions viewed as complex Schwartz
functions. Being the associated function means that for every test function
$\varphi$ of integral one, $(\varphi_t*\rho)(x)\to\tilde\rho(x)$ as
$t\downarrow0$ for almost every $x$, with the exceptional null set allowed
to depend on $\varphi$. In this associated-function condition the kernels are
test functions, as in the hypotheses. The statement records the affirmative
implication conjectured in the post.
-/

namespace OMA.S_mo_215685

open Filter MeasureTheory
open scoped Topology ENNReal

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Tests (n : ℕ) :=
  TestFunction (⊤ : TopologicalSpace.Opens (Ambient n)) ℝ ⊤

abbrev Dist (n : ℕ) :=
  Distribution (⊤ : TopologicalSpace.Opens (Ambient n)) ℝ ⊤

abbrev Scale := {t : ℝ // 0 < t}

def zeroFromAbove : Filter Scale :=
  Filter.comap (fun t : Scale => (t : ℝ)) (𝓝 (0 : ℝ))

noncomputable def reflectedRescale {n : ℕ} (φ : Tests n)
    (x : Ambient n) (a : ℝ) (ha : a ≠ 0) : Tests n where
  toFun := fun y => φ (a • (x - y))
  contDiff' := by
    have hsub : ContDiff ℝ ((⊤ : ENat) : WithTop ENat)
        (fun y : Ambient n => x - y) :=
      (contDiff_const (c := x)).sub contDiff_id
    have hscale : ContDiff ℝ ((⊤ : ENat) : WithTop ENat)
        ((fun _ : Ambient n => a) • (fun y : Ambient n => x - y)) :=
      contDiff_const.smul hsub
    change ContDiff ℝ _ (φ.toFun ∘
      ((fun _ : Ambient n => a) • (fun y : Ambient n => x - y)))
    exact φ.contDiff'.comp hscale
  hasCompactSupport' := by
    have h : HasCompactSupport (fun y : Ambient n => φ (a • y)) := by
      exact φ.hasCompactSupport'.comp_homeomorph
        (LinearEquiv.smulOfNeZero ℝ (Ambient n) a ha).toContinuousLinearEquiv.toHomeomorph
    exact h.comp_homeomorph (Homeomorph.subLeft x)
  tsupport_subset' := Set.subset_univ _

noncomputable def regularization {n : ℕ} (ρ : Dist n) (φ : Tests n)
    (t : Scale) (x : Ambient n) : ℝ :=
  ((t : ℝ) ^ n)⁻¹ *
    ρ (reflectedRescale φ x (t : ℝ)⁻¹ (inv_ne_zero (ne_of_gt t.property)))

def Normalized {n : ℕ} (φ : Tests n) : Prop :=
  (∫ x : Ambient n, φ x ∂volume) = 1

noncomputable def radialMaximal {n : ℕ} (ρ : Dist n) (ψ : Tests n)
    (x : Ambient n) : ℝ≥0∞ :=
  ⨆ t : Scale, ENNReal.ofReal |regularization ρ ψ t x|

def InHardy {n : ℕ} (p : ℝ) (ρ : Dist n) : Prop :=
  (∃ T : TemperedDistribution (Ambient n) ℂ,
    ∀ (φ : Tests n) (g : SchwartzMap (Ambient n) ℂ),
      (∀ x, g x = (φ x : ℂ)) → T g = (ρ φ : ℂ)) ∧
  ∃ ψ : Tests n, Normalized ψ ∧
    (∀ x y : Ambient n, ‖x‖ = ‖y‖ → ψ x = ψ y) ∧
    (∫⁻ x : Ambient n, (radialMaximal ρ ψ x) ^ p ∂volume) < ⊤

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (p : ℝ), 0 < p → p < 1 →
    ∀ (ρ : Dist n) (rhoLimit : Ambient n → ℝ),
      (∀ φ : Tests n,
        MemLp (regularization ρ φ ⟨1, zero_lt_one⟩) (ENNReal.ofReal p) volume) →
      MemLp rhoLimit (ENNReal.ofReal p) volume →
      (∀ φ : Tests n, Normalized φ →
        Tendsto (fun t : Scale =>
          eLpNorm (fun x => regularization ρ φ t x - rhoLimit x) (ENNReal.ofReal p) volume)
          zeroFromAbove (𝓝 0)) →
      InHardy p ρ ∧
        (∀ φ : Tests n, Normalized φ →
          ∀ᵐ x ∂(volume : Measure (Ambient n)),
            Tendsto (fun t : Scale => regularization ρ φ t x) zeroFromAbove (𝓝 (rhoLimit x))) := by
  sorry

end OMA.S_mo_215685
