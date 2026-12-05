import Mathlib

/-!
# Bound on covering number for overparametrized manifold

Source: https://mathoverflow.net/questions/392762
Credit: @bufoproover

Let Θ = [0, 2π)^p, with coordinates indexed by `Fin p` and the ℓ¹
metric. Let f parametrize functions on a common domain and suppose
‖f(θ) − f(θ′)‖∞ ≤ L ‖θ − θ′‖₁ for all θ, θ′ in Θ, for some L > 0.
The functions take values in a normed additive commutative group and
are represented as bounded functions with the supremum norm. If only
their pairwise differences are bounded, subtracting one fixed image
function preserves all the distances.

The parameter-cube estimate gives a covering bound with exponent p.
Suppose the dimension of the image manifold f(Θ) is at most q, where q
is fixed independently of p. Can the covering number instead be bounded
by C (2πL / ε)^(min(p, q))? Here p and q are natural numbers. The image
has the induced topology, and manifold means a topological manifold
without boundary with Euclidean charts of some dimension d ≤ q.
The covering number is the least cardinality of a finite ε-net with
centers in the image and distances at most ε.

The source leaves the prefactor unspecified. In `main`, C is independent
of ε but may depend on the instance, including the image and p. The
radius range is 0 < ε ≤ 2πL, a fixed range in units of 2πL. For an
instance-dependent prefactor this is equivalent to a small-radius
estimate: by monotonicity of the covering number, increasing C extends
the estimate from sufficiently small radii to the rest of this range.

Separately, the source proposes using the implicit function theorem to
retain q original coordinates, when q ≤ p, and express the rest as
Lipschitz functions of those coordinates on the entire q-dimensional
half-open cube. The selected coordinates must retain their input values
and the new parametrization must have exactly the original image.
`CoordinateReparametrizationQuestion` records this proposed route as a
separate proposition, not as a requirement of `main`.
-/

namespace OMA.S_mo_392762

abbrev ParameterCube (p : ℕ) :=
  {θ : PiLp 1 (fun _ : Fin p => ℝ) //
    ∀ i : Fin p, θ.ofLp i ∈ Set.Ico (0 : ℝ) (2 * Real.pi)}

def HasManifoldDimensionAtMost {Y : Type*} [TopologicalSpace Y]
    (q : ℕ) (S : Set Y) : Prop :=
  ∃ d : ℕ, d ≤ q ∧ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) ↥S)

def CoordinateReparametrizationQuestion : Prop :=
  letI : Fact (1 ≤ (1 : ENNReal)) := ⟨le_rfl⟩
  letI : Fact (1 ≤ (⊤ : ENNReal)) := ⟨le_top⟩
  ∀ (q p : ℕ) (X : Type*) (E : Type*) [NormedAddCommGroup E]
    (L : NNReal) (f : ParameterCube p → lp (fun _ : X => E) ⊤),
    0 < L →
    LipschitzWith L f →
    HasManifoldDimensionAtMost q (Set.range f) →
    q ≤ p →
    ∃ (i : Fin q ↪ Fin p) (g : ParameterCube q → ParameterCube p) (K : NNReal),
      LipschitzWith K g ∧
      (∀ (v : ParameterCube q) (j : Fin q), (g v).val.ofLp (i j) = v.val.ofLp j) ∧
      Set.range (f ∘ g) = Set.range f

theorem main :
    letI : Fact (1 ≤ (1 : ENNReal)) := ⟨le_rfl⟩
    letI : Fact (1 ≤ (⊤ : ENNReal)) := ⟨le_top⟩
    ∀ (q : ℕ), ∀ (p : ℕ) (X : Type*) (E : Type*) [NormedAddCommGroup E]
      (L : NNReal) (f : ParameterCube p → lp (fun _ : X => E) ⊤),
      0 < L →
      LipschitzWith L f →
      HasManifoldDimensionAtMost q (Set.range f) →
      ∃ C : ℝ, 0 < C ∧
        ∀ ε : NNReal, 0 < ε → (ε : ℝ) ≤ 2 * Real.pi * (L : ℝ) →
          ENat.toENNReal (Metric.coveringNumber ε (Set.range f)) ≤
            ENNReal.ofReal (C * (2 * Real.pi * (L : ℝ) / (ε : ℝ)) ^ (min p q)) := by
  sorry

end OMA.S_mo_392762
