import Mathlib

/-!
# Dimension of highest discriminants of a morphism

Source: https://mathoverflow.net/questions/368831
Credit: @bufoproover

Let f : X → Y be a flat morphism between smooth complex affine varieties.
Let Z be the closed locus of points where the tangent map has the lowest
rank among the closed points of X, and let r be that lowest rank. Must the
dimension of f(Z) be r? Generic smoothness gives the upper bound r. If
equality need not hold, is there an example with dimension strictly less
than r?

The update asks whether there is also a counterexample with f a proper
flat morphism between smooth complex manifolds. The statement asks for
both counterexamples, with strict inequality in each case.

Affine varieties are taken to be integral, and their closed points are
represented by complex-valued algebra homomorphisms. The rank of the
tangent map is computed as the rank of its dual on cotangent spaces.
The dimension of the affine image is the Krull dimension of its Zariski
closure.

Complex manifolds are finite-dimensional, Hausdorff, second countable,
and without boundary. Their morphisms are holomorphic, and flatness means
flatness of the pullback on local rings of holomorphic germs at every
source point. In this case the minimum is over all source points, and
the image has its complex analytic dimension, computed as the supremum
of the Krull dimensions of its reduced local rings. In both cases the
minimum must be attained.
-/

namespace OMA.S_mo_368831

open Filter TopologicalSpace Manifold
open scoped ContDiff ENat

def IsMinimumRank {X : Type*} (d : X → ℕ) (r : ℕ) : Prop :=
  (∃ x, d x = r) ∧ ∀ x, r ≤ d x

noncomputable def affineRank {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (f : B →ₐ[ℂ] A) (p : A →ₐ[ℂ] ℂ) : ℕ :=
  let m := RingHom.ker p.toRingHom
  let n := RingHom.ker (p.comp f).toRingHom
  have h : n ≤ Ideal.comap f m := by
    intro b hb
    exact hb
  let d : n.Cotangent →ₗ[ℂ] m.Cotangent :=
    Ideal.mapCotangent n m f (by
      first
      | exact h
      | exact Ideal.map_le_iff_le_comap.mpr h)
  Module.finrank ℂ (LinearMap.range d)

noncomputable def affineImageDim {B : Type*} [CommRing B] [Algebra ℂ B]
    (s : Set (B →ₐ[ℂ] ℂ)) : WithBot ℕ∞ :=
  ringKrullDim (B ⧸ (⨅ q : s, RingHom.ker q.val.toRingHom))

def AffineCounterexample : Prop :=
  ∃ (A B : Type) (cA : CommRing A) (cB : CommRing B),
    letI : CommRing A := cA
    letI : CommRing B := cB
    ∃ (aA : Algebra ℂ A) (aB : Algebra ℂ B),
      letI : Algebra ℂ A := aA
      letI : Algebra ℂ B := aB
      IsDomain A ∧ IsDomain B ∧ Algebra.Smooth ℂ A ∧ Algebra.Smooth ℂ B ∧
        ∃ (f : B →ₐ[ℂ] A) (r : ℕ),
          f.toRingHom.Flat ∧ IsMinimumRank (affineRank f) r ∧
            affineImageDim ((fun p : A →ₐ[ℂ] ℂ => p.comp f) ''
              {p | affineRank f p = r}) < ((r : ℕ∞) : WithBot ℕ∞)

abbrev holomorphicGerms {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] (I : ModelWithCorners ℂ E E)
    (x : X) : Subring (Germ (nhds x) ℂ) where
  carrier := {g | ∃ h : X → ℂ, (h : Germ (nhds x) ℂ) = g ∧
    ContMDiffAt I (modelWithCornersSelf ℂ ℂ) ω h x}
  zero_mem' := ⟨fun _ => 0, rfl, contMDiffAt_const⟩
  one_mem' := ⟨fun _ => 1, rfl, contMDiffAt_const⟩
  add_mem' := by
    rintro a b ⟨g, rfl, hg⟩ ⟨h, rfl, hh⟩
    exact ⟨g + h, rfl, by first | exact hg.add hh | fun_prop⟩
  mul_mem' := by
    rintro a b ⟨g, rfl, hg⟩ ⟨h, rfl, hh⟩
    exact ⟨g * h, rfl, by first | exact hg.mul hh | fun_prop⟩
  neg_mem' := by
    rintro a ⟨g, rfl, hg⟩
    exact ⟨-g, rfl, by first | exact hg.neg | fun_prop⟩

def germPullback {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (x : X) (hf : Tendsto f (nhds x) (nhds (f x))) :
    Germ (nhds (f x)) ℂ →+* Germ (nhds x) ℂ where
  toFun g := g.compTendsto f hf
  map_zero' := rfl
  map_one' := rfl
  map_add' := by
    intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    rfl
  map_mul' := by
    intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    rfl

def holomorphicPullback {E F X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]
    (I : ModelWithCorners ℂ E E) (J : ModelWithCorners ℂ F F)
    {f : X → Y} (hf : ContMDiff I J ω f) (x : X) :
    ↥(holomorphicGerms J (f x)) →+* ↥(holomorphicGerms I x) :=
  ((germPullback f x hf.continuous.continuousAt).comp
    (holomorphicGerms J (f x)).subtype).codRestrict (holomorphicGerms I x) (by
      rintro ⟨g, ⟨h, rfl, hh⟩⟩
      exact ⟨h ∘ f, rfl, hh.comp x hf.contMDiffAt⟩)

noncomputable def analyticImageDim {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
    (I : ModelWithCorners ℂ E E) (s : Set Y) : WithBot ℕ∞ :=
  ⨆ y : s, ringKrullDim (↥(holomorphicGerms I y.val) ⧸
    Ideal.span {g : ↥(holomorphicGerms I y.val) | ∃ h : Y → ℂ,
      (h : Germ (nhds y.val) ℂ) = g.val ∧ ∀ᶠ z in nhdsWithin y.val s, h z = 0})

def ProperCounterexample : Prop :=
  ∃ (m n : ℕ) (X Y : Type) (tX : TopologicalSpace X) (tY : TopologicalSpace Y),
    letI : TopologicalSpace X := tX
    letI : TopologicalSpace Y := tY
    ∃ (cX : ChartedSpace (Fin m → ℂ) X) (cY : ChartedSpace (Fin n → ℂ) Y),
      letI : ChartedSpace (Fin m → ℂ) X := cX
      letI : ChartedSpace (Fin n → ℂ) Y := cY
      let I := modelWithCornersSelf ℂ (Fin m → ℂ)
      let J := modelWithCornersSelf ℂ (Fin n → ℂ)
      T2Space X ∧ T2Space Y ∧ SecondCountableTopology X ∧ SecondCountableTopology Y ∧
        IsManifold I ω X ∧ IsManifold J ω Y ∧
          ∃ (f : X → Y) (hf : ContMDiff I J ω f) (r : ℕ),
            let d := fun x => Module.finrank ℂ (LinearMap.range (mfderiv I J f x).toLinearMap)
            IsProperMap f ∧ (∀ x, (holomorphicPullback I J hf x).Flat) ∧
              IsMinimumRank d r ∧
                analyticImageDim J (f '' {x | d x = r}) < ((r : ℕ∞) : WithBot ℕ∞)

theorem main : AffineCounterexample ∧ ProperCounterexample := by
  sorry

end OMA.S_mo_368831
