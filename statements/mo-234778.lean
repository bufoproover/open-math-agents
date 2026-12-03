import Mathlib

/-!
# Can any smooth triangulation of a smooth manifold be blurred?

Source: https://mathoverflow.net/questions/234778
Credit: @bufoproover

Does every smooth triangulation `T` of a smooth manifold `X` admit a blurring?
A blurring is a jointly smooth map `h : [0,1] × X → X`, smooth also at the
two time endpoints, with `h(0,x) = x` for every `x`. For every `t ∈ [0,1]`,
`h(t,·)` sends each simplex of `T` into itself. For each simplex `σ` there
must be an open set in `X` containing the whole of `σ` that `h(1,·)` sends
into `σ`. Neither condition requires pointwise fixation of a simplex.

Here a smooth manifold is finite-dimensional, real, Hausdorff, second
countable, and without boundary. A triangulation is a homeomorphism from
a simplicial realization with the weak topology, in which openness is
tested on every closed simplex. The geometric complex is presented in a
real normed vector space, with no finiteness requirement on the set of
simplices. The simplices of `T` are the images of all nonempty closed
simplices, including vertices and proper faces. The dimension of a
simplex with `d + 1` vertices is `d`. Its affine parametrization uses `d`
free barycentric coordinates indexed by `Fin d`, with the remaining
coordinate equal to one minus their sum. Smoothness of the triangulation
means that each such closed-simplex parametrization into `X` extends
smoothly to an open neighborhood in its affine span, with injective
differential at every point of the closed simplex.

The conjecture is affirmative for the given triangulation, without
subdividing it or requiring an extended triangulation.
-/

namespace OMA.S_mo_234778

open scoped BigOperators ContDiff Manifold

def realization {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (K : Geometry.SimplicialComplex ℝ W) : Set W :=
  {x | ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set W)}

def faceInclusion {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Geometry.SimplicialComplex ℝ W} (s : ↥(K.faces))
    (x : ↥(convexHull ℝ (s.val : Set W))) : ↥(realization K) :=
  ⟨x.val, ⟨s.val, s.property, x.property⟩⟩

noncomputable def realizationTopology {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (K : Geometry.SimplicialComplex ℝ W) : TopologicalSpace ↥(realization K) :=
  ⨆ s : ↥(K.faces), TopologicalSpace.coinduced (faceInclusion (K := K) s) inferInstance

abbrev RealizationHomeomorph {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (K : Geometry.SimplicialComplex ℝ W) (X : Type*) [TopologicalSpace X] :=
  @Homeomorph ↥(realization K) X (realizationTopology K) inferInstance

def simplexDomain (d : ℕ) : Set (Fin d → ℝ) :=
  {x | Fin.cons (1 - (∑ i, x i)) x ∈ stdSimplex ℝ (Fin (d + 1))}

def simplexImage {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace X] {K : Geometry.SimplicialComplex ℝ W}
    (e : RealizationHomeomorph K X) (s : ↥(K.faces)) : Set X :=
  Set.range (fun y => e (faceInclusion (K := K) s y))

def IsSmoothTriangulation (n : ℕ) {W X : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    {K : Geometry.SimplicialComplex ℝ W} (e : RealizationHomeomorph K X) : Prop :=
  ∀ s : ↥(K.faces),
    let d := s.val.card - 1
    let J := modelWithCornersSelf ℝ (Fin d → ℝ)
    ∃ (a : (Fin d → ℝ) →ᵃ[ℝ] W) (U : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → X),
      Function.Injective (fun x => a x) ∧
      (fun x => a x) '' simplexDomain d = convexHull ℝ (s.val : Set W) ∧
      IsOpen U ∧ simplexDomain d ⊆ U ∧ ContMDiffOn J (𝓡 n) ∞ f U ∧
      (∀ x ∈ simplexDomain d,
        Function.Injective (fun v => mfderiv J (𝓡 n) f x v) ∧
        ∃ y : ↥(convexHull ℝ (s.val : Set W)),
          y.val = a x ∧ f x = e (faceInclusion (K := K) s y))

theorem main :
    ∀ (n : ℕ) (X : Type*) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
      (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
      (K : Geometry.SimplicialComplex ℝ W) (e : RealizationHomeomorph K X),
      IsSmoothTriangulation (K := K) n e →
      letI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
      ∃ h : ↥unitInterval × X → X,
        ContMDiff ((𝓡∂ 1).prod (𝓡 n)) (𝓡 n) ∞ h ∧
        (∀ x : X, h (0, x) = x) ∧
        (∀ (t : ↥unitInterval) (s : ↥(K.faces)),
          Set.MapsTo (fun x => h (t, x))
            (simplexImage (K := K) e s) (simplexImage (K := K) e s)) ∧
        (∀ s : ↥(K.faces),
          ∃ U : Set X, IsOpen U ∧ simplexImage (K := K) e s ⊆ U ∧
            Set.MapsTo (fun x => h (1, x)) U (simplexImage (K := K) e s)) := by
  sorry

end OMA.S_mo_234778
