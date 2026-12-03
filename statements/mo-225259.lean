import Mathlib

/-!
# Higher tangent bundles of manifolds with non integer dimension

Source: https://mathoverflow.net/questions/225259
Credit: @bufoproover

Let M be a smooth real finite-dimensional manifold without boundary. At a point p,
take germs at 0 of parametrized smooth curves through p. In a smooth chart e about
p, declare two curves α and β equivalent when ‖e(α(t)) - e(β(t))‖ is o(|t|^k)
as t tends to 0 through nonzero real values. Take the disjoint union of the
resulting quotients over p, with projection given by the point of passage.
For k = 1 this is the curve description of the tangent bundle. For nonnegative
integer k, does it give the tangent bundle of order k, and for noninteger real
k ≥ 0, what bundle does it give?

The identification to establish is with the ordinary bundle of m-jets of curves,
where m = floor(k). Here the tangent bundle of order m means the curve-jet
bundle, not the m-fold iteration of the tangent functor. Curves are represented
by maps defined on ℝ that are smooth near 0, with no condition away from 0.
The value at 0 is fixed to be p. Thus the jet coordinates in e are the unscaled
derivatives of orders 1 through m at 0, indexed by i : Fin m at order i + 1;
for m = 0 the tuple is empty. The little-o relation is independent of the
smooth chart. The identification sends the contact class of each curve to the
jet class of that same curve. On both sides, the local bundle trivializations
are given by the base point and this derivative tuple, with smooth changes of
trivialization on overlaps, so the identification is smooth in both directions.
-/

namespace OMA.S_mo_225259

open Filter
open scoped ContDiff Topology

abbrev SmoothChart (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  {e : OpenPartialHomeomorph M E //
    e ∈ IsManifold.maximalAtlas (modelWithCornersSelf ℝ E) ∞ M}

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

abbrev Curve (p : M) :=
  {a : ℝ → M // a 0 = p ∧
    ContMDiffAt (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ E) ∞ a 0}

def ContactIn (k : ℝ) (e : OpenPartialHomeomorph M E) {p : M}
    (a b : Curve (E := E) p) : Prop :=
  Asymptotics.IsLittleO (nhdsWithin (0 : ℝ) ({0}ᶜ : Set ℝ))
    (fun t : ℝ => e (a.val t) - e (b.val t))
    (fun t : ℝ => Real.rpow |t| k)

noncomputable def jetCoordinates (m : ℕ) (e : OpenPartialHomeomorph M E) {p : M}
    (a : Curve (E := E) p) : Fin m → E :=
  fun i => iteratedDeriv (i.val + 1) (fun t : ℝ => e (a.val t)) 0

abbrev ContactFiber (k : ℝ) (p : M) :=
  Quot (ContactIn k (chartAt E p) (p := p))

abbrev JetFiber (m : ℕ) (p : M) :=
  Quot (fun a b : Curve (E := E) p =>
    jetCoordinates m (chartAt E p) a = jetCoordinates m (chartAt E p) b)

def HasJetTrivializations (m : ℕ) (F : M → Type*)
    [TopologicalSpace (Bundle.TotalSpace (Fin m → E) F)]
    (q : (p : M) → Curve (E := E) p → F p) : Prop :=
  let I := (modelWithCornersSelf ℝ E).prod (modelWithCornersSelf ℝ (Fin m → E))
  ∃ T : SmoothChart E M → Bundle.Trivialization (Fin m → E)
      (Bundle.TotalSpace.proj : Bundle.TotalSpace (Fin m → E) F → M),
    (∀ e, (T e).baseSet = e.val.source) ∧
    (∀ (e : SmoothChart E M) (p : M), p ∈ e.val.source →
      ∀ a : Curve (E := E) p, T e ⟨p, q p a⟩ = (p, jetCoordinates m e.val a)) ∧
    (∀ e e', ContMDiffOn I I ∞
      (fun z : M × (Fin m → E) => T e' ((T e).toOpenPartialHomeomorph.symm z))
      {z | z.1 ∈ e.val.source ∩ e'.val.source})

theorem main : ∀ [FiniteDimensional ℝ E] [IsManifold (modelWithCornersSelf ℝ E) ∞ M],
    ∀ k : ℝ, 0 ≤ k →
    let m := Nat.floor k
    let F := ContactFiber (E := E) (M := M) k
    let J := JetFiber (E := E) (M := M) m
    let qF : (p : M) → Curve (E := E) p → F p := fun _ a => Quot.mk _ a
    let qJ : (p : M) → Curve (E := E) p → J p := fun _ a => Quot.mk _ a
    (∀ (e : SmoothChart E M) (p : M), p ∈ e.val.source →
      ∀ a b : Curve (E := E) p,
        (ContactIn k e.val a b ↔ ContactIn k (chartAt E p) a b) ∧
        (ContactIn k e.val a b ↔ jetCoordinates m e.val a = jetCoordinates m e.val b)) ∧
    (∃ (τF : TopologicalSpace (Bundle.TotalSpace (Fin m → E) F))
        (τJ : TopologicalSpace (Bundle.TotalSpace (Fin m → E) J)),
      letI := τF
      letI := τJ
      HasJetTrivializations (E := E) m F qF ∧ HasJetTrivializations (E := E) m J qJ ∧
      ∃ h : Bundle.TotalSpace (Fin m → E) F ≃ₜ Bundle.TotalSpace (Fin m → E) J,
        ∀ (p : M) (a : Curve (E := E) p), h ⟨p, qF p a⟩ = ⟨p, qJ p a⟩) := by
  sorry

end OMA.S_mo_225259
