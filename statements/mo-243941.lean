import Mathlib

/-!
# Norm of projection onto functions of mean zero

Source: https://mathoverflow.net/questions/243941
Credit: @bufoproover

Let X be a finite set and Y a real or complex Banach space. Equip the functions
ζ : X → Y with the unnormalized ℓ² norm, the square root of the sum of the
squared coordinate norms. This space is the direct sum of the constant
functions and the subspace of functions whose sum over X is zero. The
projection Q onto the latter subspace subtracts the mean at each coordinate:
Qζ(x) = ζ(x) − |X|⁻¹ • ∑ s ∈ X, ζ(s). If Y is a Hilbert space, this is
an orthogonal projection.

For which Banach spaces Y does Q have operator norm exactly 1? For each finite
X, the classification is that Y must be nonzero and either X has two elements,
or X has at least three elements and the given norm of Y satisfies the
parallelogram identity. When X is empty, Q is the unique operator on the zero
function space, so the formula requires no coordinatewise evaluation. Neither
the empty set nor a singleton gives a norm-one projection.
-/

namespace OMA.S_mo_243941

open scoped BigOperators

noncomputable def meanZeroProjection (𝕜 : Type*) (X : Type*) (Y : Type*)
    [RCLike 𝕜] [Fintype X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    PiLp 2 (fun _ : X => Y) →L[𝕜] PiLp 2 (fun _ : X => Y) := by
  classical
  let e := PiLp.continuousLinearEquiv 2 𝕜 (fun _ : X => Y)
  let coord (x : X) : (X → Y) →L[𝕜] Y := ContinuousLinearMap.proj x
  let mean : (X → Y) →L[𝕜] Y :=
    (Fintype.card X : 𝕜)⁻¹ • (∑ s : X, coord s)
  let q : (X → Y) →L[𝕜] (X → Y) :=
    ContinuousLinearMap.pi (fun x : X => coord x - mean)
  exact e.symm.toContinuousLinearMap.comp (q.comp e.toContinuousLinearMap)

theorem main :
    ∀ (𝕜 : Type*) (X : Type*) (Y : Type*) [RCLike 𝕜] [Fintype X]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
      ‖meanZeroProjection 𝕜 X Y‖ = 1 ↔
        Nontrivial Y ∧
          (Fintype.card X = 2 ∨ (3 ≤ Fintype.card X ∧ InnerProductSpaceable Y)) := by
  sorry

end OMA.S_mo_243941
