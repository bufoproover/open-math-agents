import Mathlib

/-!
# Products of cones and cones of joins

Source: https://mathoverflow.net/questions/372100
Credit: @bufoproover

The join is the pushout of `CA × B ← A × B → A × CB`, with the maps
given by the inclusions at the bases of the cones. In the unpointed
setting, `C(A * B)` is homeomorphic to `CA × CB` by a homeomorphism
extending the inclusion of the join. The pointed Cartesian version is
suspect: if `P` is a one-point space, then `CP = P` and `A * P = CA`,
so the proposed formula compares `C(CA)` with `CA`. The question asks for
a pointed analogue. The edit suggests comparing ordinary and reduced
cones on CW complexes other than the one-point space.

The analogue stated here uses smash products and ranges over all compact
Hausdorff spaces `A` and `B` with chosen basepoints, including one-point
spaces. Cone heights lie in the real interval `[0, 1]`, with apex at `0`
and base at `1`. The reduced cone `Cᵣ X` collapses the height-zero slice
and the entire basepoint line to a single point. The smash product
collapses all pairs with a basepoint coordinate to a single point.
Products and quotients have their usual topologies.

Let `J` be the image of the pointed pushout in `Cᵣ A ∧ Cᵣ B`. It is the
union of the images of `Cᵣ A × B` and `A × Cᵣ B`, using the height-one
inclusions for `B` and `A`, respectively. Give `J` the subspace topology
and the smash basepoint. The required homeomorphism from `Cᵣ J` to
`Cᵣ A ∧ Cᵣ B` must send each height-one class of a point of `J` to
that point in the smash product.
-/

namespace OMA.S_mo_372100

open unitInterval

abbrev Collapse {X : Type*} (s : Set X) :=
  Quot (fun x y : X => x ∈ s ∧ y ∈ s)

abbrev ReducedCone {X : Type*} (x₀ : X) :=
  Collapse {p : X × I | p.2 = 0 ∨ p.1 = x₀}

def coneMk {X : Type*} (x₀ x : X) (t : I) : ReducedCone x₀ :=
  Quot.mk _ (x, t)

noncomputable def conePoint {X : Type*} (x₀ : X) : ReducedCone x₀ :=
  coneMk x₀ x₀ 0

abbrev Smash {X Y : Type*} (x₀ : X) (y₀ : Y) :=
  Collapse {p : X × Y | p.1 = x₀ ∨ p.2 = y₀}

def smashMk {X Y : Type*} (x₀ : X) (y₀ : Y) (x : X) (y : Y) : Smash x₀ y₀ :=
  Quot.mk _ (x, y)

abbrev ConeSmash {A B : Type*} (a₀ : A) (b₀ : B) :=
  Smash (conePoint a₀) (conePoint b₀)

abbrev JoinImage {A B : Type*} (a₀ : A) (b₀ : B) :=
  {z : ConeSmash a₀ b₀ //
    z ∈ Set.range (fun p : ReducedCone a₀ × B =>
      smashMk (conePoint a₀) (conePoint b₀) p.1 (coneMk b₀ p.2 1)) ∪
    Set.range (fun p : A × ReducedCone b₀ =>
      smashMk (conePoint a₀) (conePoint b₀) (coneMk a₀ p.1 1) p.2)}

noncomputable def joinPoint {A B : Type*} (a₀ : A) (b₀ : B) : JoinImage a₀ b₀ :=
  ⟨smashMk (conePoint a₀) (conePoint b₀) (conePoint a₀) (coneMk b₀ b₀ 1),
    Or.inl ⟨(conePoint a₀, b₀), rfl⟩⟩

theorem main :
    ∀ {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
      [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B]
      (a₀ : A) (b₀ : B),
      ∃ h : ReducedCone (joinPoint a₀ b₀) ≃ₜ ConeSmash a₀ b₀,
        ∀ j : JoinImage a₀ b₀, h (coneMk (joinPoint a₀ b₀) j 1) = j.val := by
  sorry

end OMA.S_mo_372100
