import Mathlib

/-!
# Has the Roelcke completion of a topological group any reasonable algebraic structure?

Source: https://mathoverflow.net/questions/269442
Credit: @bufoproover

Let G be a Hausdorff topological group with identity e. As U ranges over all
open neighborhoods of e, the left, right, two-sided, and Roelcke uniformities
have bases given, respectively, by the pairs (x, y) in G × G with y in xU,
in Ux, in xU ∩ Ux, and in UxU. Here y in UxU means that y = a * x * b
for some a and b in U. The Roelcke uniformity is the coarsest uniformity
containing these double-neighborhood entourages. The definition uses `sSup`
because finer uniformities are smaller in Mathlib's order.

Does the Roelcke completion admit a semigroup structure with continuous left
and right shifts by elements of G? The affirmative statement asks for an
associative multiplication on the entire completion that agrees with group
multiplication under the canonical embedding. For each g in G, both
multiplication on the left and multiplication on the right by the image of g
must be continuous on the completion. No continuity is required for shifts
by points outside the image of G.
-/

namespace OMA.S_mo_269442

noncomputable def roelckeUniformSpace (G : Type*) [Group G] [TopologicalSpace G] :
    UniformSpace G :=
  sSup {u : UniformSpace G | ∀ U : Set G, IsOpen U → (1 : G) ∈ U →
    {p : G × G | ∃ a ∈ U, ∃ b ∈ U, p.2 = a * p.1 * b} ∈ u.uniformity}

theorem main :
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
      letI : UniformSpace G := roelckeUniformSpace G
      let i : G → UniformSpace.Completion G := fun g => (g : UniformSpace.Completion G)
      ∃ m : UniformSpace.Completion G → UniformSpace.Completion G →
          UniformSpace.Completion G,
        Std.Associative m ∧
        (∀ g h : G, m (i g) (i h) = i (g * h)) ∧
        (∀ g : G, Continuous (fun x => m (i g) x) ∧
          Continuous (fun x => m x (i g))) := by
  sorry

end OMA.S_mo_269442
