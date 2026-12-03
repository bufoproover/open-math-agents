import Mathlib

/-!
# The group of quasi unitary elements of a (simple) Banach algebra

Source: https://mathoverflow.net/questions/437908
Credit: @bufoproover

For a Banach algebra A with group of invertible elements G(A), let QG(A)
consist of those u in G(A) for which the map a ↦ u⁻¹ a u is an isometry
on all of A. Find a Banach algebra A for which QG(A) is not a deformation
retract of G(A).

Here A is a unital complex Banach algebra with a submultiplicative norm,
not necessarily normalized at the identity. The question does not require
A to be simple or prescribe a particular algebra or norm. The group G(A)
has the topology inherited from A, and QG(A) has the subspace topology.
A deformation retract means that the identity of G(A) is homotopic, over
the real interval [0, 1], to a continuous self-map with image in QG(A),
with every point of QG(A) fixed throughout the homotopy.
-/

namespace OMA.S_mo_437908

def quasiUnitarySet (A : Type*) [NormedRing A] : Set Aˣ :=
  {u | Isometry (fun a : A => (↑(u⁻¹) : A) * a * (u : A))}

def IsDeformationRetract {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ f : ContinuousMap X X,
    (∀ x : X, f x ∈ S) ∧
      ContinuousMap.HomotopicRel (ContinuousMap.id X) f S

theorem main :
    ∃ (A : Type) (r : NormedRing A),
      letI : NormedRing A := r
      letI : TopologicalSpace Aˣ :=
        TopologicalSpace.induced (fun u : Aˣ => (u : A)) inferInstance
      Nonempty (NormedAlgebra ℂ A) ∧ CompleteSpace A ∧
        ¬ IsDeformationRetract (quasiUnitarySet A) := by
  sorry

end OMA.S_mo_437908
