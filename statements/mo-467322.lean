import Mathlib

/-!
# On the conjugation action on the first congruence subgroup of special linear group over p-adic fields

Source: https://mathoverflow.net/questions/467322
Credit: @bufoproover

Let p be an odd prime and L any finite extension of ℚ_p, with the topology
from the valuation extending the p-adic norm. Write O_L for its ring of
integers and m_L for the maximal ideal of O_L. The first congruence subgroup
SL₂¹(O_L) is the kernel of entrywise reduction from SL₂(O_L) to
SL₂(O_L / m_L). Let G be a non-solvable closed subgroup of SL₂¹(O_L).

Does there exist a non-abelian subgroup H of GL₂(O_L) that is finite of
order coprime to p and for which the intersection of hGh⁻¹ over all h in H
is open in G? The statement takes the affirmative form.

Rows and columns are indexed by Fin 2. Closedness is relative to
SL₂¹(O_L), and openness is relative to G, with the topologies induced
from the product topology on matrix entries. The conjugates are taken in
GL₂(O_L) using the usual inclusion of SL₂(O_L). Their intersection lies
in G because the identity belongs to H.
-/

namespace OMA.S_mo_467322

open scoped NNReal

noncomputable def congruenceKernel {R : Type*} [CommRing R] (m : Ideal R) :
    Subgroup (Matrix.SpecialLinearGroup (Fin 2) R) :=
  (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk m)).ker

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], Odd p →
    ∀ (L : Type*) [Field L] [Algebra (Padic p) L]
      [FiniteDimensional (Padic p) L] [Valued L NNReal],
      (∀ x : Padic p, (Valued.v (algebraMap (Padic p) L x) : NNReal) = ‖x‖₊) →
      let R := ↥(Valued.integer L)
      let K : Subgroup (Matrix.SpecialLinearGroup (Fin 2) R) :=
        congruenceKernel (Valued.maximalIdeal L)
      let GL2 := Matrix.GeneralLinearGroup (Fin 2) R
      let ι : K →* GL2 := Matrix.SpecialLinearGroup.toGL.comp K.subtype
      ∀ G : Subgroup K,
        IsClosed (G : Set K) →
        ¬ IsSolvable G →
        ∃ H : Subgroup GL2,
          Finite H ∧ Nat.Coprime (Nat.card H) p ∧ ¬ IsMulCommutative H ∧
          let intersection : Subgroup GL2 :=
            ⨅ h : H, (G.map ι).map (MulAut.conj (h : GL2)).toMonoidHom
          IsOpen ((intersection.comap (ι.comp G.subtype)) : Set G) := by
  sorry

end OMA.S_mo_467322
