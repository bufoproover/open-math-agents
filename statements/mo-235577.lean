import Mathlib

/-!
# Is an weakly finite R-module Serre subcategory of the category of R-modules?

Source: https://mathoverflow.net/questions/235577
Credit: @bufoproover

Let R be a commutative local ring with maximal ideal m. Let S be the largest
class of R-modules satisfying the following conditions:

1. If M belongs to S, then Hom_R(R/m, M) is finitely generated over R.
2. If M is a nonzero member of S and r is a regular element, then M/rM
   belongs to S, is nonzero, and has dimension dim M minus one. Here r
   ranges over the elements of m that act injectively on M, and rM is
   the image of multiplication by r. Dimension is the Krull dimension
   of the support. The dimension condition is written as
   dim(M/rM) + 1 = dim M, with infinity plus one equal to infinity.
3. If M belongs to S, then Ass(M) is finite. Here Ass(M) consists of the
   prime ideals that are annihilators of individual elements of M.
4. If M belongs to S, then M/Γ_m(M) belongs to S. The submodule Γ_m(M)
   consists of those elements annihilated by some power m^n, for n a
   natural number.

An R-module is weakly finite if it belongs to S, equivalently if it
belongs to some class satisfying all four conditions.

Must the weakly finite R-modules form a Serre subcategory of the category
of all R-modules for every local ring R? A Serre subcategory contains the
zero module and is closed under submodules, quotients, and extensions.
The statement below gives the negative answer under the regular-element
convention in condition 2.
-/

namespace OMA.S_mo_235577

open CategoryTheory

def Admissible.{u, v} (R : Type u) [CommRing R] [IsLocalRing R]
    (S : ObjectProperty (ModuleCat.{v} R)) : Prop :=
  ∀ M : ModuleCat.{v} R, S M →
    Module.Finite R (IsLocalRing.ResidueField R →ₗ[R] M) ∧
    (Nontrivial M → ∀ r : R, r ∈ IsLocalRing.maximalIdeal R → IsSMulRegular M r →
      let Q := M ⧸ (LinearMap.lsmul R M r).range
      S (ModuleCat.of R Q) ∧ Nontrivial Q ∧
        Module.supportDim R Q + 1 = Module.supportDim R M) ∧
    Set.Finite {p : Ideal R | p.IsPrime ∧
      ∃ x : M, p = (⊥ : Submodule R M).colon {x}} ∧
    S (ModuleCat.of R (M ⧸ Ideal.primaryComponent M (IsLocalRing.maximalIdeal R)))

def WeaklyFinite.{u, v} (R : Type u) [CommRing R] [IsLocalRing R] :
    ObjectProperty (ModuleCat.{v} R) :=
  fun M => ∃ S : ObjectProperty (ModuleCat.{v} R), Admissible R S ∧ S M

theorem main :
    ¬ (∀ (R : Type*) [CommRing R] [IsLocalRing R], (WeaklyFinite R).IsSerreClass) := by
  sorry

end OMA.S_mo_235577
