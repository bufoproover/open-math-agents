import Mathlib

/-!
# Existence of anti-symmetric hochschild homology representatives

Source: https://mathoverflow.net/questions/322584
Credit: @bufoproover

Let A be a unital associative algebra over a field k of arbitrary characteristic,
and let M be a unital A-bimodule over k. The commutator Lie algebra of A acts on
M by a · m = am − ma. Antisymmetrization of the algebra factors, using the
signed sum over permutations without division by a factorial, induces a map
from Lie homology with these adjoint coefficients to Hochschild homology with
coefficients in M.

The source asks when this map is surjective, citing smooth commutative algebras
and universal enveloping algebras as motivation. The proposed generalization
asserts surjectivity for every M in every degree n ≥ 0 whenever A is almost
commutative: it admits an exhaustive increasing multiplicative filtration by
k-subspaces Fₙ, indexed by the natural numbers, with 1 in F₀ and smooth
commutative associated graded k-algebra. The degree n graded piece is Fₙ
modulo the sum of the lower filtration pieces, with zero as that sum in
degree zero. The associated graded algebra is specified by its principal
symbol maps, including their kernels and their compatibility with products
and the unit.

The statement uses unnormalized Hochschild chains and Chevalley–Eilenberg
chains, with the coefficient factor first and the algebra factors indexed
from zero. In the Lie differential the adjoint left action is written as the
right action m · a = ma − am. Each positive-degree differential is specified
by its graph, the span of the pairs consisting of a pure chain and its
differential. In degree zero every chain is a cycle. Surjectivity means that
every Hochschild cycle differs from the antisymmetrization of a Lie cycle of
the same degree by the Hochschild boundary of a chain one degree higher.
-/

namespace OMA.S_mo_322584

open scoped BigOperators

def HasSmoothAssociatedGraded.{u, v} (k : Type u) [Field k]
    (A : Type v) [Ring A] [Algebra k A] : Prop :=
  ∃ (F : ℕ → Submodule k A) (G : Type v) (r : CommRing G),
    letI : CommRing G := r
    ∃ g : Algebra k G,
      letI : Algebra k G := g
      ∃ (S : ℕ → Submodule k G) (p : (i : ℕ) → ↥(F i) →ₗ[k] ↥(S i)),
        IsRingFiltration F (fun i => ⨆ j < i, F j) ∧
        (∀ a : A, ∃ i : ℕ, a ∈ F i) ∧
        Nonempty (GradedAlgebra S) ∧
        Algebra.Smooth k G ∧
        (∀ i, Function.Surjective (p i)) ∧
        (∀ i (x : F i), p i x = 0 ↔ (x : A) ∈ (⨆ j < i, F j)) ∧
        (∃ h : (1 : A) ∈ F 0, (p 0 ⟨1, h⟩ : G) = 1) ∧
        (∀ i j (x : F i) (y : F j),
          ∃ h : (x : A) * (y : A) ∈ F (i + j),
            (p (i + j) ⟨(x : A) * (y : A), h⟩ : G) =
              (p i x : G) * (p j y : G))

variable (k : Type*) (A : Type*) (M : Type*)
variable [Field k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]

abbrev HochschildChain (n : ℕ) :=
  TensorProduct k M (TensorPower k n A)

abbrev LieChain (n : ℕ) :=
  TensorProduct k M ↥(ExteriorAlgebra.exteriorPower k n A)

noncomputable def hochschildPure (n : ℕ) (m : M) (a : Fin n → A) :
    HochschildChain k A M n :=
  TensorProduct.tmul k m (PiTensorProduct.tprod k a)

noncomputable def liePure (n : ℕ) (m : M) (a : Fin n → A) :
    LieChain k A M n :=
  TensorProduct.tmul k m (exteriorPower.ιMulti k n a)

noncomputable def antisymmetrize (n : ℕ) :
    LieChain k A M n →ₗ[k] HochschildChain k A M n := by
  refine TensorProduct.map (LinearMap.id : M →ₗ[k] M) ?_
  first
  | exact exteriorPower.toTensorPower k A n
  | exact exteriorPower.alternatingMapLinearEquiv
      (MultilinearMap.alternatization (PiTensorProduct.tprod k))

variable [Module A M] [Module Aᵐᵒᵖ M]

noncomputable def hochschildBoundaryPure (n : ℕ) (m : M)
    (a : Fin (n + 1) → A) : HochschildChain k A M n :=
  hochschildPure k A M n (MulOpposite.op (a 0) • m) (fun j => a j.succ) +
    (∑ i : Fin n, ((-1 : k) ^ (i.val + 1)) •
      hochschildPure k A M n m (fun j =>
        if j < i then a j.castSucc
        else if j = i then a i.castSucc * a i.succ
        else a j.succ)) +
    ((-1 : k) ^ (n + 1)) •
      hochschildPure k A M n (a (Fin.last n) • m) (fun j => a j.castSucc)

noncomputable def lieBracketBoundaryPure :
    (n : ℕ) → M → (Fin (n + 1) → A) → LieChain k A M n
  | 0, _, _ => 0
  | n + 1, m, a =>
    ∑ i : Fin (n + 2), ∑ j : Fin (n + 1),
      let t := i.succAbove j
      if i < t then
        ((-1 : k) ^ (i.val + t.val)) •
          liePure k A M (n + 1) m
            (Fin.cons (⁅a i, a t⁆) (fun q : Fin n => a (i.succAbove (j.succAbove q))))
      else 0

noncomputable def lieBoundaryPure (n : ℕ) (m : M) (a : Fin (n + 1) → A) :
    LieChain k A M n :=
  (∑ i : Fin (n + 1), ((-1 : k) ^ i.val) •
    liePure k A M n (MulOpposite.op (a i) • m - a i • m)
      (fun j => a (i.succAbove j))) +
    lieBracketBoundaryPure k A M n m a

noncomputable def hochschildBoundary (n : ℕ) :
    Submodule k (HochschildChain k A M (n + 1) × HochschildChain k A M n) :=
  Submodule.span k (Set.range fun p : M × (Fin (n + 1) → A) =>
    (hochschildPure k A M (n + 1) p.1 p.2, hochschildBoundaryPure k A M n p.1 p.2))

noncomputable def lieBoundary (n : ℕ) :
    Submodule k (LieChain k A M (n + 1) × LieChain k A M n) :=
  Submodule.span k (Set.range fun p : M × (Fin (n + 1) → A) =>
    (liePure k A M (n + 1) p.1 p.2, lieBoundaryPure k A M n p.1 p.2))

def IsCycle {C : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)]
    (d : (n : ℕ) → Submodule k (C (n + 1) × C n)) : (n : ℕ) → C n → Prop
  | 0, _ => True
  | n + 1, z => (z, 0) ∈ d n

theorem main :
    ∀ (k : Type*) (A : Type*) [Field k] [Ring A] [Algebra k A],
      HasSmoothAssociatedGraded k A →
      ∀ (M : Type*) [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
        [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
        (n : ℕ) (z : HochschildChain k A M n),
        IsCycle k (C := HochschildChain k A M) (hochschildBoundary k A M) n z →
        ∃ (y : LieChain k A M n) (w : HochschildChain k A M (n + 1)),
          IsCycle k (C := LieChain k A M) (lieBoundary k A M) n y ∧
          (w, z - antisymmetrize k A M n y) ∈ hochschildBoundary k A M n := by
  sorry

end OMA.S_mo_322584
