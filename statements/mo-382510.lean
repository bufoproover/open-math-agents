import Mathlib

/-!
# Growth rate of cohomology

Source: https://mathoverflow.net/questions/382510
Credit: @bufoproover

Fix a finite-dimensional, integer-graded vector space V over an arbitrary
field K. Give its tensor powers the total grading, so the degree of a tensor
of homogeneous vectors is the sum of their degrees. Let d be a linear
endomorphism of V ⊗ V of degree 1 with d² = 0. Write s for the operator that
multiplies vectors of degree j by (-1)^j. Require d ⊗ id and s ⊗ d to
anticommute on V ⊗ V ⊗ V.

On the N-th tensor power, let D_N be the sum over adjacent pairs of factors.
In one-based indexing, the term for i, with 1 ≤ i < N, applies d to factors
i and i+1, s to each preceding factor, and the identity to each following
factor. In Lean the index counts the factors preceding the pair. There is no
wraparound term. The sum is empty for N = 0 and N = 1, and the zeroth tensor
power is K. Let V_N be the total cohomology, the kernel of D_N modulo its
image, with dimension taken over K and across all degrees.

Can we prove that dim_K V_N ∼ C a^N N^b as N tends to infinity through the
natural numbers, for some constant C, algebraic number a, and integer b?
The dimensions and the comparison term are viewed in ℂ, and a is algebraic
over ℚ. Asymptotic equivalence means that the difference is little-o of the
comparison term; a comparison term that is eventually zero therefore
requires the dimensions to be eventually zero. The source also tentatively
suggests a combination of polynomials and exponentials without specifying
whether it is an exact or asymptotic formula. The statement below formalizes
the displayed single-term question.
-/

namespace OMA.S_mo_382510

open scoped BigOperators

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

noncomputable def pairGrade (G : ℤ → Submodule K V) (j : ℤ) :
    Submodule K (TensorProduct K V V) :=
  ⨆ p : ℤ, LinearMap.range (TensorProduct.map (G p).subtype (G (j - p)).subtype)

noncomputable def parity (G : ℤ → Submodule K V) [DirectSum.Decomposition G] :
    Module.End K V :=
  let e : V ≃ₗ[K] DirectSum ℤ (fun j => ↥(G j)) := by
    first
    | exact DirectSum.decomposeLinearEquiv G
    | exact DirectSum.decomposeLinearEquiv K G
  let f : DirectSum ℤ (fun j => ↥(G j)) →ₗ[K] V :=
    DirectSum.toModule K ℤ V
      (fun j : ℤ => ((-1 : K) ^ j) • (G j).subtype)
  f.comp e.toLinearMap

noncomputable def pairPower :
    TensorProduct K V V ≃ₗ[K] TensorPower K 2 V :=
  let e : TensorPower K 1 V ≃ₗ[K] V :=
    PiTensorProduct.subsingletonEquiv (0 : Fin 1)
  (TensorProduct.congr e.symm e.symm).trans
    (TensorPower.mulEquiv (n := 1) (m := 1))

noncomputable def blockMap {p q n : ℕ} (h : p + q = n)
    (f : Module.End K (TensorPower K p V))
    (g : Module.End K (TensorPower K q V)) :
    Module.End K (TensorPower K n V) := by
  subst n
  let e := TensorPower.mulEquiv (R := K) (M := V) (n := p) (m := q)
  exact e.toLinearMap.comp ((TensorProduct.map f g).comp e.symm.toLinearMap)

noncomputable def adjacent (G : ℤ → Submodule K V) [DirectSum.Decomposition G]
    (d : Module.End K (TensorProduct K V V)) (n : ℕ) (i : Fin (n - 1)) :
    Module.End K (TensorPower K n V) :=
  let e := pairPower (K := K) (V := V)
  let d₂ := e.toLinearMap.comp (d.comp e.symm.toLinearMap)
  let s : Module.End K (TensorPower K i.val V) :=
    PiTensorProduct.map (fun _ : Fin i.val => parity G)
  blockMap (p := i.val + 2) (q := n - (i.val + 2))
    (by
      have hi := i.isLt
      omega)
    (blockMap (p := i.val) (q := 2) rfl s d₂)
    LinearMap.id

noncomputable def totalDifferential (G : ℤ → Submodule K V)
    [DirectSum.Decomposition G]
    (d : Module.End K (TensorProduct K V V)) (n : ℕ) :
    Module.End K (TensorPower K n V) :=
  ∑ i : Fin (n - 1), adjacent G d n i

noncomputable def cohomologyDim (G : ℤ → Submodule K V)
    [DirectSum.Decomposition G]
    (d : Module.End K (TensorProduct K V V)) (n : ℕ) : ℕ :=
  let D := totalDifferential G d n
  Module.finrank K
    (↥(LinearMap.ker D) ⧸ (LinearMap.range D).comap (LinearMap.ker D).subtype)

theorem main : ∀ [FiniteDimensional K V]
    (G : ℤ → Submodule K V) [DirectSum.Decomposition G]
    (d : Module.End K (TensorProduct K V V)),
    d.comp d = 0 →
    (∀ j : ℤ, (pairGrade G j).map d ≤ pairGrade G (j + 1)) →
    (let L := adjacent G d 3 0
     let R := adjacent G d 3 1
     L.comp R + R.comp L = 0) →
    ∃ (C a : ℂ) (b : ℤ),
      IsAlgebraic ℚ a ∧
        Asymptotics.IsEquivalent Filter.atTop
          (fun n : ℕ => (cohomologyDim G d n : ℂ))
          (fun n : ℕ => C * a ^ n * (n : ℂ) ^ b) := by
  sorry

end OMA.S_mo_382510
