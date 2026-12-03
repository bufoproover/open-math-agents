import Mathlib

/-!
# Non-vanishing of left- vs. right-averages over lattices in SL(2, ℝ)

Source: https://mathoverflow.net/questions/278649
Credit: @bufoproover

Let Γ be any lattice in SL(2, ℝ), meaning a discrete subgroup with a
fundamental domain of finite Haar measure for its left translation action.
Use the unit disc model by conjugating the group and the lattice by
T = [[1, -i], [1, i]], which sends i to 0. In the Lean statement, group
elements and the lattice are indexed by their preimages under this
conjugation.

In disc coordinates, for a matrix A with rows (a, b) and (c, d), put
j(A, w) = cw + d and A · w = (aw + b) / j(A, w). Matrix rows and columns
are indexed by 0 and 1. For integers m ≥ 4 and n ≥ 0, put
φₙ(w) = w^n and φₘ,ₙ(g) = j(g⁻¹, 0)^(-m) φₙ(g⁻¹ · 0), with
w^0 = 1 also at w = 0.

The left and right averages are the sums of φₘ,ₙ(γg) and φₘ,ₙ(gγ),
respectively, over all γ in the conjugated lattice, without any
normalization. The question is whether, for every such Γ, m and n, the
left average is not identically zero if and only if the right average
is not identically zero. Non-vanishing means having a nonzero value at
some group element; the two group elements need not be the same.
-/

namespace OMA.S_mo_278649

open MeasureTheory
open scoped Matrix

abbrev RealSL2 := Matrix.SpecialLinearGroup (Fin 2) ℝ

def IsLattice (Γ : Subgroup RealSL2) : Prop :=
  letI : MeasurableSpace RealSL2 := borel RealSL2
  DiscreteTopology ↥Γ ∧
    ∃ μ : Measure RealSL2, μ.IsHaarMeasure ∧
      ∃ F : Set RealSL2, IsFundamentalDomain Γ F μ ∧ μ F < ⊤

noncomputable def cayleyConjugate (g : RealSL2) : Matrix (Fin 2) (Fin 2) ℂ :=
  let T : Matrix (Fin 2) (Fin 2) ℂ := !![1, -Complex.I; 1, Complex.I]
  T * ((g : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal) * T⁻¹

noncomputable def automorphyFactor (A : Matrix (Fin 2) (Fin 2) ℂ)
    (w : Complex.UnitDisc) : ℂ :=
  A 1 0 * (w : ℂ) + A 1 1

noncomputable def discAction (A : Matrix (Fin 2) (Fin 2) ℂ)
    (w : Complex.UnitDisc) : ℂ :=
  (A 0 0 * (w : ℂ) + A 0 1) / automorphyFactor A w

noncomputable def seed (m n : ℤ) (g : RealSL2) : ℂ :=
  let A := cayleyConjugate g⁻¹
  (automorphyFactor A 0) ^ (-m) * (discAction A 0) ^ n

noncomputable def leftAverage (Γ : Subgroup RealSL2) (m n : ℤ) (g : RealSL2) : ℂ :=
  tsum (fun γ : Γ => seed m n ((γ : RealSL2) * g))

noncomputable def rightAverage (Γ : Subgroup RealSL2) (m n : ℤ) (g : RealSL2) : ℂ :=
  tsum (fun γ : Γ => seed m n (g * (γ : RealSL2)))

theorem main :
    ∀ (Γ : Subgroup RealSL2), IsLattice Γ →
      ∀ (m n : ℤ), 4 ≤ m → 0 ≤ n →
        ((∃ g : RealSL2, leftAverage Γ m n g ≠ 0) ↔
          (∃ g : RealSL2, rightAverage Γ m n g ≠ 0)) := by
  sorry

end OMA.S_mo_278649
