import Mathlib

/-!
# How do you categorify the cycle index series?

Source: https://mathoverflow.net/questions/198808
Credit: @bufoproover

Let F be a combinatorial species. Its exponential generating series is
∑_{n ≥ 0} |Fₙ| xⁿ / n!. Baez and Dolan categorify this series by the
disjoint union of the action groupoids (Fₙ × Xⁿ) // Sₙ. Taking groupoid
cardinality recovers the series at x = |X|.

The cycle index series is
Z_F(x₁, x₂, …) = ∑_{n ≥ 0} (1 / n!) ∑_{σ ∈ Sₙ} |Fix(F[σ])| ∏_{i ≥ 1} xᵢ^{σᵢ},
where σᵢ counts cycles of length i, including fixed points as cycles of
length one. Can one construct an n-groupoid, meaning a homotopy n-type,
whose groupoid cardinality is this series?

A species is represented by the finite sets Fₙ and their relabeling
actions of Sₙ = Equiv.Perm (Fin n) for all n ≥ 0, including n = 0.
A grade is a finitely supported vector a, where a j is the exponent of
x_{j+1}. The only size contributing to this grade is ∑_j (j+1) a j.

The affirmative statement uses an ordinary groupoid, which presents a
homotopy 1-type. In grade a, its objects are pairs (σ, f) with cycle
counts a and f fixed by σ. Its morphisms are simultaneous relabelings,
acting by conjugation on σ and by the species action on f. The groupoid
is the disjoint union over all grades. Its cardinality is taken
coefficientwise: in each grade, sum the reciprocal stabilizer orders
over the ambient relabeling orbits meeting that grade. Each cycle
contributes one factor of the variable for its length. No numerical
convergence after substitution is asserted.
-/

namespace OMA.S_mo_198808

open scoped BigOperators

noncomputable def cycleCounts {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ →₀ ℕ :=
  Multiset.toFinsupp (σ.partition.parts.map Nat.pred)

noncomputable def actionGroupoidCardinality (G X : Type*) [Group G] [MulAction G X]
    [Finite G] [Finite X] (P : X → Prop) : ℚ :=
  let Q := {q : Quotient (MulAction.orbitRel G X) //
    ∃ x ∈ MulAction.orbit G (Quotient.out q), P x}
  letI : Fintype Q := Fintype.ofFinite Q
  ∑ q : Q, 1 / (Nat.card ↥(MulAction.stabilizer G (Quotient.out q.1)) : ℚ)

noncomputable def cycleGroupoidSeries (F : ℕ → Type*) [∀ n, Finite (F n)]
    [∀ n, MulAction (Equiv.Perm (Fin n)) (F n)] : MvPowerSeries ℕ ℚ :=
  fun a : ℕ →₀ ℕ =>
    let n := Finsupp.weight (fun j : ℕ => j + 1) a
    let G := Equiv.Perm (Fin n)
    letI : MulAction G G := MulAction.compHom G (MulAut.conj : G →* MulAut G)
    actionGroupoidCardinality G (G × F n) fun p =>
      p.2 ∈ MulAction.fixedBy (F n) p.1 ∧ cycleCounts p.1 = a

noncomputable def cycleIndex (F : ℕ → Type*)
    [∀ n, MulAction (Equiv.Perm (Fin n)) (F n)] : MvPowerSeries ℕ ℚ :=
  fun a : ℕ →₀ ℕ =>
    let n := Finsupp.weight (fun j : ℕ => j + 1) a
    let S := {σ : Equiv.Perm (Fin n) // cycleCounts σ = a}
    letI : Fintype S := Fintype.ofFinite S
    (1 / (Nat.factorial n : ℚ)) *
      ∑ σ : S, (Nat.card ↥(MulAction.fixedBy (F n) σ.1) : ℚ)

theorem main :
    ∀ (F : ℕ → Type*) [∀ n, Finite (F n)]
      [∀ n, MulAction (Equiv.Perm (Fin n)) (F n)],
      cycleGroupoidSeries F = cycleIndex F := by
  sorry

end OMA.S_mo_198808
