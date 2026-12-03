import Mathlib

/-!
# Can the set of parafinite congruences be descriptive-set-theoretically complicated?

Source: https://mathoverflow.net/questions/459636
Credit: @bufoproover

Let A be an algebra on ℕ in a finite language Σ. The language has finitely
many operation symbols in total and no relation symbols. An operation of arity
n takes a tuple indexed by `Fin n`; arity zero is allowed. A congruence is an
equivalence relation preserved by all basic operations.

Code each relation by its Boolean characteristic function on ℕ × ℕ. The
product of the discrete Boolean topologies gives the usual Cantor topology
after reindexing the coordinates by ℕ. The congruences of A form a closed
subspace C_A of this space.

For an equivalence relation E on ℕ, let ∼_E be the largest congruence of A
contained in E, ordered by inclusion of relations. A congruence is parafinite
if it equals ∼_E for some E with finitely many equivalence classes. E itself
need not be a congruence. Write P_A for the set of parafinite congruences.
The source gives a Σ¹₁ upper bound: once a congruence R is contained in E,
its greatestness can be checked by requiring, for each pair in E outside R,
a finite derivation showing that identifying the pair forces an identification
outside E.

Can P_A be non-Borel for some such A? The weaker question asks whether P_A can
fail to be Σ⁰₂, the class of countable unions of closed sets and the
complexity of the finite-class condition on equivalence relations. Both
complexity tests use the subspace topology on C_A. The two affirmative
answers are stated as separate existence claims.
-/

namespace OMA.S_mo_459636

abbrev RelationCode := (ℕ × ℕ) → Bool

noncomputable def relationCode (R : Setoid ℕ) : RelationCode := by
  classical
  exact Set.boolIndicator {p : ℕ × ℕ | R.r p.1 p.2}

def IsCongruence {L : FirstOrder.Language} (A : L.Structure ℕ)
    (R : Setoid ℕ) : Prop :=
  ∃ B : L.Prestructure R, @FirstOrder.Language.Prestructure.toStructure L ℕ R B = A

def IsParafinite {L : FirstOrder.Language} (A : L.Structure ℕ)
    (R : Setoid ℕ) : Prop :=
  ∃ E : Setoid ℕ, Finite (Quotient E) ∧
    IsGreatest {S : Setoid ℕ | IsCongruence A S ∧ S ≤ E} R

def congruenceSpace {L : FirstOrder.Language} (A : L.Structure ℕ) :
    Set RelationCode :=
  {c | ∃ R : Setoid ℕ, IsCongruence A R ∧ c = relationCode R}

def parafiniteCongruences {L : FirstOrder.Language} (A : L.Structure ℕ) :
    Set ↥(congruenceSpace A) :=
  {c | ∃ R : Setoid ℕ, IsParafinite A R ∧ c.val = relationCode R}

theorem main :
    letI : TopologicalSpace Bool := ⊥
    (∃ (L : FirstOrder.Language.{0, 0}) (A : L.Structure ℕ),
      L.IsAlgebraic ∧ Finite (Σ n : ℕ, L.Functions n) ∧
        ¬ @MeasurableSet _ (borel ↥(congruenceSpace A)) (parafiniteCongruences A)) ∧
    (∃ (L : FirstOrder.Language.{0, 0}) (A : L.Structure ℕ),
      L.IsAlgebraic ∧ Finite (Σ n : ℕ, L.Functions n) ∧
        ¬ (∃ F : ℕ → Set ↥(congruenceSpace A),
          (∀ n, IsClosed (F n)) ∧ parafiniteCongruences A = (⋃ n, F n))) := by
  sorry

end OMA.S_mo_459636
