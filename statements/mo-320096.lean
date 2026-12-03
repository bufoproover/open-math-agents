import Mathlib

/-!
# Is each Choquet topological group strong Choquet?

Source: https://mathoverflow.net/questions/320096
Credit: @bufoproover

Is each Choquet topological group strong Choquet? The statement asserts that it is,
with no additional separation, metrizability, or countability assumption.

A space is Choquet, respectively strong Choquet, if player II has a winning
strategy in the corresponding game. Rounds are indexed by the natural numbers,
starting at zero. In round n, player I chooses a nonempty open set Uₙ, contained
in the previous reply Vₙ₋₁ when n is positive. Player II then chooses a nonempty
open set Vₙ contained in Uₙ. Inclusions need not be strict. In the strong game,
player I also chooses a point xₙ in Uₙ, and Vₙ must contain xₙ. The ordinary game
has no point choice, represented below by a unit parameter.

A strategy gives a legal reply to every legal finite history ending with the
current move of player I. It is winning if, for every legal infinite play in
which player II follows it at every round, the intersection of all Vₙ is
nonempty. By nesting, this is also the intersection of all Uₙ.
-/

namespace OMA.S_mo_320096

open Set TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

def LegalMove {A : Type*} (admissible : A → Opens X → Prop)
    (a : A) (U : Opens X) : Prop :=
  (U : Set X).Nonempty ∧ admissible a U

def LegalReply {A : Type*} (admissible : A → Opens X → Prop)
    (a : A) (U V : Opens X) : Prop :=
  V ≤ U ∧ LegalMove admissible a V

def LegalHistory {A : Type*} (admissible : A → Opens X → Prop) {n : ℕ}
    (a : Fin (n + 1) → A) (U : Fin (n + 1) → Opens X)
    (V : Fin n → Opens X) : Prop :=
  (∀ i, LegalMove admissible (a i) (U i)) ∧
    (∀ i : Fin n, LegalReply admissible (a i.castSucc) (U i.castSucc) (V i) ∧
      U i.succ ≤ V i)

abbrev Strategy {A : Type*} (admissible : A → Opens X → Prop) : Type _ :=
  ∀ (n : ℕ) (a : Fin (n + 1) → A) (U : Fin (n + 1) → Opens X)
    (V : Fin n → Opens X),
    LegalHistory admissible a U V →
      {W : Opens X // LegalReply admissible (a (Fin.last n)) (U (Fin.last n)) W}

def IsWinning {A : Type*} (admissible : A → Opens X → Prop)
    (σ : Strategy admissible) : Prop :=
  ∀ (a : ℕ → A) (U V : ℕ → Opens X)
    (hU : ∀ i, LegalMove admissible (a i) (U i))
    (hV : ∀ i, LegalReply admissible (a i) (U i) (V i) ∧ U (i + 1) ≤ V i),
    (∀ n : ℕ, V n =
      (σ n (fun i => a i.val) (fun i => U i.val) (fun i => V i.val)
        (And.intro (fun i => hU i.val) (fun i => hV i.val))).val) →
    (⋂ i : ℕ, (V i : Set X)).Nonempty

def IsChoquet (X : Type*) [TopologicalSpace X] : Prop :=
  let admissible : Unit → Opens X → Prop := fun _ _ => True
  ∃ σ : Strategy admissible, IsWinning admissible σ

def IsStrongChoquet (X : Type*) [TopologicalSpace X] : Prop :=
  let admissible : X → Opens X → Prop := fun x U => x ∈ U
  ∃ σ : Strategy admissible, IsWinning admissible σ

theorem main :
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
      IsChoquet G → IsStrongChoquet G := by
  sorry

end OMA.S_mo_320096
