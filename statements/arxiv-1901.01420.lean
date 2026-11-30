import Mathlib

/-!
# Some Baire category properties of topological groups

Source: https://arxiv.org/abs/1901.01420
Credit: @bufoproover

Is each Choquet topological group strong Choquet? The statement asserts the
affirmative. A topological group is a group with continuous multiplication and
inversion.

In the Choquet game on X, innings are indexed by the natural numbers starting
at zero. At inning n, player E chooses a nonempty open set U n, and player N
responds with a nonempty open set V n contained in U n. The set U 0 can be
any nonempty open subset of X; for every n, U (n + 1) must be contained in
V n. Inclusions need not be strict. The sets U n and V n are respectively
the moves numbered 2n and 2n + 1 in the source.

The strong Choquet game has the same rules, except that player E also chooses
a point x n in U n at each inning n, and V n must contain x n.

In either game a strategy for N gives a legal response to each legal finite
history ending with a move by E. At inning n this history includes n + 1
moves by E and n previous responses by N. Player N wins a play exactly when
the intersection of all the open sets played is nonempty. A strategy is
winning if this holds for every infinite play following it. The space is
Choquet, respectively strong Choquet, if N has a winning strategy in the
corresponding game.
-/

namespace OMA.S_arxiv_1901_01420

def LegalChoquetHistory {X : Type*} [TopologicalSpace X] {n : ℕ}
    (U : Fin (n + 1) → Set X) (V : Fin n → Set X) : Prop :=
  (∀ i : Fin (n + 1), IsOpen (U i) ∧ (U i).Nonempty) ∧
    ∀ i : Fin n, IsOpen (V i) ∧ (V i).Nonempty ∧
      V i ⊆ U i.castSucc ∧ U i.succ ⊆ V i

def LegalStrongChoquetHistory {X : Type*} [TopologicalSpace X] {n : ℕ}
    (x : Fin (n + 1) → X) (U : Fin (n + 1) → Set X) (V : Fin n → Set X) : Prop :=
  LegalChoquetHistory U V ∧
    (∀ i : Fin (n + 1), x i ∈ U i) ∧
    (∀ i : Fin n, x i.castSucc ∈ V i)

abbrev ChoquetStrategy (X : Type*) [TopologicalSpace X] :=
  (n : ℕ) → (U : Fin (n + 1) → Set X) → (V : Fin n → Set X) →
    LegalChoquetHistory U V →
      {W : Set X // IsOpen W ∧ W.Nonempty ∧ W ⊆ U (Fin.last n)}

abbrev StrongChoquetStrategy (X : Type*) [TopologicalSpace X] :=
  (n : ℕ) → (x : Fin (n + 1) → X) →
    (U : Fin (n + 1) → Set X) → (V : Fin n → Set X) →
    LegalStrongChoquetHistory x U V →
      {W : Set X // IsOpen W ∧ W ⊆ U (Fin.last n) ∧ x (Fin.last n) ∈ W}

def IsChoquet (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ σ : ChoquetStrategy X,
    ∀ (U V : ℕ → Set X) (h : ∀ n : ℕ,
        LegalChoquetHistory (fun i : Fin (n + 1) => U i.val)
          (fun i : Fin n => V i.val)),
      (∀ n : ℕ, V n = (σ n (fun i => U i.val) (fun i => V i.val) (h n)).val) →
      (⋂ n : ℕ, U n ∩ V n).Nonempty

def IsStrongChoquet (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ σ : StrongChoquetStrategy X,
    ∀ (x : ℕ → X) (U V : ℕ → Set X) (h : ∀ n : ℕ,
        LegalStrongChoquetHistory (fun i : Fin (n + 1) => x i.val)
          (fun i : Fin (n + 1) => U i.val) (fun i : Fin n => V i.val)),
      (∀ n : ℕ,
        V n = (σ n (fun i => x i.val) (fun i => U i.val) (fun i => V i.val) (h n)).val) →
      (⋂ n : ℕ, U n ∩ V n).Nonempty

def Claim : Prop :=
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
      IsChoquet G → IsStrongChoquet G

theorem main : Claim := by
  sorry

end OMA.S_arxiv_1901_01420
