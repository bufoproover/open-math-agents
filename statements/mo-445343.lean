import Mathlib

/-!
# Do Grothendieck topoi with enough points satisfy the fan theorem internally?

Source: https://mathoverflow.net/questions/445343
Credit: @bufoproover

Fourman and Hyland proved the full fan theorem internally for spatial topoi,
whereas some localic topoi fail it. Spatial topoi are precisely the localic
topoi with enough points. The question asks whether the full fan theorem
holds internally in every Grothendieck topos with enough points. This
statement takes the affirmative. ([mathoverflow.net](https://mathoverflow.net/questions/445343/do-grothendieck-topoi-with-enough-points-satisfy-the-fan-theorem-internally))

The full fan theorem says that if every infinite binary sequence has a
prefix in an arbitrary internal subset B of the finite binary words, then
there exists a natural number N such that every infinite binary sequence
has a prefix in B of length at most N. There is no decidability assumption
on B. Positions start at zero, and the empty word is an allowed prefix.

A Grothendieck topos is presented by a small site, and enough points means
that a family of point inverse-image functors jointly reflects isomorphisms.
The statement uses Kripke–Joyal semantics: universal assertions are checked
after all stage refinements, and existential witnesses may vary over a
covering sieve. In particular, N need not be a single external bound for
the entire topos. ([leanprover-community.github.io](https://leanprover-community.github.io/mathlib4_docs/Mathlib/CategoryTheory/Sites/Point/Conservative.html))

At a stage X, an arbitrary internal subset B is specified by the closed
membership sieve of each constant finite word. Each coordinate of an
internal path is specified by the two closed sieves on which its bit is
false and true: their intersection is the closure of the empty sieve and
their union is covering. A prefix witness can be taken to be a constant
word on each arrow of a covering sieve, since sections of the constant
sheaf of finite words are locally constant. The same convention applies
to the natural number witness N. ([leanprover-community.github.io](https://leanprover-community.github.io/mathlib4_docs/Mathlib/CategoryTheory/Sites/Closed.html))
-/

namespace OMA.S_mo_445343

open CategoryTheory

def hasEnoughPoints.{u} {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) : Prop :=
  ∃ P : ObjectProperty (GrothendieckTopology.Point.{u, u, u} J),
    P.IsConservativeFamilyOfPoints

variable {C : Type*} [SmallCategory C]

def holdsLocally (J : GrothendieckTopology C) (X : C)
    (P : ∀ Y : C, (Y ⟶ X) → Prop) : Prop :=
  ∃ S : Sieve X, S ∈ J X ∧
    ∀ (Y : C) (f : Y ⟶ X), S.arrows f → P Y f

def isBinaryPath (J : GrothendieckTopology C) {X : C}
    (p : ℕ → Bool → Sieve X) : Prop :=
  ∀ n : ℕ,
    J.IsClosed (p n false) ∧ J.IsClosed (p n true) ∧
      (p n false ⊓ p n true) = J.close (⊥ : Sieve X) ∧
      (p n false ⊔ p n true) ∈ J X

def allPathsMeet (J : GrothendieckTopology C) {X : C}
    (B : List Bool → Sieve X) (allowed : ℕ → Prop) : Prop :=
  ∀ (Y : C) (g : Y ⟶ X) (p : ℕ → Bool → Sieve Y),
    isBinaryPath J p →
      holdsLocally J Y (fun _ h =>
        ∃ w : List Bool, allowed w.length ∧ (B w).arrows (h ≫ g) ∧
          ∀ i : Fin w.length, (p i.val (w.get i)).arrows h)

theorem main :
    ∀ (J : GrothendieckTopology C), hasEnoughPoints J →
      ∀ (X : C) (B : List Bool → Sieve X),
        (∀ w, J.IsClosed (B w)) →
        allPathsMeet J B (fun _ => True) →
        holdsLocally J X (fun _ f =>
          ∃ N : ℕ, allPathsMeet J (fun w => Sieve.pullback f (B w))
            (fun n => n ≤ N)) := by
  sorry

end OMA.S_mo_445343
