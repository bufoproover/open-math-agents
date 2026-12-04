import Mathlib

/-!
# Isomorphism of probability spaces

Source: https://mathoverflow.net/questions/257710
Credit: @bufoproover

Let `f : X → Y` be surjective, with no injectivity assumption. Equip `Y` with
a σ-algebra `𝒴` and equip `X` with `σ(f)`, the σ-algebra consisting exactly of
the inverse images of sets in `𝒴`. A measure `ν` on `Y` pulls back by assigning
each measurable `B` in `X` the value `ν (f '' B)`. A measure `μ` on `X` pushes
forward by assigning each measurable `A` in `Y` the value `μ (f ⁻¹' A)`.
The question asks what relation this gives between the spaces when `f` need
not be a bijection.

The relation is an isomorphism of the measured σ-algebras, not a bijection of
the underlying point sets. On measurable sets, inverse image and direct image
are inverse to one another, and inverse image preserves complements and unions
of sequences indexed by `ℕ`, starting at zero. It also preserves the values
of corresponding measures. Pushforward and pullback are inverse operations on
all measures, including probability measures. The set correspondence is by
literal equality of measurable sets, not equality modulo null sets.
-/

namespace OMA.S_mo_257710

open MeasureTheory Set

theorem main : ∀ {X Y : Type*} [mY : MeasurableSpace Y] (f : X → Y),
    Function.Surjective f →
    letI : MeasurableSpace X := MeasurableSpace.comap f mY
    (∃ e : {A : Set Y // MeasurableSet A} ≃ {B : Set X // MeasurableSet B},
      (∀ A, (e A).val = f ⁻¹' A.val) ∧
      (∀ B, (e.symm B).val = f '' B.val) ∧
      (∀ A, (e ⟨A.valᶜ, MeasurableSet.compl A.property⟩).val = (e A).valᶜ) ∧
      (∀ A : ℕ → {A : Set Y // MeasurableSet A},
        (e ⟨⋃ n, (A n).val, MeasurableSet.iUnion (fun n => (A n).property)⟩).val =
          ⋃ n, (e (A n)).val) ∧
      (∀ (μ : Measure X) A, Measure.map f μ A.val = μ (e A).val)) ∧
    (∃ pullback : Measure Y → Measure X,
      (∀ (ν : Measure Y) (B : Set X), MeasurableSet B →
        pullback ν B = ν (f '' B)) ∧
      Function.LeftInverse pullback (Measure.map f) ∧
      Function.RightInverse pullback (Measure.map f)) := by
  sorry

end OMA.S_mo_257710
