import Mathlib

/-!
# Homotopy colimits of long sequences

Source: https://mathoverflow.net/questions/335008
Credit: @bufoproover

Let λ be a nonzero limit ordinal, viewed as the category of ordinals strictly
below λ with an arrow α → β whenever α ≤ β. Let F be a diagram of pointed
spaces indexed by this category. Write X = F(0) and Y = hocolim F.

Suppose every transition map identifies its source with a CW subcomplex of
its target. As clarified in the source discussion, each stage has one fixed
CW structure for all maps into and out of that stage. A subcomplex inclusion
is represented by a closed embedding that sends each open cell onto an open
cell of the same dimension.

Suppose also that for every β < λ the inclusion F(β + 1) → Y is homotopic,
by a homotopy fixed on the image of F(β) in F(β + 1), to a map that factors
through the inclusion F(β) → Y. There is no requirement that a stage at a
limit index be the union of its predecessors.

The proposed conclusion is that the induced map X → Y is a homotopy
equivalence. This means that the induced map itself has a pointed homotopy
inverse, with the two homotopies fixed at their respective basepoints.
The source asks for a reference beyond the classical case λ = ω.

For Y we use the directed union with its colimit topology and canonical
stage inclusions. This models the homotopy colimit for these diagrams:
the union of the earlier stages in each stage is a CW subcomplex, so the
latching maps are cofibrations. The basepoint of Y is the common image of
the stage basepoints.
-/

namespace OMA.S_mo_335008

open CategoryTheory CategoryTheory.Limits Topology

abbrev OrdinalDiagram.{u, v} (o : Ordinal.{u}) :=
  Set.Iio o ⥤ TopCat.{max (u + 1) v}

noncomputable def zeroStage.{u} {o : Ordinal.{u}}
    (hlim : Order.IsSuccLimit o) : Set.Iio o :=
  ⟨0, by
    change ⊥ < o
    apply bot_lt_iff_ne_bot.mpr
    intro h
    apply hlim.not_isMin
    rw [h]
    intro b hb
    exact bot_le⟩

noncomputable def nextStage.{u} {o : Ordinal.{u}}
    (hlim : Order.IsSuccLimit o) (i : Set.Iio o) : Set.Iio o :=
  ⟨Order.succ i.val, by
    change Order.succ i.val < o
    have hi : i.val < o := i.property
    apply lt_of_le_of_ne (Order.succ_le_of_lt hi)
    intro h
    have hc : i.val ⋖ Order.succ i.val := by
      rw [Order.succ_eq_add_one]
      exact Order.covBy_add_one i.val
    rw [h] at hc
    exact hlim.isSuccPrelimit i.val hc⟩

def transition.{u, v} {o : Ordinal.{u}} (F : OrdinalDiagram.{u, v} o)
    {i j : Set.Iio o} (h : i ≤ j) : ContinuousMap (F.obj i) (F.obj j) :=
  (F.map (homOfLE h)).hom

def IsSubcomplexInclusion {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CWComplex (Set.univ : Set A)] [CWComplex (Set.univ : Set B)]
    (f : ContinuousMap A B) : Prop :=
  IsClosedEmbedding f ∧
    ∀ (n : ℕ) (a : RelCWComplex.cell (C := (Set.univ : Set A)) n),
      ∃ b : RelCWComplex.cell (C := (Set.univ : Set B)) n,
        f '' RelCWComplex.openCell (C := (Set.univ : Set A)) n a =
          RelCWComplex.openCell (C := (Set.univ : Set B)) n b

noncomputable def cwHomotopyColimit.{u, v} {o : Ordinal.{u}}
    (F : OrdinalDiagram.{u, v} o) : TopCat.{max (u + 1) v} :=
  colimit F

noncomputable def stageInclusion.{u, v} {o : Ordinal.{u}}
    (F : OrdinalDiagram.{u, v} o) (i : Set.Iio o) :
    ContinuousMap (F.obj i) (cwHomotopyColimit.{u, v} F) :=
  (colimit.ι F i).hom

abbrev LongSequenceClaim.{u, v} : Prop :=
  ∀ (o : Ordinal.{u}) (hlim : Order.IsSuccLimit o)
    (F : OrdinalDiagram.{u, v} o)
    (p : ∀ i, F.obj i)
    (cw : ∀ i, CWComplex (Set.univ : Set (F.obj i))),
    (∀ i, T2Space (F.obj i)) →
    (∀ i j (h : i ≤ j), transition.{u, v} F h (p i) = p j) →
    (∀ i j (h : i ≤ j),
      letI ci := cw i
      letI cj := cw j
      IsSubcomplexInclusion (transition.{u, v} F h)) →
    (∀ i : Set.Iio o,
      let k := nextStage hlim i
      let f := transition.{u, v} F (show i ≤ k from Order.le_succ i.val)
      ∃ r : ContinuousMap (F.obj k) (F.obj i),
        r (p k) = p i ∧
          ContinuousMap.HomotopicRel (stageInclusion.{u, v} F k)
            ((stageInclusion.{u, v} F i).comp r) (Set.range f)) →
    let z := zeroStage hlim
    let j := stageInclusion.{u, v} F z
    ∃ g : ContinuousMap (cwHomotopyColimit.{u, v} F) (F.obj z),
      g (j (p z)) = p z ∧
        ContinuousMap.HomotopicRel (g.comp j) (ContinuousMap.id _) {p z} ∧
        ContinuousMap.HomotopicRel (j.comp g) (ContinuousMap.id _) {j (p z)}

theorem main : LongSequenceClaim := by
  sorry

end OMA.S_mo_335008
