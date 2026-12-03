import OMAStatements.S_mo_335008

namespace OMA.S_mo_335008

open CategoryTheory CategoryTheory.Limits Topology

inductive Two.{w} : Type w
  | low | high

section
universe w
instance : TopologicalSpace Two.{w} := ⊥
instance : DiscreteTopology Two.{w} := ⟨rfl⟩
end

abbrev JumpStage.{u,w} (i : Ordinal.{u}) :=
  ↥({x : Two.{w} | x = Two.low ∨ Ordinal.omega0 ≤ i} : Set Two.{w})

def liftStage.{u,w} {i j : Ordinal.{u}} (h : i ≤ j) :
    ContinuousMap (JumpStage.{u,w} i) (JumpStage.{u,w} j) :=
  ⟨fun x => ⟨x.val, x.property.imp_right (fun hx => hx.trans h)⟩, continuous_of_discreteTopology⟩

abbrev jumpDiagram.{u,v} (o : Ordinal.{u}) : OrdinalDiagram.{u,v} o where
  obj i := TopCat.of (JumpStage.{u,max (u+1) v} i.val)
  map h := TopCat.ofHom (liftStage (leOfHom h))
  map_id i := by ext x; rfl
  map_comp a b := by ext x; rfl

lemma discreteCellZero.{w} {A : Type w} [TopologicalSpace A] [DiscreteTopology A]
    (a : RelCWComplex.cell (C := (Set.univ : Set A)) 0) :
    RelCWComplex.openCell 0 a = {a.val} := by
  change (fun _ : Fin 0 → ℝ => a.val) '' Metric.ball 0 1 = {a.val}
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact Set.mem_singleton _
  · intro hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact ⟨0, Metric.mem_ball_self (by norm_num), rfl⟩

lemma discreteSubcomplex {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [DiscreteTopology A] [DiscreteTopology B] (f : ContinuousMap A B)
    (hf : Function.Injective f) : IsSubcomplexInclusion f := by
  refine ⟨IsClosedEmbedding.of_continuous_injective_isClosedMap f.continuous hf
    (fun _ _ => isClosed_discrete _), ?_⟩
  intro n
  cases n with
  | zero =>
    intro a
    refine ⟨⟨f a.val, Set.mem_univ _⟩, ?_⟩
    rw [discreteCellZero, discreteCellZero, Set.image_singleton]
  | succ n =>
    intro a
    exact PEmpty.elim a

lemma jumpSuccessor.{u,v} {o : Ordinal.{u}} (hlim : Order.IsSuccLimit o) (i : Set.Iio o) :
    ∃ r : ContinuousMap ((jumpDiagram.{u,v} o).obj (nextStage hlim i)) ((jumpDiagram.{u,v} o).obj i),
      r ⟨Two.low, Or.inl rfl⟩ = ⟨Two.low, Or.inl rfl⟩ ∧
      ContinuousMap.HomotopicRel (stageInclusion.{u,v} (jumpDiagram o) (nextStage hlim i))
        ((stageInclusion.{u,v} (jumpDiagram o) i).comp r)
        (Set.range (transition.{u,v} (jumpDiagram o) (show i ≤ nextStage hlim i from Order.le_succ i.val))) := by
  let k := nextStage hlim i
  let r : ContinuousMap (JumpStage.{u,max (u+1) v} k.val) (JumpStage.{u,max (u+1) v} i.val) :=
    ⟨fun x => ⟨x.val, x.property.imp_right (fun h => by
      by_contra! hi
      exact (not_le_of_gt (Ordinal.isSuccLimit_omega0.succ_lt_iff.mpr hi)) h)⟩,
      continuous_of_discreteTopology⟩
  refine ⟨r, rfl, ?_⟩
  have eq : stageInclusion.{u,v} (jumpDiagram o) k =
      (stageInclusion.{u,v} (jumpDiagram o) i).comp r := by
    ext x
    have he := congrArg (fun m : (jumpDiagram.{u,v} o).obj i ⟶ colimit (jumpDiagram.{u,v} o) => m (r x))
      (colimit.w (jumpDiagram.{u,v} o) (homOfLE (show i ≤ k from Order.le_succ i.val)))
    exact he
  rw [← eq]
  exact ⟨ContinuousMap.HomotopyRel.refl _ _⟩

def jumpLabels.{u,v} (o : Ordinal.{u}) : Cocone (jumpDiagram.{u,v} o) where
  pt := TopCat.of Two.{max (u+1) v}
  ι := {
    app i := TopCat.ofHom ⟨Subtype.val, continuous_of_discreteTopology⟩
    naturality := by intro i j h; ext x; rfl }

lemma refuteJump.{u,v} : ¬ LongSequenceClaim.{u,v} := by
  intro H
  let o : Ordinal.{u} := Ordinal.omega0 + Ordinal.omega0
  have hl : Order.IsSuccLimit o := Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0
  let F := jumpDiagram.{u,v} o
  let p (i : Set.Iio o) : F.obj i := ⟨Two.low, Or.inl rfl⟩
  let cw (i : Set.Iio o) : CWComplex (Set.univ : Set (F.obj i)) :=
    show CWComplex (Set.univ : Set (JumpStage.{u,max (u+1) v} i.val)) from inferInstance
  have ht (i : Set.Iio o) : T2Space (F.obj i) :=
    show T2Space (JumpStage.{u,max (u+1) v} i.val) from inferInstance
  have hp (i j : Set.Iio o) (h : i ≤ j) : transition.{u,v} F h (p i) = p j := rfl
  have hc (i j : Set.Iio o) (h : i ≤ j) :
      letI ci := cw i
      letI cj := cw j
      IsSubcomplexInclusion (transition.{u,v} F h) := by
    change IsSubcomplexInclusion (liftStage (show i.val ≤ j.val from h))
    apply discreteSubcomplex
    intro x y hxy
    exact Subtype.ext (congrArg (fun t : JumpStage.{u,max (u+1) v} j.val => t.val) hxy)
  obtain ⟨g, _, _, ⟨K⟩⟩ := H o hl F p cw ht hp hc (jumpSuccessor hl)
  let z := zeroStage hl
  let k : Set.Iio o := ⟨Ordinal.omega0, by
    change Ordinal.omega0 < o
    simpa only [o, add_zero] using
      (Ordinal.isNormal_add_right (Ordinal.omega0 : Ordinal.{u})).strictMono Ordinal.omega0_pos⟩
  let a : F.obj k := ⟨Two.high, Or.inr le_rfl⟩
  let y := stageInclusion.{u,v} F k a
  let q : ContinuousMap (cwHomotopyColimit.{u,v} F) Two.{max (u+1) v} :=
    (colimit.desc F (jumpLabels.{u,v} o)).hom
  have hq (i : Set.Iio o) (x : F.obj i) : q (stageInclusion.{u,v} F i x) = x.val := by
    exact congrArg (fun m : F.obj i ⟶ (jumpLabels.{u,v} o).pt => m x)
      (colimit.ι_desc (jumpLabels.{u,v} o) i)
  have hx : (g y).val = Two.low :=
    (g y).property.resolve_right (not_le_of_gt Ordinal.omega0_pos)
  have hcon : Continuous (fun t : ↑unitInterval => q (K (t, y))) :=
    q.continuous.comp (K.continuous.comp (continuous_id.prodMk continuous_const))
  have he : q (K (0, y)) = q (K (1, y)) := PreconnectedSpace.constant inferInstance hcon
  rw [ContinuousMap.HomotopyWith.apply_zero, ContinuousMap.HomotopyWith.apply_one] at he
  change q (stageInclusion.{u,v} F z (g y)) = q y at he
  rw [hq, hx, show y = stageInclusion.{u,v} F k a from rfl, hq] at he
  exact Two.noConfusion he

end OMA.S_mo_335008

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_335008.main) := by
  exact OMA.S_mo_335008.refuteJump
