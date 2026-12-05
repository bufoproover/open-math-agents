import OMAStatements.S_mo_187968

namespace Src.S_mo_187968

noncomputable def pruferTwo : AddSubgroup (AddCircle (1 : ℝ)) :=
  AddCommGroup.primaryComponent (AddCircle (1 : ℝ)) 2

def HasFreeAction (A : Type*) [AddGroup A] (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ ρ : A →+ Additive (CategoryTheory.Aut (TopCat.of X)),
    ∀ (a : A) (x : X),
      CategoryTheory.ConcreteCategory.hom (Additive.toMul (ρ a)).hom x = x → a = 0

def Claim : Prop :=
    ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      (∀ n : ℕ, HasFreeAction (ZMod (2 ^ n)) X) →
        HasFreeAction (↥pruferTwo) X 

end Src.S_mo_187968

open Set CategoryTheory Src.S_mo_187968
open scoped PiCountable

abbrev Yt := ℕ → Circle
noncomputable instance : CommGroup Yt := by unfold Yt; infer_instance
noncomputable instance : TopologicalSpace Yt := by unfold Yt; infer_instance
noncomputable instance : CompactSpace Yt := by unfold Yt; infer_instance
noncomputable instance : T2Space Yt := by unfold Yt; infer_instance
noncomputable instance : ConnectedSpace Yt := by unfold Yt; infer_instance
noncomputable instance : IsTopologicalGroup Yt := by unfold Yt; infer_instance
noncomputable instance : MetricSpace Yt := by unfold Yt; exact PiCountable.metricSpace

abbrev Fib := {z : Circle // z ≠ 1}
abbrev New (D : Set Yt) := {d : Yt // d ∈ D} × Fib
abbrev Xt (D : Set Yt) := Yt ⊕ New D

def fiberNew (D : Set Yt) (d : {d : Yt // d ∈ D}) (O : Set Fib) : Set (Xt D) :=
  {x | ∃ z : Fib, z ∈ O ∧ x = Sum.inr (d, z)}

def N (D : Set Yt) (y : Yt) (U : Set Yt) (W : Set Circle) : Set (Xt D) :=
  {x | match x with
       | Sum.inl y' => y' ∈ U
       | Sum.inr p => (p.1.1 : Yt) ∈ U ∧ ((p.1.1 : Yt) ≠ y ∨ (p.2.1 : Circle) ∈ W)}

inductive BasisAt (D : Set Yt) : Xt D → Set (Xt D) → Prop
| inl {y : Yt} {U : Set Yt} {W : Set Circle} :
    IsOpen U → y ∈ U → IsOpen W → (1 : Circle) ∈ W → BasisAt D (Sum.inl y) (N D y U W)
| inr {p : New D} {O : Set Fib} :
    IsOpen O → p.2 ∈ O → BasisAt D (Sum.inr p) (fiberNew D p.1 O)

lemma BasisAt_inl_inv {D : Set Yt} {y : Yt} {b : Set (Xt D)} (h : BasisAt D (Sum.inl y) b) :
    ∃ U W, IsOpen U ∧ y ∈ U ∧ IsOpen W ∧ (1 : Circle) ∈ W ∧ b = N D y U W := by
  cases h with
  | inl hU hy hW h1 => exact ⟨_, _, hU, hy, hW, h1, rfl⟩

lemma BasisAt_inr_inv {D : Set Yt} {p : New D} {b : Set (Xt D)} (h : BasisAt D (Sum.inr p) b) :
    ∃ O, IsOpen O ∧ p.2 ∈ O ∧ b = fiberNew D p.1 O := by
  cases h with
  | inr hO hz => exact ⟨_, hO, hz, rfl⟩

def IsOpenRes (D : Set Yt) (s : Set (Xt D)) : Prop :=
  ∀ x ∈ s, ∃ b, BasisAt D x b ∧ b ⊆ s

@[simp] lemma mem_N_inl {D : Set Yt} {y y' : Yt} {U : Set Yt} {W : Set Circle} :
    Sum.inl y' ∈ N D y U W ↔ y' ∈ U := Iff.rfl
@[simp] lemma mem_N_inr {D : Set Yt} {y : Yt} {U : Set Yt} {W : Set Circle} {p : New D} :
    Sum.inr p ∈ N D y U W ↔ (p.1.1 : Yt) ∈ U ∧ ((p.1.1 : Yt) ≠ y ∨ (p.2.1 : Circle) ∈ W) := Iff.rfl
@[simp] lemma mem_fiberNew {D : Set Yt} {d : {d : Yt // d ∈ D}} {O : Set Fib} {x : Xt D} :
    x ∈ fiberNew D d O ↔ ∃ z : Fib, z ∈ O ∧ x = Sum.inr (d, z) := Iff.rfl

lemma isOpenRes_fiberNew {D : Set Yt} {d : {d : Yt // d ∈ D}} {O : Set Fib} (hO : IsOpen O) :
    IsOpenRes D (fiberNew D d O) := by
  intro x hx
  rcases hx with ⟨z, hzO, rfl⟩
  exact ⟨fiberNew D d O, BasisAt.inr hO hzO, subset_rfl⟩

lemma isOpenRes_N {D : Set Yt} {y : Yt} {U : Set Yt} {W : Set Circle}
    (hU : IsOpen U) (hy : y ∈ U) (hW : IsOpen W) (h1 : (1 : Circle) ∈ W) :
    IsOpenRes D (N D y U W) := by
  intro x hx
  cases x with
  | inl y' =>
      by_cases hyy : y' = y
      · subst y'
        exact ⟨N D y U W, BasisAt.inl hU hy hW h1, subset_rfl⟩
      · let U' := U ∩ {y}ᶜ
        have hU' : IsOpen U' := hU.inter isOpen_compl_singleton
        have hy' : y' ∈ U' := ⟨mem_N_inl.mp hx, by simpa using hyy⟩
        refine ⟨N D y' U' W, BasisAt.inl hU' hy' hW h1, ?_⟩
        intro x' hx'
        cases x' with
        | inl y'' => exact mem_N_inl.mpr (mem_of_mem_inter_left (mem_N_inl.mp hx'))
        | inr p =>
            have hp := mem_N_inr.mp hx'
            exact mem_N_inr.mpr ⟨mem_of_mem_inter_left hp.1, Or.inl (by simpa using hp.1.2)⟩
  | inr p =>
      have hp := mem_N_inr.mp hx
      by_cases hdy : (p.1.1 : Yt) = y
      · have hzW : (p.2.1 : Circle) ∈ W := by
          rcases hp.2 with h | h
          · exact absurd hdy h
          · exact h
        let O := {z : Fib | (z.1 : Circle) ∈ W}
        have hO : IsOpen O := hW.preimage continuous_subtype_val
        refine ⟨fiberNew D p.1 O, BasisAt.inr hO hzW, ?_⟩
        intro x' hx'
        rcases hx' with ⟨z, hzO, rfl⟩
        exact mem_N_inr.mpr ⟨hp.1, Or.inr hzO⟩
      · refine ⟨fiberNew D p.1 univ, BasisAt.inr isOpen_univ (mem_univ _), ?_⟩
        intro x' hx'
        rcases hx' with ⟨z, _, rfl⟩
        exact mem_N_inr.mpr ⟨hp.1, Or.inl hdy⟩

lemma isOpenRes_basis {D : Set Yt} {x : Xt D} {b : Set (Xt D)} (hb : BasisAt D x b) :
    IsOpenRes D b := by
  cases hb with
  | inl hU hy hW h1 => exact isOpenRes_N hU hy hW h1
  | inr hO hz => exact isOpenRes_fiberNew hO

lemma basisAt_inter {D : Set Yt} {x : Xt D} {b1 b2 : Set (Xt D)}
    (h1 : BasisAt D x b1) (h2 : BasisAt D x b2) :
    ∃ b3, BasisAt D x b3 ∧ b3 ⊆ b1 ∩ b2 := by
  cases h1 with
  | inl hU1 hy1 hW1 h11 =>
      cases h2 with
      | inl hU2 hy2 hW2 h12 =>
          refine ⟨N D _ (_ ∩ _) (_ ∩ _), BasisAt.inl (hU1.inter hU2) ⟨hy1, hy2⟩ (hW1.inter hW2) ⟨h11, h12⟩, ?_⟩
          intro x' hx'
          cases x' with
          | inl y' =>
              have hy' := mem_N_inl.mp hx'
              exact ⟨mem_N_inl.mpr hy'.1, mem_N_inl.mpr hy'.2⟩
          | inr p =>
              have hp := mem_N_inr.mp hx'
              refine ⟨mem_N_inr.mpr ⟨hp.1.1, ?_⟩, mem_N_inr.mpr ⟨hp.1.2, ?_⟩⟩
              · rcases hp.2 with h | h
                · exact Or.inl h
                · exact Or.inr h.1
              · rcases hp.2 with h | h
                · exact Or.inl h
                · exact Or.inr h.2
  | inr hO1 hz1 =>
      cases h2 with
      | inr hO2 hz2 =>
          refine ⟨fiberNew D _ (_ ∩ _), BasisAt.inr (hO1.inter hO2) ⟨hz1, hz2⟩, ?_⟩
          intro x' hx'
          rcases hx' with ⟨z, hz, rfl⟩
          exact ⟨⟨z, hz.1, rfl⟩, ⟨z, hz.2, rfl⟩⟩

lemma isOpenRes_univ (D : Set Yt) : IsOpenRes D (univ : Set (Xt D)) := by
  intro x _
  cases x with
  | inl y => exact ⟨N D y univ univ, BasisAt.inl isOpen_univ (mem_univ y) isOpen_univ (mem_univ 1), subset_univ _⟩
  | inr p => exact ⟨fiberNew D p.1 univ, BasisAt.inr isOpen_univ (mem_univ p.2), subset_univ _⟩

lemma isOpenRes_inter {D : Set Yt} {s t : Set (Xt D)} (hs : IsOpenRes D s) (ht : IsOpenRes D t) :
    IsOpenRes D (s ∩ t) := by
  intro x hx
  rcases hs x hx.1 with ⟨b1, hb1, hb1s⟩
  rcases ht x hx.2 with ⟨b2, hb2, hb2s⟩
  rcases basisAt_inter hb1 hb2 with ⟨b3, hb3, hb3sub⟩
  exact ⟨b3, hb3, hb3sub.trans (inter_subset_inter hb1s hb2s)⟩

lemma isOpenRes_sUnion {D : Set Yt} {S : Set (Set (Xt D))} (h : ∀ s ∈ S, IsOpenRes D s) :
    IsOpenRes D (⋃₀ S) := by
  intro x hx
  rcases mem_sUnion.mp hx with ⟨s, hsS, hxs⟩
  rcases h s hsS x hxs with ⟨b, hb, hbs⟩
  exact ⟨b, hb, hbs.trans (subset_sUnion_of_mem hsS)⟩

noncomputable instance resolutionTopology (D : Set Yt) : TopologicalSpace (Xt D) where
  IsOpen := IsOpenRes D
  isOpen_univ := isOpenRes_univ D
  isOpen_inter := fun s t hs ht => isOpenRes_inter hs ht
  isOpen_sUnion := fun S h => isOpenRes_sUnion h

lemma separate_inl_inr (D : Set Yt) (y : Yt) (p : New D) :
    ∃ u v : Set (Xt D), IsOpen u ∧ IsOpen v ∧ Sum.inl y ∈ u ∧ Sum.inr p ∈ v ∧ Disjoint u v := by
  by_cases hdy : y = (p.1.1 : Yt)
  · have hne1 : (1 : Circle) ≠ p.2.1 := Ne.symm p.2.2
    obtain ⟨W, O', hW, hO', h1, hz, hWO⟩ := t2_separation hne1
    let O := {z : Fib | (z.1 : Circle) ∈ O'}
    have hO : IsOpen O := hO'.preimage continuous_subtype_val
    refine ⟨N D y univ W, fiberNew D p.1 O,
      isOpenRes_N isOpen_univ (mem_univ y) hW h1, isOpenRes_fiberNew hO,
      mem_N_inl.mpr (mem_univ y), ⟨p.2, hz, rfl⟩, ?_⟩
    apply disjoint_left.mpr
    intro x hx hx'
    cases x with
    | inl y' => rcases hx' with ⟨z, _, hEq⟩; cases hEq
    | inr q =>
        rcases hx' with ⟨z, hzO, hEq⟩
        cases hEq
        have hpN := mem_N_inr.mp hx
        have hzW : (z.1 : Circle) ∈ W := by
          rcases hpN.2 with h | h
          · exact absurd hdy.symm h
          · exact h
        exact disjoint_left.mp hWO hzW hzO
  · obtain ⟨U, U', hU, hU', hyU, hdU', hUU'⟩ := t2_separation hdy
    have hdU : (p.1.1 : Yt) ∉ U := fun hd => disjoint_left.mp hUU' hd hdU'
    refine ⟨N D y U univ, fiberNew D p.1 univ,
      isOpenRes_N hU hyU isOpen_univ (mem_univ 1), isOpenRes_fiberNew isOpen_univ,
      mem_N_inl.mpr hyU, ⟨p.2, mem_univ p.2, rfl⟩, ?_⟩
    apply disjoint_left.mpr
    intro x hx hx'
    cases x with
    | inl y' => rcases hx' with ⟨z, _, hEq⟩; cases hEq
    | inr q =>
        rcases hx' with ⟨z, _, hEq⟩
        cases hEq
        exact hdU (mem_N_inr.mp hx).1

lemma separate_inr_inr (D : Set Yt) (p q : New D) (hne : (Sum.inr p : Xt D) ≠ Sum.inr q) :
    ∃ u v : Set (Xt D), IsOpen u ∧ IsOpen v ∧ Sum.inr p ∈ u ∧ Sum.inr q ∈ v ∧ Disjoint u v := by
  have hpq : p ≠ q := fun h => hne (congrArg Sum.inr h)
  by_cases hd : p.1 = q.1
  · have hz : p.2 ≠ q.2 := fun h => hpq (Prod.ext hd h)
    obtain ⟨O, O', hO, hO', hp2, hq2, hOO'⟩ := t2_separation hz
    refine ⟨fiberNew D p.1 O, fiberNew D q.1 O',
      isOpenRes_fiberNew hO, isOpenRes_fiberNew hO',
      ⟨p.2, hp2, rfl⟩, ⟨q.2, hq2, rfl⟩, ?_⟩
    apply disjoint_left.mpr
    intro x hx hx'
    rcases hx with ⟨z, hzO, hEq⟩
    rcases hx' with ⟨z', hzO', hEq'⟩
    have hzz : z = z' := by
      have := Sum.inr.inj (hEq.symm.trans hEq')
      exact (Prod.mk.inj this).2
    exact disjoint_left.mp hOO' hzO (hzz.symm ▸ hzO')
  · refine ⟨fiberNew D p.1 univ, fiberNew D q.1 univ,
      isOpenRes_fiberNew isOpen_univ, isOpenRes_fiberNew isOpen_univ,
      ⟨p.2, mem_univ p.2, rfl⟩, ⟨q.2, mem_univ q.2, rfl⟩, ?_⟩
    apply disjoint_left.mpr
    intro x hx hx'
    rcases hx with ⟨z, _, hEq⟩
    rcases hx' with ⟨z', _, hEq'⟩
    have := Sum.inr.inj (hEq.symm.trans hEq')
    exact hd (Prod.mk.inj this).1

noncomputable instance resolutionT2 (D : Set Yt) : T2Space (Xt D) := by
  refine ⟨fun x y2 hne => ?_⟩
  cases x with
  | inl y =>
      cases y2 with
      | inl y' =>
          have hyy' : y ≠ y' := fun h => hne (congrArg Sum.inl h)
          obtain ⟨U, U', hU, hU', hyU, hy'U', hUU'⟩ := t2_separation hyy'
          refine ⟨N D y U univ, N D y' U' univ,
            isOpenRes_N hU hyU isOpen_univ (mem_univ 1), isOpenRes_N hU' hy'U' isOpen_univ (mem_univ 1),
            mem_N_inl.mpr hyU, mem_N_inl.mpr hy'U', ?_⟩
          apply disjoint_left.mpr
          intro x hx hx'
          cases x with
          | inl y'' => exact disjoint_left.mp hUU' (mem_N_inl.mp hx) (mem_N_inl.mp hx')
          | inr p => exact disjoint_left.mp hUU' (mem_N_inr.mp hx).1 (mem_N_inr.mp hx').1
      | inr p => exact separate_inl_inr D y p
  | inr p =>
      cases y2 with
      | inl y' =>
          obtain ⟨u, v, hu, hv, hu_mem, hv_mem, hdis⟩ := separate_inl_inr D y' p
          exact ⟨v, u, hv, hu, hv_mem, hu_mem, hdis.symm⟩
      | inr q => exact separate_inr_inr D p q hne

noncomputable def fiberMap (D : Set Yt) (d : {d : Yt // d ∈ D}) : Circle → Xt D :=
  fun z => @dite (Xt D) (z = 1) (Classical.propDecidable _) (fun _ => Sum.inl d.1)
    (fun hz => Sum.inr (d, ⟨z, hz⟩))

lemma fiberMap_one (D : Set Yt) (d : {d : Yt // d ∈ D}) : fiberMap D d 1 = Sum.inl d.1 := by
  unfold fiberMap
  rw [dif_pos rfl]

lemma fiberMap_of_ne (D : Set Yt) (d : {d : Yt // d ∈ D}) {z : Circle} (hz : z ≠ 1) :
    fiberMap D d z = Sum.inr (d, ⟨z, hz⟩) := by
  unfold fiberMap
  rw [dif_neg hz]

lemma continuous_fiberMap (D : Set Yt) (d : {d : Yt // d ∈ D}) : Continuous (fiberMap D d) := by
  rw [continuous_def]
  intro s hs
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  classical
  by_cases hz1 : z = 1
  · subst hz1
    rw [mem_preimage, fiberMap_one] at hz
    rcases hs _ hz with ⟨b, hb, hbs⟩
    rcases BasisAt_inl_inv hb with ⟨U, W, hU, hdU, hW, h1, rfl⟩
    refine ⟨W, ?_, hW, h1⟩
    intro w hw
    rw [mem_preimage]
    by_cases hw1 : w = 1
    · subst hw1
      rw [fiberMap_one]
      exact hbs (mem_N_inl.mpr hdU)
    · rw [fiberMap_of_ne D d hw1]
      exact hbs (mem_N_inr.mpr ⟨hdU, Or.inr hw⟩)
  · have hzfib : Sum.inr (d, ⟨z, hz1⟩) ∈ s := by
      rw [mem_preimage, fiberMap_of_ne D d hz1] at hz
      exact hz
    rcases hs _ hzfib with ⟨b, hb, hbs⟩
    rcases BasisAt_inr_inv hb with ⟨O, hO, hzO, rfl⟩
    rcases isOpen_induced_iff.mp hO with ⟨V, hV, rfl⟩
    refine ⟨V ∩ {1}ᶜ, ?_, hV.inter isOpen_compl_singleton, ⟨hzO, hz1⟩⟩
    intro w hw
    rw [mem_preimage]
    have hw1 : w ≠ 1 := by simpa using hw.2
    rw [fiberMap_of_ne D d hw1]
    exact hbs (mem_fiberNew.mpr ⟨⟨w, hw1⟩, hw.1, rfl⟩)

def fiberAll (D : Set Yt) (d : {d : Yt // d ∈ D}) : Set (Xt D) :=
  {Sum.inl d.1} ∪ fiberNew D d univ

lemma range_fiberMap (D : Set Yt) (d : {d : Yt // d ∈ D}) :
    Set.range (fiberMap D d) = fiberAll D d := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    by_cases hz : z = 1
    · left
      rw [show fiberMap D d z = Sum.inl d.1 from by unfold fiberMap; rw [dif_pos hz]]
      exact mem_singleton _
    · right
      rw [fiberMap_of_ne D d hz]
      exact mem_fiberNew.mpr ⟨⟨z, hz⟩, mem_univ _, rfl⟩
  · rintro (rfl | hx)
    · exact ⟨1, fiberMap_one D d⟩
    · rcases mem_fiberNew.mp hx with ⟨z, _, rfl⟩
      exact ⟨z.1, fiberMap_of_ne D d z.2⟩

lemma isCompact_fiberAll (D : Set Yt) (d : {d : Yt // d ∈ D}) : IsCompact (fiberAll D d) := by
  rw [← range_fiberMap]
  exact isCompact_range (continuous_fiberMap D d)

lemma exists_N_subset {D : Set Yt} {s : Set (Xt D)} (hs : IsOpen s) {y : Yt}
    (hy : Sum.inl y ∈ s) :
    ∃ U W, IsOpen U ∧ y ∈ U ∧ IsOpen W ∧ (1 : Circle) ∈ W ∧ N D y U W ⊆ s := by
  rcases hs _ hy with ⟨b, hb, hbs⟩
  rcases BasisAt_inl_inv hb with ⟨U, W, hU, hyU, hW, h1, rfl⟩
  exact ⟨U, W, hU, hyU, hW, h1, hbs⟩

noncomputable instance resolutionCompact (D : Set Yt) : CompactSpace (Xt D) := by
  apply isCompact_univ_iff.mp
  rw [isCompact_iff_finite_subcover]
  intro ι U hUo hcov
  classical
  have hYbasis : ∀ y : Yt, ∃ i V W, IsOpen V ∧ y ∈ V ∧ IsOpen W ∧ (1 : Circle) ∈ W ∧
      N D y V W ⊆ U i := by
    intro y
    have hy : Sum.inl y ∈ (univ : Set (Xt D)) := mem_univ _
    rcases mem_iUnion.mp (hcov hy) with ⟨i, hi⟩
    rcases exists_N_subset (hUo i) hi with ⟨V, W, hV, hyV, hW, h1, hsub⟩
    exact ⟨i, V, W, hV, hyV, hW, h1, hsub⟩
  choose iY UY WY hUY hyUY hWY h1Y hsubY using hYbasis
  have hYcov : (univ : Set Yt) ⊆ ⋃ y : Yt, UY y :=
    fun y _ => mem_iUnion.mpr ⟨y, hyUY y⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover UY (fun y => hUY y) hYcov
  have hfiber : ∀ d : {d : Yt // d ∈ D}, ∃ t : Finset ι,
      fiberAll D d ⊆ ⋃ i ∈ t, U i := by
    intro d
    have hcov' : fiberAll D d ⊆ ⋃ i, U i := fun x _ => hcov (mem_univ x)
    exact (isCompact_fiberAll D d).elim_finite_subcover U hUo hcov'
  choose tD htD using hfiber
  let FD : Finset {d : Yt // d ∈ D} := F.subtype (fun d => d ∈ D)
  let T : Finset ι := F.image iY ∪ FD.biUnion (fun d => tD d)
  refine ⟨T, ?_⟩
  intro x _
  cases x with
  | inl y =>
      rcases mem_iUnion.mp (hF (mem_univ y)) with ⟨y0, hy0⟩
      rcases mem_iUnion.mp hy0 with ⟨hy0F, hy0U⟩
      have hxN : Sum.inl y ∈ N D y0 (UY y0) (WY y0) := mem_N_inl.mpr hy0U
      have hxi := hsubY y0 hxN
      apply mem_iUnion.mpr
      refine ⟨iY y0, mem_iUnion.mpr ⟨?_, hxi⟩⟩
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨y0, hy0F, rfl⟩))
  | inr p =>
      rcases p with ⟨dsub, z⟩
      rcases mem_iUnion.mp (hF (mem_univ (dsub.1 : Yt))) with ⟨y0, hy0⟩
      rcases mem_iUnion.mp hy0 with ⟨hy0F, hy0U⟩
      by_cases hdF : (dsub.1 : Yt) ∈ F
      · have hxfib : Sum.inr (dsub, z) ∈ fiberAll D dsub :=
          mem_union_right _ (mem_fiberNew.mpr ⟨z, mem_univ z, rfl⟩)
        rcases mem_iUnion.mp (htD dsub hxfib) with ⟨i, hi⟩
        rcases mem_iUnion.mp hi with ⟨hiT, hxi⟩
        apply mem_iUnion.mpr
        refine ⟨i, mem_iUnion.mpr ⟨?_, hxi⟩⟩
        apply Finset.mem_union.mpr
        exact Or.inr (Finset.mem_biUnion.mpr ⟨dsub, Finset.mem_subtype.mpr hdF, hiT⟩)
      · have hne : (dsub.1 : Yt) ≠ y0 := fun h => hdF (h.symm ▸ hy0F)
        have hxN : Sum.inr (dsub, z) ∈ N D y0 (UY y0) (WY y0) :=
          mem_N_inr.mpr ⟨hy0U, Or.inl hne⟩
        have hxi := hsubY y0 hxN
        apply mem_iUnion.mpr
        refine ⟨iY y0, mem_iUnion.mpr ⟨?_, hxi⟩⟩
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨y0, hy0F, rfl⟩))

lemma continuous_sum_inl (D : Set Yt) : Continuous (Sum.inl : Yt → Xt D) := by
  rw [continuous_def]
  intro s hs
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  rcases hs _ hy with ⟨b, hb, hbs⟩
  rcases BasisAt_inl_inv hb with ⟨U, W, hU, hyU, hW, h1, rfl⟩
  refine ⟨U, ?_, hU, hyU⟩
  intro y' hy'
  rw [mem_preimage]
  exact hbs (mem_N_inl.mpr hy')

lemma isConnected_fiberAll (D : Set Yt) (d : {d : Yt // d ∈ D}) : IsConnected (fiberAll D d) := by
  rw [← range_fiberMap]
  exact isConnected_range (continuous_fiberMap D d)

lemma isConnected_Yset (D : Set Yt) : IsConnected (Set.range (Sum.inl : Yt → Xt D)) :=
  isConnected_range (continuous_sum_inl D)

def An (y : Yt) (n : ℕ) : Set Yt := {x | x n ≠ y n}

lemma An_eq_pi (y : Yt) (n : ℕ) :
    An y n = Set.pi univ (fun m => if m = n then {y n}ᶜ else univ) := by
  ext x
  constructor
  · intro h
    rw [Set.mem_pi]
    intro m _
    by_cases hmn : m = n
    · subst hmn
      simpa [An] using h
    · simp [hmn]
  · intro h
    have := h n (mem_univ n)
    simpa [An] using this

lemma isConnected_An (y : Yt) (n : ℕ) : IsConnected (An y n) := by
  rw [An_eq_pi]
  apply isConnected_univ_pi.mpr
  intro m
  by_cases hmn : m = n
  · subst hmn
    simpa using (Circle.isPathConnected_compl_singleton _).isConnected
  · simpa [hmn] using isConnected_univ

lemma Yt_sdiff_singleton (y : Yt) : ({y}ᶜ : Set Yt) = ⋃ n, An y n := by
  ext x
  simp [An]
  constructor
  · intro hne
    by_contra h
    push_neg at h
    exact hne (funext h)
  · rintro ⟨n, hn⟩ rfl
    exact hn rfl

lemma isConnected_Yt_sdiff (y : Yt) : IsConnected ({y}ᶜ : Set Yt) := by
  rw [Yt_sdiff_singleton]
  let a := Circle.exp Real.pi
  have ha := Circle.exp_pi_ne_one
  let z0 : Yt := fun m => a * y m
  have hz0 : ∀ n, z0 ∈ An y n := by
    intro n h
    apply ha
    exact mul_right_cancel (show a * y n = 1 * y n by simpa [z0] using h)
  refine ⟨⟨z0, mem_iUnion.mpr ⟨0, hz0 0⟩⟩,
    isPreconnected_iUnion ⟨z0, mem_iInter.mpr hz0⟩ (fun n => (isConnected_An y n).isPreconnected)⟩

lemma not_isConnected_Xt_sdiff_inl (D : Set Yt) (d : {d : Yt // d ∈ D}) :
    ¬ IsConnected ({Sum.inl d.1}ᶜ : Set (Xt D)) := by
  intro hconn
  rcases hconn with ⟨hne, hpre⟩
  let O := (fiberAll D d)ᶜ
  have hO : IsOpen O := (isCompact_fiberAll D d).isClosed.isOpen_compl
  have hB : IsOpen (fiberNew D d univ) := isOpenRes_fiberNew isOpen_univ
  have hsub : {Sum.inl d.1}ᶜ ⊆ O ∪ fiberNew D d univ := by
    intro x hx
    by_cases hxf : x ∈ fiberAll D d
    · rcases hxf with rfl | hxf
      · exact absurd rfl hx
      · exact mem_union_right _ hxf
    · exact mem_union_left _ hxf
  have hOne : ({Sum.inl d.1}ᶜ ∩ O).Nonempty := by
    let a := Circle.exp Real.pi
    have ha := Circle.exp_pi_ne_one
    let y' : Yt := fun m => a * d.1 m
    have hy' : y' ≠ d.1 := by
      intro h
      apply ha
      have := congrFun h 0
      exact mul_right_cancel (show a * d.1 0 = 1 * d.1 0 by simpa [y'] using this)
    refine ⟨Sum.inl y', ?_, ?_⟩
    · simp [hy']
    · intro hmem
      rcases hmem with hmem | hmem
      · exact hy' (Sum.inl.inj (mem_singleton_iff.mp hmem))
      · rcases mem_fiberNew.mp hmem with ⟨z, _, hEq⟩
        cases hEq
  have hBne : ({Sum.inl d.1}ᶜ ∩ fiberNew D d univ).Nonempty := by
    let z := Circle.exp Real.pi
    have hz := Circle.exp_pi_ne_one
    refine ⟨Sum.inr (d, ⟨z, hz⟩), ?_, mem_fiberNew.mpr ⟨⟨z, hz⟩, mem_univ _, rfl⟩⟩
    simp
  rcases hpre O (fiberNew D d univ) hO hB hsub hOne hBne with ⟨x, hxs, hxO, hxB⟩
  exact hxO (mem_union_right _ hxB)

lemma isConnected_Xt_sdiff_inr (D : Set Yt) (d : {d : Yt // d ∈ D}) (z : Fib) :
    IsConnected ({Sum.inr (d, z)}ᶜ : Set (Xt D)) := by
  refine ⟨⟨Sum.inl d.1, by simp⟩, isPreconnected_of_forall (Sum.inl d.1) ?_⟩
  intro y hy
  cases y with
  | inl y' =>
      refine ⟨Set.range (Sum.inl : Yt → Xt D), ?_, ⟨d.1, rfl⟩, ⟨y', rfl⟩, (isConnected_Yset D).isPreconnected⟩
      intro a ha
      rcases ha with ⟨y'', rfl⟩
      simp
  | inr p =>
      rcases p with ⟨d', z'⟩
      by_cases hdd : d' = d
      · subst d'
        have hzz : z' ≠ z := fun h => hy (congrArg (fun w => Sum.inr (d, w)) h)
        let t := fiberMap D d '' {w | w ≠ z.1}
        have htconn : IsConnected t :=
          (Circle.isPathConnected_compl_singleton z.1).isConnected.image _
            (continuous_fiberMap D d).continuousOn
        refine ⟨t, ?_, ?_, ?_, htconn.isPreconnected⟩
        · intro a ha h
          rw [mem_singleton_iff] at h
          rcases ha with ⟨w, hw, rfl⟩
          by_cases hw1 : w = 1
          · subst hw1
            rw [fiberMap_one] at h
            cases h
          · rw [fiberMap_of_ne D d hw1] at h
            have := Sum.inr.inj h
            have := (Prod.mk.inj this).2
            exact hw (congrArg Subtype.val this)
        · exact ⟨1, Ne.symm z.2, fiberMap_one D d⟩
        · exact ⟨z'.1, fun h => hzz (Subtype.ext h), by simpa using fiberMap_of_ne D d z'.2⟩
      · let t := Set.range (Sum.inl : Yt → Xt D) ∪ fiberAll D d'
        have htconn : IsConnected t :=
          (isConnected_Yset D).union
            ⟨Sum.inl d'.1, ⟨d'.1, rfl⟩, mem_union_left _ (mem_singleton _)⟩
            (isConnected_fiberAll D d')
        refine ⟨t, ?_, ?_, ?_, htconn.isPreconnected⟩
        · intro a ha h
          rw [mem_singleton_iff] at h
          rcases ha with ha | ha
          · rcases ha with ⟨y'', rfl⟩
            cases h
          · rcases ha with rfl | ha
            · cases h
            · rcases mem_fiberNew.mp ha with ⟨w, _, rfl⟩
              exact hdd (Prod.mk.inj (Sum.inr.inj h)).1
        · exact mem_union_left _ ⟨d.1, rfl⟩
        · exact mem_union_right _ (mem_union_right _ (mem_fiberNew.mpr ⟨z', mem_univ _, rfl⟩))

lemma isConnected_Xt_sdiff_inl_of_not_mem (D : Set Yt) {y : Yt} (hyD : y ∉ D) :
    IsConnected ({Sum.inl y}ᶜ : Set (Xt D)) := by
  obtain ⟨z0, hz0⟩ := (isConnected_Yt_sdiff y).nonempty
  refine ⟨⟨Sum.inl z0, by simpa using hz0⟩, isPreconnected_of_forall (Sum.inl z0) ?_⟩
  intro p hp
  cases p with
  | inl y' =>
      refine ⟨Sum.inl '' ({y}ᶜ : Set Yt), ?_, ⟨z0, hz0, rfl⟩, ⟨y', by simpa using hp, rfl⟩,
        ((isConnected_Yt_sdiff y).image _ (continuous_sum_inl D).continuousOn).isPreconnected⟩
      · intro a ha h
        rw [mem_singleton_iff] at h
        rcases ha with ⟨y'', hy'', rfl⟩
        exact hy'' (Sum.inl.inj h)
  | inr p =>
      rcases p with ⟨d, z⟩
      have hdY : d.1 ≠ y := fun h => hyD (h.symm ▸ d.2)
      let t := Sum.inl '' ({y}ᶜ : Set Yt) ∪ fiberAll D d
      have htconn : IsConnected t :=
        ((isConnected_Yt_sdiff y).image _ (continuous_sum_inl D).continuousOn).union
          ⟨Sum.inl d.1, ⟨d.1, hdY, rfl⟩, mem_union_left _ (mem_singleton _)⟩
          (isConnected_fiberAll D d)
      refine ⟨t, ?_, ?_, ?_, htconn.isPreconnected⟩
      · intro a ha h
        rw [mem_singleton_iff] at h
        rcases ha with ha | ha
        · rcases ha with ⟨y'', hy'', rfl⟩
          exact hy'' (Sum.inl.inj h)
        · rcases ha with rfl | ha
          · exact hdY (Sum.inl.inj h)
          · rcases mem_fiberNew.mp ha with ⟨w, _, rfl⟩
            cases h
      · exact mem_union_left _ ⟨z0, hz0, rfl⟩
      · exact mem_union_right _ (mem_union_right _ (mem_fiberNew.mpr ⟨z, mem_univ _, rfl⟩))

def Cut (D : Set Yt) (x : Xt D) : Prop := ¬ IsConnected ({x}ᶜ : Set (Xt D))

lemma cut_iff (D : Set Yt) (x : Xt D) :
    Cut D x ↔ ∃ d : {d : Yt // d ∈ D}, x = Sum.inl d.1 := by
  constructor
  · intro hcut
    cases x with
    | inl y =>
        by_cases hyD : y ∈ D
        · exact ⟨⟨y, hyD⟩, rfl⟩
        · exact absurd (isConnected_Xt_sdiff_inl_of_not_mem D hyD) hcut
    | inr p =>
        rcases p with ⟨d, z⟩
        exact absurd (isConnected_Xt_sdiff_inr D d z) hcut
  · rintro ⟨d, rfl⟩
    exact not_isConnected_Xt_sdiff_inl D d

lemma cut_set (D : Set Yt) : {x | Cut D x} = Sum.inl '' D := by
  ext x
  constructor
  · intro h
    rcases (cut_iff D x).mp h with ⟨d, rfl⟩
    exact ⟨d.1, d.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact (cut_iff D _).mpr ⟨⟨y, hy⟩, rfl⟩

lemma range_inl_isClosed (D : Set Yt) : IsClosed (Set.range (Sum.inl : Yt → Xt D)) := by
  rw [← isOpen_compl_iff]
  have heq : (Set.range (Sum.inl : Yt → Xt D))ᶜ = ⋃ p : New D, fiberNew D p.1 univ := by
    ext x
    cases x with
    | inl y => simp
    | inr p =>
        constructor
        · intro _
          exact mem_iUnion.mpr ⟨p, mem_fiberNew.mpr ⟨p.2, mem_univ _, rfl⟩⟩
        · intro _
          rintro ⟨y, hy⟩
          cases hy
  rw [heq]
  exact isOpen_iUnion fun p => isOpenRes_fiberNew isOpen_univ

lemma closure_inl_D (D : Set Yt) (hD : Dense D) :
    closure (Sum.inl '' D) = Set.range (Sum.inl : Yt → Xt D) := by
  apply Subset.antisymm
  · apply closure_minimal
    · intro x hx
      rcases hx with ⟨y, _, rfl⟩
      exact ⟨y, rfl⟩
    · exact range_inl_isClosed D
  · intro x hx
    rcases hx with ⟨y, rfl⟩
    rw [mem_closure_iff]
    intro o ho hxo
    rcases ho _ hxo with ⟨b, hb, hbs⟩
    rcases BasisAt_inl_inv hb with ⟨U, W, hU, hyU, hW, h1, rfl⟩
    rcases hD.inter_open_nonempty U hU ⟨y, hyU⟩ with ⟨d, hdU, hdD⟩
    exact ⟨Sum.inl d, hbs (mem_N_inl.mpr hdU), ⟨d, hdD, rfl⟩⟩

lemma homeomorph_image_compl_singleton {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    (h : α ≃ₜ β) (x : α) : h '' ({x}ᶜ) = {h x}ᶜ := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact fun hy => hz (h.injective (mem_singleton_iff.mp hy))
  · intro hy
    exact ⟨h.symm y, fun hx => hy (by rw [mem_singleton_iff]; exact h.apply_symm_apply y ▸ congrArg h hx),
      h.apply_symm_apply y⟩

lemma cut_image (D : Set Yt) (h : Xt D ≃ₜ Xt D) (x : Xt D) : Cut D (h x) ↔ Cut D x := by
  unfold Cut
  rw [← homeomorph_image_compl_singleton h x]
  constructor
  · intro hn hconn
    exact hn (hconn.image h h.continuous.continuousOn)
  · intro hn hconn
    apply hn
    have := hconn.image (h.symm : Xt D → Xt D) h.symm.continuous.continuousOn
    simpa [Set.image_image, Function.comp_def] using this

lemma image_cut_set (D : Set Yt) (h : Xt D ≃ₜ Xt D) :
    h '' {x | Cut D x} = {x | Cut D x} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (cut_image D h x).mpr hx
  · intro hy
    exact ⟨h.symm y, (cut_image D h.symm y).mpr (by simpa using hy), h.apply_symm_apply y⟩

lemma homeomorph_image_closure {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    (h : α ≃ₜ β) (s : Set α) : h '' closure s = closure (h '' s) :=
  (h.isClosedMap.closure_image_eq_of_continuous h.continuous s).symm

lemma image_range_inl (D : Set Yt) (hD : Dense D) (h : Xt D ≃ₜ Xt D) :
    h '' Set.range (Sum.inl : Yt → Xt D) = Set.range (Sum.inl : Yt → Xt D) := by
  have hcut := image_cut_set D h
  have hcl := closure_inl_D D hD
  have hset := cut_set D
  calc h '' Set.range (Sum.inl : Yt → Xt D)
      = h '' closure (Sum.inl '' D) := by rw [hcl]
    _ = closure (h '' (Sum.inl '' D)) := homeomorph_image_closure h _
    _ = closure (h '' {x | Cut D x}) := by rw [hset]
    _ = closure {x | Cut D x} := by rw [hcut]
    _ = closure (Sum.inl '' D) := by rw [hset]
    _ = Set.range (Sum.inl : Yt → Xt D) := hcl

lemma image_inl_D (D : Set Yt) (h : Xt D ≃ₜ Xt D) :
    h '' (Sum.inl '' D) = Sum.inl '' D := by
  rw [← cut_set D]
  exact image_cut_set D h

lemma hrange_symm (D : Set Yt) (h : Xt D ≃ₜ Xt D)
    (hrange : h '' Set.range (Sum.inl : Yt → Xt D) = Set.range (Sum.inl : Yt → Xt D)) :
    h.symm '' Set.range (Sum.inl : Yt → Xt D) = Set.range (Sum.inl : Yt → Xt D) := by
  have := congrArg (Set.image h.symm) hrange
  rw [← Set.image_image] at this
  simpa [Set.image_image, h.symm_comp_self, Set.image_id] using this.symm

noncomputable def hRange (D : Set Yt) (h : Xt D ≃ₜ Xt D)
    (hrange : h '' Set.range (Sum.inl : Yt → Xt D) = Set.range (Sum.inl : Yt → Xt D)) :
    Set.range (Sum.inl : Yt → Xt D) ≃ₜ Set.range (Sum.inl : Yt → Xt D) where
  toFun x := ⟨h x.1, by have := mem_image_of_mem h x.2; rwa [hrange] at this⟩
  invFun x := ⟨h.symm x.1, by have := mem_image_of_mem h.symm x.2; rwa [hrange_symm D h hrange] at this⟩
  left_inv x := Subtype.ext (h.symm_apply_apply x.1)
  right_inv x := Subtype.ext (h.apply_symm_apply x.1)
  continuous_toFun := (h.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (h.symm.continuous.comp continuous_subtype_val).subtype_mk _

noncomputable def inlHomeoRange (D : Set Yt) :
    Yt ≃ₜ Set.range (Sum.inl : Yt → Xt D) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofInjective _ Sum.inl_injective)
    ((continuous_sum_inl D).subtype_mk _)

noncomputable def hY (D : Set Yt) (h : Xt D ≃ₜ Xt D)
    (hrange : h '' Set.range (Sum.inl : Yt → Xt D) = Set.range (Sum.inl : Yt → Xt D)) : Yt ≃ₜ Yt :=
  (inlHomeoRange D).trans ((hRange D h hrange).trans (inlHomeoRange D).symm)

lemma hY_apply (D : Set Yt) (h : Xt D ≃ₜ Xt D)
    (hrange : h '' Set.range (Sum.inl : Yt → Xt D) = Set.range (Sum.inl : Yt → Xt D)) (y : Yt) :
    Sum.inl (hY D h hrange y) = h (Sum.inl y) :=
  congrArg Subtype.val ((inlHomeoRange D).apply_symm_apply (hRange D h hrange (inlHomeoRange D y)))

lemma hY_symm_apply (D : Set Yt) (h : Xt D ≃ₜ Xt D)
    (hrange : h '' Set.range (Sum.inl : Yt → Xt D) = Set.range (Sum.inl : Yt → Xt D)) (y : Yt) :
    Sum.inl ((hY D h hrange).symm y) = h.symm (Sum.inl y) := by
  have := hY_apply D h hrange ((hY D h hrange).symm y)
  rw [Homeomorph.apply_symm_apply] at this
  have := congrArg h.symm this
  simpa using this.symm

lemma hY_image_D (D : Set Yt) (h : Xt D ≃ₜ Xt D)
    (hrange : h '' Set.range (Sum.inl : Yt → Xt D) = Set.range (Sum.inl : Yt → Xt D)) :
    hY D h hrange '' D = D := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hmem : h (Sum.inl x) ∈ Sum.inl '' D := by
      rw [← image_inl_D D h]
      exact mem_image_of_mem h ⟨x, hx, rfl⟩
    rcases hmem with ⟨d, hd, hEq⟩
    have hEq' : Sum.inl (hY D h hrange x) = Sum.inl d := (hY_apply D h hrange x).trans hEq.symm
    exact Sum.inl_injective hEq' ▸ hd
  · intro hy
    refine ⟨(hY D h hrange).symm y, ?_, Homeomorph.apply_symm_apply _ _⟩
    have hmem : h.symm (Sum.inl y) ∈ Sum.inl '' D := by
      rw [← image_inl_D D h.symm]
      exact mem_image_of_mem h.symm ⟨y, hy, rfl⟩
    rcases hmem with ⟨d, hd, hEq⟩
    have hEq' : Sum.inl ((hY D h hrange).symm y) = Sum.inl d := (hY_symm_apply D h hrange y).trans hEq.symm
    exact Sum.inl_injective hEq' ▸ hd

lemma homeomorph_image_symm_eq {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    (h : α ≃ₜ β) {s : Set α} {t : Set β} (hst : h '' s = t) : h.symm '' t = s := by
  have := congrArg (Set.image h.symm) hst
  rw [Set.image_image, ← Function.comp_def, h.symm_comp_self, Set.image_id] at this
  exact this.symm

noncomputable def liftFun (D : Set Yt) (h : Yt ≃ₜ Yt) (hD : h '' D = D) : Xt D → Xt D
  | Sum.inl y => Sum.inl (h y)
  | Sum.inr p => Sum.inr (⟨h p.1.1, by have := mem_image_of_mem h p.1.2; rwa [hD] at this⟩, p.2)

lemma liftFun_preimage_N (D : Set Yt) (h : Yt ≃ₜ Yt) (hD : h '' D = D) (y : Yt)
    (U : Set Yt) (W : Set Circle) :
    liftFun D h hD ⁻¹' N D (h y) U W = N D y (h ⁻¹' U) W := by
  ext x
  cases x with
  | inl y' => simp [liftFun]
  | inr p =>
      simp only [mem_preimage, liftFun, mem_N_inr]
      constructor
      · rintro ⟨hdU, hd⟩
        exact ⟨hdU, by
          rcases hd with hd | hd
          · exact Or.inl (fun heq => hd (congrArg h heq))
          · exact Or.inr hd⟩
      · rintro ⟨hdU, hd⟩
        exact ⟨hdU, by
          rcases hd with hd | hd
          · exact Or.inl (fun heq => hd (h.injective heq))
          · exact Or.inr hd⟩

lemma liftFun_preimage_fiberNew (D : Set Yt) (h : Yt ≃ₜ Yt) (hD : h '' D = D)
    (d : {d : Yt // d ∈ D}) (O : Set Fib) :
    liftFun D h hD ⁻¹' fiberNew D ⟨h d.1, by have := mem_image_of_mem h d.2; rwa [hD] at this⟩ O =
      fiberNew D d O := by
  ext x
  cases x with
  | inl y => simp [liftFun]
  | inr p =>
      rcases p with ⟨d', z⟩
      simp only [mem_preimage, liftFun, mem_fiberNew]
      constructor
      · rintro ⟨w, hw, hEq⟩
        have hEq' := Sum.inr.inj hEq
        have hdd : (⟨h d'.1, _⟩ : {d : Yt // d ∈ D}) = ⟨h d.1, _⟩ := (Prod.mk.inj hEq').1
        have hzz : z = w := (Prod.mk.inj hEq').2
        have hd'd : d' = d := Subtype.ext (h.injective (Subtype.ext_iff.mp hdd))
        subst hd'd
        exact ⟨w, hw, by rw [hzz]⟩
      · rintro ⟨w, hw, hEq⟩
        have hEq' := Sum.inr.inj hEq
        have hdd : d' = d := (Prod.mk.inj hEq').1
        have hzz : z = w := (Prod.mk.inj hEq').2
        subst hdd
        exact ⟨w, hw, by rw [hzz]⟩

lemma continuous_liftFun (D : Set Yt) (h : Yt ≃ₜ Yt) (hD : h '' D = D) :
    Continuous (liftFun D h hD) := by
  rw [continuous_def]
  intro s hs
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  cases x with
  | inl y =>
      have hx' : Sum.inl (h y) ∈ s := hx
      rcases hs _ hx' with ⟨b, hb, hbs⟩
      rcases BasisAt_inl_inv hb with ⟨U, W, hU, hyU, hW, h1, rfl⟩
      refine ⟨N D y (h ⁻¹' U) W, ?_, isOpenRes_N (hU.preimage h.continuous) hyU hW h1,
        mem_N_inl.mpr hyU⟩
      intro x' hx'
      rw [mem_preimage]
      rw [← liftFun_preimage_N D h hD y U W] at hx'
      exact hbs hx'
  | inr p =>
      rcases p with ⟨d, z⟩
      have hx' : Sum.inr (⟨h d.1, by have := mem_image_of_mem h d.2; rwa [hD] at this⟩, z) ∈ s := hx
      rcases hs _ hx' with ⟨b, hb, hbs⟩
      rcases BasisAt_inr_inv hb with ⟨O, hO, hzO, rfl⟩
      refine ⟨fiberNew D d O, ?_, isOpenRes_fiberNew hO,
        mem_fiberNew.mpr ⟨z, hzO, rfl⟩⟩
      intro x' hx'
      rw [mem_preimage]
      rw [← liftFun_preimage_fiberNew D h hD d O] at hx'
      exact hbs hx'

noncomputable def liftHomeo (D : Set Yt) (h : Yt ≃ₜ Yt) (hD : h '' D = D) : Xt D ≃ₜ Xt D where
  toFun := liftFun D h hD
  invFun := liftFun D h.symm (homeomorph_image_symm_eq h hD)
  left_inv x := by
    cases x with
    | inl y => simp [liftFun]
    | inr p =>
        rcases p with ⟨d, z⟩
        apply congrArg Sum.inr
        apply Prod.ext
        · exact Subtype.ext (h.symm_apply_apply d.1)
        · rfl
  right_inv x := by
    cases x with
    | inl y => simp [liftFun]
    | inr p =>
        rcases p with ⟨d, z⟩
        apply congrArg Sum.inr
        apply Prod.ext
        · exact Subtype.ext (h.apply_symm_apply d.1)
        · rfl
  continuous_toFun := continuous_liftFun D h hD
  continuous_invFun := continuous_liftFun D h.symm (homeomorph_image_symm_eq h hD)

lemma liftHomeo_refl (D : Set Yt) :
    liftHomeo D (Homeomorph.refl Yt) (by simp) = Homeomorph.refl (Xt D) := by
  apply Homeomorph.ext
  intro x
  cases x with
  | inl y => rfl
  | inr p => rfl

lemma liftHomeo_trans (D : Set Yt) (h k : Yt ≃ₜ Yt) (hD : h '' D = D) (kD : k '' D = D) :
    liftHomeo D (h.trans k) (by
      have himg : (h.trans k) '' D = k '' (h '' D) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨h x, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, rfl⟩
      rw [himg, hD, kD]) =
      (liftHomeo D h hD).trans (liftHomeo D k kD) := by
  apply Homeomorph.ext
  intro x
  cases x with
  | inl y => rfl
  | inr p => rfl

lemma mulLeft_one' : Homeomorph.mulLeft (1 : Yt) = Homeomorph.refl Yt := by
  apply Homeomorph.ext
  intro x
  exact one_mul x

lemma mulLeft_mul' (a b : Yt) :
    Homeomorph.mulLeft (a * b) = (Homeomorph.mulLeft b).trans (Homeomorph.mulLeft a) := by
  apply Homeomorph.ext
  intro x
  exact mul_assoc a b x

noncomputable def rhoG (D : Set Yt) (G : Subgroup Yt)
    (hGinv : ∀ g : G, Homeomorph.mulLeft (g.1 : Yt) '' D = D) :
    Additive G →+ Additive (CategoryTheory.Aut (TopCat.of (Xt D))) where
  toFun g := Additive.ofMul (TopCat.isoOfHomeo
    (liftHomeo D (Homeomorph.mulLeft (g.toMul.1 : Yt)) (hGinv g.toMul)))
  map_zero' := by
    apply Additive.toMul.injective
    apply Iso.ext
    apply TopCat.ext
    intro x
    change liftHomeo D (Homeomorph.mulLeft ((0 : Additive G).toMul.1 : Yt))
      (hGinv (Additive.toMul 0)) x = x
    cases x with
    | inl y => exact congrArg Sum.inl (one_mul y)
    | inr p =>
        apply congrArg Sum.inr
        apply Prod.ext
        · exact Subtype.ext (one_mul p.1.1)
        · rfl
  map_add' g h := by
    apply Additive.toMul.injective
    apply Iso.ext
    apply TopCat.ext
    intro x
    change liftHomeo D (Homeomorph.mulLeft ((g + h).toMul.1 : Yt))
        (hGinv (Additive.toMul (g + h))) x =
      liftHomeo D (Homeomorph.mulLeft (g.toMul.1 : Yt)) (hGinv g.toMul)
        (liftHomeo D (Homeomorph.mulLeft (h.toMul.1 : Yt)) (hGinv h.toMul) x)
    cases x with
    | inl y => exact congrArg Sum.inl (mul_assoc g.toMul.1 h.toMul.1 y)
    | inr p =>
        apply congrArg Sum.inr
        apply Prod.ext
        · exact Subtype.ext (mul_assoc g.toMul.1 h.toMul.1 p.1.1)
        · rfl

lemma G_free (D : Set Yt) (G : Subgroup Yt)
    (hGinv : ∀ g : G, Homeomorph.mulLeft (g.1 : Yt) '' D = D) (g : G) {x : Xt D}
    (hx : liftHomeo D (Homeomorph.mulLeft (g.1 : Yt)) (hGinv g) x = x) : g = 1 := by
  cases x with
  | inl y =>
      have hy : g.1 * y = y := Sum.inl_injective hx
      apply Subtype.ext
      exact mul_right_cancel (b := y) (by simpa using hy)
  | inr p =>
      rcases p with ⟨d, z⟩
      have hEq : (⟨g.1 * d.1, by have := mem_image_of_mem (Homeomorph.mulLeft (g.1 : Yt)) d.2; rwa [hGinv g] at this⟩ : {d : Yt // d ∈ D}) = d :=
        (Prod.mk.inj (Sum.inr.inj hx)).1
      have hd : g.1 * d.1 = d.1 := Subtype.ext_iff.mp hEq
      apply Subtype.ext
      exact mul_right_cancel (b := d.1) (by simpa using hd)

noncomputable def cycHom (G : Subgroup Yt) (g : G) (n : ℕ) (horder : orderOf g = 2 ^ n) :
    ZMod (2 ^ n) →+ Additive G where
  toFun a := Additive.ofMul (g ^ a.val)
  map_zero' := by
    haveI : NeZero (2 ^ n) := ⟨pow_ne_zero _ (by norm_num)⟩
    simp [ZMod.val_zero]
  map_add' a b := by
    haveI : NeZero (2 ^ n) := ⟨pow_ne_zero _ (by norm_num)⟩
    rw [← ofMul_mul]
    congr 1
    rw [ZMod.val_add]
    have hmod : g ^ ((a.val + b.val) % 2 ^ n) = g ^ (a.val + b.val) := by
      have := pow_mod_orderOf g (a.val + b.val)
      rwa [horder] at this
    rw [hmod, pow_add]

lemma cycHom_eq_zero_iff (G : Subgroup Yt) (g : G) (n : ℕ) (horder : orderOf g = 2 ^ n)
    (a : ZMod (2 ^ n)) : cycHom G g n horder a = 0 ↔ a = 0 := by
  haveI : NeZero (2 ^ n) := ⟨pow_ne_zero _ (by norm_num)⟩
  constructor
  · intro h
    have hpow : g ^ a.val = 1 := by
      have := congrArg Additive.toMul h
      dsimp [cycHom] at this
      simpa using this
    have hdvd : orderOf g ∣ a.val := orderOf_dvd_iff_pow_eq_one.mpr hpow
    rw [horder] at hdvd
    have hlt := ZMod.val_lt a
    have hval : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    apply ZMod.val_injective (2 ^ n)
    simpa [ZMod.val_zero] using hval
  · rintro rfl
    simp [cycHom, ZMod.val_zero]

lemma hasFreeAction_of_order (D : Set Yt) (G : Subgroup Yt)
    (hGinv : ∀ g : G, Homeomorph.mulLeft (g.1 : Yt) '' D = D) (g : G) (n : ℕ)
    (horder : orderOf g = 2 ^ n) : HasFreeAction (ZMod (2 ^ n)) (Xt D) := by
  refine ⟨(rhoG D G hGinv).comp (cycHom G g n horder), ?_⟩
  intro a x hx
  apply (cycHom_eq_zero_iff G g n horder a).mp
  apply Additive.toMul.injective
  exact G_free D G hGinv _ hx

open DirectSum

noncomputable abbrev A := ⨁ n : ℕ, ZMod (2 ^ (n + 1))

lemma A_divisible_zero (a : A) (h : ∀ k : ℕ, ∃ b : A, (2 ^ k) • b = a) : a = 0 := by
  ext n
  obtain ⟨b, hb⟩ := h (n + 1)
  have hn := congrArg (fun f : A => f n) hb
  change (2 ^ (n + 1) • b) n = a n at hn
  rw [DFinsupp.smul_apply] at hn
  have hz : (2 ^ (n + 1) : ℕ) • (b n) = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact hn.symm.trans hz

noncomputable def supported (n : ℕ) : Multiplicative (ZMod (2 ^ (n + 1))) →* Yt where
  toFun x m := if m = n then ZMod.toCircle x.toAdd else 1
  map_one' := by
    ext m
    by_cases h : m = n <;> simp [h]
  map_mul' x y := by
    ext m
    by_cases h : m = n <;> simp [h, ← AddChar.map_add_eq_mul]

noncomputable def psi (n : ℕ) : AddChar (ZMod (2 ^ (n + 1))) Yt :=
  AddChar.toMonoidHomEquiv.symm (supported n)

noncomputable def chi : AddChar A Yt := AddChar.directSum psi

noncomputable def phi : Multiplicative A →* Yt := chi.toMonoidHom

noncomputable def GG : Subgroup Yt := phi.range

lemma phi_apply_of (n : ℕ) (x : ZMod (2 ^ (n + 1))) (m : ℕ) :
    phi (Multiplicative.ofAdd (DirectSum.of _ n x)) m =
      if m = n then ZMod.toCircle x else 1 := by
  change chi (DirectSum.of _ n x) m = _
  simp [chi, AddChar.directSum, psi, supported]

lemma phi_apply_coord (a : A) (n : ℕ) :
    phi (Multiplicative.ofAdd a) n = ZMod.toCircle (a n) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_of a]
  rw [ofAdd_sum, map_prod, Finset.prod_apply]
  by_cases hn : n ∈ a.support
  · rw [Finset.prod_eq_single n]
    · simp [phi_apply_of]
    · intro m hm hmn
      have hnm : n ≠ m := fun e => hmn e.symm
      simp [phi_apply_of, hnm]
    · intro h
      exact (h hn).elim
  · have hz : a n = 0 := by
      by_contra h
      exact hn (DFinsupp.mem_support_iff.2 h)
    rw [Finset.prod_eq_one]
    · simp [hz]
    · intro m hm
      have hmn : m ≠ n := by
        intro e
        exact hn (e ▸ hm)
      have hnm : n ≠ m := fun e => hmn e.symm
      simp [phi_apply_of, hnm]

lemma phi_injective : Function.Injective phi := by
  intro x y hxy
  apply Multiplicative.toAdd.injective
  ext n
  have h := congrFun hxy n
  change phi (Multiplicative.ofAdd x.toAdd) n = phi (Multiplicative.ofAdd y.toAdd) n at h
  rw [phi_apply_coord, phi_apply_coord] at h
  exact ZMod.injective_toCircle h

lemma countable_GG : Countable GG := by
  have hA : Countable A := by
    change Countable (Π₀ n : ℕ, ZMod (2 ^ (n + 1)))
    infer_instance
  have hMA : Countable (Multiplicative A) := Countable.of_equiv A Multiplicative.ofAdd
  have hsurj : Function.Surjective (fun a : Multiplicative A => (⟨phi a, ⟨a, rfl⟩⟩ : GG)) := by
    rintro ⟨y, hy⟩
    rcases hy with ⟨a, rfl⟩
    exact ⟨a, rfl⟩
  exact hsurj.countable

lemma exists_GG_order (n : ℕ) : ∃ g : GG, orderOf g = 2 ^ n := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, orderOf_one⟩
  · have hm : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)
    let a : A := DirectSum.of _ (n - 1) 1
    let g : GG := ⟨phi (Multiplicative.ofAdd a), ⟨Multiplicative.ofAdd a, rfl⟩⟩
    refine ⟨g, ?_⟩
    have hg : orderOf (g : Yt) = orderOf g := orderOf_injective GG.subtype Subtype.coe_injective g
    have hphi : orderOf (phi (Multiplicative.ofAdd a)) = orderOf (Multiplicative.ofAdd a) :=
      orderOf_injective phi phi_injective _
    have hof : orderOf (Multiplicative.ofAdd a) =
        orderOf (Multiplicative.ofAdd (1 : ZMod (2 ^ ((n - 1) + 1)))) := by
      let f : Multiplicative (ZMod (2 ^ ((n - 1) + 1))) →* Multiplicative A :=
        { toFun := fun x => Multiplicative.ofAdd (DirectSum.of _ (n - 1) x.toAdd)
          map_one' := by simp
          map_mul' := fun x y => by simp [ofAdd_add] }
      have hf : Function.Injective f := by
        intro x y h
        apply Multiplicative.toAdd.injective
        have h2 : DirectSum.of (fun k => ZMod (2 ^ (k + 1))) (n - 1) x.toAdd =
            DirectSum.of (fun k => ZMod (2 ^ (k + 1))) (n - 1) y.toAdd :=
          congrArg Multiplicative.toAdd h
        exact DirectSum.of_injective (n - 1) h2
      exact orderOf_injective f hf _
    have hone : orderOf (Multiplicative.ofAdd (1 : ZMod (2 ^ ((n - 1) + 1)))) = 2 ^ ((n - 1) + 1) := by
      rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    rw [← hg, hphi, hof, hone, hm]


-- Diagonalization
open Cardinal

variable {Y : Type} [Group Y] [Nonempty Y]

noncomputable def orbit (G : Subgroup Y) (d : Y) : Set Y := Set.range (fun g : G => (g : Y) * d)

noncomputable def pick {H : Type} (N : H → Set Y) (h : H) (F : Set Y) : Y := by
  classical
  exact if hex : ∃ d, d ∈ N h ∧ d ∉ F then Classical.choose hex else Classical.choice inferInstance

lemma pick_spec {H : Type} (N : H → Set Y) (h : H) (F : Set Y) (hex : ∃ d, d ∈ N h ∧ d ∉ F) :
    pick N h F ∈ N h ∧ pick N h F ∉ F := by
  classical
  unfold pick
  rw [dif_pos hex]
  exact Classical.choose_spec hex

variable {H : Type} [LinearOrder H] [IsWellOrder H (· < ·)]

noncomputable def prev (app : H → Y → Y) (N : H → Set Y) (D0 : Set Y)
    (F : H → Set Y × Set Y) (h : H) : Set Y :=
  Set.union D0 (⋃ h' : {h' : H // h' < h}, Set.union (F h'.1).1 (F h'.1).2)

noncomputable def F (G : Subgroup Y) (app : H → Y → Y) (N : H → Set Y) (D0 : Set Y) :
    H → Set Y × Set Y :=
  WellFounded.fix ((inferInstance : IsWellFounded H (· < ·)).wf) (fun h rec =>
    let prev := Set.union D0 (⋃ h' : {h' : H // h' < h}, Set.union (rec h'.1 h'.2).1 (rec h'.1 h'.2).2)
    let bad := Set.union prev (app h ⁻¹' prev)
    let d := pick N h bad
    (orbit G d, orbit G (app h d)))

lemma F_eq (G : Subgroup Y) (app : H → Y → Y) (N : H → Set Y) (D0 : Set Y) (h : H) :
    F G app N D0 h =
      let prev := Set.union D0 (⋃ h' : {h' : H // h' < h}, Set.union (F G app N D0 h'.1).1 (F G app N D0 h'.1).2)
      let bad := Set.union prev (app h ⁻¹' prev)
      let d := pick N h bad
      (orbit G d, orbit G (app h d)) := by
  unfold F
  rw [WellFounded.fix_eq]

lemma card_orbit_le (G : Subgroup Y) (hG : Cardinal.mk G ≤ ℵ₀) (d : Y) : Cardinal.mk (orbit G d) ≤ ℵ₀ :=
  mk_range_le.trans hG

lemma card_prev_lt (G : Subgroup Y) (app : H → Y → Y) (N : H → Set Y) (D0 : Set Y)
    (F : H → Set Y × Set Y) (hF : ∀ h', Cardinal.mk ((F h').1) ≤ ℵ₀ ∧ Cardinal.mk ((F h').2) ≤ ℵ₀) (hD0 : Cardinal.mk D0 ≤ ℵ₀) (h : H) (hIio : Cardinal.mk {h' : H // h' < h} < 𝔠) :
    Cardinal.mk (prev app N D0 F h) < 𝔠 := by
  let S : Set Y := ⋃ h' : {h' : H // h' < h}, ((F h'.1).1 ∪ (F h'.1).2)
  have hS : Cardinal.mk S ≤ Cardinal.mk {h' : H // h' < h} * ℵ₀ := by
    refine (mk_iUnion_le _).trans ?_
    apply mul_le_mul' le_rfl
    apply ciSup_le'
    intro h'
    exact (mk_union_le _ _).trans (add_le_aleph0.2 ⟨(hF h'.1).1, (hF h'.1).2⟩)
  have hSlt : Cardinal.mk S < 𝔠 := hS.trans_lt (mul_lt_of_lt aleph0_le_continuum hIio aleph0_lt_continuum)
  have hprev : Cardinal.mk (Set.union D0 S) < 𝔠 :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_le_continuum (hD0.trans_lt aleph0_lt_continuum) hSlt)
  have hpe : prev app N D0 F h = Set.union D0 S := rfl
  rw [hpe]
  exact hprev

lemma card_bad_lt (G : Subgroup Y) (app : H → Y → Y) (N : H → Set Y) (D0 : Set Y)
    (F : H → Set Y × Set Y) (hF : ∀ h', Cardinal.mk ((F h').1) ≤ ℵ₀ ∧ Cardinal.mk ((F h').2) ≤ ℵ₀) (hD0 : Cardinal.mk D0 ≤ ℵ₀) (h : H) (hIio : Cardinal.mk {h' : H // h' < h} < 𝔠)
    (hinj : Function.Injective (app h)) :
    Cardinal.mk (Set.union (prev app N D0 F h) (app h ⁻¹' prev app N D0 F h)) < 𝔠 := by
  have hp := card_prev_lt G app N D0 F hF hD0 h hIio
  have hpre : Cardinal.mk (app h ⁻¹' prev app N D0 F h) ≤ Cardinal.mk (prev app N D0 F h) :=
    mk_preimage_of_injective _ _ hinj
  exact (mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_le_continuum hp (hpre.trans_lt hp))

lemma exists_pick (G : Subgroup Y) (app : H → Y → Y) (N : H → Set Y) (D0 : Set Y)
    (F : H → Set Y × Set Y) (hF : ∀ h', Cardinal.mk ((F h').1) ≤ ℵ₀ ∧ Cardinal.mk ((F h').2) ≤ ℵ₀) (hD0 : Cardinal.mk D0 ≤ ℵ₀) (h : H) (hIio : Cardinal.mk {h' : H // h' < h} < 𝔠)
    (hinj : Function.Injective (app h)) (hN : Cardinal.mk (N h) = 𝔠) :
    ∃ d, d ∈ N h ∧ d ∉ Set.union (prev app N D0 F h) (app h ⁻¹' prev app N D0 F h) := by
  by_contra hne
  push_neg at hne
  have hsub : N h ⊆ Set.union (prev app N D0 F h) (app h ⁻¹' prev app N D0 F h) := hne
  have := (mk_le_mk_of_subset hsub).trans_lt (card_bad_lt G app N D0 F hF hD0 h hIio hinj)
  rw [hN] at this
  exact lt_irrefl _ this

noncomputable def bad (app : H → Y → Y) (N : H → Set Y) (D0 : Set Y)
    (F : H → Set Y × Set Y) (h : H) : Set Y :=
  Set.union (prev app N D0 F h) (app h ⁻¹' prev app N D0 F h)

lemma F_eq2 (G : Subgroup Y) (app : H → Y → Y) (N : H → Set Y) (D0 : Set Y) (h : H) :
    F G app N D0 h = (orbit G (pick N h (bad app N D0 (F G app N D0) h)),
      orbit G (app h (pick N h (bad app N D0 (F G app N D0) h)))) := by
  have := F_eq G app N D0 h
  dsimp [prev, bad] at this ⊢
  exact this

lemma orbit_one_mem (G : Subgroup Y) (d : Y) : d ∈ orbit G d := ⟨1, one_mul d⟩

lemma orbit_inv (G : Subgroup Y) (g : G) (d : Y) {y : Y} (hy : y ∈ orbit G d) :
    (g : Y) * y ∈ orbit G d := by
  rcases hy with ⟨g', rfl⟩
  refine ⟨g * g', ?_⟩
  simp [mul_assoc]

lemma orbit_mem_of_mem_inv (G : Subgroup Y) (g : G) {d y : Y} (hy : (g : Y) * y ∈ orbit G d) :
    y ∈ orbit G d := by
  have := orbit_inv G g⁻¹ d hy
  simpa [mul_assoc] using this

lemma orbit_inter {G : Subgroup Y} {a b : Y} (hne : (orbit G a ∩ orbit G b).Nonempty) :
    a ∈ orbit G b ∧ b ∈ orbit G a := by
  rcases hne with ⟨x, ⟨g, hg⟩, ⟨g', hg'⟩⟩
  constructor
  · have hx : (g : Y) * a = (g' : Y) * b := hg.trans hg'.symm
    have : a = (g⁻¹ : G) * ((g' : Y) * b) := by
      calc a = (g⁻¹ : G) * ((g : Y) * a) := by simp
           _ = (g⁻¹ : G) * ((g' : Y) * b) := by rw [hx]
    refine ⟨g⁻¹ * g', ?_⟩
    simpa [mul_assoc] using this.symm
  · have hx : (g : Y) * a = (g' : Y) * b := hg.trans hg'.symm
    have : b = (g'⁻¹ : G) * ((g : Y) * a) := by
      calc b = (g'⁻¹ : G) * ((g' : Y) * b) := by simp
           _ = (g'⁻¹ : G) * ((g : Y) * a) := by rw [← hx]
    refine ⟨g'⁻¹ * g, ?_⟩
    simpa [mul_assoc] using this.symm

noncomputable def DiagD (G : Subgroup Y) (app : H → Y → Y) (N : H → Set Y) (D0 : Set Y) : Set Y :=
  Set.union D0 (⋃ h, (F G app N D0 h).1)

lemma F_card (G : Subgroup Y) (app : H → Y → Y) (N : H → Set Y) (D0 : Set Y)
    (hG : Cardinal.mk G ≤ ℵ₀) (h : H) :
    Cardinal.mk ((F G app N D0 h).1) ≤ ℵ₀ ∧ Cardinal.mk ((F G app N D0 h).2) ≤ ℵ₀ := by
  rw [F_eq2]
  exact ⟨card_orbit_le G hG _, card_orbit_le G hG _⟩

lemma mem_prev_left (app : H → Y → Y) (N : H → Set Y) (D0 : Set Y)
    (F : H → Set Y × Set Y) (h : H) {y : Y} (hy : y ∈ D0) : y ∈ prev app N D0 F h :=
  Set.mem_union_left _ hy

lemma mem_prev_of_lt (app : H → Y → Y) (N : H → Set Y) (D0 : Set Y)
    (F : H → Set Y × Set Y) {h i : H} (hil : i < h) {y : Y} (hy : y ∈ (F i).1) :
    y ∈ prev app N D0 F h := by
  apply Set.mem_union_right
  exact Set.mem_iUnion.mpr ⟨⟨i, hil⟩, Set.mem_union_left _ hy⟩

lemma mem_prev_of_lt_right (app : H → Y → Y) (N : H → Set Y) (D0 : Set Y)
    (F : H → Set Y × Set Y) {h i : H} (hil : h < i) {y : Y} (hy : y ∈ (F h).2) :
    y ∈ prev app N D0 F i := by
  apply Set.mem_union_right
  exact Set.mem_iUnion.mpr ⟨⟨h, hil⟩, Set.mem_union_right _ hy⟩

lemma prev_inv (G : Subgroup Y) (app : H → Y → Y) (N : H → Set Y) (D0 : Set Y)
    (hD0inv : ∀ g : G, ∀ y ∈ D0, (g : Y) * y ∈ D0) (h : H) (g : G) {y : Y}
    (hy : y ∈ prev app N D0 (F G app N D0) h) : (g : Y) * y ∈ prev app N D0 (F G app N D0) h := by
  dsimp [prev] at hy ⊢
  rcases hy with hy0 | hyU
  · exact Set.mem_union_left _ (hD0inv g y hy0)
  · apply Set.mem_union_right
    rcases Set.mem_iUnion.mp hyU with ⟨i, hi⟩
    apply Set.mem_iUnion.mpr ⟨i, ?_⟩
    rcases hi with hi1 | hi2
    · exact Set.mem_union_left _ (by rw [F_eq2] at hi1 ⊢; exact orbit_inv G g _ hi1)
    · exact Set.mem_union_right _ (by rw [F_eq2] at hi2 ⊢; exact orbit_inv G g _ hi2)

lemma prev_mem_of_smul_mem (G : Subgroup Y) (app : H → Y → Y) (N : H → Set Y) (D0 : Set Y)
    (hD0inv : ∀ g : G, ∀ y ∈ D0, (g : Y) * y ∈ D0) (h : H) (g : G) {y : Y}
    (hy : (g : Y) * y ∈ prev app N D0 (F G app N D0) h) : y ∈ prev app N D0 (F G app N D0) h := by
  have := prev_inv G app N D0 hD0inv h g⁻¹ hy
  simpa [mul_assoc] using this

lemma DiagD_subset (G : Subgroup Y) (app : H → Y → Y) (N : H → Set Y) (D0 : Set Y) :
    D0 ⊆ DiagD G app N D0 := fun y hy => Set.mem_union_left _ hy

lemma stage_subset_DiagD (G : Subgroup Y) (app : H → Y → Y) (N : H → Set Y) (D0 : Set Y) (h : H) :
    (F G app N D0 h).1 ⊆ DiagD G app N D0 := by
  intro y hy
  apply Set.mem_union_right
  exact Set.mem_iUnion.mpr ⟨h, hy⟩

lemma DiagD_inv (G : Subgroup Y) (app : H → Y → Y) (N : H → Set Y) (D0 : Set Y)
    (hD0inv : ∀ g : G, ∀ y ∈ D0, (g : Y) * y ∈ D0) (g : G) {y : Y}
    (hy : y ∈ DiagD G app N D0) : (g : Y) * y ∈ DiagD G app N D0 := by
  dsimp [DiagD] at hy ⊢
  rcases hy with hy0 | hyU
  · exact Set.mem_union_left _ (hD0inv g y hy0)
  · apply Set.mem_union_right
    rcases Set.mem_iUnion.mp hyU with ⟨h, hh⟩
    exact Set.mem_iUnion.mpr ⟨h, by rw [F_eq2] at hh ⊢; exact orbit_inv G g _ hh⟩

lemma pick_stage (G : Subgroup Y) (app : H → Y → Y) (N : H → Set Y) (D0 : Set Y)
    (hG : Cardinal.mk G ≤ ℵ₀) (hD0 : Cardinal.mk D0 ≤ ℵ₀) (hD0inv : ∀ g : G, ∀ y ∈ D0, (g : Y) * y ∈ D0)
    (hIio : ∀ h : H, Cardinal.mk {h' : H // h' < h} < 𝔠) (hinj : ∀ h : H, Function.Injective (app h))
    (hN : ∀ h : H, Cardinal.mk (N h) = 𝔠)
    (hNdisj : ∀ h : H, ∀ d : Y, d ∈ N h → app h d ∉ orbit G d) (h : H) :
    pick N h (bad app N D0 (F G app N D0) h) ∈ N h ∧
      pick N h (bad app N D0 (F G app N D0) h) ∉ bad app N D0 (F G app N D0) h ∧
      app h (pick N h (bad app N D0 (F G app N D0) h)) ∉ DiagD G app N D0 := by
  have hF := F_card G app N D0 hG
  have hex := exists_pick G app N D0 (F G app N D0) hF hD0 h (hIio h) (hinj h) (hN h)
  have hp := pick_spec N h _ hex
  rcases hp with ⟨hpdN, hpdnot⟩
  have hnp : pick N h (bad app N D0 (F G app N D0) h) ∉ prev app N D0 (F G app N D0) h :=
    fun hh => hpdnot (Set.mem_union_left _ hh)
  have hnap : app h (pick N h (bad app N D0 (F G app N D0) h)) ∉ prev app N D0 (F G app N D0) h :=
    fun hh => hpdnot (Set.mem_union_right _ hh)
  refine ⟨hpdN, hpdnot, ?_⟩
  intro hm
  dsimp [DiagD] at hm
  rcases hm with hm0 | hmU
  · exact hnap (mem_prev_left app N D0 _ h hm0)
  · rcases Set.mem_iUnion.mp hmU with ⟨i, hi⟩
    rcases lt_trichotomy i h with hil | hie | hig
    · exact hnap (mem_prev_of_lt app N D0 _ hil hi)
    · subst hie
      rw [F_eq2] at hi
      dsimp at hi
      exact hNdisj _ _ hpdN hi
    · have hape : app h (pick N h (bad app N D0 (F G app N D0) h)) ∈ (F G app N D0 h).2 := by
        rw [F_eq2]
        dsimp
        exact orbit_one_mem G _
      have happrev : app h (pick N h (bad app N D0 (F G app N D0) h)) ∈ prev app N D0 (F G app N D0) i :=
        mem_prev_of_lt_right app N D0 _ hig hape
      rw [F_eq2] at hi
      dsimp at hi
      rcases hi with ⟨g, hg⟩
      dsimp at hg
      have hpi : pick N i (bad app N D0 (F G app N D0) i) ∈ prev app N D0 (F G app N D0) i :=
        prev_mem_of_smul_mem G app N D0 hD0inv i g (by rw [hg]; exact happrev)
      have hex_i := exists_pick G app N D0 (F G app N D0) hF hD0 i (hIio i) (hinj i) (hN i)
      have hp_i := pick_spec N i _ hex_i
      exact hp_i.2 (Set.mem_union_left _ hpi)

lemma DiagD_spec (G : Subgroup Y) (app : H → Y → Y) (N : H → Set Y) (D0 : Set Y)
    (hG : Cardinal.mk G ≤ ℵ₀) (hD0 : Cardinal.mk D0 ≤ ℵ₀) (hD0inv : ∀ g : G, ∀ y ∈ D0, (g : Y) * y ∈ D0)
    (hIio : ∀ h : H, Cardinal.mk {h' : H // h' < h} < 𝔠) (hinj : ∀ h : H, Function.Injective (app h))
    (hN : ∀ h : H, Cardinal.mk (N h) = 𝔠)
    (hNdisj : ∀ h : H, ∀ d : Y, d ∈ N h → app h d ∉ orbit G d) :
    D0 ⊆ DiagD G app N D0 ∧
      (∀ g : G, ∀ y ∈ DiagD G app N D0, (g : Y) * y ∈ DiagD G app N D0) ∧
      (∀ h : H, ∃ d ∈ DiagD G app N D0, app h d ∉ DiagD G app N D0) := by
  refine ⟨DiagD_subset G app N D0, fun g y hy => DiagD_inv G app N D0 hD0inv g hy, ?_⟩
  intro h
  have hst := pick_stage G app N D0 hG hD0 hD0inv hIio hinj hN hNdisj h
  refine ⟨pick N h (bad app N D0 (F G app N D0) h), ?_, hst.2.2⟩
  apply stage_subset_DiagD
  rw [F_eq2]
  dsimp
  exact orbit_one_mem G _


-- Cardinals
lemma mk_circle : Cardinal.mk Circle = 𝔠 := by
  haveI : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
  let e : Circle ≃ Set.Ioc (0:ℝ) (0 + 2*Real.pi) :=
    (AddCircle.homeomorphCircle'.symm.toEquiv).trans (AddCircle.equivIoc (2*Real.pi) 0)
  have := mk_congr e
  rw [this]
  apply mk_Ioc_real
  positivity

lemma mk_Y : Cardinal.mk Yt = 𝔠 := by
  unfold Yt
  rw [mk_pi]
  rw [prod_const']
  rw [mk_nat]
  have := mk_circle
  rw [this]
  exact continuum_power_aleph0

lemma continuum_le_mk_of_connected {Z : Type} [MetricSpace Z] {s : Set Z}
    (hc : _root_.IsConnected s) (hnd : ∃ a ∈ s, ∃ b ∈ s, a ≠ b) : 𝔠 ≤ Cardinal.mk s := by
  rcases hnd with ⟨a, ha, b, hb, hne⟩
  let f : Z → ℝ := fun z => dist z a
  have hfc : Continuous f := continuous_id.dist continuous_const
  have himg : _root_.IsConnected (f '' s) := hc.image f hfc.continuousOn
  have h0 : (0:ℝ) ∈ f '' s := ⟨a, ha, by simp [f]⟩
  have hr : dist b a ∈ f '' s := ⟨b, hb, rfl⟩
  have hpos : 0 < dist b a := dist_pos.mpr (Ne.symm hne)
  have hIcc : Set.Icc 0 (dist b a) ⊆ f '' s := himg.Icc_subset h0 hr
  have hcard : Cardinal.mk (Set.Icc (0:ℝ) (dist b a)) ≤ Cardinal.mk (f '' s) := mk_le_mk_of_subset hIcc
  rw [mk_Icc_real hpos] at hcard
  exact hcard.trans mk_image_le

noncomputable def delta (h : Yt ≃ₜ Yt) : Yt → Yt := fun y => h y * y⁻¹

def Nset (G : Subgroup Yt) (h : Yt ≃ₜ Yt) : Set Yt := {y | delta h y ∉ (G : Set Yt)}

lemma card_Nset (G : Subgroup Yt) (hG : Cardinal.mk (G : Set Yt) ≤ ℵ₀) (h : Yt ≃ₜ Yt)
    (hh : ¬ ∃ g : G, h = Homeomorph.mulLeft (g : Yt)) : Cardinal.mk (Nset G h) = 𝔠 := by
  have hδc : Continuous (delta h) := h.continuous.mul continuous_inv
  by_cases hc : ∃ a b, delta h a ≠ delta h b
  · let s := Set.range (delta h)
    have hsconn : _root_.IsConnected s := by
      simpa [s, Set.image_univ] using isConnected_univ.image (delta h) hδc.continuousOn
    have hnd : ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
      rcases hc with ⟨a, b, hab⟩
      exact ⟨delta h a, ⟨a, rfl⟩, delta h b, ⟨b, rfl⟩, hab⟩
    have hslow := continuum_le_mk_of_connected hsconn hnd
    have hsup : Cardinal.mk s ≤ 𝔠 := (mk_le_mk_of_subset (subset_univ s)).trans (by rw [mk_univ]; exact mk_Y.le)
    have hseq : Cardinal.mk s = 𝔠 := le_antisymm hsup hslow
    let t := s \ (G : Set Yt)
    have htcard : Cardinal.mk t = 𝔠 := by
      apply le_antisymm ((mk_le_mk_of_subset sdiff_subset).trans hsup)
      by_contra hlt
      push_neg at hlt
      have hle := le_mk_sdiff_add_mk s (G : Set Yt)
      have hlt' : Cardinal.mk t + Cardinal.mk (G : Set Yt) < 𝔠 :=
        add_lt_of_lt aleph0_le_continuum hlt (hG.trans_lt aleph0_lt_continuum)
      have hslt : Cardinal.mk s < 𝔠 := hle.trans_lt hlt'
      rw [hseq] at hslt
      exact lt_irrefl _ hslt
    have hN : Nset G h = delta h ⁻¹' t := by
      ext y
      simp [Nset, t, s, delta]
    rw [hN]
    apply le_antisymm ((mk_le_mk_of_subset (subset_univ _)).trans (by rw [mk_univ]; exact mk_Y.le))
    have hsurj : Function.Surjective (fun y : ↥(delta h ⁻¹' t) => (⟨delta h y.1, y.2⟩ : ↥t)) := by
      rintro ⟨z, hz⟩
      rcases hz with ⟨⟨y, rfl⟩, hzG⟩
      exact ⟨⟨y, ⟨⟨y, rfl⟩, hzG⟩⟩, rfl⟩
    exact htcard ▸ mk_le_of_surjective hsurj
  · push_neg at hc
    let y0 : Yt := Classical.choice (inferInstance : Nonempty Yt)
    let c := delta h y0
    have hconst : ∀ y, delta h y = c := fun y => hc y y0
    have heq : h = Homeomorph.mulLeft c := by
      apply Homeomorph.ext
      intro y
      have hy := hconst y
      calc h y = (h y * y⁻¹) * y := by simp
        _ = c * y := by rw [show h y * y⁻¹ = c from hy]
    have hcG : c ∉ (G : Set Yt) := by
      intro hcmem
      apply hh
      exact ⟨⟨c, hcmem⟩, heq⟩
    have hN : Nset G h = (Set.univ : Set Yt) := by
      ext y
      simp only [Nset, mem_setOf_eq, mem_univ, iff_true]
      rw [hconst y]
      exact hcG
    rw [hN, mk_univ]
    exact mk_Y

lemma mk_coe_subgroup (G : Subgroup Yt) : Cardinal.mk (G : Set Yt) = Cardinal.mk G := by
  apply mk_congr
  exact Equiv.refl _

lemma card_homeo_le : Cardinal.mk (Yt ≃ₜ Yt) ≤ 𝔠 := by
  obtain ⟨D00, hD00c, hD00d⟩ := TopologicalSpace.exists_countable_dense Yt
  let F : (Yt ≃ₜ Yt) → (↥D00 → Yt) := fun h d => h d.1
  have hinj : Function.Injective F := by
    intro h k hh
    apply Homeomorph.ext
    intro y
    have hfun : (h : Yt → Yt) = k :=
      Continuous.ext_on hD00d h.continuous k.continuous (fun x hx => congrFun hh ⟨x, hx⟩)
    exact congrFun hfun y
  have hcard : Cardinal.mk (Yt ≃ₜ Yt) ≤ Cardinal.mk (↥D00 → Yt) := mk_le_of_injective hinj
  refine hcard.trans ?_
  rw [mk_pi, prod_const']
  have hD : Cardinal.mk ↥D00 ≤ ℵ₀ := le_aleph0_iff_set_countable.mpr hD00c
  rw [mk_Y]
  exact (power_le_power_left continuum_ne_zero hD).trans continuum_power_aleph0.le


lemma exists_D0 (G : Subgroup Yt) (hGc : Countable G) :
    ∃ D0 : Set Yt, Cardinal.mk D0 ≤ ℵ₀ ∧ Dense D0 ∧ ∀ g : G, ∀ y ∈ D0, (g : Yt) * y ∈ D0 := by
  obtain ⟨D00, hD00c, hD00d⟩ := TopologicalSpace.exists_countable_dense Yt
  let D0 : Set Yt := ⋃ g : G, (fun y => (g : Yt) * y) '' D00
  refine ⟨D0, ?_, ?_, ?_⟩
  · have hbound : Cardinal.mk D0 ≤ Cardinal.mk G * ℵ₀ := by
      refine (mk_iUnion_le _).trans (mul_le_mul' le_rfl ?_)
      exact ciSup_le' fun g => mk_image_le.trans (le_aleph0_iff_set_countable.mpr hD00c)
    have hGcard : Cardinal.mk G ≤ ℵ₀ := mk_le_aleph0_iff.mpr hGc
    exact hbound.trans ((mul_le_mul' hGcard le_rfl).trans aleph0_mul_aleph0.le)
  · apply hD00d.mono
    intro y hy
    exact mem_iUnion.mpr ⟨1, ⟨y, hy, one_mul y⟩⟩
  · intro g y hy
    rcases mem_iUnion.mp hy with ⟨h, ⟨z, hz, rfl⟩⟩
    exact mem_iUnion.mpr ⟨g * h, ⟨z, hz, by simp [mul_assoc]⟩⟩

lemma exists_diag_D (G : Subgroup Yt) (hGc : Countable G) :
    ∃ D : Set Yt, Dense D ∧ (∀ g : G, ∀ y ∈ D, (g : Yt) * y ∈ D) ∧
      (∀ k : Yt ≃ₜ Yt, (¬ ∃ g : G, k = Homeomorph.mulLeft (g : Yt)) →
        ∃ d ∈ D, k d ∉ D) := by
  obtain ⟨D0, hD0, hD0d, hD0inv⟩ := exists_D0 G hGc
  let Out := {k : Yt ≃ₜ Yt // ¬ ∃ g : G, k = Homeomorph.mulLeft (g : Yt)}
  let H := (Cardinal.ord (Cardinal.mk Out)).ToType
  have hHcard : Cardinal.mk H = Cardinal.mk Out := mk_ord_toType _
  have hOutle : Cardinal.mk Out ≤ 𝔠 :=
    (mk_le_of_injective (Subtype.val_injective : Function.Injective (Subtype.val : Out → (Yt ≃ₜ Yt)))).trans
      card_homeo_le
  have hHle : Cardinal.mk H ≤ 𝔠 := hHcard.le.trans hOutle
  have hIio : ∀ h : H, Cardinal.mk {h' : H // h' < h} < 𝔠 := by
    intro h
    have hlt : Cardinal.mk {h' : H // h' < h} < Cardinal.mk H :=
      mk_Iio_lt h ((congrArg Cardinal.ord hHcard).trans (Ordinal.type_toType _).symm)
    exact hlt.trans_le hHle
  let equiv : H ≃ Out := Classical.choice (Cardinal.eq.mp hHcard)
  let app : H → Yt → Yt := fun h => (equiv h).1
  let N : H → Set Yt := fun h => Nset G (equiv h).1
  have hGcard : Cardinal.mk G ≤ ℵ₀ := mk_le_aleph0_iff.mpr hGc
  have hGset : Cardinal.mk (G : Set Yt) ≤ ℵ₀ := mk_coe_subgroup G ▸ hGcard
  have hinj : ∀ h : H, Function.Injective (app h) := fun h => (equiv h).1.injective
  have hN : ∀ h : H, Cardinal.mk (N h) = 𝔠 := fun h => card_Nset G hGset (equiv h).1 (equiv h).2
  have hNdisj : ∀ h : H, ∀ d : Yt, d ∈ N h → app h d ∉ orbit G d := by
    intro h d hdN hdist
    apply hdN
    rcases hdist with ⟨g, hg⟩
    have hg' : (g : Yt) * d = (equiv h).1 d := hg
    have hdelta : delta (equiv h).1 d = (g : Yt) := by
      unfold delta
      rw [← hg']
      exact mul_inv_cancel_right _ _
    rw [hdelta]
    exact g.2
  rcases DiagD_spec G app N D0 hGcard hD0 hD0inv hIio hinj hN hNdisj with ⟨hsub, hinv, hspec⟩
  refine ⟨DiagD G app N D0, hD0d.mono hsub, hinv, ?_⟩
  intro k hk
  let out : Out := ⟨k, hk⟩
  let h : H := equiv.symm out
  have he : equiv h = out := Equiv.apply_symm_apply equiv out
  have happ : (equiv h).1 = k := congrArg Subtype.val he
  rcases hspec h with ⟨d, hd, hnd⟩
  refine ⟨d, hd, ?_⟩
  dsimp [app] at hnd
  rwa [happ] at hnd

lemma exists_D_stabilizer (G : Subgroup Yt) (hGc : Countable G) :
    ∃ D : Set Yt, Dense D ∧ (∀ g : G, Homeomorph.mulLeft (g : Yt) '' D = D) ∧
      (∀ h : Yt ≃ₜ Yt, h '' D = D → ∃ g : G, h = Homeomorph.mulLeft (g : Yt)) := by
  obtain ⟨D, hD, hinv, hspec⟩ := exists_diag_D G hGc
  refine ⟨D, hD, ?_, ?_⟩
  · intro g
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hinv g x hx
    · intro hy
      refine ⟨(g : Yt)⁻¹ * y, hinv g⁻¹ y hy, ?_⟩
      simp
  · intro h hDimg
    by_contra hng
    rcases hspec h hng with ⟨d, hd, hnd⟩
    exact hnd (hDimg ▸ mem_image_of_mem h hd)


lemma hY_one (D : Set Yt) (hD : Dense D) :
    hY D (Homeomorph.refl (Xt D)) (image_range_inl D hD (Homeomorph.refl (Xt D))) = Homeomorph.refl Yt := by
  apply Homeomorph.ext
  intro y
  apply Sum.inl_injective
  rw [hY_apply]
  rfl

lemma hY_trans (D : Set Yt) (hD : Dense D) (h k : Xt D ≃ₜ Xt D) :
    hY D (h.trans k) (image_range_inl D hD (h.trans k)) =
      (hY D h (image_range_inl D hD h)).trans (hY D k (image_range_inl D hD k)) := by
  apply Homeomorph.ext
  intro y
  apply Sum.inl_injective
  have h1 := hY_apply D (h.trans k) (image_range_inl D hD (h.trans k)) y
  have h2 := hY_apply D h (image_range_inl D hD h) y
  have h3 := hY_apply D k (image_range_inl D hD k) (hY D h (image_range_inl D hD h) y)
  change Sum.inl (hY D (h.trans k) (image_range_inl D hD (h.trans k)) y) =
    Sum.inl ((hY D h (image_range_inl D hD h)).trans (hY D k (image_range_inl D hD k)) y)
  rw [h1, Homeomorph.trans_apply, ← h2, ← h3]
  rfl

lemma hY_mul (D : Set Yt) (hD : Dense D) (h k : Xt D ≃ₜ Xt D) :
    hY D (h * k) (image_range_inl D hD (h * k)) =
      hY D h (image_range_inl D hD h) * hY D k (image_range_inl D hD k) :=
  hY_trans D hD k h

lemma hY_pow (D : Set Yt) (hD : Dense D) (h : Xt D ≃ₜ Xt D) (n : ℕ) :
    hY D (h ^ n) (image_range_inl D hD (h ^ n)) =
      (hY D h (image_range_inl D hD h)) ^ n := by
  induction n with
  | zero =>
      rw [pow_zero, pow_zero]
      exact hY_one D hD
  | succ n ih =>
      rw [pow_succ, pow_succ, hY_mul D hD (h ^ n) h, ih]

lemma homeoOfIso_mul {X : TopCat} (f g : CategoryTheory.Aut X) :
    TopCat.homeoOfIso (f * g) = TopCat.homeoOfIso f * TopCat.homeoOfIso g := by
  apply Homeomorph.ext
  intro x
  rfl

lemma homeoOfIso_pow {X : TopCat} (f : CategoryTheory.Aut X) (n : ℕ) :
    TopCat.homeoOfIso (f ^ n) = (TopCat.homeoOfIso f) ^ n := by
  induction n with
  | zero =>
      apply Homeomorph.ext
      intro x
      rfl
  | succ n ih =>
      rw [pow_succ, pow_succ, homeoOfIso_mul, ih]

lemma mulLeft_pow' (a : Yt) (n : ℕ) :
    (Homeomorph.mulLeft a) ^ n = Homeomorph.mulLeft (a ^ n) := by
  induction n with
  | zero =>
      apply Homeomorph.ext
      intro x
      simp
  | succ n ih =>
      rw [pow_succ, pow_succ, ih]
      apply Homeomorph.ext
      intro x
      simp [Homeomorph.mul_apply, Homeomorph.coe_mulLeft, mul_assoc]

lemma prufer_divisible (p : ↥pruferTwo) (k : ℕ) :
    ∃ q : ↥pruferTwo, (2 ^ k) • q = p := by
  haveI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let n : ℤ := (2 ^ k : ℕ)
  have hn : n ≠ 0 := by
    positivity
  obtain ⟨m, hm⟩ := AddCommGroup.mem_primaryComponent.mp p.2
  let q0 : AddCircle (1 : ℝ) := DivisibleBy.div (p : AddCircle (1 : ℝ)) n
  have hnq : (2 ^ k : ℕ) • q0 = (p : AddCircle (1 : ℝ)) := by
    have h := DivisibleBy.div_cancel (p : AddCircle (1 : ℝ)) hn
    rwa [natCast_zsmul] at h
  have hq0 : q0 ∈ pruferTwo := by
    apply AddCommGroup.mem_primaryComponent.mpr
    refine ⟨m + k, ?_⟩
    rw [pow_add, mul_nsmul', hnq]
    exact hm
  exact ⟨⟨q0, hq0⟩, Subtype.ext hnq⟩

lemma no_prufer (D : Set Yt) (hD : Dense D) (G : Subgroup Yt)
    (hstab : ∀ h : Yt ≃ₜ Yt, h '' D = D → ∃ g : G, h = Homeomorph.mulLeft (g : Yt))
    (hphi : ∀ g : G, ∃ a : A, phi (Multiplicative.ofAdd a) = (g : Yt)) :
    ¬ HasFreeAction (↥pruferTwo) (Xt D) := by
  rintro ⟨ρ, hfree⟩
  have hall : ∀ p : ↥pruferTwo, p = 0 := by
    intro p
    let hp : Xt D ≃ₜ Xt D := TopCat.homeoOfIso ((Additive.toMul (ρ p)) : CategoryTheory.Aut (TopCat.of (Xt D)))
    have hr : hp '' Set.range (Sum.inl : Yt → Xt D) = Set.range (Sum.inl : Yt → Xt D) :=
      image_range_inl D hD hp
    have hDY : hY D hp hr '' D = D := hY_image_D D hp hr
    obtain ⟨g, hg⟩ := hstab _ hDY
    have hg1 : g = 1 := by
      apply Subtype.ext
      obtain ⟨a, ha⟩ := hphi g
      have hdiv : ∀ k : ℕ, ∃ b : A, (2 ^ k) • b = a := by
        intro k
        obtain ⟨r, hrk⟩ := prufer_divisible p k
        let hrH : Xt D ≃ₜ Xt D := TopCat.homeoOfIso ((Additive.toMul (ρ r)) : CategoryTheory.Aut (TopCat.of (Xt D)))
        have hrr : hrH '' Set.range (Sum.inl : Yt → Xt D) = Set.range (Sum.inl : Yt → Xt D) :=
          image_range_inl D hD hrH
        have hDYR : hY D hrH hrr '' D = D := hY_image_D D hrH hrr
        obtain ⟨gr, hgr⟩ := hstab _ hDYR
        have hrho : ρ p = (2 ^ k) • ρ r := by
          rw [← hrk, map_nsmul]
        have htoMul : ((Additive.toMul (ρ p)) : CategoryTheory.Aut (TopCat.of (Xt D))) =
            (((Additive.toMul (ρ r)) : CategoryTheory.Aut (TopCat.of (Xt D)))) ^ (2 ^ k) :=
          (congrArg Additive.toMul hrho).trans (toMul_nsmul (2 ^ k) (ρ r))
        have hh : hp = hrH ^ (2 ^ k) := by
          dsimp [hp, hrH]
          rw [htoMul]
          exact homeoOfIso_pow _ _
        have hYp : hY D hp hr = (hY D hrH hrr) ^ (2 ^ k) := by
          have h := hY_pow D hD hrH (2 ^ k)
          rw [← hh] at h
          exact h
        have hYp2 : Homeomorph.mulLeft (g : Yt) = Homeomorph.mulLeft ((gr : Yt) ^ (2 ^ k)) := by
          have h := hYp
          rw [hg, hgr, mulLeft_pow'] at h
          exact h
        have hgpow : (g : Yt) = (gr : Yt) ^ (2 ^ k) := by
          have hcon := congrArg (fun f : Yt ≃ₜ Yt => f 1) hYp2
          simpa using hcon
        obtain ⟨b, hb⟩ := hphi gr
        refine ⟨b, ?_⟩
        have hphi_eq : phi (Multiplicative.ofAdd ((2 ^ k) • b)) = phi (Multiplicative.ofAdd a) := by
          rw [ofAdd_nsmul, map_pow, hb, ← hgpow, ← ha]
        have := phi_injective hphi_eq
        exact Multiplicative.ofAdd.injective this
      have ha0 : a = 0 := A_divisible_zero a hdiv
      rw [← ha, ha0]
      simp
    apply hfree p (Sum.inl 1)
    have hfix : hp (Sum.inl 1) = Sum.inl 1 := by
      have h1 := hY_apply D hp hr 1
      have hY1 : hY D hp hr 1 = 1 := by
        rw [hg]
        have hcoe : (g : Yt) = 1 := congrArg Subtype.val hg1
        simp [hcoe]
      rw [hY1] at h1
      exact h1.symm
    exact hfix
  obtain ⟨p0, hp0⟩ : ∃ p : ↥pruferTwo, p ≠ 0 := by
    refine ⟨⟨((1 / 2 : ℝ) : AddCircle (1 : ℝ)), ?_⟩, ?_⟩
    · apply AddCommGroup.mem_primaryComponent.mpr
      refine ⟨1, ?_⟩
      rw [pow_one, ← AddCircle.coe_nsmul]
      have hhalf : (2 : ℕ) • (1 / 2 : ℝ) = 1 := by norm_num
      rw [hhalf]
      exact AddCircle.coe_period 1
    · intro hzero
      have hcoe : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := congrArg Subtype.val hzero
      rw [AddCircle.coe_eq_zero_iff] at hcoe
      obtain ⟨n, hn⟩ := hcoe
      have hn' : (n : ℝ) = 1 / 2 := by simpa using hn
      have hZ : (2 : ℤ) * n = 1 := by
        have hcast : (((2 : ℤ) * n : ℤ) : ℝ) = 1 := by
          push_cast
          rw [hn']
          norm_num
        exact_mod_cast hcast
      omega
  exact hp0 (hall p0)

universe u v w

lemma isoOfHomeo_mul' {X : TopCat.{u}} (f g : X ≃ₜ X) :
    (show CategoryTheory.Aut X from TopCat.isoOfHomeo (f * g)) =
      (show CategoryTheory.Aut X from TopCat.isoOfHomeo f) *
        (show CategoryTheory.Aut X from TopCat.isoOfHomeo g) := by
  apply Iso.ext
  apply TopCat.ext
  intro x
  rfl

noncomputable def isoOfHomeoHom {X : TopCat.{u}} : (X ≃ₜ X) →* CategoryTheory.Aut X where
  toFun := fun f => show CategoryTheory.Aut X from TopCat.isoOfHomeo f
  map_one' := by
    apply Iso.ext
    apply TopCat.ext
    intro x
    rfl
  map_mul' := isoOfHomeo_mul'

noncomputable def homeoOfIsoHom {X : TopCat.{u}} : CategoryTheory.Aut X →* (X ≃ₜ X) where
  toFun := TopCat.homeoOfIso
  map_one' := by
    apply Homeomorph.ext
    intro x
    rfl
  map_mul' := homeoOfIso_mul

noncomputable def conjHom {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : (X ≃ₜ X) →* (Y ≃ₜ Y) where
  toFun h := e.symm.trans (h.trans e)
  map_one' := by
    apply Homeomorph.ext
    intro y
    simp
  map_mul' f g := by
    apply Homeomorph.ext
    intro y
    simp [Homeomorph.mul_apply]

lemma hasFreeAction_congr {A : Type w} [AddGroup A] {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    HasFreeAction A X → HasFreeAction A Y := by
  rintro ⟨ρ, hfree⟩
  let c : CategoryTheory.Aut (TopCat.of X) →* CategoryTheory.Aut (TopCat.of Y) :=
    isoOfHomeoHom.comp ((conjHom e).comp homeoOfIsoHom)
  refine ⟨c.toAdditive.comp ρ, ?_⟩
  intro a y hy
  apply hfree a (e.symm y)
  have hy' : e (CategoryTheory.ConcreteCategory.hom (Additive.toMul (ρ a)).hom (e.symm y)) = y := hy
  have := congrArg e.symm hy'
  rw [e.symm_apply_apply] at this
  exact this

lemma claim_fails_aux : ¬ Src.S_mo_187968.Claim.{u} := by
  intro hClaim
  obtain ⟨D, hD, hGinv, hstab⟩ := exists_D_stabilizer GG countable_GG
  have hfin0 : ∀ n : ℕ, HasFreeAction (ZMod (2 ^ n)) (Xt D) := by
    intro n
    obtain ⟨g, hg⟩ := exists_GG_order n
    exact hasFreeAction_of_order D GG hGinv g n hg
  have hP0 : ¬ HasFreeAction (↥pruferTwo) (Xt D) :=
    no_prufer D hD GG hstab (fun g => by
      obtain ⟨x, hx⟩ := g.2
      exact ⟨x.toAdd, by rw [ofAdd_toAdd]; exact hx⟩)
  let X := ULift.{u, 0} (Xt D)
  have hfin : ∀ n : ℕ, HasFreeAction (ZMod (2 ^ n)) X := fun n =>
    hasFreeAction_congr (Homeomorph.ulift.symm) (hfin0 n)
  have hP : HasFreeAction (↥pruferTwo) X := hClaim X hfin
  exact hP0 (hasFreeAction_congr Homeomorph.ulift hP)

theorem Task.claim_fails : ¬ Src.S_mo_187968.Claim :=
  claim_fails_aux

namespace Src.S_mo_187968

noncomputable def vaddHom (G X : Type) [AddGroup G] [TopologicalSpace X] [AddAction G X]
    [ContinuousConstVAdd G X] : Multiplicative G →* (X ≃ₜ X) where
  toFun g := Homeomorph.vadd (Multiplicative.toAdd g)
  map_one' := by
    apply Homeomorph.ext
    intro x
    simp
  map_mul' g h := by
    apply Homeomorph.ext
    intro x
    simp [Homeomorph.mul_apply, add_vadd]

lemma hasFreeAction_of_isFreeAction {G X : Type} [AddGroup G] [TopologicalSpace X]
    (a : AddAction G X) (h : OMA.S_mo_187968.IsFreeAction G X a) : HasFreeAction G X := by
  letI := a
  obtain ⟨hc, hfree⟩ := h
  haveI : ContinuousConstVAdd G X := ⟨hc⟩
  refine ⟨AddMonoidHom.toMultiplicativeLeft.symm (isoOfHomeoHom.comp (vaddHom G X)), ?_⟩
  intro g x hx
  by_contra hg
  exact hfree g hg x hx

lemma isFreeAction_of_hasFreeAction {G X : Type} [AddGroup G] [TopologicalSpace X]
    (h : HasFreeAction G X) : ∃ a : AddAction G X, OMA.S_mo_187968.IsFreeAction G X a := by
  obtain ⟨ρ, hfree⟩ := h
  let f : G → X → X := fun g x => ConcreteCategory.hom (Additive.toMul (ρ g)).hom x
  let a : AddAction G X :=
    { vadd := f
      zero_vadd := fun x => by
        show f 0 x = x
        simp only [f, map_zero, toMul_zero]
        rfl
      add_vadd := fun g h x => by
        show f (g + h) x = f g (f h x)
        simp only [f, map_add, toMul_add, Aut.Aut_mul_def, Iso.trans_hom]
        rfl }
  exact ⟨a, fun g => (ConcreteCategory.hom (Additive.toMul (ρ g)).hom).continuous,
    fun g hg x hx => hg (hfree g x hx)⟩

end Src.S_mo_187968

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187968.main) := by
  intro hmain
  apply Task.claim_fails.{0}
  intro X _ _ _ hfin
  obtain ⟨a, ha⟩ := hmain X (fun n => Src.S_mo_187968.isFreeAction_of_hasFreeAction (hfin n))
  exact Src.S_mo_187968.hasFreeAction_of_isFreeAction a ha
