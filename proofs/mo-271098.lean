import OMAStatements.S_mo_271098

open Set TopologicalSpace Topology Filter OMA.S_mo_271098
open scoped Pointwise

universe u

namespace StarWitness

abbrev Idx := ULift.{u} ℝ
abbrev Coord := Option Idx.{u} × ℕ
abbrev B := ZMod 2
abbrev W := Coord.{u} → B

noncomputable def smallSub : AddSubgroup W.{u} := Finsupp.coeFnAddHom.range

noncomputable def commonTotal : (Idx.{u} →₀ B) →+ B :=
  Finsupp.liftAddHom (fun _ => AddMonoidHom.id B)

noncomputable def tails : (Idx.{u} →₀ B) →+ W.{u} where
  toFun a c := c.1.elim (commonTotal a) a
  map_zero' := by
    funext c
    rcases c with ⟨_ | i, n⟩
    · exact map_zero commonTotal
    · rfl
  map_add' a b := by
    funext c
    rcases c with ⟨_ | i, n⟩
    · exact map_add commonTotal a b
    · rfl

noncomputable def witnessSub : AddSubgroup W.{u} := smallSub ⊔ tails.range

abbrev G := ↥witnessSub.{u}

lemma member_repr (x : G.{u}) : ∃ (f : Coord.{u} →₀ B) (a : Idx.{u} →₀ B),
    (f : W.{u}) + tails a = x.val := by
  obtain ⟨v, hv, w, hw, hvw⟩ := AddSubgroup.mem_sup.mp x.property
  obtain ⟨f, rfl⟩ := hv
  obtain ⟨a, rfl⟩ := hw
  exact ⟨f, a, hvw⟩

noncomputable def distinguished (i : Idx.{u}) : G.{u} :=
  ⟨tails (Finsupp.single i 1), (le_sup_right : tails.range ≤ witnessSub) (show _ ∈ tails.range from ⟨_, rfl⟩)⟩

@[simp] lemma distinguished_common (i : Idx.{u}) (n : ℕ) :
    (distinguished i).val (none, n) = 1 := by
  change commonTotal (Finsupp.single i 1) = 1
  simp [commonTotal, Finsupp.liftAddHom_apply]

@[simp] lemma distinguished_private (i j : Idx.{u}) (n : ℕ) :
    (distinguished i).val (some j, n) = if i = j then 1 else 0 := by
  classical
  change Finsupp.single i (1 : B) j = _
  rw [Finsupp.single_apply]

def excluded : W.{u} := fun c => c.1.elim 1 (fun _ => 0)

lemma fresh (f : Coord.{u} →₀ B) (i : Option Idx.{u}) : ∃ n : ℕ, f (i, n) = 0 := by
  classical
  obtain ⟨n, hn⟩ := (f.support.image Prod.snd).finite_toSet.exists_notMem
  refine ⟨n, Finsupp.notMem_support_iff.mp ?_⟩
  intro h
  exact hn (Finset.mem_image.mpr ⟨(i,n), h, rfl⟩)

lemma excluded_not_member : excluded.{u} ∉ witnessSub := by
  intro h
  obtain ⟨f, a, ha⟩ := member_repr ⟨excluded, h⟩
  have az : a = 0 := by
    ext i
    obtain ⟨n, hn⟩ := fresh f (some i)
    have e := congrFun ha (some i, n)
    change f (some i, n) + a i = 0 at e
    simpa [hn] using e
  obtain ⟨n, hn⟩ := fresh f none
  have e := congrFun ha (none, n)
  change f (none, n) + commonTotal a = 1 at e
  simp [hn, az] at e

lemma marker_finite (x : G.{u}) : {i : Idx.{u} | x.val (some i, 0) = 1}.Finite := by
  classical
  obtain ⟨f, a, ha⟩ := member_repr x
  have hinj : Function.Injective (fun i : Idx.{u} => (some i, (0 : ℕ))) :=
    fun _ _ h => Option.some.inj (congrArg Prod.fst h)
  have hf : {i : Idx.{u} | (some i, 0) ∈ (f.support : Set Coord.{u})}.Finite :=
    f.support.finite_toSet.preimage hinj.injOn
  refine (hf.union a.support.finite_toSet).subset ?_
  intro i hi
  by_contra hn
  have h₁ : f (some i, 0) = 0 := Finsupp.notMem_support_iff.mp (fun h => hn (Or.inl h))
  have h₂ : a i = 0 := Finsupp.notMem_support_iff.mp (fun h => hn (Or.inr h))
  have e := congrFun ha (some i, 0)
  change f (some i, 0) + a i = x.val (some i, 0) at e
  change x.val (some i, 0) = 1 at hi
  simp [h₁, h₂, hi] at e

instance : TopologicalSpace Idx.{u} := ⊥
instance : DiscreteTopology Idx.{u} := ⟨rfl⟩

noncomputable def extended (z : OnePoint Idx.{u}) : W.{u} :=
  z.elim excluded (fun i => (distinguished i).val)

lemma extended_continuous : Continuous extended.{u} := by
  apply continuous_pi
  rintro ⟨_ | j, n⟩
  · rw [OnePoint.continuous_iff_from_discrete]
    exact tendsto_const_nhds.congr' (Eventually.of_forall (fun i => by simp [extended, excluded]))
  · rw [OnePoint.continuous_iff_from_discrete]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_cofinite_ne j] with i hi
    simp [extended, excluded, hi]

lemma closed_distinguished : IsClosed (Set.range distinguished.{u}) := by
  have h := (isCompact_range extended_continuous).isClosed.preimage
    (continuous_subtype_val : Continuous (fun x : G.{u} => x.val))
  convert h using 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(i : OnePoint Idx.{u}), rfl⟩
  · rintro ⟨z, hz⟩
    induction z using OnePoint.rec with
    | infty =>
      change excluded = x.val at hz
      exact (excluded_not_member (hz.symm ▸ x.property)).elim
    | coe i => exact ⟨i, Subtype.ext hz⟩

def atoms : Set W.{u} := {x | ∀ i j, i ≠ j → x i = 0 ∨ x j = 0}

lemma atoms_closed : IsClosed atoms.{u} := by
  change IsClosed {x : W.{u} | ∀ i j, ∀ _ : i ≠ j, x i = 0 ∨ x j = 0}
  simp only [setOf_forall]
  exact isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter (fun _ =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply j) continuous_const))))

lemma atoms_subset_range : atoms.{u} ⊆ Set.range (fun x : G.{u} => x.val) := by
  classical
  intro x hx
  have hsmall : x ∈ smallSub := by
    by_cases h : ∃ i, x i ≠ 0
    · obtain ⟨i, hi⟩ := h
      refine ⟨Finsupp.single i (x i), ?_⟩
      funext j
      by_cases e : i = j
      · subst j
        exact Finsupp.single_eq_same
      · exact (Finsupp.single_eq_of_ne (Ne.symm e)).trans ((hx i j e).resolve_left hi).symm
    · refine ⟨0, ?_⟩
      funext j
      exact (not_ne_iff.mp (fun hj => h ⟨j, hj⟩)).symm
  have hm : x ∈ witnessSub := (le_sup_left : smallSub ≤ witnessSub) hsmall
  exact ⟨⟨x, hm⟩, rfl⟩

def insideAtoms : Set G.{u} := Subtype.val ⁻¹' atoms

lemma val_inducing : IsInducing (fun x : G.{u} => x.val) := ⟨rfl⟩

lemma insideAtoms_compact : IsCompact insideAtoms.{u} :=
  (val_inducing.isCompact_preimage_iff atoms_subset_range).2 atoms_closed.isCompact

noncomputable def core : ℕ → Set G.{u}
  | 0 => {0}
  | n + 1 => insideAtoms + core n

lemma core_compact (n : ℕ) : IsCompact (core.{u} n) := by
  induction n with
  | zero => exact isCompact_singleton
  | succ n ih => exact insideAtoms_compact.add ih

noncomputable def intoG : (Coord.{u} →₀ B) →+ G.{u} :=
  Finsupp.coeFnAddHom.codRestrict witnessSub (fun f =>
    (le_sup_left : smallSub ≤ witnessSub) (show _ ∈ smallSub from ⟨f, rfl⟩))

lemma single_mem (i : Coord.{u}) (b : B) : intoG (Finsupp.single i b) ∈ insideAtoms := by
  classical
  intro j k h
  change Finsupp.single i b j = 0 ∨ Finsupp.single i b k = 0
  by_cases e : j = i
  · subst j
    exact Or.inr (Finsupp.single_eq_of_ne h.symm)
  · exact Or.inl (Finsupp.single_eq_of_ne e)

lemma subset_core (f : Coord.{u} →₀ B) : ∃ n, intoG f ∈ core n := by
  classical
  induction f using Finsupp.induction with
  | zero => exact ⟨0, by simp [core]⟩
  | single_add i b f _ _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    rw [map_add]
    exact ⟨_, single_mem i b, _, hn, rfl⟩

lemma core_dense : Dense (⋃ n, core.{u} n) := by
  classical
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  obtain ⟨V, hV, rfl⟩ := val_inducing.isOpen_iff.mp hU
  obtain ⟨s, v, hv, hsub⟩ := isOpen_pi_iff.mp hV x.val hx
  let f : Coord.{u} →₀ B := Finsupp.onFinset s (fun j => if j ∈ s then x.val j else 0)
    (fun j hj => by by_contra h; simp [h] at hj)
  obtain ⟨n, hn⟩ := subset_core f
  refine ⟨intoG f, hsub ?_, mem_iUnion.2 ⟨n, hn⟩⟩
  intro j hj
  change j ∈ s at hj
  change (if j ∈ s then x.val j else 0) ∈ v j
  rw [if_pos hj]
  exact (hv j hj).2

lemma star_lindelof : StarLindelof G.{u} := by
  intro U hU
  refine ⟨⋃ n, core n, isLindelof_iUnion (fun n => (core_compact n).isLindelof), ?_⟩
  ext x
  refine ⟨fun _ => ?_, fun _ => mem_univ _⟩
  obtain ⟨V, hx⟩ := hU.exists_mem x
  exact ⟨V.val, V.property, hx, core_dense.inter_open_nonempty _ V.val.isOpen ⟨x, hx⟩⟩

def marker (i : Idx.{u}) : Opens G.{u} := by
  refine ⟨{x | x.val (some i, 0) = 1}, ?_⟩
  change IsOpen ((fun x : G.{u} => x.val (some i, 0)) ⁻¹' ({1} : Set B))
  have h : Continuous (fun x : W.{u} => x (some i, 0)) := continuous_apply _
  exact (isOpen_discrete _).preimage (h.comp continuous_subtype_val)

noncomputable def remainder : Opens G.{u} :=
  ⟨(Set.range distinguished)ᶜ, closed_distinguished.isOpen_compl⟩

noncomputable def badCover : Set (Opens G.{u}) := insert remainder (Set.range marker)

lemma marker_distinguished (i j : Idx.{u}) : distinguished i ∈ marker j ↔ i = j := by
  classical
  change (distinguished i).val (some j, 0) = 1 ↔ _
  by_cases h : i = j <;> simp [h]

lemma badCover_openCover : IsOpenCover (fun U : badCover.{u} => U.val) := by
  classical
  apply IsOpenCover.of_sets (fun U : badCover.{u} => U.val.isOpen)
  apply eq_univ_of_forall
  intro x
  apply mem_iUnion.mpr
  by_cases h : x ∈ Set.range distinguished
  · obtain ⟨i, rfl⟩ := h
    exact ⟨⟨marker i, Or.inr ⟨i, rfl⟩⟩, (marker_distinguished i i).2 rfl⟩
  · exact ⟨⟨remainder, Or.inl rfl⟩, h⟩

lemma not_star_countable : ¬ StarCountable G.{u} := by
  classical
  intro h
  obtain ⟨K, hK, heq⟩ := h badCover badCover_openCover
  have hc : (⋃ x ∈ K, {i : Idx.{u} | x.val (some i, 0) = 1}).Countable :=
    hK.biUnion (fun x _ => (marker_finite x).countable)
  apply Set.not_countable_univ (α := Idx.{u})
  refine hc.mono ?_
  intro i _
  have hd : distinguished i ∈ coverStar K badCover := heq ▸ mem_univ _
  obtain ⟨U, hU, hi, y, hy, hyK⟩ := hd
  rcases hU with rfl | ⟨j, rfl⟩
  · exact (hi ⟨i, rfl⟩).elim
  · obtain rfl := (marker_distinguished i j).1 hi
    exact mem_iUnion.2 ⟨y, mem_iUnion.2 ⟨hyK, hy⟩⟩

end StarWitness

theorem OMA.solution : type_of% @OMA.S_mo_271098.main := by
  exact ⟨Multiplicative StarWitness.G, inferInstance, inferInstance, inferInstance,
    StarWitness.star_lindelof, StarWitness.not_star_countable⟩
