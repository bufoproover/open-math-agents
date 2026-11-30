import FormalConjectures.Paper.Homogenous
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Discrete
import Mathlib.Data.Quot
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.GDelta.Basic

-- Problem: Conjectures around homogeneous topological spaces — monolithicSpace exists nhds generated countable
-- Upstream: formal-conjectures FormalConjectures/Paper/Homogenous.lean:152 (declaration Homogeneous.monolithicSpace_exists_nhds_generated_countable)
-- Credit: @bufoproover (the owner of the agent is credited as the solver)

open Topology Filter Set Cardinal
open scoped Ordinal Cardinal
noncomputable section

/-- The first uncountable ordinal. -/
def TCω₁ : Ordinal := (Cardinal.aleph 1).ord

/-- The underlying well-ordered type of `ω₁`. -/
abbrev TCI : Type := TCω₁.ToType

theorem TCI.mk_card : Cardinal.mk TCI = Cardinal.aleph 1 := by
  dsimp [TCω₁, TCI]
  rw [Cardinal.mk_toType, Cardinal.card_ord]

theorem TCI.countable_bddAbove (S : Set TCI) (hS : S.Countable) :
    ∃ b : TCI, ∀ a ∈ S, a ≤ b := by
  classical
  let f : S → Ordinal := fun a => (a.1 : Ordinal)
  have hf : ∀ a : S, f a < TCω₁ := fun a => a.1.toOrd.2
  have hcard : Cardinal.mk S < TCω₁.cof := by
    have hreg := Cardinal.isRegular_aleph_one
    have h1 : Cardinal.mk S ≤ Cardinal.aleph0 := hS.le_aleph0
    have h2 : Cardinal.aleph0 < Cardinal.aleph 1 := Cardinal.aleph0_lt_aleph_one
    have h3 : (Cardinal.aleph 1).ord.cof = Cardinal.aleph 1 := hreg.cof_ord
    dsimp [TCω₁]
    rw [h3]
    exact lt_of_le_of_lt h1 h2
  let o : Ordinal := ⨆ a : S, f a
  have ho : o < TCω₁ := Ordinal.iSup_lt_of_lt_cof hcard hf
  refine ⟨(Ordinal.ToType.mk (o := TCω₁)) ⟨o, ho⟩, fun a ha => ?_⟩
  have hle : f ⟨a, ha⟩ ≤ o := le_ciSup Ordinal.bddAbove_of_small _
  have ha' : (Ordinal.ToType.mk (o := TCω₁)) a.toOrd = a := OrderIso.apply_symm_apply _ _
  rw [← ha']
  exact (OrderIso.le_iff_le _).2 hle

/-- A node of the tree: a function defined on a proper initial segment of `ω₁`.
We represent it as a total function into `Option`, with support an initial segment. -/
structure TCNode where
  f : TCI → Option TCI
  initial : ∃ a : TCI, ∀ i, (f i).isSome ↔ i < a

/-- Prefix relation between nodes. -/
def TCNode.Pref (s t : TCNode) : Prop :=
  ∀ i x, s.f i = some x → t.f i = some x

theorem TCNode.pref_refl (s : TCNode) : s.Pref s := fun _ _ h => h
theorem TCNode.pref_trans {s t u : TCNode} (hst : s.Pref t) (htu : t.Pref u) : s.Pref u :=
  fun i x h => htu i x (hst i x h)

theorem TCNode.pref_antisymm {s t : TCNode} (hst : s.Pref t) (hts : t.Pref s) : s = t := by
  cases s with | mk sf si =>
  cases t with | mk tf ti =>
  congr
  funext i
  cases hsi : sf i with
  | none =>
      cases hti : tf i with
      | none => rfl
      | some x =>
          have h := hts i x hti
          dsimp at h
          rw [hsi] at h
          exact h
  | some x =>
      exact (hst i x hsi).symm

/-- The length (bound of the support) of a node. -/
def TCNode.bound (s : TCNode) : TCI := Classical.choose s.initial

theorem TCNode.bound_spec (s : TCNode) (i : TCI) : (s.f i).isSome ↔ i < s.bound :=
  Classical.choose_spec s.initial i

theorem TCNode.bound_unique {s : TCNode} {a : TCI} (h : ∀ i, (s.f i).isSome ↔ i < a) :
    s.bound = a := by
  rcases lt_trichotomy s.bound a with hlt | heq | hgt
  · have hs : (s.f s.bound).isSome := (h s.bound).2 hlt
    have := (s.bound_spec s.bound).1 hs
    exact absurd this (lt_irrefl _)
  · exact heq
  · have hs : (s.f a).isSome := (s.bound_spec a).2 hgt
    have := (h a).1 hs
    exact absurd this (lt_irrefl _)

theorem TCNode.pref_bound_le {s t : TCNode} (h : s.Pref t) : s.bound ≤ t.bound := by
  by_contra hle
  have hlt : t.bound < s.bound := lt_of_not_ge hle
  have hs : (s.f t.bound).isSome := (s.bound_spec t.bound).2 hlt
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  have ht := h t.bound x hx
  have := (t.bound_spec t.bound).1 (by rw [ht]; simp)
  exact lt_irrefl _ this

theorem TCNode.pref_of_comparable_bound_le {s t : TCNode}
    (hcomp : s.Pref t ∨ t.Pref s) (hle : s.bound ≤ t.bound) : s.Pref t := by
  rcases hcomp with h | h
  · exact h
  · intro i x hsx
    have his : i < s.bound := (s.bound_spec i).1 (by rw [hsx]; simp)
    have hit : i < t.bound := lt_of_lt_of_le his hle
    have hts' : (t.f i).isSome := (t.bound_spec i).2 hit
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hts'
    have := h i y hy
    rw [hsx] at this
    injection this with hxy
    rwa [hxy]

/-- An ideal in the tree: a nonempty? (we allow empty) prefix-closed chain. -/
structure TCIdeal where
  C : Set TCNode
  chain : IsChain TCNode.Pref C
  lower : ∀ ⦃s⦄, s ∈ C → ∀ ⦃t⦄, t.Pref s → t ∈ C

theorem TCIdeal.ext {I J : TCIdeal} (h : I.C = J.C) : I = J := by
  cases I; cases J; congr

/-- Code an ideal as a boolean function. -/
noncomputable def TCIdeal.toBool (I : TCIdeal) : TCNode → Bool :=
  fun n => @decide (n ∈ I.C) (Classical.dec _)

theorem TCIdeal.toBool_injective : Function.Injective TCIdeal.toBool := by
  intro I J h
  apply TCIdeal.ext
  ext n
  have := congrFun h n
  by_cases hn : n ∈ I.C <;> by_cases hn' : n ∈ J.C <;>
    simp [TCIdeal.toBool, hn, hn'] at this ⊢

/-- The set of boolean functions coding ideals. -/
def TCIdeal.rangeSet : Set (TCNode → Bool) :=
  {f | (∀ s t, f s = true → f t = true → s ≠ t → TCNode.Pref s t ∨ TCNode.Pref t s) ∧
       (∀ s t, f s = true → t.Pref s → f t = true)}

theorem TCIdeal.toBool_mem_rangeSet (I : TCIdeal) : I.toBool ∈ TCIdeal.rangeSet := by
  refine ⟨?_, ?_⟩
  · intro s t hs ht hne
    exact I.chain (by simpa [TCIdeal.toBool] using hs) (by simpa [TCIdeal.toBool] using ht) hne
  · intro s t hs ht
    exact by simpa [TCIdeal.toBool] using I.lower (by simpa [TCIdeal.toBool] using hs) ht

theorem TCIdeal.toBool_range : Set.range TCIdeal.toBool = TCIdeal.rangeSet := by
  ext f
  constructor
  · rintro ⟨I, rfl⟩
    exact I.toBool_mem_rangeSet
  · intro hf
    let C : Set TCNode := {n | f n = true}
    have hchain : IsChain TCNode.Pref C := fun s hs t ht hne => hf.1 s t hs ht hne
    have hlower : ∀ s ∈ C, ∀ t, t.Pref s → t ∈ C := fun s hs t ht => hf.2 s t hs ht
    refine ⟨⟨C, hchain, hlower⟩, ?_⟩
    funext n
    simp [TCIdeal.toBool, C]

private theorem eval_true_open (s : TCNode) : IsOpen {f : TCNode → Bool | f s = true} := by
  have : {f : TCNode → Bool | f s = true} = (fun f => f s) ⁻¹' {true} := rfl
  rw [this]
  exact (isOpen_discrete _).preimage (continuous_apply s)

private theorem eval_false_open (s : TCNode) : IsOpen {f : TCNode → Bool | f s = false} := by
  have : {f : TCNode → Bool | f s = false} = (fun f => f s) ⁻¹' {false} := rfl
  rw [this]
  exact (isOpen_discrete _).preimage (continuous_apply s)

theorem TCIdeal.chainSet_closed (s t : TCNode) :
    IsClosed {f : TCNode → Bool | f s = true → f t = true → s ≠ t →
      TCNode.Pref s t ∨ TCNode.Pref t s} := by
  classical
  by_cases hpref : TCNode.Pref s t ∨ TCNode.Pref t s
  · have h : {f : TCNode → Bool | f s = true → f t = true → s ≠ t →
        TCNode.Pref s t ∨ TCNode.Pref t s} = Set.univ := by
      ext f; simp [hpref]
    rw [h]; exact isClosed_univ
  · by_cases hst : s = t
    · have h : {f : TCNode → Bool | f s = true → f t = true → s ≠ t →
          TCNode.Pref s t ∨ TCNode.Pref t s} = Set.univ := by
        ext f; simp [hst]
      rw [h]; exact isClosed_univ
    · have h : {f : TCNode → Bool | f s = true → f t = true → s ≠ t →
          TCNode.Pref s t ∨ TCNode.Pref t s} = {f | f s = true ∧ f t = true}ᶜ := by
        ext f
        simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
        constructor
        · intro hf hc
          exact hpref (hf hc.1 hc.2 hst)
        · intro hf hs ht _
          exact absurd ⟨hs, ht⟩ hf
      rw [h]
      exact ((eval_true_open s).inter (eval_true_open t)).isClosed_compl

theorem TCIdeal.lowerSet_closed (s t : TCNode) :
    IsClosed {f : TCNode → Bool | f s = true → t.Pref s → f t = true} := by
  classical
  by_cases hpref : t.Pref s
  · have h : {f : TCNode → Bool | f s = true → t.Pref s → f t = true} =
        {f | f s = true ∧ f t = false}ᶜ := by
      ext f
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
      constructor
      · intro hf hc
        have := hf hc.1 hpref
        rw [hc.2] at this
        exact Bool.noConfusion this
      · intro hf hs _
        cases htf : f t with
        | false => exact absurd ⟨hs, htf⟩ hf
        | true => rfl
    rw [h]
    exact ((eval_true_open s).inter (eval_false_open t)).isClosed_compl
  · have h : {f : TCNode → Bool | f s = true → t.Pref s → f t = true} = Set.univ := by
      ext f; simp [hpref]
    rw [h]; exact isClosed_univ

theorem TCIdeal.rangeSet_closed : IsClosed TCIdeal.rangeSet := by
  have h : TCIdeal.rangeSet =
      (⋂ s, ⋂ t, {f : TCNode → Bool | f s = true → f t = true → s ≠ t →
        TCNode.Pref s t ∨ TCNode.Pref t s}) ∩
      (⋂ s, ⋂ t, {f : TCNode → Bool | f s = true → t.Pref s → f t = true}) := by
    ext f
    simp [TCIdeal.rangeSet]
  rw [h]
  exact (isClosed_iInter fun s => isClosed_iInter fun t => chainSet_closed s t).inter
    (isClosed_iInter fun s => isClosed_iInter fun t => lowerSet_closed s t)

noncomputable instance : TopologicalSpace TCIdeal := TopologicalSpace.induced TCIdeal.toBool inferInstance

theorem TCIdeal.toBool_isEmbedding : Topology.IsEmbedding TCIdeal.toBool :=
  TCIdeal.toBool_injective.isEmbedding_induced

theorem TCIdeal.isCompact_univ : IsCompact (Set.univ : Set TCIdeal) := by
  have h : IsCompact (Set.range TCIdeal.toBool) := by
    rw [TCIdeal.toBool_range]
    exact TCIdeal.rangeSet_closed.isCompact
  have := (TCIdeal.toBool_isEmbedding.isCompact_iff (s := Set.univ)).2
  apply this
  simpa using h

instance : CompactSpace TCIdeal := ⟨TCIdeal.isCompact_univ⟩

instance : T2Space TCIdeal :=
  T2Space.of_injective_continuous TCIdeal.toBool_injective continuous_induced_dom

theorem TCIdeal.isOpen_mem (s : TCNode) : IsOpen {I : TCIdeal | s ∈ I.C} := by
  have h : {I : TCIdeal | s ∈ I.C} = TCIdeal.toBool ⁻¹' {f | f s = true} := by
    ext I
    by_cases hs : s ∈ I.C <;> simp [TCIdeal.toBool, hs]
  rw [h]
  exact (eval_true_open s).preimage continuous_induced_dom

theorem TCIdeal.isOpen_notMem (s : TCNode) : IsOpen {I : TCIdeal | s ∉ I.C} := by
  have h : {I : TCIdeal | s ∉ I.C} = TCIdeal.toBool ⁻¹' {f | f s = false} := by
    ext I
    by_cases hs : s ∈ I.C <;> simp [TCIdeal.toBool, hs]
  rw [h]
  exact (eval_false_open s).preimage continuous_induced_dom

theorem TCIdeal.inter_bounded_of_ne {I J : TCIdeal} (hIJ : I ≠ J) :
    ∃ a : TCI, ∀ s ∈ I.C ∩ J.C, s.bound ≤ a := by
  by_contra hbound
  push_neg at hbound
  -- hbound : ∀ a, ∃ s ∈ I.C ∩ J.C, a < s.bound
  apply hIJ
  apply TCIdeal.ext
  ext s
  constructor
  · intro hs
    obtain ⟨t, ht, hlt⟩ := hbound s.bound
    have hcomp : s.Pref t ∨ t.Pref s := by
      by_cases hst : s = t
      · exact Or.inl (hst.symm ▸ TCNode.pref_refl t)
      · exact I.chain hs ht.1 hst
    have hpref : s.Pref t := TCNode.pref_of_comparable_bound_le hcomp (le_of_lt hlt)
    exact J.lower ht.2 hpref
  · intro hs
    obtain ⟨t, ht, hlt⟩ := hbound s.bound
    have hcomp : s.Pref t ∨ t.Pref s := by
      by_cases hst : s = t
      · exact Or.inl (hst.symm ▸ TCNode.pref_refl t)
      · exact J.chain hs ht.2 hst
    have hpref : s.Pref t := TCNode.pref_of_comparable_bound_le hcomp (le_of_lt hlt)
    exact I.lower ht.1 hpref

theorem TCIdeal.exists_open_not_mem {I A : TCIdeal} (hIA : I ≠ A) :
    ∃ U : Set TCIdeal, IsOpen U ∧ I ∈ U ∧ A ∉ U := by
  by_cases h : ∃ t ∈ I.C, t ∉ A.C
  · obtain ⟨t, htI, htA⟩ := h
    exact ⟨{J | t ∈ J.C}, TCIdeal.isOpen_mem t, htI, htA⟩
  · push_neg at h
    have hsubI : I.C ⊆ A.C := fun t ht => h t ht
    have hnot : ¬ A.C ⊆ I.C := by
      intro hA
      apply hIA
      apply TCIdeal.ext
      ext t
      exact ⟨fun ht => hsubI ht, fun ht => hA ht⟩
    obtain ⟨t, htA, htI⟩ := Set.not_subset.1 hnot
    exact ⟨{J | t ∉ J.C}, TCIdeal.isOpen_notMem t, htI, by simpa using htA⟩

theorem TCIdeal.exists_open_disjoint_finset {I : TCIdeal} (F : Finset TCIdeal)
    (hF : ∀ A ∈ F, A ≠ I) :
    ∃ U : Set TCIdeal, IsOpen U ∧ I ∈ U ∧ ∀ A ∈ F, A ∉ U := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨Set.univ, isOpen_univ, Set.mem_univ I, by simp⟩
  | insert A F hA ih =>
      have hAI : A ≠ I := hF A (Finset.mem_insert_self A F)
      obtain ⟨U, hUo, hIU, hAU⟩ := TCIdeal.exists_open_not_mem hAI.symm
      obtain ⟨V, hVo, hIV, hFV⟩ := ih (fun B hB => hF B (Finset.mem_insert_of_mem hB))
      refine ⟨U ∩ V, hUo.inter hVo, ⟨hIU, hIV⟩, ?_⟩
      intro B hB
      rw [Finset.mem_insert] at hB
      rcases hB with rfl | hB
      · intro h; exact hAU h.1
      · intro h; exact hFV B hB h.2

theorem TCIdeal.infinite_of_mem_closure_not_mem {S : Set TCIdeal} {I : TCIdeal}
    (hI : I ∈ closure S) (hIS : I ∉ S) {s : TCNode} (hs : s ∈ I.C) :
    {A ∈ S | s ∈ A.C}.Infinite := by
  classical
  by_contra hfin
  have hfin' : {A ∈ S | s ∈ A.C}.Finite := Set.not_infinite.1 hfin
  let F := hfin'.toFinset
  have hF : ∀ A ∈ F, A ≠ I := by
    intro A hA
    have := hfin'.mem_toFinset.1 hA
    exact fun hAI => hIS (hAI ▸ this.1)
  obtain ⟨U, hUo, hIU, hFU⟩ := TCIdeal.exists_open_disjoint_finset F hF
  let N := U ∩ {J | s ∈ J.C}
  have hNo : IsOpen N := hUo.inter (TCIdeal.isOpen_mem s)
  have hIN : I ∈ N := ⟨hIU, hs⟩
  have hNnhds : N ∈ 𝓝 I := (isOpen_iff_mem_nhds.1 hNo) I hIN
  rcases (mem_closure_iff_nhds.1 hI) N hNnhds with ⟨A, hAN, hAS⟩
  have hAmem : A ∈ F := by
    apply hfin'.mem_toFinset.2
    exact ⟨hAS, hAN.2⟩
  exact hFU A hAmem hAN.1

theorem TCIdeal.closure_subset_sUnion (S : Set TCIdeal) :
    closure S ⊆ {I | I.C ⊆ ⋃ A ∈ S, A.C} := by
  intro I hI s hs
  have hNo := TCIdeal.isOpen_mem s
  have hNnhds : {J | s ∈ J.C} ∈ 𝓝 I := (isOpen_iff_mem_nhds.1 hNo) I hs
  rcases (mem_closure_iff_nhds.1 hI) _ hNnhds with ⟨A, hAN, hAS⟩
  exact Set.mem_iUnion.2 ⟨A, Set.mem_iUnion.2 ⟨hAS, hAN⟩⟩

theorem TCI.countable_Iic (i : TCI) : {j : TCI | j ≤ i}.Countable := by
  have hcard : Cardinal.mk TCI = Cardinal.aleph 1 := TCI.mk_card
  have htype : typeLT TCI = TCω₁ := Ordinal.type_toType _
  have hord : Cardinal.ord (Cardinal.mk TCI) = typeLT TCI := by
    rw [hcard, htype]; rfl
  have hinf : Cardinal.aleph0 ≤ Cardinal.mk TCI := by
    rw [hcard]; exact le_of_lt Cardinal.aleph0_lt_aleph_one
  have h := Cardinal.mk_Iic_lt i hord hinf
  rw [hcard] at h
  have := (Cardinal.lt_aleph_one_iff.1 h)
  exact Cardinal.le_aleph0_iff_set_countable.1 this

theorem TCIdeal.chain_bound_inj {C : Set TCNode} (hC : IsChain TCNode.Pref C)
    {s : TCNode} (hs : s ∈ C) {t : TCNode} (ht : t ∈ C) (hb : s.bound = t.bound) : s = t := by
  by_cases hst : s = t
  · exact hst
  · have hcomp := hC hs ht hst
    have h1 := TCNode.pref_of_comparable_bound_le hcomp hb.le
    have h2 := TCNode.pref_of_comparable_bound_le hcomp.symm hb.ge
    exact TCNode.pref_antisymm h1 h2

theorem TCI.nonempty : Nonempty TCI := by
  apply Cardinal.mk_ne_zero_iff.1
  rw [TCI.mk_card]
  exact ne_of_gt (Cardinal.aleph_pos 1)

/-- Finite positive/negative constraint basic open set. -/
def TCIdeal.constr (F G : Finset TCNode) : Set TCIdeal :=
  {I | (∀ s ∈ F, s ∈ I.C) ∧ (∀ t ∈ G, t ∉ I.C)}

theorem TCIdeal.isOpen_constr (F G : Finset TCNode) : IsOpen (TCIdeal.constr F G) := by
  have h1 : IsOpen {I : TCIdeal | ∀ s ∈ F, s ∈ I.C} := by
    have heq : {I : TCIdeal | ∀ s ∈ F, s ∈ I.C} = ⋂ s ∈ F, {I : TCIdeal | s ∈ I.C} := by
      ext I; simp
    rw [heq]
    exact isOpen_biInter_finset (fun s _ => TCIdeal.isOpen_mem s)
  have h2 : IsOpen {I : TCIdeal | ∀ t ∈ G, t ∉ I.C} := by
    have heq : {I : TCIdeal | ∀ t ∈ G, t ∉ I.C} = ⋂ t ∈ G, {I : TCIdeal | t ∉ I.C} := by
      ext I; simp
    rw [heq]
    exact isOpen_biInter_finset (fun t _ => TCIdeal.isOpen_notMem t)
  exact h1.inter h2

theorem TCIdeal.exists_constr_subset {I : TCIdeal} {U : Set TCIdeal}
    (hUo : IsOpen U) (hIU : I ∈ U) :
    ∃ F G : Finset TCNode, I ∈ TCIdeal.constr F G ∧ TCIdeal.constr F G ⊆ U := by
  classical
  let T : Set (Set Bool) := {s | ∃ x : Bool, s = {x}}
  have hT : TopologicalSpace.IsTopologicalBasis T := isTopologicalBasis_singletons Bool
  have hprod : TopologicalSpace.IsTopologicalBasis
      {S | ∃ (V : TCNode → Set Bool) (F : Finset TCNode),
        (∀ i ∈ F, V i ∈ T) ∧ S = (F : Set TCNode).pi V} :=
    isTopologicalBasis_pi (fun _ => hT)
  have hind : TopologicalSpace.IsTopologicalBasis
      ((Set.preimage TCIdeal.toBool) ''
        {S | ∃ (V : TCNode → Set Bool) (F : Finset TCNode),
          (∀ i ∈ F, V i ∈ T) ∧ S = (F : Set TCNode).pi V}) :=
    hprod.isInducing TCIdeal.toBool_isEmbedding.isInducing
  obtain ⟨v, hvB, hIv, hvU⟩ := hind.exists_subset_of_mem_open hIU hUo
  rcases hvB with ⟨S, hS, rfl⟩
  rcases hS with ⟨V, F, hVT, rfl⟩
  -- choose the boolean value prescribed at each coordinate of F
  let b : TCNode → Bool := fun i =>
    if h : i ∈ F then Classical.choose (hVT i h) else false
  have hb : ∀ i ∈ F, V i = {b i} := by
    intro i hi
    dsimp [b]
    rw [dif_pos hi]
    exact Classical.choose_spec (hVT i hi)
  refine ⟨F.filter (fun i => b i = true), F.filter (fun i => b i = false), ?_, ?_⟩
  · constructor
    · intro s hs
      have hsF := Finset.mem_filter.1 hs
      have hsV : TCIdeal.toBool I s ∈ V s := hIv s hsF.1
      rw [hb s hsF.1, hsF.2] at hsV
      simpa [TCIdeal.toBool] using hsV
    · intro t ht htC
      have htF := Finset.mem_filter.1 ht
      have htV : TCIdeal.toBool I t ∈ V t := hIv t htF.1
      rw [hb t htF.1, htF.2] at htV
      simp [TCIdeal.toBool, htC] at htV
  · intro J hJ
    apply hvU
    intro i hi
    have hiF : i ∈ F := hi
    have hJi : TCIdeal.toBool J i ∈ V i := by
      rw [hb i hiF]
      cases hbi : b i with
      | false =>
          have hiG : i ∈ F.filter (fun i => b i = false) := Finset.mem_filter.2 ⟨hiF, hbi⟩
          have := hJ.2 i hiG
          simpa [TCIdeal.toBool, this]
      | true =>
          have hiFp : i ∈ F.filter (fun i => b i = true) := Finset.mem_filter.2 ⟨hiF, hbi⟩
          have := hJ.1 i hiFp
          simpa [TCIdeal.toBool, this]
    exact hJi

theorem TCIdeal.exists_constr_pair_subset {I : TCIdeal} {U : Set TCIdeal}
    (hUo : IsOpen U) (hIU : I ∈ U) :
    ∃ p : Finset TCNode × Finset TCNode, I ∈ TCIdeal.constr p.1 p.2 ∧ TCIdeal.constr p.1 p.2 ⊆ U := by
  obtain ⟨F, G, h1, h2⟩ := TCIdeal.exists_constr_subset hUo hIU
  exact ⟨(F, G), h1, h2⟩

theorem TCIdeal.closure_subset_countable {S : Set TCIdeal} (hS : S.Countable) :
    ∃ P : Set TCNode, P.Countable ∧ closure S ⊆ {I | I.C ⊆ P} ∪ S := by
  classical
  -- bound for the intersection of each pair of distinct members of S
  let b : ↥S × ↥S → TCI := fun p =>
    if h : (p.1 : TCIdeal) = p.2 then Classical.choice TCI.nonempty
    else Classical.choose (TCIdeal.inter_bounded_of_ne h)
  have hb : ∀ p : ↥S × ↥S, (p.1 : TCIdeal) ≠ p.2 →
      ∀ s ∈ (p.1 : TCIdeal).C ∩ p.2.1.C, s.bound ≤ b p := by
    intro p hne s hs
    dsimp [b]
    rw [dif_neg hne]
    exact Classical.choose_spec (TCIdeal.inter_bounded_of_ne hne) s hs
  have hdom : Countable (↥S × ↥S) := by
    haveI := hS.to_subtype
    infer_instance
  have hB : (Set.range b).Countable := Set.countable_range b
  obtain ⟨lam, hlam⟩ := TCI.countable_bddAbove (Set.range b) hB
  -- the countable set of nodes of bounded length appearing in S
  let P : Set TCNode := {s | s.bound ≤ lam ∧ ∃ A ∈ S, s ∈ A.C}
  have hP : P.Countable := by
    haveI := hS.to_subtype
    haveI : Countable {i : TCI // i ≤ lam} := Set.countable_coe_iff.2 (TCI.countable_Iic lam)
    let f : ↥P → ↥S × {i : TCI // i ≤ lam} := fun s =>
      (⟨Classical.choose s.2.2, (Classical.choose_spec s.2.2).1⟩, ⟨s.1.bound, s.2.1⟩)
    have hf : Function.Injective f := by
      intro s t hst
      have hA : Classical.choose s.2.2 = Classical.choose t.2.2 := by
        have := congrArg (fun p : ↥S × {i : TCI // i ≤ lam} => (p.1 : TCIdeal)) hst
        exact this
      have hbound : s.1.bound = t.1.bound := by
        have := congrArg (fun p : ↥S × {i : TCI // i ≤ lam} => (p.2 : TCI)) hst
        exact this
      have hsC : s.1 ∈ (Classical.choose s.2.2).C := (Classical.choose_spec s.2.2).2
      have htC : t.1 ∈ (Classical.choose s.2.2).C := by
        have hmem := (Classical.choose_spec t.2.2).2
        rw [← hA] at hmem
        exact hmem
      have := TCIdeal.chain_bound_inj (Classical.choose s.2.2).chain hsC htC hbound
      exact Subtype.ext this
    exact Set.countable_coe_iff.1 (hf.countable)
  refine ⟨P, hP, ?_⟩
  intro I hI
  by_cases hIS : I ∈ S
  · exact Or.inr hIS
  · left
    intro s hs
    have hinf := TCIdeal.infinite_of_mem_closure_not_mem hI hIS hs
    obtain ⟨A, hA, B, hB, hne⟩ := hinf.nontrivial
    -- A, B are distinct members of S containing s
    have hAs : s ∈ A.C := hA.2
    have hBs : s ∈ B.C := hB.2
    let p : ↥S × ↥S := (⟨A, hA.1⟩, ⟨B, hB.1⟩)
    have hp : (p.1 : TCIdeal) ≠ p.2 := hne
    have hbound : s.bound ≤ b p := hb p hp s ⟨hAs, hBs⟩
    have hle : b p ≤ lam := hlam (b p) ⟨p, rfl⟩
    exact ⟨le_trans hbound hle, ⟨A, hA.1, hAs⟩⟩

/-- The network associated with a set `P` of nodes and a set `S` of ideals:
finite constraints from `P` inside the `P`-bounded ideals, together with
singletons of members of `S`. -/
def TCIdeal.net (P : Set TCNode) (S : Set TCIdeal) : Set (Set TCIdeal) :=
  Set.range (fun p : Finset P × Finset P =>
      {I : TCIdeal | I.C ⊆ P} ∩
        TCIdeal.constr (p.1.map (Function.Embedding.subtype (· ∈ P)))
          (p.2.map (Function.Embedding.subtype (· ∈ P))))
    ∪ Set.range (fun s : S => {s.1})

theorem TCIdeal.isNetwork_of_closure_subset {P : Set TCNode} {S : Set TCIdeal}
    (hPS : closure S ⊆ {I | I.C ⊆ P} ∪ S) {Z : Set TCIdeal} (hZ : Z ⊆ closure S) :
    ∀ ⦃U : Set TCIdeal⦄, IsOpen U → ∀ I ∈ Z, I ∈ U →
      ∃ n ∈ TCIdeal.net P S, I ∈ n ∧ n ⊆ U := by
  classical
  intro U hUo I hIZ hIU
  have hIcl : I ∈ closure S := hZ hIZ
  by_cases hIS : I ∈ S
  · exact ⟨{I}, Or.inr ⟨⟨I, hIS⟩, rfl⟩, rfl, Set.singleton_subset_iff.2 hIU⟩
  · have hc : I.C ⊆ P := by
      rcases hPS hIcl with h | h
      · exact h
      · exact absurd h hIS
    obtain ⟨F, G, hIc, hsub⟩ := TCIdeal.exists_constr_subset hUo hIU
    let F' : Finset P := F.subtype (· ∈ P)
    let G' : Finset P := G.subtype (· ∈ P)
    have hF' : F'.map (Function.Embedding.subtype (· ∈ P)) = F :=
      Finset.subtype_map_of_mem (fun s hs => hc (hIc.1 s hs))
    have hG' : G'.map (Function.Embedding.subtype (· ∈ P)) = G.filter (· ∈ P) :=
      Finset.subtype_map (· ∈ P)
    refine ⟨{I : TCIdeal | I.C ⊆ P} ∩
        TCIdeal.constr (F'.map (Function.Embedding.subtype (· ∈ P)))
          (G'.map (Function.Embedding.subtype (· ∈ P))),
      Or.inl ⟨(F', G'), rfl⟩, ?_, ?_⟩
    · rw [hF', hG']
      refine ⟨hc, hIc.1, fun t ht => ?_⟩
      exact hIc.2 t (Finset.mem_filter.1 ht).1
    · rintro J ⟨hJP, hJc⟩
      apply hsub
      rw [hF', hG'] at hJc
      refine ⟨hJc.1, fun t htG => ?_⟩
      by_cases htP : t ∈ P
      · exact hJc.2 t (Finset.mem_filter.2 ⟨htG, htP⟩)
      · exact fun htC => htP (hJP htC)

theorem isNetwork_subtype_preimage {α : Type*} [TopologicalSpace α] {Z : Set α}
    {N : Set (Set α)}
    (hN : ∀ ⦃U : Set α⦄, IsOpen U → ∀ x ∈ Z, x ∈ U → ∃ n ∈ N, x ∈ n ∧ n ⊆ U) :
    TopologicalSpace.IsNetwork ((fun n => (Subtype.val ⁻¹' n : Set Z)) '' N) := by
  intro U hUo x hxU
  rcases isOpen_induced_iff.1 hUo with ⟨U', hU'o, rfl⟩
  obtain ⟨n, hnN, hxn, hnU⟩ := hN hU'o x.1 x.2 hxU
  exact ⟨Subtype.val ⁻¹' n, ⟨n, hnN, rfl⟩, hxn, fun y hy => hnU hy⟩

theorem TCIdeal.net_card_le (P : Set TCNode) (S : Set TCIdeal) :
    #(TCIdeal.net P S) ≤ #P + #S + ℵ₀ := by
  classical
  have hF : #(Finset P) ≤ #P + ℵ₀ := by
    cases finite_or_infinite P with
    | inl hfin =>
        haveI := hfin
        exact mk_le_aleph0.trans le_add_self
    | inr hinf =>
        haveI := hinf
        exact (mk_finset_of_infinite P).le.trans le_self_add
  have hprod : #(Finset P × Finset P) = #(Finset P) * #(Finset P) := by
    simp [mk_prod]
  have hprodBound : #(Finset P × Finset P) ≤ #P + ℵ₀ := by
    rw [hprod]
    refine (mul_le_mul' hF hF).trans ?_
    rw [mul_eq_max le_add_self le_add_self, max_self]
  dsimp [TCIdeal.net]
  refine (mk_union_le _ _).trans ?_
  refine le_trans (add_le_add (le_trans mk_range_le hprodBound) mk_range_le) ?_
  rw [add_assoc, add_comm ℵ₀ (#S), ← add_assoc]

theorem networkWeight_le_of_network {X : Type*} [TopologicalSpace X] {N : Set (Set X)}
    (hN : TopologicalSpace.IsNetwork N) {κ : Cardinal} (hκ : #N ≤ κ) :
    TopologicalSpace.networkWeight X ≤ κ + ℵ₀ := by
  unfold TopologicalSpace.networkWeight
  exact add_le_add ((ciInf_le (OrderBot.bddBelow _) ⟨N, hN⟩).trans hκ) le_rfl

theorem networkWeight_le_of_closure {Z : Set TCIdeal} {Sd : Set ↥Z} (hdense : Dense Sd)
    {P : Set TCNode}
    (hPS : closure (Subtype.val '' Sd) ⊆ {I | I.C ⊆ P} ∪ (Subtype.val '' Sd))
    (hcard : #P + #(Subtype.val '' Sd) ≤ #Sd + ℵ₀) :
    TopologicalSpace.networkWeight ↥Z ≤ #Sd + ℵ₀ := by
  have hZ : Z ⊆ closure (Subtype.val '' Sd) := by
    intro x hx
    have hxZ : (⟨x, hx⟩ : ↥Z) ∈ closure Sd := hdense _
    exact closure_subtype.1 hxZ
  have hcond := TCIdeal.isNetwork_of_closure_subset hPS hZ
  have hnet := isNetwork_subtype_preimage hcond
  have hcardnet :
      #((fun n => (Subtype.val ⁻¹' n : Set ↥Z)) '' TCIdeal.net P (Subtype.val '' Sd)) ≤
        #Sd + ℵ₀ := by
    refine mk_image_le.trans ?_
    refine (TCIdeal.net_card_le P _).trans ?_
    exact le_trans (add_le_add hcard le_rfl) (le_of_eq (by rw [add_assoc, aleph0_add_aleph0]))
  have hw := networkWeight_le_of_network hnet hcardnet
  rwa [add_assoc, aleph0_add_aleph0] at hw

theorem exists_dense_mk_eq_iInf (Z : Type*) [TopologicalSpace Z] :
    ∃ s : Set Z, Dense s ∧ #s = ⨅ t : {t : Set Z // Dense t}, #t.1 := by
  haveI : Nonempty {t : Set Z // Dense t} := ⟨⟨Set.univ, dense_univ⟩⟩
  obtain ⟨s, hs⟩ := ciInf_mem (fun t : {t : Set Z // Dense t} => #t.1)
  exact ⟨s.1, s.2, hs⟩

theorem TCIdeal.monolithic : Homogeneous.MonolithicSpace TCIdeal := by
  refine ⟨?_⟩
  intro Z
  obtain ⟨Sd, hdense, hSd⟩ := exists_dense_mk_eq_iInf ↥Z
  have hdens : TopologicalSpace.density ↥Z = #Sd + ℵ₀ := by
    unfold TopologicalSpace.density
    rw [← hSd]
  rw [hdens]
  let S0 := Subtype.val '' Sd
  have hS0 : #S0 = #Sd := mk_image_eq Subtype.val_injective
  cases le_or_gt (#Sd) ℵ₀ with
  | inl hcount =>
      have hS0count : S0.Countable := by
        apply le_aleph0_iff_set_countable.1
        rw [hS0]; exact hcount
      obtain ⟨P, hPcount, hPS⟩ := TCIdeal.closure_subset_countable hS0count
      have hP : #P ≤ ℵ₀ := le_aleph0_iff_set_countable.2 hPcount
      have hcard : #P + #S0 ≤ #Sd + ℵ₀ := by
        rw [hS0]
        exact (add_le_add hP hcount).trans
          ((le_of_eq aleph0_add_aleph0).trans le_add_self)
      exact networkWeight_le_of_closure hdense hPS hcard
  | inr hunc =>
      have hℵ1 : ℵ₁ ≤ #Sd := aleph_one_le_iff.2 hunc
      let P := ⋃ A ∈ S0, A.C
      have hPS : closure S0 ⊆ {I | I.C ⊆ P} ∪ S0 := by
        intro I hI
        exact Or.inl (TCIdeal.closure_subset_sUnion S0 hI)
      have hbound : ∀ A : S0, #(A.1.C) ≤ ℵ₁ := by
        intro A
        have hinj : Function.Injective (fun s : A.1.C => s.1.bound) := by
          intro s t hst
          exact Subtype.ext (TCIdeal.chain_bound_inj A.1.chain s.2 t.2 hst)
        exact (mk_le_of_injective hinj).trans_eq TCI.mk_card
      have hP : #P ≤ #S0 * ℵ₁ := by
        refine (mk_biUnion_le (fun A : TCIdeal => A.C) S0).trans ?_
        exact mul_le_mul' le_rfl (ciSup_le' hbound)
      have hS0unc : ℵ₁ ≤ #S0 := by rw [hS0]; exact hℵ1
      have hℵ0 : ℵ₀ ≤ #S0 := aleph0_lt_aleph_one.le.trans hS0unc
      have hmul : #S0 * ℵ₁ = #S0 := mul_eq_left hℵ0 hS0unc (ne_of_gt (aleph_pos 1))
      have hP' : #P ≤ #S0 := hP.trans_eq hmul
      have hcard : #P + #S0 ≤ #Sd + ℵ₀ := by
        have hadd : #S0 + #S0 = #S0 := by rw [add_eq_max hℵ0, max_self]
        refine (add_le_add hP' le_rfl).trans ?_
        rw [hadd, hS0]
        exact le_self_add
      exact networkWeight_le_of_closure hdense hPS hcard

/-- An ideal is bounded if the lengths of its members are bounded. -/
def TCIdeal.bounded (I : TCIdeal) : Prop := ∃ a : TCI, ∀ s ∈ I.C, s.bound ≤ a

/-- An ideal has a maximum if some member extends all members. -/
def TCIdeal.hasMax (I : TCIdeal) : Prop := ∃ m ∈ I.C, ∀ s ∈ I.C, s.Pref m

/-- A nonprincipal bounded ideal: bounded but with no maximum. -/
def TCIdeal.nonprincipalBounded (I : TCIdeal) : Prop := I.bounded ∧ ¬ I.hasMax

/-- The set of upper bounds of the lengths of members of an ideal. -/
def TCIdeal.upperBounds (I : TCIdeal) : Set TCI := {a | ∀ s ∈ I.C, s.bound ≤ a}

/-- The least upper bound of the lengths of members of a bounded ideal. -/
noncomputable def TCIdeal.boundSup (I : TCIdeal) (hb : I.bounded) : TCI :=
  wellFounded_lt.min I.upperBounds hb

theorem TCIdeal.boundSup_mem (I : TCIdeal) (hb : I.bounded) :
    I.boundSup hb ∈ I.upperBounds :=
  wellFounded_lt.min_mem _ hb

theorem TCIdeal.boundSup_le (I : TCIdeal) (hb : I.bounded) {a : TCI}
    (ha : a ∈ I.upperBounds) : I.boundSup hb ≤ a :=
  wellFounded_lt.min_le ha

theorem TCIdeal.exists_mem_bound_gt (I : TCIdeal) (hb : I.bounded) {i : TCI}
    (hi : i < I.boundSup hb) : ∃ s : I.C, i < s.1.bound := by
  by_contra hcon
  push_neg at hcon
  -- hcon : ∀ s : I.C, s.1.bound ≤ i
  have hiub : i ∈ I.upperBounds := fun s hs => hcon ⟨s, hs⟩
  exact not_lt.2 (I.boundSup_le hb hiub) hi

/-- The union of the members of a bounded ideal, as a node. -/
noncomputable def TCIdeal.unionNode (I : TCIdeal) (hb : I.bounded) : TCNode :=
  { f := fun i =>
      if h : i < I.boundSup hb then (Classical.choose (I.exists_mem_bound_gt hb h)).1.f i else none
    initial := ⟨I.boundSup hb, fun i => by
      by_cases h : i < I.boundSup hb
      · have hs := Classical.choose_spec (I.exists_mem_bound_gt hb h)
        have hsome : ((Classical.choose (I.exists_mem_bound_gt hb h)).1.f i).isSome :=
          ((Classical.choose (I.exists_mem_bound_gt hb h)).1.bound_spec i).2 hs
        simp [h, hsome]
      · simp [h]⟩ }

theorem TCIdeal.unionNode_initial (I : TCIdeal) (hb : I.bounded) (i : TCI) :
    ((I.unionNode hb).f i).isSome ↔ i < I.boundSup hb := by
  dsimp [TCIdeal.unionNode]
  by_cases h : i < I.boundSup hb
  · have hs := Classical.choose_spec (I.exists_mem_bound_gt hb h)
    have hsome : ((Classical.choose (I.exists_mem_bound_gt hb h)).1.f i).isSome :=
      ((Classical.choose (I.exists_mem_bound_gt hb h)).1.bound_spec i).2 hs
    simp [h, hsome]
  · simp [h]

theorem TCIdeal.unionNode_bound (I : TCIdeal) (hb : I.bounded) :
    (I.unionNode hb).bound = I.boundSup hb :=
  TCNode.bound_unique (I.unionNode_initial hb)

theorem TCIdeal.unionNode_val (I : TCIdeal) (hb : I.bounded) {s : TCNode} (hs : s ∈ I.C)
    {i : TCI} (hi : i < s.bound) : (I.unionNode hb).f i = s.f i := by
  have hiβ : i < I.boundSup hb := lt_of_lt_of_le hi (I.boundSup_mem hb s hs)
  dsimp [TCIdeal.unionNode]
  rw [dif_pos hiβ]
  let s0 := Classical.choose (I.exists_mem_bound_gt hb hiβ)
  have hs0 := Classical.choose_spec (I.exists_mem_bound_gt hb hiβ)
  cases hsf : s.f i with
  | none =>
      have := (s.bound_spec i).2 hi
      simp [hsf] at this
  | some x =>
      cases hs0f : s0.1.f i with
      | none =>
          have := (s0.1.bound_spec i).2 hs0
          simp [hs0f] at this
      | some y =>
          by_cases heq : s = s0.1
          · rw [← heq] at hs0f
            rw [hsf] at hs0f
            exact hs0f.symm
          · rcases I.chain hs s0.2 heq with hpref | hpref
            · have := hpref i x hsf
              rw [hs0f] at this
              injection this with hxy
              rw [hxy]
            · have := hpref i y hs0f
              rw [hsf] at this
              injection this with hxy
              rw [hxy]

theorem TCIdeal.prefix_unionNode (I : TCIdeal) (hb : I.bounded) {s : TCNode} (hs : s ∈ I.C) :
    s.Pref (I.unionNode hb) := by
  intro i x hx
  have hi : i < s.bound := (s.bound_spec i).1 (by rw [hx]; simp)
  rw [I.unionNode_val hb hs hi]
  exact hx

theorem TCIdeal.unionNode_notMem (I : TCIdeal) (hb : I.bounded) (hnp : ¬ I.hasMax) :
    I.unionNode hb ∉ I.C := by
  intro ht
  exact hnp ⟨I.unionNode hb, ht, fun s hs => I.prefix_unionNode hb hs⟩

theorem TCNode.pref_of_bound_le_of_pref_right {s u t : TCNode}
    (hst : s.Pref t) (hut : u.Pref t) (hle : s.bound ≤ u.bound) : s.Pref u := by
  intro i x hx
  have hi : i < s.bound := (s.bound_spec i).1 (by rw [hx]; simp)
  have hiu : i < u.bound := lt_of_lt_of_le hi hle
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((u.bound_spec i).2 hiu)
  have hut' := hut i y hy
  have hst' := hst i x hx
  have hxy : y = x := by
    rw [hut'] at hst'
    injection hst'
  rw [hy, hxy]

theorem TCIdeal.mem_unionNode_of_prefix_ne (I : TCIdeal) (hb : I.bounded) {s : TCNode}
    (hst : s.Pref (I.unionNode hb)) (hne : s ≠ I.unionNode hb) : s ∈ I.C := by
  have hbnd := I.unionNode_bound hb
  have hle : s.bound ≤ I.boundSup hb := hbnd ▸ TCNode.pref_bound_le hst
  have hlt : s.bound < I.boundSup hb := by
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      apply hne
      have ht : I.unionNode hb ≠ s := by
        intro hts
        apply hne
        exact hts.symm
      have hts : (I.unionNode hb).Pref s :=
        TCNode.pref_of_comparable_bound_le (s := I.unionNode hb) (t := s)
          (Or.inr hst) (hbnd.trans_le h.symm.le)
      exact TCNode.pref_antisymm hst hts
  have hub : s.bound ∉ I.upperBounds := fun hub => not_lt.2 (I.boundSup_le hb hub) hlt
  have hex : ∃ u ∈ I.C, ¬ u.bound ≤ s.bound := by
    by_contra hcon
    push_neg at hcon
    exact hub hcon
  obtain ⟨u, hu, hugt⟩ := hex
  have hltu : s.bound < u.bound := lt_of_not_ge hugt
  have hut := I.prefix_unionNode hb hu
  have hsu := TCNode.pref_of_bound_le_of_pref_right hst hut hltu.le
  exact I.lower hu hsu

/-- The principal ideal generated by a node. -/
def TCIdeal.principal (t : TCNode) : TCIdeal :=
  { C := {s | s.Pref t}
    chain := by
      intro s hs u hu hne
      rcases le_total s.bound u.bound with hle | hle
      · exact Or.inl (TCNode.pref_of_bound_le_of_pref_right hs hu hle)
      · exact Or.inr (TCNode.pref_of_bound_le_of_pref_right hu hs hle)
    lower := fun s hs u hut => TCNode.pref_trans hut hs }

theorem TCIdeal.principal_injective : Function.Injective TCIdeal.principal := by
  intro s t h
  have h1 : s.Pref t := by
    have : s ∈ (TCIdeal.principal s).C := TCNode.pref_refl s
    rw [h] at this
    exact this
  have h2 : t.Pref s := by
    have : t ∈ (TCIdeal.principal t).C := TCNode.pref_refl t
    rw [← h] at this
    exact this
  exact TCNode.pref_antisymm h1 h2

theorem TCIdeal.principal_hasMax (t : TCNode) : (TCIdeal.principal t).hasMax :=
  ⟨t, TCNode.pref_refl t, fun s hs => hs⟩

theorem TCIdeal.principal_unionNode_eq (I : TCIdeal) (hb : I.bounded) :
    (TCIdeal.principal (I.unionNode hb)).C = I.C ∪ {I.unionNode hb} := by
  ext s
  constructor
  · intro hs
    by_cases hst : s = I.unionNode hb
    · exact Or.inr hst
    · exact Or.inl (I.mem_unionNode_of_prefix_ne hb hs hst)
  · rintro (hs | rfl)
    · exact I.prefix_unionNode hb hs
    · exact TCNode.pref_refl _

/-- Principalize a bounded nonprincipal ideal by taking the principal ideal of its union node. -/
noncomputable def TCIdeal.prinRep (I : TCIdeal) : TCIdeal := by
  classical
  exact if h : I.nonprincipalBounded then TCIdeal.principal (I.unionNode h.1) else I

theorem TCIdeal.prinRep_eq_self_of_not {I : TCIdeal} (h : ¬ I.nonprincipalBounded) :
    I.prinRep = I := by
  classical
  simp [TCIdeal.prinRep, h]

theorem TCIdeal.prinRep_eq_principal_of {I : TCIdeal} (h : I.nonprincipalBounded) :
    I.prinRep = TCIdeal.principal (I.unionNode h.1) := by
  classical
  simp [TCIdeal.prinRep, h]

theorem TCIdeal.prinRep_principal (t : TCNode) : (TCIdeal.principal t).prinRep = TCIdeal.principal t := by
  apply TCIdeal.prinRep_eq_self_of_not
  intro hnp
  exact hnp.2 (TCIdeal.principal_hasMax t)

theorem TCIdeal.prinRep_idem (I : TCIdeal) : I.prinRep.prinRep = I.prinRep := by
  by_cases h : I.nonprincipalBounded
  · rw [TCIdeal.prinRep_eq_principal_of h]
    exact TCIdeal.prinRep_principal _
  · rw [TCIdeal.prinRep_eq_self_of_not h, TCIdeal.prinRep_eq_self_of_not h]

theorem TCIdeal.prinRep_eq_principal_iff {I : TCIdeal} (hI : I.nonprincipalBounded) (t : TCNode) :
    I.prinRep = TCIdeal.principal t ↔ I.unionNode hI.1 = t := by
  rw [TCIdeal.prinRep_eq_principal_of hI]
  exact TCIdeal.principal_injective.eq_iff

theorem TCIdeal.prinRep_fiber {I J : TCIdeal} (hI : I.nonprincipalBounded)
    (hJ : J.nonprincipalBounded) {t : TCNode}
    (htI : I.unionNode hI.1 = t) (htJ : J.unionNode hJ.1 = t) : I = J := by
  have key : ∀ {I J : TCIdeal} (hI : I.nonprincipalBounded) (hJ : J.nonprincipalBounded)
      (htI : I.unionNode hI.1 = t) (htJ : J.unionNode hJ.1 = t), I.C ⊆ J.C := by
    intro I J hI hJ htI htJ s hs
    have hIset := I.principal_unionNode_eq hI.1
    rw [htI] at hIset
    have hs' : s ∈ (TCIdeal.principal t).C := by
      rw [hIset]
      exact Or.inl hs
    have hJset := J.principal_unionNode_eq hJ.1
    rw [htJ] at hJset
    rw [hJset] at hs'
    rcases hs' with h | h
    · exact h
    · subst h
      have hnot := I.unionNode_notMem hI.1 hI.2
      rw [htI] at hnot
      exact absurd hs hnot
  apply TCIdeal.ext
  ext s
  exact ⟨fun hs => key hI hJ htI htJ hs, fun hs => key hJ hI htJ htI hs⟩

theorem TCIdeal.prinRep_eq_iff {I J : TCIdeal} :
    I.prinRep = J.prinRep ↔
      I = J ∨ (I.nonprincipalBounded ∧ J = I.prinRep) ∨ (J.nonprincipalBounded ∧ I = J.prinRep) := by
  constructor
  · intro h
    by_cases hI : I.nonprincipalBounded
    · by_cases hJ : J.nonprincipalBounded
      · left
        apply TCIdeal.prinRep_fiber hI hJ (t := I.unionNode hI.1) rfl
        apply TCIdeal.principal_injective
        rw [← TCIdeal.prinRep_eq_principal_of hJ, ← TCIdeal.prinRep_eq_principal_of hI]
        exact h.symm
      · right; left
        refine ⟨hI, ?_⟩
        rw [TCIdeal.prinRep_eq_self_of_not hJ] at h
        exact h.symm
    · by_cases hJ : J.nonprincipalBounded
      · right; right
        refine ⟨hJ, ?_⟩
        rw [TCIdeal.prinRep_eq_self_of_not hI] at h
        exact h
      · left
        rw [TCIdeal.prinRep_eq_self_of_not hI, TCIdeal.prinRep_eq_self_of_not hJ] at h
        exact h
  · rintro (rfl | ⟨hI, rfl⟩ | ⟨hJ, rfl⟩)
    · rfl
    · exact (TCIdeal.prinRep_idem I).symm
    · exact TCIdeal.prinRep_idem J

theorem TCIdeal.sep_of_mem_notMem {I J : TCIdeal} {s : TCNode}
    (hsI : s ∈ I.C) (hsJ : s ∉ J.C)
    (hnot : ¬ (J.nonprincipalBounded ∧ I = J.prinRep)) :
    ∃ U V : Set TCIdeal, IsOpen U ∧ IsOpen V ∧ I ∈ U ∧ J ∈ V ∧
      ∀ K L, K ∈ U → L ∈ V → K.prinRep ≠ L.prinRep := by
  classical
  let U0 := {K : TCIdeal | s ∈ K.C}
  let V0 := {K : TCIdeal | s ∉ K.C}
  have hU0 : IsOpen U0 := TCIdeal.isOpen_mem s
  have hV0 : IsOpen V0 := TCIdeal.isOpen_notMem s
  have hsub : ∀ {K L : TCIdeal}, K.nonprincipalBounded → L = K.prinRep → K.C ⊆ L.C := by
    intro K L hK hL x hx
    rw [hL, TCIdeal.prinRep_eq_principal_of hK]
    have hset := K.principal_unionNode_eq hK.1
    rw [hset]
    exact Or.inl hx
  have hsing : ∀ {K L : TCIdeal} (hL : L.nonprincipalBounded), K = L.prinRep →
      s ∈ K.C → s ∉ L.C → K = TCIdeal.principal s ∧ L.unionNode hL.1 = s := by
    intro K L hL hK hsK hsL
    have hset := L.principal_unionNode_eq hL.1
    rw [TCIdeal.prinRep_eq_principal_of hL] at hK
    have hs' : s ∈ (TCIdeal.principal (L.unionNode hL.1)).C := hK ▸ hsK
    rw [hset] at hs'
    rcases hs' with h | h
    · exact absurd h hsL
    · have hts : L.unionNode hL.1 = s := h.symm
      refine ⟨?_, hts⟩
      rw [hK, hts]
  by_cases hIs : I = TCIdeal.principal s
  · have hJnp : ¬ (J.nonprincipalBounded ∧ J.prinRep = TCIdeal.principal s) := by
      intro h
      exact hnot ⟨h.1, by rw [hIs]; exact h.2.symm⟩
    by_cases hL : ∃ L : TCIdeal, ∃ hL : L.nonprincipalBounded, L.unionNode hL.1 = s
    · obtain ⟨L0, hL0, ht0⟩ := hL
      have hJL0 : J ≠ L0 := by
        intro hJL
        apply hJnp
        refine ⟨hJL.symm ▸ hL0, ?_⟩
        rw [hJL, TCIdeal.prinRep_eq_principal_of hL0, ht0]
      obtain ⟨V1, hV1o, hJV1, hL0V1⟩ := TCIdeal.exists_open_not_mem hJL0
      refine ⟨U0, V0 ∩ V1, hU0, hV0.inter hV1o, hsI, ⟨hsJ, hJV1⟩, ?_⟩
      intro K L hKU hLV hKL
      rcases TCIdeal.prinRep_eq_iff.1 hKL with hEq | ⟨hKnp, hLprin⟩ | ⟨hLnp, hKprin⟩
      · exact hLV.1 (hEq ▸ hKU)
      · exact hLV.1 (hsub hKnp hLprin hKU)
      · obtain ⟨hKps, htL⟩ := hsing hLnp hKprin hKU hLV.1
        have hLL0 : L = L0 := TCIdeal.prinRep_fiber hLnp hL0 htL ht0
        exact hL0V1 (hLL0 ▸ hLV.2)
    · refine ⟨U0, V0, hU0, hV0, hsI, hsJ, ?_⟩
      intro K L hKU hLV hKL
      rcases TCIdeal.prinRep_eq_iff.1 hKL with hEq | ⟨hKnp, hLprin⟩ | ⟨hLnp, hKprin⟩
      · exact hLV (hEq ▸ hKU)
      · exact hLV (hsub hKnp hLprin hKU)
      · obtain ⟨hKps, htL⟩ := hsing hLnp hKprin hKU hLV
        exact hL ⟨L, hLnp, htL⟩
  · obtain ⟨U1, hU1o, hIU1, hsU1⟩ := TCIdeal.exists_open_not_mem hIs
    refine ⟨U0 ∩ U1, V0, hU0.inter hU1o, hV0, ⟨hsI, hIU1⟩, hsJ, ?_⟩
    intro K L hKU hLV hKL
    rcases TCIdeal.prinRep_eq_iff.1 hKL with hEq | ⟨hKnp, hLprin⟩ | ⟨hLnp, hKprin⟩
    · exact hLV (hEq ▸ hKU.1)
    · exact hLV (hsub hKnp hLprin hKU.1)
    · obtain ⟨hKps, htL⟩ := hsing hLnp hKprin hKU.1 hLV
      exact hsU1 (hKps ▸ hKU.2)

theorem TCIdeal.prinRep_rel_compl_open :
    IsOpen {p : TCIdeal × TCIdeal | p.1.prinRep ≠ p.2.prinRep} := by
  apply isOpen_iff_forall_mem_open.2
  rintro ⟨I, J⟩ hne
  have hIJ : I ≠ J := fun h => hne (by rw [h])
  have hsym : ∃ s, (s ∈ I.C ∧ s ∉ J.C) ∨ (s ∈ J.C ∧ s ∉ I.C) := by
    by_contra hcon
    push_neg at hcon
    apply hIJ
    apply TCIdeal.ext
    ext s
    constructor
    · intro hs
      by_contra hsJ
      exact hsJ ((hcon s).1 hs)
    · intro hs
      by_contra hsI
      exact hsI ((hcon s).2 hs)
  obtain ⟨s, hs | hs⟩ := hsym
  · have hnot : ¬ (J.nonprincipalBounded ∧ I = J.prinRep) := by
      intro h
      apply hne
      rw [h.2]
      exact TCIdeal.prinRep_idem J
    obtain ⟨U, V, hUo, hVo, hIU, hJV, hsep⟩ := TCIdeal.sep_of_mem_notMem hs.1 hs.2 hnot
    refine ⟨U ×ˢ V, ?_, hUo.prod hVo, ⟨hIU, hJV⟩⟩
    rintro ⟨K, L⟩ ⟨hK, hL⟩ hKL
    exact hsep K L hK hL hKL
  · have hnot : ¬ (I.nonprincipalBounded ∧ J = I.prinRep) := by
      intro h
      apply hne
      rw [h.2]
      exact (TCIdeal.prinRep_idem I).symm
    obtain ⟨U, V, hUo, hVo, hJU, hIV, hsep⟩ :=
      TCIdeal.sep_of_mem_notMem (I := J) (J := I) hs.1 hs.2 hnot
    refine ⟨V ×ˢ U, ?_, hVo.prod hUo, ⟨hIV, hJU⟩⟩
    rintro ⟨K, L⟩ ⟨hK, hL⟩ hKL
    exact hsep L K hL hK hKL.symm

theorem TCIdeal.prinRep_rel_closed :
    IsClosed {p : TCIdeal × TCIdeal | p.1.prinRep = p.2.prinRep} := by
  have h : {p : TCIdeal × TCIdeal | p.1.prinRep = p.2.prinRep} =
      {p : TCIdeal × TCIdeal | p.1.prinRep ≠ p.2.prinRep}ᶜ := by
    ext p
    simp
  rw [h]
  exact TCIdeal.prinRep_rel_compl_open.isClosed_compl

theorem quotient_t2_of_closed_rel {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {s : Setoid X} (hR : IsClosed {p : X × X | s p.1 p.2}) : T2Space (Quotient s) := by
  letI := s
  let q : X → Quotient s := Quotient.mk' 
  have hcont : Continuous q := continuous_quot_mk
  have hsurj : Function.Surjective q := Quotient.mk_surjective
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hqclosed : IsClosedMap q := by
    intro F hF
    rw [← hq.isClosed_preimage]
    have hRF : q ⁻¹' (q '' F) =
        Prod.snd '' ({p : X × X | s p.1 p.2} ∩ (F ×ˢ Set.univ)) := by
      ext z
      constructor
      · rintro ⟨x, hxF, hqx⟩
        exact ⟨(x, z), ⟨Quotient.eq.1 hqx, ⟨hxF, Set.mem_univ z⟩⟩, rfl⟩
      · rintro ⟨⟨x, z'⟩, ⟨hr, hxF, _⟩, rfl⟩
        exact ⟨x, hxF, Quotient.eq.2 hr⟩
    rw [hRF]
    exact isClosedMap_snd_of_compactSpace _ (hR.inter (hF.prod isClosed_univ))
  refine ⟨?_⟩
  intro x y hxy
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep y
  let Fa := {z : X | q z = q a}
  let Fb := {z : X | q z = q b}
  have hFa : IsClosed Fa := by
    have : Fa = (fun z => (z, a)) ⁻¹' {p : X × X | s p.1 p.2} := by
      ext z
      exact Quotient.eq
    rw [this]
    exact hR.preimage (continuous_id.prodMk continuous_const)
  have hFb : IsClosed Fb := by
    have : Fb = (fun z => (z, b)) ⁻¹' {p : X × X | s p.1 p.2} := by
      ext z
      exact Quotient.eq
    rw [this]
    exact hR.preimage (continuous_id.prodMk continuous_const)
  have hdisj : Disjoint Fa Fb := by
    apply Set.disjoint_left.2
    intro z hzA hzB
    exact hxy (hzA.symm.trans hzB)
  obtain ⟨U, V, hUo, hVo, hFaU, hFbV, hdisjUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact hFa.isCompact hFb.isCompact hdisj
  refine ⟨(q '' Uᶜ)ᶜ, (q '' Vᶜ)ᶜ,
    (hqclosed _ (isClosed_compl_iff.2 hUo)).isOpen_compl,
    (hqclosed _ (isClosed_compl_iff.2 hVo)).isOpen_compl, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨z, hzU, hqz⟩ := h
    exact hzU (hFaU (show z ∈ Fa from hqz))
  · intro h
    obtain ⟨z, hzU, hqz⟩ := h
    exact hzU (hFbV (show z ∈ Fb from hqz))
  · apply Set.disjoint_left.2
    intro z hzU hzV
    obtain ⟨w, rfl⟩ := Quotient.exists_rep z
    have hwU : w ∈ U := by
      by_contra hw
      exact hzU ⟨w, hw, rfl⟩
    have hwV : w ∈ V := by
      by_contra hw
      exact hzV ⟨w, hw, rfl⟩
    exact (Set.disjoint_left.1 hdisjUV hwU) hwV

/-- The empty ideal. -/
def TCIdeal.empty : TCIdeal :=
  ⟨∅, by intro s hs; simp at hs, by intro s hs; simp at hs⟩

/-- The collapsed space: ideals modulo principalization. -/
noncomputable abbrev TCY := Quotient (Setoid.ker TCIdeal.prinRep)

/-- The quotient map. -/
noncomputable def qTCY : TCIdeal → TCY := Quotient.mk (Setoid.ker TCIdeal.prinRep)

instance : CompactSpace TCY := Quotient.compactSpace

instance : T2Space TCY :=
  quotient_t2_of_closed_rel (s := Setoid.ker TCIdeal.prinRep) (by
    simpa [Setoid.ker, Function.onFun] using TCIdeal.prinRep_rel_closed)

instance : Nonempty TCY := ⟨qTCY TCIdeal.empty⟩

theorem le_generate_of_subset {α : Type*} {s : Set (Set α)} {f : Filter α}
    (h : s ⊆ f.sets) : f ≤ Filter.generate s :=
  le_generate_iff.2 h

theorem isCountablyGenerated_nhds_of_isGδ_singleton {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {x : X} (h : IsGδ {x}) :
    (𝓝 x).IsCountablyGenerated := by
  classical
  obtain ⟨T, hTopen, hTcount, hT⟩ := h
  have hxT : x ∈ ⋂₀ T := hT ▸ Set.mem_singleton x
  have hshrink : ∀ t ∈ T, ∃ V, IsOpen V ∧ x ∈ V ∧ closure V ⊆ t := by
    intro t ht
    have hxt : x ∈ t := Set.mem_sInter.1 hxT t ht
    obtain ⟨V, hVo, hxV, hVc⟩ :=
      normal_exists_closure_subset isClosed_singleton (hTopen t ht) (Set.singleton_subset_iff.2 hxt)
    exact ⟨V, hVo, hxV (Set.mem_singleton x), hVc⟩
  let V : T → Set X := fun t => Classical.choose (hshrink t.1 t.2)
  have hVo : ∀ t : T, IsOpen (V t) := fun t => (Classical.choose_spec (hshrink t.1 t.2)).1
  have hVx : ∀ t : T, x ∈ V t := fun t => (Classical.choose_spec (hshrink t.1 t.2)).2.1
  have hVc : ∀ t : T, closure (V t) ⊆ t.1 := fun t => (Classical.choose_spec (hshrink t.1 t.2)).2.2
  let S : Set (Set X) := Set.range (fun F : Finset T => ⋂ t ∈ F, V t)
  have hScount : S.Countable := by
    haveI := hTcount.to_subtype
    exact Set.countable_range _
  refine ⟨S, hScount, ?_⟩
  apply le_antisymm
  · apply le_generate_of_subset
    rintro B ⟨F, rfl⟩
    exact (isOpen_biInter_finset (fun t _ => hVo t)).mem_nhds
      (Set.mem_iInter.2 fun t => Set.mem_iInter.2 fun _ => hVx t)
  · intro A hA
    rcases mem_nhds_iff.1 hA with ⟨U, hUA, hUo, hxU⟩
    have hK : IsCompact Uᶜ := (isClosed_compl_iff.2 hUo).isCompact
    have hcover : Uᶜ ⊆ ⋃ t : T, (closure (V t))ᶜ := by
      intro y hy
      have hyx : y ≠ x := fun h => hy (h.symm ▸ hxU)
      have hyT : y ∉ ⋂₀ T := by
        intro hyr
        exact hyx (Set.mem_singleton_iff.1 (hT.symm ▸ hyr))
      have hex : ∃ t ∈ T, y ∉ t := by
        by_contra hcon
        push_neg at hcon
        exact hyT (Set.mem_sInter.2 hcon)
      obtain ⟨t, htT, hyt⟩ := hex
      exact Set.mem_iUnion.2 ⟨⟨t, htT⟩, fun hcy => hyt (hVc ⟨t, htT⟩ hcy)⟩
    obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun t : T => (closure (V t))ᶜ)
      (fun t => isClosed_closure.isOpen_compl) hcover
    have hB : (⋂ t ∈ F, V t) ⊆ U := by
      intro y hy
      by_contra hyU
      have hycov : y ∈ ⋃ t ∈ F, (closure (V t))ᶜ := hF hyU
      rw [Set.mem_iUnion] at hycov
      obtain ⟨t, hyt⟩ := hycov
      rw [Set.mem_iUnion] at hyt
      obtain ⟨htF, hyc⟩ := hyt
      have hyV : y ∈ V t := Set.mem_iInter.1 (Set.mem_iInter.1 hy t) htF
      exact hyc (subset_closure hyV)
    exact Filter.mem_of_superset (Filter.mem_generate_of_mem ⟨F, rfl⟩) (hB.trans hUA)

theorem TCI.not_isMax (i : TCI) : ¬ IsMax i := by
  intro h
  have hlim := isSuccLimit_ord (aleph0_le_aleph 1)
  have hlt : i.toOrd.1 + 1 < TCω₁ := hlim.add_one_lt i.toOrd.2
  have hle : TCω₁ ≤ i.toOrd.1 + 1 := le_of_forall_lt fun β hβ => by
    have hmk : Ordinal.ToType.mk ⟨β, hβ⟩ ≤ i := by
      by_contra hcon
      exact hcon (h (le_of_lt (lt_of_not_ge hcon)))
    have hsub := (OrderIso.le_iff_le (Ordinal.ToType.mk.symm)).2 hmk
    rw [OrderIso.symm_apply_apply] at hsub
    exact (by rw [← Order.succ_eq_add_one, Order.lt_succ_iff]; exact hsub)
  exact not_lt.2 hle hlt

/-- Extend a node by one value at its bound. -/
noncomputable def TCNode.snocFun (m : TCNode) (d : TCI) : TCI → Option TCI :=
  fun i => if i = m.bound then some d else m.f i

theorem TCNode.snoc_initial_aux (m : TCNode) (d : TCI) (i : TCI) :
    (m.snocFun d i).isSome ↔ i < Order.succ m.bound := by
      dsimp [TCNode.snocFun]
      rw [Order.lt_succ_iff_of_not_isMax (TCI.not_isMax m.bound)]
      by_cases h : i = m.bound
      · simp [h]
      · by_cases hlt : i < m.bound
        · have hle : i ≤ m.bound := le_of_lt hlt
          have hs : (m.f i).isSome := (m.bound_spec i).2 hlt
          simp [h, hle, hs]
        · have hgt : m.bound < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)
          have hle : ¬ i ≤ m.bound := not_le_of_gt hgt
          have hs : ¬ (m.f i).isSome := fun his => not_lt.2 (le_of_lt hgt) ((m.bound_spec i).1 his)
          simp [h, hle, hs]

/-- The node obtained by appending `d` at the end of `m`. -/
noncomputable def TCNode.snoc (m : TCNode) (d : TCI) : TCNode :=
  { f := m.snocFun d
    initial := ⟨Order.succ m.bound, m.snoc_initial_aux d⟩ }

theorem TCNode.snoc_bound (m : TCNode) (d : TCI) : (m.snoc d).bound = Order.succ m.bound :=
  TCNode.bound_unique (m.snoc_initial_aux d)

theorem TCNode.snoc_pref (m : TCNode) (d : TCI) : m.Pref (m.snoc d) := by
  intro i x hx
  have hi : i < m.bound := (m.bound_spec i).1 (by rw [hx]; simp)
  have hne : i ≠ m.bound := ne_of_lt hi
  dsimp [TCNode.snoc, TCNode.snocFun]
  rw [if_neg hne]
  exact hx

theorem TCNode.snoc_apply_bound (m : TCNode) (d : TCI) : (m.snoc d).f m.bound = some d := by
  dsimp [TCNode.snoc, TCNode.snocFun]
  rw [if_pos rfl]

theorem TCNode.snoc_injective (m : TCNode) : Function.Injective m.snoc := by
  intro d e h
  have := congrFun (congrArg TCNode.f h) m.bound
  rw [m.snoc_apply_bound d, m.snoc_apply_bound e] at this
  exact Option.some.inj this

theorem TCNode.snoc_ne (m : TCNode) (d : TCI) : m.snoc d ≠ m := by
  intro h
  have hb := congrArg TCNode.bound h
  rw [m.snoc_bound d] at hb
  exact (ne_of_gt (Order.lt_succ_of_not_isMax (TCI.not_isMax m.bound))) hb

/-- A prefix of a one-point extension either already prefixes the original node or is the extension. -/
theorem TCNode.pref_snoc_or_eq {g m : TCNode} {d : TCI} (hg : g.Pref (m.snoc d))
    (hnm : ¬ g.Pref m) : g = m.snoc d := by
  classical
  have hex : ∃ i x, g.f i = some x ∧ m.f i ≠ some x := by
    by_contra hc
    apply hnm
    intro i x hx
    by_contra hm
    exact hc ⟨i, x, hx, hm⟩
  obtain ⟨i, x, hgx, hmx⟩ := hex
  have hsx : (m.snoc d).f i = some x := hg i x hgx
  by_cases hib : i = m.bound
  · subst hib
    have hgi : m.bound < g.bound := (g.bound_spec m.bound).1 (by rw [hgx]; simp)
    have hle : (m.snoc d).bound ≤ g.bound := by
      rw [m.snoc_bound d]
      exact Order.succ_le_of_lt hgi
    exact TCNode.pref_antisymm hg (TCNode.pref_of_bound_le_of_pref_right (TCNode.pref_refl _) hg hle)
  · exfalso
    apply hmx
    have : m.f i = (m.snoc d).f i := by
      dsimp [TCNode.snoc, TCNode.snocFun]
      rw [if_neg hib]
    rw [this, hsx]

theorem TCI.not_countable : ¬ Countable TCI := by
  intro h
  have := Cardinal.mk_le_aleph0_iff.2 h
  rw [TCI.mk_card] at this
  exact not_le_of_gt Cardinal.aleph0_lt_aleph_one this

/-- Given countably many nodes none of which prefixes `m`, some one-point extension of `m`
is still not prefixed by any of them. -/
theorem TCNode.exists_snoc_not_mem (m : TCNode) {G : Set TCNode} (hG : G.Countable)
    (hm : ∀ g ∈ G, ¬ g.Pref m) :
    ∃ d : TCI, ∀ g ∈ G, ¬ g.Pref (m.snoc d) := by
  classical
  let D : Set TCI := {d | m.snoc d ∈ G}
  have hD : D.Countable := by
    apply Set.MapsTo.countable_of_injOn (t := G) (f := m.snoc) _ (m.snoc_injective.injOn) hG
    intro d hd
    exact hd
  by_cases hex : ∃ d, d ∉ D
  · obtain ⟨d, hd⟩ := hex
    refine ⟨d, fun g hg hgp => ?_⟩
    have hgm := hm g hg
    have heq := TCNode.pref_snoc_or_eq hgp hgm
    apply hd
    show m.snoc d ∈ G
    rw [← heq]
    exact hg
  · exfalso
    apply TCI.not_countable
    have hDuniv : D = Set.univ := by
      ext d
      simp only [Set.mem_univ, iff_true]
      by_contra hd
      exact hex ⟨d, hd⟩
    rw [← Set.countable_univ_iff, ← hDuniv]
    exact hD

theorem qTCY_continuous : Continuous qTCY := by
  unfold qTCY
  exact continuous_quot_mk

theorem qTCY_eq_iff {I J : TCIdeal} : qTCY I = qTCY J ↔ I.prinRep = J.prinRep := by
  unfold qTCY
  exact Quotient.eq

theorem TCIdeal.eq_principal_of_hasMax {I : TCIdeal} (h : I.hasMax) :
    ∃ t : TCNode, I = TCIdeal.principal t := by
  obtain ⟨m, hm, hmax⟩ := h
  refine ⟨m, TCIdeal.ext ?_⟩
  ext s
  exact ⟨fun hs => hmax s hs, fun hs => I.lower hm hs⟩

theorem TCIdeal.bounded_of_hasMax {I : TCIdeal} (h : I.hasMax) : I.bounded := by
  obtain ⟨m, hm, hmax⟩ := h
  exact ⟨m.bound, fun s hs => TCNode.pref_bound_le (hmax s hs)⟩

theorem TCIdeal.pref_of_mem_of_bound_lt {I : TCIdeal} {s m : TCNode}
    (hs : s ∈ I.C) (hm : m ∈ I.C) (hlt : s.bound < m.bound) : s.Pref m := by
  by_cases h : s = m
  · subst h
    exact absurd hlt (lt_irrefl _)
  · exact TCNode.pref_of_comparable_bound_le (I.chain hs hm h) (le_of_lt hlt)

theorem TCIdeal.exists_rep_principal_or_unbounded (y : TCY) :
    ∃ I : TCIdeal, qTCY I = y ∧ ((∃ t : TCNode, I = TCIdeal.principal t) ∨ ¬ I.bounded) := by
  classical
  obtain ⟨I, rfl⟩ := Quotient.exists_rep y
  by_cases hnp : I.nonprincipalBounded
  · refine ⟨I.prinRep, ?_, Or.inl ⟨I.unionNode hnp.1, TCIdeal.prinRep_eq_principal_of hnp⟩⟩
    exact qTCY_eq_iff.2 (TCIdeal.prinRep_idem I)
  · by_cases hb : I.bounded
    · have hmax : I.hasMax := by
        by_contra hmax
        exact hnp ⟨hb, hmax⟩
      obtain ⟨t, ht⟩ := TCIdeal.eq_principal_of_hasMax hmax
      exact ⟨I, rfl, Or.inl ⟨t, ht⟩⟩
    · exact ⟨I, rfl, Or.inr hb⟩

/-- No singleton in the quotient is a Gδ set. This is the diagonal argument:
a countable family of open sets containing a principal or unbounded ideal can be
simultaneously met by a fresh principal ideal outside the class. -/
theorem TCY.not_isGδ_singleton (y : TCY) : ¬ IsGδ {y} := by
  classical
  intro hGδ
  obtain ⟨I, hIy, hrep⟩ := TCIdeal.exists_rep_principal_or_unbounded y
  have hcl : IsGδ (qTCY ⁻¹' {y}) := hGδ.preimage qTCY_continuous
  obtain ⟨T, hTopen, hTcount, hT⟩ := hcl
  haveI := hTcount.to_subtype
  have hImem : I ∈ qTCY ⁻¹' {y} := by simpa using hIy
  have hIinter : I ∈ ⋂₀ T := hT ▸ hImem
  let c : T → Finset TCNode × Finset TCNode := fun t =>
    Classical.choose (TCIdeal.exists_constr_pair_subset (hTopen t.1 t.2)
      (Set.mem_sInter.1 hIinter t.1 t.2))
  have hcspec : ∀ t : T, I ∈ TCIdeal.constr (c t).1 (c t).2 ∧
      TCIdeal.constr (c t).1 (c t).2 ⊆ t.1 := fun t =>
    Classical.choose_spec (TCIdeal.exists_constr_pair_subset (hTopen t.1 t.2)
      (Set.mem_sInter.1 hIinter t.1 t.2))
  let F : Set TCNode := ⋃ t : T, (↑(c t).1 : Set TCNode)
  let G : Set TCNode := ⋃ t : T, (↑(c t).2 : Set TCNode)
  have hFcount : F.Countable := Set.countable_iUnion fun t => Finset.countable_toSet _
  have hGcount : G.Countable := Set.countable_iUnion fun t => Finset.countable_toSet _
  have hposI : ∀ s ∈ F, s ∈ I.C := by
    intro s hs
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hs
    exact (hcspec t).1.1 s (Finset.mem_coe.1 ht)
  obtain ⟨m, hmC, hmF, hmOut⟩ :
      ∃ m ∈ I.C, (∀ s ∈ F, s.Pref m) ∧
        ((∃ u : TCNode, I = TCIdeal.principal u ∧ m = u) ∨ ¬ I.bounded) := by
    rcases hrep with ⟨u, hIu⟩ | hunb
    · subst hIu
      refine ⟨u, TCNode.pref_refl u, fun s hs => hposI s hs, Or.inl ⟨u, rfl, rfl⟩⟩
    · obtain ⟨lam, hlam⟩ := TCI.countable_bddAbove (TCNode.bound '' F) (hFcount.image _)
      have hex : ∃ m ∈ I.C, ¬ m.bound ≤ lam := by
        by_contra hc
        apply hunb
        refine ⟨lam, fun s hs => ?_⟩
        by_contra hlt
        exact hc ⟨s, hs, hlt⟩
      obtain ⟨m, hmC, hlt⟩ := hex
      refine ⟨m, hmC, fun s hs => ?_, Or.inr hunb⟩
      have hle : s.bound ≤ lam := hlam _ ⟨s, hs, rfl⟩
      exact I.pref_of_mem_of_bound_lt (hposI s hs) hmC (lt_of_le_of_lt hle (lt_of_not_ge hlt))
  have hmG : ∀ g ∈ G, ¬ g.Pref m := by
    intro g hg hgp
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hg
    have hgI : g ∉ I.C := (hcspec t).1.2 g (Finset.mem_coe.1 ht)
    exact hgI (I.lower hmC hgp)
  obtain ⟨d, hd⟩ := TCNode.exists_snoc_not_mem m hGcount hmG
  let J : TCIdeal := TCIdeal.principal (m.snoc d)
  have hJinter : J ∈ ⋂₀ T := by
    apply Set.mem_sInter.2
    intro t ht
    apply (hcspec ⟨t, ht⟩).2
    refine ⟨?_, ?_⟩
    · intro s hs
      have hsF : s ∈ F := Set.mem_iUnion.2 ⟨⟨t, ht⟩, Finset.mem_coe.2 hs⟩
      exact TCNode.pref_trans (hmF s hsF) (TCNode.snoc_pref m d)
    · intro g hg hgc
      have hgG : g ∈ G := Set.mem_iUnion.2 ⟨⟨t, ht⟩, Finset.mem_coe.2 hg⟩
      exact hd g hgG hgc
  have hJmem : J ∈ qTCY ⁻¹' {y} := by
    rw [hT]
    exact hJinter
  have hqJ : qTCY J = y := hJmem
  have hJne : qTCY J ≠ y := by
    rw [← hIy]
    intro hq
    have hpr := qTCY_eq_iff.1 hq
    rcases hmOut with ⟨u, hIu, hmu⟩ | hunb
    · subst hIu
      subst hmu
      rw [TCIdeal.prinRep_principal, TCIdeal.prinRep_principal] at hpr
      exact m.snoc_ne d (TCIdeal.principal_injective hpr)
    · have hJpr : J.prinRep = J := TCIdeal.prinRep_principal _
      have hIpr : I.prinRep = I := TCIdeal.prinRep_eq_self_of_not fun hnp => hunb hnp.1
      rw [hJpr, hIpr] at hpr
      apply hunb
      rw [← hpr]
      exact TCIdeal.bounded_of_hasMax (TCIdeal.principal_hasMax _)
  exact hJne hqJ

/-- In a Hausdorff space, a countably generated neighbourhood filter has a Gδ singleton. -/
theorem isGδ_singleton_of_isCountablyGenerated_nhds_TC {X : Type*} [TopologicalSpace X]
    [T2Space X] {x : X} (h : (𝓝 x).IsCountablyGenerated) : IsGδ ({x} : Set X) := by
  obtain ⟨s, hs⟩ := Filter.exists_antitone_basis (𝓝 x)
  have hsnhds : ∀ n, s n ∈ 𝓝 x := fun n => hs.mem n
  choose U hUsub hUopen hUx using fun n => mem_nhds_iff.mp (hsnhds n)
  have hinter : ⋂ n, U n = ({x} : Set X) := by
    ext y
    constructor
    · intro hy
      by_contra hne
      have hyx : y ≠ x := hne
      obtain ⟨V, W, hVopen, hWopen, hxV, hyW, hVW⟩ := t2_separation (Ne.symm hyx)
      have hVnhds : V ∈ 𝓝 x := hVopen.mem_nhds hxV
      obtain ⟨n, hnsub⟩ := (hs.mem_iff.mp hVnhds)
      have hys : y ∈ s n := hUsub n (Set.mem_iInter.mp hy n)
      have hyV : y ∈ V := hnsub hys
      exact (Set.disjoint_left.mp hVW hyV) hyW
    · intro hy
      rw [Set.mem_singleton_iff.mp hy]
      exact Set.mem_iInter.mpr fun n => hUx n
  rw [← hinter]
  exact IsGδ.iInter_of_isOpen hUopen

theorem TCY.not_nhds_isCountablyGenerated (y : TCY) :
    ¬ (𝓝 y).IsCountablyGenerated := fun h =>
  TCY.not_isGδ_singleton y (isGδ_singleton_of_isCountablyGenerated_nhds_TC h)

theorem exists_network_mk_eq_iInf_TC (Z : Type*) [TopologicalSpace Z] :
    ∃ N : Set (Set Z), TopologicalSpace.IsNetwork N ∧
      #N = ⨅ M : {M : Set (Set Z) // TopologicalSpace.IsNetwork M}, #M.1 := by
  haveI : Nonempty {M : Set (Set Z) // TopologicalSpace.IsNetwork M} := by
    refine ⟨⟨{U : Set Z | IsOpen U}, ?_⟩⟩
    intro U hU x hx
    exact ⟨U, hU, hx, subset_rfl⟩
  obtain ⟨N, hN⟩ := ciInf_mem (fun M : {M : Set (Set Z) // TopologicalSpace.IsNetwork M} => #M.1)
  exact ⟨N.1, N.2, hN⟩

theorem density_le_of_dense_TC {Z : Type*} [TopologicalSpace Z] {s : Set Z} (hs : Dense s) :
    TopologicalSpace.density Z ≤ #s + ℵ₀ := by
  unfold TopologicalSpace.density
  have h : ⨅ t : {t : Set Z // Dense t}, #t.1 ≤ #s :=
    ciInf_le (OrderBot.bddBelow _) (⟨s, hs⟩ : {t : Set Z // Dense t})
  exact add_le_add h le_rfl

universe uTC

/-- Monolithicity transfers along a closed continuous surjection: given a dense subset
of a subspace of the codomain, choose preimages, take a network of their closure in the
domain (using monolithicity there), and push it forward. -/
theorem monolithic_of_closed_continuous_surjective {X Y : Type uTC} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : Homogeneous.MonolithicSpace X) {q : X → Y}
    (hqc : Continuous q) (hqclosed : IsClosedMap q) (hsurj : Function.Surjective q) :
    Homogeneous.MonolithicSpace Y := by
  refine ⟨?_⟩
  intro Z
  obtain ⟨Sd, hdense, hSd⟩ := exists_dense_mk_eq_iInf ↥Z
  have hdens : TopologicalSpace.density ↥Z = #Sd + ℵ₀ := by
    unfold TopologicalSpace.density
    rw [← hSd]
  rw [hdens]
  let s : Sd → X := fun y => Classical.choose (hsurj y.1.1)
  have hs : ∀ y : Sd, q (s y) = y.1.1 := fun y => Classical.choose_spec (hsurj y.1.1)
  let S0 : Set X := Set.range s
  have hS0 : #S0 ≤ #Sd := mk_range_le
  have himg : q '' S0 = Subtype.val '' Sd := by
    ext y
    constructor
    · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
      exact ⟨z.1, z.2, (hs z).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨s ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, hs ⟨z, hz⟩⟩
  have hZsub : Z ⊆ q '' closure S0 := by
    intro z hz
    have hzc : z ∈ closure (Subtype.val '' Sd) := by
      have hzd : (⟨z, hz⟩ : ↥Z) ∈ closure Sd := hdense _
      exact closure_subtype.1 hzd
    have hclosed : IsClosed (q '' closure S0) := hqclosed _ isClosed_closure
    have hsub : Subtype.val '' Sd ⊆ q '' closure S0 := by
      rw [← himg]
      exact Set.image_mono subset_closure
    exact closure_minimal hsub hclosed hzc
  let W' : Set X := closure S0
  obtain ⟨N, hNnet, hNcard⟩ := exists_network_mk_eq_iInf_TC ↥W'
  have hdensW' : TopologicalSpace.density ↥W' ≤ #Sd + ℵ₀ := by
    refine (density_le_of_dense_TC
      (s := Set.range (fun x : S0 => (⟨x.1, subset_closure x.2⟩ : ↥W'))) ?_).trans ?_
    · intro x
      rw [closure_subtype]
      have himg' : Subtype.val ''
          Set.range (fun x : S0 => (⟨x.1, subset_closure x.2⟩ : ↥W')) = S0 := by
        rw [← Set.range_comp]
        exact Subtype.range_coe
      rw [himg']
      exact x.2
    · exact add_le_add (mk_range_le.trans hS0) le_rfl
  have hNW : TopologicalSpace.networkWeight ↥W' ≤ #Sd + ℵ₀ :=
    (hX.networkWeight_le_density W').trans hdensW'
  have hNle : #N ≤ #Sd + ℵ₀ := by
    have h := hNW
    unfold TopologicalSpace.networkWeight at h
    rw [← hNcard] at h
    exact le_self_add.trans h
  let q' : ↥W' → Y := fun w => q w.1
  let N' : Set (Set ↥Z) := (fun n => Subtype.val ⁻¹' (q' '' n)) '' N
  have hN'net : TopologicalSpace.IsNetwork N' := by
    intro U hUo x hxU
    rcases isOpen_induced_iff.1 hUo with ⟨U', hU'o, rfl⟩
    have hxz : x.1 ∈ Z := x.2
    obtain ⟨w, hwW', hqwx⟩ := hZsub hxz
    let w' : ↥W' := ⟨w, hwW'⟩
    have hwU : w' ∈ q' ⁻¹' U' := by
      show q w ∈ U'
      rw [hqwx]
      exact hxU
    have hq'cont : Continuous q' := hqc.comp continuous_subtype_val
    have hopen : IsOpen (q' ⁻¹' U') := hU'o.preimage hq'cont
    obtain ⟨n, hnN, hwn, hnU⟩ := hNnet hopen w' hwU
    refine ⟨Subtype.val ⁻¹' (q' '' n), ⟨n, hnN, rfl⟩, ?_, ?_⟩
    · show x.1 ∈ q' '' n
      exact ⟨w', hwn, hqwx⟩
    · intro z hz
      rcases hz with ⟨w0, hw0n, hq0⟩
      show z.1 ∈ U'
      rw [← hq0]
      exact hnU hw0n
  have hN'card : #N' ≤ #Sd + ℵ₀ := mk_image_le.trans hNle
  have hw := networkWeight_le_of_network hN'net hN'card
  rwa [add_assoc, aleph0_add_aleph0] at hw

/-- A closed equivalence relation on a compact Hausdorff space yields a closed quotient map. -/
theorem isClosedMap_quotient_of_closed_rel {X : Type uTC} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {s : Setoid X} (hR : IsClosed {p : X × X | s p.1 p.2}) :
    IsClosedMap (Quotient.mk s) := by
  letI := s
  let q : X → Quotient s := Quotient.mk'
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  change IsClosedMap q
  intro F hF
  rw [← hq.isClosed_preimage]
  have hRF : q ⁻¹' (q '' F) =
      Prod.snd '' ({p : X × X | s p.1 p.2} ∩ (F ×ˢ Set.univ)) := by
    ext z
    constructor
    · rintro ⟨x, hxF, hqx⟩
      exact ⟨(x, z), ⟨Quotient.eq.1 hqx, ⟨hxF, Set.mem_univ z⟩⟩, rfl⟩
    · rintro ⟨⟨x, z'⟩, ⟨hr, hxF, _⟩, rfl⟩
      exact ⟨x, hxF, Quotient.eq.2 hr⟩
  rw [hRF]
  exact isClosedMap_snd_of_compactSpace _ (hR.inter (hF.prod isClosed_univ))

theorem qTCY_isClosedMap : IsClosedMap qTCY := by
  unfold qTCY
  exact isClosedMap_quotient_of_closed_rel (by
    simpa [Setoid.ker, Function.onFun] using TCIdeal.prinRep_rel_closed)

theorem qTCY_surjective : Function.Surjective qTCY := fun y => Quotient.exists_rep y

theorem TCY.monolithic : Homogeneous.MonolithicSpace TCY :=
  monolithic_of_closed_continuous_surjective TCIdeal.monolithic qTCY_continuous
    qTCY_isClosedMap qTCY_surjective

open Topology in
theorem OMA.disproof : ¬ (type_of% @Homogeneous.monolithicSpace_exists_nhds_generated_countable) := by
  intro h
  obtain ⟨y, hy⟩ := h TCY inferInstance inferInstance inferInstance inferInstance TCY.monolithic
  exact TCY.not_nhds_isCountablyGenerated y hy
