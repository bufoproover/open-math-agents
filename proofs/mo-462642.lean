import OMAStatements.S_mo_462642

open MeasureTheory Set Filter TopologicalSpace Function
open scoped ENNReal

namespace OMA.M462642

abbrev CS (D : Type*) := {s : Set D // s.Countable}
def cell {D : Type*} (p : Finset D) (A : Set D) : Set (CS D) :=
  {s | (↑p : Set D) ⊆ s.1 ∧ Disjoint A s.1}

instance csTop (D : Type*) : TopologicalSpace (CS D) where
  IsOpen U := ∀ s ∈ U, ∃ p A, s ∈ cell p A ∧ cell p A ⊆ U
  isOpen_univ := by
    intro s _
    exact ⟨∅, ∅, by simp [cell], subset_univ _⟩
  isOpen_inter := by
    classical
    intro U V hU hV s hs
    obtain ⟨p,A,hp,hA⟩ := hU s hs.1
    obtain ⟨q,B,hq,hB⟩ := hV s hs.2
    refine ⟨p ∪ q, A ∪ B, ?_, ?_⟩
    · simpa [cell, union_subset_iff, disjoint_union_left] using
        (show ((↑p : Set D) ⊆ s.1 ∧ (↑q : Set D) ⊆ s.1) ∧
          (Disjoint A s.1 ∧ Disjoint B s.1) from ⟨⟨hp.1,hq.1⟩,⟨hp.2,hq.2⟩⟩)
    · intro t ht
      have h : ((↑p : Set D) ⊆ t.1 ∧ (↑q : Set D) ⊆ t.1) ∧
          (Disjoint A t.1 ∧ Disjoint B t.1) := by
        simpa [cell, union_subset_iff, disjoint_union_left] using ht
      exact ⟨hA ⟨h.1.1,h.2.1⟩,hB ⟨h.1.2,h.2.2⟩⟩
  isOpen_sUnion := by
    intro S hS s hs
    obtain ⟨U,hU,hs⟩ := mem_sUnion.mp hs
    obtain ⟨p,A,hp,hA⟩ := hS U hU s hs
    exact ⟨p,A,hp,fun t ht => mem_sUnion.mpr ⟨U,hU,hA ht⟩⟩

instance csMeas (D : Type*) : MeasurableSpace (CS D) := borel _
instance csBorel (D : Type*) : BorelSpace (CS D) := ⟨rfl⟩

lemma cell_open {D : Type*} (p : Finset D) (A : Set D) : IsOpen (cell p A) :=
  fun _ h => ⟨p,A,h,Subset.rfl⟩

def large {D : Type*} (U : Set (CS D)) : Prop :=
  ∃ F : Finset D → Set D, (∀ p, (F p).Countable) ∧
    ∀ s : CS D, (∀ p : Finset D, (↑p : Set D) ⊆ s.1 → F p ⊆ s.1) → s ∈ U

lemma large_univ {D : Type*} : large (univ : Set (CS D)) :=
  ⟨fun _ => ∅, fun _ => countable_empty, fun _ _ => mem_univ _⟩

lemma large_mono {D : Type*} {U V : Set (CS D)} (h : large U) (hUV : U ⊆ V) : large V := by
  obtain ⟨F,hF,h⟩ := h
  exact ⟨F,hF, fun s hs => hUV (h s hs)⟩

lemma large_iInter {D : Type*} (U : ℕ → Set (CS D)) (h : ∀ n, large (U n)) :
    large (⋂ n, U n) := by
  choose F hF hh using h
  refine ⟨fun p => ⋃ n, F n p, fun p => countable_iUnion fun n => hF n p, ?_⟩
  intro s hs
  exact mem_iInter.mpr fun n => hh n s fun p hp => (subset_iUnion (fun n => F n p) n).trans (hs p hp)

lemma large_open {D : Type*} (U : Set (CS D)) (hU : IsOpen U) : large U ∨ large Uᶜ := by
  classical
  by_cases h : ∃ p : Finset D, ∀ s : CS D, (↑p : Set D) ⊆ s.1 → s ∈ U
  · obtain ⟨p,h⟩ := h
    exact Or.inl ⟨fun _ => ↑p, fun _ => p.finite_toSet.countable, fun s hs => h s (hs ∅ (by simp))⟩
  push Not at h
  choose t ht ht' using h
  refine Or.inr ⟨fun p => (t p).1, fun p => (t p).2, ?_⟩
  intro s hs hsU
  obtain ⟨p,A,hp,hA⟩ := hU s hsU
  exact ht' p (hA ⟨ht p, hp.2.mono_right (hs p hp.1)⟩)

lemma large_nonempty {D : Type*} {U : Set (CS D)} (h : large U) : U.Nonempty := by
  classical
  obtain ⟨F,hF,h⟩ := h
  let e (s : CS D) : s.1 ↪ D := ⟨Subtype.val, Subtype.val_injective⟩
  let step (s : CS D) : CS D := by
    letI : Countable s.1 := s.2
    exact ⟨s.1 ∪ ⋃ p : Finset s.1, F (p.map (e s)), s.2.union (countable_iUnion fun p => hF _)⟩
  let T : ℕ → CS D := fun n => (step^[n]) ⟨∅, countable_empty⟩
  have hstep (n : ℕ) : T (n+1) = step (T n) := by
    simp [T, Function.iterate_succ_apply']
  have hm : Monotone (fun n => (T n).1) := by
    apply monotone_nat_of_le_succ
    intro n
    change (T n).1 ⊆ (T (n+1)).1
    rw [hstep]
    exact subset_union_left
  let S : CS D := ⟨⋃ n, (T n).1, countable_iUnion fun n => (T n).2⟩
  refine ⟨S,h S ?_⟩
  intro p hp
  have hp' : (↑p : Set D) ⊆ ⋃ n, (T n).1 := hp
  have hfin (q : Finset D) (hq : (↑q : Set D) ⊆ ⋃ n, (T n).1) : ∃ n, (↑q : Set D) ⊆ (T n).1 := by
    induction q using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert a q ha ih =>
      rw [Finset.coe_insert, insert_subset_iff] at hq
      obtain ⟨n,hn⟩ := mem_iUnion.mp hq.1
      obtain ⟨m,hm'⟩ := ih hq.2
      exact ⟨max n m, by rw [Finset.coe_insert, insert_subset_iff]; exact ⟨hm (le_max_left _ _) hn, hm'.trans (hm (le_max_right _ _))⟩⟩
  obtain ⟨n,hn⟩ := hfin p hp'
  let e' : ↥p ↪ (T n).1 :=
    ⟨fun x => ⟨x.1, hn x.2⟩, fun _ _ h => Subtype.ext (congrArg (fun z : (T n).1 => z.1) h)⟩
  let q := p.attach.map e'
  have he : q.map (e (T n)) = p := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hy
      exact z.2
    · intro hx
      exact Finset.mem_map.mpr ⟨e' ⟨x,hx⟩, Finset.mem_map.mpr ⟨⟨x,hx⟩,Finset.mem_attach _ _,rfl⟩,rfl⟩
  intro x hx
  apply mem_iUnion.mpr
  refine ⟨n+1,?_⟩
  rw [hstep]
  exact Or.inr (mem_iUnion.mpr ⟨q,he ▸ hx⟩)

lemma large_cases {D : Type*} {U : Set (CS D)} (hU : MeasurableSet U) : large U ∨ large Uᶜ := by
  apply MeasurableSpace.induction_on_inter (C := fun U _ => large U ∨ large Uᶜ)
    (BorelSpace.measurable_eq (α := CS D)) isPiSystem_isOpen
  · exact Or.inr (by simpa using (large_univ (D := D)))
  · exact large_open
  · intro t _ H
    simpa only [compl_compl] using H.symm
  · intro f _ _ hf
    by_cases h : ∃ n, large (f n)
    · obtain ⟨n,hn⟩ := h
      exact Or.inl (large_mono hn (subset_iUnion f n))
    · push Not at h
      exact Or.inr (by rw [compl_iUnion]; exact large_iInter _ fun n => (hf n).resolve_left (h n))
  exact hU

lemma large_incompat {D : Type*} {U V : Set (CS D)} (hU : large U) (hV : large V)
    (hd : Disjoint U V) : False := by
  classical
  obtain ⟨s,hs⟩ := large_nonempty (large_iInter (fun n => if n = 0 then U else V) (by intro n; split <;> assumption))
  exact Set.disjoint_left.mp hd (by simpa using mem_iInter.mp hs 0) (by simpa using mem_iInter.mp hs 1)

noncomputable def mass {D : Type*} (U : Set (CS D)) : ℝ≥0∞ := by
  classical
  exact if large U then 1 else 0

noncomputable def clubMeasure (D : Type*) : Measure (CS D) :=
  Measure.ofMeasurable (fun U _ => mass U) (by
    classical
    simp [mass, show ¬large (∅ : Set (CS D)) from fun h => not_nonempty_empty (large_nonempty h)]) (by
    classical
    intro f hf hd
    by_cases h : ∃ n, large (f n)
    · obtain ⟨n,hn⟩ := h
      rw [show mass (⋃ i, f i) = 1 by simp [mass, large_mono hn (subset_iUnion f n)]]
      rw [tsum_eq_single n]
      · simp [mass,hn]
      · intro k hk
        simp [mass, show ¬large (f k) from fun h => large_incompat h hn (hd hk)]
    · push Not at h
      have hc := large_iInter (fun n => (f n)ᶜ) (fun n => (large_cases (hf n)).resolve_left (h n))
      rw [← compl_iUnion] at hc
      have hu : ¬large (⋃ i, f i) := fun hu => large_incompat hu hc disjoint_compl_right
      simp [mass, hu, h])

instance clubProb (D : Type*) : IsProbabilityMeasure (clubMeasure D) where
  measure_univ := by
    rw [clubMeasure, Measure.ofMeasurable_apply _ MeasurableSet.univ]
    simp [mass, large_univ]

lemma club_ae {D : Type*} (d : D) : ∀ᵐ s ∂clubMeasure D, d ∈ s.1 := by
  classical
  have ho : IsOpen ({s : CS D | d ∈ s.1} : Set (CS D)) := by
    simpa [cell] using (cell_open ({d} : Finset D) (∅ : Set D))
  have hl : large ({s : CS D | d ∈ s.1} : Set (CS D)) :=
    ⟨fun _ => {d}, fun _ => countable_singleton d, fun s hs => hs ∅ (by simp) (by simp)⟩
  change clubMeasure D ({s : CS D | d ∈ s.1}ᶜ) = 0
  rw [clubMeasure, Measure.ofMeasurable_apply _ ho.measurableSet.compl]
  simp [mass, show ¬large ({s : CS D | d ∈ s.1}ᶜ) from fun h => large_incompat hl h disjoint_compl_right]

section Haar

variable (K : Type*) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

noncomputable def hpMeasure : Measure K :=
  Measure.haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩

instance hpProb : IsProbabilityMeasure (hpMeasure K) := ⟨Measure.haarMeasure_self⟩
instance hpHaar : (hpMeasure K).IsHaarMeasure := by unfold hpMeasure; infer_instance
instance hpReg : (hpMeasure K).Regular := by unfold hpMeasure; infer_instance

lemma haarAuto (e : K ≃* K) (he : Continuous e) :
    Measure.map e (hpMeasure K) = hpMeasure K := by
  let : (Measure.map e (hpMeasure K)).IsHaarMeasure :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure _ e.toMonoidHom he e.surjective
  let : IsProbabilityMeasure (Measure.map e (hpMeasure K)) := ⟨by simp [Measure.map_apply he.measurable]⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

instance hpRight : (hpMeasure K).IsMulRightInvariant := by
  constructor
  intro g
  have hm : Measurable (fun x : K => x * g) := (continuous_id.mul continuous_const).measurable
  let : IsProbabilityMeasure (Measure.map (fun x : K => x * g) (hpMeasure K)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

lemma compactRight (ν : Measure K) (hν : ν.IsHaarMeasure) : ν.IsMulRightInvariant := by
  let : ν.IsHaarMeasure := hν
  rw [Measure.isMulInvariant_eq_smul_of_compactSpace ν (hpMeasure K)]
  infer_instance

end Haar

lemma permExtend {L : Type*} (E : Finset L) (v w : L → L)
    (h : ∀ x ∈ E, ∀ y ∈ E, v x = v y ↔ w x = w y) :
    ∃ e : Equiv.Perm L, ∀ x ∈ E, e (v x) = w x := by
  classical
  let vE : E → L := fun x => v x
  let wE : E → L := fun x => w x
  have hex (x : range vE) : ∃ a : E, vE a = x := x.2
  choose f hf using hex
  let g : range vE → range wE := fun x => ⟨wE (f x), mem_range_self _⟩
  have hg (x : E) : g ⟨vE x, mem_range_self _⟩ = ⟨wE x, mem_range_self _⟩ := by
    apply Subtype.ext
    exact (h _ (f _).2 _ x.2).mp (hf _)
  have gb : Bijective g := by
    constructor
    · intro x y hxy
      have hv := (h _ (f x).2 _ (f y).2).mpr (congrArg (fun z : range wE => z.1) hxy)
      exact Subtype.ext ((hf x).symm.trans (hv.trans (hf y)))
    · rintro ⟨y, a, rfl⟩
      exact ⟨⟨vE a, mem_range_self _⟩, hg a⟩
  let P : L → Prop := fun x => x ∈ range vE
  let Q : L → Prop := fun x => x ∈ range wE
  have hfin : Finite ↥{x | P x} := (finite_range vE).to_subtype
  let ee : {x : L // P x} ≃ {x : L // Q x} := Equiv.ofBijective g gb
  let e := @Equiv.extendSubtype L P Q (Classical.decPred P) (Classical.decPred Q) hfin ee
  refine ⟨e, fun x hx => ?_⟩
  have hx' : P (v x) := ⟨⟨x,hx⟩,rfl⟩
  have hr := @Equiv.extendSubtype_apply_of_mem L P Q (Classical.decPred P) (Classical.decPred Q) hfin ee (v x) hx'
  exact hr.trans (congrArg (fun z : range wE => z.1) (hg ⟨x,hx⟩))

section Coordinates

variable {L F : Type*} [TopologicalSpace F]

lemma coord_haar [Group F] [DiscreteTopology F] [CompactSpace F]
    [MeasurableSpace (L → F)] [BorelSpace (L → F)] (e : Equiv.Perm L) :
    Measure.map (fun k : L → F => k ∘ e) (hpMeasure (L → F)) = hpMeasure (L → F) := by
  let E : (L → F) ≃* (L → F) :=
    { toFun := fun k => k ∘ e
      invFun := fun k => k ∘ e.symm
      left_inv := fun k => by ext j; simp [Function.comp_def]
      right_inv := fun k => by ext j; simp [Function.comp_def]
      map_mul' := fun _ _ => rfl }
  exact haarAuto _ E (continuous_pi fun i => continuous_apply (e i))

def cyl (x : L → F) (E : Finset L) : Set (L → F) := {y | ∀ i ∈ E, y i = x i}

lemma cyl_open [DiscreteTopology F] (x : L → F) (E : Finset L) : IsOpen (cyl x E) := by
  convert isOpen_biInter_finset (s := E) (f := fun i => (fun y : L → F => y i) ⁻¹' {x i})
    (fun i _ => (isOpen_discrete _).preimage (continuous_apply i)) using 1
  ext y
  simp [cyl]

lemma cyl_sub {U : Set (L → F)} (hU : IsOpen U) {x : L → F} (hx : x ∈ U) :
    ∃ E : Finset L, cyl x E ⊆ U := by
  have h := hU.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi] at h
  obtain ⟨S,hS,t,ht,hu⟩ := h
  refine ⟨hS.toFinset, fun y hy => hu (fun j hj => ?_)⟩
  have hyj : y j = x j := hy j (hS.mem_toFinset.mpr hj)
  rw [hyj]
  exact mem_of_mem_nhds (ht j)

lemma approxCyl [DiscreteTopology F] {P : Type*} [TopologicalSpace P] [MeasurableSpace P] {ρ : Measure P} [ρ.Regular]
    {f : P → L → F} (hf : Continuous f) {U : Set (L → F)} (hU : IsOpen U) {r : ℝ≥0∞}
    (hr : r < ρ (f ⁻¹' U)) : ∃ (E : Finset L) (V : Set (L → F)),
    IsOpen V ∧ V ⊆ U ∧ (∀ x y : L → F, (∀ i ∈ E, x i = y i) → (x ∈ V ↔ y ∈ V)) ∧ r < ρ (f ⁻¹' V) := by
  classical
  obtain ⟨K,hK,hKc,hrK⟩ := (hU.preimage hf).exists_lt_isCompact hr
  choose p hp using fun x : U => cyl_sub hU x.2
  let W (x : U) : Set P := f ⁻¹' cyl x.1 (p x)
  obtain ⟨t,ht⟩ := hKc.elim_finite_subcover W
    (fun x => (cyl_open x.1 (p x)).preimage hf) (by
      intro y hy
      exact mem_iUnion.mpr ⟨⟨f y,hK hy⟩, fun _ _ => rfl⟩)
  refine ⟨t.biUnion p, ⋃ x ∈ t, cyl x.1 (p x), isOpen_iUnion (fun x => isOpen_iUnion fun _ => cyl_open _ _), ?_, ?_, hrK.trans_le (measure_mono ?_)⟩
  · exact iUnion₂_subset fun x _ => hp x
  · intro x y hxy
    have H (a : U) (ha : a ∈ t) : x ∈ cyl a.1 (p a) ↔ y ∈ cyl a.1 (p a) := by
      change (∀ i ∈ p a, x i = a.1 i) ↔ (∀ i ∈ p a, y i = a.1 i)
      exact forall_congr' fun i => forall_congr' fun hi => by rw [hxy i (Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)]
    simpa only [mem_iUnion] using exists_congr (fun a => exists_congr fun ha => H a ha)
  · simpa [W, preimage_iUnion] using ht

end Coordinates

section Construction

abbrev Idx (I : Type*) := I ⊕ ((I × I) ⊕ I)
abbrev G (I F : Type*) := Idx I → F

variable {I F : Type*}

def rel (s : CS (I → F)) (i j : I) : Prop := ∀ k ∈ s.1, k i = k j

noncomputable def select {X : Type*} (A : Set X) (i : X) : X := by
  classical
  exact if h : A.Nonempty then h.choose else i

noncomputable def rep (s : CS (I → F)) (i : I) : I := select {j | rel s i j} i

lemma rel_rep (s : CS (I → F)) (i : I) : rel s i (rep s i) := by
  classical
  have h : ({j | rel s i j} : Set I).Nonempty := ⟨i, fun _ _ => rfl⟩
  unfold rep select
  rw [dif_pos h]
  change h.choose ∈ {j | rel s i j}
  exact h.choose_spec

lemma rep_eq (s : CS (I → F)) (i j : I) : rep s i = rep s j ↔ rel s i j := by
  constructor
  · intro h k hk
    exact (rel_rep s i k hk).trans (h.symm ▸ (rel_rep s j k hk).symm)
  · intro h
    have he : {l | rel s i l} = {l | rel s j l} := by
      ext l
      exact ⟨fun H k hk => (h k hk).symm.trans (H k hk), fun H k hk => (h k hk).trans (H k hk)⟩
    have hn : ({l | rel s j l} : Set I).Nonempty := ⟨j, fun _ _ => rfl⟩
    have H (A B : Set I) (hAB : A = B) (hB : B.Nonempty) : select A i = select B j := by
      subst A
      simp [select,hB]
    exact H _ _ he hn

lemma rel_open (i j : I) : IsOpen {s : CS (I → F) | rel s i j} := by
  convert cell_open ∅ {k : I → F | k i ≠ k j} using 1
  ext s
  constructor
  · intro h
    refine ⟨by simp, Set.disjoint_left.mpr ?_⟩
    exact fun k hk hks => hk (h k hks)
  · intro h k hk
    by_contra hne
    exact Set.disjoint_left.mp h.2 hne hk

lemma rel_neg_open (i j : I) : IsOpen {s : CS (I → F) | ¬rel s i j} := by
  classical
  intro s hs
  change ¬ (∀ k ∈ s.1, k i = k j) at hs
  push Not at hs
  obtain ⟨k,hk,hne⟩ := hs
  refine ⟨{k},∅,by simp [cell,hk],?_⟩
  intro t ht h
  exact hne (h k (ht.1 (by simp)))

lemma rel_local (s : CS (I → F)) (i j : I) :
    ∀ᶠ t in nhds s, rel t i j ↔ rel s i j := by
  by_cases hs : rel s i j
  · filter_upwards [(rel_open (F := F) i j).mem_nhds hs] with t ht
    exact iff_of_true ht hs
  · filter_upwards [(rel_neg_open (F := F) i j).mem_nhds hs] with t ht
    exact iff_of_false ht hs

def ix1 (i : I) : Idx I := Sum.inl i
def ix2 (i j : I) : Idx I := Sum.inr (Sum.inl (i,j))
def ix3 (i : I) : Idx I := Sum.inr (Sum.inr i)

noncomputable def read (s : CS (I → F)) : Idx I → Idx I
  | .inl i => ix1 (rep s i)
  | .inr j => .inr j

variable [Group F]

noncomputable def label (a : F) (s : CS (I → F)) (i j : I) : F := by
  classical
  exact if rel s i j then a else 1

noncomputable def sample (a : F) (s : CS (I → F)) (k : G I F) : G I F
  | .inl i => k (ix1 (rep s i)) * k (ix3 i)
  | .inr (.inl ij) => label a s ij.1 ij.2
  | .inr (.inr i) => k (ix3 i)

lemma sample_local (a : F) (s : CS (I → F)) (E : Finset (Idx I)) :
    ∀ᶠ t in nhds s, ∃ e : Equiv.Perm (Idx I), ∀ k : G I F,
      ∀ x ∈ E, sample a s (k ∘ e) x = sample a t k x := by
  classical
  let extra (x : Idx I) : Idx I := match x with | .inl i => ix3 i | .inr y => .inr y
  let E' := E ∪ E.image extra
  have hs (x y : Idx I) : ∀ᶠ t in nhds s, read s x = read s y ↔ read t x = read t y := by
    cases x <;> cases y
    · rename_i i j
      filter_upwards [rel_local s i j] with t ht
      simpa only [read, ix1, Sum.inl.injEq, rep_eq] using ht.symm
    all_goals exact Eventually.of_forall (fun t => by simp [read, ix1])
  have hl (x : Idx I) : ∀ᶠ t in nhds s, ∀ ij : I × I, x = ix2 ij.1 ij.2 → label a s ij.1 ij.2 = label a t ij.1 ij.2 := by
    rcases x with i | (p | i)
    · exact Eventually.of_forall (fun _ ij h => by cases h)
    · filter_upwards [rel_local s p.1 p.2] with t ht ij hij
      have he : p = ij := Sum.inl.inj (Sum.inr.inj hij)
      subst ij
      by_cases hp : rel s p.1 p.2
      · simp [label, hp, ht.mpr hp]
      · simp [label, hp, mt ht.mp hp]
    · exact Eventually.of_forall (fun _ ij h => by cases h)
  filter_upwards [(eventually_all_finset E').mpr fun x _ => (eventually_all_finset E').mpr fun y _ => hs x y,
    (eventually_all_finset E).mpr fun x _ => hl x] with t ht hlabel
  obtain ⟨e,he⟩ := permExtend E' (read s) (read t) ht
  have hE : E ⊆ E' := Finset.subset_union_left
  refine ⟨e,fun k x hx => ?_⟩
  rcases x with i | (ij | i)
  · have h1 := he _ (hE hx)
    have h3 : e (ix3 i) = ix3 i := he (ix3 i) (Finset.mem_union_right _ (Finset.mem_image_of_mem extra hx))
    change k (e (ix1 (rep s i))) * k (e (ix3 i)) = k (ix1 (rep t i)) * k (ix3 i)
    rw [show e (ix1 (rep s i)) = ix1 (rep t i) from h1, h3]
  · exact hlabel _ hx ij rfl
  · have h3 : e (ix3 i) = ix3 i := he _ (hE hx)
    change k (e (ix3 i)) = k (ix3 i)
    rw [h3]

variable [TopologicalSpace F] [DiscreteTopology F]

lemma cont_sample (a : F) (s : CS (I → F)) : Continuous (sample a s) := by
  apply continuous_pi
  rintro (i | (ij | i))
  · exact (continuous_apply _).mul (continuous_apply _)
  · exact continuous_const
  · exact continuous_apply _

variable [CompactSpace F] [MeasurableSpace (G I F)] [BorelSpace (G I F)]

lemma sample_meas (a : F) {U : Set (G I F)} (hU : MeasurableSet U) :
    Measurable (fun s : CS (I → F) => hpMeasure (G I F) (sample a s ⁻¹' U)) := by
  apply MeasurableSpace.induction_on_inter
    (C := fun U _ => Measurable (fun s : CS (I → F) => hpMeasure (G I F) (sample a s ⁻¹' U)))
    (BorelSpace.measurable_eq (α := G I F)) isPiSystem_isOpen
  · simp
  · intro U hu
    refine measurable_of_Ioi (fun r => IsOpen.measurableSet (isOpen_iff_mem_nhds.mpr ?_))
    intro s hs
    obtain ⟨E,V,hVo,hVU,hEq,hr⟩ := approxCyl (cont_sample a s) hu hs
    filter_upwards [sample_local a s E] with t ht
    obtain ⟨e,he⟩ := ht
    have hm : Measurable (fun k : G I F => k ∘ e) := (continuous_pi fun i => continuous_apply (e i)).measurable
    have hpre : (fun k : G I F => k ∘ e) ⁻¹' (sample a s ⁻¹' V) = sample a t ⁻¹' V := by
      ext k
      exact hEq _ _ (he k)
    have hEqMeasure : hpMeasure (G I F) (sample a t ⁻¹' V) = hpMeasure (G I F) (sample a s ⁻¹' V) := by
      rw [← hpre, ← Measure.map_apply hm (hVo.measurableSet.preimage (cont_sample a s).measurable), coord_haar e]
    exact (hEqMeasure.symm ▸ hr).trans_le (measure_mono (preimage_mono hVU))
  · intro U hu H
    convert H.const_sub (1 : ℝ≥0∞) using 1
    funext s
    rw [preimage_compl, measure_compl (hu.preimage (cont_sample a s).measurable) (measure_ne_top _ _), measure_univ]
  · intro f hd hf H
    convert Measurable.ennreal_tsum H using 1
    funext s
    rw [preimage_iUnion, measure_iUnion (fun i j hij => (hd hij).preimage _) (fun i => (hf i).preimage (cont_sample a s).measurable)]
  exact hU

noncomputable def mu (a : F) : Measure (G I F) :=
  Measure.ofMeasurable (fun U _ => ∫⁻ s, hpMeasure (G I F) (sample a s ⁻¹' U) ∂clubMeasure (I → F)) (by simp) (by
    intro f hf hd
    simp only [preimage_iUnion]
    have H (s : CS (I → F)) := measure_iUnion (μ := hpMeasure (G I F))
      (fun i j hij => (hd hij).preimage (sample a s)) (fun i => (hf i).preimage (cont_sample a s).measurable)
    simp_rw [H]
    exact lintegral_tsum (fun i => (sample_meas a (hf i)).aemeasurable))

lemma mu_apply (a : F) {U : Set (G I F)} (hU : MeasurableSet U) :
    mu a U = ∫⁻ s, hpMeasure (G I F) (sample a s ⁻¹' U) ∂clubMeasure (I → F) :=
  Measure.ofMeasurable_apply _ hU

instance muProb (a : F) : IsProbabilityMeasure (mu (I := I) a) where
  measure_univ := by simp [mu_apply a MeasurableSet.univ]

end Construction

section Counterexample

variable {I F : Type*} [Group F]

def restHom : G I F →* ((I × I) ⊕ I → F) where
  toFun x := fun j => x (Sum.inr j)
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev N (I F : Type*) [Group F] := (restHom (I := I) (F := F)).ker

def inj (k : I → F) : G I F
  | .inl i => k i
  | .inr _ => 1

lemma inj_mem (k : I → F) : inj k ∈ N I F := rfl

lemma sample_left (a : F) (s : CS (I → F)) (n : N I F)
    (hn : (fun i => n.1 (ix1 i)) ∈ s.1) (k : G I F) :
    sample a s (inj (fun i => n.1 (ix1 i)) * k) = n.1 * sample a s k := by
  have hnr (j : (I × I) ⊕ I) : n.1 (Sum.inr j) = 1 := congrFun n.2 j
  funext j
  rcases j with i | (ij | i)
  · change (n.1 (ix1 (rep s i)) * k (ix1 (rep s i))) * (1 * k (ix3 i)) =
      n.1 (ix1 i) * (k (ix1 (rep s i)) * k (ix3 i))
    rw [one_mul, ← rel_rep s i _ hn, mul_assoc]
  · change label a s ij.1 ij.2 = n.1 (Sum.inr (Sum.inl ij)) * label a s ij.1 ij.2
    rw [hnr, one_mul]
  · change 1 * k (ix3 i) = n.1 (Sum.inr (Sum.inr i)) * k (ix3 i)
    rw [hnr]

def good (a : F) : Set (G I F) :=
  {x | ∀ i j, x (ix2 i j) = a → x (ix1 i) * (x (ix3 i))⁻¹ = x (ix1 j) * (x (ix3 j))⁻¹}

lemma sample_good {a : F} (ha : a ≠ 1) (s : CS (I → F)) (k : G I F) : sample a s k ∈ good a := by
  intro i j h
  change label a s i j = a at h
  have hr : rel s i j := by
    classical
    by_contra hn
    exact ha (by simpa [label, hn] using h.symm)
  change (k (ix1 (rep s i)) * k (ix3 i)) * (k (ix3 i))⁻¹ =
    (k (ix1 (rep s j)) * k (ix3 j)) * (k (ix3 j))⁻¹
  simp [mul_assoc, (rep_eq s i j).mpr hr]

lemma sample_bad {a b : F} (hab : b * a * b⁻¹ ≠ a) (s : CS (I → F)) {i j : I} (hr : rel s i j)
    {k : G I F} (hi : k (ix3 i) = 1) (hj : k (ix3 j) = b) :
    sample a s k * inj (fun _ => a) ∉ good a := by
  classical
  intro hg
  have h := hg i j (by
    change label a s i j * 1 = a
    simp [label,hr])
  change ((k (ix1 (rep s i)) * k (ix3 i)) * a) * (k (ix3 i) * 1)⁻¹ =
    ((k (ix1 (rep s j)) * k (ix3 j)) * a) * (k (ix3 j) * 1)⁻¹ at h
  rw [hi,hj,(rep_eq s i j).mpr hr] at h
  simp only [mul_one, inv_one, mul_assoc] at h
  exact hab (by simpa only [mul_assoc] using (mul_left_cancel h).symm)

variable [TopologicalSpace F] [DiscreteTopology F]

lemma closed_N : IsClosed (N I F : Set (G I F)) := by
  change IsClosed ((restHom : G I F → ((I × I) ⊕ I → F)) ⁻¹' {1})
  exact isClosed_singleton.preimage (continuous_pi fun j => continuous_apply _)

lemma good_closed (a : F) : IsClosed (good a : Set (G I F)) := by
  classical
  have H : good a = (⋂ i : I, ⋂ j : I, ({x : G I F | x (ix2 i j) = a}ᶜ ∪
    {x | x (ix1 i) * (x (ix3 i))⁻¹ = x (ix1 j) * (x (ix3 j))⁻¹})) := by
    ext x
    simp only [good, Set.mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    exact forall_congr' fun i => forall_congr' fun j => by tauto
  rw [H]
  refine isClosed_iInter fun i => isClosed_iInter fun j => IsClosed.union ?_ ?_
  · change IsClosed (((fun x : G I F => x (ix2 i j)) ⁻¹' ({a} : Set F))ᶜ)
    exact ((isOpen_discrete _).preimage (continuous_apply (ix2 i j))).isClosed_compl
  · have hc (i : I) : Continuous (fun x : G I F => x (ix1 i) * (x (ix3 i))⁻¹) :=
      (continuous_apply (ix1 i)).mul (continuous_apply (ix3 i)).inv
    exact isClosed_eq (hc i) (hc j)

variable [CompactSpace F] [MeasurableSpace (G I F)] [BorelSpace (G I F)]

lemma mu_left (a : F) (n : N I F) : Measure.map (fun x : G I F => n.1 * x) (mu a) = mu a := by
  have hL : Measurable (fun x : G I F => n.1 * x) := (continuous_const.mul continuous_id).measurable
  ext U hU
  rw [Measure.map_apply hL hU, mu_apply a (hU.preimage hL), mu_apply a hU]
  apply lintegral_congr_ae
  filter_upwards [club_ae (fun i => n.1 (ix1 i))] with s hs
  let d := inj (fun i => n.1 (ix1 i))
  have hpre : sample a s ⁻¹' ((fun x : G I F => n.1 * x) ⁻¹' U) =
      (fun x : G I F => d * x) ⁻¹' (sample a s ⁻¹' U) := by
    ext x
    change n.1 * sample a s x ∈ U ↔ sample a s (d * x) ∈ U
    rw [sample_left a s n hs]
  have hd : Measurable (fun x : G I F => d * x) := (continuous_const.mul continuous_id).measurable
  rw [hpre, ← Measure.map_apply hd (hU.preimage (cont_sample a s).measurable),
    MeasureTheory.map_mul_left_eq_self]

lemma mu_not_right {a b : F} (ha : a ≠ 1) (hab : b * a * b⁻¹ ≠ a)
    (hc : ∀ s : CS (I → F), ∃ i j, i ≠ j ∧ rel s i j) :
    Measure.map (fun x : G I F => x * inj (fun _ => a)) (mu a) ≠ mu a := by
  classical
  let V : Set (G I F) := (good a)ᶜ
  let r (x : G I F) := x * inj (fun _ => a)
  have hV : MeasurableSet V := (good_closed a).measurableSet.compl
  have hr : Measurable r := (continuous_id.mul continuous_const).measurable
  have hz : mu a V = 0 := by
    rw [mu_apply a hV]
    have H (s : CS (I → F)) : sample a s ⁻¹' V = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun k hk => hk (sample_good ha s k)
    simp [H]
  have hp (s : CS (I → F)) : 0 < hpMeasure (G I F) (sample a s ⁻¹' (r ⁻¹' V)) := by
    obtain ⟨i,j,hij,hrel⟩ := hc s
    let W : Set (G I F) := {k | k (ix3 i) = 1 ∧ k (ix3 j) = b}
    have ho : IsOpen W := by
      change IsOpen (((fun k : G I F => k (ix3 i)) ⁻¹' ({1} : Set F)) ∩
        ((fun k : G I F => k (ix3 j)) ⁻¹' ({b} : Set F)))
      exact ((isOpen_discrete _).preimage (continuous_apply (ix3 i))).inter
        ((isOpen_discrete _).preimage (continuous_apply (ix3 j)))
    have hn : W.Nonempty := by
      refine ⟨fun l => if l = ix3 j then b else 1, ?_⟩
      have hne : ix3 i ≠ ix3 j := fun h => hij (Sum.inr.inj (Sum.inr.inj h))
      exact ⟨if_neg hne, if_pos rfl⟩
    exact (ho.measure_pos _ hn).trans_le (measure_mono fun k hk => sample_bad hab s hrel hk.1 hk.2)
  intro H
  have HH : mu a (r ⁻¹' V) = 0 := by rw [← Measure.map_apply hr hV, H, hz]
  rw [mu_apply a (hV.preimage hr)] at HH
  obtain ⟨s,hs⟩ := ((lintegral_eq_zero_iff (sample_meas a (hV.preimage hr))).mp HH).exists
  exact (ne_of_gt (hp s)) hs

end Counterexample

universe u
abbrev Big (F : Type) := ULift.{u} (Set (ℕ → F))

lemma collision {F : Type} [Nonempty F] (s : CS (Big.{u} F → F)) : ∃ i j, i ≠ j ∧ rel s i j := by
  classical
  let : Countable s.1 := s.2
  obtain ⟨e,he⟩ := exists_injective_nat s.1
  let f (i : Big.{u} F) : ℕ → F := Function.extend e (fun k : s.1 => k.1 i) (fun _ => Classical.arbitrary F)
  by_contra h
  apply Function.cantor_injective (fun A : Set (ℕ → F) => f (ULift.up A))
  intro A B hAB
  have hr : rel s (ULift.up A) (ULift.up B) := by
    intro k hk
    have H := congrFun hAB (e ⟨k,hk⟩)
    simpa only [f, he.extend_apply] using H
  have hh : (ULift.up A : Big.{u} F) = ULift.up B := by
    by_contra hn
    exact h ⟨_,_,hn,hr⟩
  exact congrArg ULift.down hh

abbrev S := Equiv.Perm (Fin 3)
instance sTop : TopologicalSpace S := ⊥
instance sDisc : DiscreteTopology S := ⟨rfl⟩
instance sCompact : CompactSpace S := Finite.compactSpace

def a : S := Equiv.swap 0 1
def b : S := Equiv.swap 1 2

lemma a_ne : a ≠ 1 := by
  intro h
  have H := congrArg (fun p : S => p 0) h
  simp [a] at H

lemma b_conj : b * a * b⁻¹ ≠ a := by
  intro h
  have H := congrArg (fun p : S => p 0) h
  change b (a (b.symm 0)) = a 0 at H
  simp [a,b, Equiv.swap_apply_def] at H

end OMA.M462642

open OMA.M462642

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462642.main) := by
  intro h
  let I := Big.{0} S
  let H := G I S
  letI : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  have hN : IsClosed (N I S : Set H) := closed_N
  let : CompactSpace (N I S) := isCompact_iff_compactSpace.mp hN.isCompact
  have hv : ∀ ν : Measure (N I S), ν.IsHaarMeasure → ν.IsMulRightInvariant := compactRight _
  exact mu_not_right a_ne b_conj collision
    (h H (N I S) (by infer_instance) hN hv (mu a) (muProb a)
      (fun n hn => mu_left a ⟨n, hn⟩) (inj (fun _ => a)) (inj_mem _))
