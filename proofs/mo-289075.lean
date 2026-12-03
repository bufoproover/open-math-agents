import OMAStatements.S_mo_289075

open Set TopologicalSpace

namespace OMA.Junnila

universe u

-- Junnila's layered space, with countably many copies of each finite-test coordinate.
abbrev Layer (B : Type u) : ℕ → Type u
  | 0 => B
  | n + 1 => Finset (ℕ × Set (Layer B n))

abbrev Space (B : Type*) := Sigma (Layer B)

def Match {A : Type*} (x : A) (s w : Finset (ℕ × Set A)) : Prop :=
  ∀ a ∈ s, a ∈ w ↔ x ∈ a.2

instance jTopology (B : Type*) : TopologicalSpace (Space B) where
  IsOpen U := ∀ n (x : Layer B n), Sigma.mk n x ∈ U →
    ∃ s, ∀ w, Match x s w → Sigma.mk (n + 1) w ∈ U
  isOpen_univ := by
    intro n x hx
    exact ⟨∅, fun _ _ => mem_univ _⟩
  isOpen_inter := by
    classical
    intro U V hU hV n x hx
    obtain ⟨s, hs⟩ := hU n x hx.1
    obtain ⟨t, ht⟩ := hV n x hx.2
    exact ⟨s ∪ t, fun w hw => ⟨hs w fun a ha => hw a (Finset.mem_union_left _ ha),
      ht w fun a ha => hw a (Finset.mem_union_right _ ha)⟩⟩
  isOpen_sUnion := by
    intro S hS n x hx
    obtain ⟨U, hU, hx⟩ := mem_sUnion.mp hx
    obtain ⟨s, hs⟩ := hS U hU n x hx
    exact ⟨s, fun w hw => mem_sUnion_of_mem (hs w hw) hU⟩

lemma open_iff {B : Type*} {U : Set (Space B)} : IsOpen U ↔
    ∀ n (x : Layer B n), Sigma.mk n x ∈ U →
      ∃ s, ∀ w, Match x s w → Sigma.mk (n + 1) w ∈ U := Iff.rfl

def Split {B : Type*} (S F : Set (Space B)) : (n : ℕ) → Set (Layer B n)
  | 0 => {x | Sigma.mk 0 x ∈ S}
  | n + 1 => {w | Sigma.mk (n + 1) w ∈ S ∨
    (0, Split S F n) ∈ w ∧ Sigma.mk (n + 1) w ∉ F}

def Region {B : Type*} (S F : Set (Space B)) : Set (Space B) :=
  {p | p.2 ∈ Split S F p.1}

lemma region_spec {B : Type*} {S F : Set (Space B)} (h : Disjoint S F) :
    S ⊆ Region S F ∧ F ⊆ (Region S F)ᶜ := by
  constructor
  · rintro ⟨n, x⟩ hx
    cases n with
    | zero => exact hx
    | succ n => exact Or.inl hx
  · rintro ⟨n, x⟩ hx
    have hn : Sigma.mk n x ∉ S := fun hs => Set.disjoint_left.mp h hs hx
    cases n with
    | zero => exact hn
    | succ n => exact fun hr => hr.elim hn (fun hr => hr.2 hx)

lemma normal (B : Type*) : NormalSpace (Space B) := by
  classical
  constructor
  intro S F hS hF hSF
  obtain ⟨hSR, hFR⟩ := region_spec hSF
  refine ⟨Region S F, (Region S F)ᶜ, ?_, ?_, hSR, hFR, disjoint_compl_right⟩
  · apply open_iff.mpr
    intro n x hx
    have hxF : Sigma.mk n x ∈ Fᶜ := fun h => hFR h hx
    obtain ⟨s, hs⟩ := open_iff.mp hF.isOpen_compl n x hxF
    refine ⟨insert (0, Split S F n) s, fun w hw => Or.inr ⟨?_, ?_⟩⟩
    · exact (hw _ (Finset.mem_insert_self _ _)).mpr hx
    · exact hs w (fun a ha => hw a (Finset.mem_insert_of_mem ha))
  · apply open_iff.mpr
    intro n x hx
    have hxS : Sigma.mk n x ∈ Sᶜ := fun h => hx (hSR h)
    obtain ⟨s, hs⟩ := open_iff.mp hS.isOpen_compl n x hxS
    refine ⟨insert (0, Split S F n) s, fun w hw hz => ?_⟩
    rcases hz with hz | hz
    · exact hs w (fun a ha => hw a (Finset.mem_insert_of_mem ha)) hz
    · exact hx ((hw _ (Finset.mem_insert_self _ _)).mp hz.1)

def weight {B : Type*} : Space B → ℕ
  | ⟨0, _⟩ => 0
  | ⟨_ + 1, w⟩ => w.card

lemma large {A : Type*} (k : ℕ) : ∃ s : Finset (ℕ × Set A),
    ∀ (x : A) w, Match x s w → k < w.card := by
  let e : ℕ ↪ ℕ × Set A := ⟨fun i => (i, univ), fun _ _ h => congrArg Prod.fst h⟩
  refine ⟨(Finset.range (k + 1)).map e, fun x w hw => ?_⟩
  have hsub : (Finset.range (k + 1)).map e ⊆ w := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
    exact (hw _ ha).mpr (mem_univ x)
  have h := Finset.card_le_card hsub
  simpa using h

def nbr {B : Type*} (k : ℕ) (p : Space B) : Set (Space B) :=
  {q | q = p ∨ p.1 < q.1 ∧ k < weight q}

lemma nbr_open {B : Type*} (k : ℕ) (p : Space B) : IsOpen (nbr k p) := by
  apply open_iff.mpr
  intro n x hx
  obtain ⟨s, hs⟩ := large (A := Layer B n) k
  refine ⟨s, fun w hw => Or.inr ⟨?_, hs x w hw⟩⟩
  change Sigma.mk n x = p ∨ p.1 < n ∧ _ at hx
  rcases hx with h | h
  · rw [← h]
    exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt h.1

lemma tOne (B : Type*) : T1Space (Space B) := by
  constructor
  intro p
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro q hq
  refine Filter.mem_of_superset ((nbr_open (weight p) q).mem_nhds (Or.inl rfl)) ?_
  intro z hz he
  have he' : z = p := he
  subst z
  exact hz.elim (fun he => hq he.symm) (fun he => (lt_irrefl _) he.2)

lemma diagonal_g (B : Type*) : IsGδ (diagonal (Space B)) := by
  let V : ℕ → Set (Space B × Space B) := fun k => ⋃ p : Space B, nbr k p ×ˢ nbr k p
  have hV (k : ℕ) : IsOpen (V k) := isOpen_iUnion fun p => (nbr_open k p).prod (nbr_open k p)
  have he : diagonal (Space B) = ⋂ k, V k := by
    ext ⟨x, y⟩
    constructor
    · intro h
      have hxy : x = y := h
      subst y
      exact mem_iInter.mpr fun k => mem_iUnion.mpr ⟨x, Or.inl rfl, Or.inl rfl⟩
    · intro h
      let k := max (weight x) (weight y)
      obtain ⟨p, hx, hy⟩ := mem_iUnion.mp (mem_iInter.mp h k : _ ∈ V k)
      change x = p ∨ p.1 < x.1 ∧ k < weight x at hx
      change y = p ∨ p.1 < y.1 ∧ k < weight y at hy
      exact (hx.resolve_right fun h => (not_lt_of_ge (le_max_left _ _)) h.2).trans
        (hy.resolve_right fun h => (not_lt_of_ge (le_max_right _ _)) h.2).symm
  rw [he]
  exact IsGδ.iInter fun k => (hV k).isGδ

def Conflict {A : Type*} (s t : Finset A) (p q : A → Prop) : Prop :=
  ∃ a, a ∈ s ∧ a ∈ t ∧ ¬ (p a ↔ q a)

-- Group by a conflicting coordinate, then erase that coordinate within each group.
lemma countable_bounded {I A : Type*} (P : I → A → Prop) (n : ℕ)
    (s : I → Finset A) (D : Set I) (hb : ∀ i ∈ D, (s i).card ≤ n)
    (h : D.Pairwise fun i j => Conflict (s i) (s j) (P i) (P j)) : D.Countable := by
  classical
  induction n generalizing s D with
  | zero =>
    apply Set.Subsingleton.countable
    intro i hi j hj
    by_contra hij
    obtain ⟨a, ha, _, _⟩ := h hi hj hij
    exact (Nat.not_lt_zero _) (lt_of_lt_of_le (Finset.card_pos.mpr ⟨a, ha⟩) (hb i hi))
  | succ n ih =>
    obtain rfl | ⟨i₀, hi₀⟩ := D.eq_empty_or_nonempty
    · exact countable_empty
    let V : ↥(s i₀) → Set I := fun a => {i | i ∈ D ∧ a.val ∈ s i ∧ ¬ (P i a.val ↔ P i₀ a.val)}
    have hV (a : ↥(s i₀)) : (V a).Countable := by
      apply ih (fun i => (s i).erase a.val) (V a)
      · intro i hi
        have hc := Finset.card_erase_add_one hi.2.1
        have hn := hb i hi.1
        omega
      · intro i hi j hj hij
        obtain ⟨b, hbi, hbj, hbP⟩ := h hi.1 hj.1 hij
        have hne : b ≠ a.val := by
          rintro rfl
          have hi' := hi.2.2
          have hj' := hj.2.2
          tauto
        exact ⟨b, Finset.mem_erase.mpr ⟨hne, hbi⟩, Finset.mem_erase.mpr ⟨hne, hbj⟩, hbP⟩
    apply ((countable_singleton i₀).union (countable_iUnion hV)).mono
    intro i hi
    by_cases he : i = i₀
    · exact Or.inl he
    · obtain ⟨a, ha, ha₀, hP⟩ := h hi hi₀ he
      exact Or.inr (mem_iUnion.mpr ⟨⟨a, ha₀⟩, hi, ha, hP⟩)

lemma countable_conflict {I A : Type*} (P : I → A → Prop) (s : I → Finset A)
    (h : Pairwise fun i j => Conflict (s i) (s j) (P i) (P j)) : Countable I := by
  rw [← Set.countable_univ_iff]
  let D : ℕ → Set I := fun n => {i | (s i).card ≤ n}
  apply (countable_iUnion (t := D) fun n => countable_bounded P n s (D n)
    (fun _ hi => hi) (fun _ _ _ _ hne => h hne)).mono
  intro i _
  exact mem_iUnion.mpr ⟨(s i).card, show (s i).card ≤ (s i).card from le_rfl⟩

lemma compatible {A : Type*} (s t : Finset A) (p q : A → Prop)
    (h : ¬ Conflict s t p q) :
    ∃ w : Finset A, (∀ a ∈ s, a ∈ w ↔ p a) ∧ (∀ a ∈ t, a ∈ w ↔ q a) := by
  classical
  have he (a : A) (hs : a ∈ s) (ht : a ∈ t) : p a ↔ q a :=
    by_contradiction fun hn => h ⟨a, hs, ht, hn⟩
  refine ⟨s.filter p ∪ t.filter q, ?_, ?_⟩
  · intro a ha
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.right (fun h => (he a ha h.1).mpr h.2), fun hp => Or.inl ⟨ha, hp⟩⟩
  · intro a ha
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim (fun h => (he a h.1 ha).mp h.2) And.right, fun hp => Or.inr ⟨ha, hp⟩⟩

lemma ccc {B I : Type*} (V : I → Set (Space B)) (D : Set I)
    (ho : ∀ i ∈ D, IsOpen (V i)) (hn : ∀ i ∈ D, (V i).Nonempty)
    (hd : D.PairwiseDisjoint V) : D.Countable := by
  have hp' (i : D) : ∃ p, p ∈ V i := hn i i.property
  choose p hp using hp'
  let E (n : ℕ) : Set D := {i | (p i).1 = n}
  have he (n : ℕ) : (E n).Countable := by
    have hx (i : E n) : ∃ x : Layer B n, Sigma.mk n x ∈ V i.val.val := by
      rcases hi : p i.val with ⟨m, x⟩
      have hm : m = n := (congrArg Sigma.fst hi).symm.trans i.property
      subst m
      refine ⟨x, ?_⟩
      rw [← hi]
      exact hp i.val
    choose a ha using hx
    have ht' (i : E n) := open_iff.mp (ho i.val.val i.val.property) n (a i) (ha i)
    choose t ht using ht'
    apply countable_conflict (fun i b => a i ∈ b.2) t
    intro i j hij
    by_contra h
    obtain ⟨w, hi, hj⟩ := compatible _ _ _ _ h
    exact Set.disjoint_left.mp (hd i.val.property j.val.property
      (fun hh => hij (Subtype.ext (Subtype.ext hh)))) (ht i w hi) (ht j w hj)
  change Countable ↥D
  rw [← Set.countable_univ_iff]
  apply (countable_iUnion he).mono
  intro i _
  exact mem_iUnion.mpr ⟨(p i).1, show (p i).1 = (p i).1 from rfl⟩

lemma second_of_ccc {A : Type*} [PseudoMetricSpace A]
    (hc : ∀ (V : A → Set A) (D : Set A),
      (∀ i ∈ D, IsOpen (V i)) → (∀ i ∈ D, (V i).Nonempty) →
      D.PairwiseDisjoint V → D.Countable) : SecondCountableTopology A := by
  apply Metric.secondCountable_of_almost_dense_set
  intro ε hε
  let S : Set (Set A) := {D | D.Pairwise fun x y => ε < dist x y}
  obtain ⟨D, hD, hmax⟩ := zorn_subset S (by
    intro C hCS hC
    refine ⟨⋃₀ C, ?_, fun _ h => subset_sUnion_of_mem h⟩
    intro x hx y hy hxy
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
    obtain ⟨V, hV, hyV⟩ := mem_sUnion.mp hy
    rcases hC.total hU hV with hUV | hVU
    · exact hCS hV (hUV hxU) hyV hxy
    · exact hCS hU hxU (hVU hyV) hxy)
  have hCD : D.Countable := by
    apply hc (fun x => Metric.ball x (ε / 2)) D
      (fun _ _ => Metric.isOpen_ball) (fun x _ => ⟨x, Metric.mem_ball_self (by linarith)⟩)
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro z hzx hzy
    have h₁ := Metric.mem_ball.mp hzx
    have h₂ := Metric.mem_ball.mp hzy
    have h₃ := dist_triangle x z y
    rw [dist_comm x z] at h₃
    have h₄ : ε < dist x y := hD hx hy hxy
    linarith
  refine ⟨D, hCD, fun x => ?_⟩
  by_contra! h
  have hx : x ∉ D := by
    intro hx
    exact (lt_irrefl ε) (lt_of_lt_of_le (h x hx) (by simpa using hε.le))
  have hi : insert x D ∈ S := by
    intro a ha b hb hab
    rcases mem_insert_iff.mp ha with ha' | ha'
    · subst a
      rcases mem_insert_iff.mp hb with hb' | hb'
      · exact (hab hb'.symm).elim
      · exact h b hb'
    · rcases mem_insert_iff.mp hb with hb' | hb'
      · subst b
        rw [dist_comm]
        exact h a ha'
      · exact hD ha' hb' hab
  exact hx (hmax hi (subset_insert x D) (mem_insert x D))

lemma no_inj_of_second {A : Type*} [TopologicalSpace A] [T1Space A] [SecondCountableTopology A]
    (f : Set (Set ℕ) → A) (hf : Function.Injective f) : False := by
  obtain ⟨b, hb⟩ := exists_seq_basis A
  let g : Set (Set ℕ) → Set ℕ := fun x => {n | f x ∈ b n}
  have hg : Function.Injective g := by
    intro x y hxy
    by_contra hn
    have hy : f y ∉ ({f x} : Set A) := fun h => hn (hf h).symm
    obtain ⟨U, ⟨n, rfl⟩, hny, hnsub⟩ := hb.exists_subset_of_mem_open hy isClosed_singleton.isOpen_compl
    have h : n ∈ g y := hny
    rw [← hxy] at h
    exact hnsub h rfl
  exact Function.cantor_surjective (Function.invFun g) (Function.invFun_surjective hg)

lemma no_coarser (B : Type*) (f : Set (Set ℕ) → B) (hf : Function.Injective f)
    (s : TopologicalSpace (Space B)) (hm : @MetrizableSpace (Space B) s)
    (h : @Continuous (Space B) (Space B) (jTopology B) s id) : False := by
  letI : TopologicalSpace (Space B) := s
  letI : MetrizableSpace (Space B) := hm
  letI : MetricSpace (Space B) := metrizableSpaceMetric _
  haveI : SecondCountableTopology (Space B) := by
    apply second_of_ccc
    intro V D ho hn hd
    exact ccc V D (fun i hi =>
      @Continuous.isOpen_preimage (Space B) (Space B) (jTopology B) s id h (V i) (ho i hi)) hn hd
  apply no_inj_of_second (fun x => (Sigma.mk 0 (f x) : Space B))
  intro x y he
  exact hf (eq_of_heq (Sigma.mk.inj he).2)

end OMA.Junnila

open OMA.Junnila

theorem OMA.solution : type_of% @OMA.S_mo_289075.main := by
  refine ⟨Space (ULift (Set (Set ℕ))), jTopology _, normal _, tOne _, diagonal_g _, ?_⟩
  rintro ⟨s, hm, h⟩
  exact no_coarser _ ULift.up ULift.up_injective s hm h
