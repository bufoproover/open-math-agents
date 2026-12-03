import OMAStatements.S_mo_426574

open OMA.S_mo_426574 Relation

namespace OMA.MexGraph

abbrev State := Finset ℕ

lemma exists_missing (s : State) : ∃ n : ℕ, n ∉ s := by
  refine ⟨s.sup id + 1, ?_⟩
  intro h
  have h' : s.sup id + 1 ≤ s.sup id := Finset.le_sup (f := id) h
  omega

noncomputable def height (s : State) : ℕ := Nat.find (exists_missing s)

lemma height_missing (s : State) : height s ∉ s := Nat.find_spec (exists_missing s)

lemma mem_of_lt_height {s : State} {n : ℕ} (h : n < height s) : n ∈ s := by
  classical
  by_contra hn
  exact (Nat.not_le_of_lt h) (Nat.find_min' (exists_missing s) hn)

lemma height_le {s : State} {n : ℕ} (h : n ∉ s) : height s ≤ n :=
  Nat.find_min' (exists_missing s) h

lemma height_eq {s : State} {n : ℕ} (hn : n ∉ s) (hs : ∀ k < n, k ∈ s) : height s = n := by
  refine le_antisymm (height_le hn) ?_
  by_contra! h
  exact height_missing s (hs _ h)

noncomputable def up (s : State) : State := insert (height s) s

def step (s t : State) : Prop := t = up s

lemma height_up (s : State) : height s < height (up s) := by
  by_contra! h
  apply height_missing (up s)
  rcases lt_or_eq_of_le h with h | h
  · exact Finset.mem_insert_of_mem (mem_of_lt_height h)
  · rw [h]
    exact Finset.mem_insert_self _ _

lemma height_step {s t : State} (h : step s t) : height s < height t := by
  obtain rfl : t = up s := h
  exact height_up s

lemma up_subset {s t : State} (h : step s t) : s ⊆ t := by
  obtain rfl : t = up s := h
  intro n hn
  exact Finset.mem_insert_of_mem hn

lemma ancestor_info {s t : State} (h : TransGen step s t) : height s < height t ∧ s ⊆ t := by
  induction h with
  | single h => exact ⟨height_step h, up_subset h⟩
  | tail _ h ih => exact ⟨ih.1.trans (height_step h), ih.2.trans (up_subset h)⟩

lemma fill_height (s : State) {n : ℕ} (hn : n ∉ s) : height (s ∪ Finset.range n) = n := by
  apply height_eq
  · simpa using hn
  · intro k hk
    simp [hk]

lemma reach_fill (s : State) (n : ℕ) (hn : n ∉ s) :
    ReflTransGen step s (s ∪ Finset.range n) := by
  generalize hd : n - height s = d
  induction d using Nat.strong_induction_on generalizing s with
  | h d ih =>
    have hle := height_le hn
    by_cases h : height s = n
    · have he : s ∪ Finset.range n = s := Finset.union_eq_left.mpr (by
        intro k hk
        apply mem_of_lt_height
        simpa [h] using hk)
      rw [he]
    · have hlt : height s < n := lt_of_le_of_ne hle h
      have hu : n ∉ up s := by simpa [up, Ne.symm h] using hn
      have hh := height_up s
      have he : up s ∪ Finset.range n = s ∪ Finset.range n := by
        ext k
        simp only [up, Finset.mem_union, Finset.mem_insert, Finset.mem_range]
        constructor
        · rintro ((rfl | hk) | hk)
          · exact Or.inr hlt
          · exact Or.inl hk
          · exact Or.inr hk
        · tauto
      rw [← he]
      exact (ih _ (by omega) (up s) hu rfl).head (show step s (up s) from rfl)

lemma ancestor_iff (s : State) (n : ℕ) :
    (∃ t, TransGen step s t ∧ height t = n) ↔ height s < n ∧ n ∉ s := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(ancestor_info ht).1, fun h => height_missing t ((ancestor_info ht).2 h)⟩
  · rintro ⟨hlt, hn⟩
    refine ⟨s ∪ Finset.range n, ?_, fill_height s hn⟩
    rcases (reflTransGen_iff_eq_or_transGen.mp (reach_fill s n hn)) with he | h
    · have hf := fill_height s hn
      have he' := congrArg height he
      omega
    · exact h

lemma connected_step (s t : State) : ReflTransGen (SymmGen step) s t := by
  let n := max (s.sup id) (t.sup id) + 1
  have hs : s ⊆ Finset.range n := by
    intro k hk
    have hh : k ≤ s.sup id := Finset.le_sup (f := id) hk
    exact Finset.mem_range.mpr (by dsimp [n]; omega)
  have ht : t ⊆ Finset.range n := by
    intro k hk
    have hh : k ≤ t.sup id := Finset.le_sup (f := id) hk
    exact Finset.mem_range.mpr (by dsimp [n]; omega)
  have hns : n ∉ s := fun h => (Nat.lt_irrefl n) (Finset.mem_range.mp (hs h))
  have hnt : n ∉ t := fun h => (Nat.lt_irrefl n) (Finset.mem_range.mp (ht h))
  have h1 := reach_fill s n hns
  have h2 := reach_fill t n hnt
  rw [Finset.union_eq_right.mpr hs] at h1
  rw [Finset.union_eq_right.mpr ht] at h2
  have lift : ReflTransGen step ≤ ReflTransGen (SymmGen step) :=
    ReflTransGen.mono (fun _ _ h => Or.inl h)
  exact (lift _ _ h1).trans (symm (lift _ _ h2))

noncomputable def factor (s : State) : ZFSet.{0} :=
  ZFSet.range (fun n : {n : ℕ // height s < n ∧ n ∉ s} => natCode n.val)

noncomputable def value (s : State) : ZFSet.{0} := (ZFSet.powerset^[s.card]) ∅

noncomputable def encode (s : State) : Node := (height s, value s, factor s)

lemma code_inj : Function.Injective natCode := by
  intro n m h
  have he : (n : Ordinal.{0}) = (m : Ordinal.{0}) := Ordinal.toZFSet_injective h
  exact_mod_cast he

lemma node_inj : Function.Injective nodeCode := by
  rintro ⟨n, x, i⟩ ⟨m, y, j⟩ h
  obtain ⟨hn, hij⟩ := ZFSet.pair_inj.mp h
  obtain ⟨hx, hi⟩ := ZFSet.pair_inj.mp hij
  change x = y at hx
  change i = j at hi
  have hm : n = m := code_inj hn
  subst m
  subst y
  subst j
  rfl

lemma mem_factor (s : State) (n : ℕ) : natCode n ∈ factor s ↔ height s < n ∧ n ∉ s := by
  rw [factor, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨k, hk⟩, he⟩
    obtain rfl := code_inj he
    exact hk
  · intro h
    exact ⟨⟨n, h⟩, rfl⟩

lemma encode_inj : Function.Injective encode := by
  classical
  intro s t h
  have hh : height s = height t := congrArg Prod.fst h
  have hf : factor s = factor t := congrArg (fun a : Node => a.2.2) h
  ext n
  rcases lt_trichotomy n (height s) with hl | he | hg
  · exact iff_of_true (mem_of_lt_height hl) (mem_of_lt_height (hh ▸ hl))
  · exact iff_of_false (he ▸ height_missing s) ((he.trans hh) ▸ height_missing t)
  · have hm := (mem_factor s n).symm.trans (hf ▸ mem_factor t n)
    rw [← hh] at hm
    simpa [hg] using not_congr hm

lemma value_up (s : State) : value (up s) = ZFSet.powerset (value s) := by
  rw [value, up, Finset.card_insert_of_notMem (height_missing s), Function.iterate_succ_apply', ← value]

noncomputable def vertices : ZFSet.{0} := ZFSet.range (nodeCode ∘ encode)

noncomputable def edges : ZFSet.{0} :=
  ZFSet.range (fun s => ZFSet.pair (nodeCode (encode s)) (nodeCode (encode (up s))))

noncomputable def realize (s : State) : Nodes vertices :=
  ⟨encode s, ZFSet.mem_range.mpr ⟨s, rfl⟩⟩

lemma realize_inj : Function.Injective realize :=
  fun _ _ h => encode_inj (congrArg Subtype.val h)

lemma realize_surj : Function.Surjective realize := by
  intro a
  obtain ⟨s, hs⟩ := ZFSet.mem_range.mp a.property
  exact ⟨s, Subtype.ext (node_inj hs)⟩

lemma adj_iff {s t : State} : (parentGraph vertices edges).Adj (realize s) (realize t) ↔ step s t := by
  change ZFSet.pair (nodeCode (encode s)) (nodeCode (encode t)) ∈ edges ↔ _
  rw [edges, ZFSet.mem_range]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨hs, ht⟩ := ZFSet.pair_inj.mp hr
    have he : r = s := encode_inj (node_inj hs)
    subst r
    exact (encode_inj (node_inj ht)).symm
  · intro h
    obtain rfl : t = up s := h
    exact ⟨s, rfl⟩

lemma trans_iff {s t : State} :
    TransGen (parentGraph vertices edges).Adj (realize s) (realize t) ↔ TransGen step s t := by
  let e := Equiv.ofBijective realize ⟨realize_inj, realize_surj⟩
  constructor
  · intro h
    have hp (a b : Nodes vertices) (hab : (parentGraph vertices edges).Adj a b) :
        step (e.symm a) (e.symm b) := by
      apply adj_iff.mp
      change (parentGraph vertices edges).Adj (e (e.symm a)) (e (e.symm b))
      simpa using hab
    have hh := TransGen.lift e.symm hp _ _ h
    change TransGen step (e.symm (e s)) (e.symm (e t)) at hh
    simpa using hh
  · exact TransGen.lift realize (fun _ _ h => adj_iff.mpr h) s t

lemma connected_realize (s t : State) :
    ReflTransGen (SymmGen (parentGraph vertices edges).Adj) (realize s) (realize t) := by
  apply ReflTransGen.lift realize _ s t (connected_step s t)
  rintro a b (h | h)
  · exact Or.inl (adj_iff.mpr h)
  · exact Or.inr (adj_iff.mpr h)

-- The branch of length k erases k-1, k-2, ..., 0 in that order.
def cut (s : State) (k j : ℕ) : State := s \ (Finset.range k \ Finset.range j)

lemma mem_cut {s : State} {k j x : ℕ} : x ∈ cut s k j ↔ x ∈ s ∧ (x < j ∨ k ≤ x) := by
  simp only [cut, Finset.mem_sdiff, Finset.mem_range]
  apply and_congr_right
  intro _
  omega

lemma cut_self (s : State) (k : ℕ) : cut s k k = s := by
  simp [cut]

lemma height_cut {s : State} {k j : ℕ} (hk : k ≤ height s) (hj : j < k) : height (cut s k j) = j := by
  apply height_eq
  · simp [mem_cut, Nat.not_le_of_lt hj]
  · intro i hi
    exact mem_cut.mpr ⟨mem_of_lt_height (by omega), Or.inl hi⟩

lemma cut_step {s : State} {k j : ℕ} (hk : k ≤ height s) (hj : j < k) :
    step (cut s k j) (cut s k (j+1)) := by
  change cut s k (j+1) = insert (height (cut s k j)) (cut s k j)
  rw [height_cut hk hj]
  have hm : j ∈ s := mem_of_lt_height (by omega)
  ext x
  simp only [Finset.mem_insert, mem_cut]
  by_cases h : x = j
  · subst x
    simp [hm]
  · simp only [h, false_or]
    apply and_congr_right
    intro _
    omega

noncomputable def branch (s : State) (k : ℕ) : ℕ → List (Nodes vertices)
  | 0 => []
  | j+1 => realize (cut s k j) :: branch s k j

lemma length_branch (s : State) (k j : ℕ) : (branch s k j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [branch, ih]

lemma mem_branch {s : State} {k j : ℕ} {a : Nodes vertices} (h : a ∈ branch s k j) :
    ∃ i < j, a = realize (cut s k i) := by
  induction j with
  | zero => simp [branch] at h
  | succ j ih =>
    rw [branch, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨j, Nat.lt_succ_self _, h⟩
    · obtain ⟨i, hi, he⟩ := ih h
      exact ⟨i, by omega, he⟩

lemma branch_path (s : State) {k : ℕ} (hk : k ≤ height s) {j : ℕ} (hj : j ≤ k) :
    PathBelow (parentGraph vertices edges) (realize (cut s k j)) (branch s k j) := by
  induction j with
  | zero => exact ⟨by simp [branch], .singleton _⟩
  | succ j ih =>
    obtain ⟨hn, hc⟩ := ih (by omega)
    constructor
    · rw [List.nodup_cons]
      refine ⟨?_, hn⟩
      intro hm
      obtain ⟨i, hi, he⟩ := mem_branch hm
      have hs : cut s k (j+1) = cut s k i := realize_inj he
      have hhi := height_cut hk (show i < k by omega)
      by_cases he' : j+1 = k
      · rw [he', cut_self] at hs
        rw [← hs] at hhi
        omega
      · have hhj := height_cut hk (show j+1 < k by omega)
        rw [hs] at hhj
        omega
    · exact .cons_cons (adj_iff.mpr (cut_step hk (by omega))) hc

lemma branch_disjoint (s : State) {j k : ℕ} (hj : j ≤ height s) (hk : k ≤ height s)
    (hne : j ≠ k) : List.Disjoint (branch s j j) (branch s k k) := by
  intro a h1 h2
  obtain ⟨i, hi, h1⟩ := mem_branch h1
  obtain ⟨l, hl, h2⟩ := mem_branch h2
  have he : cut s j i = cut s k l := realize_inj (h1.symm.trans h2)
  rcases lt_or_gt_of_ne hne with h | h
  · have hm : k-1 ∈ cut s j i := mem_cut.mpr ⟨mem_of_lt_height (by omega), Or.inr (by omega)⟩
    rw [he, mem_cut] at hm
    omega
  · have hm : j-1 ∈ cut s k l := mem_cut.mpr ⟨mem_of_lt_height (by omega), Or.inr (by omega)⟩
    rw [← he, mem_cut] at hm
    omega

lemma adj_height {a b : Nodes vertices} (h : (parentGraph vertices edges).Adj a b) :
    a.val.1 < b.val.1 := by
  obtain ⟨s, rfl⟩ := realize_surj a
  obtain ⟨t, rfl⟩ := realize_surj b
  exact height_step (adj_iff.mp h)

lemma length_bound (p : List (Nodes vertices)) (a : Nodes vertices)
    (h : List.IsChain (fun b c => (parentGraph vertices edges).Adj c b) (a :: p)) :
    p.length ≤ a.val.1 := by
  induction p generalizing a with
  | nil => simp
  | cons b p ih =>
    obtain ⟨hab, hb⟩ := List.isChain_cons_cons.mp h
    have hh := adj_height hab
    have hl := ih b hb
    simp only [List.length_cons]
    omega

end OMA.MexGraph

open OMA.MexGraph

theorem OMA.solution : type_of% @OMA.S_mo_426574.main := by
  refine ⟨vertices, edges, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨s, hs⟩ := ZFSet.mem_range.mp hz
    exact ⟨encode s, hs⟩
  · intro z hz
    obtain ⟨s, rfl⟩ := ZFSet.mem_range.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨(realize s).property, (realize (up s)).property⟩
  · intro a
    obtain ⟨s, rfl⟩ := realize_surj a
    intro h
    exact (Nat.lt_irrefl _) (ancestor_info (trans_iff.mp h)).1
  · intro a b c
    obtain ⟨s, rfl⟩ := realize_surj a
    obtain ⟨t, rfl⟩ := realize_surj b
    obtain ⟨u, rfl⟩ := realize_surj c
    intro h1 h2
    have ht : t = up s := adj_iff.mp h1
    have hu : u = up s := adj_iff.mp h2
    exact congrArg realize (ht.trans hu.symm)
  · intro a b
    obtain ⟨s, rfl⟩ := realize_surj a
    obtain ⟨t, rfl⟩ := realize_surj b
    exact connected_realize s t
  · intro a
    obtain ⟨s, rfl⟩ := realize_surj a
    refine ⟨⟨branch s (height s) (height s), ?_, length_branch _ _ _⟩, ?_⟩
    · simpa only [cut_self] using branch_path s (k := height s) le_rfl le_rfl
    · exact fun p h => length_bound p _ h.2
  · intro a
    obtain ⟨s, rfl⟩ := realize_surj a
    change ∃ p : Fin (height s) → List (Nodes vertices), _
    refine ⟨fun k => branch s k.val k.val, ?_, ?_⟩
    · intro k
      refine ⟨?_, length_branch _ _ _⟩
      simpa only [cut_self] using branch_path s k.isLt.le le_rfl
    · intro j k hjk
      exact branch_disjoint s j.isLt.le k.isLt.le (fun h => hjk (Fin.ext h))
  · intro n
    refine ⟨realize (Finset.range n), ?_⟩
    apply height_eq <;> simp
  · intro a b
    obtain ⟨s, rfl⟩ := realize_surj a
    obtain ⟨t, rfl⟩ := realize_surj b
    intro h
    have ht : t = up s := adj_iff.mp h
    subst t
    exact value_up s
  · intro a z
    obtain ⟨s, rfl⟩ := realize_surj a
    change z ∈ factor s ↔ _
    constructor
    · intro h
      obtain ⟨⟨n, hn⟩, rfl⟩ := ZFSet.mem_range.mp h
      obtain ⟨t, ht, he⟩ := (ancestor_iff s n).mpr hn
      exact ⟨realize t, trans_iff.mpr ht, congrArg natCode he.symm⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨t, rfl⟩ := realize_surj b
      apply (mem_factor _ _).mpr
      exact (ancestor_iff s (height t)).mp ⟨t, trans_iff.mp hb, rfl⟩