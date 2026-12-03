import OMAStatements.S_mo_370527

namespace OMA.LeafBoundary

open Set SimpleGraph OMA.S_mo_370527

variable {V : Type*} {H G : SimpleGraph V} {s t : Set V}

abbrev border (H : SimpleGraph V) (s : Set V) := externalBoundary H s

def seen (H : SimpleGraph V) (s : Set V) : Set V := s ∪ border H s

def dead (H : SimpleGraph V) (s : Set V) : Set V :=
  {v | v ∈ border H s ∧ H.neighborSet v ⊆ seen H s}

def fresh (H : SimpleGraph V) (s : Set V) (v : V) : Set V := H.neighborSet v \ seen H s

lemma mem_border {v : V} : v ∈ border H s ↔ v ∉ s ∧ ∃ w ∈ s, H.Adj v w := Iff.rfl

lemma mem_seen {v : V} : v ∈ seen H s ↔ v ∈ s ∨ ∃ w ∈ s, H.Adj v w := by
  classical
  change (v ∈ s ∨ v ∈ border H s) ↔ _
  rw [mem_border]
  tauto

lemma seen_mono (hst : s ⊆ t) : seen H s ⊆ seen H t := by
  intro v hv
  rcases mem_seen.mp hv with h | ⟨w, hw, ha⟩
  · exact mem_seen.mpr (Or.inl (hst h))
  · exact mem_seen.mpr (Or.inr ⟨w, hst hw, ha⟩)

lemma neighbor_seen {v w : V} (ha : H.Adj v w) (hw : w ∈ s) : v ∈ seen H s :=
  mem_seen.mpr (Or.inr ⟨w, hw, ha⟩)

lemma singleton_conn (v : V) : (H.induce ({v} : Set V)).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ⟨⟨v, by simp⟩⟩⟩
  intro a b
  rw [Subsingleton.elim b a]

lemma grow_conn (hc : (H.induce s).Connected) (hs : s ⊆ t) (ht : t ⊆ seen H s) :
    (H.induce t).Connected := by
  let f : H.induce s →g H.induce t := ⟨fun v => ⟨v, hs v.property⟩, fun h => h⟩
  obtain ⟨r⟩ := hc.nonempty
  let a := f r
  have path (v : t) : (H.induce t).Reachable v a := by
    rcases mem_seen.mp (ht v.property) with h | ⟨w, hw, ha⟩
    · exact (hc ⟨v, h⟩ r).map f
    · have e : (H.induce t).Adj v (f ⟨w, hw⟩) := ha
      exact e.reachable.trans ((hc ⟨w, hw⟩ r).map f)
  rw [SimpleGraph.connected_iff]
  exact ⟨fun v w => (path v).trans (path w).symm, ⟨a⟩⟩

lemma closed_eq (hc : H.Connected) (hs : s.Nonempty) (h : seen H s ⊆ s) : s = univ := by
  have along {a b : V} (p : H.Walk a b) : a ∈ s → b ∈ s := by
    induction p with
    | nil => exact id
    | cons e _ ih => exact fun ha => ih (h (neighbor_seen e.symm ha))
  obtain ⟨r, hr⟩ := hs
  exact Set.eq_univ_of_forall fun v => (hc r v).elim fun p => along p hr

lemma find_live (hc : H.Connected) (hs : s.Nonempty) (h : seen H s ≠ univ) :
    ∃ x ∈ border H s, (fresh H s x).Nonempty := by
  classical
  by_contra hn
  apply h (closed_eq hc (hs.mono subset_union_left) ?_)
  intro v hv
  rcases mem_seen.mp hv with hv | ⟨w, hw, ha⟩
  · exact hv
  by_contra hn'
  rcases hw with hw | hw
  · exact hn' (neighbor_seen ha hw)
  · exact hn ⟨w, hw, v, ha.symm, hn'⟩

lemma retain_border (hst : s ⊆ t) {v : V} (hv : v ∈ border H s) (hvt : v ∉ t) :
    v ∈ border H t := by
  obtain ⟨_, w, hw, ha⟩ := mem_border.mp hv
  exact mem_border.mpr ⟨hvt, w, hst hw, ha⟩

lemma retain_dead (hst : s ⊆ t) {x : V} (hl : (fresh H s x).Nonempty)
    (ht : ∀ v ∈ border H s, v ≠ x → v ∉ t) : dead H s ⊆ dead H t := by
  intro v hv
  change v ∈ border H s ∧ H.neighborSet v ⊆ seen H s at hv
  have hn : v ≠ x := by
    rintro rfl
    obtain ⟨y, hy, hy'⟩ := hl
    exact hy' (hv.2 hy)
  exact ⟨retain_border hst hv.1 (ht v hv.1 hn), hv.2.trans (seen_mono hst)⟩

variable [Finite V]

lemma max_set (P : Set V → Prop) (h : ∃ s, P s) :
    ∃ s, P s ∧ ∀ t, P t → t.ncard ≤ s.ncard := by
  let := Fintype.ofFinite V
  exact Set.exists_max_image {s | P s} Set.ncard (Set.toFinite _) h

lemma card_seen (H : SimpleGraph V) (s : Set V) :
    (seen H s).ncard = s.ncard + (border H s).ncard :=
  Set.ncard_union_eq (Set.disjoint_left.mpr fun _ hv hb => (mem_border.mp hb).1 hv)

lemma card_insert {v : V} (h : v ∉ s) : (insert v s).ncard = s.ncard + 1 :=
  Set.ncard_insert_of_notMem h

lemma card_erase {v : V} (h : v ∈ s) : (s \ {v}).ncard + 1 = s.ncard := by
  have e := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr h)
  simpa using e

lemma gain_border (hst : s ⊆ t) {x : V} (hx : x ∈ border H s)
    (ht : ∀ v ∈ border H s, v ≠ x → v ∉ t) {k : Set V}
    (hk : k ⊆ border H t) (hk' : ∀ v ∈ k, v ∉ seen H s) :
    (border H s).ncard + k.ncard ≤ (border H t).ncard + 1 := by
  have hd : Disjoint (border H s \ {x}) k :=
    Set.disjoint_left.mpr fun v hv hv' => hk' v hv' (Or.inr hv.1)
  have hm : (border H s \ {x}) ∪ k ⊆ border H t := by
    rintro v (hv | hv)
    · exact retain_border hst hv.1 (ht v hv.1 (by simpa using hv.2))
    · exact hk hv
  have he := card_erase hx
  have hu := Set.ncard_union_eq hd
  have hh := Set.ncard_le_ncard hm
  omega

lemma fresh_single {x y : V} (hy : y ∈ fresh H s x) (h : (fresh H s x).ncard ≤ 1) :
    fresh H s x ⊆ {y} := by
  intro z hz
  by_contra hn
  have hh : ({y, z} : Set V) ⊆ fresh H s x := by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hy, hz⟩
  have hc := Set.ncard_le_ncard hh
  have hh' : y ∉ ({z} : Set V) := by simpa [eq_comm] using hn
  rw [card_insert hh', Set.ncard_singleton] at hc
  omega

lemma enlarge (hc : (H.induce s).Connected) (hH : H.Connected)
    (hdeg : ∀ v, 4 ≤ (H.neighborSet v).ncard) (hu : seen H s ≠ univ)
    (hp : s.ncard ≤ 2 * (border H s).ncard + (dead H s).ncard) :
    ∃ t, (H.induce t).Connected ∧ s.ncard < t.ncard ∧
      t.ncard ≤ 2 * (border H t).ncard + (dead H t).ncard := by
  classical
  have hs : s.Nonempty := by obtain ⟨v⟩ := hc.nonempty; exact ⟨v, v.property⟩
  by_cases heavy : ∃ x ∈ border H s, 2 ≤ (fresh H s x).ncard
  · obtain ⟨x, hx, hk⟩ := heavy
    have hl : (fresh H s x).Nonempty := by
      by_contra hh
      rw [Set.not_nonempty_iff_eq_empty.mp hh, Set.ncard_empty] at hk
      omega
    let t := insert x s
    have hst : s ⊆ t := Set.subset_insert _ _
    have ht : ∀ v ∈ border H s, v ≠ x → v ∉ t := by
      intro v hv hn
      simpa [t, hn] using (mem_border.mp hv).1
    have hxt : x ∈ t := Set.mem_insert _ _
    have hkt : fresh H s x ⊆ border H t := by
      rintro v ⟨hv, hn⟩
      exact mem_border.mpr ⟨fun hm => hn (by
        rcases hm with e | e
        · exact e.symm ▸ (Or.inr hx : x ∈ seen H s)
        · exact Or.inl e), x, hxt, SimpleGraph.Adj.symm hv⟩
    have hb := gain_border hst hx ht hkt (fun _ hv => hv.2)
    have hd := Set.ncard_le_ncard (retain_dead hst hl ht)
    have hcard : t.ncard = s.ncard + 1 := card_insert (mem_border.mp hx).1
    refine ⟨t, grow_conn hc hst ?_, by omega, by omega⟩
    exact Set.insert_subset (Or.inr hx) subset_union_left
  push Not at heavy
  obtain ⟨x, hx, y, hy⟩ := find_live hH hs hu
  have hy' : y ∉ seen H s := hy.2
  have hxy : H.Adj y x := SimpleGraph.Adj.symm hy.1
  let t := insert x s
  have hst : s ⊆ t := Set.subset_insert _ _
  have hts : t ⊆ seen H s := Set.insert_subset (Or.inr hx) subset_union_left
  have hct := grow_conn hc hst hts
  have hxt : x ∈ t := Set.mem_insert _ _
  have hyt : y ∉ t := fun hm => hy' (hts hm)
  have hys : y ∈ seen H t := neighbor_seen hxy hxt
  have hcard : t.ncard = s.ncard + 1 := card_insert (mem_border.mp hx).1
  by_cases shared : ∃ z ∈ border H s, z ≠ x ∧ H.Adj z y
  · obtain ⟨z, hz, hzx, hzy⟩ := shared
    have ht : ∀ v ∈ border H s, v ≠ x → v ∉ t := by
      intro v hv hn
      simpa [t, hn] using (mem_border.mp hv).1
    have hkt : ({y} : Set V) ⊆ border H t :=
      Set.singleton_subset_iff.mpr (mem_border.mpr ⟨hyt, x, hxt, hxy⟩)
    have hb := gain_border hst hx ht hkt (by simpa using hy')
    rw [Set.ncard_singleton] at hb
    have hzn : z ∉ dead H s := fun hz' => hy' (hz'.2 hzy)
    have hzd : z ∈ dead H t := by
      refine ⟨retain_border hst hz (ht z hz hzx), ?_⟩
      intro w hw
      by_cases hws : w ∈ seen H s
      · exact seen_mono hst hws
      · have hw' : w ∈ ({y} : Set V) :=
          fresh_single (H := H) (s := s) (x := z) ⟨hzy, hy'⟩ (by have := heavy z hz; omega) ⟨hw, hws⟩
        simpa [Set.mem_singleton_iff.mp hw'] using hys
    have hd := Set.ncard_le_ncard (Set.insert_subset hzd (retain_dead hst ⟨y, hy⟩ ht))
    rw [card_insert hzn] at hd
    exact ⟨t, hct, by omega, by omega⟩
  · push Not at shared
    let u := insert y t
    have htu : t ⊆ u := Set.subset_insert _ _
    have hsu := hst.trans htu
    have hu' : u ⊆ seen H t := Set.insert_subset hys subset_union_left
    have hcu := grow_conn hct htu hu'
    have huy : y ∈ u := Set.mem_insert _ _
    have huv : ∀ v ∈ border H s, v ≠ x → v ∉ u := by
      intro v hv hn hm
      have hny : v ≠ y := fun e => hy' (e ▸ (Or.inr hv : v ∈ seen H s))
      exact (mem_border.mp hv).1 (by simpa [u, t, hny, hn] using hm)
    have hn : H.neighborSet y ⊆ insert x (fresh H s y) := by
      intro v hv
      by_cases hs' : v ∈ seen H s
      · rcases hs' with hvs | hvb
        · exact False.elim (hy' (neighbor_seen hv hvs))
        · by_cases e : v = x
          · exact Or.inl e
          · exact False.elim (shared v hvb e (SimpleGraph.Adj.symm hv))
      · exact Or.inr ⟨hv, hs'⟩
    have hk : 2 ≤ (fresh H s y).ncard := by
      have h1 := Set.ncard_le_ncard hn
      have h2 : (insert x (fresh H s y)).ncard ≤ (fresh H s y).ncard + 1 :=
        Set.ncard_insert_le _ _
      have h3 := hdeg y
      omega
    have hku : fresh H s y ⊆ border H u := by
      rintro v ⟨hv, hvs⟩
      have hvy : v ≠ y := (SimpleGraph.Adj.ne hv).symm
      exact mem_border.mpr ⟨fun hm => hvs (hts (by simpa [u, hvy] using hm)), y, huy,
        SimpleGraph.Adj.symm hv⟩
    have hb := gain_border hsu hx huv hku (fun _ hv => hv.2)
    have hd := Set.ncard_le_ncard (retain_dead hsu ⟨y, hy⟩ huv)
    have hcard' : u.ncard = t.ncard + 1 := card_insert hyt
    exact ⟨u, hcu, by omega, by omega⟩

lemma large_dom (hc : H.Connected) (hdeg : ∀ v, 4 ≤ (H.neighborSet v).ncard) :
    ∃ s, (H.induce s).Connected ∧ seen H s = univ ∧ Nat.card V ≤ 4 * (border H s).ncard := by
  let P := fun s : Set V => (H.induce s).Connected ∧
    s.ncard ≤ 2 * (border H s).ncard + (dead H s).ncard
  have hP : ∃ s, P s := by
    obtain ⟨r⟩ := hc.nonempty
    refine ⟨{r}, singleton_conn r, ?_⟩
    have hn : H.neighborSet r ⊆ border H {r} := by
      intro v hv
      exact mem_border.mpr ⟨by simpa using (SimpleGraph.Adj.ne hv).symm, r, by simp,
        SimpleGraph.Adj.symm hv⟩
    have h1 := Set.ncard_le_ncard hn
    have h2 := hdeg r
    rw [Set.ncard_singleton]
    omega
  obtain ⟨s, ⟨hs, hp⟩, hm⟩ := max_set P hP
  have hseen : seen H s = univ := by
    by_contra hn
    obtain ⟨t, ht, hlt, hp'⟩ := enlarge hs hc hdeg hn hp
    exact (not_lt_of_ge (hm t ⟨ht, hp'⟩)) hlt
  refine ⟨s, hs, hseen, ?_⟩
  have h1 := card_seen H s
  rw [hseen, Set.ncard_univ] at h1
  have h2 : (dead H s).ncard ≤ (border H s).ncard :=
    Set.ncard_le_ncard (fun _ hd => hd.1)
  omega

lemma split_border (hc : (H.induce s).Connected) (hs : seen H s = univ)
    (hn : ∀ v, (G.neighborSet v).Nonempty) :
    ∃ t, (H.induce t).Connected ∧ (border H s).ncard ≤ 2 * (border G t).ncard := by
  classical
  let b := border H s
  let P := fun i : Set V => i ⊆ b ∧ ∀ v ∈ i, ∀ w ∈ i, ¬ G.Adj v w
  obtain ⟨i, ⟨hi, hind⟩, hm⟩ := max_set P ⟨∅, Set.empty_subset _, by simp⟩
  have hbi : b \ i ⊆ border G (s ∪ i) := by
    intro v hv
    have hv' : v ∉ s := (mem_border.mp hv.1).1
    refine mem_border.mpr ⟨fun h => h.elim hv' hv.2, ?_⟩
    by_contra hadj
    have ha : ∀ w ∈ i, ¬ G.Adj v w := fun w hw e => hadj ⟨w, Or.inr hw, e⟩
    have hi' : P (insert v i) := by
      refine ⟨Set.insert_subset hv.1 hi, ?_⟩
      intro a ha' c hc'
      rcases Set.mem_insert_iff.mp ha' with rfl | hai
      · rcases Set.mem_insert_iff.mp hc' with rfl | hci
        · exact G.irrefl
        · exact ha c hci
      · rcases Set.mem_insert_iff.mp hc' with rfl | hci
        · exact fun e => ha a hai e.symm
        · exact hind a hai c hci
    have hl := hm _ hi'
    rw [card_insert hv.2] at hl
    omega
  have hib : i ⊆ border G iᶜ := by
    intro v hv
    obtain ⟨w, hw⟩ := hn v
    exact mem_border.mpr ⟨fun hh => hh hv, w, fun h => hind v hv w h hw, hw⟩
  have hb := Set.ncard_sdiff_add_ncard_of_subset hi
  by_cases h : i.ncard ≤ (b \ i).ncard
  · have h1 := Set.ncard_le_ncard hbi
    refine ⟨s ∪ i, grow_conn hc subset_union_left (Set.union_subset subset_union_left ?_), ?_⟩
    · exact hi.trans subset_union_right
    · change b.ncard ≤ _
      omega
  · have h1 := Set.ncard_le_ncard hib
    refine ⟨iᶜ, grow_conn hc ?_ (by rw [hs]; exact Set.subset_univ _), ?_⟩
    · exact fun v hv vi => (mem_border.mp (hi vi)).1 hv
    · change b.ncard ≤ _
      omega

end OMA.LeafBoundary

open OMA.LeafBoundary

theorem OMA.solution : type_of% @OMA.S_mo_370527.main := by
  refine ⟨1 / 8, by norm_num, ?_⟩
  intro V _ G H hc hGH hG hH
  obtain ⟨s, hs, hh, hb⟩ := large_dom (hc.mono hGH) hH
  have hn (v : V) : (G.neighborSet v).Nonempty := by
    by_contra hn
    have hh := hG v
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.ncard_empty] at hh
    omega
  obtain ⟨t, ht, hcard⟩ := split_border hs hh hn
  refine ⟨t, ht, ?_⟩
  have hnat : Nat.card V ≤ 8 * (border G t).ncard := by omega
  have hreal : (Nat.card V : ℝ) ≤ 8 * ((border G t).ncard : ℝ) := by exact_mod_cast hnat
  linarith
