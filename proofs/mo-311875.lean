import OMAStatements.S_mo_311875

open OMA.S_mo_311875

namespace OMA.S_mo_311875

lemma omaMemLegal (b : Brick) (r : Finset Cell) :
    r ∈ legalRegions b ↔ ∃ p, Legal b p ∧ region p = r := by
  simp [legalRegions]

lemma omaMemStep (b : Brick) (bs : List Brick) (free : Finset Cell) (s : Partition) :
    s ∈ enumerate (b :: bs) free ↔
      ∃ p, Legal b p ∧ region p ⊆ free ∧
        ∃ t, t ∈ enumerate bs (free \ region p) ∧ insert (region p) t = s := by
  simp only [enumerate, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
    and_assoc, omaMemLegal]
  constructor
  · rintro ⟨r, ⟨p, hp, rfl⟩, hs, t, ht, he⟩
    exact ⟨p, hp, hs, t, ht, he⟩
  · rintro ⟨p, hp, hs, t, ht, he⟩
    exact ⟨region p, ⟨p, hp, rfl⟩, hs, t, ht, he⟩

lemma omaOriginalMem (b : Brick) : b ∈ originalBricks := by
  rcases b with ⟨a, d, h⟩
  simp only [originalBricks, List.mem_flatMap, List.mem_map]
  exact ⟨a, by simp, d, by simp, h, by simp, rfl⟩

lemma omaOriginalNodup : originalBricks.Nodup := by
  decide

structure OmaFits (bs : List Brick) (free : Finset Cell) (s : Partition) (p : Brick → Pose) : Prop where
  legal : ∀ b ∈ bs, Legal b (p b)
  cover : ∀ x, x ∈ free ↔ ∃ b ∈ bs, x ∈ region (p b)
  unique : ∀ {x b c}, b ∈ bs → c ∈ bs → x ∈ region (p b) → x ∈ region (p c) → b = c
  pieces : ∀ r, r ∈ s ↔ ∃ b ∈ bs, region (p b) = r

lemma omaOccursCons (b : Brick) (bs : List Brick) (P : Brick → Prop) :
    (∃ c ∈ b :: bs, P c) ↔ P b ∨ ∃ c ∈ bs, P c := by
  constructor
  · rintro ⟨c, hc, h⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Or.inl h
    · exact Or.inr ⟨c, hc, h⟩
  · rintro (h | ⟨c, hc, h⟩)
    · exact ⟨b, List.mem_cons_self, h⟩
    · exact ⟨c, List.mem_cons_of_mem _ hc, h⟩

lemma omaFitsNil (free : Finset Cell) (s : Partition) :
    s ∈ enumerate [] free ↔ ∃ p, OmaFits [] free s p := by
  have he : s ∈ enumerate [] free ↔ free = ∅ ∧ s = ∅ := by
    by_cases h : free = ∅ <;> simp [enumerate, h]
  rw [he]
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun _ => (fun _ => 0, Equiv.refl _, fun _ => false), ?_⟩
    constructor <;> simp
  · rintro ⟨p, h⟩
    constructor
    · ext x
      simpa using h.cover x
    · ext r
      simpa using h.pieces r

lemma omaFitsTail {b : Brick} {bs : List Brick} {free : Finset Cell} {s : Partition}
    {p : Brick → Pose} (h : OmaFits (b :: bs) free s p) (hn : b ∉ bs) :
    OmaFits bs (free \ region (p b)) (bs.toFinset.image (fun c => region (p c))) p := by
  constructor
  · intro c hc
    exact h.legal c (List.mem_cons_of_mem _ hc)
  · intro x
    rw [Finset.mem_sdiff, h.cover, omaOccursCons]
    constructor
    · rintro ⟨hx | hx, hnot⟩
      · exact (hnot hx).elim
      · exact hx
    · rintro ⟨c, hc, hx⟩
      refine ⟨Or.inr ⟨c, hc, hx⟩, fun hb => hn ?_⟩
      have he := h.unique List.mem_cons_self (List.mem_cons_of_mem _ hc) hb hx
      exact he ▸ hc
  · intro x c d hc hd hx hy
    exact h.unique (List.mem_cons_of_mem _ hc) (List.mem_cons_of_mem _ hd) hx hy
  · intro r
    simp only [Finset.mem_image, List.mem_toFinset]

lemma omaFitsCons {b : Brick} {bs : List Brick} {free : Finset Cell} {t : Partition}
    {p : Brick → Pose} (h : OmaFits bs (free \ region (p b)) t p)
    (hl : Legal b (p b)) (hs : region (p b) ⊆ free) :
    OmaFits (b :: bs) free (insert (region (p b)) t) p := by
  constructor
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hl
    · exact h.legal c hc
  · intro x
    rw [omaOccursCons, ← h.cover, Finset.mem_sdiff]
    exact ⟨fun hx => (em _).elim Or.inl fun hnot => Or.inr ⟨hx, hnot⟩,
      fun hx => hx.elim (fun hr => hs hr) And.left⟩
  · intro x c d hc hd hx hy
    rcases List.mem_cons.mp hc with he | hct
    · subst c
      rcases List.mem_cons.mp hd with he | hdt
      · exact he.symm
      · exact ((Finset.mem_sdiff.mp ((h.cover x).mpr ⟨d, hdt, hy⟩)).2 hx).elim
    · rcases List.mem_cons.mp hd with he | hdt
      · subst d
        exact ((Finset.mem_sdiff.mp ((h.cover x).mpr ⟨c, hct, hx⟩)).2 hy).elim
      · exact h.unique hct hdt hx hy
  · intro r
    simp only [Finset.mem_insert, h.pieces, omaOccursCons, eq_comm]

lemma omaFitsCongr {bs : List Brick} {free : Finset Cell} {t : Partition}
    {p q : Brick → Pose} (h : OmaFits bs free t p) (he : ∀ c ∈ bs, q c = p c) :
    OmaFits bs free t q := by
  constructor
  · intro c hc
    rw [he c hc]
    exact h.legal c hc
  · intro x
    rw [h.cover]
    exact exists_congr fun c => and_congr_right fun hc => by rw [he c hc]
  · intro x c d hc hd
    rw [he c hc, he d hd]
    exact h.unique hc hd
  · intro r
    rw [h.pieces]
    exact exists_congr fun c => and_congr_right fun hc => by rw [he c hc]

set_option maxRecDepth 2048 in
lemma omaEnum (bs : List Brick) (hn : bs.Nodup) (free : Finset Cell) (s : Partition) :
    s ∈ enumerate bs free ↔ ∃ p, OmaFits bs free s p := by
  induction bs generalizing free s with
  | nil => exact omaFitsNil free s
  | cons b bs ih =>
    obtain ⟨hb, hbs⟩ := List.nodup_cons.mp hn
    rw [omaMemStep]
    constructor
    · rintro ⟨q, hq, hsub, t, ht, rfl⟩
      obtain ⟨p, hp⟩ := (ih hbs (free \ region q) t).mp ht
      let p' : Brick → Pose := fun c => if c = b then q else p c
      have he : ∀ c ∈ bs, p' c = p c := by
        intro c hc
        exact if_neg (fun h : c = b => hb (h ▸ hc))
      have he' : p' b = q := if_pos rfl
      have hp' : OmaFits bs (free \ region (p' b)) t p' := by
        rw [he']
        exact omaFitsCongr hp he
      refine ⟨p', ?_⟩
      have hh := omaFitsCons (b := b) hp' (show Legal b (p' b) by rwa [he'])
        (show region (p' b) ⊆ free by rwa [he'])
      simpa only [he'] using hh
    · rintro ⟨p, hp⟩
      let r := region (p b)
      let t := bs.toFinset.image (fun c => region (p c))
      refine ⟨p b, hp.legal b List.mem_cons_self,
        ?_, t, (ih hbs (free \ r) t).mpr ⟨p, omaFitsTail hp hb⟩, ?_⟩
      · intro x hx
        exact (hp.cover x).mpr ⟨b, List.mem_cons_self, hx⟩
      · ext u
        simp only [Finset.mem_insert, t, Finset.mem_image, List.mem_toFinset,
          hp.pieces, omaOccursCons, eq_comm]

end OMA.S_mo_311875

theorem OMA.solution : type_of% @OMA.S_mo_311875.main := by
  have hset : {s : Partition | IsReassembly s} =
      (↑(enumerate originalBricks (Finset.univ : Finset Cell)) : Set Partition) := by
    ext s
    change IsReassembly s ↔ s ∈ enumerate originalBricks (Finset.univ : Finset Cell)
    rw [omaEnum originalBricks omaOriginalNodup]
    constructor
    · rintro ⟨p, hl, hx, rfl⟩
      refine ⟨p, ?_⟩
      constructor
      · exact fun b _ => hl b
      · intro x
        obtain ⟨b, hb, _⟩ := hx x
        exact ⟨fun _ => ⟨b, omaOriginalMem b, hb⟩, fun _ => Finset.mem_univ _⟩
      · intro x b c _ _ hb hc
        obtain ⟨d, _, hu⟩ := hx x
        exact (hu b hb).trans (hu c hc).symm
      · intro r
        simp only [Finset.mem_image, Finset.mem_univ, true_and, omaOriginalMem]
    · rintro ⟨p, h⟩
      refine ⟨p, fun b => h.legal b (omaOriginalMem b), ?_, ?_⟩
      · intro x
        obtain ⟨b, hb, hx⟩ := (h.cover x).mp (Finset.mem_univ x)
        exact ⟨b, hx, fun c hc => h.unique (omaOriginalMem c) hb hc hx⟩
      · ext r
        simpa only [Finset.mem_image, Finset.mem_univ, true_and, omaOriginalMem] using h.pieces r
  rw [hset, Set.ncard_coe_finset]
