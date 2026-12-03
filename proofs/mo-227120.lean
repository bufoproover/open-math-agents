import OMAStatements.S_mo_227120

namespace OMA.S_mo_227120

abbrev Pt := ℕ × ℕ
abbrev Rect := List ℕ × List ℕ
abbrev Input := ℕ × ℕ × List Pt

def pows {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => pows l ++ (pows l).map (List.cons a)

theorem pows_rec {α : Type} [Primcodable α] : Primrec (@pows α) := by
  have hm : Primrec₂ (fun (a : α) (ls : List (List α)) => ls.map (List.cons a)) :=
    Primrec.list_map Primrec.snd
      (Primrec.list_cons.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
  have hs : Primrec₂ (fun (_ : List α) (p : α × List α × List (List α)) =>
      p.2.2 ++ p.2.2.map (List.cons p.1)) :=
    (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (hm.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).comp₂ Primrec₂.right
  refine (Primrec.list_rec Primrec.id (Primrec.const [[]]) hs).of_eq ?_
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    dsimp only [id_eq, List.recOn] at ih ⊢
    rw [pows, ih]

theorem mem_of_pows {α : Type} {L l : List α} (h : l ∈ pows L) : l ⊆ L := by
  induction L generalizing l with
  | nil => simpa [pows] using h
  | cons a L ih =>
    simp only [pows, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨u, hu, rfl⟩
    · exact fun _ hx => List.mem_cons_of_mem _ (ih h hx)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hu hx)

theorem pows_exists {α β : Type} [DecidableEq β] (f : α → β) (L : List α)
    (T : Finset β) (h : ∀ b ∈ T, b ∈ L.map f) :
    ∃ l ∈ pows L, (l.map f).Nodup ∧ (l.map f).toFinset = T := by
  induction L generalizing T with
  | nil =>
    have he : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by simpa using h)
    subst T
    exact ⟨[], by simp [pows]⟩
  | cons a L ih =>
    by_cases ha : f a ∈ T
    · have h' : ∀ b ∈ T.erase (f a), b ∈ L.map f := by
        intro b hb
        obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
        simpa [hne] using h b hb
      obtain ⟨l, hl, hn, he⟩ := ih _ h'
      have hnot : f a ∉ l.map f := by
        rw [← List.mem_toFinset, he]
        simp
      exact ⟨a :: l, by simp [pows, hl], by simp [hnot, hn, he, ha]⟩
    · have h' : ∀ b ∈ T, b ∈ L.map f := by
        intro b hb
        have hne : b ≠ f a := fun e => ha (e ▸ hb)
        simpa [hne] using h b hb
      obtain ⟨l, hl, hn, he⟩ := ih T h'
      exact ⟨l, by simp [pows, hl], hn, he⟩

def cross {α β : Type} (a : List α) (b : List β) : List (α × β) :=
  a.flatMap (fun x => b.map (Prod.mk x))

@[simp] theorem mem_cross {α β : Type} {a : List α} {b : List β} {x : α × β} :
    x ∈ cross a b ↔ x.1 ∈ a ∧ x.2 ∈ b := by
  rcases x with ⟨i,j⟩
  simp [cross, and_comm]

theorem cross_rec {α β : Type} [Primcodable α] [Primcodable β] : Primrec₂ (@cross α β) := by
  apply Primrec.list_flatMap Primrec.fst
  apply Primrec.list_map (Primrec.snd.comp Primrec.fst)
  exact Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd

def rects (m n : ℕ) : List Rect := cross (pows (List.range m)) (pows (List.range n))

theorem rects_rec : Primrec₂ rects :=
  cross_rec.comp (pows_rec.comp (Primrec.list_range.comp Primrec.fst))
    (pows_rec.comp (Primrec.list_range.comp Primrec.snd))

def block (r : Rect) : Finset Pt := r.1.toFinset.product r.2.toFinset

def cells (r : Rect) : List Pt := cross r.1 r.2

@[simp] theorem mem_cells (p : Pt) (r : Rect) : p ∈ cells r ↔ p ∈ block r := by
  simp [cells, block]

theorem rects_bounds {r : Rect} {m n : ℕ} (hr : r ∈ rects m n) :
    r.1.toFinset ⊆ Finset.range m ∧ r.2.toFinset ⊆ Finset.range n := by
  obtain ⟨ha, hb⟩ := mem_cross.mp hr
  exact ⟨fun x hx => by simpa using mem_of_pows ha (List.mem_toFinset.mp hx),
    fun x hx => by simpa using mem_of_pows hb (List.mem_toFinset.mp hx)⟩

def Valid (ps : List Pt) (rs : List Rect) : Prop :=
  (∀ r ∈ rs, (block r).Nonempty ∧ block r ⊆ ps.toFinset) ∧
  (∀ p ∈ ps, ∃ r ∈ rs, p ∈ block r) ∧
  rs.Pairwise (fun r s => Disjoint (block r) (block s))

theorem pairwise_rec {α : Type} [Primcodable α] {R : α → α → Prop} (h : PrimrecRel R) :
    PrimrecPred (fun (l : List α) => l.Pairwise R) := by
  classical
  let : DecidableRel R := fun a b => Classical.propDecidable (R a b)
  have hall := h.swap.forall_mem_list
  have hs : Primrec₂ (fun (_ : List α) (p : α × List α × Bool) =>
      decide (∀ b ∈ p.2.1, R p.1 b) && p.2.2) :=
    (Primrec.and.comp (hall.decide.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      (Primrec.snd.comp Primrec.snd)).comp₂ Primrec₂.right
  apply Primrec.primrecPred
  refine (Primrec.list_rec Primrec.id (Primrec.const true) hs).of_eq ?_
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    dsimp only [id_eq, List.recOn] at ih ⊢
    rw [ih]
    by_cases ha : ∀ b ∈ l, R a b <;> by_cases hl : l.Pairwise R <;>
      simp [List.pairwise_cons, ha, hl]

theorem valid_rec : PrimrecRel Valid := by
  have hc : Primrec cells := cross_rec.comp Primrec.fst Primrec.snd
  have hm : PrimrecRel (fun (l : List Pt) (a : Pt) => a ∈ l) := by
    exact (Primrec.eq : PrimrecRel (@Eq Pt)).exists_mem_list.of_eq (by simp)
  have hb : PrimrecRel (fun (r : Rect) (p : Pt) => p ∈ block r) :=
    (hm.comp₂ (hc.comp₂ Primrec₂.left) Primrec₂.right).of_eq (fun r p => mem_cells p r)
  have hsub : PrimrecRel (fun (r : Rect) (ps : List Pt) => block r ⊆ ps.toFinset) :=
    (hm.swap.forall_mem_list.comp₂ (hc.comp₂ Primrec₂.left) Primrec₂.right).of_eq (by
      intro r ps
      simp [Finset.subset_iff, ← mem_cells])
  have hne : PrimrecPred (fun (r : Rect) => (block r).Nonempty) :=
    ((Primrec.eq.comp (Primrec.list_length.comp hc) (Primrec.const 0)).not).of_eq (by
      intro r
      simp only [List.length_eq_zero_iff]
      constructor
      · intro hn
        cases e : cells r with
        | nil => exact (hn e).elim
        | cons p l => exact ⟨p, (mem_cells p r).mp (by simp [e])⟩
      · rintro ⟨p, hp⟩ h
        simpa [h] using (mem_cells p r).mpr hp)
  have hdis : PrimrecRel (fun (r s : Rect) => Disjoint (block r) (block s)) :=
    ((hb.swap.not.forall_mem_list).comp₂ (hc.comp₂ Primrec₂.left) Primrec₂.right).of_eq (by
      intro r s
      simp [Finset.disjoint_left, ← mem_cells])
  have ha : PrimrecRel (fun (r : Rect) (ps : List Pt) => (block r).Nonempty ∧ block r ⊆ ps.toFinset) :=
    ((hne.comp Primrec.fst).and hsub).primrecRel
  have hcover : PrimrecRel (fun (rs : List Rect) (p : Pt) => ∃ r ∈ rs, p ∈ block r) :=
    hb.exists_mem_list
  have hf : PrimrecRel (fun (ps : List Pt) (rs : List Rect) => ∀ p ∈ ps, ∃ r ∈ rs, p ∈ block r) :=
    hcover.swap.forall_mem_list
  change PrimrecPred (fun p : List Pt × List Rect => Valid p.1 p.2)
  unfold Valid
  apply PrimrecPred.and ha.forall_mem_list.swap
  apply PrimrecPred.and hf
  exact (pairwise_rec hdis).comp Primrec.snd

theorem valid_sound {ps : List Pt} {rs : List Rect} (h : Valid ps rs) :
    (rs.map block).Nodup ∧ ∃ P : Finpartition ps.toFinset, P.parts = (rs.map block).toFinset := by
  let bs := rs.map block
  have ha : ∀ t ∈ bs, t.Nonempty ∧ t ⊆ ps.toFinset := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact h.1 r hr
  have hp : bs.Pairwise Disjoint := List.pairwise_map.mpr h.2.2
  have hn : bs.Nodup := hp.imp_of_mem (fun ha' _ hd he => by
    subst he
    obtain ⟨p, hpt⟩ := (ha _ ha').1
    exact Finset.disjoint_left.mp hd hpt hpt)
  refine ⟨hn, Finpartition.ofExistsUnique bs.toFinset ?_ ?_ ?_, rfl⟩
  · intro t ht
    exact (ha t (List.mem_toFinset.mp ht)).2
  · intro p hp'
    obtain ⟨r, hr, hpr⟩ := h.2.1 p (List.mem_toFinset.mp hp')
    have ht : block r ∈ bs := List.mem_map.mpr ⟨r, hr, rfl⟩
    refine ⟨block r, ⟨List.mem_toFinset.mpr ht, hpr⟩, ?_⟩
    rintro t ⟨ht', hpt⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hp.forall (List.mem_toFinset.mp ht') ht hne) hpt hpr
  · intro h0
    exact (ha ∅ (List.mem_toFinset.mp h0)).1.ne_empty rfl

theorem valid_complete {ps : List Pt} {rs : List Rect} {Q : Finpartition ps.toFinset}
    (hn : (rs.map block).Nodup) (he : (rs.map block).toFinset = Q.parts) : Valid ps rs := by
  have hm (t : Finset Pt) : t ∈ rs.map block ↔ t ∈ Q.parts := by
    rw [← he, List.mem_toFinset]
  refine ⟨?_, ?_, List.pairwise_map.mp ?_⟩
  · intro r hr
    have ht := (hm _).mp (List.mem_map_of_mem hr)
    exact ⟨Q.nonempty_of_mem_parts ht, Q.subset ht⟩
  · intro p hp
    obtain ⟨t, ht, hpt⟩ := Q.exists_mem (List.mem_toFinset.mpr hp)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ((hm _).mpr ht)
    exact ⟨r, hr, hpt⟩
  · exact hn.imp_of_mem (fun ha hb hne => Q.disjoint ((hm _).mp ha) ((hm _).mp hb) hne)

theorem singleton_part {m n : ℕ} {ps : List Pt}
    (h : ps.toFinset ⊆ (Finset.range m).product (Finset.range n)) :
    IsProductPartition m n (⊥ : Finpartition ps.toFinset) := by
  intro t ht
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finpartition.mem_bot_iff.mp ht
  have hh := Finset.mem_product.mp (h hxy)
  refine ⟨{x}, {y}, by simpa using hh.1, by simpa using hh.2, ?_⟩
  simp

theorem candidate {m n : ℕ} {ps : List Pt} {Q : Finpartition ps.toFinset}
    (h : IsProductPartition m n Q) :
    ∃ rs ∈ pows (rects m n), Valid ps rs ∧ rs.length = Q.parts.card := by
  have ht : ∀ t ∈ Q.parts, t ∈ (rects m n).map block := by
    intro t ht
    obtain ⟨a, b, ha, hb, he⟩ := h t ht
    have hx : ∀ x ∈ a, x ∈ (List.range m).map id := by
      intro x hx
      simpa using ha hx
    have hy : ∀ y ∈ b, y ∈ (List.range n).map id := by
      intro y hy
      simpa using hb hy
    obtain ⟨xs, hxs, _, ex⟩ := pows_exists id (List.range m) a hx
    obtain ⟨ys, hys, _, ey⟩ := pows_exists id (List.range n) b hy
    simp only [List.map_id] at ex ey
    exact List.mem_map.mpr ⟨(xs, ys), mem_cross.mpr ⟨hxs, hys⟩, by simp [block, ex, ey, he]⟩
  obtain ⟨rs, hmem, hn, he⟩ := pows_exists block (rects m n) Q.parts ht
  refine ⟨rs, hmem, valid_complete hn he, ?_⟩
  rw [← he, List.toFinset_card_of_nodup hn, List.length_map]

def smaller (r : List Rect) (o : Option (List Rect)) : Option (List Rect) :=
  o.casesOn (some r) (fun s => if r.length ≤ s.length then some r else some s)

theorem smaller_rec : Primrec₂ smaller := by
  apply Primrec.option_casesOn Primrec.snd (Primrec.option_some.comp Primrec.fst)
  apply Primrec.ite
  · exact Primrec.nat_le.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_length.comp Primrec.snd)
  · exact Primrec.option_some.comp (Primrec.fst.comp Primrec.fst)
  · exact Primrec.option_some.comp Primrec.snd

def best (ok : List Rect → Bool) : List (List Rect) → Option (List Rect)
  | [] => none
  | r :: rs => if ok r then smaller r (best ok rs) else best ok rs

theorem best_rec {α : Type} [Primcodable α] {ok : α → List Rect → Bool}
    (hk : Primrec₂ ok) : Primrec₂ (fun a ls => best (ok a) ls) := by
  have hs : Primrec₂ (fun (p : α × List (List Rect))
      (q : List Rect × List (List Rect) × Option (List Rect)) =>
      bif ok p.1 q.1 then smaller q.1 q.2.2 else q.2.2) :=
    Primrec.cond (hk.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (smaller_rec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  refine (Primrec.list_rec Primrec.snd (Primrec.const none) hs).to₂.of_eq ?_
  intro a ls
  induction ls with
  | nil => rfl
  | cons r rs ih =>
    dsimp only [List.recOn] at ih ⊢
    rw [best, ih]
    cases ok a r <;> rfl

theorem best_spec (ok : List Rect → Bool) (ls : List (List Rect)) :
    match best ok ls with
    | none => ∀ r ∈ ls, ok r ≠ true
    | some r => r ∈ ls ∧ ok r = true ∧ ∀ s ∈ ls, ok s = true → r.length ≤ s.length := by
  induction ls with
  | nil => simp [best]
  | cons a ls ih =>
    by_cases ha : ok a = true
    · rw [best, if_pos ha]
      cases ho : best ok ls <;> rw [ho] at ih
      · change a ∈ a :: ls ∧ ok a = true ∧ _
        refine ⟨by simp, ha, ?_⟩
        intro s hs hk
        rcases List.mem_cons.mp hs with rfl | hs
        · exact le_rfl
        · exact (ih s hs hk).elim
      · rename_i r
        obtain ⟨hr, hk, hmin⟩ := ih
        by_cases hle : a.length ≤ r.length
        · simp only [smaller, hle, ↓reduceIte]
          refine ⟨by simp, ha, ?_⟩
          intro s hs ht
          rcases List.mem_cons.mp hs with rfl | hs
          · exact le_rfl
          · exact hle.trans (hmin s hs ht)
        · simp only [smaller, hle, ↓reduceIte]
          refine ⟨List.mem_cons_of_mem _ hr, hk, ?_⟩
          intro s hs ht
          rcases List.mem_cons.mp hs with rfl | hs
          · omega
          · exact hmin s hs ht
    · rw [best, if_neg ha]
      cases ho : best ok ls <;> rw [ho] at ih
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ha
        · exact ih r hr
      · obtain ⟨hr, hk, hmin⟩ := ih
        refine ⟨List.mem_cons_of_mem _ hr, hk, ?_⟩
        intro s hs ht
        rcases List.mem_cons.mp hs with rfl | hs
        · exact (ha ht).elim
        · exact hmin s hs ht

end OMA.S_mo_227120

open OMA.S_mo_227120

theorem OMA.solution : type_of% @OMA.S_mo_227120.main := by
  obtain ⟨d, hd⟩ := valid_rec
  let ok (ps : List Pt) (rs : List Rect) := @decide (Valid ps rs) (d (ps, rs))
  have hok : Primrec₂ ok := hd
  let sol (i : Input) := (best (ok i.2.2) (pows (rects i.1 i.2.1))).getD []
  have hsol : Primrec sol := by
    apply Primrec.option_getD.comp ?_ (Primrec.const [])
    apply (best_rec hok).comp (Primrec.snd.comp Primrec.snd)
    exact pows_rec.comp (rects_rec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
  refine ⟨sol, hsol.to_comp, ?_⟩
  intro m n ps hps
  have hok' (rs : List Rect) : ok ps rs = true ↔ Valid ps rs := by simp [ok]
  have hb := best_spec (ok ps) (pows (rects m n))
  cases ho : best (ok ps) (pows (rects m n)) with
  | none =>
    rw [ho] at hb
    obtain ⟨rs, hr, hv, _⟩ := candidate (singleton_part hps)
    exact (hb rs hr ((hok' rs).mpr hv)).elim
  | some rs =>
    rw [ho] at hb
    obtain ⟨hr, hv, hm⟩ := hb
    have hs : sol (m, n, ps) = rs := by
      change (best (ok ps) (pows (rects m n))).getD [] = rs
      simp [ho]
    simp only [hs]
    obtain ⟨hn, P, he⟩ := valid_sound ((hok' rs).mp hv)
    refine ⟨fun r hmem => rects_bounds (mem_of_pows hr hmem), hn, P, he, ?_⟩
    intro Q hQ
    obtain ⟨qs, hqs, hqv, hqcard⟩ := candidate hQ
    rw [he, List.toFinset_card_of_nodup hn, List.length_map, ← hqcard]
    exact hm qs hqs ((hok' qs).mpr hqv)
