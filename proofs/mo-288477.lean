import OMAStatements.S_mo_288477

namespace OMA.GroupNF
open OMA.S_mo_288477 Primrec

variable {α β : Type}

def words (l : List α) (k : ℕ) : List (List α) :=
  k.rec [[]] fun _ w => l.flatMap fun a => w.map (List.cons a)

lemma primWords [Primcodable α] : Primrec₂ (words : List α → ℕ → _) := by
  have h : Primrec₂ (fun (x : List α × ℕ) (y : ℕ × List (List α)) =>
      x.1.flatMap fun a => y.2.map (List.cons a)) := by
    change Primrec (fun z : (List α × ℕ) × (ℕ × List (List α)) =>
      z.1.1.flatMap fun a => z.2.2.map (List.cons a))
    refine list_flatMap (fst.comp fst) ?_
    change Primrec (fun z : ((List α × ℕ) × (ℕ × List (List α))) × α =>
      z.1.2.2.map (List.cons z.2))
    refine list_map (snd.comp (snd.comp fst)) ?_
    exact ((@list_cons α _).comp (snd.comp fst) snd).to₂
  exact (Primrec.nat_rec' snd (const [[]]) h).to₂

lemma mem_words (l : List α) (k : ℕ) (w : List α) :
    w ∈ words l k ↔ w.length = k ∧ w ⊆ l := by
  induction k generalizing w with
  | zero => cases w <;> simp [words]
  | succ k ih =>
    change w ∈ l.flatMap (fun a => (words l k).map (List.cons a)) ↔ _
    cases w <;> simp [ih, List.cons_subset, and_assoc, and_left_comm, and_comm]

def subsets (l : List α) : List (List α) :=
  l.foldr (fun a s => s ++ s.map (List.cons a)) [[]]

lemma primSubsets [Primcodable α] : Primrec (subsets : List α → _) := by
  unfold subsets
  refine list_foldr (f := id) (h := fun (_ : List α) (p : α × List (List α)) =>
    p.2 ++ p.2.map (List.cons p.1)) Primrec.id (const [[]]) ?_
  exact (list_append.comp (snd.comp snd) (list_map (snd.comp snd)
    (list_cons.comp (fst.comp (snd.comp fst)) snd).to₂)).to₂

lemma filter_mem_subsets (p : α → Bool) (l : List α) : l.filter p ∈ subsets l := by
  induction l with
  | nil => simp [subsets]
  | cons a l ih =>
    cases h : p a <;> simp [subsets, h] at ih ⊢ <;> aesop

def uniq [BEq α] (l : List α) : List α :=
  l.foldr (fun a s => if s.contains a then s else a :: s) []

lemma primBeq [Primcodable α] [DecidableEq α] [BEq α] [LawfulBEq α] :
    Primrec₂ (fun (a b : α) => a == b) := by
  refine Primrec.eq.decide.of_eq (fun a b => ?_)
  by_cases h : a = b <;> simp [h]

lemma primContains [Primcodable α] [DecidableEq α] [BEq α] [LawfulBEq α] :
    Primrec₂ (fun (l : List α) a => l.contains a) := by
  have h : Primrec₂ (fun (p : List α × α) (q : α × Bool) => (q.1 == p.2) || q.2) :=
    (Primrec.or.comp (primBeq.comp (fst.comp snd) (snd.comp fst)) (snd.comp snd)).to₂
  refine (list_foldr fst (const false) h).to₂.of_eq fun l a => ?_
  induction l with
  | nil => rfl
  | cons b l ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [List.foldr_cons, Bool.or_eq_true, ih, beq_iff_eq, List.contains_iff_mem, List.mem_cons]
    rw [eq_comm (a := a)]

lemma primUniq [Primcodable α] [DecidableEq α] [BEq α] [LawfulBEq α] :
    Primrec (uniq : List α → _) := by
  unfold uniq
  refine list_foldr (f := id) (h := fun (_ : List α) (p : α × List α) =>
    if p.2.contains p.1 then p.2 else p.1 :: p.2) Primrec.id (const []) ?_
  have h : Primrec (fun z : List α × (α × List α) =>
    bif z.2.2.contains z.2.1 then z.2.2 else z.2.1 :: z.2.2) :=
    Primrec.cond (primContains.comp (snd.comp snd) (fst.comp snd))
      (snd.comp snd) ((@list_cons α _).comp (fst.comp snd) (snd.comp snd))
  simpa only [Bool.cond_eq_ite] using h.to₂

lemma mem_uniq [BEq α] [LawfulBEq α] (a : α) (l : List α) : a ∈ uniq l ↔ a ∈ l := by
  induction l with
  | nil => simp [uniq]
  | cons b l ih =>
    change a ∈ (if (uniq l).contains b then uniq l else b :: uniq l) ↔ _
    split <;> simp_all <;> aesop

lemma nodup_uniq [BEq α] [LawfulBEq α] (l : List α) : (uniq l).Nodup := by
  induction l with
  | nil => simp [uniq]
  | cons b l ih =>
    change (if (uniq l).contains b then uniq l else b :: uniq l).Nodup
    split <;> simp_all

lemma uniq_eq_iff [BEq α] [LawfulBEq α] (l : List α) : uniq l = l ↔ l.Nodup := by
  refine ⟨fun h => h ▸ nodup_uniq l, fun h => ?_⟩
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.nodup_cons] at h
    change (if (uniq l).contains b then uniq l else b :: uniq l) = _
    simp [ih h.2, h.1]

lemma primFilter [Primcodable α] [Primcodable β] {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) : Primrec (fun x => (f x).filter (p x)) := by
  refine (listFilterMap hf ((Primrec.cond hp (option_some.comp snd) (const none)).to₂)).of_eq ?_
  intro x
  rw [← List.filterMap_eq_filter]
  simp only [Option.guard, Bool.cond_eq_ite]

lemma primAll [Primcodable α] [Primcodable β] {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) : Primrec (fun x => (f x).all (p x)) := by
  have h : Primrec₂ (fun (a : α) (q : β × Bool) => p a q.1 && q.2) :=
    (Primrec.and.comp (hp.comp fst (fst.comp snd)) (snd.comp snd)).to₂
  refine (list_foldr hf (const true) h).of_eq fun x => ?_
  induction f x with
  | nil => rfl
  | cons b l ih => simp [List.all, ih]

lemma primIdx [Primcodable α] [DecidableEq α] [BEq α] [LawfulBEq α] :
    Primrec₂ (fun (l : List α) a => l.idxOf a) := by
  exact (list_findIdx fst ((primBeq.comp snd (snd.comp fst)).to₂)).to₂

lemma idx_ofFn [BEq α] [LawfulBEq α] {k : ℕ} (f : Fin k → α)
    (hf : Function.Injective f) (j : Fin k) : (List.ofFn f).idxOf (f j) = j.val := by
  have h := List.get_idxOf (List.nodup_ofFn.mpr hf) (⟨j.val, by simp⟩ : Fin (List.ofFn f).length)
  simpa [List.get_eq_getElem] using h

abbrev Row := List ℕ
abbrev Rows := List Row

def rmul (a b : Row) : Row := b.map (fun i => a.getD i 0)
def rinv (n : ℕ) (a : Row) : Row := (List.range n).map (fun i => a.idxOf i)
def img {n : ℕ} (a : Equiv.Perm (Fin n)) : Row := List.ofFn fun i => (a i).val

lemma img_inj {n : ℕ} : Function.Injective (@img n) := by
  intro p q h
  apply Equiv.ext
  intro i
  apply Fin.ext
  have hh := congrArg (fun r : Row => r.getD i.val 0) h
  simpa [img, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt] using hh

lemma range_ofFn (n : ℕ) : List.range n = List.ofFn (fun i : Fin n => i.val) := by
  apply List.ext_getElem
  · simp
  · intros
    simp

lemma img_one (n : ℕ) : img (1 : Equiv.Perm (Fin n)) = List.range n := by
  simp [img, range_ofFn]

lemma img_mul {n : ℕ} (p q : Equiv.Perm (Fin n)) : img (p * q) = rmul (img p) (img q) := by
  simp only [img, rmul, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, (q i).isLt, Equiv.Perm.mul_apply]

lemma img_inv {n : ℕ} (p : Equiv.Perm (Fin n)) : img p⁻¹ = rinv n (img p) := by
  rw [rinv, range_ofFn, List.map_ofFn, img]
  apply congrArg List.ofFn
  funext i
  have h := idx_ofFn (fun j => (p j).val) (Fin.val_injective.comp p.injective) (p⁻¹ i)
  have hh : p (p⁻¹ i) = i := p.apply_symm_apply i
  change (p⁻¹ i).val = (img p).idxOf i.val
  simpa only [hh, img] using h.symm

def closedRows (x : GroupInput) (l : Rows) : Bool :=
  l.contains (List.range x.1) && x.2.all l.contains &&
    l.all (fun a => l.contains (rinv x.1 a) && l.all (fun b => l.contains (rmul a b)))

def enumRows (x : GroupInput) : Rows :=
  let u := words (List.range x.1) x.1
  uniq (u.filter fun a => (subsets u).all fun l => !closedRows x l || l.contains a)

lemma primMul : Primrec₂ rmul :=
  (list_map snd ((list_getD 0).comp (fst.comp fst) snd).to₂).to₂

lemma primInv : Primrec₂ rinv :=
  (list_map (list_range.comp fst) (primIdx.comp (snd.comp fst) snd).to₂).to₂

lemma primClosed : Primrec₂ closedRows := by
  change Primrec (fun z : GroupInput × Rows => closedRows z.1 z.2)
  unfold closedRows
  refine Primrec.and.comp (Primrec.and.comp ?_ ?_) ?_
  · exact primContains.comp snd (list_range.comp (fst.comp fst))
  · exact primAll (snd.comp fst) (primContains.comp (snd.comp fst) snd).to₂
  · refine primAll snd ?_
    change Primrec (fun z : (GroupInput × Rows) × Row =>
      z.1.2.contains (rinv z.1.1.1 z.2) && z.1.2.all (fun b => z.1.2.contains (rmul z.2 b)))
    refine Primrec.and.comp ?_ ?_
    · exact primContains.comp (snd.comp fst) (primInv.comp (fst.comp (fst.comp fst)) snd)
    · exact primAll (snd.comp fst) (primContains.comp (snd.comp (fst.comp fst))
        (primMul.comp (snd.comp fst) snd)).to₂

lemma primEnum : Primrec enumRows := by
  let u : GroupInput → Rows := fun x => words (List.range x.1) x.1
  have hu : Primrec u := primWords.comp (list_range.comp fst) fst
  have hp : Primrec₂ (fun (x : GroupInput) (a : Row) =>
      (subsets (u x)).all fun l => !closedRows x l || l.contains a) := by
    change Primrec (fun z : GroupInput × Row =>
      (subsets (u z.1)).all fun l => !closedRows z.1 l || l.contains z.2)
    refine primAll (primSubsets.comp (hu.comp fst)) ?_
    have h : Primrec (fun z : (GroupInput × Row) × Rows =>
        !closedRows z.1.1 z.2 || z.2.contains z.1.2) :=
      Primrec.or.comp (Primrec.not.comp (primClosed.comp (fst.comp fst) snd))
        (primContains.comp snd (snd.comp fst))
    exact h.to₂
  exact primUniq.comp (primFilter hu hp)

lemma closedRows_iff (x : GroupInput) (l : Rows) : closedRows x l = true ↔
    List.range x.1 ∈ l ∧ (∀ r ∈ x.2, r ∈ l) ∧
    ∀ a ∈ l, rinv x.1 a ∈ l ∧ ∀ b ∈ l, rmul a b ∈ l := by
  simp [closedRows, List.all_eq_true, and_assoc]

lemma enumRows_spec {n : ℕ} (gs : List (Equiv.Perm (Fin n))) (a : Row) :
    a ∈ enumRows (encodeGenerators gs) ↔ ∃ p : generatedGroup gs, img p.val = a := by
  classical
  let x := encodeGenerators gs
  let u := words (List.range n) n
  have hu (p : Equiv.Perm (Fin n)) : img p ∈ u := by
    rw [mem_words]
    refine ⟨List.length_ofFn, ?_⟩
    intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact List.mem_range.mpr (p i).isLt
  have hx : x = (n, gs.map img) := rfl
  change a ∈ uniq (u.filter fun a => (subsets u).all fun l => !closedRows x l || l.contains a) ↔ _
  simp only [mem_uniq, List.mem_filter, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem]
  constructor
  · rintro ⟨-, ha⟩
    let good := fun r : Row => ∃ p : generatedGroup gs, img p.val = r
    let l := u.filter fun r => decide (good r)
    have hl (r : Row) : r ∈ l ↔ good r := by
      simp only [l, List.mem_filter, decide_eq_true_eq]
      exact and_iff_right_of_imp (by rintro ⟨p, rfl⟩; exact hu p.val)
    have hc : closedRows x l = true := by
      rw [closedRows_iff, hx]
      refine ⟨(hl _).2 ⟨1, img_one n⟩, ?_, ?_⟩
      · intro r hr
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
        exact (hl _).2 ⟨⟨g, Subgroup.subset_closure hg⟩, rfl⟩
      · intro r hr
        obtain ⟨p, rfl⟩ := (hl _).1 hr
        refine ⟨(hl _).2 ⟨p⁻¹, img_inv p.val⟩, ?_⟩
        intro s hs
        obtain ⟨q, rfl⟩ := (hl _).1 hs
        exact (hl _).2 ⟨p * q, img_mul p.val q.val⟩
    exact (hl _).1 ((ha l (filter_mem_subsets _ _)).resolve_left (by simp [hc]))
  · rintro ⟨p, rfl⟩
    refine ⟨hu _, fun l _ => ?_⟩
    cases hc : closedRows x l with
    | false => exact Or.inl rfl
    | true =>
      right
      obtain ⟨h1, hg, hm⟩ := (closedRows_iff x l).1 hc
      rw [hx] at h1 hg hm
      let S : Subgroup (Equiv.Perm (Fin n)) := {
        carrier := {q | img q ∈ l}
        one_mem' := by simpa only [Set.mem_ofPred_eq, img_one] using h1
        mul_mem' := fun {q r} hq hr => by
          change img (q * r) ∈ l
          rw [img_mul]
          exact (hm _ hq).2 _ hr
        inv_mem' := fun {q} hq => by
          change img q⁻¹ ∈ l
          rw [img_inv]
          exact (hm _ hq).1 }
      have hs : generatedGroup gs ≤ S := by
        apply (Subgroup.closure_le S).2
        intro q hq
        exact hg _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
      exact hs p.property

lemma enumRows_nd (x : GroupInput) : (enumRows x).Nodup := nodup_uniq _

def table (l : Rows) : Rows := l.map fun a => l.map fun b => l.idxOf (rmul a b)

def absTable {G : Type} [Mul G] {k : ℕ} (e : Fin k ≃ G) : Rows :=
  List.ofFn fun i => List.ofFn fun j => (e.symm (e i * e j)).val

lemma table_ofFn {G : Type} [Mul G] {k : ℕ} (e : Fin k ≃ G) (f : G → Row)
    (hf : Function.Injective f) (hm : ∀ a b, f (a * b) = rmul (f a) (f b)) :
    table (List.ofFn fun i => f (e i)) = absTable e := by
  simp only [table, absTable, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  change (List.ofFn fun i => f (e i)).idxOf (rmul (f (e i)) (f (e j))) = _
  rw [← hm]
  simpa using idx_ofFn (fun i => f (e i)) (hf.comp e.injective) (e.symm (e i * e j))

lemma equiv_for {G : Type} (f : G → Row) (hf : Function.Injective f) (l : Rows)
    (nd : l.Nodup) (hl : ∀ a, a ∈ l ↔ ∃ p, f p = a) :
    ∃ e : Fin l.length ≃ G, l = List.ofFn fun i => f (e i) := by
  let p (i : Fin l.length) : G := Classical.choose ((hl _).1 (List.getElem_mem i.isLt))
  have hp (i : Fin l.length) : f (p i) = l[i.val] :=
    Classical.choose_spec ((hl _).1 (List.getElem_mem i.isLt))
  have hi : Function.Injective p := by
    intro i j hj
    exact (List.nodup_iff_injective_get.mp nd) (by simpa only [List.get_eq_getElem, hp] using congrArg f hj)
  have hs : Function.Surjective p := by
    intro y
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ((hl _).2 ⟨y, rfl⟩)
    exact ⟨⟨i, hi⟩, hf ((hp ⟨i, hi⟩).trans he)⟩
  refine ⟨Equiv.ofBijective p ⟨hi, hs⟩, ?_⟩
  calc
    l = List.ofFn (fun i : Fin l.length => l[i.val]) := List.ofFn_getElem.symm
    _ = _ := congrArg List.ofFn (funext fun i => (hp i).symm)

def candidates (l : Rows) : List ℕ :=
  ((words l l.length).filter (fun r => uniq r == r)).map (fun r => Encodable.encode (table r))

lemma candidates_spec {G : Type} [Mul G] (f : G → Row) (hf : Function.Injective f)
    (hm : ∀ a b, f (a * b) = rmul (f a) (f b)) (l : Rows)
    (nd : l.Nodup) (hl : ∀ a, a ∈ l ↔ ∃ p, f p = a) (v : ℕ) :
    v ∈ candidates l ↔ ∃ (k : ℕ) (e : Fin k ≃ G), Encodable.encode (absTable e) = v := by
  simp only [candidates, List.mem_map, List.mem_filter, mem_words, beq_iff_eq, uniq_eq_iff]
  constructor
  · rintro ⟨r, ⟨⟨hlen, hsub⟩, hr⟩, rfl⟩
    have hperm := (hr.subperm hsub).perm_of_length_le hlen.ge
    obtain ⟨e, he⟩ := equiv_for f hf r hr (fun a => (hperm.mem_iff).trans (hl a))
    exact ⟨r.length, e, congrArg Encodable.encode ((table_ofFn e f hf hm).symm.trans (congrArg table he.symm))⟩
  · rintro ⟨k, e, rfl⟩
    obtain ⟨d, hd⟩ := equiv_for f hf l nd hl
    have hk : k = l.length := by
      simpa using Fintype.card_congr (e.trans d.symm)
    refine ⟨List.ofFn (fun i => f (e i)), ⟨⟨by simpa, ?_⟩, List.nodup_ofFn.mpr (hf.comp e.injective)⟩,
      congrArg Encodable.encode (table_ofFn e f hf hm)⟩
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact (hl _).2 ⟨e i, rfl⟩

lemma absTable_iso {G H : Type} [Mul G] [Mul H] {k : ℕ} (e : Fin k ≃ G) (d : G ≃* H) :
    absTable (e.trans d.toEquiv) = absTable e := by
  simp [absTable, Equiv.trans_apply, ← map_mul]

lemma iso_of_absTable {G H : Type} [Mul G] [Mul H] {k j : ℕ} (e : Fin k ≃ G) (d : Fin j ≃ H)
    (h : absTable e = absTable d) : Nonempty (G ≃* H) := by
  have hk : k = j := by simpa [absTable] using congrArg List.length h
  subst j
  refine ⟨{ toEquiv := e.symm.trans d, map_mul' := ?_ }⟩
  intro a b
  obtain ⟨i, rfl⟩ := e.surjective a
  obtain ⟨j, rfl⟩ := e.surjective b
  have hh := congrArg (fun l : Rows => (l.getD i.val []).getD j.val 0) h
  have hh' : e.symm (e i * e j) = d.symm (d i * d j) := by
    apply Fin.ext
    simpa [absTable, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, j.isLt] using hh
  change d (e.symm (e i * e j)) = d (e.symm (e i)) * d (e.symm (e j))
  simp [hh']

def least (l : Rows) : ℕ := (candidates l).foldr min (Encodable.encode (table l))

lemma foldr_min_mem (l : List ℕ) (b : ℕ) : l.foldr min b ∈ b :: l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_cons] at ih ⊢
    rcases le_total a (l.foldr min b) with h | h
    · simp [min_eq_left h]
    · rw [min_eq_right h]
      tauto

lemma foldr_min_le (l : List ℕ) (b a : ℕ) (h : a ∈ b :: l) : l.foldr min b ≤ a := by
  induction l with
  | nil => simpa using (show a = b by simpa using h).ge
  | cons c l ih =>
    simp only [List.mem_cons] at h
    rw [List.foldr_cons]
    rcases h with rfl | rfl | h
    · exact (min_le_right _ _).trans (ih (by simp))
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (List.mem_cons_of_mem _ h))

lemma least_mem (l : Rows) (nd : l.Nodup) : least l ∈ candidates l := by
  have h : Encodable.encode (table l) ∈ candidates l := by
    apply List.mem_map.mpr
    refine ⟨l, List.mem_filter.mpr ⟨(mem_words _ _ _).2 ⟨rfl, fun _ h => h⟩, ?_⟩, rfl⟩
    simp [(uniq_eq_iff _).2 nd]
  have hh := foldr_min_mem (candidates l) (Encodable.encode (table l))
  change least l ∈ _ at hh
  rcases List.mem_cons.mp hh with hh | hh
  · exact hh.symm ▸ h
  · exact hh

lemma least_le (l : Rows) (v : ℕ) (hv : v ∈ candidates l) : least l ≤ v :=
  foldr_min_le _ _ _ (List.mem_cons_of_mem _ hv)

lemma primTable : Primrec table := by
  refine list_map (f := id) (g := fun l a => l.map fun b => l.idxOf (rmul a b)) Primrec.id ?_
  exact (list_map fst (primIdx.comp (fst.comp fst) (primMul.comp (snd.comp fst) snd)).to₂).to₂

lemma primCandidates : Primrec candidates := by
  refine list_map ?_ ((Primrec.encode.comp primTable).comp snd).to₂
  exact primFilter (primWords.comp Primrec.id list_length) ((primBeq.comp primUniq Primrec.id).comp snd).to₂

lemma primLeast : Primrec least :=
  list_foldr primCandidates (Primrec.encode.comp primTable)
    (nat_min.comp (fst.comp snd) (snd.comp snd)).to₂

def normal (x : GroupInput) : Option String :=
  some (String.ofList (List.replicate (least (enumRows x)) 'x'))

lemma normal_computable : IsComputableNaming normal := by
  have h : Primrec (fun n : ℕ => List.replicate n ('x'.toNat)) := by
    refine (Primrec.nat_rec' Primrec.id (const ([] : List ℕ))
      (list_cons.comp (const 'x'.toNat) (snd.comp snd)).to₂).of_eq ?_
    intro n
    induction n <;> simp_all [List.replicate_succ]
  exact (option_some.comp (h.comp (primLeast.comp primEnum))).to_comp.of_eq (fun x => by
    simp [normal])

lemma group_candidates {n : ℕ} (gs : List (Equiv.Perm (Fin n))) (v : ℕ) :
    v ∈ candidates (enumRows (encodeGenerators gs)) ↔
      ∃ (k : ℕ) (e : Fin k ≃ generatedGroup gs), Encodable.encode (absTable e) = v :=
  candidates_spec (fun p : generatedGroup gs => img p.val) (img_inj.comp Subtype.val_injective)
    (fun a b => img_mul a.val b.val) _ (enumRows_nd _) (enumRows_spec gs) v

lemma least_iso {m n : ℕ} (gs : List (Equiv.Perm (Fin m))) (hs : List (Equiv.Perm (Fin n))) :
    least (enumRows (encodeGenerators gs)) = least (enumRows (encodeGenerators hs)) ↔
      Nonempty (↥(generatedGroup gs) ≃* ↥(generatedGroup hs)) := by
  let l := enumRows (encodeGenerators gs)
  let r := enumRows (encodeGenerators hs)
  have hl := (group_candidates gs _).1 (least_mem l (enumRows_nd _))
  have hr := (group_candidates hs _).1 (least_mem r (enumRows_nd _))
  constructor
  · intro h
    obtain ⟨k, e, he⟩ := hl
    obtain ⟨j, d, hd⟩ := hr
    exact iso_of_absTable e d (Encodable.encode_injective (he.trans (h.trans hd.symm)))
  · rintro ⟨d⟩
    obtain ⟨k, e, he⟩ := hl
    obtain ⟨j, f, hf⟩ := hr
    apply le_antisymm
    · exact least_le l _ ((group_candidates gs _).2 ⟨j, f.trans d.symm.toEquiv, by rw [absTable_iso, hf]⟩)
    · exact least_le r _ ((group_candidates hs _).2 ⟨k, e.trans d.toEquiv, by rw [absTable_iso, he]⟩)

lemma normal_canonical : IsCanonicalNaming normal := by
  intro m n gs hs s t h1 h2
  simp only [normal, Option.some.injEq] at h1 h2
  subst s
  subst t
  rw [← least_iso gs hs]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  simpa using congrArg (fun s : String => s.toList.length) h

end OMA.GroupNF

theorem OMA.solution : type_of% @OMA.S_mo_288477.main := by
  intro _ _ _
  refine ⟨OMA.GroupNF.normal, OMA.GroupNF.normal_computable, OMA.GroupNF.normal_canonical, ?_⟩
  intro n gs _
  simp [OMA.GroupNF.normal]