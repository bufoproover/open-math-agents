import OMAStatements.S_mo_265125

open Finset

namespace OMA

abbrev CycleVertex (n : ℕ) := ZMod (n + 1)

def jumpPos {n : ℕ} (i : Fin (n / 2)) : CycleVertex n :=
  ((i.val + 1 : ℕ) : CycleVertex n)

lemma jumpPos_val {n : ℕ} (i : Fin (n / 2)) : (jumpPos i).val = i.val + 1 := by
  apply ZMod.val_natCast_of_lt
  have := i.isLt
  omega

lemma jumpPos_ne_zero {n : ℕ} (i : Fin (n / 2)) : jumpPos i ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [jumpPos_val, ZMod.val_zero] at hv
  omega

lemma jumpNeg_val {n : ℕ} (i : Fin (n / 2)) : (-jumpPos i).val = n + 1 - (i.val + 1) := by
  rw [ZMod.neg_val, if_neg (jumpPos_ne_zero i), jumpPos_val]

lemma jumpPos_inj (n : ℕ) : Function.Injective (@jumpPos n) := by
  intro i j h
  have hv := congrArg ZMod.val h
  rw [jumpPos_val, jumpPos_val] at hv
  exact Fin.ext (by omega)

lemma jumpPos_ne_jumpNeg {n : ℕ} (i j : Fin (n / 2)) : jumpPos i ≠ -jumpPos j := by
  intro h
  have hv := congrArg ZMod.val h
  rw [jumpPos_val, jumpNeg_val] at hv
  have := i.isLt
  have := j.isLt
  omega

def antiJump (n : ℕ) : CycleVertex n :=
  (((n + 1) / 2 : ℕ) : CycleVertex n)

lemma antiJump_val (n : ℕ) : (antiJump n).val = (n + 1) / 2 := by
  apply ZMod.val_natCast_of_lt
  omega

lemma antiJump_ne_zero {n : ℕ} (h : n % 2 = 1) : antiJump n ≠ 0 := by
  intro he
  have hv := congrArg ZMod.val he
  rw [antiJump_val, ZMod.val_zero] at hv
  omega

lemma neg_antiJump {n : ℕ} (h : n % 2 = 1) : -antiJump n = antiJump n := by
  apply (ZMod.natCast_rightInverse (n := n + 1)).injective
  rw [ZMod.neg_val, if_neg (antiJump_ne_zero h), antiJump_val]
  omega

lemma antiJump_ne_pos {n : ℕ} (h : n % 2 = 1) (i : Fin (n / 2)) : antiJump n ≠ jumpPos i := by
  intro he
  have hv := congrArg ZMod.val he
  rw [antiJump_val, jumpPos_val] at hv
  have := i.isLt
  omega

def jumpPairs {n : ℕ} (s : Finset (Fin (n / 2))) : Finset (CycleVertex n) :=
  s.image jumpPos ∪ s.image (fun i => -jumpPos i)

lemma mem_jumpPairs {n : ℕ} {s : Finset (Fin (n / 2))} {x : CycleVertex n} :
    x ∈ jumpPairs s ↔ (∃ i ∈ s, jumpPos i = x) ∨ (∃ i ∈ s, -jumpPos i = x) := by
  simp only [jumpPairs, mem_union, mem_image]

lemma zero_notMem_jumpPairs {n : ℕ} (s : Finset (Fin (n / 2))) : 0 ∉ jumpPairs s := by
  rw [mem_jumpPairs]
  rintro (⟨i, _, hi⟩ | ⟨i, _, hi⟩)
  · exact jumpPos_ne_zero i hi
  · exact jumpPos_ne_zero i (by simpa using hi)

lemma neg_mem_jumpPairs {n : ℕ} {s : Finset (Fin (n / 2))} {x : CycleVertex n}
    (hx : x ∈ jumpPairs s) : -x ∈ jumpPairs s := by
  rw [mem_jumpPairs] at hx ⊢
  rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact Or.inr ⟨i, hi, rfl⟩
  · exact Or.inl ⟨i, hi, (neg_neg _).symm⟩

lemma card_jumpPairs {n : ℕ} (s : Finset (Fin (n / 2))) : (jumpPairs s).card = s.card + s.card := by
  have hd : Disjoint (s.image jumpPos) (s.image (fun i => -jumpPos i)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, _, hi⟩ := mem_image.mp hx
    obtain ⟨j, _, hj⟩ := mem_image.mp hy
    exact jumpPos_ne_jumpNeg i j (hi.trans hj.symm)
  rw [jumpPairs, card_union_of_disjoint hd, card_image_of_injective _ (jumpPos_inj n),
    card_image_of_injective _ (fun _ _ h => jumpPos_inj n (neg_injective h))]

lemma antiJump_notMem_jumpPairs {n : ℕ} (h : n % 2 = 1) (s : Finset (Fin (n / 2))) :
    antiJump n ∉ jumpPairs s := by
  rw [mem_jumpPairs]
  rintro (⟨i, _, hi⟩ | ⟨i, _, hi⟩)
  · exact antiJump_ne_pos h i hi.symm
  · have hh := congrArg Neg.neg hi
    rw [neg_neg, neg_antiJump h] at hh
    exact antiJump_ne_pos h i hh.symm

def jumpSet {n : ℕ} (s : Finset (Fin (n / 2))) (r : ℕ) : Finset (CycleVertex n) :=
  if r % 2 = 1 then insert (antiJump n) (jumpPairs s) else jumpPairs s

lemma zero_notMem_jumpSet {n r : ℕ} (h : r % 2 = 1 → n % 2 = 1)
    (s : Finset (Fin (n / 2))) : 0 ∉ jumpSet s r := by
  unfold jumpSet
  split_ifs with hr
  · simp [zero_notMem_jumpPairs s, (antiJump_ne_zero (h hr)).symm]
  · exact zero_notMem_jumpPairs s

lemma neg_mem_jumpSet {n r : ℕ} (h : r % 2 = 1 → n % 2 = 1) {s : Finset (Fin (n / 2))}
    {x : CycleVertex n} (hx : x ∈ jumpSet s r) : -x ∈ jumpSet s r := by
  unfold jumpSet at hx ⊢
  split_ifs at hx ⊢ with hr
  · rw [mem_insert] at hx ⊢
    rcases hx with rfl | hx
    · exact Or.inl (neg_antiJump (h hr))
    · exact Or.inr (neg_mem_jumpPairs hx)
  · exact neg_mem_jumpPairs hx

lemma card_jumpSet {n r : ℕ} (h : r % 2 = 1 → n % 2 = 1)
    {s : Finset (Fin (n / 2))} (hs : s.card = r / 2) : (jumpSet s r).card = r := by
  unfold jumpSet
  split_ifs with hr
  · rw [card_insert_of_notMem (antiJump_notMem_jumpPairs (h hr) s), card_jumpPairs, hs]
    omega
  · rw [card_jumpPairs, hs]
    omega

lemma jumpPos_mem_jumpSet {n r : ℕ} (h : r % 2 = 1 → n % 2 = 1)
    {s : Finset (Fin (n / 2))} (i : Fin (n / 2)) : jumpPos i ∈ jumpSet s r ↔ i ∈ s := by
  have hp : jumpPos i ∈ jumpPairs s ↔ i ∈ s := by
    rw [mem_jumpPairs]
    constructor
    · rintro (⟨j, hj, he⟩ | ⟨j, _, he⟩)
      · rwa [jumpPos_inj n he] at hj
      · exact (jumpPos_ne_jumpNeg i j he.symm).elim
    · exact fun hi => Or.inl ⟨i, hi, rfl⟩
  unfold jumpSet
  split_ifs with hr
  · simp [hp, (antiJump_ne_pos (h hr) i).symm]
  · exact hp

def jumpGraph {n : ℕ} (t : Finset (CycleVertex n)) (h0 : 0 ∉ t)
    (hn : ∀ {x}, x ∈ t → -x ∈ t) : SimpleGraph (CycleVertex n) where
  Adj v w := w - v ∈ t
  symm := ⟨by
    intro v w hvw
    simpa only [neg_sub] using hn hvw⟩
  loopless := ⟨by simpa only [sub_self] using fun _ : CycleVertex n => h0⟩

lemma jumpGraph_ncard {n : ℕ} (t : Finset (CycleVertex n)) (h0 : 0 ∉ t)
    (hn : ∀ {x}, x ∈ t → -x ∈ t) (v : CycleVertex n) :
    ((jumpGraph t h0 hn).neighborSet v).ncard = t.card := by
  let f : CycleVertex n → CycleVertex n := fun x => x + v
  have hf : Function.Injective f := fun _ _ h => add_right_cancel h
  have hset : (jumpGraph t h0 hn).neighborSet v = f '' (t : Set (CycleVertex n)) := by
    ext x
    change x - v ∈ t ↔ ∃ y ∈ (t : Set (CycleVertex n)), f y = x
    constructor
    · intro hx
      exact ⟨x - v, hx, sub_add_cancel _ _⟩
    · rintro ⟨y, hy, rfl⟩
      change y ∈ t at hy
      simpa only [f, add_sub_cancel_right] using hy
  rw [hset, Set.ncard_image_of_injective _ hf, Set.ncard_coe_finset]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_265125.main := by
  classical
  intro n r
  by_cases h : r % 2 = 1 ∧ n % 2 = 0
  · simp [h]
  rw [if_neg h]
  have hn : r % 2 = 1 → n % 2 = 1 := by
    intro hr
    omega
  let t := (univ : Finset (Fin (n / 2))).powersetCard (r / 2)
  have ht : t.card = (n / 2).choose (r / 2) := by simp [t, card_powersetCard]
  let : Finite (S_mo_265125.RegularGraphs n r) := by
    unfold S_mo_265125.RegularGraphs
    infer_instance
  let f : t → S_mo_265125.RegularGraphs n r := fun s =>
    ⟨jumpGraph (jumpSet s.val r) (zero_notMem_jumpSet hn s.val) (neg_mem_jumpSet hn),
      fun v => (jumpGraph_ncard _ _ _ v).trans (card_jumpSet hn (mem_powersetCard.mp s.prop).2)⟩
  rw [← ht, ← Nat.card_eq_finsetCard]
  apply Nat.card_le_card_of_injective f
  intro s s' he
  apply Subtype.ext
  ext i
  have hadj := congrArg (fun g : S_mo_265125.RegularGraphs n r => g.val.Adj 0 (jumpPos i)) he
  change (jumpPos i - 0 ∈ jumpSet s.val r) = (jumpPos i - 0 ∈ jumpSet s'.val r) at hadj
  simp only [sub_zero, jumpPos_mem_jumpSet hn] at hadj
  rw [hadj]
