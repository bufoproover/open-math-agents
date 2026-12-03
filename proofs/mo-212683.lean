import OMAStatements.S_mo_212683

namespace OMA.S_mo_212683

variable {P : Type*} {n : ℕ}

def switched (w : Fin n ≃ P) (j k : Fin n) : Fin n ≃ P :=
  (Equiv.swap j k).trans w

@[simp] lemma switched_left (w : Fin n ≃ P) (j k : Fin n) : switched w j k j = w k := by
  simp [switched]

@[simp] lemma switched_right (w : Fin n ≃ P) (j k : Fin n) : switched w j k k = w j := by
  simp [switched]

lemma switched_other (w : Fin n ≃ P) {j k a : Fin n} (hj : a ≠ j) (hk : a ≠ k) :
    switched w j k a = w a := by
  simp [switched, Equiv.swap_apply_of_ne_of_ne hj hk]

lemma switched_twice (w : Fin n ≃ P) (j k : Fin n) : switched (switched w j k) j k = w := by
  ext a
  by_cases hj : a = j
  · subst a; simp
  by_cases hk : a = k
  · subst a; simp
  rw [switched_other _ hj hk, switched_other _ hj hk]

variable [PartialOrder P]

abbrev Apart (a b : P) : Prop := ¬ (a ≤ b ∨ b ≤ a)

def patA (w : Fin n ≃ P) (j k : Fin n) : Prop :=
  ∃ i, i < j ∧ j < k ∧ w i < w j ∧ w k < w j ∧ Apart (w i) (w k)

def patB (w : Fin n ≃ P) (j k : Fin n) : Prop :=
  ∃ i, i < j ∧ j < k ∧ w i < w k ∧ w j < w k ∧ Apart (w i) (w j)

structure FirstB (w : Fin n ≃ P) (j k : Fin n) : Prop where
  occ : patB w j k
  end_le : ∀ {h l}, patB w h l → k ≤ l
  mid_le : ∀ {h}, patB w h k → j ≤ h

structure GreatA (w : Fin n ≃ P) (j k : Fin n) : Prop where
  occ : patA w j k
  end_le : ∀ {h l}, patA w h l → l ≤ k
  mid_le : ∀ {h}, patA w h k → h ≤ j

def good (w : Fin n ≃ P) (k : Fin n) : Prop :=
  ∀ ⦃h l⦄, patA w h l → l ≤ k

lemma noA {w : Fin n ≃ P} (ha : avoidsTopMiddle w) {j k} (hh : patA w j k) : False := by
  obtain ⟨i, hi⟩ := hh
  exact ha ⟨i, j, k, hi⟩

lemma patB_pair (w : Fin n ≃ P) {i j k : Fin n} (hi : i < k) (hj : j < k)
    (hi' : w i < w k) (hj' : w j < w k) (hab : Apart (w i) (w j)) :
    ∃ h, patB w h k := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact ⟨j, i, h, hj, hi', hj', hab⟩
  · exact (hab (Or.inl le_rfl)).elim
  · exact ⟨i, j, h, hi, hj', hi', fun e ↦ hab e.symm⟩

lemma new_occ {w : Fin n ≃ P} {j k : Fin n} (h : patB w j k) :
    patA (switched w j k) j k := by
  obtain ⟨i, hij, hjk, hiy, hjy, hinc⟩ := h
  refine ⟨i, hij, hjk, ?_, ?_, ?_⟩
  · simpa only [switched_left, switched_other w hij.ne (hij.trans hjk).ne] using hiy
  · simpa only [switched_left, switched_right] using hjy
  · simpa only [switched_right, switched_other w hij.ne (hij.trans hjk).ne] using hinc

lemma new_endB {w : Fin n ≃ P} {j k : Fin n} (b : FirstB w j k) :
    ∀ {h l}, patB (switched w j k) h l → k ≤ l := by
  obtain ⟨i, hij, hjk, hiy, hjy, hinc⟩ := b.occ
  intro h l hl
  by_contra! hlt
  obtain ⟨p, hph, hhl, hp, hh, hab⟩ := hl
  have hp' := hph.trans hhl
  by_cases e : l = j
  · subst l
    simp only [switched_left, switched_other w hp'.ne (hp'.trans hjk).ne,
      switched_other w hhl.ne (hhl.trans hjk).ne] at hp hh hab
    exact (not_le_of_gt hhl) (b.mid_le ⟨p, hph, hhl.trans hjk, hp, hh, hab⟩)
  rw [switched_other w e hlt.ne] at hp hh
  by_cases ep : p = j
  · subst p
    rw [switched_left] at hp
    exact (not_le_of_gt hlt) (b.end_le ⟨i, hij, hp', hiy.trans hp, hjy.trans hp, hinc⟩)
  by_cases eh : h = j
  · subst h
    rw [switched_left] at hh
    exact (not_le_of_gt hlt) (b.end_le ⟨i, hij, hhl, hiy.trans hh, hjy.trans hh, hinc⟩)
  simp only [switched_other w ep (hp'.trans hlt).ne, switched_other w eh (hhl.trans hlt).ne] at hp hh hab
  exact (not_le_of_gt hlt) (b.end_le ⟨p, hph, hhl, hp, hh, hab⟩)

lemma new_good {w : Fin n ≃ P} {j k : Fin n} (b : FirstB w j k) (g : good w k) :
    good (switched w j k) k := by
  obtain ⟨i, hij, hjk, hiy, hjy, hinc⟩ := b.occ
  intro q r h
  by_contra! hr
  obtain ⟨p, hpq, hqr, hp, hz, hab⟩ := h
  rw [switched_other w (hjk.trans hr).ne' hr.ne'] at hz hab
  by_cases eq : q = j
  · subst q
    simp only [switched_left, switched_other w hpq.ne (hpq.trans hjk).ne] at hp hz hab
    exact (not_le_of_gt hr) (g ⟨p, hpq.trans hjk, hr, hp, hz, hab⟩)
  by_cases eq' : q = k
  · subst q
    rw [switched_right] at hp hz
    by_cases ep : p = j
    · subst p
      rw [switched_left] at hp
      exact lt_asymm hjy hp
    simp only [switched_other w ep hpq.ne] at hp hab
    exact (not_le_of_gt hr) (g ⟨p, hpq, hr, hp.trans hjy, hz.trans hjy, hab⟩)
  rw [switched_other w eq eq'] at hp hz
  by_cases ep : p = j
  · subst p
    rw [switched_left] at hp hab
    rcases lt_or_gt_of_ne eq' with hqk | hkq
    · exact (not_le_of_gt hqk) (b.end_le ⟨i, hij, hpq, hiy.trans hp, hjy.trans hp, hinc⟩)
    · exact (not_le_of_gt hr) (g ⟨k, hkq, hqr, hp, hz, hab⟩)
  by_cases ep' : p = k
  · subst p
    rw [switched_right] at hp hab
    exact (not_le_of_gt hr) (g ⟨j, hjk.trans hpq, hqr, hp, hz, hab⟩)
  rw [switched_other w ep ep'] at hp hab
  exact (not_le_of_gt hr) (g ⟨p, hpq, hqr, hp, hz, hab⟩)

lemma new_great {w : Fin n ≃ P} {j k : Fin n} (b : FirstB w j k) (g : good w k) :
    GreatA (switched w j k) j k := by
  refine ⟨new_occ b.occ, fun {_ _} h ↦ new_good b g h, ?_⟩
  obtain ⟨i, hij, hjk, hiy, hjy, hinc⟩ := b.occ
  intro q h
  by_contra! hq
  obtain ⟨p, hpq, hqk, hp, hx, hab⟩ := h
  simp only [switched_right, switched_other w hq.ne' hqk.ne] at hp hx hab
  by_cases ep : p = j
  · subst p
    rw [switched_left] at hp
    exact (not_le_of_gt hqk) (b.end_le ⟨i, hij, hq, hiy.trans hp, hjy.trans hp, hinc⟩)
  simp only [switched_other w ep (hpq.trans hqk).ne] at hp hab
  obtain ⟨s, hs⟩ := patB_pair w hpq hq hp hx hab
  exact (not_le_of_gt hqk) (b.end_le hs)

lemma great_unique {w : Fin n ≃ P} {j k j' k' : Fin n}
    (h : GreatA w j k) (h' : GreatA w j' k') : j = j' ∧ k = k' := by
  have e : k = k' := le_antisymm (h'.end_le h.occ) (h.end_le h'.occ)
  subst k'
  exact ⟨le_antisymm (h'.mid_le h.occ) (h.mid_le h'.occ), rfl⟩

lemma first_exists {w : Fin n ≃ P} (h : ¬ avoidsTopLast w) : ∃ j k, FirstB w j k := by
  classical
  have ex : ∃ j k, patB w j k := by
    obtain ⟨i, j, k, hi⟩ := not_not.mp h
    exact ⟨j, k, i, hi⟩
  let E := Finset.univ.filter (fun k : Fin n ↦ ∃ j, patB w j k)
  have memE (k : Fin n) : k ∈ E ↔ ∃ j, patB w j k := by simp [E]
  have hE : E.Nonempty := by
    obtain ⟨j, k, hjk⟩ := ex
    exact ⟨k, (memE k).2 ⟨j, hjk⟩⟩
  let k := E.min' hE
  let M := Finset.univ.filter (fun j : Fin n ↦ patB w j k)
  have memM (j : Fin n) : j ∈ M ↔ patB w j k := by simp [M]
  have hM : M.Nonempty := by
    obtain ⟨j, hj⟩ := (memE k).1 (E.min'_mem hE)
    exact ⟨j, (memM j).2 hj⟩
  let j := M.min' hM
  exact ⟨j, k, (memM j).1 (M.min'_mem hM),
    fun {a b} h ↦ E.min'_le b ((memE b).2 ⟨a, h⟩),
    fun {a} h ↦ M.min'_le a ((memM a).2 h)⟩

open scoped BigOperators

def below [Fintype P] [DecidableLT P] (x : P) : Finset P := Finset.univ.filter (· < x)

lemma below_lt [Fintype P] [DecidableLT P] {x y : P} (h : x < y) :
    (below x).card < (below y).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.trans h⟩
  · intro e
    have hh : x ∈ below y := by simp [below, h]
    rw [← e] at hh
    simp [below] at hh

def weight [Fintype P] [DecidableLT P] (w : Fin n ≃ P) : ℕ :=
  ∑ r : Fin n, r.val * (below (w r)).card

lemma weight_lt [Fintype P] [DecidableLT P] {w : Fin n ≃ P} {j k : Fin n}
    (h : patB w j k) : weight (switched w j k) < weight w := by
  obtain ⟨i, hij, hjk, hiy, hjy, hinc⟩ := h
  let S := (Finset.univ.erase j).erase k
  have hk : k ∈ Finset.univ.erase j := by simp [hjk.ne']
  have split (f : Fin n → ℕ) : (∑ r, f r) = (∑ r ∈ S, f r) + f k + f j := by
    rw [Finset.sum_erase_add _ _ hk, Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  unfold weight
  rw [split, split]
  simp only [switched_left, switched_right]
  have eqsum : (∑ r ∈ S, r.val * (below (switched w j k r)).card) =
      ∑ r ∈ S, r.val * (below (w r)).card := by
    apply Finset.sum_congr rfl
    intro r hr
    simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hr
    rw [switched_other w hr.2 hr.1]
  rw [eqsum]
  have hp : (0 : ℤ) < ((k.val : ℤ) - j.val) *
      (((below (w k)).card : ℤ) - (below (w j)).card) :=
    mul_pos (sub_pos.mpr (by exact_mod_cast (show j.val < k.val from hjk)))
      (sub_pos.mpr (by exact_mod_cast below_lt hjy))
  zify
  nlinarith only [hp]

inductive Route (root : Fin n ≃ P) : (Fin n ≃ P) → Prop
  | start : Route root root
  | step {w j k v} : Route root w → FirstB w j k → good w k →
      v = switched w j k → Route root v

lemma route_cases {b v : Fin n ≃ P} (p : Route b v) :
    v = b ∨ ∃ w j k, Route b w ∧ FirstB w j k ∧ good w k ∧ v = switched w j k := by
  cases p with
  | start => exact Or.inl rfl
  | step p f g e => exact Or.inr ⟨_, _, _, p, f, g, e⟩

lemma route_unique {a b w : Fin n ≃ P} (ha : avoidsTopMiddle a) (hb : avoidsTopMiddle b)
    (pa : Route a w) (pb : Route b w) : a = b := by
  revert pb
  induction pa with
  | start =>
    intro pb
    rcases route_cases pb with eq | ⟨w', j', k', _, f', _, eq⟩
    · exact eq
    · exact (noA ha (eq.symm ▸ new_occ f'.occ)).elim
  | @step w j k v p f g e ih =>
    intro pb
    have ga : GreatA v j k := by rw [e]; exact new_great f g
    rcases route_cases pb with eq | ⟨w', j', k', p', f', g', e'⟩
    · exact (noA hb (eq ▸ ga.occ)).elim
    · have gb : GreatA v j' k' := by rw [e']; exact new_great f' g'
      obtain ⟨rfl, rfl⟩ := great_unique ga gb
      have hw : w = w' := by
        simpa only [switched_twice] using congrArg (fun z ↦ switched z j k) (e.symm.trans e')
      exact ih (hw.symm ▸ p')

lemma terminal_from [Fintype P] (a : Fin n ≃ P) (ha : avoidsTopMiddle a) :
    ∃ t, Route a t ∧ avoidsTopLast t := by
  classical
  have general (m : ℕ) (w : Fin n ≃ P) (hm : weight w = m) (p : Route a w)
      (hw : ∀ ⦃j k⦄, patB w j k → good w k) : ∃ t, Route a t ∧ avoidsTopLast t := by
    induction m using Nat.strong_induction_on generalizing w with
    | h m ih =>
      by_cases h : avoidsTopLast w
      · exact ⟨w, p, h⟩
      obtain ⟨j, k, f⟩ := first_exists h
      have g := hw f.occ
      apply ih (weight (switched w j k)) (hm ▸ weight_lt f.occ) _ rfl (.step p f g rfl)
      intro j' k' h' q r ha'
      exact ((new_good f g) ha').trans (new_endB f h')
  apply general _ a rfl .start
  intro j k h q r hA
  exact (noA ha hA).elim

end OMA.S_mo_212683

open OMA.S_mo_212683

theorem OMA.solution : type_of% @OMA.S_mo_212683.main := by
  classical
  intro P _ _
  let _ := Fintype.ofFinite P
  let f (a : {σ : Fin (Nat.card P) ≃ P // avoidsTopMiddle σ}) :
      {σ : Fin (Nat.card P) ≃ P // avoidsTopLast σ} :=
    ⟨(terminal_from a.val a.prop).choose, (terminal_from a.val a.prop).choose_spec.2⟩
  apply Nat.card_le_card_of_injective f
  intro a b h
  apply Subtype.ext
  have pa := (terminal_from a.val a.prop).choose_spec.1
  have pb := (terminal_from b.val b.prop).choose_spec.1
  have he : (terminal_from a.val a.prop).choose = (terminal_from b.val b.prop).choose :=
    congrArg Subtype.val h
  rw [← he] at pb
  exact route_unique a.prop b.prop pa pb
