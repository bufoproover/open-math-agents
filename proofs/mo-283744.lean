import OMAStatements.S_mo_283744

open Finset
open scoped BigOperators

namespace OMA.Transport283744

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]

def touch (T : α → Finset β) (J : Finset β) : Finset α :=
  univ.filter (fun a => ¬ Disjoint (T a) J)

@[simp] theorem mem_touch {T : α → Finset β} {J : Finset β} {a : α} :
    a ∈ touch T J ↔ ∃ b ∈ J, b ∈ T a := by
  simp only [touch, mem_filter, mem_univ, true_and, Finset.disjoint_left]
  push Not
  tauto

section Finite

variable [DecidableEq α]

def dropEdge (T : α → Finset β) (a : α) (b : β) : α → Finset β :=
  fun x => if x = a then (T x).erase b else T x

@[simp] lemma mem_dropEdge {T : α → Finset β} {a x : α} {b y : β} :
    y ∈ dropEdge T a b x ↔ y ∈ T x ∧ (x ≠ a ∨ y ≠ b) := by
  by_cases h : x = a <;> simp [dropEdge, h, and_comm]

lemma touch_sum (T : α → Finset β) (R : α → ℝ) (J : Finset β) :
    (touch T J).sum R = ∑ x, if x ∈ touch T J then R x else 0 := by
  rw [← sum_filter]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]

lemma touch_drop_of_row (T : α → Finset β) (R : α → ℝ) (a : α) (b : β)
    (ha : R a = 0) (J : Finset β) : (touch (dropEdge T a b) J).sum R = (touch T J).sum R := by
  rw [touch_sum, touch_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx : x = a
  · subst x
    simp [ha]
  · simp [hx]

lemma touch_drop_of_col (T : α → Finset β) (R : α → ℝ) (s : β → ℝ) (a : α) (b : β)
    (hR : ∀ x, 0 ≤ R x) (hb : s b = 0)
    (h : ∀ J, J.sum s ≤ (touch T J).sum R) (J : Finset β) :
    J.sum s ≤ (touch (dropEdge T a b) J).sum R := by
  have hs : (J.erase b).sum s = J.sum s := by
    by_cases hbJ : b ∈ J
    · have he := sum_erase_add J s hbJ
      simpa [hb] using he
    · rw [erase_eq_of_notMem hbJ]
  rw [← hs]
  refine (h _).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hR x))
  intro x hx
  obtain ⟨y, hy, ht⟩ := mem_touch.mp hx
  rw [mem_erase] at hy
  exact mem_touch.mpr ⟨y, hy.2, mem_dropEdge.mpr ⟨ht, Or.inr hy.1⟩⟩

lemma touch_drop_of_tight (T : α → Finset β) (R : α → ℝ) (s : β → ℝ) (a : α) (b : β)
    (hR : ∀ x, 0 ≤ R x) (h : ∀ J, J.sum s ≤ (touch T J).sum R)
    (V : Finset β) (hb : b ∉ V) (ha : a ∈ touch T V)
    (ht : V.sum s = (touch T V).sum R) (J : Finset β) :
    J.sum s ≤ (touch (dropEdge T a b) J).sum R := by
  have hk : (touch T (J ∪ V)).sum R + (touch T (J ∩ V)).sum R ≤
      (touch T V).sum R + (touch (dropEdge T a b) J).sum R := by
    simp only [touch_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have hu : x ∈ touch T (J ∪ V) ↔ x ∈ touch T J ∨ x ∈ touch T V := by
      simp only [mem_touch, mem_union]
      aesop
    have hi : x ∈ touch T (J ∩ V) → x ∈ touch T V ∧ x ∈ touch (dropEdge T a b) J := by
      simp only [mem_touch, mem_inter, mem_dropEdge]
      rintro ⟨y, ⟨hyJ, hyV⟩, hyT⟩
      exact ⟨⟨y, hyV, hyT⟩, ⟨y, hyJ, hyT, Or.inr (by rintro rfl; exact hb hyV)⟩⟩
    have hU : x ∈ touch T (J ∪ V) → x ∈ touch T V ∨ x ∈ touch (dropEdge T a b) J := by
      intro hx
      by_cases he : x = a
      · exact Or.inl (he ▸ ha)
      · rcases hu.mp hx with hj | hv
        · obtain ⟨y, hyJ, hyT⟩ := mem_touch.mp hj
          exact Or.inr (mem_touch.mpr ⟨y, hyJ, mem_dropEdge.mpr ⟨hyT, Or.inl he⟩⟩)
        · exact Or.inl hv
    have hn := hR x
    split_ifs <;> grind
  have hsum : (J ∪ V).sum s + (J ∩ V).sum s = J.sum s + V.sum s := Finset.sum_union_inter
  linarith [h (J ∪ V), h (J ∩ V)]

lemma sum_sub_at {γ : Type} [DecidableEq γ] (U : Finset γ)
    (f : γ → ℝ) (a : γ) (e : ℝ) :
    (∑ x ∈ U, (f x - if x = a then e else 0)) =
      (∑ x ∈ U, f x) - (if a ∈ U then e else 0) := by
  rw [sum_sub_distrib]
  simp [Finset.sum_ite_eq']

lemma residual (T : α → Finset β) (R : α → ℝ) (s : β → ℝ)
    (a : α) (b : β) (hab : b ∈ T a) (e : ℝ)
    (h : ∀ J, J.sum s ≤ (touch T J).sum R)
    (hmin : ∀ J, b ∉ J → a ∈ touch T J → e ≤ (touch T J).sum R - J.sum s) :
    ∀ J, J.sum (fun y => s y - if y = b then e else 0) ≤
      (touch T J).sum (fun x => R x - if x = a then e else 0) := by
  intro J
  rw [sum_sub_at, sum_sub_at]
  have hj := h J
  by_cases hb : b ∈ J
  · have ha : a ∈ touch T J := mem_touch.mpr ⟨b, hb, hab⟩
    simp [hb, ha, hj]
  · by_cases ha : a ∈ touch T J
    · have hl := hmin J hb ha
      simp only [if_neg hb, if_pos ha, sub_zero]
      linarith
    · simpa [hb, ha] using hj

lemma step_size (T : α → Finset β) (R : α → ℝ) (s : β → ℝ) (a : α) (b : β) :
    ∃ e : ℝ, e ≤ R a ∧ e ≤ s b ∧
      (∀ J, b ∉ J → a ∈ touch T J → e ≤ (touch T J).sum R - J.sum s) ∧
      (e = R a ∨ e = s b ∨ ∃ J, b ∉ J ∧ a ∈ touch T J ∧
        e = (touch T J).sum R - J.sum s) := by
  classical
  let F : Finset (Finset β) := univ.filter (fun J => b ∉ J ∧ a ∈ touch T J)
  let d := fun J => (touch T J).sum R - J.sum s
  let S := insert (R a) (insert (s b) (F.image d))
  have hs : S.Nonempty := ⟨R a, mem_insert_self _ _⟩
  refine ⟨S.min' hs, min'_le _ _ (mem_insert_self _ _), min'_le _ _ (mem_insert_of_mem (mem_insert_self _ _)), ?_, ?_⟩
  · intro J hj ha
    apply min'_le S _
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem d (mem_filter.mpr ⟨mem_univ _, hj, ha⟩)))
  · have hm := min'_mem S hs
    change S.min' hs ∈ insert (R a) (insert (s b) (F.image d)) at hm
    rw [mem_insert, mem_insert, mem_image] at hm
    rcases hm with h | h | ⟨J, hJ, he⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hj := (mem_filter.mp hJ).2
      exact Or.inr (Or.inr ⟨J, hj.1, hj.2, he.symm⟩)

structure Flow (T : α → Finset β) (R : α → ℝ) (s : β → ℝ) (A : α → β → ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ A a b
  zeros : ∀ a b, b ∉ T a → A a b = 0
  rows : ∀ a, ∑ b, A a b = R a
  cols : ∀ b, ∑ a, A a b = s b

lemma add_edge {T U : α → Finset β} {R : α → ℝ} {s : β → ℝ} {A : α → β → ℝ}
    {a : α} {b : β} {e : ℝ} (hab : b ∈ T a) (he : 0 ≤ e) (hUT : ∀ x, U x ⊆ T x)
    (hA : Flow U (fun x => R x - if x = a then e else 0)
      (fun y => s y - if y = b then e else 0) A) :
    Flow T R s (fun x y => A x y + if x = a ∧ y = b then e else 0) := by
  constructor
  · intro x y
    exact add_nonneg (hA.nonneg x y) (by split_ifs <;> positivity)
  · intro x y hy
    rw [hA.zeros x y (fun h => hy (hUT x h)), zero_add, if_neg]
    rintro ⟨rfl, rfl⟩
    exact hy hab
  · intro x
    rw [sum_add_distrib, hA.rows]
    by_cases hx : x = a <;> simp [hx, sum_ite_eq']
  · intro y
    rw [sum_add_distrib, hA.cols]
    by_cases hy : y = b <;> simp [hy, sum_ite_eq']

lemma sub_nonneg_at {γ : Type} [DecidableEq γ] (f : γ → ℝ) (a : γ) (e : ℝ)
    (hf : ∀ x, 0 ≤ f x) (he : e ≤ f a) : ∀ x, 0 ≤ f x - if x = a then e else 0 := by
  intro x
  by_cases hx : x = a
  · subst x
    simpa using sub_nonneg.mpr he
  · simpa [hx] using hf x

lemma finite_weak (T : α → Finset β) (R : α → ℝ) (s : β → ℝ)
    (hR : ∀ x, 0 ≤ R x) (hs : ∀ y, 0 ≤ s y)
    (ht : ∑ x, R x = ∑ y, s y)
    (h : ∀ J, J.sum s ≤ (touch T J).sum R) : ∃ A, Flow T R s A := by
  induction hN : (∑ x, (T x).card) using Nat.strong_induction_on generalizing T R s with
  | h k ih =>
    by_cases hE : ∃ a b, b ∈ T a
    · obtain ⟨a, b, hab⟩ := hE
      obtain ⟨e, heR, hes, hemin, heq⟩ := step_size T R s a b
      have he : 0 ≤ e := by
        rcases heq with h1 | h2 | ⟨J, _, _, h3⟩
        · exact h1.symm ▸ hR a
        · exact h2.symm ▸ hs b
        · exact h3.symm ▸ sub_nonneg.mpr (h J)
      let R' x := R x - if x = a then e else 0
      let s' y := s y - if y = b then e else 0
      have hR' : ∀ x, 0 ≤ R' x := sub_nonneg_at R a e hR heR
      have hs' : ∀ y, 0 ≤ s' y := sub_nonneg_at s b e hs hes
      have ht' : ∑ x, R' x = ∑ y, s' y := by
        simp only [R', s', sum_sub_at, mem_univ, if_true, ht]
      have h' : ∀ J, J.sum s' ≤ (touch T J).sum R' := residual T R s a b hab e h hemin
      let U := dropEdge T a b
      have hUT : ∀ x, U x ⊆ T x := fun _ _ hy => (mem_dropEdge.mp hy).1
      have hlt : (∑ x, (U x).card) < k := by
        rw [← hN]
        apply sum_lt_sum (fun x _ => card_le_card (hUT x))
        exact ⟨a, mem_univ _, by simpa [U, dropEdge] using (card_erase_lt_of_mem hab)⟩
      have hU : ∀ J, J.sum s' ≤ (touch U J).sum R' := by
        rcases heq with h1 | h2 | ⟨J, hb, ha, heq⟩
        · intro V
          rw [touch_drop_of_row T R' a b (by simp [R', h1])]
          exact h' V
        · exact touch_drop_of_col T R' s' a b hR' (by simp [s', h2]) h'
        · apply touch_drop_of_tight T R' s' a b hR' h' J hb ha
          simp only [R', s', sum_sub_at, if_neg hb, if_pos ha, sub_zero]
          linarith
      obtain ⟨A, hA⟩ := ih _ hlt U R' s' hR' hs' ht' hU rfl
      exact ⟨_, add_edge hab he hUT hA⟩
    · have hz (b : β) : s b = 0 := by
        have hh := h {b}
        have he : touch T {b} = ∅ := by
          ext x
          simp only [mem_touch, mem_singleton, notMem_empty, iff_false]
          exact fun ⟨y, _, hy⟩ => hE ⟨x, y, hy⟩
        rw [he, sum_empty, sum_singleton] at hh
        exact le_antisymm hh (hs b)
      have hrz (a : α) : R a = 0 := by
        have ha : R a ≤ ∑ x, R x := single_le_sum (fun x _ => hR x) (mem_univ a)
        rw [ht] at ha
        exact le_antisymm (by simpa [hz] using ha) (hR a)
      exact ⟨fun _ _ => 0, ⟨by simp, by simp, by simp [hrz], by simp [hz]⟩⟩

lemma finite_strict (T : α → Finset β) (R : α → ℝ) (s : β → ℝ)
    (hR : ∀ x, 0 < R x) (hs : ∀ y, 0 < s y)
    (ht : ∑ x, R x = ∑ y, s y)
    (h : ∀ J, J.sum s ≤ (touch T J).sum R)
    (hstrict : ∀ a b, b ∈ T a → ∀ J, b ∉ J → a ∈ touch T J → J.sum s < (touch T J).sum R) :
    ∃ A, Flow T R s A ∧ (∀ a b, b ∈ T a → 0 < A a b) := by
  have hRn (x : α) := (hR x).le
  have hsn (y : β) := (hs y).le
  have one (a b) (hab : b ∈ T a) : ∃ A, Flow T R s A ∧ 0 < A a b := by
    obtain ⟨e, heR, hes, hemin, heq⟩ := step_size T R s a b
    have he : 0 < e := by
      rcases heq with h1 | h2 | ⟨J, hb, ha, h3⟩
      · exact h1.symm ▸ hR a
      · exact h2.symm ▸ hs b
      · exact h3.symm ▸ sub_pos.mpr (hstrict a b hab J hb ha)
    let R' x := R x - if x = a then e else 0
    let s' y := s y - if y = b then e else 0
    have ht' : ∑ x, R' x = ∑ y, s' y := by
      simp only [R', s', sum_sub_at, mem_univ, if_true, ht]
    obtain ⟨A, hA⟩ := finite_weak T R' s' (sub_nonneg_at R a e hRn heR)
      (sub_nonneg_at s b e hsn hes) ht' (residual T R s a b hab e h hemin)
    refine ⟨_, add_edge hab he.le (fun _ => Subset.rfl) hA, ?_⟩
    simpa only [true_and, if_true] using add_pos_of_nonneg_of_pos (hA.nonneg a b) he
  have all (E : Finset (α × β)) : ∃ A, Flow T R s A ∧
      (∀ a b, (a, b) ∈ E → b ∈ T a → 0 < A a b) := by
    induction E using Finset.induction_on with
    | empty =>
      obtain ⟨A, hA⟩ := finite_weak T R s hRn hsn ht h
      exact ⟨A, hA, by simp⟩
    | insert p E _ ih =>
      obtain ⟨a, b⟩ := p
      obtain ⟨A, hA, hAp⟩ := ih
      by_cases hab : b ∈ T a
      · obtain ⟨B, hB, hBp⟩ := one a b hab
        refine ⟨fun x y => (A x y + B x y) / 2, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · intro x y
          exact div_nonneg (add_nonneg (hA.nonneg x y) (hB.nonneg x y)) (by norm_num)
        · intro x y hy
          simp [hA.zeros x y hy, hB.zeros x y hy]
        · intro x
          rw [← sum_div, sum_add_distrib, hA.rows, hB.rows]
          ring
        · intro y
          rw [← sum_div, sum_add_distrib, hA.cols, hB.cols]
          ring
        · intro x y hxy hy
          apply div_pos _ (by norm_num)
          rcases mem_insert.mp hxy with hp | hp
          · cases hp
            exact add_pos_of_nonneg_of_pos (hA.nonneg a b) hBp
          · exact add_pos_of_pos_of_nonneg (hAp x y hp hy) (hB.nonneg x y)
      · refine ⟨A, hA, ?_⟩
        intro x y hxy hy
        rcases mem_insert.mp hxy with hp | hp
        · cases hp
          exact (hab hy).elim
        · exact hAp x y hp hy
  obtain ⟨A, hA, hAp⟩ := all univ
  exact ⟨A, hA, fun a b => hAp a b (mem_univ _)⟩

end Finite

lemma fiber_sum {δ ι : Type} [DecidableEq δ] (g : ι → δ) (f : ι → ℝ)
    (hf : Summable f) (U : Finset δ) :
    (∑ a ∈ U, ∑' i : {i // g i = a}, f i) = ∑' i : {i // g i ∈ U}, f i := by
  classical
  have hEq (a : δ) : (∑' i : {i // g i = a}, f i) = ∑' i, ({i | g i = a} : Set ι).indicator f i :=
    _root_.tsum_subtype _ _
  simp_rw [hEq]
  rw [show (∑' i : {i // g i ∈ U}, f i) = ∑' i, ({i | g i ∈ U} : Set ι).indicator f i from
    _root_.tsum_subtype _ _]
  have h : ∀ a ∈ U, Summable (({i | g i = a} : Set ι).indicator f) := by
    intro a _
    exact hf.indicator _
  rw [← Summable.tsum_finsetSum h]
  apply tsum_congr
  intro i
  simp only [Set.indicator_apply, Set.mem_setOf_eq, Finset.sum_ite_eq]

lemma fiber_total {δ ι : Type} [DecidableEq δ] [Fintype δ] (g : ι → δ) (f : ι → ℝ)
    (hf : Summable f) : (∑ a, ∑' i : {i // g i = a}, f i) = ∑' i, f i := by
  rw [fiber_sum g f hf]
  calc
    (∑' i : {i // g i ∈ univ}, f i) = ∑' i, ({i | g i ∈ (univ : Finset δ)} : Set ι).indicator f i :=
      _root_.tsum_subtype _ _
    _ = _ := by simp [Set.indicator_apply]

lemma necessity {n : ℕ} {P : Matrix ℕ (Fin n) Bool} {r : ℕ → ℝ} {s : Fin n → ℝ}
    (A : Matrix ℕ (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hZ : ∀ i j, A i j = 0 ↔ P i j = false)
    (hR : ∀ i, ∑ j, A i j = r i)
    (hC : ∀ j, Summable (fun i => A i j) ∧ (∑' i, A i j) = s j) :
    OMA.S_mo_283744.CutCondition P r s := by
  classical
  intro K J hK
  dsimp
  let F : ℕ → ℝ := fun i => ∑ j ∈ J, A i j
  have hFS (S : Finset (Fin n)) : Summable (fun i => ∑ j ∈ S, A i j) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih => simpa only [sum_insert hj] using (hC j).1.add ih
  have hf : Summable F := hFS J
  have hsum : (∑' i, F i) = J.sum s := by
    rw [Summable.tsum_finsetSum (fun j (_ : j ∈ J) => (hC j).1)]
    exact sum_congr rfl (fun j _ => (hC j).2)
  have hk (i : K) : F i = r i := by
    rw [← hR i]
    exact sum_subset (subset_univ _) (fun j _ hj => (hZ i j).2 (hK i j i.property hj))
  have hk' : (∑' i : K, F i) = ∑' i : K, r i := tsum_congr hk
  have hd := (hf.subtype K).tsum_add_tsum_compl (hf.subtype Kᶜ)
  rw [hsum, hk'] at hd
  have hfn (i : ℕ) : 0 ≤ F i := sum_nonneg (fun j _ => hA i j)
  have hn : 0 ≤ ∑' i : ↥Kᶜ, F i := tsum_nonneg (fun i => hfn i)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro he i j hi hj
    have hz : (∑' i : ↥Kᶜ, F i) = 0 := by linarith
    have hi' : F i ≤ ∑' x : ↥Kᶜ, F x :=
      (hf.subtype Kᶜ).le_tsum (⟨i, hi⟩ : ↥Kᶜ) (fun x _ => hfn x)
    exact (hZ i j).1 (le_antisymm ((single_le_sum (fun b _ => hA i b) hj).trans (hi'.trans_eq hz)) (hA i j))
  · intro he
    have hp (i : ↥Kᶜ) : F i = 0 := sum_eq_zero (fun j hj => (hZ i j).2 (he i j i.property hj))
    have hz : (∑' i : ↥Kᶜ, F i) = 0 := by simp [hp]
    linarith

lemma sufficiency {n : ℕ} {P : Matrix ℕ (Fin n) Bool} {r : ℕ → ℝ} {s : Fin n → ℝ}
    (hr : ∀ i, 0 < r i) (hs : ∀ j, 0 < s j) (hrs : Summable r)
    (hrt : tsum r = 1) (hst : univ.sum s = 1) (hc : OMA.S_mo_283744.CutCondition P r s) :
    ∃ A : Matrix ℕ (Fin n) ℝ,
      (∀ i j, 0 ≤ A i j) ∧ (∀ i j, A i j = 0 ↔ P i j = false) ∧
      (∀ i, ∑ j, A i j = r i) ∧ (∀ j, Summable (fun i => A i j) ∧ (∑' i, A i j) = s j) := by
  classical
  let N (i : ℕ) : Finset (Fin n) := univ.filter (fun j => P i j = true)
  have hN (i j) : j ∈ N i ↔ P i j = true := by simp [N]
  let δ := Set.range N
  let _ : Fintype δ := Fintype.ofFinite δ
  let g (i : ℕ) : δ := ⟨N i, ⟨i, rfl⟩⟩
  let T (a : δ) := a.val
  let R (a : δ) := ∑' i : {i // g i = a}, r i
  have hg (a : δ) : ∃ i, g i = a := by
    obtain ⟨i, hi⟩ := a.property
    exact ⟨i, Subtype.ext hi⟩
  have hR (a : δ) : 0 < R a := by
    obtain ⟨i, hi⟩ := hg a
    exact (hr i).trans_le ((hrs.subtype _).le_tsum ⟨i, hi⟩ (fun x _ => (hr x).le))
  have ht : (∑ a, R a) = ∑ b, s b := by rw [show (∑ a, R a) = tsum r from fiber_total g r hrs, hrt, hst]
  have cuts (J : Finset (Fin n)) : J.sum s ≤ (touch T J).sum R ∧
      (J.sum s = (touch T J).sum R → ∀ i b, g i ∈ touch T J → b ∉ J → P i b = false) := by
    let L : Set ℕ := {i | g i ∈ touch T J}
    let K := Lᶜ
    have hz (i j) (hi : i ∈ K) (hj : j ∉ Jᶜ) : P i j = false := by
      rw [notMem_compl] at hj
      cases hP : P i j
      · rfl
      · exact False.elim (hi (mem_touch.mpr ⟨j, hj, (hN i j).2 hP⟩))
    obtain ⟨hle, heq⟩ := hc K Jᶜ hz
    have hrow : (∑' i : L, r i) + (∑' i : K, r i) = 1 :=
      ((hrs.subtype L).tsum_add_tsum_compl (hrs.subtype K)).trans hrt
    have hcol : J.sum s + Jᶜ.sum s = 1 := by
      rw [sum_add_sum_compl, hst]
    have hgroup : (touch T J).sum R = ∑' i : L, r i := fiber_sum g r hrs _
    change (∑' i : K, r i) ≤ Jᶜ.sum s at hle
    refine ⟨by linarith, ?_⟩
    intro hcut i b hi hb
    have hK : (∑' i : K, r i) = Jᶜ.sum s := by linarith
    exact heq.mp hK i b (by simpa [K, L] using hi) (mem_compl.mpr hb)
  have hstrict (a b) (hab : b ∈ T a) (J : Finset (Fin n)) (hb : b ∉ J) (ha : a ∈ touch T J) :
      J.sum s < (touch T J).sum R := by
    refine lt_of_le_of_ne (cuts J).1 ?_
    intro he
    obtain ⟨i, hi⟩ := hg a
    have hp := (cuts J).2 he i b (hi.symm ▸ ha) hb
    have hm : b ∈ T (g i) := hi.symm ▸ hab
    exact Bool.false_ne_true (hp.symm.trans ((hN i b).1 hm))
  obtain ⟨B, hB, hp⟩ := finite_strict T R s hR hs ht (fun J => (cuts J).1) hstrict
  let A (i : ℕ) (b : Fin n) := r i * (B (g i) b / R (g i))
  have hA (i b) : 0 ≤ A i b := mul_nonneg (hr i).le (div_nonneg (hB.nonneg _ _) (hR _).le)
  have hAr (i : ℕ) : (∑ b, A i b) = r i := by
    simp only [A, ← mul_sum, ← sum_div, hB.rows, div_self (hR _).ne', mul_one]
  refine ⟨A, hA, ?_, hAr, ?_⟩
  · intro i b
    cases hP : P i b
    · have hz := hB.zeros (g i) b (show b ∉ N i from fun hh => Bool.false_ne_true (hP.symm.trans ((hN i b).1 hh)))
      simp [A, hz]
    · have hpos : 0 < A i b := mul_pos (hr i) (div_pos (hp _ _ ((hN i b).2 hP)) (hR _))
      simp [hpos.ne']
  · intro b
    have hS : Summable (fun i => A i b) := Summable.of_nonneg_of_le (fun i => hA i b)
      (fun i => (single_le_sum (fun y _ => hA i y) (mem_univ b)).trans_eq (hAr i)) hrs
    refine ⟨hS, ?_⟩
    rw [← fiber_total g _ hS, ← hB.cols b]
    apply sum_congr rfl
    intro a _
    calc
      (∑' i : {i // g i = a}, A i b) = ∑' i : {i // g i = a}, r i * (B a b / R a) :=
        tsum_congr (fun i => by simp only [A, i.property])
      _ = B a b := by rw [tsum_mul_right]; change R a * (B a b / R a) = B a b; field_simp [(hR a).ne']

end OMA.Transport283744

theorem OMA.solution : type_of% @OMA.S_mo_283744.main := by
  intro n P r s hn hr hs hrs hrt hst
  constructor
  · rintro ⟨A, hA, hZ, hR, hC⟩
    exact OMA.Transport283744.necessity A hA hZ hR hC
  · exact OMA.Transport283744.sufficiency hr hs hrs hrt hst
