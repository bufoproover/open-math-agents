import OMAStatements.S_mo_234889

namespace OMA.S_mo_234889
open scoped BigOperators
open Finset

abbrev Table (J : ℕ) := Matrix (Fin J) (Fin J) ℝ

def loss {J : ℕ} (i j : Fin J) : ℤ := if j < i then 0 else if i = j then 1 else 2

noncomputable def toll {J : ℕ} (P : Table J) : ℝ := ∑ i, ∑ j, (loss i j : ℝ) * P i j

lemma loss_bounds {J : ℕ} (i j : Fin J) : 0 ≤ loss i j ∧ loss i j ≤ 2 := by
  unfold loss
  split_ifs <;> norm_num

lemma toll_delta {J : ℕ} (P : Table J) : toll P + delta P = ∑ i, ∑ j, P i j := by
  rw [toll, delta]
  simp only [sum_filter, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rcases lt_trichotomy i j with h | rfl | h
  · have he := h.ne
    have hn := h.not_gt
    simp [loss, h, he, hn]
    ring
  · simp [loss]
  · have hn := h.not_gt
    simp [loss, h, hn]

lemma toll_min {J : ℕ} (r c : Fin J → ℝ) (h : (probabilityMatrices r c).Nonempty) :
    ∃ P ∈ probabilityMatrices r c, ∀ Q ∈ probabilityMatrices r c, toll P ≤ toll Q := by
  have he (i j : Fin J) : Continuous (fun P : Table J => P i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hr (i : Fin J) : Continuous (fun P : Table J => ∑ j, P i j) :=
    continuous_finsetSum _ (fun j _ => he i j)
  have hc (j : Fin J) : Continuous (fun P : Table J => ∑ i, P i j) :=
    continuous_finsetSum _ (fun i _ => he i j)
  have hs : Continuous (fun P : Table J => ∑ i, ∑ j, P i j) :=
    continuous_finsetSum _ (fun i _ => hr i)
  have hp : Continuous (toll : Table J → ℝ) :=
    continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => continuous_const.mul (he i j)))
  let A : Set (Table J) := {P | ∀ i j, P i j ∈ Set.Icc 0 1}
  let B : Set (Table J) := {P | (∑ i, ∑ j, P i j) = 1} ∩
    (⋂ i, {P | (∑ j, P i j) = r i}) ∩ (⋂ j, {P | (∑ i, P i j) = c j})
  have hA : IsCompact A := isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => isCompact_Icc))
  have hB : IsClosed B := ((isClosed_eq hs continuous_const).inter
      (isClosed_iInter fun i => isClosed_eq (hr i) continuous_const)).inter
      (isClosed_iInter fun j => isClosed_eq (hc j) continuous_const)
  have hab : probabilityMatrices r c = A ∩ B := by
    ext P
    simp only [probabilityMatrices, A, B, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_assoc]
  have hk := hA.inter_right hB
  rw [← hab] at hk
  exact hk.exists_isMinOn h hp.continuousOn

lemma make_mem {J : ℕ} {r c : Fin J → ℝ} {Q : Table J}
    (hn : ∀ i j, 0 ≤ Q i j) (ht : (∑ i, ∑ j, Q i j) = 1)
    (hr : ∀ i, (∑ j, Q i j) = r i) (hc : ∀ j, (∑ i, Q i j) = c j) :
    Q ∈ probabilityMatrices r c := by
  refine ⟨fun i j => ⟨hn i j, ?_⟩, ht, hr, hc⟩
  rw [← ht]
  exact (single_le_sum (fun k _ => hn i k) (mem_univ j)).trans
    (single_le_sum (fun k _ => sum_nonneg (fun l _ => hn k l)) (mem_univ i))

lemma no_improve {J : ℕ} {r c : Fin J → ℝ} {P : Table J}
    (hp : P ∈ probabilityMatrices r c)
    (hm : ∀ Q ∈ probabilityMatrices r c, toll P ≤ toll Q)
    (D : Table J) (hd : ∀ i j, P i j = 0 → 0 ≤ D i j)
    (hr : ∀ i, (∑ j, D i j) = 0) (hc : ∀ j, (∑ i, D i j) = 0) : 0 ≤ toll D := by
  classical
  let e (ij : Fin J × Fin J) : ℝ := if 0 < P ij.1 ij.2 then P ij.1 ij.2 / (|D ij.1 ij.2| + 1) else 1
  have epos (ij) : 0 < e ij := by
    unfold e
    split_ifs with h
    · exact div_pos h (by positivity)
    · norm_num
  obtain ⟨s, hs, hpos, hle⟩ : ∃ s ∈ insert (1 : ℝ) (univ.image e), 0 < s ∧ ∀ ij, s ≤ e ij := by
    obtain ⟨s, hs, hm⟩ := exists_min_image (insert (1 : ℝ) (univ.image e)) id (by simp)
    refine ⟨s, hs, ?_, fun ij => hm _ (mem_insert_of_mem (mem_image_of_mem e (mem_univ ij)))⟩
    simp only [mem_insert, mem_image, mem_univ, true_and] at hs
    rcases hs with rfl | ⟨ij, rfl⟩
    · norm_num
    · exact epos ij
  let Q : Table J := fun i j => P i j + s * D i j
  have hQn (i j) : 0 ≤ Q i j := by
    change 0 ≤ P i j + s * D i j
    by_cases h : 0 < P i j
    · have h₁ := hle (i,j)
      simp only [e, h, if_pos] at h₁
      have h₂ := (le_div_iff₀ (show 0 < |D i j| + 1 by positivity)).mp h₁
      have h₃ := mul_le_mul_of_nonneg_left (neg_abs_le (D i j)) hpos.le
      linarith
    · have hz := le_antisymm (le_of_not_gt h) (hp.1 i j).1
      exact add_nonneg (hp.1 i j).1 (mul_nonneg hpos.le (hd i j hz))
  have hQr (i) : (∑ j, Q i j) = r i := by
    simp only [Q, sum_add_distrib, ← mul_sum, hr, mul_zero, add_zero, hp.2.2.1]
  have hQc (j) : (∑ i, Q i j) = c j := by
    simp only [Q, sum_add_distrib, ← mul_sum, hc, mul_zero, add_zero, hp.2.2.2]
  have ht : (∑ i, ∑ j, Q i j) = 1 := by
    simpa only [hp.2.2.1, hQr] using hp.2.1
  have h := hm Q (make_mem hQn ht hQr hQc)
  have eq : toll Q = toll P + s * toll D := by
    simp only [toll, Q, mul_add, sum_add_distrib, mul_left_comm _ s, ← mul_sum]
  rw [eq] at h
  exact nonneg_of_mul_nonneg_right (by linarith) hpos

noncomputable def unitR {J : ℕ} (i k : Fin J) : ℝ := if k = i then 1 else 0

def Move {J : ℕ} (P : Table J) (i k : Fin J) (w : ℤ) : Prop :=
  ∃ D : Table J, (∀ a b, P a b = 0 → 0 ≤ D a b) ∧
    (∀ a, (∑ b, D a b) = unitR i a - unitR k a) ∧
    (∀ b, (∑ a, D a b) = 0) ∧ toll D = w

lemma move_refl {J : ℕ} (P : Table J) (i : Fin J) : Move P i i 0 := by
  refine ⟨fun _ _ => 0, ?_, ?_, ?_, ?_⟩ <;> simp [toll]

lemma move_trans {J : ℕ} {P : Table J} {i k l : Fin J} {w v : ℤ}
    (hw : Move P i k w) (hv : Move P k l v) : Move P i l (w+v) := by
  obtain ⟨D, hd, hr, hc, ht⟩ := hw
  obtain ⟨E, he, er, ec, et⟩ := hv
  refine ⟨fun a b => D a b + E a b, fun a b h => add_nonneg (hd a b h) (he a b h), ?_, ?_, ?_⟩
  · intro a
    simp only [sum_add_distrib, hr, er]
    ring
  · intro b
    simp [sum_add_distrib, hc, ec]
  · simp only [toll, mul_add, sum_add_distrib, Int.cast_add, ← ht, ← et]

lemma move_edge {J : ℕ} {P : Table J} (i k j : Fin J) (h : 0 < P k j) :
    Move P i k (loss i j - loss k j) := by
  refine ⟨fun a b => if b = j then unitR i a - unitR k a else 0, ?_, ?_, ?_, ?_⟩
  · intro a b hz
    change 0 ≤ if b = j then unitR i a - unitR k a else 0
    split_ifs with hb
    · subst b
      have hn : a ≠ k := by rintro rfl; linarith
      simp [unitR, hn]
      split_ifs <;> norm_num
    · exact le_rfl
  · intro a
    simp
  · intro b
    by_cases hb : b = j
    · simp [hb, sum_sub_distrib, unitR]
    · simp [hb]
  · simp only [toll, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, mul_sub, sum_sub_distrib,
      unitR, Int.cast_sub]
    simp

lemma potentials {J : ℕ} {P : Table J} (hP : ∃ i j, 0 < P i j)
    (hcycle : ∀ i w, Move P i i w → 0 ≤ w) :
    ∃ x y : Fin J → ℤ, (∀ i, 0 ≤ x i) ∧ (∃ i, x i = 0) ∧
      (∀ j, 0 ≤ y j ∧ y j ≤ 2) ∧ (∀ i j, y j - x i ≤ loss i j) ∧
      (∀ i j, 0 < P i j → y j - x i = loss i j) := by
  classical
  let A : Finset (Fin J) := univ.filter (fun i => ∃ j, 0 < P i j)
  have hA : A.Nonempty := by
    obtain ⟨i, j, h⟩ := hP
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, ⟨j, h⟩⟩⟩
  let S (k : Fin J) : Set ℤ := {w | ∃ i ∈ A, Move P i k w}
  have hS (k : Fin J) (hk : k ∈ A) : ∃ w, IsLeast (S k) w := by
    apply BddBelow.exists_isLeast_of_nonempty
    · refine ⟨-2, ?_⟩
      rintro w ⟨i, hi, hw⟩
      obtain ⟨j, hj⟩ := (mem_filter.mp hi).2
      have hc := hcycle i _ (move_trans hw (move_edge k i j hj))
      have h₁ := (loss_bounds k j).2
      have h₂ := (loss_bounds i j).1
      omega
    · exact ⟨0, k, hk, move_refl _ _⟩
  let d (k : Fin J) : ℤ := if hk : k ∈ A then (hS k hk).choose else 0
  have hd (k : Fin J) (hk : k ∈ A) : IsLeast (S k) (d k) := by
    simpa only [d, dif_pos hk] using (hS k hk).choose_spec
  obtain ⟨p, hp, hmin⟩ := exists_min_image A d hA
  let x (k : Fin J) : ℤ := if k ∈ A then d k - d p else 2
  have hx (k) : 0 ≤ x k := by
    by_cases hk : k ∈ A
    · simpa [x, hk] using hmin k hk
    · simp [x, hk]
  have hxp : x p = 0 := by simp [x, hp]
  have hyex (j : Fin J) : ∃ t ∈ univ, ∀ i : Fin J, x t + loss t j ≤ x i + loss i j := by
    obtain ⟨t, ht, hm⟩ := exists_min_image univ (fun i => x i + loss i j) ⟨p, mem_univ _⟩
    exact ⟨t, ht, fun i => hm i (mem_univ _)⟩
  let y (j : Fin J) : ℤ := x (hyex j).choose + loss (hyex j).choose j
  have hy (i j) : y j ≤ x i + loss i j := (hyex j).choose_spec.2 i
  have hyb (j) : 0 ≤ y j ∧ y j ≤ 2 := by
    refine ⟨add_nonneg (hx _) (loss_bounds _ _).1, ?_⟩
    have hh := hy p j
    rw [hxp, zero_add] at hh
    exact hh.trans (loss_bounds p j).2
  refine ⟨x, y, hx, ⟨p, hxp⟩, hyb, fun i j => sub_le_iff_le_add'.mpr (hy i j), ?_⟩
  intro k j hkj
  have hk : k ∈ A := mem_filter.mpr ⟨mem_univ _, ⟨j, hkj⟩⟩
  have H' (i : Fin J) (hi : i ∈ A) : x k + loss k j ≤ x i + loss i j := by
    obtain ⟨a, ha, hw⟩ := (hd i hi).1
    have hle := (hd k hk).2 (show d i + (loss i j - loss k j) ∈ S k from
      ⟨a, ha, move_trans hw (move_edge i k j hkj)⟩)
    change d k ≤ _ at hle
    simp only [x, if_pos hk, if_pos hi]
    omega
  have H (i : Fin J) : x k + loss k j ≤ x i + loss i j := by
    by_cases hi : i ∈ A
    · exact H' i hi
    · apply (H' p hp).trans
      have hxi : x i = 2 := if_neg hi
      have h₁ := (loss_bounds p j).2
      have h₂ := (loss_bounds i j).1
      omega
  have h₁ := H (hyex j).choose
  have h₂ := hy k j
  change x k + loss k j ≤ y j at h₁
  omega

noncomputable def dualVal {J : ℕ} (r c : Fin J → ℝ) (x y : Fin J → ℤ) : ℝ :=
  (∑ j, (y j : ℝ) * c j) - ∑ i, (x i : ℝ) * r i

lemma dual_sum {J : ℕ} {r c : Fin J → ℝ} {P : Table J}
    (h : P ∈ probabilityMatrices r c) (x y : Fin J → ℤ) :
    dualVal r c x y = ∑ i, ∑ j, ((y j : ℝ) - (x i : ℝ)) * P i j := by
  unfold dualVal
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, h.2.2.1]
  rw [sum_comm (f := fun i j => (y j : ℝ) * P i j)]
  simp only [← mul_sum, h.2.2.2]

lemma dual_le {J : ℕ} {r c : Fin J → ℝ} {P : Table J} (h : P ∈ probabilityMatrices r c)
    {x y : Fin J → ℤ} (hh : ∀ i j, y j - x i ≤ loss i j) : dualVal r c x y ≤ toll P := by
  rw [dual_sum h, toll]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hh i j) (h.1 i j).1

lemma dual_eq {J : ℕ} {r c : Fin J → ℝ} {P : Table J} (h : P ∈ probabilityMatrices r c)
    {x y : Fin J → ℤ} (hh : ∀ i j, 0 < P i j → y j - x i = loss i j) : dualVal r c x y = toll P := by
  rw [dual_sum h, toll]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rcases (h.1 i j).1.eq_or_lt with hz | hp
  · simp [← hz]
  · congr 1
    exact_mod_cast hh i j hp

def mark (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

def px {J : ℕ} (a b i : Fin J) : ℤ := mark (a < i) + mark (b < i)
def py {J : ℕ} (a b j : Fin J) : ℤ := mark (a ≤ j) + mark (b ≤ j)

lemma pair_dual {J : ℕ} {a b : Fin J} (hab : a < b) (i j : Fin J) :
    py a b j - px a b i ≤ loss i j := by
  simp only [px, py, mark, loss]
  split_ifs <;> omega

lemma pair_formula {J : ℕ} {r c : Fin J → ℝ} (hc : (∑ j, c j) = 1)
    {a b : Fin J} (hab : a < b) :
    dualVal r c (px a b) (py a b) = 1 - upperTerm r c (a.val + 1) (b.val - a.val) := by
  have hab' : a.val < b.val := hab
  have he : a.val + 1 + (b.val - a.val) = b.val + 1 := by omega
  have ha : univ.filter (fun j : Fin J => a ≤ j) = univ.filter (fun j : Fin J => ¬j.val < a.val) := by
    apply Finset.ext
    intro j
    simp only [mem_filter, mem_univ, true_and]
    change a.val ≤ j.val ↔ ¬j.val < a.val
    omega
  have hrow (d : Fin J) : univ.filter (fun j : Fin J => d < j) = univ.filter (fun j : Fin J => d.val + 1 ≤ j.val) := by
    apply Finset.ext
    intro j
    simp only [mem_filter, mem_univ, true_and]
    change d.val < j.val ↔ d.val + 1 ≤ j.val
    omega
  have hcol (d : Fin J) : univ.filter (fun j : Fin J => d ≤ j) = univ.filter (fun j : Fin J => d.val ≤ j.val) := rfl
  have hc' := sum_filter_add_sum_filter_not (s := (univ : Finset (Fin J))) (p := fun j => j.val < a.val) (f := c)
  rw [hc] at hc'
  simp only [dualVal, px, py, mark, Int.cast_add, add_mul, sum_add_distrib, Int.cast_ite,
    Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, ← sum_filter, upperTerm,
    Nat.add_sub_cancel, he, hrow, ha, hcol b]
  linarith

lemma dual_mono {J : ℕ} {r c : Fin J → ℝ} {x y X Y : Fin J → ℤ}
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j) (hx : ∀ i, X i ≤ x i) (hy : ∀ j, y j ≤ Y j) :
    dualVal r c x y ≤ dualVal r c X Y := by
  apply sub_le_sub
  · exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hy j) (hc j)
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hx i) (hr i)

lemma best_pair {J : ℕ} (hJ : 1 < J) {r c : Fin J → ℝ} {x y : Fin J → ℤ}
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (hrs : (∑ i, r i) = 1) (hcs : (∑ j, c j) = 1)
    (hx : ∀ i, 0 ≤ x i) (hx0 : ∃ i, x i = 0) (hy : ∀ j, 0 ≤ y j ∧ y j ≤ 2)
    (hxy : ∀ i j, y j - x i ≤ loss i j) :
    ∃ a b : Fin J, a < b ∧ dualVal r c x y ≤ dualVal r c (px a b) (py a b) := by
  classical
  let z : Fin J := ⟨0, by omega⟩
  let L : Fin J := ⟨J-1, by omega⟩
  have hz (i : Fin J) : z ≤ i := by change 0 ≤ i.val; omega
  have hL (i : Fin J) : i ≤ L := by change i.val ≤ J-1; omega
  have hzL : z < L := by change 0 < J-1; omega
  have first (n : ℤ) : ∃ a : Fin J, (a = L ∨ n ≤ y a) ∧ (∀ j, n ≤ y j → a ≤ j) := by
    let s := insert L (univ.filter (fun j : Fin J => n ≤ y j))
    obtain ⟨a, ha, hm⟩ := exists_min_image s id (by simp [s])
    refine ⟨a, ?_, fun j hj => hm _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hj⟩))⟩
    simpa only [s, mem_insert, mem_filter, mem_univ, true_and] using ha
  obtain ⟨a, ha, ha'⟩ := first 1
  obtain ⟨b, hb, hb'⟩ := first 2
  have hab : a ≤ b := by
    rcases hb with h | h
    · rw [h]; exact hL a
    · exact ha' b (by omega)
  have below (i j : Fin J) (h : j < i) : y j ≤ x i := by
    have ht := hxy i j
    rw [loss, if_pos h] at ht
    omega
  have hxa (i : Fin J) (h : a < i) : 1 ≤ x i := by
    have ht := below i a h
    rcases ha with hh | hh
    · have hu := hL i
      rw [hh] at h
      omega
    · omega
  have hxb (i : Fin J) (h : b < i) : 2 ≤ x i := by
    have ht := below i b h
    rcases hb with hh | hh
    · have hu := hL i
      rw [hh] at h
      omega
    · omega
  have lowerX (i : Fin J) : px a b i ≤ x i := by
    have h0 := hx i
    simp only [px, mark]
    split_ifs with h₁ h₂ h₂
    · have := hxb i h₂; omega
    · have := hxa i h₁; omega
    · have := hxb i h₂; omega
    · omega
  have upperY (j : Fin J) : y j ≤ py a b j := by
    have hy' := hy j
    simp only [py, mark]
    split_ifs with h₁ h₂ h₂
    · omega
    · have : ¬2 ≤ y j := fun h => h₂ (hb' j h)
      omega
    · have : ¬1 ≤ y j := fun h => h₁ (ha' j h)
      omega
    · have : ¬1 ≤ y j := fun h => h₁ (ha' j h)
      omega
  rcases hab.lt_or_eq with hab' | hab'
  · exact ⟨a, b, hab', dual_mono hr hc lowerX upperY⟩
  subst b
  by_cases h2 : 2 ≤ y a
  · have hdiag : 1 ≤ x a := by
      have ht := hxy a a
      simp [loss] at ht
      omega
    have hge (i : Fin J) (hi : a ≤ i) : 1 ≤ x i := by
      rcases hi.lt_or_eq with h | rfl
      · exact hxa i h
      · exact hdiag
    obtain ⟨i, hi⟩ := hx0
    have hia : i < a := lt_of_not_ge fun h => by have := hge i h; omega
    have hapos : 0 < a.val := by have ht : i.val < a.val := hia; omega
    let d : Fin J := ⟨a.val - 1, by have := a.isLt; omega⟩
    have hda : d < a := by change a.val - 1 < a.val; omega
    refine ⟨d, a, hda, dual_mono hr hc ?_ ?_⟩
    · intro k
      have h0 := hx k
      have hp : d < k ↔ a ≤ k := by
        change a.val - 1 < k.val ↔ a.val ≤ k.val
        omega
      simp only [px, mark, hp]
      split_ifs with h₁ h₂ h₂
      · have := hxb k h₂; omega
      · have := hge k h₁; omega
      · have := hxb k h₂; omega
      · omega
    · intro j
      have hu := upperY j
      simp only [py, mark] at hu ⊢
      split_ifs at * <;> omega
  · have haL : a = L := hb.resolve_right h2
    have hj (j : Fin J) : y j + 1 ≤ py z L j := by
      have uu := upperY j
      rw [haL] at uu
      simp only [py, mark, if_pos (hz j)]
      by_cases hh : L ≤ j
      · have h : j = L := le_antisymm (hL j) hh
        have ht : ¬2 ≤ y j := by simpa only [h, haL] using h2
        simp only [if_pos hh]
        omega
      · simp only [py, mark, if_neg hh] at uu ⊢
        omega
    have hcol : (∑ j, (y j : ℝ) * c j) + 1 ≤ ∑ j, (py z L j : ℝ) * c j := calc
      _ = ∑ j, ((y j : ℝ) + 1) * c j := by simp [add_mul, sum_add_distrib, hcs]
      _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hj j) (hc j)
    have hrow : (∑ i, (px z L i : ℝ) * r i) ≤ 1 := calc
      _ ≤ ∑ i, r i := by
        apply sum_le_sum
        intro i _
        nth_rw 2 [← one_mul (r i)]
        apply mul_le_mul_of_nonneg_right _ (hr i)
        have h : ¬ L < i := not_lt_of_ge (hL i)
        simp only [px, mark, if_neg h, add_zero, Int.cast_ite, Int.cast_one, Int.cast_zero]
        split_ifs <;> norm_num
      _ = 1 := hrs
    have hx' : 0 ≤ ∑ i, (x i : ℝ) * r i :=
      sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast hx i) (hr i)
    refine ⟨z, L, hzL, ?_⟩
    unfold dualVal
    linarith

noncomputable def terms {J : ℕ} (r c : Fin J → ℝ) : Set ℝ :=
  (fun q : Fin J × Fin J => upperTerm r c q.1.val q.2.val) '' (↑(boundPairs J) : Set (Fin J × Fin J))

lemma bound_of_lt {J : ℕ} {a b : Fin J} (hab : a < b) (r c : Fin J → ℝ) :
    upperTerm r c (a.val + 1) (b.val - a.val) ∈ terms r c := by
  have h : a.val < b.val := hab
  have ha := a.isLt
  have hb := b.isLt
  let j : Fin J := ⟨a.val + 1, by omega⟩
  let m : Fin J := ⟨b.val - a.val, by omega⟩
  refine ⟨(j,m), ?_, rfl⟩
  change (j,m) ∈ boundPairs J
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  change 1 ≤ a.val + 1 ∧ 1 ≤ b.val - a.val ∧ a.val + 1 + (b.val - a.val) ≤ J
  omega

lemma lt_of_bound {J : ℕ} {r c : Fin J → ℝ} {v : ℝ} (h : v ∈ terms r c) :
    ∃ a b : Fin J, a < b ∧ v = upperTerm r c (a.val + 1) (b.val - a.val) := by
  obtain ⟨⟨j,m⟩, hq, rfl⟩ := h
  have hrs : 1 ≤ j.val ∧ 1 ≤ m.val ∧ j.val + m.val ≤ J := (mem_filter.mp hq).2
  have hj := j.isLt
  let a : Fin J := ⟨j.val-1, by omega⟩
  let b : Fin J := ⟨j.val+m.val-1, by omega⟩
  have ha : a.val + 1 = j.val := by change j.val - 1 + 1 = j.val; omega
  have hb : b.val - a.val = m.val := by change j.val+m.val-1-(j.val-1) = m.val; omega
  refine ⟨a, b, ?_, by rw [ha, hb]⟩
  change j.val - 1 < j.val + m.val - 1
  omega

lemma greatest_delta {J : ℕ} (hJ : 1 < J) (r c : Fin J → ℝ) (h : (probabilityMatrices r c).Nonempty) :
    ∃ g, IsGreatest (delta '' probabilityMatrices r c) g ∧ IsLeast (terms r c) g := by
  obtain ⟨P, hp, hm⟩ := toll_min r c h
  have hPr : ∀ i, 0 ≤ r i := fun i => by rw [← hp.2.2.1 i]; exact sum_nonneg fun j _ => (hp.1 i j).1
  have hPc : ∀ j, 0 ≤ c j := fun j => by rw [← hp.2.2.2 j]; exact sum_nonneg fun i _ => (hp.1 i j).1
  have hPrs : (∑ i, r i) = 1 := by simpa only [hp.2.2.1] using hp.2.1
  have hPcs : (∑ j, c j) = 1 := by rw [← sum_congr rfl (fun j _ => hp.2.2.2 j), sum_comm]; exact hp.2.1
  have hP : ∃ i j, 0 < P i j := by
    by_contra! hh
    have hz (i j) : P i j = 0 := le_antisymm (hh i j) (hp.1 i j).1
    have ht := hp.2.1
    simp [hz] at ht
  have hcycle (i : Fin J) (w : ℤ) (hw : Move P i i w) : 0 ≤ w := by
    obtain ⟨D, hd, hr, hc, ht⟩ := hw
    have hh := no_improve hp hm D hd (fun a => (hr a).trans (sub_self _)) hc
    rw [ht] at hh
    exact_mod_cast hh
  obtain ⟨x, y, hx, hx0, hy, hxy, heq⟩ := potentials hP hcycle
  obtain ⟨a, b, hab, hd⟩ := best_pair hJ hPr hPc hPrs hPcs hx hx0 hy hxy
  have hval (Q : Table J) (hq : Q ∈ probabilityMatrices r c) : toll Q + delta Q = 1 :=
    (toll_delta Q).trans hq.2.1
  have weak {s t : Fin J} (hst : s < t) :
      delta P ≤ upperTerm r c (s.val + 1) (t.val - s.val) := by
    have hw := dual_le hp (pair_dual hst)
    rw [pair_formula hPcs hst] at hw
    linarith only [hw, hval P hp]
  rw [dual_eq hp heq, pair_formula hPcs hab] at hd
  have he : upperTerm r c (a.val + 1) (b.val - a.val) = delta P := by
    have hw := weak hab
    linarith only [hw, hd, hval P hp]
  refine ⟨delta P, ⟨⟨P, hp, rfl⟩, ?_⟩, ⟨he ▸ bound_of_lt hab r c, ?_⟩⟩
  · rintro _ ⟨Q, hq, rfl⟩
    change delta Q ≤ delta P
    linarith only [hval Q hq, hval P hp, hm Q hq]
  · intro v hv
    obtain ⟨s, t, hst, rfl⟩ := lt_of_bound hv
    exact weak hst

lemma flip_mem {J : ℕ} {P : Table J} {r c : Fin J → ℝ} (h : P ∈ probabilityMatrices r c) :
    P.transpose ∈ probabilityMatrices c r := by
  obtain ⟨he, ht, hr, hc⟩ := h
  refine ⟨fun i j => he j i, ?_, hc, hr⟩
  simpa only [Matrix.transpose_apply] using (sum_comm (s := (univ : Finset (Fin J))) (t := (univ : Finset (Fin J))) (f := fun i j => P j i)).trans ht

lemma flip_delta {J : ℕ} (P : Table J) : delta P.transpose = -delta P := by
  unfold delta
  simp only [sum_filter, Matrix.transpose_apply]
  rw [sum_comm (f := fun i j => if j < i then P j i else 0),
      sum_comm (f := fun i j => if i < j then P j i else 0)]
  ring

lemma flip_result {J : ℕ} (r c : Fin J → ℝ) {g : ℝ}
    (h : IsGreatest (delta '' probabilityMatrices c r) g) :
    IsLeast (delta '' probabilityMatrices r c) (-g) := by
  obtain ⟨⟨P, hp, hval⟩, hb⟩ := h
  refine ⟨⟨P.transpose, flip_mem hp, by rw [flip_delta, hval]⟩, ?_⟩
  rintro _ ⟨Q, hq, rfl⟩
  have hq' := hb (show delta Q.transpose ∈ delta '' probabilityMatrices c r from ⟨_, flip_mem hq, rfl⟩)
  change delta Q.transpose ≤ g at hq'
  rw [flip_delta] at hq'
  linarith

lemma delta_small {J : ℕ} (hJ : ¬ 1 < J) (P : Table J) : delta P = 0 := by
  have hn (i j : Fin J) : ¬ i < j := by
    change ¬ i.val < j.val
    have h₁ := i.isLt
    have h₂ := j.isLt
    omega
  simp [delta, hn]

end OMA.S_mo_234889

open OMA.S_mo_234889

theorem OMA.solution : type_of% @OMA.S_mo_234889.main := by
  intro J r c h
  dsimp only
  by_cases hJ : 1 < J
  · rw [if_pos hJ, if_pos hJ]
    obtain ⟨g, hg, hgt⟩ := greatest_delta hJ r c h
    have hflip : (probabilityMatrices c r).Nonempty := by
      obtain ⟨P, hp⟩ := h
      exact ⟨P.transpose, flip_mem hp⟩
    obtain ⟨v, hv, hvt⟩ := greatest_delta hJ c r hflip
    have ht : IsGreatest ((fun q : Fin J × Fin J => -upperTerm c r q.1.val q.2.val) ''
        (↑(boundPairs J) : Set (Fin J × Fin J))) (-v) := by
      obtain ⟨q, hq, he⟩ := hvt.1
      refine ⟨⟨q, hq, congrArg Neg.neg he⟩, ?_⟩
      rintro _ ⟨q', hq', rfl⟩
      exact neg_le_neg (hvt.2 (show upperTerm c r q'.1.val q'.2.val ∈ terms c r from ⟨q', hq', rfl⟩))
    constructor
    · rw [ht.csSup_eq]
      exact flip_result r c hv
    · change IsGreatest (delta '' probabilityMatrices r c) (sInf (terms r c))
      rw [hgt.csInf_eq]
      exact hg
  · rw [if_neg hJ, if_neg hJ]
    obtain ⟨P, hp⟩ := h
    have hz : (0 : ℝ) ∈ delta '' probabilityMatrices r c := ⟨P, hp, delta_small hJ P⟩
    have he : ∀ v ∈ delta '' probabilityMatrices r c, v = 0 := by
      rintro _ ⟨Q, hQ, rfl⟩
      exact delta_small hJ Q
    exact ⟨⟨hz, fun v hv => (he v hv).ge⟩, ⟨hz, fun v hv => (he v hv).le⟩⟩