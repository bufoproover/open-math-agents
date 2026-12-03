import OMAStatements.S_mo_328417

open Finset OMA.S_mo_328417

lemma oma_greedy_step (a b m : ℤ) (k : ℕ) (hab : a ≤ b) (hm : 0 ≤ m) :
    greedyStarts m (k+1) (Icc a b) = insert a (greedyStarts m k (Icc (a+m+1) b)) := by
  have ha : a ∈ Icc a b := mem_Icc.mpr ⟨le_rfl, hab⟩
  have hne : (Icc a b).Nonempty := ⟨a, ha⟩
  have hmin : (Icc a b).min' hne = a := le_antisymm (min'_le _ _ ha)
    (mem_Icc.mp (min'_mem _ hne)).1
  have hs : Icc a b \ Icc a (a + m) = Icc (a + m + 1) b := by
    ext x
    simp only [mem_sdiff, mem_Icc]
    omega
  rw [greedyStarts, dif_pos hne]
  dsimp only
  rw [hmin, hs]

lemma oma_greedy_empty (a b m : ℤ) (k : ℕ) (h : b < a) :
    greedyStarts m (k+1) (Icc a b) = ∅ := by
  rw [greedyStarts, dif_neg]
  rintro ⟨x, hx⟩
  exact (not_le_of_gt h) (le_trans (mem_Icc.mp hx).1 (mem_Icc.mp hx).2)

lemma oma_greedy37 : greedyStarts 3 (Icc (0 : ℤ) 8).card (Icc 0 8) = {0, 4, 8} := by
  have hc : (Icc (0 : ℤ) 8).card = 9 := by decide
  rw [hc]
  calc
    greedyStarts 3 9 (Icc 0 8) = insert 0 (greedyStarts 3 8 (Icc 4 8)) :=
      oma_greedy_step 0 8 3 8 (by decide) (by decide)
    _ = insert 0 (insert 4 (greedyStarts 3 7 (Icc 8 8))) :=
      congrArg (insert 0) (oma_greedy_step 4 8 3 7 (by decide) (by decide))
    _ = insert 0 (insert 4 (insert 8 (greedyStarts 3 6 (Icc 12 8)))) :=
      congrArg (fun s => insert 0 (insert 4 s)) (oma_greedy_step 8 8 3 6 (by decide) (by decide))
    _ = {0, 4, 8} := by
      rw [show greedyStarts 3 6 (Icc 12 8) = ∅ from
        oma_greedy_empty 12 8 3 5 (by decide)]
      decide

lemma oma_cover37 : lemma37Counterexample := by
  unfold lemma37Counterexample
  dsimp only
  rw [oma_greedy37]
  let J : Finset ℤ := {0, 2, 4, 6, 8, 10, 12}
  let U : Finset ℤ := {0, 2, 4, 6, 8, 10}
  have hU : ({0, 4, 8} : Finset ℤ).biUnion (fun i => J ∩ Icc i (i + 3 - 1)) = U := by decide
  have hJ : J ∩ J.image (fun x => x - 1) = ∅ := by decide
  have hc : (Icc (0 : ℤ) 8).card = 9 := by decide
  have hb : (0 : ℝ) < (1 - 1 / 2 - 1 / 3) * ((Icc (0 : ℤ) 8).card : ℝ) := by
    rw [hc]
    norm_num
  have hd : ∀ i ∈ Icc (0 : ℤ) 8, (Icc i (i + 3) ∩ J).card = 2 := by decide
  refine ⟨by decide, by decide, by decide, by decide, rfl, by decide, by decide,
    by decide, ?_, hU, hJ, ?_, ?_⟩
  · intro i hi
    rw [hd i hi]
    norm_num
  · simpa using hb
  · intro J' h'
    let A := J' ∩ J'.image (fun x => x - 1)
    have hs : A ⊆ J ∩ J.image (fun x => x - 1) :=
      inter_subset_inter h' (image_subset_image h')
    have he : A = ∅ := by
      apply subset_empty.mp
      simpa only [hJ] using hs
    refine ⟨hs, ?_, ?_⟩
    · change ¬ (({0, 4, 8} : Finset ℤ).biUnion (fun i => J ∩ Icc i (i + 3 - 1)) ⊆ A)
      rw [hU, he]
      decide
    · change ¬ ((1 - 1 / 2 - ((1 : ℤ) : ℝ) / ((3 : ℤ) : ℝ)) * ((Icc (0 : ℤ) 8).card : ℝ) ≤ (A.card : ℝ))
      rw [he]
      simpa using not_le.mpr hb

lemma oma_direction38 (n m : ℤ) (δ : ℝ) (I₁ I₂ J₁ J₂ : Finset ℤ)
    (h : lemma38Hypotheses n m δ I₁ I₂ J₁ J₂) :
    let x : ℝ := (greedyPoints m I₁ J₁).card
    let total := (I₁.card : ℝ) + (I₂.card : ℝ)
    let L := (1 - δ) * (I₁.card : ℝ)
    let lhs := total - (δ / (1 - δ)) * x
    let rhs := total - δ * (I₁.card : ℝ)
    L ≤ x → lhs ≤ rhs ∧ (rhs ≤ lhs ↔ x = L) := by
  dsimp only
  intro hx
  have hp : 0 < 1 - δ := sub_pos.mpr h.2.2.2.1
  have hq : 0 < δ / (1 - δ) := div_pos h.2.2.1 hp
  have hprod : δ / (1 - δ) * ((1 - δ) * (I₁.card : ℝ)) = δ * (I₁.card : ℝ) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
  rw [← hprod]
  refine ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left hx hq.le) _, ?_⟩
  constructor
  · intro hrev
    apply le_antisymm _ hx
    by_contra! hlt
    exact (not_lt_of_ge hrev) (sub_lt_sub_left (mul_lt_mul_of_pos_left hlt hq) _)
  · intro heq
    rw [heq]

lemma oma_greedy_single : greedyPoints 2 ({0} : Finset ℤ) {0, 1, 2} = {0, 1, 2} := by
  unfold greedyPoints
  have hs : greedyStarts 2 1 ({0} : Finset ℤ) = {0} := by
    rw [← Icc_self]
    rw [show greedyStarts 2 1 (Icc (0 : ℤ) 0) = _ from
      oma_greedy_step 0 0 2 0 (by decide) (by decide)]
    rw [greedyStarts]
    decide
  rw [card_singleton, hs]
  decide

theorem OMA.solution : type_of% @OMA.S_mo_328417.main := by
  refine ⟨oma_cover37, oma_direction38, ?_⟩
  refine ⟨5, 2, 1 / 4, {0}, {3}, {0, 1, 2}, {3, 4, 5}, ?_, ?_⟩
  · refine ⟨by decide, by decide, by norm_num, by norm_num, by decide, by decide,
      by decide, by decide, by decide, ?_, ?_⟩
    · intro i hi
      rw [mem_singleton.mp hi]
      have h : (Icc (0 : ℤ) (0 + 2) ∩ {0, 1, 2}).card = 3 := by decide
      change (1 - (1 / 4 : ℝ)) * ((2 : ℤ) : ℝ) ≤ _
      rw [h]
      norm_num
    · intro i hi
      rw [mem_singleton.mp hi]
      have h : (Icc (3 : ℤ) (3 + 2) ∩ {3, 4, 5}).card = 3 := by decide
      change (1 - (1 / 4 : ℝ)) * ((2 : ℤ) : ℝ) ≤ _
      rw [h]
      norm_num
  · dsimp only
    rw [oma_greedy_single, card_singleton, card_singleton]
    have h : ({0, 1, 2} : Finset ℤ).card = 3 := by decide
    rw [h]
    norm_num
