import OMAStatements.S_mo_264734

open scoped BigOperators
open OMA.S_mo_264734

namespace OMA

lemma mo264734_hist {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (P : β → Prop) [DecidablePred P] :
    (∑ r : β, if P r then (Finset.univ.filter fun i => f i = r).card else 0) =
      (Finset.univ.filter fun i => P (f i)).card := by
  have h := Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset α)
    (Finset.univ.filter P) f (fun _ => (1 : ℕ))
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.sum_filter] using h

lemma mo264734_mem {n d : ℕ} (X : Matrix (Fin n) (Fin d) Bool) :
    constantRowCount X ∈ candidateCounts n (columnSums X) (columnDistances X) := by
  classical
  let w : (Fin d → Bool) → Fin (n + 1) := fun r =>
    ⟨(Finset.univ.filter fun i => X i = r).card,
      Nat.lt_succ_of_le (by
        simpa using Finset.card_le_card (Finset.filter_subset (fun i => X i = r) Finset.univ))⟩
  have hist := @mo264734_hist (Fin n) (Fin d → Bool) _ _
    (fun a b => Classical.propDecidable (a = b)) X
  simp only [candidateCounts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [w] using hist (fun _ => True)
  · intro j
    simpa only [w, columnSums, Finset.card_eq_sum_ones, Finset.sum_filter] using
      hist (fun r => r j = true)
  · intro j k
    simpa only [w, columnDistances, Matrix.of_apply, hammingDist] using
      hist (fun r => r j ≠ r k)
  · simpa only [w, constantRowCount] using hist (fun r => ∀ j k, r j = r k)

lemma mo264734_candidate {n d : ℕ} {s : Fin d → ℕ} {D : Matrix (Fin d) (Fin d) ℕ}
    {c : ℕ} (hc : c ∈ candidateCounts n s D) :
    c ≤ n ∧ (c = n ↔ ∀ j k, D j k = 0) := by
  classical
  simp only [candidateCounts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  obtain ⟨w, ⟨hn, _, hD⟩, rfl⟩ := hc
  constructor
  · refine le_trans (Finset.sum_le_sum ?_) hn.le
    intro r _
    split_ifs <;> omega
  constructor
  · intro hc j k
    have hle : (∑ r : Fin d → Bool, if ∀ j' k', r j' = r k' then (w r).val else 0) +
        (∑ r : Fin d → Bool, if r j ≠ r k then (w r).val else 0) ≤ n := by
      rw [← Finset.sum_add_distrib]
      refine le_trans (Finset.sum_le_sum ?_) hn.le
      intro r _
      by_cases hr : ∀ j' k', r j' = r k'
      · rw [if_pos hr, if_neg (not_not_intro (hr j k)), add_zero]
      · rw [if_neg hr, zero_add]
        split_ifs <;> omega
    rw [hc, hD j k] at hle
    omega
  · intro hz
    refine Eq.trans (Finset.sum_congr rfl ?_) hn
    intro r _
    by_cases hr : ∀ j k, r j = r k
    · exact if_pos hr
    · push Not at hr
      obtain ⟨j, k, hk⟩ := hr
      have hle := Finset.single_le_sum
        (f := fun a : Fin d → Bool => if a j ≠ a k then (w a).val else 0)
        (fun a _ => Nat.zero_le _) (Finset.mem_univ r)
      rw [hD j k, hz j k, if_pos hk] at hle
      have hw : (w r).val = 0 := by omega
      simp [hw]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_264734.main := by
  intro n d hn _ X
  dsimp only
  let counts := candidateCounts n (columnSums X) (columnDistances X)
  have hm : constantRowCount X ∈ counts := OMA.mo264734_mem X
  have h : counts.Nonempty := ⟨_, hm⟩
  refine ⟨h, ⟨counts.min'_le _ hm, counts.le_max' _ hm⟩, ?_, ?_⟩
  · intro x hx
    exact ⟨Nat.zero_le _, hx.2.trans (OMA.mo264734_candidate (counts.max'_mem h)).1⟩
  · intro heq
    have hmax := OMA.mo264734_candidate (counts.max'_mem h)
    have hmn := OMA.mo264734_candidate (counts.min'_mem h)
    have h1 : n ∈ Set.Icc (counts.min' h) (counts.max' h) := by
      rw [heq]
      exact ⟨Nat.zero_le _, le_rfl⟩
    have h2 : 0 ∈ Set.Icc (counts.min' h) (counts.max' h) := by
      rw [heq]
      exact ⟨le_rfl, Nat.zero_le _⟩
    have htop : counts.max' h = n := le_antisymm hmax.1 h1.2
    have hbot : counts.min' h = n := hmn.2.mpr (hmax.2.mp htop)
    have hzero := h2.1
    omega
