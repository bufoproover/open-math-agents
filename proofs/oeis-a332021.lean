import OMAStatements.S_oeis_a332021

open Filter
open OMA.S_oeis_a332021

lemma oma_a332021_complement (m : ℕ) : nonresidue m ↔ ¬ residue m := by
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    intro hz
    apply h
    unfold residue
    rw [hz]
    exact ⟨0, by simp⟩

lemma oma_a332021_count (x : ℝ) :
    residueCount x + nonresidueCount x = Nat.floor x := by
  classical
  have hf : ((Finset.Icc 1 (Nat.floor x)).filter nonresidue) =
      ((Finset.Icc 1 (Nat.floor x)).filter (fun m => ¬ residue m)) := by
    ext m
    simp only [Finset.mem_filter, oma_a332021_complement]
  unfold residueCount nonresidueCount
  rw [hf, Finset.card_filter_add_card_filter_not]
  simp [Nat.card_Icc]

theorem OMA.solution : type_of% @OMA.S_oeis_a332021.main := by
  intro h
  have lim := (tendsto_nat_floor_div_atTop (R := ℝ)).sub h
  have he : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [he] at lim
  apply lim.congr'
  filter_upwards with x
  have hc : (residueCount x : ℝ) + (nonresidueCount x : ℝ) = (Nat.floor x : ℝ) := by
    exact_mod_cast oma_a332021_count x
  rw [← sub_div, ← hc, add_sub_cancel_left]
