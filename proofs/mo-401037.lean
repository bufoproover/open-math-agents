import OMAStatements.S_mo_401037

open Set MeasureTheory
open scoped ENNReal
open OMA.S_mo_401037

namespace Lacunary401037

noncomputable def r (k : ℕ) : ℝ := ((k + 1).factorial : ℝ)

lemma r_one (k : ℕ) : 1 ≤ r k := by
  unfold r
  exact_mod_cast (show 1 ≤ (k + 1).factorial from Nat.factorial_pos _)

lemma r_pos (k : ℕ) : 0 < r k := zero_lt_one.trans_le (r_one k)

lemma r_mono : Monotone r := by
  intro i j h
  unfold r
  exact_mod_cast Nat.factorial_le (Nat.succ_le_succ h)

lemma r_step (k : ℕ) : r (k+1) = ((k : ℝ)+2) * r k := by
  simp [r, Nat.factorial_succ, Nat.cast_add, add_assoc]

-- Ordinary radii near zero; factorial gaps at large scales.
noncomputable def ρ (δ : ℝ) : ℝ := if δ < 1 then δ else r ⌊δ⌋₊

lemma ρ_pos {δ : ℝ} (h : 0 < δ) : 0 < ρ δ := by
  unfold ρ
  split
  · exact h
  · exact r_pos _

lemma ρ_mono : Monotone ρ := by
  intro a b h
  unfold ρ
  split_ifs with ha hb hb
  · exact h
  · exact ha.le.trans (r_one _)
  · exact (ha (h.trans_lt hb)).elim
  · exact r_mono (Nat.floor_mono h)

lemma ρ_nat (k : ℕ) (hk : 0 < k) : ρ k = r k := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp [ρ, not_lt.mpr h]

lemma gap (k : ℕ) (δ : ℝ) : ρ δ ≤ r k ∨ r (k+1) ≤ ρ δ := by
  unfold ρ
  split
  · exact Or.inl (le_trans (le_of_lt ‹δ < 1›) (r_one k))
  · rcases le_or_gt ⌊δ⌋₊ k with h | h
    · exact Or.inl (r_mono h)
    · exact Or.inr (r_mono h)

noncomputable def B (x δ : ℝ) : Set ℝ := Ioo (x - ρ δ) (x + ρ δ)

lemma b_open (x δ : ℝ) (_ : 0 < δ) : IsOpen (B x δ) ∧ Bornology.IsBounded (B x δ) := by
  refine ⟨isOpen_Ioo, ?_⟩
  rw [B, ← Real.ball_eq_Ioo]
  exact Metric.isBounded_ball

lemma b_mono (x a b : ℝ) (_ : 0 < a) (h : a < b) : B x a ⊆ B x b := by
  have hr := ρ_mono h.le
  apply Ioo_subset_Ioo <;> linarith

lemma b_union (x : ℝ) : (⋃ δ ∈ Ioi (0 : ℝ), B x δ) = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (|z - x| + 1)
  have hkp : 0 < k := by
    have ha := abs_nonneg (z - x)
    exact_mod_cast (show (0 : ℝ) < k by linarith)
  refine mem_iUnion.mpr ⟨(k : ℝ), mem_iUnion.mpr ⟨?_, ?_⟩⟩
  · change (0 : ℝ) < k
    exact_mod_cast hkp
  have hh : (k : ℝ) + 1 ≤ r k := by
    unfold r
    exact_mod_cast (Nat.self_le_factorial (k+1))
  change x - ρ k < z ∧ z < x + ρ k
  rw [ρ_nat k hkp]
  exact ⟨by linarith [neg_abs_le (z - x)], by linarith [le_abs_self (z - x)]⟩

lemma b_inter (x : ℝ) : (⋂ δ ∈ Ioi (0 : ℝ), B x δ) = {x} := by
  ext z
  simp only [mem_iInter, mem_Ioi, mem_singleton_iff]
  constructor
  · intro h
    by_contra hne
    let t := min (1/2 : ℝ) |z - x|
    have ht : 0 < t := lt_min (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr hne))
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hh : x - ρ t < z ∧ z < x + ρ t := h t ht
    rw [show ρ t = t from if_pos ht1] at hh
    have hh' : |z - x| < t := abs_lt.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
    exact (not_lt_of_ge (min_le_right _ _)) hh'
  · rintro rfl δ hδ
    have h := ρ_pos hδ
    exact ⟨by linarith, by linarith⟩

lemma star_sub (x δ : ℝ) : starBall B x δ ⊆ Ioo (x - 3 * ρ δ) (x + 3 * ρ δ) := by
  intro z hz
  simp only [starBall, mem_iUnion] at hz
  obtain ⟨y, ⟨w, hwx, hwy⟩, hzy⟩ := hz
  change x - ρ δ < w ∧ w < x + ρ δ at hwx
  change y - ρ δ < w ∧ w < y + ρ δ at hwy
  change y - ρ δ < z ∧ z < y + ρ δ at hzy
  exact ⟨by linarith [hwx.1, hwy.2, hzy.1], by linarith [hwx.2, hwy.1, hzy.2]⟩

lemma b_star : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ x δ, 0 < δ →
    volume (starBall B x δ) ≤ c * volume (B x δ) := by
  refine ⟨ENNReal.ofReal 3, ENNReal.ofReal_ne_top, fun x δ _ => (measure_mono (star_sub x δ)).trans_eq ?_⟩
  rw [B, Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1
  ring

-- A translated interval of radius r k sees this support from zero; the centered one does not.
noncomputable def A (k : ℕ) : Set ℝ := Ioo (5 * r k / 4) (7 * r k / 4)

noncomputable def F (k : ℕ) : ℝ → ℝ := (A k).indicator (fun _ => 1)

lemma f_int (k : ℕ) : LocallyIntegrable (F k) volume := by
  apply Integrable.locallyIntegrable
  apply IntegrableOn.integrable_indicator
  · exact integrableOn_const (by rw [A, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  · exact measurableSet_Ioo

lemma avg_eq (k : ℕ) (x δ : ℝ) :
    avg B (F k) x δ = volume (A k ∩ B x δ) / volume (B x δ) := by
  have h : (fun z => ‖F k z‖ₑ) = (A k).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext z
    by_cases hz : z ∈ A k <;> simp [F, hz]
  have hm : MeasurableSet (A k) := measurableSet_Ioo
  rw [avg, h, lintegral_indicator_const hm, one_mul, Measure.restrict_apply hm]

lemma volume_A (k : ℕ) : volume (A k) = ENNReal.ofReal (r k / 2) := by
  rw [A, Real.volume_Ioo]
  congr 1
  ring

lemma volume_B (x δ : ℝ) : volume (B x δ) = ENNReal.ofReal (2 * ρ δ) := by
  rw [B, Real.volume_Ioo]
  congr 1
  ring

lemma unc_lower (k : ℕ) (hk : 0 < k) : ENNReal.ofReal (1 / 4) ≤ Mt B (F k) 0 := by
  let y := 3 * r k / 4
  have hp := r_pos k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h0 : (0 : ℝ) ∈ B y k := by
    change y - ρ k < 0 ∧ 0 < y + ρ k
    rw [ρ_nat k hk]
    dsimp [y]
    constructor <;> linarith
  have hs : A k ⊆ B y k := by
    unfold A B
    rw [ρ_nat k hk]
    dsimp [y]
    apply Ioo_subset_Ioo <;> linarith
  unfold Mt
  refine le_iSup_of_le y (le_iSup_of_le (k : ℝ) (le_iSup_of_le hk' (le_iSup_of_le h0 ?_)))
  rw [avg_eq, inter_eq_left.mpr hs, volume_A, volume_B, ρ_nat k hk,
    ← ENNReal.ofReal_div_of_pos (by positivity : 0 < 2 * r k)]
  rw [show (r k / 2) / (2 * r k) = 1 / 4 by field_simp <;> norm_num]

lemma cent_upper (k : ℕ) : M B (F k) 0 ≤ ENNReal.ofReal ((r k / 2) / (2 * r (k+1))) := by
  unfold M
  refine iSup_le fun δ => iSup_le fun _ => ?_
  rw [avg_eq, volume_B]
  rcases gap k δ with hs | hl
  · have he : A k ∩ B 0 δ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz, h0⟩
      have hz' : 5 * r k / 4 < z := hz.1
      have h0' : z < 0 + ρ δ := h0.2
      linarith [r_pos k]
    simp [he]
  · have hp := r_pos (k+1)
    calc
      _ ≤ volume (A k) / ENNReal.ofReal (2 * r (k+1)) :=
        ENNReal.div_le_div (measure_mono inter_subset_left) (ENNReal.ofReal_le_ofReal (by linarith))
      _ = _ := by rw [volume_A, ENNReal.ofReal_div_of_pos (by positivity : 0 < 2 * r (k+1))]

lemma failure (C : ℝ≥0∞) (hC : C ≠ ⊤) :
    ∃ f : ℝ → ℝ, LocallyIntegrable f volume ∧ ∃ x, C * M B f x < Mt B f x := by
  obtain ⟨k, hk⟩ := exists_nat_gt C.toReal
  have hc : 0 ≤ C.toReal := ENNReal.toReal_nonneg
  have hkp : 0 < k := by exact_mod_cast hc.trans_lt hk
  have hmul : C * M B (F k) 0 ≤ C * ENNReal.ofReal ((r k / 2) / (2 * r (k+1))) := by
    gcongr
    exact cent_upper k
  refine ⟨F k, f_int k, 0, hmul.trans_lt (lt_of_lt_of_le ?_ (unc_lower k hkp))⟩
  rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul hc]
  apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 4)).2
  have hp := r_pos (k+1)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2 * r (k+1)), r_step]
  nlinarith [mul_pos (sub_pos.mpr hk) (r_pos k), r_pos k]

end Lacunary401037

open Lacunary401037 in
theorem OMA.solution : type_of% @OMA.S_mo_401037.main := by
  exact ⟨B, b_open, b_mono, b_union, b_inter, b_star, failure⟩