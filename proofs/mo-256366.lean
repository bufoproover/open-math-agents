import OMAStatements.S_mo_256366

open Matrix OMA.S_mo_256366
open scoped BigOperators

namespace OMA

lemma mo_interval {p β : ℝ} (a : ℤ) :
    Inputs p β a ↔ ⌊β*p⌋+1 ≤ a ∧ a ≤ ⌈p⌉-1 := by
  unfold Inputs
  rw [← Int.floor_lt, ← Int.lt_ceil]
  omega

lemma mo_pos {p β : ℝ} (hp : 0 < p) (hb : 0 < β) {a : ℤ}
    (ha : Inputs p β a) : 0 < a := by
  have hh : (0 : ℝ) < (a : ℝ) := (mul_pos hb hp).trans ha.1
  exact_mod_cast hh

lemma mo_sqrt {p : ℝ} {a : ℤ} (h : 0 < a) (hap : (a : ℝ) < p) :
    1 ≤ ⌊Real.sqrt p⌋ := by
  apply Int.le_floor.mpr
  have h1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ a by omega)
  simpa using Real.sqrt_le_sqrt (h1.trans hap.le)

lemma mo_all_bound {p β : ℝ} {n : ℕ} (H : AllOrders n p β) {a : ℤ}
    (ha : Inputs p β a) : |a| ≤ ⌊Real.sqrt p⌋ := by
  obtain ⟨A,i,b,hA,h⟩ := H
  let r : Fin 1 ↪ Fin n := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  let c : Fin 1 ↪ Option (Fin n) := ⟨fun _ => none, fun _ _ _ => Subsingleton.elim _ _⟩
  have hh := h a ha 1 (by decide) r c
  rw [Matrix.det_fin_one, Matrix.submatrix_apply] at hh
  change |Function.update b i a i| ≤ _ at hh
  simpa using hh

lemma mo_full_bound {p β : ℝ} (H : Full 1 p β) {a : ℤ}
    (ha : Inputs p β a) : |a| ≤ ⌊Real.sqrt p⌋ := by
  obtain ⟨A,i,b,hA,h⟩ := H
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simpa [Matrix.det_fin_one, Matrix.updateCol_apply] using (h a ha).2 0

lemma mo_all_one {p β : ℝ} (H : ∀ a, Inputs p β a → 1 ≤ ⌊Real.sqrt p⌋ ∧ |a| ≤ ⌊Real.sqrt p⌋) :
    AllOrders 1 p β := by
  refine ⟨1, 0, fun _ => 0, by simp, ?_⟩
  intro a ha k hk r c
  have hk' : k ≤ 1 := by simpa using Fintype.card_le_of_injective r r.injective
  obtain rfl : k = 1 := by omega
  have hr : r 0 = 0 := Subsingleton.elim _ _
  rw [Matrix.det_fin_one, Matrix.submatrix_apply, hr]
  cases hc : c 0 with
  | none => simpa [aug] using (H a ha).2
  | some j =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simpa [aug] using (H a ha).1

lemma mo_full_one {p β : ℝ} (H : ∀ a, Inputs p β a → 1 ≤ ⌊Real.sqrt p⌋ ∧ |a| ≤ ⌊Real.sqrt p⌋) :
    Full 1 p β := by
  refine ⟨1, 0, fun _ => 0, by simp, ?_⟩
  intro a ha
  refine ⟨by simpa using (H a ha).1, ?_⟩
  intro j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  simpa [Matrix.det_fin_one, Matrix.updateCol_apply] using (H a ha).2

lemma mo_full_two {p β : ℝ} (L U : ℤ) (hM : 1 ≤ ⌊Real.sqrt p⌋)
    (hw : U-L ≤ 2*⌊Real.sqrt p⌋) (H : ∀ a, Inputs p β a → L ≤ a ∧ a ≤ U) :
    Full 2 p β := by
  let c := L + ⌊Real.sqrt p⌋
  refine ⟨!![1,c;0,1], 0, fun _ => 1, by simp, ?_⟩
  intro a ha
  have hab := H a ha
  have hd : |a - c| ≤ ⌊Real.sqrt p⌋ := by
    rw [abs_le]
    dsimp [c]
    omega
  refine ⟨by simpa using hM, ?_⟩
  intro j
  fin_cases j
  · simpa [Matrix.det_fin_two, Matrix.updateCol_apply, Function.update_apply] using hd
  · simpa [Matrix.det_fin_two, Matrix.updateCol_apply, Function.update_apply] using hM

lemma mo_width {p β : ℝ} {n : ℕ} {L U : ℤ} (hLU : L ≤ U)
    (hL : Inputs p β L) (hU : Inputs p β U) (H : Full n p β) :
    U-L ≤ 2*⌊Real.sqrt p⌋ := by
  obtain ⟨A,r,b,hA,hF⟩ := H
  cases n with
  | zero => exact Fin.elim0 r
  | succ m =>
    classical
    obtain ⟨j, hj⟩ : ∃ j : Fin (m+1), (A.submatrix r.succAbove j.succAbove).det ≠ 0 := by
      by_contra! hz
      apply hA
      rw [Matrix.det_succ_row A r]
      simp [hz]
    let C (a : ℤ) := A.updateCol j (Function.update b r a)
    let d : ℤ := (-1) ^ (r.val + j.val) * (A.submatrix r.succAbove j.succAbove).det
    have hdif : (C U).det - (C L).det = d * (U-L) := by
      rw [Matrix.det_succ_column (C U) j, Matrix.det_succ_column (C L) j,
        ← Finset.sum_sub_distrib, Finset.sum_eq_single r]
      · simp [C, d]
        ring
      · intro i _ hi
        simp [C, Function.update_of_ne hi]
      · simp
    have bL : |(C L).det| ≤ ⌊Real.sqrt p⌋ := (hF L hL).2 j
    have bU : |(C U).det| ≤ ⌊Real.sqrt p⌋ := (hF U hU).2 j
    have bdiff : |d * (U-L)| ≤ 2*⌊Real.sqrt p⌋ := by
      rw [← hdif, abs_le]
      rw [abs_le] at bL bU
      omega
    have hd : 1 ≤ |d| := by
      have hne : d ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hj
      have hpos := abs_pos.mpr hne
      omega
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hLU)] at bdiff
    exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hLU) :
      U-L ≤ |d| * (U-L)).trans bdiff

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_256366.main := by
  intro p β hp hb hβ B L U small
  have hin (a : ℤ) : Inputs p β a ↔ L ≤ a ∧ a ≤ U := mo_interval a
  have hsmall (hs : small) (a : ℤ) (ha : Inputs p β a) : 1 ≤ B ∧ |a| ≤ B := by
    have ha' := mo_pos hp hb ha
    refine ⟨mo_sqrt ha' ha.2, ?_⟩
    rw [abs_of_pos ha']
    have h := (hin a).mp ha
    change U < L ∨ U ≤ B at hs
    rcases hs with hs | hs <;> omega
  have hlarge (hs : ¬small) : L ≤ U ∧ B < U := by
    change ¬ (U < L ∨ U ≤ B) at hs
    push Not at hs
    exact hs
  have hsuff (H : ∀ a, Inputs p β a → |a| ≤ B) : small := by
    by_contra hs
    obtain ⟨hLU, hBU⟩ := hlarge hs
    have hU := (hin U).mpr ⟨hLU, le_rfl⟩
    have hh := H U hU
    rw [abs_of_pos (mo_pos hp hb hU)] at hh
    exact (not_le_of_gt hBU) hh
  refine ⟨⟨?_, fun hs => ⟨1, mo_all_one (hsmall hs)⟩⟩,
    fun hs => mo_all_one (hsmall hs), ⟨fun H => hsuff (fun _ => mo_full_bound H),
    fun hs => mo_full_one (hsmall hs)⟩, ?_, ?_⟩
  · rintro ⟨n, H⟩
    exact hsuff (fun _ => mo_all_bound H)
  · intro hs
    obtain ⟨hLU, hBU⟩ := hlarge hs
    constructor
    · rintro ⟨n, H⟩
      exact mo_width hLU ((hin L).mpr ⟨le_rfl, hLU⟩) ((hin U).mpr ⟨hLU, le_rfl⟩) H
    · intro hw
      have hU := (hin U).mpr ⟨hLU, le_rfl⟩
      exact ⟨2, mo_full_two L U (mo_sqrt (mo_pos hp hb hU) hU.2) hw (fun a => (hin a).mp)⟩
  · intro hs hw
    have hU := (hin U).mpr ⟨(hlarge hs).1, le_rfl⟩
    exact mo_full_two L U (mo_sqrt (mo_pos hp hb hU) hU.2) hw (fun a => (hin a).mp)
