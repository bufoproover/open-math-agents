import OMAStatements.S_mo_368097

open MeasureTheory intervalIntegral Set Filter
open OMA.S_mo_368097
open scoped Topology

namespace RectProof

noncomputable abbrev μ : Measure ℝ := volume.restrict (Icc 0 1)
noncomputable abbrev μs (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => μ
instance : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩

abbrev Good (R B : Box) : Prop := ∀ a, B.1 a ≤ R.1 a ∧ R.1 a < R.2 a ∧ R.2 a ≤ B.2 a
abbrev Dom (R S B : Box) : Prop := Good R B ∧ ∀ a, S.1 a ≤ B.1 a ∧ B.2 a ≤ S.2 a
abbrev Reg (f : Box → ℝ) : Prop := Measurable f ∧ ∃ K, ∀ B, ‖f B‖ ≤ K

lemma wide {R B : Box} (h : Good R B) (a : Fin 2) : 0 < width B a := by
  unfold width
  linarith [(h a).1, (h a).2.1, (h a).2.2]

lemma two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

lemma eval_meas {X : Type*} [MeasurableSpace X] {F : X → Fin 2 → ℝ} {a : X → Fin 2}
    (hF : Measurable F) (ha : Measurable a) : Measurable (fun x => F x (a x)) := by
  have he : Measurable (fun x => if a x = (0:Fin 2) then F x 0 else F x 1) :=
    ((measurable_pi_apply 0).comp hF).ite (measurableSet_eq_fun ha measurable_const) ((measurable_pi_apply 1).comp hF)
  convert he using 1
  funext x
  rcases two_cases (a x) with hx | hx <;> simp [hx]

lemma axis_meas : Measurable drawAxis := by
  unfold drawAxis
  exact measurable_const.ite measurableSet_Iio measurable_const

lemma cut_meas {X : Type*} [MeasurableSpace X] {B : X → Box} {a : X → Fin 2}
    {u : X → ℝ} (hB : Measurable B) (ha : Measurable a) (hu : Measurable u) :
    Measurable (fun x => cutCoordinate (B x) (a x) (u x)) := by
  have h₁ := eval_meas hB.fst ha
  have h₂ := eval_meas hB.snd ha
  exact h₁.add ((h₂.sub h₁).mul ((measurable_const.mul hu).ite (measurableSet_eq_fun ha measurable_const) ((measurable_const.mul hu).sub measurable_const)))

lemma upd_meas {X : Type*} [MeasurableSpace X] {F : X → Fin 2 → ℝ} {a : X → Fin 2} {u : X → ℝ}
    (hF : Measurable F) (ha : Measurable a) (hu : Measurable u) :
    Measurable (fun x => Function.update (F x) (a x) (u x)) := by
  apply measurable_pi_lambda
  intro i
  have h : Measurable (fun x => if i = a x then u x else F x i) :=
    hu.ite (measurableSet_eq_fun measurable_const ha) ((measurable_pi_apply i).comp hF)
  simpa only [Function.update_apply] using h

lemma lo_meas (B : Box) (a : Fin 2) : Measurable (withLower B a) :=
  (upd_meas (F := fun _ : ℝ => B.1) (a := fun _ => a) measurable_const measurable_const measurable_id).prodMk measurable_const
lemma hi_meas (B : Box) (a : Fin 2) : Measurable (withUpper B a) :=
  measurable_const.prodMk (upd_meas (F := fun _ : ℝ => B.2) (a := fun _ => a) measurable_const measurable_const measurable_id)

lemma event_meas {X : Type*} [MeasurableSpace X] (R : Box) (i : Fin 2) (n : ℕ)
    (B : X → Box) (u : X → Fin (n + 1) → ℝ) (hB : Measurable B) (hu : Measurable u) :
    MeasurableSet {x | firstHitAfter R i n (B x) (u x)} := by
  induction n generalizing B with
  | zero =>
    let a := fun x => drawAxis (u x 0)
    have ha : Measurable a := axis_meas.comp ((measurable_pi_apply 0).comp hu)
    have hx := cut_meas hB ha ((measurable_pi_apply 0).comp hu)
    exact (measurableSet_eq_fun ha measurable_const).inter (measurableSet_lt ((measurable_of_finite R.1).comp ha) hx |>.inter (measurableSet_lt hx ((measurable_of_finite R.2).comp ha)))
  | succ n ih =>
    let a := fun x => drawAxis (u x 0)
    let c := fun x => cutCoordinate (B x) (a x) (u x 0)
    have ha : Measurable a := axis_meas.comp ((measurable_pi_apply 0).comp hu)
    have hc : Measurable c := cut_meas hB ha ((measurable_pi_apply 0).comp hu)
    have hv : Measurable (fun x (j : Fin (n+1)) => u x j.succ) := measurable_pi_lambda _ (fun j => (measurable_pi_apply j.succ).comp hu)
    exact ((measurableSet_le hc ((measurable_of_finite R.1).comp ha)).inter
      (ih _ _ ((upd_meas hB.fst ha hc).prodMk hB.snd) hv)).union
      ((measurableSet_le ((measurable_of_finite R.2).comp ha) hc).inter
      (ih _ _ (hB.fst.prodMk (upd_meas hB.snd ha hc)) hv))

lemma fp_nonneg (R B : Box) (i : Fin 2) (n : ℕ) : 0 ≤ finiteHitProbability R B i n := ENNReal.toReal_nonneg

lemma regFp (R : Box) (i : Fin 2) (n : ℕ) : Reg (fun B => finiteHitProbability R B i n) := by
  refine ⟨(measurable_measure_prodMk_left (ν := μs (n+1))
    (event_meas R i n Prod.fst Prod.snd measurable_fst measurable_snd)).ennreal_toReal, 1, fun B => ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (fp_nonneg R B i n)]
  change ((μs (n+1)) _).toReal ≤ 1
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono (by simp) (by simpa using (measure_mono (μ := μs (n+1)) (subset_univ {u | firstHitAfter R i n B u})))

lemma bounded_interval {f : ℝ → ℝ} (hf : Measurable f) {K : ℝ} (hb : ∀ x, ‖f x‖ ≤ K) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  apply (intervalIntegrable_const (μ := volume) (a := a) (b := b) (c := K)).mono_fun hf.aestronglyMeasurable
  filter_upwards with x
  exact (hb x).trans (le_abs_self K)

lemma iLo (f : Box → ℝ) (B : Box) (a : Fin 2) (l r : ℝ) (hf : Reg f) : IntervalIntegrable (fun x => f (withLower B a x)) volume l r := by
  obtain ⟨fm, K, hK⟩ := hf
  exact bounded_interval (fm.comp (lo_meas B a)) (fun x => hK _) l r
lemma iHi (f : Box → ℝ) (B : Box) (a : Fin 2) (l r : ℝ) (hf : Reg f) : IntervalIntegrable (fun x => f (withUpper B a x)) volume l r := by
  obtain ⟨fm, K, hK⟩ := hf
  exact bounded_interval (fm.comp (hi_meas B a)) (fun x => hK _) l r

lemma draw_integral (B : Box) (hw : ∀ a, 0 < width B a) (g : Fin 2 → ℝ → ℝ)
    (hm : ∀ a, Measurable (g a)) {K : ℝ} (hb : ∀ a x, ‖g a x‖ ≤ K) :
    (∫ u, g (drawAxis u) (cutCoordinate B (drawAxis u) u) ∂μ) =
      ∑ a : Fin 2, (∫ x in (B.1 a)..(B.2 a), g a x) / (2 * width B a) := by
  let f := fun u => g (drawAxis u) (cutCoordinate B (drawAxis u) u)
  have hf : Measurable f := by
    have hc := cut_meas (B := fun _ : ℝ => B) measurable_const axis_meas measurable_id
    exact eval_meas (measurable_pi_lambda _ (fun a => (hm a).comp hc)) axis_meas
  have hi (a b : ℝ) := bounded_interval hf (fun u => hb (drawAxis u) _) a b
  change (∫ u in Icc 0 1, f u) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1/2)) (hi (1/2) 1), Fin.sum_univ_two]
  have hn (a : Fin 2) : 2 * width B a ≠ 0 := mul_ne_zero (by norm_num) (hw a).ne'
  have hleft : (∫ u in (0:ℝ)..(1/2), f u) = (∫ x in (B.1 0)..(B.2 0), g 0 x) / (2 * width B 0) := by
    calc
      _ = ∫ u in (0:ℝ)..(1/2), g 0 ((2 * width B 0) * u + B.1 0) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro u hu
        have ht : u < (1/2:ℝ) := hu.2
        dsimp [f]
        simp only [drawAxis, if_pos ht, cutCoordinate, if_true]
        congr 1
        ring
      _ = _ := by
        rw [intervalIntegral.integral_comp_mul_add _ (hn 0) (B.1 0)]
        simp only [mul_zero, zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm (2 * width B 0)⁻¹]
        congr 2
        unfold width
        ring
  have hright : (∫ u in (1/2:ℝ)..1, f u) = (∫ x in (B.1 1)..(B.2 1), g 1 x) / (2 * width B 1) := by
    calc
      _ = ∫ u in (1/2:ℝ)..1, g 1 ((2 * width B 1) * u + (B.1 1 - width B 1)) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro u hu
        have ht : ¬u < (1/2:ℝ) := not_lt_of_ge hu.1.le
        dsimp [f]
        simp only [drawAxis, if_neg ht, cutCoordinate, if_neg (by decide : (1:Fin 2) ≠ 0)]
        congr 1
        ring
      _ = _ := by
        rw [intervalIntegral.integral_comp_mul_add _ (hn 1) (B.1 1 - width B 1)]
        simp only [mul_one, smul_eq_mul, div_eq_mul_inv, mul_comm (2 * width B 1)⁻¹]
        congr 2 <;> unfold width <;> ring
  rw [hleft, hright]

noncomputable def hitFn (R : Box) (i a : Fin 2) (x : ℝ) : ℝ :=
  if a = i then (Ioo (R.1 a) (R.2 a)).indicator (fun _ => 1) x else 0

lemma zero_rec (R B : Box) (h : Good R B) (i : Fin 2) :
    finiteHitProbability R B i 0 = hitWeight R i B := by
  classical
  let T : Set ℝ := {u | drawAxis u = i ∧ cutCoordinate B (drawAxis u) u ∈ Ioo (R.1 (drawAxis u)) (R.2 (drawAxis u))}
  have hT : MeasurableSet T := event_meas R i 0 _ _ measurable_const (measurable_pi_lambda _ (fun _ => measurable_id))
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hp : MeasurePreserving e (μs 1) μ := measurePreserving_funUnique μ (Fin 1)
  change (μs 1 (e ⁻¹' T)).toReal = _
  rw [← Measure.map_apply e.measurable hT, hp.map_eq]
  have hind : T.indicator (fun _ : ℝ => (1:ℝ)) = fun u => hitFn R i (drawAxis u) (cutCoordinate B (drawAxis u) u) := by
    funext u
    by_cases h₁ : drawAxis u = i <;> simp [T, hitFn, Set.indicator, h₁]
  have he : (∫ u, T.indicator (fun _ => (1:ℝ)) u ∂μ) = (μ T).toReal := by
    rw [MeasureTheory.integral_indicator hT, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hm (a : Fin 2) : Measurable (hitFn R i a) := by
    change Measurable (fun x => hitFn R i a x)
    by_cases ha : a = i
    · simp only [hitFn, if_pos ha]
      exact measurable_const.indicator measurableSet_Ioo
    · simp only [hitFn, if_neg ha]
      exact measurable_const
  have hb (a : Fin 2) (x : ℝ) : ‖hitFn R i a x‖ ≤ 1 := by
    unfold hitFn Set.indicator
    split_ifs <;> norm_num
  rw [← he, hind, draw_integral B (wide h) _ hm hb]
  have hg (a : Fin 2) : (∫ x in (B.1 a)..(B.2 a), hitFn R i a x) = if a = i then width R i else 0 := by
    split_ifs with hai
    · subst a
      rw [intervalIntegral.integral_of_le ((h i).1.trans ((h i).2.1.le.trans (h i).2.2))]
      simp only [hitFn, if_true]
      rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr]
      · rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (h i).2.1.le]
        rfl
      · intro x hx
        exact ⟨(h i).1.trans_lt hx.1, hx.2.le.trans (h i).2.2⟩
    · simp [hitFn, hai]
  simp_rw [hg]
  rcases two_cases i with hi | hi <;> subst i <;> norm_num [Fin.sum_univ_two, hitWeight]

noncomputable def branch (R : Box) (f : Box → ℝ) (B : Box) (a : Fin 2) (x : ℝ) : ℝ :=
  if x ≤ R.1 a then f (withLower B a x) else if R.2 a ≤ x then f (withUpper B a x) else 0

lemma finite_rec (R B : Box) (h : Good R B) (i : Fin 2) (n : ℕ) :
    finiteHitProbability R B i (n+1) = ∫ u, branch R (fun C => finiteHitProbability R C i n) B (drawAxis u) (cutCoordinate B (drawAxis u) u) ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((n+1)+1) => ℝ) 0
  let T : Set (ℝ × (Fin (n+1) → ℝ)) := {p | firstHitAfter R i (n+1) B (e.symm p)}
  have hT : MeasurableSet T := event_meas R i _ _ _ measurable_const e.symm.measurable
  have hp : MeasurePreserving e (μs ((n+1)+1)) (μ.prod (μs (n+1))) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) 0
  change (μs ((n+1)+1) (e ⁻¹' T)).toReal = _
  rw [← Measure.map_apply e.measurable hT, hp.map_eq, Measure.prod_apply hT,
    ← integral_toReal (measurable_measure_prodMk_left hT).aemeasurable (Eventually.of_forall fun _ => measure_lt_top _ _)]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with u
  let a := drawAxis u
  let x := cutCoordinate B a u
  have hsec : Prod.mk u ⁻¹' T = {v | (x ≤ R.1 a ∧ firstHitAfter R i n (withLower B a x) v) ∨ (R.2 a ≤ x ∧ firstHitAfter R i n (withUpper B a x) v)} := by
    ext v
    have h0 : e.symm (u, v) 0 = u := congrArg Prod.fst (e.apply_symm_apply (u,v))
    have hv : (fun j : Fin (n+1) => e.symm (u, v) j.succ) = v := by
      have hh := congrArg Prod.snd (e.apply_symm_apply (u,v))
      change (fun j : Fin (n+1) => e.symm (u,v) ((0:Fin ((n+1)+1)).succAbove j)) = v at hh
      simpa only [Fin.succAbove_zero] using hh
    change firstHitAfter R i (n+1) B (e.symm (u,v)) ↔ _
    simp only [firstHitAfter, h0, hv, Set.mem_ofPred_eq, a, x]
  rw [hsec]
  change _ = branch R _ B a x
  by_cases hl : x ≤ R.1 a
  · have hr : ¬ R.2 a ≤ x := by linarith [(h a).2.1]
    simp [branch, hl, hr, finiteHitProbability]
  · by_cases hr : R.2 a ≤ x
    · simp [branch, hl, hr, finiteHitProbability]
    · simp [branch, hl, hr]

lemma branch_meas (R B : Box) (f : Box → ℝ) (hf : Measurable f) (a : Fin 2) : Measurable (branch R f B a) :=
  (hf.comp (lo_meas B a)).ite measurableSet_Iic ((hf.comp (hi_meas B a)).ite measurableSet_Ici measurable_const)
lemma branch_bound (R B : Box) (f : Box → ℝ) {K : ℝ} (hb : ∀ C, ‖f C‖ ≤ K) (a : Fin 2) (x : ℝ) : ‖branch R f B a x‖ ≤ K := by
  have hK := (norm_nonneg (f B)).trans (hb B)
  unfold branch
  split_ifs <;> first | exact hb _ | simpa using hK

lemma branch_integral (R B : Box) (h : Good R B) (f : Box → ℝ) (hf : Reg f) (a : Fin 2) :
    (∫ x in (B.1 a)..(B.2 a), branch R f B a x) =
      (∫ x in (B.1 a)..(R.1 a), f (withLower B a x)) + (∫ x in (R.2 a)..(B.2 a), f (withUpper B a x)) := by
  obtain ⟨fm, K, hK⟩ := hf
  have hi := bounded_interval (branch_meas R B f fm a) (branch_bound R B f hK a)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (B.1 a) (R.2 a)) (hi (R.2 a) (B.2 a)),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (B.1 a) (R.1 a)) (hi (R.1 a) (R.2 a))]
  have hlo : (∫ x in (B.1 a)..(R.1 a), branch R f B a x) = ∫ x in (B.1 a)..(R.1 a), f (withLower B a x) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (h a).1
    intro x hx
    exact if_pos hx.2.le
  have hmid : (∫ x in (R.1 a)..(R.2 a), branch R f B a x) = 0 := by
    rw [← intervalIntegral.integral_zero (a := R.1 a) (b := R.2 a)]
    apply intervalIntegral.integral_congr_Ioo_of_le (h a).2.1.le
    intro x hx
    simp only [branch, if_neg (not_le_of_gt hx.1), if_neg (not_le_of_gt hx.2)]
  have hhi : (∫ x in (R.2 a)..(B.2 a), branch R f B a x) = ∫ x in (R.2 a)..(B.2 a), f (withUpper B a x) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (h a).2.2
    intro x hx
    simp only [branch, if_neg (not_le_of_gt ((h a).2.1.trans hx.1)), if_pos hx.1.le]
  rw [hlo, hmid, hhi, add_zero]

lemma succ_rec (R B : Box) (h : Good R B) (i : Fin 2) (n : ℕ) :
    finiteHitProbability R B i (n+1) = missOperator R (fun C => finiteHitProbability R C i n) B := by
  let f := fun C => finiteHitProbability R C i n
  have hf : Reg f := regFp R i n
  obtain ⟨hm, K, hb⟩ := hf
  rw [finite_rec R B h i n, draw_integral B (wide h) _ (branch_meas R B f hm) (branch_bound R B f hb)]
  simp_rw [branch_integral R B h f ⟨hm, K, hb⟩]
  rfl

lemma stayLo {R S B : Box} (h : Dom R S B) (a : Fin 2) {x : ℝ} (hx : x ∈ Icc (B.1 a) (R.1 a)) :
    Dom R S (withLower B a x) := by
  constructor <;> intro j <;> by_cases e : j = a
  · subst j
    simpa [withLower] using And.intro hx.2 (h.1 a).2
  · simpa [withLower, Function.update_of_ne e] using h.1 j
  · subst j
    simpa [withLower] using And.intro ((h.2 a).1.trans hx.1) (h.2 a).2
  · simpa [withLower, Function.update_of_ne e] using h.2 j
lemma stayHi {R S B : Box} (h : Dom R S B) (a : Fin 2) {x : ℝ} (hx : x ∈ Icc (R.2 a) (B.2 a)) :
    Dom R S (withUpper B a x) := by
  constructor <;> intro j <;> by_cases e : j = a
  · subst j
    simpa [withUpper] using And.intro (h.1 a).1 (And.intro (h.1 a).2.1 hx.1)
  · simpa [withUpper, Function.update_of_ne e] using h.1 j
  · subst j
    simpa [withUpper] using And.intro (h.2 a).1 (hx.2.trans (h.2 a).2)
  · simpa [withUpper, Function.update_of_ne e] using h.2 j

lemma regC (c : ℝ) : Reg (fun _ => c) := ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩
lemma regOp {f g : Box → ℝ} (hf : Reg f) (hg : Reg g) :
    Reg (fun B => f B + g B) ∧ Reg (fun B => f B - g B) := by
  obtain ⟨fm, K, hK⟩ := hf
  obtain ⟨gm, L, hL⟩ := hg
  refine ⟨⟨fm.add gm, K + L, fun B => ?_⟩, ⟨fm.sub gm, K + L, fun B => ?_⟩⟩
  · exact (norm_add_le _ _).trans (add_le_add (hK B) (hL B))
  · exact (norm_sub_le _ _).trans (add_le_add (hK B) (hL B))

lemma missAdd (R B : Box) {f g : Box → ℝ} (hf : Reg f) (hg : Reg g) :
    missOperator R (fun C => f C + g C) B = missOperator R f B + missOperator R g B := by
  unfold missOperator
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  rw [intervalIntegral.integral_add (iLo _ _ _ _ _ hf) (iLo _ _ _ _ _ hg),
    intervalIntegral.integral_add (iHi _ _ _ _ _ hf) (iHi _ _ _ _ _ hg)]
  ring
lemma missSub (R B : Box) {f g : Box → ℝ} (hf : Reg f) (hg : Reg g) :
    missOperator R (fun C => f C - g C) B = missOperator R f B - missOperator R g B := by
  unfold missOperator
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  rw [intervalIntegral.integral_sub (iLo _ _ _ _ _ hf) (iLo _ _ _ _ _ hg),
    intervalIntegral.integral_sub (iHi _ _ _ _ _ hf) (iHi _ _ _ _ _ hg)]
  ring
lemma missMono {R S B : Box} (h : Dom R S B) {f g : Box → ℝ} (hf : Reg f) (hg : Reg g)
    (hle : ∀ C, Dom R S C → f C ≤ g C) : missOperator R f B ≤ missOperator R g B := by
  unfold missOperator
  apply Finset.sum_le_sum
  intro a _
  apply div_le_div_of_nonneg_right _ (by have := wide h.1 a; positivity)
  exact add_le_add
    (intervalIntegral.integral_mono_on (h.1 a).1 (iLo _ _ _ _ _ hf) (iLo _ _ _ _ _ hg) (fun _ hx => hle _ (stayLo h a hx)))
    (intervalIntegral.integral_mono_on (h.1 a).2.2 (iHi _ _ _ _ _ hf) (iHi _ _ _ _ _ hg) (fun _ hx => hle _ (stayHi h a hx)))
lemma missCongr {R S B : Box} (h : Dom R S B) {f g : Box → ℝ}
    (he : ∀ C, Dom R S C → f C = g C) : missOperator R f B = missOperator R g B := by
  unfold missOperator
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  · exact intervalIntegral.integral_congr_Ioo_of_le (h.1 a).1 (fun _ hx => he _ (stayLo h a ⟨hx.1.le, hx.2.le⟩))
  · exact intervalIntegral.integral_congr_Ioo_of_le (h.1 a).2.2 (fun _ hx => he _ (stayHi h a ⟨hx.1.le, hx.2.le⟩))
lemma missConst {R B : Box} (h : Good R B) (z : ℝ) :
    missOperator R (fun _ => z) B = z * (1 - (hitWeight R 0 B + hitWeight R 1 B)) := by
  simp only [missOperator, intervalIntegral.integral_const, smul_eq_mul, Fin.sum_univ_two, hitWeight]
  have h₀ := (wide h 0).ne'
  have h₁ := (wide h 1).ne'
  field_simp
  unfold width
  ring

noncomputable def pairP (R : Box) (n : ℕ) (B : Box) : ℝ :=
  finiteHitProbability R B 0 n + finiteHitProbability R B 1 n
noncomputable def partP (R : Box) (n : ℕ) (B : Box) : ℝ := ∑ j ∈ Finset.range n, pairP R j B

@[simp] lemma part_zero (R : Box) : partP R 0 = fun _ => 0 := by funext B; simp [partP]
lemma part_succ (R : Box) (n : ℕ) (B : Box) : partP R (n+1) B = partP R n B + pairP R n B := Finset.sum_range_succ _ _
lemma regPair (R : Box) (n : ℕ) : Reg (pairP R n) := (regOp (regFp R 0 n) (regFp R 1 n)).1
lemma regPart (R : Box) (n : ℕ) : Reg (partP R n) := by
  induction n with
  | zero => rw [part_zero]; exact regC 0
  | succ n ih => rw [funext (part_succ R n)]; exact (regOp ih (regPair R n)).1

lemma partRec {R B : Box} (h : Good R B) (n : ℕ) :
    partP R (n+1) B = hitWeight R 0 B + hitWeight R 1 B + missOperator R (partP R n) B := by
  induction n with
  | zero => simp [part_succ, pairP, zero_rec R B h, missConst h]
  | succ n ih =>
    rw [part_succ R (n+1), ih, funext (part_succ R n), missAdd _ _ (regPart R n) (regPair R n)]
    have hg : pairP R (n+1) B = missOperator R (pairP R n) B := by
      unfold pairP
      rw [succ_rec R B h, succ_rec R B h, missAdd _ _ (regFp R 0 n) (regFp R 1 n)]
    rw [hg]
    ring

lemma hit_nonneg {R B : Box} (h : Good R B) (a : Fin 2) : 0 ≤ hitWeight R a B :=
  div_nonneg (sub_nonneg.mpr (h a).2.1.le) (mul_nonneg (by norm_num) (wide h a).le)
lemma hit_le_half {R B : Box} (h : Good R B) (a : Fin 2) : hitWeight R a B ≤ 1 / 2 := by
  unfold hitWeight
  apply (div_le_iff₀ (mul_pos (by norm_num) (wide h a))).2
  unfold width
  linarith [(h a).1, (h a).2.2]
lemma hit_ge {R S B : Box} (h : Dom R S B) (a : Fin 2) : hitWeight R a S ≤ hitWeight R a B := by
  unfold hitWeight
  apply div_le_div_of_nonneg_left (sub_nonneg.mpr (h.1 a).2.1.le) (mul_pos (by norm_num) (wide h.1 a))
  unfold width
  linarith [(h.2 a).1, (h.2 a).2]

lemma partBound {R S : Box} (h : Good R S) (n : ℕ) (B : Box) (hB : Dom R S B) :
    0 ≤ 1 - partP R n B ∧ 1 - partP R n B ≤ (1 - hitWeight R 0 S)^n := by
  induction n generalizing B with
  | zero => simp
  | succ n ih =>
    let q := 1 - hitWeight R 0 S
    let f := fun C => 1 - partP R n C
    have hf : Reg f := (regOp (regC 1) (regPart R n)).2
    have he : 1 - partP R (n+1) B = missOperator R f B := by
      rw [partRec hB.1 n, missSub _ _ (regC 1) (regPart R n), missConst hB.1]
      ring
    rw [he]
    constructor
    · have hm := missMono hB (regC 0) hf (fun C hC => (ih C hC).1)
      simpa [missConst hB.1] using hm
    · have hm := missMono hB hf (regC (q^n)) (fun C hC => (ih C hC).2)
      rw [missConst hB.1] at hm
      refine hm.trans ?_
      rw [pow_succ]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by dsimp [q]; linarith [hit_le_half h 0]) _)
      linarith [hit_ge hB 0, hit_nonneg hB.1 1]

lemma iter_eq {R S : Box} (i : Fin 2) (n : ℕ) (B : Box) (hB : Dom R S B) :
    Nat.iterate (missOperator R) n (hitWeight R i) B = finiteHitProbability R B i n := by
  induction n generalizing B with
  | zero => exact (zero_rec R B hB.1 i).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', succ_rec R B hB.1 i n]
    exact missCongr hB (fun C hC => ih C hC)

lemma finish (R S : Box) (h : Good R S) :
    (∀ i : Fin 2, HasSum (fun n : ℕ => Nat.iterate (missOperator R) n (hitWeight R i) S) (cutProbability R S i)) ∧
      cutProbability R S 0 = 1 - cutProbability R S 1 := by
  have hS : Dom R S S := ⟨h, fun _ => ⟨le_rfl, le_rfl⟩⟩
  have hb (n : ℕ) := partBound h n S hS
  have hsum (i : Fin 2) : HasSum (fun n => finiteHitProbability R S i n) (cutProbability R S i) := by
    apply Summable.hasSum
    refine summable_of_sum_range_le (fp_nonneg R S i) (c := 1) (fun n => ?_)
    have he : ∑ j ∈ Finset.range n, finiteHitProbability R S i j ≤ partP R n S := by
      apply Finset.sum_le_sum
      intro j _
      rcases two_cases i with hi | hi <;> subst i <;> simp [pairP, fp_nonneg]
    exact he.trans (sub_nonneg.mp (hb n).1)
  refine ⟨fun i => ?_, ?_⟩
  · simpa only [iter_eq i _ S hS] using hsum i
  · have h₁ : Tendsto (fun n => partP R n S) atTop (𝓝 (cutProbability R S 0 + cutProbability R S 1)) :=
      (HasSum.add (hsum 0) (hsum 1)).tendsto_sum_nat
    have hp : 0 < hitWeight R 0 S := div_pos (sub_pos.mpr (h 0).2.1) (mul_pos (by norm_num) (wide h 0))
    have hq : Tendsto (fun n : ℕ => (1 - hitWeight R 0 S)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hit_le_half h 0]) (by linarith)
    have hr : Tendsto (fun n => 1 - partP R n S) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq (fun n => (hb n).1) (fun n => (hb n).2)
    have he := tendsto_nhds_unique (tendsto_const_nhds.sub h₁ : Tendsto _ atTop (𝓝 (1 - (cutProbability R S 0 + cutProbability R S 1)))) hr
    linarith

end RectProof

theorem OMA.solution : type_of% @OMA.S_mo_368097.main := by
  intro R S h _
  exact RectProof.finish R S h
