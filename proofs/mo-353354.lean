import OMAStatements.S_mo_353354
open Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators
namespace OMA.GaussianAux

def Mom {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) := ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p μ
lemma Mom.int {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (h : Mom μ f) : Integrable f μ :=
  memLp_one_iff_integrable.mp (h 1 (by simp))
lemma Mom.const {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] (c : ℝ) : Mom μ (fun _ => c) := fun _ _ => memLp_const c
lemma Mom.add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (h : Mom μ f) (h' : Mom μ g) :
    Mom μ (fun x => f x + g x) := fun p hp => (h p hp).add (h' p hp)
lemma Mom.sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (h : Mom μ f) (h' : Mom μ g) :
    Mom μ (fun x => f x - g x) := fun p hp => (h p hp).sub (h' p hp)
lemma Mom.mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (h : Mom μ f) (h' : Mom μ g) :
    Mom μ (fun x => f x * g x) := by
  intro p hp
  let q := 2 * p
  have hq : q ≠ ∞ := ENNReal.mul_ne_top (by simp) hp
  have : ENNReal.HolderTriple q q p := by
    constructor
    simp [q, ENNReal.mul_inv, ← add_mul]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
  exact (h' q hq).mul (h q hq)
lemma Mom.pow {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (h : Mom μ f) (k : ℕ) : Mom μ (fun x => f x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using Mom.const (μ := μ) 1
  | succ k ih => simpa only [pow_succ] using ih.mul h
lemma Mom.sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : ι → α → ℝ}
    (s : Finset ι) (h : ∀ i ∈ s, Mom μ (f i)) : Mom μ (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Mom.const (μ := μ) 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))
lemma Mom.prod {ι α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : ι → α → ℝ}
    (s : Finset ι) (h : ∀ i ∈ s, Mom μ (f i)) : Mom μ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using Mom.const (μ := μ) 1
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
lemma Mom.comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {f : β → ℝ} {t : α → β} (h : Mom ν f) (ht : MeasurePreserving t μ ν) : Mom μ (f ∘ t) :=
  fun p hp => (h p hp).comp_measurePreserving ht

noncomputable def gp {ι : Type*} [Fintype ι] (a : ι → ℝ) : Measure (ι → ℝ) := Measure.pi fun i => gaussianReal (a i) 1
instance {ι : Type*} [Fintype ι] (a : ι → ℝ) : IsProbabilityMeasure (gp a) := by unfold gp; infer_instance
noncomputable def rows {ι : Type*} [Fintype ι] (m : ℕ) (a : ι → ℝ) : Measure (Fin m → ι → ℝ) := Measure.pi fun _ => gp a
instance {ι : Type*} [Fintype ι] (m : ℕ) (a : ι → ℝ) : IsProbabilityMeasure (rows m a) := by unfold rows; infer_instance
noncomputable def lin {ι : Type*} [Fintype ι] (w x : ι → ℝ) : ℝ := ∑ i, w i * x i
noncomputable def ss {ι : Type*} [Fintype ι] (w : ι → ℝ) : ℝ := ∑ i, w i ^ 2
noncomputable def pilot {d m : ℕ} (γ : ℝ) (x : Fin m → Fin d → ℝ) (i : Fin d) : ℝ := ∑ j, ((m : ℝ) * γ)⁻¹ * x j i
noncomputable def rowtest {d : ℕ} (w y : Fin d → ℝ) : ℝ := (lin w y)^2 - ss w
noncomputable def tail {d m : ℕ} (w : Fin d → ℝ) (y : Fin m → Fin d → ℝ) : ℝ := (m : ℝ)⁻¹ * ∑ j, rowtest w (y j)
noncomputable def stat {d m : ℕ} (γ : ℝ) (x : (Fin m → Fin d → ℝ) × (Fin m → Fin d → ℝ)) : ℝ := tail (pilot γ x.1) x.2
noncomputable def sgn {d : ℕ} (z : Fin d → Bool) (i : Fin d) : ℝ := if z i then 1 else -1
noncomputable def shift {d : ℕ} (γ : ℝ) (z : Fin d → Bool) (i : Fin d) : ℝ := γ * sgn z i
noncomputable def p {d : ℕ} (a x : Fin d → ℝ) : ℝ := 1 + lin a x
noncomputable def P {d n : ℕ} (a : Fin d → ℝ) (x : Fin n → Fin d → ℝ) : ℝ := ∏ j, p a (x j)
@[simp] lemma sgn_sq {d : ℕ} (z : Fin d → Bool) (i : Fin d) : (sgn z i)^2 = 1 := by unfold sgn; split <;> norm_num
@[simp] lemma ss_shift {d : ℕ} (γ : ℝ) (z : Fin d → Bool) : ss (shift γ z) = γ^2 * d := by simp [ss, shift, mul_pow, nsmul_eq_mul, mul_comm]
lemma ss_nonneg {ι : Type*} [Fintype ι] (w : ι → ℝ) : 0 ≤ ss w := by unfold ss; positivity
lemma lin_sq_le {ι : Type*} [Fintype ι] (w a : ι → ℝ) : lin w a ^ 2 ≤ ss w * ss a := sum_mul_sq_le_sq_mul_sq univ w a

lemma Mom.coord {ι : Type*} [Fintype ι] (a : ι → ℝ) (i : ι) : Mom (gp a) (fun x => x i) :=
  (show Mom (gaussianReal (a i) 1) id from fun p hp => memLp_id_gaussianReal' p hp).comp (measurePreserving_eval _ i)
lemma Mom.coord2 {d m : ℕ} (a : Fin d → ℝ) (j : Fin m) (i : Fin d) : Mom (rows m a) (fun x => x j i) :=
  (Mom.coord a i).comp (measurePreserving_eval _ j)
lemma Mom.lin {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α} [IsFiniteMeasure μ]
    {f g : α → ι → ℝ} (hf : ∀ i, Mom μ (fun x => f x i)) (hg : ∀ i, Mom μ (fun x => g x i)) :
    Mom μ (fun x => lin (f x) (g x)) := Mom.sum univ fun i _ => (hf i).mul (hg i)
lemma Mom.ss {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ι → ℝ} (hf : ∀ i, Mom μ (fun x => f x i)) : Mom μ (fun x => ss (f x)) := Mom.sum univ fun i _ => (hf i).pow 2
lemma Mom.pilot {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {d m : ℕ}
    (γ : ℝ) {x : α → Fin m → Fin d → ℝ} (hx : ∀ j i, Mom μ (fun v => x v j i)) (i : Fin d) :
    Mom μ (fun v => pilot γ (x v) i) := Mom.sum univ fun j _ => (Mom.const _).mul (hx j i)
lemma Mom.rowtest {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {d : ℕ}
    {w y : α → Fin d → ℝ} (hw : ∀ i, Mom μ (fun x => w x i)) (hy : ∀ i, Mom μ (fun x => y x i)) :
    Mom μ (fun x => rowtest (w x) (y x)) := ((Mom.lin hw hy).pow 2).sub (Mom.ss hw)
lemma Mom.tail {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {d m : ℕ}
    {w : α → Fin d → ℝ} {y : α → Fin m → Fin d → ℝ} (hw : ∀ i, Mom μ (fun x => w x i))
    (hy : ∀ j i, Mom μ (fun x => y x j i)) : Mom μ (fun x => tail (w x) (y x)) :=
  (Mom.const _).mul (Mom.sum univ fun j _ => Mom.rowtest hw (hy j))
lemma Mom.stat {d m : ℕ} (γ : ℝ) (a : Fin d → ℝ) : Mom ((rows m a).prod (rows m a)) (stat γ) := by
  apply Mom.tail
  · apply Mom.pilot
    intro j i
    exact (Mom.coord2 a j i).comp measurePreserving_fst
  · intro j i
    exact (Mom.coord2 a j i).comp measurePreserving_snd
lemma Mom.P {d m : ℕ} (a b : Fin d → ℝ) : Mom (rows m b) (P a) :=
  Mom.prod univ fun j _ => (Mom.const _).add (Mom.lin (f := fun _ => a) (fun i => Mom.const (a i)) (Mom.coord2 b j))

lemma law_lin {ι : Type*} [Fintype ι] (w a : ι → ℝ) : HasLaw (lin w) (gaussianReal (lin w a) (Real.toNNReal (ss w))) (gp a) := by
  have hl (i : ι) : HasLaw (fun x : ι → ℝ => x i) (gaussianReal (a i) 1) (gp a) := (measurePreserving_eval (fun i => gaussianReal (a i) 1) i).hasLaw
  have hi : iIndepFun (fun i (x : ι → ℝ) => x i) (gp a) := iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hg := hi.hasGaussianLaw (fun i => (hl i).hasGaussianLaw)
  let L : (ι → ℝ) →L[ℝ] ℝ := ∑ i, w i • ContinuousLinearMap.proj i
  have heq : (fun x => L x) = lin w := by ext x; simp [L, lin]
  have hg' : HasGaussianLaw (lin w) (gp a) := by rw [← heq]; exact hg.map_of_measurable L (by fun_prop)
  have hm (i : ι) : MemLp (fun t : ℝ => w i * t) 2 (gaussianReal (a i) 1) := (memLp_id_gaussianReal' 2 (by simp)).const_mul _
  have hmean : (∫ x, lin w x ∂gp a) = lin w a := by
    unfold lin
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, (hl _).integral_eq, integral_id_gaussianReal]
    · exact fun i _ => ((hm i).comp_measurePreserving (measurePreserving_eval _ i)).integrable (by norm_num)
  have hv : variance (lin w) (gp a) = ss w := by
    have hv' := variance_sum_pi (μ := fun i => gaussianReal (a i) 1) hm
    have he (i : ι) : variance (fun t : ℝ => w i * t) (gaussianReal (a i) 1) = w i ^ 2 := by
      rw [variance_const_mul (w i) (fun t : ℝ => t)]; simp
    have he' : (∑ i : ι, fun x : ι → ℝ => w i * x i) = lin w := by ext x; simp [Finset.sum_apply, lin]
    rw [he'] at hv'
    simpa only [he, ss, gp] using hv'
  exact ⟨hg'.aemeasurable, by rw [hg'.map_eq_gaussianReal, hmean, hv]⟩
lemma law_pilot {d m : ℕ} (γ : ℝ) (z : Fin d → Bool) (hm : 0 < m) (hγ : 0 < γ) (i : Fin d) :
    HasLaw (fun x : Fin m → Fin d → ℝ => pilot γ x i)
      (gaussianReal (sgn z i) (Real.toNNReal ((m : ℝ) * ((m : ℝ) * γ)⁻¹ ^ 2))) (rows m (shift γ z)) := by
  have hp : MeasurePreserving (fun x : Fin m → Fin d → ℝ => fun j => x j i)
      (rows m (shift γ z)) (gp (fun _ : Fin m => shift γ z i)) :=
    measurePreserving_pi (f := fun _ (y : Fin d → ℝ) => y i) _ _ (fun _ => measurePreserving_eval _ _)
  have h := (law_lin (fun _ => ((m : ℝ) * γ)⁻¹) (fun _ => shift γ z i)).comp hp.hasLaw
  have hn : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hx : lin (fun _ : Fin m => ((m : ℝ) * γ)⁻¹) (fun _ => shift γ z i) = sgn z i := by
    simp only [lin, shift, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hx] at h
  simpa only [ss, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Function.comp_def, lin, pilot] using h
lemma mom2_gaussian (a : ℝ) (v : ℝ≥0) : (∫ x, x^2 ∂gaussianReal a v) = a^2 + v := by
  have h := variance_eq_sub (memLp_id_gaussianReal' (μ := a) (v := v) 2 (by simp))
  simp only [variance_id_gaussianReal, id_eq, Pi.pow_apply, integral_id_gaussianReal] at h
  linarith
noncomputable def C4 : ℝ := 8 * ((∫ x, x^4 ∂gaussianReal 0 1) + 1)
lemma C4_ge : 8 ≤ C4 := by
  unfold C4
  have h : 0 ≤ ∫ x, x^4 ∂gaussianReal 0 1 := integral_nonneg fun _ => by positivity
  linarith
lemma mom4_gaussian (a r : ℝ) (v : ℝ≥0) (ha : a^2 ≤ r) (hb : (v : ℝ) ≤ r) : (∫ x, x^4 ∂gaussianReal a v) ≤ C4 * r^2 := by
  let s := Real.sqrt (v : ℝ)
  have hs : s^2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
  have h1 : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := HasLaw.id
  have h2 := gaussianReal_add_const (gaussianReal_const_mul h1 s) a
  norm_num at h2
  have hh : HasLaw (fun x : ℝ => s*x+a) (gaussianReal a v) (gaussianReal 0 1) := by
    convert h2 using 2
    exact NNReal.eq hs.symm
  rw [← hh.map_eq, integral_map hh.aemeasurable (by fun_prop)]
  have hg {a : ℝ} {v : ℝ≥0} : Mom (gaussianReal a v) id := fun p hp => memLp_id_gaussianReal' p hp
  have h4 : Integrable (fun x : ℝ => x^4) (gaussianReal 0 1) := (hg.pow 4).int
  have h4a : Integrable (fun x : ℝ => (s*x+a)^4) (gaussianReal 0 1) := ((((Mom.const s).mul hg).add (Mom.const a)).pow 4).int
  have he : (∫ x : ℝ, 8 * r^2 * (x^4 + 1) ∂gaussianReal 0 1) = C4 * r^2 := by
    rw [integral_const_mul, integral_add h4 (integrable_const _)]
    simp [C4]
    ring
  rw [← he]
  apply integral_mono h4a ((h4.add (integrable_const _)).const_mul _)
  intro x
  change (s*x+a)^4 ≤ 8*r^2*(x^4+1)
  have hle : (s*x+a)^4 ≤ 8 * ((s*x)^4 + a^4) := by
    nlinarith [sq_nonneg ((s*x)^2-a^2), mul_nonneg (sq_nonneg (s*x-a)) (show 0 ≤ 2*((s*x)^2+a^2)+(s*x+a)^2 by positivity)]
  refine hle.trans ?_
  have hr : 0 ≤ r := (sq_nonneg a).trans ha
  have hh1 : s^4 ≤ r^2 := by rw [show s^4 = (s^2)^2 by ring, hs]; gcongr
  have hh2 : a^4 ≤ r^2 := by rw [show a^4 = (a^2)^2 by ring]; gcongr
  rw [mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_right hh1 (show 0 ≤ x^4 by positivity), hh2]
lemma row_mean {d : ℕ} (w a : Fin d → ℝ) : (∫ x, rowtest w x ∂gp a) = lin w a ^ 2 := by
  have h := Mom.lin (μ := gp a) (f := fun _ => w) (fun i => Mom.const (w i)) (Mom.coord a)
  have hi := (law_lin w a).integral_comp (f := fun t => t^2) (by fun_prop)
  change (∫ x, (lin w x)^2 ∂gp a) = _ at hi
  unfold rowtest
  rw [integral_sub (h.pow 2).int (integrable_const _), hi, mom2_gaussian]
  simp [Real.coe_toNNReal _ (ss_nonneg w)]
noncomputable def C : ℝ := 2*(C4+1)
lemma C_pos : 0 < C := by unfold C; linarith [C4_ge]
lemma row_sq {d : ℕ} (w a : Fin d → ℝ) (hlin : lin w a ^ 2 ≤ ss w) : (∫ x, rowtest w x ^ 2 ∂gp a) ≤ C * ss w^2 := by
  have h := Mom.lin (μ := gp a) (f := fun _ => w) (fun i => Mom.const (w i)) (Mom.coord a)
  have ht := Mom.rowtest (μ := gp a) (w := fun _ => w) (fun i => Mom.const (w i)) (Mom.coord a)
  have hi := (law_lin w a).integral_comp (f := fun t => t^4) (by fun_prop)
  change (∫ x, (lin w x)^4 ∂gp a) = _ at hi
  have h4 : (∫ x, (lin w x)^4 ∂gp a) ≤ C4 * ss w ^ 2 := by
    rw [hi]
    apply mom4_gaussian _ _ _ hlin
    rw [Real.coe_toNNReal _ (ss_nonneg _)]
  have h' : (∫ x, rowtest w x ^ 2 ∂gp a) ≤ ∫ x, 2*((lin w x)^4+ss w^2) ∂gp a := by
    apply integral_mono (ht.pow 2).int (((h.pow 4).add (Mom.const _)).int.const_mul _)
    intro x
    change ((lin w x)^2 - ss w)^2 ≤ 2*((lin w x)^4+ss w^2)
    nlinarith [sq_nonneg ((lin w x)^2+ss w)]
  rw [integral_const_mul, integral_add (h.pow 4).int (integrable_const _)] at h'
  simp at h'
  unfold C
  linarith only [h', h4, show 2*(C4+1)*ss w^2 = 2*(C4*ss w^2 + ss w^2) by ring]
lemma expectation_average {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    (m : ℕ) (hm : 0 < m) (f : α → ℝ) (hf : MemLp f 2 ν) :
    (∫ x : Fin m → α, (m : ℝ)⁻¹ * ∑ j, f (x j) ∂Measure.pi (fun _ => ν)) = ∫ x, f x ∂ν := by
  have hh (j : Fin m) : MeasurePreserving (fun x : Fin m → α => x j) (Measure.pi fun _ => ν) ν := measurePreserving_eval _ _
  rw [integral_const_mul, integral_finsetSum]
  · have h (j : Fin m) : (∫ x : Fin m → α, f (x j) ∂Measure.pi (fun _ => ν)) = ∫ x, f x ∂ν :=
      (hh j).hasLaw.integral_comp (f := f) hf.aestronglyMeasurable
    simp_rw [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
  · exact fun j _ => (hf.comp_measurePreserving (hh j)).integrable (by norm_num)
lemma variance_average {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    (m : ℕ) (hm : 0 < m) (f : α → ℝ) (hf : MemLp f 2 ν) :
    variance (fun x : Fin m → α => (m : ℝ)⁻¹ * ∑ j, f (x j)) (Measure.pi fun _ => ν) = variance f ν / (m : ℝ) := by
  have hv := variance_sum_pi (μ := fun _ : Fin m => ν) (X := fun _ => f) (fun _ => hf)
  have he : (∑ i : Fin m, fun ω : Fin m → α => f (ω i)) = fun x => ∑ i, f (x i) := by ext x; simp [Finset.sum_apply]
  rw [he] at hv
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hv
  rw [variance_const_mul (m : ℝ)⁻¹ (fun x : Fin m → α => ∑ j, f (x j)), hv]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
lemma tail_mean {d m : ℕ} (a w : Fin d → ℝ) (hm : 0 < m) : (∫ x, tail w x ∂rows m a) = lin w a ^ 2 := by
  have ht := Mom.rowtest (μ := gp a) (w := fun _ => w) (fun i => Mom.const (w i)) (Mom.coord a)
  exact (expectation_average m hm _ (ht 2 (by simp))).trans (row_mean _ _)
lemma tail_sq {d m : ℕ} (a w : Fin d → ℝ) (hm : 0 < m) (ha : ss a ≤ 1) :
    (∫ x, tail w x ^ 2 ∂rows m a) ≤ (C / (m : ℝ) + ss a ^ 2)*ss w ^ 2 := by
  have ht := Mom.rowtest (μ := gp a) (w := fun _ => w) (fun i => Mom.const (w i)) (Mom.coord a)
  have h2 := Mom.tail (μ := rows m a) (w := fun _ => w) (fun i => Mom.const (w i)) (Mom.coord2 a) 2 (by simp)
  have hv : variance (tail w) (rows m a) = variance (rowtest w) (gp a) / (m : ℝ) := variance_average m hm _ (ht 2 (by simp))
  have hl := lin_sq_le w a
  have hm1 := mul_le_mul_of_nonneg_left ha (ss_nonneg w)
  have hmv := (variance_le_expectation_sq (ht.int.aestronglyMeasurable)).trans (row_sq w a (by linarith))
  have he := variance_eq_sub h2
  simp only [Pi.pow_apply] at he
  rw [hv, tail_mean _ _ hm] at he
  have hpow : (lin w a ^ 2)^2 ≤ (ss w * ss a)^2 := by gcongr
  have hh := div_le_div_of_nonneg_right hmv (show 0 ≤ (m : ℝ) by positivity)
  linarith only [he, hpow, hh, show (C / (m : ℝ) + ss a ^ 2)*ss w ^ 2 = C * ss w ^ 2 / (m : ℝ) + (ss w * ss a)^2 by ring]
lemma stat_mean {d m : ℕ} (γ : ℝ) (z : Fin d → Bool) (hm : 0 < m) (hγ : 0 < γ) :
    γ^2 * (d : ℝ)^2 ≤ ∫ x, stat γ x ∂(rows m (shift γ z)).prod (rows m (shift γ z)) := by
  let a := shift γ z
  have hp := law_pilot γ z hm hγ
  have hP := Mom.pilot (μ := rows m a) γ (Mom.coord2 a)
  have hL := Mom.lin (μ := rows m a) (g := fun _ => a) hP (fun i => Mom.const (a i))
  rw [integral_prod _ (Mom.stat γ a).int]
  simp_rw [stat, tail_mean _ _ hm]
  have hi : (∫ x, lin (pilot γ x) a ∂rows m a) = γ * d := by
    unfold lin
    rw [integral_finsetSum]
    · have hh (i : Fin d) : (∫ x, pilot γ x i * a i ∂rows m a) = γ := by
        rw [integral_mul_const, (hp i).integral_eq, integral_id_gaussianReal]
        change sgn z i * (γ * sgn z i) = γ
        rw [mul_left_comm, ← pow_two, sgn_sq, mul_one]
      simp [hh, nsmul_eq_mul, mul_comm]
    · exact fun i _ => ((hP i).int).mul_const _
  have hh := variance_nonneg (fun x => lin (pilot γ x) a) (rows m a)
  rw [variance_eq_sub (hL 2 (by simp)), hi] at hh
  simpa [a, Pi.pow_apply, mul_pow] using sub_nonneg.mp hh
lemma sum_fourth {d : ℕ} (w : Fin d → ℝ) : (∑ i, w i ^ 2)^2 ≤ (d : ℝ)*∑ i, w i^4 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i : Fin d => w i ^ 2) (fun _ => (1:ℝ))
  calc
    _ ≤ (∑ i, (w i ^ 2)^2) * (d:ℝ) := by simpa [nsmul_eq_mul] using h
    _ = _ := by
      rw [mul_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      ring
lemma stat_second {d m : ℕ} (γ : ℝ) (z : Fin d → Bool) (hm : 0 < m) (hγ : 0 < γ)
    (ha : γ^2 * d ≤ 1) (hb : (m : ℝ) * ((m : ℝ)*γ)⁻¹^2 ≤ 1) :
    (∫ x, stat γ x ^ 2 ∂(rows m (shift γ z)).prod (rows m (shift γ z))) ≤
      (C / (m : ℝ) + (γ^2 * (d:ℝ))^2) * (C4 * (d : ℝ)^2) := by
  let a := shift γ z
  have h := ((Mom.stat (m := m) γ a).pow 2).int
  have hp := law_pilot γ z hm hγ
  have hP := Mom.pilot (μ := rows m a) γ (Mom.coord2 a)
  have hs := ((Mom.ss hP).pow 2).int
  have hp4 (i : Fin d) : (∫ x, (pilot γ x i)^4 ∂rows m a) ≤ C4 := by
    have hi := (hp i).integral_comp (f := fun t => t^4) (by fun_prop)
    change (∫ x, (pilot γ x i)^4 ∂rows m a) = _ at hi
    rw [hi]
    simpa using (mom4_gaussian (sgn z i) 1 (Real.toNNReal ((m : ℝ)*((m : ℝ)*γ)⁻¹^2)) (by simp)
      (by rw [Real.coe_toNNReal _ (by positivity)]; exact hb))
  have hs4 : (∫ x, ss (pilot γ x)^2 ∂rows m a) ≤ C4 * (d : ℝ)^2 := by
    have hf (i : Fin d) := ((hP i).pow 4).int
    calc
      _ ≤ ∫ x, (d:ℝ) * ∑ i, (pilot γ x i)^4 ∂rows m a := by
        apply integral_mono hs ((integrable_finsetSum _ (fun i _ => hf i)).const_mul _)
        intro x
        exact sum_fourth (pilot γ x)
      _ ≤ _ := by
        rw [integral_const_mul, integral_finsetSum _ (fun i _ => hf i)]
        have hh := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin d))) => hp4 i)
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
        nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (d:ℝ) by positivity)]
  rw [integral_prod _ h]
  let A := C / (m : ℝ) + (γ^2 * (d:ℝ))^2
  have hn : 0 ≤ A := by dsimp [A]; positivity [C_pos]
  calc
    _ ≤ ∫ x, A * ss (pilot γ x)^2 ∂rows m a := by
      apply integral_mono h.integral_prod_left (hs.const_mul _)
      intro x
      simpa [stat, a, A] using tail_sq a (pilot γ x) hm (by simpa [a])
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hs4 hn

lemma tilt_pi {ι α : Type*} [Fintype ι] [MeasurableSpace α] (μ : ι → Measure α)
    [∀ i, SigmaFinite (μ i)] (f : ι → α → ℝ) (hn : ∀ i x, 0 ≤ f i x)
    (hi : ∀ i, Integrable (f i) (μ i)) (hsig : ∀ i, SigmaFinite ((μ i).withDensity (ENNReal.ofReal ∘ f i))) :
    Measure.pi (fun i => (μ i).withDensity (ENNReal.ofReal ∘ f i)) = (Measure.pi μ).withDensity (fun x => ENNReal.ofReal (∏ i, f i (x i))) := by
  classical
  apply @Measure.pi_eq ι (fun _ => α) _ _ _ hsig
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  simp_rw [withDensity_apply _ (hs _), Function.comp_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi).restrict (ae_of_all _ fun x => prod_nonneg fun i _ => hn i (x i))]
  simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _).restrict (ae_of_all _ (hn _))]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hn i))]
  congr 1
  rw [← integral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [← integral_indicator (hs _), ← integral_fintype_prod_eq_prod]
  congr 1
  funext x
  by_cases hx : x ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hx]
    apply prod_congr rfl
    intro i _
    rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_pi, Set.mem_univ, true_implies] at hx
    push Not at hx
    obtain ⟨i, hi'⟩ := hx
    symm
    apply Finset.prod_eq_zero (mem_univ i)
    exact Set.indicator_of_notMem hi' _
lemma tilt_one (a : ℝ) : gaussianReal a 1 = (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (Real.exp (a * x - a^2/2))) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero, ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, sub_zero, mul_assoc, ← Real.exp_add]
  congr 2
  push_cast
  ring
noncomputable def expo {ι : Type*} [Fintype ι] (a x : ι → ℝ) : ℝ := Real.exp (∑ i, (a i * x i - a i^2/2))
lemma tilt_vec {ι : Type*} [Fintype ι] (a : ι → ℝ) : gp a = (gp 0).withDensity (ENNReal.ofReal ∘ expo a) := by
  let f (i : ι) (x : ℝ) := Real.exp (a i*x-a i^2/2)
  have he (i : ι) : gaussianReal (a i) 1 = (gaussianReal 0 1).withDensity (ENNReal.ofReal ∘ f i) := tilt_one _
  have hs (i : ι) : SigmaFinite ((gaussianReal 0 1).withDensity (ENNReal.ofReal ∘ f i)) := by rw [← he]; infer_instance
  have hi (i : ι) : Integrable (f i) (gaussianReal 0 1) := by
    simpa only [f, Real.exp_sub, div_eq_mul_inv] using
      (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (a i)).mul_const ((Real.exp (a i ^ 2 * (2:ℝ)⁻¹))⁻¹)
  unfold gp
  simp_rw [he, Pi.zero_apply]
  rw [tilt_pi (μ := fun _ => gaussianReal 0 1) f (fun _ _ => by positivity) hi hs]
  congr 1
  funext x
  change ENNReal.ofReal (∏ i, f i (x i)) = ENNReal.ofReal (Real.exp (∑ i, (a i * x i - a i^2/2)))
  rw [Real.exp_sum]
lemma tilt_rows {ι : Type*} [Fintype ι] (m : ℕ) (a : ι → ℝ) :
    rows m a = (rows m 0).withDensity (fun x => ENNReal.ofReal (∏ j, expo a (x j))) := by
  have he := tilt_vec a
  have hsig (j : Fin m) : SigmaFinite ((gp 0).withDensity (ENNReal.ofReal ∘ expo a)) := by rw [← he]; infer_instance
  have hi : Integrable (fun _ : ι → ℝ => (1:ℝ)) (gp a) := integrable_const _
  rw [he] at hi
  have hu := (integrable_withDensity_iff_integrable_smul' (μ := gp 0)
      (f := ENNReal.ofReal ∘ expo a) (by unfold expo; fun_prop) (ae_of_all _ fun _ => by simp)).mp hi
  have hn (x : ι → ℝ) : 0 ≤ expo a x := by unfold expo; positivity
  have hf : Integrable (expo a) (gp 0) := by
    simpa only [Function.comp_apply, smul_eq_mul, ENNReal.toReal_ofReal (hn _), mul_one] using hu
  unfold rows
  simp_rw [he]
  exact tilt_pi (μ := fun _ : Fin m => gp 0) (fun _ => expo a) (fun _ _ => by unfold expo; positivity) (fun _ => hf) hsig

noncomputable def split {α : Type*} [MeasurableSpace α] (m : ℕ) : ((Fin m → α) × (Fin m → α)) ≃ᵐ (Fin (m+m) → α) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin m => α)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (m+m) => α) finSumFinEquiv)
@[simp] lemma split_left {α : Type*} [MeasurableSpace α] (m : ℕ) (x : (Fin m → α) × (Fin m → α)) (j : Fin m) :
    split m x (Fin.castAdd m j) = x.1 j := by
  simp only [split, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft]
  rw [← finSumFinEquiv_apply_left, Equiv.piCongrLeft_apply_apply]
  rfl
@[simp] lemma split_right {α : Type*} [MeasurableSpace α] (m : ℕ) (x : (Fin m → α) × (Fin m → α)) (j : Fin m) :
    split m x (Fin.natAdd m j) = x.2 j := by
  simp only [split, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft]
  rw [← finSumFinEquiv_apply_right, Equiv.piCongrLeft_apply_apply]
  rfl
lemma split_mp {d : ℕ} (a : Fin d → ℝ) (m : ℕ) : MeasurePreserving (split m) ((rows m a).prod (rows m a)) (rows (m+m) a) :=
  (measurePreserving_piCongrLeft (fun _ : Fin (m+m) => gp a) finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin m => gp a))
noncomputable def test {d m : ℕ} (γ : ℝ) (x : Fin (m+m) → Fin d → ℝ) : ℝ := stat γ ((split m).symm x)
lemma Mom.test {d m : ℕ} (a : Fin d → ℝ) (γ : ℝ) : Mom (rows (m+m) a) (test γ) :=
  (Mom.stat γ a).comp (MeasurePreserving.symm (split m) (split_mp a m))
lemma gp_neg {d : ℕ} : MeasurePreserving (fun x : Fin d → ℝ => -x) (gp 0) (gp 0) := by
  have hn : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) := ⟨by fun_prop, by rw [gaussianReal_map_neg, neg_zero]⟩
  exact measurePreserving_pi (f := fun _ (x : ℝ) => -x) _ _ (fun _ => hn)
lemma P_mean {d n : ℕ} (a : Fin d → ℝ) : (∫ x : Fin n → Fin d → ℝ, P a x ∂rows n 0) = 1 := by
  have h := Mom.lin (μ := gp 0) (f := fun _ => a) (fun i => Mom.const (a i)) (Mom.coord 0)
  have hl := (law_lin a 0).integral_eq
  simp [lin] at hl
  have hp : (∫ x, p a x ∂gp 0) = 1 := by
    unfold p
    rw [integral_add (integrable_const _) h.int]
    simp [lin, hl]
  unfold P rows
  rw [integral_fintype_prod_eq_prod (f := fun _ => p a)]
  simp [hp]
lemma row_p_zero {d : ℕ} (a w : Fin d → ℝ) : (∫ x, p a x * rowtest w x ∂gp 0) = 0 := by
  have hi := Mom.rowtest (μ := gp 0) (w := fun _ => w) (fun i => Mom.const (w i)) (Mom.coord 0)
  have ha := Mom.lin (μ := gp 0) (f := fun _ => a) (fun i => Mom.const (a i)) (Mom.coord 0)
  have hii := (ha.mul hi).int
  have hz : (∫ x, rowtest w x ∂gp 0) = 0 := by rw [row_mean]; simp [lin]
  have hneg (b x : Fin d → ℝ) : lin b (-x) = -lin b x := by simp [lin, mul_neg, sum_neg_distrib]
  have h := gp_neg.hasLaw.integral_comp (f := fun x => lin a x * rowtest w x) hii.aestronglyMeasurable
  change (∫ x, lin a (-x) * rowtest w (-x) ∂gp 0) = _ at h
  simp only [hneg, rowtest, neg_sq, neg_mul, integral_neg] at h
  unfold p
  simp_rw [add_mul, one_mul]
  rw [integral_add hi.int hii, hz, zero_add]
  unfold rowtest
  linarith
lemma tail_p_zero {d m : ℕ} (a w : Fin d → ℝ) : (∫ x : Fin m → Fin d → ℝ, P a x * tail w x ∂rows m 0) = 0 := by
  have hz (j : Fin m) : (∫ x : Fin m → Fin d → ℝ, P a x * rowtest w (x j) ∂rows m 0) = 0 := by
    let g (i : Fin m) (t : Fin d → ℝ) := p a t * (if i = j then rowtest w t else 1)
    have h (x : Fin m → Fin d → ℝ) : P a x * rowtest w (x j) = ∏ i, g i (x i) := by
      simp only [P, g, prod_mul_distrib, prod_ite_eq', if_pos (mem_univ j)]
    simp_rw [h]
    unfold rows
    rw [integral_fintype_prod_eq_prod (f := g)]
    apply Finset.prod_eq_zero (mem_univ j)
    simpa [g] using row_p_zero a w
  have hi (j : Fin m) := ((Mom.P a 0).mul (Mom.rowtest (w := fun _ => w) (fun i => Mom.const (w i)) (Mom.coord2 0 j))).int
  simp only [tail]
  simp_rw [mul_left_comm (P a _) ((m : ℝ)⁻¹), mul_sum]
  rw [integral_finsetSum _ (fun j _ => (hi j).const_mul _)]
  simp [integral_const_mul, hz]
lemma P_test_zero {d m : ℕ} (a : Fin d → ℝ) (γ : ℝ) :
    (∫ x : Fin (m+m) → Fin d → ℝ, P a x * test γ x ∂rows (m+m) 0) = 0 := by
  rw [← (split_mp (0 : Fin d → ℝ) m).integral_comp' (fun x => P a x * test γ x)]
  simp only [P, Fin.prod_univ_add, split_left, split_right, test, MeasurableEquiv.symm_apply_apply]
  change (∫ x, P a x.1 * P a x.2 * stat γ x ∂(rows m 0).prod (rows m 0)) = 0
  have h₁ := (Mom.P (m := m) a 0).comp (measurePreserving_fst (ν := rows m (0 : Fin d → ℝ)))
  have h₂ := (Mom.P (m := m) a 0).comp (measurePreserving_snd (μ := rows m (0 : Fin d → ℝ)))
  have hi : Integrable (fun x => P a x.1 * P a x.2 * stat γ x) ((rows m 0).prod (rows m 0)) :=
    ((h₁.mul h₂).mul (Mom.stat γ 0)).int
  rw [integral_prod _ hi]
  simp_rw [stat, mul_assoc, integral_const_mul, tail_p_zero, mul_zero]
  simp

noncomputable def q {d n : ℕ} (γ : ℝ) (z : Fin d → Bool) (x : Fin n → Fin d → ℝ) : ℝ :=
  Real.exp (-((n : ℝ) * γ^2 * (d : ℝ) / 2)) * Real.exp (∑ i, sgn z i * (γ * ∑ j, x j i))
lemma prod_expo {d n : ℕ} (γ : ℝ) (z : Fin d → Bool) (x : Fin n → Fin d → ℝ) : (∏ j, expo (shift γ z) (x j)) = q γ z x := by
  simp only [q, expo, ← Real.exp_sum, ← Real.exp_add, shift, mul_pow, sgn_sq, mul_one, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  have h : (∑ j : Fin n, ∑ i : Fin d, γ * sgn z i * x j i) = ∑ i, sgn z i * (γ * ∑ j, x j i) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum]
    ring
  rw [h]
  ring
lemma q_int {d n : ℕ} (γ : ℝ) (z : Fin d → Bool) (H : (Fin n → Fin d → ℝ) → ℝ)
    (hi : Integrable H (rows n (shift γ z))) : Integrable (fun x => q γ z x * H x) (rows n 0) ∧
      (∫ x, q γ z x * H x ∂rows n 0) = ∫ x, H x ∂rows n (shift γ z) := by
  have hd := tilt_rows n (shift γ z)
  simp_rw [prod_expo] at hd
  have hm : Measurable (fun x : Fin n → Fin d → ℝ => ENNReal.ofReal (q γ z x)) := by unfold q; fun_prop
  have ht : ∀ᵐ x ∂rows n (0 : Fin d → ℝ), ENNReal.ofReal (q γ z x) < ∞ := ae_of_all _ fun x => ENNReal.ofReal_lt_top
  have hn (x : Fin n → Fin d → ℝ) : 0 ≤ q γ z x := by unfold q; positivity
  rw [hd] at hi ⊢
  refine ⟨?_, ?_⟩
  · simpa [ENNReal.toReal_ofReal, hn] using (integrable_withDensity_iff_integrable_smul' hm ht).mp hi
  · rw [integral_withDensity_eq_integral_toReal_smul hm ht]
    simp [ENNReal.toReal_ofReal, hn]
lemma exp_cosh_avg (d : ℕ) (x : Fin d → ℝ) :
    (Finset.expect univ (fun z : Fin d → Bool => Real.exp (∑ i, sgn z i * x i))) = ∏ i, Real.cosh (x i) := by
  classical
  have h := sum_prod_piFinset (univ : Finset Bool) (fun i (b : Bool) => Real.exp ((if b then 1 else -1) * x i))
  simp only [Fintype.piFinset_univ] at h
  unfold Finset.expect
  rw [NNRat.smul_def]
  simp only [sgn, Real.exp_sum, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, NNRat.cast_inv, Nat.cast_pow, Nat.cast_ofNat]
  push_cast
  rw [h, ← inv_pow]
  have hh : ((2:ℝ)⁻¹)^d = ∏ i : Fin d, (2:ℝ)⁻¹ := by simp
  rw [hh, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [Fintype.sum_bool, Real.cosh_eq]
  simp only [Bool.false_eq_true, if_false, if_true, neg_one_mul, one_mul]
  ring
noncomputable def Mix {α β : Type*} [Fintype β] (p : β → α → ℝ) (x : α) : ℝ := Finset.expect univ fun i => p i x
lemma mix_int {α β : Type*} [Fintype β] [MeasurableSpace α] {μ : Measure α}
    (pp : β → α → ℝ) (H : α → ℝ) (hi : ∀ z, Integrable (fun x => pp z x * H x) μ) :
    Integrable (fun x => Mix pp x * H x) μ ∧ (∫ x, Mix pp x * H x ∂μ) = Finset.expect univ (fun z => ∫ x, pp z x * H x ∂μ) := by
  simp only [Mix, Finset.expect, NNRat.smul_def]
  simp_rw [mul_assoc, sum_mul]
  exact ⟨(integrable_finsetSum _ (fun i _ => hi i)).const_mul _, by rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]⟩
lemma mix_int_one {α β : Type*} [Fintype β] [Nonempty β] [MeasurableSpace α] {μ : Measure α}
    (pp : β → α → ℝ) (hi : ∀ z, Integrable (pp z) μ) (he : ∀ z, (∫ x, pp z x ∂μ) = 1) :
    Integrable (Mix pp) μ ∧ (∫ x, Mix pp x ∂μ) = 1 := by
  have hh := mix_int pp (fun _ => (1:ℝ)) (fun z => by simpa using hi z)
  simp only [mul_one, he] at hh
  rw [expect_const (by simp)] at hh
  exact hh
lemma mix_mem2 {α β : Type*} [Fintype β] [MeasurableSpace α] {μ : Measure α}
    (p : β → α → ℝ) (h : ∀ z : β, MemLp (p z) 2 μ) : MemLp (Mix p) 2 μ := by
  have he : Mix p = fun x => ((↑((↑(#(univ : Finset β)) : ℚ≥0)⁻¹)) : ℝ) * ∑ i, p i x := by
    funext x
    exact NNRat.smul_def _ _
  rw [he]
  exact (memLp_finsetSum _ (fun i _ => h i)).const_mul _
lemma mix_le {β : Type*} [Fintype β] [Nonempty β] (p : β → ℝ) (c : ℝ) (hp : ∀ z, p z ≤ c) : Finset.expect univ p ≤ c :=
  (expect_le_expect (g := fun (_ : β) => c) (fun i _ => hp i)).trans (expect_const (by simp) _).le
lemma le_mix {β : Type*} [Fintype β] [Nonempty β] (p : β → ℝ) (c : ℝ) (hp : ∀ z, c ≤ p z) : c ≤ Finset.expect univ p := by
  calc
    _ = Finset.expect univ (fun (_ : β) => c) := (expect_const (by simp) _).symm
    _ ≤ _ := expect_le_expect (fun i _ => hp i)
lemma qmix_eq {d n : ℕ} (γ : ℝ) (x : Fin n → Fin d → ℝ) : Mix (q γ) x = Real.exp (-((n : ℝ)*γ^2*d/2)) * ∏ i, Real.cosh (γ * ∑ j, x j i) := by
  rw [← exp_cosh_avg]
  simp only [Mix, q, Finset.expect, NNRat.smul_def, ← mul_sum]
  ring
lemma qmix_bound {d n : ℕ} (γ : ℝ) (x : Fin n → Fin d → ℝ) : Real.exp (-((n : ℝ)*γ^2*d/2)) ≤ Mix (q γ) x := by
  rw [qmix_eq]
  exact le_mul_of_one_le_right (Real.exp_nonneg _) (one_le_prod fun i _ => Real.one_le_cosh _)
lemma phi_bridge {d n : ℕ} (γ : ℝ) : OMA.S_mo_353354.phi γ d n =
      (∫ x : Fin n → Fin d → ℝ, (Mix (fun z => P (shift γ z)) x)^2 / Mix (q γ) x ∂rows n 0) - 1 := by
  unfold OMA.S_mo_353354.phi
  dsimp only
  rw [← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have he : Finset.expect univ (fun z : Fin d → Bool => ∏ j, (1 + γ * dotProduct (x j)
      (fun i => if z i then 1 else -1))) = Mix (fun z => P (shift γ z)) x := by
    apply expect_congr rfl
    intro z _
    apply prod_congr rfl
    intro j _
    unfold p lin shift dotProduct sgn
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [qmix_eq, Real.exp_neg, he]
  simp [div_eq_mul_inv]
  ring
lemma intR {α : Type*} [MeasurableSpace α] {μ : Measure α} (A B : α → ℝ) {c : ℝ} (hc : 0 < c)
    (hB : ∀ x, c ≤ B x) (mB : Measurable B) (hA : Integrable (fun x => A x ^ 2) μ) : Integrable (fun x => A x ^ 2 / B x) μ := by
  have hn : AEMeasurable (fun x => A x ^ 2 / B x) μ := hA.aestronglyMeasurable.aemeasurable.div mB.aemeasurable
  apply (hA.const_mul c⁻¹).mono' hn.aestronglyMeasurable
  filter_upwards with x
  have hpos := hc.trans_le (hB x)
  change ‖A x ^ 2 / B x‖ ≤ c⁻¹ * A x^2
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ A x ^ 2 / B x by positivity), mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hc (hB x)
lemma gap {α : Type*} [MeasurableSpace α] {μ : Measure α} (A B H : α → ℝ)
    (hB : ∀ x, 0 < B x) (iA : Integrable A μ) (iB : Integrable B μ)
    (iP : Integrable (fun x => A x * H x) μ) (iQ : Integrable (fun x => B x * H x) μ)
    (iQ2 : Integrable (fun x => B x * H x ^ 2) μ) (iR : Integrable (fun x => A x ^ 2 / B x) μ)
    (p0 : (∫ x, A x ∂μ) = 1) (q0 : (∫ x, B x ∂μ) = 1) (p1 : (∫ x, A x * H x ∂μ) = 0)
    {L U : ℝ} (hL : 0 ≤ L) (hU : 0 < U) (q1 : L ≤ ∫ x, B x * H x ∂μ) (q2 : (∫ x, B x * H x ^ 2 ∂μ) ≤ U) :
    L^2/U ≤ (∫ x, A x ^ 2 / B x ∂μ) - 1 := by
  let t := L/U
  have ht : 0 ≤ t := by positivity
  let R (x : α) := A x ^ 2 / B x
  let F (x : α) := 2 * A x
  let G (x : α) := (2*t)*(A x*H x)
  let J (x : α) := (2*t)*(B x*H x)
  let S (x : α) := t^2*(B x*H x^2)
  have iF : Integrable F μ := iA.const_mul _
  have iG : Integrable G μ := iP.const_mul _
  have iJ : Integrable J μ := iQ.const_mul _
  have iS : Integrable S μ := iQ2.const_mul _
  have iR' : Integrable R μ := iR
  have hk (x : α) : 0 ≤ (R - F + B + G - J + S) x := by
    have he : (A x / B x - 1 + t * H x)^2*B x = (R-F+B+G-J+S) x := by
      simp only [Pi.add_apply, Pi.sub_apply, R, F, G, J, S]
      have hb := (hB x).ne'
      field_simp
      ring
    rw [← he]
    exact mul_nonneg (sq_nonneg _) (hB x).le
  have h := integral_nonneg (μ := μ) (f := R - F + B + G - J + S) hk
  rw [integral_add' ((((iR'.sub iF).add iB).add iG).sub iJ) iS, integral_sub' (((iR'.sub iF).add iB).add iG) iJ,
    integral_add' ((iR'.sub iF).add iB) iG, integral_add' (iR'.sub iF) iB, integral_sub' iR' iF] at h
  simp only [R, F, G, J, S, integral_const_mul, p0, q0, p1] at h
  have hh1 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ 2*t by positivity)
  have hh2 := mul_le_mul_of_nonneg_left q2 (sq_nonneg t)
  have hh3 : 2*t*L - t^2*U = L^2/U := by dsimp [t]; field_simp [hU.ne']; ring
  linarith

set_option maxHeartbeats 3000000 in
lemma lower {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (γ : ℝ) (hγ : 0 < γ)
    (ha : γ^2 * d ≤ 1) (hb : (m : ℝ) * ((m : ℝ)*γ)⁻¹^2 ≤ 1) :
    (γ^2*(d:ℝ)^2)^2 / ((C/(m:ℝ)+(γ^2*(d:ℝ))^2)*(C4*(d:ℝ)^2)) ≤ OMA.S_mo_353354.phi γ d (m+m) := by
  let pp (z : Fin d → Bool) := P (n := m+m) (shift γ z)
  let qq (z : Fin d → Bool) := q (n := m+m) γ z
  let H : (Fin (m+m) → Fin d → ℝ) → ℝ := test γ
  let μ := rows (m+m) (0 : Fin d → ℝ)
  have h4 : 0 < C4 := by linarith [C4_ge]
  have iA := mix_int_one (μ := μ) pp (fun z => (Mom.P (shift γ z) 0).int) (fun z => P_mean (shift γ z))
  have iQ0 (z : Fin d → Bool) : Integrable (qq z) μ ∧ (∫ x, qq z x ∂μ) = 1 := by
    simpa [qq, μ] using q_int γ z (fun _ : Fin (m+m) → Fin d → ℝ => (1:ℝ)) (integrable_const _)
  have iB := mix_int_one qq (fun z => (iQ0 z).1) (fun z => (iQ0 z).2)
  have iP := mix_int (μ := μ) pp H (fun z => ((Mom.P (shift γ z) 0).mul (Mom.test 0 γ)).int)
  have iQ (z : Fin d → Bool) := q_int γ z H (Mom.test (shift γ z) γ).int
  have iQ2 (z : Fin d → Bool) := q_int γ z (fun x => H x ^ 2) (((Mom.test (shift γ z) γ).pow 2).int)
  have iQm := mix_int qq H (fun z => (iQ z).1)
  have iQ2m := mix_int qq (fun x => H x ^ 2) (fun z => (iQ2 z).1)
  have hp1 : (∫ x, Mix pp x * H x ∂μ) = 0 := by
    rw [iP.2]
    simp [pp, H, μ, P_test_zero]
  have hq1 : γ^2*(d:ℝ)^2 ≤ ∫ x, Mix qq x * H x ∂μ := by
    rw [iQm.2]
    apply le_mix
    intro z
    rw [(iQ z).2, ← (split_mp (shift γ z) m).integral_comp' H]
    simpa [H, test] using stat_mean γ z hm hγ
  have hq2 : (∫ x, Mix qq x * H x ^ 2 ∂μ) ≤ (C/(m:ℝ)+(γ^2*(d:ℝ))^2)*(C4*(d:ℝ)^2) := by
    rw [iQ2m.2]
    apply mix_le
    intro z
    rw [(iQ2 z).2, ← (split_mp (shift γ z) m).integral_comp' (fun x => H x ^ 2)]
    simpa [H, test] using stat_second γ z hm hγ ha hb
  have hbpos (x : Fin (m+m) → Fin d → ℝ) : 0 < Mix qq x := (Real.exp_pos _).trans_le (qmix_bound γ x)
  have hme : Measurable (Mix qq) := by
    have he : Mix qq = fun x => Real.exp (-(((m+m : ℕ):ℝ)*γ^2*d/2)) * ∏ i, Real.cosh (γ * ∑ j, x j i) := funext (qmix_eq γ)
    rw [he]
    fun_prop
  have iR := intR (μ := μ) (Mix pp) (Mix qq) (Real.exp_pos _) (qmix_bound γ) hme
    (MemLp.integrable_sq (mix_mem2 pp (fun z => Mom.P (shift γ z) 0 2 (by simp))))
  rw [phi_bridge]
  exact gap (Mix pp) (Mix qq) H hbpos iA.1 iB.1 iP.1 iQm.1 iQ2m.1 iR iA.2 iB.2 hp1
    (by positivity) (by positivity [C_pos, h4]) hq1 hq2

lemma params (d : ℕ) (hd : 0 < d) :
    let r : ℝ := d
    let m := d^6
    let γ := (r^2)⁻¹
    γ^2*r ≤ 1 ∧ (m : ℝ) * ((m : ℝ)*γ)⁻¹^2 ≤ 1 ∧ (m : ℝ) * γ^4 * r^2 = 1 ∧ (↑(m+m) : ℝ)*γ^4*r = 2*r⁻¹ := by
  have hr : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (d:ℝ) ≠ 0 := by positivity
  have h1 : (d:ℝ)^3 ≥ 1 := one_le_pow₀ hr
  have h2 : (d:ℝ)^2 ≥ 1 := one_le_pow₀ hr
  dsimp
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> nlinarith
lemma canc (d m γ : ℝ) (hm : 0 < m) (hd : 0 < d) (hp : m * γ^4 * d^2 = 1) :
    (γ^2*d^2)^2 / ((C/m + (γ^2*d)^2) * (C4*d^2)) = (C4*(C+1))⁻¹ := by
  have h : (γ^2*d)^2 = m⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff hm.ne').mpr
    linear_combination hp
  have hv : (γ^2*d^2)^2 = m⁻¹*d^2 := by rw [← h]; ring
  rw [h, hv]
  have hu : 0 < C+1 := by positivity [C_pos]
  have h4 : 0 < C4 := by linarith [C4_ge]
  field_simp [hm.ne', hu.ne', hd.ne', h4.ne']
end OMA.GaussianAux

open OMA.GaussianAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353354.main) := by
  intro H
  let d (k : ℕ) := k+1
  have hd (k : ℕ) : 0 < d k := by dsimp [d]; omega
  have hdt : Tendsto d atTop atTop := tendsto_atTop_mono (fun k : ℕ => Nat.le_succ k) tendsto_id
  have hrt : Tendsto (fun k => (d k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hdt
  have hh : Tendsto (fun k => (↑(d k^6+d k^6):ℝ) * (((d k:ℝ)^2)⁻¹)^4 * (d k:ℝ)) atTop (nhds 0) := by
    have ht : Tendsto (fun k => (2:ℝ) * (d k:ℝ)⁻¹) atTop (nhds ((2:ℝ)*0)) := tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hrt)
    rw [mul_zero] at ht
    exact ht.congr fun k => (params _ (hd k)).2.2.2.symm
  have hγ (k : ℕ) : (((d k:ℝ)^2)⁻¹) ∈ Set.Ioc (0:ℝ) 1 := by
    have h1 : (1:ℝ) ≤ (d k:ℝ) := by exact_mod_cast hd k
    exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ h1)⟩
  have hf := H d (fun k => d k^6+d k^6) (fun k => ((d k:ℝ)^2)⁻¹) hd
    (fun k => by have h := hd k; positivity) hγ (fun k => (params _ (hd k)).1) hdt hh
  have hp : 0 < (C4*(C+1))⁻¹ := by
    have h4 : 0 < C4 := by linarith [C4_ge]
    positivity [C_pos]
  obtain ⟨k, hk⟩ := (hf.eventually (gt_mem_nhds hp)).exists
  have hm : 0 < d k ^ 6 := by have h := hd k; positivity
  have he := params _ (hd k)
  have hl := lower (hd k) hm _ (hγ k).1 he.1 he.2.1
  rw [canc _ _ _ (by exact_mod_cast hm) (by exact_mod_cast hd k) he.2.2.1] at hl
  exact (not_lt_of_ge hl) hk
