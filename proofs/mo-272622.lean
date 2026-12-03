import OMAStatements.S_mo_272622

open MeasureTheory ProbabilityTheory OMA.S_mo_272622
open scoped ENNReal NNReal
namespace HubProof
section
variable {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]

lemma memass (μ : Measure X) (A : Set X) : μ A = ∑' x : X, A.indicator (fun y => μ {y}) x := by
  classical
  rw [← lintegral_indicator_one A.to_countable.measurableSet, lintegral_countable']
  congr 1
  funext x
  by_cases h : x ∈ A <;> simp [h]

lemma dbal (P : Kernel X X) (μ : Measure X)
    (h : ∀ x y, P x {y} * μ {x} = P y {x} * μ {y}) : P.IsReversible μ := by
  classical
  intro A B hA hB
  simp only [lintegral_countable', Measure.restrict_apply (measurableSet_singleton _)]
  have hr (S T : Set X) : (∑' x : X, P x T * μ ({x} ∩ S)) =
      ∑' x : X, ∑' y : X, if x ∈ S ∧ y ∈ T then P x {y} * μ {x} else 0 := by
    congr 1
    funext x
    by_cases hx : x ∈ S
    · rw [Set.singleton_inter_of_mem hx, memass (P x) T, ← ENNReal.tsum_mul_right]
      congr 1
      funext y
      by_cases hy : y ∈ T <;> simp [hx, hy]
    · rw [Set.singleton_inter_of_notMem hx]
      simp [hx]
  rw [hr A B, hr B A, ENNReal.tsum_comm]
  congr 1
  funext y
  congr 1
  funext x
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy, h x y]

instance markovPow (P : Kernel X X) [IsMarkovKernel P] (n : ℕ) : IsMarkovKernel (P ^ n) := by
  induction n with
  | zero => rw [pow_zero]; change IsMarkovKernel Kernel.id; infer_instance
  | succ n ih => rw [Kernel.pow_add, pow_one]; infer_instance

lemma probInt (P : Kernel X X) [IsMarkovKernel P] (x : X) (n : ℕ) (A : Set X)
    (hA : MeasurableSet A) :
    ((P ^ (n+1)) x A).toReal = ∫ y, ((P ^ n) y A).toReal ∂(P x) := by
  have h := integral_eq_lintegral_of_nonneg_ae (μ := P x)
      (Filter.Eventually.of_forall fun y : X => ENNReal.toReal_nonneg (a := (P ^ n) y A))
      ((P ^ n).measurable_coe hA).ennreal_toReal.aestronglyMeasurable
  rw [h, show n+1 = 1+n by omega, Kernel.pow_add_apply_eq_lintegral _ _ _ _ hA, pow_one]
  exact congrArg ENNReal.toReal (lintegral_congr fun y => (ENNReal.ofReal_toReal (measure_ne_top ((P ^ n) y) A)).symm)

lemma stInt {P : Kernel X X} [IsMarkovKernel P] {μ : Measure X} [IsProbabilityMeasure μ]
    (hi : P.Invariant μ) (n : ℕ) (A : Set X) (hA : MeasurableSet A) :
    (∫ y, ((P ^ n) y A).toReal ∂μ) = (μ A).toReal := by
  have hh : (P ^ n).Invariant μ := by
    induction n with
    | zero => rw [pow_zero]; change μ.bind (fun a => Measure.dirac a) = μ; exact Measure.bind_dirac
    | succ n ih => exact ih.comp hi
  have h := integral_eq_lintegral_of_nonneg_ae (μ := μ)
      (Filter.Eventually.of_forall fun y : X => ENNReal.toReal_nonneg (a := (P ^ n) y A))
      ((P ^ n).measurable_coe hA).ennreal_toReal.aestronglyMeasurable
  rw [h]
  apply congrArg ENNReal.toReal
  calc
    _ = ∫⁻ y, (P ^ n) y A ∂μ := lintegral_congr fun y => ENNReal.ofReal_toReal (measure_ne_top ((P ^ n) y) A)
    _ = _ := by rw [← Measure.bind_apply hA (P ^ n).aemeasurable, hh.def]

lemma absInt (μ : Measure X) (f W : X → ℝ)
    (hf : Integrable f μ) (hW : Integrable W μ) (c : ℝ)
    (h : ∀ x, |f x| ≤ c * W x) :
    |∫ x, f x ∂μ| ≤ c * (∫ x, W x ∂μ) := by
  calc
    _ ≤ ∫ x, |f x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, c * W x ∂μ := integral_mono hf.abs (hW.const_mul c) h
    _ = _ := integral_const_mul _ _

lemma eventually_pos (P : Kernel X X) (μ : Measure X) [IsProbabilityMeasure μ]
    (he : GeometricallyErgodic P μ) (x : X) (A : Set X) (hA : 0 < μ A) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < (P ^ n) x A := by
  obtain ⟨r, hr, hr', h⟩ := he
  obtain ⟨M, hM, hb⟩ := h x
  have hlim : Filter.Tendsto (fun n : ℕ => M * r ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul M
  have hp : 0 < (μ A).toReal := ENNReal.toReal_pos hA.ne' (measure_ne_top _ _)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hlim.eventually_lt_const hp)
  refine ⟨N, fun n hn => ?_⟩
  by_contra hn'
  have hz : (P ^ n) x A = 0 := le_zero_iff.mp (not_lt.mp hn')
  have hb' := hb n A A.to_countable.measurableSet
  simp only [hz, ENNReal.toReal_zero, zero_sub, abs_neg, abs_of_pos hp] at hb'
  linarith [hN n hn]

lemma absProb (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set X) : |(ν A).toReal-(μ A).toReal| ≤ 1 := by
  have hx : (ν A).toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ν) (s := A))
  have hy : (μ A).toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := A))
  exact abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := ν A)], by linarith [ENNReal.toReal_nonneg (a := μ A)]⟩

set_option maxHeartbeats 1000000 in
lemma geoOfOsc (P : Kernel X X) [IsMarkovKernel P] (μ : Measure X) [IsProbabilityMeasure μ]
    (hi : P.Invariant μ) (o : X) (W : X → ℝ) (hW : Integrable W μ) (hW' : ∀ x, 1 ≤ W x)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (contract : ∀ (f : X → ℝ), (∀ x, Integrable f (P x)) → ∀ c : ℝ, 0 ≤ c →
      (∀ x, |f x-f o| ≤ c * W x) → ∀ x,
      |(∫ y, f y ∂(P x)) - (∫ y, f y ∂(P o))| ≤ r*c*W x) :
    GeometricallyErgodic P μ := by
  refine ⟨r, hr, hr', fun x => ⟨2 * (W x + (∫ y, W y ∂μ)), ?_, ?_⟩⟩
  · have h : 0 ≤ ∫ y, W y ∂μ := integral_nonneg fun y => (zero_le_one.trans (hW' y))
    linarith [hW' x]
  intro n A hA
  have hb (n : ℕ) (y : X) : |((P^n) y A).toReal-((P^n) o A).toReal| ≤ r^n * W y := by
    induction n generalizing y with
    | zero =>
      rw [pow_zero r, one_mul]
      exact (absProb ((P^0) o) ((P^0) y) A).trans (hW' y)
    | succ n ih =>
      rw [probInt P y n A hA, probInt P o n A hA, pow_succ, mul_comm (r^n) r]
      exact contract _ (fun y => Kernel.IsMarkovKernel.integrable (P y) (P^n) hA) _ (by positivity) ih y
  let f : X → ℝ := fun y => ((P ^ n) y A).toReal
  have hf : Integrable f μ := Kernel.IsMarkovKernel.integrable μ (P ^ n) hA
  have ho : |(μ A).toReal - f o| ≤ r^n * (∫ y, W y ∂μ) := by
    have hh := absInt μ (fun y => f y-f o) W (hf.sub (integrable_const _)) hW (r^n) (hb n)
    rw [integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul] at hh
    exact (stInt hi n A hA) ▸ hh
  have hh := abs_sub_le (f x) (f o) (μ A).toReal
  rw [abs_sub_comm (f o) (μ A).toReal] at hh
  have hb' := hh.trans (add_le_add (hb n x) ho)
  change 2 * |f x - (μ A).toReal| ≤ _
  calc
    _ ≤ 2 * (r^n * W x + r^n * (∫ y, W y ∂μ)) := by gcongr
    _ = _ := by ring

noncomputable def moved (P : Kernel X X) (e : X ≃ X) : Kernel X X :=
  ⟨fun y => Measure.map e (P (e.symm y)), measurable_of_countable _⟩

lemma moved_at (P : Kernel X X) (e : X ≃ X) (x : X) :
    moved P e (e x) = Measure.map e (P x) := by simp [moved, Kernel.coe_mk]

instance (P : Kernel X X) [IsMarkovKernel P] (e : X ≃ X) : IsMarkovKernel (moved P e) where
  isProbabilityMeasure y := by
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [moved_at]
    exact Measure.isProbabilityMeasure_map (measurable_of_countable e).aemeasurable

lemma pre_single (e : X ≃ X) (x : X) : e ⁻¹' ({e x} : Set X) = {x} := by ext z; simp

lemma pow_moved (P : Kernel X X) (e : X ≃ X) (n : ℕ) (x : X) (A : Set X) :
    ((moved P e)^n) (e x) A = (P^n) x (e ⁻¹' A) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, pow_zero]
    change Measure.dirac (e x) A = Measure.dirac x (e ⁻¹' A)
    classical
    rw [Measure.dirac_apply' _ A.to_countable.measurableSet, Measure.dirac_apply' _ (e ⁻¹' A).to_countable.measurableSet]
    by_cases hx : e x ∈ A <;> simp [hx]
  | succ n ih =>
    rw [show n+1=1+n by omega, Kernel.pow_add_apply_eq_lintegral _ _ _ _ A.to_countable.measurableSet,
      Kernel.pow_add_apply_eq_lintegral _ _ _ _ (e ⁻¹' A).to_countable.measurableSet, pow_one, pow_one, moved_at,
      lintegral_map ((moved P e ^ n).measurable_coe A.to_countable.measurableSet) (measurable_of_countable e)]
    exact lintegral_congr ih
end

abbrev Index := Σ n : ℕ, Fin (n+2)
abbrev State := Option Index
instance : MeasurableSpace State := ⊤
instance : MeasurableSingletonClass State := ⟨fun _ => trivial⟩

noncomputable def wt (x : Index) : ENNReal := ↑((1 / 1024 : ℝ≥0) ^ (x.1+1) * 4 ^ (x.2.val-1))
noncomputable def W : State → ℝ
  | none => 1
  | some ⟨n,i⟩ => 2 ^ (n+1-i.val)
noncomputable def tail : Measure State := Measure.sum (fun i : Index => wt i • Measure.dirac (some i))
lemma weight_pos (x : Index) : 0 < wt x := by unfold wt; positivity

@[simp] lemma tail_single (i : Index) : tail {some i} = wt i := by
  classical
  rw [tail, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single i]
  · simp
  · intro j hj; simp [hj]

@[simp] lemma tail_none : tail {none} = 0 := by
  classical
  rw [tail, Measure.sum_apply _ (measurableSet_singleton _)]
  simp

lemma W_ge (x : State) : 1 ≤ W x := by
  cases x with
  | none => rfl
  | some i => obtain ⟨n,i⟩ := i; exact one_le_pow₀ (by norm_num)

lemma W_lin : (∫⁻ x, ENNReal.ofReal (W x) ∂tail) ≤ (↑(1/63 : ℝ≥0) : ENNReal) := by
  have help (n : ℕ) (i : Fin (n+2)) : wt ⟨n,i⟩ * ENNReal.ofReal (W (some ⟨n,i⟩)) ≤ ↑((1/128 : ℝ≥0)^(n+1)) := by
    have hp : (4 : ℝ≥0)^(i.val-1) ≤ 4^(n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hW : ENNReal.ofReal (W (some ⟨n,i⟩)) ≤ ↑((2 : ℝ≥0)^(n+1)) := by
      change ENNReal.ofReal ((2:ℝ)^(n+1-i.val)) ≤ _
      rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]
      norm_cast
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..)
    calc
      _ ≤ ↑(((1/1024 : ℝ≥0)^(n+1) * 4^(n+1)) * 2^(n+1)) := by
        rw [ENNReal.coe_mul]
        exact mul_le_mul' (ENNReal.coe_le_coe.mpr (mul_le_mul' le_rfl hp)) hW
      _ = _ := by congr 1; rw [← mul_pow, ← mul_pow]; congr 1; norm_num
  rw [tail, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [ENNReal.tsum_sigma (f := fun n (i : Fin (n+2)) => wt ⟨n,i⟩ * ENNReal.ofReal (W (some ⟨n,i⟩)))]
  calc
    _ ≤ ∑' n : ℕ, ↑((1/64 : ℝ≥0)^(n+1)) := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [tsum_fintype]
      calc
        _ ≤ ∑ _i : Fin (n+2), (↑((1/128 : ℝ≥0)^(n+1)) : ENNReal) := Finset.sum_le_sum fun i _ => help n i
        _ = (n+2 : ℕ) • (↑((1/128 : ℝ≥0)^(n+1)) : ENNReal) := by simp
        _ ≤ _ := by
          have hn : n+2 ≤ 2^(n+1) := by induction n with
            | zero => decide
            | succ n ih => rw [pow_succ]; omega
          rw [← ENNReal.coe_nsmul, ENNReal.coe_le_coe, nsmul_eq_mul]
          calc
            _ ≤ (2 : ℝ≥0)^(n+1) * (1/128 : ℝ≥0)^(n+1) := by gcongr; exact_mod_cast hn
            _ = _ := by rw [← mul_pow]; congr 1; norm_num
    _ = _ := by
      simp_rw [pow_succ]
      have hs := (NNReal.hasSum_geometric (r := (1/64 : ℝ≥0)) (by norm_num)).mul_right (1/64)
      have hle : (1/64 : ℝ≥0) ≤ 1 := by apply NNReal.coe_le_coe.mp; push_cast; norm_num
      have he : (1 - (1/64 : ℝ≥0))⁻¹ * (1/64) = 1/63 := by
        apply NNReal.eq
        rw [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub hle]
        push_cast
        norm_num
      rw [he] at hs
      exact ENNReal.tsum_coe_eq hs

lemma tail_le : tail Set.univ ≤ (↑(1/63 : ℝ≥0) : ENNReal) := by
  refine le_trans ?_ W_lin
  rw [← lintegral_one]
  apply lintegral_mono
  intro x
  simpa using ENNReal.ofReal_le_ofReal (W_ge x)

instance : IsFiniteMeasure tail := ⟨lt_of_le_of_lt tail_le ENNReal.coe_lt_top⟩
noncomputable def raw : Measure State := Measure.dirac none + tail
instance : IsFiniteMeasure raw := by unfold raw; infer_instance
@[simp] lemma raw_none : raw {none} = 1 := by simp [raw]
@[simp] lemma raw_some (i : Index) : raw {some i} = wt i := by simp [raw]
lemma raw_pos (x : State) : 0 < raw {x} := by cases x <;> simp [weight_pos]
lemma total_pos : 0 < raw Set.univ := (raw_pos none).trans_le (measure_mono (Set.subset_univ _))

noncomputable def pi : PMF State := ⟨fun x => raw {x} * (raw Set.univ)⁻¹, ENNReal.summable.hasSum_iff.mpr (by
  have hmass : raw Set.univ = ∑' i : State, raw {i} := by simpa using memass raw Set.univ
  rw [ENNReal.tsum_mul_right, ← hmass]
  exact ENNReal.mul_inv_cancel total_pos.ne' (measure_ne_top _ _))⟩

lemma pi_mu : pi.toMeasure = (raw Set.univ)⁻¹ • raw := by
  apply Measure.ext_of_singleton
  intro x
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Measure.smul_apply, smul_eq_mul]
  change raw {x} * _ = _
  exact mul_comm _ _

lemma pi_pos (x : State) : 0 < pi.toMeasure {x} := by
  rw [pi_mu, Measure.smul_apply, smul_eq_mul, pos_iff_ne_zero]
  exact mul_ne_zero (by simp [measure_ne_top]) (raw_pos x).ne'

lemma W_tail : Integrable W tail := by
  refine ⟨(measurable_of_countable W).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ?_).mpr (W_lin.trans_lt ENNReal.coe_lt_top)⟩
  exact Filter.Eventually.of_forall fun x => (zero_le_one.trans (W_ge x))

lemma W_pi : Integrable W pi.toMeasure := by
  rw [pi_mu, raw]
  exact ((integrable_dirac (by simp)).add_measure W_tail).smul_measure (by simpa using total_pos.ne')

abbrev point (n k : ℕ) : State := if h : k < n+2 then some ⟨n,⟨k,h⟩⟩ else none
lemma point_none (n k : ℕ) : point n k = none ↔ n+2 ≤ k := by unfold point; split <;> simp_all
lemma point_some (n k m : ℕ) (j : Fin (m+2)) :
    point n k = some ⟨m,j⟩ ↔ n=m ∧ k=j.val := by
  unfold point
  split
  · constructor
    · intro he
      have eq := Option.some.inj he
      exact ⟨congrArg Sigma.fst eq, congrArg (fun x : Index => x.2.val) eq⟩
    · rintro ⟨rfl, hk⟩
      congr 2
      exact Fin.ext hk
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and]
    rintro rfl rfl
    exact h j.isLt

noncomputable abbrev leftP (k : ℕ) : ℝ≥0 := if k=0 then 4/5 else 1/5
noncomputable abbrev rightP (k : ℕ) : ℝ≥0 := if k=0 then 1/5 else 4/5
abbrev leaves : Set State := {x | match x with | none => False | some i => i.2.val=i.1+1}
noncomputable def τ : Measure State := tail.restrict leaves
noncomputable def β : ENNReal := (↑(4/5 : ℝ≥0) : ENNReal) * τ Set.univ

lemma β_le : β ≤ 1 := by
  calc
    _ ≤ (↑(4/5 : ℝ≥0) : ENNReal) * ↑(1/63 : ℝ≥0) := mul_le_mul' le_rfl ((Measure.restrict_le_self _).trans tail_le)
    _ ≤ 1 := by
      rw [← ENNReal.coe_mul, ← ENNReal.coe_one, ENNReal.coe_le_coe]
      apply NNReal.coe_le_coe.mp; push_cast; norm_num

lemma sumP (k : ℕ) : leftP k + rightP k = 1 := by
  apply NNReal.eq
  by_cases h : k = 0 <;> simp only [leftP, rightP, h, if_true, if_false] <;> push_cast <;> norm_num

noncomputable def step : State → Measure State
  | none => (1-β) • Measure.dirac none + (↑(4/5 : ℝ≥0) : ENNReal) • τ
  | some ⟨n,i⟩ => (↑(leftP i.val) : ENNReal) • Measure.dirac (point n (i.val-1)) +
      (↑(rightP i.val) : ENNReal) • Measure.dirac (point n (i.val+1))

noncomputable def P : Kernel State State := ⟨step, measurable_of_countable step⟩
instance : IsMarkovKernel P := by
  constructor
  intro x
  constructor
  change step x Set.univ = 1
  cases x with
  | none =>
    simp only [step, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact tsub_add_cancel_of_le β_le
  | some i =>
    obtain ⟨n,i⟩ := i
    simpa only [step, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, ← ENNReal.coe_add, ENNReal.coe_eq_one] using sumP i.val

lemma step_some (n m : ℕ) (i : Fin (n+2)) (j : Fin (m+2)) :
    P (some ⟨n,i⟩) {some ⟨m,j⟩} =
      (if n=m ∧ i.val-1=j.val then (↑(leftP i.val) : ENNReal) else 0) +
      (if n=m ∧ i.val+1=j.val then (↑(rightP i.val) : ENNReal) else 0) := by
  classical
  change step _ _ = _
  simp only [step, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator, Set.mem_singleton_iff, smul_eq_mul, point_some]
  split_ifs <;> simp

lemma step_to_hub (n : ℕ) (i : Fin (n+2)) : P (some ⟨n,i⟩) {none} =
    if i.val=n+1 then (↑(4/5 : ℝ≥0) : ENNReal) else 0 := by
  classical
  have h₀ : ¬ n+2 ≤ i.val-1 := by omega
  have h₁ : n+2 ≤ i.val+1 ↔ i.val=n+1 := by omega
  change step _ _ = _
  simp only [step, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator, Set.mem_singleton_iff, smul_eq_mul, point_none, h₀, h₁, if_false, mul_zero, zero_add]
  split_ifs with h
  · simp [rightP, show i.val ≠ 0 by omega]
  · simp

lemma step_from_hub (n : ℕ) (i : Fin (n+2)) : P none {some ⟨n,i⟩} =
    if i.val=n+1 then (↑(4/5 : ℝ≥0) : ENNReal) * wt ⟨n,i⟩ else 0 := by
  classical
  change step _ _ = _
  simp only [step, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator, Set.mem_singleton_iff, smul_eq_mul, reduceCtorEq, if_false, mul_zero, zero_add, τ,
    Measure.restrict_apply (measurableSet_singleton _)]
  by_cases hi : i.val=n+1
  · rw [Set.singleton_inter_of_mem (show some ⟨n,i⟩ ∈ leaves from hi), tail_single, if_pos hi]
  · rw [Set.singleton_inter_of_notMem (show some ⟨n,i⟩ ∉ leaves from hi), measure_empty, mul_zero, if_neg hi]

lemma wt_next (n : ℕ) (i j : Fin (n+2)) (h : i.val+1=j.val) :
    (↑(rightP i.val) : ENNReal) * wt ⟨n,i⟩ = (↑(leftP j.val) : ENNReal) * wt ⟨n,j⟩ := by
  have hj : j.val ≠ 0 := by omega
  by_cases hi : i.val=0
  · simp [wt, leftP, rightP, hi, hj, show j.val-1=0 by omega]
  · simp only [wt, leftP, rightP, if_neg hi, if_neg hj, ← ENNReal.coe_mul, ENNReal.coe_inj]
    rw [show j.val-1=(i.val-1)+1 by omega, pow_succ]
    ring

lemma balance_raw (x y : State) : P x {y} * raw {x} = P y {x} * raw {y} := by
  classical
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some j => obtain ⟨m,j⟩ := j; simp only [raw_none, raw_some, step_from_hub, step_to_hub, mul_one]; split_ifs <;> simp
  | some i =>
    obtain ⟨n,i⟩ := i
    cases y with
    | none => simp only [raw_none, raw_some, step_from_hub, step_to_hub, mul_one]; split_ifs <;> simp
    | some j =>
      obtain ⟨m,j⟩ := j
      by_cases h : n=m
      · subst m
        by_cases hij : i.val=j.val
        · have : i=j := Fin.ext hij
          subst j
          rfl
        · by_cases ha : i.val+1=j.val
          · simpa only [step_some, raw_some, true_and, if_pos ha, if_neg (show i.val-1 ≠ j.val by omega),
              if_pos (show j.val-1=i.val by omega), if_neg (show j.val+1 ≠ i.val by omega), zero_add, add_zero] using wt_next n i j ha
          · by_cases hb : j.val+1=i.val
            · simpa only [step_some, raw_some, true_and, if_pos hb, if_neg (show j.val-1 ≠ i.val by omega),
                if_pos (show i.val-1=j.val by omega), if_neg ha, zero_add, add_zero] using (wt_next n j i hb).symm
            · have hc : i.val-1 ≠ j.val := by omega
              have hd : j.val-1 ≠ i.val := by omega
              simp [step_some, ha, hb, hc, hd]
      · simp [step_some, h, Ne.symm h]

lemma balance_pi (x y : State) : P x {y} * pi.toMeasure {x} = P y {x} * pi.toMeasure {y} := by
  simp only [pi_mu, Measure.smul_apply, smul_eq_mul]
  rw [mul_left_comm, mul_left_comm (P y {x}), balance_raw]

lemma τW : (∫ x, W x ∂τ) ≤ 1/63 := by
  have hn : ∀ x, 0 ≤ W x := fun x => zero_le_one.trans (W_ge x)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hn) ((measurable_of_countable W).aestronglyMeasurable)]
  have hw : (∫⁻ x, ENNReal.ofReal (W x) ∂τ) ≤ (↑(1/63 : ℝ≥0) : ENNReal) :=
    (lintegral_mono' (Measure.restrict_le_self : τ ≤ tail) le_rfl).trans W_lin
  simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hw

lemma osc_hub (g : State → ℝ) (hg : Integrable g (P none)) (c : ℝ) (hc : 0 ≤ c) (g0 : g none = 0)
    (h : ∀ x, |g x| ≤ c * W x) : |∫ z, g z ∂(P none)| ≤ c/20 := by
  have hτ' : Integrable g ((↑(4/5 : ℝ≥0) : ENNReal) • τ) := hg.right_of_add_measure
  have hτ : Integrable g τ := (integrable_smul_measure (by simp) ENNReal.coe_ne_top).mp hτ'
  have hdir : Integrable g ((1-β) • Measure.dirac none) :=
    (integrable_dirac (by simp)).smul_measure ((lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne)
  change |∫ z, g z ∂((1-β) • Measure.dirac none + (↑(4/5 : ℝ≥0) : ENNReal) • τ)| ≤ _
  rw [integral_add_measure hdir hτ']
  simp only [integral_smul_measure, integral_dirac, g0, ENNReal.coe_toReal, smul_eq_mul, mul_zero, zero_add, abs_mul,
    NNReal.coe_div, NNReal.coe_ofNat, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4/5)]
  have hh := absInt τ g W hτ (W_tail.mono_measure Measure.restrict_le_self) c h
  linarith [mul_le_mul_of_nonneg_left τW hc]

lemma osc (g : State → ℝ) (hg : ∀ x, Integrable g (P x)) (c : ℝ) (hc : 0 ≤ c) (g0 : g none = 0)
    (h : ∀ x, |g x| ≤ c * W x) : ∀ x, |∫ y, g y ∂(P x)| ≤ (9/10) * c * W x := by
  intro x
  cases x with
  | none =>
    have hh := osc_hub g (hg none) c hc g0 h
    change _ ≤ (9/10)*c*1
    linarith
  | some x =>
    obtain ⟨n,i⟩ := x
    let u := some (⟨n,i⟩ : Index)
    let l := point n (i.val-1)
    let r := point n (i.val+1)
    have hl : (i.val-1) < n+2 := by omega
    have hleft : W l = if i.val=0 then W u else 2 * W u := by
      dsimp only [l, point]
      rw [dif_pos hl]
      change (2:ℝ)^(n+1-(i.val-1)) = _
      by_cases hi : i.val=0
      · simp [hi, u, W]
      · simp only [hi, if_false, u, W]
        rw [show n+1-(i.val-1)=(n+1-i.val)+1 by omega, pow_succ, mul_comm]
    have hright : |g r| ≤ c * (W u / 2) := by
      dsimp only [r, point]
      split
      · rename_i hr
        have he : W (some (⟨n,⟨i.val+1,hr⟩⟩ : Index)) = W u / 2 := by
          change (2:ℝ)^(n+1-(i.val+1)) = 2^(n+1-i.val)/2
          rw [show n+1-i.val=(n+1-(i.val+1))+1 by omega, pow_succ]
          ring
        simpa only [← he] using h (some (⟨n,⟨i.val+1,hr⟩⟩ : Index))
      · simp [g0, mul_nonneg hc (div_nonneg (zero_le_one.trans (W_ge u)) (by norm_num : (0:ℝ) ≤ 2))]
    have h₁ : Integrable g ((↑(leftP i.val) : ENNReal) • Measure.dirac l) := (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    have h₂ : Integrable g ((↑(rightP i.val) : ENNReal) • Measure.dirac r) := (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    change |∫ y, g y ∂((↑(leftP i.val) : ENNReal) • Measure.dirac l + (↑(rightP i.val) : ENNReal) • Measure.dirac r)| ≤ (9/10)*c*W u
    rw [integral_add_measure h₁ h₂]
    simp only [integral_smul_measure, integral_dirac, ENNReal.coe_toReal, smul_eq_mul]
    calc
      _ ≤ (leftP i.val : ℝ) * |g l| + (rightP i.val : ℝ) * |g r| := by
        simpa only [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)] using abs_add_le ((leftP i.val : ℝ) * g l) ((rightP i.val : ℝ) * g r)
      _ ≤ (leftP i.val : ℝ) * (c * W l) + (rightP i.val : ℝ) * (c * (W u/2)) := by gcongr; exact h l
      _ ≤ _ := by
        rw [hleft]
        have hwu := mul_nonneg hc (zero_le_one.trans (W_ge u))
        by_cases hi : i.val=0 <;> simp only [leftP,rightP,hi,if_true,if_false,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] <;> nlinarith

lemma geoP : GeometricallyErgodic P pi.toMeasure := by
  have hrev : P.IsReversible pi.toMeasure := dbal P _ balance_pi
  refine geoOfOsc P _ hrev.invariant none W W_pi W_ge (19/20) (by norm_num) (by norm_num) ?_
  intro f hf c hc h x
  let g : State → ℝ := fun y => f y - f none
  have hg (y : State) : Integrable g (P y) := (hf y).sub (integrable_const _)
  have g0 : g none = 0 := sub_self _
  have hG (y : State) : (∫ z, g z ∂(P y)) = (∫ z, f z ∂(P y)) - f none := by
    simp [g, integral_sub (hf y) (integrable_const _)]
  have hh := (abs_sub _ _).trans (add_le_add (osc g hg c hc g0 h x) (osc_hub g (hg none) c hc g0 h))
  rw [hG x, hG none, sub_sub_sub_cancel_right] at hh
  refine hh.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (W_ge x) hc]

abbrev i0 (n : ℕ) : Fin (n+2) := ⟨0, by omega⟩
abbrev i1 (n : ℕ) : Fin (n+2) := ⟨1, by omega⟩
abbrev root (n : ℕ) : State := some ⟨n,i0 n⟩
abbrev next (n : ℕ) : State := some ⟨n,i1 n⟩

noncomputable def per (V : State → ℝ) (n : ℕ) : Equiv.Perm (Fin (n+2)) := by
  classical
  exact if V (root n) ≤ V (next n) then Equiv.refl _ else Equiv.swap (i0 n) (i1 n)

noncomputable def rel (V : State → ℝ) : State ≃ State := (Equiv.sigmaCongrRight (per V)).optionCongr

lemma order_rel (V : State → ℝ) (n : ℕ) : V (rel V (root n)) ≤ V (rel V (next n)) := by
  classical
  change V (some ⟨n,per V n (i0 n)⟩) ≤ V (some ⟨n,per V n (i1 n)⟩)
  by_cases h : V (root n) ≤ V (next n)
  · unfold per; rw [if_pos h]; exact h
  · unfold per; rw [if_neg h, Equiv.swap_apply_left, Equiv.swap_apply_right]; exact le_of_not_ge h

lemma raw_rel (V : State → ℝ) (x : State) : raw {rel V x} = raw {x} := by
  classical
  cases x with
  | none => rfl
  | some k =>
    obtain ⟨n,i⟩ := k
    change raw {some ⟨n, per V n i⟩} = raw {some ⟨n,i⟩}
    simp only [raw_some, per]
    split
    · rfl
    · rw [Equiv.swap_apply_def]
      split_ifs with h h'
      · subst i; simp [wt]
      · subst i; simp [wt]
      · rfl

lemma stay (m n : ℕ) (i : Fin (n+2)) (hi : i.val+m ≤ n+1) (y : State)
    (hy : ∀ j : Fin (n+2), some ⟨n,j⟩ ≠ y) : (P^m) (some ⟨n,i⟩) {y} = 0 := by
  classical
  induction m generalizing i with
  | zero =>
    rw [pow_zero]
    change Measure.dirac (some ⟨n,i⟩) {y} = 0
    simp [hy i]
  | succ m ih =>
    rw [show m+1=1+m by omega, Kernel.pow_add_apply_eq_lintegral _ _ _ _ (measurableSet_singleton _), pow_one]
    change (∫⁻ z, (P^m) z {y} ∂step (some ⟨n,i⟩)) = 0
    simp only [step, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    have h₁ : i.val-1 < n+2 := by omega
    have h₂ : i.val+1 < n+2 := by omega
    simp only [point, dif_pos h₁, dif_pos h₂]
    rw [ih ⟨i.val-1,h₁⟩ (by change (i.val-1)+m ≤ n+1; omega),
        ih ⟨i.val+1,h₂⟩ (by change (i.val+1)+m ≤ n+1; omega)]
    simp

lemma noDrift (V : State → ℝ) (hV : ∀ x, 1 ≤ V x) : ¬ GeometricDrift (moved P (rel V)) V := by
  classical
  let e := rel V
  rintro ⟨C,a,b,⟨m,ε,ν,hm,hε,hε',hν,hs⟩,ha,ha',hb,hd⟩
  have hC (n : ℕ) : e (root n) ∈ C := by
    by_contra hn
    have hh := hd (e (root n))
    rw [Set.indicator_of_notMem hn, add_zero, moved_at,
      lintegral_map (measurable_of_countable _) (measurable_of_countable e)] at hh
    let F := fun x => ENNReal.ofReal (V (e x))
    have hL : F (root n) ≤ ∫⁻ z, F z ∂(P (root n)) := by
      change F (root n) ≤ ∫⁻ z, F z ∂(step (root n))
      simp only [step, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
      have hp₀ : point n ((i0 n).val-1) = root n := by simp [point]
      have hp₁ : point n ((i0 n).val+1) = next n := by simp [point]
      rw [hp₀, hp₁]
      calc
        _ = ((↑(leftP 0) : ENNReal) + ↑(rightP 0)) * F (root n) := by rw [← ENNReal.coe_add, sumP, ENNReal.coe_one, one_mul]
        _ ≤ _ := by
          rw [add_mul]
          exact add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (order_rel V n)))
    have ht := hL.trans hh
    change ENNReal.ofReal (V (e (root n))) ≤ ENNReal.ofReal (a * V (e (root n))) at ht
    have hp : 0 < V (e (root n)) := lt_of_lt_of_le zero_lt_one (hV _)
    have hr := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha.le hp.le)).mp ht
    linarith [mul_lt_mul_of_pos_right ha' hp]
  have hpos : ∃ y, 0 < ν {e y} := by
    by_contra! h
    have he : ∀ z : State, ν {z} = 0 := by
      intro z
      obtain ⟨y,rfl⟩ := e.surjective z
      exact le_zero_iff.mp (h y)
    have hu := memass ν Set.univ
    simp [he] at hu
  obtain ⟨y,hy⟩ := hpos
  let n := m + (match y with | none => 0 | some j => j.1+1)
  have hout (j : Fin (n+2)) : some ⟨n,j⟩ ≠ y := by
    cases y with
    | none => simp
    | some k =>
      intro he
      have he' := congrArg Sigma.fst (Option.some.inj he)
      change n = k.1 at he'
      dsimp [n] at he'
      omega
  have hz := stay m n (i0 n) (by change 0+m ≤ n+1; dsimp [n]; omega) y hout
  have hh := hs (e (root n)) (hC n) ({e y} : Set State)
  rw [Measure.smul_apply, smul_eq_mul, pow_moved, pre_single, hz] at hh
  exact (mul_ne_zero hε.ne' hy.ne') (le_zero_iff.mp hh)

end HubProof

open HubProof in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_272622.main := by
  classical
  refine ⟨State, pi, inferInstance, ?_, ?_⟩
  · ext x
    simp only [Set.mem_univ, iff_true, PMF.mem_support_iff]
    simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using (pi_pos x).ne'
  intro V hV
  let e := rel V
  let Q := moved P e
  have hm (x : State) : pi.toMeasure {e x} = pi.toMeasure {x} := by
    simp only [pi_mu, Measure.smul_apply, smul_eq_mul]
    exact congrArg ((raw Set.univ)⁻¹ * ·) (raw_rel V x)
  have hmap : Measure.map e pi.toMeasure = pi.toMeasure := by
    apply Measure.ext_of_singleton
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton _), pre_single, hm]
  have hrev : Q.IsReversible pi.toMeasure := by
    apply dbal
    intro x y
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    change moved P e (e x) {e y} * _ = moved P e (e y) {e x} * _
    rw [moved_at, moved_at, Measure.map_apply (measurable_of_countable e) (measurableSet_singleton _),
      Measure.map_apply (measurable_of_countable e) (measurableSet_singleton _), pre_single, pre_single, hm, hm]
    exact balance_pi x y
  have hgeo : GeometricallyErgodic Q pi.toMeasure := by
    obtain ⟨r, hr, hr', h⟩ := geoP
    refine ⟨r,hr,hr',?_⟩
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨M,hM,hx⟩ := h x
    refine ⟨M,hM,fun n A hA => ?_⟩
    change 2 * |(((moved P e)^n) (e x) A).toReal - (pi.toMeasure A).toReal| ≤ _
    rw [pow_moved, ← hmap, Measure.map_apply (measurable_of_countable e) hA]
    exact hx n _ (hA.preimage (measurable_of_countable e))
  refine ⟨Q, inferInstance, ⟨?_⟩, ?_, hrev.invariant, hrev, hgeo, noDrift V hV⟩
  · intro A hA hp x
    obtain ⟨N,hN⟩ := eventually_pos Q _ hgeo x A hp
    exact ⟨N,hN N le_rfl⟩
  · intro x d hd
    obtain ⟨N,hN⟩ := eventually_pos Q _ hgeo x {x} (pi_pos x)
    have h₁ := hd (N+1) (by omega) (hN _ (by omega))
    have h₂ := hd (N+2) (by omega) (hN _ (by omega))
    exact Nat.dvd_one.mp (by simpa using Nat.dvd_sub h₂ h₁)
