import OMAStatements.S_mo_364549

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OMA.S_mo_364549

lemma null_agree {Θ : Type} {L : Θ → Measure ℝ} (h : InExponentialFamily L)
    (t u : Θ) (s : Set ℝ) : L t s = 0 ↔ L u s = 0 := by
  classical
  obtain ⟨_, d, ν, T, η, A, hT, hL⟩ := h
  have hzero (i : Θ) : L i s = 0 ↔ ν s = 0 := by
    rw [hL i, withDensity_apply_eq_zero']
    · have hh : {x | ENNReal.ofReal (Real.exp ((∑ k, η i k * T k x) - A i)) ≠ 0} = Set.univ := by
        ext x
        simp [ENNReal.ofReal_eq_zero, (Real.exp_pos _).not_ge]
      rw [hh, Set.univ_inter]
    · exact (by fun_prop : Measurable (fun x => ENNReal.ofReal (Real.exp ((∑ k, η i k * T k x) - A i)))).aemeasurable
  exact (hzero t).trans (hzero u).symm

lemma const_family {Θ : Type} (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    InExponentialFamily (fun _ : Θ => μ) := by
  refine ⟨fun _ => inferInstance, 1, μ, fun _ _ => 0, fun _ _ => 0, fun _ => 0, ?_, ?_⟩
  · intro k
    exact measurable_const
  · intro t
    simp

noncomputable def coinParameter : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩

noncomputable def coinLaw : Measure ℝ :=
  (binomial 1 coinParameter).map (fun k : ℕ => (k : ℝ))

instance : IsProbabilityMeasure coinLaw := by
  unfold coinLaw
  apply Measure.isProbabilityMeasure_map
  fun_prop

noncomputable abbrev normalLaw : Measure ℝ := gaussianReal 0 1

noncomputable def pairLaw : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨coinLaw.prod normalLaw, inferInstance⟩

def signed (t : Bool) (x : ℝ) : ℝ := if t then x else -x

lemma measurable_signed (t : Bool) : Measurable (signed t) := by
  cases t
  · exact measurable_id.neg
  · exact measurable_id

lemma pair_fst : (pairLaw : Measure (ℝ × ℝ)).map Prod.fst = coinLaw := by
  exact Measure.fst_prod

lemma pair_snd : (pairLaw : Measure (ℝ × ℝ)).map Prod.snd = normalLaw := by
  exact Measure.snd_prod

lemma pair_signed (t : Bool) : (pairLaw : Measure (ℝ × ℝ)).map (signed t ∘ Prod.snd) = normalLaw := by
  rw [← Measure.map_map (measurable_signed t) measurable_snd, pair_snd]
  cases t
  · change normalLaw.map (fun x : ℝ => -x) = normalLaw
    simpa using (gaussianReal_map_neg (μ := 0) (v := 1))
  · change normalLaw.map id = normalLaw
    exact Measure.map_id

lemma normal_prod_null (μ : Measure ℝ) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (f : ℝ → ℝ) (hf : ∀ x y : ℝ, (x, y) ∈ s → y = f x) : μ.prod normalLaw s = 0 := by
  have hn (x : ℝ) : normalLaw ({x} : Set ℝ) = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp)
  rw [Measure.prod_apply hs]
  have heq (x : ℝ) : normalLaw (Prod.mk x ⁻¹' s) = 0 := by
    apply measure_mono_null _ (hn (f x))
    intro y hy
    exact hf x y hy
  simp only [heq, lintegral_zero]

lemma pair_dep (t : Bool) : ¬ IndepFun (Prod.snd : ℝ × ℝ → ℝ)
    (signed t ∘ Prod.snd) (pairLaw : Measure (ℝ × ℝ)) := by
  intro h
  have heq := h.map_prod_eq_prod_map_map measurable_snd.aemeasurable
    ((measurable_signed t).comp measurable_snd).aemeasurable
  rw [pair_snd, pair_signed] at heq
  let s : Set (ℝ × ℝ) := {p | p.2 = signed t p.1}
  have hs : MeasurableSet s := measurableSet_eq_fun measurable_snd ((measurable_signed t).comp measurable_fst)
  have hz : normalLaw.prod normalLaw s = 0 := normal_prod_null normalLaw hs (signed t) (fun _ _ h => h)
  rw [← heq, Measure.map_apply (measurable_snd.prodMk ((measurable_signed t).comp measurable_snd)) hs] at hz
  have hp : (fun p : ℝ × ℝ => (p.2, (signed t ∘ Prod.snd) p)) ⁻¹' s = Set.univ := by
    ext p
    simp [s]
  rw [hp, measure_univ] at hz
  exact one_ne_zero hz

def gaussians (t : Bool) (j : Fin 2) : (ℝ × ℝ) → ℝ :=
  if j = 0 then Prod.snd else signed t ∘ Prod.snd

lemma gaussians_measurable (t : Bool) (j : Fin 2) : Measurable (gaussians t j) := by
  unfold gaussians
  split
  · exact measurable_snd
  · exact (measurable_signed t).comp measurable_snd

lemma gaussians_law (t : Bool) (j : Fin 2) :
    (pairLaw : Measure (ℝ × ℝ)).map (gaussians t j) = normalLaw := by
  unfold gaussians
  split
  · exact pair_snd
  · exact pair_signed t

noncomputable def sumRV (t : Bool) (p : ℝ × ℝ) : ℝ := p.1 + (p.2 + signed t p.2)

lemma sum_not_family : ¬ InExponentialFamily (fun t => (pairLaw : Measure (ℝ × ℝ)).map (sumRV t)) := by
  intro h
  have hh := null_agree h true false ({0} : Set ℝ)
  have hf : sumRV false = Prod.fst := by
    funext p
    change p.1 + (p.2 + -p.2) = p.1
    simp
  have ht : sumRV true = fun p => p.1 + (p.2 + p.2) := rfl
  rw [hf, ht, pair_fst] at hh
  have hz : (pairLaw : Measure (ℝ × ℝ)).map (fun p : ℝ × ℝ => p.1 + (p.2 + p.2)) {0} = 0 := by
    have hm : Measurable (fun p : ℝ × ℝ => p.1 + (p.2 + p.2)) := by fun_prop
    rw [Measure.map_apply hm (measurableSet_singleton 0)]
    apply normal_prod_null coinLaw (hm (measurableSet_singleton 0)) (fun x => -x / 2)
    intro x y hy
    have hxy : x + (y + y) = 0 := hy
    linarith
  have hcoin : coinLaw ({0} : Set ℝ) = ENNReal.ofReal (1 / 2) := by
    have he := map_cast_binomial_singleton (R := ℝ) 1 0 coinParameter
    norm_num [coinLaw, coinParameter] at he ⊢
    convert he using 1
  have hj := hh.mp hz
  rw [hcoin, ENNReal.ofReal_eq_zero] at hj
  norm_num at hj

def mixed (t : Bool) (i : Fin 3) : (ℝ × ℝ) → ℝ :=
  if i = 0 then Prod.fst else gaussians t (if i = 1 then 0 else 1)

end OMA.S_mo_364549

open OMA.S_mo_364549

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_364549.main := by
  constructor
  · intro h
    have hr := h Bool (ℝ × ℝ) (fun _ => pairLaw) 1 2 (fun _ _ => Prod.fst) gaussians
      (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ _ => measurable_fst) gaussians_measurable
      (fun _ _ => ⟨1, coinParameter, pair_fst⟩)
      (fun _ => by simp only [pair_fst]; exact const_family coinLaw)
      (fun t j => ⟨0, 1, zero_lt_one, gaussians_law t j⟩)
      (by
        intro t hi
        have hh := hi.indepFun (i := Sum.inr (0 : Fin 2)) (j := Sum.inr (1 : Fin 2)) (by decide)
        apply pair_dep t
        change IndepFun (fun p : ℝ × ℝ => p.2) (fun p : ℝ × ℝ => signed t p.2) (pairLaw : Measure (ℝ × ℝ))
        simpa [gaussians] using hh)
    apply sum_not_family
    convert hr using 5
    simp [Fin.sum_univ_two, gaussians, sumRV, Function.comp_def]
  · intro h
    have hr := h Bool (ℝ × ℝ) (fun _ => pairLaw) 3 mixed (fun _ => 1)
      (by
        intro t i
        unfold mixed
        split
        · exact measurable_fst
        · exact gaussians_measurable _ _)
      (by
        intro i
        unfold mixed
        split
        · simp only [pair_fst]
          exact const_family coinLaw
        · simp only [gaussians_law]
          exact const_family normalLaw)
    apply sum_not_family
    convert hr using 5
    simp [Fin.sum_univ_three, mixed, gaussians, sumRV, Function.comp_def, add_assoc]