import OMAStatements.S_mo_397000

open MeasureTheory OMA.S_mo_397000
open scoped ENNReal

theorem OMA.one_le_openCoveringNumber (X : Type*) [MetricSpace X] (ε : ℝ) :
    1 ≤ openCoveringNumber X ε := by
  unfold openCoveringNumber
  refine le_iInf fun n => le_iInf fun hn => ?_
  exact_mod_cast hn.1

theorem OMA.ball_top_of_uniform_lower {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [NullSingletonClass μ]
    {a : ℝ≥0∞} (ha : 0 < a) (x : X)
    (h : ∀ δ : ℝ, 0 < δ → a ≤ μ (Metric.ball x δ))
    (ε : ℝ) (hε : 0 < ε) : μ (Metric.ball x ε) = ⊤ := by
  by_contra hfin
  let ρ : ℕ → ℝ := fun n => min ε (1 / ((n : ℝ) + 1))
  have hρ (n : ℕ) : 0 < ρ n := lt_min hε (by positivity)
  have hm : Antitone (fun n => Metric.ball x (ρ n)) := by
    intro m n hmn
    apply Metric.ball_subset_ball
    change min ε (1 / ((n : ℝ) + 1)) ≤ min ε (1 / ((m : ℝ) + 1))
    apply min_le_min le_rfl
    apply one_div_le_one_div_of_le (by positivity)
    have hmnReal : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    exact add_le_add hmnReal le_rfl
  have hmeas : μ (⋂ n : ℕ, Metric.ball x (ρ n)) = ⨅ n : ℕ, μ (Metric.ball x (ρ n)) := by
    apply hm.measure_iInter (fun _ => Metric.isOpen_ball.measurableSet.nullMeasurableSet)
    exact ⟨0, ne_top_of_le_ne_top hfin (measure_mono (Metric.ball_subset_ball (min_le_left _ _)))⟩
  have hs : (⋂ n : ℕ, Metric.ball x (ρ n)) ⊆ {x} := by
    intro y hy
    apply Set.mem_singleton_iff.mpr
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    have hy' := Metric.mem_ball.mp (Set.mem_iInter.mp hy n)
    exact (not_lt_of_ge ((min_le_right ε _).trans hn.le)) hy'
  have hz : μ (⋂ n : ℕ, Metric.ball x (ρ n)) = 0 := by
    apply nonpos_iff_eq_zero.mp
    simpa using (measure_mono (μ := μ) hs)
  exact ha.not_ge (by rw [← hz, hmeas]; exact le_iInf fun n => h _ (hρ n))

theorem OMA.solution : type_of% @OMA.S_mo_397000.main := by
  intro r hr
  refine ⟨1, zero_lt_one, ?_⟩
  intro X _ _
  dsimp only
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  constructor
  · rintro ⟨c, hc, h⟩
    letI := Measure.nullSingletonClass_hausdorff X hr
    have hc₀ : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
    intro x
    apply OMA.ball_top_of_uniform_lower (a := 1 / ENNReal.ofReal c)
    · exact ENNReal.div_pos one_ne_zero ENNReal.ofReal_ne_top
    · intro δ hδ
      apply (ENNReal.div_le_iff' hc₀ ENNReal.ofReal_ne_top).mpr
      refine (OMA.one_le_openCoveringNumber X δ).trans ((h δ hδ).trans ?_)
      gcongr
      exact iInf_le (fun y : X => Measure.hausdorffMeasure r (Metric.ball y δ)) x
  · intro h ε hε
    have ht : (⨅ x : X, Measure.hausdorffMeasure r (Metric.ball x ε)) = ⊤ :=
      top_unique (le_iInf fun x => (h x ε hε).ge)
    simp [ht]
