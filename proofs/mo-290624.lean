import OMAStatements.S_mo_290624

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OMA.S_mo_290624

lemma oma_card (n : ℕ) : Fintype.card (UpperCell n) = (n ^ 2 - n) / 2 := by
  let f : UpperCell n ⊕ (UpperCell n ⊕ Fin n) → Fin n × Fin n := fun z =>
    match z with
    | .inl p => p.val
    | .inr (.inl p) => p.val.swap
    | .inr (.inr i) => (i,i)
  let g : Fin n × Fin n → UpperCell n ⊕ (UpperCell n ⊕ Fin n) := fun p =>
    if h : p.1 < p.2 then .inl ⟨p,h⟩
    else if h' : p.2 < p.1 then .inr (.inl ⟨p.swap,h'⟩)
    else .inr (.inr p.1)
  let e : UpperCell n ⊕ (UpperCell n ⊕ Fin n) ≃ Fin n × Fin n :=
    { toFun := f
      invFun := g
      left_inv := by
        rintro (p | (p | i))
        · simp [f, g, p.property]
        · simp [f, g, not_lt_of_ge p.property.le, p.property]
        · simp [f, g]
      right_inv := by
        rintro ⟨i,j⟩
        by_cases h : i < j
        · simp [f, g, h]
        · by_cases h' : j < i
          · simp [f, g, h, h']
          · have he : i = j := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
            subst j
            simp [f, g] }
  have h := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  rw [pow_two]
  omega

lemma oma_row {n : ℕ} (s : Finset (UpperCell n)) (x : UpperCell n → ℝ) (i : Fin n) :
    (∑ j : Fin n, sampleMatrix s x i j) = (fixedDegree s i : ℝ) + freeSum s (fun e => x e.val) i := by
  let g : UpperCell n → ℝ := fun e => if e ∈ s then 1 else x e
  let f : UpperCell n → ℝ := fun e => if incident i e then g e else 0
  have hdiag : sampleMatrix s x i i = 0 := by simp [sampleMatrix]
  have hs : (∑ j : Fin n, sampleMatrix s x i j) = ∑ e, f e := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hdiag, add_zero, ← Finset.sum_filter]
    let edge : ∀ j ∈ (Finset.univ.erase i : Finset (Fin n)), UpperCell n := fun j hj =>
      if h : i < j then ⟨(i,j),h⟩ else ⟨(j,i),lt_of_le_of_ne (le_of_not_gt h) (Finset.ne_of_mem_erase hj)⟩
    refine Finset.sum_bij edge ?_ ?_ ?_ ?_
    · intro j hj
      by_cases h : i < j <;> simp [edge, h, incident]
    · intro j hj j' hj' he
      by_cases h : i < j <;> by_cases h' : i < j' <;> simp [edge, h, h'] at he
      · exact he
      · exact (Finset.ne_of_mem_erase hj he.2).elim
      · exact (Finset.ne_of_mem_erase hj he.1).elim
      · exact he
    · rintro ⟨⟨a,b⟩,hab⟩ he
      have hh : a = i ∨ b = i := (Finset.mem_filter.mp he).2
      rcases hh with rfl | rfl
      · refine ⟨b, Finset.mem_erase.mpr ⟨hab.ne.symm, Finset.mem_univ _⟩, ?_⟩
        simp [edge, hab]
      · refine ⟨a, Finset.mem_erase.mpr ⟨hab.ne, Finset.mem_univ _⟩, ?_⟩
        simp [edge, not_lt_of_ge hab.le]
    · intro j hj
      by_cases h : i < j
      · simp [edge, h, sampleMatrix, g]
      · have hh := lt_of_le_of_ne (le_of_not_gt h) (Finset.ne_of_mem_erase hj)
        simp [edge, h, hh, sampleMatrix, g]
  rw [hs, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => e ∈ s) f]
  have h₁ : ∑ e ∈ Finset.univ.filter (fun e => e ∈ s), f e = (fixedDegree s i : ℝ) := by
    have he : Finset.univ.filter (fun e => e ∈ s) = s := by ext e; simp
    rw [he, fixedDegree, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    by_cases hi : incident i e
    · simp only [f, g, if_pos hi, if_pos he, Nat.cast_one]
    · simp only [f, if_neg hi, Nat.cast_zero]
  have h₂ : ∑ e ∈ Finset.univ.filter (fun e => e ∉ s), f e = freeSum s (fun e => x e.val) i := by
    rw [Finset.sum_subtype (p := fun e => e ∉ s) _ (fun e => by simp), freeSum]
    apply Finset.sum_congr rfl
    intro e _
    simp [f, g, e.property]
  rw [h₁, h₂]

instance oma_cube_prob (ι : Type) [Fintype ι] : IsProbabilityMeasure (cubeLaw ι) := by
  haveI : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 1)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ]; simp⟩
  unfold cubeLaw
  infer_instance

lemma oma_proj {n : ℕ} (s : Finset (UpperCell n)) :
    MeasurePreserving (fun (x : UpperCell n → ℝ) (e : FreeCell s) => x e.val)
      (cubeLaw (UpperCell n)) (cubeLaw (FreeCell s)) := by
  let p : UpperCell n → Prop := fun e => e ∉ s
  have h := measurePreserving_piEquivPiSubtypeProd
    (fun _ : UpperCell n => (volume : Measure ℝ).restrict (Set.Icc 0 1)) p
  have hf : MeasurePreserving Prod.fst
      ((cubeLaw (FreeCell s)).prod (cubeLaw {e : UpperCell n // ¬ p e}))
      (cubeLaw (FreeCell s)) := measurePreserving_fst
  exact hf.comp h

lemma oma_free_meas {n : ℕ} (s : Finset (UpperCell n)) (i : Fin n) :
    Measurable fun x => freeSum s x i := by
  unfold freeSum
  apply Finset.measurable_sum
  intro e _
  by_cases h : incident i e.val
  · simpa only [if_pos h] using (measurable_pi_apply e : Measurable fun x : FreeCell s → ℝ => x e)
  · simp only [if_neg h]; exact measurable_const

lemma oma_rows_meas {n : ℕ} (i : Fin n) :
    @Measurable (Finset (UpperCell n) × (UpperCell n → ℝ)) ℝ
      (@Prod.instMeasurableSpace _ _ ⊤ inferInstance) inferInstance
      (fun ω => ∑ j : Fin n, sampleMatrix ω.1 ω.2 i j) := by
  letI : MeasurableSpace (Finset (UpperCell n)) := ⊤
  apply Finset.measurable_sum
  intro j _
  have hentry (e : UpperCell n) : Measurable
      (fun ω : Finset (UpperCell n) × (UpperCell n → ℝ) => if e ∈ ω.1 then (1 : ℝ) else ω.2 e) := by
    have hm : MeasurableSet {a : Finset (UpperCell n) | e ∈ a} := trivial
    exact Measurable.ite (measurable_fst hm) measurable_const
      ((measurable_pi_apply e).comp measurable_snd)
  by_cases h : i < j
  · simpa [sampleMatrix, h] using hentry ⟨(i,j),h⟩
  · by_cases h' : j < i
    · simpa [sampleMatrix, h, h'] using hentry ⟨(j,i),h'⟩
    · simp [sampleMatrix, h, h']

lemma oma_average {α β : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν]
    (choices : Finset α) (E : Set (α × β)) (hE : MeasurableSet E) :
    ((uniformOn (choices : Set α)).prod ν).real E =
      (∑ a ∈ choices, ν.real (Prod.mk a ⁻¹' E)) / (choices.card : ℝ) := by
  classical
  let μ := (uniformOn (choices : Set α)).prod ν
  let F := fun a : α => Prod.mk a ⁻¹' E
  let G := fun a : α => ({a} : Set α) ×ˢ F a
  have hF a : MeasurableSet (F a) := (measurable_const.prodMk measurable_id) hE
  have hG a : MeasurableSet (G a) := (measurableSet_singleton a).prod (hF a)
  have hpart : E = ⋃ a ∈ (Finset.univ : Finset α), G a := by
    ext ⟨a,b⟩
    simp [G, F, Set.mem_prod, Set.mem_preimage]
  have hd : (↑(Finset.univ : Finset α) : Set α).PairwiseDisjoint G := by
    intro a _ b _ hab
    refine Set.disjoint_left.mpr ?_
    intro z ha hb
    exact hab ((Set.mem_singleton_iff.mp ha.1).symm.trans (Set.mem_singleton_iff.mp hb.1))
  have hslice (a : α) : μ.real (G a) =
      if a ∈ choices then ν.real (F a) / (choices.card : ℝ) else 0 := by
    have hu : uniformOn (choices : Set α) ({a} : Set α) = ↑(choices ∩ {a}).card / (choices.card : ENNReal) := by
      simpa only [Finset.coe_singleton] using (uniformOn_apply_finset (s := choices) (t := {a}))
    change ((uniformOn (choices : Set α)).prod ν).real (({a} : Set α) ×ˢ F a) = _
    rw [measureReal_prod_prod, Measure.real, hu, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]
    by_cases ha : a ∈ choices
    · rw [if_pos ha, Finset.inter_comm, Finset.singleton_inter_of_mem ha, Finset.card_singleton, Nat.cast_one]
      ring
    · rw [if_neg ha, Finset.inter_comm, Finset.singleton_inter_of_notMem ha]
      simp
  change μ.real E = _
  calc
    μ.real E = ∑ a : α, μ.real (G a) := by
      change (μ E).toReal = ∑ a : α, (μ (G a)).toReal
      rw [hpart, measure_biUnion_finset hd (fun a _ => hG a)]
      exact ENNReal.toReal_sum (fun a _ => measure_ne_top μ (G a))
    _ = ∑ a : α, if a ∈ choices then ν.real (F a) / (choices.card : ℝ) else 0 :=
      Finset.sum_congr rfl fun a _ => hslice a
    _ = _ := by rw [← Finset.sum_filter, ← Finset.sum_div]; simp [F]

end OMA.S_mo_290624

open OMA.S_mo_290624

theorem OMA.solution : type_of% @OMA.S_mo_290624.main := by
  intro n k hn hk t choices μ rows hrows rowSum
  letI : MeasurableSpace (Finset (UpperCell n)) := ⊤
  haveI : MeasurableSingletonClass (Finset (UpperCell n)) := ⟨fun _ => trivial⟩
  have hchoices : choices.Nonempty := by
    apply Finset.powersetCard_nonempty.mpr
    rwa [Finset.card_univ, oma_card]
  haveI : IsProbabilityMeasure (uniformOn (choices : Set (Finset (UpperCell n)))) :=
    isProbabilityMeasure_uniformOn choices.finite_toSet hchoices
  haveI : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure ((uniformOn (choices : Set (Finset (UpperCell n)))).prod (cubeLaw (UpperCell n)))
    infer_instance
  let hi := fun ω => rows.sup' hrows (rowSum ω)
  let lo := fun ω => rows.inf' hrows (rowSum ω)
  have hhi : Measurable hi := by
    apply measurable_of_Iic
    intro c
    have he : hi ⁻¹' Set.Iic c = ⋂ i : Fin n, {ω | rowSum ω i ≤ c} := by
      ext ω
      simp [hi, Finset.sup'_le_iff, rows]
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_le (oma_rows_meas i) measurable_const
  have hlo : Measurable lo := by
    apply measurable_of_Ioi
    intro c
    have he : lo ⁻¹' Set.Ioi c = ⋂ i : Fin n, {ω | c < rowSum ω i} := by
      ext ω
      simp [lo, Finset.lt_inf'_iff, rows]
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (oma_rows_meas i)
  haveI : IsProbabilityMeasure (Measure.map hi μ) :=
    ⟨by rw [Measure.map_apply hhi MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  haveI : IsProbabilityMeasure (Measure.map lo μ) :=
    ⟨by rw [Measure.map_apply hlo MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let A := fun s : Finset (UpperCell n) => {x : FreeCell s → ℝ | ∀ i, freeSum s x i ≤ t - (fixedDegree s i : ℝ)}
  let B := fun s : Finset (UpperCell n) => {x : FreeCell s → ℝ | ∀ i, t - (fixedDegree s i : ℝ) < freeSum s x i}
  have hA s : MeasurableSet (A s) := by
    rw [show A s = ⋂ i : Fin n, {x | freeSum s x i ≤ t - (fixedDegree s i : ℝ)} by ext x; simp [A]]
    exact MeasurableSet.iInter fun i => measurableSet_le (oma_free_meas s i) measurable_const
  have hB s : MeasurableSet (B s) := by
    rw [show B s = ⋂ i : Fin n, {x | t - (fixedDegree s i : ℝ) < freeSum s x i} by ext x; simp [B]]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (oma_free_meas s i)
  have hsliceA s : Prod.mk s ⁻¹' (hi ⁻¹' Set.Iic t) = (fun x e => x (e : FreeCell s).val) ⁻¹' A s := by
    ext x
    change rows.sup' hrows (rowSum (s,x)) ≤ t ↔ ∀ i, freeSum s (fun e => x e.val) i ≤ t - (fixedDegree s i : ℝ)
    rw [Finset.sup'_le_iff]
    simp only [rows, Finset.mem_univ, true_implies, rowSum, oma_row, add_comm (↑(fixedDegree s _) : ℝ), le_sub_iff_add_le]
  have hsliceB s : Prod.mk s ⁻¹' (lo ⁻¹' Set.Ioi t) = (fun x e => x (e : FreeCell s).val) ⁻¹' B s := by
    ext x
    change t < rows.inf' hrows (rowSum (s,x)) ↔ ∀ i, t - (fixedDegree s i : ℝ) < freeSum s (fun e => x e.val) i
    rw [Finset.lt_inf'_iff]
    simp only [rows, Finset.mem_univ, true_implies, rowSum, oma_row, add_comm (↑(fixedDegree s _) : ℝ), sub_lt_iff_lt_add]
  change cdf (Measure.map hi μ) t = _ ∧ cdf (Measure.map lo μ) t = _
  constructor
  · rw [cdf_eq_real, map_measureReal_apply hhi measurableSet_Iic,
      oma_average _ choices _ (hhi measurableSet_Iic)]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    rw [hsliceA, (oma_proj s).measureReal_preimage (hA s).nullMeasurableSet]
  · rw [cdf_eq_real, map_measureReal_apply hlo measurableSet_Iic]
    have hc : lo ⁻¹' Set.Iic t = (lo ⁻¹' Set.Ioi t)ᶜ := by
      rw [← Set.preimage_compl, Set.compl_Ioi]
    rw [hc, probReal_compl_eq_one_sub (hlo measurableSet_Ioi),
      oma_average _ choices _ (hlo measurableSet_Ioi)]
    congr 2
    apply Finset.sum_congr rfl
    intro s _
    rw [hsliceB, (oma_proj s).measureReal_preimage (hB s).nullMeasurableSet]