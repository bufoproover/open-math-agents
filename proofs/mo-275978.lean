import OMAStatements.S_mo_275978

open OMA.S_mo_275978
open Set Metric Filter
open scoped Topology BigOperators

namespace OMA275978

noncomputable def vec (q : ℂ × ℂ) : Fin 3 → ℂ := ![q.1, q.2, 0]

noncomputable def conf : (ℂ × ℂ) →ₗ[ℂ] centeredSpace 2 where
  toFun q := ⟨![vec q, -vec q], by simp [centeredSpace, Fin.sum_univ_two]⟩
  map_add' q r := by
    apply Subtype.ext
    funext i k
    fin_cases i <;> fin_cases k <;> simp [vec] <;> ring
  map_smul' c q := by
    apply Subtype.ext
    funext i k
    fin_cases i <;> fin_cases k <;> simp [vec, smul_eq_mul]

lemma distinct (q : ℂ × ℂ) (hq : q.1 ≠ 0 ∨ q.2 ≠ 0) :
    conf q ∈ distinctConfigurations 2 := by
  intro i j hij
  suffices aux : (conf q).val 0 ≠ (conf q).val 1 by
    fin_cases i <;> fin_cases j
    · rfl
    · exact (aux hij).elim
    · exact (aux hij.symm).elim
    · rfl
  intro h
  have h0 : q.1 = -q.1 := congrFun h 0
  have h1 : q.2 = -q.2 := congrFun h 1
  rcases hq with h | h
  · apply h
    linear_combination (1/2 : ℂ) * h0
  · apply h
    linear_combination (1/2 : ℂ) * h1

abbrev Fam := UnorderedConfiguration 2 → MatrixTriple 2
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def A (F : Fam) (k : Fin 3) (q : ℂ × ℂ) : Mat :=
  fun i j => pullbackEntry F k i j (conf q)

noncomputable def D : Mat := Matrix.diagonal ![1, -1]

lemma diag_conf (q : ℂ × ℂ) (k : Fin 3) :
    Matrix.diagonal (fun i => (conf q).val i k) = vec q k • D := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, conf]

lemma A_conj (F : Fam)
    (hs : ∀ p : ↥(distinctConfigurations 2), hasJointSpectrum (F (unordered p)) p)
    (q : ℂ × ℂ) (hq : q.1 ≠ 0 ∨ q.2 ≠ 0) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ, ∀ k : Fin 3,
      A F k q = vec q k • ((↑g : Mat) * D * (↑(g⁻¹) : Mat)) := by
  have h := distinct q hq
  obtain ⟨g, hg⟩ := hs ⟨conf q, h⟩
  refine ⟨g, fun k => ?_⟩
  have he : A F k q = F (unordered ⟨conf q, h⟩) k := by
    ext i j
    simp [A, pullbackEntry, h]
  rw [he, hg k]
  change (↑g : Mat) * Matrix.diagonal (fun i => (conf q).val i k) * (↑(g⁻¹) : Mat) = _
  rw [diag_conf, Matrix.mul_smul, Matrix.smul_mul]

noncomputable def B (F : Fam) (z w : ℂ) : Mat := z⁻¹ • A F 0 (z,w)

lemma B_props (F : Fam)
    (hs : ∀ p : ↥(distinctConfigurations 2), hasJointSpectrum (F (unordered p)) p)
    {z w : ℂ} (hz : z ≠ 0) :
    B F z w * B F z w = 1 ∧ A F 1 (z,w) = w • B F z w := by
  obtain ⟨g, hg⟩ := A_conj F hs (z,w) (Or.inl hz)
  have hB : B F z w = (↑g : Mat) * D * (↑(g⁻¹) : Mat) := by
    rw [B, hg 0]
    change z⁻¹ • (z • _) = _
    rw [smul_smul, inv_mul_cancel₀ hz, one_smul]
  have hgg : (↑g : Mat) * (↑(g⁻¹) : Mat) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hgg' : (↑(g⁻¹) : Mat) * (↑g : Mat) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hD : D * D = 1 := by
    rw [D, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, by rw [hB, hg 1]; rfl⟩
  calc
    B F z w * B F z w = (↑g : Mat) * (D * ((↑(g⁻¹) : Mat) * (↑g : Mat)) * D) * (↑(g⁻¹) : Mat) := by
      simp only [hB, mul_assoc]
    _ = 1 := by rw [hgg', mul_one, hD, mul_one, hgg]

lemma B_odd (F : Fam) (z : ℂ) (hz : z ≠ 0) : B F (-z) 0 = -B F z 0 := by
  have h := distinct (z,0) (Or.inl hz)
  have hn := distinct (-z,0) (Or.inl (neg_ne_zero.mpr hz))
  have he : unordered ⟨conf (-z,0), hn⟩ = unordered ⟨conf (z,0), h⟩ := by
    apply Quotient.sound
    change Set.range (conf (-z,0)).val = Set.range (conf (z,0)).val
    have hv : vec (-z,0) = -vec (z,0) := by
      funext k
      fin_cases k <;> simp [vec]
    ext x
    constructor <;> rintro ⟨i, rfl⟩ <;> fin_cases i
    · exact ⟨1, hv.symm⟩
    · exact ⟨0, by change vec (z,0) = -vec (-z,0); rw [hv, neg_neg]⟩
    · exact ⟨1, by change -vec (-z,0) = vec (z,0); rw [hv, neg_neg]⟩
    · exact ⟨0, hv⟩
  have ha : A F 0 (-z,0) = A F 0 (z,0) := by
    ext i j
    simp [A, pullbackEntry, h, hn, he]
  simp [B, ha]

lemma slice_bound {a b : ℂ × ℂ → ℂ}
    (ha : ∀ q : ℂ × ℂ, q.1 ≠ 0 → DifferentiableAt ℂ a q)
    (hb : ∀ q : ℂ × ℂ, q.2 ≠ 0 → DifferentiableAt ℂ b q)
    (hab : ∀ z w : ℂ, z ≠ 0 → b (z,w) = w * (z⁻¹ * a (z,w))) :
    ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ‖z⁻¹ * a (z,0)‖ ≤ C := by
  have hc : IsCompact (closedBall (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hb' : ContinuousOn (fun q => ‖b q‖) (closedBall (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1) := by
    intro q hq
    have hw : ‖q.2‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hq.2
    have hne : q.2 ≠ 0 := by intro h; simp [h] at hw
    exact (hb q hne).continuousAt.norm.continuousWithinAt
  obtain ⟨C, hC⟩ := hc.bddAbove_image hb'
  refine ⟨C, fun z hz hzne => ?_⟩
  let f : ℂ → ℂ := fun w => z⁻¹ * a (z,w)
  have hf : Differentiable ℂ f := by
    intro w
    have hw : DifferentiableAt ℂ (fun t : ℂ => (z,t)) w := by fun_prop
    exact ((ha (z,w) hzne).comp w hw).const_mul _
  have hbd : ∀ w ∈ frontier (ball (0 : ℂ) 1), ‖f w‖ ≤ C := by
    intro w hw
    rw [frontier_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] at hw
    have hw' : ‖w‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hw
    have h := hC (mem_image_of_mem (fun q => ‖b q‖) (show (z,w) ∈ closedBall (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1 from ⟨ball_subset_closedBall hz, hw⟩))
    change ‖b (z,w)‖ ≤ C at h
    rw [hab z w hzne, norm_mul, hw', one_mul] at h
    exact h
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf.diffContOnCl hbd
    (subset_closure (mem_ball_self (by norm_num)))

lemma axis_limit {f : ℂ → ℂ}
    (hd : ∀ z ≠ 0, DifferentiableAt ℂ f z)
    (hb : ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ‖f z‖ ≤ C)
    (ho : ∀ z ≠ 0, f (-z) = -f z) : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  classical
  let L := limUnder (𝓝[≠] (0 : ℂ)) f
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (by norm_num)
  have he : DifferentiableOn ℂ (Function.update f 0 L) (ball 0 1) := by
    apply Complex.differentiableOn_update_limUnder_of_bddAbove hball
    · exact fun z hz => (hd z hz.2).differentiableWithinAt
    · obtain ⟨C, hC⟩ := hb
      exact ⟨C, by rintro _ ⟨z, ⟨hz, hne⟩, rfl⟩; exact hC z hz hne⟩
  have hL : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 L) :=
    continuousAt_update_same.1 (he.differentiableAt hball).continuousAt
  have hneg : Tendsto (fun z : ℂ => -z) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · simpa using ((continuous_neg.continuousAt : ContinuousAt (fun z : ℂ => -z) 0).tendsto.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ) (a := 0)] with z hz
      simpa using hz
  have hl' : Tendsto (fun z => f (-z)) (𝓝[≠] (0 : ℂ)) (𝓝 L) := hL.comp hneg
  have hn' : Tendsto (fun z => f (-z)) (𝓝[≠] (0 : ℂ)) (𝓝 (-L)) := by
    apply hL.neg.congr'
    filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ) (a := 0)] with z hz
    exact (ho z hz).symm
  have hzero : L = 0 := by
    have hh := tendsto_nhds_unique hl' hn'
    linear_combination (1/2 : ℂ) * hh
  simpa only [hzero] using hL

end OMA275978

open OMA275978

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275978.main) := by
  intro h
  rcases h 2 (by norm_num) with ⟨F, ha, hs⟩
  have hd (k : Fin 3) (i j : Fin 2) (q : ℂ × ℂ) (hq : q.1 ≠ 0 ∨ q.2 ≠ 0) :
      DifferentiableAt ℂ (fun p => A F k p i j) q := by
    exact (ha k i j (conf q) (distinct q hq)).differentiableAt.comp q
      (LinearMap.toContinuousLinearMap conf).differentiableAt
  have hlim (i j : Fin 2) : Tendsto (fun z => B F z 0 i j) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    apply axis_limit
    · intro z hz
      have hp : DifferentiableAt ℂ (fun t : ℂ => (t, (0 : ℂ))) z := by fun_prop
      have hh : DifferentiableAt ℂ (fun t => A F 0 (t,0) i j) z :=
        (hd 0 i j (z,0) (Or.inl hz)).comp z
          (f := fun t : ℂ => (t, (0 : ℂ))) (g := fun q : ℂ × ℂ => A F 0 q i j) hp
      change DifferentiableAt ℂ (fun t => t⁻¹ * A F 0 (t,0) i j) z
      exact (differentiableAt_id.inv hz).mul hh
    · exact slice_bound (fun q hq => hd 0 i j q (Or.inl hq))
        (fun q hq => hd 1 i j q (Or.inr hq))
        (fun z w hz => congrArg (fun M : Mat => M i j) (B_props F hs (w := w) hz).2)
    · intro z hz
      exact congrArg (fun M : Mat => M i j) (B_odd F z hz)
  let f : ℂ → ℂ := fun z => B F z 0 0 0 * B F z 0 0 0 + B F z 0 0 1 * B F z 0 1 0
  have h0 : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa [f] using ((hlim 0 0).mul (hlim 0 0)).add ((hlim 0 1).mul (hlim 1 0))
  have h1 : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ) (a := 0)] with z hz
    have he := congrArg (fun M : Mat => M 0 0) (B_props F hs (w := 0) hz).1
    simpa [f, Matrix.mul_apply, Fin.sum_univ_two] using he.symm
  exact zero_ne_one (tendsto_nhds_unique h0 h1)