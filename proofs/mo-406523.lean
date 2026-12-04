import OMAStatements.S_mo_406523

open OMA.S_mo_406523 Filter
open scoped ContDiff Topology

lemma OMA.waveLinearLaplacian (L : Space 3 →L[ℝ] ℝ) (x : Space 3) :
    Laplacian.laplacian (L : Space 3 → ℝ) x = 0 := by
  have hL : fderiv ℝ (L : Space 3 → ℝ) = fun _ => L := funext fun _ => L.fderiv
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
  simp [bilinearIteratedFDerivTwo, hL]

lemma OMA.waveFirst (a t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => s⁻¹ * a) ((-(t ^ 2)⁻¹) * a) t := by
  exact (hasDerivAt_inv ht).mul_const a

lemma OMA.waveSecond (a t : ℝ) (ht : t ≠ 0) :
    iteratedDeriv 2 (fun s : ℝ => s⁻¹ * a) t = 2 * t⁻¹ ^ 3 * a := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have he : (fun s : ℝ => -(s⁻¹ ^ 2) * a) =ᶠ[𝓝 t] deriv (fun s : ℝ => s⁻¹ * a) := by
    filter_upwards [eventually_ne_nhds ht] with s hs
    rw [(OMA.waveFirst a s hs).deriv, inv_pow]
  rw [← he.deriv_eq]
  convert ((((hasDerivAt_inv ht).pow 2).neg).mul_const a).deriv using 1
  norm_num [← inv_pow]
  ring

lemma OMA.waveExample (L : Space 3 →L[ℝ] ℝ) :
    IsWaveSolution (2 / 3 : ℝ) (fun t x => t⁻¹ * L x) := by
  constructor
  · apply ContDiffOn.mul
    · exact contDiff_fst.contDiffOn.inv (fun z hz => ne_of_gt hz)
    · exact (L.contDiff.comp contDiff_snd).contDiffOn
  · intro t ht x
    rw [OMA.waveSecond _ _ ht.ne', (OMA.waveFirst _ _ ht.ne').deriv]
    change _ + _ - _ * Laplacian.laplacian ((t⁻¹ • L : Space 3 →L[ℝ] ℝ) : Space 3 → ℝ) x = 0
    rw [OMA.waveLinearLaplacian]
    norm_num [div_eq_mul_inv, ← inv_pow]
    ring

lemma OMA.waveNoDecay (L : Space 3 →L[ℝ] ℝ) (v : Space 3) (hv : L v = 1) :
    ¬ HasDecay (2 / 3 : ℝ) (fun t x => t⁻¹ * L x) := by
  intro h
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp h
  change ∀ᶠ z in comap (Prod.fst : ℝ × Space 3 → ℝ) atTop, _ at hc
  obtain ⟨T, hT⟩ := eventually_atTop.mp (Filter.eventually_comap.mp hc)
  let t := max T 1
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_right T 1)
  let b := c * ‖Real.rpow t (-((2 / 3 : ℝ) * ((3 : ℝ) + 1) / 2))‖
  let x : Space 3 := ((|b| + 1) * t ^ 2) • v
  have hx : L x = (|b| + 1) * t ^ 2 := by simp [x, hv]
  have hh := hT t (le_max_left T 1) (t, x) rfl
  change ‖deriv (fun u : ℝ => u⁻¹ * L x) t‖ ≤ b at hh
  rw [(OMA.waveFirst _ _ ht.ne').deriv, hx] at hh
  have he : -((t ^ 2)⁻¹) * ((|b| + 1) * t ^ 2) = -(|b| + 1) := by
    field_simp [ht.ne']
  rw [he, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |b| + 1)] at hh
  linarith [le_abs_self b]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406523.main) := by
  intro h
  let L : Space 3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let v : Space 3 := EuclideanSpace.single 0 1
  have hv : L v = 1 := by simp [L, v]
  exact OMA.waveNoDecay L v hv ((h 3 (2 / 3) (by norm_num [Set.mem_Ioo])).1 _ (OMA.waveExample L))
