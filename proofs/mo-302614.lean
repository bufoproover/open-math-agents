import OMAStatements.S_mo_302614

open Set Filter Bundle
open scoped Topology

namespace OMA.S_mo_302614

lemma oma_disk_limit : ∃ t : ℕ → Disk, (∀ n, t n ≠ diskZero) ∧ Tendsto t atTop (𝓝 diskZero) := by
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1 + 1)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  let t (n : ℕ) : Disk := ⟨(a n : ℂ), by
    change dist (↑(a n) : ℂ) 0 < 1
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha n)]
    dsimp [a]
    apply (div_lt_iff₀ (by positivity)).2
    have : (0 : ℝ) ≤ n := by positivity
    linarith⟩
  refine ⟨t, fun n h => (ha n).ne' ?_, ?_⟩
  · exact congrArg (fun z : Disk => (z.val : ℂ).re) h
  · apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => (a n : ℂ)) atTop (𝓝 0)
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
    have ha' : Tendsto a atTop (𝓝 0) := by
      simpa [a, Function.comp_def, Nat.cast_add, add_assoc] using h
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp ha'

lemma oma_flat {g : ℕ} {H : Disk → Type*} [∀ t, AddCommGroup (H t)]
    [TopologicalSpace (TotalSpace (IntegralFiber g) H)]
    (hH : IsIntegralLocalSystem g H) (k : H diskZero) :
    ∃ D : Set Disk, ∃ s : ∀ t, H t, IsOpen D ∧ diskZero ∈ D ∧ s diskZero = k ∧
    (∀ t ∈ D, k ≠ 0 → s t ≠ 0) ∧
    ContinuousOn (fun t => (⟨t, s t⟩ : TotalSpace (IntegralFiber g) H)) D := by
  classical
  obtain ⟨D, hD, h0, e, φ, hφ⟩ := hH diskZero
  let a := e ⟨diskZero, h0⟩ k
  let s : ∀ t, H t := fun t => if ht : t ∈ D then (e ⟨t, ht⟩).symm a else 0
  refine ⟨D, s, hD, h0, ?_, ?_, ?_⟩
  · simp [s, h0, a]
  · intro t ht hk hs
    have ha : a = 0 := by
      have h := congrArg (e ⟨t, ht⟩) hs
      simpa [s, ht] using h
    exact hk ((e ⟨diskZero, h0⟩).injective (by simpa [a] using ha))
  · rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous (fun t : D => (φ.symm (t, a)).val) :=
      continuous_subtype_val.comp (φ.symm.continuous.comp (continuous_id.prodMk continuous_const))
    convert h using 1
    funext t
    have ht : (⟨⟨t.val, s t.val⟩, t.property⟩ : {x : TotalSpace (IntegralFiber g) H // x.proj ∈ D}) = φ.symm (t, a) := by
      apply φ.injective
      rw [φ.apply_symm_apply, hφ]
      simp [s, t.property]
    exact congrArg Subtype.val ht

lemma oma_round {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → E} {w : E} (h0 : ∀ n, a n ≠ 0) (ha : Tendsto a atTop (𝓝 0))
    (hw : Tendsto (fun n => ‖a n‖⁻¹ • a n) atTop (𝓝 w)) (r : ℝ) :
    ∃ m : ℕ → ℤ, Tendsto (fun n => m n • a n) atTop (𝓝 (r • w)) := by
  let m (n : ℕ) : ℤ := ⌊r / ‖a n‖⌋
  let b (n : ℕ) : ℝ := (m n : ℝ) * ‖a n‖
  have hp (n : ℕ) : 0 < ‖a n‖ := norm_pos_iff.mpr (h0 n)
  have hnorm : Tendsto (fun n => ‖a n‖) atTop (𝓝 0) := by simpa using ha.norm
  have hb : Tendsto b atTop (𝓝 r) := by
    rw [Metric.tendsto_atTop] at hnorm ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hnorm ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hle : b n ≤ r := (le_div_iff₀ (hp n)).mp (Int.floor_le _)
    have hlt : r < b n + ‖a n‖ := by
      have h := (div_lt_iff₀ (hp n)).mp (Int.lt_floor_add_one (r / ‖a n‖))
      rwa [add_mul, one_mul] at h
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
    have hh := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hh
    linarith
  refine ⟨m, ?_⟩
  convert hb.smul hw using 1
  funext n
  rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul]
  congr 1
  exact (mul_inv_cancel_right₀ (hp n).ne' _).symm

lemma oma_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (a : ℕ → E) (h0 : ∀ n, a n ≠ 0) : ∃ w : E, ‖w‖ = 1 ∧ ∃ σ : ℕ → ℕ,
    StrictMono σ ∧ Tendsto (fun n => ‖a (σ n)‖⁻¹ • a (σ n)) atTop (𝓝 w) := by
  obtain ⟨w, hws, σ, hσ, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    (x := fun n => ‖a n‖⁻¹ • a n) (fun n => by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h0 n))])
  exact ⟨w, by simpa [Metric.mem_sphere, dist_zero_right] using hws, σ, hσ, hlim⟩

lemma oma_avoid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : E) (hw : w ≠ 0) (C : Set E) (hC : C.Countable)
    (S : Set ℝ) (hS : IsOpen S) (h0 : 0 ∈ S) : ∃ r ∈ S, r • w ∉ C := by
  classical
  have hi : Function.Injective (fun r : ℝ => r • w) := by
    intro x y h
    change x • w = y • w at h
    have hh : (x - y) • w = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right hw)
  have hc : ((fun r : ℝ => r • w) ⁻¹' C).Countable := hC.preimage hi
  by_contra! h
  have hh : S ⊆ (fun r : ℝ => r • w) ⁻¹' C := fun r hr => h r hr
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS 0 h0
  have hI : Ioo (-ε) ε ⊆ Metric.ball (0 : ℝ) ε := by
    intro x hx
    simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hx
  have hh' := hc.mono (hI.trans (hball.trans hh))
  have hn : ¬ (Ioo (-ε) ε).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, not_le, Cardinal.mk_Ioo_real (by linarith : -ε < ε)]
    exact Cardinal.cantor _
  exact hn hh'

lemma oma_unique {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {q : X → Y}
    (hq : Continuous q) {U : Set Y} (hU : IsOpen U) (hT : T2Space U)
    {x y : X} (hx : q x ∈ U) (hy : q y ∈ U) {a b : ℕ → X}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y))
    (hab : ∀ᶠ n in atTop, q (a n) = q (b n)) : q x = q y := by
  classical
  have hqa : Tendsto (q ∘ a) atTop (𝓝 (q x)) := hq.continuousAt.tendsto.comp ha
  have hqb : Tendsto (q ∘ b) atTop (𝓝 (q y)) := hq.continuousAt.tendsto.comp hb
  let c (n : ℕ) : U := if h : q (a n) ∈ U then ⟨q (a n), h⟩ else ⟨q x, hx⟩
  have he : (fun n => (c n).val) =ᶠ[atTop] q ∘ a := by
    filter_upwards [hqa.eventually (hU.mem_nhds hx)] with n hn
    simp [c, show q (a n) ∈ U from hn]
  have hca : Tendsto c atTop (𝓝 (⟨q x, hx⟩ : U)) :=
    tendsto_subtype_rng.mpr (hqa.congr' he.symm)
  have hcb : Tendsto c atTop (𝓝 (⟨q y, hy⟩ : U)) :=
    tendsto_subtype_rng.mpr (hqb.congr' (he.trans hab).symm)
  exact congrArg Subtype.val (tendsto_nhds_unique hca hcb)

lemma oma_qeq {g : ℕ} {H V : Disk → Type*} [∀ t, AddCommGroup (H t)]
    [∀ t, AddCommGroup (V t)] (f : ∀ t, H t →ₗ[ℤ] V t) (t : Disk) (x y : V t) :
    Quotient.mk (orbitSetoid (g := g) f) ⟨t, x⟩ = Quotient.mk (orbitSetoid (g := g) f) ⟨t, y⟩ ↔
      x - y ∈ LinearMap.range (f t) := by
  rw [Quotient.eq]
  change (⟨t, Submodule.Quotient.mk x⟩ : Σ t : Disk, V t ⧸ LinearMap.range (f t)) =
    ⟨t, Submodule.Quotient.mk y⟩ ↔ _
  simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Submodule.Quotient.eq]

end OMA.S_mo_302614

open OMA.S_mo_302614

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_302614.main := by
  classical
  intro g V _ _ _ _ _ _ _ _ H _ _ hH f hf hI hK hL hS v U hU hv hT
  let E := ComplexFiber g
  let e := trivializationAt E V diskZero
  have he0 : diskZero ∈ e.baseSet := mem_baseSet_trivializationAt E V diskZero
  let L (t : Disk) (ht : t ∈ e.baseSet) := e.linearEquivAt ℂ t ht
  have hcoord (t : Disk) (ht : t ∈ e.baseSet) (u : V t) :
      (e ⟨t, u⟩).2 = L t ht u := (e.linearEquivAt_apply t ht u).symm
  have hsymm (t : Disk) (ht : t ∈ e.baseSet) (z : E) :
      e.symm t z = (L t ht).symm z := (e.linearEquivAt_symm_apply t ht z).symm
  let G (z : Disk × E) : TotalSpace E V := ⟨z.1, e.symm z.1 z.2⟩
  have hG (z : E) : ContinuousAt G (diskZero, z) :=
    e.continuousOn_symm.continuousAt ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨he0, mem_univ z⟩)
  let q := Quotient.mk (orbitSetoid (g := g) f)
  have hq : Continuous q := continuous_quotient_mk'
  obtain ⟨K⟩ := hK
  let k := K.symm 1
  have hk : (k : H diskZero) ≠ 0 := by
    intro h
    have h' : k = 0 := Subtype.ext h
    have hh := congrArg K h'
    simp [k] at hh
  have hk0 : f diskZero k = 0 := k.property
  obtain ⟨D, s, hD, hD0, hs0, hsn, hs⟩ := oma_flat hH (k : H diskZero)
  let F (t : Disk) : TotalSpace E V := ⟨t, f t (s t)⟩
  have hF : ContinuousAt F diskZero := (hf D s hD hs).continuousOn.continuousAt (hD.mem_nhds hD0)
  have hF0 : f diskZero (s diskZero) = 0 := by rw [hs0, hk0]
  let A (t : Disk) : E := (e (F t)).2
  have hEc : ContinuousAt e (F diskZero) :=
    e.continuousOn.continuousAt (e.open_source.mem_nhds (e.coe_mem_source.mpr he0))
  have hAc : ContinuousAt A diskZero := continuous_snd.continuousAt.comp (hEc.comp hF)
  have hA0 : A diskZero = 0 := by
    change (e ⟨diskZero, f diskZero (s diskZero)⟩).2 = 0
    rw [hcoord diskZero he0, hF0, map_zero]
  obtain ⟨u, hu0, hu⟩ := oma_disk_limit
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually ((hD.inter e.open_baseSet).mem_nhds ⟨hD0, he0⟩))
  let t (n : ℕ) := u (n + N)
  have ht (n : ℕ) : t n ∈ D ∩ e.baseSet := hN _ (by omega)
  have htl : Tendsto t atTop (𝓝 diskZero) := hu.comp (tendsto_add_atTop_nat N)
  let a (n : ℕ) := A (t n)
  have ha0 (n : ℕ) : a n ≠ 0 := by
    change (e ⟨t n, f (t n) (s (t n))⟩).2 ≠ 0
    rw [hcoord (t n) (ht n).2, ← (L (t n) (ht n).2).map_zero]
    intro h
    exact hsn _ (ht n).1 hk (hI _ (hu0 _) ((L (t n) (ht n).2).injective h |>.trans (map_zero (f (t n))).symm))
  have hal : Tendsto a atTop (𝓝 0) := hA0 ▸ hAc.tendsto.comp htl
  obtain ⟨w, hw, σ, hσ, hσl⟩ := oma_direction a ha0
  have hwn : w ≠ 0 := by intro h; simp [h] at hw
  let p := L diskZero he0 v
  have hv' : q (G (diskZero, p)) ∈ U := by
    change q ⟨diskZero, e.symm diskZero p⟩ ∈ U
    rw [hsymm diskZero he0, LinearEquiv.symm_apply_apply]
    exact hv
  let c (r : ℝ) := q (G (diskZero, p + r • w))
  have hp : Continuous (fun r : ℝ => (diskZero, p + r • w)) := by fun_prop
  have hc : Continuous c := by
    apply continuous_iff_continuousAt.mpr
    intro r
    have hGc : ContinuousAt (G ∘ (fun u : ℝ => (diskZero, p + u • w))) r :=
      (hG (p + r • w)).comp_of_eq (hp.continuousAt (x := r)) rfl
    exact hq.continuousAt.comp_of_eq hGc rfl
  let C := Set.range (fun j : H diskZero => L diskZero he0 (f diskZero j))
  have hC : C.Countable := by
    obtain ⟨B, _, hB, ε, _, _⟩ := hH diskZero
    let : Countable (H diskZero) := (ε ⟨diskZero, hB⟩).injective.countable
    exact Set.countable_range _
  have hc0 : 0 ∈ c ⁻¹' U := by simpa [c] using hv'
  obtain ⟨r, hr, hrC⟩ := oma_avoid w hwn C hC (c ⁻¹' U) (hU.preimage hc) hc0
  obtain ⟨m, hm⟩ := oma_round (a := a ∘ σ) (fun n => ha0 (σ n))
    (hal.comp hσ.tendsto_atTop) hσl r
  let x (n : ℕ) := G (t (σ n), p)
  let y (n : ℕ) := G (t (σ n), p + m n • a (σ n))
  have htx := htl.comp hσ.tendsto_atTop
  have hx : Tendsto x atTop (𝓝 (G (diskZero, p))) :=
    (hG p).tendsto.comp (htx.prodMk_nhds tendsto_const_nhds)
  have hy : Tendsto y atTop (𝓝 (G (diskZero, p + r • w))) :=
    (hG _).tendsto.comp (htx.prodMk_nhds (tendsto_const_nhds.add hm))
  have hxy : ∀ᶠ n in atTop, q (x n) = q (y n) := .of_forall fun n => by
    have hb := (ht (σ n)).2
    apply Eq.symm
    apply (oma_qeq f (t (σ n)) _ _).mpr
    refine ⟨m n • s (t (σ n)), ?_⟩
    rw [map_zsmul]
    change m n • f (t (σ n)) (s (t (σ n))) =
      e.symm (t (σ n)) (p + m n • a (σ n)) - e.symm (t (σ n)) p
    rw [hsymm _ hb, hsymm _ hb, map_add, map_zsmul, add_sub_cancel_left]
    congr 1
    apply (L _ hb).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (hcoord _ hb _).symm
  have heq := oma_unique hq hU hT hv' hr hx hy hxy
  obtain ⟨j, hj⟩ := (oma_qeq f diskZero _ _).mp heq.symm
  apply hrC
  refine ⟨j, ?_⟩
  change f diskZero j = e.symm diskZero (p + r • w) - e.symm diskZero p at hj
  rw [hsymm _ he0, hsymm _ he0] at hj
  have hh := congrArg (L diskZero he0) hj
  simpa only [map_sub, LinearEquiv.apply_symm_apply, add_sub_cancel_left] using hh