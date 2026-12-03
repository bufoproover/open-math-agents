import OMAStatements.S_mo_449939

namespace OMA.S_mo_449939
open MeasureTheory Set Topology Metric Filter Function
variable {Y : Type*} [MetricSpace Y]
abbrev Iso (Y : Type*) [MetricSpace Y] := IsometryEquiv Y Y

def isoPair (e : Iso Y) : (Y → Y) × (Y → Y) := (e, e.symm)

instance : TopologicalSpace (Iso Y) := TopologicalSpace.induced isoPair inferInstance

lemma isoPair_cont : Continuous (isoPair (Y := Y)) := continuous_induced_dom

lemma isoForward (x : Y) : Continuous (fun e : Iso Y => e x) :=
  (continuous_apply x).comp (continuous_fst.comp isoPair_cont)

lemma isoBackward (x : Y) : Continuous (fun e : Iso Y => e.symm x) :=
  (continuous_apply x).comp (continuous_snd.comp isoPair_cont)

lemma isoEval : Continuous (fun p : Iso Y × Y => p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₁ := (Metric.tendsto_nhds.mp (((isoForward p.2).comp continuous_fst).continuousAt (x := p))) (ε / 2) (by positivity)
  have h₂ := (Metric.tendsto_nhds.mp (continuous_snd.continuousAt (x := p))) (ε / 2) (by positivity)
  filter_upwards [h₁,h₂] with q hq₁ hq₂
  change dist (q.1 p.2) (p.1 p.2) < ε / 2 at hq₁
  calc
    dist (q.1 q.2) (p.1 p.2) ≤ dist (q.1 q.2) (q.1 p.2) + dist (q.1 p.2) (p.1 p.2) := dist_triangle ..
    _ = dist q.2 p.2 + dist (q.1 p.2) (p.1 p.2) := by rw [q.1.dist_eq]
    _ < ε := by linarith

lemma isoContinuous {X : Type*} [TopologicalSpace X] (f : X → Iso Y)
    (h₁ : ∀ x, Continuous (fun z => f z x))
    (h₂ : ∀ x, Continuous (fun z => (f z).symm x)) : Continuous f := by
  apply continuous_induced_rng.mpr
  exact (continuous_pi h₁).prodMk (continuous_pi h₂)

lemma isoInv_cont : Continuous (fun e : Iso Y => e⁻¹) := by
  apply isoContinuous _ isoBackward
  intro x
  change Continuous (fun e : Iso Y => e.symm.symm x)
  simpa only [IsometryEquiv.symm_symm] using isoForward x

instance : IsTopologicalGroup (Iso Y) where
  continuous_mul := by
    apply isoContinuous
    · intro x
      exact isoEval.comp (continuous_fst.prodMk ((isoForward x).comp continuous_snd))
    · intro x
      exact isoEval.comp ((isoInv_cont.comp continuous_snd).prodMk ((isoBackward x).comp continuous_fst))
  continuous_inv := isoInv_cont

lemma isoPair_emb : IsEmbedding (isoPair (Y := Y)) := by
  refine ⟨⟨rfl⟩, ?_⟩
  intro a b h
  ext x
  exact congrFun (congrArg Prod.fst h) x

instance : T2Space (Iso Y) := isoPair_emb.t2Space

lemma isoPair_closed : IsClosed (range (isoPair (Y := Y))) := by
  have he : range (isoPair (Y := Y)) = ⋂ x : Y, ⋂ y : Y,
      {p : (Y → Y) × (Y → Y) | dist (p.1 x) y = dist x (p.2 y)} := by
    ext p
    simp only [mem_range, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨e, rfl⟩ x y
      change dist (e x) y = dist x (e.symm y)
      conv_lhs => rw [← e.apply_symm_apply y, e.dist_eq]
    · intro hp
      have hl (x : Y) : p.2 (p.1 x) = x := (dist_eq_zero.mp (by simpa using (hp x (p.1 x)).symm)).symm
      have hr (y : Y) : p.1 (p.2 y) = y := dist_eq_zero.mp (by simpa using hp (p.2 y) y)
      refine ⟨⟨⟨p.1, p.2, hl, hr⟩, Isometry.of_dist_eq ?_⟩, rfl⟩
      intro x y
      simpa [hl] using hp x (p.1 y)
  rw [he]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
    (((continuous_apply x).comp continuous_fst).dist continuous_const)
    (continuous_const.dist ((continuous_apply y).comp continuous_snd))

lemma isoBall [ProperSpace Y] (o : Y) (r : ℝ) :
    IsCompact {e : Iso Y | dist (e o) o ≤ r} := by
  let s : Set (Y → Y) := {f | ∀ x, f x ∈ closedBall o (dist x o + r)}
  have hs : IsCompact s := isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  have hc : IsCompact ((s ×ˢ s) ∩ range (isoPair (Y := Y))) :=
    (hs.prod hs).inter_right isoPair_closed
  have hi : IsCompact (isoPair ⁻¹' ((s ×ˢ s) ∩ range (isoPair (Y := Y)))) := by
    apply isoPair_emb.isCompact_iff.mpr
    rwa [image_preimage_eq_inter_range, inter_assoc, inter_self]
  refine hi.of_isClosed_subset (isClosed_le ((isoForward o).dist continuous_const) continuous_const) ?_
  intro e he
  change dist (e o) o ≤ r at he
  refine ⟨⟨?_, ?_⟩, mem_range_self e⟩
  · intro x
    change dist (e x) o ≤ _
    exact (dist_triangle (e x) (e o) o).trans (by rw [e.dist_eq]; linarith)
  · intro x
    change dist (e.symm x) o ≤ _
    rw [← e.dist_eq (e.symm x) o, e.apply_symm_apply]
    exact (dist_triangle x o (e o)).trans (by rw [dist_comm o]; linarith)

instance [ProperSpace Y] [Nonempty Y] : LocallyCompactSpace (Iso Y) := by
  let o : Y := Classical.choice inferInstance
  apply (isoBall o 1).locallyCompactSpace_of_mem_nhds_of_group (x := (1 : Iso Y))
  apply mem_of_superset (IsOpen.mem_nhds (isOpen_lt ((isoForward o).dist continuous_const) continuous_const) (show dist ((1 : Iso Y) o) o < 1 by change dist o o < 1; simp))
  intro e he
  exact show dist (e o) o ≤ 1 from (show dist (e o) o < 1 from he).le

instance : MeasurableSpace (Iso Y) := borel _
instance : BorelSpace (Iso Y) := ⟨rfl⟩

lemma isoCompactPair [ProperSpace Y] (o : Y) (K L : Set Y)
    (hK : IsCompact K) (hL : IsCompact L) :
    ∃ T : Set (Iso Y), IsCompact T ∧ ∀ (e : Iso Y) (y : Y), y ∈ K → e y ∈ L → e ∈ T := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall o
  obtain ⟨s, hs⟩ := hL.isBounded.subset_closedBall o
  refine ⟨_, isoBall o (r + s), fun e y hy he => ?_⟩
  change dist (e o) o ≤ r + s
  calc
    dist (e o) o ≤ dist (e o) (e y) + dist (e y) o := dist_triangle ..
    _ ≤ r + s := by
      rw [e.dist_eq, dist_comm o y]
      exact add_le_add (hr hy) (hs he)

variable {Γ : Subgroup (Equiv.Perm Y)}

def latIso [IsIsometricSMul (↥Γ) Y] : ↥Γ →* Iso Y where
  toFun γ := ⟨γ.val, isometry_smul Y γ⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

lemma isoTransport (o : Y) [IsIsometricSMul (↥Γ) Y] [ProperlyDiscontinuousSMul (↥Γ) Y]
    (K L : Set (Iso Y)) (hK : IsCompact K) (hL : IsCompact L) :
    {γ : ↥Γ | ((fun g => latIso γ * g) '' K ∩ L).Nonempty}.Finite := by
  apply (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := ↥Γ)
    (hK.image (isoForward o)) (hL.image (isoForward o))).subset
  rintro γ ⟨_, ⟨g, hg, rfl⟩, h⟩
  exact ⟨(latIso γ * g) o, ⟨g o, ⟨g, hg, rfl⟩, rfl⟩, ⟨_, h, rfl⟩⟩

def liftCut [ProperSpace Y] (c : CompactlySupportedContinuousMap Y ℝ) (y : Y) :
    CompactlySupportedContinuousMap (Iso Y) ℝ := by
  refine ⟨⟨fun e => c (e y), c.continuous.comp (isoForward y)⟩, ?_⟩
  obtain ⟨K, hK, h⟩ := isoCompactPair y {y} (tsupport c) isCompact_singleton c.hasCompactSupport.isCompact
  exact HasCompactSupport.intro hK (fun e he => notMem_support.mp (fun hn =>
    he (h e y (mem_singleton y) (subset_closure hn))))

lemma cutFinite [ProperlyDiscontinuousSMul (↥Γ) Y] (f : Y → ℝ)
    (hf : HasCompactSupport f) {K : Set Y} (hK : IsCompact K) :
    ∃ s : Finset (↥Γ), ∀ y ∈ K, ∀ γ ∉ s, f (γ • y) = 0 := by
  classical
  let h := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := ↥Γ) hK hf.isCompact
  refine ⟨h.toFinset, fun y hy γ hγ => ?_⟩
  by_contra hn
  apply hγ
  exact h.mem_toFinset.mpr ⟨γ • y, ⟨y, hy, rfl⟩, subset_closure hn⟩

lemma cutSummable [ProperlyDiscontinuousSMul (↥Γ) Y] (f : Y → ℝ)
    (hf : HasCompactSupport f) (y : Y) : Summable (fun γ : ↥Γ => f (γ • y)) := by
  obtain ⟨s, hs⟩ := cutFinite (Γ := Γ) f hf (isCompact_singleton (x := y))
  exact summable_of_ne_finset_zero (hs y (mem_singleton y))

lemma cutExists [ProperSpace Y] (o : Y) (hΓ : IsLattice Γ) :
    ∃ c : CompactlySupportedContinuousMap Y ℝ, (∀ y, 0 ≤ c y) ∧
      ∀ y : Y, (∑' γ : ↥Γ, c (γ • y)) = 1 := by
  classical
  let := hΓ.1
  let := hΓ.2.1
  let := hΓ.2.2
  let m : Y → OrbitSpace Γ := Quotient.mk (MulAction.orbitRel (↥Γ) Y)
  let U (n : ℕ) := m '' ball o (n : ℝ)
  have hcov : (univ : Set (OrbitSpace Γ)) ⊆ ⋃ n, U n := by
    intro q _
    obtain ⟨n, hn⟩ := exists_nat_gt (dist q.out o)
    exact mem_iUnion.mpr ⟨n, q.out, hn, Quotient.out_eq' q⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun n => isOpenMap_quotient_mk'_mul (Γ := ↥Γ) (T := Y) _ isOpen_ball) hcov
  let R : ℝ := (s.sup id : ℕ)
  have hhit (y : Y) : ∃ γ : ↥Γ, dist (γ • y) o < R := by
    have hy := hs (mem_univ (m y))
    simp only [mem_iUnion] at hy
    obtain ⟨n, hn, z, hz, hz'⟩ := hy
    obtain ⟨γ, hγ⟩ : z ∈ MulAction.orbit (↥Γ) y := Quotient.exact hz'
    change γ • y = z at hγ
    refine ⟨γ, ?_⟩
    rw [hγ]
    exact (show dist z o < (n : ℝ) from hz).trans_le (Nat.cast_le.mpr (Finset.le_sup (f := id) hn))
  let f : Y → ℝ := fun y => max 0 (R - dist y o)
  have hf : Continuous f := continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hk : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall o R) (by
    intro y hy
    exact max_eq_left (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hy))))
  let S : Y → ℝ := fun y => ∑' γ : ↥Γ, f (γ • y)
  have hS : Continuous S := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨t, ht⟩ := cutFinite (Γ := Γ) f hk (isCompact_closedBall y 1)
    have hcont : Continuous (fun z : Y => ∑ γ ∈ t, f (γ • z)) :=
      continuous_finsetSum _ (fun γ _ => hf.comp (isometry_smul Y γ).continuous)
    refine hcont.continuousAt.congr ?_
    filter_upwards [closedBall_mem_nhds y zero_lt_one] with z hz
    exact (tsum_eq_sum (ht z hz)).symm
  have hp (y : Y) : 0 < S y := by
    obtain ⟨γ, hγ⟩ := hhit y
    exact (lt_of_lt_of_le (sub_pos.mpr hγ) (le_max_right _ _)).trans_le
      ((cutSummable f hk y).le_tsum γ (fun i _ => le_max_left _ _))
  have hinv (γ : ↥Γ) (y : Y) : S (γ • y) = S y := by
    simpa [S, mul_smul] using (Equiv.mulRight γ).tsum_eq (fun a : ↥Γ => f (a • y))
  let c : Y → ℝ := fun y => f y / S y
  have hc : HasCompactSupport c := HasCompactSupport.intro hk.isCompact (by
    intro y hy
    change f y / S y = 0
    rw [show f y = 0 from notMem_support.mp (fun h => hy (subset_closure h)), zero_div])
  refine ⟨⟨⟨c, hf.div hS fun y => (hp y).ne'⟩, hc⟩, ?_, ?_⟩
  · intro y
    exact div_nonneg (le_max_left _ _) (hp y).le
  · intro y
    change (∑' γ : ↥Γ, f (γ • y) / S (γ • y)) = 1
    simp_rw [hinv, tsum_div_const]
    exact div_self (hp y).ne'

lemma cutApply [MeasurableSpace Y] {μ : Measure Y} {ν : OrbitMeasure Γ}
    (hν : IsQuotientMeasure Γ μ ν) (c : CompactlySupportedContinuousMap Y ℝ)
    (hc : ∀ y : Y, (∑' γ : ↥Γ, c (γ • y)) = 1)
    (φ : Y → ℝ) (hφ : Continuous φ) (hi : ∀ γ : ↥Γ, ∀ y : Y, φ (γ • y) = φ y) :
    quotientAverage Γ ν φ = (∫ y, c y * φ y ∂μ) / (∫ y, c y ∂μ) := by
  let : MeasurableSpace (OrbitSpace Γ) := borel (OrbitSpace Γ)
  let d : CompactlySupportedContinuousMap Y ℝ :=
    ⟨⟨fun y => c y * φ y, c.continuous.mul hφ⟩, c.hasCompactSupport.mul_right⟩
  have hn := hν.2 d
  have hd := hν.2 c
  change (∫ q : OrbitSpace Γ, (∑' γ : ↥Γ, c (γ • q.out) * φ (γ • q.out)) ∂ν) = _ at hn
  simp_rw [hi, tsum_mul_right, hc, one_mul] at hn
  simp_rw [hc, integral_const, smul_eq_mul, mul_one] at hd
  unfold quotientAverage
  rw [← hd, hn]
  rfl

section Haar
variable {H G : Type*} [Group H] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

lemma haarCutFormula (ρ : H →* G)
    (ht : ∀ (K L : Set G), IsCompact K → IsCompact L →
      {γ : H | ((fun g => ρ γ * g) '' K ∩ L).Nonempty}.Finite)
    (m : Measure G) [IsFiniteMeasureOnCompacts m]
    (a b : CompactlySupportedContinuousMap G ℝ)
    (hb : ∀ g, (∑' γ, b (ρ γ * g)) = 1) :
    (∫ g, a g ∂m) = ∑' γ, ∫ g, a g * b (ρ γ * g) ∂m := by
  classical
  have ht' := ht _ _ a.hasCompactSupport.isCompact b.hasCompactSupport.isCompact
  let s := ht'.toFinset
  have hz : ∀ γ ∉ s, ∀ g, a g * b (ρ γ * g) = 0 := by
    intro γ hγ g
    by_contra h
    refine hγ (ht'.mem_toFinset.mpr ⟨ρ γ * g, ⟨g, subset_closure ?_, rfl⟩, subset_closure ?_⟩)
    · exact fun he => h (by rw [show a g = 0 from he, zero_mul])
    · exact fun he => h (by rw [show b (ρ γ * g) = 0 from he, mul_zero])
  rw [tsum_eq_sum (s := s) (fun γ hγ => by simp_rw [hz γ hγ]; exact integral_zero _ _)]
  rw [← integral_finsetSum]
  · congr 1
    funext g
    have hh : (∑' γ : H, a g * b (ρ γ * g)) = ∑ γ ∈ s, a g * b (ρ γ * g) :=
      tsum_eq_sum (fun γ hγ => hz γ hγ g)
    rw [← hh, tsum_mul_left, hb, mul_one]
  · intro γ _
    exact (a.continuous.mul (b.continuous.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      a.hasCompactSupport.mul_right

lemma haarCutUnique (ρ : H →* G)
    (ht : ∀ (K L : Set G), IsCompact K → IsCompact L →
      {γ : H | ((fun g => ρ γ * g) '' K ∩ L).Nonempty}.Finite)
    (m : Measure G) [m.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts m]
    (a b : CompactlySupportedContinuousMap G ℝ)
    (ha : ∀ g, (∑' γ, a (ρ γ * g)) = 1)
    (hb : ∀ g, (∑' γ, b (ρ γ * g)) = 1) :
    (∫ g, a g ∂m) = ∫ g, b g ∂m := by
  rw [haarCutFormula ρ ht m a b hb, haarCutFormula ρ ht m b a ha]
  calc
    _ = ∑' γ : H, ∫ g, b g * a (ρ γ⁻¹ * g) ∂m := by
      congr 1
      funext γ
      simpa only [map_inv, ← mul_assoc, inv_mul_cancel, one_mul, mul_comm] using
        (measurePreserving_mul_left m (ρ γ)).integral_comp
          (Homeomorph.mulLeft (ρ γ)).measurableEmbedding (fun g => b g * a (ρ γ⁻¹ * g))
    _ = _ := (Equiv.inv H).tsum_eq (fun γ => ∫ g, b g * a (ρ γ * g) ∂m)

lemma haarCutRight [T2Space G] [LocallyCompactSpace G] (ρ : H →* G)
    (ht : ∀ (K L : Set G), IsCompact K → IsCompact L →
      {γ : H | ((fun g => ρ γ * g) '' K ∩ L).Nonempty}.Finite)
    (m : Measure G) [m.IsHaarMeasure] [m.Regular]
    (a : CompactlySupportedContinuousMap G ℝ)
    (ha : ∀ g, (∑' γ, a (ρ γ * g)) = 1) (hp : (∫ g, a g ∂m) ≠ 0) : m.IsMulRightInvariant := by
  constructor
  intro h
  let e : G ≃ₜ G := Homeomorph.mulRight h
  let b : CompactlySupportedContinuousMap G ℝ :=
    ⟨⟨fun g => a (e g), a.continuous.comp e.continuous⟩,
      HasCompactSupport.intro (a.hasCompactSupport.isCompact.image e.symm.continuous) (by
        intro g hg
        by_contra he
        exact hg ⟨e g, subset_closure he, e.symm_apply_apply g⟩)⟩
  have hb (g : G) : (∑' γ, b (ρ γ * g)) = 1 := by
    change (∑' γ, a ((ρ γ * g) * h)) = 1
    simpa only [mul_assoc] using ha (g * h)
  let n := Measure.map (fun g => g * h) m
  have : n.Regular := Measure.Regular.map (μ := m) e
  have : n.IsMulLeftInvariant := by dsimp [n]; infer_instance
  have hn : (∫ g, a g ∂n) = ∫ g, a g ∂m :=
    (e.measurableEmbedding.integral_map a).trans (haarCutUnique ρ ht m b a hb ha)
  have hfactor := Measure.haarScalarFactor_eq_integral_div n m a.continuous a.hasCompactSupport hp
  change (n.haarScalarFactor m : ℝ) = (∫ g, a g ∂n) / (∫ g, a g ∂m) at hfactor
  rw [hn, div_self hp] at hfactor
  have hf : n.haarScalarFactor m = 1 := NNReal.coe_injective (by simpa using hfactor)
  change n = m
  rw [Measure.isMulLeftInvariant_eq_smul_of_regular n m, hf, one_smul]

end Haar

lemma liftCut_sum [IsIsometricSMul (↥Γ) Y] [ProperSpace Y]
    (c : CompactlySupportedContinuousMap Y ℝ)
    (hc : ∀ y : Y, (∑' γ : ↥Γ, c (γ • y)) = 1) (y : Y) (g : Iso Y) :
    (∑' γ : ↥Γ, liftCut c y (latIso γ * g)) = 1 := hc (g y)

lemma cut_nonzero (c : CompactlySupportedContinuousMap Y ℝ)
    (hc : ∀ y : Y, (∑' γ : ↥Γ, c (γ • y)) = 1) (y : Y) : ∃ γ : ↥Γ, c (γ • y) ≠ 0 := by
  by_contra! hn
  simpa only [hn, tsum_zero, zero_ne_one] using hc y

section Integrals
variable [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]

lemma cutPositive [IsIsometricSMul (↥Γ) Y]
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] (hμ : μ ≠ 0)
    (hm : ∀ e : Iso Y, MeasurePreserving (fun y => e y) μ μ)
    (c : CompactlySupportedContinuousMap Y ℝ) (hc : ∀ y, 0 ≤ c y)
    (hcut : ∀ y : Y, (∑' γ : ↥Γ, c (γ • y)) = 1) :
    0 < ∫ y, c y ∂μ := by
  obtain ⟨y, hy⟩ := μ.nonempty_support hμ
  obtain ⟨γ, hγ⟩ := cut_nonzero c hcut y
  apply (integral_pos_iff_support_of_nonneg hc c.integrable).2
  have ho : IsOpen (support c) := (isClosed_eq c.continuous continuous_const).isOpen_compl
  have hm' := hm (latIso γ)
  have hpre : (fun z => latIso γ z) ⁻¹' support c ∈ 𝓝 y :=
    (ho.preimage (latIso γ).continuous).mem_nhds hγ
  have hpos := (Measure.mem_support_iff_forall y).mp hy _ hpre
  rwa [← Measure.map_apply hm'.measurable ho.measurableSet, hm'.map_eq] at hpos

lemma cutFubini (o : Y) (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (hm : ∀ e : Iso Y, MeasurePreserving (fun y => e y) μ μ)
    (m : Measure (Iso Y)) [IsFiniteMeasureOnCompacts m]
    (a b : CompactlySupportedContinuousMap Y ℝ) (A B : ℝ)
    (ha : ∀ y : Y, (∫ e : Iso Y, a (e y) ∂m) = A)
    (hb : ∀ y : Y, (∫ e : Iso Y, b (e⁻¹ y) ∂m) = B)
    (φ : Y → ℝ) (hφ : Continuous φ) (hi : ∀ (e : Iso Y) y, φ (e y) = φ y) :
    A * (∫ y, b y * φ y ∂μ) = B * (∫ y, a y * φ y ∂μ) := by
  let f (e : Iso Y) (y : Y) := a (e y) * (b y * φ y)
  let g (e : Iso Y) (y : Y) := b (e⁻¹ y) * (a y * φ y)
  have hf : Continuous (uncurry f) :=
    (a.continuous.comp isoEval).mul ((b.continuous.mul hφ).comp continuous_snd)
  have hg : Continuous (uncurry g) :=
    (b.continuous.comp (isoEval.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd))).mul
      ((a.continuous.mul hφ).comp continuous_snd)
  obtain ⟨T, hT, h⟩ := isoCompactPair o _ _ b.hasCompactSupport.isCompact a.hasCompactSupport.isCompact
  have hf' : HasCompactSupport (uncurry f) := HasCompactSupport.intro (hT.prod b.hasCompactSupport.isCompact) (by
    rintro ⟨e,y⟩ hne
    by_contra hfne
    have ha' : e y ∈ tsupport a := subset_closure (show a (e y) ≠ 0 from fun he => hfne (by simp [f, he]))
    have hb' : y ∈ tsupport b := subset_closure (show b y ≠ 0 from fun he => hfne (by simp [f, he]))
    exact hne ⟨h e y hb' ha', hb'⟩)
  have hg' : HasCompactSupport (uncurry g) := HasCompactSupport.intro (hT.prod a.hasCompactSupport.isCompact) (by
    rintro ⟨e,y⟩ hne
    by_contra hgne
    have ha' : y ∈ tsupport a := subset_closure (show a y ≠ 0 from fun he => hgne (by simp [g, he]))
    have hb' : e⁻¹ y ∈ tsupport b := subset_closure (show b (e⁻¹ y) ≠ 0 from fun he => hgne (by simp [g, he]))
    have he : e (e⁻¹ y) = y := e.apply_symm_apply y
    exact hne ⟨h e (e⁻¹ y) hb' (by rw [he]; exact ha'), ha'⟩)
  have heq (e : Iso Y) : (∫ y, f e y ∂μ) = ∫ y, g e y ∂μ := by
    have he := (hm e).integral_comp e.toHomeomorph.measurableEmbedding (g e)
    have hh (y : Y) : g e (e y) = f e y := by
      have hyy : e⁻¹ (e y) = y := e.symm_apply_apply y
      dsimp [g, f]
      rw [hyy, hi]
      ring
    simpa only [hh] using he
  calc
    _ = ∫ y, ∫ e, f e y ∂m ∂μ := by
      simp only [f, integral_mul_const, ha, integral_const_mul]
    _ = ∫ e, ∫ y, f e y ∂μ ∂m := (integral_integral_swap_of_hasCompactSupport hf hf').symm
    _ = ∫ e, ∫ y, g e y ∂μ ∂m := by simp only [heq]
    _ = ∫ y, ∫ e, g e y ∂m ∂μ := integral_integral_swap_of_hasCompactSupport hg hg'
    _ = _ := by simp only [g, integral_mul_const, hb, integral_const_mul]

end Integrals
end OMA.S_mo_449939

open OMA.S_mo_449939 MeasureTheory

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_449939.main := by
  intro Y _ _ _ _ μ _ _ hμ hm φ hφ hi Γ₁ Γ₂ h₁ h₂ ν₁ ν₂ hν₁ hν₂
  obtain ⟨o, _⟩ := μ.nonempty_support hμ
  have : Nonempty Y := ⟨o⟩
  have := h₁.1
  have := h₂.1
  have := h₁.2.1
  have := h₂.2.1
  obtain ⟨a, han, ha⟩ := cutExists o h₁
  obtain ⟨b, hbn, hb⟩ := cutExists o h₂
  rw [cutApply hν₁ a ha φ hφ (fun γ y => hi (latIso γ) y),
    cutApply hν₂ b hb φ hφ (fun γ y => hi (latIso γ) y)]
  have pa := cutPositive μ hμ hm a han ha
  have pb := cutPositive μ hμ hm b hbn hb
  let m : Measure (Iso Y) := Measure.haar
  have : m.IsHaarMeasure := by dsimp [m]; infer_instance
  have : m.Regular := by dsimp [m]; infer_instance
  let A := ∫ e, liftCut a o e ∂m
  let B := ∫ e, liftCut b o e ∂m.inv
  obtain ⟨γ, hγ⟩ := cut_nonzero a ha o
  have hA : 0 < A := by
    apply (integral_pos_iff_support_of_nonneg (μ := m) (f := ⇑(liftCut a o))
      (fun e => han (e o)) (liftCut a o).integrable).2
    have ho : IsOpen (Function.support (liftCut a o)) :=
      (isClosed_eq (liftCut a o).continuous continuous_const).isOpen_compl
    exact ho.measure_pos m ⟨latIso γ, hγ⟩
  have : m.IsMulRightInvariant := haarCutRight (latIso (Γ := Γ₁)) (isoTransport o) m
    (liftCut a o) (liftCut_sum a ha o) hA.ne'
  have hAm (y : Y) : (∫ e : Iso Y, a (e y) ∂m) = A :=
    haarCutUnique (latIso (Γ := Γ₁)) (isoTransport o) m (liftCut a y) (liftCut a o)
      (liftCut_sum a ha y) (liftCut_sum a ha o)
  have hBm (y : Y) : (∫ e : Iso Y, b (e⁻¹ y) ∂m) = B := by
    calc
      _ = ∫ e, liftCut b y e ∂m.inv := ((Homeomorph.inv (Iso Y)).measurableEmbedding.integral_map (liftCut b y)).symm
      _ = B := haarCutUnique (latIso (Γ := Γ₂)) (isoTransport o) m.inv (liftCut b y) (liftCut b o)
        (liftCut_sum b hb y) (liftCut_sum b hb o)
  have hh := cutFubini o μ hm m a b A B hAm hBm φ hφ hi
  have hh₀ := cutFubini o μ hm m a b A B hAm hBm (fun _ => 1) continuous_const (fun _ _ => rfl)
  simp only [mul_one] at hh₀
  apply (div_eq_div_iff pa.ne' pb.ne').mpr
  apply mul_left_cancel₀ hA.ne'
  calc
    _ = (A * (∫ y, b y ∂μ)) * (∫ y, a y * φ y ∂μ) := by ring
    _ = (∫ y, a y ∂μ) * (B * (∫ y, a y * φ y ∂μ)) := by rw [hh₀]; ring
    _ = A * ((∫ y, b y * φ y ∂μ) * (∫ y, a y ∂μ)) := by rw [← hh]; ring