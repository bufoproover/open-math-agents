import OMAStatements.S_mo_416879

open OMA.S_mo_416879 MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff

namespace ModerateCounter
variable {d : ℕ}

lemma le_smooth (k : ℕ) : (k : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
  WithTop.coe_le_coe.mpr le_top

lemma psub (a : Fin d → ℕ) (f g : Moderate d) (x : Domain d) :
    mixedPartial a (fun y => f.val y - g.val y) x =
      mixedPartial a f.val x - mixedPartial a g.val x := by
  unfold mixedPartial
  dsimp only
  change iteratedFDeriv ℝ _ (f.val - g.val) x _ = _
  rw [iteratedFDeriv_sub_apply]
  · rfl
  · exact (f.property.1.of_le (le_smooth _)).contDiffAt
  · exact (g.property.1.of_le (le_smooth _)).contDiffAt

lemma pcont (a : Fin d → ℕ) (f : Moderate d) : Continuous (mixedPartial a f.val) := by
  unfold mixedPartial
  dsimp only
  have h := f.property.1.continuous_iteratedFDeriv (le_smooth (Fintype.card (Σ i : Fin d, Fin (a i))))
  fun_prop

@[simp] lemma porder0 (f : Domain d → ℝ) (x : Domain d) : mixedPartial (fun _ => 0) f x = f x := by
  unfold mixedPartial
  dsimp only
  have h : Fintype.card (Σ _ : Fin d, Fin 0) = 0 := by
    have : IsEmpty (Σ _ : Fin d, Fin 0) := ⟨fun a => Fin.elim0 a.2⟩
    exact Fintype.card_eq_zero
  suffices ∀ (n : ℕ), n = 0 → ∀ v, iteratedFDeriv ℝ n f x v = f x by exact this _ h _
  intro n hn v
  subst n
  exact iteratedFDeriv_zero_apply v

lemma norm_of_enorm {a b : ℝ} (hb : 0 ≤ b) (h : ‖a‖ₑ ≤ ENNReal.ofReal b) : ‖a‖ ≤ b := by
  rw [ENNReal.ofReal_eq_coe_nnreal hb] at h
  exact_mod_cast h

lemma point_le {f : Domain d → ℝ} (hf : Continuous f) {b : ℝ} (hb : 0 ≤ b)
    (h : eLpNorm f ⊤ volume ≤ ENNReal.ofReal b) (x : Domain d) : ‖f x‖ ≤ b := by
  rw [eLpNorm_exponent_top] at h
  have ha : ∀ᵐ y ∂(volume : Measure (Domain d)), ‖f y‖ ≤ b :=
    (enorm_ae_le_eLpNormEssSup f volume).mono (fun y hy => norm_of_enorm hb (hy.trans h))
  by_contra! hx
  have ho : IsOpen {y | b < ‖f y‖} := isOpen_lt continuous_const hf.norm
  have hz : volume {y | b < ‖f y‖} = 0 := by simpa only [not_le] using ae_iff.mp ha
  exact (ho.measure_ne_zero _ ⟨x,hx⟩) hz

noncomputable def bump (x : Domain d) : ContDiffBump x where
  rIn := 1/2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def weight (x : Domain d) : SchwartzMap (Domain d) ℝ :=
  (bump x).hasCompactSupport.toSchwartzMap (bump x).contDiff

@[simp] lemma weight_center (x : Domain d) : weight x x = 1 := by
  exact (bump x).one_of_mem_closedBall (by simp [bump])

noncomputable instance modTop (d : ℕ) : TopologicalSpace (Moderate d) := moderateTopology d

noncomputable def ball (g : Moderate d) (φ : SchwartzMap (Domain d) ℝ)
    (a : Fin d → ℕ) (ε : ℝ) : Set (Moderate d) :=
  {f | eLpNorm (fun x => φ x * mixedPartial a (fun y => f.val y - g.val y) x)
    ⊤ volume < ENNReal.ofReal ε}

lemma ball_open (g : Moderate d) (φ : SchwartzMap (Domain d) ℝ)
    (a : Fin d → ℕ) {ε : ℝ} (hε : 0 < ε) : IsOpen (ball g φ a ε) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨g, φ, a, ε, hε, rfl⟩

lemma ball_self (g : Moderate d) (φ : SchwartzMap (Domain d) ℝ)
    (a : Fin d → ℕ) {ε : ℝ} (hε : 0 < ε) : g ∈ ball g φ a ε := by
  have h : (fun x => φ x * mixedPartial a (fun y => g.val y - g.val y) x) = 0 := by
    funext x
    rw [psub, sub_self, mul_zero]
    rfl
  change eLpNorm _ ⊤ volume < _
  rw [h, eLpNorm_zero]
  exact ENNReal.ofReal_pos.mpr hε

lemma ball_point {g f : Moderate d} {φ : SchwartzMap (Domain d) ℝ}
    {a : Fin d → ℕ} {ε : ℝ} (hp : 0 ≤ ε) (h : f ∈ ball g φ a ε) (x : Domain d) :
    ‖φ x * (mixedPartial a f.val x - mixedPartial a g.val x)‖ ≤ ε := by
  have hc : Continuous (fun x => φ x * (mixedPartial a f.val x - mixedPartial a g.val x)) :=
    φ.continuous.mul ((pcont a f).sub (pcont a g))
  apply point_le hc hp _ x
  exact le_of_lt (by simpa only [ball, mem_ofPred_eq, psub] using h)

lemma eval_cont (a : Fin d → ℕ) (x : Domain d) :
    Continuous (fun f : Moderate d => mixedPartial a f.val x) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(ball_open g (weight x) a (half_pos hε)).mem_nhds
    (ball_self g (weight x) a (half_pos hε))] with f hf
  rw [dist_eq_norm]
  exact (by simpa only [weight_center, one_mul] using ball_point (half_pos hε).le hf x :
    ‖mixedPartial a f.val x - mixedPartial a g.val x‖ ≤ ε / 2).trans_lt (half_lt_self hε)

instance modT2 : T2Space (Moderate d) :=
  T2Space.of_injective_continuous (f := fun f : Moderate d => f.val) Subtype.val_injective
    (continuous_pi (fun x => by simpa only [porder0] using eval_cont (fun _ => 0) x))

noncomputable def phiMap (φ : SchwartzMap (Domain d) ℝ) (f : Moderate d) :
    BoundedContinuousFunction (Domain d) ℝ :=
  (SchwartzMap.smulLeftCLM ℝ f.val φ).toBoundedContinuousFunction

@[simp] lemma phiMap_apply (φ : SchwartzMap (Domain d) ℝ) (f : Moderate d) (x : Domain d) :
    phiMap φ f x = f.val x * φ x := by
  simp [phiMap, SchwartzMap.smulLeftCLM_apply_apply f.property, smul_eq_mul]

lemma phiMap_cont (φ : SchwartzMap (Domain d) ℝ) : Continuous (phiMap φ) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(ball_open g φ (fun _ => 0) (half_pos hε)).mem_nhds
    (ball_self g φ (fun _ => 0) (half_pos hε))] with f h
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (BoundedContinuousFunction.dist_le (half_pos hε).le).mpr
  intro x
  simpa only [dist_eq_norm, phiMap_apply, porder0, mul_comm _ (φ x), ← mul_sub] using
    ball_point (half_pos hε).le h x

lemma compact_phi (K : Set (Moderate d)) (hK : IsCompact K)
    (φ : SchwartzMap (Domain d) ℝ) : ∃ C : ℝ, ∀ f ∈ K, ∀ x, ‖φ x * f.val x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hK.image (phiMap_cont φ).norm).bddAbove
  refine ⟨C, fun f hf x => ?_⟩
  have h := (phiMap φ f).norm_coe_le_norm x
  rw [phiMap_apply, mul_comm] at h
  exact h.trans (hC ⟨f, hf, rfl⟩)

lemma ess_bound {f : Domain d → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ x, ‖f x‖ ≤ b) :
    eLpNorm f ⊤ volume ≤ ENNReal.ofReal b := by
  rw [eLpNorm_exponent_top, eLpNormEssSup]
  apply essSup_le_of_ae_le
  · apply Eventually.of_forall
    intro x
    change ‖f x‖ₑ ≤ ENNReal.ofReal b
    rw [ENNReal.ofReal_eq_coe_nnreal hb]
    exact_mod_cast h x
  · exact ⟨0, fun _ _ => bot_le⟩

noncomputable def zmod : Moderate d := ⟨0, Function.HasTemperateGrowth.zero⟩

@[simp] lemma pzmod (a : Fin d → ℕ) (x : Domain d) : mixedPartial a (zmod : Moderate d).val x = 0 := by
  unfold mixedPartial zmod
  simp

lemma tendsto_zero {ι : Type*} {l : Filter ι} {f : ι → Moderate d}
    (h : ∀ (φ : SchwartzMap (Domain d) ℝ) (a : Fin d → ℕ) (δ : ℝ), 0 < δ →
      ∀ᶠ j in l, ∀ x, ‖φ x * mixedPartial a (f j).val x‖ ≤ δ) : Tendsto f l (𝓝 zmod) := by
  apply TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr
  rintro s ⟨g, φ, a, ε, hε, rfl⟩ hz
  let v := fun x => φ x * mixedPartial a (fun y => (zmod : Moderate d).val y - g.val y) x
  have hv : eLpNorm v ⊤ volume < ENNReal.ofReal ε := hz
  let b := (eLpNorm v ⊤ volume).toReal
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hbε : b < ε := by
    simpa [b, hε.le] using ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hv
  have hb_eq : ENNReal.ofReal b = eLpNorm v ⊤ volume :=
    ENNReal.ofReal_toReal (ne_top_of_lt hv)
  have hvb (x : Domain d) : ‖φ x * (- mixedPartial a g.val x)‖ ≤ b := by
    have hv_eq : v = fun x => φ x * (- mixedPartial a g.val x) := by
      funext x
      simp only [v, psub, pzmod, zero_sub]
    have hc : Continuous v := by rw [hv_eq]; exact φ.continuous.mul (pcont a g).neg
    simpa only [hv_eq] using point_le hc hb (le_of_eq hb_eq.symm) x
  let δ := (ε - b) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  filter_upwards [h φ a δ hδ] with j hj
  change eLpNorm _ ⊤ volume < ENNReal.ofReal ε
  refine (ess_bound (add_nonneg hδ.le hb) (fun x => ?_)).trans_lt ?_
  · rw [psub, sub_eq_add_neg, mul_add]
    exact (norm_add_le _ _).trans (add_le_add (hj x) (hvb x))
  · exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by dsimp [δ]; linarith)

lemma bump_deriv (z x : Domain d) (k : ℕ) :
    iteratedFDeriv ℝ k (bump z : Domain d → ℝ) x = iteratedFDeriv ℝ k (bump (0 : Domain d) : Domain d → ℝ) (x - z) := by
  have h : (bump z : Domain d → ℝ) = fun x => bump (0 : Domain d) (x - z) := by
    funext x
    simp only [ContDiffBump.apply, sub_zero]
    rfl
  rw [h, iteratedFDeriv_comp_sub]

lemma bump_dzero (z x : Domain d) (k : ℕ) (h : 1 < dist x z) :
    iteratedFDeriv ℝ k (bump z : Domain d → ℝ) x = 0 := by
  have he : (bump z : Domain d → ℝ) =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds h] with y hy
    exact (bump z).zero_of_le_dist (le_of_lt hy)
  simpa using (he.iteratedFDeriv ℝ k).eq_of_nhds

noncomputable def packet (p : ℕ → Domain d) (a : ℕ → ℝ) (x : Domain d) : ℝ :=
  ∑' j, a j * bump (p j) x

set_option maxHeartbeats 1000000 in
lemma packet_local (p : ℕ → Domain d) (a : ℕ → ℝ)
    (hp : ∀ i j, i ≠ j → 3 ≤ dist (p i) (p j)) (x : Domain d) :
    (packet p a =ᶠ[𝓝 x] 0) ∨ ∃ j, packet p a =ᶠ[𝓝 x] (fun y => a j * bump (p j) y) := by
  have hnh := Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1/4)
  have hz (i : ℕ) (y : Domain d) (hy : y ∈ Metric.ball x (1/4)) (hi : 5/4 ≤ dist x (p i)) : bump (p i) y = 0 := by
    apply (bump (p i)).zero_of_le_dist
    change 1 ≤ dist y (p i)
    have ht := dist_triangle x y (p i)
    rw [dist_comm x y] at ht
    have hyy := Metric.mem_ball.mp hy
    linarith
  by_cases h : ∃ j, dist x (p j) < 5/4
  · obtain ⟨j, hj⟩ := h
    right
    refine ⟨j, ?_⟩
    filter_upwards [hnh] with y hy
    unfold packet
    apply tsum_eq_single j
    intro i hi
    have h₁ := dist_triangle (p i) x (p j)
    rw [dist_comm (p i) x] at h₁
    rw [hz i y hy (by linarith [hp i j hi]), mul_zero]
  · left
    filter_upwards [hnh] with y hy
    change (∑' j, a j * bump (p j) y) = 0
    have he : (fun j => a j * bump (p j) y) = (fun _ => 0) := by
      funext j
      rw [hz j y hy (le_of_not_gt (fun hj => h ⟨j, hj⟩)), mul_zero]
    rw [he, tsum_zero]

lemma packet_val (p : ℕ → Domain d) (a : ℕ → ℝ)
    (hp : ∀ i j, i ≠ j → 3 ≤ dist (p i) (p j)) (j : ℕ) :
    packet p a (p j) = a j := by
  unfold packet
  rw [tsum_eq_single j]
  · change a j * weight (p j) (p j) = _
    simp
  · intro i hi
    rw [(bump (p i)).zero_of_le_dist (by rw [dist_comm]; exact (by norm_num : (1 : ℝ) ≤ 3).trans (hp i j hi)), mul_zero]

lemma packet_smooth (p : ℕ → Domain d) (a : ℕ → ℝ)
    (hp : ∀ i j, i ≠ j → 3 ≤ dist (p i) (p j)) : ContDiff ℝ ∞ (packet p a) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases packet_local p a hp x with h | ⟨j,h⟩
  · exact contDiffAt_const.congr_of_eventuallyEq h
  · exact ((bump (p j)).contDiffAt.const_smul (a j)).congr_of_eventuallyEq h

set_option maxHeartbeats 1000000 in
noncomputable def packetSch (p : ℕ → Domain d) (a : ℕ → ℝ)
    (hp : ∀ i j, i ≠ j → 3 ≤ dist (p i) (p j))
    (ha : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j, (1 + ‖p j‖)^k * ‖a j‖ ≤ C) : SchwartzMap (Domain d) ℝ where
  toFun := packet p a
  smooth' := packet_smooth p a hp
  decay' := by
    intro k n
    obtain ⟨C,hC,hCa⟩ := ha k
    let B := SchwartzMap.seminorm ℝ 0 n (weight (0 : Domain d))
    have hB : 0 ≤ B := apply_nonneg _ _
    refine ⟨C * B, fun x => ?_⟩
    rcases packet_local p a hp x with h | ⟨j,h⟩
    · rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]; simpa using mul_nonneg hC hB
    · rw [(h.iteratedFDeriv ℝ n).eq_of_nhds,
        show (fun y => a j * bump (p j) y) = fun y => a j • bump (p j) y from rfl,
        iteratedFDeriv_const_smul_apply' ((bump (p j)).contDiffAt (n := n))]
      by_cases hj : 1 < dist x (p j)
      · rw [bump_dzero _ _ _ hj]; simpa using mul_nonneg hC hB
      rw [bump_deriv, norm_smul, ← mul_assoc]
      have hxx : ‖x‖ ≤ 1 + ‖p j‖ := by
        rw [dist_eq_norm] at hj
        have := norm_add_le (x - p j) (p j)
        rw [sub_add_cancel] at this
        linarith
      have h₁ : ‖x‖^k * ‖a j‖ ≤ C :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hxx _) (norm_nonneg _)).trans (hCa j)
      have h₂ : ‖iteratedFDeriv ℝ n (bump (0 : Domain d) : Domain d → ℝ) (x - p j)‖ ≤ B :=
        SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (weight (0 : Domain d)) n _
      exact mul_le_mul h₁ h₂ (norm_nonneg _) hC

noncomputable def axis (i : Fin d) : Domain d := EuclideanSpace.single i 1
@[simp] lemma norm_axis (i : Fin d) : ‖axis i‖ = 1 := by simp [axis]

noncomputable def coord (i : Fin d) : Domain d →L[ℝ] ℝ := EuclideanSpace.proj i
@[simp] lemma coord_axis (i : Fin d) : coord i (axis i) = 1 := by simp [coord, axis]

noncomputable def base (i : Fin d) : Domain d → ℝ := fun x => bump (0 : Domain d) x * Real.exp (coord i x)

lemma base_smooth (i : Fin d) : ContDiff ℝ ∞ (base i) :=
  (bump (0 : Domain d)).contDiff.mul (Real.contDiff_exp.comp (coord i).contDiff)

noncomputable def baseSch (i : Fin d) : SchwartzMap (Domain d) ℝ :=
  ((bump (0 : Domain d)).hasCompactSupport.mul_right (f' := fun x => Real.exp (coord i x))).toSchwartzMap (base_smooth i)

lemma exp_deriv (k : ℕ) : iteratedDeriv k Real.exp = Real.exp := by
  induction k with
  | zero => exact iteratedDeriv_zero
  | succ k ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]

lemma base_deriv (i : Fin d) (k : ℕ) : iteratedFDeriv ℝ k (base i) 0 (fun _ => axis i) = 1 := by
  have h : base i =ᶠ[𝓝 0] (Real.exp ∘ coord i) := by
    filter_upwards [(bump (0 : Domain d)).eventuallyEq_one] with y hy
    simp [base, show bump (0 : Domain d) y = 1 from hy]
  rw [(h.iteratedFDeriv ℝ k).eq_of_nhds, (coord i).iteratedFDeriv_comp_right Real.contDiff_exp 0 (le_smooth k)]
  change iteratedFDeriv ℝ k Real.exp (coord i 0) (fun _ => coord i (axis i)) = 1
  simp only [coord_axis, map_zero]
  change iteratedDeriv k Real.exp 0 = 1
  rw [exp_deriv, Real.exp_zero]

noncomputable def scale (s : ℕ) : ℝ := 3 * (s : ℝ)
noncomputable def center (i : Fin d) (s : ℕ) : Domain d := scale s • axis i

lemma scale_ge {s : ℕ} (hs : 0 < s) : 3 ≤ scale s := by
  have h : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  unfold scale
  linarith

@[simp] lemma norm_center (i : Fin d) (s : ℕ) : ‖center i s‖ = scale s := by
  simp [center, norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ scale s by unfold scale; positivity)]

lemma center_sep (i : Fin d) {s t : ℕ} (h : s ≠ t) : 3 ≤ dist (center i s) (center i t) := by
  rw [dist_eq_norm, center, center, ← sub_smul, norm_smul, norm_axis, mul_one, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne h with h | h
  · have hc : (s : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast h
    unfold scale
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hc : (t : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast h
    unfold scale
    rw [abs_of_nonneg (by linarith)]
    linarith

noncomputable def uhead (i : Fin d) (n s : ℕ) : Domain d → ℝ :=
  fun x => ((scale s)^(n+1))⁻¹ • base i (scale s • x)

noncomputable def utail (i : Fin d) (n s : ℕ) : Domain d → ℝ :=
  fun x => (scale s)^n • bump (center i s) x

lemma uhead_smooth (i : Fin d) (n s : ℕ) : ContDiff ℝ ∞ (uhead i n s) :=
  ((base_smooth i).comp (contDiff_id.const_smul _)).const_smul _

lemma utail_smooth (i : Fin d) (n s : ℕ) : ContDiff ℝ ∞ (utail i n s) :=
  (bump (center i s)).contDiff.const_smul _

lemma uhead_deriv (i : Fin d) (n s k : ℕ) (x : Domain d) :
    iteratedFDeriv ℝ k (uhead i n s) x =
      (((scale s)^(n+1))⁻¹ * (scale s)^k) • iteratedFDeriv ℝ k (base i) (scale s • x) := by
  have hd : ContDiff ℝ (k : WithTop ℕ∞) (fun y => base i (scale s • y)) :=
    ((base_smooth i).comp (contDiff_id.const_smul (scale s))).of_le (le_smooth k)
  unfold uhead
  rw [iteratedFDeriv_const_smul_apply' hd.contDiffAt,
    iteratedFDeriv_comp_const_smul (scale s) ((base_smooth i).of_le (le_smooth k)), smul_smul]

lemma utail_deriv (i : Fin d) (n s k : ℕ) (x : Domain d) :
    iteratedFDeriv ℝ k (utail i n s) x =
      (scale s)^n • iteratedFDeriv ℝ k (bump (center i s) : Domain d → ℝ) x :=
  iteratedFDeriv_const_smul_apply' ((bump (center i s)).contDiffAt (n := k))

lemma bounded_moderate (f : Domain d → ℝ) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C) : Function.HasTemperateGrowth f := by
  refine ⟨hf, fun k => ?_⟩
  obtain ⟨C,hC⟩ := hb k
  exact ⟨0, C, fun x => by simpa using hC x⟩

noncomputable def u (i : Fin d) (n m : ℕ) : Moderate d := by
  let s := n + m + 1
  refine ⟨uhead i n s + utail i n s, ?_⟩
  apply Function.HasTemperateGrowth.add
  · apply bounded_moderate _ (uhead_smooth i n s)
    intro k
    refine ⟨‖((scale s)^(n+1))⁻¹ * (scale s)^k‖ * SchwartzMap.seminorm ℝ 0 k (baseSch i), fun x => ?_⟩
    rw [uhead_deriv, norm_smul]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (baseSch i) k _) (norm_nonneg _)
  · apply bounded_moderate _ (utail_smooth i n s)
    intro k
    refine ⟨‖(scale s)^n‖ * SchwartzMap.seminorm ℝ 0 k (weight (center i s)), fun x => ?_⟩
    rw [utail_deriv, norm_smul]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (weight (center i s)) k _) (norm_nonneg _)

lemma u_deriv (i : Fin d) (n m k : ℕ) (x : Domain d) :
    iteratedFDeriv ℝ k (u i n m).val x =
      iteratedFDeriv ℝ k (uhead i n (n+m+1)) x + iteratedFDeriv ℝ k (utail i n (n+m+1)) x := by
  apply iteratedFDeriv_add_apply
  · exact ((uhead_smooth i n _).of_le (le_smooth k)).contDiffAt
  · exact ((utail_smooth i n _).of_le (le_smooth k)).contDiffAt

lemma u_val_ge (i : Fin d) (n m : ℕ) : (scale (n+m+1))^n ≤ (u i n m).val (center i (n+m+1)) := by
  change _ ≤ uhead i n _ _ + utail i n _ _
  have htail : utail i n (n+m+1) (center i (n+m+1)) = (scale (n+m+1))^n := by
    unfold utail
    change (scale (n+m+1))^n * weight _ _ = _
    simp
  rw [htail]
  apply le_add_of_nonneg_left
  unfold uhead base
  rw [smul_eq_mul]
  apply mul_nonneg (by unfold scale; positivity)
  exact mul_nonneg (bump _).nonneg (Real.exp_pos _).le

lemma axis_partial (i : Fin d) (k : ℕ) (f : Domain d → ℝ) (x : Domain d) :
    mixedPartial (fun j => if j = i then k else 0) f x = iteratedFDeriv ℝ k f x (fun _ => axis i) := by
  let a := fun j : Fin d => if j = i then k else 0
  have hc : Fintype.card (Σ j : Fin d, Fin (a j)) = k := by
    rw [Fintype.card_sigma]
    simp [a]
  change mixedPartial a f x = _
  unfold mixedPartial
  dsimp only
  have hv (j : Fin (Fintype.card (Σ l : Fin d, Fin (a l)))) :
      EuclideanSpace.single ((Fintype.equivFin (Σ l : Fin d, Fin (a l))).symm j).1 (1 : ℝ) = axis i := by
    let l := (Fintype.equivFin (Σ l : Fin d, Fin (a l))).symm j
    have hl : l.1 = i := by
      by_contra hn
      have ht := l.2.isLt
      simp [a, hn] at ht
    change EuclideanSpace.single l.1 1 = _
    rw [hl]
    rfl
  simp only [hv]
  rw [hc]

lemma u_high (i : Fin d) (n m : ℕ) :
    mixedPartial (fun j => if j = i then n+2 else 0) (u i n m).val 0 = scale (n+m+1) := by
  rw [axis_partial, u_deriv, uhead_deriv, utail_deriv, bump_dzero]
  · simp only [smul_zero, add_zero, smul_apply, base_deriv, smul_eq_mul, mul_one, pow_succ _ (n+1)]
    have hs : 0 < scale (n+m+1) := lt_of_lt_of_le (by norm_num) (scale_ge (by omega))
    field_simp
  · rw [dist_zero_left, norm_center]
    exact (by norm_num : (1 : ℝ) < 3).trans_le (scale_ge (by omega))

lemma pnorm (a : Fin d → ℕ) (f : Domain d → ℝ) (x : Domain d) :
    ‖mixedPartial a f x‖ ≤ ‖iteratedFDeriv ℝ (Fintype.card (Σ i : Fin d, Fin (a i))) f x‖ := by
  unfold mixedPartial
  dsimp only
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans (by simp)

lemma u_low (i : Fin d) (φ : SchwartzMap (Domain d) ℝ) (k n : ℕ) (hkn : k ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m x, ‖φ x‖ * ‖iteratedFDeriv ℝ k (u i n m).val x‖ ≤ C / scale (n+m+1) := by
  let A := SchwartzMap.seminorm ℝ 0 0 φ
  let B := SchwartzMap.seminorm ℝ 0 k (baseSch i)
  let D := SchwartzMap.seminorm ℝ 0 k (weight (0 : Domain d))
  let P := SchwartzMap.seminorm ℝ (n+1) 0 φ
  have hA : 0 ≤ A := apply_nonneg _ _
  have hB : 0 ≤ B := apply_nonneg _ _
  have hD : 0 ≤ D := apply_nonneg _ _
  have hP : 0 ≤ P := apply_nonneg _ _
  refine ⟨A * B + 2^(n+1) * P * D, by positivity, fun m x => ?_⟩
  let s := n+m+1
  let t := scale s
  have ht3 : 3 ≤ t := scale_ge (by dsimp [s]; omega)
  have ht : 0 < t := by linarith
  have hh : ‖φ x‖ * ‖iteratedFDeriv ℝ k (uhead i n s) x‖ ≤ A * B / t := by
    have hcoef : (t^(n+1))⁻¹ * t^k ≤ t⁻¹ := by
      rw [← div_eq_inv_mul, div_le_iff₀ (pow_pos ht _)]
      have he : t⁻¹ * t^(n+1) = t^n := by rw [pow_succ]; field_simp
      rw [he]
      exact pow_le_pow_right₀ (by linarith) hkn
    have hb : ‖iteratedFDeriv ℝ k (base i) (t • x)‖ ≤ B :=
      SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (baseSch i) k _
    have ha : ‖φ x‖ ≤ A := SchwartzMap.norm_le_seminorm ℝ φ x
    rw [uhead_deriv, norm_smul]
    change ‖φ x‖ * (‖(t^(n+1))⁻¹ * t^k‖ * _) ≤ _
    have hnn : 0 ≤ (t^(n+1))⁻¹ * t^k := by positivity
    rw [Real.norm_of_nonneg hnn]
    calc
      _ ≤ A * (t⁻¹ * B) := mul_le_mul ha (mul_le_mul hcoef hb (norm_nonneg _) (by positivity)) (by positivity) hA
      _ = A * B / t := by ring
  have hl : ‖φ x‖ * ‖iteratedFDeriv ℝ k (utail i n s) x‖ ≤ 2^(n+1) * P * D / t := by
    rw [utail_deriv]
    by_cases hx : 1 < dist x (center i s)
    · rw [bump_dzero _ _ _ hx, smul_zero, norm_zero, mul_zero]
      positivity
    have hnorm : t ≤ 2 * ‖x‖ := by
      rw [dist_eq_norm] at hx
      have h := norm_sub_le x (x - center i s)
      rw [sub_sub_cancel, norm_center] at h
      change t ≤ _ at h
      linarith
    have hφ : t^(n+1) * ‖φ x‖ ≤ 2^(n+1) * P := by
      calc
        _ ≤ (2 * ‖x‖)^(n+1) * ‖φ x‖ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hnorm _) (norm_nonneg _)
        _ ≤ _ := by rw [mul_pow, mul_assoc]; gcongr; exact SchwartzMap.norm_pow_mul_le_seminorm ℝ φ (n+1) x
    have hg : ‖iteratedFDeriv ℝ k (bump (center i s) : Domain d → ℝ) x‖ ≤ D := by
      rw [bump_deriv]
      exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (weight (0 : Domain d)) k _
    rw [norm_smul]
    change ‖φ x‖ * (‖t^n‖ * _) ≤ _
    rw [Real.norm_of_nonneg (pow_nonneg ht.le n), le_div_iff₀ ht]
    calc
      _ = (t^(n+1) * ‖φ x‖) * ‖iteratedFDeriv ℝ k (bump (center i s) : Domain d → ℝ) x‖ := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul hφ hg (norm_nonneg _) (by positivity)
  rw [u_deriv]
  calc
    _ ≤ ‖φ x‖ * (_ + _) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ ≤ _ := by rw [mul_add, add_div]; exact add_le_add hh hl

lemma scale_lower (n m : ℕ) : (m : ℝ) ≤ scale (n+m+1) := by
  simp only [scale, Nat.cast_add, Nat.cast_one]
  nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]

lemma u_tendsto (i : Fin d) : Tendsto (fun p : ℕ × ℕ => u i p.1 p.2)
    ((atTop : Filter ℕ).curry atTop) (𝓝 zmod) := by
  apply tendsto_zero
  intro φ a δ hδ
  apply eventually_curry_iff.mpr
  let k := Fintype.card (Σ j : Fin d, Fin (a j))
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨C, hC, hbound⟩ := u_low i φ k n hn
  obtain ⟨M,hM⟩ := exists_nat_gt (C / δ)
  filter_upwards [eventually_ge_atTop M] with m hm x
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (pnorm a _ _) (norm_nonneg _)).trans ((hbound m x).trans ?_)
  have ht : 0 < scale (n+m+1) := lt_of_lt_of_le (by norm_num) (scale_ge (by omega))
  have hlt : C / δ ≤ scale (n+m+1) := hM.le.trans ((Nat.cast_le.mpr hm).trans (scale_lower n m))
  exact (div_le_iff₀ ht).mpr (by linarith [(div_le_iff₀ hδ).mp hlt])

lemma rapid_inv {p : ℕ → Domain d} :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j, (1 + ‖p j‖)^k * ‖((1 + ‖p j‖)^j)⁻¹‖ ≤ C := by
  intro k
  let f := fun j => (1 + ‖p j‖)^k * ‖((1 + ‖p j‖)^j)⁻¹‖
  obtain ⟨C, hC⟩ := ((finite_lt_nat k).image f).bddAbove
  refine ⟨max 1 C, le_trans zero_le_one (le_max_left _ _), fun j => ?_⟩
  by_cases h : j < k
  · exact (hC ⟨j,h,rfl⟩).trans (le_max_right _ _)
  · have hb : (0 : ℝ) < 1 + ‖p j‖ := by positivity
    apply le_trans _ (le_max_left _ _)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hb.le j)), ← div_eq_mul_inv, div_le_iff₀ (pow_pos hb _), one_mul]
    exact pow_le_pow_right₀ (by linarith [norm_nonneg (p j)]) (le_of_not_gt h)

set_option maxHeartbeats 1000000 in
lemma compact_rows (i : Fin d) (K : Set (Moderate d)) (hK : IsCompact K) :
    ∃ N : ℕ, ∀ n m : ℕ, u i n m ∈ K → n ≤ N := by
  by_contra! h
  have he (j : ℕ) : ∃ n m : ℕ, j < n ∧ u i n m ∈ K := by
    obtain ⟨n,m,hm,hn⟩ := h j
    exact ⟨n,m,hn,hm⟩
  choose n m hn hmem using he
  let q : ℕ → ℕ := Nat.rec 0 (fun j v => n v + m v + 2*j+4)
  let s := fun j => n (q j) + m (q j) + 1
  have qs (j : ℕ) : 2*j ≤ q j := by
    cases j with
    | zero => simp [q]
    | succ j => change 2*(j+1) ≤ n (q j) + m (q j) + 2*j+4; omega
  have hs : StrictMono s := by
    apply strictMono_nat_of_lt_succ
    intro j
    have hh := hn (q (j+1))
    change n (q j) + m (q j) + 2*j+4 < n (q (j+1)) at hh
    change n (q j) + m (q j) + 1 < n (q (j+1)) + m (q (j+1)) + 1
    omega
  let p := fun j => center i (s j)
  let a := fun j => ((1 + ‖p j‖)^j)⁻¹
  have hsep : ∀ j k, j ≠ k → 3 ≤ dist (p j) (p k) :=
    fun j k hjk => center_sep i (fun he => hjk (hs.injective he))
  let φ := packetSch p a hsep rapid_inv
  obtain ⟨C,hC⟩ := compact_phi K hK φ
  obtain ⟨j,hj⟩ := exists_nat_gt C
  let t := scale (s j)
  have hs1 : 0 < s j := by dsimp [s]; omega
  have ht : 3 ≤ t := scale_ge hs1
  have ht0 : 0 < t := by linarith
  have hjt : (j : ℝ) ≤ t := by
    have hjm : j ≤ n (q j) := by have := hn (q j); have := qs j; omega
    have hjm' : (j : ℝ) ≤ (n (q j) : ℝ) := by exact_mod_cast hjm
    dsimp [t, s, scale]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (n (q j)), Nat.cast_nonneg (α := ℝ) (m (q j))]
  have hval : t ^ (n (q j)) ≤ (u i (n (q j)) (m (q j))).val (p j) := u_val_ge i _ _
  have han : 0 ≤ a j := by dsimp [a]; positivity
  have hφ : φ (p j) = a j := packet_val p a hsep j
  have hupper := hC _ (hmem (q j)) (p j)
  rw [hφ, Real.norm_of_nonneg (mul_nonneg han ((pow_pos ht0 _).le.trans hval))] at hupper
  have hpow : t * (1 + t)^j ≤ t ^ (n (q j)) := by
    have h1 : 1 + t ≤ t^2 := by nlinarith [sq_nonneg (t-3)]
    calc
      _ ≤ t * (t^2)^j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 _) ht0.le
      _ = t^(2*j+1) := by rw [pow_succ t (2*j), pow_mul, mul_comm t]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by have := hn (q j); have := qs j; omega)
  have hmul : t ≤ a j * t ^ (n (q j)) := by
    change t ≤ ((1 + ‖center i (s j)‖)^j)⁻¹ * _
    rw [norm_center, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact hpow
  exact (not_lt_of_ge (hjt.trans (hmul.trans ((mul_le_mul_of_nonneg_left hval han).trans hupper)))) hj

lemma compact_columns (i : Fin d) (K : Set (Moderate d)) (hK : IsCompact K) (n : ℕ) :
    ∃ M : ℕ, ∀ m : ℕ, u i n m ∈ K → m ≤ M := by
  let a := fun j : Fin d => if j = i then n+2 else 0
  obtain ⟨C, hC⟩ := (hK.image (eval_cont a 0)).bddAbove
  obtain ⟨M, hM⟩ := exists_nat_gt C
  refine ⟨M, fun m hm => ?_⟩
  have h : mixedPartial a (u i n m).val 0 ≤ C := hC ⟨u i n m, hm, rfl⟩
  rw [u_high] at h
  exact Nat.cast_le.mp ((scale_lower n m).trans (h.trans hM.le))

lemma witness_compact (i : Fin d) (K : Set (Moderate d)) (hK : IsCompact K) :
    IsClosed ((Subtype.val : K → Moderate d) ⁻¹' range (fun p : ℕ × ℕ => u i p.1 p.2)) := by
  classical
  obtain ⟨N, hN⟩ := compact_rows i K hK
  choose M hM using compact_columns i K hK
  let v := fun p : Σ n : Fin (N+1), Fin (M n+1) => u i p.1 p.2
  have hv : (Subtype.val : K → Moderate d) ⁻¹' range (fun p : ℕ × ℕ => u i p.1 p.2) =
      (Subtype.val : K → Moderate d) ⁻¹' range v := by
    ext f
    constructor
    · rintro ⟨⟨n,m⟩,he⟩
      change u i n m = f.val at he
      have hk : u i n m ∈ K := he.symm ▸ f.property
      let nn : Fin (N+1) := ⟨n, Nat.lt_succ_of_le (hN n m hk)⟩
      have hm : m < M (nn : ℕ) + 1 := Nat.lt_succ_of_le (hM n m hk)
      exact ⟨⟨nn, ⟨m, hm⟩⟩, he⟩
    · rintro ⟨⟨n,m⟩,he⟩
      exact ⟨(n,m),he⟩
  rw [hv]
  exact (finite_range v).isClosed.preimage continuous_subtype_val

end ModerateCounter

open ModerateCounter

theorem OMA.solution : type_of% @OMA.S_mo_416879.main := by
  intro d hd h
  let i : Fin d := ⟨0,hd⟩
  let A := range (fun p : ℕ × ℕ => u i p.1 p.2)
  have hA : IsClosed A := h A (witness_compact i)
  letI : ((atTop : Filter ℕ).curry (atTop : Filter ℕ)).NeBot := by
    constructor
    intro he
    have hf : ∀ᶠ p : ℕ × ℕ in (atTop : Filter ℕ).curry atTop, False := by simp [he]
    have hff := eventually_curry_iff.mp hf
    obtain ⟨n,hn⟩ := hff.exists
    exact (eventually_const.mp hn)
  have hz : zmod ∈ A := hA.mem_of_tendsto (u_tendsto i) (Eventually.of_forall (fun p => mem_range_self p))
  obtain ⟨⟨n,m⟩, hnm⟩ := hz
  change u i n m = zmod at hnm
  have hpos := u_val_ge i n m
  rw [hnm] at hpos
  exact (not_le_of_gt (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) (scale_ge (by omega))) n)) hpos