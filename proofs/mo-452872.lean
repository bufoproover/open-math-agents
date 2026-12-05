import OMAStatements.S_mo_452872
open Set Filter MeasureTheory
open scoped ContDiff Topology NNReal ENNReal BigOperators
namespace OMA.Mo452872
open OMA.S_mo_452872
abbrev G := Torus
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
noncomputable abbrev L := State
noncomputable def incl {d : ℕ} : C(G d,ℝ) →L[ℝ] L d := ContinuousMap.toLp 1 volume ℝ
noncomputable def coef (d : ℕ) (ε σ : ℝ) := (σ * ε ^ (d + 2))⁻¹
noncomputable def rate (d : ℕ) (ε σ : ℝ) : ℝ≥0 := 2 * ‖coef d ε σ‖₊
lemma mass {d : ℕ} : (volume : Measure (G d)).real univ = 1 := by
  unfold Measure.real
  change (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle)) univ).toReal = 1
  rw [Measure.pi_univ]
  simp

def q {d : ℕ} : Euc d →+ G d where
  toFun z i := (z i : UnitAddCircle)
  map_zero' := by funext i; rfl
  map_add' a b := by funext i; exact AddCircle.coe_add (p := (1 : ℝ)) (a i) (b i)
lemma q_open {d : ℕ} : IsOpenQuotientMap (q (d := d)) := by
  change IsOpenQuotientMap (Pi.map (fun _ : Fin d => fun t : ℝ => (t : UnitAddCircle)) ∘ PiLp.homeomorph 2 (fun _ : Fin d => ℝ))
  exact (IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk (G := ℝ)
    (N := AddSubgroup.zmultiples (1 : ℝ)))).comp (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isOpenQuotientMap

section Orbit
variable {E K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace K] [CompactSpace K] [AddCommGroup K] [ContinuousAdd K]
  (p : E →+ K)

def orbit {F : Type} [TopologicalSpace F] (g : C(K,F)) (z : E) : C(K,F) :=
  ⟨fun x => g (p z + x), g.continuous.comp (continuous_const.add continuous_id)⟩

lemma orbit_cont {F : Type} [TopologicalSpace F] (g : C(K,F)) (hp : Continuous p) : Continuous (orbit p g) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <| g.continuous.comp
    ((hp.comp continuous_fst).add continuous_snd)

noncomputable def assembleAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : C(K, E →L[ℝ] F)) : E →L[ℝ] C(K,F) :=
  LinearMap.mkContinuous
    ({ toFun := fun h : E => (⟨fun x => B x h, (ContinuousLinearMap.apply ℝ F h).continuous.comp B.continuous⟩ : C(K,F))
       map_add' := fun h k => by ext x; exact (B x).map_add h k
       map_smul' := fun r h => by ext x; exact (B x).map_smul r h } : E →ₗ[ℝ] C(K,F))
    ‖B‖ (fun h => (ContinuousMap.norm_le _ (by positivity)).mpr fun x =>
      ((B x).le_opNorm h).trans (mul_le_mul_of_nonneg_right (B.norm_coe_le_norm x) (norm_nonneg _)))

lemma assembleAt_norm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : C(K, E →L[ℝ] F)) : ‖assembleAt B‖ ≤ ‖B‖ := by
  unfold assembleAt
  apply LinearMap.mkContinuous_norm_le
  exact norm_nonneg B

noncomputable def assemble {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    C(K, E →L[ℝ] F) →L[ℝ] (E →L[ℝ] C(K,F)) := by
  let A : C(K, E →L[ℝ] F) →ₗ[ℝ] (E →L[ℝ] C(K,F)) :=
    { toFun := fun B => assembleAt B
      map_add' := fun B D => by
        apply ContinuousLinearMap.ext
        intro h; ext x; rfl
      map_smul' := fun r B => by
        apply ContinuousLinearMap.ext
        intro h; ext x; rfl }
  have hA (B : C(K, E →L[ℝ] F)) : ‖A B‖ ≤ 1 * ‖B‖ := by
    rw [one_mul]
    exact assembleAt_norm B
  exact @LinearMap.mkContinuous ℝ ℝ (C(K,E →L[ℝ] F)) (E →L[ℝ] C(K,F)) _ _ _ _ _ _ (RingHom.id ℝ) A 1 hA

lemma assemble_val {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : C(K,E →L[ℝ] F)) (h : E) (x : K) : assemble B h x = B x h := rfl

lemma orbit_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hp : IsOpenQuotientMap p) (g : C(K,F)) (B : C(K,E →L[ℝ] F))
    (h : ∀ z, HasFDerivAt (fun w => g (p w)) (B (p z)) z) (z : E) :
    HasFDerivAt (orbit p g) (assemble (orbit p B z)) z := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hcont : ContinuousAt (orbit p B) z := (orbit_cont p B hp.continuous).continuousAt
  obtain ⟨r, hr, hb⟩ := (Metric.continuousAt_iff (f := orbit p B) (a := z)).mp hcont c hc
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  rw [ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))]
  intro x
  obtain ⟨a, rfl⟩ := hp.surjective x
  have H := (convex_ball z r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (C := c) (f := fun y : E => g (p (y + a)) - B (p (z + a)) y)
    (f' := fun y => B (p (y + a)) - B (p (z + a)))
    (fun y _ => by
      apply HasFDerivAt.hasFDerivWithinAt
      have hh := (((h (y + a)).comp y ((hasFDerivAt_id y).add_const a)).sub
        (B (p (z + a))).hasFDerivAt)
      simpa [Function.comp_def, Pi.sub_def] using hh)
    (fun y hy => by
      rw [← dist_eq_norm]
      have hle := ContinuousMap.dist_apply_le_dist (f := orbit p B y) (g := orbit p B z) (p a)
      exact le_of_lt (by simpa [orbit, map_add] using hle.trans_lt (hb (show dist y z < r from hy))))
    (Metric.mem_ball_self hr) hw
  simp only [ContinuousMap.sub_apply, assemble_val, orbit]
  change ‖g (p w + p a) - g (p z + p a) - B (p z + p a) (w-z)‖ ≤ c * ‖w-z‖
  have he : g (p w + p a) - g (p z + p a) - B (p z + p a) (w-z) =
      g (p (w+a)) - B (p (z+a)) w - (g (p (z+a)) - B (p (z+a)) z) := by
    rw [p.map_add w a, p.map_add z a, (B (p z + p a)).map_sub]
    abel
  rw [he]
  exact H

lemma orbit_smooth_aux (hp : IsOpenQuotientMap p) (n : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (g : C(K,F)),
      ContDiff ℝ n (fun z : E => g (p z)) → ContDiff ℝ n (orbit p g) := by
  induction n with
  | zero => intro F _ _ g hg; exact contDiff_zero.mpr (orbit_cont p g hp.continuous)
  | succ n ih =>
    intro F _ _ g hg
    let f := fun z : E => g (p z)
    have hf : ContDiff ℝ (n + 1 : ℕ) f := hg
    have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
    have hf' : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by simp)
    have heq (a b : E) (hab : p a = p b) : fderiv ℝ f a = fderiv ℝ f b := by
      have ea : (fun w : E => f (w + a)) = (fun w => f (w + b)) := by
        funext w; simp [f, hab]
      have hd (z : E) : HasFDerivAt (fun w : E => f (w + z)) (fderiv ℝ f z) 0 := by
        simpa [Function.comp_def] using ((hdiff (0 + z)).hasFDerivAt.comp 0 ((hasFDerivAt_id (0 : E)).add_const z))
      exact ((hd a).congr_of_eventuallyEq (Eventually.of_forall (congrFun ea.symm))).unique (hd b)
    let r := Function.surjInv hp.surjective
    have hr := Function.rightInverse_surjInv hp.surjective
    have hb (z : E) : fderiv ℝ f (r (p z)) = fderiv ℝ f z := heq _ _ (hr _)
    let B : C(K,E →L[ℝ] F) := ⟨fun x => fderiv ℝ f (r x),
      hp.continuous_comp_iff.mp (by simpa only [Function.comp_def, hb] using hf'.continuous)⟩
    have hBd (z : E) : B (p z) = fderiv ℝ f z := hb z
    have hdo (z : E) : HasFDerivAt (orbit p g) (assemble (orbit p B z)) z :=
      orbit_deriv p hp g B (fun w => by rw [hBd]; exact (hdiff w).hasFDerivAt) z
    have hBo : ContDiff ℝ n (orbit p B) := ih _ B (by simpa only [hBd] using hf')
    have ho' : fderiv ℝ (orbit p g) = fun z => assemble (orbit p B z) := funext fun z => (hdo z).fderiv
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv, ho']
    refine ⟨fun z => (hdo z).differentiableAt, by simp, ?_⟩
    exact (assemble (E := E) (K := K) (F := F)).contDiff.comp hBo
end Orbit

lemma orbit_smooth {d : ℕ} (g : C(G d, ℝ)) (hg : ContDiff ℝ ∞ (fun z => g (q z))) :
    ContDiff ℝ ∞ (orbit q g) := by
  apply contDiff_infty.mpr
  intro n
  exact orbit_smooth_aux q q_open n ℝ g (contDiff_infty.mp hg n)

lemma nearId_bij {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : E → E} {k : ℝ≥0} (hk : k < 1) (hg : LipschitzWith k g) :
    Function.Bijective (fun x => x - g x) := by
  have fix (y : E) : ContractingWith k (fun x => y + g x) :=
    ⟨hk, by intro x z; simpa using hg x z⟩
  have aux (y x : E) (h : x - g x = y) : Function.IsFixedPt (fun x => y + g x) x := by
    dsimp [Function.IsFixedPt]; rw [← h, sub_add_cancel]
  constructor
  · intro x z h
    exact ((fix _).fixedPoint_unique (aux _ _ rfl)).trans
      ((fix _).fixedPoint_unique (aux _ _ h.symm)).symm
  · intro y
    exact ⟨(fix y).fixedPoint, sub_eq_iff_eq_add.mpr ((fix y).fixedPoint_isFixedPt).symm⟩

lemma nearId_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : E → E} {k : ℝ≥0} (hk : k < 1) (hg : LipschitzWith k g)
    (hs : ContDiff ℝ ∞ g) : ∃ v : E → E, ContDiff ℝ ∞ v ∧ ∀ y, v y - g (v y) = y := by
  classical
  let f := fun x => x - g x
  have hbij : Function.Bijective f := nearId_bij hk hg
  let v := Function.surjInv hbij.2
  have hv : Function.RightInverse v f := Function.rightInverse_surjInv hbij.2
  refine ⟨v, contDiff_iff_contDiffAt.mpr (fun y => ?_), hv⟩
  let x := v y
  have hfx : f x = y := hv y
  have hd : HasFDerivAt g (fderiv ℝ g x) x := (hs.differentiable (by simp) x).hasFDerivAt
  have hdn : ‖fderiv ℝ g x‖ ≤ k := hd.le_of_lip' k.coe_nonneg <|
    Eventually.of_forall (fun z => by simpa only [dist_eq_norm] using hg.dist_le_mul z x)
  let l := ContinuousLinearMap.id ℝ E - fderiv ℝ g x
  have hl : Function.Bijective l := nearId_bij hk <| LipschitzWith.of_dist_le_mul fun p q => by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hdn (norm_nonneg _))
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective l
    (LinearMap.ker_eq_bot.mpr hl.1) (LinearMap.range_eq_top.mpr hl.2)
  have hf' : HasFDerivAt f (e : E →L[ℝ] E) x := by
    dsimp only [e]; rw [ContinuousLinearEquiv.coe_ofBijective]
    exact (hasFDerivAt_id x).sub hd
  have hsf : ContDiffAt ℝ ∞ f x := (contDiff_id.sub hs).contDiffAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let p := hsf.toOpenPartialHomeomorph f hf' hn
  have hp : y ∈ p.target := hfx ▸ hsf.image_mem_toOpenPartialHomeomorph_target hf' hn
  have hsm := hsf.to_localInverse hf' hn
  rw [hfx] at hsm
  apply hsm.congr_of_eventuallyEq
  filter_upwards [p.open_target.mem_nhds hp] with z hz
  apply hbij.1
  have he := p.right_inv hz
  change f (p.symm z) = z at he
  exact (hv z).trans he.symm

section Maps
variable {X Y E F : Type} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def pre (h : C(X,Y)) : C(Y,E) →L[ℝ] C(X,E) :=
  LinearMap.mkContinuous
    { toFun := fun f => f.comp h
      map_add' := fun f g => by ext x; rfl
      map_smul' := fun r f => by ext x; rfl } 1
    (fun f => (ContinuousMap.norm_le _ (by positivity)).mpr fun x =>
      by simpa using ContinuousMap.norm_coe_le_norm f (h x))

noncomputable def post (h : E →L[ℝ] F) : C(X,E) →L[ℝ] C(X,F) :=
  LinearMap.mkContinuous
    { toFun := fun f => (⟨h, h.continuous⟩ : C(E,F)).comp f
      map_add' := fun f g => by ext x; exact h.map_add _ _
      map_smul' := fun r f => by ext x; exact h.map_smul _ _ } ‖h‖
    (fun f => (ContinuousMap.norm_le _ (by positivity)).mpr fun x =>
      (h.le_opNorm (f x)).trans (mul_le_mul_of_nonneg_left
        (ContinuousMap.norm_coe_le_norm f x) (norm_nonneg _)))

noncomputable def ev (x : X) : C(X,E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun f => by simpa using ContinuousMap.norm_coe_le_norm f x)

@[simp] lemma pre_val (h : C(X,Y)) (f : C(Y,E)) (x : X) : pre h f x = f (h x) := rfl
@[simp] lemma ev_val (x : X) (f : C(X,E)) : ev x f = f x := rfl

noncomputable def sinC (f : C(X,ℝ)) : C(X,ℝ) :=
  ⟨fun x => Real.sin (f x), Real.continuous_sin.comp f.continuous⟩

lemma sinC_smooth : ContDiff ℝ ∞ (sinC (X := X)) := by
  let j : C(X,ℝ) →L[ℝ] C(X,ℂ) := post Complex.ofRealCLM
  let i : C(X,ℂ) := ContinuousMap.const X Complex.I
  have he : ContDiff ℝ ∞ (NormedSpace.exp : C(X,ℂ) → C(X,ℂ)) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  convert (post (X := X) Complex.imCLM).contDiff.comp
    (he.comp (j.contDiff.mul contDiff_const : ContDiff ℝ ∞ (fun f => j f * i))) using 1
  funext f
  ext x
  change Real.sin (f x) = (NormedSpace.exp (j f * i) x).im
  have hh := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℂ x)
    ((ev (E := ℂ) x).continuous) (j f * i)
  change NormedSpace.exp (j f * i) x = NormedSpace.exp ((j f * i) x) at hh
  rw [hh, ← Complex.exp_eq_exp_ℂ]
  exact (Complex.exp_ofReal_mul_I_im (f x)).symm
end Maps

section Kernel
variable {X K : Type} [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X]
  [TopologicalSpace K] [CompactSpace K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] (μ : Measure K) [IsFiniteMeasure μ]

noncomputable def integration : C(K,ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ y, f y ∂μ
      map_add' := fun f g => MeasureTheory.integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun r f => MeasureTheory.integral_smul r f } (μ.real univ)
    (fun f => by
      rw [mul_comm]
      exact MeasureTheory.norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => f.norm_coe_le_norm y))

noncomputable def avgMap (f : C(X × K,ℝ)) : C(X,ℝ) :=
  ⟨fun x => integration μ (f.curry x), (integration μ).continuous.comp f.curry.continuous⟩

noncomputable def avg : C(X × K,ℝ) →L[ℝ] C(X,ℝ) :=
  LinearMap.mkContinuous
    { toFun := avgMap μ
      map_add' := fun f g => by
        ext x; change integration μ (f.curry x + g.curry x) = integration μ (f.curry x) + integration μ (g.curry x)
        exact map_add _ _ _
      map_smul' := fun r f => by
        ext x; change integration μ (r • f.curry x) = r • integration μ (f.curry x)
        exact map_smul _ _ _ } ‖integration μ‖ (fun f => by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    exact ((integration μ).le_opNorm (f.curry x)).trans (mul_le_mul_of_nonneg_left
      ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun y => f.norm_coe_le_norm (x,y)) (norm_nonneg _)))

lemma avg_val (f : C(X × K,ℝ)) (x : X) : avg μ f x = ∫ y, f (x,y) ∂μ := rfl
end Kernel

section Time
variable {a b : ℝ} {K : Type} [TopologicalSpace K] [CompactSpace K] [LocallyCompactSpace K]

abbrev P (a b : ℝ) (K : Type) [TopologicalSpace K] := C(Icc a b × K,ℝ)
noncomputable def extT (hab : a ≤ b) (f : P a b K) (s : ℝ) : C(K,ℝ) :=
  f.curry (Set.projIcc a b hab s)
lemma extT_cont (hab : a ≤ b) (f : P a b K) : Continuous (extT hab f) :=
  f.curry.continuous.comp (continuous_projIcc (h := hab))
@[simp] lemma extT_val (hab : a ≤ b) (f : P a b K) (s : Icc a b) (x : K) :
    extT hab f s x = f (s,x) := by simp [extT]

noncomputable def prim (hab : a ≤ b) (f : P a b K) : P a b K :=
  (⟨fun s : Icc a b => ∫ r in a..s.val, extT hab f r,
    (intervalIntegral.differentiable_integral_of_continuous (extT_cont hab f)).continuous.comp
      continuous_subtype_val⟩ : C(Icc a b,C(K,ℝ))).uncurry

@[simp] lemma prim_val (hab : a ≤ b) (f : P a b K) (s : Icc a b) (x : K) :
    prim hab f (s,x) = (∫ r in a..s.val, extT hab f r) x := rfl

lemma prim_norm (hab : a ≤ b) (f : P a b K) : ‖prim hab f‖ ≤ (b - a) * ‖f‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr hab) (norm_nonneg _))).mpr ?_
  rintro ⟨s,x⟩
  rw [prim_val]
  calc
    _ ≤ ‖∫ r in a..s.val, extT hab f r‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ ‖f‖ * |s.val - a| := intervalIntegral.norm_integral_le_of_norm_le_const fun r _ =>
      (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun y => f.norm_coe_le_norm _
    _ ≤ _ := by rw [abs_of_nonneg (sub_nonneg.mpr s.property.1), mul_comm]; gcongr; exact s.property.2

noncomputable def timeInt (hab : a ≤ b) : P a b K →L[ℝ] P a b K :=
  LinearMap.mkContinuous
    { toFun := prim hab
      map_add' := fun f g => by
        ext ⟨s,x⟩
        simp only [prim_val, ContinuousMap.add_apply]
        have h := intervalIntegral.integral_add ((extT_cont hab f).intervalIntegrable (μ := volume) a s.val)
          ((extT_cont hab g).intervalIntegrable (μ := volume) a s.val)
        exact congrArg (fun k : C(K,ℝ) => k x) h
      map_smul' := fun r f => by
        ext ⟨s,x⟩
        simp only [prim_val, ContinuousMap.smul_apply]
        have h := intervalIntegral.integral_smul (f := extT hab f) (a := a) (b := s.val) (μ := volume) r
        exact congrArg (fun k : C(K,ℝ) => k x) h } (b - a) (prim_norm hab)

lemma prim_scalar (hab : a ≤ b) (f : P a b K) (s : Icc a b) (x : K) :
    timeInt hab f (s,x) = ∫ r in a..s.val, extT hab f r x := by
  exact ((ev x).intervalIntegral_comp_comm ((extT_cont hab f).intervalIntegrable (μ := volume) a s.val)).symm
end Time

lemma spatial_shift {d : ℕ} (ε : ℝ) (g : G d → ℝ) (x : G d) :
    (∫ y in interactionBall d ε x, Real.sin (g y - g x)) =
    ∫ z in interactionBall d ε 0, Real.sin (g (x + z) - g x) := by
  have ball_shift (z : G d) : (∑ i, dist ((x + z) i) (x i) ^ 2) = ∑ i, dist (z i) ((0 : G d) i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    change dist (x i + z i) (x i) ^ 2 = dist (z i) 0 ^ 2
    simpa only [add_zero] using congrArg (fun r : ℝ => r ^ 2) (dist_add_left (x i) (z i) 0)
  have h : MeasurePreserving (fun z : G d => x + z) volume volume := measurePreserving_add_left volume x
  have he : MeasurableEmbedding (fun z : G d => x + z) := (Homeomorph.addLeft x).measurableEmbedding
  have hs : (fun z : G d => x + z) ⁻¹' interactionBall d ε x = interactionBall d ε 0 := by
    ext z
    change (∑ i, dist ((x + z) i) (x i) ^ 2) ≤ ε ^ 2 ↔ _
    rw [ball_shift]
    rfl
  rw [← h.setIntegral_preimage_emb he (fun y => Real.sin (g y - g x)), hs]

lemma rhs_eq {d : ℕ} (ε σ : ℝ) (f : L d) (g : G d → ℝ)
    (h : (⇑f : G d → ℝ) =ᵐ[volume] g) :
    ∀ᵐ x ∂(volume : Measure (G d)), interaction d ε σ f x =
      coef d ε σ * ∫ y in interactionBall d ε x, Real.sin (g y - g x) := by
  filter_upwards [h] with x hx
  change coef d ε σ * (∫ y in interactionBall d ε x, Real.sin (f y - f x)) = _
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_of_ae h (s := interactionBall d ε x)] with y hy
  rw [hx, hy]

lemma sin_integrable {d : ℕ} (f : L d) (x : G d) (s : Set (G d)) :
    Integrable (fun y => Real.sin (f y - f x)) (volume.restrict s) := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
  · exact (Real.continuous_sin.comp_aestronglyMeasurable
       ((Lp.aestronglyMeasurable f).sub aestronglyMeasurable_const)).mono_measure Measure.restrict_le_self
  · exact Eventually.of_forall fun y => Real.abs_sin_le_one _

lemma rhs_norm {d : ℕ} (ε σ : ℝ) (f g A B : L d)
    (hA : ∀ᵐ x ∂(volume : Measure (G d)), A x = interaction d ε σ f x)
    (hB : ∀ᵐ x ∂(volume : Measure (G d)), B x = interaction d ε σ g x) :
    ‖A - B‖ ≤ (rate d ε σ : ℝ) * ‖f - g‖ := by
  have hdist (f g : L d) : Integrable (fun x => ‖f x - g x‖) :=
    ((L1.integrable_coeFn f).sub (L1.integrable_coeFn g)).norm
  have hn (f g : L d) : (∫ x, ‖f x - g x‖) = ‖f - g‖ := by
    simpa only [dist_eq_norm] using (L1.dist_eq_integral_dist f g).symm
  rw [← dist_eq_norm, L1.dist_eq_integral_dist]
  simp only [dist_eq_norm]
  have hi : Integrable (fun x : G d => ‖coef d ε σ‖ * (‖f - g‖ + ‖f x - g x‖)) :=
    ((integrable_const _).add (hdist f g)).const_mul _
  calc
    _ ≤ ∫ x : G d, ‖coef d ε σ‖ * (‖f - g‖ + ‖f x - g x‖) := by
      apply integral_mono_ae (hdist A B) hi
      filter_upwards [hA,hB] with x hax hbx
      rw [hax, hbx]
      change ‖coef d ε σ * (∫ y in interactionBall d ε x, Real.sin (f y - f x)) -
        coef d ε σ * (∫ y in interactionBall d ε x, Real.sin (g y - g x))‖ ≤ _
      rw [← mul_sub, norm_mul, ← integral_sub (sin_integrable f x _) (sin_integrable g x _)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        _ ≤ ∫ y in interactionBall d ε x, (‖f y - g y‖ + ‖f x - g x‖) := by
          apply MeasureTheory.norm_integral_le_of_norm_le (((hdist f g).add (integrable_const _)).restrict)
          apply Eventually.of_forall
          intro y
          have hs := Real.lipschitzWith_sin.dist_le_mul (f y - f x) (g y - g x)
          simp only [dist_eq_norm, NNReal.coe_one, one_mul] at hs
          have he : (f y - f x) - (g y - g x) = (f y - g y) - (f x - g x) := by ring
          exact hs.trans (he ▸ norm_sub_le _ _)
        _ ≤ ∫ y : G d, (‖f y - g y‖ + ‖f x - g x‖) := by
          exact setIntegral_le_integral ((hdist f g).add (integrable_const _))
            (Eventually.of_forall fun _ => by positivity)
        _ = _ := by rw [integral_add (hdist f g) (integrable_const _), hn]; simp [mass (d := d)]
    _ = _ := by
      rw [MeasureTheory.integral_const_mul, integral_add (integrable_const _) (hdist f g), hn]
      simp only [integral_const, mass (d := d), one_smul, rate, NNReal.coe_mul,
        NNReal.coe_ofNat, coe_nnnorm]
      ring

section Path
variable {a b : ℝ} {d : ℕ}

noncomputable def pdiff : P a b (G d) →L[ℝ] C((Icc a b × G d) × G d,ℝ) :=
  pre ⟨fun z => (z.1.1, z.1.2 + z.2), (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).add continuous_snd)⟩ -
  pre ⟨Prod.fst, continuous_fst⟩

noncomputable def pathR (ε σ : ℝ) (w : P a b (G d)) : P a b (G d) :=
  coef d ε σ • avg (volume.restrict (interactionBall d ε 0)) (sinC (pdiff w))

lemma pathR_val (ε σ : ℝ) (w : P a b (G d)) (s : Icc a b) (x : G d) :
    pathR ε σ w (s,x) = coef d ε σ * ∫ y in interactionBall d ε 0, Real.sin (w (s,x+y) - w (s,x)) := by
  rw [pathR, ContinuousMap.smul_apply, avg_val]
  rfl

lemma pathR_smooth (ε σ : ℝ) : ContDiff ℝ ∞ (pathR (a := a) (b := b) (d := d) ε σ) := by
  have hc : ContDiff ℝ ∞ (fun _ : P a b (G d) => coef d ε σ) := contDiff_const
  let A : C((Icc a b × G d) × G d,ℝ) →L[ℝ] P a b (G d) := avg (volume.restrict (interactionBall d ε 0))
  exact hc.smul (A.contDiff.comp (sinC_smooth.comp (pdiff (a := a) (b := b) (d := d)).contDiff))

lemma pathR_lip (ε σ : ℝ) : LipschitzWith (rate d ε σ) (pathR (a := a) (b := b) (d := d) ε σ) := by
  let μ := (volume : Measure (G d)).restrict (interactionBall d ε 0)
  have hm : μ.real univ ≤ 1 := calc
    _ ≤ (volume : Measure (G d)).real univ := ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)
    _ = 1 := mass
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  rintro ⟨s,x⟩
  simp only [ContinuousMap.sub_apply, pathR_val, ← mul_sub, norm_mul, rate, NNReal.coe_mul,
    NNReal.coe_ofNat, coe_nnnorm]
  have hi (w : P a b (G d)) : Integrable (fun y => Real.sin (w (s,x+y) - w (s,x))) μ := by
    apply Integrable.mono' (integrable_const (1 : ℝ))
    · exact (Real.continuous_sin.comp ((w.continuous.comp (continuous_const.prodMk
        (continuous_const.add continuous_id))).sub continuous_const)).aestronglyMeasurable
    · exact Eventually.of_forall (fun y => Real.abs_sin_le_one _)
  rw [← integral_sub (hi f) (hi g), dist_eq_norm]
  have h : ‖∫ y, Real.sin (f (s,x+y) - f (s,x)) - Real.sin (g (s,x+y) - g (s,x)) ∂μ‖ ≤
      2 * ‖f - g‖ := by
    apply (norm_integral_le_of_norm_le_const (C := 2 * ‖f - g‖) ?_).trans
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * ‖f - g‖)
    · apply Eventually.of_forall
      intro y
      have hs := Real.lipschitzWith_sin.dist_le_mul (f (s,x+y) - f (s,x)) (g (s,x+y) - g (s,x))
      simp only [dist_eq_norm, NNReal.coe_one, one_mul] at hs
      refine hs.trans ?_
      rw [show f (s,x+y) - f (s,x) - (g (s,x+y) - g (s,x)) =
        (f - g) (s,x+y) - (f - g) (s,x) by simp; ring]
      exact (norm_sub_le _ _).trans (by rw [two_mul]; gcongr <;> exact (f - g).norm_coe_le_norm _)
  calc
    _ ≤ ‖coef d ε σ‖ * (2 * ‖f - g‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by ring

noncomputable def pic (ε σ : ℝ) (hab : a ≤ b) (w : P a b (G d)) := timeInt hab (pathR ε σ w)

lemma pic_lip (ε σ : ℝ) (hab : a ≤ b) :
    LipschitzWith (rate d ε σ * ⟨b - a, sub_nonneg.mpr hab⟩) (pic (d := d) ε σ hab) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [dist_eq_norm, pic, ← map_sub]
  calc
    _ ≤ (b - a) * ‖pathR ε σ f - pathR ε σ g‖ := prim_norm hab _
    _ ≤ (b - a) * ((rate d ε σ : ℝ) * ‖f - g‖) := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hab)
      simpa only [dist_eq_norm] using (pathR_lip (d := d) ε σ).dist_le_mul f g
    _ = _ := by
      change _ = (rate d ε σ : ℝ) * (b - a) * ‖f - g‖
      ring

noncomputable def constPath : C(G d,ℝ) →L[ℝ] P a b (G d) := pre ⟨Prod.snd, continuous_snd⟩
noncomputable def transPath (z : G d) : P a b (G d) →L[ℝ] P a b (G d) :=
  pre ⟨fun s => (s.1,z+s.2), continuous_fst.prodMk (continuous_const.add continuous_snd)⟩

lemma pic_trans (ε σ : ℝ) (hab : a ≤ b) (w : P a b (G d)) (z : G d) :
    pic ε σ hab (transPath z w) = transPath z (pic ε σ hab w) := by
  ext ⟨s,x⟩
  change timeInt hab (pathR ε σ (transPath z w)) (s,x) = timeInt hab (pathR ε σ w) (s,z+x)
  rw [prim_scalar, prim_scalar]
  congr 1
  funext r
  change pathR ε σ (transPath z w) (Set.projIcc a b hab r,x) = pathR ε σ w (Set.projIcc a b hab r,z+x)
  rw [pathR_val, pathR_val]
  congr 1
  apply MeasureTheory.integral_congr_ae
  apply Eventually.of_forall
  intro y
  let t := Set.projIcc a b hab r
  change Real.sin (w (t, z + (x + y)) - w (t,z+x)) = Real.sin (w (t,(z+x)+y) - w (t,z+x))
  rw [add_assoc]

lemma path_solve (ε σ : ℝ) (hab : a ≤ b) (hsmall : (rate d ε σ : ℝ) * (b - a) < 1)
    (g : C(G d,ℝ)) (hg : ContDiff ℝ ∞ (fun z => g (q z))) :
    ∃ w : P a b (G d), w = constPath g + pic ε σ hab w ∧
      ∀ s : Icc a b, ContDiff ℝ ∞ (fun z => w (s,q z)) := by
  let k : ℝ≥0 := rate d ε σ * ⟨b - a, sub_nonneg.mpr hab⟩
  have hk : k < 1 := by exact_mod_cast hsmall
  have hL : LipschitzWith k (pic (d := d) ε σ hab) := pic_lip ε σ hab
  have hpic : ContDiff ℝ ∞ (pic (d := d) ε σ hab) :=
    (timeInt (K := G d) hab).contDiff.comp (pathR_smooth (a := a) (b := b) (d := d) ε σ)
  obtain ⟨v,hv,he⟩ := nearId_inverse hk hL hpic
  let w := v (constPath g)
  have hw : w - pic ε σ hab w = constPath g := he _
  refine ⟨w, sub_eq_iff_eq_add.mp hw, fun s => ?_⟩
  have hh : ContDiff ℝ ∞ (fun z => v (constPath (orbit q g z))) :=
    hv.comp ((constPath (a := a) (b := b) (d := d)).contDiff.comp (orbit_smooth g hg))
  have htrans (z : Euc d) : v (constPath (orbit q g z)) = transPath (q z) w := by
    apply (nearId_bij hk hL).1
    change v (constPath (orbit q g z)) - pic ε σ hab (v (constPath (orbit q g z))) =
      transPath (q z) w - pic ε σ hab (transPath (q z) w)
    rw [he, pic_trans, ← map_sub, hw]
    rfl
  have hf := (ev (s,(0 : G d))).contDiff.comp hh
  convert hf using 1
  funext z
  change w (s,q z) = ev (s,(0 : G d)) (v (constPath (orbit q g z)))
  rw [htrans]
  change w (s,q z) = w (s,q z + 0)
  rw [add_zero]

lemma pathR_ae (ε σ : ℝ) (hab : a ≤ b) (w : P a b (G d)) (s : Icc a b) :
    ∀ᵐ x ∂(volume : Measure (G d)), incl (extT hab (pathR ε σ w) s) x = interaction d ε σ (incl (extT hab w s)) x := by
  have h₁ := ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 1) volume (extT hab (pathR ε σ w) s)
  have h₂ := rhs_eq ε σ (incl (extT hab w s)) _ (ContinuousMap.coeFn_toLp volume (extT hab w s))
  filter_upwards [h₁,h₂] with x hx hy
  change incl (extT hab (pathR ε σ w) s) x = extT hab (pathR ε σ w) s x at hx
  rw [hx, hy, spatial_shift, extT_val, pathR_val]
  simp only [extT_val]
end Path

lemma smooth_iff_incl {d : ℕ} (f : L d) : HasSmoothRepresentative d f ↔
    ∃ g : C(G d,ℝ), incl g = f ∧ ContDiff ℝ ∞ (fun z => g (q z)) := by
  constructor
  · rintro ⟨g,hs,hg⟩
    exact ⟨g, Lp.ext ((ContinuousMap.coeFn_toLp volume g).trans hg), hs⟩
  · rintro ⟨g,rfl,hs⟩
    exact ⟨g, hs, (ContinuousMap.coeFn_toLp volume g).symm⟩

lemma step_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b k : ℝ} (hab : a ≤ b) (hk : 0 ≤ k) (hsmall : k * (b - a) < 1)
    (u v : ℝ → E) (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (h0 : u a = v a)
    (hd : ∀ s ∈ Icc a b, ∃ D : E, HasDerivWithinAt (fun r => u r - v r) D (Icc a b) s ∧
      ‖D‖ ≤ k * ‖u s - v s‖) : EqOn u v (Icc a b) := by
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ (hu.sub hv).norm
  have hbd (s : ℝ) (hs : s ∈ Icc a b) : ‖u s - v s‖ ≤ ‖u m - v m‖ := hmax hs
  classical
  have hd' (s : ℝ) : ∃ D : E, s ∈ Icc a b → HasDerivWithinAt (fun r => u r - v r) D (Icc a b) s ∧
      ‖D‖ ≤ k * ‖u s - v s‖ := by
    by_cases hs : s ∈ Icc a b
    · obtain ⟨D,hD⟩ := hd s hs
      exact ⟨D, fun _ => hD⟩
    · exact ⟨0, fun h => (hs h).elim⟩
  choose D hD using hd'
  have hh := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => u r - v r) (f' := D) (C := k * ‖u m - v m‖)
    (fun s hs => (hD s hs).1) (fun s hs => (hD s hs).2.trans (mul_le_mul_of_nonneg_left (hbd s hs) hk))
    (left_mem_Icc.mpr hab) hm
  have hb : ‖u m - v m‖ ≤ (k * (b - a)) * ‖u m - v m‖ := calc
    _ ≤ (k * ‖u m - v m‖) * (m - a) := by simpa [h0, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm.1)] using hh
    _ ≤ (k * ‖u m - v m‖) * (b - a) := by gcongr; exact hm.2
    _ = _ := by ring
  have hm0 : ‖u m - v m‖ = 0 := by
    by_contra hne
    nlinarith [mul_pos (sub_pos.mpr hsmall) (lt_of_le_of_ne (norm_nonneg (u m - v m)) (Ne.symm hne))]
  intro s hs
  have he := hbd s hs
  rw [hm0, norm_le_zero_iff, sub_eq_zero] at he
  exact he

lemma one_step {d : ℕ} (ε σ : ℝ) (u : ℝ → L d) (hu : IsSolution d ε σ u)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hsmall : (rate d ε σ : ℝ) * (b - a) < 1)
    (hs : HasSmoothRepresentative d (u a)) : HasSmoothRepresentative d (u b) := by
  obtain ⟨g,hg,hgs⟩ := (smooth_iff_incl _).mp hs
  obtain ⟨w,hw,hws⟩ := path_solve ε σ hab hsmall g hgs
  let v := fun s => incl (extT hab w s)
  let H := fun s => incl (extT hab (pathR ε σ w) s)
  have hvc : Continuous v := incl.continuous.comp (extT_cont hab w)
  have hHc : Continuous H := incl.continuous.comp (extT_cont hab (pathR ε σ w))
  have hvsol (s : ℝ) (hs : s ∈ Icc a b) : v s = incl g + ∫ r in a..s, H r := by
    have hfun : extT hab w s = g + ∫ r in a..s, extT hab (pathR ε σ w) r := by
      ext x
      have h := congrArg (fun f : P a b (G d) => f (⟨s,hs⟩,x)) hw
      rw [show (extT hab w s) x = w (⟨s,hs⟩,x) from extT_val hab w ⟨s,hs⟩ x]
      simpa only [ContinuousMap.add_apply, constPath, pre_val, ContinuousMap.coe_mk,
        pic, show timeInt hab (pathR ε σ w) = prim hab (pathR ε σ w) from rfl, prim_val] using h
    change incl (extT hab w s) = _
    rw [hfun, map_add, ← incl.intervalIntegral_comp_comm ((extT_cont hab (pathR ε σ w)).intervalIntegrable (μ := volume) a s)]
  have hva : v a = incl g := by simpa using hvsol a ⟨le_rfl,hab⟩
  have hvd (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt v (H s) (Icc a b) s := by
    have h := (hHc.integral_hasStrictDerivAt (a := a) (b := s)).hasDerivAt.const_add (incl g)
    exact h.hasDerivWithinAt.congr hvsol (hvsol s hs)
  have subI : Icc a b ⊆ Ici 0 := fun _ hx => ha.trans hx.1
  have heq := step_unique hab (NNReal.coe_nonneg (rate d ε σ)) hsmall u v
    (hu.1.mono subI) hvc.continuousOn (hg.symm.trans hva.symm) (fun s hs => by
      obtain ⟨D,hD,hA⟩ := hu.2 s (subI hs)
      refine ⟨D - H s, (hD.mono subI).sub (hvd s hs), ?_⟩
      exact rhs_norm ε σ _ _ _ _ hA (pathR_ae ε σ hab w ⟨s,hs⟩))
  have hb : b ∈ Icc a b := ⟨hab,le_rfl⟩
  apply (smooth_iff_incl _).mpr
  refine ⟨extT hab w b, (heq hb).symm, ?_⟩
  have hh : (fun z : Euc d => extT hab w b (q z)) = fun z => w (⟨b,hb⟩,q z) :=
    funext fun z => extT_val hab w ⟨b,hb⟩ (q z)
  rw [hh]
  exact hws ⟨b,hb⟩

lemma propagate {d : ℕ} (ε σ : ℝ) (u : ℝ → L d) (hu : IsSolution d ε σ u)
    (h0 : HasSmoothRepresentative d (u 0)) : ∀ t : ℝ, 0 ≤ t → HasSmoothRepresentative d (u t) := by
  let δ : ℝ := (1 + (rate d ε σ : ℝ))⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : (rate d ε σ : ℝ) * δ < 1 := by
    dsimp [δ]
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    linarith
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_ge (t / δ)
  have htn : t ≤ n * δ := (div_le_iff₀ hδ).mp hn
  have aux (n : ℕ) : ∀ t, 0 ≤ t → t ≤ n * δ → HasSmoothRepresentative d (u t) := by
    induction n with
    | zero =>
      intro s hs hs'
      have : s = 0 := le_antisymm (by simpa using hs') hs
      simpa [this] using h0
    | succ n ih =>
      intro s hs hs'
      by_cases h : s ≤ n * δ
      · exact ih s hs h
      apply one_step ε σ u hu (n * δ) s (by positivity) (le_of_not_ge h) _ (ih _ (by positivity) le_rfl)
      have hd : s - n * δ ≤ δ := by rw [Nat.cast_succ, add_mul, one_mul] at hs'; linarith
      exact (mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg _)).trans_lt hsmall
  exact aux n t ht htn
end OMA.Mo452872

theorem OMA.solution : type_of% @OMA.S_mo_452872.main := by
  intro d hd ε σ he hs u hu h0 t ht
  exact OMA.Mo452872.propagate ε σ u hu h0 t ht
