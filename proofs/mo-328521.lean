import OMAStatements.S_mo_328521

open OMA.S_mo_328521 Set Filter
open scoped Topology NNReal ENNReal BigOperators

namespace OMA

lemma dsub : openDisc ⊆ closedDisc := Metric.ball_subset_closedBall
lemma cldisc : closure openDisc = closedDisc := closure_ball _ one_ne_zero

lemma clsubdisc : closure (Subtype.val ⁻¹' openDisc : Set ↥closedDisc) = univ := by
  have hi : Topology.IsInducing (Subtype.val : ↥closedDisc → ℂ) := ⟨rfl⟩
  rw [hi.closure_eq_preimage_closure_image,
    image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr dsub, cldisc]
  exact eq_univ_of_forall Subtype.property

lemma disc_extend (f : DiscMap) (z : ↥closedDisc) : extendByZero f z = f z := by
  simp [extendByZero, z.property]

lemma disc_eq {f g : DiscMap} (h : ∀ z : ↥closedDisc, (z : ℂ) ∈ openDisc → f z = g z) : f = g := by
  apply ContinuousMap.ext
  intro z
  have hc : IsClosed {x : ↥closedDisc | f x = g x} := isClosed_eq f.continuous g.continuous
  exact hc.closure_subset_iff.mpr h (clsubdisc.symm ▸ mem_univ z)

lemma disc_congr_deriv {f : DiscMap} {F : ℂ → ℂ} {z : ↥closedDisc} {a : ℂ}
    (hz : (z : ℂ) ∈ openDisc) (hF : HasDerivAt F a (z : ℂ))
    (he : ∀ x : ↥closedDisc, (x : ℂ) ∈ openDisc → f x = F x) :
    HasDerivAt (extendByZero f) a (z : ℂ) := by
  apply hF.congr_of_eventuallyEq
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with x hx
  let y : ↥closedDisc := ⟨x, dsub hx⟩
  exact (disc_extend f y).trans (he y hx)

lemma disc_unique {f g k : DiscMap} (hg : IsDiscDerivative f g) (hk : IsDiscDerivative f k) : g = k :=
  disc_eq fun z hz => (hg z hz).unique (hk z hz)

lemma disc_add {f g F G : DiscMap} (hf : IsDiscDerivative f F) (hg : IsDiscDerivative g G) :
    IsDiscDerivative (f + g) (F + G) := by
  intro z hz
  apply disc_congr_deriv hz ((hf z hz).add (hg z hz))
  intro x hx
  simp [disc_extend]

lemma disc_smul {f F : DiscMap} (a : ℂ) (hf : IsDiscDerivative f F) :
    IsDiscDerivative (a • f) (a • F) := by
  intro z hz
  apply disc_congr_deriv hz ((hf z hz).const_mul a)
  intro x hx
  simp [disc_extend, smul_eq_mul]

lemma disc_const (c : ℂ) : IsDiscDerivative (ContinuousMap.const _ c) 0 := by
  intro z hz
  apply disc_congr_deriv hz (hasDerivAt_const (z : ℂ) c)
  simp

lemma disc_zero : IsDiscDerivative 0 0 := disc_const 0

lemma disc_holo {f g : DiscMap} (h : IsDiscDerivative f g) : f ∈ discAlgebra :=
  fun z hz => (h ⟨z, dsub hz⟩ hz).differentiableAt.differentiableWithinAt

noncomputable def discD (V : Submodule ℂ DiscMap) (h : DerivInvariant (V : Set DiscMap)) : V →ₗ[ℂ] V := by
  classical
  let T : V → V := fun f => ⟨(h f f.property).choose, (h f f.property).choose_spec.1⟩
  have hT : ∀ f : V, IsDiscDerivative (f : DiscMap) (T f : DiscMap) :=
    fun f => (h f f.property).choose_spec.2
  exact { toFun := T
          map_add' := fun f g => Subtype.ext (disc_unique (hT (f + g)) (disc_add (hT f) (hT g)))
          map_smul' := fun a f => Subtype.ext (disc_unique (hT (a • f)) (disc_smul a (hT f))) }

lemma discD_spec (V : Submodule ℂ DiscMap) (h : DerivInvariant (V : Set DiscMap)) (f : V) :
    IsDiscDerivative (f : DiscMap) (discD V h f : DiscMap) :=
  (h f f.property).choose_spec.2

lemma disc_uniform {u : ℕ → DiscMap} {f : DiscMap} (hu : Tendsto u atTop (𝓝 f)) :
    TendstoUniformlyOn (fun n => extendByZero (u n)) (extendByZero f) atTop openDisc := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hu ε hε] with n hn z hz
  let x : ↥closedDisc := ⟨z, dsub hz⟩
  change dist (extendByZero f x) (extendByZero (u n) x) < ε
  rw [disc_extend f x, disc_extend (u n) x, dist_comm]
  exact (ContinuousMap.dist_apply_le_dist (f := u n) (g := f) x).trans_lt hn

noncomputable def discCLM (V : Submodule ℂ DiscMap) (hc : IsClosed (V : Set DiscMap))
    (h : DerivInvariant (V : Set DiscMap)) : V →L[ℂ] V := by
  letI : CompleteSpace V := hc.completeSpace_coe
  refine ContinuousLinearMap.ofSeqClosedGraph (g := discD V h) ?_
  intro u x y hu hy
  apply Subtype.ext
  refine disc_unique ?_ (discD_spec V h x)
  intro z hz
  rw [← disc_extend (y : DiscMap) z]
  refine hasDerivAt_of_tendstoUniformlyOn (f := fun n => extendByZero (u n : DiscMap))
    Metric.isOpen_ball (disc_uniform (continuous_subtype_val.tendsto y |>.comp hy)) ?_ ?_ hz
  · refine Eventually.of_forall fun n w hw => ?_
    simpa only [Function.comp_apply, disc_extend (discD V h (u n) : DiscMap) (⟨w, dsub hw⟩ : ↥closedDisc)] using discD_spec V h (u n) ⟨w, dsub hw⟩ hw
  · intro w hw
    let t : ↥closedDisc := ⟨w, dsub hw⟩
    change Tendsto (fun n => extendByZero (u n : DiscMap) t) atTop (𝓝 (extendByZero (x : DiscMap) t))
    simp only [disc_extend]
    exact ((ContinuousMap.evalCLM ℂ t : DiscMap →L[ℂ] ℂ).continuous.comp continuous_subtype_val).tendsto x |>.comp hu

lemma discCLM_spec (V : Submodule ℂ DiscMap) (hc : IsClosed (V : Set DiscMap))
    (h : DerivInvariant (V : Set DiscMap)) (f : V) :
    IsDiscDerivative (f : DiscMap) (discCLM V hc h f : DiscMap) := discD_spec V h f

lemma disc_mvt {f g : DiscMap} (h : IsDiscDerivative f g) {x y : ↥closedDisc}
    (hx : (x : ℂ) ∈ openDisc) (hy : (y : ℂ) ∈ openDisc) :
    ‖f y - f x‖ ≤ ‖g‖ * ‖(y : ℂ) - (x : ℂ)‖ := by
  have hb (z : ℂ) (hz : z ∈ openDisc) :
      ‖(1 : ℂ →L[ℂ] ℂ).smulRight (g ⟨z, dsub hz⟩)‖ ≤ ‖g‖ := by
    simpa using ContinuousMap.norm_coe_le_norm g (⟨z, dsub hz⟩ : ↥closedDisc)
  rw [← disc_extend f x, ← disc_extend f y]
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fun z => (1 : ℂ →L[ℂ] ℂ).smulRight (extendByZero g z))
      (fun z hz => by
        rw [disc_extend g (⟨z, dsub hz⟩ : ↥closedDisc)]
        exact (h ⟨z, dsub hz⟩ hz).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz => by rw [disc_extend g (⟨z, dsub hz⟩ : ↥closedDisc)]; exact hb z hz)
      (convex_ball (0 : ℂ) 1) hx hy

set_option maxHeartbeats 800000 in
lemma disc_fin (V : Submodule ℂ DiscMap) (T : V →L[ℂ] V)
    (hT : ∀ f : V, IsDiscDerivative (f : DiscMap) (T f : DiscMap)) : FiniteDimensional ℂ V := by
  classical
  let r : ℝ := (2 * (‖T‖ + 1))⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : ‖T‖ * r ≤ 1 / 2 := by
    dsimp [r]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hcover : closedDisc ⊆ ⋃ x : ↥openDisc, Metric.ball (x : ℂ) r := by
    intro z hz
    rw [← cldisc, Metric.mem_closure_iff] at hz
    obtain ⟨w, hw, hd⟩ := hz r hr
    exact mem_iUnion.mpr ⟨⟨w, hw⟩, by simpa [Metric.mem_ball, dist_comm] using hd⟩
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : ℂ) 1).elim_finite_subcover
    (fun x : ↥openDisc => Metric.ball (x : ℂ) r) (fun _ => Metric.isOpen_ball) hcover
  let ev : V →ₗ[ℂ] (↥s → ℂ) :=
    { toFun := fun f i => (f : DiscMap) ⟨i.val.val, dsub i.val.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective ev
  rw [← LinearMap.ker_eq_bot]
  apply bot_unique
  intro f hf
  change ev f = 0 at hf
  have hpt : ∀ z : ↥closedDisc, (z : ℂ) ∈ openDisc → ‖(f : DiscMap) z‖ ≤ ‖f‖ / 2 := by
    intro z hz
    obtain ⟨x, hx, hd⟩ := mem_iUnion₂.mp (hs z.property)
    have he : (f : DiscMap) ⟨x.val, dsub x.property⟩ = 0 := congrFun hf ⟨x, hx⟩
    have hmv := disc_mvt (hT f) (x := ⟨x.val, dsub x.property⟩) (y := z) x.property hz
    rw [he, sub_zero] at hmv
    have hd' : ‖(z : ℂ) - (x : ℂ)‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hd)
    calc
      ‖(f : DiscMap) z‖ ≤ ‖T f‖ * r := hmv.trans (mul_le_mul_of_nonneg_left hd' (norm_nonneg _))
      _ ≤ (‖T‖ * ‖f‖) * r := mul_le_mul_of_nonneg_right (T.le_opNorm f) hr.le
      _ = (‖T‖ * r) * ‖f‖ := mul_right_comm _ _ _
      _ ≤ ‖f‖ / 2 := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hr') (norm_nonneg f)
  have hclosed : IsClosed {z : ↥closedDisc | ‖(f : DiscMap) z‖ ≤ ‖f‖ / 2} :=
    isClosed_le (f.val.continuous.norm) continuous_const
  have hle : ‖(f : DiscMap)‖ ≤ ‖f‖ / 2 :=
    (ContinuousMap.norm_le _ (by positivity)).mpr fun z =>
      hclosed.closure_subset_iff.mpr hpt (clsubdisc.symm ▸ mem_univ z)
  have hz : ‖f‖ = 0 := le_antisymm (by change ‖f‖ ≤ ‖f‖ / 2 at hle; linarith) (norm_nonneg _)
  rw [norm_eq_zero.mp hz]
  exact zero_mem _

noncomputable def em (a : ℂ) (j : ℕ) : DiscMap := (j.factorial : ℂ)⁻¹ • expMonomial a j

lemma em_eval (a : ℂ) (j : ℕ) (z : ↥closedDisc) :
    em a j z = (j.factorial : ℂ)⁻¹ * (z : ℂ)^j * Complex.exp (a * (z : ℂ)) := by
  simp [em, expMonomial, smul_eq_mul, mul_assoc]

lemma em_scale (a : ℂ) (j : ℕ) : (j.factorial : ℂ) • em a j = expMonomial a j := by
  have hn : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  rw [em, smul_smul, mul_inv_cancel₀ hn, one_smul]

lemma em_mem (V : Submodule ℂ DiscMap) (a : ℂ) (j : ℕ) : em a j ∈ V ↔ expMonomial a j ∈ V :=
  ⟨fun h => em_scale a j ▸ V.smul_mem (j.factorial : ℂ) h, V.smul_mem _⟩

def Shift (a : ℂ) (f g : DiscMap) : Prop := IsDiscDerivative f (g + a • f)

lemma daexp (a z : ℂ) : HasDerivAt (fun z : ℂ => Complex.exp (a * z)) (a * Complex.exp (a * z)) z := by
  simpa [mul_comm] using ((hasDerivAt_id z).const_mul a).cexp

lemma em_shift_zero (a : ℂ) : Shift a (em a 0) 0 := by
  intro z hz
  apply disc_congr_deriv hz (F := fun z => Complex.exp (a * z))
  · simpa [em_eval, smul_eq_mul] using daexp a (z : ℂ)
  · intro x hx
    simp [em_eval]

lemma em_shift_succ (a : ℂ) (j : ℕ) : Shift a (em a (j+1)) (em a j) := by
  intro z hz
  have h := (((hasDerivAt_id (z : ℂ)).fun_pow (j+1)).const_mul (((j+1).factorial : ℂ)⁻¹)).fun_mul (daexp a z)
  refine disc_congr_deriv hz (F := fun w => ((j+1).factorial : ℂ)⁻¹ * w^(j+1) * Complex.exp (a*w)) ?_ (fun x _ => em_eval a _ x)
  have he : (em a j + a • em a (j+1)) z =
      ((j+1).factorial : ℂ)⁻¹ * ((j+1 : ℕ) * (z : ℂ)^j * 1) * Complex.exp (a * z) +
      (((j+1).factorial : ℂ)⁻¹ * (z : ℂ)^(j+1)) * (a * Complex.exp (a * z)) := by
    simp [em_eval, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    have h1 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
    have h2 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    field_simp
    <;> ring
  rw [he]
  simpa only [id_eq, Nat.add_sub_cancel] using h

lemma shift_add {a : ℂ} {f g F G : DiscMap} (hf : Shift a f F) (hg : Shift a g G) :
    Shift a (f+g) (F+G) := by
  unfold Shift at *
  rw [smul_add, add_add_add_comm]
  exact disc_add hf hg

lemma shift_smul {a : ℂ} {f F : DiscMap} (c : ℂ) (hf : Shift a f F) : Shift a (c • f) (c • F) := by
  unfold Shift at *
  rw [smul_comm a c, ← smul_add]
  exact disc_smul c hf

lemma shift_sub {a : ℂ} {f g F G : DiscMap} (hf : Shift a f F) (hg : Shift a g G) :
    Shift a (f-g) (F-G) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using shift_add hf (shift_smul (-1) hg)

lemma shift_sum {a : ℂ} (s : Finset ℕ) (f g : ℕ → DiscMap)
    (hs : ∀ i ∈ s, Shift a (f i) (g i)) : Shift a (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Shift] using disc_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact shift_add (hs i (by simp)) (ih fun j hj => hs j (by simp [hj]))

lemma shift_ker {a : ℂ} {f : DiscMap} (h : Shift a f 0) : ∃ b : ℂ, f = b • em a 0 := by
  let F : ℂ → ℂ := fun z => extendByZero f z * Complex.exp (-a * z)
  have hF (z : ℂ) (hz : z ∈ openDisc) : HasDerivAt F 0 z := by
    let x : ↥closedDisc := ⟨z, dsub hz⟩
    have hd := (h x hz).mul (daexp (-a) z)
    have he : ((0 + a • f : DiscMap) x) * Complex.exp (-a*z) + extendByZero f z * (-a * Complex.exp (-a*z)) = 0 := by
      change _ + extendByZero f x * _ = 0
      rw [disc_extend]
      simp [smul_eq_mul]
      ring
    rw [he] at hd
    exact hd
  have hz0 : (0 : ℂ) ∈ openDisc := Metric.mem_ball_self zero_lt_one
  refine ⟨F 0, disc_eq fun z hz => ?_⟩
  have hm := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0)
    (f' := fun _ => (0 : ℂ →L[ℂ] ℂ)) (fun x hx => by simpa using (hF x hx).hasFDerivAt.hasFDerivWithinAt)
    (fun _ _ => by simp) (convex_ball (0 : ℂ) 1) hz0 hz
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hm
  have hh := congrArg (fun w : ℂ => w * Complex.exp (a*z)) hm
  change extendByZero f z * Complex.exp (-a*z) * Complex.exp (a*z) = F 0 * Complex.exp (a*z) at hh
  rw [mul_assoc, ← Complex.exp_add, show -a*(z : ℂ) + a*z = 0 by ring, Complex.exp_zero, mul_one, disc_extend f z] at hh
  simpa [em_eval, smul_eq_mul] using hh

lemma shifted_lin {V : Submodule ℂ DiscMap} (D : Module.End ℂ V)
    (hD : ∀ f : V, IsDiscDerivative (f : DiscMap) (D f : DiscMap)) (a : ℂ) (f : V) :
    Shift a (f : DiscMap) (((D - a • 1) f : V) : DiscMap) := by
  unfold Shift
  have he : (((D - a • 1) f : V) : DiscMap) = (D f : DiscMap) - a • (f : DiscMap) := rfl
  rw [he, sub_add_cancel]
  exact hD f

set_option maxHeartbeats 1000000 in
lemma exact_order_rep {V : Submodule ℂ DiscMap} (D : Module.End ℂ V)
    (hD : ∀ f : V, IsDiscDerivative (f : DiscMap) (D f : DiscMap)) (a : ℂ) (n : ℕ) (f : V)
    (hk : ((D - a • 1)^(n+1)) f = 0) (hn : ((D - a • 1)^n) f ≠ 0) :
    (∀ i ≤ n, em a i ∈ V) ∧ ∃ c : ℕ → ℂ, c n ≠ 0 ∧
      (f : DiscMap) = ∑ i ∈ Finset.range (n+1), c i • em a i := by
  let U : Module.End ℂ V := D - a • 1
  change (U^(n+1)) f = 0 at hk
  change (U^n) f ≠ 0 at hn
  induction n generalizing f with
  | zero =>
    simp only [zero_add, pow_one] at hk
    have hf0 : Shift a (f : DiscMap) (U f : DiscMap) := shifted_lin D hD a f
    rw [hk, Submodule.coe_zero] at hf0
    obtain ⟨b, hb⟩ := shift_ker hf0
    have hb' : b ≠ 0 := by
      intro hz
      have hf : f = 0 := Subtype.ext (by simpa [hz] using hb)
      exact hn (by simp [hf])
    constructor
    · intro i hi
      have hi' : i = 0 := by omega
      subst i
      have hm := V.smul_mem b⁻¹ f.property
      rwa [hb, smul_smul, inv_mul_cancel₀ hb', one_smul] at hm
    · exact ⟨fun _ => b, hb', by simpa using hb⟩
  | succ n ih =>
    have h1 : (U^(n+1)) (U f) = 0 := by rw [← Module.End.mul_apply, ← pow_succ]; exact hk
    have h2 : (U^n) (U f) ≠ 0 := by rw [← Module.End.mul_apply, ← pow_succ]; exact hn
    obtain ⟨hm, c, hc, he⟩ := ih (U f) h1 h2
    let p : DiscMap := ∑ i ∈ Finset.range (n+1), c i • em a (i+1)
    have hp : Shift a p (U f : DiscMap) := by
      rw [he]
      exact shift_sum _ _ _ (fun i _ => shift_smul (c i) (em_shift_succ a i))
    have hz : Shift a ((f : DiscMap) - p) 0 := by
      have hh := shift_sub (shifted_lin D hD a f) hp
      change Shift a ((f : DiscMap) - p) ((U f : DiscMap) - (U f : DiscMap)) at hh
      simpa only [sub_self] using hh
    obtain ⟨b, hb⟩ := shift_ker hz
    have hf : (f : DiscMap) = p + b • em a 0 := by rw [← hb]; abel
    have hf' : (f : DiscMap) = (∑ i ∈ Finset.range n, c i • em a (i+1)) + c n • em a (n+1) + b • em a 0 := by
      rw [hf]
      dsimp [p]
      rw [Finset.sum_range_succ]
    have htop : em a (n+1) ∈ V := by
      have hlow : (∑ i ∈ Finset.range n, c i • em a (i+1)) ∈ V :=
        V.sum_mem fun i hi => V.smul_mem _ (hm (i+1) (by have := Finset.mem_range.mp hi; omega))
      have hz' := V.sub_mem (V.sub_mem f.property (V.smul_mem b (hm 0 (Nat.zero_le n)))) hlow
      rw [hf', add_sub_cancel_right, add_sub_cancel_left] at hz'
      simpa [smul_smul, inv_mul_cancel₀ hc] using V.smul_mem (c n)⁻¹ hz'
    constructor
    · intro i hi
      by_cases hi' : i ≤ n
      · exact hm i hi'
      · have : i = n+1 := by omega
        rwa [this]
    · refine ⟨fun i => if i = 0 then b else c (i-1), by simpa using hc, ?_⟩
      rw [hf, Finset.sum_range_succ']
      simp [p, add_comm]

set_option maxHeartbeats 1000000 in
lemma classify_disc {V : Submodule ℂ DiscMap} [FiniteDimensional ℂ V] (D : Module.End ℂ V)
    (hD : ∀ f : V, IsDiscDerivative (f : DiscMap) (D f : DiscMap)) : IsExponentialSpan V := by
  classical
  let s := D.finite_hasEigenvalue.toFinset
  have hs (a : ℂ) : a ∈ s ↔ D.HasEigenvalue a := D.finite_hasEigenvalue.mem_toFinset
  let P (a : ℂ) (k : ℕ) := ∀ f ∈ D.maxGenEigenspace a, ((D - a • 1)^k) f = 0
  have hex (a : ℂ) : ∃ k, P a k := by
    refine ⟨D.maxGenEigenspaceIndex a, fun f hf => ?_⟩
    rw [D.maxGenEigenspace_eq a] at hf
    exact Module.End.mem_genEigenspace_nat.mp hf
  let m (a : ℂ) := Nat.find (hex a)
  have hm0 (a : ℂ) (ha : a ∈ s) : 0 < m a := by
    by_contra! h
    have hh := Nat.find_spec (hex a)
    change P a (m a) at hh
    have h0 : m a = 0 := by omega
    rw [h0] at hh
    obtain ⟨f, hf⟩ := (hs a |>.mp ha).exists_hasEigenvector
    have hh' := hh f (D.eigenspace_le_maxGenEigenspace hf.1)
    exact hf.2 (by simpa using hh')
  have hall (a : ℂ) (ha : a ∈ s) (j : ℕ) (hj : j < m a) : em a j ∈ V := by
    have hpos := hm0 a ha
    have hn : ¬ P a (m a - 1) := Nat.find_min (hex a) (show m a - 1 < m a by omega)
    unfold P at hn
    push Not at hn
    obtain ⟨f, hf, hh⟩ := hn
    have hk := Nat.find_spec (hex a) f hf
    have he : m a - 1 + 1 = m a := by omega
    exact (exact_order_rep D hD a (m a - 1) f (he.symm ▸ hk) hh).1 j (by omega)
  refine ⟨s, m, hm0, le_antisymm ?_ ?_⟩
  · let W := Submodule.span ℂ {f : DiscMap | ∃ a ∈ s, ∃ j : ℕ, j < m a ∧ f = expMonomial a j}
    change V ≤ W
    have hle : (⨆ a, D.maxGenEigenspace a) ≤ W.comap V.subtype := by
      refine iSup_le fun a f hf => ?_
      change (f : DiscMap) ∈ W
      by_cases hf0 : f = 0
      · simpa [hf0] using W.zero_mem
      have ha : a ∈ s := by
        obtain ⟨k, hk⟩ := Module.End.mem_genEigenspace_top.mp hf
        have hv : D.HasGenEigenvector a k f := Module.End.hasGenEigenvector_iff.mpr ⟨Module.End.mem_genEigenspace_nat.mpr hk, hf0⟩
        exact (hs a).mpr (Module.End.hasEigenvalue_of_hasGenEigenvalue hv.hasUnifEigenvalue)
      let Q (k : ℕ) := ((D - a • 1)^k) f = 0
      have hQ : ∃ k, Q k := ⟨m a, Nat.find_spec (hex a) f hf⟩
      have hpos : 0 < Nat.find hQ := by
        by_contra! hn
        have he : Nat.find hQ = 0 := by omega
        have hh := Nat.find_spec hQ
        rw [he] at hh
        exact hf0 (by simpa [Q] using hh)
      let j := Nat.find hQ - 1
      have hj : j + 1 = Nat.find hQ := by dsimp [j]; omega
      have hn : ¬ Q j := Nat.find_min hQ (by omega)
      obtain ⟨_, c, _, hc⟩ := exact_order_rep D hD a j f (by rw [hj]; exact Nat.find_spec hQ) hn
      have hbound : Nat.find hQ ≤ m a := Nat.find_min' hQ (Nat.find_spec (hex a) f hf)
      rw [hc]
      refine W.sum_mem fun i hi => W.smul_mem _ ((em_mem W a i).mpr ?_)
      exact Submodule.subset_span ⟨a, ha, i, by have := Finset.mem_range.mp hi; omega, rfl⟩
    rw [D.iSup_maxGenEigenspace_eq_top] at hle
    exact fun f hf => hle (show (⟨f, hf⟩ : V) ∈ (⊤ : Submodule ℂ V) from trivial)
  · exact Submodule.span_le.mpr (by rintro _ ⟨a, ha, j, hj, rfl⟩; exact (em_mem V a j).mp (hall a ha j hj))

set_option maxHeartbeats 800000 in
lemma exp_closed_inv {V : Submodule ℂ DiscMap} (h : IsExponentialSpan V) :
    IsBanachInDiscAlgebra (V : Set DiscMap) ∧ DerivInvariant (V : Set DiscMap) := by
  classical
  obtain ⟨s, m, hm, rfl⟩ := h
  let S := {f : DiscMap | ∃ a ∈ s, ∃ j : ℕ, j < m a ∧ f = expMonomial a j}
  let W := Submodule.span ℂ S
  change IsBanachInDiscAlgebra (W : Set DiscMap) ∧ DerivInvariant (W : Set DiscMap)
  let t := s.biUnion fun a => (Finset.range (m a)).image (expMonomial a)
  have he : S = (t : Set DiscMap) := by ext f; simp [S, t, eq_comm]
  letI : FiniteDimensional ℂ W := by unfold W; rw [he]; exact FiniteDimensional.span_of_finite ℂ t.finite_toSet
  have hinv : DerivInvariant (W : Set DiscMap) := by
    intro f hf
    refine Submodule.span_induction (p := fun f _ => ∃ g ∈ W, IsDiscDerivative f g) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨a, ha, j, hj, rfl⟩
      have hmem (i : ℕ) (hi : i < m a) : em a i ∈ W :=
        (em_mem W a i).mpr (Submodule.subset_span ⟨a, ha, i, hi, rfl⟩)
      have hk : ∃ g ∈ W, Shift a (em a j) g := by
        cases j with
        | zero => exact ⟨0, W.zero_mem, em_shift_zero a⟩
        | succ j => exact ⟨em a j, hmem j (by omega), em_shift_succ a j⟩
      obtain ⟨g, hg, hD⟩ := hk
      refine ⟨_, W.smul_mem (j.factorial : ℂ) (W.add_mem hg (W.smul_mem a (hmem j hj))), ?_⟩
      rw [← em_scale a j]
      exact disc_smul _ hD
    · exact ⟨0, W.zero_mem, disc_zero⟩
    · rintro f g _ _ ⟨F, hF, df⟩ ⟨G, hG, dg⟩
      exact ⟨F+G, W.add_mem hF hG, disc_add df dg⟩
    · rintro a f _ ⟨F, hF, df⟩
      exact ⟨a • F, W.smul_mem a hF, disc_smul a df⟩
  exact ⟨⟨W.closed_of_finiteDimensional, fun f hf => disc_holo (hinv f hf).choose_spec.2⟩, hinv⟩

lemma alg_constants (A : NonUnitalSubalgebra ℂ DiscMap) (hf : FiniteDimensional ℂ A.toSubmodule) :
    A = ⊥ ∨ (A : Set DiscMap) = range (ContinuousMap.const (↥closedDisc) : ℂ → DiscMap) := by
  letI : FiniteDimensional ℂ A := hf
  let o : ↥closedDisc := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  have hconst (f : A) : (f : DiscMap) = ContinuousMap.const _ ((f : DiscMap) o) := by
    let T : Module.End ℂ A :=
      { toFun := fun g => f * g
        map_add' := mul_add f
        map_smul' := fun c g => mul_smul_comm c f g }
    have hS : (range (f : DiscMap)).Finite := by
      apply (T.finite_hasEigenvalue.insert 0).subset
      rintro b ⟨z, rfl⟩
      by_cases hz : (f : DiscMap) z = 0
      · exact Or.inl hz
      · apply Or.inr
        rw [mem_setOf_eq, Module.End.hasEigenvalue_iff_mem_spectrum, spectrum.mem_iff]
        intro hu
        have hu' : IsUnit (((f : DiscMap) z • 1 : Module.End ℂ A) - T) := by
          simpa [Algebra.algebraMap_eq_smul_one] using hu
        obtain ⟨u, hu⟩ := hu'
        have hg : (((f : DiscMap) z • 1 : Module.End ℂ A) - T) ((↑u⁻¹ : Module.End ℂ A) f) = f := by
          rw [← Module.End.mul_apply, ← hu, Units.mul_inv]
          rfl
        have hh := congrArg (fun g : A => (g : DiscMap) z) hg
        change (f : DiscMap) z * (((↑u⁻¹ : Module.End ℂ A) f : A) : DiscMap) z -
          (f : DiscMap) z * (((↑u⁻¹ : Module.End ℂ A) f : A) : DiscMap) z = (f : DiscMap) z at hh
        exact hz (by simpa using hh.symm)
    have hpre : IsPreconnected (range (f : DiscMap)) := by
      letI : PreconnectedSpace (↥closedDisc) := (isPreconnected_iff_preconnectedSpace.mp (convex_closedBall (0 : ℂ) 1).isPreconnected)
      exact isPreconnected_range (f : DiscMap).continuous
    have hss := hpre.isDiscrete_iff_subsingleton.mp hS.isDiscrete
    exact ContinuousMap.ext fun z => hss (mem_range_self z) (mem_range_self o)
  by_cases hb : A = ⊥
  · exact Or.inl hb
  · right
    have he : ∃ f : A, (f : DiscMap) ≠ 0 := by
      by_contra! hc
      apply hb
      apply bot_unique
      intro f h
      have hz : f = 0 := hc ⟨f, h⟩
      rw [hz]
      exact zero_mem _
    obtain ⟨f, hf⟩ := he
    have hn : (f : DiscMap) o ≠ 0 := by
      intro h
      exact hf (by simpa [h] using hconst f)
    apply Subset.antisymm
    · intro g hg
      exact ⟨g o, (hconst ⟨g, hg⟩).symm⟩
    · rintro _ ⟨c, rfl⟩
      have hm := A.smul_mem (c / (f : DiscMap) o) f.property
      have hh : (c / (f : DiscMap) o) • (f : DiscMap) = ContinuousMap.const _ c := by
        ext x
        have he := congrArg (fun f : DiscMap => f x) (hconst f)
        change (f : DiscMap) x = (f : DiscMap) o at he
        simpa [smul_eq_mul, he] using div_mul_cancel₀ c hn
      rwa [hh] at hm

lemma disc_alg_iff (A : NonUnitalSubalgebra ℂ DiscMap) :
    IsBanachInDiscAlgebra (A : Set DiscMap) ∧ DerivInvariant (A : Set DiscMap) ↔
    A = ⊥ ∨ (A : Set DiscMap) = range (ContinuousMap.const (↥closedDisc) : ℂ → DiscMap) := by
  constructor
  · rintro ⟨⟨hc, _⟩, hi⟩
    let V := A.toSubmodule
    exact alg_constants A (disc_fin V (discCLM V hc hi) (discCLM_spec V hc hi))
  · intro ha
    have hcl : IsClosed (A : Set DiscMap) := by
      rcases ha with h | h
      · rw [h, NonUnitalAlgebra.coe_bot]
        exact isClosed_singleton
      · rw [h]
        let o : ↥closedDisc := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
        have he : range (ContinuousMap.const (↥closedDisc) : ℂ → DiscMap) = ⋂ x : ↥closedDisc, {f : DiscMap | f x = f o} := by
          ext f
          rw [mem_iInter]
          constructor
          · rintro ⟨c, rfl⟩ x
            rfl
          · intro hf
            exact ⟨f o, ContinuousMap.ext fun x => (hf x).symm⟩
        rw [he]
        exact isClosed_iInter fun x => isClosed_eq (continuous_id.eval_const x) (continuous_id.eval_const o)
    have hD (f : DiscMap) (hf : f ∈ A) : IsDiscDerivative f 0 := by
      rcases ha with h | h
      · rw [h] at hf
        have hz : f = 0 := NonUnitalAlgebra.mem_bot.mp hf
        exact hz ▸ disc_zero
      · rw [← NonUnitalSubalgebra.mem_carrier, show A.carrier = (A : Set DiscMap) from rfl, h] at hf
        obtain ⟨c, rfl⟩ := hf
        exact disc_const c
    exact ⟨⟨hcl, fun f hf => disc_holo (hD f hf)⟩, fun f hf => ⟨0, A.zero_mem, hD f hf⟩⟩

noncomputable def smoothCoeff (n : ℕ) : ℝ := Real.exp (-Real.sqrt n)
lemma smoothCoeff_nonneg (n : ℕ) : 0 ≤ smoothCoeff n := (Real.exp_pos _).le
set_option maxHeartbeats 1000000 in
lemma smoothSummable (k : ℕ) : Summable (fun n : ℕ => smoothCoeff n * (n : ℝ)^k) := by
  have hu0 : Summable (fun n : ℕ => ((2 * (k+2)).factorial : ℝ) / (n : ℝ)^2) := by
    simpa only [div_eq_mul_inv] using ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))).mul_left ((2*(k+2)).factorial : ℝ))
  have hu : Summable (fun n : ℕ => ((2 * (k+2)).factorial : ℝ) / ((n+1 : ℕ) : ℝ)^2) := (summable_nat_add_iff 1).mpr hu0
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (smoothCoeff_nonneg (n+1)) (pow_nonneg (Nat.cast_nonneg (n+1)) k)) ?_ hu
  intro n
  have hn : (0 : ℝ) < (n.succ : ℝ) := by positivity
  change smoothCoeff n.succ * (n.succ : ℝ)^k ≤ _
  apply (le_div_iff₀ (pow_pos hn 2)).2
  have hs := Real.pow_div_factorial_le_exp (Real.sqrt (n.succ : ℝ)) (Real.sqrt_nonneg _) (2*(k+2))
  rw [div_le_iff₀ (by positivity), pow_mul, Real.sq_sqrt hn.le] at hs
  rw [smoothCoeff, Real.exp_neg, mul_assoc, ← pow_add, inv_mul_eq_div]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using hs)

noncomputable def smoothTerm (k n : ℕ) (z : ℂ) : ℂ :=
  (smoothCoeff n : ℂ) * (n.descFactorial k : ℂ) * z^(n-k)
noncomputable def smoothFun (k : ℕ) (z : ℂ) : ℂ := ∑' n, smoothTerm k n z

lemma boundSmoothTerm (k n : ℕ) {z : ℂ} (hz : z ∈ closedDisc) :
    ‖smoothTerm k n z‖ ≤ smoothCoeff n * (n : ℝ)^k := by
  have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hf : (n.descFactorial k : ℝ) ≤ (n : ℝ)^k := by exact_mod_cast Nat.descFactorial_le_pow n k
  have hp : ‖z‖^(n-k) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz'
  rw [smoothTerm, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (smoothCoeff_nonneg n)]
  calc
    smoothCoeff n * (n.descFactorial k : ℝ) * ‖z‖ ^ (n-k) ≤ smoothCoeff n * (n.descFactorial k : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hp (by unfold smoothCoeff; positivity)
    _ ≤ smoothCoeff n * (n : ℝ)^k := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hf (smoothCoeff_nonneg n)

lemma derivSmoothTerm (k n : ℕ) (z : ℂ) : HasDerivAt (smoothTerm k n) (smoothTerm (k+1) n z) z := by
  have h := ((hasDerivAt_id z).pow (n-k)).const_mul ((smoothCoeff n : ℂ) * (n.descFactorial k : ℂ))
  have he : smoothTerm (k+1) n z = (smoothCoeff n : ℂ) * (n.descFactorial k : ℂ) * ((n-k : ℕ) * z^(n-k-1) * 1) := by
    simp only [smoothTerm, Nat.descFactorial_succ, Nat.cast_mul, mul_one]
    rw [show n-k-1 = n-(k+1) by omega]
    ring
  rw [he]
  exact h

lemma derivSmoothFun (k : ℕ) {z : ℂ} (hz : z ∈ openDisc) :
    HasDerivAt (smoothFun k) (smoothFun (k+1) z) z := by
  have hd : ∀ j, TendstoUniformlyOn (fun s : Finset ℕ => fun z : ℂ => ∑ n ∈ s, smoothTerm j n z)
      (smoothFun j) atTop closedDisc := fun j =>
    tendstoUniformlyOn_tsum (smoothSummable j) fun n z hz => boundSmoothTerm j n hz
  refine hasDerivAt_of_tendstoUniformlyOn (f := fun s : Finset ℕ => fun z : ℂ => ∑ n ∈ s, smoothTerm k n z)
      Metric.isOpen_ball ((hd (k+1)).mono dsub) ?_ (fun w hw => (hd k).tendsto_at (dsub hw)) hz
  refine Eventually.of_forall fun s w hw => ?_
  have he : (∑ i ∈ s, smoothTerm k i) = (fun z : ℂ => ∑ i ∈ s, smoothTerm k i z) := by
    funext z
    exact Finset.sum_apply _ _ _
  rw [← he]
  exact HasDerivAt.sum (u := s) fun n _ => derivSmoothTerm k n w

lemma smoothCont (k : ℕ) : ContinuousOn (smoothFun k) closedDisc :=
  continuousOn_tsum (fun n => by unfold smoothTerm; fun_prop) (smoothSummable k) fun n z hz => boundSmoothTerm k n hz

lemma smoothIter (k : ℕ) : EqOn (iteratedDeriv k (smoothFun 0)) (smoothFun k) openDisc := by
  induction k with
  | zero => simp [iteratedDeriv_zero, EqOn]
  | succ k ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    exact ((derivSmoothFun k hz).congr_of_eventuallyEq
      (by filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw using ih hw)).deriv

noncomputable def smoothSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => (smoothCoeff n : ℂ))

lemma smoothPowSeries : HasFPowerSeriesOnBall (smoothFun 0) smoothSeries 0 1 := by
  have hs : Summable (fun n => ‖smoothSeries n‖ * (1 : ℝ)^n) := by
    simpa [smoothSeries, FormalMultilinearSeries.ofScalars, norm_smul, abs_of_nonneg (smoothCoeff_nonneg _)] using smoothSummable 0
  refine ⟨smoothSeries.le_radius_of_summable (r := 1) (by simpa using hs), zero_lt_one, ?_⟩
  intro z hz
  have hz' : z ∈ closedDisc := by
    change edist z 0 < 1 at hz
    rw [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hz
    exact Metric.ball_subset_closedBall hz
  have hh := ((smoothSummable 0).of_norm_bounded (fun n => boundSmoothTerm 0 n hz')).hasSum
  convert hh using 1
  · ext n
    simp [smoothSeries, FormalMultilinearSeries.ofScalars, smoothTerm]
  · simp [smoothFun]

lemma biggerBall (U : Set ℂ) (ho : IsOpen U) (hU : closedDisc ⊆ U) :
    ∃ r : ℝ≥0, 1 < r ∧ Metric.closedBall (0 : ℂ) r ⊆ U := by
  have hK : IsCompact closedDisc := isCompact_closedBall _ _
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open ho hU
  let R : ℝ := 1 + δ/2
  have hR : 0 < R := by dsimp [R]; linarith
  refine ⟨⟨R, hR.le⟩, by change 1 < R; dsimp [R]; linarith, ?_⟩
  intro z hz
  change z ∈ Metric.closedBall (0 : ℂ) R at hz
  have hzn : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  let w : ℂ := R⁻¹ • z
  have hw : w ∈ closedDisc := by
    simp only [Metric.mem_closedBall, dist_zero_right, w, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    simpa [hR.ne'] using mul_le_mul_of_nonneg_left hzn (inv_nonneg.mpr hR.le)
  apply hδU (Metric.ball_subset_thickening hw δ _)
  have he : z - w = (δ/2/R) • z := by
    change z - R⁻¹ • z = _
    have h : 1 - R⁻¹ = δ/2/R := by
      field_simp [hR.ne']
      dsimp [R]
      ring
    rw [← h, sub_smul, one_smul]
  rw [Metric.mem_ball, dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hb := mul_le_mul_of_nonneg_left hzn (show 0 ≤ δ/2/R by positivity)
  have ha : δ/2/R * R = δ/2 := div_mul_cancel₀ _ hR.ne'
  linarith

lemma noSmoothExt : ¬ (∃ (U : Set ℂ) (F : ℂ → ℂ), IsOpen U ∧ closedDisc ⊆ U ∧
        DifferentiableOn ℂ F U ∧ EqOn F (smoothFun 0) openDisc) := by
  rintro ⟨U, F, ho, hU, hd, he⟩
  obtain ⟨r, hr, hrU⟩ := biggerBall U ho hU
  have hs := (hd.mono hrU).hasFPowerSeriesOnBall (R := r) (zero_lt_one.trans hr)
  have hp := hs.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually smoothPowSeries.hasFPowerSeriesAt
    (by filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num) : (0 : ℂ) ∈ openDisc)] with z hz using he hz)
  rw [hp] at hs
  let x : ℝ := (1 + r) / 2
  have hx : 1 < x := by dsimp [x]; linarith [show (1 : ℝ) < r from hr]
  have hx' : x < r := by dsimp [x]; linarith [show (1 : ℝ) < r from hr]
  let z : ℂ := (x : ℂ)
  have hz : z ∈ Metric.eball 0 (r : ℝ≥0∞) := by
    change edist (x : ℂ) 0 < (r : ℝ≥0∞)
    rw [edist_dist, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans (show (1 : ℝ) < r from hr))]
    exact hx'
  have ht := (hs.hasSum hz).summable.tendsto_atTop_zero.norm
  have ht' : Tendsto (fun n : ℕ => Real.exp (Real.log x * n - Real.sqrt n)) atTop (𝓝 0) := by
    simp only [norm_zero] at ht
    convert ht using 1
    ext n
    simp only [smoothSeries, FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
      smul_eq_mul, norm_mul, norm_pow, z, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (smoothCoeff_nonneg n), abs_of_pos (show 0 < x by linarith)]
    rw [smoothCoeff, Real.exp_sub, mul_comm (Real.log x), Real.exp_nat_mul, Real.exp_log (show 0 < x by linarith), Real.exp_neg, div_eq_mul_inv, mul_comm]
  have hl : 0 < Real.log x := Real.log_pos hx
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / (Real.log x)^2)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht' 1 zero_lt_one)
  let n := max N M
  have hn : (1 : ℝ) / (Real.log x)^2 ≤ n := hN.trans (by exact_mod_cast le_max_left N M)
  have hk : Real.sqrt n ≤ Real.log x * n := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · have hb := (div_le_iff₀ (sq_pos_of_pos hl)).mp hn
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr hb)]
  have hge := Real.one_le_exp_iff.mpr (sub_nonneg.mpr hk)
  have hlt := hM n (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hlt
  exact (not_lt_of_ge hge) hlt

lemma smoothExist : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f openDisc ∧
      (∀ n : ℕ, ∃ g : DiscMap, ∀ z : ↥closedDisc, (z : ℂ) ∈ openDisc →
        g z = iteratedDeriv n f (z : ℂ)) ∧
      ¬ (∃ (U : Set ℂ) (F : ℂ → ℂ), IsOpen U ∧ closedDisc ⊆ U ∧
        DifferentiableOn ℂ F U ∧ Set.EqOn F f openDisc) := by
  refine ⟨smoothFun 0, fun z hz => (derivSmoothFun 0 hz).differentiableAt.differentiableWithinAt, ?_, noSmoothExt⟩
  intro n
  exact ⟨⟨fun z => smoothFun n z, continuousOn_iff_continuous_restrict.mp (smoothCont n)⟩, fun z hz => (smoothIter n hz).symm⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_328521.main := by
  refine ⟨?_, ?_, OMA.disc_alg_iff, OMA.smoothExist⟩
  · intro V
    refine ⟨?_, OMA.exp_closed_inv⟩
    rintro ⟨⟨hc, _⟩, hi⟩
    let T := OMA.discCLM V hc hi
    letI := OMA.disc_fin V T (OMA.discCLM_spec V hc hi)
    exact OMA.classify_disc T.toLinearMap (OMA.discCLM_spec V hc hi)
  · intro V
    constructor
    · rintro ⟨_, T, hT⟩
      letI := OMA.disc_fin V T hT
      exact OMA.classify_disc T.toLinearMap hT
    · intro h
      obtain ⟨hc, hi⟩ := OMA.exp_closed_inv h
      exact ⟨hc, OMA.discCLM V hc.1 hi, OMA.discCLM_spec V hc.1 hi⟩
