import OMAStatements.S_mo_225259

open OMA.S_mo_225259 Filter Asymptotics Set Bundle
open scoped ContDiff Topology BigOperators

namespace OMA.JetProof

abbrev punct : Filter ℝ := 𝓝[({0}ᶜ : Set ℝ)] 0
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma nat_le_smooth (n : ℕ) : (↑n : ℕ∞ω) ≤ ∞ := by
  exact_mod_cast (show (↑n : ℕ∞) ≤ ⊤ from le_top)

lemma localTaylor {f : ℝ → E} (hf : ContDiffAt ℝ ∞ f 0) (n : ℕ)
    (hz : ∀ j ≤ n, iteratedDeriv j f 0 = 0) :
    (fun t => f t - t ^ (n + 1) • (((((n : ℝ) + 1) * n.factorial)⁻¹ : ℝ) •
       iteratedDeriv (n+1) f 0)) =o[punct] (fun t : ℝ => t ^ (n+1)) := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (nat_le_smooth (n+1)) (by simp)
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  let b := Metric.ball (0 : ℝ) r
  have hb : b ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ hr
  have h0 : (0 : ℝ) ∈ b := mem_of_mem_nhds hb
  have hu : UniqueDiffOn ℝ b := Metric.isOpen_ball.uniqueDiffOn
  have hd (j : ℕ) : iteratedDerivWithin j f b 0 = iteratedDeriv j f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hu (hf.of_le (nat_le_smooth j)) h0
  have hvan : ∀ j ≤ n, ∀ t, taylorWithinEval f j b 0 t = 0 := by
    intro j
    induction j with
    | zero => intro _ t; rw [taylor_within_zero_eval]; simpa using hz 0 (Nat.zero_le n)
    | succ j ih => intro hj t; rw [taylorWithinEval_succ, ih (by omega), hd, hz _ hj, smul_zero, add_zero]
  have ht := taylor_isLittleO (convex_ball (0 : ℝ) r) h0 (hfs.mono hrs)
  have hfilter : 𝓝[b] (0 : ℝ) = 𝓝 0 := by
    unfold nhdsWithin
    exact inf_eq_left.mpr (Filter.le_principal_iff.mpr hb)
  change (fun x => f x - taylorWithinEval f (n+1) b 0 x) =o[𝓝[b] 0] (fun x => (x - 0) ^ (n+1)) at ht
  rw [hfilter] at ht
  have hh (t : ℝ) : taylorWithinEval f (n+1) b 0 t =
       t ^ (n+1) • (((((n : ℝ) + 1) * n.factorial)⁻¹ : ℝ) • iteratedDeriv (n+1) f 0) := by
    rw [taylorWithinEval_succ, hvan _ le_rfl, zero_add, hd, sub_zero, smul_smul, mul_comm]
  simp only [hh, sub_zero] at ht
  exact ht.mono nhdsWithin_le_nhds

lemma powO {k : ℝ} {j : ℕ} (hj : (j : ℝ) ≤ k) :
    (fun t : ℝ => |t| ^ k) =O[punct] (fun t : ℝ => t ^ j) := by
  apply IsBigO.of_bound 1
  have hne : ∀ᶠ t in punct, t ≠ 0 := eventually_mem_nhdsWithin
  have hb : ∀ᶠ t in punct, t ∈ Metric.ball (0 : ℝ) 1 := nhdsWithin_le_nhds (Metric.ball_mem_nhds _ zero_lt_one)
  filter_upwards [hne, hb] with t ht ht'
  have hlt : |t| < 1 := by simpa [Real.dist_eq] using ht'
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, ← Real.rpow_natCast, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr ht) hlt.le hj

lemma powo {k : ℝ} {j : ℕ} (hj : k < (j : ℝ)) :
    (fun t : ℝ => t ^ j) =o[punct] (fun t : ℝ => |t| ^ k) := by
  apply IsLittleO.of_norm_left
  apply (isLittleO_iff_tendsto' (f := fun t : ℝ => ‖t ^ j‖) (g := fun t => |t| ^ k) ?_).2
  · have hp : 0 < (j : ℝ) - k := sub_pos.mpr hj
    have hc := (Real.continuousAt_rpow_const (|(0 : ℝ)|) ((j : ℝ) - k) (Or.inr hp.le)).comp (continuous_abs.continuousAt (x := (0 : ℝ)))
    have hh : Tendsto (fun t : ℝ => |t| ^ ((j : ℝ) - k)) punct (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hp.ne'] using (show Tendsto _ punct _ from hc.mono_left nhdsWithin_le_nhds)
    apply hh.congr'
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := ({0}ᶜ : Set ℝ))] with t ht
    rw [Real.norm_eq_abs, abs_pow, ← Real.rpow_natCast, Real.rpow_sub (abs_pos.mpr (by simpa using ht))]
  · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := ({0}ᶜ : Set ℝ))] with t ht
    exact fun h => (Real.rpow_pos_of_pos (abs_pos.mpr (by simpa using ht)) k).ne' h |>.elim

lemma smulO (j : ℕ) (v : E) : (fun t : ℝ => t ^ j • v) =O[punct] (fun t : ℝ => t ^ j) := by
  exact IsBigO.of_bound ‖v‖ (Eventually.of_forall fun t => by rw [norm_smul, mul_comm])

lemma contact_zero {k : ℝ} (hk : 0 ≤ k) {f : ℝ → E} (hf : ContDiffAt ℝ ∞ f 0)
    (h0 : f 0 = 0) : (f =o[punct] (fun t : ℝ => |t| ^ k)) ↔
       ∀ j ≤ ⌊k⌋₊, iteratedDeriv j f 0 = 0 := by
  constructor
  · intro h j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      cases j with
      | zero => simpa using h0
      | succ n =>
        have hr := localTaylor hf n (fun i hi => ih i (by omega) (by omega))
        have hc : (fun t => t ^ (n+1) • (((((n : ℝ) + 1) * n.factorial)⁻¹ : ℝ) •
           iteratedDeriv (n+1) f 0)) =o[punct] (fun t : ℝ => t ^ (n+1)) := by
          have h' := h.trans_isBigO (powO ((Nat.cast_le.mpr hj).trans (Nat.floor_le hk)))
          simpa only [sub_sub_cancel] using h'.sub hr
        let v := (((((n : ℝ) + 1) * n.factorial)⁻¹ : ℝ) • iteratedDeriv (n+1) f 0)
        by_contra hnz
        have hv : v ≠ 0 := smul_ne_zero (by positivity) hnz
        have hh := hc.bound (half_pos (norm_pos_iff.mpr hv))
        have hh' : ∀ᶠ t in punct, False := by
          filter_upwards [hh, eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := ({0}ᶜ : Set ℝ))] with t ht ht'
          change ‖t ^ (n+1) • v‖ ≤ ‖v‖ / 2 * ‖t ^ (n+1)‖ at ht
          rw [norm_smul, mul_comm ‖t ^ (n+1)‖] at ht
          have ht0 : 0 < ‖t ^ (n+1)‖ := norm_pos_iff.mpr (pow_ne_zero _ (by simpa using ht'))
          have hle := le_of_mul_le_mul_right ht ht0
          linarith [norm_pos_iff.mpr hv]
        exact Filter.eventually_const.mp hh'
  · intro h
    have hr := localTaylor hf ⌊k⌋₊ h
    have hh := hr.isBigO.add (smulO (⌊k⌋₊+1)
      (((((⌊k⌋₊ : ℕ) : ℝ) + 1) * (⌊k⌋₊ : ℕ).factorial)⁻¹ • iteratedDeriv (⌊k⌋₊+1) f 0))
    have h' : f =O[punct] (fun t : ℝ => t ^ (⌊k⌋₊+1)) := by simpa only [sub_add_cancel] using hh
    exact h'.trans_isLittleO (powo (by simpa using Nat.lt_floor_add_one k))

noncomputable abbrev selfI (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := modelWithCornersSelf ℝ E
abbrev V (m : ℕ) (E : Type*) := Fin m → E
noncomputable abbrev prodI (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) := (selfI E).prod (selfI (V m E))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

lemma coord_smooth (e : SmoothChart E M) {p : M} (hp : p ∈ e.val.source)
    (a : Curve (E := E) p) : ContDiffAt ℝ ∞ (fun t : ℝ => e.val (a.val t)) 0 := by
  have he := contMDiffAt_of_mem_maximalAtlas e.property hp
  rw [← a.property.1] at he
  exact (he.comp 0 a.property.2).contDiffAt

lemma change_smooth (e d : SmoothChart E M) {p : M} (hp : p ∈ e.val.source)
    (hq : p ∈ d.val.source) : ContDiffAt ℝ ∞ (fun x : E => d.val (e.val.symm x)) (e.val p) := by
  have hd := contMDiffAt_of_mem_maximalAtlas d.property hq
  rw [← e.val.left_inv hp] at hd
  exact (hd.comp _ (contMDiffAt_symm_of_mem_maximalAtlas e.property (e.val.map_source hp))).contDiffAt

lemma eventual_source (e : SmoothChart E M) {p : M} (hp : p ∈ e.val.source)
    (a : Curve (E := E) p) : ∀ᶠ t in 𝓝 (0 : ℝ), a.val t ∈ e.val.source := by
  apply a.property.2.continuousAt
  rw [a.property.1]
  exact e.val.open_source.mem_nhds hp

lemma transfer (e d : SmoothChart E M) {p : M} (hp : p ∈ e.val.source)
    (hq : p ∈ d.val.source) (a b : Curve (E := E) p) (k : ℝ)
    (h : ContactIn k e.val a b) : ContactIn k d.val a b := by
  obtain ⟨K, s, hs, hK⟩ := ((change_smooth e d hp hq).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
  have hm (c : Curve (E := E) p) : ∀ᶠ t in 𝓝 (0 : ℝ), e.val (c.val t) ∈ s := by
    apply (coord_smooth e hp c).continuousAt
    simpa only [c.property.1] using hs
  apply IsBigO.trans_isLittleO _ h
  apply IsBigO.of_bound (K : ℝ)
  apply nhdsWithin_le_nhds
  filter_upwards [hm a, hm b, eventual_source e hp a, eventual_source e hp b] with t ha hb ha' hb'
  have hh := hK.dist_le_mul _ ha _ hb
  change dist (d.val (e.val.symm (e.val (a.val t)))) (d.val (e.val.symm (e.val (b.val t)))) ≤ _ at hh
  simpa only [e.val.left_inv ha', e.val.left_inv hb', dist_eq_norm] using hh

lemma contact_jet {k : ℝ} (hk : 0 ≤ k) (e : SmoothChart E M) {p : M} (hp : p ∈ e.val.source)
    (a b : Curve (E := E) p) : ContactIn k e.val a b ↔ jetCoordinates ⌊k⌋₊ e.val a = jetCoordinates ⌊k⌋₊ e.val b := by
  have ha := coord_smooth e hp a
  have hb := coord_smooth e hp b
  let f : ℝ → E := fun t => e.val (a.val t) - e.val (b.val t)
  have hf : ContDiffAt ℝ ∞ f 0 := ha.sub hb
  have hf0 : f 0 = 0 := by simp [f, a.property.1, b.property.1]
  change (f =o[punct] (fun t : ℝ => |t| ^ k)) ↔ _
  refine (contact_zero hk hf hf0).trans ?_
  have hd (j : ℕ) : iteratedDeriv j f 0 =
      iteratedDeriv j (fun t => e.val (a.val t)) 0 - iteratedDeriv j (fun t => e.val (b.val t)) 0 :=
    iteratedDeriv_fun_sub (ha.of_le (nat_le_smooth j)) (hb.of_le (nat_le_smooth j))
  constructor
  · intro h
    funext i
    have hh := h (i.val+1) (by omega)
    rw [hd, sub_eq_zero] at hh
    exact hh
  · intro h j hj
    cases j with
    | zero => simpa using hf0
    | succ j =>
      rw [hd, sub_eq_zero]
      exact congrFun h ⟨j, by omega⟩

noncomputable def poly {m : ℕ} (x : E) (v : V m E) (t : ℝ) : E :=
  x + ∑ i : Fin m, t ^ (i.val+1) • (((i.val+1).factorial : ℝ)⁻¹ • v i)

@[simp] lemma poly_zero {m : ℕ} (x : E) (v : V m E) : poly x v 0 = x := by simp [poly]

lemma poly_smooth {m : ℕ} : ContDiff ℝ ∞ (fun z : (E × V m E) × ℝ => poly z.1.1 z.1.2 z.2) := by
  unfold poly
  fun_prop

lemma poly_at {m : ℕ} (x : E) (v : V m E) : ContDiff ℝ ∞ (poly x v) :=
  poly_smooth.comp (show ContDiff ℝ ∞ (fun t : ℝ => ((x,v),t)) by fun_prop)

lemma poly_deriv {m : ℕ} (x : E) (v : V m E) (i : Fin m) :
    iteratedDeriv (i.val+1) (poly x v) 0 = v i := by
  classical
  unfold poly
  rw [iteratedDeriv_const_add (by omega : 0 < i.val+1) x]
  rw [iteratedDeriv_fun_sum (fun j _ => by fun_prop)]
  have h (j : Fin m) : iteratedDeriv (i.val+1) (fun t : ℝ => t ^ (j.val+1) • (((j.val+1).factorial : ℝ)⁻¹ • v j)) 0 =
       ((if i.val+1 = j.val+1 then (j.val+1).factorial else 0 : ℕ) : ℝ) • (((j.val+1).factorial : ℝ)⁻¹ • v j) := by
    rw [iteratedDeriv_smul_const (by fun_prop : ContDiffAt ℝ (↑(i.val+1 : ℕ)) (fun t : ℝ => t ^ (j.val+1)) 0), iteratedDeriv_fun_pow_zero]
  simp_rw [h]
  rw [Finset.sum_eq_single i]
  · simp [smul_smul, Nat.factorial_ne_zero]
  · intro j _ hj
    have hne : i.val ≠ j.val := fun hh => hj (Fin.ext hh.symm)
    simp [hne]
  · simp

noncomputable def polyCurve {m : ℕ} (e : SmoothChart E M) {p : M} (hp : p ∈ e.val.source) (v : V m E) : Curve (E := E) p := by
  refine ⟨fun t => e.val.symm (poly (e.val p) v t), ?_, ?_⟩
  · simp [e.val.left_inv hp]
  · have he := contMDiffAt_symm_of_mem_maximalAtlas e.property (e.val.map_source hp)
    rw [← poly_zero (e.val p) v] at he
    exact he.comp 0 (poly_at (e.val p) v).contDiffAt.contMDiffAt

lemma polyCurve_coords {m : ℕ} (e : SmoothChart E M) {p : M} (hp : p ∈ e.val.source) (v : V m E) :
    jetCoordinates m e.val (polyCurve e hp v) = v := by
  have hh : ∀ᶠ t in 𝓝 (0 : ℝ), poly (e.val p) v t ∈ e.val.target := by
    apply (poly_at (e.val p) v).continuous.continuousAt
    simpa using e.val.open_target.mem_nhds (e.val.map_source hp)
  have he : (fun t => e.val ((polyCurve e hp v).val t)) =ᶠ[𝓝 (0 : ℝ)] poly (e.val p) v :=
    hh.mono (fun t ht => e.val.right_inv ht)
  funext i
  exact (he.iteratedDeriv_eq _).trans (poly_deriv _ _ _)

lemma smooth_partial {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P × ℝ → E} {s : Set (P × ℝ)} (hs : IsOpen s)
    (hg : ∀ z ∈ s, ContDiffAt ℝ ∞ g z) (n : ℕ) :
    ∀ z ∈ s, ContDiffAt ℝ ∞ (fun x : P × ℝ => iteratedDeriv n (fun t => g (x.1,t)) x.2) z := by
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    let G := fun x : P × ℝ => iteratedDeriv n (fun t => g (x.1,t)) x.2
    intro z hz
    have hc : ContDiffAt ℝ ∞ (fun x => fderiv ℝ G x ((0,1) : P × ℝ)) z :=
      ((ih z hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [hs.mem_nhds hz] with x hx
    have hD := ((ih x hx).differentiableAt (by simp)).hasFDerivAt
    have hh : HasDerivAt (fun t : ℝ => (x.1,t)) ((0,1) : P × ℝ) x.2 :=
      (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
    rw [iteratedDeriv_succ]
    exact (hD.comp_hasDerivAt x.2 hh).deriv

noncomputable def trMap {m : ℕ} (e d : SmoothChart E M) (z : M × V m E) : M × V m E :=
  (z.1, fun i => iteratedDeriv (i.val+1) (fun t => d.val (e.val.symm (poly (e.val z.1) z.2 t))) 0)

lemma trMap_smooth {m : ℕ} (e d : SmoothChart E M) :
    ContMDiffOn (prodI E m) (prodI E m) ∞ (trMap (m := m) e d) {z | z.1 ∈ e.val.source ∩ d.val.source} := by
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  let P := fun w : (E × V m E) × ℝ => poly w.1.1 w.1.2 w.2
  let g : (E × V m E) × ℝ → E := fun w => d.val (e.val.symm (P w))
  let s := P ⁻¹' (e.val.symm.trans d.val).source
  have hs : IsOpen s := (e.val.symm.trans d.val).open_source.preimage (poly_smooth (E := E) (m := m)).continuous
  have hg : ∀ w ∈ s, ContDiffAt ℝ ∞ g w := by
    intro w hw
    have hx : P w ∈ e.val.target ∧ e.val.symm (P w) ∈ d.val.source := hw
    have h := change_smooth e d (p := e.val.symm (P w)) (e.val.map_target hx.1) hx.2
    rw [e.val.right_inv hx.1] at h
    have hP : ContDiffAt ℝ ∞ P w := poly_smooth.contDiffAt
    exact h.comp w hP
  have hz' : ((e.val z.1,z.2), (0 : ℝ)) ∈ s := by
    change poly (e.val z.1) z.2 0 ∈ e.val.target ∧ e.val.symm (poly (e.val z.1) z.2 0) ∈ d.val.source
    simpa only [poly_zero, e.val.left_inv hz.1] using And.intro (e.val.map_source hz.1) hz.2
  have hπ : ContMDiffAt (prodI E m) (selfI E) ∞ (fun w : M × V m E => w.1) z := contMDiff_fst.contMDiffAt
  have hσ : ContMDiffAt (prodI E m) (selfI (V m E)) ∞ (fun w : M × V m E => w.2) z := contMDiff_snd.contMDiffAt
  have hh : ContMDiffAt (prodI E m) (selfI (E × V m E)) ∞ (fun w : M × V m E => (e.val w.1,w.2)) z :=
    ((contMDiffAt_of_mem_maximalAtlas e.property hz.1).comp z hπ).prodMk_space hσ
  have hC : ContDiffAt ℝ ∞ (fun x : E × V m E => fun i : Fin m => iteratedDeriv (i.val+1) (fun t => g (x,t)) 0) (e.val z.1,z.2) := by
    apply contDiffAt_pi.mpr
    intro i
    have hD : ContDiffAt ℝ ∞ (fun x : E × V m E => (x, (0 : ℝ))) (e.val z.1,z.2) := by fun_prop
    exact (smooth_partial hs hg (i.val+1) _ hz').comp (e.val z.1,z.2) hD
  exact hπ.prodMk (hC.contMDiffAt.comp z hh)

abbrev J (m : ℕ) (p : M) := JetFiber (E := E) m p
abbrev qj (m : ℕ) (p : M) (a : Curve (E := E) p) : J (E := E) m p := Quot.mk _ a
abbrev qf (k : ℝ) (p : M) (a : Curve (E := E) p) : ContactFiber (E := E) k p := Quot.mk _ a
variable [IsManifold (selfI E) ∞ M]
noncomputable def std (p : M) : SmoothChart E M := ⟨chartAt E p, IsManifold.chart_mem_maximalAtlas (I := selfI E) (n := ∞) p⟩

lemma compat {k : ℝ} (hk : 0 ≤ k) (e : SmoothChart E M) (p : M) (hp : p ∈ e.val.source)
    (a b : Curve (E := E) p) : (ContactIn k e.val a b ↔ ContactIn k (chartAt E p) a b) ∧
      (ContactIn k e.val a b ↔ jetCoordinates ⌊k⌋₊ e.val a = jetCoordinates ⌊k⌋₊ e.val b) :=
  ⟨⟨transfer e (std p) hp (mem_chart_source E p) a b k,
     transfer (std p) e (mem_chart_source E p) hp a b k⟩, contact_jet hk e hp a b⟩

lemma jet_compat {k : ℝ} (hk : 0 ≤ k) (e : SmoothChart E M) (p : M) (hp : p ∈ e.val.source)
    (a b : Curve (E := E) p) :
    jetCoordinates ⌊k⌋₊ (chartAt E p) a = jetCoordinates ⌊k⌋₊ (chartAt E p) b ↔
      jetCoordinates ⌊k⌋₊ e.val a = jetCoordinates ⌊k⌋₊ e.val b :=
  (contact_jet hk (std p) (mem_chart_source E p) a b).symm.trans
    ((compat hk e p hp a b).1.symm.trans (contact_jet hk e hp a b))

noncomputable def jetEquiv {k : ℝ} (hk : 0 ≤ k) (e : SmoothChart E M) (p : M) (hp : p ∈ e.val.source) : J (E := E) ⌊k⌋₊ p ≃ V ⌊k⌋₊ E where
  toFun := Quot.lift (jetCoordinates ⌊k⌋₊ e.val) (fun a b h => (jet_compat hk e p hp a b).mp h)
  invFun v := qj ⌊k⌋₊ p (polyCurve e hp v)
  left_inv := Quot.ind fun _a => Quot.sound ((jet_compat hk e p hp _ _).mpr (polyCurve_coords e hp _))
  right_inv v := polyCurve_coords e hp v

noncomputable def toCoords {k : ℝ} (hk : 0 ≤ k) (e : SmoothChart E M)
    (z : TotalSpace (V ⌊k⌋₊ E) (J (E := E) (M := M) ⌊k⌋₊)) : M × V ⌊k⌋₊ E := by
  classical
  exact (z.proj, if hp : z.proj ∈ e.val.source then jetEquiv hk e z.proj hp z.snd else 0)

noncomputable def fromCoords {k : ℝ} (hk : 0 ≤ k) (e : SmoothChart E M)
    (z : M × V ⌊k⌋₊ E) : TotalSpace (V ⌊k⌋₊ E) (J (E := E) (M := M) ⌊k⌋₊) := by
  classical
  exact ⟨z.1, if hp : z.1 ∈ e.val.source then (jetEquiv hk e z.1 hp).symm z.2
      else (jetEquiv hk (std z.1) z.1 (mem_chart_source E z.1)).symm z.2⟩

lemma toCoords_mk {k : ℝ} (hk : 0 ≤ k) (e : SmoothChart E M) {p : M} (hp : p ∈ e.val.source)
    (v : J (E := E) ⌊k⌋₊ p) : toCoords hk e ⟨p,v⟩ = (p, jetEquiv hk e p hp v) := by
  simp [toCoords, hp]

lemma fromCoords_mk {k : ℝ} (hk : 0 ≤ k) (e : SmoothChart E M) {p : M} (hp : p ∈ e.val.source)
    (v : V ⌊k⌋₊ E) : fromCoords hk e (p,v) = ⟨p,(jetEquiv hk e p hp).symm v⟩ := by
  simp [fromCoords, hp]

noncomputable def prep {k : ℝ} (hk : 0 ≤ k) (e : SmoothChart E M) :
    Pretrivialization (V ⌊k⌋₊ E) (TotalSpace.proj (F := V ⌊k⌋₊ E) (E := J (E := E) (M := M) ⌊k⌋₊)) := by
  refine { toFun := toCoords hk e, invFun := fromCoords hk e,
           source := TotalSpace.proj ⁻¹' e.val.source, target := e.val.source ×ˢ univ,
           map_source' := ?_, map_target' := ?_, left_inv' := ?_, right_inv' := ?_,
           open_target := e.val.open_source.prod isOpen_univ, baseSet := e.val.source,
           open_baseSet := e.val.open_source, source_eq := rfl, target_eq := rfl, proj_toFun := fun _ _ => rfl }
  · intro z hz; exact ⟨hz, mem_univ _⟩
  · intro z hz; exact hz.1
  · rintro ⟨p,v⟩ (hp : p ∈ e.val.source)
    rw [toCoords_mk hk e hp, fromCoords_mk hk e hp, Equiv.symm_apply_apply]
  · rintro ⟨p,v⟩ hz
    have hp : p ∈ e.val.source := hz.1
    rw [fromCoords_mk hk e hp, toCoords_mk hk e hp, Equiv.apply_symm_apply]

lemma prep_apply {k : ℝ} (hk : 0 ≤ k) (e : SmoothChart E M) {p : M} (hp : p ∈ e.val.source) (a : Curve (E := E) p) :
    prep hk e ⟨p, qj ⌊k⌋₊ p a⟩ = (p, jetCoordinates ⌊k⌋₊ e.val a) := by
  exact toCoords_mk hk e hp _

lemma prep_change {k : ℝ} (hk : 0 ≤ k) (e d : SmoothChart E M) (z : M × V ⌊k⌋₊ E)
    (hp : z.1 ∈ e.val.source) (hq : z.1 ∈ d.val.source) :
    prep hk d ((prep hk e).toPartialEquiv.symm z) = trMap e d z := by
  change prep hk d (fromCoords hk e (z.1,z.2)) = _
  rw [fromCoords_mk hk e hp]
  change prep hk d ⟨z.1, qj ⌊k⌋₊ z.1 (polyCurve e hp z.2)⟩ = _
  exact prep_apply hk d hq _

lemma buildJ {k : ℝ} (hk : 0 ≤ k) :
    ∃ τ : TopologicalSpace (TotalSpace (V ⌊k⌋₊ E) (J (E := E) (M := M) ⌊k⌋₊)), letI := τ;
      HasJetTrivializations ⌊k⌋₊ (J (E := E) (M := M) ⌊k⌋₊) (qj ⌊k⌋₊) := by
  let m := ⌊k⌋₊
  letI (p : M) : TopologicalSpace (J (E := E) m p) :=
    TopologicalSpace.induced (jetEquiv hk (std p) p (mem_chart_source E p)) inferInstance
  let P : FiberPrebundle (V m E) (J (E := E) (M := M) m) :=
    { pretrivializationAtlas := range (prep hk : SmoothChart E M → _)
      pretrivializationAt := fun p => prep hk (std p)
      mem_base_pretrivializationAt := fun p => mem_chart_source E p
      pretrivialization_mem_atlas := fun p => mem_range_self (std p)
      continuous_trivChange := by
        rintro _ ⟨d, rfl⟩ _ ⟨e, rfl⟩
        rw [Pretrivialization.target_inter_preimage_symm_source_eq]
        have hsub : ((prep hk d).baseSet ∩ (prep hk e).baseSet) ×ˢ (univ : Set (V m E)) ⊆
            {z : M × V m E | z.1 ∈ e.val.source ∩ d.val.source} := fun _ hz => ⟨hz.1.2, hz.1.1⟩
        apply ((trMap_smooth (m := m) e d).continuousOn.mono hsub).congr
        intro z hz
        exact prep_change hk e d z hz.1.2 hz.1.1
      totalSpaceMk_isInducing := by
        intro p
        have he : (fun a : J (E := E) m p => prep hk (std p) ⟨p,a⟩) =
            fun a => (p, jetEquiv hk (std p) p (mem_chart_source E p) a) :=
          funext (toCoords_mk hk (std p) (mem_chart_source E p))
        change Topology.IsInducing (fun a : J (E := E) m p => prep hk (std p) ⟨p,a⟩)
        rw [he]
        exact Topology.isInducing_const_prod.mpr ⟨rfl⟩ }
  letI := P.totalSpaceTopology
  let T (e : SmoothChart E M) := P.trivializationOfMemPretrivializationAtlas (e := prep hk e) (mem_range_self e)
  refine ⟨P.totalSpaceTopology, T, fun _ => rfl, ?_, ?_⟩
  · exact fun e _ hp a => prep_apply hk e hp a
  · intro e d
    apply (trMap_smooth (m := m) e d).congr
    intro z hz
    exact prep_change hk e d z hz.1 hz.2

noncomputable def pullTriv {m : ℕ} {F G : M → Type*}
    [TopologicalSpace (TotalSpace (V m E) F)] [TopologicalSpace (TotalSpace (V m E) G)]
    (h : TotalSpace (V m E) F ≃ₜ TotalSpace (V m E) G) (hh : ∀ x, (h x).proj = x.proj)
    (T : Trivialization (V m E) (TotalSpace.proj (F := V m E) (E := G))) :
    Trivialization (V m E) (TotalSpace.proj (F := V m E) (E := F)) where
  toOpenPartialHomeomorph := (T.compHomeomorph h).toOpenPartialHomeomorph
  baseSet := T.baseSet
  open_baseSet := T.open_baseSet
  source_eq := by rw [(T.compHomeomorph h).source_eq]; exact congrArg (fun f : TotalSpace (V m E) F → M => f ⁻¹' T.baseSet) (funext hh)
  target_eq := (T.compHomeomorph h).target_eq
  proj_toFun x hx := ((T.compHomeomorph h).proj_toFun x hx).trans (hh x)

lemma pullHas {m : ℕ} {F G : M → Type*}
    [TopologicalSpace (TotalSpace (V m E) F)] [TopologicalSpace (TotalSpace (V m E) G)]
    {q : (p : M) → Curve (E := E) p → F p} {r : (p : M) → Curve (E := E) p → G p}
    (h : TotalSpace (V m E) F ≃ₜ TotalSpace (V m E) G) (hh : ∀ x, (h x).proj = x.proj)
    (hq : ∀ p a, h ⟨p, q p a⟩ = ⟨p, r p a⟩)
    (hr : HasJetTrivializations (E := E) m G r) : HasJetTrivializations m F q := by
  obtain ⟨T, hB, hC, hS⟩ := hr
  refine ⟨fun e => pullTriv h hh (T e), hB, ?_, ?_⟩
  · intro e p hp a
    change T e (h ⟨p, q p a⟩) = _
    rw [hq]
    exact hC e p hp a
  · intro e d
    apply (hS e d).congr
    intro z _
    change T d (h (h.symm ((T e).toOpenPartialHomeomorph.symm z))) = _
    rw [h.apply_symm_apply]

noncomputable def fiberEq {k : ℝ} (hk : 0 ≤ k) (p : M) : ContactFiber (E := E) k p ≃ J (E := E) ⌊k⌋₊ p := by
  have h := contact_jet hk (std p) (mem_chart_source E p)
  exact { toFun := Quot.lift (qj ⌊k⌋₊ p) (fun a b hab => Quot.sound ((h a b).mp hab))
          invFun := Quot.lift (qf k p) (fun a b hab => Quot.sound ((h a b).mpr hab))
          left_inv := Quot.ind fun _ => rfl
          right_inv := Quot.ind fun _ => rfl }

noncomputable def totalEq {k : ℝ} (hk : 0 ≤ k) :
    TotalSpace (V ⌊k⌋₊ E) (ContactFiber (E := E) (M := M) k) ≃ TotalSpace (V ⌊k⌋₊ E) (J (E := E) (M := M) ⌊k⌋₊) where
  toFun z := ⟨z.proj, fiberEq hk z.proj z.snd⟩
  invFun z := ⟨z.proj, (fiberEq hk z.proj).symm z.snd⟩
  left_inv := by rintro ⟨p,a⟩; simp
  right_inv := by rintro ⟨p,a⟩; simp

end OMA.JetProof

open OMA.JetProof

theorem OMA.solution : type_of% @OMA.S_mo_225259.main := by
  intro E M _ _ _ _ _ _ k hk
  dsimp only
  refine ⟨compat hk, ?_⟩
  obtain ⟨τJ, hJ⟩ := buildJ (E := E) (M := M) hk
  letI := τJ
  let h := totalEq (E := E) (M := M) hk
  let τF := TopologicalSpace.induced h τJ
  letI := τF
  let H : TotalSpace (V ⌊k⌋₊ E) (ContactFiber (E := E) (M := M) k) ≃ₜ TotalSpace (V ⌊k⌋₊ E) (J (E := E) (M := M) ⌊k⌋₊) :=
    { toEquiv := h
      continuous_toFun := continuous_induced_dom
      continuous_invFun := by
        apply continuous_induced_rng.mpr
        change Continuous (fun z => h (h.symm z))
        simp only [Equiv.apply_symm_apply]
        fun_prop }
  have hq : ∀ p (a : Curve (E := E) p), H ⟨p,qf k p a⟩ = ⟨p,qj ⌊k⌋₊ p a⟩ := fun _ _ => rfl
  exact ⟨τF, τJ, pullHas H (fun _ => rfl) hq hJ, hJ, H, hq⟩
