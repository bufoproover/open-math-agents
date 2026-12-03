import OMAStatements.S_mo_403078

open Manifold Filter Set Function TopologicalSpace Topology
open scoped Manifold ContDiff Topology
open OMA.S_mo_403078

namespace OMA

section
variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace M] [ChartedSpace V M]
noncomputable abbrev powI (n : ℕ) : ModelWithCorners ℂ (Fin n → V) (ModelPi (fun _ : Fin n => V)) :=
  ModelWithCorners.pi (fun _ : Fin n => modelWithCornersSelf ℂ V)
instance powManifold [m : IsManifold 𝓘(ℂ,V) ω M] (n : ℕ) : IsManifold (powI (V := V) n) ω (Fin n → M) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e,he,rfl⟩ ⟨f,hf,rfl⟩
  apply contDiffOn_pi.mpr
  intro i
  have hm := m.compatible (he i (mem_univ _)) (hf i (mem_univ _))
  have hi : ContDiffOn ℂ ω (⇑((e i).symm.trans (f i))) ((e i).symm.trans (f i)).source := by
    simpa [contDiffGroupoid,mem_groupoid_of_pregroupoid,contDiffPregroupoid] using hm.1
  apply hi.comp (contDiff_apply ℂ _ i).contDiffOn
  intro x hx
  exact ⟨hx.1.1 i (mem_univ _),hx.1.2 i (mem_univ _)⟩
def reindex {a b : ℕ} (p : Fin b → Fin a) : (Fin a → V) →L[ℂ] (Fin b → V) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (p i))
@[simp] lemma reindex_apply {a b : ℕ} (p : Fin b → Fin a) (v : Fin a → V) (i : Fin b) : reindex p v i = v (p i) := by simp [reindex]
lemma powchart {a : ℕ} (x y : Fin a → M) (i : Fin a) :
    extChartAt (powI (V := V) a) x y i = chartAt V (x i) (y i) := by rfl
lemma reindex_deriv {a b : ℕ} (p : Fin b → Fin a) (x : Fin a → M) :
    HasMFDerivAt (powI (V := V) a) (powI (V := V) b) (fun y i => y (p i)) x (reindex p) := by
  refine ⟨(continuous_pi fun i => continuous_apply (p i)).continuousAt,?_⟩
  apply (reindex (V := V) p).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := powI (V := V) a) x] with y hy
    funext i
    have hxy := congrFun ((extChartAt (powI (V := V) a) x).right_inv hy) (p i)
    simpa only [writtenInExtChartAt,Function.comp_apply,powchart,reindex_apply] using hxy
  · funext i
    have hxy := congrArg (fun z : Fin a → M => chartAt V (x (p i)) (z (p i)))
      ((extChartAt (powI (V := V) a) x).left_inv (mem_extChartAt_source (I := powI (V := V) a) x))
    simpa only [writtenInExtChartAt,Function.comp_apply,powchart,reindex_apply] using hxy
lemma splitRange {P Q R : Type*} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup R]
    [Module ℂ P] [Module ℂ Q] [Module ℂ R]
    (f : P →ₗ[ℂ] Q) (g : Q →ₗ[ℂ] R) (r : R →ₗ[ℂ] Q) (h : ∀ y, r (g y) = y) :
    ∃ e : (R ⧸ (g.comp f).range) ≃ₗ[ℂ] ((Q ⧸ f.range) × (R ⧸ g.range)),
      ∀ v, e ((g.comp f).range.mkQ v) = (f.range.mkQ (r v), g.range.mkQ v) := by
  let F := (f.range.mkQ.comp r).prod g.range.mkQ
  have hker : (g.comp f).range = F.ker := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      change (f.range.mkQ (r (g (f x))),g.range.mkQ (g (f x))) = 0
      rw [h]
      simp
    · intro hz
      have hz' : (f.range.mkQ (r z),g.range.mkQ z) = (0,0) := hz
      obtain ⟨y,hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.snd hz')
      obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst hz')
      exact ⟨x,by simp only [LinearMap.comp_apply,hx,← hy,h]⟩
  have hsurj : Surjective F := by
    rintro ⟨u,v⟩
    obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective _ u
    obtain ⟨z,rfl⟩ := Submodule.mkQ_surjective _ v
    refine ⟨g (y - r z) + z,?_⟩
    have hz : g.range.mkQ (g (y - r z)) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨_,rfl⟩
    change (f.range.mkQ (r (g (y - r z) + z)),g.range.mkQ (g (y - r z) + z)) = _
    simp only [map_add,h,sub_add_cancel,hz,zero_add]
  let e : (R ⧸ (g.comp f).range) ≃ₗ[ℂ] _ :=
    (Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective F hsurj)
  exact ⟨e,fun v => rfl⟩
variable [IsManifold 𝓘(ℂ,V) ω M]
lemma powInvert (n : ℕ) {s t : Fin n → M} (ht : t ∈ (extChartAt (powI (V := V) n) s).source) :
      (chartDifferential (powI (V := V) n) s t).IsInvertible := by
  let D := mfderivWithin 𝓘(ℂ,Fin n → V) (powI (V := V) n)
       (extChartAt (powI (V := V) n) s).symm (Set.range (powI (V := V) n)) (extChartAt (powI (V := V) n) s t)
  exact ContinuousLinearMap.IsInvertible.of_inverse (g := D)
    (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' ht)
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' ht)
lemma powCommute {b c : ℕ} (r : Fin b → Fin c) (z₀ z : Fin c → M)
    (ht : z ∈ (extChartAt (powI (V := V) c) z₀).source)
    (hu : (fun i => z (r i)) ∈ (extChartAt (powI (V := V) b) (fun i => z₀ (r i))).source)
    (v : Fin c → V) :
    chartDifferential (powI (V := V) b) (fun i => z₀ (r i)) (fun i => z (r i)) (reindex r v) =
    reindex r (chartDifferential (powI (V := V) c) z₀ z v) := by
  let k : (Fin c → M) → (Fin b → M) := fun z i => z (r i)
  let B := powI (V := V) b
  let C := powI (V := V) c
  let D1 : (Fin b → V) →L[ℂ] (Fin b → V) := chartDifferential B (k z₀) (k z)
  let D2 : (Fin c → V) →L[ℂ] (Fin c → V) := chartDifferential C z₀ z
  let U : ((Fin c → M) → (Fin b → V)) → ((Fin c → V) →L[ℂ] (Fin b → V)) := fun f => mfderiv C 𝓘(ℂ,Fin b → V) f z
  have hu' : k z ∈ (chartAt (ModelPi (fun _ : Fin b => V)) (k z₀)).source := (extChartAt_source B (k z₀)) ▸ hu
  have ht' : z ∈ (chartAt (ModelPi (fun _ : Fin c => V)) z₀).source := (extChartAt_source C z₀) ▸ ht
  have h1 : U (extChartAt B (k z₀) ∘ k) = D1.comp (reindex r) :=
    ((mdifferentiableAt_extChartAt (I := B) hu').hasMFDerivAt.comp z (reindex_deriv r z)).mfderiv
  have h2 : U (reindex r ∘ extChartAt C z₀) = (reindex r).comp D2 :=
    ((reindex r (V := V)).hasMFDerivAt.comp z (mdifferentiableAt_extChartAt (I := C) ht').hasMFDerivAt).mfderiv
  have eqf : ((extChartAt B (k z₀)) ∘ k) = reindex r ∘ extChartAt C z₀ := by
    funext w j
    simp only [B,C,Function.comp_apply,powchart,reindex_apply]
    rfl
  exact congrArg (fun l : (Fin c → V) →L[ℂ] (Fin b → V) => l v) (h1.symm.trans ((congrArg U eqf).trans h2))
lemma diag {a b c : ℕ} (p : Fin b → Fin a) (q : Fin c → Fin b) (hq : Surjective q) :
    HolomorphicNormalSum (powI (V := V) a) (powI (V := V) b) (powI (V := V) c)
      (fun (x : Fin a → M) i => x (p i)) (fun (y : Fin b → M) i => y (q i)) := by
  classical
  let f : (Fin a → M) → (Fin b → M) := fun x i => x (p i)
  let g : (Fin b → M) → (Fin c → M) := fun x i => x (q i)
  let I := powI (V := V) a
  let J := powI (V := V) b
  let K := powI (V := V) c
  change HolomorphicNormalSum I J K f g
  obtain ⟨r,hr⟩ := hq.hasRightInverse
  have hrs : ∀ y : Fin b → V, reindex r (reindex q y) = y := by
    intro y
    funext i
    simp [hr i]
  obtain ⟨e,he⟩ := splitRange (reindex (V := V) p).toLinearMap (reindex (V := V) q).toLinearMap
    (reindex (V := V) r).toLinearMap hrs
  let P (x : Fin a → M) : Submodule ℂ (Fin c → V) := tangentImage I K (g ∘ f) x
  let Q (x : Fin a → M) : Submodule ℂ (Fin b → V) := tangentImage I J f x
  let R (x : Fin a → M) : Submodule ℂ (Fin c → V) := tangentImage J K g (f x)
  have hp (x : Fin a → M) : P x = ((reindex (V := V) q).toLinearMap.comp (reindex p).toLinearMap).range := by
    have hd : (mfderiv I K (g ∘ f) x : (Fin a → V) →L[ℂ] (Fin c → V)) = (reindex q).comp (reindex p) := by
      refine (reindex_deriv (p ∘ q) x).mfderiv.trans ?_
      ext v j
      simp
    exact congrArg (fun l : (Fin a → V) →L[ℂ] (Fin c → V) => l.toLinearMap.range) hd
  have hq' (x : Fin a → M) : Q x = (reindex (V := V) p).toLinearMap.range :=
    congrArg (fun l : (Fin a → V) →L[ℂ] (Fin b → V) => l.toLinearMap.range) (reindex_deriv p x).mfderiv
  have hr' (x : Fin a → M) : R x = (reindex (V := V) q).toLinearMap.range :=
    congrArg (fun l : (Fin b → V) →L[ℂ] (Fin c → V) => l.toLinearMap.range) (reindex_deriv q (f x)).mfderiv
  have hex (x : Fin a → M) : ∃ e : ((Fin c → V) ⧸ P x) ≃ₗ[ℂ] (((Fin b → V) ⧸ Q x) × ((Fin c → V) ⧸ R x)),
      ∀ v, e ((P x).mkQ v) = ((Q x).mkQ (reindex r v),(R x).mkQ v) := by
    rw [hp,hq',hr']
    exact ⟨e,he⟩
  choose e' he' using hex
  refine ⟨e',fun x₀ => ⟨fun _ => reindex r,fun _ => ContinuousLinearMap.id ℂ _,
    contMDiffAt_const,contMDiffAt_const,?_⟩⟩
  have hfc : Continuous f := continuous_pi fun i => continuous_apply (p i)
  have hgc : Continuous g := continuous_pi fun i => continuous_apply (q i)
  filter_upwards [hfc.continuousAt.eventually_mem (extChartAt_source_mem_nhds (I := J) (f x₀)),
    (hgc.comp hfc).continuousAt.eventually_mem (extChartAt_source_mem_nhds (I := K) (g (f x₀)))] with x hy hz
  intro v
  let w : Fin c → V := v
  let d : (Fin c → V) →L[ℂ] (Fin c → V) := chartDifferential K (g (f x₀)) (g (f x))
  let cc : (Fin b → V) →L[ℂ] (Fin b → V) := chartDifferential J (f x₀) (f x)
  change e' x ((P x).mkQ w) = ((Q x).mkQ (cc.inverse (reindex r (d w))), (R x).mkQ (d.inverse (d w)))
  have hk (z : Fin a → M) : (fun i => g (f z) (r i)) = f z := by
    funext i
    exact congrArg (f z) (hr i)
  have hrel : cc (reindex r w) = reindex r (d w) := by
    have hu : (fun i => g (f x) (r i)) ∈ (extChartAt J (fun i => g (f x₀) (r i))).source := by
      rw [hk x,hk x₀]
      exact hy
    have hh := powCommute r (g (f x₀)) (g (f x)) hz hu w
    let T : (Fin b → M) → (Fin b → M) → ((Fin b → V) →L[ℂ] (Fin b → V)) := fun u t => chartDifferential J u t
    have H : T (fun i => g (f x₀) (r i)) (fun i => g (f x) (r i)) = T (f x₀) (f x) :=
      congrArg₂ T (hk x₀) (hk x)
    exact (congrArg (fun l : (Fin b → V) →L[ℂ] (Fin b → V) => l (reindex r w)) H).symm.trans hh
  have hci : cc.IsInvertible := powInvert b hy
  have hdi : d.IsInvertible := powInvert c hz
  rw [he',← hrel,hci.inverse_apply_self,hdi.inverse_apply_self]
end

abbrev C3 := Fin 3 → ℂ
noncomputable def ray (i : Fin 3) (t : ℂ) : C3 := fun j => if j = i then t else 0
@[simp] lemma ray_same (i : Fin 3) (t : ℂ) : ray i t i = t := by simp [ray]
@[simp] lemma ray_other {i j : Fin 3} (h : j ≠ i) (t : ℂ) : ray i t j = 0 := by simp [ray,h]
lemma ray_diff (i : Fin 3) : Differentiable ℂ (ray i) := by
  intro t
  apply differentiableAt_pi.mpr
  intro j
  by_cases h : j = i <;> simp [ray,h]
lemma ray_bound (i : Fin 3) {t : ℂ} {R : ℝ} (hR : 0 ≤ R) (ht : ‖t‖ ≤ R) : ‖ray i t‖ ≤ R := by
  rw [pi_norm_le_iff_of_nonneg hR]
  intro j
  by_cases h : j = i <;> simp [ray,h,ht,hR]
lemma coord_ne (x : C3) (hx : x ≠ 0) : ∃ i, x i ≠ 0 := by
  contrapose! hx
  exact funext hx
lemma punctured_bound {f : C3 → ℂ} (hf : ∀ x ≠ 0, DifferentiableAt ℂ f x) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ≠ 0, ‖x‖ ≤ 1 → ‖f x‖ ≤ B := by
  classical
  have hc : ContinuousOn f (Metric.sphere 0 1) := by
    intro x hx
    apply (hf x ?_).continuousAt.continuousWithinAt
    intro he
    subst x
    simp at hx
  obtain ⟨B,Bprop⟩ := (isCompact_sphere (0 : C3) 1 |>.image_of_continuousOn hc).isBounded.exists_norm_le
  refine ⟨max 1 B, le_max_left .., ?_⟩
  intro x hx hxnorm
  obtain ⟨i,hi⟩ := coord_ne x hx
  obtain ⟨j,hj⟩ : ∃ j : Fin 3, j ≠ i := exists_ne i
  let u : ℂ → C3 := fun z => Function.update x j z
  have hd : Differentiable ℂ (f ∘ u) := by
    intro z
    have hn : u z ≠ 0 := by
      intro hh
      exact hi (by simpa [u,hj.symm] using congrFun hh i)
    apply (hf (u z) hn).comp z
    apply differentiableAt_pi.mpr
    intro k
    by_cases hk : k = j <;> simp [u,hk]
  have hb : ∀ z ∈ frontier (Metric.ball (0 : ℂ) 1), ‖(f ∘ u) z‖ ≤ max 1 B := by
    intro z hz
    rw [frontier_ball _ (by norm_num : (1 : ℝ) ≠ 0), Metric.mem_sphere, dist_zero_right] at hz
    apply (Bprop _ ⟨u z, ?_, rfl⟩).trans (le_max_right ..)
    rw [Metric.mem_sphere, dist_zero_right]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
      intro k
      by_cases hk : k = j
      · subst k; simpa [u] using hz.le
      · simpa [u,hk] using (norm_le_pi_norm x k).trans hxnorm
    · calc 1 = ‖u z j‖ := by simpa [u] using hz.symm
           _ ≤ ‖u z‖ := norm_le_pi_norm _ _
  have hmem : x j ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0), Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_pi_norm x j).trans hxnorm
  simpa [u] using Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd.diffContOnCl hb hmem
lemma axis_bound {S : C3 → ℂ} (hS : ∀ x ≠ 0, DifferentiableAt ℂ S x)
    {B : ℝ} (hB : ∀ x ≠ 0, ‖x‖ ≤ 1 → ‖S x‖ ≤ B)
    (j : Fin 3) (hj : j ≠ 0) (hz : ∀ w ≠ 0, S (ray j w) = 0)
    {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) : ‖S (ray 0 t)‖ ≤ B * ‖t‖ := by
  have hn : ∀ u w, w ≠ 0 → ray 0 u + ray j w ≠ 0 := by
    intro u w hw h
    exact hw (by simpa [hj] using congrFun h j)
  have haux (w : ℂ) (hw : w ≠ 0) (hwn : ‖w‖ ≤ 1) : ‖S (ray 0 t + ray j w)‖ ≤ B * ‖t‖ := by
    let f : ℂ → ℂ := fun z => S (ray 0 z + ray j w)
    have hd : Differentiable ℂ f := fun z => (hS _ (hn z w hw)).comp z ((ray_diff 0 z).add_const _)
    have h0 : f 0 = 0 := by
      have h : ray 0 0 = 0 := by funext i; simp [ray]
      simpa [f,h] using hz w hw
    have hm : MapsTo f (Metric.ball 0 1) (Metric.closedBall (f 0) B) := by
      intro z hzz
      rw [Metric.mem_closedBall,h0,dist_zero_right]
      have hzn : ‖z‖ ≤ 1 := (show ‖z‖ < 1 by simpa [Metric.mem_ball,dist_zero_right] using hzz).le
      apply hB _ (hn z w hw)
      rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
      intro i
      by_cases hi : i = 0
      · subst i; simpa [hj.symm] using hzn
      · simpa [hi] using (norm_le_pi_norm (ray j w) i).trans (ray_bound j (by norm_num) hwn)
    have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd.differentiableOn hm
      (show t ∈ Metric.ball (0 : ℂ) 1 by simpa [Metric.mem_ball,dist_zero_right] using ht)
    simpa [h0,dist_zero_right,f] using hh
  have hne : ray 0 t ≠ 0 := fun e => ht0 (by simpa using congrFun e 0)
  have heq : ray 0 t + ray j 0 = ray 0 t := by
    have e : ray j 0 = 0 := by funext i; simp [ray]
    simp [e]
  have hc' : ContinuousAt (fun w : ℂ => ray 0 t + ray j w) 0 := continuousAt_const.add (ray_diff j 0).continuousAt
  have hc : ContinuousAt (fun w : ℂ => ‖S (ray 0 t + ray j w)‖) 0 :=
    ((hS _ (heq.symm ▸ hne)).continuousAt.comp hc').norm
  have he : ∀ᶠ w : ℂ in 𝓝[≠] 0, ‖w‖ ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds ((continuous_norm.continuousAt (x := (0 : ℂ))).eventually_le_const (by simp))
  have hb := le_of_tendsto hc.continuousWithinAt (he.mp (eventually_mem_nhdsWithin.mono fun w hw h1 => haux w (by simpa using hw) h1))
  simpa only [heq] using hb
noncomputable def unitv (i : Fin 3) : C3 := Pi.single i 1
noncomputable def diagMat (x : C3) (l : C3 →L[ℂ] ℂ) (b : C3 →L[ℂ] C3) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => Fin.cases (motive := fun _ => ℂ)
    (Fin.cons (α := fun _ : Fin 4 => ℂ) 0 x i)
    (fun k => Fin.cons (α := fun _ : Fin 4 => ℂ) (l (unitv k)) (b (unitv k)) i) j
lemma diagMat_ne {x : C3} (hx : x ≠ 0) (l : C3 →L[ℂ] ℂ) (b : C3 →L[ℂ] C3)
    (h : ∀ y, l y = 0 → (∃ t : ℂ, b y = t • x) → y = 0) : (diagMat x l b).det ≠ 0 := by
  intro he
  obtain ⟨v,hv,hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  let y : C3 := fun i => v i.succ
  have hy : ∑ i : Fin 3, v i.succ • unitv i = y := by
    funext i
    simp [unitv, Pi.single_apply, smul_eq_mul, mul_ite, y]
  have hand (f : C3 →L[ℂ] ℂ) : ∑ i : Fin 3, f (unitv i) * v i.succ = f y := by
    rw [← hy, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, mul_comm]
  have hL := congrFun hzero 0
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hL
  simp only [Matrix.of_apply, Pi.zero_apply, diagMat, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, zero_mul, zero_add] at hL
  rw [hand l] at hL
  have hB : b y = -(v 0) • x := by
    funext i
    have hh := congrFun hzero i.succ
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hh
    simp only [Matrix.of_apply, Pi.zero_apply, diagMat, Fin.cases_zero, Fin.cases_succ, Fin.cons_succ] at hh
    have hk := hand ((ContinuousLinearMap.proj i).comp b)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at hk
    rw [hk] at hh
    simp only [Pi.smul_apply, smul_eq_mul, neg_mul]
    linear_combination hh
  have hz := h y hL ⟨_,hB⟩
  rw [hz, map_zero, eq_comm, smul_eq_zero] at hB
  apply hv
  funext i
  refine Fin.cases (motive := fun i => v i = 0) ?_ (fun j => congrFun hz j) i
  exact neg_eq_zero.mp (hB.resolve_right hx)
lemma diagMat_eq {x : C3} {l l' : C3 →L[ℂ] ℂ} {b b' : C3 →L[ℂ] C3}
    (hl : l = l') (hb : ∀ y, ∃ t : ℂ, b y = b' y + t • x) : (diagMat x l b).det = (diagMat x l' b').det := by
  subst l'
  choose k hk using fun j => hb (unitv j)
  rw [← Matrix.det_transpose (diagMat x l b), ← Matrix.det_transpose (diagMat x l b')]
  apply Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 k) 0 (by simp)
  intro i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp [diagMat]
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp [diagMat]
    · simp [diagMat,hk]
lemma diff_det {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E → Matrix (Fin n) (Fin n) ℂ} {x : E}
    (h : ∀ i j, DifferentiableAt ℂ (fun x => A x i j) x) : DifferentiableAt ℂ (fun x => (A x).det) x := by
  simp only [Matrix.det_apply]
  fun_prop (disch := first | apply h)
noncomputable def complexNormValue : AbsoluteValue ℂ ℝ where
  toFun := norm
  map_mul' := norm_mul
  nonneg' := norm_nonneg
  eq_zero' := fun _ => norm_eq_zero
  add_le' := norm_add_le
lemma det_axis (t : ℂ) (l : C3 →L[ℂ] ℂ) (b : C3 →L[ℂ] C3) {B : ℝ}
    (hl : ∀ i, ‖l (unitv i)‖ ≤ B) (hb : ∀ i j, j ≠ 0 → ‖b (unitv i) j‖ ≤ B) :
    ‖(diagMat (ray 0 t) l b).det‖ ≤ ‖t‖ * (6 * B ^ 3) := by
  let A := diagMat (ray 0 t) l b
  have he : A.det = -t * (A.submatrix (1 : Fin 4).succAbove Fin.succ).det := by
    rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (1 : Fin 4)]
    · norm_num [A,diagMat]
    · intro i _ hi
      have hz : A i 0 = 0 := by
        revert hi
        refine Fin.cases ?_ (fun j => ?_) i
        · intros; simp [A,diagMat]
        · intro hj'
          have hj : j ≠ 0 := fun h => hj' (h ▸ Fin.succ_zero_eq_one)
          simp [A,diagMat,hj]
      simp [hz]
    · simp
  change ‖A.det‖ ≤ _
  rw [he,norm_mul,norm_neg]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg t)
  have hM : ∀ (i j : Fin 3), complexNormValue ((A.submatrix (1 : Fin 4).succAbove Fin.succ) i j) ≤ B := by
    intro i j
    fin_cases i
    · exact hl j
    · exact hb j 1 (by decide)
    · exact hb j 2 (by decide)
  have h := Matrix.det_le (abv := complexNormValue) hM
  norm_num [complexNormValue,Fintype.card_fin,Nat.factorial,nsmul_eq_mul] at h
  exact h

lemma no_punctured_iso (L : C3 → C3 →L[ℂ] ℂ) (B : C3 → C3 →L[ℂ] C3)
    (hinj : ∀ x ≠ 0, ∀ y, L x y = 0 → (∃ t : ℂ, B x y = t • x) → y = 0)
    (hloc : ∀ x ≠ 0, ∃ (l : C3 → C3 →L[ℂ] ℂ) (b : C3 → C3 →L[ℂ] C3),
      DifferentiableAt ℂ l x ∧ DifferentiableAt ℂ b x ∧
      ∀ᶠ z in 𝓝 x, L z = l z ∧ ∀ y, ∃ t : ℂ, B z y = b z y + t • z) : False := by
  let d : C3 → ℂ := fun x => (diagMat x (L x) (B x)).det
  let w : Fin 3 → Fin 3 → C3 → ℂ := fun i j x => x 0 * B x (unitv i) j - x j * B x (unitv i) 0
  have d_ne (x : C3) (hx : x ≠ 0) : d x ≠ 0 := diagMat_ne hx _ _ (hinj x hx)
  have d_diff (x : C3) (hx : x ≠ 0) : DifferentiableAt ℂ d x := by
    obtain ⟨l,b,hl,hb,he⟩ := hloc x hx
    have h : DifferentiableAt ℂ (fun z => (diagMat z (l z) (b z)).det) x := by
      apply diff_det
      intro i j
      refine Fin.cases ?_ (fun j => ?_) j
      · refine Fin.cases ?_ (fun i => ?_) i <;> simp only [diagMat,Matrix.of_apply,Fin.cases_zero,Fin.cons_zero,Fin.cons_succ] <;> fun_prop
      · refine Fin.cases ?_ (fun i => ?_) i
        · change DifferentiableAt ℂ (fun z => l z (unitv j)) x
          exact (ContinuousLinearMap.apply ℂ ℂ (unitv j)).differentiableAt.comp x hl
        · change DifferentiableAt ℂ (fun z => b z (unitv j) i) x
          exact ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℂ C3 (unitv j))).differentiableAt.comp x hb
    exact h.congr_of_eventuallyEq (he.mono fun z hz => diagMat_eq hz.1 hz.2)
  have l_diff (i : Fin 3) (x : C3) (hx : x ≠ 0) : DifferentiableAt ℂ (fun z => L z (unitv i)) x := by
    obtain ⟨l,b,hl,hb,he⟩ := hloc x hx
    exact ((ContinuousLinearMap.apply ℂ ℂ (unitv i)).differentiableAt.comp x hl).congr_of_eventuallyEq
      (he.mono fun z hz => congrArg (fun l : C3 →L[ℂ] ℂ => l (unitv i)) hz.1)
  have w_diff (i j : Fin 3) (x : C3) (hx : x ≠ 0) : DifferentiableAt ℂ (w i j) x := by
    obtain ⟨l,b,hl,hb,he⟩ := hloc x hx
    have hb' (k : Fin 3) : DifferentiableAt ℂ (fun z => b z (unitv i) k) x :=
      ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.apply ℂ C3 (unitv i))).differentiableAt.comp x hb
    have h : DifferentiableAt ℂ (fun z => z 0 * b z (unitv i) j - z j * b z (unitv i) 0) x := by fun_prop (disch := first | apply hb')
    apply h.congr_of_eventuallyEq
    filter_upwards [he] with z hz
    obtain ⟨t,ht⟩ := hz.2 (unitv i)
    dsimp only [w]
    rw [ht]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  obtain ⟨D,hD,hd⟩ := punctured_bound (fun x hx => (d_diff x hx).inv (d_ne x hx))
  choose Lc hLc lbd using fun i => punctured_bound (l_diff i)
  choose Wc hWc wbd using fun p : Fin 3 × Fin 3 => punctured_bound (w_diff p.1 p.2)
  let C : ℝ := max (∑ i, Lc i) (∑ p, Wc p)
  have lc (i : Fin 3) : Lc i ≤ C := (Finset.single_le_sum (fun i _ => (zero_le_one.trans (hLc i))) (Finset.mem_univ i)).trans (le_max_left ..)
  have wc (p : Fin 3 × Fin 3) : Wc p ≤ C := (Finset.single_le_sum (fun i _ => (zero_le_one.trans (hWc i))) (Finset.mem_univ p)).trans (le_max_right ..)
  have hC : 1 ≤ C := (hLc 0).trans (lc 0)
  have hP : 0 < D * (6 * C ^ 3) := by positivity
  let r : ℝ := min (1/2) (1 / (2 * (D * (6 * C ^ 3))))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr1 : r < 1 := (min_le_left ..).trans_lt (by norm_num)
  let t : ℂ := r
  have ht : ‖t‖ = r := by simp [t,abs_of_pos hr]
  have ht0 : t ≠ 0 := norm_pos_iff.mp (ht.symm ▸ hr)
  let z := ray 0 t
  have hz : z ≠ 0 := fun h => ht0 (by simpa [z] using congrFun h 0)
  have hzn : ‖z‖ ≤ 1 := ray_bound _ zero_le_one (ht ▸ hr1.le)
  have hentries (i j : Fin 3) (hj : j ≠ 0) : ‖B z (unitv i) j‖ ≤ C := by
    have hex : ∃ k : Fin 3, k ≠ 0 ∧ k ≠ j := by
      fin_cases j <;> first | contradiction | exact ⟨2, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩
    obtain ⟨k,hk,hkj⟩ := hex
    have hzero : ∀ u ≠ 0, w i j (ray k u) = 0 := by
      intro u hu
      simp [w,hk.symm,hkj.symm]
    have h := axis_bound (w_diff i j) (wbd (i,j)) k hk hzero ht0 (show ‖t‖ < 1 from ht ▸ hr1)
    have hh : ‖t‖ * ‖B z (unitv i) j‖ ≤ Wc (i,j) * ‖t‖ := by simpa [w,z,hj,norm_mul] using h
    exact (le_of_mul_le_mul_left (by rwa [mul_comm (Wc (i,j))] at hh) (norm_pos_iff.mpr ht0)).trans (wc (i,j))
  have hd' := det_axis t (L z) (B z) (fun i => (lbd i z hz hzn).trans (lc i)) hentries
  have hD' := hd z hz hzn
  have hprod : ‖(d z)⁻¹‖ * ‖d z‖ = 1 := by rw [← norm_mul, inv_mul_cancel₀ (d_ne z hz), norm_one]
  have h₁ : (1 : ℝ) ≤ D * (r * (6 * C ^ 3)) := by
    rw [← hprod, ← ht]
    exact mul_le_mul hD' hd' (norm_nonneg _) (by positivity)
  have h₂ : r * (D * (6 * C ^ 3)) ≤ (1/2 : ℝ) := by
    calc
      _ ≤ (1 / (2 * (D * (6 * C ^ 3)))) * (D * (6 * C ^ 3)) := mul_le_mul_of_nonneg_right (min_le_right ..) hP.le
      _ = _ := by field_simp
  nlinarith [show D * (r * (6 * C ^ 3)) = r * (D * (6 * C ^ 3)) by ring]

def punctured : Opens C3 := ⟨{0}ᶜ, isOpen_compl_singleton⟩
def puncturedP : Opens (C3 × ℂ) := ⟨Prod.fst ⁻¹' (punctured : Set C3), punctured.isOpen.preimage continuous_fst⟩
noncomputable def pf (x : punctured) : puncturedP := ⟨(x,0), x.property⟩
noncomputable def pg (y : puncturedP) : C3 × C3 := ((y : C3 × ℂ).1, (y : C3 × ℂ).2 • (y : C3 × ℂ).1)
lemma openchart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Opens E) (x y : s) :
    extChartAt 𝓘(ℂ,E) x y = (y : E) := rfl
lemma pf_cont : Continuous pf := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
lemma pf_embedding : IsSmoothEmbedding 𝓘(ℂ,C3) 𝓘(ℂ,C3 × ℂ) ω pf := by
  constructor
  · apply IsImmersionOfComplement.isImmersion (F := ℂ)
    intro x
    apply IsImmersionAtOfComplement.mk_of_continuousAt pf_cont.continuousAt
      (ContinuousLinearEquiv.refl ℂ (C3 × ℂ)) (chartAt C3 x) (chartAt (C3 × ℂ) (pf x))
      (mem_chart_source C3 x) (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas x)
      (IsManifold.chart_mem_maximalAtlas (pf x))
    intro y hy
    exact Prod.ext ((extChartAt 𝓘(ℂ,C3) x).right_inv hy) rfl
  · exact IsEmbedding.of_comp pf_cont (g := fun y : puncturedP => (y : C3 × ℂ).1)
      (continuous_fst.comp continuous_subtype_val) IsEmbedding.subtypeVal
lemma pg_cont : Continuous pg := by unfold pg; fun_prop
noncomputable def localProj (i : Fin 3) (z : C3 × C3) : C3 × ℂ := (z.1,z.2 i / z.1 i)
lemma localProj_eq (i : Fin 3) (y : puncturedP) (hy : (y : C3 × ℂ).1 i ≠ 0) :
    localProj i (pg y) = (y : C3 × ℂ) := by simp [localProj,pg,hy]
lemma pg_topEmbedding : IsEmbedding pg := by
  refine IsEmbedding.mk' pg ?_ ?_
  · intro y z h
    obtain ⟨i,hi⟩ := coord_ne (y : C3 × ℂ).1 y.property
    have hz : (z : C3 × ℂ).1 i ≠ 0 := by
      rw [← show (y : C3 × ℂ).1 i = (z : C3 × ℂ).1 i from congrArg (fun w => w.1 i) h]
      exact hi
    exact Subtype.ext ((localProj_eq i y hi).symm.trans ((congrArg (localProj i) h).trans (localProj_eq i z hz)))
  · intro y
    apply le_antisymm _ (pg_cont.continuousAt.le_comap)
    obtain ⟨i,hi⟩ := coord_ne (y : C3 × ℂ).1 y.property
    rw [IsEmbedding.subtypeVal.isInducing.nhds_eq_comap y, ← Filter.map_le_iff_le_comap]
    have hc1 : ContinuousAt (fun w : C3 × C3 => w.1 i) (pg y) := by fun_prop
    have hc2 : ContinuousAt (fun w : C3 × C3 => w.2 i) (pg y) := by fun_prop
    have hc : ContinuousAt (localProj i) (pg y) := continuous_fst.continuousAt.prodMk (hc2.div hc1 hi)
    have hcom : Tendsto pg (comap pg (𝓝 (pg y))) (𝓝 (pg y)) := tendsto_comap
    have ht := hc.tendsto.comp hcom
    rw [localProj_eq i y hi] at ht
    apply ht.congr'
    have ho : {w : C3 × C3 | w.1 i ≠ 0} ∈ 𝓝 (pg y) := hc1.eventually_ne hi
    exact (hcom.eventually ho).mono fun z hz => localProj_eq i z hz
noncomputable def straight (i : Fin 3) (z : C3 × C3) : C3 × C3 :=
  (z.1, i.insertNth (z.2 i / z.1 i) (fun j => z.2 (i.succAbove j) - (z.2 i / z.1 i) * z.1 (i.succAbove j)))
noncomputable def unstraight (i : Fin 3) (z : C3 × C3) : C3 × C3 :=
  (z.1, z.2 i • z.1 + i.insertNth 0 (fun j => z.2 (i.succAbove j)))
def pivotSet (i : Fin 3) : Set (C3 × C3) := {z | z.1 i ≠ 0}
lemma pivot_open (i : Fin 3) : IsOpen (pivotSet i) := isOpen_ne.preimage (by fun_prop)
lemma straight_an (i : Fin 3) : ContDiffOn ℂ ω (straight i) (pivotSet i) := by
  apply ContDiffOn.prodMk (contDiff_fst.contDiffOn)
  rw [contDiffOn_pi]
  intro j
  have hd := (by fun_prop : ContDiff ℂ ω (fun z : C3 × C3 => z.2 i)).contDiffOn.div
      (by fun_prop : ContDiff ℂ ω (fun z : C3 × C3 => z.1 i)).contDiffOn (fun (z : C3 × C3) (h : z ∈ pivotSet i) => h)
  induction j using Fin.succAboveCases i with
  | x =>
    simp only [Fin.insertNth_apply_same]
    exact hd
  | p j =>
    simp only [Fin.insertNth_apply_succAbove]
    exact (by fun_prop : ContDiff ℂ ω (fun z : C3 × C3 => z.2 (i.succAbove j))).contDiffOn.sub (hd.mul (by fun_prop))
lemma unstraight_an (i : Fin 3) : ContDiff ℂ ω (unstraight i) := by
  apply ContDiff.prodMk contDiff_fst
  rw [contDiff_pi]
  intro j
  induction j using Fin.succAboveCases i with
  | x => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_same, add_zero]; fun_prop
  | p j => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove]; fun_prop
noncomputable def straightChart (i : Fin 3) : OpenPartialHomeomorph (C3 × C3) (C3 × C3) where
  toFun := straight i
  invFun := unstraight i
  source := pivotSet i
  target := pivotSet i
  map_source' := fun _ h => h
  map_target' := fun _ h => h
  left_inv' z hz := by
    have hzi : z.1 i ≠ 0 := hz
    refine Prod.ext rfl ?_
    funext j
    induction j using Fin.succAboveCases i with
    | x => simp [straight, unstraight, hzi]
    | p j => simp [straight, unstraight, add_sub_cancel]
  right_inv' z hz := by
    have hzi : z.1 i ≠ 0 := hz
    refine Prod.ext rfl ?_
    funext j
    induction j using Fin.succAboveCases i with
    | x => simp [straight, unstraight, hzi]
    | p j => simp [straight, unstraight, hzi]
  open_source := pivot_open i
  open_target := pivot_open i
  continuousOn_toFun := (straight_an i).continuousOn
  continuousOn_invFun := (unstraight_an i).continuous.continuousOn
noncomputable def pivotLinear (i : Fin 3) : ((C3 × ℂ) × (Fin 2 → ℂ)) ≃L[ℂ] C3 × C3 :=
  ({ toFun := fun w => (w.1.1, i.insertNth w.1.2 w.2)
     invFun := fun z => ((z.1, z.2 i), fun j => z.2 (i.succAbove j))
     left_inv := by intro w; simp
     right_inv := by
       intro w
       refine Prod.ext rfl ?_
       funext j
       induction j using Fin.succAboveCases i <;> simp
     map_add' := by
       intro u v
       refine Prod.ext rfl ?_
       funext j
       induction j using Fin.succAboveCases i <;> simp
     map_smul' := by
       intro t u
       refine Prod.ext rfl ?_
       funext j
       induction j using Fin.succAboveCases i <;> simp
   } : ((C3 × ℂ) × (Fin 2 → ℂ)) ≃ₗ[ℂ] C3 × C3).toContinuousLinearEquiv
lemma pg_imm : IsImmersion 𝓘(ℂ,C3 × ℂ) 𝓘(ℂ,C3 × C3) ω pg := by
  apply IsImmersionOfComplement.isImmersion (F := Fin 2 → ℂ)
  intro y
  obtain ⟨i,hi⟩ := coord_ne (y : C3 × ℂ).1 y.property
  let s : Set puncturedP := {w | (w : C3 × ℂ).1 i ≠ 0}
  have hs : IsOpen s := isOpen_ne.preimage (by fun_prop)
  let ch := (chartAt (C3 × ℂ) y).restr s
  apply IsImmersionAtOfComplement.mk_of_continuousAt pg_cont.continuousAt (pivotLinear i) ch (straightChart i)
  · exact ⟨mem_chart_source _ _, (hs.interior_eq.symm ▸ hi)⟩
  · exact hi
  · exact restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas y) hs
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact (straight_an i).contMDiffOn
    · exact (unstraight_an i).contMDiff.contMDiffOn
  · intro w hw
    let e := ch.extend 𝓘(ℂ,C3 × ℂ)
    have hv : ((e.symm w : puncturedP) : C3 × ℂ) = w := e.right_inv hw
    have hmem : e.symm w ∈ e.source := e.map_target hw
    have hmem' : e.symm w ∈ ch.source := by simpa only [e, OpenPartialHomeomorph.extend_source] using hmem
    have hwi : w.1 i ≠ 0 := by
      rw [← hv]
      exact interior_subset hmem'.2
    change straight i ((e.symm w : puncturedP).val.1, (e.symm w : puncturedP).val.2 • (e.symm w : puncturedP).val.1) = (w.1, i.insertNth w.2 (0 : Fin 2 → ℂ))
    rw [hv]
    refine Prod.ext rfl ?_
    funext j
    induction j using Fin.succAboveCases i <;> simp [straight,hwi]
lemma deriv_open {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s : Opens E} {t : Opens F} {f : s → t} {g : E → F} {x : s} {D : E →L[ℂ] F}
    (he : ∀ y, ((f y : t) : F) = g y) (hg : HasFDerivAt g D (x : E)) :
    HasMFDerivAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x D := by
  have hci : ContinuousAt (fun y : s => g y) x := hg.continuousAt.comp continuous_subtype_val.continuousAt
  have hf : (Subtype.val ∘ f : s → F) = (fun (y : s) => g (y : E)) := funext he
  refine ⟨IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr (by rw [hf]; exact hci), ?_⟩
  apply hg.hasFDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓘(ℂ,E)) x] with z hz
    have hh := (extChartAt 𝓘(ℂ,E) x).right_inv hz
    simp only [openchart] at hh
    simp only [writtenInExtChartAt, Function.comp_apply, openchart, he, hh]
  · have hl : (extChartAt 𝓘(ℂ,E) x).symm (x : E) = x :=
      (extChartAt 𝓘(ℂ,E) x).left_inv (mem_extChartAt_source (I := 𝓘(ℂ,E)) x)
    simp only [writtenInExtChartAt, Function.comp_apply, openchart, he, hl]
lemma deriv_open_out {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s : Opens E} {g : E → F} {x : s} {D : E →L[ℂ] F} (hg : HasFDerivAt g D (x : E)) :
    HasMFDerivAt 𝓘(ℂ,E) 𝓘(ℂ,F) (fun y : s => g y) x D := by
  refine ⟨hg.continuousAt.comp continuous_subtype_val.continuousAt, ?_⟩
  apply hg.hasFDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓘(ℂ,E)) x] with z hz
    exact congrArg g ((extChartAt 𝓘(ℂ,E) x).right_inv hz)
  · exact congrArg (fun y : s => g y) ((extChartAt 𝓘(ℂ,E) x).left_inv (mem_extChartAt_source (I := 𝓘(ℂ,E)) x))
lemma pf_D (x : punctured) : mfderiv 𝓘(ℂ,C3) 𝓘(ℂ,C3 × ℂ) pf x = (ContinuousLinearMap.id ℂ C3).prod 0 := by
  exact (deriv_open (g := fun x => (x, 0)) (fun _ => rfl)
    ((ContinuousLinearMap.id ℂ C3).prod (0 : C3 →L[ℂ] ℂ)).hasFDerivAt).mfderiv
lemma pg_D (x : punctured) : mfderiv 𝓘(ℂ,C3 × ℂ) 𝓘(ℂ,C3 × C3) pg (pf x) =
    (ContinuousLinearMap.fst ℂ C3 ℂ).prod ((ContinuousLinearMap.snd ℂ C3 ℂ).smulRight (x : C3)) := by
  have h := ((ContinuousLinearMap.snd ℂ C3 ℂ).hasFDerivAt (x := ((x : C3),0))).smul
    ((ContinuousLinearMap.fst ℂ C3 ℂ).hasFDerivAt (x := ((x : C3),0)))
  have h' : HasFDerivAt (fun z : C3 × ℂ => z.2 • z.1)
      ((ContinuousLinearMap.snd ℂ C3 ℂ).smulRight (x : C3)) ((x : C3),0) := by simpa using h
  exact (deriv_open_out (x := pf x) ((ContinuousLinearMap.fst ℂ C3 ℂ).hasFDerivAt.prodMk h')).mfderiv
lemma pgf_D (x : punctured) : mfderiv 𝓘(ℂ,C3) 𝓘(ℂ,C3 × C3) (pg ∘ pf) x = (ContinuousLinearMap.id ℂ C3).prod 0 := by
  have he : pg ∘ pf = fun y : punctured => ((y : C3), (0 : C3)) := by funext y; simp [pf, pg]
  rw [he]
  exact (deriv_open_out ((ContinuousLinearMap.id ℂ C3).prod (0 : C3 →L[ℂ] C3)).hasFDerivAt).mfderiv
lemma opens_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Opens E) (x y : s) :
    chartDifferential 𝓘(ℂ, E) x y = ContinuousLinearMap.id ℂ E := by
  exact mfderiv_extChartAt_self (I := 𝓘(ℂ,E)) (x := y)
lemma model_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (x y : E) :
    chartDifferential 𝓘(ℂ, E) x y = ContinuousLinearMap.id ℂ E := by
  exact mfderiv_extChartAt_self (I := 𝓘(ℂ,E)) (x := y)
lemma inverse_id_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (v : E) :
    (ContinuousLinearMap.id ℂ E).inverse v = v :=
  ContinuousLinearMap.IsInvertible.inverse_apply_self (ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℂ E)) v
lemma eq_quot {E : Type*} [AddCommGroup E] [Module ℂ E] (U : Submodule ℂ E) (x y : E) :
    U.mkQ x = U.mkQ y ↔ x - y ∈ U := by
  rw [← sub_eq_zero, ← map_sub]
  exact Submodule.Quotient.mk_eq_zero U
noncomputable def fa (A : (C3 × C3) →L[ℂ] (C3 × ℂ)) : C3 →L[ℂ] ℂ :=
  (ContinuousLinearMap.snd ℂ C3 ℂ).comp (A.comp (ContinuousLinearMap.inr ℂ C3 C3))
noncomputable def gb (B : (C3 × C3) →L[ℂ] (C3 × C3)) : C3 →L[ℂ] C3 :=
  (ContinuousLinearMap.snd ℂ C3 C3).comp (B.comp (ContinuousLinearMap.inr ℂ C3 C3))
lemma fa_diff : Differentiable ℂ fa := by unfold fa; fun_prop
lemma gb_diff : Differentiable ℂ gb := by unfold gb; fun_prop
lemma openChart_diff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s : Opens E} (x : s) (u : s → F) (hu : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) u x) :
    DifferentiableAt ℂ (u ∘ (extChartAt 𝓘(ℂ,E) x).symm) (x : E) := by
  have hh := (mdifferentiableAt_iff_source_of_mem_source (I := 𝓘(ℂ,E)) (mem_chart_source E x)).1 hu
  rw [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at hh
  exact hh.differentiableAt
lemma lifting_data (h : HolomorphicNormalSum 𝓘(ℂ,C3) 𝓘(ℂ,C3 × ℂ) 𝓘(ℂ,C3 × C3) pf pg) :
    ∃ (L : C3 → C3 →L[ℂ] ℂ) (B : C3 → C3 →L[ℂ] C3),
    (∀ x ≠ 0, ∀ y, L x y = 0 → (∃ t : ℂ, B x y = t • x) → y = 0) ∧
    (∀ x ≠ 0, ∃ (l : C3 → C3 →L[ℂ] ℂ) (b : C3 → C3 →L[ℂ] C3),
      DifferentiableAt ℂ l x ∧ DifferentiableAt ℂ b x ∧
      ∀ᶠ z in 𝓝 x, L z = l z ∧ ∀ y, ∃ t : ℂ, B z y = b z y + t • z) := by
  classical
  obtain ⟨e,he⟩ := h
  let P (x : punctured) : Submodule ℂ (C3 × C3) := tangentImage 𝓘(ℂ,C3) 𝓘(ℂ,C3 × C3) (pg ∘ pf) x
  let Q (x : punctured) : Submodule ℂ (C3 × ℂ) := tangentImage 𝓘(ℂ,C3) 𝓘(ℂ,C3 × ℂ) pf x
  let R (x : punctured) : Submodule ℂ (C3 × C3) := tangentImage 𝓘(ℂ,C3 × ℂ) 𝓘(ℂ,C3 × C3) pg (pf x)
  let ee (x : punctured) : ((C3 × C3) ⧸ P x) ≃ₗ[ℂ] (((C3 × ℂ) ⧸ Q x) × ((C3 × C3) ⧸ R x)) := e x
  have hP (x : punctured) (z : C3 × C3) : z ∈ P x ↔ z.2 = 0 := by
    dsimp only [P, tangentImage]
    rw [pgf_D]
    constructor
    · rintro ⟨u,rfl⟩; rfl
    · intro h; exact ⟨z.1,Prod.ext rfl h.symm⟩
  have hQ (x : punctured) (z : C3 × ℂ) : z ∈ Q x ↔ z.2 = 0 := by
    dsimp only [Q,tangentImage]
    rw [pf_D]
    constructor
    · rintro ⟨u,rfl⟩; rfl
    · intro h; exact ⟨z.1,Prod.ext rfl h.symm⟩
  have hR (x : punctured) (z : C3 × C3) : z ∈ R x ↔ ∃ t : ℂ, z.2 = t • (x : C3) := by
    dsimp only [R,tangentImage]
    rw [pg_D]
    constructor
    · rintro ⟨u,rfl⟩; exact ⟨u.2,rfl⟩
    · rintro ⟨t,h⟩; exact ⟨(z.1,t),Prod.ext rfl h.symm⟩
  let Good (x : punctured) (l : C3 →L[ℂ] ℂ) (b : C3 →L[ℂ] C3) :=
    ∀ v : C3, ee x ((P x).mkQ (0,v)) = ((Q x).mkQ (0,l v),(R x).mkQ (0,b v))
  have charts (x : punctured) : ∃ (l : punctured → C3 →L[ℂ] ℂ) (b : punctured → C3 →L[ℂ] C3),
      MDifferentiableAt 𝓘(ℂ,C3) 𝓘(ℂ,C3 →L[ℂ] ℂ) l x ∧
      MDifferentiableAt 𝓘(ℂ,C3) 𝓘(ℂ,C3 →L[ℂ] C3) b x ∧ ∀ᶠ z in 𝓝 x, Good z (l z) (b z) := by
    obtain ⟨A,B,hA,hB,hG⟩ := he x
    refine ⟨fa ∘ A, gb ∘ B, (fa_diff (A x)).mdifferentiableAt.comp x (hA.mdifferentiableAt (by simp)),
      (gb_diff (B x)).mdifferentiableAt.comp x (hB.mdifferentiableAt (by simp)), ?_⟩
    filter_upwards [hG] with z hz
    intro v
    let d : (C3 × C3) →L[ℂ] (C3 × C3) := chartDifferential 𝓘(ℂ,C3 × C3) (pg (pf x)) (pg (pf z))
    let c : (C3 × ℂ) →L[ℂ] (C3 × ℂ) := chartDifferential 𝓘(ℂ,C3 × ℂ) (pf x) (pf z)
    have hv := hz (0,v)
    change ee z ((P z).mkQ (0,v)) = ((Q z).mkQ (c.inverse (A z (d (0,v)))),(R z).mkQ (d.inverse (B z (d (0,v))))) at hv
    have hd : d = ContinuousLinearMap.id ℂ _ := model_cd _ _
    have hc : c = ContinuousLinearMap.id ℂ _ := opens_cd puncturedP _ _
    rw [hd,hc] at hv
    simp only [ContinuousLinearMap.id_apply,inverse_id_apply] at hv
    refine hv.trans (Prod.ext ?_ ?_)
    · apply (eq_quot (Q z) _ _).2
      rw [hQ]
      exact sub_self _
    · apply (eq_quot (R z) _ _).2
      rw [hR]
      exact ⟨0, by change (B z (0,v)).2 - (B z (0,v)).2 = 0 • (z : C3); simp⟩
  have hgood (x : punctured) : ∃ l b, Good x l b := by
    obtain ⟨l,b,_,_,he⟩ := charts x
    exact ⟨l x,b x,he.self_of_nhds⟩
  choose L₀ B₀ h₀ using hgood
  let L (z : C3) := if hz : z ≠ 0 then L₀ ⟨z,hz⟩ else 0
  let B (z : C3) := if hz : z ≠ 0 then B₀ ⟨z,hz⟩ else 0
  have hlb (z : punctured) : L z = L₀ z ∧ B z = B₀ z := by
    have hz : (z : C3) ≠ 0 := z.property
    simp only [L,B,dif_pos hz,true_and]
  refine ⟨L,B,?_,?_⟩
  · intro z hz v hv ht
    let x : punctured := ⟨z,hz⟩
    have h1 := h₀ x v
    rw [← (hlb x).1, ← (hlb x).2] at h1
    have hq : (Q x).mkQ (0,L z v) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ((hQ _ _).2 hv)
    have hr : (R x).mkQ (0,B z v) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ((hR _ _).2 ht)
    have hp : (P x).mkQ (0,v) = 0 := by
      apply (ee x).injective
      rw [h1,hq,hr,map_zero]
      rfl
    exact (hP x _).1 ((Submodule.Quotient.mk_eq_zero _).1 hp)
  · intro z hz
    let x : punctured := ⟨z,hz⟩
    obtain ⟨l,b,hl,hb,he⟩ := charts x
    let ch := extChartAt 𝓘(ℂ,C3) x
    have ha : (ch x : C3) = z := rfl
    refine ⟨l ∘ ch.symm,b ∘ ch.symm,openChart_diff x l hl,openChart_diff x b hb,?_⟩
    have mapch : map ch.symm (𝓝 z) = 𝓝 x := by
      simpa only [← ha,ch,ModelWithCorners.range_eq_univ,nhdsWithin_univ] using map_extChartAt_symm_nhdsWithin_range (I := 𝓘(ℂ,C3)) x
    have hrw : ∀ᶠ w in 𝓝 z, ((ch.symm w : punctured) : C3) = w := by
      have ht : ch.target ∈ 𝓝 z := by
        simpa only [← ha,ch,ModelWithCorners.range_eq_univ,nhdsWithin_univ] using extChartAt_target_mem_nhdsWithin (I := 𝓘(ℂ,C3)) x
      exact eventually_of_mem ht fun w hw => ch.right_inv hw
    filter_upwards [hrw, (show Tendsto ch.symm (𝓝 z) (𝓝 x) from mapch.le).eventually he] with w hw hh
    let a := ch.symm w
    have ha' : (a : C3) = w := hw
    have h1 (v : C3) := (h₀ a v).symm.trans (hh v)
    constructor
    · ext v
      have h2 := (eq_quot (Q a) _ _).1 (congrArg Prod.fst (h1 v))
      have h3 : L₀ a v = l a v := sub_eq_zero.1 ((hQ _ _).1 h2)
      exact ((congrArg (fun z : C3 => L z v) ha').symm.trans (congrArg (fun m : C3 →L[ℂ] ℂ => m v) (hlb a).1)).trans h3
    · intro v
      obtain ⟨t,ht⟩ := (hR _ _).1 ((eq_quot (R a) _ _).1 (congrArg Prod.snd (h1 v)))
      refine ⟨t,?_⟩
      change B w v = b a v + t • w
      rw [← ha',(hlb a).2]
      exact (sub_eq_iff_eq_add.mp ht).trans (add_comm _ _)
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_403078.main := by
  constructor
  · intro h
    have hh := h OMA.C3 (OMA.C3 × ℂ) (OMA.C3 × OMA.C3) OMA.punctured OMA.puncturedP (OMA.C3 × OMA.C3)
      OMA.pf OMA.pg OMA.pf_embedding ⟨OMA.pg_imm,OMA.pg_topEmbedding⟩
    obtain ⟨L,B,h1,h2⟩ := OMA.lifting_data hh
    exact OMA.no_punctured_iso L B h1 h2
  · intro V M _ _ _ _ _ _ _ _ a b c p q ha hab hbc hp hps hq hqs
    exact OMA.diag p q hqs
