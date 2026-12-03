import OMAStatements.S_mo_286183

open OMA.S_mo_286183 Set Manifold Topology
open scoped ContDiff Manifold

lemma oma_patch {k d : ℕ} {T : Set (RSpace k)} (h : ContainsSubmanifold T d) (hdk : k ≤ d) :
    ∃ V : Set (RSpace k), IsOpen V ∧ V.Nonempty ∧ V ⊆ T := by
  obtain ⟨U, ⟨x⟩, f, hf, hT⟩ := h
  obtain ⟨F, hF, hSF, h⟩ := hf.isImmersion
  let i := h x
  let L : RSpace d →L[ℝ] RSpace k :=
    i.equiv.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ (RSpace d)).prod (0 : RSpace d →L[ℝ] F))
  have hi : Function.Injective L := by
    intro u v huv
    exact congrArg Prod.fst (i.equiv.injective huv)
  have hle := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) hi
  have hdim : d = k := by simp at hle; omega
  let e := (L.toLinearMap.linearEquivOfInjective hi (by simpa using hdim)).toContinuousLinearEquiv
  have he (z : RSpace d) : e z = i.equiv (z, 0) := rfl
  have hw (z : ↥U) (hz : z ∈ i.domChart.source) :
      i.codChart (f z) = e (i.domChart z) := by
    have h' := i.writtenInCharts (show i.domChart z ∈ (i.domChart.extend (𝓡 d)).target by simpa using i.domChart.map_source hz)
    change i.codChart (f (i.domChart.symm (i.domChart z))) = i.equiv (i.domChart z, 0) at h'
    rwa [i.domChart.left_inv hz, ← he] at h'
  have hs : e '' i.domChart.target ⊆ i.codChart.target := by
    rintro _ ⟨y, hy, rfl⟩
    have hz := i.domChart.map_target hy
    rw [← i.domChart.right_inv hy, ← hw _ hz]
    exact i.codChart.map_source (i.source_subset_preimage_source hz)
  refine ⟨i.codChart.symm '' (e '' i.domChart.target), ?_, ?_, ?_⟩
  · exact i.codChart.isOpen_image_symm_of_subset_target (e.toHomeomorph.isOpenMap _ i.domChart.open_target) hs
  · exact ((show i.domChart.target.Nonempty from ⟨_, i.domChart.map_source i.mem_domChart_source⟩).image e).image i.codChart.symm
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hz := i.domChart.map_target hy
    rw [← i.domChart.right_inv hy, ← hw _ hz, i.codChart.left_inv (i.source_subset_preimage_source hz)]
    exact hT (mem_range_self _)

lemma oma_no_ball {k : ℕ} (hk : 2 ≤ k) {u v : RSpace k → ℝ} {T : Set (RSpace k)}
    (hu : StrictConcaveOn ℝ univ u) (hv : StrictConcaveOn ℝ univ v)
    (hc : Continuous u) (ht : InternallyStable u v T) (x : RSpace k) {r : ℝ} (hr : 0 < r)
    (hb : Metric.ball x r ⊆ T) : False := by
  have hfin : 1 < Module.finrank ℝ (RSpace k) := by simpa using (show 1 < k by omega)
  have hrank : 1 < Module.rank ℝ (RSpace k) := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hfin
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨w, hw⟩ := exists_norm_eq (RSpace k) (show 0 ≤ r / 2 by positivity)
  have hw₁ : w ∈ Metric.sphere (0 : RSpace k) (r/2) := by simpa [Metric.mem_sphere, dist_zero_right] using hw
  have hw₂ : -w ∈ Metric.sphere (0 : RSpace k) (r/2) := by simpa [Metric.mem_sphere, dist_zero_right] using hw
  let a : RSpace k → ℝ := fun z => u (x + z) - u (x - z)
  have ha : Continuous a := by dsimp [a]; fun_prop
  have hneg : a (-w) = -a w := by simp [a, sub_eq_add_neg]
  have he : 0 ∈ a '' Metric.sphere (0 : RSpace k) (r/2) := by
    have hs := isPreconnected_sphere hrank (0 : RSpace k) (r/2)
    rcases le_total (a w) 0 with hp | hp
    · exact hs.intermediate_value hw₁ hw₂ ha.continuousOn ⟨hp, by linarith⟩
    · exact hs.intermediate_value hw₂ hw₁ ha.continuousOn ⟨by linarith, hp⟩
  obtain ⟨z, hz, heq⟩ := he
  have hn : ‖z‖ = r/2 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hz0 : z ≠ 0 := by intro h; simp [h] at hn; linarith
  have hxy : x + z ≠ x - z := by
    intro h
    have h' : (2 : ℝ) • z = 0 := by
      rw [two_smul]
      apply add_left_cancel (a := x)
      rw [← add_assoc, h, sub_add_cancel, add_zero]
    exact hz0 ((smul_eq_zero.mp h').resolve_left (by norm_num))
  have hx₁ : x + z ∈ T := hb (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hn]; linarith)
  have hx₂ : x - z ∈ T := hb (by rw [Metric.mem_ball, dist_eq_norm]; rw [show x - z - x = -z by abel, norm_neg, hn]; linarith)
  have hx : x ∈ T := hb (Metric.mem_ball_self hr)
  have hmid : (1/2 : ℝ) • (x + z) + (1/2 : ℝ) • (x - z) = x := by
    rw [← smul_add, show x + z + (x - z) = (2 : ℝ) • x by rw [two_smul]; abel, smul_smul]
    norm_num
  have hstrict (f : RSpace k → ℝ) (hf : StrictConcaveOn ℝ univ f) :
      (1/2 : ℝ) * f (x+z) + (1/2 : ℝ) * f (x-z) < f x := by
    have hh : (1/2 : ℝ) • f (x+z) + (1/2 : ℝ) • f (x-z) < f ((1/2 : ℝ) • (x+z) + (1/2 : ℝ) • (x-z)) :=
      hf.2 (mem_univ _) (mem_univ _) hxy (by norm_num) (by norm_num) (by norm_num)
    simpa only [smul_eq_mul, hmid] using hh
  have hup := hstrict u hu
  have hvp := hstrict v hv
  change u (x+z) - u (x-z) = 0 at heq
  rcases le_total (v (x+z)) (v (x-z)) with ha | ha
  · exact (ht (x+z) hx₁ x hx).2 ⟨by linarith, by linarith⟩
  · exact (ht (x-z) hx₂ x hx).2 ⟨by linarith, by linarith⟩

lemma oma_graph_embedding (n : ℕ) (e : (RSpace n × ℝ) ≃L[ℝ] RSpace (n+1))
    {g : RSpace n → ℝ} (hg : ContDiff ℝ ∞ g) :
    IsSmoothEmbedding (𝓡 n) (𝓡 (n+1)) ∞
      (fun x : ↥(⊤ : TopologicalSpace.Opens (RSpace n)) => e (x.val, g x.val)) := by
  let U : TopologicalSpace.Opens (RSpace n) := ⊤
  let f : U → RSpace (n+1) := fun x => e (x.val, g x.val)
  change IsSmoothEmbedding _ _ _ f
  have hgc := hg.continuous
  have hf : Continuous f := by dsimp [f]; fun_prop
  let C : RSpace (n+1) ≃ₜ RSpace (n+1) :=
    { toFun := fun x => e ((e.symm x).1, (e.symm x).2 - g (e.symm x).1)
      invFun := fun x => e ((e.symm x).1, (e.symm x).2 + g (e.symm x).1)
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let c := C.toOpenPartialHomeomorph
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 (n+1)) ∞ (RSpace (n+1)) := by
    refine c.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · apply ContDiffOn.contMDiffOn
      change ContDiffOn ℝ ∞ (fun x => e ((e.symm x).1, (e.symm x).2 - g (e.symm x).1)) _
      fun_prop
    · apply ContDiffOn.contMDiffOn
      change ContDiffOn ℝ ∞ (fun x => e ((e.symm x).1, (e.symm x).2 + g (e.symm x).1)) _
      fun_prop
  constructor
  · refine ⟨ℝ, inferInstance, inferInstance, ?_⟩
    intro x
    let b := chartAt (RSpace n) x
    refine IsImmersionAtOfComplement.mk_of_charts e b c (mem_chart_source _ x) (mem_univ _)
      (IsManifold.chart_mem_maximalAtlas x) hc (by simp [c]) ?_
    intro y hy
    have hy' : y ∈ b.target := by simpa using hy
    have hd : (b.symm y).val = y := b.right_inv hy'
    change C (f (b.symm y)) = e (y, 0)
    simp [C, f, hd]
  · apply IsEmbedding.of_comp hf (g := fun y => (e.symm y).1) (by fun_prop)
    simpa [Function.comp_def, f] using (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : U → RSpace n))

lemma oma_norm_convex (n : ℕ) : StrictConvexOn ℝ univ (fun x : RSpace n => ‖x‖ ^ 2) := by
  apply StrongConvexOn.strictConvexOn (m := 2) _ (by norm_num)
  rw [strongConvexOn_iff_convex]
  simpa using (convexOn_const (c := (0 : ℝ)) (convex_univ : Convex ℝ (univ : Set (RSpace n))))

lemma oma_quad_exp (n : ℕ) (c : ℝ) (hc : c ≠ 0) :
    StrictConvexOn ℝ univ (fun p : RSpace n × ℝ => Real.exp (‖p.1‖ ^ 2 - c * p.2)) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  let A := ‖x.1‖ ^ 2 - c * x.2
  let B := ‖y.1‖ ^ 2 - c * y.2
  have h := oma_norm_convex n
  by_cases hfst : x.1 = y.1
  · have hsnd : x.2 ≠ y.2 := fun hs => hxy (Prod.ext hfst hs)
    have hAB : A ≠ B := by
      dsimp [A,B]; rw [hfst]
      intro he
      exact hsnd (mul_left_cancel₀ hc (by linarith))
    have h' : Real.exp (a * A + b * B) < a * Real.exp A + b * Real.exp B :=
      strictConvexOn_exp.2 (mem_univ A) (mem_univ B) hAB ha hb hab
    convert h' using 2
    congr 1
    rw [hfst, ← add_smul, hab, one_smul]
    dsimp [A,B]
    rw [hfst]
    linear_combination -(‖y.1‖ ^ 2) * hab
  · have hs : ‖a • x.1 + b • y.1‖ ^ 2 < a * ‖x.1‖ ^ 2 + b * ‖y.1‖ ^ 2 :=
      h.2 (mem_univ x.1) (mem_univ y.1) hfst ha hb hab
    have h' : Real.exp (a * A + b * B) ≤ a * Real.exp A + b * Real.exp B :=
      strictConvexOn_exp.convexOn.2 (mem_univ A) (mem_univ B) ha.le hb.le hab
    apply lt_of_lt_of_le _ h'
    apply Real.exp_lt_exp.mpr
    dsimp [A,B]
    linarith only [hs, show c * (a * x.2 + b * y.2) = a * (c*x.2) + b*(c*y.2) by ring]

lemma oma_sharp_succ (n : ℕ) :
    ∃ (u v : RSpace (n+1) → ℝ) (T : Set (RSpace (n+1))),
      Admissible u v ∧ InternallyStable u v T ∧ ContainsSubmanifold T n := by
  let e : (RSpace n × ℝ) ≃L[ℝ] RSpace (n+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  let u (c : ℝ) (x : RSpace (n+1)) := -Real.exp (‖(e.symm x).1‖ ^ 2 - c * (e.symm x).2)
  have ha (c : ℝ) (hc : c ≠ 0) : StrictConcaveOn ℝ univ (u c) := by
    have hl := (oma_quad_exp n c hc).neg
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    simpa [u, map_add, map_smul] using
      (hl.2 (mem_univ (e.symm x)) (mem_univ (e.symm y)) (e.symm.injective.ne hxy) ha hb hab)
  have hd (c : ℝ) : ContDiff ℝ 1 (u c) := by
    have h₁ : ContDiff ℝ 1 (fun x : RSpace (n+1) => ‖(e.symm x).1‖ ^ 2) :=
      (e.symm.contDiff.fst).norm_sq ℝ
    have h₂ : ContDiff ℝ 1 (fun x : RSpace (n+1) => c * (e.symm x).2) := by fun_prop
    exact ((h₁.sub h₂).exp).neg
  let T : Set (RSpace (n+1)) := {x | u 1 x = -1}
  refine ⟨u 1, u 2, T, ⟨ha 1 one_ne_zero, hd 1, ha 2 (by norm_num), hd 2⟩, ?_, ?_⟩
  · intro x hx y hy
    change u 1 x = -1 at hx
    change u 1 y = -1 at hy
    exact ⟨fun h => (ne_of_lt h.1) (hy.trans hx.symm), fun h => (ne_of_lt h.1) (hx.trans hy.symm)⟩
  · let U : TopologicalSpace.Opens (RSpace n) := ⊤
    let f : U → RSpace (n+1) := fun x => e (x.val, ‖x.val‖ ^ 2)
    refine ⟨U, ⟨⟨0, mem_univ _⟩⟩, f, oma_graph_embedding n e (contDiff_norm_sq ℝ), ?_⟩
    rintro _ ⟨x, rfl⟩
    change u 1 (f x) = -1
    simp [u, f]

theorem OMA.solution : type_of% @OMA.S_mo_286183.main := by
  intro k hk
  constructor
  · intro u v T ha ht d hd
    by_contra hn
    have hdk : k ≤ d := by omega
    obtain ⟨V, ho, ⟨x, hx⟩, hsub⟩ := oma_patch hd hdk
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp ho x hx
    exact oma_no_ball hk ha.1 ha.2.2.1 ha.2.1.continuous ht x hr (hb.trans hsub)
  · cases k with
    | zero => omega
    | succ n => simpa using oma_sharp_succ n