import OMAStatements.S_mo_339483

open OMA.S_mo_339483 Bundle Manifold Filter
open scoped Bundle Manifold ContDiff BigOperators Topology

section
variable {m n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (Coord m) M] [ChartedSpace (Coord n) N]

lemma oma_implicit_charts (G : M × N → Coord n) (Φ : M → N) (x : M)
    (hΦ : ContMDiffAt (𝓡 m) (𝓡 n) ∞ Φ x)
    (hG : ContMDiffAt ((𝓡 m).prod (𝓡 n)) (𝓡 n) ∞ G (x, Φ x))
    (hz : ∀ z, G (z, Φ z) = 0) :
    let p := extChartAt (𝓡 m) x x
    let q := extChartAt (𝓡 n) (Φ x) (Φ x)
    let f := writtenInExtChartAt (𝓡 m) (𝓡 n) x Φ
    let g := coordinateEquation (m := m) (n := n) G x (Φ x)
    ContDiffAt ℝ ∞ f p ∧ ContDiffAt ℝ ∞ g (p, q) ∧ f p = q ∧
      (fun z => g (z, f z)) =ᶠ[𝓝 p] (fun _ => 0) := by
  dsimp only
  have hf := (contMDiffAt_iff.mp hΦ).2
  have hg := (contMDiffAt_iff.mp hG).2
  have hleft := (extChartAt (𝓡 m) x).left_inv (mem_extChartAt_source (I := 𝓡 m) x)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← contDiffWithinAt_univ]
    simpa [writtenInExtChartAt] using hf
  · rw [extChartAt_model_space_eq_id, extChartAt_prod, ← modelWithCornersSelf_prod] at hg
    rw [← contDiffWithinAt_univ]
    unfold coordinateEquation
    simpa [Function.comp_def] using hg
  · simp [writtenInExtChartAt, Function.comp_def]
  · have hc : ContinuousAt (fun z => Φ ((extChartAt (𝓡 m) x).symm z))
        (extChartAt (𝓡 m) x x) := by
      have ht := hΦ.continuousAt
      rw [← hleft] at ht
      exact ht.comp (continuousAt_extChartAt_symm x)
    have hs : (extChartAt (𝓡 n) (Φ x)).source ∈
        𝓝 (Φ ((extChartAt (𝓡 m) x).symm (extChartAt (𝓡 m) x x))) := by
      rw [hleft]
      exact extChartAt_source_mem_nhds (Φ x)
    filter_upwards [hc hs] with z hz'
    simp only [coordinateEquation, writtenInExtChartAt, Function.comp_apply]
    rw [(extChartAt (𝓡 n) (Φ x)).left_inv hz']
    exact hz _
end

lemma oma_graph_calc {m n : ℕ} (f : Coord m → Coord n) (g : Coord m × Coord n → Coord n)
    (p : Coord m) (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g (p, f p))
    (hz : (fun z => g (z, f z)) =ᶠ[𝓝 p] (fun _ => 0)) (u : Coord m) :
    let w := (u, fderiv ℝ f p u)
    fderiv ℝ g (p, f p) w = 0 ∧
      fderiv ℝ (fderiv ℝ g) (p, f p) w w +
        fderiv ℝ g (p, f p) (0, fderiv ℝ (fderiv ℝ f) p u u) = 0 := by
  let j := fun z => (z, f z)
  let D := fun z => (ContinuousLinearMap.id ℝ (Coord m)).prod (fderiv ℝ f z)
  have hj {z : Coord m} (h : DifferentiableAt ℝ f z) : HasFDerivAt j (D z) z :=
    (hasFDerivAt_id z).prodMk h.hasFDerivAt
  have hfe : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ f z := by
    have h : ContDiffAt ℝ 1 f p := hf.of_le (by norm_num)
    filter_upwards [h.eventually (by simp)] with z hz
    exact hz.differentiableAt (by simp)
  have hge : ∀ᶠ z in 𝓝 (j p), DifferentiableAt ℝ g z := by
    have h : ContDiffAt ℝ 1 g (j p) := hg.of_le (by norm_num)
    filter_upwards [h.eventually (by simp)] with z hz
    exact hz.differentiableAt (by simp)
  have hjp := hj (hf.differentiableAt (by simp))
  have hde : (fun z => fderiv ℝ g (j z) (D z u)) =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [hz.fderiv (𝕜 := ℝ), hfe, hjp.continuousAt hge] with z h1 h2 h3
    have hc := (h3.hasFDerivAt.comp z (hj h2)).fderiv
    change fderiv ℝ (g ∘ j) z = fderiv ℝ (fun _ : Coord m => (0 : Coord n)) z at h1
    rw [hc, fderiv_fun_const] at h1
    exact DFunLike.congr_fun h1 u
  have hdf := ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hdg := ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hu : HasFDerivAt (fun _ : Coord m => u) (0 : Coord m →L[ℝ] Coord m) p :=
    hasFDerivAt_const u p
  have hw := hu.prodMk (hdf.clm_apply hu)
  have he := (hdg.comp p hjp).clm_apply hw
  refine ⟨hde.eq_of_nhds, ?_⟩
  have hh := (he.congr_of_eventuallyEq hde.symm).fderiv
  rw [fderiv_fun_const] at hh
  simpa [D, j, add_comm] using (DFunLike.congr_fun hh u).symm

lemma oma_split_deriv {m n : ℕ} (g : Coord m × Coord n → Coord n)
    (p : Coord m) (q : Coord n) (hg : DifferentiableAt ℝ g (p,q)) (u : Coord m) (v : Coord n) :
    fderiv ℝ g (p,q) (u,v) =
      fderiv ℝ (fun z => g (z,q)) p u + fderiv ℝ (fun z => g (p,z)) q v := by
  have h1 := (hg.hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p q)).fderiv
  have h2 := (hg.hasFDerivAt.comp q (hasFDerivAt_prodMk_right (𝕜 := ℝ) p q)).fderiv
  change fderiv ℝ (fun z => g (z,q)) p = _ at h1
  change fderiv ℝ (fun z => g (p,z)) q = _ at h2
  rw [h1, h2]
  change _ = fderiv ℝ g (p,q) (u,0) + fderiv ℝ g (p,q) (0,v)
  rw [← map_add]
  simp

lemma oma_inverse {n : ℕ} (A : Coord n →L[ℝ] Coord n) (hA : Function.Bijective A) :
    ∀ v, A.inverse (A v) = v := by
  let e := (LinearEquiv.ofBijective A.toLinearMap hA).toContinuousLinearEquiv
  have he : (e : Coord n →L[ℝ] Coord n) = A := by ext x; rfl
  rw [← he, ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply

lemma oma_summand {m n : ℕ} (f : Coord m → Coord n) (g : Coord m × Coord n → Coord n)
    (p : Coord m) (q : Coord n) (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g (p,q))
    (hp : f p = q) (hz : (fun z => g (z, f z)) =ᶠ[𝓝 p] (fun _ => 0))
    (u a : Coord m) (Γ : Coord n → Coord n) :
    let A := fderiv ℝ (fun z => g (p,z)) q
    let B := fderiv ℝ (fun z => g (z,q)) p
    let df := fderiv ℝ f p
    let v := -(A.inverse (B u))
    Function.Bijective A →
      fderiv ℝ (fderiv ℝ g) (p,q) (u,v) (u,v) - fderiv ℝ g (p,q) (a, Γ v) =
        -(A (fderiv ℝ (fderiv ℝ f) p u u + Γ (df u) - df a)) := by
  intro A B df v hA
  have split (r : Coord m) (s : Coord n) : fderiv ℝ g (p,q) (r,s) = B r + A s :=
    oma_split_deriv g p q (hg.differentiableAt (by simp)) r s
  have graphs (r : Coord m) := oma_graph_calc f g p hf (hp.symm ▸ hg) hz r
  simp only [hp] at graphs
  have hB (r : Coord m) : B r = -(A (df r)) := by
    have h := (graphs r).1
    rw [split] at h
    calc
      B r = (B r + A (df r)) - A (df r) := by abel
      _ = _ := by rw [h, zero_sub]
  have hv : v = df u := by
    dsimp only [v]
    rw [hB, map_neg, neg_neg, oma_inverse A hA]
  rw [hv]
  let d := fderiv ℝ (fderiv ℝ f) p u u
  have h := (graphs u).2
  rw [split, map_zero, zero_add] at h
  have hs : fderiv ℝ (fderiv ℝ g) (p,q) (u,df u) (u,df u) = -(A d) := by
    rw [← add_sub_cancel_right (fderiv ℝ (fderiv ℝ g) (p,q) (u,df u) (u,df u)) (A d)]
    rw [h, zero_sub]
  change _ = -(A (d + Γ (df u) - df a))
  rw [hs, split, hB, map_sub, map_add]
  abel

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_339483.main := by
  intro m n M N i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 G Φ hf hg hz hA
  have htrace (x : M) (e : OrthonormalBasis (Fin m) ℝ (TangentSpace (𝓡 m) x)) :
      implicitHessianTrace (m := m) (n := n) G x (Φ x) e =
        -(verticalDerivative (m := m) (n := n) G x (Φ x) (tensionInChart (m := m) (n := n) Φ x e)) := by
    obtain ⟨hfc, hgc, heq, hzero⟩ := oma_implicit_charts G Φ x (hf x) (hg x) hz
    unfold implicitHessianTrace tensionInChart
    dsimp only
    rw [map_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    let u := chartDifferential (k := m) x x (e i)
    exact oma_summand _ _ _ _ hfc hgc heq hzero u (chartChristoffel (k := m) x u u)
      (fun v => chartChristoffel (k := n) (Φ x) v v) (hA x)
  constructor
  · intro h x e
    rw [htrace, h x e, map_zero, neg_zero]
  · intro h x e
    have hh := h x e
    rw [htrace, neg_eq_zero, ← map_zero (verticalDerivative (m := m) (n := n) G x (Φ x))] at hh
    exact (hA x).1 hh
