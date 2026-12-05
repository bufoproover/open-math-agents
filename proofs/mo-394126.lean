import OMAStatements.S_mo_394126

open Set Filter Topology TopologicalSpace
open OMA.S_mo_394126
open scoped ContDiff NNReal Distributions
namespace OMA
abbrev RealTest := 𝓓((⊤ : Opens ℝ), ℝ)
abbrev Local (K : Compacts ℝ) := ContDiffMapSupportedIn ℝ ℝ ⊤ K
abbrev Dist := Distribution (⊤ : Opens ℝ) ℂ ⊤
abbrev Jets := (i : ℕ) → BoundedContinuousFunction ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin i => ℝ) ℝ)
noncomputable def jets (K : Compacts ℝ) : Local K →L[ℝ] Jets :=
  ContinuousLinearMap.pi (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤)

lemma jets_apply (K : Compacts ℝ) (f : Local K) (i : ℕ) (x : ℝ) :
    jets K f i x = iteratedFDeriv ℝ i f x :=
  congrFun (ContDiffMapSupportedIn.structureMapCLM_top_apply ℝ (i := i) f) x

lemma jets_closed (K : Compacts ℝ) : IsClosed (range (jets K)) := by
  rw [← closure_subset_iff_isClosed]
  intro g hg
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hg
  choose v hv using hu
  have heq : (fun j => jets K (v j)) = u := funext hv
  rw [← heq] at hlim
  have hcoord (i : ℕ) := tendsto_pi_nhds.mp hlim i
  have huni (i : ℕ) : TendstoUniformly (fun j x => jets K (v j) i x) (g i) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp (hcoord i)) ε hε] with j hj x
    rw [dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt hj
  let a : ℝ → ℝ := fun x => (g 0 x).curry0
  have ht : HasFTaylorSeriesUpTo ∞ a (fun x i => g i x) := by
    refine ⟨fun _ => rfl, ?_, fun i _ => (g i).continuous⟩
    intro i hi x
    apply hasFDerivAt_of_tendstoUniformlyOn (l := atTop) (s := univ) isOpen_univ (x := x)
      (f := fun j y => jets K (v j) i y) (f' := fun j y => (jets K (v j) (i+1) y).curryLeft)
    · rw [tendstoUniformlyOn_univ, Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformly_iff.mp (huni (i+1)) ε hε] with j hj y
      exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => ℝ) ℝ).isometry.dist_eq _ _).trans_lt (hj y)
    · intro j y hy
      simpa only [jets_apply, ftaylorSeries] using (ContDiff.ftaylorSeries (v j).contDiff).fderiv i hi y
    · exact fun y _ => (huni i).tendsto_at y
    · trivial
  have hs : EqOn a 0 (K : Set ℝ)ᶜ := by
    intro x hx
    have hl := (huni 0).tendsto_at x
    have he (j : ℕ) : jets K (v j) 0 x = 0 := by
      rw [jets_apply, iteratedFDeriv_zero_eq_comp, Function.comp_apply, (v j).zero_on_compl hx]
      ext
      rfl
    simp only [he] at hl
    have hz : g 0 x = 0 := tendsto_nhds_unique hl tendsto_const_nhds
    simp [a, hz]
  refine ⟨⟨a, ht.contDiff, hs⟩, ?_⟩
  funext i
  ext x : 1
  rw [jets_apply]
  exact (ht.eq_iteratedFDeriv (m := i) (ENat.natCast_le_of_coe_top_le_withTop le_rfl i) x).symm

lemma local_baire (K : Compacts ℝ) : BaireSpace (Local K) := by
  have he : IsUniformEmbedding (jets K) := ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM ℝ
  let : IsCompletelyPseudoMetrizableSpace (Local K) :=
    (show Topology.IsClosedEmbedding (jets K) from ⟨he.isEmbedding, jets_closed K⟩).IsCompletelyPseudoMetrizableSpace
  infer_instance

noncomputable def weight (k : ℤ) : ℝ := 1 + ‖(k : ℝ)‖
lemma weight_one (k : ℤ) : 1 ≤ weight k := le_add_of_nonneg_right (norm_nonneg _)
lemma weight_pos (k : ℤ) : 0 < weight k := zero_lt_one.trans_le (weight_one k)

lemma poly_bound {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [BaireSpace E]
    (T : ℤ → E →L[ℝ] ℂ)
    (h : ∀ x, ∃ (C : ℝ) (n : ℕ), ∀ k, ‖T k x‖ ≤ C * weight k ^ n) :
    ∃ n : ℕ, ∃ p : Seminorm ℝ E, Continuous p ∧ ∀ k x, ‖T k x‖ ≤ p x * weight k ^ n := by
  let S : ℕ × ℕ → Set E := fun a => {x | ∀ k, ‖T k x‖ ≤ (a.2 : ℝ) * weight k ^ a.1}
  have hc (a : ℕ × ℕ) : IsClosed (S a) := by
    have he : S a = ⋂ k : ℤ, {x | ‖T k x‖ ≤ (a.2 : ℝ) * weight k ^ a.1} := by ext; simp [S]
    rw [he]
    exact isClosed_iInter fun k => isClosed_le (T k).continuous.norm continuous_const
  have hu : ⋃ a, S a = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨C,n,hx⟩ := h x
    obtain ⟨m,hm⟩ := exists_nat_ge C
    exact mem_iUnion.mpr ⟨(n,m), fun k => (hx k).trans (mul_le_mul_of_nonneg_right hm (pow_nonneg (weight_pos k).le _))⟩
  obtain ⟨⟨n,m⟩,z,hz⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  let q (k : ℤ) : Seminorm ℝ E := (normSeminorm ℝ ℂ).comp (((weight k ^ n)⁻¹ • T k).toLinearMap)
  have hq (k : ℤ) (x : E) : q k x = (weight k ^ n)⁻¹ * ‖T k x‖ := by
    simp [q, abs_of_pos (weight_pos k)]
  have hnear : ∀ᶠ x in 𝓝 (0 : E), ∀ k, q k x ≤ (m : ℝ) + m := by
    have hz' : ∀ᶠ x : E in 𝓝 0, z + x ∈ S (n,m) := by
      have ht : Tendsto (fun x : E => z + x) (𝓝 0) (𝓝 z) := by
        have ht' := ((continuous_const.add continuous_id : Continuous (fun x : E => z + x)).continuousAt (x := (0 : E))).tendsto
        change Tendsto (fun x : E => z + x) (𝓝 0) (𝓝 (z + 0)) at ht'
        rwa [add_zero] at ht'
      exact ht.eventually (mem_interior_iff_mem_nhds.mp hz)
    filter_upwards [hz'] with x hx k
    have h₁ := hx k
    have h₂ := (interior_subset hz : z ∈ S (n,m)) k
    have he : T k x = T k (z+x) - T k z := by rw [map_add, add_comm, add_sub_cancel_right]
    rw [hq, he, ← div_eq_inv_mul, div_le_iff₀ (pow_pos (weight_pos k) _)]
    exact (norm_sub_le _ _).trans (by rw [add_mul]; exact add_le_add h₁ h₂)
  have hb : BddAbove (range q) := Seminorm.bddAbove_of_absorbent (absorbent_nhds_zero hnear)
    (fun x hx => ⟨(m : ℝ) + m, forall_mem_range.mpr hx⟩)
  let p := ⨆ k, q k
  have hp : Continuous p := by
    apply Seminorm.continuous' (r := (m : ℝ) + m)
    filter_upwards [hnear] with x hx
    rw [Seminorm.mem_closedBall_zero, Seminorm.iSup_apply hb]
    exact ciSup_le hx
  refine ⟨n, p, hp, fun k x => ?_⟩
  have hh : q k x ≤ p x := Seminorm.le_def.mp (le_ciSup hb k) x
  rw [hq, ← div_eq_inv_mul, div_le_iff₀ (pow_pos (weight_pos k) _)] at hh
  exact hh

lemma derivative_shift (g : ℝ → ℝ) (a : ℝ) (i : ℕ) :
    iteratedFDeriv ℝ i (fun y => g (y + a)) = fun x => iteratedFDeriv ℝ i g (x + a) := by
  simpa only [add_comm a] using (iteratedFDeriv_comp_add_left' (𝕜 := ℝ) (f := g) i a)

noncomputable def incl (K : Compacts ℝ) : Local K →L[ℝ] RealTest := TestFunction.ofSupportedInCLM ℝ (by simp)
noncomputable def transK (K : Compacts ℝ) (k : ℤ) : Compacts ℝ :=
  ⟨(fun x : ℝ => x + (k : ℝ)) '' (K : Set ℝ), K.isCompact.image (continuous_id.add continuous_const)⟩
noncomputable def shift (K : Compacts ℝ) (k : ℤ) : Local K →L[ℝ] Local (transK K k) :=
  ContDiffMapSupportedIn.mkCLM ℝ (fun g x => g (x - (k : ℝ)))
    (by intros; rfl) (by intros; rfl)
    (fun g => g.contDiff.comp (contDiff_id.sub contDiff_const))
    (by
      intro g x hx
      apply g.zero_on_compl
      intro h
      apply hx
      exact ⟨x - (k : ℝ), h, sub_add_cancel _ _⟩)
    (by
      intro i hi
      refine ⟨{i}, 1, zero_le_one, fun g x hx => ?_⟩
      simp only [Finset.sup_singleton, one_mul, sub_eq_add_neg]
      rw [derivative_shift]
      exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ (by simp))
noncomputable def shifted (K : Compacts ℝ) (k : ℤ) : Local K →L[ℝ] RealTest :=
  (incl (transK K k)).comp (shift K k)
noncomputable def orbit (f : Dist) (K : Compacts ℝ) (k : ℤ) : Local K →L[ℝ] ℂ :=
  (f : RealTest →L[ℝ] ℂ).comp (shifted K k)

noncomputable def realSch (φ : RealTest) : SchwartzMap ℝ ℝ := φ.hasCompactSupport.toSchwartzMap φ.contDiff
noncomputable def sp (r m : ℕ) := (Finset.Iic (r,m)).sup (fun p : ℕ × ℕ => SchwartzMap.seminorm ℝ (E := ℝ) (F := ℝ) p.1 p.2)

lemma forward (f : Dist) (hf : IsTempered f) : HasTemperedTranslateSequences f := by
  obtain ⟨C,N,hC⟩ := hf
  intro φ
  refine ⟨C * (2^N * sp N N (realSch φ)), N, ?_⟩
  intro k ψ hψ
  have hfn : (ψ : ℝ → ℝ) = fun x => φ (x + -(k : ℝ)) := funext fun x => by rw [hψ, sub_eq_add_neg]
  rw [← Real.norm_eq_abs, ← weight, mul_assoc]
  apply hC
  intro x i j hi hj
  simp only [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hfn, derivative_shift]
  have ht := norm_add_le (x + -(k : ℝ)) (k : ℝ)
  rw [neg_add_cancel_right] at ht
  have hx : ‖x‖ ≤ (1 + ‖x + -(k : ℝ)‖) * weight k := by
    unfold weight
    nlinarith [mul_nonneg (norm_nonneg (x + -(k : ℝ))) (norm_nonneg (k : ℝ))]
  have hb : 1 ≤ (1 + ‖x + -(k : ℝ)‖) * weight k :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _)) (weight_one k)
  calc
    _ ≤ ((1 + ‖x + -(k : ℝ)‖) * weight k)^N * ‖iteratedFDeriv ℝ j φ (x + -(k : ℝ))‖ :=
      mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hx _).trans (pow_le_pow_right₀ hb hi)) (norm_nonneg _)
    _ = ((1 + ‖x + -(k : ℝ)‖)^N * ‖iteratedFDeriv ℝ j φ (x + -(k : ℝ))‖) * weight k ^ N := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N,N)) le_rfl hj (realSch φ) _)
      (pow_nonneg (weight_pos k).le _)

noncomputable def cell : Compacts ℝ := ⟨Icc 0 2, isCompact_Icc⟩
noncomputable def bump (x : ℝ) : ℝ := Real.smoothTransition x - Real.smoothTransition (x - 1)
lemma bump_cd : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
lemma bump_zero {x : ℝ} (h : ¬ (0 < x ∧ x < 2)) : bump x = 0 := by
  unfold bump
  by_cases hx : 0 < x
  · have h₂ : 2 ≤ x := le_of_not_gt (fun hh => h ⟨hx, hh⟩)
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x), Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x - 1), sub_self]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : x ≤ 0), Real.smoothTransition.zero_of_nonpos (by linarith : x - 1 ≤ 0), sub_self]
noncomputable def bumpL : Local cell := ⟨bump, bump_cd, by
  intro x hx
  apply bump_zero
  exact fun h => hx ⟨h.1.le, h.2.le⟩⟩
noncomputable def cut (k : ℤ) (g : SchwartzMap ℝ ℝ) : Local cell :=
  ⟨fun x => bump x * g (x + (k : ℝ)),
    bump_cd.mul ((g.smooth ⊤).comp (contDiff_id.add contDiff_const)), by
      intro x hx
      change bump x * g (x + (k : ℝ)) = 0
      rw [show bump x = 0 from bumpL.zero_on_compl hx, zero_mul]⟩

lemma decay_summable : Summable (fun k : ℤ => 1 / weight k ^ 2) := by
  have h : Summable (fun j : ℕ => 1 / (j : ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h' : Summable (fun j : ℕ => 1 / (1 + (j : ℝ))^2) := by
    simpa [Nat.cast_succ, add_comm] using (summable_nat_add_iff 1).mpr h
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [weight, Real.norm_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ (_ : ℕ))] using h'

noncomputable def sn (i : ℕ) := ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ cell i
noncomputable def coef (i : ℕ) : ℝ := ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) * sn j bumpL
lemma coef_nonneg (i : ℕ) : 0 ≤ coef i := Finset.sum_nonneg fun j _ => by positivity

lemma cut_bound (g : SchwartzMap ℝ ℝ) (k : ℤ) (r m i : ℕ) (hi : i ≤ m) :
    sn i (cut k g) ≤ coef i * (3^r * (2^r * sp r m g) / weight k ^ r) := by
  have hfac : 0 ≤ 3^r * (2^r * sp r m g) / weight k ^ r :=
    div_nonneg (by positivity) (pow_nonneg (weight_pos k).le _)
  apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (mul_nonneg (coef_nonneg i) hfac) _ _).2
  intro x hx
  have hx' : x ∈ Icc (0 : ℝ) 2 := hx
  have hnorm : ‖x‖ ≤ 2 := by rw [Real.norm_of_nonneg hx'.1]; exact hx'.2
  have hweight : weight k ≤ 3 * (1 + ‖x + (k : ℝ)‖) := by
    have ht := norm_sub_le (x + (k : ℝ)) x
    rw [add_sub_cancel_left] at ht
    unfold weight
    linarith [norm_nonneg (x + (k : ℝ))]
  have hd (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (fun y => g (y + (k : ℝ))) x‖ ≤ 3^r * (2^r * sp r m g) / weight k ^ r := by
    rw [derivative_shift, le_div_iff₀ (pow_pos (weight_pos k) _), mul_comm]
    calc
      _ ≤ (3 * (1 + ‖x + (k : ℝ)‖)) ^ r * ‖iteratedFDeriv ℝ j g (x + (k : ℝ))‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_pos k).le hweight _) (norm_nonneg _)
      _ = 3^r * ((1 + ‖x + (k : ℝ)‖)^r * ‖iteratedFDeriv ℝ j g (x + (k : ℝ))‖) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (r,m)) le_rfl hj g _) (by positivity)
  change ‖iteratedFDeriv ℝ i (fun y => bump y * g (y + (k : ℝ))) x‖ ≤ _
  have hil : (i : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl i
  refine (norm_iteratedFDeriv_mul_le bump_cd ((g.smooth ⊤).comp (contDiff_id.add contDiff_const)) x hil).trans ?_
  rw [coef, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hb : ‖iteratedFDeriv ℝ j bump x‖ ≤ sn j bumpL :=
    ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ (by simp) (f := bumpL)
  gcongr
  exact hd _ ((Nat.sub_le _ _).trans hi)

lemma cell_bound (T : ℤ → Local cell →L[ℝ] ℂ) (n : ℕ) (p : Seminorm ℝ (Local cell))
    (hp : Continuous p) (hT : ∀ k g, ‖T k g‖ ≤ p g * weight k ^ n) :
    ∃ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧
      ∀ (g : SchwartzMap ℝ ℝ) (k : ℤ), ‖T k (cut k g)‖ ≤ (A * sp (n+2) m g) * (1 / weight k ^ 2) := by
  classical
  obtain ⟨s,C,hC,hp'⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ ℝ ℝ ⊤ cell) p hp
  have hp'' : p ≤ C • ∑ i ∈ s, sn i :=
    hp'.trans (by gcongr; apply Seminorm.finset_sup_le_sum)
  let m := s.sup id
  let r := n + 2
  let D : ℝ := ∑ i ∈ s, coef i
  let A : ℝ := C * D * (3^r * 2^r)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => coef_nonneg i
  refine ⟨m, A, by dsimp [A]; positivity, fun g k => ?_⟩
  have hpp : p (cut k g) ≤ (C : ℝ) * ∑ i ∈ s, sn i (cut k g) := by
    have h := (Seminorm.le_def.mp hp'') (cut k g)
    rw [Seminorm.smul_apply] at h
    change p (cut k g) ≤ (C : ℝ) * (FunLike.coeAddMonoidHom _ _ _ (∑ i ∈ s, sn i) (cut k g)) at h
    rw [map_sum, Finset.sum_apply] at h
    exact h
  have hsum : ∑ i ∈ s, sn i (cut k g) ≤ D * (3^r * (2^r * sp r m g) / weight k ^ r) := by
    dsimp [D]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => cut_bound g k r m i (Finset.le_sup (f := id) hi)
  calc
    _ ≤ p (cut k g) * weight k ^ n := hT _ _
    _ ≤ ((C : ℝ) * ∑ i ∈ s, sn i (cut k g)) * weight k ^ n := mul_le_mul_of_nonneg_right hpp (pow_nonneg (weight_pos k).le _)
    _ ≤ ((C : ℝ) * (D * (3^r * (2^r * sp r m g) / weight k ^ r))) * weight k ^ n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum C.coe_nonneg) (pow_nonneg (weight_pos k).le _)
    _ = _ := by
      dsimp only [A]
      change _ = (C * D * (3^r * 2^r) * sp r m g) * (1 / weight k ^ 2)
      rw [show weight k ^ r = weight k ^ n * weight k ^ 2 from pow_add _ _ _]
      field_simp [(weight_pos k).ne']

lemma partition_sum (x : ℝ) (s : Finset ℤ) (h₁ : ⌊x⌋ ∈ s) (h₂ : ⌊x⌋ - 1 ∈ s) :
    ∑ k ∈ s, bump (x - (k : ℝ)) = 1 := by
  classical
  let j : ℤ := ⌊x⌋
  have hj : (j : ℝ) ≤ x := Int.floor_le x
  have hj' : x < (j : ℝ) + 1 := Int.lt_floor_add_one x
  have hs : ({j, j-1} : Finset ℤ) ⊆ s := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  rw [← Finset.sum_subset hs]
  · rw [Finset.sum_pair (by omega : j ≠ j-1)]
    simp only [bump, Int.cast_sub, Int.cast_one]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : x - (j : ℝ) - 1 ≤ 0),
        Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x - ((j : ℝ) - 1)),
        show x - ((j : ℝ) - 1) - 1 = x - (j : ℝ) by ring]
    ring
  · intro k hk hne
    apply bump_zero
    intro h
    have hl : (k : ℝ) < (j : ℝ) + 1 := by linarith [h.1]
    have hr : (j : ℝ) - 2 < (k : ℝ) := by linarith [h.2]
    have hl' : k < j + 1 := by exact_mod_cast hl
    have hr' : j - 2 < k := by exact_mod_cast hr
    apply hne
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

lemma test_sum_apply (s : Finset ℤ) (g : ℤ → RealTest) (x : ℝ) :
    (∑ k ∈ s, g k) x = ∑ k ∈ s, g k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => simp [Finset.sum_insert hk, ih]

lemma compact_partition (φ : RealTest) :
    ∃ s : Finset ℤ, φ = ∑ k ∈ s, shifted cell k (cut k (realSch φ)) := by
  classical
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp φ.hasCompactSupport.isBounded
  obtain ⟨N,hN⟩ := exists_int_ge (R + 3)
  let s := Finset.Icc (-N) N
  refine ⟨s, ?_⟩
  symm
  ext x : 1
  rw [test_sum_apply]
  have hg (k : ℤ) : shifted cell k (cut k (realSch φ)) x = bump (x - (k : ℝ)) * φ x := by
    change bump (x - (k : ℝ)) * φ (x - (k : ℝ) + (k : ℝ)) = _
    rw [sub_add_cancel]
  simp only [hg, ← Finset.sum_mul]
  by_cases hx : φ x = 0
  · rw [hx, mul_zero]
  · have hb := hR (subset_tsupport (f := (φ : ℝ → ℝ)) hx)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hb
    obtain ⟨hl,hr⟩ := hb
    have h₁ := Int.floor_le x
    have h₂ := Int.lt_floor_add_one x
    have ha : -(N : ℝ) ≤ ((⌊x⌋ : ℤ) : ℝ) - 1 := by linarith
    have hc : ((⌊x⌋ : ℤ) : ℝ) ≤ (N : ℝ) := by linarith
    have ha' : -N ≤ ⌊x⌋ - 1 := by exact_mod_cast ha
    have hc' : ⌊x⌋ ≤ N := by exact_mod_cast hc
    rw [partition_sum x s (Finset.mem_Icc.mpr ⟨by omega, hc'⟩)
      (Finset.mem_Icc.mpr ⟨ha', by omega⟩), one_mul]

set_option maxHeartbeats 800000 in
lemma backward (f : Dist) (hf : HasTemperedTranslateSequences f) : IsTempered f := by
  let : BaireSpace (Local cell) := local_baire cell
  have horb (g : Local cell) : ∃ (C : ℝ) (n : ℕ), ∀ k, ‖orbit f cell k g‖ ≤ C * weight k ^ n := by
    obtain ⟨C,n,h⟩ := hf (incl cell g)
    refine ⟨C,n,fun k => ?_⟩
    change ‖f (shifted cell k g)‖ ≤ C * weight k ^ n
    simpa only [weight, Real.norm_eq_abs] using h k (shifted cell k g) (fun x => rfl)
  obtain ⟨n,p,hp,hT⟩ := poly_bound (orbit f cell) horb
  obtain ⟨m,A,hA,hcut⟩ := cell_bound (orbit f cell) n p hp hT
  let B := ∑' k : ℤ, 1 / weight k ^ 2
  refine ⟨A * B, max (n+2) m, fun φ M hM => ?_⟩
  have hM0 : 0 ≤ M := (mul_nonneg (pow_nonneg (abs_nonneg (0 : ℝ)) 0) (abs_nonneg _)).trans (hM 0 0 0 (Nat.zero_le _) (Nat.zero_le _))
  have hs : sp (n+2) m (realSch φ) ≤ M := by
    apply Seminorm.finset_sup_apply_le hM0
    intro ij hij
    have hij' : ij ≤ (n+2,m) := Finset.mem_Iic.mp hij
    apply SchwartzMap.seminorm_le_bound' ℝ ij.1 ij.2 (realSch φ) hM0
    intro x
    change |x| ^ ij.1 * |iteratedDeriv ij.2 φ x| ≤ M
    exact hM x ij.1 ij.2 (hij'.1.trans (le_max_left _ _)) (hij'.2.trans (le_max_right _ _))
  obtain ⟨s,hφ⟩ := compact_partition φ
  calc
    ‖f φ‖ = ‖∑ k ∈ s, orbit f cell k (cut k (realSch φ))‖ := by
      apply congrArg norm
      calc
        f φ = f (∑ k ∈ s, shifted cell k (cut k (realSch φ))) := congrArg (fun ψ : RealTest => f ψ) hφ
        _ = _ := map_sum (f : RealTest →L[ℝ] ℂ) _ _
    _ ≤ ∑ k ∈ s, ‖orbit f cell k (cut k (realSch φ))‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ s, (A * M) * (1 / weight k ^ 2) := Finset.sum_le_sum fun k _ =>
      (hcut (realSch φ) k).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hA)
        (div_nonneg zero_le_one (pow_nonneg (weight_pos k).le _)))
    _ = (A * M) * ∑ k ∈ s, 1 / weight k ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (A * M) * B := mul_le_mul_of_nonneg_left
      (decay_summable.sum_le_tsum s (fun k _ => div_nonneg zero_le_one (pow_nonneg (weight_pos k).le _)))
      (mul_nonneg hA hM0)
    _ = A * B * M := by ring
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_394126.main := by
  intro f
  exact ⟨OMA.forward f, OMA.backward f⟩
