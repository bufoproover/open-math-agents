import OMAStatements.S_mo_377724
open OMA.S_mo_377724 MeasureTheory Set Filter Metric Function InnerProductSpace
open scoped Topology NNReal

lemma oma_right {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b x : ℝ}
    {γ : ℝ → F} {v : F} (h : HasDerivWithinAt γ v (Icc a b) x) (hx : x ∈ Ico a b) :
    HasDerivWithinAt γ v (Ici x) x := by
  apply h.mono_of_mem_nhdsWithin
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2), self_mem_nhdsWithin] with y hy hxy
  exact ⟨hx.1.trans hxy, hy.le⟩

lemma oma_perturb {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {t : ℝ} (ht : 0 ≤ t) (v : ℝ → F → F)
    (hc : ∀ w, ContinuousOn (fun s => v s w) (Icc 0 t))
    (hzero : ∀ s ∈ Icc 0 t, v s 0 = 0)
    (hL : ∀ R : ℝ≥0, ∃ K : ℝ≥0, ∀ s ∈ Icc 0 t, LipschitzOnWith K (v s) (closedBall 0 R))
    (R : ℝ≥0) (hR : 0 < R) :
    ∃ (r : ℝ≥0) (K : ℝ≥0) (α : F × ℝ → F), 0 < r ∧
      ContinuousOn α (closedBall 0 r ×ˢ Icc 0 t) ∧
      ∀ w ∈ closedBall 0 r, α (w,0) = w ∧
        ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun q => α (w,q)) (v s (α (w,s))) (Icc 0 t) s ∧
          ‖α (w,s)‖ ≤ ‖w‖ * Real.exp (K * t) := by
  let η : F → ℝ := fun w => min 1 (max 0 ((R : ℝ) + 1 - ‖w‖))
  have hlη : LipschitzWith 1 η := by
    have h : LipschitzWith 1 (fun w : F => (R : ℝ) + 1 - ‖w‖) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist ((R : ℝ)+1-‖x‖) ((R : ℝ)+1-‖y‖) ≤ (1:ℝ) * dist x y
      rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm, one_mul, dist_eq_norm]
      exact abs_norm_sub_norm_le x y
    exact (h.const_max 0).const_min 1
  have hnη (w) : 0 ≤ η w := le_min zero_le_one (le_max_left _ _)
  have huη (w) : η w ≤ 1 := min_le_left _ _
  have h1η {w : F} (hw : ‖w‖ ≤ R) : η w = 1 := min_eq_left (le_max_of_le_right (by linarith))
  have h0η {w : F} (hw : (R : ℝ) + 1 ≤ ‖w‖) : η w = 0 := by
    dsimp [η]
    rw [max_eq_left (by linarith), min_eq_right zero_le_one]
  let V : ℝ → F → F := fun s w => η w • v s w
  obtain ⟨K, hK⟩ := hL (R+1)
  let M : ℝ≥0 := K * (R+1)
  let r : ℝ≥0 := ⟨R / Real.exp (K*t), by positivity⟩
  have hr : 0 < r := div_pos (by exact_mod_cast hR) (Real.exp_pos _)
  let a : ℝ≥0 := r + M * ⟨t,ht⟩
  obtain ⟨L, hL'⟩ := hL a
  have hb {S J : ℝ≥0} {s : ℝ} (hs : s ∈ Icc 0 t) (hJ : LipschitzOnWith J (v s) (closedBall 0 S))
      {w : F} (hw : w ∈ closedBall 0 S) : ‖v s w‖ ≤ J * ‖w‖ := by
    have hh := hJ.dist_le_mul w hw 0 (mem_closedBall_self S.2)
    simpa [hzero s hs, dist_zero_right] using hh
  have hbV (s) (hs : s ∈ Icc 0 t) (w) : ‖V s w‖ ≤ K * ‖w‖ ∧ ‖V s w‖ ≤ M := by
    by_cases hw : ‖w‖ ≤ (R : ℝ) + 1
    · have h := hb hs (hK s hs) (mem_closedBall_zero_iff.mpr (by exact hw) : w ∈ closedBall 0 ↑(R+1))
      have h' : ‖V s w‖ ≤ ‖v s w‖ := by
        change ‖η w • v s w‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (hnη w)]
        exact mul_le_of_le_one_left (norm_nonneg _) (huη w)
      exact ⟨h'.trans h, (h'.trans h).trans (mul_le_mul_of_nonneg_left hw K.2)⟩
    · change ‖η w • v s w‖ ≤ _ ∧ ‖η w • v s w‖ ≤ _
      rw [h0η (le_of_not_ge hw),zero_smul,norm_zero]
      exact ⟨mul_nonneg K.2 (norm_nonneg w),M.2⟩
  have hlV (s) (hs : s ∈ Icc 0 t) : LipschitzOnWith (L+a*L) (V s) (closedBall 0 a) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have H₁ : ‖v s x - v s y‖ ≤ L * ‖x-y‖ := by
      simpa only [dist_eq_norm] using (hL' s hs).dist_le_mul x hx y hy
    have H₂ : ‖η x - η y‖ ≤ ‖x-y‖ := by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hlη.dist_le_mul x y
    have H₃ := (hb hs (hL' s hs) hy).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) L.2)
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_add, NNReal.coe_mul]
    calc
      ‖V s x - V s y‖ = ‖η x • (v s x - v s y) + (η x - η y) • v s y‖ := by
        congr 1
        simp only [V, smul_sub, sub_smul]
        abel
      _ ≤ _ := (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hnη x), add_mul]
        refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (huη x)).trans H₁) ?_
        simpa only [mul_left_comm, mul_comm, mul_assoc] using mul_le_mul H₂ H₃ (norm_nonneg _) (norm_nonneg _))
  let t₀ : Icc (0 : ℝ) t := ⟨0, le_rfl, ht⟩
  have hPL : IsPicardLindelof V t₀ (0 : F) a r M (L+a*L) := {
    lipschitzOnWith := hlV
    continuousOn := fun w _ => (hc w).const_smul _
    norm_le := fun s hs w _ => (hbV s hs w).2
    mul_max_le := by
      simp [t₀, a, max_eq_left ht]
      change (M : ℝ) * t ≤ (M : ℝ) * t
      exact le_rfl }
  obtain ⟨α, hα, hαc⟩ := hPL.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  refine ⟨r,K,α,hr,hαc,fun w hw => ⟨(hα w hw).1, fun s hs => ?_⟩⟩
  have hder := (hα w hw).2
  have hbound : ‖α (w,s)‖ ≤ ‖w‖ * Real.exp (K*t) := by
    have H := norm_le_gronwallBound_of_norm_deriv_right_le (HasDerivWithinAt.continuousOn hder)
      (fun q hq => oma_right (hder q (Ico_subset_Icc_self hq)) hq)
      (δ := ‖w‖) (K := K) (ε := 0) (by rw [show α (w,0) = w from (hα w hw).1])
      (fun q hq => by simpa using (hbV q (Ico_subset_Icc_self hq) (α (w,q))).1) s hs
    rw [sub_zero, gronwallBound_ε0] at H
    exact H.trans (by gcongr; exact hs.2)
  have hsmall : ‖α (w,s)‖ ≤ R := hbound.trans (by
    calc
      _ ≤ (r : ℝ) * Real.exp (K*t) := mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hw) (by positivity)
      _ = R := div_mul_cancel₀ _ (Real.exp_ne_zero _))
  exact ⟨by simpa only [V,h1η hsmall,one_smul] using hder s hs, hbound⟩

lemma oma_grad_cd {d : ℕ} {f : E d → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (fun x => -gradient f x) := by
  have H : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  change ContDiff ℝ 1 (fun x => -((toDual ℝ (E d)).symm (fderiv ℝ f x)))
  exact ((toDual ℝ (E d)).symm.toContinuousLinearEquiv.contDiff.comp H).neg

lemma oma_closedBall_lip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    {v : F → F} (hv : ContDiff ℝ 1 v) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzOnWith K v (closedBall 0 R) := by
  have hc : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by norm_num)
  obtain ⟨m,hm,hmmax⟩ := (isCompact_closedBall (0 : F) R).exists_isMaxOn
    ⟨0,mem_closedBall_self hR⟩ hc.norm.continuousOn
  let K : ℝ≥0 := ⟨‖fderiv ℝ v m‖,norm_nonneg _⟩
  refine ⟨K, (convex_closedBall (0 : F) R).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun x _ => (hv.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt) ?_⟩
  exact fun x hx => hmmax hx

lemma oma_reverse {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {t : ℝ}
    {γ : ℝ → F} {v : F → F} (h : IsIntegralCurveOn γ (fun _ => v) (Icc 0 t)) :
    IsIntegralCurveOn (fun s => γ (t-s)) (fun _ y => -v y) (Icc 0 t) := by
  intro s hs
  have hds : HasDerivWithinAt (fun q : ℝ => t-q) (-1) (Icc 0 t) s := by
    have H := (hasDerivWithinAt_const s (Icc (0 : ℝ) t) t).sub (hasDerivWithinAt_id s _)
    rw [zero_sub] at H
    exact H
  have H := (h (t-s) ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩).scomp s hds
    (show MapsTo (fun q : ℝ => t-q) (Icc 0 t) (Icc 0 t) from fun q hq => ⟨sub_nonneg.mpr hq.2,sub_le_self _ hq.1⟩)
  rw [neg_smul,one_smul] at H
  exact H

lemma oma_unique {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F] {t : ℝ}
    {γ δ : ℝ → F} {v : F → F} (hv : ContDiff ℝ 1 v)
    (hg : IsIntegralCurveOn γ (fun _ => v) (Icc 0 t))
    (hd : IsIntegralCurveOn δ (fun _ => v) (Icc 0 t)) (he : γ 0 = δ 0) : EqOn γ δ (Icc 0 t) := by
  have hgc := HasDerivWithinAt.continuousOn hg
  have hdc := HasDerivWithinAt.continuousOn hd
  obtain ⟨R,hR⟩ := ((isCompact_Icc.image_of_continuousOn hgc).union
    (isCompact_Icc.image_of_continuousOn hdc)).isBounded.subset_closedBall (0 : F)
  obtain ⟨K,hK⟩ := oma_closedBall_lip hv (max 0 R) (le_max_left _ _)
  apply ODE_solution_unique_of_mem_Icc_right (K := K) (s := fun _ => closedBall (0 : F) (max 0 R))
    (v := fun _ => v) (fun _ _ => hK) hgc _ _ hdc _ _ he
  · exact fun s hs => oma_right (hg s (Ico_subset_Icc_self hs)) hs
  · exact fun s hs => closedBall_subset_closedBall (le_max_right _ _) (hR (Or.inl (mem_image_of_mem γ (Ico_subset_Icc_self hs))))
  · exact fun s hs => oma_right (hd s (Ico_subset_Icc_self hs)) hs
  · exact fun s hs => closedBall_subset_closedBall (le_max_right _ _) (hR (Or.inr (mem_image_of_mem δ (Ico_subset_Icc_self hs))))

lemma oma_taylor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    {v : F → F} (hv : ContDiff ℝ 1 v) {γ : ℝ → F} {t : ℝ} (hg : ContinuousOn γ (Icc 0 t))
    {ε : ℝ} (he : 0 < ε) : ∃ r > (0 : ℝ), ∀ s ∈ Icc 0 t, ∀ w : F, ‖w‖ < r →
    ‖v (γ s + w) - v (γ s) - fderiv ℝ v (γ s) w‖ ≤ ε * ‖w‖ := by
  obtain ⟨R,hR⟩ := (isCompact_Icc.image_of_continuousOn hg).isBounded.subset_closedBall (0 : F)
  have hc : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by norm_num)
  obtain ⟨u,hu,hu'⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_closedBall (0 : F) (R+1)).uniformContinuousOn_of_continuous hc.continuousOn) ε he
  let r := min u 1
  have hr : 0 < r := lt_min hu zero_lt_one
  refine ⟨r,hr,fun s hs w hw => ?_⟩
  have hγ := mem_closedBall_zero_iff.mp (hR (mem_image_of_mem γ hs))
  let b := closedBall (γ s) ‖w‖
  have hsub : b ⊆ closedBall (0 : F) (R+1) := by
    intro z hz
    have hh := mem_closedBall.mp hz
    rw [dist_eq_norm] at hh
    apply mem_closedBall_zero_iff.mpr
    calc ‖z‖ = ‖(z-γ s)+γ s‖ := by rw [sub_add_cancel]
         _ ≤ R+1 := (norm_add_le _ _).trans (by linarith [min_le_right u (1 : ℝ)])
  let L := fderiv ℝ v (γ s)
  have hder (z) (hz : z ∈ b) : HasFDerivWithinAt (fun x => v x - L x) (fderiv ℝ v z - L) b z :=
    (((hv.differentiable (by norm_num) z).hasFDerivAt).sub L.hasFDerivAt).hasFDerivWithinAt
  have hγb : γ s ∈ b := mem_closedBall_self (norm_nonneg _)
  have hwb : γ s + w ∈ b := by simp [b,mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  have hnorm (z) (hz : z ∈ b) : ‖fderiv ℝ v z - L‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (hu' z (hsub hz) (γ s) (hsub hγb) ((mem_closedBall.mp hz).trans_lt (hw.trans_le (min_le_left _ _)))).le
  have H := (convex_closedBall (γ s) ‖w‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hnorm hγb hwb
  convert H using 1 <;> (simp [L,map_add] <;> abel)

lemma oma_lip_move {F : Type*} [NormedAddCommGroup F]
    {v : F → F} {γ : ℝ → F} {t : ℝ} (hgc : ContinuousOn γ (Icc 0 t))
    (hlip : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, LipschitzOnWith K v (closedBall 0 R))
    (r : ℝ≥0) : ∃ K : ℝ≥0, ∀ s ∈ Icc 0 t, LipschitzOnWith K
    (fun w => v (γ s + w) - v (γ s)) (closedBall 0 r) := by
  obtain ⟨R,hR⟩ := (isCompact_Icc.image_of_continuousOn hgc).isBounded.subset_closedBall (0 : F)
  obtain ⟨K,hK⟩ := hlip (max R 0 + r) (add_nonneg (le_max_right _ _) r.2)
  refine ⟨K, fun s hs => LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have hsub {w : F} (hw : w ∈ closedBall 0 (r : ℝ)) : γ s + w ∈ closedBall 0 (max R 0 + r) :=
    mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (add_le_add
      ((mem_closedBall_zero_iff.mp (hR (mem_image_of_mem γ hs))).trans (le_max_left _ _)) (mem_closedBall_zero_iff.mp hw)))
  simpa using hK.dist_le_mul _ (hsub hx) _ (hsub hy)

lemma oma_add_traj {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : F → F}
    {t : ℝ} {γ β : ℝ → F} (hγ : IsIntegralCurveOn γ (fun _ => v) (Icc 0 t))
    (hβ : ∀ s ∈ Icc 0 t, HasDerivWithinAt β (v (γ s + β s) - v (γ s)) (Icc 0 t) s) :
    IsIntegralCurveOn (fun s => γ s + β s) (fun _ => v) (Icc 0 t) := by
  intro s hs
  have H := (hγ s hs).add (hβ s hs)
  change HasDerivWithinAt (γ + β) (v (γ s) + (v (γ s + β s) - v (γ s))) (Icc 0 t) s at H
  rw [add_comm (v (γ s)),sub_add_cancel] at H
  exact H

lemma oma_flow_near {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [ProperSpace F]
    {v : F → F} {γ : ℝ → F} {t : ℝ} (ht : 0 ≤ t) (hv : ContDiff ℝ 1 v)
    (hγ : IsIntegralCurveOn γ (fun _ => v) (Icc 0 t)) :
    ∃ N : Set F, IsOpen N ∧ γ 0 ∈ N ∧ ∃ Φ : F × ℝ → F,
      ContinuousOn Φ (N ×ˢ Icc 0 t) ∧
      ∀ x ∈ N, Φ (x,0) = x ∧ IsIntegralCurveOn (fun s => Φ (x,s)) (fun _ => v) (Icc 0 t) := by
  have hc := HasDerivWithinAt.continuousOn hγ
  obtain ⟨r,K,α,hr,hαc,hα⟩ := oma_perturb ht (fun s w => v (γ s+w) - v (γ s))
    (fun w => (hv.continuous.comp_continuousOn (hc.add continuousOn_const)).sub (hv.continuous.comp_continuousOn hc))
    (by simp) (oma_lip_move hc (oma_closedBall_lip hv)) 1 zero_lt_one
  let N := ball (γ 0) r
  let Φ : F × ℝ → F := fun p => γ p.2 + α (p.1 - γ 0,p.2)
  have hsub {x : F} (hx : x ∈ N) : x - γ 0 ∈ closedBall 0 (r : ℝ) :=
    mem_closedBall_zero_iff.mpr ((show ‖x - γ 0‖ < (r : ℝ) from by simpa [N,dist_eq_norm] using hx).le)
  refine ⟨N,isOpen_ball,mem_ball_self (by exact_mod_cast hr),Φ,?_,?_⟩
  · apply (hc.comp continuous_snd.continuousOn (fun _ hp => hp.2)).add
    exact hαc.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn (fun p hp => ⟨hsub hp.1,hp.2⟩)
  · intro x hx
    exact ⟨by simp [Φ,(hα _ (hsub hx)).1], oma_add_traj hγ (fun s hs => ((hα _ (hsub hx)).2 s hs).1)⟩

lemma oma_flow_assemble {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [ProperSpace F]
    {v : F → F} {t : ℝ} (hv : ContDiff ℝ 1 v) (ht : 0 ≤ t)
    {D : Set F} (hD : D = {x | ∃ γ : ℝ → F, γ 0 = x ∧ IsIntegralCurveOn γ (fun _ => v) (Icc 0 t)})
    {X : ℝ → F → F} (hX : ∀ x ∈ D, X 0 x = x ∧ IsIntegralCurveOn (fun s => X s x) (fun _ => v) (Icc 0 t)) :
    IsOpen D ∧ ContinuousOn (fun p : F × ℝ => X p.2 p.1) (D ×ˢ Icc 0 t) ∧ InjOn (X t) D ∧
      IsOpen (X t '' D) ∧ ∃ Y : F → F, ContinuousOn Y (X t '' D) ∧ ∀ x ∈ D, Y (X t x) = x := by
  have ha : ∀ x ∈ D, ∃ N, IsOpen N ∧ x ∈ N ∧ N ⊆ D ∧
      ContinuousOn (fun p : F × ℝ => X p.2 p.1) (N ×ˢ Icc 0 t) := by
    intro x hx
    obtain ⟨N,hn,hx0,Φ,hΦc,hΦ⟩ := oma_flow_near ht hv (hX x hx).2
    have hND : N ⊆ D := by
      intro y hy
      rw [hD]
      exact ⟨fun s => Φ (y,s),(hΦ y hy).1,(hΦ y hy).2⟩
    refine ⟨N,hn,(hX x hx).1 ▸ hx0,hND,hΦc.congr ?_⟩
    intro p hp
    exact oma_unique hv (hX p.1 (hND hp.1)).2 (hΦ p.1 hp.1).2
      ((hX p.1 (hND hp.1)).1.trans (hΦ p.1 hp.1).1.symm) hp.2
  have hdO : IsOpen D := isOpen_iff_mem_nhds.mpr (fun x hx => by
    obtain ⟨N,hn,hxn,hnd,_⟩ := ha x hx
    exact mem_of_superset (hn.mem_nhds hxn) hnd)
  have hcont : ContinuousOn (fun p : F × ℝ => X p.2 p.1) (D ×ˢ Icc 0 t) := by
    intro p hp
    obtain ⟨N,hn,hxn,hnd,hnc⟩ := ha p.1 hp.1
    apply (hnc p ⟨hxn,hp.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hn.preimage continuous_fst).mem_nhds hxn),
      @eventually_mem_nhdsWithin _ _ p (D ×ˢ Icc 0 t)] with q hq hqt
    exact ⟨hq,hqt.2⟩
  have htt : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  have hinj : InjOn (X t) D := by
    intro x hx y hy he
    have H := oma_unique hv.neg (oma_reverse (hX x hx).2) (oma_reverse (hX y hy).2) (by simpa) htt
    simpa [(hX x hx).1,(hX y hy).1] using H
  let A := X t '' D
  have hi : ∀ y ∈ A, ∃ N : Set F, IsOpen N ∧ y ∈ N ∧ N ⊆ A ∧
      ∃ Z : F → F, ContinuousOn Z N ∧ ∀ x ∈ N, Z x ∈ D ∧ X t (Z x) = x := by
    rintro y ⟨x,hx,rfl⟩
    obtain ⟨N,hn,hy,Φ,hΦc,hΦ⟩ := oma_flow_near ht hv.neg (oma_reverse (hX x hx).2)
    have hy' : X t x ∈ N := by simpa using hy
    let Z : F → F := fun z => Φ (z,t)
    have hZ (z) (hz : z ∈ N) : Z z ∈ D ∧ X t (Z z) = z := by
      let δ : ℝ → F := fun s => Φ (z,t-s)
      have hδ : IsIntegralCurveOn δ (fun _ => v) (Icc 0 t) := by simpa only [δ,neg_neg] using oma_reverse (hΦ z hz).2
      have hδ0 : δ 0 = Z z := by simp [δ,Z]
      have hzD : Z z ∈ D := hD.symm ▸ ⟨δ,hδ0,hδ⟩
      refine ⟨hzD,?_⟩
      have hh := oma_unique hv (hX _ hzD).2 hδ ((hX _ hzD).1.trans hδ0.symm) htt
      simpa [δ,(hΦ z hz).1] using hh
    refine ⟨N,hn,hy',fun z hz => ⟨Z z,(hZ z hz).1,(hZ z hz).2⟩,Z,?_,hZ⟩
    exact hΦc.comp (continuous_id.prodMk continuous_const).continuousOn (fun z hz => ⟨hz,htt⟩)
  have haO : IsOpen A := isOpen_iff_mem_nhds.mpr (fun x hx => by
    obtain ⟨N,hn,hxn,hnd,_⟩ := hi x hx
    exact mem_of_superset (hn.mem_nhds hxn) hnd)
  classical
  let Y : F → F := fun x => if h : x ∈ A then h.choose else 0
  have hY {x : F} (hx : x ∈ A) : Y x ∈ D ∧ X t (Y x) = x := by
    simp only [Y,dif_pos hx]
    exact hx.choose_spec
  refine ⟨hdO,hcont,hinj,haO,Y,?_,fun x hx => ?_⟩
  · intro x hx
    obtain ⟨N,hn,hxn,hnd,Z,hZc,hZ⟩ := hi x hx
    have hZY : EqOn Y Z N := fun z hz => hinj (hY (hnd hz)).1 (hZ z hz).1 ((hY (hnd hz)).2.trans (hZ z hz).2.symm)
    exact ((hZc.congr hZY).continuousAt (hn.mem_nhds hxn)).continuousWithinAt
  · have H : X t x ∈ A := mem_image_of_mem _ hx
    exact hinj (hY H).1 hx (hY H).2

lemma oma_differential {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : F → F} {γ : ℝ → F} {t : ℝ} (ht : 0 ≤ t)
    {r : ℝ≥0} (hr : 0 < r) {K : ℝ≥0} {α : F × ℝ → F}
    (hα : ∀ w ∈ closedBall 0 r, α (w,0) = w ∧
        ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun q => α (w,q)) (v (γ s + α (w,s)) - v (γ s)) (Icc 0 t) s ∧
          ‖α (w,s)‖ ≤ ‖w‖ * Real.exp (K * t))
    (hTaylor : ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ s ∈ Icc 0 t, ∀ w : F, ‖w‖ < r →
      ‖v (γ s + w) - v (γ s) - fderiv ℝ v (γ s) w‖ ≤ ε * ‖w‖)
    {B : ℝ → F →L[ℝ] F} (hB : ∀ s ∈ Icc 0 t, B s = fderiv ℝ v (γ s))
    (hbc : ContinuousOn B (Icc 0 t)) {T : ℝ → F →L[ℝ] F}
    (hT0 : T 0 = ContinuousLinearMap.id ℝ F)
    (hT : ∀ s ∈ Icc 0 t, HasDerivWithinAt T ((B s).comp (T s)) (Icc 0 t) s) :
    HasFDerivAt (fun w => α (w,t)) (T t) 0 := by
  have ht' : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have hz : α (0,t) = 0 := by simpa using (hα 0 (mem_closedBall_self r.2)).2 t ht' |>.2
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let M := Real.exp (K*t)
  have hM : 0 < M := Real.exp_pos _
  obtain ⟨s,hs,hsmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,ht⟩ hbc.norm
  let L := ‖B s‖ + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let N := (Real.exp (L*t)-1)/L
  have hN : 0 ≤ N := div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hL.le ht))) hL.le
  let ε := c / (M * (N + 1))
  have he : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨δ,hδ,hδ'⟩ := hTaylor ε he
  have hball : ball (0 : F) (min r (δ/M)) ∈ 𝓝 0 := ball_mem_nhds _ (lt_min (by exact_mod_cast hr) (div_pos hδ hM))
  filter_upwards [hball] with w hw
  have hwn : ‖w‖ < min (r : ℝ) (δ/M) := by simpa [mem_ball,dist_zero_right] using hw
  have hwr := mem_closedBall_zero_iff.mpr (hwn.le.trans (min_le_left _ _))
  have hsmall := (lt_div_iff₀ hM).mp (hwn.trans_le (min_le_right _ _))
  let g : ℝ → F := fun q => α (w,q) - T q w
  let gp : ℝ → F := fun q => (v (γ q + α (w,q)) - v (γ q)) - B q (T q w)
  have hgd (q) (hq : q ∈ Icc 0 t) : HasDerivWithinAt g (gp q) (Icc 0 t) q := by
    have e := (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp_hasDerivWithinAt q (hT q hq)
    exact ((hα w hwr).2 q hq).1.sub e
  have hg0 : g 0 = 0 := by simp [g,(hα w hwr).1,hT0]
  have hgB (q) (hq : q ∈ Icc 0 t) : ‖gp q‖ ≤ L * ‖g q‖ + ε * (‖w‖ * M) := by
    have hab := ((hα w hwr).2 q hq).2
    have H := hδ' q hq (α (w,q)) (hab.trans_lt hsmall)
    rw [← hB q hq] at H
    calc
      ‖gp q‖ = ‖B q (g q) + (v (γ q + α (w,q)) - v (γ q) - B q (α (w,q)))‖ := by
        congr 1
        simp only [g,gp,map_sub]
        abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add
        (((B q).le_opNorm (g q)).trans (mul_le_mul_of_nonneg_right ((hsmax hq).trans (by dsimp [L]; linarith)) (norm_nonneg _)))
        (H.trans (mul_le_mul_of_nonneg_left hab he.le)))
  have H := norm_le_gronwallBound_of_norm_deriv_right_le (HasDerivWithinAt.continuousOn hgd)
    (fun q hq => oma_right (hgd q (Ico_subset_Icc_self hq)) hq)
    (δ := 0) (K := L) (ε := ε * (‖w‖ * M)) (by simp [hg0]) (fun q hq => hgB q (Ico_subset_Icc_self hq)) t ht'
  simp only [sub_zero,gronwallBound_of_K_ne_0 hL.ne',zero_mul,zero_add] at H
  simp only [sub_zero,hz]
  change ‖g t‖ ≤ c * ‖w‖
  refine H.trans ?_
  calc
    ε * (‖w‖ * M) / L * (Real.exp (L*t) - 1) = (ε * M * N) * ‖w‖ := by dsimp [N]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < M*(N+1))]
      nlinarith [mul_nonneg hc.le hM.le]

lemma oma_linear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {t : ℝ} (ht : 0 ≤ t) (B : ℝ → F →L[ℝ] F) (hBc : ContinuousOn B (Icc 0 t)) :
    ∃ T : ℝ → F →L[ℝ] F, T 0 = ContinuousLinearMap.id ℝ F ∧
      ∀ s ∈ Icc 0 t, HasDerivWithinAt T ((B s).comp (T s)) (Icc 0 t) s := by
  obtain ⟨m,hm,hmM⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,ht⟩ hBc.norm
  let J : ℝ≥0 := ⟨‖B m‖,norm_nonneg _⟩
  let P := ContinuousLinearMap.compL ℝ F F F
  obtain ⟨r,K,α,hr,hαc,hα⟩ := oma_perturb ht (fun s A => (B s).comp A)
    (fun A => (P.flip A).continuous.comp_continuousOn hBc) (by simp)
    (fun R => ⟨J,fun s hs => LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [dist_eq_norm,dist_eq_norm,← ContinuousLinearMap.comp_sub]
      exact (ContinuousLinearMap.opNorm_comp_le (B s) (x-y)).trans (mul_le_mul_of_nonneg_right (hmM hs) (norm_nonneg _))⟩) 1 zero_lt_one
  let I := ContinuousLinearMap.id ℝ F
  let b : ℝ := r / (‖I‖+1)
  have hb : 0 < b := div_pos (by exact_mod_cast hr) (by positivity)
  have hx : b • I ∈ closedBall 0 (r : ℝ) := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg hb.le]
    calc b * ‖I‖ ≤ b * (‖I‖+1) := by gcongr; linarith
         _ = r := div_mul_cancel₀ _ (by positivity)
  refine ⟨fun s => b⁻¹ • α (b • I,s),?_,fun s hs => ?_⟩
  · change b⁻¹ • α (b • I,0) = I
    rw [(hα _ hx).1,smul_smul,inv_mul_cancel₀ hb.ne',one_smul]
  · change HasDerivWithinAt (fun s => b⁻¹ • α (b • I,s)) ((B s).comp (b⁻¹ • α (b • I,s))) (Icc 0 t) s
    rw [ContinuousLinearMap.comp_smulₛₗ, RingHom.id_apply]
    exact (((hα _ hx).2 s hs).1.const_smul b⁻¹)

lemma oma_flow_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [ProperSpace F]
    {v : F → F} {t : ℝ} (hv : ContDiff ℝ 1 v) (ht : 0 ≤ t)
    {D : Set F} (hD : D = {x | ∃ γ : ℝ → F, γ 0 = x ∧ IsIntegralCurveOn γ (fun _ => v) (Icc 0 t)})
    {X : ℝ → F → F} (hX : ∀ x ∈ D, X 0 x = x ∧ IsIntegralCurveOn (fun s => X s x) (fun _ => v) (Icc 0 t))
    {x : F} (hx : x ∈ D) : ∃ T : ℝ → F →L[ℝ] F, HasFDerivAt (X t) (T t) x ∧
      T 0 = ContinuousLinearMap.id ℝ F ∧ ∀ s ∈ Icc 0 t,
        HasDerivWithinAt T ((fderiv ℝ v (X s x)).comp (T s)) (Icc 0 t) s := by
  let γ : ℝ → F := fun s => X s x
  have hγ : IsIntegralCurveOn γ (fun _ => v) (Icc 0 t) := (hX x hx).2
  have hc := HasDerivWithinAt.continuousOn hγ
  have hv' : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by norm_num)
  have hb := hv'.comp_continuousOn hc
  obtain ⟨T,hT0,hT⟩ := oma_linear ht (fun s => fderiv ℝ v (γ s)) hb
  obtain ⟨r,K,α,hr,hαc,hα⟩ := oma_perturb ht (fun s w => v (γ s+w) - v (γ s))
    (fun w => (hv.continuous.comp_continuousOn (hc.add continuousOn_const)).sub (hv.continuous.comp_continuousOn hc))
    (by simp) (oma_lip_move hc (oma_closedBall_lip hv)) 1 zero_lt_one
  refine ⟨T,?_,hT0,hT⟩
  have H := oma_differential ht hr hα (fun ε hε => oma_taylor hv hc hε) (fun _ _ => rfl) hb hT0 hT
  have hsub : HasFDerivAt (fun y : F => y-x) (ContinuousLinearMap.id ℝ F) x := (hasFDerivAt_id x).sub_const x
  have h0 : HasFDerivAt (fun w => α (w,t)) (T t) ((fun y : F => y-x) x) := by simpa only [sub_self] using H
  have H' := (h0.comp (f := fun y : F => y-x) x hsub).const_add (γ t)
  rw [ContinuousLinearMap.comp_id] at H'
  apply H'.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds x (show 0 < (r : ℝ) by exact_mod_cast hr)] with y hy
  have hyr : y-x ∈ closedBall 0 (r : ℝ) := mem_closedBall_zero_iff.mpr (le_of_lt (by simpa only [mem_ball,dist_eq_norm] using hy))
  let δ : ℝ → F := fun s => γ s + α (y-x,s)
  have hδ0 : δ 0 = y := by simp [δ,(hα _ hyr).1,γ,(hX x hx).1]
  have hδ : IsIntegralCurveOn δ (fun _ => v) (Icc 0 t) := oma_add_traj hγ (fun s hs => ((hα _ hyr).2 s hs).1)
  have hyD : y ∈ D := hD.symm ▸ ⟨δ,hδ0,hδ⟩
  exact oma_unique hv (hX y hyD).2 hδ ((hX y hyD).1.trans hδ0.symm) ⟨ht,le_rfl⟩

lemma oma_jacobi {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (s : Set ℝ) (h : HasDerivWithinAt (fun r i j => A r i j) (fun i j => (B * A t) i j) s t) :
    HasDerivWithinAt (fun r => (A r).det) (B.trace * (A t).det) s t := by
  let detM : ContinuousMultilinearMap ℝ (fun _ : Fin n => Fin n → ℝ) ℝ :=
    { Matrix.detRowAlternating.toMultilinearMap with
      cont := by
        change Continuous (fun M : Fin n → Fin n → ℝ => (Matrix.of M).det)
        exact continuous_id.matrix_det }
  have hd := (detM.hasFDerivAt (fun i => A t i)).comp_hasDerivWithinAt t h
  have hEq : B.trace * (A t).det = detM.linearDeriv (fun i => A t i) (fun i => (B * A t) i) := by
    rw [ContinuousMultilinearMap.linearDeriv_apply, Matrix.trace, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    change B i i * (A t).det = (Matrix.updateRow (A t) i ((B * A t) i)).det
    rw [show (B * A t) i = ∑ j, B i j • A t j by ext k; simp [Matrix.mul_apply]]
    rw [Matrix.det_updateRow_sum, smul_eq_mul]
  rw [hEq]
  exact hd

lemma oma_trace {d : ℕ} {f : E d → ℝ} (hf : ContDiff ℝ 2 f) (x : E d)
    (b : OrthonormalBasis (Fin d) ℝ (E d)) :
    (LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (fun y => -gradient f y) x).toLinearMap).trace =
      -Laplacian.laplacian f x := by
  let L := (toDual ℝ (E d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x := (hf.fderiv_right (show 1 + 1 ≤ (2 : WithTop ℕ∞) by norm_num)).differentiable (by norm_num) x
  have hder : HasFDerivAt (fun y => -gradient f y) (-(L.comp (fderiv ℝ (fderiv ℝ f) x))) x :=
    (L.hasFDerivAt.comp x hfd.hasFDerivAt).neg
  rw [hder.fderiv, laplacian_eq_iteratedFDeriv_orthonormalBasis f b, Matrix.trace, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change b.toBasis.repr (-(L ((fderiv ℝ (fderiv ℝ f) x) (b i)))) i = _
  rw [map_neg, Finsupp.neg_apply, ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
  congr 1
  change (b.repr (L ((fderiv ℝ (fderiv ℝ f) x) (b i)))).ofLp i = _
  rw [OrthonormalBasis.repr_apply_apply,real_inner_comm]
  exact congrArg (fun M : E d →L[ℝ] ℝ => M (b i)) ((toDual ℝ (E d)).apply_symm_apply _)

lemma oma_dettime {d : ℕ} (T : ℝ → E d →L[ℝ] E d) (B : ℝ → E d →L[ℝ] E d)
    (b : Module.Basis (Fin d) ℝ (E d)) (s : Set ℝ) (x : ℝ)
    (h : HasDerivWithinAt T ((B x).comp (T x)) s x) :
    HasDerivWithinAt (fun r => LinearMap.det (T r).toLinearMap)
      ((LinearMap.toMatrix b b (B x).toLinearMap).trace * LinearMap.det (T x).toLinearMap) s x := by
  let L : (E d →L[ℝ] E d) →ₗ[ℝ] (Fin d → Fin d → ℝ) := {
    toFun := fun U i j => LinearMap.toMatrix b b U.toLinearMap i j
    map_add' := by intros; ext i j; simp
    map_smul' := by intros; ext i j; simp }
  have hh := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt x h
  let A : ℝ → Matrix (Fin d) (Fin d) ℝ := fun r => LinearMap.toMatrix b b (T r).toLinearMap
  have hBA : (fun i j => (LinearMap.toMatrix b b (B x).toLinearMap * A x) i j) =
      L.toContinuousLinearMap ((B x).comp (T x)) := by
    ext i j
    change ((LinearMap.toMatrix b b (B x).toLinearMap * LinearMap.toMatrix b b (T x).toLinearMap) i j) =
      (LinearMap.toMatrix b b ((B x).toLinearMap.comp (T x).toLinearMap)) i j
    rw [LinearMap.toMatrix_comp b b b]
  have hh' := oma_jacobi A (LinearMap.toMatrix b b (B x).toLinearMap) x s (hBA.symm ▸ hh)
  simpa only [A, LinearMap.det_toMatrix] using hh'

lemma oma_scalar {t : ℝ} (ht : 0 ≤ t) {J F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 t))
    (hJ : ∀ s ∈ Icc 0 t, HasDerivWithinAt J (-(F s)*J s) (Icc 0 t) s) (hJ0 : J 0 = 1) :
    J t = Real.exp (-(∫ s in 0..t, F s)) := by
  let c : ℝ → ℝ := fun s => max 0 (min t s)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hcm : MapsTo c univ (Icc 0 t) := fun x _ => ⟨le_max_left _ _,max_le ht (min_le_left _ _)⟩
  have hcs {s : ℝ} (hs : s ∈ Icc 0 t) : c s = s := by simp [c,min_eq_right hs.2,max_eq_right hs.1]
  let G := F ∘ c
  have hG : Continuous G := continuousOn_univ.mp (hF.comp hc.continuousOn hcm)
  let I : ℝ → ℝ := fun s => ∫ q in 0..s, G q
  have hd (s : ℝ) : HasDerivAt I (G s) s := (hG.integral_hasStrictDerivAt 0 s).hasDerivAt
  let P : ℝ → ℝ := fun s => J s * Real.exp (I s)
  have hp (s) (hs : s ∈ Icc 0 t) : HasDerivWithinAt P 0 (Icc 0 t) s := by
    have e := (hJ s hs).mul (hd s).exp.hasDerivWithinAt
    have he : -(F s) * J s * Real.exp (I s) + J s * (Real.exp (I s) * G s) = 0 := by
      change _ + _ * (_ * F (c s)) = _
      rw [hcs hs]
      ring
    rw [he] at e
    exact e
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hp (C := 0) (by simp) t ⟨ht,le_rfl⟩
  have hpeq : P t = P 0 := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using hh) (norm_nonneg _)))
  have hpt : J t * Real.exp (I t) = 1 := by simpa [P,I,hJ0] using hpeq
  have hIt : I t = ∫ s in 0..t, F s := intervalIntegral.integral_congr (by rw [uIcc_of_le ht]; exact fun s hs => congrArg F (hcs hs))
  rw [← hIt, Real.exp_neg, ← mul_left_inj' (Real.exp_ne_zero (I t)), hpt, inv_mul_cancel₀ (Real.exp_ne_zero _)]

lemma oma_lap_cont {d : ℕ} {f : E d → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (Laplacian.laplacian f) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply continuous_finsetSum
  intro i hi
  have hc : Continuous (iteratedFDeriv ℝ 2 f) := hf.continuous_iteratedFDeriv (by norm_num)
  exact (continuous_eval_const _).comp hc

lemma oma_int_cont {d : ℕ} {D : Set (E d)} {t : ℝ} (ht : 0 ≤ t)
    {X : ℝ → E d → E d} (hx : ContinuousOn (fun p : E d × ℝ => X p.2 p.1) (D ×ˢ Icc 0 t))
    {g : E d → ℝ} (hg : Continuous g) : ContinuousOn (fun x => ∫ s in 0..t, g (X s x)) D := by
  let c : ℝ → ℝ := fun s => max 0 (min t s)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  let K : D × ℝ → ℝ := fun p => g (X (c p.2) p.1)
  have hK : Continuous K := continuousOn_univ.mp ((hg.comp_continuousOn hx).comp
    (((continuous_subtype_val.comp continuous_fst).prodMk (hc.comp continuous_snd)).continuousOn)
    (fun p _ => ⟨p.1.2,le_max_left _ _,max_le ht (min_le_left _ _)⟩))
  rw [continuousOn_iff_continuous_domRestrict]
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (x : D) s => K (x,s)) hK 0 t (μ := volume)
  refine hi.congr fun x => intervalIntegral.integral_congr ?_
  rw [uIcc_of_le ht]
  intro s hs
  simp [K,c,min_eq_right hs.2,max_eq_right hs.1]

lemma oma_push {d : ℕ} {D : Set (E d)} {F : E d → E d} {U V : E d → ℝ} {μ : Measure (E d)}
    [IsProbabilityMeasure μ] (hD : IsOpen D) (hF : ContinuousOn F D) (hi : InjOn F D)
    (hA : IsOpen (F '' D))
    (hm : μ = volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x))))
    (hd : μ (univ \ D) = 0)
    (hj : ∀ x ∈ D, ∃ T : E d →L[ℝ] E d, HasFDerivAt F T x ∧ LinearMap.det T.toLinearMap = Real.exp (V (F x) - U x)) :
    IsProbabilityMeasure (Measure.map F μ) ∧
    Measure.map F μ = volume.withDensity (fun x => ENNReal.ofReal ((F '' D).indicator (fun y => Real.exp (-V y)) x)) := by
  classical
  let F' := D.piecewise F (fun _ => 0)
  have hF'm : Measurable F' := hF.measurable_piecewise continuous_const.continuousOn hD.measurableSet
  have hDs : {x : E d | x ∉ D} = univ \ D := by ext x; simp
  have hDae : ∀ᵐ x ∂μ, x ∈ D := ae_iff.mpr (hDs.symm ▸ hd)
  have hFF : F =ᵐ[μ] F' := hDae.mono fun x hx => (piecewise_eq_of_mem D F _ hx).symm
  have hm' : Measure.map F μ = Measure.map F' μ := Measure.map_congr hFF
  refine ⟨?_,?_⟩
  · rw [hm']; exact Measure.isProbabilityMeasure_map hF'm.aemeasurable
  rw [hm']
  ext s hs
  let S := D ∩ F' ⁻¹' s
  have hsS : MeasurableSet S := hD.measurableSet.inter (hF'm hs)
  have hS : S ⊆ D := inter_subset_left
  have he {x : E d} (hx : x ∈ D) : F' x = F x := piecewise_eq_of_mem _ _ _ hx
  have hFs : F '' S = s ∩ F '' D := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨he hx.1 ▸ hx.2,mem_image_of_mem F hx.1⟩
    · rintro ⟨hy,x,hx,rfl⟩
      refine ⟨x,⟨hx,?_⟩,rfl⟩
      change F' x ∈ s
      rwa [he hx]
  have hpre : μ (F' ⁻¹' s) = μ S := by
    apply measure_congr
    filter_upwards [hDae] with x hx
    apply propext
    exact ⟨fun h => ⟨hx,h⟩,fun h => h.2⟩
  have hder (x : E d) (hx : x ∈ D) : HasFDerivAt F (fderiv ℝ F x) x := (hj x hx).choose_spec.1.differentiableAt.hasFDerivAt
  have hCV := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (E d)) hsS
    (f' := fun x => fderiv ℝ F x) (fun x hx => (hder x (hS hx)).hasFDerivWithinAt)
    (hi.mono hS) (fun y => ENNReal.ofReal (Real.exp (-V y)))
  rw [Measure.map_apply hF'm hs,hpre,hm,withDensity_apply _ hsS,withDensity_apply _ hs]
  rw [← lintegral_indicator hs]
  rw [hFs, ← lintegral_indicator (hs.inter hA.measurableSet)] at hCV
  symm
  refine (lintegral_congr (fun y => ?_)).trans (hCV.trans (setLIntegral_congr_fun hsS (fun x hx => ?_)))
  · by_cases hy : y ∈ s <;> by_cases hy' : y ∈ F '' D <;> simp [indicator,hy,hy']
  · obtain ⟨T,hT,hTd⟩ := hj x (hS hx)
    simp only [hT.fderiv,hTd,abs_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf

lemma oma_ae_dense {d : ℕ} {s a : Set (E d)} (hs : ∀ᵐ x ∂(volume : Measure (E d)), x ∈ s)
    (ha : IsOpen a) : a ⊆ closure (a ∩ s) := by
  intro x hx
  rw [_root_.mem_closure_iff]
  intro u hu hxu
  have hp : 0 < volume (u ∩ a) := (hu.inter ha).measure_pos volume ⟨x, hxu, hx⟩
  by_contra hn
  have hzero : volume (u ∩ a) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hs)
    intro y hy hys
    exact hn ⟨y, hy.1, hy.2, hys⟩
  exact hp.ne' hzero

lemma oma_epi_local {d : ℕ} {A : Set (E d)} {V : E d → ℝ}
    (hA : IsOpen A) (hV : ContinuousOn V A) {x : E d} (hx : x ∈ A) {r : ℝ} :
    (x,r) ∈ closure {z : E d × ℝ | z.1 ∈ A ∧ V z.1 ≤ z.2} ↔ V x ≤ r := by
  refine ⟨?_, fun h => subset_closure ⟨hx,h⟩⟩
  intro hh
  let F : E d × ℝ → ℝ := fun z => V z.1 - z.2
  have hF : ContinuousAt F (x,r) := ((hV.continuousAt (hA.mem_nhds hx)).comp continuous_fst.continuousAt).sub continuous_snd.continuousAt
  let s : Set (E d × ℝ) := {z | z.1 ∈ A ∧ V z.1 ≤ z.2}
  have : NeBot (𝓝[s] (x,r)) := mem_closure_iff_nhdsWithin_neBot.mp hh
  exact sub_nonpos.mp (isClosed_Iic.mem_of_tendsto hF.continuousWithinAt ((@eventually_mem_nhdsWithin _ _ (x,r) s).mono fun z hz => sub_nonpos.mpr hz.2))

lemma oma_geometry_forward {d : ℕ} {A : Set (E d)} {V : E d → ℝ}
    (hA : IsOpen A) (hV : ContinuousOn V A)
    {μ : Measure (E d)} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (A.indicator (fun y => Real.exp (-V y)) x)))
    (hl : IsLogConcaveLaw μ) : volume (closure A \ A) = 0 ∧
    Convex ℝ (closure {z : E d × ℝ | z.1 ∈ A ∧ V z.1 ≤ z.2}) := by
  classical
  let ρ := A.indicator (fun y => Real.exp (-V y))
  have hρ : Measurable ρ := (Real.continuous_exp.comp_continuousOn hV.neg).measurable_piecewise continuous_const.continuousOn hA.measurableSet
  obtain ⟨_,p,hp,hpn,hpc,hpμ⟩ := hl
  let C : Set (E d) := {x | 0 < p x}
  have hC : Convex ℝ C := hpc.1
  have hρnn (x : E d) : 0 ≤ ρ x := indicator_nonneg (fun y _ => (Real.exp_pos _).le) x
  have hρint : (∫⁻ x, ENNReal.ofReal (ρ x) ∂volume) ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hμ, measure_univ]
    simp
  have hae : ∀ᵐ x ∂(volume : Measure (E d)), ρ x = p x := by
    filter_upwards [(withDensity_eq_iff hρ.ennreal_ofReal.aemeasurable hp.ennreal_ofReal.aemeasurable hρint).mp (hμ.symm.trans hpμ)] with x hx
    simpa only [ENNReal.toReal_ofReal (hρnn x), ENNReal.toReal_ofReal (hpn x)] using congrArg ENNReal.toReal hx
  have hab (x : E d) : 0 < ρ x ↔ x ∈ A := by
    by_cases hx : x ∈ A <;> simp [ρ,hx,Real.exp_pos]
  have haeC : ∀ᵐ x ∂(volume : Measure (E d)), x ∈ A ↔ x ∈ C := by
    filter_upwards [hae] with x hx
    exact (hab x).symm.trans (by rw [hx]; rfl)
  have hAC : A ⊆ closure C := (oma_ae_dense haeC hA).trans (closure_mono (fun _ hx => hx.2.mp hx.1))
  have hnull : volume (frontier C) = 0 := hC.addHaar_frontier volume
  have hcdiff : volume (C \ A) = 0 := by
    apply measure_mono_null _ (ae_iff.mp haeC)
    exact fun x hx hh => hx.2 (hh.mpr hx.1)
  have hAi : A ⊆ interior C := by
    by_cases hE : A.Nonempty
    · have hne : (interior C).Nonempty := by
        by_contra hn
        have hi : interior C = ∅ := not_nonempty_iff_eq_empty.mp hn
        have H : A ⊆ frontier C := by simpa only [frontier,hi,sdiff_empty] using hAC
        exact (hA.measure_pos volume hE).ne' (measure_mono_null H hnull)
      have H := interior_mono hAC
      rwa [hA.interior_eq, hC.interior_closure_eq_interior_of_nonempty_interior hne] at H
    · simp [not_nonempty_iff_eq_empty.mp hE]
  have hib : interior C ⊆ closure A := (oma_ae_dense haeC isOpen_interior).trans
    (closure_mono fun _ hx => hx.2.mpr (interior_subset hx.1))
  refine ⟨?_, ?_⟩
  · apply measure_mono_null _ (measure_union_null hcdiff hnull)
    intro x hx
    have hxc := closure_mono hAC hx.1
    rw [closure_closure] at hxc
    by_cases hi : x ∈ interior C
    · exact Or.inl ⟨interior_subset hi, hx.2⟩
    · exact Or.inr ⟨hxc,hi⟩
  let g : E d → ℝ := fun x => -Real.log (p x)
  have hg : ConvexOn ℝ (interior C) g := hpc.neg.subset interior_subset hC.interior
  have hgc : ContinuousOn g (interior C) := hg.continuousOn isOpen_interior
  have hv_eq : EqOn V g A := by
    intro x hx
    let B : Set (E d) := A ∩ {y | ρ y = p y}
    have hxB : x ∈ closure B := oma_ae_dense hae hA hx
    have : NeBot (𝓝[B] x) := mem_closure_iff_nhdsWithin_neBot.mp hxB
    have hvc := (hV.continuousAt (hA.mem_nhds hx)).continuousWithinAt (s := B)
    have hgc' := (hgc.continuousAt (isOpen_interior.mem_nhds (hAi hx))).continuousWithinAt (s := B)
    apply tendsto_nhds_unique_of_eventuallyEq hvc hgc'
    filter_upwards [@eventually_mem_nhdsWithin _ _ x B] with y hy
    have h : ρ y = p y := hy.2
    rw [show ρ y = Real.exp (-V y) from indicator_of_mem hy.1 _] at h
    simp [g, ← h]
  let P : Set (E d × ℝ) := {z | z.1 ∈ A ∧ V z.1 ≤ z.2}
  let Q : Set (E d × ℝ) := {z | z.1 ∈ interior C ∧ g z.1 ≤ z.2}
  have hQ : Convex ℝ Q := hg.convex_epigraph
  change Convex ℝ (closure P)
  suffices closure P = closure Q by rw [this]; exact hQ.closure
  have hpq : P ⊆ Q := by
    intro z hz
    exact ⟨hAi hz.1, (hv_eq hz.1) ▸ hz.2⟩
  apply le_antisymm (closure_mono hpq)
  apply closure_minimal _ isClosed_closure
  rintro ⟨x,r⟩ ⟨hx,hr⟩
  let k : E d → E d × ℝ := fun y => (y, max r (g y))
  have hkc : ContinuousAt k x := continuous_id.continuousAt.prodMk (continuousAt_const.max (hgc.continuousAt (isOpen_interior.mem_nhds hx)))
  have hk : ∀ y ∈ A, k y ∈ closure P := fun y hy => subset_closure ⟨hy,(hv_eq hy).trans_le (le_max_right _ _)⟩
  have : NeBot (𝓝[A] x) := mem_closure_iff_nhdsWithin_neBot.mp (hib hx)
  have hkx := isClosed_closure.mem_of_tendsto hkc.continuousWithinAt ((@eventually_mem_nhdsWithin _ _ x A).mono hk)
  simpa [k,max_eq_left hr] using hkx

lemma oma_geom_rev {d : ℕ} {A : Set (E d)} {V : E d → ℝ}
    (hA : IsOpen A) (hV : ContinuousOn V A)
    {μ : Measure (E d)} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (A.indicator (fun y => Real.exp (-V y)) x)))
    (hn : volume (closure A \ A) = 0)
    (hv : Convex ℝ (closure {z : E d × ℝ | z.1 ∈ A ∧ V z.1 ≤ z.2})) :
    IsLogConcaveLaw μ := by
  classical
  let P : Set (E d × ℝ) := {z | z.1 ∈ A ∧ V z.1 ≤ z.2}
  let B : Set (E d × ℝ) := closure P
  let C : Set (E d) := Prod.fst '' B
  have hc : Convex ℝ C := hv.linear_image (LinearMap.fst ℝ (E d) ℝ)
  have ha : A ⊆ C := fun x hx => ⟨(x,V x),subset_closure (show (x,V x) ∈ P from ⟨hx,le_rfl⟩),rfl⟩
  have hca : C ⊆ closure A := by
    rintro x ⟨z,hz,rfl⟩
    exact closure_minimal (show P ⊆ Prod.fst ⁻¹' closure A from fun y hy => subset_closure hy.1)
      (isClosed_closure.preimage continuous_fst) hz
  have hAi : A ⊆ interior C := interior_maximal ha hA
  have he : A.Nonempty := by
    by_contra H
    have heq := not_nonempty_iff_eq_empty.mp H
    have hz : μ univ = 0 := by rw [hμ,heq]; simp
    simp at hz
  obtain ⟨y,hy⟩ := he
  let F : E d → Set ℝ := fun x => {r | (x,r) ∈ B}
  let g : E d → ℝ := fun x => sInf (F x)
  have hg (x) (hx : x ∈ C) : IsLeast (F x) (g x) := by
    have hnF : (F x).Nonempty := by
      rcases hx with ⟨⟨z,r⟩,h,rfl⟩
      exact ⟨r,h⟩
    let k : ℝ → E d := fun a => a • x + (1-a) • y
    have hkc : Continuous k := by dsimp [k]; fun_prop
    have hy' : k 0 ∈ A := by simpa [k] using hy
    have hnb : k ⁻¹' A ∈ 𝓝 (0 : ℝ) := (hA.preimage hkc).mem_nhds hy'
    obtain ⟨a,hak,ha'⟩ := (mem_closure_iff_nhds.mp (show (0 : ℝ) ∈ closure (Ioo 0 1) by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; simp)) _ hnb
    have ha0 : 0 < a := ha'.1
    have ha1 : 0 ≤ 1-a := sub_nonneg.mpr ha'.2.le
    have hb : BddBelow (F x) := by
      refine ⟨(V (k a) - (1-a)*V y)/a,fun r hr => ?_⟩
      have hyB : (y,V y) ∈ B := subset_closure (show (y,V y) ∈ P from ⟨hy,le_rfl⟩)
      have H : (k a,a*r + (1-a)*V y) ∈ B := hv hr hyB ha0.le ha1 (by ring)
      exact (div_le_iff₀ ha0).mpr (by linarith [(oma_epi_local hA hV hak).mp H])
    exact ⟨(isClosed_closure.preimage (continuous_const.prodMk continuous_id)).csInf_mem hnF hb,
      fun _ h => csInf_le hb h⟩
  have hgc : ConvexOn ℝ (interior C) g := by
    refine ⟨hc.interior,fun x hx z hz a b ha hb hab => ?_⟩
    have h1 := (hg x (interior_subset hx)).1
    have h2 := (hg z (interior_subset hz)).1
    exact (hg _ (hc (interior_subset hx) (interior_subset hz) ha hb hab)).2 (hv h1 h2 ha hb hab)
  have hgeq : EqOn g V A := by
    intro x hx
    apply le_antisymm ((hg x (ha hx)).2 ((oma_epi_local hA hV hx).mpr le_rfl))
    exact (oma_epi_local hA hV hx).mp (hg x (ha hx)).1
  let p := (interior C).indicator (fun x => Real.exp (-g x))
  have hp : Measurable p := (Real.continuous_exp.comp_continuousOn (hgc.continuousOn isOpen_interior).neg).measurable_piecewise continuous_const.continuousOn isOpen_interior.measurableSet
  have hpc : {x | 0 < p x} = interior C := by
    ext x; by_cases hx : x ∈ interior C <;> simp [p,hx,Real.exp_pos]
  refine ⟨inferInstance,p,hp,indicator_nonneg (fun _ _ => (Real.exp_pos _).le),?_,?_⟩
  · rw [hpc]
    refine hgc.neg.congr ?_
    intro x hx
    simp [p,hx]
  · rw [hμ]
    apply withDensity_congr_ae
    have H : ∀ᵐ x ∂(volume : Measure (E d)), x ∉ closure A \ A := by
      rw [ae_iff]
      have hE : {x : E d | ¬ (x ∉ closure A \ A)} = closure A \ A := Set.ext (fun _ => not_not)
      rwa [hE]
    filter_upwards [H] with x hx
    by_cases hxA : x ∈ A
    · simp [p,hxA,hAi hxA,hgeq hxA]
    · have hxi : x ∉ interior C := fun h => hx ⟨hca (interior_subset h),hxA⟩
      simp [p,hxi,hxA]

lemma oma_eqepi {d : ℕ} {D : Set (E d)} {F Y : E d → E d} {W : E d → ℝ}
    (hY : ∀ x ∈ D, Y (F x) = x) :
    {z : E d × ℝ | ∃ x ∈ D, z.1 = F x ∧ W x ≤ z.2} = {z | z.1 ∈ F '' D ∧ W (Y z.1) ≤ z.2} := by
  ext z
  constructor
  · rintro ⟨x,hx,he,hl⟩
    exact ⟨⟨x,hx,he.symm⟩,by rw [he,hY x hx]; exact hl⟩
  · rintro ⟨⟨x,hx,he⟩,hl⟩
    exact ⟨x,hx,he.symm,by rwa [← he,hY x hx] at hl⟩

theorem OMA.solution : type_of% @OMA.S_mo_377724.main := by
  classical
  intro d f U μ t X hf hU hc hprob hdensity ht hdom hX
  let D := flowDomain f t
  let v : E d → ℝ := Laplacian.laplacian f
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let w : E d → E d := fun x => -gradient f x
  have hw : ContDiff ℝ 1 w := oma_grad_cd hf
  have hD : D = {x | ∃ γ : ℝ → E d, γ 0 = x ∧ IsIntegralCurveOn γ (fun _ => w) (Icc 0 t)} := rfl
  obtain ⟨hDo,hXc,hi,hAo,Y,hYc,hY⟩ := oma_flow_assemble hw ht hD hX
  let W : E d → ℝ := fun x => U x - ∫ s in 0..t, v (X s x)
  let V : E d → ℝ := fun x => W (Y x)
  have hlc : Continuous v := oma_lap_cont hf
  have hWc : ContinuousOn W D := hU.continuous.continuousOn.sub (oma_int_cont ht hXc hlc)
  have hVc : ContinuousOn V (X t '' D) := hWc.comp hYc (by rintro y ⟨x,hx,rfl⟩; simpa [hY x hx] using hx)
  have hJ (x) (hx : x ∈ D) : ∃ T : E d →L[ℝ] E d, HasFDerivAt (X t) T x ∧
      LinearMap.det T.toLinearMap = Real.exp (V (X t x) - U x) := by
    obtain ⟨T,hT,hT0,hTs⟩ := oma_flow_derivative hw ht hD hX hx
    refine ⟨T t,hT,?_⟩
    have hγ : ContinuousOn (fun s => X s x) (Icc 0 t) := HasDerivWithinAt.continuousOn (hX x hx).2
    have hS (s) (hs : s ∈ Icc 0 t) : HasDerivWithinAt (fun r => LinearMap.det (T r).toLinearMap)
        (-v (X s x) * LinearMap.det (T s).toLinearMap) (Icc 0 t) s := by
      have H := oma_dettime T (fun r => fderiv ℝ w (X r x)) b.toBasis (Icc 0 t) s (hTs s hs)
      rw [oma_trace hf (X s x) b] at H
      exact H
    have H := oma_scalar ht (hlc.comp_continuousOn hγ) hS (by simp [hT0])
    change LinearMap.det (T t).toLinearMap = _ at H
    rw [H]
    congr 1
    simp only [V,hY x hx,W,Function.comp_apply]
    ring
  have hFc : ContinuousOn (X t) D := hXc.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,ht,le_rfl⟩)
  obtain ⟨hP,hden⟩ := oma_push hDo hFc hi hAo hdensity hdom hJ
  letI := hP
  change IsLogConcaveLaw (Measure.map (X t) μ) ↔ volume (closure (X t '' D) \ (X t '' D)) = 0 ∧
    Convex ℝ (closure {z : E d × ℝ | ∃ x ∈ D, z.1 = X t x ∧ W x ≤ z.2})
  rw [oma_eqepi (W := W) hY]
  exact ⟨oma_geometry_forward hAo hVc hden, fun h => oma_geom_rev hAo hVc hden h.1 h.2⟩
