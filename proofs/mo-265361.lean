import OMAStatements.S_mo_265361

open OMA.S_mo_265361 Filter Set
open scoped Topology

abbrev DiscBCF := BoundedContinuousFunction Complex.UnitDisc ℂ

noncomputable def omaExtend (g : DiscBCF) (w : ℂ) : ℂ :=
  if hw : ‖w‖ < 1 then g (Complex.UnitDisc.mk w hw) else 0

theorem omaExtend_coe (g : DiscBCF) (w : Complex.UnitDisc) : omaExtend g w = g w := by
  simp [omaExtend, w.norm_lt_one]

theorem omaHol_iff (g : DiscBCF) : HolomorphicOnUnitDisc (fun w => g w) ↔
    DifferentiableOn ℂ (omaExtend g) (Metric.ball (0 : ℂ) 1) := by
  constructor
  · rintro ⟨F, hF, he⟩
    apply hF.congr
    intro w hw
    let v := Complex.UnitDisc.mk w (by simpa using hw)
    exact (omaExtend_coe g v).trans (he v).symm
  · intro h
    exact ⟨omaExtend g, h, omaExtend_coe g⟩

noncomputable def omaHol : Submodule ℂ DiscBCF where
  carrier := {g | HolomorphicOnUnitDisc (fun w => g w)}
  zero_mem' := ⟨fun _ => 0, differentiableOn_const 0, by simp⟩
  add_mem' := by
    rintro f g ⟨F, hF, eF⟩ ⟨G, hG, eG⟩
    exact ⟨F + G, hF.add hG, fun w => by simp [eF w, eG w]⟩
  smul_mem' := by
    rintro c g ⟨G, hG, eG⟩
    exact ⟨fun w => c • G w, hG.const_smul c, fun w => by simp [eG w]⟩

theorem omaHolClosed : IsClosed (omaHol : Set DiscBCF) := by
  apply IsSeqClosed.isClosed
  intro u g hu hg
  apply (omaHol_iff g).2
  have h := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg
  have hh : TendstoUniformlyOn (fun n => omaExtend (u n)) (omaExtend g) atTop
      (Metric.ball (0 : ℂ) 1) := by
    intro s hs
    filter_upwards [h s hs] with n hn w hw
    let v := Complex.UnitDisc.mk w (by simpa using hw)
    change (omaExtend g (v : ℂ), omaExtend (u n) (v : ℂ)) ∈ s
    simpa only [omaExtend_coe] using hn v
  exact hh.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (omaHol_iff (u n)).1 (hu n)) Metric.isOpen_ball

noncomputable instance : CompleteSpace omaHol := omaHolClosed.completeSpace_coe

theorem omaInterpolate (z : ℕ → Complex.UnitDisc) (hz : IsHInfinityInterpolating z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ), (∀ n, ‖a n‖ ≤ 2) →
      ∃ g : HInfinity, (∀ n, g.val (z n) = a n) ∧ ‖g.val‖ ≤ C * 2 := by
  let T : omaHol →ₗ[ℂ] BoundedContinuousFunction ℕ ℂ :=
    { toFun := fun g => g.val.compContinuous ⟨z, continuous_of_discreteTopology⟩
      map_add' := by intro x y; ext n; rfl
      map_smul' := by intro c x; ext n; rfl }
  have hT (g : omaHol) (n : ℕ) : T g n = g.val (z n) := rfl
  let R := T.mkContinuous 1 (fun g => by
    rw [one_mul]
    apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
    intro n
    rw [hT]
    exact BoundedContinuousFunction.norm_coe_le_norm _ _)
  have hR : Function.Surjective R := by
    intro a
    obtain ⟨g, hg⟩ := hz a a.isBounded_range
    refine ⟨⟨g.val, g.property⟩, ?_⟩
    ext n
    exact hg n
  obtain ⟨C, hC, h⟩ := R.exists_preimage_norm_le hR
  refine ⟨C, hC, fun a ha => ?_⟩
  let b : BoundedContinuousFunction ℕ ℂ :=
    ⟨⟨a, continuous_of_discreteTopology⟩, ⟨4, fun x y => by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [ha x, ha y])⟩⟩
  obtain ⟨g, hg, hb⟩ := h b
  refine ⟨⟨g.val, g.property⟩, fun n => congrArg (fun t : BoundedContinuousFunction ℕ ℂ => t n) hg, hb.trans ?_⟩
  exact mul_le_mul_of_nonneg_left ((BoundedContinuousFunction.norm_le (by norm_num)).2 ha) hC.le

theorem omaBoundary (z : ℕ → Complex.UnitDisc) (hz : IsHInfinityInterpolating z) :
    Tendsto (fun n => ‖(z n : ℂ)‖) atTop (𝓝 1) := by
  classical
  have hb (r : ℝ) (hr : r < 1) : ∀ᶠ n in atTop, r < ‖(z n : ℂ)‖ := by
    by_contra h
    have h' : ∃ᶠ n in atTop, ¬ r < ‖(z n : ℂ)‖ := by
      simpa only [Filter.Frequently, not_not] using h
    obtain ⟨φ, hφ, hmem⟩ := extraction_of_frequently_atTop h'
    have hb (n : ℕ) : (z (φ n) : ℂ) ∈ Metric.closedBall (0 : ℂ) r := by
      simpa using le_of_not_gt (hmem n)
    obtain ⟨w, hw, ψ, hψ, ht⟩ := (isCompact_closedBall (0 : ℂ) r).tendsto_subseq hb
    let v := Complex.UnitDisc.mk w ((by simpa using hw : ‖w‖ ≤ r).trans_lt hr)
    let σ := φ ∘ ψ
    have hs : StrictMono σ := hφ.comp hψ
    have hv : Tendsto (z ∘ σ) atTop (𝓝 v) :=
      Complex.UnitDisc.isEmbedding_coe.tendsto_nhds_iff.mpr ht
    let a : ℕ → ℂ := fun n => if n ∈ range (fun k : ℕ => σ (2*k)) then 0 else 1
    obtain ⟨g, hg⟩ := hz a (isBounded_iff_forall_norm_le.mpr ⟨1, by
      rintro _ ⟨n, rfl⟩
      simp only [a]; split <;> simp⟩)
    have hg' : Tendsto (fun n => g.val (z (σ n))) atTop (𝓝 (g.val v)) :=
      (g.val.continuous.continuousAt (x := v)).tendsto.comp hv
    have even (n : ℕ) : g.val (z (σ (2*n))) = 0 := by
      rw [hg]; exact if_pos ⟨n, rfl⟩
    have odd (n : ℕ) : g.val (z (σ (2*n+1))) = 1 := by
      rw [hg]; apply if_neg
      rintro ⟨k, hk⟩
      have := hs.injective hk
      omega
    have h0 : Tendsto (fun n : ℕ => 2*n) atTop atTop := Filter.tendsto_atTop_atTop.mpr
      (fun m => ⟨m, fun n hn => by omega⟩)
    have h1 : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := Filter.tendsto_atTop_atTop.mpr
      (fun m => ⟨m, fun n hn => by omega⟩)
    have he : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (g.val v)) := by
      simpa only [Function.comp_def, even] using hg'.comp h0
    have ho : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 (g.val v)) := by
      simpa only [Function.comp_def, odd] using hg'.comp h1
    exact zero_ne_one ((tendsto_nhds_unique tendsto_const_nhds he).trans
      (tendsto_nhds_unique tendsto_const_nhds ho).symm)
  apply tendsto_order.2
  exact ⟨hb, fun r hr => Eventually.of_forall fun n => (z n).norm_lt_one.trans hr⟩

noncomputable def omaCoord : DiscBCF :=
  ⟨⟨fun w => (w : ℂ), Complex.UnitDisc.continuous_coe⟩, ⟨2, fun x y => by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [x.norm_lt_one, y.norm_lt_one])⟩⟩

theorem omaTail (z : ℕ → Complex.UnitDisc) (hz : IsHInfinityInterpolating z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ N : ℕ → ℕ, ∃ g : ℕ → HInfinity,
      (∀ k, ‖(g k).val‖ ≤ B) ∧ (∀ k n, (g k).val (z n) = if n < N k then 0 else 1) ∧
      (∀ w, Tendsto (fun k => (g k).val w) atTop (𝓝 0)) := by
  have hb := omaBoundary z hz
  obtain ⟨C, hC, h⟩ := omaInterpolate z hz
  have hN (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, (1/2 : ℝ) < ‖(z n : ℂ)‖ ^ k := by
    apply eventually_atTop.mp
    exact (hb.pow k).eventually (by simpa using (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num)))
  choose N hN using hN
  let a (k n : ℕ) : ℂ := if n < N k then 0 else ((z n : ℂ) ^ k)⁻¹
  have ha (k n : ℕ) : ‖a k n‖ ≤ 2 := by
    by_cases hn : n < N k
    · simp [a, hn]
    · have hp := hN k n (Nat.le_of_not_lt hn)
      dsimp only [a]
      rw [if_neg hn, norm_inv, norm_pow, inv_eq_one_div]
      exact (div_le_iff₀ (by linarith : 0 < ‖(z n : ℂ)‖ ^ k)).2 (by linarith)
  choose g hg hnorm using fun k => h (a k) (ha k)
  let G (k : ℕ) : HInfinity :=
    ⟨omaCoord ^ k * (g k).val, by
      obtain ⟨F, hF, he⟩ := (g k).property
      refine ⟨fun w => w ^ k * F w, (differentiable_id.pow k).differentiableOn.mul hF, ?_⟩
      intro w
      simp [he w, omaCoord]⟩
  have hG (k : ℕ) (w : Complex.UnitDisc) : (G k).val w = (w : ℂ) ^ k * (g k).val w := rfl
  refine ⟨C * 2, by positivity, N, G, ?_, ?_, ?_⟩
  · intro k
    apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro w
    rw [hG, norm_mul, norm_pow]
    have hp : ‖(w : ℂ)‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) w.norm_lt_one.le
    exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans (by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans (hnorm k))
  · intro k n
    rw [hG, hg]
    dsimp only [a]
    split_ifs with hn
    · simp
    · have hp := hN k n (Nat.le_of_not_lt hn)
      apply mul_inv_cancel₀
      intro hzero
      rw [← norm_pow, hzero, norm_zero] at hp
      linarith
  · intro w
    have hlim : Tendsto (fun k : ℕ => ‖(w : ℂ)‖ ^ k * (C * 2)) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (w : ℂ)) w.norm_lt_one).mul_const (C * 2)
    refine squeeze_zero_norm (fun k => ?_) hlim
    rw [hG, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans (hnorm k)) (by positivity)

section
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]

theorem omaFinite {ι : Type*} [Finite ι] (d : ι → StrongDual ℂ A) (l : StrongDual ℂ A)
    (h : ∀ f : A, (∀ i, d i f = 0) → l f = 0) : l ∈ Submodule.span ℂ (range d) := by
  let J : StrongDual ℂ A →ₗ[ℂ] (A →ₗ[ℂ] ℂ) :=
    { toFun := ContinuousLinearMap.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hJ : Function.Injective J := fun x y e => ContinuousLinearMap.ext fun f =>
    congrArg (fun t : A →ₗ[ℂ] ℂ => t f) e
  have hh : (⨅ i, (J (d i)).ker) ≤ (J l).ker := by
    intro f hf
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hf
    exact h f (fun i => hf i)
  have hm : J l ∈ Submodule.span ℂ (range (J ∘ d)) := mem_span_of_iInf_ker_le_ker hh
  rw [Set.range_comp, ← Submodule.map_span] at hm
  obtain ⟨x, hx, e⟩ := hm
  exact hJ e ▸ hx

section
variable [CompleteSpace A]

noncomputable def omaMult (δ : Complex.UnitDisc → StrongDual ℂ A)
    (hi : Function.Injective (fun f : A => fun w => δ w f)) (g : HInfinity)
    (hm : ∀ f : A, ∃ h : A, ∀ w, δ w h = δ w f * g.val w) : A →L[ℂ] A := by
  classical
  choose F hF using hm
  let L : A →ₗ[ℂ] A :=
    { toFun := F
      map_add' := fun x y => hi (funext fun w => by simp [hF, add_mul])
      map_smul' := fun c x => hi (funext fun w => by simp [hF, mul_assoc, smul_eq_mul]) }
  apply ContinuousLinearMap.ofIsClosedGraph (g := L)
  have he : (L.graph : Set (A × A)) = ⋂ w : Complex.UnitDisc,
      {p : A × A | δ w p.2 = δ w p.1 * g.val w} := by
    ext p
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    change p.2 = L p.1 ↔ _
    constructor
    · intro h w
      rw [h]
      exact hF _ _
    · intro h
      exact hi (funext fun w => (h w).trans (hF _ _).symm)
  rw [he]
  exact isClosed_iInter fun w => isClosed_eq (by fun_prop) (by fun_prop)

theorem omaMult_eval (δ : Complex.UnitDisc → StrongDual ℂ A)
    (hi : Function.Injective (fun f : A => fun w => δ w f)) (g : HInfinity)
    (hm : ∀ f : A, ∃ h : A, ∀ w, δ w h = δ w f * g.val w) (f : A) (w : Complex.UnitDisc) :
    δ w (omaMult δ hi g hm f) = δ w f * g.val w :=
  (Classical.choose_spec (hm f)) w

theorem omaMultBound
    (δ : Complex.UnitDisc → StrongDual ℂ A)
    (hi : Function.Injective (fun f : A => fun w => δ w f))
    (hm : ∀ (f : A) (g : HInfinity), ∃ h : A, ∀ w, δ w h = δ w f * g.val w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : HInfinity, ‖omaMult δ hi g (fun f => hm f g)‖ ≤ C * ‖g.val‖ := by
  let M (g : omaHol) := omaMult δ hi ⟨g.val, g.property⟩ (fun f => hm f _)
  have e (g : omaHol) (f : A) (w : Complex.UnitDisc) : δ w (M g f) = δ w f * g.val w := omaMult_eval ..
  let L : omaHol →ₗ[ℂ] (A →L[ℂ] A) :=
    { toFun := M
      map_add' := fun g h => ContinuousLinearMap.ext fun f => hi (funext fun w => by
        change δ w (M (g + h) f) = δ w (M g f + M h f)
        simp [e, mul_add])
      map_smul' := fun c g => ContinuousLinearMap.ext fun f => hi (funext fun w => by
        change δ w (M (c • g) f) = δ w (c • M g f)
        simp [e, smul_eq_mul, mul_left_comm]) }
  have he : (L.graph : Set (omaHol × (A →L[ℂ] A))) = ⋂ f : A, ⋂ w : Complex.UnitDisc,
      {p : omaHol × (A →L[ℂ] A) | δ w (p.2 f) = δ w f * p.1.val w} := by
    ext p
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    change p.2 = M p.1 ↔ _
    constructor
    · intro h f w
      rw [h, e]
    · intro h
      exact ContinuousLinearMap.ext fun f => hi (funext fun w => (h f w).trans (e _ _ _).symm)
  have hc : IsClosed (L.graph : Set (omaHol × (A →L[ℂ] A))) := by
    rw [he]
    refine isClosed_iInter fun f => isClosed_iInter fun w => isClosed_eq ?_ ?_
    · fun_prop
    · exact continuous_const.mul ((BoundedContinuousFunction.evalCLM ℂ w).continuous.comp
        (continuous_subtype_val.comp continuous_fst))
  let T := ContinuousLinearMap.ofIsClosedGraph hc
  exact ⟨‖T‖, norm_nonneg _, fun g => T.le_opNorm ⟨g.val, g.property⟩⟩
end

theorem omaCompZero (δ : Complex.UnitDisc → StrongDual ℂ A)
    (hd : (Submodule.span ℂ (range δ)).topologicalClosure = ⊤)
    (M : ℕ → A →L[ℂ] A) (C : ℝ) (hC : 0 ≤ C) (hM : ∀ k, ‖M k‖ ≤ C)
    (hδ : ∀ w, Tendsto (fun k => (δ w).comp (M k)) atTop (𝓝 0))
    (l : StrongDual ℂ A) : Tendsto (fun k => l.comp (M k)) atTop (𝓝 0) := by
  let S := Submodule.span ℂ (range δ)
  have hspan (p : StrongDual ℂ A) (hp : p ∈ S) :
      Tendsto (fun k => p.comp (M k)) atTop (𝓝 0) := by
    induction hp using Submodule.span_induction with
    | mem x hx => obtain ⟨w, rfl⟩ := hx; exact hδ w
    | zero => simp
    | add x y hx hy hx' hy' => simpa only [ContinuousLinearMap.add_comp, add_zero] using hx'.add hy'
    | smul c x hx hx' =>
      have ht := hx'.const_smul c
      rw [show c • (0 : StrongDual ℂ A) = 0 by ext f; simp] at ht
      simpa only [ContinuousLinearMap.smul_comp] using ht
  have hl : l ∈ closure (S : Set (StrongDual ℂ A)) := by
    change l ∈ S.topologicalClosure
    rw [hd]
    trivial
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.mp hl (ε / (2 * (C + 1))) (by positivity)
  have hdiff : ‖l - p‖ * C < ε / 2 := by
    have hh : ‖l - p‖ < ε / (2 * (C + 1)) := by
      simpa [dist_eq_norm, dist_comm p l] using hdist
    have ht := (lt_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp hh
    nlinarith [norm_nonneg (l - p)]
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hspan p hp) (ε / 2) (by positivity)
  refine ⟨K, fun k hk => ?_⟩
  have hq : ‖p.comp (M k)‖ < ε / 2 := by simpa [dist_zero_right] using hK k hk
  have hb : ‖(l - p).comp (M k)‖ < ε / 2 :=
    ((l - p).opNorm_comp_le (M k)).trans_lt
      ((mul_le_mul_of_nonneg_left (hM k) (norm_nonneg _)).trans_lt hdiff)
  rw [dist_zero_right]
  have eq : l.comp (M k) = (l - p).comp (M k) + p.comp (M k) := by
    rw [ContinuousLinearMap.sub_comp, sub_add_cancel]
  rw [eq]
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem omaFinish (z : ℕ → Complex.UnitDisc) (δ : Complex.UnitDisc → StrongDual ℂ A)
    (M : ℕ → A →L[ℂ] A) (N : ℕ → ℕ)
    (hv : ∀ k n f, δ (z n) (M k f) = δ (z n) f * (if n < N k then 0 else 1))
    (ht : ∀ l : StrongDual ℂ A, Tendsto (fun k => l.comp (M k)) atTop (𝓝 0)) :
      let X : Submodule ℂ A := ⨅ n : ℕ, (δ (z n)).ker
      {l : StrongDual ℂ A | l.domRestrict X = 0} =
        ↑((Submodule.span ℂ (range (fun n : ℕ => δ (z n)))).topologicalClosure) := by
  let X : Submodule ℂ A := ⨅ n : ℕ, (δ (z n)).ker
  let S := Submodule.span ℂ (range (fun n : ℕ => δ (z n)))
  change {l : StrongDual ℂ A | l.domRestrict X = 0} = (S.topologicalClosure : Set (StrongDual ℂ A))
  have hX (f : A) : f ∈ X ↔ ∀ n, δ (z n) f = 0 := by
    simp only [X, Submodule.mem_iInf, LinearMap.mem_ker]
    rfl
  have hAnn (l : StrongDual ℂ A) : l.domRestrict X = 0 ↔ ∀ f ∈ X, l f = 0 := by
    constructor
    · intro h f hf
      exact congrArg (fun q : X →L[ℂ] ℂ => q ⟨f,hf⟩) h
    · intro h
      exact ContinuousLinearMap.ext fun f => h f f.property
  apply le_antisymm
  · intro l hl
    have hl' := (hAnn l).mp hl
    have hm (k : ℕ) : l - l.comp (M k) ∈ S := by
      apply SetLike.le_def.mp (Submodule.span_mono (s := range (fun i : Fin (N k) => δ (z i)))
        (t := range (fun n : ℕ => δ (z n))) (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩))
      apply omaFinite
      intro f hf
      have hx : f - M k f ∈ X := (hX _).2 (fun n => by
        rw [map_sub, hv]
        by_cases hn : n < N k
        · rw [hf ⟨n, hn⟩]; simp
        · simp [hn])
      have h := hl' _ hx
      simpa only [sub_apply, ContinuousLinearMap.comp_apply, map_sub] using h
    have hlim : Tendsto (fun k => l - l.comp (M k)) atTop (𝓝 l) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (ht l)
    exact mem_closure_of_tendsto hlim (Eventually.of_forall hm)
  · have hc : IsClosed {l : StrongDual ℂ A | l.domRestrict X = 0} := by
      have eq : {l : StrongDual ℂ A | l.domRestrict X = 0} = ⋂ f : X,
          {l : StrongDual ℂ A | l f = 0} := by
        ext l
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, hAnn]
        exact ⟨fun h f => h f f.property, fun h f hf => h ⟨f,hf⟩⟩
      rw [eq]
      exact isClosed_iInter fun f => isClosed_eq (by fun_prop) continuous_const
    apply closure_minimal _ hc
    intro l hl
    apply (hAnn l).2
    intro f hf
    induction hl using Submodule.span_induction with
    | mem x hx => obtain ⟨n, rfl⟩ := hx; exact (hX f).1 hf n
    | zero => simp
    | add x y hx hy hx' hy' => simp [hx', hy']
    | smul c x hx hx' => simp [hx']
end

theorem OMA.solution : type_of% @OMA.S_mo_265361.main := by
  intro z hz A _ _ _ δ hi _ hd hm
  obtain ⟨B, hB, N, g, hg, hv, ht⟩ := omaTail z hz
  obtain ⟨C, hC, hnorm⟩ := omaMultBound δ hi hm
  let M (k : ℕ) := omaMult δ hi (g k) (fun f => hm f (g k))
  have he (k : ℕ) (f : A) (w : Complex.UnitDisc) : δ w (M k f) = δ w f * (g k).val w := omaMult_eval ..
  refine omaFinish z δ M N (fun k n f => by rw [he, hv]) ?_
  apply omaCompZero δ hd M (C * B) (mul_nonneg hC hB)
  · intro k
    exact (hnorm (g k)).trans (mul_le_mul_of_nonneg_left (hg k) hC)
  · intro w
    have h (k : ℕ) : (δ w).comp (M k) = (g k).val w • δ w := by
      ext f
      change δ w (M k f) = (g k).val w * δ w f
      rw [he, mul_comm]
    have hlim := (ht w).smul_const (δ w)
    rw [show (0 : ℂ) • δ w = 0 from zero_smul ℂ (δ w)] at hlim
    simpa only [h] using hlim
