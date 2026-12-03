import OMAStatements.S_mo_290399

open Filter Set Topology

namespace OMA.S_mo_290399

section
variable {p : ℕ} [Fact (Nat.Prime p)] {V : Type*} [AddCommGroup V] [Module (Padic p) V]

lemma latticeConstraints (A : AddSubgroup V)
    (ha : ∀ (a : Padic p), ‖a‖ ≤ 1 → ∀ v ∈ A, a • v ∈ A)
    (f : V →ₗ.[Padic p] Padic p) (hf : ∀ y : f.domain, (y : V) ∈ A → ‖f y‖ ≤ 1)
    (x : V) : ∃ t : Padic p, ∀ (y : f.domain) (r : Padic p), r ≠ 0 →
      (y : V) + r • x ∈ A → ‖f y + r * t‖ ≤ 1 := by
  classical
  let I := {i : f.domain × Padic p // i.2 ≠ 0 ∧ (i.1 : V) + i.2 • x ∈ A}
  let B (i : I) : Set (Padic p) := {t | ‖f i.val.1 + i.val.2 * t‖ ≤ 1}
  by_cases hn : Nonempty I
  · let : Nonempty I := hn
    have hball (i : I) : B i = Metric.closedBall (-f i.val.1 / i.val.2) (1 / ‖i.val.2‖) := by
      ext t
      have he : i.val.2 * (t - (-f i.val.1 / i.val.2)) = f i.val.1 + i.val.2 * t := by
        field_simp [i.property.1]; ring
      have hp : 0 < ‖i.val.2‖ := norm_pos_iff.mpr i.property.1
      change ‖f i.val.1 + i.val.2 * t‖ ≤ 1 ↔ dist t _ ≤ _
      rw [dist_eq_norm, le_div_iff₀ hp, ← he, norm_mul, mul_comm ‖i.val.2‖]
    have hnest (i j : I) (hij : ‖j.val.2‖ ≤ ‖i.val.2‖) : B i ⊆ B j := by
      intro t ht
      let b := j.val.2 / i.val.2
      have hb : b * i.val.2 = j.val.2 := div_mul_cancel₀ _ i.property.1
      have hb' : ‖b‖ ≤ 1 := by
        simpa [b, norm_div, div_le_iff₀ (norm_pos_iff.mpr i.property.1)] using hij
      have hm := A.sub_mem j.property.2 (ha _ hb' _ i.property.2)
      have hz : (↑(j.val.1 - b • i.val.1) : V) ∈ A := by
        simpa only [Submodule.coe_sub, Submodule.coe_smul, smul_add, smul_smul, hb,
          add_sub_add_right_eq_sub] using hm
      have hd := hf _ hz
      change ‖f i.val.1 + i.val.2 * t‖ ≤ 1 at ht
      change ‖f j.val.1 + j.val.2 * t‖ ≤ 1
      have he : f j.val.1 + j.val.2 * t =
          (f j.val.1 - b * f i.val.1) + b * (f i.val.1 + i.val.2 * t) := by
        rw [← hb]
        ring
      rw [f.map_sub, f.map_smul, smul_eq_mul] at hd
      rw [he]
      exact (Padic.nonarchimedean _ _).trans (max_le hd (by
        rw [norm_mul]
        exact mul_le_one₀ hb' (norm_nonneg _) ht))
    have hdir : Directed (· ⊇ ·) B := by
      intro i j
      rcases le_total ‖i.val.2‖ ‖j.val.2‖ with h | h
      · exact ⟨j, hnest j i h, Subset.rfl⟩
      · exact ⟨i, Subset.rfl, hnest i j h⟩
    have hne (i : I) : (B i).Nonempty := by
      rw [hball]
      exact ⟨_, Metric.mem_closedBall_self (by positivity)⟩
    obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed B hdir hne
      (fun i => hball i ▸ isCompact_closedBall _ _) (fun i => hball i ▸ Metric.isClosed_closedBall)
    exact ⟨t, fun y r hr hy => Set.mem_iInter.mp ht (⟨(y, r), hr, hy⟩ : I)⟩
  · exact ⟨0, fun y r hr hy => (hn ⟨⟨(y, r), hr, hy⟩⟩).elim⟩

lemma latticeStep (A : AddSubgroup V)
    (ha : ∀ (a : Padic p), ‖a‖ ≤ 1 → ∀ v ∈ A, a • v ∈ A)
    (f : V →ₗ.[Padic p] Padic p) (hf : ∀ y : f.domain, (y : V) ∈ A → ‖f y‖ ≤ 1)
    (x : V) (hx : x ∉ f.domain) :
    ∃ g, f < g ∧ ∀ y : g.domain, (y : V) ∈ A → ‖g y‖ ≤ 1 := by
  obtain ⟨t, ht⟩ := latticeConstraints A ha f hf x
  refine ⟨f.supSpanSingleton x t hx, lt_iff_le_not_ge.mpr ⟨?_, ?_⟩, ?_⟩
  · refine ⟨by rw [LinearPMap.domain_supSpanSingleton]; exact le_sup_left, ?_⟩
    rintro ⟨y, hy⟩ ⟨z, hz⟩ (he : y = z)
    subst z
    exact (f.supSpanSingleton_apply_mk_of_mem t hx hy).symm
  · intro h
    apply hx (h.1 ?_)
    rw [LinearPMap.domain_supSpanSingleton]
    exact (le_sup_right : Submodule.span (Padic p) {x} ≤ _) (Submodule.mem_span_singleton_self x)
  · rintro ⟨z, hz⟩ hza
    have hz' := hz
    rw [LinearPMap.domain_supSpanSingleton] at hz'
    obtain ⟨y, hy, u, hu, rfl⟩ := Submodule.mem_sup.mp hz'
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [f.supSpanSingleton_apply_mk x t hx y hy r]
    change ‖f ⟨y, hy⟩ + r * t‖ ≤ 1
    by_cases hr : r = 0
    · simpa [hr] using hf ⟨y, hy⟩ (by simpa [hr] using hza)
    · exact ht ⟨y, hy⟩ r hr hza

lemma latticeLinear (A : AddSubgroup V)
    (ha : ∀ (a : Padic p), ‖a‖ ≤ 1 → ∀ v ∈ A, a • v ∈ A)
    (x : V) (hx : x ∉ A) :
    ∃ f : V →ₗ[Padic p] Padic p, f x = 1 ∧ ∀ y ∈ A, ‖f y‖ ≤ 1 := by
  classical
  have hx0 : x ≠ 0 := fun h => hx (h ▸ A.zero_mem)
  let f : V →ₗ.[Padic p] Padic p := LinearPMap.mkSpanSingleton x 1 hx0
  have hxf : x ∈ f.domain := Submodule.mem_span_singleton_self x
  have hfx : f ⟨x, hxf⟩ = 1 := LinearPMap.mkSpanSingleton_apply (Padic p) (Padic p) hx0 1
  let S := {q : V →ₗ.[Padic p] Padic p | ∀ y : q.domain, (y : V) ∈ A → ‖q y‖ ≤ 1}
  have hf : f ∈ S := by
    rintro ⟨y, hy⟩ hyA
    change y ∈ Submodule.span (Padic p) {x} at hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    change (r • x) ∈ A at hyA
    have hnorm : ‖r‖ ≤ 1 := by
      by_contra! h
      have hr : r ≠ 0 := by intro he; simp [he] at h; linarith
      have hi : ‖r⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ h.le
      have hm := ha r⁻¹ hi (r • x) hyA
      rw [smul_smul, inv_mul_cancel₀ hr, one_smul] at hm
      exact hx hm
    change ‖f (r • (⟨x, hxf⟩ : f.domain))‖ ≤ 1
    rwa [f.map_smul, hfx, smul_eq_mul, mul_one]
  have hchain : ∀ c, c ⊆ S → IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hs hc y hy
    let hd := hc.directedOn
    refine ⟨LinearPMap.sSup c hd, ?_, fun z hz => LinearPMap.le_sSup hd hz⟩
    rintro ⟨z, hz⟩ hzA
    obtain ⟨q, hq, hqz⟩ := (LinearPMap.mem_domain_sSup_iff ⟨y, hy⟩ hd).mp hz
    rw [LinearPMap.sSup_apply hd hq ⟨z, hqz⟩]
    exact hs hq ⟨z, hqz⟩ hzA
  obtain ⟨q, hfq, hqs, hq⟩ := zorn_le_nonempty₀ S hchain f hf
  have htop : q.domain = ⊤ := by
    by_contra hn
    obtain ⟨z, -, hz⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hn)
    obtain ⟨g, hg, hgs⟩ := latticeStep A ha q hqs z hz
    exact hg.not_ge (hq hgs hg.le)
  let g : V →ₗ[Padic p] Padic p := q.toFun.comp (LinearMap.id.codRestrict q.domain (fun z => by simp [htop]))
  refine ⟨g, ?_, fun y hy => hqs ⟨y, by simp [htop]⟩ hy⟩
  change q ⟨x, _⟩ = 1
  exact (hfq.2 (x := ⟨x, hxf⟩) (by rfl)).symm.trans hfx

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul (Padic p) V]

lemma latticeContinuous (A : AddSubgroup V) (hA : (A : Set V) ∈ 𝓝 (0 : V))
    (f : V →ₗ[Padic p] Padic p) (hf : ∀ y ∈ A, ‖f y‖ ≤ 1) : Continuous f := by
  apply continuous_of_continuousAt_zero f
  change Tendsto f (𝓝 0) (𝓝 (f 0))
  rw [map_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a, ha, haε⟩ := NormedField.exists_norm_lt (Padic p) hε
  have ha0 := norm_pos_iff.mp ha
  have hc : Tendsto (fun x : V => a⁻¹ • x) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, smul_zero] using (continuous_const_smul (a⁻¹)).continuousAt (x := (0 : V))
  filter_upwards [hc.eventually hA] with y hy
  have hbound := hf (a⁻¹ • y) hy
  have he : a • (a⁻¹ • y) = y := by rw [smul_smul, mul_inv_cancel₀ ha0, one_smul]
  rw [dist_zero_right, ← he, map_smul, smul_eq_mul, norm_mul]
  exact (mul_le_of_le_one_right ha.le hbound).trans_lt haε

lemma separateSubmodule
    (hl : IsPadicLocallyConvex p V) (W : Submodule (Padic p) V) (hW : IsClosed (W : Set V))
    (x : V) (hx : x ∉ W) : ∃ f : StrongDual (Padic p) V, f x = 1 ∧ ∀ w ∈ W, f w = 0 := by
  let U : Set V := (fun y : V => x - y) ⁻¹' (W : Set V)ᶜ
  have hU : U ∈ 𝓝 (0 : V) := (hW.isOpen_compl.preimage (continuous_const.sub continuous_id)).mem_nhds
    (by simpa [U] using hx)
  let : Module (PadicInt p) V := Module.compHom V (algebraMap (PadicInt p) (Padic p))
  obtain ⟨S, hS, hSU⟩ := hl U hU
  let A := W.toAddSubgroup ⊔ S.toAddSubgroup
  have hWA : ∀ w ∈ W, w ∈ A := fun w hw => (le_sup_left : W.toAddSubgroup ≤ A) hw
  have hSA : ∀ s ∈ S, s ∈ A := fun s hs => (le_sup_right : S.toAddSubgroup ≤ A) hs
  have ha : ∀ (a : Padic p), ‖a‖ ≤ 1 → ∀ v ∈ A, a • v ∈ A := by
    intro a ha v hv
    obtain ⟨w, hw, s, hs, rfl⟩ := AddSubgroup.mem_sup.mp hv
    rw [smul_add]
    exact A.add_mem (hWA _ (W.smul_mem a hw)) (hSA _ (S.smul_mem (⟨a, ha⟩ : PadicInt p) hs))
  have hxA : x ∉ A := by
    intro hm
    obtain ⟨w, hw, s, hs, he⟩ := AddSubgroup.mem_sup.mp hm
    exact (hSU hs) (by change x - s ∈ W; rw [← he, add_sub_cancel_right]; exact hw)
  obtain ⟨f, hf, hfA⟩ := latticeLinear A ha x hxA
  refine ⟨⟨f, latticeContinuous A (Filter.mem_of_superset hS hSA) f hfA⟩, hf, ?_⟩
  intro w hw
  change f w = 0
  by_contra hn
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm (Padic p) (1 / ‖f w‖)
  have hle := hfA (a • w) (hWA _ (W.smul_mem a hw))
  rw [map_smul, smul_eq_mul, norm_mul] at hle
  exact (not_lt_of_ge hle) ((div_lt_iff₀ (norm_pos_iff.mpr hn)).mp ha)

end
end OMA.S_mo_290399

open OMA.S_mo_290399

theorem OMA.solution : type_of% @OMA.S_mo_290399.main := by
  intro p hp L V iL iLA iV iVM iT iAG iCS iT2 iLR iLM hdim hl hAction hDual
  classical
  have hV : Nontrivial V := by
    by_contra h
    let : Subsingleton V := not_nontrivial_iff_subsingleton.mp h
    exact hdim (by infer_instance)
  refine ⟨hV, ?_⟩
  intro W hW hi
  by_cases ht : W = ⊤
  · exact Or.inr ht
  have hex : ∃ x : V, x ∉ W := by
    by_contra! hh
    exact ht (eq_top_iff.mpr (fun x _ => hh x))
  obtain ⟨x, hx⟩ := hex
  let ev (w : V) : StrongDual (Padic p) V →L[Padic p] Padic p :=
    { toFun := fun f => f w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_eval_const w }
  let Ann : Submodule (Padic p) (StrongDual (Padic p) V) := ⨅ w : W, (ev w).ker
  have hAnn (f : StrongDual (Padic p) V) : f ∈ Ann ↔ ∀ w ∈ W, f w = 0 := by
    change f ∈ (⨅ w : W, (ev w).ker) ↔ _
    rw [Submodule.mem_iInf]
    exact ⟨fun h w hw => h ⟨w, hw⟩, fun h w => h w w.property⟩
  have hc : IsClosed (Ann : Set (StrongDual (Padic p) V)) := by
    have hEq : (Ann : Set (StrongDual (Padic p) V)) = ⋂ w : W, ((ev w).ker : Set _) := by
      ext f
      rw [Set.mem_iInter]
      exact Submodule.mem_iInf (fun w : W => (ev w).ker)
    rw [hEq]
    exact isClosed_iInter (fun w => (ev w).isClosed_ker)
  have hinv : ∀ l (f : StrongDual (Padic p) V), f ∈ Ann →
      strongDualAction (K := Padic p) hAction l f ∈ Ann := by
    intro l f hf
    rw [hAnn] at hf ⊢
    intro w hw
    change -f ⁅l, w⁆ = 0
    rw [hf _ (hi l w hw), neg_zero]
  rcases hDual.2 Ann hc hinv with hb | ha
  · obtain ⟨f, hf, hfW⟩ := separateSubmodule hl W hW x hx
    have hmem := (hAnn f).2 hfW
    rw [hb, Submodule.mem_bot] at hmem
    simp [hmem] at hf
  · left
    refine le_antisymm ?_ bot_le
    intro w hw
    rw [Submodule.mem_bot]
    by_contra hn
    obtain ⟨f, hf, _⟩ := separateSubmodule hl (⊥ : Submodule (Padic p) V)
      (by simp) w (by simpa using hn)
    have hm : f ∈ Ann := by rw [ha]; exact Submodule.mem_top
    exact one_ne_zero (hf.symm.trans ((hAnn f).1 hm w hw))
