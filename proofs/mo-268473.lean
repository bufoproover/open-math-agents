import OMAStatements.S_mo_268473

open Set Filter Metric Function InnerProductSpace
open scoped Topology NNReal ContDiff
open OMA.S_mo_268473

lemma oma268_compact : IsCompact annulus := by
  apply (isCompact_closedBall (0 : Plane) 2).of_isClosed_subset
  · exact isClosed_Icc.preimage (continuous_norm.pow 2)
  · intro x hx
    change ‖x‖ ^ 2 ∈ Icc (1 : ℝ) 2 at hx
    rw [mem_closedBall, dist_zero_right]
    nlinarith [hx.2, norm_nonneg x]

lemma oma268_extension {U : Set Plane} {f : Plane → ℝ} (hU : IsOpen U)
    (hAU : annulus ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ (v : Plane → Plane) (K L : ℝ≥0), EqOn v (gradient f) annulus ∧
      LipschitzWith K v ∧ ∀ x, ‖v x‖ ≤ L := by
  obtain ⟨S, hSc, hAS, hSU⟩ := exists_compact_between oma268_compact hU hAU
  have hAc : IsClosed annulus := oma268_compact.isClosed
  obtain ⟨g, hg, hgd, hgr⟩ := isOpen_interior.exists_contDiff_support_eq (s := interior S) (n := (⊤ : ENat))
  obtain ⟨j, hj, hjd, hjr⟩ := hAc.isOpen_compl.exists_contDiff_support_eq (n := (⊤ : ENat))
  have hn : ∀ x, g x + j x ≠ 0 := by
    intro x
    have hg0 : 0 ≤ g x := (hgr (mem_range_self x)).1
    have hj0 : 0 ≤ j x := (hjr (mem_range_self x)).1
    by_cases hx : x ∈ annulus
    · have hg1 : x ∈ support g := hg.symm ▸ hAS hx
      have hgg : g x ≠ 0 := hg1
      exact ne_of_gt (by linarith [lt_of_le_of_ne hg0 hgg.symm])
    · have hj1 : x ∈ support j := hj.symm ▸ hx
      have hjj : j x ≠ 0 := hj1
      exact ne_of_gt (by linarith [lt_of_le_of_ne hj0 hjj.symm])
  let c : Plane → ℝ := fun x => g x / (g x + j x)
  have hcd : ContDiff ℝ ∞ c := hgd.div (hgd.add hjd) hn
  have hc1 : ∀ x ∈ annulus, c x = 1 := by
    intro x hx
    have hj0 : j x = 0 := by
      by_contra hh
      have : x ∈ support j := hh
      rw [hj] at this
      exact this hx
    have hg0 : g x ≠ 0 := by simpa [hj0] using hn x
    simp [c, hj0, hg0]
  let v : Plane → Plane := fun x => c x • gradient f x
  have hvs : tsupport v ⊆ S := by
    apply closure_minimal _ hSc.isClosed
    intro x hx
    have hxg : x ∈ support g := by
      by_contra hh
      have hh' : g x = 0 := not_not.mp hh
      exact hx (by simp [v, c, hh'])
    rw [hg] at hxg
    exact interior_subset hxg
  have hvc : HasCompactSupport v := hSc.of_isClosed_subset isClosed_closure hvs
  have hxgrad : ContDiffOn ℝ 1 (gradient f) U := by
    have hd : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by
      change (↑(2 : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat)
      exact WithTop.coe_le_coe.mpr le_top)
    let A := (toDual ℝ Plane).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact A.contDiff.comp_contDiffOn hd
  have hvd : ContDiff ℝ 1 v := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact (hcd.of_le (by norm_num : (1 : WithTop ENat) ≤ ∞)).contDiffAt.smul
        (hxgrad.contDiffAt (hU.mem_nhds hx))
    · have hnx : x ∉ tsupport v := fun h => hx (hSU (hvs h))
      apply contDiffAt_const.congr_of_eventuallyEq
      exact notMem_tsupport_iff_eventuallyEq.mp hnx
  obtain ⟨K, hK⟩ := (hvc.fderiv ℝ).exists_bound_of_continuous (hvd.continuous_fderiv one_ne_zero)
  obtain ⟨L, hL⟩ := hvc.exists_bound_of_continuous hvd.continuous
  refine ⟨v, Real.toNNReal K, Real.toNNReal L, ?_, ?_, ?_⟩
  · intro x hx
    simp [v, hc1 x hx]
  · apply lipschitzWith_of_nnnorm_fderiv_le hvd.differentiable_one
    intro x
    exact_mod_cast (hK x).trans (Real.le_coe_toNNReal K)
  · exact fun x => (hL x).trans (Real.le_coe_toNNReal L)

lemma oma268_flow {v : Plane → Plane} {K L : ℝ≥0} (hK : LipschitzWith K v)
    (hL : ∀ x, ‖v x‖ ≤ L) :
    ∃ φ : Plane → ℝ → Plane, (∀ x, φ x 0 = x) ∧
      (∀ x t, HasDerivAt (φ x) (v (φ x t)) t) ∧
      (∀ t ≥ 0, Continuous (fun x => φ x t)) := by
  classical
  have localSol (x : Plane) (n : ℕ) : ∃ γ : ℝ → Plane, γ 0 = x ∧
      ∀ t ∈ Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1), HasDerivAt γ (v (γ t)) t := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    let t₀ : Icc (-(n : ℝ) - 1) ((n : ℝ) + 1) := ⟨0, by constructor <;> linarith⟩
    let R : ℝ≥0 := (n + 1) * L
    have hp : IsPicardLindelof (fun _ => v) t₀ x R 0 L K := by
      refine ⟨fun _ _ => hK.lipschitzOnWith, fun _ _ => continuousOn_const,
        fun _ _ x _ => hL x, ?_⟩
      change (L : ℝ) * max ((n : ℝ) + 1 - 0) (0 - (-(n : ℝ) - 1)) ≤ (R : ℝ) - ((0 : ℝ≥0) : ℝ)
      have h : (0 : ℝ) - (-(n : ℝ) - 1) = (n : ℝ) + 1 := by ring
      simp only [h, sub_zero, max_self, NNReal.coe_zero]
      push_cast [R]
      exact le_of_eq (mul_comm _ _)
    obtain ⟨γ, hγ, hd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨γ, hγ, fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose γ hγ hd using localSol
  have hagree (x : Plane) (n m : ℕ) (t : ℝ)
      (hn : t ∈ Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1))
      (hm : t ∈ Ioo (-(m : ℝ) - 1) ((m : ℝ) + 1)) : γ x n t = γ x m t := by
    let J := Ioo (max (-(n : ℝ) - 1) (-(m : ℝ) - 1)) (min ((n : ℝ) + 1) ((m : ℝ) + 1))
    have hJ : J = Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1) ∩ Ioo (-(m : ℝ) - 1) ((m : ℝ) + 1) := by
      ext z
      simp only [J, mem_Ioo, mem_inter_iff, max_lt_iff, lt_min_iff]
      tauto
    have hmem {z : ℝ} (hz : z ∈ J) :
        z ∈ Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1) ∩ Ioo (-(m : ℝ) - 1) ((m : ℝ) + 1) := hJ ▸ hz
    have h0 : 0 ∈ J := by
      have h1 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h2 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rw [hJ]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hh : EqOn (γ x n) (γ x m) J :=
      ODE_solution_unique_of_mem_Ioo (v := fun _ => v) (s := fun _ => univ)
        (fun _ _ => hK.lipschitzOnWith) h0
        (fun z hz => ⟨hd x n z (hmem hz).1, mem_univ _⟩)
        (fun z hz => ⟨hd x m z (hmem hz).2, mem_univ _⟩) ((hγ x n).trans (hγ x m).symm)
    exact hh (hJ.symm ▸ (show t ∈ _ ∩ _ from ⟨hn, hm⟩))
  have hn (t : ℝ) : ∃ n : ℕ, t ∈ Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt |t|
    exact ⟨n, by constructor <;> linarith [le_abs_self t, neg_abs_le t]⟩
  choose N hN using hn
  let φ (x : Plane) (t : ℝ) := γ x (N t) t
  have h₀ (x : Plane) : φ x 0 = x := hγ x (N 0)
  have hφ (x : Plane) (t : ℝ) : HasDerivAt (φ x) (v (φ x t)) t := by
    have e : γ x (N t) =ᶠ[𝓝 t] φ x := by
      filter_upwards [Ioo_mem_nhds (hN t).1 (hN t).2] with z hz
      exact hagree x _ _ z hz (hN z)
    exact (hd x (N t) t (hN t)).congr_of_eventuallyEq e.symm
  refine ⟨φ, h₀, hφ, fun t ht => ?_⟩
  let B : ℝ≥0 := Real.toNNReal (Real.exp ((K : ℝ) * t))
  apply (show LipschitzWith B (fun x => φ x t) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have H := dist_le_of_trajectories_ODE (v := fun _ => v) (K := K) (a := 0) (b := t)
    (fun _ => hK) (fun _ _ => (hφ x _).continuousAt.continuousWithinAt)
    (fun _ _ => (hφ x _).hasDerivWithinAt)
    (fun _ _ => (hφ y _).continuousAt.continuousWithinAt)
    (fun _ _ => (hφ y _).hasDerivWithinAt)
    (δ := dist x y) (by rw [h₀, h₀]) t ⟨ht, le_rfl⟩
  simpa [B, Real.toNNReal_of_nonneg (Real.exp_pos _).le, mul_comm] using H

lemma oma268_escape {v : Plane → Plane} {K : ℝ≥0} (hK : LipschitzWith K v)
    {φ : Plane → ℝ → Plane} (h₀ : ∀ x, φ x 0 = x)
    (hφ : ∀ x t, HasDerivAt (φ x) (v (φ x t)) t)
    (hcont : ∀ t ≥ 0, Continuous (fun x => φ x t))
    {f : Plane → ℝ} (hfv : EqOn v (gradient f) annulus)
    (hfd : ∀ x ∈ annulus, DifferentiableAt ℝ f x) (hA : IsCompact annulus)
    (hmin : ∀ p ∈ criticalSet f, IsLocalMinOn f annulus p)
    {x : Plane} (hx : v x ≠ 0) : ∃ t ≥ 0, φ x t ∉ annulus := by
  classical
  by_contra! ht
  have uniq {g j : ℝ → Plane} {t₀ : ℝ}
      (hg : ∀ t, HasDerivAt g (v (g t)) t) (hj : ∀ t, HasDerivAt j (v (j t)) t)
      (he : g t₀ = j t₀) : g = j :=
    ODE_solution_unique_univ (v := fun _ => v) (s := fun _ => univ)
      (fun _ => hK.lipschitzOnWith) (fun t => ⟨hg t, mem_univ _⟩)
      (fun t => ⟨hj t, mem_univ _⟩) he
  have shift (y : Plane) (s t : ℝ) : φ (φ y s) t = φ y (t + s) := by
    have h : φ (φ y s) = fun u => φ y (u + s) := by
      apply uniq (t₀ := 0) (hφ _) _ (by rw [h₀, zero_add])
      intro u
      simpa only [one_smul, Function.comp_def, id_eq] using
        (hφ y (u + s)).scomp u ((hasDerivAt_id u).add_const s)
    exact congrFun h t
  have inc (y : Plane) (hy : v y ≠ 0) (hstay : ∀ t ≥ 0, φ y t ∈ annulus) :
      StrictMonoOn (f ∘ φ y) (Ici 0) := by
    have hnz (t : ℝ) : v (φ y t) ≠ 0 := by
      intro he
      have e : φ y = fun _ => φ y t := uniq (t₀ := t) (hφ y)
        (fun u => he ▸ hasDerivAt_const u (φ y t)) rfl
      exact hy (by rw [← h₀ y, congrFun e 0, he])
    have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (f ∘ φ y) (‖v (φ y t)‖ ^ 2) t := by
      have ha := hstay t ht
      have H := (hfd _ ha).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hφ y t)
      simpa only [hfv ha, toDual_apply_apply, real_inner_self_eq_norm_sq] using H
    apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact pow_pos (norm_pos_iff.mpr (hnz t)) _
  let W := φ x '' Ici 0
  have hW : closure W ⊆ annulus := closure_minimal (image_subset_iff.mpr ht) hA.isClosed
  obtain ⟨p, hp, hmax⟩ := (hA.closure_of_subset (image_subset_iff.mpr ht : W ⊆ annulus)).exists_isMaxOn
    ⟨φ x 0, subset_closure (mem_image_of_mem _ (self_mem_Ici : (0 : ℝ) ∈ Ici 0))⟩
    (fun y hy => (hfd _ (hW hy)).continuousAt.continuousWithinAt)
  have inv (t : ℝ) (ht0 : 0 ≤ t) : MapsTo (fun y => φ y t) (closure W) (closure W) := by
    apply MapsTo.closure _ (hcont t ht0)
    rintro _ ⟨s, hs, rfl⟩
    change φ (φ x s) t ∈ W
    rw [shift]
    exact mem_image_of_mem _ (mem_Ici.mpr (add_nonneg ht0 hs))
  have hpv : v p = 0 := by
    by_contra hn
    have h := inc p hn (fun t ht0 => hW (inv t ht0 hp))
      (self_mem_Ici : (0 : ℝ) ∈ Ici 0) (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1)) (by norm_num)
    have hm : f (φ p 1) ≤ f p := hmax (inv 1 (by norm_num) hp)
    exact (not_lt_of_ge hm) (by simpa only [Function.comp_apply, h₀] using h)
  have hpc : p ∈ criticalSet f := ⟨hW hp, (hfv (hW hp)).symm.trans hpv⟩
  have hloc : ∀ᶠ y in 𝓝[W] p, f p ≤ f y := by
    exact (hmin _ hpc).filter_mono (nhdsWithin_mono _ (image_subset_iff.mpr ht))
  have : (𝓝[W] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hp
  obtain ⟨y, hy, hpy⟩ := (hloc.and self_mem_nhdsWithin).exists
  obtain ⟨t, ht0, rfl⟩ := hpy
  have ht1 : t + 1 ∈ Ici 0 := mem_Ici.mpr (by linarith [mem_Ici.mp ht0])
  have hh := inc x hx ht ht0 ht1 (show t < t + 1 by linarith)
  exact (not_lt_of_ge (hmax (subset_closure (mem_image_of_mem (φ x) ht1)))) (hy.trans_lt hh)

lemma oma268_cross {g : ℝ → ℝ} (hg : Continuous g) {A B : ℝ} (hAB : A ≤ B)
    (ha : g A ≤ 1) (hb : 2 ≤ g B) :
    ∃ a b : ℝ, a < b ∧ MapsTo g (Icc a b) (Icc 1 2) ∧ g a = 1 ∧ g b = 2 := by
  have iv (a b r : ℝ) (hab : a ≤ b) (hl : g a ≤ r) (hr : r ≤ g b) :
      ∃ t ∈ Icc a b, g t = r := by
    exact intermediate_value_Icc hab hg.continuousOn ⟨hl, hr⟩
  let S := Icc A B ∩ g ⁻¹' {2}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hg)
  have hs : S.Nonempty := by
    obtain ⟨t, ht, he⟩ := iv A B 2 hAB (by linarith) hb
    exact ⟨t, ht, he⟩
  obtain ⟨b, hbS, hmin⟩ := hS.exists_isMinOn hs continuous_id.continuousOn
  have hb2 : g b = 2 := hbS.2
  have hbAB : b ∈ Icc A B := hbS.1
  let T := Icc A b ∩ g ⁻¹' {1}
  have hT : IsCompact T := isCompact_Icc.inter_right (isClosed_singleton.preimage hg)
  have ht : T.Nonempty := by
    obtain ⟨t, ht, he⟩ := iv A b 1 hbAB.1 ha (by linarith)
    exact ⟨t, ht, he⟩
  obtain ⟨a, haT, hmax⟩ := hT.exists_isMaxOn ht continuous_id.continuousOn
  have ha1 : g a = 1 := haT.2
  have haAb : a ∈ Icc A b := haT.1
  have hab : a < b := lt_of_le_of_ne haAb.2 (fun e => by rw [e, hb2] at ha1; norm_num at ha1)
  refine ⟨a, b, hab, ?_, ha1, hb2⟩
  intro t ht
  refine ⟨?_, ?_⟩
  · by_contra! hn
    have ha' : a < t := lt_of_le_of_ne ht.1 (fun e => by rw [← e, ha1] at hn; exact (lt_irrefl _ hn))
    obtain ⟨s, hs, hsg⟩ := iv t b 1 ht.2 hn.le (by linarith)
    have hst : s ∈ T := ⟨⟨haAb.1.trans (ht.1.trans hs.1), hs.2⟩, hsg⟩
    exact (not_le_of_gt (ha'.trans_le hs.1)) (hmax hst)
  · by_contra! hn
    have hb' : t < b := lt_of_le_of_ne ht.2 (fun e => by rw [e, hb2] at hn; exact (lt_irrefl _ hn))
    obtain ⟨s, hs, hsg⟩ := iv a t 2 ht.1 (by linarith) hn.le
    have hst : s ∈ S := ⟨⟨haAb.1.trans hs.1, hs.2.trans (ht.2.trans hbAB.2)⟩, hsg⟩
    exact (not_le_of_gt (hs.2.trans_lt hb')) (hmin hst)

lemma oma268_path {C : Set Plane} (hC : C.Finite) :
    ∃ p : ℝ → Plane, Continuous p ∧ MapsTo p (Icc 1 2) (annulus \ C) ∧
      ‖p 1‖ ^ 2 = 1 ∧ ‖p 2‖ ^ 2 = 2 := by
  classical
  let proj : Plane → ℝ := fun x => x 0
  have hi : (Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
  obtain ⟨c, hc, hcn⟩ := (hi.sdiff (hC.image proj)).nonempty
  have hc0 : 0 < c := hc.1
  have hc1 : c < 1 := hc.2
  let p : ℝ → Plane := fun t => WithLp.toLp 2 ![c, Real.sqrt (t - c ^ 2)]
  have hp : Continuous p := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact Real.continuous_sqrt.comp (continuous_id.sub continuous_const)
  have hn (t : ℝ) (ht : 1 ≤ t) : ‖p t‖ ^ 2 = t := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change c ^ 2 + (Real.sqrt (t - c ^ 2)) ^ 2 = t
    rw [Real.sq_sqrt (by nlinarith)]
    ring
  refine ⟨p, hp, ?_, hn 1 le_rfl, hn 2 (by norm_num)⟩
  intro t ht
  refine ⟨?_, ?_⟩
  · change ‖p t‖ ^ 2 ∈ Icc (1 : ℝ) 2
    simpa only [hn t ht.1] using ht
  · intro h
    exact hcn ⟨p t, h, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_268473.main := by
  classical
  intro U f hU hAU hf _ hmin hdisc
  obtain ⟨v, K, L, hv, hK, hL⟩ := oma268_extension hU hAU hf
  obtain ⟨φ, h₀, hd, hct⟩ := oma268_flow hK hL
  have hfd : ∀ x ∈ annulus, DifferentiableAt ℝ f x := fun x hx =>
    hf.differentiableOn (by simp) |>.differentiableAt (hU.mem_nhds (hAU hx))
  have hC : criticalSet f = annulus ∩ v ⁻¹' {0} := by
    ext x
    change (x ∈ annulus ∧ gradient f x = 0) ↔ (x ∈ annulus ∧ v x = 0)
    constructor <;> rintro ⟨hx, he⟩ <;> exact ⟨hx, by simpa only [hv hx] using he⟩
  have hfinite : (criticalSet f).Finite := by
    apply IsCompact.finite _ (isDiscrete_iff_discreteTopology.mpr hdisc)
    rw [hC]
    exact oma268_compact.inter_right (isClosed_singleton.preimage hK.continuous)
  obtain ⟨p, hp, hpA, hp1, hp2⟩ := oma268_path hfinite
  let g (x : Plane) (t : ℝ) := ‖φ x t‖ ^ (2 : ℕ)
  have hgc (x : Plane) : Continuous (g x) :=
    (continuous_iff_continuousAt.mpr fun t => (hd x t).continuousAt).norm.pow 2
  have hgc' (t : ℝ) (ht : 0 ≤ t) : Continuous (fun x => g x t) := (hct t ht).norm.pow 2
  by_contra hn
  have no_cross (x : Plane) (s t : ℝ) (hst : s ≤ t) :
      ¬ ((g x s ≤ 1 ∧ 2 ≤ g x t) ∨ (2 ≤ g x s ∧ g x t ≤ 1)) := by
    intro hh
    have construct (a b : ℝ) (hab : a < b) (hmem : MapsTo (φ x) (Icc a b) annulus)
        (he : (g x a = 1 ∧ g x b = 2) ∨ (g x a = 2 ∧ g x b = 1)) : False := by
      apply hn
      refine ⟨a, b, φ x, hab, hmem, ?_, he⟩
      intro u hu
      change HasDerivWithinAt (φ x) (gradient f (φ x u)) (Icc a b) u
      rw [← hv (hmem hu)]
      exact (hd x u).hasDerivWithinAt
    rcases hh with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · obtain ⟨a, b, hab, hm, h1, h2⟩ := oma268_cross (hgc x) hst hs ht
      exact construct a b hab hm (Or.inl ⟨h1, h2⟩)
    · obtain ⟨a, b, hab, hm, h1, h2⟩ := oma268_cross (continuous_const.sub (hgc x)) hst
          (by linarith : 3 - g x s ≤ 1) (by linarith : 2 ≤ 3 - g x t)
      change 3 - g x a = 1 at h1
      change 3 - g x b = 2 at h2
      apply construct a b hab
      · intro u hu
        obtain ⟨hl, hr⟩ := hm hu
        change 1 ≤ 3 - g x u at hl
        change 3 - g x u ≤ 2 at hr
        exact ⟨by change 1 ≤ g x u; linarith, by change g x u ≤ 2; linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
  let D : Set Plane := {x | ∃ t ≥ 0, g x t < 1}
  let E : Set Plane := {x | ∃ t ≥ 0, 2 < g x t}
  have hD : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨t, ht, hx⟩
    exact mem_of_superset ((isOpen_lt (hgc' t ht) continuous_const).mem_nhds hx)
      (fun y hy => ⟨t, ht, hy⟩)
  have hE : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨t, ht, hx⟩
    exact mem_of_superset ((isOpen_lt continuous_const (hgc' t ht)).mem_nhds hx)
      (fun y hy => ⟨t, ht, hy⟩)
  have hDE : Disjoint D E := by
    apply disjoint_left.mpr
    rintro x ⟨s, _, hs⟩ ⟨t, _, ht⟩
    rcases le_total s t with h | h
    · exact no_cross x s t h (Or.inl ⟨hs.le, ht.le⟩)
    · exact no_cross x t s h (Or.inr ⟨ht.le, hs.le⟩)
  have cover : p '' Icc 1 2 ⊆ D ∪ E := by
    rintro x ⟨s, hs, rfl⟩
    have hh : v (p s) ≠ 0 := by
      intro he
      exact (hpA hs).2 (hC.symm ▸ (show p s ∈ _ ∩ _ from ⟨(hpA hs).1, he⟩))
    obtain ⟨t, ht, hx⟩ := oma268_escape hK h₀ hd hct hv hfd oma268_compact hmin hh
    have hne : ¬ (1 ≤ g (p s) t ∧ g (p s) t ≤ 2) := hx
    by_cases hl : g (p s) t < 1
    · exact Or.inl ⟨t, ht, hl⟩
    · exact Or.inr ⟨t, ht, lt_of_not_ge (fun hr => hne ⟨le_of_not_gt hl, hr⟩)⟩
  have h1 : p 1 ∈ p '' Icc 1 2 := mem_image_of_mem p ⟨le_rfl, by norm_num⟩
  have h2 : p 2 ∈ p '' Icc 1 2 := mem_image_of_mem p ⟨by norm_num, le_rfl⟩
  have h1D : p 1 ∈ D := by
    rcases cover h1 with h | ⟨t, ht, he⟩
    · exact h
    · exact False.elim (no_cross (p 1) 0 t ht (Or.inl ⟨by simp [g, h₀, hp1], he.le⟩))
  have h2E : p 2 ∈ E := by
    rcases cover h2 with ⟨t, ht, he⟩ | h
    · exact False.elim (no_cross (p 2) 0 t ht (Or.inr ⟨by simp [g, h₀, hp2], he.le⟩))
    · exact h
  have hpre : IsPreconnected (p '' Icc 1 2) := isPreconnected_Icc.image p hp.continuousOn
  exact disjoint_left.mp hDE (hpre.subset_left_of_subset_union hD hE hDE cover ⟨p 1, h1, h1D⟩ h2) h2E
