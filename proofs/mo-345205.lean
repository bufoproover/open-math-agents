import OMAStatements.S_mo_345205

open Set Filter Topology Metric

namespace OMA

def mo345X : Set (Fin 2 → ℂ) := ({0} : Set (Fin 2 → ℂ))ᶜ

def mo345L (x y : Fin 2 → ℂ) : ℂ :=
  (2 * x 0 - star (y 0)) * (2 * star (y 0) - x 0) + x 1 * star (y 1)

lemma mo345Open : IsOpen mo345X := isClosed_singleton.isOpen_compl

lemma mo345Connected : IsConnected mo345X := by
  apply isConnected_compl_singleton_of_one_lt_rank
  rw [← Module.finrank_eq_rank]
  have h : Module.finrank ℝ (Fin 2 → ℂ) = 4 := by
    norm_num [Module.finrank_pi_fintype, Complex.finrank_real_complex, Fin.sum_univ_two]
  rw [h]
  exact_mod_cast (show (1 : ℕ) < 4 by omega)

lemma mo345Positive (x : Fin 2 → ℂ) (hx : x ∈ mo345X) : 0 < (mo345L x x).re := by
  have h : (mo345L x x).re = (x 0).re ^ 2 + 9 * (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2 := by
    simp [mo345L, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [h]
  by_contra! hn
  have h0r : (x 0).re = 0 := by nlinarith [sq_nonneg (x 0).im, sq_nonneg (x 1).re, sq_nonneg (x 1).im]
  have h0i : (x 0).im = 0 := by nlinarith [sq_nonneg (x 0).re, sq_nonneg (x 1).re, sq_nonneg (x 1).im]
  have h1r : (x 1).re = 0 := by nlinarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im, sq_nonneg (x 1).im]
  have h1i : (x 1).im = 0 := by nlinarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im, sq_nonneg (x 1).re]
  apply hx
  rw [mem_singleton_iff]
  funext i
  fin_cases i
  · exact Complex.ext h0r h0i
  · exact Complex.ext h1r h1i

lemma mo345Star (x y : Fin 2 → ℂ) : mo345L y x = star (mo345L x y) := by
  simp [mo345L, star_add, star_mul, star_sub]
  ring

lemma mo345Diff (y : Fin 2 → ℂ) : Differentiable ℂ (fun x => mo345L x y) := by
  unfold mo345L
  fun_prop

def mo345Pt (z w : ℂ) : Fin 2 → ℂ := ![z, w]

lemma mo345Mem (z w : ℂ) (h : z ≠ 0 ∨ w ≠ 0) : mo345Pt z w ∈ mo345X := by
  change mo345Pt z w ≠ 0
  intro he
  rcases h with h | h
  · exact h (congrFun he 0)
  · exact h (congrFun he 1)

lemma mo345Vert (z : ℂ) : Differentiable ℂ (mo345Pt z) := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i
  · exact differentiable_const z
  · exact differentiable_id

lemma mo345Horiz (w : ℂ) : Differentiable ℂ (fun z => mo345Pt z w) := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i
  · exact differentiable_id
  · exact differentiable_const w

lemma mo345Cont : Continuous (fun p : ℂ × ℂ => mo345Pt p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

lemma mo345Extend (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (f : (Fin 2 → ℂ) → H) (hf : DifferentiableOn ℂ f mo345X) :
    ∃ g : ℂ → H, AnalyticAt ℂ g 0 ∧ ∀ z ∈ ball (0 : ℂ) 1 \ {0}, g z = f (mo345Pt z 0) := by
  let D := ball (0 : ℂ) 1
  let S := sphere (0 : ℂ) 1
  have hK : IsCompact (closedBall (0 : ℂ) 1 ×ˢ S) :=
    IsCompact.prod (isCompact_closedBall _ _) (isCompact_sphere _ _)
  have hMaps : MapsTo (fun p : ℂ × ℂ => mo345Pt p.1 p.2) (closedBall (0 : ℂ) 1 ×ˢ S) mo345X := by
    intro p hp
    apply mo345Mem _ _ (Or.inr ?_)
    intro h
    have hm : p.2 ∈ sphere (0 : ℂ) 1 := hp.2
    simp [h] at hm
  have hc : ContinuousOn (fun p : ℂ × ℂ => ‖f (mo345Pt p.1 p.2)‖) (closedBall (0 : ℂ) 1 ×ˢ S) :=
    (hf.continuousOn.comp mo345Cont.continuousOn hMaps).norm
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn hc).bddAbove
  have hBd : BddAbove (norm ∘ (fun z => f (mo345Pt z 0)) '' (D \ {0})) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hzn : z ≠ 0 := by simpa using hz.2
    have hVert : Differentiable ℂ (fun w => f (mo345Pt z w)) := by
      intro w
      have hm := mo345Mem z w (Or.inl hzn)
      exact ((hf _ hm).differentiableAt (mo345Open.mem_nhds hm)).comp w ((mo345Vert z) w)
    have hFront : ∀ w ∈ frontier D, ‖f (mo345Pt z w)‖ ≤ C := by
      intro w hw
      apply hC
      refine ⟨(z, w), ⟨ball_subset_closedBall hz.1, ?_⟩, rfl⟩
      simpa [D, S, frontier_ball (0 : ℂ) (show (1 : ℝ) ≠ 0 by norm_num)] using hw
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hVert.diffContOnCl hFront (subset_closure (mem_ball_self zero_lt_one))
  have hDiff : DifferentiableOn ℂ (fun z => f (mo345Pt z 0)) (D \ {0}) := by
    intro z hz
    have hzn : z ≠ 0 := by simpa using hz.2
    have hm := mo345Mem z 0 (Or.inl hzn)
    exact (((hf _ hm).differentiableAt (mo345Open.mem_nhds hm)).comp z ((mo345Horiz 0) z)).differentiableWithinAt
  have hN : D ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ zero_lt_one
  let g := Function.update (fun z => f (mo345Pt z 0)) 0
    ((𝓝[≠] (0 : ℂ)).limUnder (fun z => f (mo345Pt z 0)))
  have hg : DifferentiableOn ℂ g D := Complex.differentiableOn_update_limUnder_of_bddAbove hN hDiff hBd
  refine ⟨g, hg.analyticAt hN, ?_⟩
  intro z hz
  have hzn : z ≠ 0 := by simpa using hz.2
  simp [g, Function.update_of_ne hzn]

lemma mo345Impossible (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (f : (Fin 2 → ℂ) → H) (hf : DifferentiableOn ℂ f mo345X)
    (hn : ∀ x ∈ mo345X, f x ≠ 0)
    (hz : ∀ x ∈ mo345X, ∀ y ∈ mo345X, mo345L x y = 0 →
        inner ℂ (f x) (f y) = 0) : False := by
  obtain ⟨g, hg, he⟩ := mo345Extend H f hf
  let F := 𝓝[≠] (0 : ℂ)
  have : F.NeBot := inferInstanceAs (𝓝[≠] (0 : ℂ)).NeBot
  have hle : F ≤ 𝓝 (0 : ℂ) := nhdsWithin_le_nhds
  have hne : ∀ᶠ z in F, z ≠ 0 := by
    change ({0} : Set ℂ)ᶜ ∈ 𝓝[≠] (0 : ℂ)
    exact self_mem_nhdsWithin
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ zero_lt_one
  have hballF : ∀ᶠ z in F, z ∈ ball (0 : ℂ) 1 := hle hball
  have hnot : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0 := by
    intro ht
    obtain ⟨z, hz0, hzb, hzg⟩ := (hne.and (hballF.and (ht.filter_mono hle))).exists
    exact hn _ (mo345Mem _ _ (Or.inl hz0)) ((he z ⟨hzb, by simpa using hz0⟩).symm.trans hzg)
  obtain ⟨m, k, hk, hk0, hfact⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnot
  let A : ℂ → ℂ := fun z => 2 * star z
  have hA : Tendsto A (𝓝 (0 : ℂ)) (𝓝 0) := by
    have hc : Continuous A := by unfold A; fun_prop
    simpa [A] using (hc.continuousAt (x := (0 : ℂ))).tendsto
  have hAF := hA.mono_left hle
  have hrep : ∀ᶠ z in F, f (mo345Pt z 0) = z ^ m • k z := by
    filter_upwards [hne, hballF, hfact.filter_mono hle] with z hz0 hzb hzg
    exact (he z ⟨hzb, by simpa using hz0⟩).symm.trans (by simpa using hzg)
  have hrepA : ∀ᶠ z in F, f (mo345Pt (A z) 0) = (A z) ^ m • k (A z) := by
    filter_upwards [hne, hAF hball, hAF hfact] with z hz0 hzb hzg
    have hzA : A z ≠ 0 := mul_ne_zero (by norm_num) (by simpa using hz0)
    exact (he (A z) ⟨hzb, by simpa using hzA⟩).symm.trans (by simpa using hzg)
  have horth : (fun z => inner ℂ (k z) (k (A z))) =ᶠ[F] (fun _ => (0 : ℂ)) := by
    filter_upwards [hne, hrep, hrepA] with z hz0 hz1 hz2
    have hzA : A z ≠ 0 := mul_ne_zero (by norm_num) (by simpa using hz0)
    have hh := hz (mo345Pt z 0) (mo345Mem z 0 (Or.inl hz0))
      (mo345Pt (A z) 0) (mo345Mem (A z) 0 (Or.inl hzA))
      (by simp [mo345L, mo345Pt, A, star_mul, mul_comm z (2 : ℂ)])
    rw [hz1, hz2, inner_smul_left, inner_smul_right] at hh
    have h1 : (starRingEnd ℂ) (z ^ m) ≠ 0 := by simpa using pow_ne_zero m hz0
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h1)).resolve_left (pow_ne_zero m hzA)
  have hlim : Tendsto (fun z => inner ℂ (k z) (k (A z))) F (𝓝 (inner ℂ (k 0) (k 0))) :=
    (hk.continuousAt.tendsto.mono_left hle).inner (hk.continuousAt.tendsto.comp hAF)
  exact hk0 (inner_self_eq_zero.mp (tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds horth))

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345205.main) := by
  intro h
  obtain ⟨H, hi, hj, hc, f, hf, hn, hz⟩ := h 2 OMA.mo345X OMA.mo345L
    OMA.mo345Open OMA.mo345Connected OMA.mo345Positive
    (fun x _ y _ => OMA.mo345Star x y) (fun y _ => (OMA.mo345Diff y).differentiableOn)
  letI : NormedAddCommGroup H := hi
  letI : InnerProductSpace ℂ H := hj
  letI : CompleteSpace H := hc
  exact OMA.mo345Impossible H f hf hn (fun x hx y hy => (hz x hx y hy).mpr)
