import OMAStatements.S_mo_286153

open OMA.S_mo_286153 Set Filter Metric Polynomial
open scoped Topology BigOperators NNReal Classical

instance omaCoe : CoeFun Entire (fun _ => ℂ → ℂ) := ⟨Subtype.val⟩

noncomputable def oma_at (a : ℂ) : Entire →+* ℂ where
  toFun f := f a
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma oma_sum {ι : Type*} (s : Finset ι) (f : ι → Entire) (z : ℂ) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := map_sum (oma_at z) f s

lemma oma_approx (F : ℂ → ℂ) (r R : ℝ≥0) (hr : r < R)
    (hF : DifferentiableOn ℂ F (closedBall 0 R)) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Entire, ∀ z ∈ ball (0 : ℂ) r, ‖F z - p z‖ ≤ ε := by
  have h := (hF.hasFPowerSeriesOnBall (lt_of_le_of_lt zero_le hr)).tendstoUniformlyOn
    (r' := r) (by exact_mod_cast hr)
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformlyOn_iff.mp h) ε hε).exists
  refine ⟨⟨(cauchyPowerSeries F 0 R).partialSum n, ?_⟩, ?_⟩
  · intro z
    change AnalyticAt ℂ (fun w : ℂ => ∑ i ∈ Finset.range n,
      (cauchyPowerSeries F 0 R i) (fun _ => w)) z
    apply Finset.analyticAt_fun_sum
    intro i hi
    let c := (cauchyPowerSeries F 0 R i) (fun _ => (1 : ℂ))
    have he : (fun w : ℂ => (cauchyPowerSeries F 0 R i) (fun _ => w)) =
        (fun w : ℂ => w ^ i * c) := by
      funext w
      simpa [c, Finset.prod_const] using
        (cauchyPowerSeries F 0 R i).map_smul_univ (fun _ => w) (fun _ => (1 : ℂ))
    rw [he]
    fun_prop
  · intro z hz
    simpa [Complex.dist_eq, dist_comm] using (hn z hz).le

lemma oma_tsum_analytic {ι : Type*} (F : ι → ℂ → ℂ) (u : ι → ℝ) (hU : Summable u)
    (s : Set ℂ) (hs : IsOpen s) (hF : ∀ i, DifferentiableOn ℂ (F i) s)
    (hB : ∀ᶠ i in cofinite, ∀ z ∈ s, ‖F i z‖ ≤ u i) :
    DifferentiableOn ℂ (fun z => ∑' i, F i z) s := by
  have h := tendstoUniformlyOn_tsum_of_cofinite_eventually hU hB
  apply h.tendstoLocallyUniformlyOn.differentiableOn _ hs
  exact Eventually.of_forall fun t => DifferentiableOn.fun_sum fun i _ => hF i

lemma oma_punct {U : Set ℂ} (hU : U ∈ Filter.codiscrete ℂ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, w ∈ U := by
  change U ∈ 𝓝[≠] z
  unfold Filter.codiscrete Filter.codiscreteWithin at hU
  rw [Filter.mem_iSup] at hU
  have hh : (Set.univ : Set ℂ) \ {z} = {z}ᶜ := by ext w; simp [Set.mem_sdiff]
  simpa only [Filter.mem_iSup, mem_univ, true_implies, hh] using hU z

lemma oma_zeroes (g : Entire) (hg : g ≠ 0) : {z : ℂ | g z ≠ 0} ∈ Filter.codiscrete ℂ := by
  have hx : ∃ x : ℂ, g x ≠ 0 := by
    by_contra! h
    apply hg
    exact Subtype.ext (funext h)
  obtain ⟨x,hx⟩ := hx
  exact AnalyticOnNhd.preimage_zero_mem_codiscrete (fun z _ => g.property z) hx

lemma oma_ord_ne_top (g : Entire) (hg : g ≠ 0) (z : ℂ) : analyticOrderAt (g : ℂ → ℂ) z ≠ ⊤ := by
  intro H
  have h := oma_punct (oma_zeroes g hg) z
  have hz := (analyticOrderAt_eq_top.mp H).filter_mono (nhdsWithin_le_nhds (s := ({z} : Set ℂ)ᶜ))
  obtain ⟨w,hw,hw'⟩ := (h.and hz).exists
  exact hw hw'

lemma oma_extend {U : Set ℂ} (hU : U ∈ Filter.codiscrete ℂ) (F : ℂ → ℂ)
    (q : ℂ → ℂ → ℂ) (hq : ∀ z, AnalyticAt ℂ (q z) z)
    (he : ∀ z, q z =ᶠ[𝓝[≠] z] F) (hF : ∀ z ∈ U, q z z = F z) :
    ∃ G : Entire, ∀ z, G =ᶠ[𝓝 z] q z := by
  let G : ℂ → ℂ := fun z => if z ∈ U then F z else q z z
  have heq (z : ℂ) : G =ᶠ[𝓝 z] q z := by
    apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
    · filter_upwards [oma_punct hU z, he z] with w hw hw'
      simp [G, hw, hw']
    · by_cases h : z ∈ U <;> simp [G, h, hF]
  exact ⟨⟨G, fun z => (hq z).congr (heq z).symm⟩, heq⟩

lemma oma_taylor {g : ℂ → ℂ} {a : ℂ} (h : AnalyticAt ℂ g a) (n : ℕ) :
    ∃ p : Entire, ∃ q : ℂ → ℂ, AnalyticAt ℂ q a ∧
      g =ᶠ[𝓝 a] fun z => p z + (z-a)^n * q z := by
  let F : ℂ → ℂ := fun z => g (a+z)
  have hF : AnalyticAt ℂ F 0 := h.fun_comp_of_eq (by fun_prop) (add_zero a)
  obtain ⟨q,hq,hq'⟩ := hF.exists_eventuallyEq_sum_add_pow_mul n
  let p : ℂ → ℂ := fun z => ∑ i ∈ Finset.range n,
      ((z-a)^i/(i.factorial : ℂ)) * iteratedDeriv i F 0
  have hp (z : ℂ) : AnalyticAt ℂ p z := by
    apply Finset.analyticAt_fun_sum
    intro i hi
    fun_prop
  have hC : ContinuousAt (fun z : ℂ => z-a) a := by fun_prop
  have ht : Tendsto (fun z : ℂ => z-a) (𝓝 a) (𝓝 0) := by
    have H := hC.tendsto
    change Tendsto (fun z : ℂ => z-a) (𝓝 a) (𝓝 (a-a)) at H
    simpa only [sub_self] using H
  refine ⟨⟨p,hp⟩, fun z => q (z-a), hq.fun_comp_of_eq (by fun_prop) (sub_self a), ?_⟩
  filter_upwards [ht.eventually hq'] with z hz
  simpa [F, p, smul_eq_mul] using hz

lemma oma_bucket (x : ℂ) : ‖x‖ < (⌊‖x‖⌋₊ - 2 : ℕ) + 3 := by
  have h := Nat.lt_floor_add_one ‖x‖
  have hn : ⌊‖x‖⌋₊ + 1 ≤ (⌊‖x‖⌋₊ - 2) + 3 := by omega
  exact h.trans_le (by exact_mod_cast hn)

lemma oma_ml (U : Set ℂ) (hU : U ∈ Filter.codiscrete ℂ) (P : ℂ → ℂ → ℂ)
    (hP : ∀ a z, z ≠ a → AnalyticAt ℂ (P a) z) :
    ∃ F : ℂ → ℂ, ∀ a, ∃ q : ℂ → ℂ, AnalyticAt ℂ q a ∧
      F =ᶠ[𝓝 a] (fun z => (if a ∈ U then 0 else P a z) + q z) := by
  let b : ℂ → ℕ := fun x => ⌊‖x‖⌋₊ - 2
  let A : ℕ → Set ℂ := fun n => {x | x ∉ U ∧ b x = n}
  have hA (n : ℕ) : (A n).Finite := by
    refine ((isCompact_closedBall (0 : ℂ) ((n : ℝ) + 3)).finite_sdiff_of_mem_codiscreteWithin
      (Filter.codiscreteWithin_mono (subset_univ _) hU)).subset ?_
    intro x hx
    obtain ⟨hxu,hxb⟩ := (show x ∉ U ∧ b x = n from hx)
    refine ⟨?_, hxu⟩
    have hh := oma_bucket x
    change ‖x‖ < (b x : ℝ) + 3 at hh
    simpa [mem_closedBall, dist_zero_right, hxb] using hh.le
  let s : ℕ → Finset ℂ := fun n => (hA n).toFinset
  have hs (n : ℕ) (x : ℂ) : x ∈ s n ↔ x ∉ U ∧ b x = n := (hA n).mem_toFinset
  have hfar (n : ℕ) (hn : n ≠ 0) (x : ℂ) (hx : x ∈ s n) : (n : ℝ) + 2 ≤ ‖x‖ := by
    have hb := ((hs n x).mp hx).2
    change ⌊‖x‖⌋₊ - 2 = n at hb
    have hn' : n + 2 = ⌊‖x‖⌋₊ := by omega
    exact (by exact_mod_cast hn'.le : (n : ℝ) + 2 ≤ (⌊‖x‖⌋₊ : ℝ)).trans (Nat.floor_le (norm_nonneg x))
  let R : ℕ → ℂ → ℂ := fun n z => ∑ x ∈ s n, P x z
  have hR (n : ℕ) (hn : n ≠ 0) : DifferentiableOn ℂ (R n) (closedBall 0 ((n : ℝ) + 1)) := by
    apply DifferentiableOn.fun_sum
    intro x hx z hz
    apply (hP x z ?_).differentiableAt.differentiableWithinAt
    intro e
    have h := hfar n hn x hx
    subst z
    rw [mem_closedBall, dist_zero_right] at hz
    linarith
  have hex (n : ℕ) : ∃ p : Entire, ∀ z ∈ ball (0 : ℂ) n, ‖R n z - p z‖ ≤ (1 / 2 : ℝ) ^ n := by
    by_cases hn : n = 0
    · subst n
      exact ⟨0, by simp⟩
    · simpa using oma_approx (R n) n ((n : ℝ≥0) + 1) (by simp) (by simpa using hR n hn)
        ((1 / 2 : ℝ) ^ n) (by positivity)
  choose p hp using hex
  let W : ℕ → ℂ → ℂ := fun n z => R n z - p n z
  let F : ℂ → ℂ := fun z => ∑' n, W n z
  refine ⟨F, ?_⟩
  intro a
  let K := b a + 3
  have hKa : a ∈ ball (0 : ℂ) K := by
    simpa [mem_ball, dist_zero_right, K, b] using oma_bucket a
  have hK0 : 0 < K := by dsimp [K]; omega
  let V : ℕ → ℂ → ℂ := fun n => W (n + K)
  let T : ℂ → ℂ := fun z => ∑' n, V n z
  have hVbound (n : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) K) : ‖V n z‖ ≤ (1 / 2 : ℝ) ^ (n + K) :=
    hp _ z (ball_subset_ball (by exact_mod_cast Nat.le_add_left K n) hz)
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + K)) := by
    rw [summable_nat_add_iff]
    exact summable_geometric_of_abs_lt_one (by norm_num)
  have hT : AnalyticAt ℂ T a := by
    apply DifferentiableOn.analyticAt _ (isOpen_ball.mem_nhds hKa)
    apply oma_tsum_analytic V _ hgeom _ isOpen_ball
    · intro n
      apply DifferentiableOn.sub
      · apply (hR (n + K) (by omega)).mono
        apply ball_subset_closedBall.trans (closedBall_subset_closedBall _)
        norm_cast
        omega
      · exact fun z _ => ((p (n + K)).property z).differentiableAt.differentiableWithinAt
    · exact Eventually.of_forall hVbound
  have hsum (z : ℂ) (hz : z ∈ ball (0 : ℂ) K) : F z = (∑ n ∈ Finset.range K, W n z) + T z := by
    have htail : Summable (fun n => V n z) := hgeom.of_norm_bounded fun n => hVbound n z hz
    have htot : Summable (fun n => W n z) := (summable_nat_add_iff K).mp htail
    exact (htot.sum_add_tsum_nat_add K).symm
  let E : ℂ → ℂ := fun z => ∑ n ∈ Finset.range K, ((∑ x ∈ (s n).erase a, P x z) - p n z)
  have hE : AnalyticAt ℂ E a := by
    apply Finset.analyticAt_fun_sum
    intro n hn
    apply AnalyticAt.fun_sub _ ((p n).property a)
    apply Finset.analyticAt_fun_sum
    intro x hx
    exact hP x a (Finset.ne_of_mem_erase hx).symm
  refine ⟨fun z => E z + T z, hE.add hT, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds hKa] with z hz
  rw [hsum z hz]
  have herr (n : ℕ) : W n z = ((∑ x ∈ (s n).erase a, P x z) - p n z) + (if a ∈ s n then P a z else 0) := by
    dsimp [W, R]
    split_ifs with h
    · rw [← Finset.sum_erase_add _ _ h]
      ring
    · rw [Finset.erase_eq_of_notMem h, add_zero]
  simp only [herr, Finset.sum_add_distrib, E, hs]
  by_cases ha : a ∈ U
  · simp [ha]
  · simp [ha, eq_comm (a := b a), Finset.sum_ite_eq', K]
    ring

lemma oma_div_local {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (hne : analyticOrderAt g z ≠ ⊤) (h : analyticOrderAt g z ≤ analyticOrderAt f z) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q z ∧ f =ᶠ[𝓝 z] fun w => g w * q w := by
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp hne
  have hm' : analyticOrderAt g z = (m : ℕ∞) := by aesop
  obtain ⟨v,hv,hv0,he⟩ := (hg.analyticOrderAt_eq_natCast).mp hm'
  have hmle : (m : ℕ∞) ≤ analyticOrderAt f z := by rwa [← hm']
  obtain ⟨u,hu,he'⟩ := (natCast_le_analyticOrderAt hf).mp hmle
  refine ⟨fun w => u w / v w, hu.div hv hv0, ?_⟩
  filter_upwards [he, he', hv.continuousAt.eventually_ne hv0] with w hw hw' hvw
  simp only [hw, hw', smul_eq_mul]
  field_simp

lemma oma_interp (g : Entire) (hg : g ≠ 0) (u : ℂ → ℂ → ℂ) (hu : ∀ a, AnalyticAt ℂ (u a) a) :
    ∃ v : Entire, ∀ a : ℂ, g a = 0 → ∃ q : ℂ → ℂ, AnalyticAt ℂ q a ∧
      v =ᶠ[𝓝 a] fun z => u a z + g z * q z := by
  have hf (a : ℂ) : ∃ (m : ℕ) (r : ℂ → ℂ), AnalyticAt ℂ r a ∧ r a ≠ 0 ∧
      (g : ℂ → ℂ) =ᶠ[𝓝 a] fun z => (z-a)^m * r z := by
    obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp (oma_ord_ne_top g hg a)
    have hm' : analyticOrderAt (g : ℂ → ℂ) a = (m : ℕ∞) := by aesop
    obtain ⟨r,hr,hr0,hre⟩ := ((g.property a).analyticOrderAt_eq_natCast).mp hm'
    refine ⟨m,r,hr,hr0,?_⟩
    filter_upwards [hre] with w hw
    exact hw
  choose m r hr hr0 hre using hf
  have ht (a : ℂ) := oma_taylor ((hu a).fun_div (hr a) (hr0 a)) (m a)
  choose p B hB hBe using ht
  let P : ℂ → ℂ → ℂ := fun a z => p a z / (z-a)^m a
  have hP (a z : ℂ) (hne : z ≠ a) : AnalyticAt ℂ (P a) z :=
    ((p a).property z).fun_div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.mpr hne))
  let U : Set ℂ := {z : ℂ | g z ≠ 0}
  obtain ⟨F, hF⟩ := oma_ml U (oma_zeroes g hg) P hP
  have heF (a : ℂ) : ∃ q : ℂ → ℂ, AnalyticAt ℂ q a ∧
      F =ᶠ[𝓝 a] fun z => (if g a ≠ 0 then 0 else P a z) + q z := by
    obtain ⟨q,hq,he⟩ := hF a
    refine ⟨q,hq,?_⟩
    filter_upwards [he] with z hz
    change F z = @ite ℂ (a ∈ U) (Classical.propDecidable _) 0 (P a z) + q z at hz
    by_cases h : g a ≠ 0
    · have h' : a ∈ U := h
      rw [if_pos h]
      rwa [if_pos h'] at hz
    · have h' : a ∉ U := h
      rw [if_neg h]
      rwa [if_neg h'] at hz
  choose Q hQ hQe using heF
  let v : ℂ → ℂ → ℂ := fun a z => if g a ≠ 0 then g z * Q a z else u a z + g z * (Q a z - B a z)
  have hva (a : ℂ) : AnalyticAt ℂ (v a) a := by
    by_cases h : g a ≠ 0
    · simpa only [v, if_pos h] using (g.property a).fun_mul (hQ a)
    · simpa only [v, if_neg h] using (hu a).fun_add ((g.property a).fun_mul ((hQ a).fun_sub (hB a)))
  have hve (a : ℂ) : v a =ᶠ[𝓝[≠] a] fun z => g z * F z := by
    have he : ∀ᶠ z in 𝓝[≠] a, z ≠ a := self_mem_nhdsWithin
    filter_upwards [he, (hQe a).filter_mono nhdsWithin_le_nhds,
      (hre a).filter_mono nhdsWithin_le_nhds, (hBe a).filter_mono nhdsWithin_le_nhds,
      ((hr a).continuousAt.eventually_ne (hr0 a)).filter_mono nhdsWithin_le_nhds] with z he h1 h2 h3 h4
    change F z = (if g a ≠ 0 then 0 else P a z) + Q a z at h1
    change g z = (z-a)^m a * r a z at h2
    change u a z / r a z = p a z + (z-a)^m a * B a z at h3
    by_cases ha : g a ≠ 0
    · simp [v, ha, h1]
    · simp only [v, if_neg ha, h1, P]
      have h5 : u a z = (p a z + (z-a)^m a * B a z) * r a z := (div_eq_iff h4).mp h3
      rw [h5, h2]
      field_simp [sub_ne_zero.mpr he] <;> ring
  have hvF (a : ℂ) (ha : g a ≠ 0) : v a a = g a * F a := by
    rw [show F a = (if g a ≠ 0 then 0 else P a a) + Q a a from (hQe a).eq_of_nhds]
    simp [v, ha]
  obtain ⟨G, hG⟩ := oma_extend (oma_zeroes g hg) (fun z => g z * F z) v hva hve hvF
  refine ⟨G, fun a ha => ⟨fun z => Q a z - B a z, (hQ a).sub (hB a), ?_⟩⟩
  simpa [v, ha] using hG a

lemma oma_div (g : Entire) (hg : g ≠ 0) (f : Entire) (hf : ∀ a, ∃ q : ℂ → ℂ, AnalyticAt ℂ q a ∧
    (f : ℂ → ℂ) =ᶠ[𝓝 a] fun z => g z * q z) : ∃ Q : Entire, f = g * Q := by
  choose q hq hqe using hf
  let F : ℂ → ℂ := fun z => f z / g z
  have he (a : ℂ) : q a =ᶠ[𝓝[≠] a] F := by
    filter_upwards [oma_punct (oma_zeroes g hg) a, (hqe a).filter_mono nhdsWithin_le_nhds] with z hz hz'
    change f z = g z * q a z at hz'
    exact (eq_div_iff hz).mpr (by rw [hz', mul_comm])
  have hF (a : ℂ) (ha : g a ≠ 0) : q a a = F a := by
    have E : f a = g a * q a a := (hqe a).eq_of_nhds
    exact (eq_div_iff ha).mpr (by rw [E, mul_comm])
  obtain ⟨G, hG⟩ := oma_extend (oma_zeroes g hg) F q hq he hF
  refine ⟨G, Subtype.ext (funext fun a => ?_)⟩
  change f a = g a * G a
  rw [show G a = q a a from (hG a).eq_of_nhds]
  exact (hqe a).eq_of_nhds

lemma oma_combo (g f : Entire) {m : ℕ} (h : Fin m → Entire) (hg : g ≠ 0)
    (H : ∀ a : ℂ, analyticOrderAt (g : ℂ → ℂ) a ≤ analyticOrderAt (f : ℂ → ℂ) a ∨ ∃ i, h i a ≠ 0) :
    f ∈ Ideal.span (insert g (Set.range h)) := by
  have hex (a : ℂ) : ∃ (u : Fin m → ℂ → ℂ) (q : ℂ → ℂ), (∀ i, AnalyticAt ℂ (u i) a) ∧
      AnalyticAt ℂ q a ∧ (f : ℂ → ℂ) =ᶠ[𝓝 a] (fun z => g z * q z + ∑ i, u i z * h i z) := by
    rcases H a with hle | ⟨i,hi⟩
    · obtain ⟨q,hq,hqe⟩ := oma_div_local (f.property a) (g.property a) (oma_ord_ne_top g hg a) hle
      exact ⟨fun _ _ => 0, q, fun _ => analyticAt_const, hq, by simpa using hqe⟩
    · let u : Fin m → ℂ → ℂ := fun j z => if j = i then f z / h i z else 0
      have hu (j : Fin m) : AnalyticAt ℂ (u j) a := by
        by_cases hh : j = i
        · simpa [u, hh] using (f.property a).fun_div ((h i).property a) hi
        · simpa [u, hh] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) a)
      refine ⟨u,0,hu,analyticAt_const,?_⟩
      filter_upwards [((h i).property a).continuousAt.eventually_ne hi] with z hz
      simp [u, ite_mul, Finset.sum_ite_eq', hz]
  choose u q hua hqa heq using hex
  have hv (i : Fin m) := oma_interp g hg (fun a => u a i) (fun a => hua a i)
  choose v hv using hv
  let e : Entire := f - ∑ i, v i * h i
  have he : ∀ a, ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q a ∧ (e : ℂ → ℂ) =ᶠ[𝓝 a] fun z => g z * Q z := by
    intro a
    by_cases ha : g a = 0
    · have ht (i : Fin m) := hv i a ha
      choose B hBa hBe using ht
      let Q : ℂ → ℂ := fun z => q a z - ∑ i, B i z * h i z
      refine ⟨Q, (hqa a).fun_sub (Finset.analyticAt_fun_sum _ fun i _ => (hBa i).mul ((h i).property a)), ?_⟩
      have hAll : ∀ᶠ z in 𝓝 a, ∀ i, v i z = u a i z + g z * B i z := Filter.eventually_all.mpr hBe
      filter_upwards [heq a, hAll] with z hz hBz
      change f z - (∑ i, v i * h i) z = _
      rw [oma_sum, hz]
      simp only [show ∀ i, (v i * h i) z = v i z * h i z from fun _ => rfl, hBz, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum, Q]
      ring
    · refine ⟨fun z => e z / g z, (e.property a).fun_div (g.property a) ha, ?_⟩
      filter_upwards [(g.property a).continuousAt.eventually_ne ha] with z hz
      field_simp
  obtain ⟨Q,hQ⟩ := oma_div g hg e he
  have hf : f = g * Q + ∑ i, v i * h i := sub_eq_iff_eq_add.mp hQ
  rw [hf]
  apply Ideal.add_mem
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (mem_insert _ _))
  · exact Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (mem_insert_of_mem _ (mem_range_self i)))

lemma oma_bounded (f x : Entire) (hx : x ∈ Ideal.span (derivativeTail f 0)) :
    ∃ N : ℕ, ∀ z : ℂ, x z ≠ 0 → analyticOrderAt (f : ℂ → ℂ) z ≤ (N : ℕ∞) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,_,rfl⟩ := hx
    refine ⟨i, fun z hz => le_of_not_gt (fun hh => hz ?_)⟩
    change iteratedDeriv i (f : ℂ → ℂ) z = 0
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (f.property z)).mp _ i (Nat.lt_succ_self i)
    generalize analyticOrderAt (f : ℂ → ℂ) z = a at hh ⊢
    cases a with
    | top => simp
    | coe a => exact_mod_cast (show i + 1 ≤ a from by exact_mod_cast hh)
  | zero => exact ⟨0, fun z hz => (hz rfl).elim⟩
  | add x y _ _ hx hy =>
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    refine ⟨max i j, fun z hz => ?_⟩
    by_cases hxz : x z = 0
    · have hyz : y z ≠ 0 := by
        intro hh
        apply hz
        change x z + y z = 0
        simp [hxz, hh]
      exact (hj z hyz).trans (by exact_mod_cast le_max_right i j)
    · exact (hi z hxz).trans (by exact_mod_cast le_max_left i j)
  | smul a x _ hx =>
    obtain ⟨i,hi⟩ := hx
    exact ⟨i, fun z hz => hi z (fun h => hz (by change a z * x z = 0; simp [h]))⟩

lemma oma_shift (f : Entire) (m n : ℕ) :
    entireDerivative (entireDerivative f m) n = entireDerivative f (m+n) := by
  apply Subtype.ext
  change iteratedDeriv n (iteratedDeriv m (f : ℂ → ℂ)) = iteratedDeriv (m+n) (f : ℂ → ℂ)
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply, add_comm m n]

lemma oma_tail_shift (f : Entire) (n : ℕ) : derivativeTail (entireDerivative f n) 0 = derivativeTail f n := by
  ext x
  constructor
  · rintro ⟨m,_,rfl⟩
    exact ⟨n+m, Nat.le_add_right _ _, (oma_shift f n m).symm⟩
  · rintro ⟨m,hm,rfl⟩
    have hh : n ≤ m := hm
    exact ⟨m-n, Nat.zero_le _, by rw [oma_shift, Nat.add_sub_of_le hh]⟩

lemma oma_tail_ideal (f : Entire) (hn : ∀ n, entireDerivative f n ∈ Ideal.span (derivativeTail f (n+1))) :
    ∀ n m : ℕ, Ideal.span (derivativeTail f n) = Ideal.span (derivativeTail f m) := by
  suffices hs : ∀ n : ℕ, Ideal.span (derivativeTail f 0) = Ideal.span (derivativeTail f n) from
    fun n m => (hs n).symm.trans (hs m)
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ih]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨m,hm,rfl⟩
      have hh : n ≤ m := hm
      rcases eq_or_lt_of_le hh with he | hlt
      · subst m
        exact hn n
      · exact Ideal.subset_span ⟨m,hlt,rfl⟩
    · exact Ideal.span_mono (Set.image_mono (Ici_subset_Ici.mpr (Nat.le_succ n)))

lemma oma_order_deriv_pos (f : Entire) (z : ℂ) (h : f z = 0)
    (hne : analyticOrderAt (entireDerivative f 1 : ℂ → ℂ) z ≠ ⊤) :
    analyticOrderAt (entireDerivative f 1 : ℂ → ℂ) z ≤ analyticOrderAt (f : ℂ → ℂ) z := by
  have hd : (entireDerivative f 1 : ℂ → ℂ) = deriv (f : ℂ → ℂ) := iteratedDeriv_one
  rw [hd] at hne ⊢
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp hne
  have hm' : analyticOrderAt (deriv (f : ℂ → ℂ)) z = (m : ℕ∞) := by aesop
  rw [hm', (analyticOrderAt_deriv_eq_iff (f.property z) h).mpr hm']
  exact le_self_add

lemma oma_top (z : ℂ) : analyticOrderAt (0 : ℂ → ℂ) z = ⊤ :=
  analyticOrderAt_eq_top.mpr (Eventually.of_forall fun _ => rfl)

lemma oma_first (f : Entire) : (Ideal.span (derivativeTail f 0) = ⊤ ↔
    f ≠ 0 ∧ ∃ N : ℕ, ∀ z : ℂ, f z = 0 → analyticOrderAt (f : ℂ → ℂ) z ≤ (N : ℕ∞)) := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := oma_bounded f 1 (by rw [h]; exact Submodule.mem_top)
    have he (z : ℂ) := hN z one_ne_zero
    refine ⟨?_, ⟨N, fun z _ => he z⟩⟩
    intro hf
    have H := he 0
    rw [hf] at H
    change analyticOrderAt (0 : ℂ → ℂ) 0 ≤ _ at H
    rw [oma_top] at H
    exact (not_le_of_gt (WithTop.coe_lt_top N)) H
  · rintro ⟨hn,N,h⟩
    let F : Fin (N+1) → Entire := fun i => entireDerivative f i
    have hg : (1 : Entire) ∈ Ideal.span (insert f (Set.range F)) := by
      apply oma_combo f 1 F hn
      intro z
      by_cases hz : f z = 0
      · obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp (oma_ord_ne_top f hn z)
        have H : analyticOrderAt (f : ℂ → ℂ) z = (m : ℕ∞) := by aesop
        have Hle : m ≤ N := by exact_mod_cast (H ▸ h z hz : (m : ℕ∞) ≤ (N : ℕ∞))
        exact Or.inr ⟨⟨m,by omega⟩, ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (f.property z)).mp H).2⟩
      · left
        rw [(f.property z).analyticOrderAt_eq_zero.mpr hz]
        exact zero_le
    have h1 : (1 : Entire) ∈ Ideal.span (derivativeTail f 0) := by
      apply Ideal.span_mono _ hg
      rintro _ (rfl | ⟨i,rfl⟩)
      · exact ⟨0,by simp,Subtype.ext iteratedDeriv_zero⟩
      · exact ⟨i, Nat.zero_le _, rfl⟩
    apply top_unique
    intro x _
    simpa only [mul_one] using Ideal.mul_mem_left _ x h1

lemma oma_third (f : Entire) : ((∀ n m : ℕ, Ideal.span (derivativeTail f n) = Ideal.span (derivativeTail f m)) ↔
    ∀ n : ℕ, ∃ N : ℕ, ∀ z : ℂ, entireDerivative f n z ≠ 0 → entireDerivative f (n+1) z = 0 →
      analyticOrderAt (entireDerivative f (n+1) : ℂ → ℂ) z ≤ (N : ℕ∞)) := by
  constructor
  · intro H n
    have hm : entireDerivative f n ∈ Ideal.span (derivativeTail (entireDerivative f (n+1)) 0) := by
      rw [oma_tail_shift, ← H n (n+1)]
      exact Ideal.subset_span ⟨n,by simp,rfl⟩
    obtain ⟨N,hN⟩ := oma_bounded _ _ hm
    exact ⟨N,fun z hz _ => hN z hz⟩
  · intro H
    apply oma_tail_ideal
    intro n
    obtain ⟨N,hN⟩ := H n
    let g := entireDerivative f (n+1)
    let u := entireDerivative f n
    by_cases hg : g = 0
    · have hu : u = 0 := by
        apply Subtype.ext
        funext z
        by_contra! hz
        change u z ≠ 0 at hz
        have E := hN z hz (show g z = 0 from by rw [hg]; rfl)
        change analyticOrderAt (g : ℂ → ℂ) z ≤ _ at E
        rw [hg] at E
        change analyticOrderAt (0 : ℂ → ℂ) z ≤ _ at E
        rw [oma_top] at E
        exact (not_le_of_gt (WithTop.coe_lt_top N)) E
      change u ∈ _
      rw [hu]
      exact Submodule.zero_mem _
    · let F : Fin (N+1) → Entire := fun i => entireDerivative g i
      have hh : u ∈ Ideal.span (insert g (Set.range F)) := by
        apply oma_combo g u F hg
        intro z
        by_cases hgz : g z = 0
        · by_cases huz : u z = 0
          · left
            have he : entireDerivative u 1 = g := oma_shift f n 1
            rw [← he]
            exact oma_order_deriv_pos u z huz (he ▸ oma_ord_ne_top g hg z)
          · right
            obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp (oma_ord_ne_top g hg z)
            have E : analyticOrderAt (g : ℂ → ℂ) z = (m : ℕ∞) := by aesop
            have hmle : m ≤ N := by exact_mod_cast (E ▸ hN z huz hgz : (m : ℕ∞) ≤ (N : ℕ∞))
            exact ⟨⟨m,by omega⟩, ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (g.property z)).mp E).2⟩
        · left
          rw [(g.property z).analyticOrderAt_eq_zero.mpr hgz]
          exact zero_le
      rw [← oma_tail_shift f (n+1)]
      apply Ideal.span_mono _ hh
      rintro x (rfl | ⟨i,rfl⟩)
      · exact ⟨0,by simp,Subtype.ext iteratedDeriv_zero⟩
      · exact ⟨i,Nat.zero_le _,rfl⟩

noncomputable def omaD : Module.End ℂ Entire where
  toFun f := entireDerivative f 1
  map_add' f g := by
    apply Subtype.ext
    change iteratedDeriv 1 ((f : ℂ → ℂ) + (g : ℂ → ℂ)) = (iteratedDeriv 1 (f : ℂ → ℂ)) + (iteratedDeriv 1 (g : ℂ → ℂ))
    simp only [iteratedDeriv_one]
    funext z
    exact deriv_add ((f.property z).differentiableAt) ((g.property z).differentiableAt)
  map_smul' c f := by
    apply Subtype.ext
    change iteratedDeriv 1 (c • (f : ℂ → ℂ)) = c • iteratedDeriv 1 (f : ℂ → ℂ)
    simp only [iteratedDeriv_one]
    funext z
    exact deriv_const_smul c ((f.property z).differentiableAt)

lemma omaD_apply (f : Entire) (z : ℂ) : (omaD f) z = deriv (f : ℂ → ℂ) z := by
  change iteratedDeriv 1 (f : ℂ → ℂ) z = _
  rw [iteratedDeriv_one]

lemma oma_pow_D (f : Entire) (n : ℕ) : (omaD ^ n) f = entireDerivative f n := by
  apply Subtype.ext
  have h : Function.Semiconj (fun x : Entire => (x : ℂ → ℂ)) omaD deriv := fun x => funext (omaD_apply x)
  change (((omaD ^ n) f : Entire) : ℂ → ℂ) = iteratedDeriv n (f : ℂ → ℂ)
  rw [Module.End.pow_apply, iteratedDeriv_eq_iterate]
  exact h.iterate_right n f

noncomputable def oma_exp (a : ℂ) : Entire := ⟨fun z => Complex.exp (a*z), fun _ => by fun_prop⟩

noncomputable def oma_poly (p : Polynomial ℂ) : Entire := ⟨fun z => p.eval z, fun z => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [eval_add]; exact hp.fun_add hq
    | monomial n c => simp only [eval_monomial]; fun_prop⟩

lemma oma_exp_diff (f : Entire) (a : ℂ) :
    omaD (f * oma_exp a) = (omaD f + a • f) * oma_exp a := by
  apply Subtype.ext
  funext z
  change (omaD (f * oma_exp a)) z = ((omaD f) z + a * f z) * Complex.exp (a*z)
  rw [omaD_apply, omaD_apply]
  have he : HasDerivAt (fun z : ℂ => Complex.exp (a*z)) (Complex.exp (a*z) * a) z := by
    apply HasDerivAt.cexp
    simpa using (hasDerivAt_id z).const_mul a
  have h := ((f.property z).differentiableAt.hasDerivAt).mul he
  change deriv ((f : ℂ → ℂ) * fun z : ℂ => Complex.exp (a*z)) z = _
  rw [h.deriv]
  ring

lemma oma_twist (a : ℂ) (k : ℕ) (f : Entire) :
    (omaD ^ k) (f * oma_exp (-a)) = ((omaD - a • 1) ^ k) f * oma_exp (-a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, oma_exp_diff]
    simp [sub_eq_add_neg]

lemma oma_exp_kill (a : ℂ) (p : Polynomial ℂ) (k : ℕ) :
    ((omaD - a • 1) ^ k) (oma_poly p * oma_exp a) =
      oma_poly ((Polynomial.derivative^[k]) p) * oma_exp a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply']
    let q := (Polynomial.derivative^[k]) p
    have hq : omaD (oma_poly q) = oma_poly q.derivative := by
      apply Subtype.ext
      funext z
      rw [omaD_apply]
      exact (q.hasDerivAt z).deriv
    change (omaD - a • 1) (oma_poly q * oma_exp a) = oma_poly q.derivative * oma_exp a
    simp only [LinearMap.sub_apply, oma_exp_diff, LinearMap.smul_apply, Module.End.one_apply, hq, add_mul, smul_mul_assoc, add_sub_cancel_right]

lemma oma_poly_of_kill (f : Entire) (k : ℕ) (h : (omaD ^ k) f = 0) : ∃ p : Polynomial ℂ, f = oma_poly p := by
  let c (i : ℕ) : ℂ := (i.factorial : ℂ)⁻¹ * iteratedDeriv i (f : ℂ → ℂ) 0
  let p : Polynomial ℂ := ∑ i ∈ Finset.range k, monomial i (c i)
  have hz (i : ℕ) (hi : k ≤ i) : (omaD ^ i) f = 0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [add_comm k m, pow_add, Module.End.mul_apply, h, map_zero]
  refine ⟨p, Subtype.ext (funext fun z => ?_)⟩
  change f z = p.eval z
  have hsum : (∑' i : ℕ, c i * z ^ i) = f z := by
    simpa [c] using Complex.taylorSeries_eq_of_entire' 0 z (fun x => (f.property x).differentiableAt)
  rw [← hsum, tsum_eq_sum (s := Finset.range k)]
  · simp [p, Polynomial.eval_finsetSum]
  · intro i hi
    have he := congrArg (fun x : Entire => x (0 : ℂ)) (hz i (by simpa using hi))
    rw [oma_pow_D] at he
    change iteratedDeriv i (f : ℂ → ℂ) 0 = 0 at he
    simp [c, he]

lemma oma_exp_of_kill (f : Entire) (a : ℂ) (k : ℕ) (h : ((omaD - a • 1) ^ k) f = 0) :
    ∃ p : Polynomial ℂ, f = oma_poly p * oma_exp a := by
  have h' : (omaD ^ k) (f * oma_exp (-a)) = 0 := by rw [oma_twist, h, zero_mul]
  obtain ⟨p,hp⟩ := oma_poly_of_kill _ _ h'
  refine ⟨p, Subtype.ext (funext fun z => ?_)⟩
  have he := congrArg (fun q : Entire => q z) hp
  change f z * Complex.exp (-a*z) = p.eval z at he
  change f z = p.eval z * Complex.exp (a*z)
  rw [← he, mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]

noncomputable def omaL (f : Entire) : Polynomial ℂ →ₗ[ℂ] Entire :=
  (LinearMap.applyₗ f).comp (Polynomial.aeval omaD).toLinearMap

lemma omaL_apply (f : Entire) (p : Polynomial ℂ) : omaL f p = (Polynomial.aeval omaD p) f := rfl

lemma oma_range (f : Entire) : (omaL f).range = Submodule.span ℂ (derivativeTail f 0) := by
  apply le_antisymm
  · rintro _ ⟨p,rfl⟩
    rw [omaL_apply, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i hi
    rw [LinearMap.smul_apply, oma_pow_D]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,Nat.zero_le i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro x ⟨i,_,rfl⟩
    exact ⟨X^i, by rw [omaL_apply, map_pow, aeval_X, oma_pow_D]⟩

lemma oma_fd (f : Entire) (q : Polynomial ℂ) (hq : q.Monic) (h : omaL f q = 0) :
    FiniteDimensional ℂ (omaL f).range := by
  have he : (omaL f).range = (degreeLT ℂ q.natDegree).map (omaL f) := by
    apply le_antisymm
    · rintro _ ⟨p,rfl⟩
      refine ⟨p %ₘ q, mem_degreeLT.mpr ((degree_modByMonic_lt p hq).trans_le degree_le_natDegree), ?_⟩
      have hk : omaL f (q * (p /ₘ q)) = 0 := by
        rw [omaL_apply, mul_comm q, map_mul, Module.End.mul_apply]
        change (aeval omaD (p /ₘ q)) (omaL f q) = 0
        rw [h, map_zero]
      conv_rhs => rw [← modByMonic_add_div p q]
      rw [map_add, hk, add_zero]
    · rintro _ ⟨p,_,rfl⟩
      exact ⟨p,rfl⟩
  rw [he]
  infer_instance

lemma oma_mapW (f : Entire) (n : ℕ) :
    (Submodule.span ℂ (derivativeTail f n)).map omaD = Submodule.span ℂ (derivativeTail f (n+1)) := by
  rw [Submodule.map_span]
  congr 1
  have e (k : ℕ) : omaD (entireDerivative f k) = entireDerivative f (k+1) := by
    calc
      _ = (omaD ^ (k+1)) f := by rw [pow_succ', Module.End.mul_apply, oma_pow_D]
      _ = _ := oma_pow_D f _
  ext x
  constructor
  · rintro ⟨y,⟨k,hk,rfl⟩,rfl⟩
    exact ⟨k+1, Nat.succ_le_succ hk, (e k).symm⟩
  · rintro ⟨k,hk,rfl⟩
    have hh : n+1 ≤ k := hk
    cases k with
    | zero => omega
    | succ k => exact ⟨_,⟨k,Nat.le_of_succ_le_succ hh,rfl⟩,e k⟩

lemma oma_inW1 (f : Entire) (h : f ∈ Submodule.span ℂ (derivativeTail f 1)) :
    Submodule.span ℂ (derivativeTail f 0) = Submodule.span ℂ (derivativeTail f 1) := by
  apply le_antisymm _ (Submodule.span_mono (Set.image_mono (Ici_subset_Ici.mpr (by omega))))
  apply Submodule.span_le.mpr
  rintro _ ⟨k,hk,rfl⟩
  cases k with
  | zero => exact h
  | succ k => exact Submodule.subset_span ⟨k+1,by simp,rfl⟩

lemma oma_Wall (f : Entire) (h : Submodule.span ℂ (derivativeTail f 0) = Submodule.span ℂ (derivativeTail f 1)) :
    ∀ n m : ℕ, Submodule.span ℂ (derivativeTail f n) = Submodule.span ℂ (derivativeTail f m) := by
  have he : ∀ n : ℕ, Submodule.span ℂ (derivativeTail f 0) = Submodule.span ℂ (derivativeTail f n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact h.trans ((oma_mapW f 0).symm.trans ((congrArg (fun W => W.map omaD) ih).trans (oma_mapW f n)))
  exact fun n m => (he n).symm.trans (he m)

lemma oma_general (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (D : Module.End ℂ Entire) (B : Module.End ℂ M) (L : M →ₗ[ℂ] Entire)
    (hL : ∀ x, L (B x) = D (L x)) (V : Submodule ℂ Entire) (hV : ∀ (g : Entire) (a : ℂ) (k : ℕ),
      a ≠ 0 → ((D - a • 1)^k) g = 0 → g ∈ V) (hsur : Function.Surjective B) : ∀ x, L x ∈ V := by
  have hinj : Function.Injective B := (@LinearMap.injective_iff_surjective ℂ M _ _ _ _ B).mpr hsur
  have hcomp (a : ℂ) (k : ℕ) (x : M) :
      L (((B - a • (1 : Module.End ℂ M))^k) x) = ((D - a • 1)^k) (L x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, hL, ih]
  let E : ℂ → Submodule ℂ M := fun a => B.maxGenEigenspace a
  have Hall : (⨆ a : ℂ, E a) ≤ V.comap L := by
    apply iSup_le
    intro a x hx
    obtain ⟨k,hk⟩ := Module.End.mem_genEigenspace_top.mp (show x ∈ B.maxGenEigenspace a from hx)
    change ((B - a • (1 : Module.End ℂ M))^k) x = 0 at hk
    change L x ∈ V
    by_cases ha : a = 0
    · subst a
      simp only [zero_smul, sub_zero] at hk
      have hpow : Function.Injective (B^k) := by
        rw [Module.End.coe_pow]
        exact hinj.iterate k
      have hx0 : x = 0 := hpow (hk.trans (map_zero _).symm)
      simpa [hx0] using V.zero_mem
    · apply hV _ _ _ ha
      rw [← hcomp, hk, map_zero]
  rw [show (⨆ a : ℂ, E a) = ⊤ from Module.End.iSup_maxGenEigenspace_eq_top B] at Hall
  exact fun x => Hall (show x ∈ (⊤ : Submodule ℂ M) from Submodule.mem_top)

lemma oma_abstract_aux (D : Module.End ℂ Entire) (W V : Submodule ℂ Entire) [FiniteDimensional ℂ W]
    (hW : ∀ g ∈ W, D g ∈ W) (hV : ∀ (g : Entire) (a : ℂ) (k : ℕ),
      a ≠ 0 → ((D - a • 1)^k) g = 0 → g ∈ V) (hsur : Function.Surjective (LinearMap.restrict D hW)) : W ≤ V := by
  intro x hx
  exact oma_general (↥W) D (LinearMap.restrict D hW) W.subtype (fun _ => rfl) V hV hsur ⟨x,hx⟩

lemma oma_forward_abstract (f : Entire)
    (he : Submodule.span ℂ (derivativeTail f 0) = Submodule.span ℂ (derivativeTail f 1))
    (V : Submodule ℂ Entire) (hV : ∀ (g : Entire) (a : ℂ) (k : ℕ),
      a ≠ 0 → ((omaD - a • 1)^k) g = 0 → g ∈ V) : f ∈ V := by
  let W := Submodule.span ℂ (derivativeTail f 0)
  have hrange : (omaL f).range = W := oma_range f
  have hmap : W.map omaD = W := (oma_mapW f 0).trans he.symm
  have hW (g : Entire) (hg : g ∈ W) : omaD g ∈ W := hmap ▸ Submodule.mem_map_of_mem hg
  have hsur : Function.Surjective (LinearMap.restrict omaD hW) := by
    intro ⟨x,hx⟩
    obtain ⟨y,hy,hey⟩ := (hmap.symm ▸ hx : x ∈ W.map omaD)
    exact ⟨⟨y,hy⟩, Subtype.ext hey⟩
  have hf : f ∈ W := Submodule.subset_span ⟨0,by simp,Subtype.ext iteratedDeriv_zero⟩
  obtain ⟨g,hg,hDg⟩ := (hmap.symm ▸ hf : f ∈ W.map omaD)
  obtain ⟨p,hp⟩ := (hrange.symm ▸ hg : g ∈ (omaL f).range)
  have hp' : omaL f (1 - X*p) = 0 := by
    rw [map_sub, sub_eq_zero, omaL_apply f 1, map_one, Module.End.one_apply,
      omaL_apply f (X*p), map_mul, aeval_X, Module.End.mul_apply]
    change f = omaD (omaL f p)
    rw [hp, hDg]
  let q : Polynomial ℂ := 1 - X*p
  have hq : q ≠ 0 := by
    intro hh
    have hv := congrArg (fun q : Polynomial ℂ => q.eval 0) hh
    simp [q] at hv
  have hq' : omaL f (q * C q.leadingCoeff⁻¹) = 0 := by
    rw [omaL_apply, mul_comm q, map_mul, Module.End.mul_apply]
    change (aeval omaD (C q.leadingCoeff⁻¹)) (omaL f q) = 0
    rw [show omaL f q = 0 from hp', map_zero]
  letI : FiniteDimensional ℂ W := hrange ▸ (oma_fd f _ (monic_mul_leadingCoeff_inv hq) hq')
  exact oma_abstract_aux omaD W V hW hV hsur hf

lemma oma_backward_abstract (f : Entire) (p : Polynomial ℂ) (hp : p.coeff 0 ≠ 0)
    (hk : omaL f p = 0) :
    ∀ n m : ℕ, Submodule.span ℂ (derivativeTail f n) = Submodule.span ℂ (derivativeTail f m) := by
  apply oma_Wall f (oma_inW1 f ?_)
  obtain ⟨q,hq⟩ : X ∣ p - C (p.coeff 0) := X_dvd_iff.mpr (by simp)
  have hr : p = C (p.coeff 0) + X*q := by linear_combination hq
  have eq : p.coeff 0 • f + omaD (omaL f q) = 0 := by
    rw [hr, map_add, omaL_apply f (C (p.coeff 0)), aeval_C, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, omaL_apply f (X*q), map_mul, aeval_X, Module.End.mul_apply] at hk
    exact hk
  have hqmem : omaD (omaL f q) ∈ Submodule.span ℂ (derivativeTail f 1) := by
    rw [← oma_mapW f 0, ← oma_range f]
    exact Submodule.mem_map_of_mem ⟨q,rfl⟩
  have hmem := (Submodule.span ℂ (derivativeTail f 1)).smul_mem (-(p.coeff 0)⁻¹) hqmem
  rw [eq_neg_of_add_eq_zero_right eq, smul_neg, neg_smul, smul_smul, inv_mul_cancel₀ hp, neg_neg, one_smul] at hmem
  exact hmem

def omaEP : Submodule ℂ Entire where
  carrier := { f | IsExpPolyWithNonzeroFrequencies (f : ℂ → ℂ) }
  zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun z => by simp⟩
  add_mem' := by
    rintro f g ⟨m,a,p,ha,hf⟩ ⟨n,b,q,hb,hg⟩
    refine ⟨m+n, Fin.addCases a b, Fin.addCases p q, ?_, ?_⟩
    · intro i
      refine Fin.addCases ?_ ?_ i
      · simpa using ha
      · simpa using hb
    · intro z
      change f z + g z = _
      rw [Fin.sum_univ_add, hf z, hg z]
      simp
  smul_mem' := by
    rintro c f ⟨m,a,p,ha,hf⟩
    refine ⟨m,a,fun i => C c * p i,ha,?_⟩
    intro z
    change c * f z = _
    simp [hf z, Finset.mul_sum, mul_assoc]

lemma oma_second (f : Entire) :
    ((∀ n m : ℕ, Submodule.span ℂ (derivativeTail f n) = Submodule.span ℂ (derivativeTail f m)) ↔
      IsExpPolyWithNonzeroFrequencies (f : ℂ → ℂ)) := by
  constructor
  · intro hh
    change f ∈ omaEP
    apply oma_forward_abstract f (hh 0 1) omaEP
    intro g a k ha hg
    obtain ⟨p,rfl⟩ := oma_exp_of_kill g a k hg
    exact ⟨1,fun _ => a,fun _ => p,fun _ => ha,fun z => by simp; rfl⟩
  · rintro ⟨m,a,p,ha,hf⟩
    let F : Fin m → Entire := fun i => oma_poly (p i) * oma_exp (a i)
    let Q : Fin m → Polynomial ℂ := fun i => (X - C (a i))^((p i).natDegree + 1)
    let q : Polynomial ℂ := ∏ i, Q i
    have hq : q.coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      change (Polynomial.evalRingHom 0) (∏ i, Q i) ≠ 0
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => by simp [Q, ha i])
    have hh : f = ∑ i, F i := by
      apply Subtype.ext
      funext z
      rw [oma_sum, hf z]
      rfl
    apply oma_backward_abstract f q hq
    rw [hh, omaL_apply, map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨r,hr⟩ := Finset.dvd_prod_of_mem Q hi
    have hr' : q = r * Q i := hr.trans (mul_comm _ _)
    have hkill : (Polynomial.aeval omaD (Q i)) (F i) = 0 := by
      simp only [Q, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, F, oma_exp_kill]
      rw [Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _)]
      have h : oma_poly 0 = 0 := Subtype.ext (funext fun z => Polynomial.eval_zero)
      rw [h,zero_mul]
    change (Polynomial.aeval omaD q) (F i) = 0
    rw [hr', Polynomial.aeval_mul, Module.End.mul_apply, hkill, map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_286153.main := by
  intro f
  exact ⟨oma_first f, oma_second f, oma_third f⟩