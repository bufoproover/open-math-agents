import OMAStatements.S_mo_410413

open Set Filter MeasureTheory OMA.S_mo_410413
open scoped Topology
namespace OMA
lemma pos_event {x : ℝ} (hx : 0 < x) : ∀ᶠ y : ℝ in 𝓝 x, 0 < y := isOpen_Ioi.mem_nhds hx
lemma pos_cont {f : ℝ → ℝ} (h : ContinuousOn f (Ioi 0)) {x : ℝ} (hx : 0 < x) : ContinuousAt f x :=
  (h x hx).continuousAt (pos_event hx)
lemma pos_continuous {f : ℝ → ℝ} (h : ∀ x : ℝ, 0 < x → ContinuousAt f x) : ContinuousOn f (Ioi 0) :=
  fun x hx => (h x hx).continuousWithinAt
lemma pos_interval {a b : ℝ} (ha : 0 < a) : Icc a b ⊆ Ioi 0 := fun _ hx => ha.trans_le hx.1

lemma oma_between {F : ℝ → ℝ} {a b y : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b)) (hy : min (F a) (F b) ≤ y ∧ y ≤ max (F a) (F b)) :
    ∃ c ∈ Icc a b, F c = y := by
  rcases le_total (F a) (F b) with h | h
  · exact intermediate_value_Icc hab hc (by simpa [min_eq_left h,max_eq_right h] using hy)
  · exact intermediate_value_Icc' hab hc (by simpa [min_eq_right h,max_eq_left h] using hy)

lemma oma_fibers {B : ℝ → ℝ} (hd : ∀ x ∈ Ioi 0, DifferentiableAt ℝ B x)
    (hm : StrictMonoOn (deriv B) (Ioi 0)) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h₁ : B a = B b) (h₂ : B b = B c) : False := by
  have h {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) (h₁ : B x = B y) (h₂ : B y = B z) : False := by
    have R {p q : ℝ} (hp : 0 < p) (hpq : p < q) (he : B p = B q) : ∃ t ∈ Ioo p q, deriv B t = 0 := by
      obtain ⟨t,ht,ht'⟩ := exists_deriv_eq_slope B hpq
        (fun x hx => (hd x (hp.trans_le hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (hp.trans hx.1)).differentiableWithinAt)
      exact ⟨t,ht,by simpa [he] using ht'⟩
    obtain ⟨p,hp,hp'⟩ := R hx hxy h₁
    obtain ⟨q,hq,hq'⟩ := R (hx.trans hxy) hyz h₂
    have := hm (hx.trans hp.1) (hx.trans (hxy.trans hq.1)) (hp.2.trans hq.1)
    linarith
  rcases lt_or_gt_of_ne hab with hab | hab <;> rcases lt_or_gt_of_ne hac with hac | hac <;>
    rcases lt_or_gt_of_ne hbc with hbc | hbc
  all_goals first | exact h ha hab hbc h₁ h₂ | exact h ha hac hbc (h₁.trans h₂) h₂.symm |
    exact h hb hab hac h₁.symm (h₁.trans h₂) | exact h hb hbc hac h₂ (h₁.trans h₂).symm |
    exact h hc hac hab (h₁.trans h₂).symm h₁ | exact h hc hbc hab h₂.symm h₁.symm

lemma oma_finite {s : Set ℝ} (h : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c → False) : s.Finite := by
  classical
  by_cases h₂ : ∃ a ∈ s, ∃ b ∈ s, a ≠ b
  · obtain ⟨a,ha,b,hb,hab⟩ := h₂
    refine (finite_singleton b |>.insert a).subset ?_
    intro x hx
    by_cases xa : x = a
    · simp [xa]
    by_cases xb : x = b
    · simp [xb]
    exact (h a ha b hb x hx hab (Ne.symm xa) (Ne.symm xb)).elim
  · apply Set.Subsingleton.finite
    intro a ha b hb
    by_contra hab
    exact h₂ ⟨a,ha,b,hb,hab⟩

lemma oma_slope_local {F : ℝ → ℝ} {a p : ℝ} (h : HasDerivAt F p a) (hp : p ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ x, |x-a| < d → x ≠ a → 0 < p * ((F x - F a) / (x - a)) := by
  have hT := h.tendsto_slope.const_mul p
  have he := hT.eventually (isOpen_Ioi.mem_nhds (show p*p ∈ Ioi (0:ℝ) from mul_self_pos.mpr hp))
  have he' : ∀ᶠ x in 𝓝[≠] a, 0 < p * ((F x - F a) / (x - a)) := by
    simpa [slope_def_field] using he
  rw [eventually_nhdsWithin_iff] at he'
  obtain ⟨d,hd,H⟩ := Metric.eventually_nhds_iff.mp he'
  exact ⟨d,hd,fun x hx hxa => H (by simpa [Real.dist_eq] using hx) hxa⟩

lemma oma_preimage_near {F : ℝ → ℝ} {S : Set ℝ} {a p : ℝ} (hd : HasDerivAt F p a)
    (hn : p ≠ 0) (hS : S ∈ 𝓝 a) (hF : ContinuousOn F S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 (F a), ∃ x ∈ S, dist x a < ε ∧ F x = y := by
  obtain ⟨d,hd₀,hd'⟩ := oma_slope_local hd hn
  obtain ⟨b,hb₀,hb'⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨r,hr₀,hr'⟩ := exists_between (show 0 < min (min d b) ε by positivity)
  have hrd := hr'.trans_le ((min_le_left ..).trans (min_le_left ..))
  have hrb := hr'.trans_le ((min_le_left ..).trans (min_le_right ..))
  have hre := hr'.trans_le (min_le_right (min d b) ε)
  have hs (x : ℝ) (hx : x ∈ Icc (a-r) (a+r)) : dist x a ≤ r := by
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [hx.1,hx.2]
  have hh : Icc (a-r) (a+r) ⊆ S := fun x hx => hb' ((hs x hx).trans_lt hrb)
  have H₁ := hd' (a-r) (by rwa [sub_sub_cancel_left,abs_neg,abs_of_pos hr₀]) (by linarith)
  have H₂ := hd' (a+r) (by rwa [add_sub_cancel_left,abs_of_pos hr₀]) (by linarith)
  rw [← mul_div_assoc, div_pos_iff] at H₁ H₂
  have br : min (F (a-r)) (F (a+r)) < F a ∧ F a < max (F (a-r)) (F (a+r)) := by
    have h₁ : p * (F (a-r)-F a) < 0 := by rcases H₁ with H₁|H₁ <;> linarith [H₁.1,H₁.2]
    have h₂ : 0 < p * (F (a+r)-F a) := by rcases H₂ with H₂|H₂ <;> linarith [H₂.1,H₂.2]
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨(min_le_right ..).trans_lt (by nlinarith), (show F a < F (a-r) by nlinarith).trans_le (le_max_left ..)⟩
    · exact ⟨(min_le_left ..).trans_lt (by nlinarith), (show F a < F (a+r) by nlinarith).trans_le (le_max_right ..)⟩
  filter_upwards [isOpen_Ioo.mem_nhds (show F a ∈ Ioo _ _ from br)] with y hy
  obtain ⟨x,hx,hxy⟩ := oma_between (show a-r ≤ a+r by linarith) (hF.mono hh) ⟨hy.1.le,hy.2.le⟩
  exact ⟨x,hh hx,(hs x hx).trans_lt hre,hxy⟩

lemma oma_sign_unique {F : ℝ → ℝ} (hF : Differentiable ℝ F)
    (htr : ∀ a b c : ℝ, a ≠ b → a ≠ c → b ≠ c → F a = F b → F b = F c → False)
    {x y : ℝ} (he : F x = F y) (hs : 0 < deriv F x * deriv F y) : x = y := by
  have aux {a b : ℝ} (hab : a < b) (he : F a = F b) (hs : 0 < deriv F a * deriv F b) : False := by
    have hna : deriv F a ≠ 0 := by intro h; simp [h] at hs
    have hnb : deriv F b ≠ 0 := by intro h; simp [h] at hs
    obtain ⟨d₁,hd₁,H₁⟩ := oma_slope_local (hF a).hasDerivAt hna
    obtain ⟨d₂,hd₂,H₂⟩ := oma_slope_local (hF b).hasDerivAt hnb
    obtain ⟨e,he₀,he'⟩ := exists_between (show 0 < min (min d₁ d₂) ((b-a)/2) by positivity)
    have h₁ : e < d₁ := he'.trans_le ((min_le_left ..).trans (min_le_left ..))
    have h₂ : e < d₂ := he'.trans_le ((min_le_left ..).trans (min_le_right ..))
    have h₃ : a+e < b-e := by have := he'.trans_le (min_le_right (min d₁ d₂) ((b-a)/2)); linarith
    have h₄ := H₁ (a+e) (by rwa [add_sub_cancel_left,abs_of_pos he₀]) (by linarith)
    have h₅ := H₂ (b-e) (by rwa [sub_sub_cancel_left,abs_neg,abs_of_pos he₀]) (by linarith)
    rw [← mul_div_assoc, div_pos_iff] at h₄ h₅
    have ha : 0 < deriv F a * (F (a+e) - F a) := by rcases h₄ with h | h <;> linarith [h.1,h.2]
    have hb : deriv F b * (F (b-e) - F a) < 0 := by rcases h₅ with h | h <;> rw [he] <;> linarith [h.1,h.2]
    have hbr : min (F (a+e)) (F (b-e)) ≤ F a ∧ F a ≤ max (F (a+e)) (F (b-e)) := by
      rcases mul_pos_iff.mp hs with h | h
      · exact ⟨(min_le_right ..).trans (by nlinarith), (le_of_lt (sub_pos.mp ((mul_pos_iff.mp ha).resolve_right (fun q => (not_lt_of_ge h.1.le q.1))).2)).trans (le_max_left ..)⟩
      · have h' := (mul_pos_iff.mp ha).resolve_left (fun q => (not_lt_of_ge h.1.le q.1))
        exact ⟨(min_le_left ..).trans (sub_nonpos.mp h'.2.le), (show F a ≤ F (b-e) by nlinarith).trans (le_max_right ..)⟩
    obtain ⟨c,hc,hc'⟩ := oma_between h₃.le hF.continuous.continuousOn hbr
    exact htr a b c hab.ne (by linarith [hc.1]) (by linarith [hc.2]) he (he.symm.trans hc'.symm)
  rcases lt_trichotomy x y with h|h|h
  · exact (aux h he hs).elim
  · exact h
  · exact (aux h he.symm (by simpa [mul_comm] using hs)).elim

lemma oma_min {B : ℝ → ℝ} (hB : ∀ x ∈ Ioi 0, DifferentiableAt ℝ B x)
    (hm : StrictMonoOn (deriv B) (Ioi 0)) {r : ℝ} (hr : 0 < r) (hz : deriv B r = 0) :
    ∀ x > 0, x ≠ r → B r < B x := by
  intro x hx hne
  have mv {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ y ∈ Ioo a b, deriv B y = (B b - B a) / (b-a) :=
    exists_deriv_eq_slope B hab
      (fun y hy => (hB y (ha.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => (hB y (ha.trans hy.1)).differentiableWithinAt)
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨y,hy,hy'⟩ := mv hx h
    have H := hm (hx.trans hy.1) hr hy.2
    rw [hz,hy',div_neg_iff] at H
    rcases H with H|H <;> linarith [H.1,H.2]
  · obtain ⟨y,hy,hy'⟩ := mv hr h
    have H := hm hr (hr.trans hy.1) hy.1
    rw [hz,hy',div_pos_iff] at H
    rcases H with H|H <;> linarith [H.1,H.2]

lemma oma_unique_min_cont {F B L : ℝ → ℝ} (hF : Differentiable ℝ F) {r : ℝ}
    (hB : ContinuousAt B r) (hBL : B = F ∘ L)
    (hmin : ∀ x, x ≠ L r → F (L r) < F x) (hn : ∀ x, x ≠ L r → deriv F x ≠ 0) : ContinuousAt L r := by
  have hh {a b : ℝ} (hab : a < b) (h : L r ≤ a ∨ b ≤ L r) : F a ≠ F b := by
    intro h'
    obtain ⟨y,hy,hy'⟩ := exists_deriv_eq_slope F hab hF.continuous.continuousOn hF.differentiableOn
    have hne : y ≠ L r := by rcases h with h|h <;> linarith [hy.1,hy.2]
    exact hn y hne (by simpa [h'] using hy')
  rw [Metric.continuousAt_iff']
  intro ε hε
  let a := L r - ε
  let b := L r + ε
  have ha : a < L r := by dsimp [a]; linarith
  have hb : L r < b := by dsimp [b]; linarith
  have hδ : B r < min (F a) (F b) := hBL ▸ lt_min (hmin a ha.ne) (hmin b hb.ne')
  have hnδ := hB.eventually_lt continuousAt_const hδ
  filter_upwards [hnδ] with s hs
  have hFa : F (L s) < F a := (by rw [hBL] at hs; exact hs.trans_le (min_le_left ..))
  have hFb : F (L s) < F b := (by rw [hBL] at hs; exact hs.trans_le (min_le_right ..))
  rw [Real.dist_eq,abs_lt]
  constructor
  · by_contra! H
    have hsa : L s < a := lt_of_le_of_ne (show L s ≤ a by dsimp [a]; linarith) (fun e => by rw [e] at hFa; exact (lt_irrefl _ hFa))
    have hMa := (hF.continuous.continuousOn : ContinuousOn F (Icc (L s) (L r))).strictAntiOn_of_injOn_Icc
      (hsa.trans ha).le (hmin _ (hsa.trans ha).ne).le
      (fun x hx y hy e => le_antisymm (le_of_not_gt (fun h => hh h (Or.inr hx.2) e.symm)) (le_of_not_gt (fun h => hh h (Or.inr hy.2) e)))
    exact (not_lt_of_ge (hMa ⟨le_rfl,(hsa.trans ha).le⟩ ⟨hsa.le,ha.le⟩ hsa).le) hFa
  · by_contra! H
    have hsb : b < L s := lt_of_le_of_ne (show b ≤ L s by dsimp [b]; linarith) (fun e => by rw [← e] at hFb; exact (lt_irrefl _ hFb))
    have hMb := (hF.continuous.continuousOn : ContinuousOn F (Icc (L r) (L s))).strictMonoOn_of_injOn_Icc
      (hb.trans hsb).le (hmin _ (hb.trans hsb).ne').le
      (fun x hx y hy e => le_antisymm (le_of_not_gt (fun h => hh h (Or.inl hy.1) e.symm)) (le_of_not_gt (fun h => hh h (Or.inl hx.1) e)))
    exact (not_lt_of_ge (hMb ⟨hb.le,hsb.le⟩ ⟨(hb.trans hsb).le,le_rfl⟩ hsb).le) hFb

lemma oma_patch {L p : ℝ → ℝ} {r e : ℝ}
    (hL : ContinuousAt L r) (hP : Tendsto p (𝓝[≠] r) (𝓝 e))
    (hD : ∀ᶠ x in 𝓝[≠] r, HasDerivAt L (p x) x) : HasDerivAt L e r := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have hev := (Metric.tendsto_nhds.mp hP ε hε).and hD
  rw [eventually_nhdsWithin_iff] at hev ⊢
  obtain ⟨d,hd,H⟩ := Metric.eventually_nhds_iff.mp hev
  have aux {a b : ℝ} (hab : a < b) (hr : r = a ∨ r = b)
      (hh : ∀ y ∈ Icc a b, dist y r < d) : ∃ y ∈ Ioo a b, dist (p y) e < ε ∧
        p y = (L b - L a)/(b-a) := by
    have hn (y : ℝ) (hy : y ∈ Ioo a b) : y ≠ r := by rcases hr with rfl|rfl <;> exact (by have := hy.1; have := hy.2; linarith)
    have hC : ContinuousOn L (Icc a b) := by
      intro y hy
      by_cases h : y = r
      · simpa [h] using hL.continuousWithinAt (s := Icc a b)
      · exact (H (hh y hy) h).2.continuousAt.continuousWithinAt
    obtain ⟨y,hy,hy'⟩ := exists_deriv_eq_slope L hab hC
      (fun y hy => (H (hh y ⟨hy.1.le,hy.2.le⟩) (hn y hy)).2.differentiableAt.differentiableWithinAt)
    have J := H (hh y ⟨hy.1.le,hy.2.le⟩) (hn y hy)
    exact ⟨y,hy,J.1,J.2.deriv.symm.trans hy'⟩
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨d,hd,?_⟩
  intro x hx hxr
  change x ≠ r at hxr
  rw [Real.dist_eq,abs_lt] at hx
  rcases lt_or_gt_of_ne hxr with hx'|hx'
  · obtain ⟨y,hy,hy',he⟩ := aux hx' (Or.inr rfl) (by intro y h; rw [Real.dist_eq,abs_lt]; constructor <;> linarith [h.1,h.2])
    have he' : slope L r x = p y := by rw [slope_comm, slope_def_field, he]
    rwa [he']
  · obtain ⟨y,hy,hy',he⟩ := aux hx' (Or.inl rfl) (by intro y h; rw [Real.dist_eq,abs_lt]; constructor <;> linarith [h.1,h.2])
    rwa [slope_def_field, ← he]

lemma oma_small_right {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝[Ioi (0:ℝ)] 0, p x) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ Ioo 0 d, p x := by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨d,hd,fun x hx => h (y := x) ?_ hx.1⟩
  simpa [Real.dist_eq,abs_of_pos hx.1] using hx.2

lemma oma_ev_right {d : ℝ} (hd : 0 < d) : ∀ᶠ x : ℝ in 𝓝[Ioi 0] 0, x ∈ Ioo 0 d := by
  have hlo : ∀ᶠ x : ℝ in 𝓝[Ioi 0] 0, 0 < x := self_mem_nhdsWithin
  have hhi : ∀ᶠ x : ℝ in 𝓝 0, x < d := isOpen_Iio.mem_nhds hd
  exact hlo.and (eventually_nhdsWithin_of_eventually_nhds hhi)

lemma oma_log_drop {L p : ℝ → ℝ} {d c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (h : ∀ x ∈ Ioo 0 d, HasDerivAt L (p x) x)
    (hb : ∀ x ∈ Ioo 0 d, c ≤ x * p x) : Tendsto L (𝓝[Ioi 0] 0) atBot := by
  let G := fun x => L x - c * Real.log x
  have hG : ∀ x ∈ Ioo 0 d, HasDerivAt G (p x - c * x⁻¹) x := by
    intro x hx
    exact (h x hx).sub ((Real.hasDerivAt_log hx.1.ne').const_mul c)
  have hM : MonotoneOn G (Ioo 0 d) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo ..) (fun x hx => (hG x hx).continuousAt.continuousWithinAt)
    · rw [isOpen_Ioo.interior_eq]
      exact fun x hx => (hG x hx).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioo.interior_eq]
      intro x hx
      rw [(hG x hx).deriv]
      have hh : c / x ≤ p x := (div_le_iff₀ hx.1).2 (by simpa [mul_comm] using hb x hx)
      simpa [div_eq_mul_inv] using sub_nonneg.mpr hh
  let a := d / 2
  have ha : a ∈ Ioo 0 d := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  apply tendsto_atBot.2
  intro b
  filter_upwards [oma_ev_right ha.1, tendsto_atBot.1 Real.tendsto_log_nhdsGT_zero ((b - G a) / c)] with x hx hx''
  have := hM (show x ∈ Ioo 0 d from ⟨hx.1,hx.2.trans ha.2⟩) ha hx.2.le
  have hmul := (le_div_iff₀ hc).1 hx''
  dsimp [G] at this
  linarith

lemma oma_shift_deriv (r e t : ℝ) : HasDerivAt (fun t : ℝ => r + e*t) e t := by
  simpa using ((hasDerivAt_id t).const_mul e).const_add r

lemma oma_avoid {r e : ℝ} (he : e ≠ 0) :
    Tendsto (fun t : ℝ => r + e*t) (𝓝[Ioi 0] 0) (𝓝[≠] r) := by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · have h := (oma_shift_deriv r e 0).continuousAt.continuousWithinAt (s := Ioi (0:ℝ))
    change Tendsto _ _ (𝓝 (r + e*0)) at h
    simpa using h
  · filter_upwards [show ∀ᶠ t : ℝ in 𝓝[Ioi 0] 0, 0 < t from self_mem_nhdsWithin] with t ht
    exact fun h => (mul_ne_zero he ht.ne') (by simpa using sub_eq_zero.mpr (show r + e*t = r from h))

lemma oma_log_blow {L p N V : ℝ → ℝ} {r e c : ℝ} (he : e ≠ 0) (hc : 0 < c)
    (hL : ∀ᶠ x in 𝓝[≠] r, HasDerivAt L (p x) x ∧ p x * (x-r) = N x / V x)
    (hb : ∀ᶠ t in 𝓝[Ioi (0:ℝ)] 0, c ≤ N (r+e*t) / V (r+e*t)) :
    Tendsto (fun t => L (r + e*t)) (𝓝[Ioi 0] 0) atBot := by
  obtain ⟨d,hd,hd'⟩ := oma_small_right (((oma_avoid (r := r) he).eventually hL).and hb)
  apply oma_log_drop hd hc (p := fun t => p (r+e*t) * e)
  · intro t ht
    exact ((hd' t ht).1.1.comp t (oma_shift_deriv r e t))
  · intro t ht
    obtain ⟨⟨_,h⟩,h'⟩ := hd' t ht
    calc
      c ≤ N (r+e*t) / V (r+e*t) := h'
      _ = p (r+e*t) * ((r+e*t)-r) := h.symm
      _ = t * (p (r+e*t) * e) := by ring

lemma oma_no_collision {L : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hi : InjOn L (Ioi 0))
    (h : ∀ᶠ x in 𝓝[≠] r, ContinuousAt L x)
    (h₁ : Tendsto (fun t : ℝ => L (r + (1:ℝ)*t)) (𝓝[Ioi 0] 0) atBot)
    (h₂ : Tendsto (fun t : ℝ => L (r + (-1:ℝ)*t)) (𝓝[Ioi 0] 0) atBot) : False := by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨d,hd,H⟩ := Metric.eventually_nhds_iff.mp h
  let u := min r d / 2
  have hu : 0 < u := half_pos (lt_min hr hd)
  have hur : u < r := by dsimp [u]; linarith [min_le_left r d]
  have hud : u < d := by dsimp [u]; linarith [min_le_right r d]
  let y := min (L (r+1*u)) (L (r+(-1)*u))
  have grab {e : ℝ} (he : e = 1 ∨ e = -1) (hy : y ≤ L (r+e*u))
      (hbot : Tendsto (fun t : ℝ => L (r+e*t)) (𝓝[Ioi 0] 0) atBot) :
      ∃ t ∈ Ioc 0 u, L (r+e*t) = y := by
    obtain ⟨v,hv,hvy⟩ := ((oma_ev_right hu).and (tendsto_atBot.1 hbot y)).exists
    have hcont : ContinuousOn (fun t : ℝ => L (r+e*t)) (Icc v u) := by
      intro t ht
      have ht₀ := hv.1.trans_le ht.1
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.comp (f := fun t : ℝ => r+e*t) _ (oma_shift_deriv r e t).continuousAt
      apply H
      · rw [Real.dist_eq,add_sub_cancel_left,mul_comm e,abs_mul,abs_of_pos ht₀]
        rcases he with rfl|rfl <;> simpa using ht.2.trans_lt hud
      · change r+e*t ≠ r
        rcases he with rfl|rfl <;> linarith
    obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hv.2.le hcont (show y ∈ Icc _ _ from ⟨hvy,hy⟩)
    exact ⟨t,⟨hv.1.trans_le ht.1,ht.2⟩,ht'⟩
  obtain ⟨v,hv,hv'⟩ := grab (Or.inl rfl) (min_le_left ..) h₁
  obtain ⟨w,hw,hw'⟩ := grab (Or.inr rfl) (min_le_right ..) h₂
  have hEq := hi (show 0 < r+1*v by linarith [hv.1]) (show 0 < r+(-1)*w by linarith [hw.2]) (hv'.trans hw'.symm)
  linarith [hv.1,hw.1]

-- At a zero of T, a nonzero B prime would force a logarithmic divergence.
lemma oma_roots {F L B T : ℝ → ℝ} (hF : Differentiable ℝ F) (hL : BijOn L (Ioi 0) univ)
    (hB : B = F ∘ L) (hT : T = fun s => -deriv F (L s))
    (hdB : ∀ x > 0, DifferentiableAt ℝ B x) (hcB : ∀ x > 0, ContinuousAt (deriv B) x)
    (hmB : StrictMonoOn (deriv B) (Ioi 0)) (hdT : ∀ x > 0, DifferentiableAt ℝ T x)
    (hmT : StrictMonoOn (deriv T) (Ioi 0))
    (H : ∀ x > 0, T x ≠ 0 → HasDerivAt L (-deriv B x / T x) x)
    {r : ℝ} (hr : 0 < r) (hz : T r = 0)
    (hpun : ∀ᶠ x in 𝓝[≠] r, 0 < x ∧ T x ≠ 0) : deriv B r = 0 ∧ deriv T r ≠ 0 := by
  have blow_data (a : ℝ) : ∀ᶠ x in 𝓝[≠] r, HasDerivAt (fun x => a * L x) (a * (-deriv B x / T x)) x ∧
      a * (-deriv B x / T x) * (x-r) = (a * -deriv B x) / slope T r x := by
    filter_upwards [hpun, show ∀ᶠ x in 𝓝[≠] r, x ≠ r from self_mem_nhdsWithin] with x hx hxr
    refine ⟨(H x hx.1 hx.2).const_mul a,?_⟩
    rw [slope_def_field,hz,sub_zero]
    field_simp [hx.2,sub_ne_zero.mpr hxr]
  have Nlim (a : ℝ) : Tendsto (fun x => a * -deriv B x) (𝓝[≠] r) (𝓝 (a * -deriv B r)) :=
    ((hcB r hr).neg.const_mul a).continuousWithinAt
  have Vlim := (hdT r hr).hasDerivAt.tendsto_slope
  by_cases ht : deriv T r = 0
  · exfalso
    have Tpos (x : ℝ) (hx : 0 < x) (hxr : x ≠ r) : 0 < T x := by
      simpa [hz] using oma_min hdT hmT hr ht x hx hxr
    have Fsign (x : ℝ) : deriv F x ≤ 0 := by
      obtain ⟨s,hs,rfl⟩ := hL.surjOn (mem_univ x)
      have hT0 : 0 ≤ T s := by
        by_cases h : s = r
        · simp [h,hz]
        · exact (Tpos s hs h).le
      rw [hT] at hT0
      exact neg_nonneg.mp hT0
    have Fzero (x : ℝ) (hx : x ≠ L r) : deriv F x ≠ 0 := by
      obtain ⟨s,hs,rfl⟩ := hL.surjOn (mem_univ x)
      have h := Tpos s hs (fun he => hx (congrArg L he))
      rw [hT] at h
      exact (neg_pos.mp h).ne
    have Anti : StrictAntiOn F univ := by
      have hA : AntitoneOn F univ := by
        apply antitoneOn_of_deriv_nonpos convex_univ hF.continuous.continuousOn
        · exact hF.differentiableOn
        · exact fun x _ => Fsign x
      intro x _ y _ hxy
      obtain ⟨z,hxz,hzy,hzr⟩ : ∃ z : ℝ, x < z ∧ z < y ∧ z ≠ L r := by
        obtain ⟨z,hxz,hzy⟩ := exists_between hxy
        by_cases hz : z = L r
        · obtain ⟨w,hw,hw'⟩ := exists_between hxz
          exact ⟨w,hw,hw'.trans hzy,by rw [← hz]; exact hw'.ne⟩
        · exact ⟨z,hxz,hzy,hz⟩
      apply lt_of_le_of_ne (hA (mem_univ _) (mem_univ _) hxy.le)
      intro he
      have hmin : IsLocalMin F z := by
        filter_upwards [isOpen_Ioo.mem_nhds (show z ∈ Ioo x y from ⟨hxz,hzy⟩)] with w hw
        change F z ≤ F w
        have hl := hA (mem_univ w) (mem_univ y) hw.2.le
        have hu := hA (mem_univ x) (mem_univ z) hxz.le
        linarith
      exact Fzero z hzr hmin.deriv_eq_zero
    have hbn : deriv B r ≠ 0 := by
      intro hb
      obtain ⟨s,hs,he⟩ := hL.surjOn (mem_univ (L r+1))
      have hsr : s ≠ r := by intro h; rw [h] at he; linarith
      have hmin := oma_min hdB hmB hr hb s hs hsr
      rw [hB] at hmin
      change F (L r) < F (L s) at hmin
      rw [he] at hmin
      exact (not_lt_of_ge (Anti (mem_univ _) (mem_univ _) (show L r < L r+1 by linarith)).le) hmin
    let a := -deriv B r
    have ha : a ≠ 0 := neg_ne_zero.mpr hbn
    have hN := Nlim a
    have hS : Tendsto (fun x => slope T r x) (𝓝[≠] r) (𝓝 0) := ht ▸ Vlim
    have hP : ∀ᶠ t in 𝓝[Ioi (0:ℝ)] 0, (1:ℝ) ≤ (a * -deriv B (r+1*t)) / slope T r (r+1*t) := by
      have he : ∀ᶠ x in 𝓝[≠] r, a*a/2 < a * -deriv B x :=
        hN.eventually (isOpen_Ioi.mem_nhds (show a * -deriv B r ∈ Ioi (a*a/2) from by change a*a/2 < a*a; nlinarith [mul_self_pos.mpr ha]))
      have hv : ∀ᶠ x in 𝓝[≠] r, slope T r x < a*a/2 :=
        hS.eventually (isOpen_Iio.mem_nhds (show (0:ℝ) ∈ Iio (a*a/2) from half_pos (mul_self_pos.mpr ha)))
      have hshift := oma_avoid (r := r) (e := 1) one_ne_zero
      filter_upwards [hshift.eventually (he.and (hv.and hpun)), show ∀ᶠ t : ℝ in 𝓝[Ioi 0] 0, 0 < t from self_mem_nhdsWithin] with t h ht₀
      have hs : 0 < slope T r (r+1*t) := by rw [slope_def_field,hz,sub_zero]; exact div_pos (Tpos _ h.2.2.1 (by linarith)) (by linarith)
      apply (le_div_iff₀ hs).2
      simpa using (h.2.1.trans h.1).le
    have hbl := oma_log_blow one_ne_zero zero_lt_one (blow_data a) hP
    have Hbound : ∀ᶠ t in 𝓝[Ioi (0:ℝ)] 0, L r-1 ≤ L (r+1*t) ∧ L (r+1*t) ≤ L r+1 := by
      have hshift := oma_avoid (r := r) (e := 1) one_ne_zero
      have c₁ : ContinuousAt B r := (hdB r hr).continuousAt
      have h₁ := c₁.eventually_lt continuousAt_const (show B r < F (L r-1) from by rw [hB]; exact Anti (mem_univ _) (mem_univ _) (by linarith))
      have h₂ := continuousAt_const.eventually_lt c₁ (show F (L r+1) < B r from by rw [hB]; exact Anti (mem_univ _) (mem_univ _) (by linarith))
      filter_upwards [hshift.eventually (eventually_nhdsWithin_of_eventually_nhds (h₁.and h₂))] with t ht
      rw [hB] at ht
      exact ⟨le_of_not_gt (fun h => (not_lt_of_ge (Anti (mem_univ _) (mem_univ _) h).le) ht.1), le_of_not_gt (fun h => (not_lt_of_ge (Anti (mem_univ _) (mem_univ _) h).le) ht.2)⟩
    let m := min (a * (L r-1)) (a * (L r+1))
    obtain ⟨t,ht₀,ht₁⟩ := (Hbound.and (tendsto_atBot.1 hbl (m-1))).exists
    have hb' : m ≤ a * L (r+1*t) := by
      rcases le_total 0 a with h | h
      · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left ht₀.1 h)
      · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_left ht₀.2 h)
    linarith
  · refine ⟨?_,ht⟩
    by_contra hb
    let a := (-deriv B r) / deriv T r
    have ha : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) ht
    have heq : (a * -deriv B r) / deriv T r = a*a := by dsimp [a]; ring
    have hpos : 0 < a*a/2 := half_pos (mul_self_pos.mpr ha)
    have Hratio := (Nlim a).div Vlim ht
    rw [heq] at Hratio
    have hev : ∀ᶠ x in 𝓝[≠] r, a*a/2 ≤ (a * -deriv B x) / slope T r x := by
      exact Hratio.eventually (Ici_mem_nhds (show a*a/2 < a*a by linarith))
    have blow {e : ℝ} (he : e ≠ 0) := oma_log_blow he hpos (blow_data a) ((oma_avoid (r := r) he).eventually hev)
    have hinj : InjOn (fun x => a * L x) (Ioi 0) := by intro x hx y hy h; exact hL.injOn hx hy (mul_left_cancel₀ ha h)
    exact oma_no_collision hr hinj (hpun.mono fun x hx => ((H x hx.1 hx.2).const_mul a).continuousAt) (blow one_ne_zero) (blow (by norm_num : (-1:ℝ) ≠ 0))

set_option maxHeartbeats 800000 in
lemma oma_log_regular {F L B T : ℝ → ℝ} (hF : Differentiable ℝ F) (hL : BijOn L (Ioi 0) univ)
    (hB : B = F ∘ L) (hT : T = fun s => -deriv F (L s))
    (hdB : ∀ x > 0, DifferentiableAt ℝ B x) (hddB : ∀ x > 0, DifferentiableAt ℝ (deriv B) x)
    (hpB : ∀ x > 0, 0 < deriv (deriv B) x) (hdT : ∀ x > 0, DifferentiableAt ℝ T x)
    (hmT : StrictMonoOn (deriv T) (Ioi 0)) :
    (∀ x > 0, DifferentiableAt ℝ L x ∧ deriv L x ≠ 0) ∧ ContinuousOn (deriv L) (Ioi 0) := by
  have hmB : StrictMonoOn (deriv B) (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _) (pos_continuous fun x hx => (hddB x hx).continuousAt)
    simpa [isOpen_Ioi.interior_eq] using hpB
  have htr (a b c : ℝ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (e₁ : F a = F b) (e₂ : F b = F c) : False := by
    obtain ⟨x,hx,rfl⟩ := hL.surjOn (mem_univ a)
    obtain ⟨y,hy,rfl⟩ := hL.surjOn (mem_univ b)
    obtain ⟨z,hz,rfl⟩ := hL.surjOn (mem_univ c)
    exact oma_fibers hdB hmB hx hy hz (fun h => hab (congrArg L h)) (fun h => hac (congrArg L h)) (fun h => hbc (congrArg L h)) (by simpa [hB] using e₁) (by simpa [hB] using e₂)
  have hZ : {x : ℝ | 0 < x ∧ T x = 0}.Finite := by
    apply oma_finite
    intro a ha b hb c hc hab hac hbc
    exact oma_fibers hdT hmT ha.1 hb.1 hc.1 hab hac hbc (ha.2.trans hb.2.symm) (hb.2.trans hc.2.symm)
  have hZ' : {x : ℝ | deriv F x = 0}.Finite := by
    apply (hZ.image L).subset
    intro x hx
    obtain ⟨s,hs,rfl⟩ := hL.surjOn (mem_univ x)
    exact ⟨s,⟨hs,by simpa [hT] using hx⟩,rfl⟩
  have hpun {r : ℝ} (hr : 0 < r) : ∀ᶠ x in 𝓝[≠] r, 0 < x ∧ T x ≠ 0 := by
    let S := {x : ℝ | 0 < x ∧ T x = 0} \ {r}
    have hs : S.Finite := hZ.subset sdiff_subset
    have hev : ∀ᶠ x in 𝓝 r, x ∈ Sᶜ := hs.isClosed.isOpen_compl.mem_nhds (by simp [S])
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (pos_event hr), eventually_nhdsWithin_of_eventually_nhds hev,
      show ∀ᶠ x in 𝓝[≠] r, x ≠ r from self_mem_nhdsWithin] with x hx hxs hxr
    exact ⟨hx, fun h => hxs ⟨⟨hx,h⟩,hxr⟩⟩
  have hD (r : ℝ) (hr : 0 < r) (ht : T r ≠ 0) : HasDerivAt L (-deriv B r / T r) r := by
    have hn : deriv F (L r) ≠ 0 := by simpa [hT] using ht
    obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (hZ'.isClosed.isOpen_compl.mem_nhds hn)
    let S := Ioo (L r-d) (L r+d)
    have hS : S ∈ 𝓝 (L r) := isOpen_Ioo.mem_nhds (show L r ∈ S by dsimp [S]; constructor <;> linarith)
    have hs : ∀ x ∈ S, deriv F x ≠ 0 := by
      intro x hx
      apply hball
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsign : ∀ x ∈ S, 0 < deriv F x * deriv F (L r) := by
      have hm : L r ∈ S := mem_of_mem_nhds hS
      rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo (L r-d) (L r+d))
        (fun x _ => (hF x).hasDerivAt.hasDerivWithinAt) hs with h|h
      · exact fun x hx => mul_pos_of_neg_of_neg (h x hx) (h _ hm)
      · exact fun x hx => mul_pos (h x hx) (h _ hm)
    have hct : ContinuousAt L r := by
      rw [Metric.continuousAt_iff']
      intro ε hε
      have H := oma_preimage_near (hF (L r)).hasDerivAt hn hS hF.continuous.continuousOn hε
      rw [← show B r = F (L r) by rw [hB]; rfl] at H
      have hh : ∀ᶠ s in 𝓝 r, ∃ x ∈ S, dist x (L r) < ε ∧ F x = B s := (hdB r hr).continuousAt.eventually H
      have hp : ∀ᶠ s in 𝓝 r, 0 < T s * T r := ((hdT r hr).continuousAt.mul continuousAt_const).eventually
        (isOpen_Ioi.mem_nhds (show T r * T r ∈ Ioi (0:ℝ) from mul_self_pos.mpr ht))
      filter_upwards [hh,hp] with s hs hp
      obtain ⟨x,hx,hdist,he⟩ := hs
      have Hpos : 0 < deriv F (L s) * deriv F (L r) := by simpa [hT] using hp
      have Hprod : 0 < deriv F (L s) * deriv F x := by
        rcases mul_pos_iff.mp Hpos with h|h
        · exact mul_pos h.1 ((mul_pos_iff.mp (hsign x hx)).resolve_right (fun q => not_lt_of_ge h.2.le q.2)).1
        · exact mul_pos_of_neg_of_neg h.1 ((mul_pos_iff.mp (hsign x hx)).resolve_left (fun q => not_lt_of_ge h.2.le q.2)).1
      have he' : F (L s) = F x := by rw [hB] at he; exact he.symm
      rwa [oma_sign_unique hF htr he' Hprod]
    have h := HasDerivAt.of_comp_left hct (hF (L r)).hasDerivAt (hdB r hr).hasDerivAt hn (by rw [hB])
    apply h.congr_deriv
    rw [hT, div_neg, neg_div, neg_neg]
  have hR {r : ℝ} (hr : 0 < r) (ht : T r = 0) :=
    oma_roots hF hL hB hT hdB (fun x hx => (hddB x hx).continuousAt) hmB hdT hmT hD hr ht (hpun hr)
  have hzero {r : ℝ} (hr : 0 < r) (hb : deriv B r = 0) : T r = 0 := by
    have hmin : IsLocalMin F (L r) := Filter.Eventually.of_forall (by
      intro x
      obtain ⟨s,hs,rfl⟩ := hL.surjOn (mem_univ x)
      by_cases h : s = r
      · simp [h]
      · exact (show B r < B s from oma_min hdB hmB hr hb s hs h).le |> (fun k => by simpa [hB] using k))
    simp [hT,hmin.deriv_eq_zero]
  have Z (r : ℝ) (hr : 0 < r) (ht : T r = 0) : HasDerivAt L (-deriv (deriv B) r / deriv T r) r ∧
      Tendsto (fun x => -deriv B x / T x) (𝓝[≠] r) (𝓝 (-deriv (deriv B) r / deriv T r)) := by
    obtain ⟨hb,hnt⟩ := hR hr ht
    have hlim := (hddB r hr).hasDerivAt.neg.tendsto_slope.div (hdT r hr).hasDerivAt.tendsto_slope hnt
    have limitE : Tendsto (fun x => -deriv B x / T x) (𝓝[≠] r) (𝓝 (-deriv (deriv B) r / deriv T r)) := by
      refine hlim.congr' ?_
      filter_upwards [hpun hr, show ∀ᶠ x in 𝓝[≠] r, x ≠ r from self_mem_nhdsWithin] with x htx hx
      change slope (-deriv B) r x / slope T r x = _
      simp only [slope_def_field,Pi.neg_apply,hb,ht,neg_zero,sub_zero]
      field_simp [sub_ne_zero.mpr hx,htx.2]
    have hmin : ∀ x, x ≠ L r → F (L r) < F x := by
      intro x hx
      obtain ⟨s,hs,rfl⟩ := hL.surjOn (mem_univ x)
      simpa [hB] using oma_min hdB hmB hr hb s hs (fun e => hx (congrArg L e))
    have hnon : ∀ x, x ≠ L r → deriv F x ≠ 0 := by
      intro x hx hz
      obtain ⟨s,hs,rfl⟩ := hL.surjOn (mem_univ x)
      have hst : T s = 0 := by simp [hT,hz]
      exact hx (congrArg L (hmB.injOn hs hr ((hR hs hst).1.trans hb.symm)))
    have hc := oma_unique_min_cont hF (hdB r hr).continuousAt hB hmin hnon
    exact ⟨oma_patch hc limitE ((hpun hr).mono fun x hx => hD x hx.1 hx.2),limitE⟩
  constructor
  · intro r hr
    by_cases ht : T r = 0
    · have hd := (Z r hr ht).1
      exact ⟨hd.differentiableAt,by rw [hd.deriv]; exact div_ne_zero (neg_ne_zero.mpr (hpB r hr).ne') (hR hr ht).2⟩
    · have hd := hD r hr ht
      exact ⟨hd.differentiableAt,by rw [hd.deriv]; exact div_ne_zero (neg_ne_zero.mpr (fun h => ht (hzero hr h))) ht⟩
  · apply pos_continuous
    intro r hr
    by_cases ht : T r = 0
    · obtain ⟨hder,hlim⟩ := Z r hr ht
      have htend : Tendsto (deriv L) (𝓝[≠] r) (𝓝 (deriv L r)) := by
        rw [hder.deriv]
        exact hlim.congr' ((hpun hr).mono fun x hx => (hD x hx.1 hx.2).deriv.symm)
      have hc : ContinuousWithinAt (deriv L) {r}ᶜ r := htend
      have h1 : ContinuousWithinAt (deriv L) {r} r := continuousWithinAt_singleton
      apply (continuousWithinAt_univ _ _).mp
      simpa using h1.union hc
    · have hh := ((hddB r hr).continuousAt.neg.div (hdT r hr).continuousAt ht)
      have hE : deriv L =ᶠ[𝓝 r] (fun x => -deriv B x / T x) := by
        filter_upwards [pos_event hr, (hdT r hr).continuousAt.eventually_ne ht] with x hx htx
        exact (hD x hx htx).deriv
      exact hh.congr_of_eventuallyEq hE

lemma oma_inverse_deriv {F G p : ℝ → ℝ} (hF : BijOn F (Ioi 0) (Ioi 0))
    (hG : InvOn G F (Ioi 0) (Ioi 0)) (hd : ∀ x > 0, HasDerivAt F (p x) x)
    (hn : ∀ x > 0, p x ≠ 0) {a : ℝ} (ha : 0 < a) : HasDerivAt G ((p a)⁻¹) (F a) := by
  have hGa : G (F a) = a := hG.1 ha
  have HG : ContinuousAt G (F a) := by
    rw [Metric.continuousAt_iff']
    intro ε hε
    filter_upwards [oma_preimage_near (hd a ha) (hn a ha) (pos_event ha) (pos_continuous fun x hx => (hd x hx).continuousAt) hε] with y hy
    obtain ⟨x,hx,hx',rfl⟩ := hy
    simpa only [hGa,hG.1 hx] using hx'
  apply HasDerivAt.of_local_left_inverse HG (by rw [hGa]; exact hd a ha) (hn a ha)
  filter_upwards [pos_event (hF.mapsTo ha)] with y hy
  exact hG.2 hy

lemma pos_diff_one {F : ℝ → ℝ} : ContDiffOn ℝ 1 F (Ioi 0) ↔
    (∀ x, 0 < x → DifferentiableAt ℝ F x) ∧ ContinuousOn (deriv F) (Ioi 0) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
  have ht : (0 : WithTop ℕ∞) ≠ ⊤ := by decide
  simp only [ht, false_implies, true_and, contDiffOn_zero]
  have eq : EqOn (derivWithin F (Ioi 0)) (deriv F) (Ioi 0) :=
    fun x hx => derivWithin_of_mem_nhds (pos_event hx)
  rw [continuousOn_congr eq]
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨fun x hx => (h x hx).differentiableAt (pos_event hx),hh⟩
  · rintro ⟨h,hh⟩
    exact ⟨fun x hx => (h x hx).differentiableWithinAt,hh⟩

lemma pos_bij_inverse {F : ℝ → ℝ} (h : BijOn F (Ioi 0) (Ioi 0)) :
    ∃ G : ℝ → ℝ, BijOn G (Ioi 0) (Ioi 0) ∧ InvOn G F (Ioi 0) (Ioi 0) := by
  let G := Function.invFunOn F (Ioi 0)
  have hG : InvOn G F (Ioi 0) (Ioi 0) := h.invOn_invFunOn
  have hm : MapsTo G (Ioi 0) (Ioi 0) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := h.surjOn hy
    simpa only [hG.1 hx] using hx
  refine ⟨G,⟨hm,?_,?_⟩,hG⟩
  · intro a ha b hb e
    simpa only [hG.2 ha,hG.2 hb] using congrArg F e
  · intro x hx
    exact ⟨F x,h.mapsTo hx,hG.1 hx⟩

lemma pos_ray {P p : ℝ → ℝ} (hp : ∀ x, 0 < x → HasDerivAt P (p x) x)
    (hn : ∀ x, 0 < x → p x ≠ 0) (hi : InjOn P (Ioi 0))
    (hl : BddBelow (P '' Ioi 0)) (hu : ¬ BddAbove (P '' Ioi 0)) :
    ∃ J : ℝ → ℝ, BijOn J (Ioi 0) (Ioi 0) ∧ ∀ x, 0 < x → HasDerivAt J (p x) x := by
  let m := sInf (P '' Ioi 0)
  let J := fun x => P x - m
  have hpJ : ∀ x, 0 < x → HasDerivAt J (p x) x := fun x hx => (hp x hx).sub_const m
  have hj : MapsTo J (Ioi 0) (Ioi 0) := by
    intro x hx
    have hb : m ≤ P x := csInf_le hl ⟨_,hx,rfl⟩
    refine sub_pos.mpr (lt_of_le_of_ne hb ?_)
    intro hm
    have hmin : IsLocalMin P x := (pos_event hx).mono fun y hy => hm ▸ (csInf_le hl ⟨y,hy,rfl⟩)
    exact hn x hx ((hp x hx).deriv.symm.trans hmin.deriv_eq_zero)
  refine ⟨J, ⟨hj, ?_, ?_⟩,hpJ⟩
  · intro x hx y hy he
    apply hi hx hy
    dsimp [J] at he
    linarith
  · intro y hy
    have hy' : m < y+m := by have : 0 < y := hy; linarith
    obtain ⟨l,⟨a,ha,rfl⟩,ha'⟩ := exists_lt_of_csInf_lt (show (P '' Ioi 0).Nonempty from ⟨P 1,1,by norm_num,rfl⟩) hy'
    have hb' : ∃ b ∈ Ioi 0, y+m < P b := by
      by_contra hh
      apply hu
      refine ⟨y+m,?_⟩
      rintro _ ⟨b,hb,rfl⟩
      exact le_of_not_gt fun h => hh ⟨b,hb,h⟩
    obtain ⟨b,hb,hb'⟩ := hb'
    have hc := pos_continuous fun x hx => (hp x hx).continuousAt
    rcases le_total a b with hab|hab
    · obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hab (hc.mono (pos_interval ha)) (show y+m ∈ Icc (P a) (P b) from ⟨ha'.le,hb'.le⟩)
      exact ⟨x,pos_interval ha hx,by dsimp [J]; linarith⟩
    · obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc' hab (hc.mono (pos_interval hb)) (show y+m ∈ Icc (P a) (P b) from ⟨ha'.le,hb'.le⟩)
      exact ⟨x,pos_interval hb hx,by dsimp [J]; linarith⟩

lemma pos_neg_bdd {P : ℝ → ℝ} : BddBelow ((fun x => -P x) '' Ioi 0) ↔ BddAbove (P '' Ioi 0) := by
  constructor <;> rintro ⟨b,hb⟩ <;> refine ⟨-b,?_⟩ <;> rintro _ ⟨x,hx,rfl⟩
  · have ht := hb (show -P x ∈ (fun x => -P x) '' Ioi 0 from ⟨x,hx,rfl⟩)
    exact le_neg_of_le_neg ht
  · have ht := hb (show P x ∈ P '' Ioi 0 from ⟨x,hx,rfl⟩)
    exact neg_le_neg ht

lemma pos_neg_bdd' {P : ℝ → ℝ} : BddAbove ((fun x => -P x) '' Ioi 0) ↔ BddBelow (P '' Ioi 0) := by
  simpa only [neg_neg] using (pos_neg_bdd (P := fun x => -P x)).symm

lemma pos_primitive {w : ℝ → ℝ} (hc : ContinuousOn w (Ioi 0)) :
    ∀ x, 0 < x → HasDerivAt (fun u => ∫ t in 1..u, w t) (w x) x := by
  intro x hx
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.mono (pos_interval (lt_min zero_lt_one hx))).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioi x hx) (pos_cont hc hx)

lemma pos_antideriv {P w : ℝ → ℝ} (hw : ContinuousOn w (Ioi 0))
    (hp : ∀ x, 0 < x → HasDerivAt P (w x) x) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in a..b, w t = P b - P a := by
  have hs : uIcc a b ⊆ Ioi 0 := pos_interval (lt_min ha hb)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hp x (hs hx)) (hw.mono hs).intervalIntegrable

lemma pos_primitive_mono {P w : ℝ → ℝ} (hw : ∀ x, 0 < x → 0 < w x)
    (hp : ∀ x, 0 < x → HasDerivAt P (w x) x) : StrictMonoOn P (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (pos_continuous fun x hx => (hp x hx).continuousAt)
  intro x hx
  rw [isOpen_Ioi.interior_eq] at hx
  rw [(hp x hx).deriv]
  exact hw x hx

lemma pos_bdd_primitive {P w : ℝ → ℝ} (hc : ContinuousOn w (Ioi 0))
    (hw : ∀ x, 0 < x → 0 < w x) (hp : ∀ x, 0 < x → HasDerivAt P (w x) x) :
    (IntegrableOn w (Ioo 0 1) ↔ BddBelow (P '' Ioi 0)) ∧
    (IntegrableOn w (Ioi 1) ↔ BddAbove (P '' Ioi 0)) := by
  have hmono := pos_primitive_mono hw hp
  have hInt {a b : ℝ} (ha : 0 < a) : IntegrableOn w (Ioc a b) := by
    by_cases hab : a ≤ b
    · exact ((hc.mono (pos_interval ha)).intervalIntegrable_of_Icc hab).1
    · rw [Ioc_eq_empty (not_lt.mpr (le_of_not_ge hab))]
      exact integrableOn_empty
  have hn {a b : ℝ} (ha : 0 < a) : ∫ t in Ioc a b, ‖w t‖ = ∫ t in Ioc a b, w t := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    exact Real.norm_of_nonneg (hw t (ha.trans ht.1)).le
  have hles {s t : Set ℝ} (hi : IntegrableOn w t) (ht : MeasurableSet t) (hsub : s ⊆ t)
      (htpos : t ⊆ Ioi 0) : ∫ x in s, w x ≤ ∫ x in t, w x := by
    apply setIntegral_mono_set hi
    · change ∀ᵐ x ∂volume.restrict t, 0 ≤ w x
      rw [ae_restrict_iff' ht]
      exact ae_of_all _ fun x hx => (hw x (htpos hx)).le
    · exact ae_of_all _ fun x hx => hsub hx
  constructor
  · constructor
    · intro hi
      have hi' : IntegrableOn w (Ioc 0 1) := hi.congr_set_ae Ioo_ae_eq_Ioc.symm
      let M := ∫ t in Ioc (0:ℝ) 1, w t
      have hM : 0 ≤ M := by
        apply setIntegral_nonneg measurableSet_Ioc
        intro x hx
        exact (hw x hx.1).le
      refine ⟨P 1 - M, ?_⟩
      rintro _ ⟨x,hx,rfl⟩
      rcases le_total x 1 with h | h
      · have ht := hles hi' measurableSet_Ioc (show Ioc x 1 ⊆ Ioc 0 1 from fun _ hy => ⟨lt_trans hx hy.1, hy.2⟩) (fun _ hy => hy.1)
        rw [← intervalIntegral.integral_of_le h, pos_antideriv hc hp hx zero_lt_one] at ht
        linarith
      · have := hmono.monotoneOn (show (1:ℝ) ∈ Ioi 0 by norm_num) hx h
        linarith
    · rintro ⟨m,hm⟩
      let a : ℝ → ℝ := fun t => if 0 < t then t else 1
      have ha (t : ℝ) : 0 < a t := by dsimp [a]; split <;> positivity
      have hev : ∀ᶠ t : ℝ in 𝓝[Ioi (0:ℝ)] 0, 0 < t := self_mem_nhdsWithin
      have hat : Tendsto a (𝓝[Ioi (0:ℝ)] 0) (𝓝 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt |>.congr' ?_
        filter_upwards [hev] with t ht
        simp [a,ht]
      have hi : IntegrableOn w (Ioc (0:ℝ) 1) := by
        refine integrableOn_Ioc_of_intervalIntegral_norm_bounded (I := P 1 - m)
          (fun t => hInt (ha t)) hat tendsto_const_nhds ?_
        filter_upwards [oma_ev_right (show (0:ℝ) < 1 from zero_lt_one)] with t ht
        have hl : a t ≤ 1 := by simpa [a,ht.1] using ht.2.le
        rw [hn (ha t), ← intervalIntegral.integral_of_le hl, pos_antideriv hc hp (ha t) zero_lt_one]
        exact sub_le_sub_left (hm ⟨a t, ha t, rfl⟩) _
      exact hi.mono_set Ioo_subset_Ioc_self
  · constructor
    · intro hi
      let M := ∫ t in Ioi (1:ℝ), w t
      have hM : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun x hx => (hw x (zero_lt_one.trans hx)).le
      refine ⟨P 1 + M, ?_⟩
      rintro _ ⟨x,hx,rfl⟩
      rcases le_total x 1 with h | h
      · have := hmono.monotoneOn hx (show (1:ℝ) ∈ Ioi 0 by norm_num) h
        linarith
      · have ht := hles hi measurableSet_Ioi (show Ioc (1:ℝ) x ⊆ Ioi 1 from fun _ hy => hy.1) (fun y hy => show 0 < y from zero_lt_one.trans hy)
        rw [← intervalIntegral.integral_of_le h, pos_antideriv hc hp zero_lt_one hx] at ht
        linarith
    · rintro ⟨m,hm⟩
      refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (m - P 1) 1
        (fun t : ℝ => hInt zero_lt_one) tendsto_id ?_
      filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
      have ht' : 0 < t := zero_lt_one.trans_le ht
      change (∫ x in 1..t, ‖w x‖) ≤ m - P 1
      rw [intervalIntegral.integral_of_le ht, hn zero_lt_one, ← intervalIntegral.integral_of_le ht,
        pos_antideriv hc hp zero_lt_one ht']
      exact sub_le_sub_right (hm ⟨t,ht',rfl⟩) _

lemma oma_endpoint {w J : ℝ → ℝ} {e : ℝ} (he : e = 1 ∨ e = -1) (hJ : BijOn J (Ioi 0) (Ioi 0))
    (hc : ContinuousOn w (Ioi 0)) (hw : ∀ x > 0, 0 < w x) (hdJ : ∀ x > 0, HasDerivAt J (e*w x) x) :
    IntegrableOn w (Ioo 0 1) ↔ ¬ IntegrableOn w (Ioi 1) := by
  rcases he with rfl|rfl
  · obtain ⟨hl,hu⟩ := pos_bdd_primitive hc hw (fun x hx => by simpa using hdJ x hx)
    rw [hl,hu,hJ.image_eq]
    exact iff_of_true bddBelow_Ioi (not_bddAbove_Ioi _)
  · have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun y => -J y) (w x) x := by
      have hh := (hdJ x hx).neg
      change HasDerivAt (fun y => -J y) (-(-1*w x)) x at hh
      simpa only [neg_mul,one_mul,neg_neg] using hh
    obtain ⟨hl,hu⟩ := pos_bdd_primitive hc hw hd
    rw [hl,hu,pos_neg_bdd,pos_neg_bdd',hJ.image_eq]
    exact iff_of_false (not_bddAbove_Ioi _) (not_not_intro bddBelow_Ioi)

lemma oma_find_coord {w : ℝ → ℝ} (hc : ContinuousOn w (Ioi 0)) (hw : ∀ x > 0, 0 < w x)
    (h : IntegrableOn w (Ioo 0 1) ↔ ¬ IntegrableOn w (Ioi 1)) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∃ J : ℝ → ℝ, BijOn J (Ioi 0) (Ioi 0) ∧
      ∀ x > 0, HasDerivAt J (e*w x) x := by
  let P := fun u => ∫ t in 1..u, w t
  have hp : ∀ x, 0 < x → HasDerivAt P (w x) x := pos_primitive hc
  have hm := pos_primitive_mono hw hp
  obtain ⟨hl,hu⟩ := pos_bdd_primitive hc hw hp
  have hh : BddBelow (P '' Ioi 0) ↔ ¬ BddAbove (P '' Ioi 0) := by rw [← hl,← hu]; exact h
  by_cases H : BddBelow (P '' Ioi 0)
  · obtain ⟨J,hJ,hDJ⟩ := pos_ray hp (fun x hx => (hw x hx).ne') hm.injOn H (hh.mp H)
    exact ⟨1,Or.inl rfl,J,hJ,by simpa using hDJ⟩
  · have H' : BddAbove (P '' Ioi 0) := by by_contra H'; exact H (hh.mpr H')
    have hp' (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x => -P x) (-1*w x) x := by
      have hd := (hp x hx).neg
      change HasDerivAt (fun x => -P x) (-w x) x at hd
      simpa only [neg_mul,one_mul] using hd
    have hm' : StrictAntiOn (fun x => -P x) (Ioi 0) := fun x hx y hy he => neg_lt_neg (hm hx hy he)
    refine ⟨-1,Or.inr rfl,pos_ray hp' (fun x hx => mul_ne_zero (by norm_num) (hw x hx).ne') hm'.injOn (pos_neg_bdd.mpr H') ?_⟩
    exact fun hb => H (pos_neg_bdd'.mp hb)

lemma pos_orientation {J p : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt J (p x) x)
    (hn : ∀ x, 0 < x → p x ≠ 0) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ x, 0 < x → p x = e * |p x| := by
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioi (0:ℝ))
    (fun x hx => (hd x hx).hasDerivWithinAt) hn with h|h
  · exact ⟨-1,Or.inr rfl,fun x hx => by simp [abs_of_neg (h x hx)]⟩
  · exact ⟨1,Or.inl rfl,fun x hx => by simp [abs_of_pos (h x hx)]⟩

lemma iterated_two (F : ℝ → ℝ) : iteratedDeriv 2 F = deriv (deriv F) := by
  simp [iteratedDeriv_succ]

lemma oma_sign_cancel {e a b : ℝ} (he : e = 1 ∨ e = -1) : a*(e*b)⁻¹ = e*(a/b) := by
  rcases he with rfl|rfl <;> simp [div_eq_mul_inv]

lemma oma_forward_chart {A B J h w : ℝ → ℝ} {e : ℝ} (he : e = 1 ∨ e = -1)
    (hJ : MapsTo J (Ioi 0) (Ioi 0)) (hInv : ∀ x > 0, h (J x) = x)
    (hw : ∀ x > 0, 0 < w x) (hc : ContinuousOn w (Ioi 0))
    (hdJ : ∀ x > 0, HasDerivAt J (e * w x) x) (hB : B = A ∘ h)
    (hdB : ∀ x > 0, DifferentiableAt ℝ B x) (hddB : ∀ x > 0, DifferentiableAt ℝ (deriv B) x)
    (hpB : ∀ x > 0, 0 < deriv (deriv B) x) : ContDiffOn ℝ 1 A (Ioi 0) ∧
    ∀ x > 0, DifferentiableAt ℝ (fun u => deriv A u / w u) x ∧ 0 < deriv (fun u => deriv A u / w u) x := by
  have D (x : ℝ) (hx : 0 < x) : HasDerivAt A (deriv B (J x) * (e*w x)) x := by
    apply ((hdB (J x) (hJ hx)).hasDerivAt.comp x (hdJ x hx)).congr_of_eventuallyEq
    filter_upwards [pos_event hx] with y hy
    change A y = B (J y)
    simp [hB,hInv y hy]
  constructor
  · apply pos_diff_one.mpr
    refine ⟨fun x hx => (D x hx).differentiableAt,?_⟩
    have hh := ((pos_continuous fun x hx => (hddB x hx).continuousAt).comp
      (pos_continuous fun x hx => (hdJ x hx).continuousAt) hJ).mul (continuousOn_const.mul hc : ContinuousOn (fun x => e*w x) (Ioi 0))
    exact hh.congr (fun x hx => (D x hx).deriv)
  · intro x hx
    have hq : HasDerivAt (fun u => deriv A u / w u) (deriv (deriv B) (J x) * w x) x := by
      have H := ((hddB (J x) (hJ hx)).hasDerivAt.comp x (hdJ x hx)).const_mul e
      refine (H.congr_deriv ?_).congr_of_eventuallyEq ?_
      · rcases he with rfl|rfl <;> ring
      · filter_upwards [pos_event hx] with y hy
        change deriv A y / w y = e * deriv B (J y)
        rw [(D y hy).deriv]
        field_simp [(hw y hy).ne']
    exact ⟨hq.differentiableAt,by rw [hq.deriv]; exact mul_pos (hpB _ (hJ hx)) (hw x hx)⟩

lemma oma_backward_chart {A h w : ℝ → ℝ} {e : ℝ} (he : e = 1 ∨ e = -1)
    (hh : MapsTo h (Ioi 0) (Ioi 0))
    (hw : ∀ x > 0, 0 < w x) (hDh : ∀ s > 0, HasDerivAt h ((e*w (h s))⁻¹) s)
    (hA : ContDiffOn ℝ 1 A (Ioi 0))
    (hq : ∀ x > 0, DifferentiableAt ℝ (fun u => deriv A u / w u) x ∧ 0 < deriv (fun u => deriv A u / w u) x) :
    ∀ s > 0, DifferentiableAt ℝ (A ∘ h) s ∧ DifferentiableAt ℝ (deriv (A ∘ h)) s ∧
      0 < iteratedDeriv 2 (A ∘ h) s := by
  let q := fun u => deriv A u / w u
  have D (s : ℝ) (hs : 0 < s) : HasDerivAt (A ∘ h) (e*q (h s)) s :=
    (((pos_diff_one.mp hA).1 (h s) (hh hs)).hasDerivAt.comp s (hDh s hs)).congr_deriv (oma_sign_cancel he)
  intro s hs
  have H : HasDerivAt (deriv (A ∘ h)) (deriv q (h s) / w (h s)) s := by
    have H := (((hq (h s) (hh hs)).1).hasDerivAt.comp s (hDh s hs)).const_mul e
    refine (H.congr_deriv ?_).congr_of_eventuallyEq ?_
    · change e * (deriv q (h s) * (e * w (h s))⁻¹) = _
      rw [oma_sign_cancel he]
      rcases he with rfl|rfl <;> ring
    · filter_upwards [pos_event hs] with t ht
      exact (D t ht).deriv
  exact ⟨(D s hs).differentiableAt,H.differentiableAt,by rw [iterated_two,H.deriv]; exact div_pos (hq _ (hh hs)).2 (hw _ (hh hs))⟩

lemma oma_profile_log {f : ℝ → ℝ} {n : ℕ} (hf : HasDerivatives f n) (hn : 0 < n)
    {h : ℝ → ℝ} (hb : BijOn h (Ioi 0) (Ioi 0)) :
    let F := fun y : ℝ => f (-Real.exp y)
    let L := Real.log ∘ h
    Differentiable ℝ F ∧ BijOn L (Ioi 0) univ ∧
    EqOn (fun s => profile f 0 (h s)) (F ∘ L) (Ioi 0) ∧
    EqOn (fun s => profile f 1 (h s)) (fun s => -deriv F (L s)) (Ioi 0) := by
  dsimp
  have hD (x : ℝ) : DifferentiableAt ℝ f (-Real.exp x) := by
    simpa using hf 0 hn (-Real.exp x) (neg_neg_of_pos (Real.exp_pos x))
  refine ⟨fun x => (hD x).comp x (Real.differentiableAt_exp.neg), ⟨mapsTo_univ ..,?_,?_⟩, ?_,?_⟩
  · intro x hx y hy hxy
    exact hb.injOn hx hy (Real.log_injOn_pos (hb.mapsTo hx) (hb.mapsTo hy) hxy)
  · intro y _
    obtain ⟨x,hx,hxy⟩ := hb.surjOn (show Real.exp y ∈ Ioi 0 from Real.exp_pos y)
    exact ⟨x,hx,by simp [hxy]⟩
  · intro x hx
    simp [profile,Real.exp_log (hb.mapsTo hx)]
  · intro x hx
    let z := Real.log (h x)
    have hd : HasDerivAt (fun y => f (-Real.exp y)) (deriv f (-Real.exp z) * -Real.exp z) z :=
      (hD z).hasDerivAt.comp z (Real.hasDerivAt_exp z).neg
    simp only [profile,pow_one,iteratedDeriv_one]
    change h x * deriv f (-h x) = -deriv (fun y => f (-Real.exp y)) z
    rw [hd.deriv]
    dsimp [z]
    rw [Real.exp_log (hb.mapsTo hx)]
    ring

lemma oma_second_transfer {F G : ℝ → ℝ} {x : ℝ} (he : F =ᶠ[𝓝 x] G)
    (h : DifferentiableAt ℝ F x ∧ DifferentiableAt ℝ (deriv F) x ∧ 0 < iteratedDeriv 2 F x) :
    DifferentiableAt ℝ G x ∧ DifferentiableAt ℝ (deriv G) x ∧ 0 < deriv (deriv G) x := by
  refine ⟨he.differentiableAt_iff.mp h.1,he.deriv.differentiableAt_iff.mp h.2.1,?_⟩
  rw [← he.deriv.deriv.eq_of_nhds]
  simpa [iterated_two] using h.2.2

lemma oma_exp_regular {h : ℝ → ℝ} (hbij : BijOn h (Ioi 0) (Ioi 0))
    (hL : (∀ x > 0, DifferentiableAt ℝ (Real.log ∘ h) x ∧ deriv (Real.log ∘ h) x ≠ 0) ∧ ContinuousOn (deriv (Real.log ∘ h)) (Ioi 0)) :
    (∀ x > 0, DifferentiableAt ℝ h x ∧ deriv h x ≠ 0) ∧ ContinuousOn (deriv h) (Ioi 0) := by
  let L := Real.log ∘ h
  have H (x : ℝ) (hx : 0 < x) : HasDerivAt h (Real.exp (L x) * deriv L x) x := by
    apply ((Real.hasDerivAt_exp (L x)).comp x (hL.1 x hx).1.hasDerivAt).congr_of_eventuallyEq
    filter_upwards [pos_event hx] with y hy
    exact (Real.exp_log (hbij.mapsTo hy)).symm
  refine ⟨fun x hx => ⟨(H x hx).differentiableAt,?_⟩,?_⟩
  · rw [(H x hx).deriv]
    exact mul_ne_zero (Real.exp_pos _).ne' (hL.1 x hx).2
  · have hC : ContinuousOn L (Ioi 0) := pos_continuous fun x hx => (hL.1 x hx).1.continuousAt
    exact ((Real.continuous_exp.comp_continuousOn hC).mul hL.2).congr (fun x hx => (H x hx).deriv)
end OMA

open OMA
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_410413.main := by
  intro f n hn
  constructor
  · rintro ⟨hf,h,hb,H⟩
    obtain ⟨hF,hL,hB,hT⟩ := oma_profile_log hf hn hb
    let F := fun y : ℝ => f (-Real.exp y)
    let L := Real.log ∘ h
    let B := F ∘ L
    let T := fun s => -deriv F (L s)
    have HB (s : ℝ) (hs : 0 < s) : DifferentiableAt ℝ B s ∧ DifferentiableAt ℝ (deriv B) s ∧ 0 < deriv (deriv B) s :=
      oma_second_transfer ((pos_event hs).mono fun _ hy => hB hy) (H s hs 0 (Nat.zero_le n))
    have HT (s : ℝ) (hs : 0 < s) : DifferentiableAt ℝ T s ∧ DifferentiableAt ℝ (deriv T) s ∧ 0 < deriv (deriv T) s :=
      oma_second_transfer ((pos_event hs).mono fun _ hy => hT hy) (H s hs 1 hn)
    have ht : StrictMonoOn (deriv T) (Ioi 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi _) (pos_continuous fun s hs => (HT s hs).2.1.continuousAt)
      intro s hs
      rw [isOpen_Ioi.interior_eq] at hs
      exact (HT s hs).2.2
    obtain ⟨hdh,hch⟩ := oma_exp_regular hb (oma_log_regular (B := B) (T := T) hF hL rfl rfl
      (fun x hx => (HB x hx).1) (fun x hx => (HB x hx).2.1) (fun x hx => (HB x hx).2.2) (fun x hx => (HT x hx).1) ht)
    obtain ⟨J,hJ,hInv⟩ := pos_bij_inverse hb
    let p := fun x => (deriv h (J x))⁻¹
    have hp (x : ℝ) (hx : 0 < x) : HasDerivAt J (p x) x := by
      have hd := oma_inverse_deriv hb hInv (fun s hs => (hdh s hs).1.hasDerivAt) (fun s hs => (hdh s hs).2) (hJ.mapsTo hx)
      rwa [hInv.2 hx] at hd
    have hpn (x : ℝ) (hx : 0 < x) : p x ≠ 0 := inv_ne_zero (hdh (J x) (hJ.mapsTo hx)).2
    have hpc : ContinuousOn p (Ioi 0) := by
      apply pos_continuous
      intro x hx
      exact ((pos_cont hch (hJ.mapsTo hx)).comp (hp x hx).continuousAt).inv₀ (hdh _ (hJ.mapsTo hx)).2
    obtain ⟨e,he,hep⟩ := pos_orientation hp hpn
    let w := fun x => |p x|
    have hw (x : ℝ) (hx : 0 < x) : 0 < w x := abs_pos.mpr (hpn x hx)
    have hwc : ContinuousOn w (Ioi 0) := hpc.abs
    have hdJ (x : ℝ) (hx : 0 < x) : HasDerivAt J (e*w x) x := (hp x hx).congr_deriv (hep x hx)
    have hA (k : ℕ) (hk : k ≤ n) := oma_forward_chart (A := profile f k) he hJ.mapsTo
      (fun x hx => hInv.2 hx) hw hwc hdJ rfl
      (fun s hs => (H s hs k hk).1) (fun s hs => (H s hs k hk).2.1)
      (fun s hs => by rw [← iterated_two]; exact (H s hs k hk).2.2)
    exact ⟨hf,fun k hk => (hA k hk).1,w,hwc,hw,oma_endpoint he hJ hwc hw hdJ,fun k hk => (hA k hk).2⟩
  · rintro ⟨hf,hA,w,hwc,hw,hend,hq⟩
    obtain ⟨e,he,J,hJ,hdJ⟩ := oma_find_coord hwc hw hend
    obtain ⟨h,hh,hInv⟩ := pos_bij_inverse hJ
    have hen : e ≠ 0 := by rcases he with rfl|rfl <;> norm_num
    have hDh (s : ℝ) (hs : 0 < s) : HasDerivAt h ((e*w (h s))⁻¹) s := by
      have hd := oma_inverse_deriv hJ hInv hdJ (fun x hx => mul_ne_zero hen (hw x hx).ne') (hh.mapsTo hs)
      rwa [hInv.2 hs] at hd
    exact ⟨hf,h,hh,fun s hs k hk => oma_backward_chart he hh.mapsTo hw hDh (hA k hk) (hq k hk) s hs⟩
