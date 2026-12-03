import OMAStatements.S_mo_291812

open Set
namespace OMA.Facets
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma compactJoin {s t : Set E} (hs : IsCompact s) (ht : IsCompact t) :
    IsCompact (convexJoin ℝ s t) := by
  have eq : convexJoin ℝ s t = (fun p : E × E × ℝ => (1 - p.2.2) • p.1 + p.2.2 • p.2.1) ''
      (s ×ˢ (t ×ˢ Icc (0 : ℝ) 1)) := by
    ext x
    simp only [convexJoin, mem_iUnion, mem_image]
    constructor
    · rintro ⟨a, ha, b, hb, u, v, hu, hv, huv, hx⟩
      have he : 1-v = u := by linarith
      exact ⟨(a,b,v), ⟨ha,hb,hv,by linarith⟩, by dsimp; rw [he]; exact hx⟩
    · rintro ⟨⟨a,b,v⟩, ⟨ha,hb,hv,hv'⟩, rfl⟩
      exact ⟨a,ha,b,hb,1-v,v,by linarith,hv,by ring,rfl⟩
  rw [eq]
  exact (hs.prod (ht.prod isCompact_Icc)).image (by fun_prop)

lemma compactUnionHull {ι : Type} (S : ι → Set E) (hc : ∀ i, Convex ℝ (S i))
    (hk : ∀ i, IsCompact (S i)) (J : Finset ι) : IsCompact (convexHull ℝ (⋃ i ∈ J, S i)) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert i J hi ih =>
    rw [Finset.set_biUnion_insert]
    by_cases h₁ : (S i).Nonempty
    · by_cases h₂ : (⋃ j ∈ J, S j).Nonempty
      · rw [convexHull_union h₁ h₂, (hc i).convexHull_eq]
        exact compactJoin (hk i) ih
      · simpa [Set.not_nonempty_iff_eq_empty.mp h₂, (hc i).convexHull_eq] using hk i
    · simpa [Set.not_nonempty_iff_eq_empty.mp h₁] using ih

abbrev Params (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := (E →L[ℝ] ℝ) × ℝ

def ev (a : Params E) (x : E) : ℝ := a.1 x + a.2

lemma separating [FiniteDimensional ℝ E] {ι : Type} [Fintype ι] (S : ι → Set E)
    (hc : ∀ i, Convex ℝ (S i)) (hk : ∀ i, IsCompact (S i))
    (hd : ∀ I : Set ι, Disjoint (convexHull ℝ (⋃ i ∈ I, S i)) (convexHull ℝ (⋃ i ∈ Iᶜ, S i)))
    (I : Set ι) : ∃ d : Params E, (∀ i ∈ I, ∀ x ∈ S i, ev d x ≤ -1) ∧
      (∀ i ∉ I, ∀ x ∈ S i, 1 ≤ ev d x) := by
  classical
  have hcpt (J : Set ι) : IsCompact (convexHull ℝ (⋃ i ∈ J, S i)) := by
    simpa only [Set.Finite.mem_toFinset] using compactUnionHull S hc hk J.toFinite.toFinset
  obtain ⟨f,l,r,hl,hlr,hr⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ _) (hcpt I) (convex_convexHull ℝ _) (hcpt Iᶜ).isClosed (hd I)
  let k : ℝ := 2 / (r-l)
  have hk₀ : 0 < k := div_pos (by norm_num) (sub_pos.mpr hlr)
  have he : k * (r-l) = 2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hlr.ne')
  refine ⟨(k • f, -k * ((l+r)/2)), ?_, ?_⟩
  · intro i hi x hx
    have h := hl x (subset_convexHull ℝ _ (mem_iUnion₂.mpr ⟨i,hi,hx⟩))
    have := mul_le_mul_of_nonneg_left h.le hk₀.le
    change (k • f) x + -k * ((l+r)/2) ≤ -1
    simp only [smul_apply, smul_eq_mul]
    nlinarith
  · intro i hi x hx
    have h := hr x (subset_convexHull ℝ _ (mem_iUnion₂.mpr ⟨i,hi,hx⟩))
    have := mul_le_mul_of_nonneg_left h.le hk₀.le
    change 1 ≤ (k • f) x + -k * ((l+r)/2)
    simp only [smul_apply, smul_eq_mul]
    nlinarith

lemma evstep (a d : Params E) (s : ℝ) (x : E) : ev (a + s • d) x = ev a x + s * ev d x := by
  simp [ev, add_apply, smul_apply]
  ring

lemma evbound (a : Params E) (x : E) : |ev a x| ≤ ‖a‖ * (‖x‖ + 1) := by
  have h₁ : ‖a.1‖ ≤ ‖a‖ := norm_fst_le a
  have h₂ : ‖a.2‖ ≤ ‖a‖ := norm_snd_le a
  calc
    |ev a x| ≤ ‖a.1 x‖ + ‖a.2‖ := abs_add_le ..
    _ ≤ ‖a.1‖ * ‖x‖ + ‖a.2‖ := add_le_add (a.1.le_opNorm x) le_rfl
    _ ≤ ‖a‖ * ‖x‖ + ‖a‖ := add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)) h₂
    _ = _ := by ring

lemma evcont (x : E) : Continuous (fun a : Params E => ev a x) := by
  unfold ev
  fun_prop

lemma evsmul (s : ℝ) (a : Params E) (x : E) : ev (s • a) x = s * ev a x := by
  simp [ev, smul_apply]
  ring

lemma evseg (a : Params E) (x p : E) (t : ℝ) :
    ev a ((1-t) • p + t • x) = (1-t) * ev a p + t * ev a x := by
  simp [ev]
  ring

noncomputable def supEv (S : Set E) (a : Params E) : ℝ := sSup (ev a '' S)

lemma supAttain {S : Set E} (hk : IsCompact S) (hn : S.Nonempty) (a : Params E) :
    ∃ x ∈ S, supEv S a = ev a x ∧ ∀ y ∈ S, ev a y ≤ supEv S a := by
  obtain ⟨x,hx,he,hm⟩ := hk.exists_sSup_image_eq_and_ge hn (f := ev a) (by unfold ev; fun_prop)
  exact ⟨x,hx,he,fun y hy => by rw [supEv,he]; exact hm y hy⟩

lemma supCont {S : Set E} (hk : IsCompact S) (hn : S.Nonempty) : Continuous (supEv S) := by
  obtain ⟨R,hR⟩ := hk.isBounded.subset_closedBall (0 : E)
  have hr : ∀ x ∈ S, ‖x‖ ≤ R := by
    intro x hx
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  have hR0 : 0 ≤ R := by obtain ⟨x,hx⟩ := hn; exact (norm_nonneg _).trans (hr x hx)
  let c : NNReal := ⟨R+1, by linarith⟩
  apply LipschitzWith.continuous (K := c)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Real.dist_eq, abs_le, dist_eq_norm]
  change -((R+1)*‖a-b‖) ≤ supEv S a - supEv S b ∧ supEv S a - supEv S b ≤ (R+1)*‖a-b‖
  obtain ⟨x,hx,hax,ha⟩ := supAttain hk hn a
  obtain ⟨y,hy,hby,hb⟩ := supAttain hk hn b
  have evdiff (z : E) : ev (a-b) z = ev a z - ev b z := by
    simp [ev, sub_apply]
    ring
  have bound (z : E) (hz : z ∈ S) : |ev a z - ev b z| ≤ (R+1)*‖a-b‖ := by
    rw [← evdiff, mul_comm]
    exact (evbound _ _).trans (mul_le_mul_of_nonneg_left (by linarith [hr z hz]) (norm_nonneg _))
  constructor
  · linarith [(abs_le.mp (bound y hy)).1, ha y hy]
  · linarith [(abs_le.mp (bound x hx)).2, hb x hx]

lemma supScale {S : Set E} (hk : IsCompact S) (hn : S.Nonempty) (a : Params E) (s : ℝ) (hs : 0 ≤ s) :
    supEv S (s • a) = s * supEv S a := by
  obtain ⟨x,hx,he,hb⟩ := supAttain hk hn a
  obtain ⟨y,hy,he',hb'⟩ := supAttain hk hn (s • a)
  apply le_antisymm
  · rw [he',evsmul]
    exact mul_le_mul_of_nonneg_left (hb y hy) hs
  · rw [he, ← evsmul]
    exact hb' x hx
end

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]

lemma nearZero (g : P → ℝ) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    (D : ℝ) (hD : 0 ≤ D)
    (hd : ∀ x, 0 < g x → ∃ (d : P) (δ : ℝ), ‖d‖ ≤ D ∧ 0 < δ ∧
      ∀ s, 0 < s → s ≤ δ → g (x + s • d) ≤ g x - s)
    (a : P) (r : ℝ) (hr : 0 < r) (ha : g a < (1 / (D+1)) * r) :
    ∃ x ∈ Metric.ball a r, g x = 0 := by
  let c : ℝ := 1 / (D+1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcD : c * D < 1 := by
    dsimp [c]
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  let f := fun x : P => g x + c * dist x a
  have hf : Continuous f := hg.add (continuous_const.mul (continuous_id.dist continuous_const))
  have ham : a ∈ Metric.closedBall a r := Metric.mem_closedBall_self hr.le
  obtain ⟨x,hx,hmin⟩ := (isCompact_closedBall (x := a) (r := r)).exists_isMinOn ⟨a,ham⟩ hf.continuousOn
  have hxa : dist x a < r := by
    have hh : f x ≤ f a := hmin ham
    simp only [f, dist_self, mul_zero, add_zero] at hh
    by_contra! h
    have := mul_le_mul_of_nonneg_left h hc.le
    linarith [hn x]
  refine ⟨x,hxa,?_⟩
  by_contra h
  obtain ⟨d,δ,hdD,hδ,hdec⟩ := hd x (lt_of_le_of_ne (hn x) (Ne.symm h))
  let s := min δ ((r - dist x a) / (D+1))
  have hs : 0 < s := lt_min hδ (div_pos (sub_pos.mpr hxa) (by positivity))
  have hsδ : s ≤ δ := min_le_left ..
  have hsD : s * (D+1) ≤ r - dist x a :=
    (le_div_iff₀ (by positivity : 0 < D+1)).mp (min_le_right ..)
  have hstep : dist (x + s • d) x ≤ s * D := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    gcongr
  have hh := (dist_triangle (x + s • d) x a).trans (add_le_add hstep (le_refl (dist x a)))
  have hy : x + s • d ∈ Metric.closedBall a r := by
    apply Metric.mem_closedBall.mpr
    refine hh.trans ?_
    linarith
  have hp := mul_le_mul_of_nonneg_left hh hc.le
  have hmin' : g x + c * dist x a ≤ g (x + s • d) + c * dist (x + s • d) a := hmin hy
  have hj : c * D * s < 1 * s := mul_lt_mul_of_pos_right hcD hs
  nlinarith [hdec s hs hsδ]

lemma continuation (g : ℝ × P → ℝ) (hg : Continuous g) (c : ℝ) (hc : 0 < c)
    (hnear : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : P, g (t,a) < c * (1/2) →
      ∃ x ∈ Metric.ball a (1/2), g (t,x) = 0)
    (hscale : ∀ t (a : P) (s : ℝ), 0 < s → g (t,a) = 0 → g (t,s • a) = 0)
    (hstart : ∃ a : P, a ≠ 0 ∧ g (0,a) = 0) : ∃ a : P, a ≠ 0 ∧ g (1,a) = 0 := by
  have normalize (t : ℝ) (x : P) (hx : x ≠ 0) (hz : g (t,x) = 0) :
      ∃ y : P, ‖y‖ = 1 ∧ g (t,y) = 0 := by
    have h : 0 < ‖x‖ := norm_pos_iff.mpr hx
    refine ⟨‖x‖⁻¹ • x, ?_, hscale _ _ _ (inv_pos.mpr h) hz⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']
  let T := Prod.fst '' (((Icc (0 : ℝ) 1) ×ˢ Metric.sphere (0 : P) 1) ∩ {x | g x = 0})
  have memT (t : ℝ) : t ∈ T ↔ t ∈ Icc (0 : ℝ) 1 ∧ ∃ a : P, ‖a‖ = 1 ∧ g (t,a) = 0 := by
    constructor
    · rintro ⟨⟨u,a⟩, ⟨⟨hu,ha⟩,hg'⟩,rfl⟩
      exact ⟨hu,a,by simpa using ha,hg'⟩
    · rintro ⟨ht,a,ha,hg'⟩
      exact ⟨(t,a),⟨⟨ht,by simpa using ha⟩,hg'⟩,rfl⟩
  have ht : IsClosed T :=
    (((isCompact_Icc.prod (isCompact_sphere _ _)).inter_right (isClosed_eq hg continuous_const)).image
      continuous_fst).isClosed
  let U : Set ℝ := ⋃ a : {a : P // ‖a‖ = 1}, {t | g (t,a.1) < c * (1/2)}
  have hu : IsOpen U := isOpen_iUnion fun a => isOpen_lt
    (hg.comp (continuous_id.prodMk continuous_const)) continuous_const
  have htu : T ⊆ U := by
    intro t ht'
    obtain ⟨_,a,ha,hz⟩ := (memT t).mp ht'
    refine mem_iUnion.mpr ⟨⟨a,ha⟩,?_⟩
    change g (t,a) < _
    rw [hz]
    positivity
  have hut : U ∩ Icc (0 : ℝ) 1 ⊆ T := by
    rintro t ⟨htU,htI⟩
    obtain ⟨a,ha⟩ := mem_iUnion.mp htU
    obtain ⟨x,hx,hz⟩ := hnear t htI a.1 ha
    have hne : x ≠ 0 := by
      rintro rfl
      have hh : dist (0 : P) a.1 < 1/2 := hx
      rw [dist_zero_left, a.2] at hh
      norm_num at hh
    exact (memT t).mpr ⟨htI,normalize t x hne hz⟩
  obtain ⟨a,ha,hz⟩ := hstart
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have h0u := htu ((memT 0).mpr ⟨h0,normalize 0 a ha hz⟩)
  have hcover : Icc (0 : ℝ) 1 ⊆ T ∪ Uᶜ := by
    intro t hi
    by_cases h : t ∈ U
    · exact Or.inl (hut ⟨h,hi⟩)
    · exact Or.inr h
  have hdj : Disjoint T Uᶜ := disjoint_left.mpr fun _ hx hy => hy (htu hx)
  rcases ((isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_Icc).mp isPreconnected_Icc)
      T Uᶜ ht hu.isClosed_compl hcover hdj with h | h
  · obtain ⟨_,x,hx,hxz⟩ := (memT 1).mp (h h1)
    exact ⟨x,by rintro rfl; simp at hx,hxz⟩
  · exact False.elim (h h0 h0u)
end

section
variable {ι : Type}

def missed (J : Set ι) [DecidablePred (· ∈ J)] (w : ι → ℝ) : ι → ℝ :=
  fun i => max (w i) (if i ∈ J then -w i else 0)

lemma missed_nonneg (J : Set ι) [DecidablePred (· ∈ J)] (w : ι → ℝ) (i : ι) :
    0 ≤ missed J w i := by
  unfold missed
  split_ifs with hi
  · by_cases h : 0 ≤ w i
    · exact h.trans (le_max_left ..)
    · exact (neg_nonneg.mpr (le_of_not_ge h)).trans (le_max_right ..)
  · exact le_max_right ..

variable [Fintype ι]

lemma missed_zero (J : Set ι) [DecidablePred (· ∈ J)] (w : ι → ℝ) :
    ‖missed J w‖ = 0 ↔ (∀ i, w i ≤ 0) ∧ (∀ i ∈ J, w i = 0) := by
  rw [le_antisymm_iff, and_iff_left (norm_nonneg _), pi_norm_le_iff_of_nonneg (le_refl 0)]
  simp only [Real.norm_eq_abs, abs_of_nonneg (missed_nonneg J w _)]
  constructor
  · intro h
    refine ⟨fun i => (le_max_left ..).trans (h i), ?_⟩
    intro i hi
    have h' := (max_le_iff.mp (h i))
    rw [if_pos hi] at h'
    linarith [h'.1,h'.2]
  · rintro ⟨h,h'⟩ i
    exact max_le (h i) (by split_ifs with hi <;> simp_all)

lemma descent (J : Set ι) [DecidablePred (· ∈ J)] (w y : ι → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (s : ℝ) (hs : 0 ≤ s)
    (hmove : ∀ i, |y i - w i| ≤ s * B)
    (hneg : ∀ i, 0 < w i → y i ≤ w i - s)
    (hpos : ∀ i, w i ≤ 0 → w i + s ≤ y i)
    (R : ℝ) (hR : ‖missed J w‖ ≤ R) (hsmall : s * (B+1) ≤ R) :
    ‖missed J y‖ ≤ R - s := by
  have hRs : 0 ≤ R - s := by nlinarith
  have hle (i : ι) : missed J w i ≤ R := by
    have h := (norm_le_pi_norm (missed J w) i).trans hR
    simpa only [Real.norm_eq_abs, abs_of_nonneg (missed_nonneg J w i)] using h
  rw [pi_norm_le_iff_of_nonneg hRs]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (missed_nonneg J y i)]
  apply max_le
  · by_cases h : 0 < w i
    · have h' : w i ≤ R := (le_max_left ..).trans (hle i)
      linarith [hneg i h]
    · linarith [(abs_le.mp (hmove i)).2]
  · split_ifs with hi
    · by_cases h : 0 < w i
      · linarith [(abs_le.mp (hmove i)).1]
      · have h' := (max_le_iff.mp (hle i)).2
        rw [if_pos hi] at h'
        linarith [hpos i (le_of_not_gt h)]
    · exact hRs
end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
lemma transport {ι : Type} [Fintype ι] (S : ι → Set E) (hc : ∀ i, Convex ℝ (S i))
    (hk : ∀ i, IsCompact (S i)) (p : ι → E) (hp : ∀ i, p i ∈ S i)
    (d : Set ι → Params E) (hd : ∀ I, (∀ i ∈ I, ∀ x ∈ S i, ev (d I) x ≤ -1) ∧
      (∀ i ∉ I, ∀ x ∈ S i, 1 ≤ ev (d I) x)) (J : Set ι)
    (hstart : ∃ a : Params E, a ≠ 0 ∧ (∀ i, ev a (p i) ≤ 0) ∧ ∀ i ∈ J, ev a (p i) = 0) :
    ∃ a : Params E, a ≠ 0 ∧ (∀ i, supEv (S i) a ≤ 0) ∧ ∀ i ∈ J, supEv (S i) a = 0 := by
  classical
  have hnon (i : ι) : (S i).Nonempty := ⟨p i,hp i⟩
  let H (q : ℝ × Params E) (i : ι) : ℝ := (1-q.1) * ev q.2 (p i) + q.1 * supEv (S i) q.2
  let g (q : ℝ × Params E) : ℝ := ‖missed J (H q)‖
  have hH (i : ι) : Continuous (fun q => H q i) := by
    unfold H
    exact ((continuous_const.sub continuous_fst).mul ((evcont (p i)).comp continuous_snd)).add
      (continuous_fst.mul ((supCont (hk i) (hnon i)).comp continuous_snd))
  have hg : Continuous g := by
    apply Continuous.norm
    apply continuous_pi
    intro i
    change Continuous (fun q => max (H q i) (if i ∈ J then -H q i else 0))
    split_ifs
    · exact (hH i).max (hH i).neg
    · exact (hH i).max continuous_const
  have hscale (t : ℝ) (a : Params E) (s : ℝ) (hs : 0 < s) :
      g (t,a) = 0 → g (t,s • a) = 0 := by
    have h (i : ι) : H (t,s • a) i = s * H (t,a) i := by
      simp only [H, evsmul, supScale (hk i) (hnon i) a s hs.le]
      ring
    intro hz
    obtain ⟨h₁,h₂⟩ := (missed_zero J _).mp hz
    apply (missed_zero J _).mpr
    exact ⟨fun i => by rw [h]; exact mul_nonpos_of_nonneg_of_nonpos hs.le (h₁ i),
      fun i hi => by rw [h,h₂ i hi,mul_zero]⟩
  have att (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (a : Params E) (i : ι) :
      ∃ z ∈ S i, H (t,a) i = ev a z ∧
        ∀ x ∈ S i, ev a ((1-t) • p i + t • x) ≤ H (t,a) i := by
    obtain ⟨x,hx,he,hb⟩ := supAttain (hk i) (hnon i) a
    have h : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    refine ⟨(1-t) • p i + t • x, hc i (hp i) hx h ht.1 (by ring), ?_, ?_⟩
    · simp only [H,evseg,he]
    · intro y hy
      rw [evseg]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb y hy) ht.1)
  have att' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (a : Params E) (i : ι) :
      ∃ x ∈ S i, H (t,a) i = ev a ((1-t) • p i + t • x) := by
    obtain ⟨x,hx,he,_⟩ := supAttain (hk i) (hnon i) a
    exact ⟨x,hx,by simp only [H,evseg,he]⟩
  let : Fintype (Set ι) := Fintype.ofFinite _
  let D : ℝ := ∑ I : Set ι, ‖d I‖
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hdD (I : Set ι) : ‖d I‖ ≤ D :=
    Finset.single_le_sum (fun J _ => norm_nonneg (d J)) (Finset.mem_univ I)
  have hk' : IsCompact (⋃ i, S i) := isCompact_iUnion hk
  obtain ⟨R',hR'⟩ := hk'.isBounded.subset_closedBall (0 : E)
  let R := max R' 0
  have hR (i : ι) (x : E) (hx : x ∈ S i) : ‖x‖ ≤ R :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR' (mem_iUnion.mpr ⟨i,hx⟩) : ‖x‖ ≤ R').trans
      (le_max_left ..)
  let B := D * (R+1)
  have hB : 0 ≤ B := mul_nonneg hD (by linarith [le_max_right R' (0:ℝ)])
  have eb (I : Set ι) (i : ι) (x : E) (hx : x ∈ S i) : |ev (d I) x| ≤ B :=
    (evbound _ _).trans (mul_le_mul (hdD I) (by linarith [hR i x hx]) (by positivity) hD)
  have hnear (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (a : Params E)
      (ha : g (t,a) < (1 / (D+1)) * (1/2)) : ∃ x ∈ Metric.ball a (1/2), g (t,x) = 0 := by
    apply nearZero (fun x => g (t,x)) (hg.comp (continuous_const.prodMk continuous_id))
      (fun _ => norm_nonneg _) D hD _ a _ (by norm_num) ha
    intro x hx
    let I : Set ι := {i | 0 < H (t,x) i}
    let v := d I
    refine ⟨v,g (t,x)/(B+1),hdD I,div_pos hx (by positivity),?_⟩
    intro s hs hsδ
    have hsmall := (le_div_iff₀ (by positivity : 0 < B+1)).mp hsδ
    apply descent J (H (t,x)) (H (t,x+s • v)) B hB s hs.le _ _ _ _ le_rfl hsmall
    · intro i
      obtain ⟨z,hz,he⟩ := att' t ht x i
      obtain ⟨y,hy,he'⟩ := att' t ht (x+s • v) i
      let z' := (1-t) • p i + t • z
      let y' := (1-t) • p i + t • y
      have hz' : z' ∈ S i := hc i (hp i) hz (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hy' : y' ∈ S i := hc i (hp i) hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
      obtain ⟨_,_,_,hl⟩ := att t ht (x+s • v) i
      obtain ⟨_,_,_,hu⟩ := att t ht x i
      have hl' := hl z hz
      have hu' := hu y hy
      rw [evstep, ← he] at hl'
      rw [evstep] at he'
      rw [abs_le]
      constructor
      · have := mul_le_mul_of_nonneg_left (abs_le.mp (eb I i z' hz')).1 hs.le
        linarith only [this,hl']
      · have := mul_le_mul_of_nonneg_left (abs_le.mp (eb I i y' hy')).2 hs.le
        linarith only [this,hu',he']
    · intro i hi
      obtain ⟨y,hy,he⟩ := att' t ht (x+s • v) i
      obtain ⟨_,_,_,hu⟩ := att t ht x i
      have hy' := hc i (hp i) hy (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1)
      have hh := mul_le_mul_of_nonneg_left ((hd I).1 i hi _ hy') hs.le
      rw [evstep] at he
      linarith only [he,hu y hy,hh]
    · intro i hi
      obtain ⟨z,hz,he⟩ := att' t ht x i
      obtain ⟨_,_,_,hl⟩ := att t ht (x+s • v) i
      have hz' := hc i (hp i) hz (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1)
      have hh := mul_le_mul_of_nonneg_left ((hd I).2 i (not_lt_of_ge hi) _ hz') hs.le
      have hl' := hl z hz
      rw [evstep, ← he] at hl'
      linarith only [hl',hh]
  obtain ⟨a,ha,ha₁,ha₂⟩ := hstart
  have hz : g (0,a) = 0 := (missed_zero J _).mpr (by simpa [H] using And.intro ha₁ ha₂)
  obtain ⟨b,hb,hbz⟩ := continuation g hg _ (by positivity) hnear hscale ⟨a,ha,hz⟩
  exact ⟨b,hb,by simpa [H] using (missed_zero J _).mp hbz⟩

lemma aiOfSep {ι : Type} (p : ι → E)
    (hsep : ∀ I : Set ι, ∃ d : Params E, (∀ i ∈ I, ev d (p i) ≤ -1) ∧
      (∀ i ∉ I, 1 ≤ ev d (p i))) : AffineIndependent ℝ p := by
  classical
  rw [affineIndependent_iff]
  intro s w hws hwp j hj
  let I := {i | w i < 0}
  obtain ⟨d,hd₁,hd₂⟩ := hsep I
  have hbound (i : ι) : |w i| ≤ w i * ev d (p i) := by
    by_cases hi : w i < 0
    · have he := mul_le_mul_of_nonpos_left (hd₁ i hi) hi.le
      simpa [abs_of_neg hi] using he
    · have he := mul_le_mul_of_nonneg_left (hd₂ i hi) (le_of_not_gt hi)
      simpa [abs_of_nonneg (le_of_not_gt hi)] using he
  have hs : ∑ i ∈ s, w i * ev d (p i) = 0 := by
    have h := congrArg d.1 hwp
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h
    simp only [ev, mul_add, Finset.sum_add_distrib, h, zero_add, ← Finset.sum_mul, hws, zero_mul]
  have hh := Finset.sum_le_sum (s := s) (fun i _ => hbound i)
  rw [hs] at hh
  have hjj := Finset.single_le_sum (f := fun i => |w i|) (fun i _ => abs_nonneg (w i)) hj
  exact abs_eq_zero.mp (le_antisymm (hjj.trans hh) (abs_nonneg _))

lemma initZero {n m : ℕ} (hdim : Module.finrank ℝ E = n) (hm : n ≤ m)
    (hm' : m ≤ n+1) (p : Fin m → E) :
    ∃ a : Params E, a ≠ 0 ∧ (∀ i : Fin m, (i : ℕ) < n → ev a (p i) = 0) ∧ ∀ i, ev a (p i) ≤ 0 := by
  let L : Params E →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun a i => ev a (p (Fin.castLE hm i))
      map_add' := by intro a b; ext i; simp [ev, add_apply]; ring
      map_smul' := by intro s a; ext i; simp [ev, smul_apply]; ring }
  have hr : Module.finrank ℝ (Params E) = n + 1 := by
    rw [Module.finrank_prod, ← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    change Module.finrank ℝ (Module.Dual ℝ E) + Module.finrank ℝ ℝ = n + 1
    simp [hdim]
  have hlt : Module.finrank ℝ (Fin n → ℝ) < Module.finrank ℝ (Params E) := by simp [hr]
  have hh : ∃ a, a ∈ LinearMap.ker L ∧ a ≠ 0 := by
    by_contra! h
    apply L.ker_ne_bot_of_finrank_lt hlt
    refine le_antisymm (fun a ha => ?_) bot_le
    rw [h a ha]
    exact Submodule.zero_mem _
  obtain ⟨a,ha,ha0⟩ := hh
  have ha' (i : Fin m) (hi : (i : ℕ) < n) : ev a (p i) = 0 := congrFun (LinearMap.mem_ker.mp ha) ⟨i,hi⟩
  by_cases h : ∀ i, ev a (p i) ≤ 0
  · exact ⟨a,ha0,ha',h⟩
  push Not at h
  obtain ⟨j,hj⟩ := h
  have hj' : n ≤ (j : ℕ) := by by_contra! hh; linarith [ha' j hh]
  have he (i : Fin m) : ev (-a) (p i) = -ev a (p i) := by simp [ev, neg_apply]; ring
  refine ⟨-a, neg_ne_zero.mpr ha0, fun i hi => by rw [he, ha' i hi, neg_zero], ?_⟩
  intro i
  rw [he]
  by_cases hi : (i : ℕ) < n
  · simp [ha' i hi]
  · have hji : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    rw [hji]
    linarith

lemma extractFace {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) (hdim : Module.finrank ℝ E = n)
    (S : Fin m → Set E) (f : E →L[ℝ] ℝ) (b : ℝ) (hf : f ≠ 0)
    (hbound : ∀ i x, x ∈ S i → f x ≤ b)
    (p : Fin n → E) (hp : ∀ i, p i ∈ S (Fin.castLE hm i))
    (he : ∀ i, f (p i) = b) (hi : AffineIndependent ℝ p) :
    let C := convexHull ℝ (⋃ i, S i)
    ∃ F : Set E, F.Nonempty ∧ Convex ℝ F ∧ IsExtreme ℝ C F ∧
        Module.finrank ℝ (affineSpan ℝ F).direction = n - 1 := by
  let H : Set E := f ⁻¹' {b}
  let C := convexHull ℝ (⋃ i, S i)
  let F := C ∩ H
  change ∃ F', F'.Nonempty ∧ Convex ℝ F' ∧ IsExtreme ℝ C F' ∧
        Module.finrank ℝ (affineSpan ℝ F').direction = n - 1
  have hC : ∀ x ∈ C, f x ≤ b := by
    apply convexHull_min
    · intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact hbound i x hi
    · exact (convex_Iic b).linear_preimage f.toLinearMap
  have hpF (i : Fin n) : p i ∈ F :=
    ⟨subset_convexHull ℝ _ (mem_iUnion.mpr ⟨_, hp i⟩), he i⟩
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have e : F = f.toExposed C := by
    ext x
    change (x ∈ C ∧ f x = b) ↔ (x ∈ C ∧ ∀ y ∈ C, f y ≤ f x)
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨hx,fun y hy => h ▸ hC y hy⟩
    · rintro ⟨hx,h⟩
      refine ⟨hx,le_antisymm (hC x hx) ?_⟩
      rw [← he ⟨0,hn⟩]
      exact h _ (hpF ⟨0,hn⟩).1
  have hcv : Convex ℝ F := (convex_convexHull ℝ _).inter ((convex_singleton b).linear_preimage f.toLinearMap)
  refine ⟨F,⟨_, hpF ⟨0,hn⟩⟩,hcv,?_,?_⟩
  · rw [e]
    exact ContinuousLinearMap.toExposed.isExposed.isExtreme
  have hlo := Submodule.finrank_mono (vectorSpan_mono ℝ (range_subset_iff.mpr hpF))
  have hcard := hi.finrank_vectorSpan_add_one
  rw [Fintype.card_fin] at hcard
  have hker : (affineSpan ℝ F).direction ≤ LinearMap.ker f.toLinearMap := by
    rw [direction_affineSpan, vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro z ⟨x,hx,y,hy,rfl⟩
    change f (x-y) = 0
    rw [map_sub, show f x = b from hx.2, show f y = b from hy.2, sub_self]
  have hhi := Submodule.finrank_mono hker
  have hkerdim := f.toLinearMap.finrank_range_add_finrank_ker
  have hsurj : Function.Surjective f.toLinearMap := by
    have hh : ∃ x, f x ≠ 0 := by
      by_contra! h
      exact hf (by ext x; simpa using h x)
    obtain ⟨x,hx⟩ := hh
    intro y
    refine ⟨(y / f x) • x, ?_⟩
    change f ((y / f x) • x) = y
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hdim] at hkerdim
  rw [direction_affineSpan] at hhi ⊢
  omega
end
end OMA.Facets

open OMA.Facets in
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_291812.main := by
  classical
  intro n m hn hm K hK hsep
  let E := EuclideanSpace ℝ (Fin n)
  let S : Fin m → Set E := fun i => (K i).carrier
  have hc (i : Fin m) : Convex ℝ (S i) := (K i).convex
  have hk (i : Fin m) : IsCompact (S i) := (K i).isCompact
  have hnon (i : Fin m) : (S i).Nonempty := (hK i).mono interior_subset
  choose p hp using hnon
  have hd' := separating S hc hk hsep
  choose d hd using hd'
  have hall (q : Fin m → E) (hq : ∀ i, q i ∈ S i) : AffineIndependent ℝ q :=
    aiOfSep q (fun I => ⟨d I, fun i hi => (hd I).1 i hi _ (hq i), fun i hi => (hd I).2 i hi _ (hq i)⟩)
  let : Nonempty (Fin m) := ⟨⟨0,hn.trans_le hm⟩⟩
  have hcard := (hall p hp).finrank_vectorSpan_add_one
  rw [Fintype.card_fin] at hcard
  have hdim : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  have hle := Submodule.finrank_le (vectorSpan ℝ (range p))
  have hm' : m ≤ n+1 := by omega
  let J : Set (Fin m) := {i | (i : ℕ) < n}
  obtain ⟨a,ha,ha₁,ha₂⟩ := initZero hdim hm hm' p
  obtain ⟨b,hb,hb₁,hb₂⟩ := transport S hc hk p hp d hd J ⟨a,ha,ha₂,ha₁⟩
  choose q hq he hmax using fun i => supAttain (hk i) ⟨p i,hp i⟩ b
  have hq₀ (i : Fin n) : ev b (q (Fin.castLE hm i)) = 0 :=
    (he _).symm.trans (hb₂ _ i.isLt)
  have hb₀ : b.1 ≠ 0 := by
    intro h
    have heq := hq₀ ⟨0,hn⟩
    simp [ev,h] at heq
    exact hb (Prod.ext h heq)
  exact extractFace hn hm hdim S b.1 (-b.2) hb₀
    (fun i x hx => by have he := (hmax i x hx).trans (hb₁ i); dsimp [ev] at he; linarith)
    (fun i => q (Fin.castLE hm i)) (fun i => hq _)
    (fun i => by have he := hq₀ i; dsimp [ev] at he; linarith)
    ((hall q hq).comp_embedding ⟨Fin.castLE hm, Fin.castLE_injective hm⟩)
