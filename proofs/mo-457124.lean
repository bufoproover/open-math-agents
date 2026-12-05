import OMAStatements.S_mo_457124

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace OMA
noncomputable def rr (n : ℕ) : ℝ := ((1/2 : ℝ)^n + ((1/2 : ℝ)^n)^2)/4
lemma rr_pos (n : ℕ) : 0 < rr n := by
  unfold rr
  positivity
lemma rr_step (n : ℕ) : 2 * rr (n+1) < rr n := by
  unfold rr
  rw [pow_succ]
  nlinarith [sq_pos_of_pos (pow_pos (by norm_num : (0:ℝ) < 1/2) n)]
lemma rr_le (n : ℕ) : rr n ≤ (1/2)^n := by
  have h : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp : 0 ≤ (1/2 : ℝ)^n := by positivity
  unfold rr
  nlinarith [mul_nonneg hp (sub_nonneg.mpr h)]
noncomputable def cc : ℕ → Finset ℝ
  | 0 => {0}
  | n+1 => (cc n).image (fun x => x - rr n/2) ∪ (cc n).image (fun x => x + rr n/2)
noncomputable def out : ℕ → ℝ
  | 0 => 2 * rr 0
  | n+1 => min (2 * rr (n+1)) (rr n/2)
lemma out_lt (n : ℕ) : rr n < out n := by
  cases n with
  | zero => linarith [rr_pos 0, show out 0 = 2 * rr 0 from rfl]
  | succ n => exact lt_min (by linarith [rr_pos (n+1)]) (by linarith [rr_step n])
lemma out_le (n : ℕ) : out n ≤ 2 * rr n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact min_le_left ..
lemma cc_sep (n : ℕ) : ∀ a ∈ cc n, ∀ b ∈ cc n, a ≠ b → 2 * out n ≤ |a-b| := by
  classical
  induction n with
  | zero => simp [cc]
  | succ n ih =>
    intro a ha b hb hab
    simp only [cc, Finset.mem_union, Finset.mem_image] at ha hb
    have aux (x y s t : ℝ) (hx : x ∈ cc n) (hy : y ∈ cc n)
        (hs : s = -(rr n/2) ∨ s = rr n/2) (ht : t = -(rr n/2) ∨ t = rr n/2)
        (hne : x+s ≠ y+t) : rr n ≤ |x+s-(y+t)| := by
      have hp := rr_pos n
      by_cases hxy : x = y
      · subst y
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
        · exact (hne rfl).elim
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl (by linarith))
        · exact (hne rfl).elim
      · have h : 2 * rr n < |x-y| := (by linarith [out_lt n] : 2 * rr n < 2 * out n).trans_le (ih x hx y hy hxy)
        have hs' : -(rr n/2) ≤ s ∧ s ≤ rr n/2 := by rcases hs with rfl | rfl <;> constructor <;> linarith
        have ht' : -(rr n/2) ≤ t ∧ t ≤ rr n/2 := by rcases ht with rfl | rfl <;> constructor <;> linarith
        rcases lt_abs.mp h with h | h
        · exact le_abs.mpr (Or.inl (by linarith [hs'.1, ht'.2]))
        · exact le_abs.mpr (Or.inr (by linarith [hs'.2, ht'.1]))
    apply le_trans (show 2 * out (n+1) ≤ rr n by exact (mul_le_mul_of_nonneg_left (min_le_right (2 * rr (n+1)) (rr n/2)) (by norm_num : (0:ℝ) ≤ 2)).trans (by linarith))
    rcases ha with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ <;> rcases hb with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
    · simpa only [sub_eq_add_neg] using aux x y (-(rr n/2)) (-(rr n/2)) hx hy (Or.inl rfl) (Or.inl rfl) (by simpa only [sub_eq_add_neg] using hab)
    · simpa only [sub_eq_add_neg] using aux x y (-(rr n/2)) (rr n/2) hx hy (Or.inl rfl) (Or.inr rfl) (by simpa only [sub_eq_add_neg] using hab)
    · simpa only [sub_eq_add_neg] using aux x y (rr n/2) (-(rr n/2)) hx hy (Or.inr rfl) (Or.inl rfl) (by simpa only [sub_eq_add_neg] using hab)
    · exact aux x y (rr n/2) (rr n/2) hx hy (Or.inr rfl) (Or.inr rfl) hab
lemma cc_card (n : ℕ) : (cc n).card = 2^n := by
  classical
  induction n with
  | zero => simp [cc]
  | succ n ih =>
    rw [cc, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (by intro a b h; linarith),
        Finset.card_image_of_injective _ (by intro a b h; linarith), ih, pow_succ]; omega
    · rw [Finset.disjoint_left]
      intro z hz hZ
      simp only [Finset.mem_image] at hz hZ
      obtain ⟨x,hx,he⟩ := hz
      obtain ⟨y,hy,hE⟩ := hZ
      have hp := rr_pos n
      have hn : x ≠ y := by intro h; linarith
      have h := cc_sep n x hx y hy hn
      have heq : x-y = rr n := by linarith
      rw [heq, abs_of_pos hp] at h
      linarith [out_lt n]
noncomputable def UU (n : ℕ) : Set ℝ := ⋃ c ∈ cc n, Icc (c-rr n) (c+rr n)
lemma UU_succ (n : ℕ) : UU (n+1) ⊆ UU n := by
  intro x hx
  simp only [UU, mem_iUnion, mem_Icc] at hx ⊢
  obtain ⟨c,hc,ha,hb⟩ := hx
  simp only [cc, Finset.mem_union, Finset.mem_image] at hc
  have hh := rr_step n
  rcases hc with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩ <;> exact ⟨y,hy,by linarith,by linarith⟩
lemma UU_meas (n : ℕ) : MeasurableSet (UU n) := by
  exact (cc n).measurableSet_biUnion (fun _ _ => measurableSet_Icc)
lemma UU_vol (n : ℕ) : ENNReal.ofReal (1/2) ≤ volume (UU n) := by
  classical
  have hd : (cc n : Set ℝ).PairwiseDisjoint (fun c => Icc (c-rr n) (c+rr n)) := by
    intro a ha b hb hn
    have h : 2 * rr n < |a-b| := (by linarith [out_lt n] : 2 * rr n < 2 * out n).trans_le (cc_sep n a ha b hb hn)
    rw [lt_abs] at h
    change Disjoint (Icc (a-rr n) (a+rr n)) (Icc (b-rr n) (b+rr n))
    rw [Set.disjoint_left]
    rintro x ⟨h1,h2⟩ ⟨h3,h4⟩
    rcases h with h | h <;> linarith
  rw [UU, measure_biUnion_finset hd (fun _ _ => measurableSet_Icc)]
  simp only [Real.volume_Icc, show ∀ x : ℝ, x + rr n - (x - rr n) = 2 * rr n by intro x; ring,
    Finset.sum_const, nsmul_eq_mul, cc_card, Nat.cast_pow, Nat.cast_ofNat]
  have h : (2 : ℝ)^n * (2 * rr n) ≥ 1/2 := by
    have he : (2 : ℝ)^n * (1/2)^n = 1 := by rw [← mul_pow]; norm_num
    unfold rr
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 2^n) (sq_nonneg ((1/2:ℝ)^n))]
  have hcast : (2 : ℝ≥0∞)^n = ENNReal.ofReal ((2:ℝ)^n) := by rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
  rw [hcast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h
noncomputable def KK : Set ℝ := ⋂ n, UU n
lemma KK_pos : 0 < volume KK := by
  have ha : Antitone UU := antitone_nat_of_succ_le UU_succ
  have hfin : volume (UU 0) ≠ ⊤ := by simp [UU, cc, Real.volume_Icc]
  rw [KK, ha.measure_iInter (fun i => (UU_meas i).nullMeasurableSet) ⟨0,hfin⟩]
  exact (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ)<1/2)).trans_le (le_iInf UU_vol)

lemma bump_affine (C : Finset ℝ) {r R a : ℝ} (hr : 0 < r) (hR : r < R)
    (hRR : R ≤ 2*r) (hsep : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → 2*R ≤ |c-d|) :
    ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ (∀ x, |g x| ≤ 2*(|a| * r)) ∧
      (∀ c ∈ C, ∀ x ∈ Icc (c-r) (c+r), g x = a*(x-c)) := by
  classical
  let b (c : ℝ) : ContDiffBump c := ⟨r,R,hr,hR⟩
  let g (x : ℝ) := ∑ c ∈ C, b c x * (a*(x-c))
  have hzero (x c : ℝ) (h : R ≤ |x-c|) : b c x = 0 := (b c).zero_of_le_dist (by simpa [b, Real.dist_eq] using h)
  have huniq (x c d : ℝ) (hc : c ∈ C) (hd : d ∈ C) (h : |x-c| < R) (hne : d ≠ c) : R ≤ |x-d| := by
    have h₁ := hsep d hd c hc hne
    have h₂ : |d-c| ≤ |x-d| + |x-c| := by
      calc
        |d-c| = |(d-x)+(x-c)| := by congr 1; ring
        _ ≤ _ := by simpa [abs_sub_comm d x] using abs_add_le (d-x) (x-c)
    linarith
  have hg (x c : ℝ) (hc : c ∈ C) (h : |x-c| < R) : g x = b c x * (a*(x-c)) := by
    unfold g
    refine Finset.sum_eq_single c (fun d hd hn => ?_) (fun hn => (hn hc).elim)
    rw [hzero x d (huniq x c d hc hd h hn), zero_mul]
  refine ⟨g, ?_, ?_, ?_⟩
  · have hd (c : ℝ) : Differentiable ℝ (fun x : ℝ => b c x * (a*(x-c))) := by
      have hb : ContDiff ℝ 1 (b c) := by simpa using (b c).contDiff (n := 1)
      have hbd : Differentiable ℝ (b c) := hb.differentiable (by simp)
      exact hbd.mul (by fun_prop)
    have e : (∑ c ∈ C, fun x : ℝ => b c x * (a*(x-c))) = g := by
      funext x
      simp only [g, Finset.sum_apply]
    rw [← e]
    exact Differentiable.sum (fun c _ => hd c)
  · intro x
    by_cases h : ∃ c ∈ C, |x-c| < R
    · obtain ⟨c,hc,h⟩ := h
      rw [hg x c hc h, abs_mul, abs_mul, abs_of_nonneg (b c).nonneg]
      calc
        _ ≤ 1 * (|a| * |x-c|) := mul_le_mul_of_nonneg_right (b c).le_one (by positivity)
        _ ≤ _ := by
          rw [one_mul, ← mul_assoc, mul_comm 2 |a|, mul_assoc]
          exact mul_le_mul_of_nonneg_left (h.le.trans hRR) (abs_nonneg _)
    · have he : g x = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        rw [hzero x c (le_of_not_gt fun hh => h ⟨c,hc,hh⟩), zero_mul]
      rw [he, abs_zero]
      positivity
  · intro c hc x hx
    have h : |x-c| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h₁ : b c x = 1 := (b c).one_of_mem_closedBall (by simpa [b, Metric.mem_closedBall, Real.dist_eq] using h)
    rw [hg x c hc (h.trans_lt hR), h₁, one_mul]

abbrev P := ℝ × ℝ
noncomputable def shear (g : ℝ → ℝ) (hg : Measurable g) : P ≃ᵐ P where
  toFun p := (p.1,p.2+g p.1)
  invFun p := (p.1,p.2-g p.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by change Measurable (fun p : P => (p.1,p.2+g p.1)); fun_prop
  measurable_invFun := by change Measurable (fun p : P => (p.1,p.2-g p.1)); fun_prop
lemma shear_mp (g : ℝ → ℝ) (hg : Measurable g) : MeasurePreserving (shear g hg) volume volume := by
  exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (show Measurable (fun p : P => p.2 + g p.1) by fun_prop)
    (Filter.Eventually.of_forall fun x => (measurePreserving_add_right volume (g x)).map_eq)
lemma shear_diff (g : ℝ → ℝ) (hg : Differentiable ℝ g) : Differentiable ℝ (shear g hg.continuous.measurable) := by
  change Differentiable ℝ (fun p : P => (p.1,p.2+g p.1))
  fun_prop
lemma eq_meas_image {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {e : α ≃ᵐ β} (h : MeasurePreserving e μ ν) (s : Set α) :
    ν (e '' s) = μ s := by
  rw [e.image_eq_preimage_symm]
  exact h.symm.measure_preimage_emb e.symm.measurableEmbedding s
lemma eq_null_image {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {e : α ≃ᵐ β} (h : MeasurePreserving e μ ν) {s : Set α}
    (hs : NullMeasurableSet s μ) : NullMeasurableSet (e '' s) ν := by
  rw [e.image_eq_preimage_symm]
  exact hs.preimage h.symm.quasiMeasurePreserving

structure G where
  e : P ≃ᵐ P
  diff : Differentiable ℝ e
  mp : MeasurePreserving e volume volume
noncomputable def G.mul (g h : G) : G := ⟨g.e.trans h.e, h.diff.comp g.diff, h.mp.comp g.mp⟩
noncomputable def G.one : G := ⟨MeasurableEquiv.refl P, differentiable_id, MeasurePreserving.id volume⟩
noncomputable def G.sh (g : ℝ → ℝ) (hg : Differentiable ℝ g) : G :=
  ⟨shear g hg.continuous.measurable, shear_diff g hg, shear_mp g _⟩
noncomputable def G.swap : G :=
  ⟨MeasurableEquiv.prodComm, differentiable_snd.prodMk differentiable_fst, Measure.measurePreserving_swap⟩

noncomputable def HH (n m : ℕ) : Set P := UU n ×ˢ (cc m : Set ℝ)
noncomputable def VV (n m : ℕ) : Set P := (cc n : Set ℝ) ×ˢ UU m
lemma turn (n m : ℕ) : ∃ g : G, VV n m ⊆ g.e '' HH n m ∧
    ∀ p : P, dist (g.e p) p ≤ max (2*rr n) (2*rr m) := by
  let a := rr m / rr n
  let b := -(rr n / rr m)
  have hn := rr_pos n
  have hm := rr_pos m
  obtain ⟨u,hu,hub,hue⟩ := bump_affine (cc n) (a := a) hn (out_lt n) (out_le n) (cc_sep n)
  obtain ⟨v,hv,hvb,hve⟩ := bump_affine (cc m) (a := b) hm (out_lt m) (out_le m) (cc_sep m)
  let g := ((G.sh u hu).mul G.swap |>.mul (G.sh v hv)).mul G.swap
  have he (p : P) : g.e p = (p.1 + v (p.2 + u p.1), p.2 + u p.1) := rfl
  have ha : a * rr n = rr m := by dsimp [a]; field_simp
  have hb : (-b) * rr m = rr n := by dsimp [b]; field_simp
  have hap : 0 ≤ a := div_nonneg hm.le hn.le
  have hbp : 0 ≤ -b := by simpa only [b, neg_neg] using div_nonneg hn.le hm.le
  have hab : a * (-b) = 1 := by dsimp [a,b]; field_simp
  refine ⟨g, ?_, ?_⟩
  · rintro ⟨c,y⟩ ⟨hc,hy⟩
    change c ∈ cc n at hc
    simp only [UU, mem_iUnion] at hy
    obtain ⟨d,hd,hy⟩ := hy
    let x := c + (-b)*(y-d)
    have hx : x ∈ Icc (c-rr n) (c+rr n) := by
      obtain ⟨hlo,hhi⟩ := hy
      have h1 := mul_le_mul_of_nonneg_left (show -rr m ≤ y-d by linarith) hbp
      have h2 := mul_le_mul_of_nonneg_left (show y-d ≤ rr m by linarith) hbp
      constructor <;> dsimp [x] <;> linarith
    have huval : u x = y-d := by
      rw [hue c hc x hx]
      calc
        a*(x-c) = (a*(-b))*(y-d) := by dsimp [x]; ring
        _ = y-d := by rw [hab, one_mul]
    refine ⟨(x,d), ⟨?_,hd⟩, ?_⟩
    · exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc,hx⟩⟩
    · rw [he]
      simp only [huval, show d+(y-d) = y by ring, hve d hd y hy]
      congr 1
      dsimp [x]
      ring
  · intro p
    rw [he, Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, add_sub_cancel_left]
    have h1 := hub p.1
    rw [abs_of_nonneg hap, ha] at h1
    have h2 := hvb (p.2 + u p.1)
    rw [← abs_neg b, abs_of_nonneg hbp, hb] at h2
    exact max_le_max h2 h1

lemma stage (n : ℕ) : ∃ g : G, HH (n+1) (n+1) ⊆ g.e '' HH n n ∧
    ∀ p : P, dist (g.e p) p ≤ 4 * (1/2)^n := by
  obtain ⟨g,hg,hgd⟩ := turn (n+1) n
  obtain ⟨h,hh,hhd⟩ := turn (n+1) (n+1)
  let t := ((g.mul G.swap).mul h).mul G.swap
  have he (p : P) : t.e p = Prod.swap (h.e (Prod.swap (g.e p))) := rfl
  refine ⟨t, ?_, ?_⟩
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨p,hp,hp'⟩ := hh (show (y,x) ∈ VV (n+1) (n+1) from ⟨hy,hx⟩)
    obtain ⟨q,hq,hq'⟩ := hg (show p.swap ∈ VV (n+1) n from ⟨hp.2, UU_succ n hp.1⟩)
    refine ⟨q,⟨UU_succ n hq.1,hq.2⟩,?_⟩
    rw [he,hq',Prod.swap_swap,hp']
    rfl
  · intro p
    have hr : rr (n+1) ≤ (1/2:ℝ)^n := by linarith [rr_step n, rr_pos (n+1), rr_le n]
    have h₁ : dist (g.e p) p ≤ 2 * (1/2)^n :=
      (hgd p).trans (max_le (by linarith) (by linarith [rr_le n]))
    have h₂ : dist (h.e (g.e p).swap) (g.e p).swap ≤ 2 * (1/2)^n :=
      (hhd _).trans (max_le (by linarith) (by linarith))
    have h₃ : dist (t.e p) (g.e p) = dist (h.e (g.e p).swap) (g.e p).swap := by
      simp only [he,Prod.dist_eq,Prod.fst_swap,Prod.snd_swap,max_comm]
    linarith [dist_triangle (t.e p) (g.e p) p]

noncomputable def LL : Set P := Icc (-(1/2)) (1/2) ×ˢ ({0} : Set ℝ)
lemma plane : ∃ F : ℕ → G, ∃ f : P → P,
    TendstoUniformly (fun n => (F n).e) f atTop ∧ KK ×ˢ KK ⊆ f '' LL := by
  classical
  choose t ht hd using stage
  let F : ℕ → G := Nat.rec G.one (fun n g => g.mul (t n))
  have hstep (p : P) (n : ℕ) : dist ((F n).e p) ((F (n+1)).e p) ≤ 4 * (1/2)^n := by
    rw [dist_comm]
    exact hd n ((F n).e p)
  have hc (p : P) := cauchySeq_of_le_geometric (1/2) 4 (by norm_num) (hstep p)
  choose f hf using fun p => cauchySeq_tendsto_of_complete (hc p)
  have hlim (p : P) (n : ℕ) : dist ((F n).e p) (f p) ≤ 8 * (1/2)^n := by
    have h := dist_le_of_le_geometric_of_tendsto (1/2) 4 (by norm_num) (hstep p) (hf p) n
    exact h.trans (by ring_nf; exact le_rfl)
  have hnine : Tendsto (fun n : ℕ => (9:ℝ) * (1/2)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 9
  have hu : TendstoUniformly (fun n => (F n).e) f atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [hnine.eventually_lt_const hε] with n hn p
    rw [dist_comm]
    exact (hlim p n).trans_lt (lt_of_le_of_lt (by linarith [show (0:ℝ) ≤ (1/2)^n by positivity]) hn)
  have him (n : ℕ) : HH n n ⊆ (F n).e '' LL := by
    induction n with
    | zero =>
      have h0 : rr 0 = 1/2 := by norm_num [rr]
      simp [HH,UU,cc,h0,LL,F,G.one]
    | succ n ih =>
      intro p hp
      obtain ⟨q,hq,rfl⟩ := ht n hp
      obtain ⟨z,hz,rfl⟩ := ih hq
      exact ⟨z,hz,rfl⟩
  have hcont : ∀ᶠ n : ℕ in atTop, Continuous ((F n).e : P → P) :=
    Filter.Eventually.of_forall (fun n => (F n).diff.continuous)
  have hclosed : IsClosed (f '' LL) :=
    ((isCompact_Icc.prod isCompact_singleton).image (hu.continuous hcont.frequently)).isClosed
  refine ⟨F,f,hu,?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  rw [← hclosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (hnine.eventually_lt_const hε).exists
  have hxn : x ∈ UU n := mem_iInter.mp hx n
  have hyn : y ∈ UU n := mem_iInter.mp hy n
  simp only [UU,mem_iUnion] at hyn
  obtain ⟨c,hc,hyc⟩ := hyn
  obtain ⟨z,hz,he⟩ := him n (show (x,c) ∈ HH n n from ⟨hxn,hc⟩)
  have hdist : dist (x,y) ((F n).e z) ≤ rr n := by
    rw [he,Prod.dist_eq]
    simp only [dist_self,Real.dist_eq]
    exact max_le (rr_pos _).le (abs_le.mpr ⟨by linarith [hyc.1],by linarith [hyc.2]⟩)
  refine ⟨f z,⟨z,hz,rfl⟩,?_⟩
  linarith [dist_triangle (x,y) ((F n).e z) (f z), hlim z n, rr_le n]

abbrev D := OMA.S_mo_457124.Space 2
noncomputable def trad : D ≃ᵐ P := MeasurableEquiv.finTwoArrow
noncomputable def tradL : D ≃L[ℝ] P := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
lemma trad_mp : MeasurePreserving trad volume volume := volume_preserving_finTwoArrow ℝ
lemma trad_diff : Differentiable ℝ trad := tradL.differentiable
lemma trad_symm_diff : Differentiable ℝ trad.symm := tradL.symm.differentiable
lemma trad_symm_uc : UniformContinuous trad.symm := tradL.symm.toContinuousLinearMap.uniformContinuous
lemma line_ball : trad.symm '' LL ⊆ OMA.S_mo_457124.unitBall 2 := by
  rintro v ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
  change y ∈ ({0} : Set ℝ) at hy
  have hy' : y = 0 := hy
  subst y
  change (∑ i : Fin 2, (trad.symm (x,0) i)^2) < 1
  rw [Fin.sum_univ_two]
  simp [trad]
  have hx' : |x| ≤ (1/2 : ℝ) := abs_le.mpr hx
  exact hx'.trans_lt (by norm_num)
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_457124.main := by
  obtain ⟨F,f,hlim,himg⟩ := OMA.plane
  let Q (n : ℕ) : OMA.D ≃ᵐ OMA.D := (OMA.trad.trans (F n).e).trans OMA.trad.symm
  let z (x : OMA.D) := OMA.trad.symm (f (OMA.trad x))
  have hQ (n : ℕ) : MeasurePreserving (Q n) volume volume :=
    OMA.trad_mp.symm.comp ((F n).mp.comp OMA.trad_mp)
  have hu : TendstoUniformlyOn (fun n => (Q n : OMA.D → OMA.D)) z atTop (OMA.S_mo_457124.unitBall 2) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuous_iff.mp OMA.trad_symm_uc ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hlim δ hδ] with n hn x hx
    exact hδ' (hn (OMA.trad x))
  refine ⟨2, by norm_num, (fun n => Q n), z, ?_, hu, ?_⟩
  · intro n
    refine ⟨(Q n).injective.injOn, ?_, ?_⟩
    · exact (OMA.trad_symm_diff.comp ((F n).diff.comp OMA.trad_diff)).differentiableOn
    · intro A _ hA
      exact ⟨OMA.eq_null_image (hQ n) hA, OMA.eq_meas_image (hQ n) A⟩
  intro hp
  have hnull : volume OMA.LL = 0 := by
    change (volume.prod volume) (Icc (-(1/2 : ℝ)) (1/2) ×ˢ ({0} : Set ℝ)) = 0
    rw [Measure.prod_prod, measure_singleton, mul_zero]
  have hA : volume (OMA.trad.symm '' OMA.LL) = 0 := (OMA.eq_meas_image OMA.trad_mp.symm _).trans hnull
  have hz := (hp _ OMA.line_ball (NullMeasurableSet.of_null hA)).2.trans hA
  have hsub : OMA.trad.symm '' (OMA.KK ×ˢ OMA.KK) ⊆ z '' (OMA.trad.symm '' OMA.LL) := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨q,hq,rfl⟩ := himg hp
    exact ⟨OMA.trad.symm q,⟨q,hq,rfl⟩,by simp [z]⟩
  have hp' : 0 < volume (OMA.KK ×ˢ OMA.KK) := by
    change 0 < (volume.prod volume) (OMA.KK ×ˢ OMA.KK)
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos_iff.mpr ⟨OMA.KK_pos, OMA.KK_pos⟩
  have hpos : 0 < volume (OMA.trad.symm '' (OMA.KK ×ˢ OMA.KK)) := by
    rwa [OMA.eq_meas_image OMA.trad_mp.symm]
  exact (ne_of_gt (hpos.trans_le (measure_mono hsub))) hz
