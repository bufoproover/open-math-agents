import OMAStatements.S_mo_293843

namespace OMA.S_mo_293843
open Set Filter Function Metric MeasureTheory Topology
open scoped Topology ENNReal NNReal Cardinal RealInnerProductSpace

def Missing (N : ℕ) : Set ℝ := ⋃ d : Fin 10, Real.ofDigits '' {a : ℕ → Fin 10 | ∀ j, N ≤ j → a j ≠ d}

lemma missing_compact (N : ℕ) : IsCompact (Missing N) := by
  apply isCompact_iUnion
  intro d
  apply IsCompact.image _ Real.continuous_ofDigits
  apply IsClosed.isCompact
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun j => isClosed_iInter fun hj => ?_
  change IsClosed ((fun a : ℕ → Fin 10 => a j) ⁻¹' {x : Fin 10 | x ≠ d})
  exact (isClosed_discrete _).preimage (continuous_apply j)

lemma missing_mono {M N : ℕ} (h : M ≤ N) : Missing M ⊆ Missing N := by
  intro x hx
  obtain ⟨d,a,ha,rfl⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨d,a,fun j hj => ha j (h.trans hj),rfl⟩

lemma missing_bad {x : ℝ} (hx : x ∈ Ico 0 1) (h : Abnormal x) : ∃ N, x ∈ Missing N := by
  simp only [Abnormal, abs_of_nonneg hx.1, Int.fract_eq_self.2 hx] at h
  push Not at h
  obtain ⟨d,N,h⟩ := h
  exact ⟨N,mem_iUnion.2 ⟨d,Real.digits x 10,fun n hn => h n hn,Real.ofDigits_digits (by decide) hx⟩⟩

def ThinCover {X : Type} [PseudoEMetricSpace X] (s : Set X) (b : ℕ) : Prop :=
  ∃ C : ℕ, ∃ L : ℝ, 0 ≤ L ∧ ∀ n : ℕ,
    ∃ (ι : Type) (inst : Fintype ι), @Fintype.card ι inst ≤ C * b^n ∧
      ∃ T : ι → Set X, s ⊆ ⋃ i, T i ∧ ∀ i, ediam (T i) ≤ ENNReal.ofReal (L * (1/10 : ℝ)^n)

lemma missing_cover (N : ℕ) : ThinCover (Missing N) 9 := by
  classical
  refine ⟨10*10^N, 1, by norm_num, fun n => ?_⟩
  let ι := Σ d : Fin 10, (Fin N → Fin 10) × (Fin n → {e : Fin 10 // e ≠ d})
  let T : ι → Set ℝ := fun p => Real.ofDigits '' {a : ℕ → Fin 10 |
    (∀ i : Fin N, a i = p.2.1 i) ∧ (∀ i : Fin n, a (N+i) = (p.2.2 i).val)}
  have hc (d : Fin 10) : Fintype.card {e : Fin 10 // e ≠ d} = 9 := by
    have h := Fintype.card_subtype_compl (p := fun e : Fin 10 => e = d)
    simpa using h
  refine ⟨ι, inferInstance, ?_, T, ?_, ?_⟩
  · simp [ι, hc, mul_assoc]
  · intro x hx
    obtain ⟨d,a,ha,rfl⟩ := mem_iUnion.1 hx
    apply mem_iUnion.2
    exact ⟨⟨d,fun i => a i,fun i => ⟨a (N+i), ha _ (by omega)⟩⟩,a,⟨fun _ => rfl,fun _ => rfl⟩,rfl⟩
  · intro p
    refine ediam_le_iff.2 ?_
    rintro _ ⟨a,ha,rfl⟩ _ ⟨c,hh,rfl⟩
    have h := Real.abs_ofDigits_sub_ofDigits_le (x := a) (y := c) (n := N+n) (by
      intro i hi
      by_cases h : i < N
      · exact (ha.1 ⟨i,h⟩).trans (hh.1 ⟨i,h⟩).symm
      · let j : Fin n := ⟨i-N, by omega⟩
        simpa [j, Nat.add_sub_of_le (Nat.le_of_not_gt h)] using (ha.2 j).trans (hh.2 j).symm)
    rw [edist_dist, Real.dist_eq, one_mul]
    apply ENNReal.ofReal_le_ofReal
    refine h.trans ?_
    rw [one_div, inv_pow, pow_add, mul_inv]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))

lemma ThinCover.prod {X Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {s : Set X} {t : Set Y} {b c : ℕ} (hs : ThinCover s b) (ht : ThinCover t c) :
    ThinCover (s ×ˢ t) (b*c) := by
  obtain ⟨C,L,hL,hs⟩ := hs
  obtain ⟨D,M,hM,ht⟩ := ht
  refine ⟨C*D, max L M, hL.trans (le_max_left _ _), fun n => ?_⟩
  obtain ⟨ι,inst,hι,S,hS,hdS⟩ := hs n
  obtain ⟨κ,inst',hκ,T,hT,hdT⟩ := ht n
  refine ⟨ι × κ, inferInstance, ?_, fun i => S i.1 ×ˢ T i.2, ?_, ?_⟩
  · simp only [Fintype.card_prod, mul_pow]
    calc
      _ ≤ (C * b^n) * (D * c^n) := Nat.mul_le_mul hι hκ
      _ = _ := by ring
  · rintro x ⟨hx,hy⟩
    obtain ⟨i,hi⟩ := mem_iUnion.1 (hS hx)
    obtain ⟨j,hj⟩ := mem_iUnion.1 (hT hy)
    exact mem_iUnion.2 ⟨(i,j), hi, hj⟩
  · intro i
    refine ediam_le_iff.2 fun x hx y hy => ?_
    rw [Prod.edist_eq, max_le_iff]
    exact ⟨(edist_le_ediam_of_mem hx.1 hy.1).trans ((hdS _).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))),
      (edist_le_ediam_of_mem hx.2 hy.2).trans ((hdT _).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right _ _)))⟩

lemma tc_pi {κ X : Type} [Fintype κ] [PseudoMetricSpace X] {s : Set X} {b : ℕ}
    (hs : ThinCover s b) : ThinCover (Set.pi univ fun _ : κ => s) (b^(Fintype.card κ)) := by
  classical
  obtain ⟨C,L,hL,hs⟩ := hs
  refine ⟨C ^ Fintype.card κ, L, hL, fun n => ?_⟩
  obtain ⟨ι,inst,hι,S,hS,hdS⟩ := hs n
  refine ⟨κ → ι, inferInstance, ?_, fun i => Set.pi univ (fun a => S (i a)), ?_, ?_⟩
  · simp only [Fintype.card_fun]
    rw [pow_right_comm b, ← mul_pow]
    exact Nat.pow_le_pow_left hι _
  · intro x hx
    have h (i : κ) := mem_iUnion.1 (hS (hx i (mem_univ i)))
    choose j hj using h
    exact mem_iUnion.2 ⟨j, fun i _ => hj i⟩
  · intro i
    apply ediam_le_iff.2
    intro x hx y hy
    rw [edist_pi_le_iff]
    exact fun j => (edist_le_ediam_of_mem (hx j trivial) (hy j trivial)).trans (hdS _)

lemma tc_image {X Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y] {s : Set X} {b : ℕ}
    {f : X → Y} {K : ℝ≥0} (hf : LipschitzOnWith K f s) (hs : ThinCover s b) : ThinCover (f '' s) b := by
  obtain ⟨C,L,hL,hs⟩ := hs
  refine ⟨C, K*L, by positivity, fun n => ?_⟩
  obtain ⟨ι,inst,hι,S,hS,hdS⟩ := hs n
  refine ⟨ι,inst,hι,fun i => f '' (S i ∩ s), ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.1 (hS hx)
    exact mem_iUnion.2 ⟨i,x,⟨hi,hx⟩,rfl⟩
  · intro i
    apply ediam_le_iff.2
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    refine (hf hx.2 hy.2).trans ?_
    rw [mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ (K : ℝ)), ENNReal.ofReal_coe_nnreal]
    gcongr
    exact (edist_le_ediam_of_mem hx.1 hy.1).trans (hdS _)

lemma tc_mono {X : Type} [PseudoEMetricSpace X] {s t : Set X} {b : ℕ}
    (h : s ⊆ t) (ht : ThinCover t b) : ThinCover s b := by
  obtain ⟨C,L,hL,ht⟩ := ht
  refine ⟨C,L,hL,fun n => ?_⟩
  obtain ⟨ι,inst,hι,T,hT,hd⟩ := ht n
  exact ⟨ι,inst,hι,T,h.trans hT,hd⟩

lemma tc_Icc (R : ℕ) : ThinCover (Icc (0 : ℝ) R) 10 := by
  refine ⟨R+1, 1, by norm_num, fun n => ?_⟩
  let T : Fin ((R+1)*10^n) → Set ℝ := fun i => Icc ((i.val : ℝ) / 10^n) ((i.val+1 : ℝ) / 10^n)
  refine ⟨_, inferInstance, by simp, T, ?_, ?_⟩
  · intro x hx
    have ha : 0 ≤ x * 10^n := by positivity [hx.1]
    let j := ⌊x * 10^n⌋₊
    have hj := Nat.floor_le ha
    have hj' := Nat.lt_floor_add_one (x * 10^n)
    change (j:ℝ) ≤ _ at hj
    change _ < (j:ℝ) + 1 at hj'
    have hjlt : j < (R+1)*10^n := by
      exact_mod_cast hj.trans_lt (mul_lt_mul_of_pos_right (show x < (R:ℝ)+1 by linarith [hx.2]) (by positivity : 0 < (10:ℝ)^n))
    exact mem_iUnion.2 ⟨⟨j,hjlt⟩, (div_le_iff₀ (by positivity)).2 hj, (lt_div_iff₀ (by positivity)).2 hj' |>.le⟩
  · intro i
    unfold T
    rw [Real.ediam_Icc, one_mul, ← sub_div, add_sub_cancel_left, div_pow, one_pow]

lemma tc_box (R : ℕ) : ThinCover (Icc (-(R:ℝ)) (R:ℝ)) 10 := by
  have hL : LipschitzWith 1 (fun x : ℝ => x - (R:ℝ)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp [Real.dist_eq]
  apply tc_mono _ (tc_image hL.lipschitzOnWith (tc_Icc (2*R)))
  intro x hx
  exact ⟨x+(R:ℝ),⟨by linarith [hx.1],by push_cast; linarith [hx.2]⟩,by ring⟩

lemma tc_zero (k b : ℕ) (hb : b < 10^k) {s : Set (Fin k → ℝ)} [Nonempty (Fin k)] (hs : ThinCover s b) :
    volume s = 0 := by
  obtain ⟨C,L,hL,hs⟩ := hs
  choose ι hfin hcard T hcov hdiam using hs
  letI : ∀ n, Fintype (ι n) := hfin
  let r : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (L * (1/10 : ℝ)^n)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := (1/10 : ℝ)) (by norm_num)
    simpa only [r, Function.comp_def, mul_zero, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h.const_mul L)
  have h := Measure.hausdorffMeasure_le_liminf_sum (k:ℝ) s r hr T (.of_forall hdiam) (.of_forall hcov)
  have hp : (Measure.hausdorffMeasure (k : ℝ) : Measure (Fin k → ℝ)) = volume := by
    simpa using hausdorffMeasure_pi_real (ι := Fin k)
  rw [hp] at h
  have hle (n : ℕ) : (∑ i : ι n, ediam (T n i) ^ (k : ℝ)) ≤
      ENNReal.ofReal ((C:ℝ)*L^k * ((b:ℝ) / 10^k)^n) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow hL]
    simp only [ENNReal.rpow_natCast]
    calc
      _ ≤ ∑ _ : ι n, (r n)^k := Finset.sum_le_sum fun i _ => pow_le_pow_left' (hdiam n i) _
      _ = (Fintype.card (ι n) : ℝ≥0∞) * (r n)^k := by simp [nsmul_eq_mul]
      _ ≤ ((C * b^n : ℕ) : ℝ≥0∞) * (r n)^k := by gcongr; exact_mod_cast hcard n
      _ = _ := by
        simp only [r, ENNReal.ofReal_mul hL, ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ 1/10), mul_pow, Nat.cast_mul, Nat.cast_pow]
        rw [pow_right_comm (ENNReal.ofReal (1/10 : ℝ))]
        have hx : ENNReal.ofReal ((b:ℝ) / 10^k) = (b:ℝ≥0∞) * ENNReal.ofReal (1/10 : ℝ)^k := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity)]
          congr 1
          rw [one_div, inv_pow]
        rw [hx,mul_pow]
        ring
  have hb' : |(b:ℝ) / 10^k| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one (by positivity)]
    exact_mod_cast hb
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((C:ℝ)*L^k * ((b:ℝ) / 10^k)^n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hb').const_mul ((C:ℝ)*L^k))
  exact le_antisymm (h.trans ((liminf_le_liminf (.of_forall hle)).trans_eq hlim.liminf_eq)) bot_le

abbrev Ksize := 150
abbrev Y := (Fin 6 → ℝ) × (Fin Ksize → ℝ)

noncomputable def angCoeff (p : Fin 6 → ℝ) (y : ℝ) (j : Fin 3) :=
  p (Fin.castAdd 3 j) * Real.cos (2 * Real.pi * y) + p (Fin.natAdd 3 j) * Real.sin (2 * Real.pi * y)

noncomputable def disc (a b c : ℝ) := b^2 - 4*a*c

noncomputable def form (s : Fin 4) (a b c : ℝ) : ℝ :=
  if s = 0 then -c/b else if s = 1 then -b/(2*a)
  else if s = 2 then (-b+Real.sqrt (disc a b c))/(2*a)
  else (-b-Real.sqrt (disc a b c))/(2*a)

def formDom (s : Fin 4) (a b c : ℝ) : Prop :=
  if s = 0 then b ≠ 0 else a ≠ 0 ∧ (s ≠ 1 → disc a b c ≠ 0)

lemma quadratic_forms {a b c x : ℝ} (h : a*x^2+b*x+c=0) (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ s : Fin 4, formDom s a b c ∧ x = form s a b c := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      rintro rfl
      have hc : c = 0 := by simpa [ha] using h
      simp [ha,hc] at hn
    refine ⟨0, by simpa [formDom], ?_⟩
    simp only [form]
    apply (eq_div_iff hb).2
    rw [ha] at h
    linarith
  have hh : (2*a*x+b)^2 = disc a b c := by
    unfold disc
    linear_combination 4*a*h
  have hd : 0 ≤ disc a b c := hh ▸ sq_nonneg _
  have h2 : 2*a ≠ 0 := mul_ne_zero (by norm_num) ha
  rcases eq_or_lt_of_le hd with hz | hz
  · have hx : 2*a*x+b = 0 := by simpa [← hz] using hh
    refine ⟨1, by norm_num [formDom,ha], ?_⟩
    norm_num [form]
    apply (eq_div_iff h2).2
    linarith only [hx]
  · rw [← Real.sq_sqrt hd] at hh
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hh with hpos | hneg
    · refine ⟨2, by simp [formDom,ha,hz.ne',show (2:Fin 4) ≠ 0 by decide], ?_⟩
      norm_num [form]
      apply (eq_div_iff h2).2
      linarith only [hpos]
    · refine ⟨3, by simp [formDom,ha,hz.ne',show (3:Fin 4) ≠ 0 by decide], ?_⟩
      norm_num [form]
      apply (eq_div_iff h2).2
      linarith only [hneg]

noncomputable def chart (s : Fin Ksize → Fin 4) (z : Y) : Fin Ksize → ℝ :=
  fun i => form (s i) (angCoeff z.1 (z.2 i) 2) (angCoeff z.1 (z.2 i) 1) (angCoeff z.1 (z.2 i) 0)

def dom (s : Fin Ksize → Fin 4) : Set Y :=
  {z | ∀ i, formDom (s i) (angCoeff z.1 (z.2 i) 2) (angCoeff z.1 (z.2 i) 1) (angCoeff z.1 (z.2 i) 0)}

lemma chart_diff {s : Fin Ksize → Fin 4} {z : Y} (hz : z ∈ dom s) : ContDiffAt ℝ 1 (chart s) z := by
  apply contDiffAt_pi.2
  intro i
  have h := hz i
  let A (j : Fin 3) (z : Y) := angCoeff z.1 (z.2 i) j
  have hA (j : Fin 3) : ContDiff ℝ 1 (A j) := by unfold A angCoeff; fun_prop
  change ContDiffAt ℝ 1 (fun z => form (s i) (A 2 z) (A 1 z) (A 0 z)) z
  change formDom (s i) (A 2 z) (A 1 z) (A 0 z) at h
  by_cases h0 : s i = 0
  · simp only [formDom, h0, if_pos] at h
    simp only [form, h0, if_pos]
    exact ((hA 0).contDiffAt.neg).div (hA 1).contDiffAt h
  · have hD : ContDiff ℝ 1 (fun z => disc (A 2 z) (A 1 z) (A 0 z)) := by unfold disc; fun_prop
    simp only [formDom, if_neg h0] at h
    simp only [form, if_neg h0]
    have ha : (2:ℝ) * A 2 z ≠ 0 := mul_ne_zero (by norm_num) h.1
    have ha' : ContDiffAt ℝ 1 (fun z => 2 * A 2 z) z := by fun_prop
    by_cases h1 : s i = 1
    · simp only [h1, if_pos]
      exact ((hA 1).contDiffAt.neg).div ha' ha
    · simp only [if_neg h1]
      have hs := hD.contDiffAt.sqrt (h.2 h1)
      split <;> first | exact ((hA 1).contDiffAt.neg.add hs).div ha' ha | exact ((hA 1).contDiffAt.neg.sub hs).div ha' ha

lemma dom_open (s : Fin Ksize → Fin 4) : IsOpen (dom s) := by
  unfold dom
  simp only [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  let A (j : Fin 3) (z : Y) := angCoeff z.1 (z.2 i) j
  have hA (j : Fin 3) : Continuous (A j) := by unfold A angCoeff; fun_prop
  change IsOpen {z | formDom (s i) (A 2 z) (A 1 z) (A 0 z)}
  have hD : Continuous (fun z => disc (A 2 z) (A 1 z) (A 0 z)) := by unfold disc; fun_prop
  by_cases h0 : s i = 0
  · simpa [formDom,h0] using isOpen_ne_fun (hA 1) continuous_const (g := fun _ => (0:ℝ))
  · by_cases h1 : s i = 1
    · simpa [formDom,h0,h1] using isOpen_ne_fun (hA 2) continuous_const (g := fun _ => (0:ℝ))
    · simpa [formDom,h0,h1,Set.ofPred_and] using (isOpen_ne_fun (hA 2) continuous_const (g := fun _ => (0:ℝ))).inter (isOpen_ne_fun hD continuous_const (g := fun _ => (0:ℝ)))

lemma chart_K (s : Fin Ksize → Fin 4) (E : Set (Fin Ksize → ℝ)) (hE : IsClosed E) :
    ∃ K : ℕ → Set Y, (∀ n, IsCompact (K n)) ∧ ⋃ n, K n = dom s ∩ Prod.snd ⁻¹' E := by
  letI : LocallyCompactSpace (dom s) := (dom_open s).locallyCompactSpace
  have h : IsSigmaCompact (dom s) := isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
  obtain ⟨K,hK,hcov⟩ := h
  refine ⟨fun n => K n ∩ Prod.snd ⁻¹' E, fun n => (hK n).inter_right (hE.preimage continuous_snd), ?_⟩
  rw [← iUnion_inter, hcov]

lemma chart_L {s : Fin Ksize → Fin 4} {K : Set Y} (hK : IsCompact K) (h : K ⊆ dom s) :
    ∃ C, LipschitzOnWith C (chart s) K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro x hx
  obtain ⟨C,t,ht,hl⟩ := (chart_diff (h hx)).exists_lipschitzOnWith
  exact ⟨C,t,mem_nhdsWithin_of_mem_nhds ht,hl⟩

def RootSet (p : Fin 6 → ℝ) : Set ℝ :=
  {x | ∃ y : ℝ, (∃ N, y ∈ Missing N) ∧
    (angCoeff p y 2 ≠ 0 ∨ angCoeff p y 1 ≠ 0 ∨ angCoeff p y 0 ≠ 0) ∧
    angCoeff p y 2*x^2 + angCoeff p y 1*x + angCoeff p y 0 = 0}

def RelationSet : Set (Fin Ksize → ℝ) := {x | ∃ p, ∀ i, x i ∈ RootSet p}

lemma bound_param {K : Set Y} (hK : IsCompact K) :
    ∃ R : ℕ, ∀ x ∈ K, x.1 ∈ Set.pi univ (fun _ : Fin 6 => Icc (-(R:ℝ)) R) := by
  obtain ⟨r,hr⟩ := hK.isBounded.subset_closedBall (0 : Y)
  obtain ⟨R,hR⟩ := exists_nat_ge r
  refine ⟨R,fun x hx i _ => ?_⟩
  have h := mem_closedBall.1 (hr hx)
  rw [Prod.dist_eq, max_le_iff] at h
  have hi := (dist_pi_le_iff (le_trans dist_nonneg h.1)).1 h.1 i
  have hi' : |x.1 i| ≤ (R:ℝ) := by simpa [Real.dist_eq] using hi.trans hR
  exact abs_le.mp hi'

lemma rel_meagre : IsMeagre RelationSet := by
  classical
  let E (N : ℕ) := Set.pi univ (fun _ : Fin Ksize => Missing N)
  let F (s : Fin Ksize → Fin 4) (N : ℕ) := chart s '' (dom s ∩ Prod.snd ⁻¹' E N)
  have incl : RelationSet ⊆ ⋃ s, ⋃ N, F s N := by
    rintro x ⟨p,h⟩
    choose y hy hn hz using h
    choose N hN using hy
    choose s hs he using fun i => quadratic_forms (hz i) (hn i)
    let M := Finset.univ.sup N
    refine mem_iUnion.2 ⟨s, mem_iUnion.2 ⟨M, (p,y), ⟨hs, ?_⟩, ?_⟩⟩
    · exact fun i _ => missing_mono (Finset.le_sup (f := N) (Finset.mem_univ i)) (hN i)
    · exact funext fun i => (he i).symm
  apply IsMeagre.mono incl
  apply isMeagre_iUnion
  intro s
  apply isMeagre_iUnion
  intro N
  have hE : IsClosed (E N) := isClosed_set_pi fun _ _ => (missing_compact N).isClosed
  obtain ⟨K,hK,hcov⟩ := chart_K s (E N) hE
  have hsub (n : ℕ) : K n ⊆ dom s ∩ Prod.snd ⁻¹' E N := by
    rw [← hcov]
    exact subset_iUnion K n
  change IsMeagre (chart s '' (dom s ∩ Prod.snd ⁻¹' E N))
  rw [← hcov, image_iUnion]
  apply isMeagre_iUnion
  intro n
  obtain ⟨R,hR⟩ := bound_param (hK n)
  obtain ⟨L,hL⟩ := chart_L (hK n) (fun x hx => (hsub n hx).1)
  let P := Set.pi univ (fun _ : Fin 6 => Icc (-(R:ℝ)) R)
  have hB : ThinCover P (10^6) := by simpa [P] using tc_pi (κ := Fin 6) (tc_box R)
  have hN : ThinCover (E N) (9^Ksize) := by simpa [E] using tc_pi (κ := Fin Ksize) (missing_cover N)
  have hsmall : K n ⊆ P ×ˢ E N := fun x hx => ⟨hR x hx,(hsub n hx).2⟩
  have hz : volume (chart s '' K n) = 0 :=
    tc_zero Ksize _ (by norm_num [Ksize]) (tc_image hL (tc_mono hsmall (hB.prod hN)))
  have hc : IsClosed (chart s '' K n) := ((hK n).image_of_continuousOn hL.continuousOn).isClosed
  apply IsNowhereDense.isMeagre
  rw [IsNowhereDense,hc.closure_eq]
  by_contra he
  have hh : 0 < volume (interior (chart s '' K n)) := isOpen_interior.measure_pos _ (nonempty_iff_ne_empty.2 he)
  exact (ne_of_gt (hh.trans_le (measure_mono interior_subset))) hz

lemma to_seq {X : Type} [TopologicalSpace X] (s : Set X) (hs : IsMeagre s) :
    ∃ R : ℕ → Set X, (∀ n, IsClosed (R n)) ∧ (∀ n, IsNowhereDense (R n)) ∧ s ⊆ ⋃ n, R n := by
  obtain ⟨A,hA,hAc,hcov⟩ := isMeagre_iff_countable_union_isNowhereDense.1 hs
  rcases eq_empty_or_nonempty A with rfl | hn
  · exact ⟨fun _ => ∅, fun _ => isClosed_empty, fun _ => isNowhereDense_empty, by simpa using hcov⟩
  obtain ⟨F,hF⟩ := hAc.exists_eq_range hn
  refine ⟨fun n => closure (F n), fun _ => isClosed_closure, fun n => (hA _ (hF.symm ▸ mem_range_self n)).closure, ?_⟩
  intro x hx
  obtain ⟨T,hT,hxT⟩ := mem_sUnion.1 (hcov hx)
  rw [hF] at hT
  obtain ⟨n,rfl⟩ := hT
  exact mem_iUnion.2 ⟨n,subset_closure hxT⟩

lemma finite_distinct_choice {ι : Type} [Finite ι] (s : ι → Set ℝ) (hs : ∀ i, (s i).Infinite) :
    ∃ v : ι → ℝ, (∀ i, v i ∈ s i) ∧ Injective v := by
  classical
  have key (t : Finset ι) : ∃ v : ι → ℝ, (∀ i ∈ t, v i ∈ s i) ∧ Set.InjOn v (t : Set ι) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert i t hi ih =>
      obtain ⟨v,hv,hvi⟩ := ih
      obtain ⟨z,hz,hz'⟩ := ((hs i).sdiff ((t.finite_toSet).image v)).nonempty
      refine ⟨update v i z, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj'
        · simpa using hz
        · simpa only [update_of_ne (ne_of_mem_of_not_mem hj' hi)] using hv j hj'
      · intro a ha b hb e
        change a ∈ insert i t at ha
        change b ∈ insert i t at hb
        rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
        · rfl
        · rw [update_self,update_of_ne (ne_of_mem_of_not_mem hb' hi)] at e
          exact False.elim (hz' ⟨b,hb',e.symm⟩)
        · rw [update_self,update_of_ne (ne_of_mem_of_not_mem ha' hi)] at e
          exact False.elim (hz' ⟨a,ha',e⟩)
        · rw [update_of_ne (ne_of_mem_of_not_mem ha' hi),update_of_ne (ne_of_mem_of_not_mem hb' hi)] at e
          exact hvi ha' hb' e
  letI := Fintype.ofFinite ι
  simpa using key Finset.univ

abbrev Pref (n : ℕ) := Fin n → Bool
def resB (x : ℕ → Bool) (n : ℕ) : Pref n := fun i => x i

def BoxOK {k : ℕ} (R : Set (Fin k → ℝ)) {ι : Type} (V : ι → Set ℝ) :=
  (∀ i, IsCompact (V i) ∧ (interior (V i)).Nonempty) ∧
  Pairwise (fun i j => Disjoint (V i) (V j)) ∧
  (∀ e : Fin k ↪ ι, ∀ x : Fin k → ℝ, (∀ j, x j ∈ V (e j)) → x ∉ R)

lemma splitBoxes {ι : Type} [Fintype ι] {k : ℕ} (R : Set (Fin k → ℝ))
    (hR : IsClosed R) (hd : IsNowhereDense R) (U : ι → Set ℝ)
    (hU : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) :
    ∃ V : ι → Set ℝ, BoxOK R V ∧ ∀ i, V i ⊆ U i := by
  classical
  let G : Set (ι → ℝ) := {x | Injective x}
  have Gh : IsOpen G := by
    have eq : G = ⋂ i : ι, ⋂ j : ι, {x : ι → ℝ | i ≠ j → x i ≠ x j} := by
      ext x
      simp [G, Injective, not_imp_not]
    rw [eq]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases h : i = j
    · simp [h]
    · simpa [h] using (isOpen_ne_fun (continuous_apply i) (continuous_apply j))
  have Gd : Dense G := by
    rw [dense_iff_inter_open]
    intro W hW hWne
    obtain ⟨w,hw⟩ := hWne
    obtain ⟨r,hr,hwsub⟩ := Metric.isOpen_iff.1 hW w hw
    obtain ⟨v,hv,hvi⟩ := finite_distinct_choice (fun i => ball (w i) r) (fun i => by
      rw [Real.ball_eq_Ioo]
      exact Set.Ioo_infinite (by linarith))
    exact ⟨v, hwsub (mem_ball.2 ((dist_pi_lt_iff hr).2 fun i => hv i)), hvi⟩
  let H (e : Fin k ↪ ι) : Set (ι → ℝ) := (fun x => x ∘ e) ⁻¹' Rᶜ
  have Hh (e : Fin k ↪ ι) : IsOpen (H e) := hR.isOpen_compl.preimage (Pi.continuous_precomp _)
  have Hd (e : Fin k ↪ ι) : Dense (H e) := by
    rw [dense_iff_inter_open]
    intro W hW hWne
    obtain ⟨w,hw⟩ := hWne
    obtain ⟨r,hr,hwsub⟩ := Metric.isOpen_iff.1 hW w hw
    have dr : Dense Rᶜ := by
      rw [dense_iff_closure_eq, closure_compl]
      simpa [IsNowhereDense, hR.closure_eq] using hd
    obtain ⟨z,hz,hz'⟩ := dr.inter_open_nonempty (ball (w ∘ e) r) isOpen_ball ⟨_, mem_ball_self hr⟩
    let v : ι → ℝ := fun i => if h : i ∈ range e then z (Classical.choose h) else w i
    have hv (j : Fin k) : v (e j) = z j := by
      have h : e j ∈ range e := mem_range_self j
      simp only [v, dif_pos h]
      congr 1
      exact e.injective (Classical.choose_spec h)
    refine ⟨v, hwsub (mem_ball.2 ((dist_pi_lt_iff hr).2 fun i => ?_)), ?_⟩
    · by_cases hi : i ∈ range e
      · obtain ⟨j,rfl⟩ := hi
        rw [hv]
        exact (dist_pi_lt_iff hr).1 (mem_ball.1 hz) j
      · simpa only [v,dif_neg hi,dist_self] using hr
    · change v ∘ e ∈ Rᶜ
      rwa [show v ∘ e = z from funext hv]
  let B := G ∩ (⋂ e, H e) ∩ Set.pi univ U
  have Bopen : IsOpen B := (Gh.inter (isOpen_iInter_of_finite Hh)).inter (isOpen_set_pi finite_univ (fun i _ => hU i))
  have Bd : Dense (G ∩ ⋂ e, H e) := Gd.inter_of_isOpen_left (dense_iInter_of_isOpen Hh Hd) Gh
  obtain ⟨w,hwU,hwG,hwR⟩ := Bd.inter_open_nonempty (Set.pi univ U)
    (isOpen_set_pi finite_univ (fun i _ => hU i)) (pi_nonempty_iff.2 fun i => ⟨(hne i).some, fun _ => (hne i).some_mem⟩)
  have hw : w ∈ B := ⟨⟨hwG,hwR⟩,hwU⟩
  obtain ⟨r,hr,hbr⟩ := Metric.isOpen_iff.1 Bopen w hw
  let V (i : ι) := closedBall (w i) (r/2)
  have rv (v : ι → ℝ) (h : ∀ i, v i ∈ V i) : v ∈ B :=
    hbr (mem_ball.2 ((dist_pi_lt_iff hr).2 fun i => (mem_closedBall.1 (h i)).trans_lt (by linarith)))
  have wv (i : ι) : w i ∈ V i := mem_closedBall_self (by positivity)
  refine ⟨V, ⟨fun i => ⟨isCompact_closedBall _ _,⟨w i, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ (by positivity))⟩⟩,?_,?_⟩, ?_⟩
  · intro i j hij
    rw [disjoint_left]
    intro z hi hj
    let v := update (update w i z) j z
    have hh : ∀ q, v q ∈ V q := by
      intro q
      by_cases hq : q = j
      · simpa [v,hq]
      by_cases hq' : q = i
      · subst q
        simpa only [v,update_of_ne hij,update_self] using hi
      · simpa [v,hq,hq'] using wv q
    exact hij ((rv v hh).1.1 (by simp [v,hij]))
  · intro e x hx
    let v : ι → ℝ := fun i => if h : i ∈ range e then x (Classical.choose h) else w i
    have hh : ∀ i, v i ∈ V i := by
      intro i
      by_cases hi : i ∈ range e
      · simpa only [v, dif_pos hi, Classical.choose_spec hi] using hx (Classical.choose hi)
      · simpa only [v, dif_neg hi] using wv i
    have he : v ∘ e = x := by
      ext j
      have h := mem_range_self (f := e) j
      simp only [comp_apply, v, dif_pos h]
      rw [e.injective (Classical.choose_spec h)]
    have hh' := mem_iInter.1 (rv v hh).1.2 e
    change v ∘ e ∉ R at hh'
    rwa [he] at hh'
  · intro i z hz
    have h := rv (update w i z) (fun j => by by_cases hj : j = i <;> simp_all)
    simpa [B] using h.2 i trivial

lemma distinct_prefix {ι : Type} [Fintype ι] (f : ι → ℕ → Bool) (hf : Injective f) (m : ℕ) :
    ∃ n, m ≤ n ∧ Injective (fun i => resB (f i) n) := by
  classical
  have h (i j : ι) : ∃ t : ℕ, i ≠ j → f i t ≠ f j t := by
    by_cases hij : i = j
    · exact ⟨0, by simp [hij]⟩
    · have hi : f i ≠ f j := hf.ne hij
      rw [ne_eq, funext_iff] at hi
      push Not at hi
      obtain ⟨t,ht⟩ := hi
      exact ⟨t,fun _ => ht⟩
  choose t ht using h
  let n := m + (Finset.univ : Finset (ι × ι)).sup (fun ij => t ij.1 ij.2) + 1
  refine ⟨n, by dsimp [n]; omega, ?_⟩
  intro i j hij
  by_contra hn
  apply ht i j hn
  have hm : t i j ≤ (Finset.univ : Finset (ι × ι)).sup (fun ij => t ij.1 ij.2) :=
    Finset.le_sup (f := fun ij : ι × ι => t ij.1 ij.2) (Finset.mem_univ (i,j))
  exact congrFun hij ⟨t i j, by dsimp [n]; omega⟩

lemma cantorAvoid {k : ℕ} (R : ℕ → Set (Fin k → ℝ))
    (step : ∀ n, ∀ U : Pref (n+1) → Set ℝ,
      (∀ i, IsOpen (U i)) → (∀ i, (U i).Nonempty) →
      ∃ V : Pref (n+1) → Set ℝ, BoxOK (⋃ m ∈ Set.Iic n, R m) V ∧ ∀ i, V i ⊆ U i) :
    ∃ g : (ℕ → Bool) ↪ ℝ, ∀ f : Fin k → (ℕ → Bool), Injective f →
      ∀ m, (g ∘ f) ∉ R m := by
  classical
  let T (n : ℕ) := {V : Pref n → Set ℝ // BoxOK (if n = 0 then ∅ else ⋃ m ∈ Set.Iic (n-1), R m) V}
  have initial : T 0 := by
    refine ⟨fun _ => Icc (0:ℝ) 1, ?_⟩
    refine ⟨fun _ => ⟨isCompact_Icc, ?_⟩, ?_, fun _ _ _ => notMem_empty _⟩
    · rw [interior_Icc]
      exact nonempty_Ioo.2 zero_lt_one
    · intro i j h
      exact False.elim (h (Subsingleton.elim _ _))
  have next (n : ℕ) (V : T n) : ∃ W : T (n+1), ∀ i : Pref (n+1), W.val i ⊆ V.val (i ∘ Fin.castSucc) := by
    obtain ⟨W,hW,hsub⟩ := step n (fun i => interior (V.val (i ∘ Fin.castSucc)))
      (fun _ => isOpen_interior) (fun _ => (V.property.1 _).2)
    refine ⟨⟨W, ?_⟩, fun i => (hsub i).trans interior_subset⟩
    simpa only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] using hW
  let C (n : ℕ) : T n := Nat.rec initial (fun n V => (next n V).choose) n
  have hsub (n : ℕ) (i : Pref (n+1)) : (C (n+1)).val i ⊆ (C n).val (i ∘ Fin.castSucc) :=
    (next n (C n)).choose_spec i
  have branch (x : ℕ → Bool) : (⋂ n, (C n).val (resB x n)).Nonempty := by
    have ha : Antitone (fun n => (C n).val (resB x n)) := antitone_nat_of_succ_le (fun n => hsub n (resB x (n+1)))
    apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    · exact ha.directed_ge
    · intro n
      exact ((C n).property.1 _).2.mono interior_subset
    · exact fun n => ((C n).property.1 _).1
    · exact fun n => ((C n).property.1 _).1.isClosed
  let g (x : ℕ → Bool) := (branch x).some
  have hg (x : ℕ → Bool) (n : ℕ) : g x ∈ (C n).val (resB x n) := mem_iInter.1 (branch x).some_mem n
  have gi : Injective g := by
    intro x y hxy
    by_contra hne
    rw [funext_iff] at hne
    push Not at hne
    obtain ⟨n,hn⟩ := hne
    have hr : resB x (n+1) ≠ resB y (n+1) := fun h => hn (congrFun h (Fin.last n))
    exact disjoint_left.1 ((C (n+1)).property.2.1 hr) (hg x (n+1)) (hxy ▸ hg y (n+1))
  refine ⟨⟨g,gi⟩, ?_⟩
  intro f hf m hm
  obtain ⟨n,hn,hi⟩ := distinct_prefix f hf (m+1)
  have hn0 : n ≠ 0 := by omega
  let e : Fin k ↪ Pref n := ⟨fun i => resB (f i) n, hi⟩
  have h := (C n).property.2.2 e (g ∘ f) (fun i => show g (f i) ∈ (C n).val (resB (f i) n) from hg (f i) n)
  change g ∘ f ∉ (if n = 0 then ∅ else ⋃ m ∈ Set.Iic (n-1), R m) at h
  rw [if_neg hn0] at h
  exact h (mem_iUnion.2 ⟨m,mem_iUnion.2 ⟨show m ∈ Iic (n-1) by change m ≤ n-1; omega,hm⟩⟩)

lemma ndunion {X : Type} [TopologicalSpace X] {s t : Set X} (hs : IsClosed s) (ht : IsClosed t)
    (hd : IsNowhereDense s) (he : IsNowhereDense t) : IsNowhereDense (s ∪ t) := by
  have key (u : Set X) (hc : IsClosed u) : IsNowhereDense u ↔ Dense uᶜ := by
    rw [IsNowhereDense, hc.closure_eq, dense_iff_closure_eq, closure_compl]
    simp
  rw [key _ (hs.union ht), compl_union]
  exact ((key _ hs).1 hd).inter_of_isOpen_left ((key _ ht).1 he) hs.isOpen_compl

lemma witness : ∃ g : (ℕ → Bool) ↪ ℝ, ∀ p, (g ⁻¹' RootSet p).Countable := by
  classical
  obtain ⟨R,hRc,hRd,hR⟩ := to_seq RelationSet rel_meagre
  have hfinite (u : Finset ℕ) : IsClosed (⋃ m ∈ u, R m) ∧ IsNowhereDense (⋃ m ∈ u, R m) := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih =>
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
      exact ⟨(hRc i).union ih.1,ndunion (hRc i) ih.1 (hRd i) ih.2⟩
  obtain ⟨g,hg⟩ := cantorAvoid R fun n U hU hne => by
    have h := hfinite (Finset.Iic n)
    simp only [Finset.mem_Iic, Set.mem_Iic] at h ⊢
    exact splitBoxes _ h.1 h.2 U hU hne
  refine ⟨g, fun p => ?_⟩
  by_contra hn
  have hi : (g ⁻¹' RootSet p).Infinite := fun hf => hn hf.countable
  letI : Infinite (g ⁻¹' RootSet p) := hi.to_subtype
  let e : Fin Ksize ↪ (g ⁻¹' RootSet p) := (Fin.valEmbedding : Fin Ksize ↪ ℕ).trans (Infinite.natEmbedding _)
  let f (i : Fin Ksize) := (e i).val
  have hr : g ∘ f ∈ RelationSet := ⟨p,fun i => (e i).property⟩
  obtain ⟨n,hn'⟩ := mem_iUnion.1 (hR hr)
  exact hg f (Subtype.val_injective.comp e.injective) n hn'

lemma smallImage {X Y : Type} (s : Set X) (f : X → Y) : #(f '' s) ≤ #s := by
  apply Cardinal.mk_le_of_surjective (f := fun x : s => (⟨f x,⟨x,x.property,rfl⟩⟩ : f '' s))
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

lemma smallUnion {ι X : Type} (hι : #ι < 𝔠) (S : ι → Set X) (hS : ∀ i, #(S i) ≤ ℵ₀) :
    #(⋃ i, S i) < 𝔠 := by
  apply (Cardinal.mk_iUnion_le_sum_mk (f := S)).trans_lt
  refine (Cardinal.sum_le_sum _ (fun _ => ℵ₀) hS).trans_lt ?_
  simp only [Cardinal.sum_const, Cardinal.lift_id]
  exact Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hι Cardinal.aleph0_lt_continuum

lemma choose_from_small {ι : Type} (g : (ℕ → Bool) ↪ ℝ) (B : ι → Set ℝ)
    (hu : #(⋃ i, g ⁻¹' B i) < 𝔠) : ∃ x : ℝ, ∀ i, x ∉ B i := by
  by_contra hn
  push Not at hn
  have h : (⋃ i, g ⁻¹' B i) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact hn (g x)
  rw [h, Cardinal.mk_univ, Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.two_power_aleph0] at hu
  exact (lt_irrefl 𝔠) hu

abbrev Pt := ℝ × ℝ

def coords (p : Plane) : Pt := (p 0,p 1)

lemma coords_inj : Injective coords := by
  intro a b h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

lemma coords_surj : Surjective coords := by
  intro x
  exact ⟨WithLp.toLp 2 ![x.1,x.2], rfl⟩

lemma mkPlane : #Plane = 𝔠 := by
  rw [Cardinal.mk_congr (Equiv.ofBijective coords ⟨coords_inj,coords_surj⟩), Cardinal.mk_prod, Cardinal.mk_real]
  simp

def det (u v : Pt) := u.1*v.2-u.2*v.1
def dot (u v : Pt) := u.1*v.1+u.2*v.2

lemma geom_relation {a b c : Plane} (hab : a ≠ b) (hcb : c ≠ b) :
    let u := coords (a-b)
    let v := coords (c-b)
    let θ := EuclideanGeometry.angle a b c
    ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧ det u v * Real.cos θ + σ * dot u v * Real.sin θ = 0 := by
  dsimp
  let u := a-b
  let v := c-b
  let θ := EuclideanGeometry.angle a b c
  have hcos : Real.cos θ * (‖u‖ * ‖v‖) = dot (coords u) (coords v) := by
    have hn : ‖u‖ * ‖v‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hab)) (norm_ne_zero_iff.2 (sub_ne_zero.2 hcb))
    apply (eq_div_iff hn).1
    change Real.cos (InnerProductGeometry.angle u v) = _
    rw [InnerProductGeometry.cos_angle]
    congr 1
    simp [dot, coords, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have norms (w : Plane) : ‖w‖^2 = w 0 ^2 + w 1 ^2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hdet : det (coords u) (coords v) ^ 2 = (Real.sin θ * (‖u‖ * ‖v‖))^2 := by
    have h₁ : det (coords u) (coords v) ^ 2 + dot (coords u) (coords v) ^ 2 = (‖u‖ * ‖v‖)^2 := by
      rw [mul_pow,norms,norms]
      simp only [coords, det, dot]
      ring
    have h₂ := congrArg (fun x : ℝ => x * (‖u‖ * ‖v‖)^2) (Real.sin_sq_add_cos_sq θ)
    nlinarith only [h₁,h₂,congrArg (fun x : ℝ => x ^ 2) hcos]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hdet with h | h
  · refine ⟨-1, Or.inl rfl, ?_⟩
    change det (coords u) (coords v) * Real.cos θ + (-1) * dot (coords u) (coords v) * Real.sin θ = 0
    rw [h, ← hcos]
    ring
  · refine ⟨1, Or.inr rfl, ?_⟩
    change det (coords u) (coords v) * Real.cos θ + 1 * dot (coords u) (coords v) * Real.sin θ = 0
    rw [h, ← hcos]
    ring

lemma coeff_nonzero (a b c d e f : ℝ)
    (hB : b*d ≠ 0 ∨ b=0 ∧ d≠0 ∧ f≠0 ∧ (a≠0∨e≠0) ∨ d=0 ∧ b≠0 ∧ e≠0 ∧ (c≠0∨f≠0))
    (u v : ℝ) (huv : u ≠ 0 ∨ v ≠ 0)
    (hdet : a*f-c*e ≠ 0 ∨ b*f-d*e ≠ 0) :
    (b*d)*v ≠ 0 ∨ (b*f-d*e)*u+(a*d+b*c)*v ≠ 0 ∨ (a*f-c*e)*u+(a*c+e*f)*v ≠ 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨h1,h2,h3⟩ := hn
  have hv : v = 0 := by
    rcases hB with h | ⟨rfl,hd,hf,hn⟩ | ⟨rfl,hb,he,hn⟩
    · exact (mul_eq_zero.mp h1).resolve_left h
    · have hne : a^2+e^2 ≠ 0 := by rcases hn with hn|hn <;> positivity
      have H := mul_ne_zero (mul_ne_zero hd hf) hne
      apply (mul_eq_zero.mp (show d*f*(a^2+e^2)*v = 0 by linear_combination (a*f-c*e)*h2-(-d*e)*h3)).resolve_left H
    · have hne : c^2+f^2 ≠ 0 := by rcases hn with hn|hn <;> positivity
      have H := mul_ne_zero (mul_ne_zero hb he) hne
      apply (mul_eq_zero.mp (show b*e*(c^2+f^2)*v = 0 by linear_combination (b*f)*h3-(a*f-c*e)*h2)).resolve_left H
  subst v
  simp only [mul_zero, add_zero] at h2 h3
  have hu : u ≠ 0 := huv.resolve_right (by simp)
  exact hdet.elim (fun h => (mul_ne_zero h hu) h3) (fun h => (mul_ne_zero h hu) h2)

structure Motion where
  cx : ℝ
  dx : ℝ
  cy : ℝ

def atPt (a : Motion) (t : ℝ) : Plane := WithLp.toLp 2 ![a.cx+a.dx*t,a.cy]

def detAt (a b c : Motion) (t : ℝ) : ℝ :=
  (a.cx + a.dx*t - (b.cx+b.dx*t))*(c.cy-b.cy)-(a.cy-b.cy)*(c.cx+c.dx*t-(b.cx+b.dx*t))

def Sep (a b c : Motion) : Prop := ∃ t, detAt a b c t ≠ 0

def Cert (a b c : Motion) : Prop := Sep a b c ∧
  ((a.dx-b.dx)*(c.dx-b.dx) ≠ 0 ∨ a.dx=b.dx ∧ c.dx≠b.dx ∧ c.cy≠b.cy ∧ (a.cx≠b.cx ∨ a.cy≠b.cy) ∨
    c.dx=b.dx ∧ a.dx≠b.dx ∧ a.cy≠b.cy ∧ (c.cx≠b.cx ∨ c.cy≠b.cy))

lemma cert_aux {a b c : Motion} (ha : a ≠ b) (hc : c ≠ b) (h : Sep a b c)
    (hn : ¬ (a.dx=b.dx ∧ c.dx=b.dx)) (hab : a.dx ≠ b.dx → a.cy ≠ b.cy) (hcb : c.dx ≠ b.dx → c.cy ≠ b.cy) : Cert a b c := by
  refine ⟨h,?_⟩
  by_cases h1 : a.dx = b.dx <;> by_cases h2 : c.dx = b.dx
  · exact (hn ⟨h1,h2⟩).elim
  · exact Or.inr (Or.inl ⟨h1,h2,hcb h2, by by_contra hh; push Not at hh; exact ha (by cases a; cases b; simp_all)⟩)
  · exact Or.inr (Or.inr ⟨h2,h1,hab h1, by by_contra hh; push Not at hh; exact hc (by cases c; cases b; simp_all)⟩)
  · exact Or.inl (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2))

lemma sepCoeff (a b c : Motion) (hc : Cert a b c) (σ : ℝ) (hσ : σ ≠ 0) :
    ∃ z : Fin 6 → ℝ, (∀ y, angCoeff z y 2 ≠ 0 ∨ angCoeff z y 1 ≠ 0 ∨ angCoeff z y 0 ≠ 0) ∧
      (∀ x y : ℝ, let θ := 2*Real.pi*y
        angCoeff z y 2*x^2+angCoeff z y 1*x+angCoeff z y 0 =
          detAt a b c x * Real.cos θ+
          σ*dot (coords (atPt a x-atPt b x)) (coords (atPt c x-atPt b x))*Real.sin θ) := by
  let p := a.cx-b.cx
  let q := a.dx-b.dx
  let r := c.cx-b.cx
  let s := c.dx-b.dx
  let e := a.cy-b.cy
  let f := c.cy-b.cy
  have hf : q*s ≠ 0 ∨ q=0 ∧ s≠0 ∧ f≠0 ∧ (p≠0∨e≠0) ∨ s=0 ∧ q≠0 ∧ e≠0 ∧ (r≠0∨f≠0) := by
    simpa [p,q,r,s,e,f,sub_eq_zero] using hc.2
  have expand (x : ℝ) : detAt a b c x = (q*f-s*e)*x+(p*f-r*e) := by dsimp [detAt,p,q,r,s,e,f]; ring
  have hd : p*f-r*e ≠ 0 ∨ q*f-s*e ≠ 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨x,hx⟩ := hc.1
    exact hx (by rw [expand,hn.1,hn.2]; simp)
  let z : Fin 6 → ℝ := ![p*f-r*e,q*f-s*e,0,σ*(p*r+e*f),σ*(p*s+q*r),σ*(q*s)]
  refine ⟨z,?_,?_⟩
  · intro y
    let θ := 2*Real.pi*y
    have h : Real.cos θ ≠ 0 ∨ σ*Real.sin θ ≠ 0 := by
      by_contra hh
      push Not at hh
      have hs := (mul_eq_zero.mp hh.2).resolve_left hσ
      have H := Real.sin_sq_add_cos_sq θ
      rw [hs,hh.1] at H
      norm_num at H
    change 0*Real.cos θ+(σ*(q*s))*Real.sin θ ≠ 0 ∨
      (q*f-s*e)*Real.cos θ+(σ*(p*s+q*r))*Real.sin θ ≠ 0 ∨
      (p*f-r*e)*Real.cos θ+(σ*(p*r+e*f))*Real.sin θ ≠ 0
    simpa only [zero_mul,zero_add,mul_assoc,mul_left_comm] using coeff_nonzero p q r s e f hf (Real.cos θ) (σ*Real.sin θ) h hd
  · intro x y
    let θ := 2*Real.pi*y
    change (0*Real.cos θ+(σ*(q*s))*Real.sin θ)*x^2+
      ((q*f-s*e)*Real.cos θ+(σ*(p*s+q*r))*Real.sin θ)*x+
      ((p*f-r*e)*Real.cos θ+(σ*(p*r+e*f))*Real.sin θ) = _
    simp only [detAt,dot,coords,atPt,p,q,r,s,e,f,PiLp.sub_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring

def BadMotion (a b c : Motion) : Set ℝ := {x | atPt a x ≠ atPt b x ∧ atPt c x ≠ atPt b x ∧
    Abnormal (EuclideanGeometry.angle (atPt a x) (atPt b x) (atPt c x) / (2 * Real.pi))}

lemma badMotion_count (g : (ℕ → Bool) ↪ ℝ) (hg : ∀ p, (g ⁻¹' RootSet p).Countable)
    {a b c : Motion} (h : Cert a b c) : (g ⁻¹' BadMotion a b c).Countable := by
  obtain ⟨z₁,hn₁,hz₁⟩ := sepCoeff a b c h (-1) (by norm_num)
  obtain ⟨z₂,hn₂,hz₂⟩ := sepCoeff a b c h 1 (by norm_num)
  apply ((hg z₁).union (hg z₂)).mono
  change g ⁻¹' BadMotion a b c ⊆ g ⁻¹' (RootSet z₁ ∪ RootSet z₂)
  apply preimage_mono
  rintro x ⟨hab,hcb,hbad⟩
  let θ := EuclideanGeometry.angle (atPt a x) (atPt b x) (atPt c x)
  let y := θ / (2 * Real.pi)
  have hy : 2 * Real.pi * y = θ := by dsimp [y]; field_simp [Real.pi_ne_zero]
  have hr : y ∈ Ico 0 1 := by
    refine ⟨div_nonneg (EuclideanGeometry.angle_nonneg _ _ _) (by positivity), (div_lt_iff₀ (by positivity)).2 ?_⟩
    change θ < 1 * (2 * Real.pi)
    linarith [show θ ≤ Real.pi from EuclideanGeometry.angle_le_pi _ _ _, Real.pi_pos]
  have hm := missing_bad hr hbad
  obtain ⟨σ,hσ,hσe⟩ := geom_relation hab hcb
  change detAt a b c x * Real.cos θ + σ * dot (coords (atPt a x - atPt b x)) (coords (atPt c x - atPt b x)) * Real.sin θ = 0 at hσe
  rcases hσ with rfl | rfl
  · refine Or.inl ⟨y,hm,hn₁ y,?_⟩
    rw [hz₁,hy]
    exact hσe
  · refine Or.inr ⟨y,hm,hn₂ y,?_⟩
    rw [hz₂,hy]
    exact hσe

lemma Sep.swap1 {a b c : Motion} : Sep a b c → Sep b a c := by
  rintro ⟨t,h⟩
  refine ⟨t,fun e => h ?_⟩
  unfold detAt at *
  linear_combination -e

lemma Sep.swap2 {a b c : Motion} : Sep a b c → Sep a c b := by
  rintro ⟨t,h⟩
  refine ⟨t,fun e => h ?_⟩
  unfold detAt at *
  linear_combination -e

def old (p : Plane) : Motion := ⟨p 0,0,p 1⟩
def new (p : Plane) (y : ℝ) (s : Bool) : Motion := if s then ⟨0,1,y⟩ else ⟨2*p 0,-1,2*p 1-y⟩

lemma old_at (a : Plane) (t : ℝ) : atPt (old a) t = a := by
  ext i
  fin_cases i <;> simp [atPt,old]

lemma sep_one (a b : Plane) (c : Motion) (hab : a ≠ b) (hd : c.dx ≠ 0) (hy : c.cy ≠ b 1) :
    Sep (old a) (old b) c := by
  by_contra h
  have h0 : detAt (old a) (old b) c 0 = 0 := by exact not_ne_iff.mp (fun h' => h ⟨0,h'⟩)
  have h1 : detAt (old a) (old b) c 1 = 0 := by exact not_ne_iff.mp (fun h' => h ⟨1,h'⟩)
  simp [detAt,old] at h0 h1
  have hy' : a 1 = b 1 := by
    have hh : (a 1 - b 1)*c.dx = 0 := by linear_combination h0-h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hd)
  rw [hy',sub_self,zero_mul,sub_zero] at h0
  have hxx := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (sub_ne_zero.2 hy))
  apply hab
  ext i
  fin_cases i
  · exact hxx
  · exact hy'

lemma sep_two (p a : Plane) (y : ℝ) (hp : a ≠ p) (hy : y ≠ p 1) :
    Sep (new p y true) (new p y false) (old a) := by
  by_contra h
  have h0 : detAt (new p y true) (new p y false) (old a) 0 = 0 := by exact not_ne_iff.mp (fun h' => h ⟨0,h'⟩)
  have h1 : detAt (new p y true) (new p y false) (old a) 1 = 0 := by exact not_ne_iff.mp (fun h' => h ⟨1,h'⟩)
  simp [detAt,old,new] at h0 h1
  have hy' : a 1 = p 1 := by linear_combination (h1-h0)/2
  have hx : a 0 = p 0 := by
    have hh : (a 0 - p 0)*(y-p 1) = 0 := by
      rw [hy'] at h0
      linear_combination -h0/2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.2 hy))
  apply hp
  ext i
  fin_cases i
  · exact hx
  · exact hy'

abbrev Tag (S : Set Plane) := S ⊕ Bool

def motion {S : Set Plane} (p : Plane) (y : ℝ) : Tag S → Motion := Sum.elim (old ∘ Subtype.val) (new p y)

def IsOld {S : Set Plane} (i : Tag S) : Prop := i ∈ range Sum.inl

lemma motion_all {S : Set Plane} {p : Plane} {y : ℝ} (hp : p ∉ S) (hy : y ≠ p 1)
    (hy1 : ∀ a ∈ S, y ≠ a 1) (hy2 : ∀ a ∈ S, 2*p 1-y ≠ a 1) :
    (∀ i j : Tag S, (motion p y i).dx ≠ (motion p y j).dx → (motion p y i).cy ≠ (motion p y j).cy) ∧
    (∀ i j k : Tag S, i ≠ j → j ≠ k → i ≠ k → ¬(IsOld i ∧ IsOld j ∧ IsOld k) →
      Sep (motion p y i) (motion p y j) (motion p y k) ∧
      ¬ ((motion p y i).dx = (motion p y j).dx ∧ (motion p y k).dx = (motion p y j).dx)) := by
  have hN (i : Bool) : (new p y i).dx ≠ 0 := by cases i <;> norm_num [new]
  have hY (i : Bool) (a : S) : (new p y i).cy ≠ a.val 1 := by
    cases i
    · exact hy2 a a.property
    · exact hy1 a a.property
  have hSep1 (a b : S) (i : Bool) (hn : a ≠ b) : Sep (old a) (old b) (new p y i) :=
    sep_one _ _ _ (fun h => hn (Subtype.ext h)) (hN i) (hY i b)
  have hSep2 (a : S) (i j : Bool) (hn : i ≠ j) : Sep (new p y i) (new p y j) (old a) := by
    have h := sep_two p a y (fun he => hp (he ▸ a.property)) hy
    cases i <;> cases j
    · exact (hn rfl).elim
    · exact h.swap1
    · exact h
    · exact (hn rfl).elim
  constructor
  · rintro (a|i) (b|j)
    · simp [motion,old]
    · exact fun _ => (hY j a).symm
    · exact fun _ => hY i b
    · cases i <;> cases j <;> simp [motion,new] <;> intro _ he <;> apply hy <;> linarith
  · rintro (a|i) (b|j) (c|k) h0 h1 h2 h3
    · exact (h3 ⟨mem_range_self _,mem_range_self _,mem_range_self _⟩).elim
    · refine ⟨hSep1 a b k (fun h => h0 (congrArg Sum.inl h)), ?_⟩
      simp [motion,old,hN]
    · refine ⟨(hSep1 a c j (fun h => h2 (congrArg Sum.inl h))).swap2, ?_⟩
      simp [motion,old,Ne.symm (hN j)]
    · refine ⟨(hSep2 a j k (fun h => h1 (congrArg Sum.inr h))).swap2.swap1, ?_⟩
      simp [motion,old,Ne.symm (hN j)]
    · refine ⟨(hSep1 b c i (fun h => h1 (congrArg Sum.inl h))).swap2.swap1, ?_⟩
      simp [motion,old,hN]
    · refine ⟨(hSep2 b i k (fun h => h2 (congrArg Sum.inr h))).swap2, ?_⟩
      simp [motion,old,hN]
    · refine ⟨hSep2 c i j (fun h => h0 (congrArg Sum.inr h)), ?_⟩
      simp [motion,old,Ne.symm (hN j)]
    · cases i <;> cases j <;> cases k <;> contradiction

lemma mid_motion (p : Plane) (y t : ℝ) : p = midpoint ℝ (atPt (new p y true) t) (atPt (new p y false) t) := by
  rw [midpoint_eq_smul_add]
  ext i
  fin_cases i <;> simp [atPt,new,PiLp.smul_apply,PiLp.add_apply] <;> ring

abbrev PairP := Plane × Plane
def pickP (q : PairP) (b : Bool) : Plane := if b then q.1 else q.2

def Good (S : Set Plane) : Prop := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
    a ≠ b → b ≠ c → a ≠ c → ¬ Abnormal (EuclideanGeometry.angle a b c / (2 * Real.pi))

lemma chooseY (p : Plane) (S : Set Plane) (hS : Cardinal.mk S < 𝔠) :
    ∃ y : ℝ, y ≠ p 1 ∧ (∀ a ∈ S, y ≠ a 1) ∧ ∀ a ∈ S, 2*p 1-y ≠ a 1 := by
  let Y := insert (p 1) (((fun a : Plane => a 1) '' S) ∪ ((fun a : Plane => 2*p 1-a 1) '' S))
  have hY : #Y < 𝔠 := by
    apply Cardinal.mk_insert_le.trans_lt
    have h1 := (smallImage S (fun a => a 1)).trans_lt hS
    have h2 := (smallImage S (fun a => 2*p 1-a 1)).trans_lt hS
    have hu := Cardinal.mk_union_le (S := (fun a : Plane => a 1) '' S) (T := (fun a : Plane => 2*p 1-a 1) '' S)
    exact Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum (hu.trans_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum h1 h2)) (by simpa using Cardinal.nat_lt_continuum 1)
  have hn : Y ≠ Set.univ := by
    rintro he
    rw [he,Cardinal.mk_univ,Cardinal.mk_real] at hY
    exact (lt_irrefl _) hY
  obtain ⟨y,hy⟩ := nonempty_compl.2 hn
  refine ⟨y,fun h => hy (h ▸ mem_insert _ _),fun a ha h => hy (Or.inr (Or.inl ⟨a,ha,h.symm⟩)),?_⟩
  intro a ha h
  exact hy (Or.inr (Or.inr ⟨a,ha,by linarith⟩))

lemma tag_sm (S : Set Plane) (hS : #S < 𝔠) : #(Tag S × Tag S × Tag S) < 𝔠 := by
  have ht : #(Tag S) < 𝔠 := by
    simp only [Tag,Cardinal.mk_sum,Cardinal.lift_id,Cardinal.mk_bool]
    exact Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hS (by simpa using Cardinal.nat_lt_continuum 2)
  simp only [Cardinal.mk_prod,Cardinal.lift_id]
  exact Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum ht (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum ht ht)

lemma extension_finish (S : Set Plane) (p : Plane) (G : Good S) (f : Tag S → Plane)
    (hf : ∀ a : S, f (Sum.inl a) = a.val)
    (hm : p = midpoint ℝ (f (Sum.inr true)) (f (Sum.inr false)))
    (hGood : ∀ i j k, ¬(IsOld i ∧ IsOld j ∧ IsOld k) →
      f i ≠ f j → f j ≠ f k → f i ≠ f k → ¬Abnormal (EuclideanGeometry.angle (f i) (f j) (f k) / (2*Real.pi))) :
    ∃ q : PairP, p = midpoint ℝ q.1 q.2 ∧ Good (S ∪ range (pickP q)) := by
  let q : PairP := (f (Sum.inr true),f (Sum.inr false))
  have hr : S ∪ range (pickP q) ⊆ range f := by
    rintro a (ha|⟨b,rfl⟩)
    · exact ⟨Sum.inl ⟨a,ha⟩,hf _⟩
    · exact ⟨Sum.inr b, by cases b <;> rfl⟩
  refine ⟨q,hm,?_⟩
  intro a ha b hb c hc hab hbc hac
  obtain ⟨i,rfl⟩ := hr ha
  obtain ⟨j,rfl⟩ := hr hb
  obtain ⟨k,rfl⟩ := hr hc
  by_cases h : IsOld i ∧ IsOld j ∧ IsOld k
  · obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩ := h
    simp only [hf] at hab hbc hac ⊢
    exact G _ i.property _ j.property _ k.property hab hbc hac
  · exact hGood i j k h hab hbc hac

lemma extension (g : (ℕ → Bool) ↪ ℝ) (hg : ∀ p, (g ⁻¹' RootSet p).Countable)
    (p : Plane) (S : Set Plane) (hs : #S < 𝔠) (G : Good S) :
    ∃ q : PairP, p = midpoint ℝ q.1 q.2 ∧ Good (S ∪ range (pickP q)) := by
  classical
  by_cases hp : p ∈ S
  · refine ⟨(p,p), (midpoint_self _ _).symm, ?_⟩
    have hsub : S ∪ range (pickP (p,p)) ⊆ S := by
      rintro a (ha|⟨b,rfl⟩)
      · exact ha
      · cases b <;> exact hp
    exact fun a ha b hb c hc => G a (hsub ha) b (hsub hb) c (hsub hc)
  obtain ⟨y,hy,hy1,hy2⟩ := chooseY p S hs
  let m : Tag S → Motion := motion p y
  obtain ⟨hpairs,hsep⟩ := motion_all hp hy hy1 hy2
  let I := Tag S × Tag S × Tag S
  let B (i : I) := if Cert (m i.1) (m i.2.1) (m i.2.2) then BadMotion (m i.1) (m i.2.1) (m i.2.2) else ∅
  have hB (i : I) : (g ⁻¹' B i).Countable := by
    by_cases h : Cert (m i.1) (m i.2.1) (m i.2.2)
    · simpa only [B,if_pos h] using badMotion_count g hg h
    · simp [B,h]
  have hu := smallUnion (tag_sm S hs) (fun i => g ⁻¹' B i) (fun i => Cardinal.mk_le_aleph0_iff.2 (hB i))
  obtain ⟨x,hx⟩ := choose_from_small g B hu
  let f (i : Tag S) := atPt (m i) x
  apply extension_finish S p G f (fun a => old_at a x) (mid_motion p y x)
  intro i j k hold hij hjk hik hab
  obtain ⟨h₁,h₂⟩ := hsep i j k (fun h => hij (congrArg f h)) (fun h => hjk (congrArg f h)) (fun h => hik (congrArg f h)) hold
  have hcert : Cert (m i) (m j) (m k) := cert_aux (fun h => hij (congrArg (fun v => atPt v x) h))
    (fun h => hjk.symm (congrArg (fun v => atPt v x) h)) h₁ h₂ (hpairs i j) (hpairs k j)
  exact hx (i,j,k) (by simpa only [B,if_pos hcert] using (show x ∈ BadMotion (m i) (m j) (m k) from ⟨hij,hjk.symm,hab⟩))

lemma recMake (hcard : #Plane = 𝔠)
    (h : ∀ p : Plane, ∀ S : Set Plane, #S < 𝔠 → Good S → ∃ q : PairP,
      p = midpoint ℝ q.1 q.2 ∧ Good (S ∪ range (pickP q))) :
    ∃ M : Set Plane, Good M ∧ ∀ p : Plane, ∃ a ∈ M, ∃ b ∈ M, p = midpoint ℝ a b := by
  classical
  obtain ⟨L,W,hord⟩ := Cardinal.exists_ord_eq_type_lt Plane
  letI : LinearOrder Plane := L
  letI : WellFoundedLT Plane := W
  let wf : WellFounded ((· < ·) : Plane → Plane → Prop) := wellFounded_lt
  let prev (p : Plane) (f : ∀ i < p, PairP) : Set Plane :=
    range (fun z : Iio p × Bool => pickP (f z.1 z.1.property) z.2)
  have sm (p : Plane) (f : ∀ i < p, PairP) : #(prev p f) < 𝔠 := by
    refine Cardinal.mk_range_le.trans_lt ?_
    simp only [Cardinal.mk_prod, Cardinal.mk_bool, Cardinal.lift_id]
    have H : #(Iio p) < 𝔠 := hcard ▸ Cardinal.mk_Iio_lt p hord
    exact Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum H (by simpa using Cardinal.nat_lt_continuum 2)
  let step (p : Plane) (f : ∀ i < p, PairP) : PairP :=
    if hg : Good (prev p f) then Classical.choose (h p _ (sm p f) hg) else (p,p)
  let out : Plane → PairP := wf.fix step
  let prevs (p : Plane) : Set Plane := prev p (fun i _ => out i)
  let stage (p : Plane) : Set Plane := prevs p ∪ range (pickP (out p))
  have step_ok (p : Plane) (hg : Good (prevs p)) :
      p = midpoint ℝ (out p).1 (out p).2 ∧ Good (stage p) := by
    have he : out p = Classical.choose (h p _ (sm p (fun i _ => out i)) hg) := by
      rw [show out p = step p (fun i _ => out i) from wf.fix_eq step p]
      have hg' : Good (prev p (fun i _ => out i)) := hg
      simp only [step, dif_pos hg']
    constructor
    · rw [he]
      exact (Classical.choose_spec (h p _ (sm p (fun i _ => out i)) hg)).1
    · change Good (prevs p ∪ range (pickP (out p)))
      rw [he]
      exact (Classical.choose_spec (h p _ (sm p (fun i _ => out i)) hg)).2
  have stage_mem {r i : Plane} (hb : i ≤ r) (t : Bool) : pickP (out i) t ∈ stage r := by
    rcases hb.eq_or_lt with h' | h'
    · exact Or.inr ⟨t, by rw [h']⟩
    · exact Or.inl ⟨(⟨i,h'⟩,t),rfl⟩
  have hstage (p : Plane) : Good (stage p) := by
    induction p using wf.induction with
    | h p ih =>
      apply (step_ok p ?_).2
      rintro _ ⟨⟨i,e⟩,rfl⟩ _ ⟨⟨j,f⟩,rfl⟩ _ ⟨⟨k,g⟩,rfl⟩
      let m : Plane := max i.val (max j.val k.val)
      have hm : m < p := max_lt i.property (max_lt j.property k.property)
      exact ih m hm _ (stage_mem (le_max_left _ _) e) _
        (stage_mem ((le_max_left _ _).trans (le_max_right _ _)) f) _
        (stage_mem ((le_max_right _ _).trans (le_max_right _ _)) g)
  let M : Set Plane := range (fun z : Plane × Bool => pickP (out z.1) z.2)
  refine ⟨M, ?_, ?_⟩
  · rintro _ ⟨⟨i,e⟩,rfl⟩ _ ⟨⟨j,f⟩,rfl⟩ _ ⟨⟨k,g⟩,rfl⟩
    let m : Plane := max i (max j k)
    exact hstage m _ (stage_mem (le_max_left _ _) e) _
      (stage_mem ((le_max_left _ _).trans (le_max_right _ _)) f) _
      (stage_mem ((le_max_right _ _).trans (le_max_right _ _)) g)
  · intro p
    have hp : Good (prevs p) := fun a ha b hb c hc => hstage p a (Or.inl ha) b (Or.inl hb) c (Or.inl hc)
    exact ⟨_,⟨(p,true),rfl⟩,_,⟨(p,false),rfl⟩,(step_ok p hp).1⟩

end OMA.S_mo_293843

open OMA.S_mo_293843 Set Function

theorem OMA.solution : type_of% @OMA.S_mo_293843.main := by
  obtain ⟨g,hg⟩ := witness
  obtain ⟨M,h,hp⟩ := recMake mkPlane (extension g hg)
  refine ⟨M,?_,fun p => Or.inr (hp p)⟩
  intro t ht
  have good (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      ¬ Abnormal (EuclideanGeometry.angle (t.points i) (t.points j) (t.points k) / (2*Real.pi)) :=
    h _ (ht (mem_range_self _)) _ (ht (mem_range_self _)) _ (ht (mem_range_self _))
      (t.independent.injective.ne hij) (t.independent.injective.ne hjk) (t.independent.injective.ne hik)
  rintro (h0|h1|h2)
  · exact good 2 0 1 (by decide) (by decide) (by decide) h0
  · exact good 0 1 2 (by decide) (by decide) (by decide) h1
  · exact good 1 2 0 (by decide) (by decide) (by decide) h2
