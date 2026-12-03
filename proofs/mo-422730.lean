import OMAStatements.S_mo_422730

open scoped NNReal ENNReal Topology
open Filter OMA.S_mo_422730 MvPolynomial

namespace JacobianCounter

abbrev V := Fin 3 → ℂ
abbrev R := ↥(analyticGerms 3)
noncomputable abbrev Xg : R := coordinateGerm 0
noncomputable abbrev Yg : R := coordinateGerm 1
noncomputable abbrev Zg : R := coordinateGerm 2
noncomputable def J : Ideal R := Ideal.span ({Xg * Yg, Yg ^ 2, Xg ^ 2 - Yg * Zg} : Set R)
noncomputable def I : Ideal R := Ideal.span ({Xg, Yg} : Set R)

noncomputable def dividedTerm {n : ℕ} (m : V [×(n+1)]→L[ℂ] ℂ)
    (P : V →L[ℂ] V) (e : V) : V [×n]→L[ℂ] ℂ :=
  ∑ i : Fin (n+1), (m.curryMid i e).compContinuousLinearMap
    (fun j : Fin n => if i.succAbove j < i then ContinuousLinearMap.id ℂ V else P)

lemma dividedTerm_bound {n : ℕ} (m : V [×(n+1)]→L[ℂ] ℂ)
    (P : V →L[ℂ] V) (e : V) (hP : ‖P‖ ≤ 1) :
    ‖dividedTerm m P e‖ ≤ (n+1 : ℝ) * (‖m‖ * ‖e‖) := by
  classical
  unfold dividedTerm
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (n+1), ‖m‖ * ‖e‖ := by
      apply Finset.sum_le_sum
      intro i hi
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      calc
        _ ≤ ‖m.curryMid i e‖ * 1 := by
          gcongr
          calc
            _ ≤ ∏ _j : Fin n, (1 : ℝ) := by
              apply Finset.prod_le_prod (fun j _ => norm_nonneg _)
              intro j hj
              split_ifs
              · exact ContinuousLinearMap.norm_id_le
              · exact hP
            _ = 1 := by simp
        _ ≤ _ := by simpa using (m.curryMid i).le_opNorm e
    _ = _ := by simp [Nat.cast_add]

lemma dividedTerm_eval {n : ℕ} (m : V [×(n+1)]→L[ℂ] ℂ)
    (P : V →L[ℂ] V) (L : V →L[ℂ] ℂ) (e x : V)
    (h : x = P x + L x • e) :
    m (fun _ => x) - m (fun _ => P x) = L x * dividedTerm m P e (fun _ => x) := by
  classical
  let F (k : ℕ) := m (fun j => if j.val < k then x else P x)
  have hF (i : Fin (n+1)) : F (i.val+1) - F i.val =
      L x * ((m.curryMid i e).compContinuousLinearMap
        (fun j : Fin n => if i.succAbove j < i then ContinuousLinearMap.id ℂ V else P)) (fun _ => x) := by
    let v : Fin n → V := fun j => if i.succAbove j < i then x else P x
    have hx : (fun j : Fin (n+1) => if j.val < i.val+1 then x else P x) = i.insertNth x v := by
      funext j
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
      · simp
      · have hne : (i.succAbove k).val ≠ i.val := fun h => Fin.succAbove_ne i k (Fin.ext h)
        have he : (i.succAbove k).val < i.val+1 ↔ i.succAbove k < i := by change _ ↔ (i.succAbove k).val < i.val; omega
        simp [v, he]
    have hp : (fun j : Fin (n+1) => if j.val < i.val then x else P x) = i.insertNth (P x) v := by
      funext j
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩ <;> simp [v]
    have hv : (fun j : Fin n => (if i.succAbove j < i then ContinuousLinearMap.id ℂ V else P) x) = v := by
      funext j
      by_cases hj : i.succAbove j < i <;> simp [v, hj]
    simp only [F, hx, hp, ContinuousMultilinearMap.compContinuousLinearMap_apply, hv]
    change m.curryMid i x v - m.curryMid i (P x) v = L x * m.curryMid i e v
    have hh := congrArg (fun z : V => m.curryMid i z v) h
    change m.curryMid i x v = m.curryMid i (P x + L x • e) v at hh
    rw [hh]
    simp
  simp only [dividedTerm, ContinuousMultilinearMap.sum_apply, Finset.mul_sum, ← hF]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => F (i+1) - F i), Finset.sum_range_sub]
  have hh (j : Fin (n+1)) : j.val < n+1 := j.isLt
  simp only [F, hh, if_true, Nat.not_lt_zero, if_false]

lemma analytic_division (P : V →L[ℂ] V) (L : V →L[ℂ] ℂ) (e : V)
    (hP : ‖P‖ ≤ 1) (he : ‖e‖ ≤ 1) (h : ∀ x, x = P x + L x • e)
    (f : V → ℂ) (hf : AnalyticAt ℂ f 0) :
    ∃ g : V → ℂ, AnalyticAt ℂ g 0 ∧ (fun x => f x - f (P x)) =ᶠ[𝓝 0] (fun x => L x * g x) := by
  obtain ⟨p, hp⟩ := hf
  let q : FormalMultilinearSeries ℂ V ℂ := fun n => dividedTerm (p (n+1)) P e
  have hq : 0 < q.radius := by
    obtain ⟨r, hr, hrp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.radius_pos
    have hrN : 0 < r := by exact_mod_cast hr
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    obtain ⟨C, hC, hCp⟩ := p.norm_mul_pow_le_of_lt_radius hrp
    have hb (n : ℕ) : (n+1 : ℝ) ≤ 2^n := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        push_cast
        rw [pow_succ]
        linarith [show (0 : ℝ) ≤ n by positivity]
    refine lt_of_lt_of_le (show (0 : ℝ≥0∞) < ((r/2 : ℝ≥0) : ℝ≥0∞) by positivity)
      (q.le_radius_of_bound (C / r) fun n => ?_)
    have hn : ‖q n‖ ≤ (n+1 : ℝ) * ‖p (n+1)‖ := by
      refine (dividedTerm_bound _ P e hP).trans ?_
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg _) he
    have hh : ‖q n‖ * (r : ℝ)^n * r ≤ C * 2^n := calc
      ‖q n‖ * (r : ℝ)^n * r ≤ ((n+1 : ℝ) * ‖p (n+1)‖) * (r : ℝ)^n * r := by gcongr
      _ = (n+1 : ℝ) * (‖p (n+1)‖ * (r : ℝ)^(n+1)) := by rw [pow_succ]; ring
      _ ≤ 2^n * C := mul_le_mul (hb n) (hCp _) (by positivity) (by positivity)
      _ = C * 2^n := mul_comm ..
    push_cast
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < 2^n)]
    calc
      _ ≤ (C * 2^n) / (r : ℝ) := (le_div_iff₀ hr').2 hh
      _ = _ := by ring
  have hs := (q.hasFPowerSeriesOnBall hq).hasFPowerSeriesAt
  refine ⟨q.sum, hs.analyticAt, ?_⟩
  have hPT : Tendsto P (𝓝 0) (𝓝 0) := by
    have h := (P.continuous.continuousAt (x := 0)).tendsto
    rwa [map_zero] at h
  filter_upwards [hp.eventually_hasSum, hPT.eventually hp.eventually_hasSum, hs.eventually_hasSum] with x hx hy hz
  simp only [zero_add] at hx hy hz
  have hsub := hx.sub hy
  have hzero : p 0 (fun _ => x) = p 0 (fun _ => P x) := congrArg (p 0) (Subsingleton.elim _ _)
  have htail : HasSum (fun n => p (n+1) (fun _ => x) - p (n+1) (fun _ => P x)) (f x - f (P x)) :=
    (hasSum_nat_add_iff (f := fun n => p n (fun _ => x) - p n (fun _ => P x)) 1).2 (by simpa [hzero] using hsub)
  apply htail.unique
  refine (hz.mul_left (L x)).congr_fun ?_
  intro n
  exact dividedTerm_eval (p (n+1)) P L e x (h x)

noncomputable def ag (f : V → ℂ) (hf : AnalyticAt ℂ f 0) : R := ⟨↑f, ⟨f,hf,rfl⟩⟩
lemma ag_surj (g : R) : ∃ f hf, ag f hf = g := by
  obtain ⟨f,hf,he⟩ := g.property
  exact ⟨f,hf,Subtype.ext he⟩

noncomputable def axisGerms : Subring (Germ (𝓝 (0 : ℂ)) ℂ) where
  carrier := {g | ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ (↑f : Germ (𝓝 (0 : ℂ)) ℂ) = g}
  zero_mem' := ⟨_,analyticAt_const,rfl⟩
  one_mem' := ⟨_,analyticAt_const,rfl⟩
  add_mem' := by rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩; exact ⟨_,hf.add hg,rfl⟩
  mul_mem' := by rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩; exact ⟨_,hf.mul hg,rfl⟩
  neg_mem' := by rintro _ ⟨f,hf,rfl⟩; exact ⟨_,hf.neg,rfl⟩
abbrev S := ↥axisGerms
noncomputable def sg (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) : S := ⟨↑f, ⟨f,hf,rfl⟩⟩
lemma sg_surj (g : S) : ∃ f hf, sg f hf = g := by
  obtain ⟨f,hf,he⟩ := g.property
  exact ⟨f,hf,Subtype.ext he⟩

lemma punctured_ne : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa using ht

instance : NoZeroDivisors S where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro a b h
    obtain ⟨f,hf,rfl⟩ := sg_surj a
    obtain ⟨g,hg,rfl⟩ := sg_surj b
    have he : (fun t => f t * g t) =ᶠ[𝓝 0] (fun _ => 0) := Germ.coe_eq.mp (congrArg Subtype.val h)
    rcases hf.eventually_eq_zero_or_eventually_ne_zero with hz | hn
    · exact Or.inl (Subtype.ext (Germ.coe_eq.mpr hz))
    · apply Or.inr
      apply Subtype.ext
      apply Germ.coe_eq.mpr
      apply hg.frequently_zero_iff_eventually_zero.mp
      apply Eventually.frequently
      filter_upwards [hn, he.filter_mono nhdsWithin_le_nhds] with t ht ht'
      exact (mul_eq_zero.mp ht').resolve_left ht

instance : Nontrivial S := ⟨⟨1, 0, by
  intro h
  have he : ∀ᶠ _t : ℂ in 𝓝 0, (1 : ℂ) = 0 := Germ.coe_eq.mp (congrArg Subtype.val h)
  exact one_ne_zero he.self_of_nhds⟩⟩

noncomputable def insertAxis (i : Fin 3) : ℂ →L[ℂ] V :=
  ContinuousLinearMap.pi (fun j => if j = i then ContinuousLinearMap.id ℂ ℂ else 0)
noncomputable def coord (i : Fin 3) : V →L[ℂ] ℂ := ContinuousLinearMap.proj i
@[simp] lemma coord_apply (i : Fin 3) (v : V) : coord i v = v i := rfl
@[simp] lemma insertAxis_apply (i j : Fin 3) (t : ℂ) : insertAxis i t j = if j = i then t else 0 := by
  by_cases h : j = i <;> simp [insertAxis,h]

noncomputable def lift : S →+* R where
  toFun a := ⟨a.val.compTendsto (fun v : V => v 2) (by exact (continuous_apply 2).tendsto 0), by
    obtain ⟨f,hf,rfl⟩ := sg_surj a
    refine ⟨fun v => f (v 2), ?_, rfl⟩
    exact hf.comp_of_eq ((coord 2).analyticAt 0) rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' := by
    intro a b
    obtain ⟨f,hf,rfl⟩ := sg_surj a
    obtain ⟨g,hg,rfl⟩ := sg_surj b
    rfl
  map_mul' := by
    intro a b
    obtain ⟨f,hf,rfl⟩ := sg_surj a
    obtain ⟨g,hg,rfl⟩ := sg_surj b
    rfl

noncomputable def along (i : Fin 3) : R →+* S where
  toFun a := ⟨a.val.compTendsto (insertAxis i) (by
    have h := (insertAxis i).continuous.tendsto 0
    rwa [map_zero] at h), by
    obtain ⟨f,hf,rfl⟩ := ag_surj a
    exact ⟨f ∘ insertAxis i, hf.comp_of_eq ((insertAxis i).analyticAt 0) (map_zero _), rfl⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' := by
    intro a b
    obtain ⟨f,hf,rfl⟩ := ag_surj a
    obtain ⟨g,hg,rfl⟩ := ag_surj b
    rfl
  map_mul' := by
    intro a b
    obtain ⟨f,hf,rfl⟩ := ag_surj a
    obtain ⟨g,hg,rfl⟩ := ag_surj b
    rfl

lemma along_coord (i j : Fin 3) (h : j ≠ i) : along i (coordinateGerm j) = 0 := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall (fun t => by change insertAxis i t j = 0; simp [h])

lemma along_ne (i : Fin 3) : along i (coordinateGerm i) ≠ 0 := by
  intro h
  have he : ∀ᶠ t : ℂ in 𝓝 0, insertAxis i t i = 0 := Germ.coe_eq.mp (congrArg Subtype.val h)
  have hz : ∀ᶠ t : ℂ in 𝓝[≠] 0, t = 0 := (he.filter_mono nhdsWithin_le_nhds).mono (fun t ht => by simpa using ht)
  obtain ⟨t, ht, ht'⟩ := (hz.and punctured_ne).exists
  exact ht' ht

noncomputable def axisParameter : S := sg id analyticAt_id
lemma lift_parameter : lift axisParameter = Zg := rfl

noncomputable def eraseCoord (i : Fin 3) : V →L[ℂ] V :=
  ContinuousLinearMap.pi (fun j => if j = i then 0 else coord j)
@[simp] lemma eraseCoord_apply (i j : Fin 3) (v : V) : eraseCoord i v j = if j = i then 0 else v j := by
  by_cases h : j = i <;> simp [eraseCoord,h]

lemma split_coord (i : Fin 3) (f : V → ℂ) (hf : AnalyticAt ℂ f 0) :
    ∃ g : V → ℂ, AnalyticAt ℂ g 0 ∧ (fun x => f x - f (eraseCoord i x)) =ᶠ[𝓝 0] (fun x => x i * g x) := by
  apply analytic_division (eraseCoord i) (coord i) (insertAxis i 1) _ _ _ f hf
  · apply (eraseCoord i).opNorm_le_bound zero_le_one
    intro v
    rw [one_mul]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
    intro j
    by_cases h : j = i
    · simp [h]
    · simpa [h] using norm_le_pi_norm v j
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    by_cases h : j = i <;> simp [h]
  · intro x
    funext j
    by_cases h : j = i <;> simp [h, Pi.smul_apply]

lemma decomp (a : R) : ∃ b c, a = lift (along 2 a) + Xg*b + Yg*c := by
  obtain ⟨f,hf,rfl⟩ := ag_surj a
  obtain ⟨g,hg,he⟩ := split_coord 0 f hf
  have hf' : AnalyticAt ℂ (f ∘ eraseCoord 0) 0 := hf.comp_of_eq ((eraseCoord 0).analyticAt 0) (map_zero _)
  obtain ⟨k,hk,hk'⟩ := split_coord 1 (f ∘ eraseCoord 0) hf'
  refine ⟨ag g hg,ag k hk,Subtype.ext (Germ.coe_eq.mpr ?_)⟩
  filter_upwards [he,hk'] with v hv hv'
  change f v = f (insertAxis 2 (v 2)) + v 0 * g v + v 1 * k v
  change f v - f (eraseCoord 0 v) = v 0 * g v at hv
  change f (eraseCoord 0 v) - f (eraseCoord 0 (eraseCoord 1 v)) = v 1 * k v at hv'
  have ht : eraseCoord 0 (eraseCoord 1 v) = insertAxis 2 (v 2) := by
    funext i
    fin_cases i <;> simp
  rw [ht] at hv'
  linear_combination hv + hv'

lemma jet_vanish (a b c : ℂ) (H : ℂ → ℂ) (hH : ContinuousAt H 0)
    (he : ∀ᶠ s : ℂ in 𝓝 0, a + s*b + s^2*c = s^3*H s) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha := he.self_of_nhds
  simp at ha
  have he' : ∀ᶠ s : ℂ in 𝓝[≠] 0, b + s*c = s^2*H s := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, punctured_ne] with s hs hs'
    apply mul_left_cancel₀ hs'
    linear_combination hs - ha
  have hb' : b + 0*c = 0^2*H 0 :=
    tendsto_nhds_unique_of_eventuallyEq
      (((continuousAt_const.add (continuousAt_id.mul continuousAt_const)) : ContinuousAt (fun s : ℂ => b + s*c) 0).tendsto.mono_left nhdsWithin_le_nhds)
      ((((continuousAt_id.pow 2).mul hH) : ContinuousAt (fun s : ℂ => s^2*H s) 0).tendsto.mono_left nhdsWithin_le_nhds) he'
  have hb : b = 0 := by simpa using hb'
  have he'' : ∀ᶠ s : ℂ in 𝓝[≠] 0, c = s*H s := by
    filter_upwards [he', punctured_ne] with s hs hs'
    apply mul_left_cancel₀ hs'
    linear_combination hs - hb
  have hc : c = 0 * H 0 :=
    tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
      (((continuousAt_id.mul hH) : ContinuousAt (fun s : ℂ => s*H s) 0).tendsto.mono_left nhdsWithin_le_nhds) he''
  exact ⟨ha,hb,by simpa using hc⟩

lemma jet_unique (a b c : S) (h : lift a + Xg * lift b + Yg * lift c ∈ J) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨A,hA,rfl⟩ := sg_surj a
  obtain ⟨B,hB,rfl⟩ := sg_surj b
  obtain ⟨C,hC,rfl⟩ := sg_surj c
  obtain ⟨u,_,hv,hu⟩ := Ideal.mem_span_insert.mp h
  obtain ⟨v,_,hw,hv'⟩ := Ideal.mem_span_insert.mp hv
  obtain ⟨w,hw'⟩ := Ideal.mem_span_singleton'.mp hw
  rw [hv', ← hw'] at hu
  obtain ⟨U,hU,rfl⟩ := ag_surj u
  obtain ⟨W,hW,rfl⟩ := ag_surj v
  obtain ⟨T,hT,rfl⟩ := ag_surj w
  have he : ∀ᶠ x : V in 𝓝 0, A (x 2) + x 0 * B (x 2) + x 1 * C (x 2) =
        U x * (x 0 * x 1) + (W x * (x 1)^2 + T x * ((x 0)^2-x 1*x 2)) :=
    Germ.coe_eq.mp (congrArg Subtype.val hu)
  let zaxis (t : ℂ) : V := ![0,0,t]
  have hza : Continuous zaxis := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [zaxis] <;> fun_prop
  have hzt : Tendsto zaxis (𝓝 0) (𝓝 0) := by
    have hm : zaxis 0 = 0 := by ext i; fin_cases i <;> rfl
    simpa only [hm] using hza.tendsto 0
  obtain ⟨O,hOsub,hOopen,hOmem⟩ := mem_nhds_iff.mp he
  have huO : ∀ᶠ t in 𝓝 (0 : ℂ), zaxis t ∈ {x | ContinuousAt U x} :=
    hzt.eventually (hU.eventually_analyticAt.mono (fun x hx => hx.continuousAt))
  have hwO : ∀ᶠ t in 𝓝 (0 : ℂ), zaxis t ∈ {x | ContinuousAt W x} :=
    hzt.eventually (hW.eventually_analyticAt.mono (fun x hx => hx.continuousAt))
  have hall : ∀ᶠ t : ℂ in 𝓝[≠] 0, A t = 0 ∧ B t = 0 ∧ C t = 0 := by
    filter_upwards [punctured_ne, (hzt.eventually (hOopen.mem_nhds hOmem)).filter_mono nhdsWithin_le_nhds,
      huO.filter_mono nhdsWithin_le_nhds, hwO.filter_mono nhdsWithin_le_nhds] with t ht hto htu htw
    let path (s : ℂ) : V := ![s,s^2/t,t]
    have hp0 : path 0 = zaxis t := by ext i; fin_cases i <;> simp [path,zaxis]
    have hp : Continuous path := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [path] <;> fun_prop
    have hpt : Tendsto path (𝓝 0) (𝓝 (zaxis t)) := by simpa only [hp0] using hp.tendsto 0
    have huc : ContinuousAt (fun s => U (path s)) 0 := htu.comp_of_eq hp.continuousAt hp0
    have hwc : ContinuousAt (fun s => W (path s)) 0 := htw.comp_of_eq hp.continuousAt hp0
    have hcont : ContinuousAt (fun s => U (path s) / t + s * W (path s) / t^2) 0 :=
      (huc.div_const _).add ((continuousAt_id.mul hwc).div_const _)
    obtain ⟨h1,h2,h3⟩ := jet_vanish (A t) (B t) (C t/t) _ hcont (by
      filter_upwards [hpt.eventually (hOopen.mem_nhds hto)] with s hs
      have hh := hOsub hs
      change A t + s * B t + (s^2/t) * C t = U (path s) * (s*(s^2/t)) +
        (W (path s) * (s^2/t)^2 + T (path s) * (s^2 - (s^2/t)*t)) at hh
      rw [div_mul_cancel₀ _ ht, sub_self, mul_zero, add_zero] at hh
      linear_combination hh)
    exact ⟨h1,h2,(div_eq_zero_iff.mp h3).resolve_right ht⟩
  refine ⟨?_,?_,?_⟩
  all_goals
    apply Subtype.ext
    apply Germ.coe_eq.mpr
  · exact hA.frequently_zero_iff_eventually_zero.mp (hall.mono (fun _ h => h.1)).frequently
  · exact hB.frequently_zero_iff_eventually_zero.mp (hall.mono (fun _ h => h.2.1)).frequently
  · exact hC.frequently_zero_iff_eventually_zero.mp (hall.mono (fun _ h => h.2.2)).frequently

lemma j_ker : J ≤ RingHom.ker (along 2) := by
  apply Ideal.span_le.mpr
  have hx : along 2 Xg = 0 := along_coord _ _ (by decide)
  have hy : along 2 Yg = 0 := along_coord _ _ (by decide)
  rintro _ (rfl | rfl | rfl) <;> change along 2 _ = 0 <;> simp [hx,hy]

noncomputable abbrev q : R →+* (R ⧸ J) := Ideal.Quotient.mk _
lemma xy : q Xg * q Yg = 0 := by
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)
lemma yy : q Yg ^ 2 = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)
lemma xx : q Xg ^ 2 = q Yg * q Zg := by
  rw [← sub_eq_zero, ← map_pow, ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

lemma linear_mem_I (b c : R) : Xg*b + Yg*c ∈ I := by
  rw [mul_comm Xg b, mul_comm Yg c]
  exact I.add_mem (I.mul_mem_left b (Ideal.subset_span (by simp)))
    (I.mul_mem_left c (Ideal.subset_span (by simp)))

lemma rad : J.radical = I := by
  apply le_antisymm
  · intro r hr
    obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hr
    have h := j_ker hn
    change along 2 (r^n) = 0 at h
    rw [map_pow] at h
    have hz : along 2 r = 0 := by
      by_contra hnz
      exact pow_ne_zero n hnz h
    obtain ⟨b,c,hr'⟩ := decomp r
    rw [hr',hz,map_zero,zero_add]
    exact linear_mem_I _ _
  · apply Ideal.span_le.mpr
    rintro _ (rfl | rfl)
    · refine ⟨3, (Ideal.Quotient.eq_zero_iff_mem).mp ?_⟩
      change q (Xg^3) = 0
      rw [map_pow, pow_succ, xx]
      linear_combination (q Zg)*xy
    · refine ⟨2, (Ideal.Quotient.eq_zero_iff_mem).mp ?_⟩
      change q (Yg^2) = 0
      rw [map_pow, yy]

lemma form (r : R) : ∃ a b c : S, q r = q (lift a + Xg*lift b + Yg*lift c) := by
  obtain ⟨u,v,ha⟩ := decomp r
  obtain ⟨l,m,hb⟩ := decomp u
  obtain ⟨l',m',hc⟩ := decomp v
  obtain ⟨b,c,hd⟩ := decomp l
  refine ⟨along 2 r,along 2 u,along 2 v + axisParameter * along 2 l,?_⟩
  conv_lhs => rw [ha,hb,hc]
  simp only [map_add,map_mul,lift_parameter]
  have he : q Xg ^ 2 * q l = q Yg * q Zg * q (lift (along 2 l)) := by
    rw [xx]
    conv_lhs => rw [hd]
    simp only [map_add,map_mul]
    linear_combination (q Zg * q b)*xy + (q Zg * q c)*yy
  linear_combination (q l' + q m)*xy + (q m')*yy + he

lemma prim : J.IsPrimary := by
  apply Ideal.isPrimary_iff.mpr
  refine ⟨?_,?_⟩
  · intro h
    have ho : (1 : R) ∈ J := by rw [h]; trivial
    have hn := j_ker ho
    change along 2 1 = 0 at hn
    simp at hn
  · intro u v huv
    by_cases hv : v ∈ J.radical
    · exact Or.inr hv
    left
    obtain ⟨a,b,c,hu⟩ := form u
    obtain ⟨d,e,f,hv'⟩ := form v
    have haxis : along 2 v = d := by
      have hs : q (v - (lift d + Xg*lift e + Yg*lift f)) = 0 := by rw [map_sub,hv',sub_self]
      have hs' := j_ker (Ideal.Quotient.eq_zero_iff_mem.mp hs)
      change along 2 (v - (lift d + Xg*lift e + Yg*lift f)) = 0 at hs'
      have hh : along 2 (lift d) = d := by
        obtain ⟨F,hF,rfl⟩ := sg_surj d
        apply Subtype.ext
        apply Germ.coe_eq.mpr
        exact Eventually.of_forall (fun t => by change F (insertAxis 2 t 2) = F t; simp)
      have hx : along 2 Xg = 0 := along_coord _ _ (by decide)
      have hy : along 2 Yg = 0 := along_coord _ _ (by decide)
      simpa [map_sub,hx,hy,hh,sub_eq_zero] using hs'
    have hd : d ≠ 0 := by
      intro h
      apply hv
      rw [rad]
      obtain ⟨b',c',hv''⟩ := decomp v
      rw [hv'',haxis,h,map_zero,zero_add]
      exact linear_mem_I _ _
    have hm : q (lift (a*d) + Xg * lift (a*e+b*d) + Yg * lift (a*f+c*d+axisParameter*b*e)) = q (u*v) := by
      conv_rhs => rw [map_mul,hu,hv']
      simp only [map_add,map_mul,lift_parameter]
      linear_combination -(q (lift b) * q (lift f) + q (lift c) * q (lift e))*xy - q (lift c)*q (lift f)*yy - q (lift b)*q (lift e)*xx
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr huv] at hm
    obtain ⟨ha,hb,hc⟩ := jet_unique _ _ _ ((Ideal.Quotient.eq_zero_iff_mem).mp hm)
    have ha' := (mul_eq_zero.mp ha).resolve_right hd
    have hb' : b = 0 := by rw [ha',zero_mul,zero_add] at hb; exact (mul_eq_zero.mp hb).resolve_right hd
    have hc' : c = 0 := by rw [ha',hb',zero_mul,mul_zero,zero_add,zero_mul,add_zero] at hc; exact (mul_eq_zero.mp hc).resolve_right hd
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    rw [hu,ha',hb',hc']
    simp

noncomputable def F : MvPolynomial (Fin 3) ℂ := C (2 : ℂ) * X 0 ^ 2 * X 1 - X 1 ^ 2 * X 2
lemma F_hom : F.IsHomogeneous 3 := by
  unfold F
  exact (((isHomogeneous_C (Fin 3) (2 : ℂ)).mul ((isHomogeneous_X ℂ (0 : Fin 3)).pow 2)).mul
    (isHomogeneous_X ℂ 1)).sub (((isHomogeneous_X ℂ (1 : Fin 3)).pow 2).mul (isHomogeneous_X ℂ 2))
noncomputable def D (i : Fin 3) : R := polynomialGerm (pderiv i F)
@[simp] lemma pol_X (i : Fin 3) : polynomialGerm (X i : MvPolynomial (Fin 3) ℂ) = coordinateGerm i := by
  simp [polynomialGerm]
@[simp] lemma pol_C2 : polynomialGerm (C (2 : ℂ) : MvPolynomial (Fin 3) ℂ) = 2 := by
  simp only [polynomialGerm, coe_eval₂Hom, eval₂_C]
  exact map_ofNat (constantGerm 3) 2
@[simp] lemma pol_2 : polynomialGerm (2 : MvPolynomial (Fin 3) ℂ) = 2 := map_ofNat _ _
lemma D0 : D 0 = 4 * (Xg * Yg) := by
  unfold D F
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  norm_num [pderiv_mul, pderiv_pow, pderiv_C, h10,h20, pderiv_X_of_ne]
  ring
lemma D1 : D 1 = 2 * (Xg ^ 2 - Yg * Zg) := by
  unfold D F
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [pderiv_mul, pderiv_pow, pderiv_C, h01,h21, pderiv_X_of_ne]
  ring
lemma D2 : D 2 = -(Yg ^ 2) := by
  unfold D F
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [pderiv_mul, pderiv_pow, pderiv_C, h02,h12, pderiv_X_of_ne]

lemma indices_eq : {i : Fin 3 | i.val < 3 - 1} = ({0,1} : Set (Fin 3)) := by
  ext i
  fin_cases i <;> decide

lemma span_F : Ideal.span (insert (polynomialGerm F) (Set.range D)) = J := by
  have a : Xg * Yg ∈ J := Ideal.subset_span (by simp)
  have b : Yg ^ 2 ∈ J := Ideal.subset_span (by simp)
  have c : Xg ^ 2 - Yg * Zg ∈ J := Ideal.subset_span (by simp)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ (rfl | ⟨i,rfl⟩)
    · have hh : polynomialGerm F = (2*Xg) * (Xg*Yg) - Zg * Yg^2 := by simp [F]; ring
      rw [hh]
      exact J.sub_mem (J.mul_mem_left _ a) (J.mul_mem_left _ b)
    · fin_cases i
      · exact D0 ▸ (J.mul_mem_left 4 a)
      · exact D1 ▸ (J.mul_mem_left 2 c)
      · exact D2 ▸ (J.neg_mem b)
  · let A := Ideal.span (insert (polynomialGerm F) (Set.range D))
    have hin (i : Fin 3) : D i ∈ A := Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i,rfl⟩)
    have ha : Xg * Yg ∈ A := by
      have h := A.mul_mem_left (constantGerm 3 (1/4)) (hin 0)
      rw [D0, ← mul_assoc] at h
      have hh : constantGerm 3 (1/4) * 4 = 1 := by rw [← map_ofNat (constantGerm 3) (4 : ℕ), ← map_mul]; norm_num
      rwa [hh, one_mul] at h
    have hc : Xg ^ 2 - Yg * Zg ∈ A := by
      have h := A.mul_mem_left (constantGerm 3 (1/2)) (hin 1)
      rw [D1, ← mul_assoc] at h
      have hh : constantGerm 3 (1/2) * 2 = 1 := by rw [← map_ofNat (constantGerm 3) (2 : ℕ), ← map_mul]; norm_num
      rwa [hh, one_mul] at h
    have hb := A.neg_mem (hin 2)
    rw [D2, neg_neg] at hb
    apply Ideal.span_le.mpr
    rintro _ (rfl | rfl | rfl) <;> assumption

lemma not_rad : (Ideal.span (D '' {i : Fin 3 | i.val < 3 - 1})).radical ≠ I := by
  intro h
  have hK : Ideal.span (D '' {i : Fin 3 | i.val < 3 - 1}) ≤ RingHom.ker (along 1) := by
    rw [indices_eq, Set.image_insert_eq, Set.image_singleton]
    apply Ideal.span_le.mpr
    have hx : along 1 Xg = 0 := along_coord _ _ (by decide)
    have hz : along 1 Zg = 0 := along_coord _ _ (by decide)
    rintro _ (rfl | rfl) <;> change along 1 _ = 0
    · simp [D0,hx]
    · simp [D1,hx,hz]
  have hy : Yg ∈ I := Ideal.subset_span (by simp)
  rw [← h] at hy
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hy
  have hh := hK hn
  change along 1 (Yg^n) = 0 at hh
  rw [map_pow] at hh
  exact pow_ne_zero n (along_ne 1) hh

end JacobianCounter

open JacobianCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422730.main) := by
  intro h
  have hi : Ideal.span (coordinateGerm '' {i : Fin 3 | i.val < 3 - 1}) = I := by
    rw [indices_eq, Set.image_insert_eq, Set.image_singleton]
    rfl
  have H := h 3 3 (by decide) F F_hom
  change (Ideal.span (insert (polynomialGerm F) (Set.range D))).radical = _ →
    (Ideal.span (insert (polynomialGerm F) (Set.range D))).IsPrimary → _ at H
  rw [span_F, hi] at H
  exact not_rad (H rad prim)
