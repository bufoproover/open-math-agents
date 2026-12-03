import OMAStatements.S_mo_414036

open OMA.S_mo_414036 Set Filter Complex
open scoped Topology

noncomputable def Xlin (p : Plane) : Plane := (p.1 / 2, p.2)
noncomputable def invLin (p : Plane) : ℂ := p.2 / p.1 ^ 2

lemma derivFst {f : ℂ → Plane} {d : Plane} {a : ℂ} (h : HasDerivAt f d a) :
    HasDerivAt (fun x => (f x).1) d.1 a :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt a h
lemma derivSnd {f : ℂ → Plane} {d : Plane} {a : ℂ} (h : HasDerivAt f d a) :
    HasDerivAt (fun x => (f x).2) d.2 a :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt a h

lemma stripODE (k : ℂ) (f : ℂ → ℂ) (U : Set ℂ) (ho : IsOpen U) (hc : IsPreconnected U)
    (hd : ∀ t ∈ U, HasDerivAt f (k * f t) t) {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) :
    f b = exp (k * (b-a)) * f a := by
  let g := fun t => exp (-k*t) * f t
  have hg (t) (ht : t ∈ U) : HasDerivAt g 0 t := by
    have he : HasDerivAt (fun x => exp (-k*x)) (exp (-k*t) * -k) t := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (Complex.hasDerivAt_exp (-k*t)).comp t ((hasDerivAt_id t).const_mul (-k))
    have hh : HasDerivAt g ((exp (-k*t) * -k) * f t + exp (-k*t) * (k*f t)) t :=
      he.mul (hd t ht)
    have hz : (exp (-k*t) * -k) * f t + exp (-k*t) * (k*f t) = 0 := by ring
    rwa [hz] at hh
  have h := ho.is_const_of_deriv_eq_zero hc (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hg t ht).deriv) ha hb
  change exp (-k*a) * f a = exp (-k*b) * f b at h
  calc
    f b = exp (k*b) * (exp (-k*b) * f b) := by rw [← mul_assoc, ← exp_add]; simp
    _ = exp (k*(b-a)) * f a := by rw [← h, ← mul_assoc, ← exp_add]; ring_nf

lemma plaqueInv {e : OpenPartialHomeomorph Plane Plane} {p q : Plane}
    (he : IsFlowBox Xlin e) (hpq : InSamePlaque e p q) : invLin p = invLin q := by
  rcases hpq with ⟨hp,hq,heq⟩
  rcases he with ⟨⟨U,V,ho,hV,hc,hsrc⟩, _, _, hder⟩
  have hp' := e.map_target hp
  have hq' := e.map_target hq
  rw [hsrc] at hp' hq'
  let a := (e.symm p).1
  let b := (e.symm q).1
  let v := (e.symm p).2
  have hd (t) (ht : t ∈ U) := (hder (t,v) (hsrc.symm ▸ (show (t,v) ∈ U ×ˢ V from ⟨ht,hp'.2⟩))).2
  have h1 := stripODE (1/2) (fun t => (e (t,v)).1) U ho hc.isPreconnected
    (fun t ht => by simpa [Xlin, div_eq_mul_inv, mul_comm] using derivFst (hd t ht)) hp'.1 hq'.1
  have h2 := stripODE 1 (fun t => (e (t,v)).2) U ho hc.isPreconnected
    (fun t ht => by simpa [Xlin] using derivSnd (hd t ht)) hp'.1 hq'.1
  change (e (b,v)).1 = _ at h1
  rw [show (b,v) = e.symm q from Prod.ext rfl heq, show (a,v) = e.symm p from rfl, e.right_inv hp, e.right_inv hq] at h1 h2
  have he2 : exp (1 / 2 * (b-a)) ^ 2 = exp (b-a) := by
    rw [pow_two, ← exp_add]; congr 1; ring
  unfold invLin
  rw [h1, h2, one_mul, mul_pow, he2, mul_div_mul_left _ _ (exp_ne_zero _)]

lemma localInv {f : ℂ → ℂ} {a d : ℂ} (hf : AnalyticAt ℂ f a) (hd : HasDerivAt f d a) (hne : d ≠ 0) :
    ∃ U ∈ 𝓝 a, InjOn f U := by
  have hstrict : HasStrictDerivAt f d a := by
    have hh := hf.hasStrictFDerivAt
    rw [hd.hasFDerivAt.fderiv] at hh
    exact hh
  let g := HasStrictDerivAt.localInverse f d a hstrict hne
  have h : ∀ᶠ x in 𝓝 a, g (f x) = x := hstrict.eventually_left_inverse hne
  refine ⟨{x | g (f x) = x}, h, ?_⟩
  intro x hx y hy he
  change g (f x) = x at hx
  change g (f y) = y at hy
  rw [he, hy] at hx
  exact hx.symm

lemma invTrans {p : ℂ → Plane} (hp : IsTransversal Xlin p) (hx : (p 0).1 ≠ 0) :
    ∃ U ∈ 𝓝 (0 : ℂ), InjOn (invLin ∘ p) U := by
  obtain ⟨_, ha, v, hd, hne⟩ := hp
  have dd := (derivSnd hd).div ((derivFst hd).pow 2) (pow_ne_zero 2 hx)
  have hf := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (p 0)
  have hs := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (p 0)
  have hA : AnalyticAt ℂ (invLin ∘ p) 0 :=
    (AnalyticAt.comp_of_eq hs ha rfl).div ((AnalyticAt.comp_of_eq hf ha rfl).pow 2) (pow_ne_zero 2 hx)
  apply localInv hA dd
  intro hh
  apply hne (v.1 / ((p 0).1 / 2))
  apply Prod.ext
  · change v.1 = (v.1 / ((p 0).1 / 2)) * ((p 0).1 / 2)
    field_simp
  · change v.2 = (v.1 / ((p 0).1 / 2)) * (p 0).2
    field_simp at hh ⊢
    simp [Pi.pow_apply] at hh
    apply mul_right_cancel₀ hx
    linear_combination hh

lemma holOnAxis {p : Plane} (hp : HasNontrivialHolonomy Xlin p) : p.1 = 0 := by
  by_contra hx
  obtain ⟨n,s,h,hn,hp,ht,hbox,h0,ha,hend,hne⟩ := hp
  have hs : (s 0 0).1 ≠ 0 := hp.symm ▸ hx
  obtain ⟨U,hU,hu⟩ := invTrans (ht 0) hs
  have hsteps (i : Fin n) : (invLin ∘ s i.castSucc) =ᶠ[𝓝 0] (invLin ∘ s i.succ) := by
    obtain ⟨e,he,hp⟩ := hbox i
    exact hp.mono fun u hu => plaqueInv he hu
  have hchain : ∀ i : Fin (n+1), (invLin ∘ s 0) =ᶠ[𝓝 0] (invLin ∘ s i) :=
    Fin.induction EventuallyEq.rfl (fun i hi => hi.trans (hsteps i))
  have hhU : ∀ᶠ u in 𝓝 0, h u ∈ U := by
    have hh := ha.continuousAt
    rw [ContinuousAt, h0] at hh
    exact hh hU
  apply hne
  filter_upwards [hU,hhU,hchain (Fin.last n),hend] with u hu₁ hu₂ hc he
  apply hu hu₂ hu₁
  simpa [Function.comp_def, he] using hc.symm

noncomputable def halfExp (t : ℂ) : ℂ := exp (t / 2)
def strip : Set ℂ := {t | -Real.pi < t.im ∧ t.im < Real.pi}
lemma openStrip : IsOpen strip := (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
lemma connStrip : IsConnected strip := by
  have hc : Convex ℝ strip := by
    change Convex ℝ (im ⁻¹' Ioo (-Real.pi) Real.pi)
    exact (convex_Ioo _ _).linear_preimage imCLM.toLinearMap
  exact ⟨⟨0, by simpa [strip] using Real.pi_pos⟩, hc.isPreconnected⟩

lemma halfDeriv (t : ℂ) : HasDerivAt halfExp (halfExp t / 2) t := by
  change HasDerivAt (fun x : ℂ => exp (x / 2)) (exp (t / 2) / 2) t
  simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
    (Complex.hasDerivAt_exp (t / 2)).comp t ((hasDerivAt_id t).div_const (2 : ℂ))
lemma halfNe (t : ℂ) : halfExp t ≠ 0 := exp_ne_zero _

lemma anaFst (p : Plane) : AnalyticAt ℂ (fun q : Plane => q.1) p :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p
lemma anaSnd (p : Plane) : AnalyticAt ℂ (fun q : Plane => q.2) p :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p

lemma forwardAn (a : ℂ) : AnalyticOnNhd ℂ (fun p : Plane => (halfExp p.1 * p.2, a * exp p.1)) (strip ×ˢ univ) := by
  intro p hp
  have hf := anaFst p
  have hs := anaSnd p
  unfold halfExp
  fun_prop

lemma inverseAn (a : ℂ) (_ha : a ≠ 0) : AnalyticOnNhd ℂ (fun p : Plane => let t := log (p.2 / a); (t, p.1 / halfExp t)) {p | p.2 / a ∈ slitPlane} := by
  intro p hp
  have hs := anaSnd p
  have hd : AnalyticAt ℂ (fun q : Plane => q.2 / a) p := by fun_prop
  have ht : AnalyticAt ℂ (fun q : Plane => log (q.2 / a)) p :=
    AnalyticAt.fun_comp_of_eq (analyticAt_clog hp) hd rfl
  have he : AnalyticAt ℂ (fun q : Plane => halfExp (log (q.2 / a))) p := by
    unfold halfExp
    fun_prop
  exact ht.prod (AnalyticAt.div (anaFst p) he (halfNe _))

noncomputable def linBox (a : ℂ) (ha : a ≠ 0) : OpenPartialHomeomorph Plane Plane where
  toFun p := (halfExp p.1 * p.2, a * exp p.1)
  invFun p := let t := log (p.2 / a); (t, p.1 / halfExp t)
  source := strip ×ˢ univ
  target := {p | p.2 / a ∈ slitPlane}
  map_source' := by
    rintro ⟨t, v⟩ ht
    change a * exp t / a ∈ slitPlane
    rw [mul_comm, mul_div_cancel_right₀ _ ha]
    exact Complex.expOpenPartialHomeomorph.map_source ht.1
  map_target' := by
    intro p hp
    exact ⟨Complex.expOpenPartialHomeomorph.map_target hp, mem_univ _⟩
  left_inv' := by
    rintro ⟨t,v⟩ ht
    dsimp
    have hh : a * exp t / a = exp t := by field_simp
    rw [hh, Complex.log_exp ht.1.1 ht.1.2.le]
    simp [mul_div_cancel_left₀, halfNe]
  right_inv' := by
    intro p hp
    dsimp
    rw [Complex.exp_log (slitPlane_ne_zero hp)]
    apply Prod.ext <;> dsimp <;> field_simp [halfNe, ha]
  open_source := openStrip.prod isOpen_univ
  open_target := isOpen_slitPlane.preimage (by fun_prop)
  continuousOn_toFun := (forwardAn a).continuousOn
  continuousOn_invFun := (inverseAn a ha).continuousOn

lemma linBox_flow (a : ℂ) (ha : a ≠ 0) : IsFlowBox Xlin (linBox a ha) := by
  refine ⟨⟨strip, univ, openStrip, isOpen_univ, connStrip, rfl⟩, forwardAn a, inverseAn a ha, ?_⟩
  rintro ⟨t,v⟩ h
  constructor
  · intro hz
    have h' := congrArg Prod.snd hz
    exact (mul_ne_zero ha (exp_ne_zero t)) h'
  · have hd := ((halfDeriv t).mul_const v).prodMk ((Complex.hasDerivAt_exp t).const_mul a)
    change HasDerivAt (fun s => (halfExp s * v, a * exp s)) (halfExp t * v / 2, a * exp t) t
    convert hd using 1
    congr 1
    ring

lemma boxed {a t₁ t₂ v : ℂ} (ha : a ≠ 0) (h₁ : t₁ ∈ strip) (h₂ : t₂ ∈ strip) :
    InSamePlaque (linBox a ha) (halfExp t₁ * v, a * exp t₁) (halfExp t₂ * v, a * exp t₂) := by
  let e := linBox a ha
  have h₁' : (t₁,v) ∈ e.source := ⟨h₁, trivial⟩
  have h₂' : (t₂,v) ∈ e.source := ⟨h₂, trivial⟩
  change InSamePlaque e (e (t₁,v)) (e (t₂,v))
  exact ⟨e.map_source h₁', e.map_source h₂', by rw [e.left_inv h₁', e.left_inv h₂']⟩

lemma axisNZ {b : ℂ} (hb : b ≠ 0) : Xlin (0,b) ≠ 0 :=
  fun h => hb (congrArg Prod.snd h)
lemma axisReal (b : ℂ) (hb : b ≠ 0) :
    ∃ q, OnSameRegularLeaf Xlin (0,b) q ∧ q.1.im = 0 ∧ q.2.im = 0 := by
  have go (c : ℂ) (hc : c ≠ 0) (hci : c.im = 0) (hs : c / b ∈ slitPlane) :
      ∃ q, OnSameRegularLeaf Xlin (0,b) q ∧ q.1.im = 0 ∧ q.2.im = 0 := by
    refine ⟨(0,c), ⟨axisNZ hb, axisNZ hc, Relation.ReflTransGen.single ?_⟩, zero_im, hci⟩
    refine ⟨linBox b hb, linBox_flow b hb, ?_, hs, ?_⟩
    · change b / b ∈ slitPlane
      rw [div_self hb]
      exact one_mem_slitPlane
    · change (0 : ℂ) / _ = 0 / _
      simp
  by_cases hs : 1 / b ∈ slitPlane
  · exact go 1 one_ne_zero one_im hs
  · apply go (-1) (by norm_num) (by simp)
    rw [neg_div]
    have hn : 1 / b ≠ 0 := div_ne_zero one_ne_zero hb
    rw [mem_slitPlane_iff] at hs ⊢
    push Not at hs
    left
    rw [neg_re]
    have hne : (1 / b).re ≠ 0 := fun hr => hn (Complex.ext hr hs.2)
    exact neg_pos.mpr (lt_of_le_of_ne hs.1 hne)

lemma axisTr (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsTransversal Xlin (fun u => (a * u, b)) := by
  have ha' : AnalyticAt ℂ (fun u : ℂ => (a * u, b)) 0 := by fun_prop
  refine ⟨by simpa only [mul_zero] using axisNZ hb, ha', (a,0), ?_, ?_⟩
  · simpa using ((hasDerivAt_id (0:ℂ)).const_mul a).prodMk (hasDerivAt_const 0 b)
  · intro c hc
    apply ha
    simpa [Xlin] using congrArg Prod.fst hc

lemma halfSq (t : ℂ) : halfExp t * halfExp t = exp t := by
  rw [halfExp, ← exp_add]
  congr 1
  ring

lemma axisHol : HasNontrivialHolonomy Xlin (0,1) := by
  let T : ℂ := (↑(Real.pi / 2) : ℂ) * I
  have hT : T ∈ strip := by
    change -Real.pi < T.im ∧ T.im < Real.pi
    dsimp [T]
    simp [Complex.mul_im]
    constructor <;> linarith [Real.pi_pos]
  have hT' : -T ∈ strip := by
    change -Real.pi < (-T).im ∧ (-T).im < Real.pi
    rw [neg_im]
    change -Real.pi < T.im ∧ T.im < Real.pi at hT
    constructor <;> linarith [hT.1, hT.2]
  have hE : exp T = I := by
    simpa [T] using Complex.exp_pi_div_two_mul_I
  have hE' : exp (-T) = -I := by
    rw [exp_neg, hE]
    have hn := I_ne_zero
    field_simp
    simp
  let A := halfExp (-T)
  let B := halfExp T
  have hAA : A*A = -I := (halfSq _).trans hE'
  have hBB : B*B = I := (halfSq _).trans hE
  let s : Fin 3 → ℂ → Plane := ![fun u => (A * (A*u), 1), fun u => (B * (A*u), -1), fun u => (B * (B*u), 1)]
  refine ⟨2,s,fun u => -u,by omega,?_,?_,?_,neg_zero,by fun_prop,?_,?_⟩
  · change (A * (A * 0), (1:ℂ)) = (0,1)
    simp
  · intro i
    fin_cases i
    · change IsTransversal Xlin (fun u => (A * (A*u), 1))
      simp only [← mul_assoc]
      exact axisTr _ _ (mul_ne_zero (halfNe _) (halfNe _)) one_ne_zero
    · change IsTransversal Xlin (fun u => (B * (A*u), -1))
      simp only [← mul_assoc]
      exact axisTr _ _ (mul_ne_zero (halfNe _) (halfNe _)) (by norm_num)
    · change IsTransversal Xlin (fun u => (B * (B*u), 1))
      simp only [← mul_assoc]
      exact axisTr _ _ (mul_ne_zero (halfNe _) (halfNe _)) one_ne_zero
  · intro i
    fin_cases i
    · refine ⟨linBox I I_ne_zero, linBox_flow I I_ne_zero, Eventually.of_forall fun u => ?_⟩
      change InSamePlaque (linBox I I_ne_zero) (A * (A*u), 1) (B * (A*u), -1)
      simpa [← show halfExp (-T) = A from rfl, ← show halfExp T = B from rfl, hE, hE', I_mul_I] using
        (boxed (v := A*u) I_ne_zero hT' hT)
    · have hn : -I ≠ 0 := neg_ne_zero.mpr I_ne_zero
      refine ⟨linBox (-I) hn, linBox_flow (-I) hn, Eventually.of_forall fun u => ?_⟩
      change InSamePlaque (linBox (-I) hn) (B * (A*u), -1) (B * (B*u), 1)
      have hh : A * (B*u) = B * (A*u) := by ring
      simpa [hE, hE', I_mul_I, show halfExp (-T) = A from rfl, show halfExp T = B from rfl, hh] using
        (boxed (v := B*u) hn hT' hT)
  · apply Eventually.of_forall
    intro u
    change (B * (B*u), (1:ℂ)) = (A * (A*(-u)),1)
    rw [← mul_assoc, ← mul_assoc, hAA, hBB]
    simp
  · intro hh
    have hd := (hasDerivAt_id (0:ℂ)).neg
    have h' := hd.congr_of_eventuallyEq hh.symm
    have he := h'.unique (hasDerivAt_id (0:ℂ))
    norm_num at he

lemma polyEq : complexField (MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0) (MvPolynomial.X 1) = Xlin := by
  funext z
  simp [complexField, Xlin, div_eq_mul_inv, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_414036.main := by
  refine ⟨MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0, MvPolynomial.X 1, ?_⟩
  dsimp only
  rw [polyEq]
  refine ⟨⟨(0,1), axisHol⟩, ?_⟩
  rintro ⟨x,y⟩ hp
  have hx : x = 0 := holOnAxis hp
  subst x
  have hy : y ≠ 0 := by
    obtain ⟨n,s,h,hn,hs,ht,_⟩ := hp
    have hreg := (ht 0).1
    rw [hs] at hreg
    intro hz
    subst y
    apply hreg
    simp [Xlin]
  exact axisReal y hy
