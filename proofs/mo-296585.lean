import OMAStatements.S_mo_296585
import Mathlib.Topology.Homotopy.Lifting

open Set
namespace OMA

abbrev I01 := ↥(Icc (0 : ℝ) 1)
abbrev NZ := ↥(({0} : Set ℂ)ᶜ)
noncomputable def ce (z : ℂ) : NZ := ⟨Complex.exp z, by simp [Complex.exp_ne_zero]⟩

lemma clift {X : Type} [TopologicalSpace X] (F : I01 × X → ℂ)
    (hF : Continuous F) (hn : ∀ p, F p ≠ 0) (g : C(X, ℂ))
    (hg : ∀ x, F (0,x) = Complex.exp (g x)) :
    ∃ G : C(I01 × X, ℂ), (∀ x, G (0,x) = g x) ∧ ∀ p, Complex.exp (G p) = F p := by
  let H : C(I01 × X, NZ) := ⟨fun p => ⟨F p, hn p⟩, hF.subtype_mk _⟩
  have he : IsCoveringMap ce := Complex.isCoveringMap_exp
  have h0 : ∀ x, H (0,x) = ce (g x) := fun x => Subtype.ext (hg x)
  refine ⟨he.liftHomotopy H g h0, he.liftHomotopy_zero H g h0, ?_⟩
  intro p
  exact congrArg Subtype.val (congrFun (he.liftHomotopy_lifts H g h0) p)

lemma exp_const {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {g : X → ℂ} (hg : Continuous g) {k : ℂ} (hk : k ≠ 0)
    (h : ∀ x, Complex.exp (g x) = k) (x y : X) : g x = g y := by
  let k' : NZ := ⟨k, hk⟩
  have he : IsCoveringMap ce := Complex.isCoveringMap_exp
  let : DiscreteTopology ↥(ce ⁻¹' {k'}) := (he k').discreteTopology_fiber
  let g' : X → ↥(ce ⁻¹' {k'}) := fun u => ⟨g u, mem_singleton_iff.2 (Subtype.ext (h u))⟩
  have hc : Continuous g' := hg.subtype_mk _
  let : PreconnectedSpace ↥(range g') := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_range hc)
  let : Subsingleton ↥(range g') := PreconnectedSpace.trivial_of_discrete
  exact congrArg (fun p : ↥(range g') => p.val.val) (Subsingleton.elim ⟨g' x, mem_range_self x⟩ ⟨g' y, mem_range_self y⟩)

lemma exp_diff {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {g h : X → ℂ} (hg : Continuous g) (hh : Continuous h)
    (he : ∀ x, Complex.exp (g x) = Complex.exp (h x)) (x y : X) :
    g x - h x = g y - h y := by
  apply exp_const (hg.sub hh) (k := 1) one_ne_zero _ x y
  intro z
  change Complex.exp (g z - h z) = 1
  rw [Complex.exp_sub, he z, div_self (Complex.exp_ne_zero _)]

lemma liftconv {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {S : Set E} (hc : Convex ℝ S) (p : S)
    {f : S → ℂ} (hf : Continuous f) (hn : ∀ x, f x ≠ 0) :
    ∃ g : C(S, ℂ), ∀ x, Complex.exp (g x) = f x := by
  let m : I01 × S → S := fun x => ⟨(1-(x.1:ℝ)) • (p:E) + (x.1:ℝ) • (x.2:E),
    hc p.2 x.2.2 (sub_nonneg.mpr x.1.2.2) x.1.2.1 (sub_add_cancel _ _)⟩
  have hm : Continuous m := by apply Continuous.subtype_mk; fun_prop
  have h0 (x : S) : m (0,x) = p := by apply Subtype.ext; simp [m]
  have h1 (x : S) : m (1,x) = x := by apply Subtype.ext; simp [m]
  obtain ⟨G, -, hG⟩ := clift (f ∘ m) (hf.comp hm) (fun x => hn _)
    (ContinuousMap.const _ (Complex.log (f p))) (fun x => by simp [h0, Complex.exp_log (hn p)])
  exact ⟨⟨fun x => G (1,x), G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun x => by simpa [h1] using hG (1,x)⟩

def HasCLog (f : Circle → ℂ) : Prop := ∃ g : C(Circle, ℂ), ∀ x, Complex.exp (g x) = f x

lemma halflog {f : Circle → ℂ} (hf : Continuous f) (hn : ∀ x, f x ≠ 0)
    {L : ℂ →ₗ[ℝ] ℝ} (hl : L ≠ 0) (hp : ∀ x, 0 ≤ L (f x)) : HasCLog f := by
  have ⟨w, hw⟩ : ∃ w : ℂ, 0 < L w := by
    obtain ⟨w, hw⟩ : ∃ w, L w ≠ 0 := by
      by_contra! H
      exact hl (LinearMap.ext H)
    rcases lt_or_gt_of_ne hw with h|h
    · exact ⟨-w, by simpa using neg_pos.mpr h⟩
    · exact ⟨w,h⟩
  have hwn : w ≠ 0 := fun h => by simp [h] at hw
  let F : I01 × Circle → ℂ := fun p => (1-(p.1:ℝ)) • w + (p.1:ℝ) • f p.2
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hz (p : I01 × Circle) : F p ≠ 0 := by
    by_cases h : (p.1:ℝ) = 1
    · simpa [F, h] using hn p.2
    · have ht : 0 < 1-(p.1:ℝ) := sub_pos.mpr (lt_of_le_of_ne p.1.2.2 h)
      have H : 0 < L (F p) := by
        simp only [F, map_add, map_smul, smul_eq_mul]
        exact add_pos_of_pos_of_nonneg (mul_pos ht hw) (mul_nonneg p.1.2.1 (hp _))
      exact fun h => by simp [h] at H
  obtain ⟨G, -, hG⟩ := clift F hF hz (ContinuousMap.const _ (Complex.log w))
    (fun x => by simp [F, Complex.exp_log hwn])
  exact ⟨⟨fun x => G (1,x), G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun x => by simpa [F] using hG (1,x)⟩

lemma transport_log {F : Circle × (Circle × Circle) → ℂ} (hF : Continuous F)
    (hn : ∀ x y z, y ≠ z → F (x,y,z) ≠ 0)
    {s t : Circle} (hst : s ≠ t) (hg : HasCLog (fun x => F (x,s,t)))
    {u v : Circle} (huv : u ≠ v) : HasCLog (fun x => F (x,u,v)) := by
  have aux {p q : Circle} (h : p ≠ q) : p⁻¹ * q ∈ ({1} : Set Circle)ᶜ := by
    intro hh
    have hh' : p⁻¹ * q = 1 := hh
    exact h (mul_left_cancel (by simpa using hh' : p⁻¹ * q = p⁻¹ * p)).symm
  obtain ⟨q, hq⟩ := (Circle.isPathConnected_compl_singleton 1).joinedIn _ (aux hst) _ (aux huv)
  let p := Circle.path s u
  let H : I01 × Circle → ℂ := fun r => F (r.2, p r.1, p r.1 * q r.1)
  have hH : Continuous H := hF.comp (continuous_snd.prodMk ((p.continuous.comp continuous_fst).prodMk
      ((p.continuous.comp continuous_fst).mul (q.continuous.comp continuous_fst))))
  have hN (r : I01 × Circle) : H r ≠ 0 := by
    apply hn
    intro h
    have he : q r.1 = 1 := mul_left_cancel (by simpa using h.symm : p r.1 * q r.1 = p r.1 * 1)
    exact hq r.1 he
  obtain ⟨g, hg⟩ := hg
  obtain ⟨G, -, hG⟩ := clift H hH hN g (fun x => by simpa [H, p, mul_assoc] using (hg x).symm)
  exact ⟨⟨fun x => G (1,x), G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun x => by simpa [H, p, mul_assoc] using hG (1,x)⟩

noncomputable def phase (x : ℝ) : Circle := Circle.exp ((2 * Real.pi) * x)
lemma phase_cont : Continuous phase := Circle.exp.continuous.comp (continuous_const.mul continuous_id)
lemma phase_eq {x y : ℝ} : phase x = phase y ↔ ∃ m : ℤ, x-y = m := by
  rw [phase, phase, Circle.exp_eq_exp]
  constructor <;> rintro ⟨m, hm⟩ <;> use m
  · have hp : 2 * Real.pi ≠ 0 := by positivity
    apply mul_left_cancel₀ hp
    linear_combination hm
  · linear_combination (2*Real.pi)*hm
@[simp] lemma phase_period (x : ℝ) : phase (x+1) = phase x :=
  phase_eq.mpr ⟨1, by push_cast; ring⟩
@[simp] lemma phase_one : phase 1 = phase 0 := by simpa only [zero_add] using phase_period 0

abbrev P3 := ℝ × ℝ × ℝ
def logDom : Set P3 := {p | 0 < p.1 - p.2.1 ∧ 0 ≤ p.2.1 - p.2.2 ∧
  p.1 - p.2.2 < 2 ∧ p.1 + p.2.2 - 2*p.2.1 < 1}
lemma logDom_convex : Convex ℝ logDom := by
  intro x hx y hy s t hs ht hst
  rcases hx with ⟨hx₁,hx₂,hx₃,hx₄⟩
  rcases hy with ⟨hy₁,hy₂,hy₃,hy₄⟩
  change 0 < _ ∧ 0 ≤ _ ∧ _ < 2 ∧ _ < 1
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have h (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < s*a + t*b := by
    rcases eq_or_lt_of_le hs with rfl|hs'
    · simp only [zero_mul, zero_add] at hst ⊢; positivity
    · exact add_pos_of_pos_of_nonneg (mul_pos hs' ha) (mul_nonneg ht hb.le)
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [h _ _ hx₁ hy₁]
  · linarith [mul_nonneg hs hx₂, mul_nonneg ht hy₂]
  · linarith [h _ _ (sub_pos.mpr hx₃) (sub_pos.mpr hy₃)]
  · linarith [h _ _ (sub_pos.mpr hx₄) (sub_pos.mpr hy₄)]
lemma logDom_ne (p : logDom) : ¬ (phase p.val.1 = phase p.val.2.1 ∧ phase p.val.2.1 = phase p.val.2.2) := by
  rintro ⟨h,h'⟩
  obtain ⟨i,hi⟩ := phase_eq.mp h
  obtain ⟨j,hj⟩ := phase_eq.mp h'
  rcases p.property with ⟨h₁,h₂,h₃,h₄⟩
  have hi' : 0 < i := by exact_mod_cast (hi ▸ h₁)
  have hj' : 0 ≤ j := by exact_mod_cast (hj ▸ h₂)
  have hk : i+j < 2 := by exact_mod_cast (show (i:ℝ)+(j:ℝ)<2 by linarith)
  have hki : i = 1 := by omega
  have hkj : j = 0 := by omega
  simp [hki,hkj] at hi hj
  linarith

lemma odd_lift {g : C(I01, ℂ)} (he : g 0 = g 1)
    {a : Circle → ℂ} (h : ∀ t : I01, Complex.exp (g t) = a (phase ((t:ℝ)+1/2)) - a (phase t)) : False := by
  let m (i : ℝ) (hi : i ∈ Icc (0:ℝ) 1) (t : I01) : I01 := ⟨((t:ℝ)+i)/2,
    by have ht := t.2; constructor <;> linarith [ht.1,ht.2,hi.1,hi.2]⟩
  let A := m 0 (by norm_num)
  let B := m 1 (by norm_num)
  have hA : Continuous A := by apply Continuous.subtype_mk; fun_prop
  have hB : Continuous B := by apply Continuous.subtype_mk; fun_prop
  have hr (t : I01) : Complex.exp (g (B t)) = - Complex.exp (g (A t)) := by
    rw [h,h]
    have h₁ : (B t : ℝ) = (A t : ℝ)+1/2 := by dsimp [A,B,m]; ring
    have h₂ : (B t : ℝ)+1/2 = (A t : ℝ)+1 := by rw [h₁]; ring
    rw [h₂, phase_period, h₁, neg_sub]
  have hc : g (B 0) - g (A 0) = g (B 1) - g (A 1) := by
    apply exp_const ((g.continuous.comp hB).sub (g.continuous.comp hA)) (k := -1) (by norm_num) _ 0 1
    intro t
    change Complex.exp (g (B t) - g (A t)) = -1
    rw [Complex.exp_sub, hr, neg_div, div_self (Complex.exp_ne_zero _)]
  have h0 : A 0 = 0 := Subtype.ext (by norm_num [A,m])
  have h1 : B 1 = 1 := Subtype.ext (by norm_num [B,m])
  have hm : B 0 = A 1 := Subtype.ext (by norm_num [A,B,m])
  rw [h0,h1,←hm,←he] at hc
  have hg : g (B 0) = g 0 := by linear_combination hc / 2
  have hh := hr 0
  rw [hg,h0] at hh
  have hz : Complex.exp (g 0) = 0 := by linear_combination hh / 2
  exact Complex.exp_ne_zero _ hz

set_option maxHeartbeats 800000 in
lemma no_three_logs {a b c : Circle → ℂ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hd : ∀ x, a x + b x + c x = 0)
    (hn : ∀ x y z, a x + b y + c z = 0 → x = y ∧ y = z)
    (hA : ∀ y z, y ≠ z → HasCLog (fun x => a x + b y + c z))
    (hB : ∀ x z, x ≠ z → HasCLog (fun y => a x + b y + c z))
    (hC : ∀ x y, x ≠ y → HasCLog (fun z => a x + b y + c z)) : False := by
  let F (p : logDom) := a (phase p.val.1) + b (phase p.val.2.1) + c (phase p.val.2.2)
  have hF : Continuous F := ((ha.comp (phase_cont.comp (continuous_fst.comp continuous_subtype_val))).add
    (hb.comp (phase_cont.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))))).add
    (hc.comp (phase_cont.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
  let o : logDom := ⟨(1/2,0,0), by norm_num [logDom]⟩
  obtain ⟨g,hg⟩ := liftconv logDom_convex o hF (fun p h => logDom_ne p (hn _ _ _ h))
  let e1 (t : I01) : logDom := ⟨(1/2+(t:ℝ),1/3,0), by
    have ht := t.2; dsimp [logDom]; refine ⟨?_,?_,?_,?_⟩ <;> linarith [ht.1,ht.2]⟩
  let e2 (t : I01) : logDom := ⟨(1/2+1,1/3+(t:ℝ),0), by
    have ht := t.2; dsimp [logDom]; refine ⟨?_,?_,?_,?_⟩ <;> linarith [ht.1,ht.2]⟩
  let e3 (t : I01) : logDom := ⟨(1/2+1,1/3+1,(t:ℝ)), by
    have ht := t.2; dsimp [logDom]; refine ⟨?_,?_,?_,?_⟩ <;> linarith [ht.1,ht.2]⟩
  let d (t : I01) : logDom := ⟨((t:ℝ)+1/2,t,t), by
    dsimp [logDom]; refine ⟨?_,?_,?_,?_⟩ <;> linarith⟩
  let p (t : I01) : logDom := ⟨(1/2,(t:ℝ)/3,0), by
    have ht := t.2; dsimp [logDom]; refine ⟨?_,?_,?_,?_⟩ <;> linarith [ht.1,ht.2]⟩
  let q (t : I01) : logDom := ⟨(1/2+1,(t:ℝ)/3+1,1), by
    have ht := t.2; dsimp [logDom]; refine ⟨?_,?_,?_,?_⟩ <;> linarith [ht.1,ht.2]⟩
  have hc1 : Continuous e1 := by apply Continuous.subtype_mk; fun_prop
  have hc2 : Continuous e2 := by apply Continuous.subtype_mk; fun_prop
  have hc3 : Continuous e3 := by apply Continuous.subtype_mk; fun_prop
  have hcd : Continuous d := by apply Continuous.subtype_mk; fun_prop
  have hcp : Continuous p := by apply Continuous.subtype_mk; fun_prop
  have hcq : Continuous q := by apply Continuous.subtype_mk; fun_prop
  have ph {x y : ℝ} (h : 0 < x-y) (h' : x-y < 1) : phase x ≠ phase y := by
    intro he
    obtain ⟨i,hi⟩ := phase_eq.mp he
    have h1 : 0 < i := by exact_mod_cast (hi ▸ h)
    have h2 : i < 1 := by exact_mod_cast (hi ▸ h')
    omega
  obtain ⟨l1,hl1⟩ := hA (phase (1/3)) (phase 0) (ph (by norm_num) (by norm_num))
  obtain ⟨l2,hl2⟩ := hB (phase (1/2)) (phase 0) (ph (by norm_num) (by norm_num))
  obtain ⟨l3,hl3⟩ := hC (phase (1/2)) (phase (1/3)) (ph (by norm_num) (by norm_num))
  have edge {e : I01 → logDom} (he : Continuous e) {r : I01 → Circle} (hr : Continuous r)
      (hr' : r 0 = r 1) {l : C(Circle,ℂ)} (hl : ∀ t, F (e t) = Complex.exp (l (r t))) :
      g (e 0) = g (e 1) := by
    have h := exp_diff (g.continuous.comp he) (l.continuous.comp hr)
      (fun t => (hg (e t)).trans (hl t)) (0:I01) 1
    change g (e 0) - l (r 0) = g (e 1) - l (r 1) at h
    rw [hr'] at h
    linear_combination h
  have h1 : g (e1 0) = g (e1 1) := by
    refine edge hc1 (r := fun t => phase (1/2+(t:ℝ))) (phase_cont.comp (continuous_const.add continuous_subtype_val)) ?_ (l := l1) ?_
    · change phase (1/2+0) = phase (1/2+1); rw [add_zero,phase_period]
    · intro t; rw [hl1]
  have h2 : g (e2 0) = g (e2 1) := by
    refine edge hc2 (r := fun t => phase (1/3+(t:ℝ))) (phase_cont.comp (continuous_const.add continuous_subtype_val)) ?_ (l := l2) ?_
    · change phase (1/3+0) = phase (1/3+1); rw [add_zero,phase_period]
    · intro t; rw [hl2]; change a (phase (1/2+1)) + _ + _ = _; rw [phase_period]
  have h3 : g (e3 0) = g (e3 1) := by
    refine edge hc3 (r := fun t => phase (t:ℝ)) (phase_cont.comp continuous_subtype_val) ?_ (l := l3) ?_
    · exact phase_one.symm
    · intro t; rw [hl3]; change a (phase (1/2+1)) + b (phase (1/3+1)) + _ = _; rw [phase_period,phase_period]
  have hpq := exp_diff (g.continuous.comp hcp) (g.continuous.comp hcq)
    (fun t => by change Complex.exp (g (p t)) = Complex.exp (g (q t)); rw [hg,hg]; simp [F,p,q]) (0:I01) 1
  change g (p 0) - g (q 0) = g (p 1) - g (q 1) at hpq
  have h01 : p 1 = e1 0 := Subtype.ext (by norm_num [p,e1])
  have h12 : e1 1 = e2 0 := Subtype.ext (by norm_num [e1,e2])
  have h23 : e2 1 = e3 0 := Subtype.ext (by norm_num [e2,e3])
  have h34 : e3 1 = q 1 := Subtype.ext (by norm_num [e3,q])
  have h0d : p 0 = d 0 := Subtype.ext (by norm_num [p,d])
  have h1d : q 0 = d 1 := Subtype.ext (by norm_num [q,d])
  rw [h0d,h1d,h01,h1,h12,h2,h23,h3,h34,sub_self] at hpq
  apply odd_lift (g := ⟨fun t => g (d t), g.continuous.comp hcd⟩) (sub_eq_zero.mp hpq) (a := a)
  intro t
  change Complex.exp (g (d t)) = _
  rw [hg]
  change a (phase ((t:ℝ)+1/2)) + b (phase t) + c (phase t) = _
  linear_combination hd (phase t)

def MaxAt {E : Type} [AddCommGroup E] [Module ℝ E] (L : E →ₗ[ℝ] ℝ) (a : Circle → E) (s : Circle) : Prop := ∀ t, L (a t) ≤ L (a s)
def UMax {E : Type} [AddCommGroup E] [Module ℝ E] (L : E →ₗ[ℝ] ℝ) (a : Circle → E) (s : Circle) : Prop := ∀ t, t ≠ s → L (a t) < L (a s)
def Aligned {E : Type} [AddCommGroup E] [Module ℝ E] (a b : Circle → E) : Prop :=
  ∀ L : E →ₗ[ℝ] ℝ, L ≠ 0 → ∃ s, UMax L a s ∧ UMax L b s

def GoodPair (a b : Circle → ℂ) : Prop := ∀ L : ℂ →ₗ[ℝ] ℝ, L ≠ 0 →
  ∀ s t, MaxAt L a s → MaxAt L b t → s = t

lemma log_for {a b c : Circle → ℂ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hd : ∀ x, a x + b x + c x = 0)
    (hn : ∀ x y z, a x + b y + c z = 0 → y = z)
    (hh : ¬ GoodPair b c) (y z : Circle) (hyz : y ≠ z) : HasCLog (fun x => a x + b y + c z) := by
  classical
  unfold GoodPair at hh
  push Not at hh
  obtain ⟨L,hL,s,t,hs,ht,hst⟩ := hh
  let F : Circle × (Circle × Circle) → ℂ := fun p => a p.1 + b p.2.1 + c p.2.2
  have hF : Continuous F := ((ha.comp continuous_fst).add (hb.comp (continuous_fst.comp continuous_snd))).add
    (hc.comp (continuous_snd.comp continuous_snd))
  have hfn (x y z : Circle) (hne : y ≠ z) : F (x,y,z) ≠ 0 := fun he => hne (hn x y z he)
  apply transport_log hF hfn hst _ hyz
  have hcont : Continuous (fun x => a x + b s + c t) := (ha.add continuous_const).add continuous_const
  refine halflog hcont (fun x => hfn x s t hst) hL ?_
  intro x
  change 0 ≤ L (a x + b s + c t)
  rw [map_add,map_add]
  have hs' := hs x
  have ht' := ht x
  have h : L (a x + b x + c x) = L 0 := congrArg L (hd x)
  rw [map_add,map_add,map_zero] at h
  linarith

lemma triple_good {a b c : Circle → ℂ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hd : ∀ x, a x + b x + c x = 0)
    (hn : ∀ x y z, a x + b y + c z = 0 → x = y ∧ y = z) :
    GoodPair b c ∨ GoodPair a c ∨ GoodPair a b := by
  classical
  by_contra! h
  rcases h with ⟨h₁,h₂,h₃⟩
  apply no_three_logs ha hb hc hd hn
  · exact log_for ha hb hc hd (fun x y z he => (hn x y z he).2) h₁
  · intro x z hxz
    rw [show (fun y => a x + b y + c z) = (fun y => b y + a x + c z) by funext y; abel]
    exact log_for hb ha hc (fun t => by linear_combination hd t)
      (fun i j k hz => by have h := hn j i k (by linear_combination hz); exact h.1.trans h.2) h₂ x z hxz
  · intro x y hxy
    rw [show (fun z => a x + b y + c z) = (fun z => c z + a x + b y) by funext z; abel]
    exact log_for hc ha hb (fun t => by linear_combination hd t)
      (fun i j k hz => (hn j k i (by linear_combination hz)).1) h₃ x y hxy

lemma good_align {a b : Circle → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hg : GoodPair a b) : Aligned a b := by
  intro L hL
  have hLC := L.continuous_of_finiteDimensional
  obtain ⟨s, -, hs0⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := Circle)) (hLC.comp ha).continuousOn
  obtain ⟨t, -, ht0⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := Circle)) (hLC.comp hb).continuousOn
  have hs : MaxAt L a s := fun u => hs0 (mem_univ u)
  have ht : MaxAt L b t := fun u => ht0 (mem_univ u)
  obtain rfl := hg L hL s t hs ht
  refine ⟨s, ?_, ?_⟩
  · intro u hne
    apply lt_of_le_of_ne (hs u)
    intro he
    exact hne (hg L hL u s (fun v => he ▸ hs v) ht)
  · intro u hne
    apply lt_of_le_of_ne (ht u)
    intro he
    exact hne (hg L hL s u hs (fun v => he ▸ ht v)).symm

lemma align_sum {a b c : Circle → ℂ} (h : Aligned a b) (hs : ∀ t, c t = a t + b t) : Aligned a c := by
  intro L hL
  obtain ⟨s,ha,hb⟩ := h L hL
  refine ⟨s,ha,?_⟩
  intro t ht
  simpa only [hs, map_add] using add_lt_add (ha t ht) (hb t ht)

lemma align_both_neg {a b : Circle → ℂ} (h : Aligned a b) : Aligned (fun x => -a x) (fun x => -b x) := by
  intro L hL
  obtain ⟨s,ha,hb⟩ := h (-L) (neg_ne_zero.mpr hL)
  exact ⟨s, fun t ht => by simpa using ha t ht, fun t ht => by simpa using hb t ht⟩

lemma triple_to_aligned (a d : Circle → ℂ) (ha : Continuous a) (hd : Continuous d)
    (h : GoodPair (fun x => -d x) (fun x => d x - a x) ∨ GoodPair a (fun x => d x - a x) ∨ GoodPair a (fun x => -d x)) :
    Aligned a d ∨ Aligned a (fun x => -d x) := by
  rcases h with h|h|h
  · have hb := good_align hd.neg (hd.sub ha) h
    have hc : Aligned (fun x => -d x) (fun x => -a x) := align_sum hb (fun t => by
      change -a t = -d t + (d t - a t); abel)
    have hh : Aligned (fun x => -(-d x)) (fun x => -(-a x)) := align_both_neg hc
    left
    intro L hL
    obtain ⟨s,hs,ht⟩ := hh L hL
    exact ⟨s, fun t hn => by simpa using ht t hn, fun t hn => by simpa using hs t hn⟩
  · exact Or.inl (align_sum (good_align ha (hd.sub ha) h) (fun t => by
      change d t = a t + (d t - a t); abel))
  · exact Or.inr (good_align ha hd.neg h)

abbrev Pl := S_mo_296585.Plane
noncomputable def coord : Pl ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [Pl, S_mo_296585.Plane, Complex.finrank_real_complex])

lemma align_transport {a b : Circle → Pl} (h : Aligned (coord ∘ a) (coord ∘ b)) : Aligned a b := by
  intro L hL
  let K := L.comp coord.symm.toLinearMap
  have hK : K ≠ 0 := by
    intro he
    apply hL
    ext x
    simpa [K] using DFunLike.congr_fun he (coord x)
  obtain ⟨s,ha,hb⟩ := h K hK
  exact ⟨s, fun t ht => by simpa [K] using ha t ht, fun t ht => by simpa [K] using hb t ht⟩

lemma compact_hull {A : Set Pl} (hA : IsCompact A) : IsCompact (convexHull ℝ A) := by
  classical
  let f (k : Fin 4) (p : (Fin k.val → ℝ) × (Fin k.val → Pl)) := ∑ i, p.1 i • p.2 i
  let S (k : Fin 4) := stdSimplex ℝ (Fin k.val) ×ˢ (univ.pi fun _ : Fin k.val => A)
  have hS (k : Fin 4) : IsCompact (f k '' S k) := by
    apply ((isCompact_stdSimplex ℝ (Fin k.val)).prod (isCompact_univ_pi fun _ => hA)).image
    apply continuous_finsetSum
    intro i hi
    exact ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  suffices he : convexHull ℝ A = ⋃ k, f k '' S k by
    rw [he]; exact isCompact_iUnion hS
  ext x
  constructor
  · intro hx
    obtain ⟨ι,hι,z,w,hz,hi,hw,hs,hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
    let := hι
    have hcard : Fintype.card ι ≤ Module.finrank ℝ Pl + 1 := hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    have h4 : Fintype.card ι < 4 := by
      have hh : Module.finrank ℝ Pl = 2 := by simp [Pl, S_mo_296585.Plane]
      omega
    let k : Fin 4 := ⟨Fintype.card ι, h4⟩
    let e : ι ≃ Fin k.val := Fintype.equivFin ι
    refine mem_iUnion.mpr ⟨k, (w ∘ e.symm, z ∘ e.symm), ⟨⟨fun i => (hw _).le, ?_⟩, fun i _ => hz (mem_range_self _)⟩, ?_⟩
    · exact (e.symm.sum_comp w).trans hs
    · exact (e.symm.sum_comp (fun j => w j • z j)).trans hx
  · rintro hx
    obtain ⟨k, ⟨w,z⟩, ⟨hw,hz⟩, rfl⟩ := mem_iUnion.mp hx
    exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 (fun i => hz i (mem_univ i)) rfl

abbrev CH (f : Circle → Pl) := convexHull ℝ (range f)

lemma hull_strict {L : Pl →ₗ[ℝ] ℝ} {a : Circle → Pl} {s : Circle} (h : UMax L a s)
    (x : Pl) (hx : x ∈ CH a) : L x < L (a s) ∨ x = a s := by
  let T : Set Pl := {z | L z < L (a s) ∨ z = a s}
  have hT : Convex ℝ T := by
    intro u hu v hv m n hm hn hmn
    change L u < _ ∨ u = _ at hu
    change L v < _ ∨ v = _ at hv
    have hU : L u ≤ L (a s) := hu.elim le_of_lt (fun h => by rw [h])
    have hV : L v ≤ L (a s) := hv.elim le_of_lt (fun h => by rw [h])
    have hmna : m * L (a s) + n * L (a s) = L (a s) := by rw [←add_mul,hmn,one_mul]
    change L (m • u + n • v) < _ ∨ m • u + n • v = _
    by_cases h0 : m = 0
    · have hn1 : n = 1 := by linarith
      simpa [h0,hn1] using hv
    by_cases h1 : n = 0
    · have hm1 : m = 1 := by linarith
      simpa [h1,hm1] using hu
    rcases hu with hu|hu
    · left
      simp only [map_add,map_smul, smul_eq_mul]
      nlinarith [mul_pos (lt_of_le_of_ne hm (Ne.symm h0)) (sub_pos.mpr hu), mul_nonneg hn (sub_nonneg.mpr hV)]
    rcases hv with hv|hv
    · left
      simp only [map_add,map_smul,smul_eq_mul]
      nlinarith [mul_nonneg hm (sub_nonneg.mpr hU), mul_pos (lt_of_le_of_ne hn (Ne.symm h1)) (sub_pos.mpr hv)]
    · right
      rw [hu,hv,←add_smul,hmn,one_smul]
  apply convexHull_min (s := range a) _ hT hx
  rintro _ ⟨t,rfl⟩
  by_cases ht : t = s
  · exact Or.inr (congrArg a ht)
  · exact Or.inl (h t ht)

lemma no_ci_real (f : Circle → ℝ) (hf : Continuous f) (hi : Function.Injective f) : False := by
  let g : Circle → ℝ := fun z => f z - f (-z)
  have hg : Continuous g := hf.sub (hf.comp continuous_neg)
  have hb : g (-1) = - g 1 := by simp [g, neg_sub]
  have hZ : 0 ∈ range g := by
    have hC := (isPreconnected_range hg).ordConnected
    rcases le_total 0 (g 1) with hh|hh
    · exact hC.out (mem_range_self (-1)) (mem_range_self 1) ⟨by rw [hb]; linarith, hh⟩
    · exact hC.out (mem_range_self 1) (mem_range_self (-1)) ⟨hh, by rw [hb]; linarith⟩
  obtain ⟨z,hz⟩ := hZ
  exact Circle.neg_ne_self z (hi (sub_eq_zero.mp hz)).symm

lemma circle_surj {f : Circle → Circle} (hf : Continuous f) (hi : Function.Injective f) : Function.Surjective f := by
  intro p
  by_contra! hp
  let w : Circle → Circle := fun x => - (p⁻¹ * f x)
  have hw : Continuous w := (continuous_const.mul hf).neg
  have hm (x : Circle) : w x ≠ -1 := by
    intro he
    apply hp x
    exact mul_left_cancel (show p⁻¹ * f x = p⁻¹ * p by simpa [w] using he)
  let g : Circle → ℝ := fun x => (w x : ℂ).arg
  have hg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hh : (w x : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_contra! h
      have hN := Circle.normSq_coe (w x)
      simp [Complex.normSq_apply,h.2] at hN
      have hr : (w x : ℂ).re = -1 := by nlinarith
      apply hm x
      apply Circle.coe_injective
      apply Complex.ext <;> simp [hr,h.2]
    have h' : ContinuousAt (fun z : Circle => (z:ℂ).arg) (w x) :=
      (Complex.continuousAt_arg hh).comp continuous_subtype_val.continuousAt
    exact h'.comp hw.continuousAt
  apply no_ci_real g hg
  intro x y hxy
  exact hi (mul_left_cancel (neg_injective (Circle.injective_arg hxy)))

lemma hull_eq {a : Circle → Pl} (ha : Continuous a) (hia : Function.Injective a)
    (hu : ∀ L : Pl →ₗ[ℝ] ℝ, L ≠ 0 → ∃ s, UMax L a s) :
    (interior (CH a)).Nonempty ∧ range a = frontier (CH a) := by
  have hc : Convex ℝ (CH a) := convex_convexHull _ _
  have hk : IsCompact (CH a) := compact_hull (isCompact_range ha)
  have hi : (interior (CH a)).Nonempty := by
    apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    let X := affineSpan ℝ (range a)
    have hX (s : Circle) : a s ∈ X := subset_affineSpan ℝ _ (mem_range_self s)
    by_contra h
    have h' : X.direction < ⊤ := lt_top_iff_ne_top.mpr (fun e => h ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨_,hX 1⟩).1 e))
    obtain ⟨L, hL, hker⟩ := Submodule.exists_le_ker_of_lt_top _ h'
    obtain ⟨s, hs⟩ := hu L hL
    have hh := hker (X.vsub_mem_direction (hX (-s)) (hX s))
    change L (a (-s) - a s) = 0 at hh
    rw [map_sub] at hh
    exact (ne_of_lt (hs (-s) (Circle.neg_ne_self s))) (sub_eq_zero.mp hh)
  refine ⟨hi, ?_⟩
  have hb : frontier (CH a) ⊆ range a := by
    intro x hx
    rw [frontier, hk.isClosed.closure_eq] at hx
    obtain ⟨L, hL, hm⟩ := geometric_hahn_banach_of_nonempty_interior_point hc hx.2 hi
    have hLn : L.toLinearMap ≠ 0 := fun e => hL (ContinuousLinearMap.ext (fun z => DFunLike.congr_fun e z))
    obtain ⟨s, hs⟩ := hu L.toLinearMap hLn
    exact ⟨s, ((hull_strict hs x hx.1).resolve_left (not_lt_of_ge (hm _ (subset_convexHull ℝ _ (mem_range_self s))))).symm⟩
  let e := coord.toHomeomorph
  have hec : Convex ℝ (e '' CH a) := hc.linear_image coord.toLinearMap
  have hek : IsCompact (e '' CH a) := hk.image e.continuous
  have hei : (interior (e '' CH a)).Nonempty := by
    rw [← e.image_interior]
    exact hi.image e
  obtain ⟨v, -, -, hv⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hec hei hek.isBounded
  let b : ↥(frontier (CH a)) ≃ₜ Circle := (e.image (frontier (CH a))).trans ((Homeomorph.setCongr (e.image_frontier _)).trans
      ((v.image _).trans (Homeomorph.setCongr hv)))
  let v' : Circle ≃ₜ ↥(range a) := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective a hia) (ha.subtype_mk _)
  let g : Circle → ↥(range a) := fun z => ⟨(b.symm z).val, hb (b.symm z).property⟩
  have hg : Continuous g := (continuous_subtype_val.comp b.symm.continuous).subtype_mk _
  have hgi : Function.Injective g := fun _ _ h => b.symm.injective (Subtype.ext (congrArg (fun p : ↥(range a) => p.val) h))
  have hsur := circle_surj (v'.symm.continuous.comp hg) (v'.symm.injective.comp hgi)
  apply Subset.antisymm _ hb
  intro x hx
  obtain ⟨z,hz⟩ := hsur (v'.symm ⟨x,hx⟩)
  have h := congrArg Subtype.val (v'.symm.injective hz)
  change (b.symm z).val = x at h
  exact h ▸ (b.symm z).property

lemma endgame {a b : Circle → Pl}
    (ha : Continuous a) (hia : Function.Injective a) (hb : Continuous b) (hib : Function.Injective b)
    (h : Aligned a b ∨ Aligned a (fun t => -b t)) :
    ∃ G D : ConvexBody Pl,
       (interior (G : Set Pl)).Nonempty ∧ (interior (D : Set Pl)).Nonempty ∧
       range a = frontier (G : Set Pl) ∧ range b = frontier (D : Set Pl) ∧
       ∀ s : Circle, ∃ L : Pl →ₗ[ℝ] ℝ, L ≠ 0 ∧ IsExtrOn (⇑L) (G : Set Pl) (a s) ∧ IsExtrOn (⇑L) (D : Set Pl) (b s) := by
  have H (L : Pl →ₗ[ℝ] ℝ) (hL : L ≠ 0) : ∃ s, UMax L a s ∧ (UMax L b s ∨ UMax (-L) b s) := by
    rcases h with h|h
    · obtain ⟨s,hs,ht⟩ := h L hL
      exact ⟨s,hs,Or.inl ht⟩
    · obtain ⟨s,hs,ht⟩ := h L hL
      exact ⟨s,hs,Or.inr fun t hn => by simpa using ht t hn⟩
  have hua (L : Pl →ₗ[ℝ] ℝ) (hL : L ≠ 0) : ∃ s, UMax L a s := by
    obtain ⟨s,hs,-⟩ := H L hL; exact ⟨s,hs⟩
  have hub (L : Pl →ₗ[ℝ] ℝ) (hL : L ≠ 0) : ∃ s, UMax L b s := by
    rcases h with h|h
    · obtain ⟨s,-,hs⟩ := h L hL; exact ⟨s,hs⟩
    · obtain ⟨s,-,hs⟩ := h (-L) (neg_ne_zero.mpr hL)
      exact ⟨s,fun t ht => by simpa using hs t ht⟩
  obtain ⟨haI,haF⟩ := hull_eq ha hia hua
  obtain ⟨hbI,hbF⟩ := hull_eq hb hib hub
  refine ⟨⟨CH a, convex_convexHull _ _, compact_hull (isCompact_range ha), ⟨a 1,subset_convexHull _ _ (mem_range_self 1)⟩⟩,
    ⟨CH b, convex_convexHull _ _, compact_hull (isCompact_range hb), ⟨b 1,subset_convexHull _ _ (mem_range_self 1)⟩⟩,
    haI,hbI,haF,hbF,?_⟩
  intro s
  have hfr : a s ∈ frontier (CH a) := haF ▸ mem_range_self s
  obtain ⟨L, hL, hm⟩ := geometric_hahn_banach_of_nonempty_interior_point (convex_convexHull ℝ (range a)) hfr.2 haI
  have hLn : L.toLinearMap ≠ 0 := fun e => hL (ContinuousLinearMap.ext (fun z => DFunLike.congr_fun e z))
  obtain ⟨t,ht,hb'⟩ := H L.toLinearMap hLn
  have he : s = t := hia ((hull_strict ht _ (subset_convexHull _ _ (mem_range_self s))).resolve_left
    (not_lt_of_ge (hm _ (subset_convexHull _ _ (mem_range_self t)))))
  subst t
  refine ⟨L.toLinearMap,hLn,Or.inr hm,?_⟩
  rcases hb' with hb'|hb'
  · refine Or.inr (fun x hx => ?_)
    change L x ≤ L (b s)
    exact (hull_strict hb' x hx).elim le_of_lt (fun e => by rw [e])
  · refine Or.inl (fun x hx => ?_)
    change L (b s) ≤ L x
    exact (hull_strict hb' x hx).elim (fun h => by simpa using le_of_lt h) (fun e => by rw [e])
end OMA

open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_296585.main := by
  intro γ δ hγ hγi hδ hδi H
  let a : Circle → ℂ := coord ∘ γ
  let d : Circle → ℂ := coord ∘ δ
  have ha : Continuous a := coord.continuous.comp hγ
  have hd : Continuous d := coord.continuous.comp hδ
  have hzero (x : Circle) : a x + -d x + (d x - a x) = 0 := by abel
  have hn (x y z : Circle) (h : a x + -d y + (d z - a z) = 0) : x = y ∧ y = z := by
    have e : γ x - γ z + δ z = δ y := by
      apply coord.injective
      simp only [map_add,map_sub]
      change a x - a z + d z = d y
      linear_combination h
    have hm : δ y ∈ range (fun t : Circle => γ t - γ z + δ z) ∩ range δ :=
      ⟨⟨x,e⟩,mem_range_self y⟩
    rw [H z] at hm
    have hz : y = z := hδi (mem_singleton_iff.mp hm)
    subst y
    have ed : γ x - γ z = 0 := add_right_cancel (show γ x - γ z + δ z = 0 + δ z by simpa using e)
    exact ⟨hγi (sub_eq_zero.mp ed),rfl⟩
  have T := triple_good ha hd.neg (hd.sub ha) hzero hn
  apply endgame hγ hγi hδ hδi
  rcases triple_to_aligned a d ha hd T with h|h
  · exact Or.inl (align_transport h)
  · refine Or.inr (align_transport ?_)
    have he : (coord ∘ (fun t => -δ t)) = (fun t => -d t) := by
      funext t
      exact coord.map_neg (δ t)
    rw [he]
    exact h