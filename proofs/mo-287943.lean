import OMAStatements.S_mo_287943

open MeasureTheory Set Function Filter
open scoped BigOperators ContDiff Topology
namespace OMA.Green

noncomputable abbrev V : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
abbrev Test2 := TestFunction (⊤ : TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤

noncomputable def mom (g u : ℝ → ℝ) (j : ℕ) : ℝ := (-1)^j * ∫ x, g x * iteratedDeriv j u x

noncomputable def adj {n : ℕ} (a : Fin (n+1) → ℝ → ℝ) (φ : Test2) (j : Fin (n+1)) (p : ℝ × ℝ) : ℝ :=
  (-1 : ℝ)^j.val * iteratedDeriv j.val (fun t => a j t * φ (t,p.2)) p.1

def MomGreen {n : ℕ} (c : Fin (n+1) → ℝ) : Prop :=
    ∃ g : ℝ → ℝ, LocallyIntegrable g volume ∧ (∀ x < 0, g x = 0) ∧
      ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u → (∑ j, c j * mom g u j.val) = u 0

def shear : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1, p.1 - p.2)
  invFun p := (p.1, p.1 - p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma shear_mp : MeasurePreserving shear V V := by
  exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun x y : ℝ => x - y) (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ fun x => (Measure.measurePreserving_sub_left volume x).map_eq)

lemma mul_loc_int {g : ℝ → ℝ} (hg : LocallyIntegrable g volume) {u : ℝ → ℝ}
    (hu : Continuous u) (hc : HasCompactSupport u) : Integrable (fun x => g x * u x) volume := by
  have hi := (hg.mul_continuous hu).integrableOn_isCompact hc
  rw [← integrable_indicator_iff (isClosed_tsupport u).measurableSet] at hi
  have he : (tsupport u).indicator (fun x => g x * u x) = fun x => g x * u x := by
    funext x
    by_cases hx : x ∈ tsupport u
    · simp [hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport hx]
  simpa only [he] using hi

lemma pair_int {g : ℝ → ℝ} (hg : LocallyIntegrable g volume) {H : ℝ × ℝ → ℝ}
    (hH : Continuous H) (hK : HasCompactSupport H) :
    Integrable (fun p : ℝ × ℝ => g p.2 * H p) V := by
  let K := tsupport H
  have h₁ : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  have h₂ : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  have hi : Integrable ((Prod.snd '' K).indicator g) volume :=
    (integrable_indicator_iff h₂.isClosed.measurableSet).2 (hg.integrableOn_isCompact h₂)
  have hj : Integrable ((Prod.fst '' K).indicator (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff h₁.isClosed.measurableSet).2
      (continuous_const.locallyIntegrable.integrableOn_isCompact h₁)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuous hH
  have Hbound := (hj.mul_prod hi).bdd_mul hH.aestronglyMeasurable (ae_of_all V hC)
  convert Hbound using 1
  ext p
  by_cases hp : p ∈ K
  · simp [Set.indicator_of_mem (mem_image_of_mem Prod.fst hp),
      Set.indicator_of_mem (mem_image_of_mem Prod.snd hp), mul_comm]
  · have hz : H p = 0 := image_eq_zero_of_notMem_tsupport hp
    simp [hz]

lemma kernel_int {g : ℝ → ℝ} (hg : LocallyIntegrable g volume) {H : ℝ × ℝ → ℝ}
    (hH : Continuous H) (hK : HasCompactSupport H) :
    Integrable (fun p : ℝ × ℝ => g (p.1 - p.2) * H p) V := by
  have hi := pair_int hg (hH.comp shear.continuous) (hK.comp_homeomorph shear)
  convert (shear_mp.integrable_comp hi.aestronglyMeasurable).2 hi using 1
  ext p
  change g (p.1 - p.2) * H p = g (p.1 - p.2) * H (p.1, p.1 - (p.1 - p.2))
  simp

lemma iter_smooth {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (j : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv j u) := by
  induction j with
  | zero => simpa using hu
  | succ j ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

lemma iter_compact {u : ℝ → ℝ} (hu : HasCompactSupport u) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j u) := by
  induction j with
  | zero => simpa using hu
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma joint_iter (j : ℕ) {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => iteratedDeriv j (fun t : ℝ => H (t, p.2)) p.1) ∧
    HasCompactSupport (fun p : ℝ × ℝ => iteratedDeriv j (fun t : ℝ => H (t, p.2)) p.1) := by
  induction j with
  | zero => simpa using And.intro hH hK
  | succ j ih =>
    let D := fun p : ℝ × ℝ => iteratedDeriv j (fun t : ℝ => H (t, p.2)) p.1
    have eq : (fun p : ℝ × ℝ => iteratedDeriv (j+1) (fun t : ℝ => H (t, p.2)) p.1) =
        fun p => fderiv ℝ D p (1, 0) := by
      funext p
      rw [iteratedDeriv_succ]
      have h₁ : HasDerivAt (fun t : ℝ => (t, p.2)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact ((ih.1.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 h₁).deriv
    rw [eq]
    refine ⟨?_, ih.2.fderiv_apply ℝ (1,0)⟩
    exact (ih.1.contDiff_fderiv_apply (m := ∞) (by simp)).comp
      (contDiff_id.prodMk contDiff_const)

lemma int_iter_zero {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    {k : ℕ} (hk : k ≠ 0) : (∫ t, iteratedDeriv k v t) = 0 := by
  cases k with
  | zero => contradiction
  | succ k =>
    rw [iteratedDeriv_succ]
    apply integral_eq_zero_of_hasDerivAt_of_integrable
      (fun x => ((iter_smooth hv k).differentiable (by simp) x).hasDerivAt)
    · exact ((iter_smooth hv k).continuous_deriv (by simp)).integrable_of_hasCompactSupport (iter_compact hc k).deriv
    · exact (iter_smooth hv k).continuous.integrable_of_hasCompactSupport (iter_compact hc k)

lemma natLe (j : ℕ) : (j : ℕ∞ω) ≤ ∞ := by
  exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)

lemma freezeDeriv (j : ℕ) {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (r : ℝ) :
    (∫ t, iteratedDeriv j (fun x => u (x - (t-r)) * v x) t) =
      iteratedDeriv j u r * ∫ t, v t := by
  have hEq (t : ℝ) : iteratedDeriv j (fun x => u (x - (t-r)) * v x) t =
      ∑ i ∈ Finset.range (j+1), ((j.choose i : ℕ) : ℝ) * iteratedDeriv i u r * iteratedDeriv (j-i) v t := by
    have hshift : ContDiff ℝ ∞ (fun x => u (x - (t-r))) := hu.comp (contDiff_id.sub contDiff_const)
    rw [iteratedDeriv_fun_mul (hshift.of_le (natLe j)).contDiffAt (hv.of_le (natLe j)).contDiffAt]
    simp [iteratedDeriv_comp_sub_const]
  simp_rw [hEq]
  rw [integral_finsetSum]
  · rw [Finset.sum_eq_single j]
    · simp [integral_const_mul]
    · intro i hi hij
      rw [integral_const_mul, int_iter_zero hv hc (by have := Finset.mem_range.mp hi; omega), mul_zero]
    · simp
  · intro i hi
    exact ((iter_smooth hv _).continuous.integrable_of_hasCompactSupport (iter_compact hc _)).const_mul _

lemma testzero {F : ℝ → ℝ} (hF : Continuous F)
    (h : ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → (∫ t, v t * F t) = 0) :
    ∀ t, F t = 0 := by
  have H := ae_eq_zero_of_integral_contDiff_smul_eq_zero hF.locallyIntegrable
    (fun v hv hc => h v hv hc)
  exact fun t => congrFun ((hF.ae_eq_iff_eq (volume : Measure ℝ) continuous_const).1 H) t

def tensor (u v : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hU : HasCompactSupport u) (hV : HasCompactSupport v) : Test2 where
  toFun p := u (p.1-p.2) * v p.1
  contDiff' := (hu.comp (contDiff_fst.sub contDiff_snd)).mul (hv.comp contDiff_fst)
  hasCompactSupport' := by
    have h : HasCompactSupport (fun p : ℝ × ℝ => u p.2 * v p.1) := by
      apply HasCompactSupport.intro (hV.prod hU)
      intro p hp
      by_cases h : p.1 ∈ tsupport v
      · have hh : p.2 ∉ tsupport u := fun hh => hp ⟨h, hh⟩
        simp [image_eq_zero_of_notMem_tsupport hh]
      · simp [image_eq_zero_of_notMem_tsupport h]
    exact h.comp_homeomorph shear
  tsupport_subset' := by simp

set_option maxHeartbeats 1000000 in
lemma freezeTerm {g u v a : ℝ → ℝ} (hg : LocallyIntegrable g volume)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (ha : ContDiff ℝ ∞ a)
    (hU : HasCompactSupport u) (hV : HasCompactSupport v) (j : ℕ) :
    (∫ p : ℝ × ℝ, g (p.1-p.2) * ((-1)^j * iteratedDeriv j
      (fun t => a t * tensor u v hu hv hU hV (t,p.2)) p.1) ∂V) =
        mom g u j * ∫ t, a t * v t := by
  let φ := tensor u v hu hv hU hV
  let H := fun p : ℝ × ℝ => a p.1 * φ p
  have hs : ContDiff ℝ ∞ H := (ha.comp contDiff_fst).mul φ.contDiff
  have hc : HasCompactSupport H := HasCompactSupport.mul_left (f := fun p => a p.1) φ.hasCompactSupport
  obtain ⟨hD, hK⟩ := joint_iter j hs hc
  let D := fun p : ℝ × ℝ => iteratedDeriv j (fun t : ℝ => H (t,p.2)) p.1
  let F := fun q : ℝ × ℝ => g q.2 * D (shear q)
  have hFi : Integrable F V := pair_int hg (hD.continuous.comp shear.continuous) (hK.comp_homeomorph shear)
  have E : (fun p : ℝ × ℝ => g (p.1-p.2) * D p) = fun p => F (shear p) := by
    funext p
    change g (p.1-p.2) * D p = g (p.1-p.2) * D (p.1,p.1-(p.1-p.2))
    simp
  change (∫ p : ℝ × ℝ, g (p.1-p.2) * ((-1)^j * D p) ∂V) = _
  simp_rw [mul_left_comm (g _) ((-1)^j), integral_const_mul]
  rw [E, shear_mp.integral_comp shear.isClosedEmbedding.measurableEmbedding F, integral_prod_symm F hFi]
  have hf (r : ℝ) : (∫ t : ℝ, F (t,r)) = g r * (iteratedDeriv j u r * ∫ t, a t * v t) := by
    change (∫ t : ℝ, g r * D (t,t-r)) = _
    rw [integral_const_mul]
    congr 1
    have he (t : ℝ) : D (t,t-r) = iteratedDeriv j (fun x => u (x-(t-r)) * (a x * v x)) t := by
      change iteratedDeriv j (fun x => a x * (u (x-(t-r)) * v x)) t = _
      simp only [mul_left_comm (a _)]
    simp_rw [he]
    exact freezeDeriv j hu (ha.mul hv) (HasCompactSupport.mul_left (f := a) hV) r
  simp_rw [hf, ← mul_assoc (g _), integral_mul_const, mom, mul_assoc]

set_option maxHeartbeats 1000000 in
lemma term_int {n : ℕ} {g : ℝ → ℝ} {a : Fin (n+1) → ℝ → ℝ} (hg : LocallyIntegrable g volume)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (φ : Test2) (j : Fin (n+1)) :
    Integrable (fun p => g (p.1-p.2) * adj a φ j p) V := by
  let H : ℝ × ℝ → ℝ := fun p => a j p.1 * φ p
  have hs : ContDiff ℝ ∞ H := ((ha j).comp contDiff_fst).mul φ.contDiff
  have hC : HasCompactSupport H := HasCompactSupport.mul_left (f := fun p => a j p.1) φ.hasCompactSupport
  obtain ⟨hD,hK⟩ := joint_iter j.val hs hC
  apply kernel_int hg (H := adj a φ j)
  · exact continuous_const.mul hD.continuous
  · exact HasCompactSupport.mul_left (f := fun _ => (-1 : ℝ)^j.val) hK

set_option maxHeartbeats 2000000 in
lemma freeze {n : ℕ} {a : Fin (n+1) → ℝ → ℝ} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    {g : ℝ → ℝ} (hg : LocallyIntegrable g volume)
    (h : ∀ φ : Test2, (∫ p : ℝ × ℝ, g (p.1-p.2) * (∑ j, adj a φ j p) ∂V) = ∫ s : ℝ, φ (s,s))
    (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hU : HasCompactSupport u) (t : ℝ) :
    (∑ j, a j t * mom g u j.val) = u 0 := by
  let F := fun s : ℝ => (∑ j, a j s * mom g u j.val) - u 0
  have hf : Continuous F := (continuous_finsetSum _ fun j _ => (ha j).continuous.mul continuous_const).sub continuous_const
  have hz := testzero hf (fun v hv hV => by
    let φ := tensor u v hu hv hU hV
    have htest := h φ
    simp_rw [Finset.mul_sum] at htest
    rw [integral_finsetSum _ (fun j _ => term_int hg ha φ j)] at htest
    have er (j : Fin (n+1)) : (∫ p : ℝ × ℝ, g (p.1-p.2) * adj a φ j p ∂V) =
        mom g u j.val * ∫ t, a j t * v t := freezeTerm hg hu hv (ha j) hU hV j.val
    simp_rw [er] at htest
    have e (s : ℝ) : φ (s,s) = u 0 * v s := by change u (s-s) * v s = _; rw [sub_self]
    simp_rw [e] at htest
    have hvI : Integrable v volume := hv.continuous.integrable_of_hasCompactSupport hV
    have hi (j : Fin (n+1)) : Integrable (fun t => mom g u j.val * (a j t * v t)) volume :=
      (((ha j).continuous.mul hv.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.mul_left (f := a j) hV)).const_mul _
    have he (s : ℝ) : v s * F s = (∑ j, mom g u j.val * (a j s * v s)) - u 0 * v s := by
      dsimp [F]
      rw [mul_sub, Finset.mul_sum, mul_comm (v s) (u 0)]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [he]
    rw [integral_sub (integrable_finsetSum _ (fun j _ => hi j)) (hvI.const_mul _),
      integral_finsetSum _ (fun j _ => hi j)]
    simp_rw [integral_const_mul]
    rw [← integral_const_mul (u 0), htest, sub_self]) t
  exact sub_eq_zero.mp hz

lemma mom_iter (g u : ℝ → ℝ) (j k : ℕ) :
    mom g (iteratedDeriv k u) j = (-1)^k * mom g u (j+k) := by
  unfold mom
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, pow_add]
  have h : (-1 : ℝ)^k * (-1)^k = 1 := by rw [← mul_pow]; simp
  linear_combination -((-1 : ℝ)^j * (∫ x, g x * (deriv^[j+k] u) x)) * h

lemma jet_test (i : ℕ) : ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
    ∀ j : ℕ, iteratedDeriv j u 0 = if j = i then (i.factorial : ℝ) else 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  refine ⟨fun x => x^i * b x, (contDiff_id.pow i).mul b.contDiff,
    HasCompactSupport.mul_left (f := fun x => x^i) b.hasCompactSupport, ?_⟩
  have he : (fun x : ℝ => x^i * b x) =ᶠ[𝓝 0] (fun x : ℝ => x^i) := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) b.rIn_pos] with x hx
    rw [b.one_of_mem_closedBall hx, mul_one]
  intro j
  rw [he.iteratedDeriv_eq, iteratedDeriv_fun_pow_zero]
  split <;> simp

lemma coeff_eq {n : ℕ} {g : ℝ → ℝ} {c d : Fin (n+1) → ℝ}
    (hc : ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      (∑ j, c j * mom g u j.val) = u 0)
    (hd : ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      (∑ j, d j * mom g u j.val) = u 0) : c = d := by
  classical
  have step (b e : Fin (n+1) → ℝ) (he : ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      (∑ j, e j * mom g u j.val) = u 0)
      (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u) :
      (∑ j, b j * (-1)^j.val * iteratedDeriv j.val u 0) =
        ∑ j, ∑ k, (b j * e k) * mom g u (j.val+k.val) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [← he _ (iter_smooth hu _) (iter_compact hk _)]
    simp only [Finset.mul_sum, mom_iter]
    apply Finset.sum_congr rfl
    intro k hk'
    rw [Nat.add_comm k.val j.val]
    have hn : (-1 : ℝ)^j.val * (-1)^j.val = 1 := by rw [← mul_pow]; simp
    linear_combination b j * e k * mom g u (j.val+k.val) * hn
  funext i
  obtain ⟨u, hu, hk, hjet⟩ := jet_test i.val
  have he : (∑ j, c j * (-1)^j.val * iteratedDeriv j.val u 0) =
       ∑ j, d j * (-1)^j.val * iteratedDeriv j.val u 0 := by
    rw [step c d hd u hu hk, step d c hc u hu hk, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp only [mul_comm (d _) (c _), Nat.add_comm]
  have calc_sum (b : Fin (n+1) → ℝ) :
      (∑ j, b j * (-1)^j.val * iteratedDeriv j.val u 0) = b i * (-1)^i.val * i.val.factorial := by
    rw [Finset.sum_eq_single i]
    · rw [hjet, if_pos rfl]
    · intro j hj hji
      rw [hjet, if_neg (fun h => hji (Fin.ext h)), mul_zero]
    · simp
  rw [calc_sum, calc_sum] at he
  exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))
    (mul_right_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero i.val) he)

lemma positive_order {n : ℕ} {g : ℝ → ℝ} {c : Fin (n+1) → ℝ}
    (hg : LocallyIntegrable g volume)
    (hc : ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      (∑ j, c j * mom g u j.val) = u 0) :
    ∃ j : Fin (n+1), 0 < j.val ∧ c j ≠ 0 := by
  classical
  by_contra! hn
  have hz (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (huK : HasCompactSupport u) :
      (∫ x, c 0 * (g x * u x)) = u 0 := by
    have H := hc u hu huK
    rw [Finset.sum_eq_single 0] at H
    · simpa [mom, integral_const_mul] using H
    · intro i hi hi0
      rw [hn i (Nat.pos_of_ne_zero (fun he => hi0 (Fin.ext he))), zero_mul]
    · simp
  have hcg : LocallyIntegrable (fun x => c 0 * g x) volume := by
    simpa only [mul_comm (c 0)] using hg.mul_continuous (continuous_const (y := c 0))
  have hzero := ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hcg.mul_continuous continuous_id) (fun u hu huK => by
      have h := hz (fun x => x * u x) (contDiff_id.mul hu)
        (HasCompactSupport.mul_left (f := id) huK)
      convert h using 1
      · congr 1
        funext x
        change u x * (c 0 * g x * x) = c 0 * (g x * (x * u x))
        ring
      · simp)
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  have hcg0 : ∀ᵐ x : ℝ ∂volume, c 0 * g x = 0 := by
    filter_upwards [hzero, hne] with x hx hnx
    exact (mul_eq_zero.mp hx).resolve_right hnx
  obtain ⟨u, hu, huK, hjet⟩ := jet_test 0
  have H := hz u hu huK
  have h : (∫ x, c 0 * (g x * u x)) = 0 := by
    rw [← integral_zero ℝ]
    apply integral_congr_ae
    filter_upwards [hcg0] with x hx
    simp [← mul_assoc, hx]
  have h1 : u 0 = 1 := by simpa using hjet 0
  rw [h, h1] at H
  norm_num at H

lemma jetDE {d : ℕ} (c : Fin (d+2) → ℝ) :
    ∃ U : ℝ → Fin (d+1) → ℝ,
      (∀ i : Fin d, ∀ t, HasDerivAt (fun x => U x i.castSucc) (U t i.succ) t) ∧
      (∀ t, HasDerivAt (fun x => U x (Fin.last d))
        (-(∑ i : Fin (d+1), c i.castSucc * U t i) / c (Fin.last (d+1))) t) ∧
      (∀ i : Fin d, U 0 i.castSucc = 0) ∧ U 0 (Fin.last d) = (c (Fin.last (d+1)))⁻¹ := by
  let v : Fin (d+1) → ℝ := fun i => if i = Fin.last d then (c (Fin.last (d+1)))⁻¹ else 0
  let L : (Fin (d+1) → ℝ) →ₗ[ℝ] (Fin (d+1) → ℝ) :=
    { toFun := fun x => Fin.lastCases (-(∑ i : Fin (d+1), c i.castSucc * x i) / c (Fin.last (d+1))) (fun i : Fin d => x i.succ)
      map_add' := by
        intro x y
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [mul_add, Finset.sum_add_distrib, add_div, add_comm]
        · simp
      map_smul' := by
        intro r x
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.lastCases_last, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          simp_rw [mul_left_comm (c _ ) r, ← Finset.mul_sum]
          rw [← mul_neg, mul_div_assoc]
        · simp }
  let B := L.toContinuousLinearMap
  let U := fun t : ℝ => NormedSpace.exp (t • B) v
  have hD (t : ℝ) : HasDerivAt U (B (U t)) t := by
    have h := hasDerivAt_exp_smul_const' B t
    exact ((ContinuousLinearMap.apply ℝ (Fin (d+1) → ℝ) v).hasFDerivAt.comp_hasDerivAt t h)
  have hDi (i : Fin (d+1)) (t : ℝ) : HasDerivAt (fun x => U x i) (B (U t) i) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d+1) => ℝ) i).hasFDerivAt.comp_hasDerivAt t (hD t)
  have hL (x : Fin (d+1) → ℝ) (i : Fin (d+1)) : B x i =
      Fin.lastCases (-(∑ j : Fin (d+1), c j.castSucc * x j) / c (Fin.last (d+1))) (fun j : Fin d => x j.succ) i := rfl
  have hU : U 0 = v := by simp [U]
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro i t
    simpa only [hL, Fin.lastCases_castSucc] using hDi i.castSucc t
  · intro t
    simpa only [hL, Fin.lastCases_last] using hDi (Fin.last d) t
  · intro i
    rw [hU]
    simp [v]
  · simp [hU, v]

lemma ibp {f f' u : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    -(∫ t in Ioi (0 : ℝ), f t * deriv u t) = f 0 * u 0 + ∫ t in Ioi (0 : ℝ), f' t * u t := by
  have hF : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have h1 : IntegrableOn (fun t => f t * deriv u t) (Ioi (0 : ℝ)) :=
    (hF.mul (hu.continuous_deriv (by simp))).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := f) hc.deriv) |>.integrableOn
  have h2 : IntegrableOn (fun t => f' t * u t) (Ioi (0 : ℝ)) :=
    (hf'.mul hu.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := f') hc) |>.integrableOn
  have h3 : HasCompactSupport (f * u) := HasCompactSupport.mul_left (f := f) hc
  have hlim : Tendsto (f*u) atTop (𝓝 0) := by
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at h3
    exact (h3.filter_mono atTop_le_cocompact).tendsto
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (fun t _ => (hf t).mul ((hu.differentiable (by simp) t).hasDerivAt)) (h2.add h1) hlim
  rw [integral_add h2 h1, Pi.mul_apply, zero_sub] at hh
  linarith

lemma mom_indicator {f u : ℝ → ℝ} (j : ℕ) :
    mom ((Ioi (0 : ℝ)).indicator f) u j = (-1)^j * ∫ x in Ioi (0 : ℝ), f x * iteratedDeriv j u x := by
  unfold mom
  congr 1
  rw [← integral_indicator measurableSet_Ioi]
  congr 1
  funext x
  by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [hx]

lemma mom_succ (g u : ℝ → ℝ) (j : ℕ) : mom g u (j+1) = -mom g (deriv u) j := by
  unfold mom
  rw [iteratedDeriv_succ', pow_succ]
  ring

set_option maxHeartbeats 1000000 in
lemma leading {d : ℕ} (c : Fin (d+2) → ℝ) (hC : c (Fin.last (d+1)) ≠ 0) : MomGreen c := by
  obtain ⟨U, hD, hL, h0, h1⟩ := jetDE c
  let g := (Ioi (0 : ℝ)).indicator (fun t => U t 0)
  let C := c (Fin.last (d+1))
  let W := fun t => ∑ i : Fin (d+1), c i.castSucc * U t i
  let M := fun (i : Fin (d+1)) (u : ℝ → ℝ) => ∫ t in Ioi (0 : ℝ), U t i * u t
  have hUc (i : Fin (d+1)) : Continuous (fun t => U t i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact continuous_iff_continuousAt.mpr (fun t => (hL t).continuousAt)
    · exact continuous_iff_continuousAt.mpr (fun t => (hD j t).continuousAt)
  have hW : Continuous (fun t => -W t / C) := by
    apply Continuous.div_const
    apply Continuous.neg
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (hUc i)
  refine ⟨g, (hUc 0).locallyIntegrable.indicator measurableSet_Ioi, ?_, ?_⟩
  · intro x hx
    exact indicator_of_notMem (not_lt.mpr hx.le) _
  have key (j : ℕ) (hj : j < d+1) (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (huK : HasCompactSupport u) :
      mom g u j = M ⟨j, hj⟩ u := by
    induction j generalizing u with
    | zero => simpa [g, M] using (mom_indicator (f := fun t => U t 0) (u := u) 0)
    | succ j ih =>
      let i : Fin d := ⟨j, by omega⟩
      rw [mom_succ, ih (by omega) (deriv u) (contDiff_infty_iff_deriv.mp hu).2 huK.deriv]
      change -(∫ t in Ioi (0 : ℝ), U t i.castSucc * deriv u t) = ∫ t in Ioi (0 : ℝ), U t i.succ * u t
      rw [ibp (hD i) (hUc i.succ) hu huK, h0 i, zero_mul, zero_add]
  intro u hu huK
  have hi (i : Fin (d+1)) : Integrable (fun t => c i.castSucc * (U t i * u t)) (volume.restrict (Ioi (0 : ℝ))) :=
    (((hUc i).mul hu.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := fun t => U t i) huK)).integrableOn.const_mul _
  have hInt : (∫ t in Ioi (0 : ℝ), (-W t / C) * u t) = -(∑ i, c i.castSucc * M i u) / C := by
    have e : (fun t => (-W t / C) * u t) = fun t => (-C⁻¹) * ∑ i : Fin (d+1), c i.castSucc * (U t i * u t) := by
      funext t
      simp_rw [← mul_assoc (c _) (U t _), ← Finset.sum_mul]
      dsimp [W]
      ring
    rw [e, integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
    simp only [integral_const_mul, M]
    ring
  have htop : mom g u (d+1) = C⁻¹ * u 0 - (∑ i, c i.castSucc * M i u) / C := by
    rw [mom_succ, key d (by omega) _ (contDiff_infty_iff_deriv.mp hu).2 huK.deriv]
    change -(∫ t in Ioi (0 : ℝ), U t (Fin.last d) * deriv u t) = _
    rw [ibp hL hW hu huK, h1, hInt]
    ring
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, htop]
  simp_rw [fun i : Fin (d+1) => key i.val i.isLt u hu huK]
  change (∑ i, c i.castSucc * M i u) + C * (C⁻¹ * u 0 - (∑ i, c i.castSucc * M i u) / C) = _
  field_simp [show C ≠ 0 from hC]
  ring

lemma momGreen_exists (n : ℕ) (c : Fin (n+1) → ℝ) (h : ∃ j, 0 < j.val ∧ c j ≠ 0) : MomGreen c := by
  induction n with
  | zero => obtain ⟨j,hj,_⟩ := h; have := j.isLt; omega
  | succ n ih =>
    by_cases hC : c (Fin.last (n+1)) = 0
    · have hex : ∃ j : Fin (n+1), 0 < j.val ∧ c j.castSucc ≠ 0 := by
        obtain ⟨j,hj,hcj⟩ := h
        revert hj hcj
        refine Fin.lastCases ?_ (fun i hi hci => ⟨i, hi, hci⟩) j
        simp [hC]
      obtain ⟨g,hg,hg0,hgM⟩ := ih _ hex
      refine ⟨g,hg,hg0,fun u hu huK => ?_⟩
      rw [Fin.sum_univ_castSucc, hC, zero_mul, add_zero]
      exact hgM u hu huK
    · exact leading c hC

set_option maxHeartbeats 2000000 in
lemma slice {n : ℕ} (c : Fin (n+1) → ℝ) {g : ℝ → ℝ} (hg : LocallyIntegrable g volume)
    (hm : ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u → (∑ j, c j * mom g u j.val) = u 0)
    (φ : Test2) (s : ℝ) :
    (∫ t : ℝ, g (t-s) * (∑ j, adj (fun i _ => c i) φ j (t,s))) = φ (s,s) := by
  let u := fun x : ℝ => φ (x+s,s)
  have hu : ContDiff ℝ ∞ u := φ.contDiff.comp ((contDiff_id.add contDiff_const).prodMk contDiff_const)
  have huK : HasCompactSupport u := by
    apply HasCompactSupport.intro (φ.hasCompactSupport.image (continuous_fst.sub continuous_const) :
      IsCompact ((fun p : ℝ × ℝ => p.1-s) '' tsupport φ))
    intro x hx
    change φ (x+s,s) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact hx ⟨(x+s,s), hmem, by simp⟩
  let F := fun t : ℝ => g (t-s) * (∑ j, adj (fun i _ => c i) φ j (t,s))
  change (∫ t, F t) = _
  have eq (x : ℝ) : F (x+s) =
      ∑ j : Fin (n+1), (c j * (-1)^j.val) * (g x * iteratedDeriv j.val u x) := by
    dsimp only [F, adj]
    rw [add_sub_cancel_right, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [iteratedDeriv_const_mul_field]
    have he : iteratedDeriv j.val u x = iteratedDeriv j.val (fun t : ℝ => φ (t,s)) (x+s) := by
      simpa only [u] using congrFun (iteratedDeriv_comp_add_const j.val (fun t : ℝ => φ (t,s)) s) x
    rw [he]
    ring
  have hi (j : Fin (n+1)) : Integrable
      (fun x => (c j * (-1)^j.val) * (g x * iteratedDeriv j.val u x)) (volume : Measure ℝ) :=
    (mul_loc_int hg (u := iteratedDeriv j.val u) (iter_smooth hu j.val).continuous (iter_compact huK j.val)).const_mul _
  calc
    _ = ∫ x : ℝ, F (x+s) := (integral_add_right_eq_self F s).symm
    _ = ∫ x, ∑ j : Fin (n+1), (c j * (-1)^j.val) * (g x * iteratedDeriv j.val u x) :=
      integral_congr_ae (ae_of_all _ eq)
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => hi j)]
      simpa only [mom, integral_const_mul, mul_assoc, u, zero_add] using hm u hu huK

lemma ofMomGreen {n : ℕ} {c : Fin (n+1) → ℝ} (h : MomGreen c) :
    S_mo_287943.HasCausalConvolutionGreen (fun j _ => c j) := by
  obtain ⟨g,hg,hg0,hm⟩ := h
  refine ⟨g,hg,fun t s h => hg0 (t-s) (sub_neg.mpr h),?_⟩
  intro φ
  let a : Fin (n+1) → ℝ → ℝ := fun j _ => c j
  let F := fun p : ℝ × ℝ => g (p.1-p.2) * (∑ j, adj a φ j p)
  change (∫ p, F p ∂V) = _
  have hgi : Integrable F V := by
    simp only [F, Finset.mul_sum]
    exact integrable_finsetSum _ (fun j _ => term_int (a := a) hg (fun _ => contDiff_const) φ j)
  exact (integral_prod_symm F hgi).trans (integral_congr_ae (ae_of_all _ (slice c hg hm φ)))

end OMA.Green

open OMA.Green in
theorem OMA.solution : type_of% @OMA.S_mo_287943.main := by
  intro n a ha
  constructor
  · rintro ⟨g, hg, _, h⟩
    have hF (t : ℝ) (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hU : HasCompactSupport u) :
        (∑ j, a j t * mom g u j.val) = u 0 := freeze ha hg h u hu hU t
    refine ⟨fun j t => ?_, positive_order hg (hF 0)⟩
    exact congrFun (coeff_eq (hF t) (hF 0)) j
  · rintro ⟨hc, hp⟩
    have he : a = fun j _ => a j 0 := funext fun j => funext (hc j)
    rw [he]
    exact ofMomGreen (momGreen_exists n (fun j => a j 0) hp)
