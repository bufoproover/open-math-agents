import OMAStatements.S_mo_417353

open OMA.S_mo_417353 MeasureTheory Set Filter Polynomial
open scoped Topology BigOperators
namespace OMAWork

abbrev Vec (N : ℕ) := Fin (2*N+1) → ℝ
noncomputable def bas (i : ℕ) (x : ℝ) : ℝ :=
  if i % 2 = 0 then Real.cos (2 * Real.pi * ((i / 2 : ℕ) : ℝ) * x)
  else Real.sin (2 * Real.pi * (((i+1)/2 : ℕ) : ℝ) * x)
lemma tr (N : ℕ) (c : Vec N) (x : ℝ) : trig N c x = ∑ i, c i * bas i.val x := rfl
lemma bas0 (x : ℝ) : bas 0 x = 1 := by simp [bas]
lemma bas_abs (i : ℕ) (x : ℝ) : |bas i x| ≤ 1 := by
  unfold bas
  split
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _
lemma bas_cont (i : ℕ) : Continuous (bas i) := by unfold bas; split <;> fun_prop
lemma trig_cont (N : ℕ) (c : Vec N) : Continuous (trig N c) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (bas_cont i.val)
lemma target_eq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : target x = |x - 1/2| := by
  rcases hx.2.lt_or_eq with h | rfl
  · have hf : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.1, h⟩
    simp [target, Int.fract, hf]
  · norm_num [target, Int.fract, abs_of_nonpos]
lemma target_le (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : target x ≤ 1/2 := by
  rw [target_eq x hx, abs_le]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
lemma refl_mem (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 1-x ∈ Icc (0:ℝ) 1 :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩
lemma target_refl (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : target (1-x) = target x := by
  rw [target_eq _ (refl_mem x hx), target_eq _ hx, show 1-x-1/2 = -(x-1/2) by ring, abs_neg]
lemma cosint (k : ℤ) : (∫ x in (0:ℝ)..1, Real.cos (2 * Real.pi * k * x)) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hk]
  have hp : 2 * Real.pi * (k : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (by exact_mod_cast hk)
  rw [intervalIntegral.integral_comp_mul_left _ hp, integral_cos]
  have hs : Real.sin (2 * Real.pi * k) = 0 := by rw [mul_comm]; simpa using Real.sin_add_int_mul_two_pi 0 k
  simp [hs]
lemma sinint (k : ℤ) : (∫ x in (0:ℝ)..1, Real.sin (2 * Real.pi * k * x)) = 0 := by
  by_cases hk : k = 0
  · simp [hk]
  have hp : 2 * Real.pi * (k : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (by exact_mod_cast hk)
  rw [intervalIntegral.integral_comp_mul_left _ hp, integral_sin]
  have hs : Real.cos (2 * Real.pi * k) = 1 := by rw [mul_comm]; simpa using Real.cos_add_int_mul_two_pi 0 k
  simp [hs]
lemma basint (i : ℕ) : (∫ x in (0:ℝ)..1, bas i x) = if i = 0 then 1 else 0 := by
  by_cases hz : i = 0
  · simp [hz, bas0]
  rw [if_neg hz]
  unfold bas
  split <;> rename_i h
  · have hi : (i / 2 : ℕ) ≠ 0 := by omega
    simpa only [Int.cast_natCast, Int.natCast_eq_zero, if_neg hi] using cosint (↑(i / 2 : ℕ))
  · simpa only [Int.cast_natCast] using sinint (↑((i + 1) / 2 : ℕ))
lemma intSum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ x in (0:ℝ)..1, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in (0:ℝ)..1, f i x :=
  intervalIntegral.integral_finsetSum fun i hi => (hf i hi).intervalIntegrable 0 1
lemma trigint (N : ℕ) (c : Vec N) : (∫ x in (0:ℝ)..1, trig N c x) = c 0 := by
  simp only [tr]
  rw [intSum Finset.univ (fun i x => c i * bas i.val x) (fun i _ => continuous_const.mul (bas_cont i.val))]
  simp [intervalIntegral.integral_const_mul, basint, Fin.val_eq_zero_iff, mul_ite]
lemma reflect (i : ℕ) (x : ℝ) : bas i (1-x) = (if i % 2 = 0 then 1 else -1) * bas i x := by
  unfold bas
  split_ifs with h
  · have he : 2 * Real.pi * (↑(i / 2) : ℝ) * (1-x) = -(2 * Real.pi * (↑(i / 2) : ℝ) * x) + (i / 2 : ℕ) * (2 * Real.pi) := by ring
    rw [he, Real.cos_add_nat_mul_two_pi, Real.cos_neg, one_mul]
  · have he : 2 * Real.pi * (↑((i+1) / 2) : ℝ) * (1-x) = -(2 * Real.pi * (↑((i+1) / 2) : ℝ) * x) + ((i+1) / 2 : ℕ) * (2 * Real.pi) := by ring
    rw [he, Real.sin_add_nat_mul_two_pi, Real.sin_neg, neg_one_mul]
lemma cosprod (k l : ℤ) : (∫ x in (0:ℝ)..1, Real.cos (2 * Real.pi * k * x) * Real.cos (2 * Real.pi * l * x)) =
    ((if k+l = 0 then 1 else 0) + (if k-l = 0 then 1 else 0)) / 2 := by
  have hfun : ∀ x : ℝ, Real.cos (2 * Real.pi * k * x) * Real.cos (2 * Real.pi * l * x) =
    (1/2 : ℝ) * (Real.cos (2 * Real.pi * (↑(k+l) : ℝ) * x) + Real.cos (2 * Real.pi * (↑(k-l) : ℝ) * x)) := by
    intro x
    push_cast
    rw [show ∀ a b : ℝ, 2 * Real.pi * (a+b) * x = 2 * Real.pi * a * x + 2 * Real.pi * b * x by intros; ring,
        show ∀ a b : ℝ, 2 * Real.pi * (a-b) * x = 2 * Real.pi * a * x - 2 * Real.pi * b * x by intros; ring,
        Real.cos_add, Real.cos_sub]
    ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add, cosint, cosint]
  · ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

def evn (N : ℕ) (c : Vec N) : Prop := ∀ i, i.val % 2 ≠ 0 → c i = 0
def Good (N : ℕ) (c : Vec N) : Prop := ∀ x ∈ Icc (0:ℝ) 1, target x ≤ trig N c x
def Best (N : ℕ) (c : Vec N) : Prop := Good N c ∧ ∀ a : Vec N, Good N a → c 0 ≤ a 0
lemma eig (N : ℕ) (c : Vec N) (hc : evn N c) (i : Fin (2*N+1)) (hi0 : i ≠ 0) (hi : i.val % 2 = 0) :
    (∫ x in (0:ℝ)..1, trig N c x * bas i.val x) = c i / 2 := by
  simp only [tr, Finset.sum_mul]
  rw [intSum Finset.univ (fun j x => (c j * bas j.val x) * bas i.val x)
    (fun j _ => (continuous_const.mul (bas_cont j.val)).mul (bas_cont i.val))]
  have hterm (j : Fin (2*N+1)) : (∫ x in (0:ℝ)..1, (c j * bas j.val x) * bas i.val x) = if j = i then c i / 2 else 0 := by
    by_cases hj : j.val % 2 = 0
    · have h (x : ℝ) : (c j * bas j.val x) * bas i.val x = c j * (bas j.val x * bas i.val x) := mul_assoc _ _ _
      simp_rw [h]
      rw [intervalIntegral.integral_const_mul]
      simp only [bas, hi, hj, if_true]
      rw [show (∫ x in (0:ℝ)..1, Real.cos (2 * Real.pi * ((j.val / 2 : ℕ) : ℝ) * x) * Real.cos (2 * Real.pi * ((i.val / 2 : ℕ) : ℝ) * x)) = _ from (by simpa only [Int.cast_natCast] using cosprod (↑(j.val / 2 : ℕ)) (↑(i.val / 2 : ℕ)))]
      have hv : i.val ≠ 0 := fun he => hi0 (Fin.val_eq_zero_iff.mp he)
      have hsum : (↑(j.val / 2 : ℕ) : ℤ) + ↑(i.val / 2 : ℕ) ≠ 0 := by omega
      have hsub : (↑(j.val / 2 : ℕ) : ℤ) - ↑(i.val / 2 : ℕ) = 0 ↔ j = i := by rw [← Fin.val_inj]; omega
      rw [if_neg hsum]
      by_cases he : j = i
      · rw [if_pos (hsub.mpr he), if_pos he, he]; ring
      · rw [if_neg (mt hsub.mp he), if_neg he]; ring
    · have hne : j ≠ i := by rintro rfl; exact hj hi
      simp [hc j hj, hne]
  simp_rw [hterm]
  simp
lemma bound_even (N : ℕ) (c : Vec N) (hc : evn N c)
    (hn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ trig N c x) (i : Fin (2*N+1)) : |c i| ≤ 2 * c 0 := by
  have h0 := trigint N c
  have hnon : 0 ≤ c 0 := h0 ▸ intervalIntegral.integral_nonneg (by norm_num) hn
  by_cases hi0 : i = 0
  · simp [hi0, abs_of_nonneg hnon]; linarith
  by_cases hi : i.val % 2 = 0
  · have hl : (∫ x in (0:ℝ)..1, -trig N c x) ≤ ∫ x in (0:ℝ)..1, trig N c x * bas i.val x := by
      refine intervalIntegral.integral_mono_on (by norm_num) ((trig_cont N c).neg.intervalIntegrable _ _) (((trig_cont N c).mul (bas_cont i.val)).intervalIntegrable _ _) ?_
      intro x hx
      rw [← mul_neg_one (trig N c x)]
      exact mul_le_mul_of_nonneg_left ((abs_le.mp (bas_abs _ _)).1) (hn _ hx)
    have hu : (∫ x in (0:ℝ)..1, trig N c x * bas i.val x) ≤ ∫ x in (0:ℝ)..1, trig N c x := by
      refine intervalIntegral.integral_mono_on (by norm_num) (((trig_cont N c).mul (bas_cont i.val)).intervalIntegrable _ _) ((trig_cont N c).intervalIntegrable _ _) ?_
      intro x hx
      exact mul_le_of_le_one_right (hn _ hx) ((abs_le.mp (bas_abs _ _)).2)
    rw [intervalIntegral.integral_neg, h0, eig N c hc i hi0 hi] at hl
    rw [h0, eig N c hc i hi0 hi] at hu
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp [hc i hi, hnon]
noncomputable def sym {N : ℕ} (c : Vec N) : Vec N := fun i => if i.val%2=0 then c i else 0
lemma sym0 {N : ℕ} (c : Vec N) : sym c 0 = c 0 := by simp [sym]
lemma sym_even {N : ℕ} (c : Vec N) : evn N (sym c) := by intro i hi; simp [sym, hi]
lemma sym_good {N : ℕ} (c : Vec N) (hc : Good N c) : Good N (sym c) := by
  intro x hx
  have he : trig N (sym c) x = (1/2:ℝ) * (trig N c x + trig N c (1-x)) := by
    simp only [tr, ← Finset.sum_add_distrib, Finset.mul_sum, reflect]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val % 2 = 0 <;> simp [sym, hi] <;> ring
  rw [he]
  have h := hc (1-x) (refl_mem x hx)
  rw [target_refl x hx] at h
  linarith [hc x hx]
lemma atom (N : ℕ) (i : Fin (2*N+1)) (r x : ℝ) : trig N (fun j => if j=i then r else 0) x = r * bas i.val x := by
  classical
  simp [tr, ite_mul]
lemma trigadd (N : ℕ) (a b : Vec N) (x : ℝ) : trig N (fun i => a i + b i) x = trig N a x + trig N b x := by
  simp [tr, add_mul, Finset.sum_add_distrib]
lemma trigon_const (N : ℕ) (r x : ℝ) : trig N (fun i => if i = 0 then r else 0) x = r := by
  rw [atom]; simp [bas0]
lemma trigsub (N : ℕ) (a b : Vec N) (x : ℝ) : trig N (fun i => a i - b i) x = trig N a x - trig N b x := by
  simp [tr, sub_mul, Finset.sum_sub_distrib]

noncomputable def cx (x : ℝ) : ℝ := Real.cos (2 * Real.pi * x)
noncomputable def ax (z : ℝ) : ℝ := Real.arccos z / (2 * Real.pi)
noncomputable def ft (z : ℝ) : ℝ := 1/2 - ax z
noncomputable def pcost (p : ℝ[X]) : ℝ := ∫ x in (0:ℝ)..1, p.eval (cx x)
def pgood (p : ℝ[X]) : Prop := ∀ z ∈ Icc (-1:ℝ) 1, ft z ≤ p.eval z
lemma cx_cont : Continuous cx := by unfold cx; fun_prop
lemma ft_cont : Continuous ft := by unfold ft ax; fun_prop
lemma cx_mem (x : ℝ) : cx x ∈ Icc (-1:ℝ) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
lemma ax_mem (z : ℝ) : ax z ∈ Icc (0:ℝ) (1/2) := by
  have hp : 0 < 2 * Real.pi := by positivity
  exact ⟨div_nonneg (Real.arccos_nonneg _) hp.le, (div_le_iff₀ hp).2 (by linarith [Real.arccos_le_pi z])⟩
lemma cx_ax (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) : cx (ax z) = z := by
  unfold cx ax
  rw [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0), Real.cos_arccos hz.1 hz.2]
lemma ax_cx (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/2)) : ax (cx x) = x := by
  have hp : 0 < 2 * Real.pi := by positivity
  unfold ax cx
  rw [Real.arccos_cos (mul_nonneg hp.le hx.1) (by nlinarith [hx.2, Real.pi_pos]), mul_div_cancel_left₀ _ hp.ne']
lemma cx_refl (x : ℝ) : cx (1-x) = cx x := by
  unfold cx
  rw [show 2*Real.pi*(1-x) = -(2*Real.pi*x) + 2*Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]
lemma pgood_iff (p : ℝ[X]) : pgood p ↔ ∀ x ∈ Icc (0:ℝ) 1, target x ≤ p.eval (cx x) := by
  have hs (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/2)) : ft (cx x) = target x := by
    rw [ft, ax_cx x hx, target_eq x ⟨hx.1, hx.2.trans (by norm_num)⟩, abs_of_nonpos (sub_nonpos.mpr hx.2)]
    ring
  constructor
  · intro hp x hx
    by_cases h : x ≤ 1/2
    · simpa only [hs x ⟨hx.1,h⟩] using hp (cx x) (cx_mem x)
    · have h' : 1-x ∈ Icc (0:ℝ) (1/2) := ⟨(refl_mem x hx).1, by linarith⟩
      have hh := hp (cx (1-x)) (cx_mem (1-x))
      rw [hs (1-x) h', target_refl x hx, cx_refl x] at hh
      exact hh
  · intro hp z hz
    have h := ax_mem z
    have he := hp (ax z) ⟨h.1,h.2.trans (by norm_num)⟩
    rw [← hs (ax z) h, cx_ax z hz] at he
    exact he
lemma val_cont (p : ℝ[X]) : Continuous (fun x => p.eval (cx x)) := p.continuous.comp cx_cont
lemma cheb_eval (k : ℕ) (x : ℝ) : (Chebyshev.T ℝ (k : ℤ)).eval (cx x) = Real.cos (2 * Real.pi * (k : ℝ) * x) := by
  unfold cx
  rw [Chebyshev.T_real_cos, Int.cast_natCast]
  congr 1
  ring
lemma cheb_deg (k : ℕ) : (Chebyshev.T ℝ (k : ℤ)).natDegree = k := by simp [Chebyshev.natDegree_T]
lemma poly_of_even (N : ℕ) (c : Vec N) (hc : evn N c) : ∃ p : ℝ[X], p.natDegree ≤ N ∧ ∀ x, p.eval (cx x) = trig N c x := by
  refine ⟨∑ i, C (c i) * Chebyshev.T ℝ (↑(i.val / 2 : ℕ)), ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_C_mul_le _ _).trans
    rw [cheb_deg]
    have := i.isLt
    omega
  · intro x
    simp only [tr, eval_finsetSum, eval_mul, eval_C, cheb_eval]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val % 2 = 0
    · simp [bas, hi]
    · simp [hc i hi]
lemma poly_to_trig (N : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ N) : ∃ c : Vec N, ∀ x, p.eval (cx x) = trig N c x := by
  classical
  generalize hk : p.natDegree = k at hp
  induction k using Nat.strong_induction_on generalizing p with
  | h k ih =>
    by_cases hz : k = 0
    · have he : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (hk.trans hz)
      refine ⟨fun i => if i = 0 then p.coeff 0 else 0, fun x => ?_⟩
      rw [trigon_const, he, eval_C, coeff_C_zero]
    let T := Chebyshev.T ℝ (k : ℤ)
    have hT : T.natDegree = k := cheb_deg k
    let r := p.leadingCoeff / T.leadingCoeff
    have hTnz : T.leadingCoeff ≠ 0 := by dsimp [T]; rw [Chebyshev.leadingCoeff_T]; positivity
    have hr : r * T.leadingCoeff = p.leadingCoeff := div_mul_cancel₀ _ hTnz
    let q := p - C r * T
    have hle : q.natDegree ≤ k := (natDegree_sub_le _ _).trans (max_le hk.le ((natDegree_C_mul_le _ _).trans hT.le))
    have hlt : q.natDegree < k := by
      refine lt_of_le_of_ne hle fun he => ?_
      have hh : q.coeff k = 0 := by
        simp only [q, coeff_sub, coeff_C_mul, ← hk, coeff_natDegree]
        rw [hk, ← hT, coeff_natDegree, hr, sub_self]
      exact (ne_zero_of_natDegree_gt (show 0 < q.natDegree by omega)) (leadingCoeff_eq_zero.mp (by simpa only [← he, coeff_natDegree] using hh))
    obtain ⟨b, hb⟩ : ∃ b : Vec N, ∀ x, q.eval (cx x) = trig N b x := by
      apply ih q.natDegree hlt q <;> first | rfl | exact hle.trans hp
    let i : Fin (2*N+1) := ⟨2*k, by omega⟩
    refine ⟨fun j => b j + if j = i then r else 0, fun x => ?_⟩
    rw [trigadd, atom, ← hb]
    have he : bas i.val x = T.eval (cx x) := by simp [bas, i, T, cheb_eval]
    rw [he]
    simp [q]
lemma contact_deriv (p : ℝ[X]) (hp : pgood p) (z : ℝ) (hz : z ∈ Ioo (-1:ℝ) 1) (he : p.eval z = ft z) :
    p.derivative.eval z = -( -(1 / Real.sqrt (1-z^2)) / (2*Real.pi)) := by
  have hd := (Real.hasDerivAt_arccos (ne_of_gt hz.1) (ne_of_lt hz.2)).div_const (2*Real.pi)
  have hd' := (hasDerivAt_const z (1/2 : ℝ)).sub hd
  have hh : IsLocalMin (fun y => p.eval y - ft y) z := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
    have hy' := hp y ⟨hy.1.le, hy.2.le⟩
    change p.eval z - ft z ≤ p.eval y - ft y
    linarith
  have hz' := hh.hasDerivAt_eq_zero ((p.hasDerivAt z).sub hd')
  linarith
lemma improve (g d : ℝ → ℝ) (hg : Continuous g) (hd : Continuous d)
    (hn : ∀ z ∈ Icc (-1:ℝ) 1, 0 ≤ g z)
    (hs : ∀ z ∈ Icc (-1:ℝ) 1, g z = 0 → 0 < d z) :
    ∃ t > 0, ∀ z ∈ Icc (-1:ℝ) 1, 0 ≤ g z + t * d z := by
  let s := Icc (-1:ℝ) 1 ∩ d ⁻¹' Iic 0
  have hc : IsCompact s := isCompact_Icc.inter_right (isClosed_Iic.preimage hd)
  by_cases hne : s.Nonempty
  · obtain ⟨y, hy, hym⟩ := hc.exists_isMinOn hne hg.continuousOn
    have hypos : 0 < g y := lt_of_le_of_ne (hn y hy.1) (fun h => (not_lt_of_ge hy.2) (hs y hy.1 h.symm))
    obtain ⟨w, hw, hwm⟩ := hc.exists_isMinOn hne hd.continuousOn
    let t := g y / (1 + |d w|)
    have ht : 0 < t := div_pos hypos (by positivity)
    have he : t * (1 + |d w|) = g y := div_mul_cancel₀ _ (by positivity)
    refine ⟨t, ht, fun z hz => ?_⟩
    by_cases hdz : d z ≤ 0
    · have hyz : g y ≤ g z := hym ⟨hz, hdz⟩
      have hwz : d w ≤ d z := hwm ⟨hz, hdz⟩
      have hb := mul_le_mul_of_nonneg_left ((neg_abs_le (d w)).trans hwz) ht.le
      nlinarith
    · exact add_nonneg (hn z hz) (mul_nonneg ht.le (le_of_not_ge hdz))
  · refine ⟨1, by norm_num, fun z hz => ?_⟩
    have hdz : 0 ≤ d z := le_of_lt (lt_of_not_ge (fun h => hne ⟨z, hz, h⟩))
    simpa using add_nonneg (hn z hz) hdz

lemma poly_unique (N : ℕ) (p q : ℝ[X]) (hpN : p.natDegree ≤ N) (hqN : q.natDegree ≤ N)
    (hp : pgood p) (hq : pgood q)
    (hpmin : ∀ r : ℝ[X], r.natDegree ≤ N → pgood r → pcost p ≤ pcost r)
    (hqmin : ∀ r : ℝ[X], r.natDegree ≤ N → pgood r → pcost q ≤ pcost r) : p = q := by
  classical
  by_contra hneq
  let D := p - q
  have hD : D ≠ 0 := sub_ne_zero.mpr hneq
  let P := C (1/2 : ℝ) * (p + q)
  have hPN : P.natDegree ≤ N := (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le hpN hqN))
  have hpq : pcost p = pcost q := le_antisymm (hpmin q hqN hq) (hqmin p hpN hp)
  have hP : pgood P := by
    intro z hz
    simp only [P, eval_mul, eval_C, eval_add]
    linarith [hp z hz, hq z hz]
  have hcostP : pcost P = pcost p := by
    unfold pcost at hpq ⊢
    simp only [P, eval_mul, eval_C, eval_add]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((val_cont p).intervalIntegrable _ _) ((val_cont q).intervalIntegrable _ _)]
    linarith
  let fac (z : ℝ) : ℝ[X] := if z = -1 then X + 1 else if z = 1 then 1 - X else if 2 ≤ D.roots.count z then (X - C z)^2 else 1
  let Q := ∏ z ∈ D.roots.toFinset, fac z
  have hfacN (z : ℝ) (hz : z ∈ D.roots.toFinset) : (fac z).natDegree ≤ D.roots.count z := by
    have hpos : 1 ≤ D.roots.count z := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hz)
    unfold fac
    split_ifs with h1 h2 h3
    · exact (natDegree_add_le _ _).trans (by simpa only [natDegree_X, natDegree_one, max_zero] using hpos)
    · exact (natDegree_sub_le _ _).trans (by simpa only [natDegree_X, natDegree_one, zero_max] using hpos)
    · simpa using h3
    · simp
  have hQN : Q.natDegree ≤ N := calc
    _ ≤ ∑ z ∈ D.roots.toFinset, (fac z).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ z ∈ D.roots.toFinset, D.roots.count z := Finset.sum_le_sum hfacN
    _ = D.roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ D.natDegree := card_roots' _
    _ ≤ N := (natDegree_sub_le _ _).trans (max_le hpN hqN)
  have hQn (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) : 0 ≤ Q.eval z := by
    simp only [Q, eval_prod]
    apply Finset.prod_nonneg
    intro y hy
    simp only [fac]
    split_ifs <;> simp <;> linarith [hz.1, hz.2, sq_nonneg (z-y)]
  have hQz (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) (he : P.eval z = ft z) : Q.eval z = 0 := by
    simp only [P, eval_mul, eval_C, eval_add] at he
    have hep : p.eval z = ft z := by linarith [hp z hz, hq z hz]
    have heq : q.eval z = ft z := by linarith [hp z hz, hq z hz]
    have hr : D.IsRoot z := by simp [IsRoot, D, hep, heq]
    have hm : z ∈ D.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hD).mpr hr)
    simp only [Q, eval_prod]
    apply Finset.prod_eq_zero hm
    by_cases h1 : z = -1
    · simp [fac, h1]
    by_cases h2 : z = 1
    · norm_num [fac, h2]
    have hzi : z ∈ Ioo (-1:ℝ) 1 := ⟨lt_of_le_of_ne hz.1 (Ne.symm h1), lt_of_le_of_ne hz.2 h2⟩
    have hdr : D.derivative.IsRoot z := by
      simp [IsRoot, D, contact_deriv p hp z hzi hep, contact_deriv q hq z hzi heq]
    have hpos : 0 < D.roots.count z := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hm)
    rw [count_roots] at hpos
    have hDn : D.derivative ≠ 0 := by
      intro hd0
      have hC := eq_C_of_derivative_eq_zero hd0
      apply hD
      rw [hC] at hr ⊢
      simpa [IsRoot] using hr
    have hdpos := (rootMultiplicity_pos hDn).2 hdr
    have heq' := derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hr
      (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hpos.ne' : (D.rootMultiplicity z : ℝ) ≠ 0))
    have htwo : 2 ≤ D.rootMultiplicity z := by omega
    simp [fac, h1, h2, htwo]
  have hQp : 0 < pcost Q := by
    apply intervalIntegral.integral_pos (by norm_num) (val_cont Q).continuousOn
    · exact fun x _ => hQn _ (cx_mem x)
    have hi : (Ioo (-1:ℝ) 1).Infinite := Ioo_infinite (by norm_num)
    obtain ⟨z, hz, hzn⟩ := hi.exists_notMem_finset D.roots.toFinset
    refine ⟨ax z, ⟨(ax_mem z).1, (ax_mem z).2.trans (by norm_num)⟩, ?_⟩
    rw [cx_ax z ⟨hz.1.le, hz.2.le⟩]
    simp only [Q, eval_prod]
    apply Finset.prod_pos
    intro y hy
    have hzy : z ≠ y := by rintro rfl; exact hzn hy
    unfold fac
    split_ifs with h1 h2 h3
    · simp; linarith [hz.1]
    · simp; linarith [hz.2]
    · simpa using sq_pos_of_ne_zero (sub_ne_zero.mpr hzy)
    · simp
  let δ := pcost Q / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨t, ht, hstep⟩ := improve (fun z => P.eval z - ft z) (fun z => δ - Q.eval z)
    (P.continuous.sub ft_cont) (continuous_const.sub Q.continuous)
    (fun z hz => sub_nonneg.mpr (hP z hz)) (fun z hz h => by rw [hQz z hz (sub_eq_zero.mp h), sub_zero]; exact hδ)
  let R := P + C t * (C δ - Q)
  have hRN : R.natDegree ≤ N := (natDegree_add_le _ _).trans (max_le hPN ((natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp [hQN]))))
  have hR : pgood R := by
    intro z hz
    have hh := hstep z hz
    simp only [R, eval_add, eval_mul, eval_sub, eval_C]
    linarith
  have hcostR : pcost R = pcost P + t * (δ - pcost Q) := by
    have hI : IntervalIntegrable (fun x => t * (δ - Q.eval (cx x))) volume 0 1 :=
      (continuous_const.mul (continuous_const.sub (val_cont Q))).intervalIntegrable _ _
    unfold pcost
    simp only [R, eval_add, eval_mul, eval_sub, eval_C]
    rw [intervalIntegral.integral_add ((val_cont P).intervalIntegrable _ _) hI,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const ((val_cont Q).intervalIntegrable _ _)]
    simp
  have hh := hpmin R hRN hR
  rw [hcostR, hcostP] at hh
  have hh' : t * (δ - pcost Q) < 0 := mul_neg_of_pos_of_neg ht (by dsimp [δ]; linarith)
  linarith

lemma poly_best {N : ℕ} {c : Vec N} (hc : Best N c) {p : ℝ[X]} (he : ∀ x, p.eval (cx x) = trig N c x) :
    pgood p ∧ ∀ r : ℝ[X], r.natDegree ≤ N → pgood r → pcost p ≤ pcost r := by
  constructor
  · apply (pgood_iff p).mpr
    intro x hx
    rw [he]
    exact hc.1 x hx
  · intro r hr hgood
    obtain ⟨b,hb⟩ := poly_to_trig N r hr
    have hbg : Good N b := fun x hx => by rw [← hb]; exact (pgood_iff r).mp hgood x hx
    unfold pcost
    simp_rw [he, hb, trigint]
    exact hc.2 b hbg
lemma best_unique (N : ℕ) (a b : Vec N) (ha : Best N a) (hb : Best N b) (hea : evn N a) (heb : evn N b) : a = b := by
  obtain ⟨p, hp, hpa⟩ := poly_of_even N a hea
  obtain ⟨q, hq, hqb⟩ := poly_of_even N b heb
  obtain ⟨hpg, hpm⟩ := poly_best ha hpa
  obtain ⟨hqg, hqm⟩ := poly_best hb hqb
  have hpq := poly_unique N p q hp hq hpg hqg hpm hqm
  let d : Vec N := fun i => a i - b i
  have hd : evn N d := by intro i hi; simp [d, hea i hi, heb i hi]
  have hz (x : ℝ) : trig N d x = 0 := by
    rw [show trig N d x = _ from trigsub N a b x, ← hpa, ← hqb, hpq, sub_self]
  have hd0 : d 0 = 0 := by rw [← trigint N d]; simp [hz]
  funext i
  have hi := bound_even N d hd (fun x _ => (hz x).symm.le) i
  rw [hd0, mul_zero] at hi
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hi (abs_nonneg _)))

abbrev Samples (N m : ℕ) := Fin (2*N+1) → Fin (4*(m+1)+1)
noncomputable def size (m : ℕ) : ℝ := (m : ℝ)+1
lemma size_pos (m : ℕ) : 0 < size m := by unfold size; positivity
lemma size_cast (m : ℕ) : size m = ((m+1 : ℕ) : ℝ) := by simp [size]
lemma size_tend : Tendsto size atTop atTop := by
  unfold size
  simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
noncomputable def cxof {N m : ℕ} (q : Samples N m) (i : Fin (2*N+1)) : ℝ := (q i).val / size m - 2
noncomputable def wt {N m : ℕ} (q : Samples N m) : ℝ := (1/2 : ℝ) ^ (q 0).val
noncomputable def kept (N m : ℕ) : Finset (Samples N m) := by
  classical
  exact Finset.univ.filter (fun q => ∀ j ∈ Finset.range (m+2), target ((j : ℝ)/size m) ≤ trig N (cxof q) ((j : ℝ)/size m))
lemma avg_def (N m : ℕ) (i : Fin (2*N+1)) : gridAverage N m i = (∑ q ∈ kept N m, wt q * cxof q i) / (∑ q ∈ kept N m, wt q) := rfl
lemma keep_iff {N m : ℕ} (q : Samples N m) : q ∈ kept N m ↔ ∀ j ≤ m+1, target ((j:ℝ)/size m) ≤ trig N (cxof q) ((j:ℝ)/size m) := by
  classical
  simp only [kept, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, Nat.lt_succ_iff]
lemma grid_mem (m j : ℕ) (hj : j ≤ m+1) : (j : ℝ)/size m ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (by positivity) (size_pos m).le, (div_le_iff₀ (size_pos m)).mpr (by rw [one_mul, size_cast]; exact_mod_cast hj)⟩
lemma nonempty_kept (N m : ℕ) : (kept N m).Nonempty := by
  let q : Samples N m := fun i => if i=0 then ⟨4*(m+1), by omega⟩ else ⟨2*(m+1), by omega⟩
  refine ⟨q, (keep_iff q).2 (fun j hj => ?_)⟩
  have he : cxof q = fun i => if i=0 then 2 else 0 := by
    funext i
    by_cases h : i=0 <;> simp only [cxof, q, h, if_true, if_false, size_cast] <;> push_cast <;>
      field_simp [show (m:ℝ)+1 ≠ 0 by positivity] <;> ring
  rw [he, trigon_const]
  exact (target_le _ (grid_mem m j hj)).trans (by norm_num)
lemma cxof_bound {N m : ℕ} (q : Samples N m) (i : Fin (2*N+1)) : |cxof q i| ≤ 2 := by
  unfold cxof
  have hq : (q i).val ≤ 4*(m+1) := Nat.le_of_lt_succ (q i).isLt
  have hq' : ((q i).val : ℝ) ≤ 4 * size m := by rw [size_cast]; exact_mod_cast hq
  have hdu := (div_le_iff₀ (size_pos m)).2 hq'
  have hdl : 0 ≤ ((q i).val : ℝ) / size m := div_nonneg (by positivity) (size_pos m).le
  exact abs_le.mpr ⟨by linarith, by linarith⟩
lemma wt_pos {N m : ℕ} (q : Samples N m) : 0 < wt q := by unfold wt; positivity
lemma total_pos {N m : ℕ} (h : (kept N m).Nonempty) : 0 < ∑ q ∈ kept N m, wt q := Finset.sum_pos (fun q _ => wt_pos q) h
lemma avg_bound (N m : ℕ) (i : Fin (2*N+1)) : |gridAverage N m i| ≤ 2 := by
  have h := total_pos (nonempty_kept N m)
  rw [avg_def, abs_le]
  constructor
  · apply (le_div_iff₀ h).mpr
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun q _ => by rw [mul_comm (-2)]; exact mul_le_mul_of_nonneg_left (abs_le.mp (cxof_bound q i)).1 (wt_pos q).le)
  · apply (div_le_iff₀ h).mpr
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun q _ => by rw [mul_comm (2:ℝ)]; exact mul_le_mul_of_nonneg_left (abs_le.mp (cxof_bound q i)).2 (wt_pos q).le)
lemma avg_feas (N m j : ℕ) (hj : j ≤ m+1) : target ((j:ℝ)/size m) ≤ trig N (gridAverage N m) ((j:ℝ)/size m) := by
  let x : ℝ := j / size m
  let W : ℝ := ∑ q ∈ kept N m, wt q
  have hform : trig N (gridAverage N m) x = (∑ q ∈ kept N m, wt q * trig N (cxof q) x) / W := by
    simp only [tr]
    calc
      _ = (∑ i : Fin (2*N+1), ∑ q ∈ kept N m, wt q * cxof q i * bas i.val x) / W := by
        simp only [avg_def, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul, W]
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum, mul_assoc]
  change target x ≤ trig N (gridAverage N m) x
  rw [hform]
  apply (le_div_iff₀ (total_pos (nonempty_kept N m))).2
  change target x * (∑ q ∈ kept N m, wt q) ≤ _
  rw [mul_comm (target x), Finset.sum_mul]
  exact Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ((keep_iff q).mp hq j hj) (wt_pos _).le
noncomputable def flip {N m : ℕ} (q : Samples N m) : Samples N m := fun i => if i.val%2=0 then q i else (q i).rev
lemma flip2 {N m : ℕ} (q : Samples N m) : flip (flip q) = q := by
  funext i
  by_cases hi : i.val%2=0 <;> simp [flip, hi]
lemma flip_cx {N m : ℕ} (q : Samples N m) (i : Fin (2*N+1)) : cxof (flip q) i = (if i.val%2=0 then 1 else -1) * cxof q i := by
  by_cases hi : i.val%2=0
  · simp [flip, cxof, hi]
  · simp only [flip, cxof, hi, if_false]
    have hh : ((q i).rev).val = 4*(m+1) - (q i).val := by simp [Fin.val_rev]
    have hle : (q i).val ≤ 4*(m+1) := Nat.le_of_lt_succ (q i).isLt
    rw [hh, Nat.cast_sub hle]
    push_cast
    change (4*size m - (q i).val)/size m - 2 = -1 * ((q i).val / size m - 2)
    field_simp [(size_pos m).ne'] <;> ring
lemma flip_wt {N m : ℕ} (q : Samples N m) : wt (flip q) = wt q := by simp [wt, flip]
lemma flip_keep {N m : ℕ} (q : Samples N m) (hq : q ∈ kept N m) : flip q ∈ kept N m := by
  refine (keep_iff (flip q)).2 (fun j hj => ?_)
  let x := (j:ℝ)/size m
  have he : ((m+1-j:ℕ):ℝ)/size m = 1-x := by
    rw [Nat.cast_sub hj, ← size_cast]
    dsimp [x]
    field_simp [(size_pos m).ne']
  have ht : trig N (cxof (flip q)) x = trig N (cxof q) (1-x) := by
    simp only [tr, flip_cx, reflect]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hh := (keep_iff q).mp hq (m+1-j) (Nat.sub_le _ _)
  rw [he, target_refl x (grid_mem m j hj)] at hh
  change target x ≤ trig N (cxof (flip q)) x
  exact ht.symm ▸ hh
lemma avg_even (N m : ℕ) : evn N (gridAverage N m) := by
  classical
  intro i hi
  have he : (∑ q ∈ kept N m, wt q * cxof (flip q) i) = ∑ q ∈ kept N m, wt q * cxof q i := by
    calc
      _ = ∑ q ∈ kept N m, wt (flip q) * cxof (flip q) i := by simp only [flip_wt]
      _ = _ := by
        apply Finset.sum_bij (fun q _ => flip q)
        · exact flip_keep
        · intro a ha b hb hab
          simpa only [flip2] using congrArg flip hab
        · intro q hq
          exact ⟨flip q, flip_keep q hq, flip2 q⟩
        · intros; rfl
  simp only [flip_cx, if_neg hi, neg_one_mul, mul_neg, Finset.sum_neg_distrib] at he
  have hz : (∑ q ∈ kept N m, wt q * cxof q i) = 0 := by linarith
  simp [avg_def, hz]

lemma floor_approx (y : ℝ) (hy : 0 ≤ y) : 0 ≤ y - (⌊y⌋₊ : ℝ) ∧ y - (⌊y⌋₊ : ℝ) < 1 := by
  exact ⟨sub_nonneg.mpr (Nat.floor_le hy), by linarith [Nat.lt_floor_add_one y]⟩
lemma floor_grid (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (m : ℕ) : ⌊x * size m⌋₊ ≤ m+1 := by
  have hh : x * size m ≤ ((m+1:ℕ):ℝ) := by rw [← size_cast]; exact mul_le_of_le_one_left (size_pos m).le hx.2
  simpa only [Nat.floor_natCast] using Nat.floor_mono hh
lemma floor_tend (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : Tendsto (fun m => (⌊x * size m⌋₊ : ℝ) / size m) atTop (𝓝 x) := by
  have hinv : Tendsto (fun m => (size m)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp size_tend
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hinv) ε hε] with m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr (size_pos m).le)] at hm
  have h := floor_approx (x * size m) (mul_nonneg hx.1 (size_pos m).le)
  have hsub : (⌊x * size m⌋₊ : ℝ)/size m - x = -((x * size m - (⌊x*size m⌋₊ : ℝ))/size m) := by field_simp [(size_pos m).ne'] <;> ring
  rw [Real.dist_eq, hsub, abs_neg, abs_of_nonneg (div_nonneg h.1 (size_pos m).le)]
  exact (div_lt_div_of_pos_right h.2 (size_pos m)).trans (by simpa [one_div] using hm)
lemma rounded {N : ℕ} (a : Vec N) (ha : ∀ i, |a i| ≤ 2) (m : ℕ) :
    ∃ q : Samples N m, ∀ i, 0 ≤ a i - cxof q i ∧ a i - cxof q i ≤ 1/size m := by
  have hfloor (i : Fin (2*N+1)) : ⌊(a i+2)*size m⌋₊ ≤ 4*(m+1) := by
    have hu : (a i+2)*size m ≤ ((4*(m+1):ℕ):ℝ) := by
      push_cast
      change (a i+2)*size m ≤ 4*size m
      exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (ha i)).2]) (size_pos m).le
    simpa only [Nat.floor_natCast] using Nat.floor_mono hu
  let q : Samples N m := fun i => ⟨⌊(a i+2)*size m⌋₊, Nat.lt_succ_of_le (hfloor i)⟩
  refine ⟨q, fun i => ?_⟩
  have hn : 0 ≤ (a i+2)*size m := mul_nonneg (by linarith [(abs_le.mp (ha i)).1]) (size_pos m).le
  have hf := floor_approx _ hn
  have he : a i - cxof q i = ((a i+2)*size m - (⌊(a i+2)*size m⌋₊:ℝ))/size m := by
    unfold cxof
    dsimp [q]
    field_simp [(size_pos m).ne'] <;> ring
  rw [he]
  exact ⟨div_nonneg hf.1 (size_pos m).le, div_le_div_of_nonneg_right hf.2.le (size_pos m).le⟩

lemma conc (N : ℕ) (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ m in atTop, ∀ q₀ ∈ kept N m,
    gridAverage N m 0 ≤ cxof q₀ 0 + 2*δ := by
  let r := (1/2 : ℝ) ^ δ
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hδ
  have hmul (m : ℕ) : 0 ≤ 4*r^(m+1) := mul_nonneg (by norm_num) (pow_nonneg hr _)
  let D := 2*N+1
  have ht : Tendsto (fun m : ℕ => 4 * (5:ℝ)^D * (size m ^ D * r^(m+1))) atTop (𝓝 0) := by
    have hh := (tendsto_pow_const_mul_const_pow_of_lt_one D hr hr').comp (tendsto_add_atTop_nat 1)
    simpa only [size_cast, Function.comp_def, mul_zero] using hh.const_mul (4 * (5:ℝ)^D)
  filter_upwards [ht.eventually_lt_const hδ] with m hm
  intro q₀ hq₀
  let W := ∑ q ∈ kept N m, wt q
  have hW : 0 < W := total_pos ⟨q₀, hq₀⟩
  have hwW : wt q₀ ≤ W := Finset.single_le_sum (fun q _ => (wt_pos q).le) hq₀
  let a := cxof q₀ 0 + δ
  have ha (q : Samples N m) : wt q * cxof q 0 ≤ wt q * a + wt q₀ * (4*r^(m+1)) := by
    by_cases h : cxof q 0 ≤ a
    · exact (mul_le_mul_of_nonneg_left h (wt_pos q).le).trans (le_add_of_nonneg_right (mul_nonneg (wt_pos q₀).le (hmul m)))
    have hq : ((q₀ 0).val:ℝ) + δ*size m ≤ (q 0).val := by
      have hh := le_of_lt (lt_of_not_ge h)
      dsimp [a, cxof] at hh
      have he : ((q₀ 0).val:ℝ)/size m + δ ≤ ((q 0).val:ℝ)/size m := by linarith
      have hb := (le_div_iff₀ (size_pos m)).mp he
      rw [add_mul, div_mul_cancel₀ _ (size_pos m).ne'] at hb
      exact hb
    have hb : wt q ≤ wt q₀ * r^(m+1) := by
      unfold wt
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2), ← Real.rpow_add (by norm_num : (0:ℝ) < 1/2), ← size_cast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hq
    have hc : cxof q 0 ≤ a + 4 := by
      dsimp [a]
      linarith [(abs_le.mp (cxof_bound q 0)).2, (abs_le.mp (cxof_bound q₀ 0)).1]
    calc
      _ ≤ wt q * (a+4) := mul_le_mul_of_nonneg_left hc (wt_pos q).le
      _ ≤ wt q * a + wt q₀ * (4*r^(m+1)) := by rw [mul_add, add_le_add_iff_left]; linarith
  have hcard : ((kept N m).card : ℝ) ≤ (5:ℝ)^D * size m ^ D := by
    have hh : (kept N m).card ≤ (Finset.univ : Finset (Samples N m)).card := Finset.card_le_card (Finset.subset_univ _)
    have hh' : ((kept N m).card : ℝ) ≤ (4*size m+1)^D := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hh
      rw [size_cast]
      exact_mod_cast hh
    refine hh'.trans ?_
    rw [← mul_pow]
    have hm' : 1 ≤ size m := by dsimp [size]; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [avg_def]
  apply (div_le_iff₀ hW).mpr
  calc
    _ ≤ ∑ q ∈ kept N m, (wt q * a + wt q₀ * (4*r^(m+1))) := Finset.sum_le_sum (fun q _ => ha q)
    _ = a*W + wt q₀ * (((kept N m).card:ℝ) * (4*r^(m+1))) := by simp [Finset.sum_add_distrib, ← Finset.sum_mul, W]; ring
    _ ≤ a*W + W * δ := by
      apply add_le_add (le_refl _)
      have hc : ((kept N m).card:ℝ) * (4*r^(m+1)) ≤ δ := by
        have hh := mul_le_mul_of_nonneg_right hcard (hmul m)
        exact hh.trans (by nlinarith only [hm])
      exact mul_le_mul hwW hc (mul_nonneg (Nat.cast_nonneg _) (hmul m)) hW.le
    _ = _ := by dsimp [a]; ring

lemma approx_trig (N : ℕ) (a b : Vec N) (e : ℝ) (h : ∀ i, |a i - b i| ≤ e) (x : ℝ) :
    |trig N a x - trig N b x| ≤ ((2*N+1:ℕ):ℝ)*e := by
  rw [← trigsub, tr]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (2*N+1), e := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (bas_abs _ _)).trans (h i)
    _ = _ := by simp [nsmul_eq_mul]
lemma avg_le_good {N : ℕ} (a : Vec N) (ha : Good N a) (hb : ∀ i, |a i| ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, gridAverage N m 0 ≤ a 0 + ε := by
  let δ := min (ε/3) 1
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ' : δ ≤ 1 := min_le_right _ _
  have hδ'' : δ ≤ ε/3 := min_le_left _ _
  let v : Vec N := fun i => a i + if i=0 then δ else 0
  have hv (i : Fin (2*N+1)) : |v i| ≤ 2 := by
    have hh := abs_le.mp (hb i)
    apply abs_le.mpr
    by_cases hi : i=0
    · subst i
      simp only [v, if_true]
      constructor <;> linarith [hh.1, hh.2]
    · simp only [v, hi, if_false]
      constructor <;> linarith [hh.1, hh.2]
  have hlim : Tendsto (fun m => ((2*N+1:ℕ):ℝ)*(1/size m)) atTop (𝓝 0) := by
    simpa only [one_div, mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp size_tend).const_mul (((2*N+1:ℕ):ℝ))
  filter_upwards [conc N δ hδ, hlim.eventually_lt_const hδ] with m hm hlimm
  obtain ⟨q,hq⟩ := rounded v hv m
  have hg : q ∈ kept N m := by
    apply (keep_iff q).2
    intro j hj
    let x := (j:ℝ)/size m
    have he := approx_trig N v (cxof q) (1/size m) (fun i => by rw [abs_of_nonneg (hq i).1]; exact (hq i).2) x
    have hshift : trig N v x = trig N a x + δ := by
      rw [show trig N v x = _ from trigadd N a (fun i => if i=0 then δ else 0) x, trigon_const]
    rw [hshift] at he
    have hh := (abs_le.mp he).2
    have hx := ha x (grid_mem m j hj)
    change target x ≤ trig N (cxof q) x
    linarith
  have hq0 := (hq 0).1
  have hh := hm q hg
  simp only [v, if_true] at hq0
  linarith
lemma avg_le_all {N : ℕ} (a : Vec N) (ha : Good N a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, gridAverage N m 0 ≤ a 0 + ε := by
  by_cases h : a 0 ≤ 1/2
  · have hs := sym_good a ha
    have hbound (i) : |sym a i| ≤ 1 := by
      have hh := bound_even N (sym a) (sym_even a) (fun x hx => (abs_nonneg _).trans (hs x hx)) i
      rw [sym0] at hh
      linarith
    simpa only [sym0] using avg_le_good (sym a) hs hbound ε hε
  · let b : Vec N := fun i => if i=0 then 1/2 else 0
    have hb : Good N b := fun x hx => by rw [show trig N b x = 1/2 from trigon_const N _ _]; exact target_le x hx
    have hbound (i) : |b i| ≤ 1 := by by_cases hi : i=0 <;> norm_num [b, hi]
    filter_upwards [avg_le_good b hb hbound ε hε] with m hm
    simp only [b, if_true] at hm
    linarith

lemma cluster (N : ℕ) (c : Vec N) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (hc : Tendsto (fun n => gridAverage N (φ n)) atTop (𝓝 c)) : Best N c ∧ evn N c := by
  have hh := tendsto_pi_nhds.mp hc
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    let y : ℕ → ℝ := fun n => (⌊x * size (φ n)⌋₊:ℝ)/size (φ n)
    have hy : Tendsto y atTop (𝓝 x) := (floor_tend x hx).comp hφ
    have hg : Tendsto (fun n => trig N (gridAverage N (φ n)) (y n)) atTop (𝓝 (trig N c x)) := by
      simp only [tr]
      exact tendsto_finsetSum _ fun i _ => (hh i).mul ((bas_cont i.val).continuousAt.tendsto.comp hy)
    rw [target_eq x hx]
    refine le_of_tendsto_of_tendsto ((hy.sub_const (1/2)).abs) hg (Eventually.of_forall (fun n => ?_))
    have hj := floor_grid x hx (φ n)
    have he := avg_feas N (φ n) _ hj
    rw [target_eq _ (grid_mem _ _ hj)] at he
    exact he
  · intro a ha
    apply le_of_forall_pos_le_add
    intro ε hε
    exact le_of_tendsto_of_tendsto (hh 0) tendsto_const_nhds (hφ.eventually (avg_le_all a ha ε hε))
  · intro i hi
    have ht : Tendsto (fun n => gridAverage N (φ n) i) atTop (𝓝 (0:ℝ)) := by
      simpa only [avg_even N (φ _) i hi] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
    exact tendsto_nhds_unique (hh i) ht

lemma subseq (N : ℕ) (φ : ℕ → ℕ) : ∃ (c : Vec N) (ψ : ℕ → ℕ), StrictMono ψ ∧
    Tendsto (fun n => gridAverage N (φ (ψ n))) atTop (𝓝 c) := by
  have hcompact : IsCompact (Icc (fun _ : Fin (2*N+1) => (-2:ℝ)) (fun _ => (2:ℝ))) := isCompact_Icc
  have hm (n : ℕ) : gridAverage N (φ n) ∈ Icc (fun _ : Fin (2*N+1) => (-2:ℝ)) (fun _ => (2:ℝ)) :=
    ⟨fun i => (abs_le.mp (avg_bound N (φ n) i)).1, fun i => (abs_le.mp (avg_bound N (φ n) i)).2⟩
  obtain ⟨c, _, ψ, hp, ht⟩ := hcompact.tendsto_subseq hm
  exact ⟨c,ψ,hp,ht⟩
end OMAWork

open OMAWork

theorem OMA.solution : type_of% @OMA.S_mo_417353.main := by
  intro N
  obtain ⟨c, ψ, hψ, hc⟩ := subseq N id
  obtain ⟨hb, he⟩ := cluster N c ψ hψ.tendsto_atTop hc
  have ht : Tendsto (gridAverage N) atTop (𝓝 c) := by
    apply tendsto_of_subseq_tendsto
    intro φ hφ
    obtain ⟨d, χ, hχ, hd⟩ := subseq N φ
    obtain ⟨hbd, hed⟩ := cluster N d (φ ∘ χ) (hφ.comp hχ.tendsto_atTop) hd
    have hdc := best_unique N d c hbd hb hed he
    exact ⟨χ, hdc ▸ hd⟩
  have hE : extremal N = trig N c := by
    unfold extremal
    congr 1
    funext i
    exact (tendsto_pi_nhds.mp ht i).liminf_eq
  rw [hE]
  refine ⟨⟨⟨c,rfl⟩,hb.1⟩, ?_⟩
  intro G hG
  obtain ⟨⟨a,rfl⟩,ha⟩ := hG
  change (∫ x in (0:ℝ)..1, trig N c x) ≤ (∫ x in (0:ℝ)..1, trig N a x)
  rw [trigint, trigint]
  exact hb.2 a ha