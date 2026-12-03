import OMAStatements.S_mo_307820

open Polynomial

namespace OMA

lemma series_basis (s : Finset ℂ) (w r : ℂ) (n : ℕ) (hw : w ∈ s)
    (h1 : w ≠ 1) (hg : Lagrange.nodal s id = X ^ n + C r) :
    (n : ℂ) * (Lagrange.basis s id w).eval 1 -
      (1 + r) * (Lagrange.basis s id w).derivative.eval 1 =
      (1 + r)^2 * Lagrange.nodalWeight s id w / (w - 1)^2 := by
  classical
  let B := Lagrange.basis s id w
  let k := Lagrange.nodalWeight s id w
  let G : Polynomial ℂ := X ^ n + C r
  have he : Lagrange.nodal (s.erase w) id * (X - C w) = G := by
    change _ = X ^ n + C r
    rw [← hg]
    exact Finset.prod_erase_mul _ _ hw
  have hp : B * (X - C w) = C k * G := by
    dsimp [B, k]
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hw,
      ← Lagrange.nodal_erase_eq_nodal_div hw, mul_assoc, he]
  have hv : B.eval 1 * (1 - w) = k * (1 + r) := by
    simpa [G] using congrArg (Polynomial.eval 1) hp
  have hd : B.derivative.eval 1 * (1 - w) + B.eval 1 = k * (n : ℂ) := by
    simpa [G, derivative_mul, derivative_X_pow] using
      congrArg (fun p : Polynomial ℂ => p.derivative.eval 1) hp
  change (n : ℂ) * B.eval 1 - (1 + r) * B.derivative.eval 1 = (1 + r)^2 * k / (w - 1)^2
  apply (eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr h1))).2
  linear_combination ((n : ℂ) * (1 - w) + (1 + r)) * hv - (1 + r) * (1 - w) * hd

lemma series_interp (n : ℕ) (r : ℂ) (hn : 0 < n) (hr : r ≠ 0) (hc : 1 + r ≠ 0)
    (p : Polynomial ℂ) (hp : p.natDegree ≤ n) :
    (1 + r)^2 * (((X ^ n + C r : Polynomial ℂ).roots).map
        (fun w => p.eval w * (w / (w - 1)^2))).sum =
      (-(n : ℂ) * r) * ((n : ℂ) * p.eval 1 - (1 + r) * p.derivative.eval 1) := by
  classical
  let G : Polynomial ℂ := X ^ n + C r
  let s := G.roots.toFinset
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hm : G.Monic := by simpa [G, sub_eq_add_neg] using
    (monic_X_pow_sub_C (R := ℂ) (n := n) (-r) (Nat.ne_of_gt hn))
  have hG : G.natDegree = n := by
    simpa [G, sub_eq_add_neg] using (natDegree_X_pow_sub_C (R := ℂ) (n := n) (c := -r) (Nat.ne_of_gt hn))
  have hsep : G.Separable := by
    simpa [G, sub_eq_add_neg] using
      (X_pow_sub_C_separable_iff hn (neg_ne_zero.mpr hr)).2 hnC
  have hcard : G.roots.card = n := (IsAlgClosed.splits G).natDegree_eq_card_roots.symm.trans hG
  have hs : s.val = G.roots := by
    change G.roots.toFinset.val = G.roots
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hsep)]
  have hsc : s.card = n := by rw [← Finset.card_val, hs, hcard]
  have hnod : Lagrange.nodal s id = G := by
    change (s.val.map (fun a => X - C a)).prod = G
    rw [hs]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (hcard.trans hG.symm)
  have hroot : ∀ w ∈ s, G.eval w = 0 := by
    intro w hw
    exact isRoot_of_mem_roots (Multiset.mem_toFinset.mp hw)
  let R := p - C (p.coeff n) * G
  have hR : R.degree < (n : WithBot ℕ) := by
    apply (degree_lt_iff_coeff_zero _ _).2
    intro m hnm
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · simp [R, G, coeff_C_mul, coeff_X_pow, coeff_C, Nat.ne_of_gt hn]
    · have hz : p.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (hp.trans_lt hlt)
      simp [R, G, coeff_C_mul, coeff_X_pow, coeff_C, hz, Nat.ne_of_gt (hn.trans hlt), ne_of_gt hlt]
  have hI : R = ∑ w ∈ s, C (p.eval w) * Lagrange.basis s id w := by
    rw [← Lagrange.interpolate_apply]
    apply Lagrange.eq_interpolate_of_eval_eq _ Function.injective_id.injOn
    · rwa [hsc]
    · intro w hw
      change R.eval w = p.eval w
      simp [R, hroot w hw]
  have hcancel : (n : ℂ) * R.eval 1 - (1 + r) * R.derivative.eval 1 =
      (n : ℂ) * p.eval 1 - (1 + r) * p.derivative.eval 1 := by
    simp [R, G, derivative_sub, derivative_mul, derivative_X_pow]
    ring
  rw [← hcancel, hI]
  change (1 + r)^2 * (G.roots.map _).sum = _
  rw [← hs]
  change (1 + r)^2 * (∑ w ∈ s, p.eval w * (w / (w - 1)^2)) = _
  simp only [eval_finsetSum, derivative_sum, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w hw
  have hwP : w ^ n + r = 0 := by simpa [G] using hroot w hw
  have hw1 : w ≠ 1 := by rintro rfl; exact hc (by simpa using hwP)
  have hweight : (-(n : ℂ) * r) * Lagrange.nodalWeight s id w = w := by
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hw, hnod]
    simp only [G, id_eq, derivative_add, derivative_C, add_zero, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X]
    have hw0 : w ≠ 0 := by rintro rfl; exact hr (by simpa [zero_pow (Nat.ne_of_gt hn)] using hwP)
    have ht : w ^ (n - 1) * w = w ^ n := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [← div_eq_mul_inv]
    apply (div_eq_iff (mul_ne_zero hnC (pow_ne_zero _ hw0))).2
    linear_combination -(n : ℂ) * hwP - (n : ℂ) * ht
  have hB := series_basis s w r n hw hw1 hnod
  calc
    _ = p.eval w * (((1 + r)^2 * ((-(n : ℂ) * r) * Lagrange.nodalWeight s id w)) / (w - 1)^2) := by rw [hweight]; ring
    _ = _ := by rw [show (1 + r)^2 * ((-(n : ℂ) * r) * Lagrange.nodalWeight s id w) / (w - 1)^2 =
      (-(n : ℂ) * r) * ((1 + r)^2 * Lagrange.nodalWeight s id w / (w - 1)^2) by ring, ← hB]; ring

lemma series_real (n : ℕ) (r : ℝ) (hr : 0 ≤ r) (P : Polynomial ℂ) (hp : P.natDegree ≤ n) (z : ℂ) :
    (((X ^ n + C (r : ℂ) : Polynomial ℂ).roots).map
        (fun w => P.eval (z * w) * (w / (w - 1)^2))).sum.re =
      (-(n : ℝ) * r) * ((C (n : ℂ) * P - C (1 + (r : ℂ)) * X * P.derivative).eval z).re / (1 + r)^2 := by
  have ha : 0 < 1 + r := by linarith
  have hA : (1 + (r : ℂ))^2 = (((1 + r)^2 : ℝ) : ℂ) := by push_cast; rfl
  have hB : -(n : ℂ) * (r : ℂ) = (((-(n : ℝ) * r) : ℝ) : ℂ) := by push_cast; rfl
  by_cases hn : n = 0
  · subst n
    have h : (X ^ 0 + C (r : ℂ) : Polynomial ℂ) = C (1 + (r : ℂ)) := by simp
    have h0 : (X ^ 0 + C (r : ℂ) : Polynomial ℂ).roots = 0 :=
      (congrArg Polynomial.roots h).trans (roots_C _)
    rw [h0]
    simp
  by_cases hz : r = 0
  · subst r
    simp only [Complex.ofReal_zero, map_zero, add_zero, mul_zero, zero_mul, zero_div]
    rw [roots_X_pow, Multiset.nsmul_singleton]
    simp
  let D := P.comp (C z * X)
  have hD : D.natDegree ≤ n := calc
    _ ≤ P.natDegree * (C z * X).natDegree := natDegree_comp_le
    _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ (by simpa using natDegree_C_mul_le z X)
    _ ≤ n := by simpa using hp
  have hne : 1 + (r : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h := series_interp n (r : ℂ) (Nat.pos_of_ne_zero hn) (by exact_mod_cast hz) hne D hD
  have hD' (w : ℂ) : D.eval w = P.eval (z * w) := by simp [D, eval_comp]
  have hder : D.derivative.eval 1 = z * P.derivative.eval z := by
    simp [D, derivative_comp, eval_comp]
  simp only [hD', mul_one, hder, hA, hB] at h
  have hre := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  apply (eq_div_iff (pow_ne_zero 2 ha.ne')).2
  rw [mul_comm]
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  rw [show (1 + (r : ℂ)) * z * P.derivative.eval z = (1 + (r : ℂ)) * (z * P.derivative.eval z) by ring]
  exact hre

lemma circle_stationary (Q : Polynomial ℂ) (u : ℂ) (hu : ‖u‖ = 1)
    (hmax : ∀ z : ℂ, ‖z‖ = 1 → (Q.eval z).re ≤ (Q.eval u).re) :
    (u * Q.derivative.eval u).im = 0 := by
  let g : ℂ → ℂ := fun t => u * Complex.exp (t * Complex.I)
  have h0 : g 0 = u := by simp [g]
  have hg : HasDerivAt g (u * Complex.I) 0 := by
    have hd := ((Complex.hasDerivAt_exp (0 * Complex.I)).comp 0
      ((hasDerivAt_id (0 : ℂ)).mul_const Complex.I)).const_mul u
    simpa [g, Function.comp_def] using hd
  have hq := (Q.hasDerivAt (g 0)).comp 0 hg
  have hr := hq.comp_ofReal
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hr
  have hm : IsLocalMax (fun t : ℝ => (Q.eval (g (t : ℂ))).re) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have he : ‖g (t : ℂ)‖ = 1 := by simp [g, hu, Complex.norm_exp_ofReal_mul_I]
    simpa only [Complex.ofReal_zero, h0] using hmax _ he
  have hz := hm.hasDerivAt_eq_zero hh
  change (Q.derivative.eval (g 0) * (u * Complex.I)).re = 0 at hz
  rw [h0, show Q.derivative.eval u * (u * Complex.I) = (u * Q.derivative.eval u) * Complex.I by ring,
    Complex.mul_I_re, neg_eq_zero] at hz
  exact hz

lemma circle_max (Q : Polynomial ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧
    (Q.eval u).re = sSup {x : ℝ | ∃ z : ℂ, ‖z‖ = 1 ∧
      (z * Q.derivative.eval z).im = 0 ∧ x = (Q.eval z).re} ∧
    ∀ z : ℂ, ‖z‖ = 1 → (Q.eval z).re ≤ (Q.eval u).re := by
  let S := Metric.sphere (0 : ℂ) 1
  have hs : S.Nonempty := ⟨1, by simp [S]⟩
  have hc : Continuous (fun z : ℂ => (Q.eval z).re) :=
    Complex.continuous_re.comp Q.continuous
  obtain ⟨u, hu, hu'⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn hs hc.continuousOn
  have hn : ‖u‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hu
  have hm : ∀ z : ℂ, ‖z‖ = 1 → (Q.eval z).re ≤ (Q.eval u).re := by
    intro z hz
    exact hu' (show z ∈ S by simpa [S, Metric.mem_sphere, dist_zero_right] using hz)
  refine ⟨u, hn, ?_, hm⟩
  symm
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨u, hn, circle_stationary Q u hn hm, rfl⟩
  · rintro _ ⟨z, hz, _, rfl⟩
    exact hm z hz

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_307820.main := by
  intro n P hP _ r W Q M
  have hnd : P.natDegree ≤ n := (natDegree_eq_of_degree_eq_some hP).le
  obtain ⟨u, hu, huM, hum⟩ := OMA.circle_max Q
  have hM : (Q.eval u).re = M := huM
  have hsum (z : ℂ) : (W.map (fun w => P.eval (z * w) * (w / (w - 1) ^ 2))).sum.re =
      (-(n : ℝ) * r) * (Q.eval z).re / (1 + r)^2 :=
    OMA.series_real n r (norm_nonneg _) P hnd z
  constructor
  · intro z hz
    rw [hsum, ← hM]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left (hum z hz)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (norm_nonneg _))
  · intro L hL
    have hh := hL u hu
    rwa [hsum, hM] at hh
