import OMAStatements.S_mo_259375

open scoped BigOperators Matrix ComplexConjugate
open Matrix Complex OMA.S_mo_259375

namespace OMA

noncomputable def moR {n : ℕ} (a : Fin n → ℝ) (t s : ℝ) := ∑ j, radius (a j) t s

lemma moRadSq (a t s : ℝ) : radius a t s ^ 2 = t ^ 2 + (a - s) ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma moRadNN (a t s : ℝ) : 0 ≤ radius a t s := Real.sqrt_nonneg _

lemma moRadPos (a : ℝ) {t : ℝ} (ht : 0 < t) (s : ℝ) : 0 < radius a t s := by
  unfold radius
  exact Real.sqrt_pos.2 (by positivity)

set_option maxHeartbeats 1000000 in
lemma moMin {n : ℕ} (a : Fin n → ℝ) (i j : Fin n) (hij : a i ≠ a j) :
    ∃ t s : ℝ, 0 < t ∧ ∀ u v : ℝ, 0 < u → valueFormula a t s ≤ valueFormula a u v := by
  let M := valueFormula a 1 0
  let d := |a i - a j| / 2
  have hd : 0 < d := div_pos (abs_pos.2 (sub_ne_zero.2 hij)) (by norm_num)
  have hr (u v : ℝ) (k : Fin n) : radius (a k) u v ≤ moR a u v :=
    Finset.single_le_sum (fun l _ => moRadNN (a l) u v) (Finset.mem_univ k)
  have hab (u v : ℝ) (k : Fin n) : |a k - v| ≤ radius (a k) u v := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (moRadNN _ _ _)
    rw [sq_abs, moRadSq]
    linarith only [sq_nonneg u]
  have htR (u v : ℝ) : u ≤ moR a u v := by
    have h : u ≤ radius (a i) u v := by
      apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (moRadNN _ _ _)
      rw [moRadSq]
      linarith only [sq_nonneg (a i - v)]
    exact h.trans (hr u v i)
  have hdR (u v : ℝ) : d ≤ moR a u v := by
    have h := abs_sub_le (a i) v (a j)
    rw [abs_sub_comm v (a j)] at h
    dsimp [d]
    linarith only [h, (hab u v i).trans (hr u v i), (hab u v j).trans (hr u v j)]
  have hM : 0 < M := by
    have h : 0 < moR a 1 0 := one_pos.trans_le (htR 1 0)
    change 0 < moR a 1 0 ^ 2 / (2 * 1)
    positivity
  let K := Set.Icc (d^2 / (2*M)) (2*M) ×ˢ Set.Icc (a i - 2*M) (a i + 2*M)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub (u v : ℝ) (hu : 0 < u) (h : valueFormula a u v ≤ M) : (u,v) ∈ K := by
    change moR a u v ^ 2 / (2 * u) ≤ M at h
    have hh := (div_le_iff₀ (show 0 < 2*u by positivity)).1 h
    have hlo : d^2 / (2*M) ≤ u := (div_le_iff₀ (show 0 < 2*M by positivity)).2 (by
      have := pow_le_pow_left₀ hd.le (hdR u v) 2
      nlinarith only [this,hh])
    have hhi : u ≤ 2*M := by
      have h := pow_le_pow_left₀ hu.le (htR u v) 2
      apply le_of_sub_nonpos
      apply nonpos_of_mul_nonpos_left _ hu
      nlinarith only [h,hh]
    have hv : |a i-v| ≤ 2*M := by
      have hh' : moR a u v ^ 2 ≤ (2*M)^2 := by
        nlinarith only [hh, mul_nonneg hM.le (sub_nonneg.2 hhi)]
      have hh'' : moR a u v ≤ 2*M := le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) hh'
      exact ((hab u v i).trans (hr u v i)).trans hh''
    have hv' := abs_le.1 hv
    exact ⟨⟨hlo,hhi⟩, ⟨by linarith only [hv'.2], by linarith only [hv'.1]⟩⟩
  have hpos (p : ℝ × ℝ) (hp : p ∈ K) : 0 < p.1 :=
    (show 0 < d^2 / (2*M) by positivity).trans_le hp.1.1
  have hct : ContinuousOn (fun p : ℝ × ℝ => valueFormula a p.1 p.2) K := by
    unfold valueFormula
    apply ContinuousOn.div _ _ (fun p hp => by have := hpos p hp; positivity)
    · apply Continuous.continuousOn
      apply Continuous.pow _ 2
      apply continuous_finsetSum _
      intro j hj
      unfold radius
      fun_prop
    · fun_prop
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn ⟨(1,0), hsub 1 0 one_pos le_rfl⟩ hct
  have hmin' (q : ℝ × ℝ) (hq : q ∈ K) : valueFormula a p.1 p.2 ≤ valueFormula a q.1 q.2 :=
    @hmin q hq
  have hm := hmin' (1,0) (hsub 1 0 one_pos le_rfl)
  refine ⟨p.1,p.2,hpos p hp,fun u v hu => ?_⟩
  by_cases h : valueFormula a u v ≤ M
  · exact hmin' (u,v) (hsub u v hu h)
  · exact hm.trans (le_of_not_ge h)

lemma moStation {n : ℕ} (a : Fin n → ℝ) (i : Fin n) {t s : ℝ} (ht : 0 < t)
    (hm : ∀ u v : ℝ, 0 < u → valueFormula a t s ≤ valueFormula a u v) :
    2*t*(∑ j, t / radius (a j) t s) = moR a t s ∧
    (∑ j, (s - a j) / radius (a j) t s) = 0 := by
  let M := valueFormula a t s
  have hR : 0 < moR a t s := (moRadPos (a i) ht s).trans_le
    (Finset.single_le_sum (fun j _ => moRadNN (a j) t s) (Finset.mem_univ i))
  have hdT : HasDerivAt (fun u => moR a u s) (∑ j, t / radius (a j) t s) t := by
    apply HasDerivAt.fun_sum
    intro j hj
    have h := (((hasDerivAt_id t).pow 2).add_const ((a j - s)^2)).sqrt
      (show t^2 + (a j-s)^2 ≠ 0 by positivity)
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at h
    change HasDerivAt (fun u => radius (a j) u s) (2 * t / (2 * radius (a j) t s)) t at h
    have e : 2 * t / (2 * radius (a j) t s) = t / radius (a j) t s := by field_simp
    rwa [e] at h
  have hdS : HasDerivAt (fun v => moR a t v) (∑ j, (s - a j) / radius (a j) t s) s := by
    apply HasDerivAt.fun_sum
    intro j hj
    have h := ((((hasDerivAt_id s).const_sub (a j)).pow 2).const_add (t^2)).sqrt
      (show t^2 + (a j-s)^2 ≠ 0 by positivity)
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
    change HasDerivAt (radius (a j) t) (2 * (a j - s) * (-1) / (2 * radius (a j) t s)) s at h
    have e : 2 * (a j - s) * (-1) / (2 * radius (a j) t s) = (s-a j) / radius (a j) t s := by
      field_simp
      ring
    rwa [e] at h
  have hmul : moR a t s ^ 2 = 2*t*M := by
    dsimp [M, valueFormula, moR]
    field_simp
  have hb (u v : ℝ) (hu : 0 < u) : 2*u*M ≤ moR a u v ^ 2 := by
    have h := hm u v hu
    change M ≤ moR a u v ^ 2 / (2*u) at h
    simpa only [mul_comm M] using (le_div_iff₀ (show 0 < 2*u by positivity)).1 h
  have hminT : IsLocalMin (fun u => moR a u s ^ 2 - (2*M)*u) t := by
    filter_upwards [lt_mem_nhds ht] with u hu
    nlinarith only [hmul, hb u s hu]
  have hminS : IsLocalMin (fun v => moR a t v ^ 2) s := by
    filter_upwards with v
    rw [hmul]
    exact hb t v ht
  have eT := hminT.hasDerivAt_eq_zero ((hdT.pow 2).sub ((hasDerivAt_id t).const_mul (2*M)))
  have eS := hminS.hasDerivAt_eq_zero (hdS.pow 2)
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at eT eS
  constructor
  · apply (mul_right_inj' hR.ne').1
    linear_combination t * eT - hmul
  · exact (mul_eq_zero.1 eS).resolve_left (mul_ne_zero (by norm_num) hR.ne')

lemma moSpec {n : ℕ} (ξ : Mat n) (hx : ξ ∈ skewAdjoint (Mat n)) :
    ∃ S : Mat n, ∃ a : Fin n → ℝ, S ∈ unitaryGroup (Fin n) ℂ ∧
      ξ = S * diagonal (fun j => I * (a j : ℂ)) * Sᴴ := by
  change ξᴴ = -ξ at hx
  let H := (-I) • ξ
  have hH : H.IsHermitian := by
    change ((-I) • ξ)ᴴ = (-I) • ξ
    rw [conjTranspose_smul, hx]
    simp
  let S : Mat n := hH.eigenvectorUnitary
  refine ⟨S,hH.eigenvalues,hH.eigenvectorUnitary.property,?_⟩
  have he : H = S * diagonal (fun j => (hH.eigenvalues j : ℂ)) * Sᴴ := by
    have e := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at e
    exact e
  have hb : I • H = ξ := by simp [H, smul_smul, Complex.I_mul_I]
  calc
    ξ = I • H := hb.symm
    _ = I • (S * diagonal (fun j => (hH.eigenvalues j : ℂ)) * Sᴴ) := congrArg (I • ·) he
    _ = _ := by rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]; rfl

lemma moU {n : ℕ} {A : Mat n} (h : A ∈ unitaryGroup (Fin n) ℂ) : A * Aᴴ = 1 :=
  mem_unitaryGroup_iff.1 h

lemma moU' {n : ℕ} {A : Mat n} (h : A ∈ unitaryGroup (Fin n) ℂ) : Aᴴ * A = 1 :=
  mem_unitaryGroup_iff'.1 h

lemma moUstar {n : ℕ} {A : Mat n} (h : A ∈ unitaryGroup (Fin n) ℂ) :
    Aᴴ ∈ unitaryGroup (Fin n) ℂ := by
  apply mem_unitaryGroup_iff.mpr
  change Aᴴ * Aᴴᴴ = 1
  simpa only [conjTranspose_conjTranspose] using moU' h

lemma moNC (w : ℂ) : ‖w‖ ^ 2 = normSq w := by
  exact Real.sq_sqrt (normSq_nonneg w)

lemma moScalar (z : ℂ) (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, ← moNC, hz]
  norm_num

lemma moEntry {n : ℕ} {X : Mat n} (hX : X ∈ unitaryGroup (Fin n) ℂ) (i : Fin n) :
    ‖X i i‖ ≤ 1 := by
  have h := congrArg (fun A : Mat n => (A i i).re) (moU hX)
  have h' : (∑ j, normSq (X i j)) = 1 := by
    simpa [Matrix.mul_apply, conjTranspose_apply, star_def, Complex.mul_conj, Complex.re_sum] using h
  have h'' : normSq (X i i) ≤ 1 := h' ▸
    Finset.single_le_sum (fun j _ => normSq_nonneg (X i j)) (Finset.mem_univ i)
  rw [← moNC] at h''
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) zero_le_one (by simpa using h'')

noncomputable def moF {n : ℕ} (a : Fin n → ℝ) (d : Fin n → ℂ) : ℝ :=
  -2 * (conj (∑ j, d j) * (∑ j, (a j : ℂ) * d j)).im

lemma moT {n : ℕ} (S B X : Mat n) :
    trace (S * B * Sᴴ * X) = trace (B * (Sᴴ * X * S)) := by
  rw [mul_assoc S, mul_assoc S, trace_mul_comm S]
  simp only [mul_assoc]

lemma moTW {n : ℕ} (a : Fin n → ℝ) (X : Mat n) :
    trace ((diagonal (fun j => I * (a j : ℂ)))ᴴ * X) = -I * ∑ j, (a j : ℂ) * X j j := by
  rw [diagonal_conjTranspose, Matrix.trace, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp [diagonal_mul, mul_assoc]

lemma moReduction {n : ℕ} (S G U : Mat n) (a : Fin n → ℝ)
    (hs : S ∈ unitaryGroup (Fin n) ℂ) :
    (trace ((S * diagonal (fun j => I * (a j : ℂ)) * Sᴴ)ᴴ * Q G U)).re =
      moF a (fun j => (Sᴴ * (U * Gᴴ) * S) j j) := by
  let X := U * Gᴴ
  let Y := Sᴴ * X * S
  let B : Mat n := diagonal (fun j => I * (a j : ℂ))
  have hY : trace Y = trace X := by
    dsimp [Y]
    rw [trace_mul_comm, ← mul_assoc, moU hs, one_mul]
  have hX : Xᴴ = G * Uᴴ := by simp [X]
  have hY' : Sᴴ * Xᴴ * S = Yᴴ := by simp [Y, mul_assoc]
  have hA : trace (Gᴴ * U) = trace Y := by rw [trace_mul_comm, hY]
  have hA' : trace (Uᴴ * G) = conj (trace Y) := by
    rw [trace_mul_comm, ← hX, trace_conjTranspose, hY]
    rfl
  have hB : (S * B * Sᴴ)ᴴ = S * Bᴴ * Sᴴ := by simp [mul_assoc]
  change (trace ((S * B * Sᴴ)ᴴ * Q G U)).re = moF a (fun j => Y j j)
  rw [Q, hB, hA, hA', ← hX]
  change (trace ((S * Bᴴ * Sᴴ) * (trace Y • Xᴴ - conj (trace Y) • X))).re = _
  rw [mul_sub, mul_smul_comm, mul_smul_comm, trace_sub, trace_smul, trace_smul, moT, moT, hY']
  change (trace Y * trace (Bᴴ * Yᴴ) - conj (trace Y) * trace (Bᴴ * Y)).re = _
  dsimp only [B]
  rw [moTW, moTW]
  have e : (∑ j, (a j : ℂ) * Yᴴ j j) = conj (∑ j, (a j : ℂ) * Y j j) := by
    simp [map_sum, conjTranspose_apply]
  rw [e]
  unfold moF
  change (trace Y * (-I * conj (∑ j, (a j : ℂ) * Y j j)) - conj (trace Y) *
    (-I * ∑ j, (a j : ℂ) * Y j j)).re = -2 * (conj (trace Y) * ∑ j, (a j : ℂ) * Y j j).im
  generalize trace Y = A
  generalize (∑ j, (a j : ℂ) * Y j j) = C
  simp [mul_re, mul_im, neg_re]
  ring

lemma moDiagU {n : ℕ} (d : Fin n → ℂ) (hd : ∀ j, ‖d j‖ = 1) :
    diagonal d ∈ unitaryGroup (Fin n) ℂ := by
  apply mem_unitaryGroup_iff.2
  change diagonal d * (diagonal d)ᴴ = 1
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext j
  exact moScalar _ (hd j)

lemma moDet {n : ℕ} (hn : n ≠ 0) {W : Mat n} (hW : W ∈ unitaryGroup (Fin n) ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ n * det W = 1 ∧ z • W ∈ specialUnitaryGroup (Fin n) ℂ := by
  have h : W.det * conj W.det = 1 := by
    have h' := congrArg Matrix.det (moU hW)
    simpa [det_mul, det_conjTranspose, star_def] using h'
  let z : ℂ := (conj W.det) ^ (↑n : ℂ)⁻¹
  have hz : z ^ n = conj W.det := Complex.cpow_nat_inv_pow _ hn
  have hzn : ‖z‖ = 1 := by
    have hh : ‖z‖ ^ n = 1 := by
      rw [← norm_pow, hz, Complex.norm_conj]
      have h' := congrArg Complex.re h
      rw [Complex.mul_conj, Complex.ofReal_re, ← moNC, Complex.one_re] at h'
      have hn' := norm_nonneg W.det
      nlinarith
    apply le_antisymm
    · exact le_of_pow_le_pow_left₀ hn zero_le_one (by rw [hh, one_pow])
    · exact le_of_pow_le_pow_left₀ hn (norm_nonneg z) (by rw [hh, one_pow])
  have he : z ^ n * det W = 1 := by rw [hz, mul_comm, h]
  refine ⟨z,hzn,he,mem_specialUnitaryGroup_iff.2 ⟨?_,?_⟩⟩
  · apply mem_unitaryGroup_iff.2
    change (z • W) * (z • W)ᴴ = 1
    rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, moU hW]
    change (z * conj z) • (1 : Mat n) = 1
    rw [moScalar z hzn, one_smul]
  · simpa [det_smul] using he

lemma moGap {n : ℕ} {ξ S : Mat n} {a : Fin n → ℝ} (hn : ξ ≠ 0) (ht : trace ξ = 0)
    (hs : S ∈ unitaryGroup (Fin n) ℂ) (he : ξ = S * diagonal (fun j => I * (a j : ℂ)) * Sᴴ) :
    ∃ i j : Fin n, a i ≠ a j := by
  classical
  by_contra! h
  have ha (i : Fin n) : a i = 0 := by
    have h' : trace ξ = I * ((n : ℂ) * (a i : ℂ)) := by
      rw [he, trace_mul_comm, ← mul_assoc, moU' hs, one_mul, trace_diagonal]
      simp only [h _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := i.isLt; omega)
    rw [ht] at h'
    have h'' := (mul_eq_zero.1 h'.symm).resolve_left Complex.I_ne_zero
    exact_mod_cast (mul_eq_zero.1 h'').resolve_left hn'
  apply hn
  rw [he]
  simp [ha]

noncomputable def moC (a t s : ℝ) : ℂ := (t : ℂ) + I * ((a-s : ℝ) : ℂ)

noncomputable def moD (a t s : ℝ) : ℂ := ((t : ℂ) - I * ((a-s : ℝ) : ℂ)) / (radius a t s : ℂ)

lemma moNormC (a t s : ℝ) : ‖moC a t s‖ = radius a t s := by
  apply le_antisymm <;> apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
  · exact moRadNN _ _ _
  · rw [moNC, moRadSq, normSq_apply]
    simp [moC, pow_two]
  · positivity
  · rw [moNC, moRadSq, normSq_apply]
    simp [moC, pow_two]

lemma moDconj (a t s : ℝ) : moD a t s = conj (moC a t s) / (radius a t s : ℂ) := by
  simp [moD, moC, sub_eq_add_neg]

lemma moDnorm (a : ℝ) {t s : ℝ} (ht : 0 < t) : ‖moD a t s‖ = 1 := by
  rw [moDconj, norm_div, Complex.norm_conj, moNormC, Complex.norm_real, Real.norm_of_nonneg (moRadNN _ _ _), div_self (moRadPos a ht s).ne']

lemma moCD (a : ℝ) {t s : ℝ} (ht : 0 < t) : moC a t s * moD a t s = (radius a t s : ℂ) := by
  rw [moDconj, mul_div_assoc', Complex.mul_conj, ← moNC, moNormC, Complex.ofReal_pow]
  have h : (radius a t s : ℂ) ≠ 0 := by exact_mod_cast (moRadPos a ht s).ne'
  field_simp

lemma moDre (a t s : ℝ) : (moD a t s).re = t / radius a t s := by
  simp [moD, div_ofReal_re]

lemma moDim (a t s : ℝ) : (moD a t s).im = (s-a) / radius a t s := by
  simp [moD, div_ofReal_im, neg_sub]

lemma moLin {n : ℕ} (a : Fin n → ℝ) (d : Fin n → ℂ) (t s : ℝ) :
    (∑ j, (moC (a j) t s * (conj (∑ k, d k) * d j)).re) =
      t * ‖∑ j, d j‖ ^ 2 + moF a d / 2 := by
  let A : ℂ := ∑ j, d j
  let B : ℂ := ∑ j, (a j : ℂ) * d j
  have e : (∑ j, moC (a j) t s * (conj A * d j)) = conj A * ((t : ℂ) * A + I * (B - (s : ℂ) * A)) := by
    dsimp only [A,B]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [moC, Complex.ofReal_sub]
    ring
  change (∑ j, (moC (a j) t s * (conj A * d j)).re) = t * ‖A‖ ^ 2 + moF a d / 2
  rw [← Complex.re_sum, e, moNC, normSq_apply]
  change _ = t * (A.re * A.re + A.im * A.im) + (-2 * (conj A * B).im) / 2
  simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im, conj_re, conj_im]
  ring

lemma moUpper {n : ℕ} (a : Fin n → ℝ) (d : Fin n → ℂ) {t s : ℝ} (ht : 0 < t)
    (hd : ∀ j, ‖d j‖ ≤ 1) : moF a d ≤ valueFormula a t s := by
  let A : ℂ := ∑ j, d j
  have hb (j : Fin n) : (moC (a j) t s * (conj A * d j)).re ≤ radius (a j) t s * ‖A‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, moNormC]
    exact mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_left (hd j) (norm_nonneg A)) (moRadNN _ _ _)
  have hh := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hb j)
  rw [moLin, ← Finset.sum_mul] at hh
  change t * ‖A‖ ^ 2 + moF a d / 2 ≤ moR a t s * ‖A‖ at hh
  change moF a d ≤ moR a t s ^ 2 / (2*t)
  apply (le_div_iff₀ (by positivity)).2
  have h := mul_nonneg ht.le (sub_nonneg.2 hh)
  nlinarith only [h, sq_nonneg (moR a t s - 2*t*‖A‖)]

lemma moAttain {n : ℕ} (a : Fin n → ℝ) {t s : ℝ} (ht : 0 < t)
    (hT : 2*t*(∑ j, t / radius (a j) t s) = moR a t s)
    (hS : (∑ j, (s - a j) / radius (a j) t s) = 0) :
    moF a (fun j => moD (a j) t s) = valueFormula a t s := by
  let A := ∑ j, moD (a j) t s
  have hA : 2*t*A.re = moR a t s := by simpa [A, Complex.re_sum, moDre] using hT
  have hA' : A.im = 0 := by simpa [A, Complex.im_sum, moDim] using hS
  have hN : ‖A‖ ^ 2 = A.re ^ 2 := by rw [moNC, normSq_apply, hA']; ring
  have h := moLin a (fun j => moD (a j) t s) t s
  change (∑ j, (moC (a j) t s * (conj A * moD (a j) t s)).re) = t*‖A‖^2 + _ at h
  have ee (j : Fin n) : (moC (a j) t s * (conj A * moD (a j) t s)).re = radius (a j) t s * A.re := by
    rw [← mul_left_comm, moCD (a j) ht]
    simp [mul_re, mul_comm]
  simp_rw [ee] at h
  rw [← Finset.sum_mul, hN] at h
  change moF a (fun j => moD (a j) t s) = moR a t s ^ 2 / (2*t)
  apply (eq_div_iff (by positivity)).2
  change moR a t s * A.re = t * A.re ^ 2 + _ at h
  linear_combination -4*t*h + (moR a t s - 2*t*A.re)*hA

lemma moPhaseF {n : ℕ} (a : Fin n → ℝ) (d : Fin n → ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    moF a (fun j => z * d j) = moF a d := by
  have hB : (∑ j, (a j : ℂ) * (z * d j)) = z * ∑ j, (a j : ℂ) * d j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  unfold moF
  rw [← Finset.mul_sum, hB, map_mul]
  have h (A B : ℂ) : (conj z * conj A) * (z * B) = conj A * B := by
    calc
      _ = (z * conj z) * (conj A * B) := by ring
      _ = _ := by rw [moScalar z hz, one_mul]
  rw [h]

end OMA

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_259375.main := by
  intro n ξ G hn hx ht0 hg
  obtain ⟨S,a,hs,he⟩ := moSpec ξ hx
  obtain ⟨i,j,hij⟩ := moGap hn ht0 hs he
  obtain ⟨t,s,ht,hm⟩ := moMin a i j hij
  obtain ⟨hT,hS⟩ := moStation a i ht hm
  let d : Fin n → ℂ := fun k => moD (a k) t s
  let D : Mat n := diagonal d
  let W : Mat n := S * D * Sᴴ * G
  have hG := (mem_specialUnitaryGroup_iff.1 hg).1
  have hD : D ∈ unitaryGroup (Fin n) ℂ := moDiagU d (fun k => moDnorm (a k) ht)
  have hW : W ∈ unitaryGroup (Fin n) ℂ :=
    (unitaryGroup (Fin n) ℂ).mul_mem ((unitaryGroup (Fin n) ℂ).mul_mem
      ((unitaryGroup (Fin n) ℂ).mul_mem hs hD) (moUstar hs)) hG
  have hn' : n ≠ 0 := by have := i.isLt; omega
  obtain ⟨z,hz,hzd,hzu⟩ := moDet hn' hW
  have hred (U : Mat n) : (trace (ξᴴ * Q G U)).re = moF a (fun k => (Sᴴ * (U * Gᴴ) * S) k k) := by
    rw [he, moReduction S G U a hs]
  have hWg : W * Gᴴ = S * D * Sᴴ := by
    dsimp only [W]
    rw [mul_assoc _ G, moU hG, mul_one]
  have hcan : Sᴴ * ((z • W) * Gᴴ) * S = z • D := by
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, hWg]
    congr 1
    simp only [mul_assoc, moU' hs, mul_one]
    rw [← mul_assoc, moU' hs, one_mul]
  have hEq : (trace (ξᴴ * Q G (z • W))).re = valueFormula a t s := by
    rw [hred, hcan]
    simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, D]
    rw [moPhaseF a d z hz]
    exact moAttain a ht hT hS
  refine ⟨S,a,t,s,z,hs,he,ht,hm,?_,hz,hzd,hzu,hEq⟩
  constructor
  · exact ⟨z • W,hzu,hEq⟩
  · rintro r ⟨U,hU,rfl⟩
    change (trace (ξᴴ * Q G U)).re ≤ valueFormula a t s
    rw [hred]
    apply moUpper a _ ht
    intro k
    apply moEntry _ k
    exact (unitaryGroup (Fin n) ℂ).mul_mem ((unitaryGroup (Fin n) ℂ).mul_mem (moUstar hs)
      ((unitaryGroup (Fin n) ℂ).mul_mem (mem_specialUnitaryGroup_iff.1 hU).1 (moUstar hG))) hs
