import OMAStatements.S_mo_491434

namespace OMA.S491434

open ModularForm UpperHalfPlane PowerSeries ArithmeticFunction
open scoped MatrixGroups
abbrev G := (Matrix.SpecialLinearGroup.mapGL ℝ : Matrix.SpecialLinearGroup (Fin 2) ℤ →* GL (Fin 2) ℝ).range
abbrev M (k : ℤ) := ModularForm G k
noncomputable def qs {k : ℤ} (f : M k) := qExpansion 1 (⇑f)
lemma hp : (0 : ℝ) < 1 := by norm_num

@[local simp] lemma qs_add {k : ℤ} (f g : M k) : qs (f + g) = qs f + qs g :=
  ModularForm.qExpansion_add hp one_mem_strictPeriods_SL f g
@[local simp] lemma qs_sub {k : ℤ} (f g : M k) : qs (f - g) = qs f - qs g :=
  ModularForm.qExpansion_sub hp one_mem_strictPeriods_SL f g
@[local simp] lemma qs_smul {k : ℤ} (a : ℂ) (f : M k) : qs (a • f) = a • qs f := by
  simpa only [qs, FunLike.coe_smul] using ModularForm.qExpansion_smul hp one_mem_strictPeriods_SL a f
@[local simp] lemma qs_mcast {k l : ℤ} (h : k = l) (f : M k) : qs (f.mcast h : M l) = qs f :=
  ModularForm.qExpansion_mcast h rfl f
@[local simp] lemma qs_pow {k : ℤ} (f : M k) (n : ℕ) : qs (f.pow n) = qs f ^ n :=
  ModularForm.qExpansion_pow hp one_mem_strictPeriods_SL f n
@[local simp] lemma qs_mul {k l : ℤ} (f : M k) (g : M l) : qs (f.mul g) = qs f * qs g :=
  ModularForm.qExpansion_mul hp one_mem_strictPeriods_SL f g

noncomputable def D : M 12 := (1 / 1728 : ℂ) • ((E₄.pow 3).mcast (by decide) - (E₆.pow 2).mcast (by decide))
noncomputable def U : M 24 := (D.pow 2).mcast (by decide)
noncomputable def V : M 24 := (1 / 2016 : ℂ) • (E₆.pow 4).mcast (by decide)
noncomputable def T : M 24 := (D.mul (E₆.pow 2)).mcast (by decide)
noncomputable def W : M 24 := (1 / 65 : ℂ) • ((309 : ℂ) • U + T + V)

noncomputable def A {k : ℤ} (n : ℕ) : M k →ₗ[ℂ] ℂ where
  toFun f := coeff n (qs f)
  map_add' f g := by simp
  map_smul' a f := by simp

lemma ext3 {f g : M 24} (h0 : A 0 f = A 0 g) (h1 : A 1 f = A 1 g) (h2 : A 2 f = A 2 g) : f = g := by
  apply sub_eq_zero.mp
  apply ModularForm.sturm_bound_levelOne
  have h : 3 ≤ (qs (f-g)).order := by
    apply PowerSeries.le_order
    intro n hn
    have h' : n < 3 := by exact_mod_cast hn
    change A n (f-g) = 0
    rw [map_sub]
    interval_cases n <;> simp [*]
  exact lt_of_lt_of_le (show (2 : ℕ∞) < 3 by decide) h

lemma pow_ev {k : ℤ} (f : M k) (n : ℕ) (τ : UpperHalfPlane) : f.pow n τ = f τ ^ n :=
  congrFun (ModularForm.coe_pow f n) τ
lemma mul_ev {i j : ℤ} (f : M i) (g : M j) (τ : UpperHalfPlane) : (f.mul g) τ = f τ * g τ := rfl

lemma d_eval (τ : UpperHalfPlane) : D τ = (E₄ τ ^ 3 - E₆ τ ^ 2) / 1728 := by
  simp [D, ModularForm.mcast_apply, div_eq_mul_inv, mul_comm]
  exact congrArg₂ (· - ·) (pow_ev E₄ 3 τ) (pow_ev E₆ 2 τ)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma bvalues : bernoulli 4 = -1/30 ∧ bernoulli 6 = 1/42 ∧ bernoulli 24 = -236364091 / 2730 := by
  let t (n : ℕ) : ℚ := [1, 1/2, 1/6, 0, -1/30, 0, 1/42, 0, -1/30, 0, 5/66, 0, -691/2730, 0, 7/6, 0, -3617/510, 0, 43867/798, 0, -174611/330, 0, 854513/138, 0, -236364091/2730][n]?.getD 0
  have ht : ∀ n : Fin 25, t n = 1 - ∑ k ∈ Finset.range (n : ℕ), ((n : ℕ).choose k : ℚ) / ((n : ℕ) - (k : ℚ) + 1) * t k := by
    intro n
    fin_cases n <;> norm_num [t, Finset.sum_range_succ, Nat.choose]
  have aux (n : ℕ) : n < 25 → bernoulli' n = t n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      rw [bernoulli'_def, ht ⟨n, hn⟩]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [ih k (Finset.mem_range.mp hk) (lt_trans (Finset.mem_range.mp hk) hn)]
  norm_num [bernoulli, aux 4 (by decide), aux 6 (by decide), aux 24 (by decide), t]

noncomputable def zi : ℤ⟦X⟧ →+* ℂ⟦X⟧ := PowerSeries.map (Int.castRingHom ℂ)
noncomputable def si (k : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun n => (sigma k n : ℤ)
noncomputable def ss (k : ℕ) : ℂ⟦X⟧ := zi (si k)
lemma sig (k n : ℕ) : coeff n (ss k) = (sigma k n : ℂ) := by simp [ss, si, zi, coeff_map]
noncomputable def rr : ℂ⟦X⟧ := 1 - (504 : ℂ) • ss 5
noncomputable def qq : ℂ⟦X⟧ := 1 + (240 : ℂ) • ss 3
noncomputable def dd : ℂ⟦X⟧ := (1 / 1728 : ℂ) • (qq^3 - rr^2)
noncomputable def vv : ℂ⟦X⟧ := (1 / 2016 : ℂ) • rr^4

lemma rq (n : ℕ) : coeff n rr = (if n = 0 then 1 else 0) - 504 * (sigma 5 n : ℂ) := by simp [rr, sig, coeff_one]
lemma qqc (n : ℕ) : coeff n qq = (if n = 0 then 1 else 0) + 240 * (sigma 3 n : ℂ) := by simp [qq, sig, coeff_one]
lemma qr : qs E₆ = rr := by
  ext n
  change coeff n (qExpansion 1 ⇑(ModularForm.E (show 3 ≤ 6 by decide))) = _
  rw [EisensteinSeries.E_qExpansion_coeff _ (by decide), rq]
  by_cases h : n = 0 <;> norm_num [h, bvalues.2.1]
lemma qQ : qs E₄ = qq := by
  ext n
  change coeff n (qExpansion 1 ⇑(ModularForm.E (show 3 ≤ 4 by decide))) = _
  rw [EisensteinSeries.E_qExpansion_coeff _ (by decide), qqc]
  by_cases h : n = 0 <;> norm_num [h, bvalues.1]

@[local simp] lemma qD : qs D = dd := by simp [D, dd, qr, qQ]
@[local simp] lemma qV : qs V = vv := by simp [V, vv, qr]
@[local simp] lemma qU : qs U = dd^2 := by simp [U]
@[local simp] lemma qT : qs T = dd*rr^2 := by simp [T, qr]

lemma ddvd (n : ℕ) : (12 : ℤ) ∣ 5 * (sigma 3 n : ℤ) + 7 * (sigma 5 n : ℤ) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp
  have h : ∀ x : ZMod 12, 5*x^3 + 7*x^5 = 0 := by decide
  push_cast
  simp only [sigma_apply, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun d _ => h d

noncomputable def jj : ℤ⟦X⟧ := PowerSeries.mk fun n => (5 * (sigma 3 n : ℤ) + 7 * (sigma 5 n : ℤ)) / 12

lemma jj_eq : 12 * zi jj = 5 * ss 3 + 7 * ss 5 := by
  ext n
  rw [show (12 : ℂ⟦X⟧) = C 12 from (map_ofNat C 12).symm,
    show (5 : ℂ⟦X⟧) = C 5 from (map_ofNat C 5).symm,
    show (7 : ℂ⟦X⟧) = C 7 from (map_ofNat C 7).symm]
  simp only [map_add, coeff_C_mul, sig, zi, coeff_map, jj, coeff_mk]
  change 12 * (↑((5 * (sigma 3 n : ℤ) + 7 * (sigma 5 n : ℤ)) / 12) : ℂ) = _
  have h := congrArg (fun z : ℤ => (z : ℂ)) (Int.ediv_mul_cancel (ddvd n))
  push_cast at h
  linear_combination h

lemma scale_cancel (m : ℕ) (hm : m ≠ 0) : C (1 / (m : ℂ)) * (m : ℂ⟦X⟧) = 1 := by
  rw [← map_natCast C, ← map_mul, div_mul_cancel₀ _ (by exact_mod_cast hm), map_one]

noncomputable def dz : ℤ⟦X⟧ := jj + 100 * si 3 ^ 2 - 147 * si 5 ^ 2 + 8000 * si 3 ^ 3
noncomputable def vz : ℤ⟦X⟧ := -si 5 + 756 * si 5 ^ 2 - 254016 * si 5 ^ 3 + 32006016 * si 5 ^ 4

lemma dd_eq : dd = zi dz := by
  simp only [dz, dd, qq, rr, PowerSeries.smul_eq_C_mul, map_add, map_sub, map_mul, map_pow, map_ofNat]
  change C (1 / 1728 : ℂ) * ((1 + 240 * ss 3)^3 - (1 - 504 * ss 5)^2) = _
  have h : C (1/1728 : ℂ) * 1728 = 1 := scale_cancel 1728 (by decide)
  have hj := jj_eq
  unfold ss at hj ⊢
  linear_combination -144 * C (1/1728 : ℂ) * hj + (zi jj + 100 * zi (si 3) ^ 2 - 147 * zi (si 5) ^ 2 + 8000 * zi (si 3) ^ 3) * h

lemma vv_eq : vv = C (1/2016 : ℂ) + zi vz := by
  simp only [vz, vv, rr, PowerSeries.smul_eq_C_mul, map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg]
  change C (1 / 2016 : ℂ) * (1 - 504 * ss 5)^4 = _
  have h : C (1/2016 : ℂ) * 2016 = 1 := scale_cancel 2016 (by decide)
  unfold ss
  linear_combination (-zi (si 5) + 756 * zi (si 5) ^ 2 - 254016 * zi (si 5) ^ 3 + 32006016 * zi (si 5) ^ 4) * h

lemma cm (n : ℕ) (f g : ℂ⟦X⟧) : coeff n (f*g) = ∑ k ∈ Finset.range (n+1), coeff k f * coeff (n-k) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
lemma a0 (k : ℕ) : sigma k 0 = 0 := by simp
lemma a1 (k : ℕ) : sigma k 1 = 1 := by simp [sigma_apply]
lemma a2 (k : ℕ) : sigma k 2 = 1 + 2^k := by
  have h : Nat.divisors 2 = {1, 2} := by decide
  simp [sigma_apply, h]
lemma a3 (k : ℕ) : sigma k 3 = 1 + 3^k := by
  have h : Nat.divisors 3 = {1, 3} := by decide
  simp [sigma_apply, h]
lemma a4 (k : ℕ) : sigma k 4 = 1 + 2^k + 4^k := by
  have h : Nat.divisors 4 = {1, 2, 4} := by decide
  simp [sigma_apply, h, add_assoc]
lemma a5 (k : ℕ) : sigma k 5 = 1 + 5^k := by
  have h : Nat.divisors 5 = {1, 5} := by decide
  simp [sigma_apply, h]

lemma ddc (n : ℕ) : coeff n dd = (1/1728 : ℂ) * (coeff n (qq^3) - coeff n (rr^2)) := by simp [dd]

set_option maxHeartbeats 4000000 in
lemma ddvals (n : Fin 6) : coeff (n : ℕ) dd = (![0,1,-24,252,-1472,4830] : Fin 6 → ℂ) n := by
  fin_cases n <;> norm_num [ddc, pow_succ, cm, Finset.sum_range_succ, rq, qqc,
    a0, a1, a2, a3, a4, a5, coeff_one]

lemma rrvals (n : Fin 6) : coeff (n : ℕ) rr = (![1,-504,-16632,-122976,-532728,-1575504] : Fin 6 → ℂ) n := by
  fin_cases n <;> norm_num [rq, a0, a1, a2, a3, a4, a5]

set_option maxHeartbeats 10000000 in
lemma vals (n : Fin 6) : A (n : ℕ) U = (![0,0,1,-48,1080,-15040] : Fin 6 → ℂ) n ∧
    A (n : ℕ) V = (![1/2016,-1,723,-204364,8049587,3222753810] : Fin 6 → ℂ) n ∧
    A (n : ℕ) T = (![0,1,-1032,245196,10965568,60177390] : Fin 6 → ℂ) n ∧
    A (n : ℕ) W = (![1/131040,0,0,400,297675,50435136] : Fin 6 → ℂ) n := by
  have d (m : ℕ) (h : m < 6 := by decide) : coeff m dd = _ := ddvals ⟨m,h⟩
  have r (m : ℕ) (h : m < 6 := by decide) : coeff m rr = _ := rrvals ⟨m,h⟩
  have d0 : constantCoeff dd = 0 := by simpa using ddvals 0
  have r0 : constantCoeff rr = 1 := by simpa using rrvals 0
  have e : rr^4 = (rr^2)^2 := by ring
  change coeff (n : ℕ) (qs U) = _ ∧ coeff (n : ℕ) (qs V) = _ ∧ coeff (n : ℕ) (qs T) = _ ∧ coeff (n : ℕ) (qs W) = _
  simp only [W, qs_smul, qs_add, qU, qV, qT, vv, e]
  fin_cases n <;> norm_num [pow_two, cm, Finset.sum_range_succ, d, r, d0, r0]

noncomputable def EE : M 24 := (236364091 / 131040 : ℂ) • ModularForm.E (show 3 ≤ 24 by decide)

lemma ee_coeff (n : ℕ) : A n EE = if n = 0 then 236364091 / 131040 else (sigma 23 n : ℂ) := by
  unfold EE
  rw [map_smul]
  change (236364091 / 131040 : ℂ) * coeff n (qExpansion 1 ⇑(ModularForm.E (show 3 ≤ 24 by decide))) = _
  rw [EisensteinSeries.E_qExpansion_coeff _ (by decide)]
  by_cases h : n = 0 <;> norm_num [h, bvalues.2.2] <;> ring

lemma ee_eq : EE = (236364091 : ℂ) • W + T + (8389641 : ℂ) • U := by
  have h0 := vals ⟨0, by decide⟩
  have h1 := vals ⟨1, by decide⟩
  have h2 := vals ⟨2, by decide⟩
  norm_num at h0 h1 h2
  obtain ⟨u0,v0,t0,w0⟩ := h0
  obtain ⟨u1,v1,t1,w1⟩ := h1
  obtain ⟨u2,v2,t2,w2⟩ := h2
  apply ext3 <;> simp only [map_add, map_smul, smul_eq_mul, ee_coeff] <;>
    norm_num [u0,t0,w0,u1,t1,w1,u2,t2,w2,a1,a2]

def L : Submodule ℤ (M 24) where
  carrier := {f | ∀ n : ℕ, 1 ≤ n → ∃ a : ℤ, A n f = (a : ℂ)}
  zero_mem' := by intro n hn; exact ⟨0, by simp⟩
  add_mem' := by
    intro f g hf hg n hn
    obtain ⟨a, ha⟩ := hf n hn
    obtain ⟨b, hb⟩ := hg n hn
    exact ⟨a+b, by simp [ha, hb]⟩
  smul_mem' := by
    intro c f hf n hn
    obtain ⟨a, ha⟩ := hf n hn
    exact ⟨c*a, by simp [ha, zsmul_eq_mul]⟩

lemma mem_of_series (f : M 24) (c : ℂ) (p : ℤ⟦X⟧) (h : qs f = C c + zi p) : f ∈ L := by
  intro n hn
  refine ⟨coeff n p, ?_⟩
  change coeff n (qs f) = _
  rw [h, map_add, coeff_C_of_ne_zero (by omega), zero_add]
  exact coeff_map _ _ _

lemma u_int : U ∈ L := by
  apply mem_of_series U 0 (dz^2)
  simp [dd_eq]
lemma v_int : V ∈ L := mem_of_series V _ vz (qV.trans vv_eq)
lemma t_int : T ∈ L := by
  apply mem_of_series T 0 (dz * (1 - 504 * si 5)^2)
  simp only [qT, dd_eq, rr, smul_eq_C_mul, _root_.map_zero, zero_add, map_mul, map_pow, map_sub, map_one, map_ofNat, ss]
lemma ee_int : EE ∈ L := by
  intro n hn
  refine ⟨sigma 23 n, ?_⟩
  simp [ee_coeff, show n ≠ 0 by omega]

lemma w_int : W ∈ L := by
  have s65 : (65 : ℤ) • W ∈ L := by
    have h : (65 : ℤ) • W = (309 : ℤ) • U + T + V := by
      rw [W, ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ, smul_smul]
      norm_num
    rw [h]
    exact L.add_mem (L.add_mem (L.smul_mem _ u_int) t_int) v_int
  have sN : (236364091 : ℤ) • W ∈ L := by
    have h : (236364091 : ℤ) • W = EE - T - (8389641 : ℤ) • U := by
      rw [ee_eq, ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ]
      norm_num
      abel
    rw [h]
    exact L.sub_mem (L.sub_mem ee_int t_int) (L.smul_mem _ u_int)
  have hz := L.add_mem (L.smul_mem (69091042 : ℤ) s65) (L.smul_mem (-19 : ℤ) sN)
  rwa [smul_smul, smul_smul, ← add_smul, show (69091042 : ℤ)*65 + -19*236364091 = 1 by decide, one_smul] at hz

noncomputable def mix (a b c : ℂ) : M 24 := a • U + b • V + c • W

lemma mix_surj (f : M 24) : ∃ a b c, mix a b c = f := by
  have h0 := vals ⟨0, by decide⟩
  have h1 := vals ⟨1, by decide⟩
  have h2 := vals ⟨2, by decide⟩
  norm_num at h0 h1 h2
  obtain ⟨u0,v0,t0,w0⟩ := h0
  obtain ⟨u1,v1,t1,w1⟩ := h1
  obtain ⟨u2,v2,t2,w2⟩ := h2
  let b := -A 1 f
  refine ⟨A 2 f - 723*b, b, 131040*A 0 f - 65*b, ext3 ?_ ?_ ?_⟩ <;>
    simp only [mix, map_add, map_smul, smul_eq_mul, u0,v0,w0,u1,v1,w1,u2,v2,w2,b] <;> ring

lemma mix_coeff (a b c : ℂ) :
    A 1 (mix a b c) = -b ∧ A 2 (mix a b c) = a + 723*b ∧
    A 3 (mix a b c) = -48*a - 204364*b + 400*c ∧
    A 4 (mix a b c) = 1080*a + 8049587*b + 297675*c ∧
    A 5 (mix a b c) = -15040*a + 3222753810*b + 50435136*c := by
  have h1 := vals ⟨1, by decide⟩
  have h2 := vals ⟨2, by decide⟩
  have h3 := vals ⟨3, by decide⟩
  have h4 := vals ⟨4, by decide⟩
  have h5 := vals ⟨5, by decide⟩
  norm_num at h1 h2 h3 h4 h5
  obtain ⟨u1,v1,t1,w1⟩ := h1
  obtain ⟨u2,v2,t2,w2⟩ := h2
  obtain ⟨u3,v3,t3,w3⟩ := h3
  obtain ⟨u4,v4,t4,w4⟩ := h4
  obtain ⟨u5,v5,t5,w5⟩ := h5
  simp only [mix, map_add, map_smul, smul_eq_mul, u1,v1,w1,u2,v2,w2,u3,v3,w3,u4,v4,w4,u5,v5,w5]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

lemma lattice_coords (a b c : ℂ) (h : mix a b c ∈ L) :
    ∃ x y z : ℤ, a = x ∧ b = y ∧ c = z := by
  obtain ⟨x1,h1⟩ := h 1 (by decide)
  obtain ⟨x2,h2⟩ := h 2 (by decide)
  obtain ⟨x3,h3⟩ := h 3 (by decide)
  obtain ⟨x4,h4⟩ := h 4 (by decide)
  obtain ⟨x5,h5⟩ := h 5 (by decide)
  obtain ⟨e1,e2,e3,e4,e5⟩ := mix_coeff a b c
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  rw [e5] at h5
  let y := -x1
  let x := x2 - 723*y
  have hy : b = (y : ℂ) := by simp [y, ← h1]
  have hx : a = (x : ℂ) := by unfold x; push_cast; linear_combination h2 - 723*hy
  let z3 := x3 + 48*x + 204364*y
  let z4 := x4 - 1080*x - 8049587*y
  let z5 := x5 + 15040*x - 3222753810*y
  have j3 : 400*c = (z3 : ℂ) := by unfold z3; push_cast; linear_combination h3 + 48*hx + 204364*hy
  have j4 : 297675*c = (z4 : ℂ) := by unfold z4; push_cast; linear_combination h4 - 1080*hx - 8049587*hy
  have j5 : 50435136*c = (z5 : ℂ) := by unfold z5; push_cast; linear_combination h5 + 15040*hx - 3222753810*hy
  refine ⟨x,y,18156649*(3721*z3-5*z4)-9*z5,hx,hy,?_⟩
  push_cast
  linear_combination 18156649*(3721*j3-5*j4)-9*j5

noncomputable def comb : (Fin 3 → ℤ) →ₗ[ℤ] L where
  toFun x := x 0 • (⟨U,u_int⟩ : L) + x 1 • (⟨V,v_int⟩ : L) + x 2 • (⟨W,w_int⟩ : L)
  map_add' x y := by simp [add_smul]; abel
  map_smul' s x := by simp [smul_add, mul_smul]

lemma comb_val (x : Fin 3 → ℤ) : (comb x : M 24) = mix (x 0) (x 1) (x 2) := by
  simp [comb, mix, Int.cast_smul_eq_zsmul]

lemma comb_bij : Function.Bijective comb := by
  constructor
  · intro x y h
    have hh := congrArg Subtype.val h
    change (comb x : M 24) = (comb y : M 24) at hh
    rw [comb_val, comb_val] at hh
    obtain ⟨e1,e2,e3,_,_⟩ := mix_coeff (x 0) (x 1) (x 2)
    obtain ⟨f1,f2,f3,_,_⟩ := mix_coeff (y 0) (y 1) (y 2)
    rw [hh, f1] at e1
    rw [hh, f2] at e2
    rw [hh, f3] at e3
    have h1 : (x 1 : ℂ) = (y 1 : ℂ) := by linear_combination e1
    have h0 : (x 0 : ℂ) = (y 0 : ℂ) := by linear_combination -e2 - 723*h1
    have h2 : (x 2 : ℂ) = (y 2 : ℂ) := by linear_combination (-e3 + 48*h0 + 204364*h1)/400
    funext i
    fin_cases i
    · exact_mod_cast h0
    · exact_mod_cast h1
    · exact_mod_cast h2
  · intro f
    obtain ⟨a,b,c,h⟩ := mix_surj f.val
    obtain ⟨x,y,z,hx,hy,hz⟩ := lattice_coords a b c (by rw [h]; exact f.property)
    refine ⟨![x,y,z], Subtype.ext ?_⟩
    rw [comb_val]
    change mix (x : ℂ) (y : ℂ) (z : ℂ) = f.val
    rwa [hx,hy,hz] at h

noncomputable def bas : Module.Basis (Fin 3) ℤ L :=
  (Pi.basisFun ℤ (Fin 3)).map (LinearEquiv.ofBijective comb comb_bij)

lemma bas_ev (j : Fin 3) : bas j = comb (Pi.single j 1) := by
  simp [bas, Pi.basisFun_apply, LinearEquiv.ofBijective_apply]

lemma bas_vals : ((bas 0 : L) : M 24) = U ∧ ((bas 1 : L) : M 24) = V ∧ ((bas 2 : L) : M 24) = W := by
  simp [bas_ev, comb]

lemma form_vals (τ : UpperHalfPlane) :
    U τ = ((E₄ τ ^ 3 - E₆ τ ^ 2) / 1728)^2 ∧ V τ = E₆ τ ^ 4 / 2016 ∧
    W τ = (309 * ((E₄ τ ^ 3 - E₆ τ ^ 2) / 1728)^2 + ((E₄ τ ^ 3 - E₆ τ ^ 2) / 1728) * E₆ τ ^ 2 + E₆ τ ^ 4 / 2016) / 65 := by
  have hu : U τ = D τ ^ 2 := (ModularForm.mcast_apply _ _ _ _).trans (pow_ev D 2 τ)
  have hv : V τ = E₆ τ ^ 4 / 2016 := by
    simp [V, ModularForm.mcast_apply, div_eq_mul_inv, mul_comm]
    exact pow_ev E₆ 4 τ
  have ht : T τ = D τ * E₆ τ ^ 2 := by
    simp [T, ModularForm.mcast_apply]
    exact (mul_ev D (E₆.pow 2) τ).trans (congrArg (fun x => D τ * x) (pow_ev E₆ 2 τ))
  refine ⟨hu.trans (by rw [d_eval]), hv, ?_⟩
  simp [W, hu, hv, ht, d_eval, div_eq_mul_inv, mul_comm]
  ring

end OMA.S491434

theorem OMA.solution : type_of% @OMA.S_mo_491434.main := by
  open OMA.S491434 in
  refine ⟨L, fun f => Iff.rfl, bas, ?_⟩
  intro τ
  obtain ⟨h0,h1,h2⟩ := OMA.S491434.bas_vals
  rw [h0,h1,h2]
  exact OMA.S491434.form_vals τ