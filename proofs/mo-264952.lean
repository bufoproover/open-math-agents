import OMAStatements.S_mo_264952

namespace Src.S_mo_264952

/-- The claim asked about: an internal absolute value on a field `F` with values in a proper
ordered subring `E` forces `F = E(i)` with `i^2 = -1` and `|a + b i|^2 = a^2 + b^2`. -/
def Claim : Prop :=
    ∀ (F : Type) [Field F] (E : Subring F) [LinearOrder E] [IsOrderedRing E] (abs : F → E),
      E ≠ ⊤ →
      (∀ x : E, 0 ≤ x → abs (x : F) = x) →
      (∀ z : F, 0 ≤ abs z) →
      (∀ y z : F, abs (y * z) = abs y * abs z) →
      (∀ y z : F, abs (y + z) ≤ abs y + abs z) →
      ∃ i : F, i ^ 2 = -1 ∧
        ∀ z : F, ∃ a b : E, z = (a : F) + (b : F) * i ∧ ((abs z : E) : F) ^ 2 = (a : F) ^ 2 + (b : F) ^ 2

end Src.S_mo_264952

open ArchimedeanClass
open scoped Filter

namespace Task

noncomputable section

theorem exists_sqrt (x : ℝ*) (hx : 0 ≤ x) : ∃ y : ℝ*, 0 ≤ y ∧ y ^ 2 = x := by
  induction x using Filter.Germ.inductionOn with
  | h f =>
    have hf : ∀ᶠ n in Filter.hyperfilter ℕ, 0 ≤ f n := hx
    exact ⟨Filter.Germ.ofFun (fun n => Real.sqrt (f n)), hf.mono fun n hn => Real.sqrt_nonneg _,
      Filter.Germ.coe_eq.2 <| hf.mono fun n hn => Real.sq_sqrt hn⟩

noncomputable def hsqrt (x : ℝ*) : ℝ* := if h : 0 ≤ x then Classical.choose (exists_sqrt x h) else 0

theorem hsqrt_nonneg (x : ℝ*) : 0 ≤ hsqrt x := by
  unfold hsqrt
  split_ifs with h
  · exact (Classical.choose_spec (exists_sqrt x h)).1
  · exact le_refl 0

theorem hsqrt_sq (x : ℝ*) (hx : 0 ≤ x) : hsqrt x ^ 2 = x := by
  unfold hsqrt
  rw [dif_pos hx]
  exact (Classical.choose_spec (exists_sqrt x hx)).2

theorem hsqrt_mul (x y : ℝ*) (hx : 0 ≤ x) (hy : 0 ≤ y) : hsqrt (x * y) = hsqrt x * hsqrt y := by
  apply (sq_eq_sq₀ (hsqrt_nonneg _) (mul_nonneg (hsqrt_nonneg _) (hsqrt_nonneg _))).1
  rw [hsqrt_sq _ (mul_nonneg hx hy), mul_pow, hsqrt_sq _ hx, hsqrt_sq _ hy]

theorem hsqrt_sq_self (x : ℝ*) (hx : 0 ≤ x) : hsqrt (x ^ 2) = x := by
  apply (sq_eq_sq₀ (hsqrt_nonneg _) hx).1
  rw [hsqrt_sq _ (sq_nonneg x)]

instance : Fact (∀ r : ℝ*, r ^ 2 ≠ -1 + 0 * r) := by
  refine ⟨fun r h => ?_⟩
  have hnn : 0 ≤ r ^ 2 := sq_nonneg r
  rw [h] at hnn
  have : (0:ℝ*) < 1 := zero_lt_one
  linarith

noncomputable abbrev QC := QuadraticAlgebra ℝ* (-1) 0

noncomputable def E0 : Subring QC := (algebraMap ℝ* QC).range
noncomputable def eEquiv : ℝ* ≃+* E0 :=
  RingEquiv.ofBijective (algebraMap ℝ* QC).rangeRestrict
    ⟨fun x y h => QuadraticAlgebra.algebraMap_injective (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

noncomputable instance : LinearOrder E0 := LinearOrder.lift' eEquiv.symm eEquiv.symm.injective
noncomputable instance : IsOrderedRing E0 := by
  apply Function.Injective.isOrderedRing eEquiv.symm
  · exact eEquiv.symm.map_zero
  · exact eEquiv.symm.map_one
  · exact eEquiv.symm.map_add
  · exact eEquiv.symm.map_mul
  · intro x y; exact Iff.rfl

noncomputable def m (z : QC) : ℝ* := hsqrt (QuadraticAlgebra.norm z)

theorem qcNorm_nonneg (z : QC) : 0 ≤ QuadraticAlgebra.norm z := by
  rw [show QuadraticAlgebra.norm z = z.re ^ 2 + z.im ^ 2 by simp [QuadraticAlgebra.norm_def, pow_two]]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem m_mul (y z : QC) : m (y * z) = m y * m z := by
  unfold m
  rw [map_mul]
  exact hsqrt_mul _ _ (qcNorm_nonneg y) (qcNorm_nonneg z)

theorem hsqrt_zero : hsqrt (0:ℝ*) = 0 := by
  apply (sq_eq_sq₀ (hsqrt_nonneg 0) le_rfl).1
  simpa using hsqrt_sq (0:ℝ*) le_rfl

theorem m_zero : m 0 = 0 := by
  simp [m, QuadraticAlgebra.norm_zero, hsqrt_zero]

theorem m_one : m 1 = 1 := by
  unfold m
  rw [map_one]
  simpa using hsqrt_sq_self (1:ℝ*) zero_le_one

theorem m_inv (z : QC) : m z⁻¹ = (m z)⁻¹ := by
  by_cases hz : z = 0
  · simp [hz, m_zero]
  · have h : m z⁻¹ * m z = 1 := by
      rw [← m_mul, inv_mul_cancel₀ hz, m_one]
    exact eq_inv_of_mul_eq_one_left h

theorem m_nonneg (z : QC) : 0 ≤ m z := hsqrt_nonneg _

theorem m_sq (z : QC) : m z ^ 2 = QuadraticAlgebra.norm z := hsqrt_sq _ (qcNorm_nonneg z)

theorem m_eq_zero (z : QC) : m z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hn : QuadraticAlgebra.norm z = 0 := by rw [← m_sq, h, zero_pow (by norm_num)]
    have hadd : z.re ^ 2 + z.im ^ 2 = 0 := by
      simpa [show QuadraticAlgebra.norm z = z.re ^ 2 + z.im ^ 2 by simp [QuadraticAlgebra.norm_def, pow_two]] using hn
    have hre : z.re ^ 2 = 0 := (add_eq_zero_iff_of_nonneg (sq_nonneg z.re) (sq_nonneg z.im)).1 hadd |>.1
    have him : z.im ^ 2 = 0 := (add_eq_zero_iff_of_nonneg (sq_nonneg z.re) (sq_nonneg z.im)).1 hadd |>.2
    ext <;> simp [sq_eq_zero_iff.1 hre, sq_eq_zero_iff.1 him]
  · intro h; simp [h, m_zero]

noncomputable def U : Subgroup QCˣ where
  carrier := {x | m (x : QC) = 1}
  one_mem' := m_one
  mul_mem' {x y} hx hy := by
    show m ((x * y : QCˣ) : QC) = 1
    rw [Units.val_mul, m_mul, hx, hy, mul_one]
  inv_mem' {x} hx := by
    show m ((x⁻¹ : QCˣ) : QC) = 1
    rw [Units.val_inv_eq_inv_val, m_inv, hx, inv_one]

open ArchimedeanClass in
theorem finite_of_abs_le_one (a : ℝ*) (ha : |a| ≤ 1) : 0 ≤ mk a := by
  rw [← mk_one]
  exact mk_le_mk.2 ⟨1, by simpa using ha⟩

theorem U_norm_eq_one (u : U) : QuadraticAlgebra.norm ((u : QCˣ) : QC) = 1 := by
  have h := m_sq ((u : QCˣ) : QC)
  have hu := u.2
  change m ((u : QCˣ) : QC) = 1 at hu
  rw [hu, one_pow] at h
  exact h.symm

theorem U_re_im_abs_le_one (u : U) :
    |((u : QCˣ) : QC).re| ≤ 1 ∧ |((u : QCˣ) : QC).im| ≤ 1 := by
  have hn := U_norm_eq_one u
  have hadd : ((u : QCˣ) : QC).re ^ 2 + ((u : QCˣ) : QC).im ^ 2 = (1:ℝ*) ^ 2 := by
    simpa [QuadraticAlgebra.norm_def, pow_two] using hn
  constructor
  · exact abs_le_of_sq_le_sq (by
      calc ((u : QCˣ) : QC).re ^ 2 ≤ ((u : QCˣ) : QC).re ^ 2 + ((u : QCˣ) : QC).im ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ = 1 ^ 2 := hadd) zero_le_one
  · exact abs_le_of_sq_le_sq (by
      calc ((u : QCˣ) : QC).im ^ 2 ≤ ((u : QCˣ) : QC).re ^ 2 + ((u : QCˣ) : QC).im ^ 2 :=
        le_add_of_nonneg_left (sq_nonneg _)
      _ = 1 ^ 2 := hadd) zero_le_one

theorem U_re_im_finite (u : U) :
    0 ≤ ArchimedeanClass.mk ((u : QCˣ) : QC).re ∧ 0 ≤ ArchimedeanClass.mk ((u : QCˣ) : QC).im :=
  ⟨finite_of_abs_le_one _ (U_re_im_abs_le_one u).1, finite_of_abs_le_one _ (U_re_im_abs_le_one u).2⟩

noncomputable def stdQC (z : QC) : ℂ := ⟨stdPart z.re, stdPart z.im⟩

open ArchimedeanClass in
theorem finite_mul {x y : ℝ*} (hx : 0 ≤ mk x) (hy : 0 ≤ mk y) : 0 ≤ mk (x * y) := by
  rw [mk_mul]; exact add_nonneg hx hy

open ArchimedeanClass in
theorem finite_add {x y : ℝ*} (hx : 0 ≤ mk x) (hy : 0 ≤ mk y) : 0 ≤ mk (x + y) :=
  le_trans (le_min hx hy) (min_le_mk_add x y)

open ArchimedeanClass in
theorem finite_neg {x : ℝ*} (hx : 0 ≤ mk x) : 0 ≤ mk (-x) := by rwa [mk_neg]

open ArchimedeanClass in
theorem finite_sub {x y : ℝ*} (hx : 0 ≤ mk x) (hy : 0 ≤ mk y) : 0 ≤ mk (x - y) :=
by
  rw [sub_eq_add_neg]
  exact finite_add hx (finite_neg hy)

set_option maxHeartbeats 1000000 in
theorem stdQC_mul (u v : U) :
    stdQC (((u * v : U) : QCˣ) : QC) = stdQC ((u : QCˣ) : QC) * stdQC ((v : QCˣ) : QC) := by
  have hu := U_re_im_finite u
  have hv := U_re_im_finite v
  have hcoe : (((u * v : U) : QCˣ) : QC) = ((u : QCˣ) : QC) * ((v : QCˣ) : QC) := rfl
  rw [hcoe]
  have hre : (((u : QCˣ) : QC) * ((v : QCˣ) : QC)).re = ((u : QCˣ) : QC).re * ((v : QCˣ) : QC).re - ((u : QCˣ) : QC).im * ((v : QCˣ) : QC).im := by
    simp [QuadraticAlgebra.re_mul]; ring
  have him : (((u : QCˣ) : QC) * ((v : QCˣ) : QC)).im = ((u : QCˣ) : QC).re * ((v : QCˣ) : QC).im + ((u : QCˣ) : QC).im * ((v : QCˣ) : QC).re := by
    simp [QuadraticAlgebra.im_mul]
  apply Complex.ext
  · change stdPart (((u : QCˣ) : QC) * ((v : QCˣ) : QC)).re = _
    rw [hre, stdPart_sub (finite_mul hu.1 hv.1) (finite_mul hu.2 hv.2),
      stdPart_mul hu.1 hv.1, stdPart_mul hu.2 hv.2]
    simp [stdQC, Complex.mul_re]
  · change stdPart (((u : QCˣ) : QC) * ((v : QCˣ) : QC)).im = _
    rw [him, stdPart_add (finite_mul hu.1 hv.2) (finite_mul hu.2 hv.1),
      stdPart_mul hu.1 hv.2, stdPart_mul hu.2 hv.1]
    simp [stdQC, Complex.mul_im]

theorem stdQC_one : stdQC (1 : QC) = 1 := by
  apply Complex.ext <;> simp [stdQC, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem stdQC_normSq (u : U) : Complex.normSq (stdQC ((u : QCˣ) : QC)) = 1 := by
  have hn := U_norm_eq_one u
  have hfin := U_re_im_finite u
  have hadd : QuadraticAlgebra.norm ((u : QCˣ) : QC) = ((u : QCˣ) : QC).re ^ 2 + ((u : QCˣ) : QC).im ^ 2 := by
    simp [QuadraticAlgebra.norm_def, pow_two]
  calc
    Complex.normSq (stdQC ((u : QCˣ) : QC)) = stdPart ((u : QCˣ) : QC).re ^ 2 + stdPart ((u : QCˣ) : QC).im ^ 2 := by
      simp [Complex.normSq_apply, stdQC, pow_two]
    _ = stdPart (((u : QCˣ) : QC).re ^ 2 + ((u : QCˣ) : QC).im ^ 2) := by
      simp [pow_two, stdPart_add (finite_mul hfin.1 hfin.1) (finite_mul hfin.2 hfin.2),
        stdPart_mul hfin.1 hfin.1, stdPart_mul hfin.2 hfin.2]
    _ = stdPart (QuadraticAlgebra.norm ((u : QCˣ) : QC)) := by rw [hadd]
    _ = 1 := by rw [hn]; exact stdPart_one

theorem stdQC_ne_zero (u : U) : stdQC ((u : QCˣ) : QC) ≠ 0 := by
  intro h
  have := stdQC_normSq u
  rw [h, Complex.normSq_zero] at this
  exact zero_ne_one this

noncomputable def stdU : U →* ℂˣ where
  toFun u := Units.mk0 (stdQC ((u : QCˣ) : QC)) (stdQC_ne_zero u)
  map_mul' u v := by
    apply Units.ext
    exact stdQC_mul u v
  map_one' := by
    apply Units.ext
    exact stdQC_one

theorem mk_one_add_infinitesimal {δ : ℝ*} (hδ : 0 < mk δ) : mk (1 + δ) = 0 := by
  rw [← mk_one]
  exact mk_add_eq_mk_left (by rwa [mk_one])

theorem infinitesimal_sub_one_mk {x : ℝ*} (hx : 0 < mk (x - 1)) : mk x = 0 := by
  have h := mk_one_add_infinitesimal hx
  rwa [show 1 + (x - 1) = x by ring] at h

theorem pos_of_infinitesimal_sub_one {x : ℝ*} (hx : 0 < mk (x - 1)) : 0 < x := by
  by_contra h
  push_neg at h
  have hstd : stdPart (x - 1) = 0 := stdPart_eq_zero.2 hx.ne'
  have hfin1 : 0 ≤ mk (1:ℝ*) := by rw [mk_one]
  have hstdx : stdPart x = 1 := by
    have h := stdPart_add hx.le hfin1
    rw [show x - 1 + 1 = x by ring, hstd, zero_add, stdPart_one] at h
    simpa using h
  have hnonpos := stdPart_nonpos h
  linarith

noncomputable def P : Subgroup ℝ*ˣ where
  carrier := {x | 0 < mk ((x : ℝ*) - 1)}
  one_mem' := by
    show 0 < mk ((1:ℝ*) - 1)
    simp [mk_zero, LinearOrderedAddCommGroupWithTop.top_pos]
  mul_mem' {x y} hx hy := by
    show 0 < mk (((x * y : ℝ*ˣ) : ℝ*) - 1)
    rw [Units.val_mul]
    have hxy : (x : ℝ*) * y - 1 = ((x : ℝ*) - 1) * y + (y - 1) := by ring
    rw [hxy]
    have hyfin : mk (y : ℝ*) = 0 := infinitesimal_sub_one_mk hy
    have h1 : 0 < mk (((x : ℝ*) - 1) * y) := by
      rw [mk_mul, hyfin, add_zero]
      exact hx
    exact lt_of_lt_of_le (lt_min h1 hy) (min_le_mk_add _ _)
  inv_mem' {x} hx := by
    show 0 < mk (((x⁻¹ : ℝ*ˣ) : ℝ*) - 1)
    rw [Units.val_inv_eq_inv_val]
    have hx0 : (x : ℝ*) ≠ 0 := Units.ne_zero x
    have hfin : mk (x : ℝ*) = 0 := infinitesimal_sub_one_mk hx
    have h : (x : ℝ*)⁻¹ - 1 = -((x : ℝ*) - 1) * (x : ℝ*)⁻¹ := by
      field_simp [hx0]
      ring
    rw [h, mk_mul, mk_neg, mk_inv, hfin, neg_zero, add_zero]
    exact hx

theorem P_pos (x : P) : 0 < ((x : ℝ*ˣ) : ℝ*) := pos_of_infinitesimal_sub_one x.2

theorem exists_nth_root (y : ℝ*) (hy : 0 < y) (n : ℕ) (hn : n ≠ 0) :
    ∃ x : ℝ*, 0 < x ∧ x ^ n = y := by
  induction y using Filter.Germ.inductionOn with
  | h f =>
    have hf : ∀ᶠ k in Filter.hyperfilter ℕ, 0 < f k := Filter.Germ.coe_pos.1 hy
    refine ⟨(Filter.Germ.ofFun (fun k => (f k) ^ ((n : ℝ)⁻¹)) : ℝ*), ?_, ?_⟩
    · change 0 < Filter.Germ.ofFun (fun k => (f k) ^ ((n : ℝ)⁻¹))
      exact Filter.Germ.coe_pos.2 <| hf.mono fun k hk => Real.rpow_pos_of_pos hk _
    · change Filter.Germ.ofFun (fun k => (f k) ^ ((n : ℝ)⁻¹)) ^ n = Filter.Germ.ofFun f
      rw [← Filter.Germ.coe_pow]
      exact Filter.Germ.coe_eq.2 <| hf.mono fun k hk => Real.rpow_inv_natCast_pow hk.le hn

theorem mk_root_eq_zero {x y : ℝ*} {n : ℕ} (hn : n ≠ 0) (hxy : x ^ n = y) (hy : mk y = 0) : mk x = 0 := by
  have h := congrArg mk hxy
  rw [mk_pow] at h
  rcases lt_trichotomy (mk x) 0 with hneg | hzero | hpos
  · have hlt := nsmul_neg hneg hn
    rw [h, hy] at hlt
    exact absurd hlt (lt_irrefl 0)
  · exact hzero
  · have hlt := nsmul_pos hpos hn
    rw [h, hy] at hlt
    exact absurd hlt (lt_irrefl 0)

theorem stdPart_pow {x : ℝ*} (hx : 0 ≤ mk x) (n : ℕ) : stdPart (x ^ n) = stdPart x ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, stdPart_mul (by
      rw [mk_pow]; exact nsmul_nonneg hx k) hx, ih, pow_succ]

theorem stdPart_of_infinitesimal_sub_one {x : ℝ*} (hx : 0 < mk (x - 1)) : stdPart x = 1 := by
  have hstd : stdPart (x - 1) = 0 := stdPart_eq_zero.2 hx.ne'
  have hfin1 : 0 ≤ mk (1:ℝ*) := by rw [mk_one]
  have h := stdPart_add hx.le hfin1
  rw [show x - 1 + 1 = x by ring, hstd, zero_add, stdPart_one] at h
  simpa using h

theorem infinitesimal_of_stdPart_eq_zero {x : ℝ*} (hx : 0 ≤ mk x) (h : stdPart x = 0) : 0 < mk x :=
  lt_of_le_of_ne hx (stdPart_eq_zero.1 h).symm

theorem root_mem_P {y : P} {n : ℕ} (hn : n ≠ 0) {x : ℝ*} (hxpos : 0 < x) (hxy : x ^ n = (y : ℝ*ˣ)) :
    0 < mk (x - 1) := by
  have hymk : mk ((y : ℝ*ˣ) : ℝ*) = 0 := infinitesimal_sub_one_mk y.2
  have hxm : mk x = 0 := mk_root_eq_zero hn hxy hymk
  have hxfin : 0 ≤ mk x := le_of_eq hxm.symm
  have hstdx : stdPart x = 1 := by
    have hpow := stdPart_pow hxfin n
    rw [hxy] at hpow
    have hsy := stdPart_of_infinitesimal_sub_one y.2
    rw [hsy] at hpow
    exact (pow_eq_one_iff_of_nonneg (stdPart_nonneg hxpos.le) hn).1 hpow.symm
  apply infinitesimal_of_stdPart_eq_zero (finite_sub hxfin (by rw [mk_one]))
  rw [stdPart_sub hxfin (by rw [mk_one]), hstdx, stdPart_one, sub_self]

noncomputable instance : DivisibleBy (Additive P) ℕ :=
  divisibleByOfSMulRightSurj _ _ fun {n} hn y => by
    obtain ⟨x, hxpos, hxy⟩ := exists_nth_root ((y.toMul : ℝ*ˣ) : ℝ*) (P_pos y.toMul) n hn
    let xP : P := ⟨Units.mk0 x (ne_of_gt hxpos), root_mem_P hn hxpos hxy⟩
    refine ⟨Additive.ofMul xP, ?_⟩
    apply Additive.toMul.injective
    dsimp
    exact Subtype.ext (Units.ext hxy)

noncomputable instance : DivisibleBy (Additive P) ℤ :=
  AddGroup.divisibleByIntOfDivisibleByNat _

theorem gaussian_a_irreducible : Irreducible (⟨2, 1⟩ : Zsqrtd (-1)) := by
  have hnorm : Zsqrtd.norm (⟨2, 1⟩ : Zsqrtd (-1)) = 5 := by decide
  refine ⟨?_, ?_⟩
  · intro hu
    have h := (Zsqrtd.norm_eq_one_iff.2 hu)
    rw [hnorm] at h
    norm_num at h
  · intro b c hbc
    have hn : Zsqrtd.norm b * Zsqrtd.norm c = 5 := by
      rw [← Zsqrtd.norm_mul, ← hbc]
      exact hnorm
    have hp : Prime (5:ℤ) := by norm_num
    have hdvd : (5:ℤ) ∣ Zsqrtd.norm b * Zsqrtd.norm c := by rw [hn]
    rcases hp.dvd_or_dvd hdvd with hb | hc
    · right
      obtain ⟨k, hk⟩ := hb
      have hkc : k * Zsqrtd.norm c = 1 := by
        apply mul_left_cancel₀ (show (5:ℤ) ≠ 0 by norm_num)
        calc
          5 * (k * Zsqrtd.norm c) = Zsqrtd.norm b * Zsqrtd.norm c := by rw [hk]; ring
          _ = 5 := hn
          _ = 5 * 1 := by ring
      have huk : IsUnit k := IsUnit.of_mul_eq_one _ hkc
      have huc : IsUnit (Zsqrtd.norm c) := IsUnit.of_mul_eq_one_right _ hkc
      apply Zsqrtd.norm_eq_one_iff.1
      exact Int.isUnit_iff_natAbs_eq.1 huc
    · left
      obtain ⟨k, hk⟩ := hc
      have hkc : k * Zsqrtd.norm b = 1 := by
        apply mul_left_cancel₀ (show (5:ℤ) ≠ 0 by norm_num)
        calc
          5 * (k * Zsqrtd.norm b) = Zsqrtd.norm c * Zsqrtd.norm b := by rw [hk]; ring
          _ = Zsqrtd.norm b * Zsqrtd.norm c := by ring
          _ = 5 := hn
          _ = 5 * 1 := by ring
      have huk : IsUnit k := IsUnit.of_mul_eq_one _ hkc
      have huc : IsUnit (Zsqrtd.norm b) := IsUnit.of_mul_eq_one_right _ hkc
      apply Zsqrtd.norm_eq_one_iff.1
      exact Int.isUnit_iff_natAbs_eq.1 huc

theorem norm_dvd_of_dvd {d : ℤ} {a b : Zsqrtd d} (h : a ∣ b) : Zsqrtd.norm a ∣ Zsqrtd.norm b := by
  obtain ⟨c, rfl⟩ := h
  rw [Zsqrtd.norm_mul]
  exact dvd_mul_right _ _

theorem r0_infinite_order {n : ℕ} (hn : n ≠ 0) : ((2 + Complex.I) / (2 - Complex.I) : ℂ) ^ n ≠ 1 := by
  intro h
  have hb : (2 - Complex.I : ℂ) ≠ 0 := by
    intro hc
    have := congrArg Complex.im hc
    norm_num at this
  have hpow : (2 + Complex.I : ℂ) ^ n = (2 - Complex.I) ^ n := by
    have h1 := h
    rw [div_pow] at h1
    exact (div_eq_one_iff_eq (pow_ne_zero n hb)).1 h1
  let a : Zsqrtd (-1) := ⟨2, 1⟩
  let b : Zsqrtd (-1) := ⟨2, -1⟩
  have ha : GaussianInt.toComplex a = 2 + Complex.I := by
    simp [a, GaussianInt.toComplex_def]
  have hbb : GaussianInt.toComplex b = 2 - Complex.I := by
    simp [b, GaussianInt.toComplex_def, sub_eq_add_neg]
  have hgauss : a ^ n = b ^ n := by
    apply GaussianInt.toComplex_inj.1
    rw [map_pow, map_pow, ha, hbb]
    exact hpow
  have hprime : Prime a := irreducible_iff_prime.1 gaussian_a_irreducible
  have hadvd : a ∣ b ^ n := by
    rw [← hgauss]
    exact dvd_pow_self a hn
  have hadvdb : a ∣ b := hprime.dvd_of_dvd_pow hadvd
  have hsub : a ∣ (a - b) := dvd_sub dvd_rfl hadvdb
  have hnormdvd := norm_dvd_of_dvd hsub
  have hab : a - b = (⟨0, 2⟩ : Zsqrtd (-1)) := by decide
  rw [hab] at hnormdvd
  have h5 : Zsqrtd.norm a = 5 := by decide
  have h4 : Zsqrtd.norm (⟨0, 2⟩ : Zsqrtd (-1)) = 4 := by decide
  rw [h5, h4] at hnormdvd
  norm_num at hnormdvd

theorem r0_eq : (2 + Complex.I) / (2 - Complex.I) = (⟨3 / 5, 4 / 5⟩ : ℂ) := by
  apply Complex.ext
  · rw [Complex.div_re]
    norm_num [Complex.normSq_apply]
  · rw [Complex.div_im]
    norm_num [Complex.normSq_apply]

noncomputable def u0QC : QC := ⟨((3 / 5 : ℝ) : ℝ*), ((4 / 5 : ℝ) : ℝ*)⟩

theorem u0QC_norm : QuadraticAlgebra.norm u0QC = 1 := by
  have h : (3 / 5 : ℝ) ^ 2 + (4 / 5) ^ 2 = 1 := by norm_num
  have h' := congrArg (fun x : ℝ => (x : ℝ*)) h
  simpa [u0QC, QuadraticAlgebra.norm_def, pow_two, ← Hyperreal.coe_mul, ← Hyperreal.coe_add, ← Hyperreal.coe_div] using h'

theorem u0QC_ne_zero : u0QC ≠ 0 := by
  intro h
  have := congrArg QuadraticAlgebra.re h
  simp [u0QC] at this

theorem u0QC_m : m u0QC = 1 := by
  apply (sq_eq_sq₀ (m_nonneg u0QC) zero_le_one).1
  rw [m_sq, u0QC_norm, one_pow]

noncomputable def u0 : U := ⟨Units.mk0 u0QC u0QC_ne_zero, u0QC_m⟩

theorem stdQC_u0 : stdQC ((u0 : QCˣ) : QC) = (⟨3 / 5, 4 / 5⟩ : ℂ) := by
  apply Complex.ext <;> simp [stdQC, u0, u0QC, ← Hyperreal.coe_div]

theorem r0_infinite_order_zpow {n : ℤ} (hn : n ≠ 0) :
    ((2 + Complex.I) / (2 - Complex.I) : ℂ) ^ n ≠ 1 := by
  rcases Int.natAbs_eq n with h | h
  · rw [h]
    rw [zpow_natCast]
    apply r0_infinite_order
    intro hm
    apply hn
    rw [h]
    exact_mod_cast hm
  · rw [h]
    rw [zpow_neg, zpow_natCast]
    intro hi
    apply r0_infinite_order (n := n.natAbs) _ (inv_eq_one.1 hi)
    intro hm
    apply hn
    rw [h]
    simp [hm]

theorem stdU_u0_val : ((stdU u0 : ℂˣ) : ℂ) = (⟨3 / 5, 4 / 5⟩ : ℂ) := stdQC_u0

theorem stdU_u0_non_torsion {n : ℤ} (hn : (stdU u0) ^ n = 1) : n = 0 := by
  by_contra h0
  apply r0_infinite_order_zpow h0
  rw [r0_eq]
  have hv := congrArg (fun u : ℂˣ => (u : ℂ)) hn
  simp only [Units.val_zpow_eq_zpow_val, Units.val_one] at hv
  rw [stdU_u0_val] at hv
  exact hv

noncomputable def V : Subgroup U := stdU.ker

noncomputable def delta : P :=
  ⟨Units.mk0 (1 + Hyperreal.epsilon) (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one Hyperreal.epsilon_pos.le)), by
    show 0 < mk (((Units.mk0 (1 + Hyperreal.epsilon) _ : ℝ*ˣ) : ℝ*) - 1)
    rw [Units.val_mk0]
    simpa using Hyperreal.archimedeanClassMk_epsilon_pos⟩

theorem delta_ne_one : delta ≠ 1 := by
  intro h
  have hv := congrArg (fun x : P => (((x : ℝ*ˣ) : ℝ*))) h
  dsimp [delta] at hv
  have hε : (1 : ℝ*) + Hyperreal.epsilon = 1 + 0 := by simpa using hv
  exact Hyperreal.epsilon_ne_zero (add_left_cancel hε)

theorem one_lt_delta : (1 : ℝ*) < ((delta : ℝ*ˣ) : ℝ*) := by
  dsimp [delta]
  exact lt_add_of_pos_right 1 Hyperreal.epsilon_pos

abbrev M := Additive V × ℤ

noncomputable def fM : M →+ Additive U :=
  AddMonoidHom.coprod (V.subtype.toAdditive) (zmultiplesHom (Additive U) (Additive.ofMul u0))

theorem fM_eq_zero {p : M} (hp : fM p = 0) : p = 0 := by
  have htoMul : ((fM p).toMul : U) = 1 := by
    rw [hp]
    rfl
  change ((p.1.toMul : U) * u0 ^ p.2) = 1 at htoMul
  have hstd := congrArg stdU htoMul
  rw [map_mul, map_zpow, map_one] at hstd
  have hp1 : stdU (p.1.toMul : U) = 1 := p.1.toMul.2
  rw [hp1, one_mul] at hstd
  have hp2 : p.2 = 0 := stdU_u0_non_torsion hstd
  have hp1' : (p.1.toMul : U) = 1 := by
    rw [hp2, zpow_zero, mul_one] at htoMul
    exact htoMul
  apply Prod.ext
  · apply Additive.toMul.injective
    exact Subtype.ext hp1'
  · exact hp2

theorem fM_injective : Function.Injective fM := by
  intro p q hpq
  have h : fM (p - q) = 0 := by
    rw [map_sub, hpq, sub_self]
  exact sub_eq_zero.1 (fM_eq_zero h)

noncomputable def gM : M →+ Additive P :=
  (zmultiplesHom (Additive P) (Additive.ofMul delta)).comp (AddMonoidHom.snd (Additive V) ℤ)

noncomputable def hpsi : Additive U →+ Additive P :=
  Classical.choose ((Module.Baer.of_divisible (Additive P)).extension_property_addMonoidHom fM fM_injective gM)

theorem hpsi_comp : hpsi.comp fM = gM :=
  Classical.choose_spec ((Module.Baer.of_divisible (Additive P)).extension_property_addMonoidHom fM fM_injective gM)

noncomputable def psi : U →* P := MonoidHom.toAdditive.symm hpsi

theorem fM_zero_one : fM (0, 1) = Additive.ofMul u0 := by
  apply Additive.toMul.injective
  simp [fM]

theorem gM_zero_one : gM (0, 1) = Additive.ofMul delta := by
  apply Additive.toMul.injective
  simp [gM]

theorem fM_v_zero (v : U) (hv : v ∈ V) :
    fM (Additive.ofMul (⟨v, hv⟩ : V), 0) = Additive.ofMul v := by
  apply Additive.toMul.injective
  simp [fM]

theorem gM_v_zero (v : U) (hv : v ∈ V) :
    gM (Additive.ofMul (⟨v, hv⟩ : V), 0) = 0 := by
  apply Additive.toMul.injective
  simp [gM]

theorem psi_u0 : psi u0 = delta := by
  have h := DFunLike.congr_fun hpsi_comp (0, 1)
  rw [AddMonoidHom.comp_apply, fM_zero_one, gM_zero_one] at h
  exact congrArg Additive.toMul h

theorem psi_of_mem_V (v : U) (hv : v ∈ V) : psi v = 1 := by
  have h := DFunLike.congr_fun hpsi_comp (Additive.ofMul (⟨v, hv⟩ : V), 0)
  rw [AddMonoidHom.comp_apply, fM_v_zero v hv, gM_v_zero v hv] at h
  exact congrArg Additive.toMul h

theorem m_fix {e : ℝ*} (he : 0 ≤ e) : m (algebraMap ℝ* QC e) = e := by
  unfold m
  rw [QuadraticAlgebra.norm_algebraMap, hsqrt_sq_self e he]

theorem algebraMap_ne_zero' {e : ℝ*} (he : e ≠ 0) : algebraMap ℝ* QC e ≠ 0 := by
  intro h
  exact he (QuadraticAlgebra.algebraMap_injective (h.trans (map_zero _).symm))

noncomputable def uQC (z : QC) : QC := z / algebraMap ℝ* QC (m z)

theorem uQC_m (z : QC) (hz : z ≠ 0) : m (uQC z) = 1 := by
  have hm : m z ≠ 0 := (m_eq_zero z).not.2 hz
  unfold uQC
  rw [div_eq_mul_inv, m_mul, m_inv, m_fix (m_nonneg z), mul_inv_cancel₀ hm]

theorem uQC_ne_zero (z : QC) (hz : z ≠ 0) : uQC z ≠ 0 := by
  unfold uQC
  exact div_ne_zero hz (algebraMap_ne_zero' ((m_eq_zero z).not.2 hz))

noncomputable def u (z : QC) (hz : z ≠ 0) : U := ⟨Units.mk0 (uQC z) (uQC_ne_zero z hz), uQC_m z hz⟩

theorem u_mul {y z : QC} (hy : y ≠ 0) (hz : z ≠ 0) :
    u (y * z) (mul_ne_zero hy hz) = u y hy * u z hz := by
  apply Subtype.ext
  apply Units.ext
  show uQC (y * z) = uQC y * uQC z
  unfold uQC
  rw [m_mul, map_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

noncomputable def absE (z : QC) : ℝ* := if hz : z = 0 then 0 else m z * ((psi (u z hz) : P) : ℝ*ˣ)

theorem absE_zero : absE 0 = 0 := dif_pos rfl

theorem absE_nonneg (z : QC) : 0 ≤ absE z := by
  unfold absE
  split
  · exact le_refl 0
  · exact mul_nonneg (m_nonneg z) (P_pos _).le

theorem absE_pos {z : QC} (hz : z ≠ 0) : 0 < absE z := by
  unfold absE
  rw [dif_neg hz]
  exact mul_pos (lt_of_le_of_ne (m_nonneg z) (Ne.symm ((m_eq_zero z).not.2 hz))) (P_pos _)

theorem absE_mul (y z : QC) : absE (y * z) = absE y * absE z := by
  by_cases hy : y = 0
  · simp [hy, absE_zero]
  by_cases hz : z = 0
  · simp [hz, absE_zero]
  unfold absE
  rw [dif_neg (mul_ne_zero hy hz), dif_neg hy, dif_neg hz, m_mul, u_mul hy hz, map_mul, Subgroup.coe_mul, Units.val_mul]
  ring

theorem absE_fix {e : ℝ*} (he : 0 ≤ e) : absE (algebraMap ℝ* QC e) = e := by
  by_cases he0 : e = 0
  · simp [he0, absE_zero]
  have hne : algebraMap ℝ* QC e ≠ 0 := algebraMap_ne_zero' he0
  unfold absE
  rw [dif_neg hne, m_fix he]
  have hu : u (algebraMap ℝ* QC e) hne = 1 := by
    apply Subtype.ext
    apply Units.ext
    show uQC (algebraMap ℝ* QC e) = 1
    unfold uQC
    rw [m_fix he]
    exact div_self hne
  rw [hu, map_one, Subgroup.coe_one, Units.val_one, mul_one]

noncomputable def absF : QC → E0 := fun z => eEquiv (absE z)

theorem pos_of_stdPart_pos {x : ℝ*} (hx : 0 ≤ mk x) (h : 0 < stdPart x) : 0 < x := by
  simpa using lt_of_lt_stdPart Hyperreal.coeRingHom hx h

theorem lt_of_stdPart_lt_stdPart {x y : ℝ*} (hx : 0 ≤ mk x) (hy : 0 ≤ mk y)
    (h : stdPart x < stdPart y) : x < y := by
  have := pos_of_stdPart_pos (finite_sub hy hx) (by rw [stdPart_sub hy hx]; linarith)
  exact sub_pos.1 this

theorem finite_of_mk_eq_zero {x : ℝ*} (h : mk x = 0) : 0 ≤ mk x := le_of_eq h.symm

theorem finite_of_sq_finite {s : ℝ*} (h : 0 ≤ mk (s ^ 2)) : 0 ≤ mk s := by
  by_contra hm
  have hm' := lt_of_not_ge hm
  have := nsmul_neg hm' (by norm_num : (2 : ℕ) ≠ 0)
  rw [← mk_pow] at this
  exact not_le_of_gt this h

theorem uQC_re (z : QC) : (uQC z).re = z.re / m z := by
  unfold uQC
  rw [div_eq_mul_inv, ← map_inv₀]
  rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im]
  rw [div_eq_mul_inv]
  ring

theorem uQC_im (z : QC) : (uQC z).im = z.im / m z := by
  unfold uQC
  rw [div_eq_mul_inv, ← map_inv₀]
  rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im]
  rw [div_eq_mul_inv]
  ring

theorem mk_eq_zero_of_stdPart_ne_zero {x : ℝ*} (h : stdPart x ≠ 0) : mk x = 0 := by
  by_contra hm
  exact h (stdPart_eq_zero.2 hm)

theorem ac_add_pos_of_nonneg_of_pos {a b : ArchimedeanClass ℝ*} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have h := add_le_add_left ha b
  rw [zero_add] at h
  exact lt_of_lt_of_le hb h

theorem ac_neg_pos {a : ArchimedeanClass ℝ*} (ha : a < 0) : 0 < -a :=
  LinearOrderedAddCommGroupWithTop.neg_pos.2 (Or.inl ha)

theorem ac_sub_self {a : ArchimedeanClass ℝ*} (ha : a ≠ ⊤) : a - a = 0 :=
  LinearOrderedAddCommGroupWithTop.sub_self_eq_zero_of_ne_top ha

set_option maxHeartbeats 1000000 in
theorem absE_one_add_le {η : QC} : absE (1 + η) ≤ 1 + absE η := by
  have h1 : absE (1 : QC) = 1 := by simpa using absE_fix (e := 1) zero_le_one
  by_cases hη : η = 0
  · subst hη
    rw [add_zero, h1, absE_zero, add_zero]
  by_cases hw : 1 + η = 0
  · rw [hw, absE_zero]
    exact add_nonneg zero_le_one (absE_nonneg η)
  set w := 1 + η
  set r := m η
  have hrpos : 0 < r := lt_of_le_of_ne (m_nonneg η) (Ne.symm ((m_eq_zero η).not.2 hη))
  have hrne : r ≠ 0 := ne_of_gt hrpos
  set uη := u η hη
  have huη : m (uQC η) = 1 := uQC_m η hη
  have hnormu : QuadraticAlgebra.norm (uQC η) = 1 := by
    have h := m_sq (uQC η)
    rw [huη, one_pow] at h
    exact h.symm
  set x := (uQC η).re
  set y := (uQC η).im
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    have h : QuadraticAlgebra.norm (uQC η) = x ^ 2 + y ^ 2 := by
      simp [QuadraticAlgebra.norm_def, pow_two, x, y]
    rw [hnormu] at h
    exact h.symm
  have hx1 : x ≤ 1 := by
    have h : x ^ 2 ≤ (1 : ℝ*) ^ 2 := by
      rw [one_pow]
      exact le_trans (le_add_of_nonneg_right (sq_nonneg y)) hxy.le
    exact le_of_sq_le_sq h zero_le_one
  have hxneg1 : -1 ≤ x := by
    have h : x ^ 2 ≤ (1 : ℝ*) ^ 2 := by
      rw [one_pow]
      exact le_trans (le_add_of_nonneg_right (sq_nonneg y)) hxy.le
    have := abs_le_of_sq_le_sq h zero_le_one
    exact neg_le_of_abs_le this
  have hfinx : 0 ≤ mk x := (U_re_im_finite uη).1
  have hfiny : 0 ≤ mk y := (U_re_im_finite uη).2
  have hrη : algebraMap ℝ* QC r * uQC η = η := mul_div_cancel₀ η (algebraMap_ne_zero' hrne)
  have hreη : η.re = r * x := by
    have h := congrArg QuadraticAlgebra.re hrη
    rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im] at h
    simpa [x] using h.symm
  have himη : η.im = r * y := by
    have h := congrArg QuadraticAlgebra.im hrη
    rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im] at h
    simpa [y] using h.symm
  have hwere : w.re = 1 + r * x := by
    change (1 + η).re = _
    rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_one, hreη]
  have hweim : w.im = r * y := by
    change (1 + η).im = _
    rw [QuadraticAlgebra.im_add, QuadraticAlgebra.im_one, zero_add, himη]
  set s := m w
  have hspos : 0 < s := lt_of_le_of_ne (m_nonneg w) (Ne.symm ((m_eq_zero w).not.2 hw))
  have hnormw : QuadraticAlgebra.norm w = 1 + 2 * r * x + r ^ 2 := by
    have hn : QuadraticAlgebra.norm w = w.re ^ 2 + w.im ^ 2 := by
      simp [QuadraticAlgebra.norm_def, pow_two]
    rw [hn, hwere, hweim]
    calc (1 + r * x) ^ 2 + (r * y) ^ 2 = 1 + 2 * r * x + r ^ 2 * (x ^ 2 + y ^ 2) := by ring
    _ = 1 + 2 * r * x + r ^ 2 := by rw [hxy, mul_one]
  have hs_le : s ≤ 1 + r := by
    apply le_of_sq_le_sq _ (add_nonneg zero_le_one hrpos.le)
    rw [m_sq w, hnormw]
    have h2 : 2 * r * x ≤ 2 * r * 1 :=
      mul_le_mul_of_nonneg_left hx1 (mul_nonneg (by norm_num) hrpos.le)
    calc 1 + 2 * r * x + r ^ 2 ≤ 1 + 2 * r * 1 + r ^ 2 := by linarith
    _ = (1 + r) ^ 2 := by ring
  have hs_lower : r - 1 ≤ s := by
    apply le_of_sq_le_sq _ hspos.le
    rw [m_sq w, hnormw]
    have h2 : 2 * r * (-1) ≤ 2 * r * x :=
      mul_le_mul_of_nonneg_left hxneg1 (mul_nonneg (by norm_num) hrpos.le)
    calc (r - 1) ^ 2 = 1 + 2 * r * (-1) + r ^ 2 := by ring
    _ ≤ 1 + 2 * r * x + r ^ 2 := by linarith
  set δ := (((psi uη : P) : ℝ*ˣ) : ℝ*)
  have hδpos : 0 < δ := P_pos _
  have hδmk : 0 < mk (δ - 1) := (psi uη).2
  have hδstd : stdPart δ = 1 := stdPart_of_infinitesimal_sub_one hδmk
  have hδfin : 0 ≤ mk δ := finite_of_mk_eq_zero (infinitesimal_sub_one_mk hδmk)
  set uw := u w hw
  set δw := (((psi uw : P) : ℝ*ˣ) : ℝ*)
  have hδwpos : 0 < δw := P_pos _
  have hδwmk : 0 < mk (δw - 1) := (psi uw).2
  have hδwstd : stdPart δw = 1 := stdPart_of_infinitesimal_sub_one hδwmk
  have hδwfin : 0 ≤ mk δw := finite_of_mk_eq_zero (infinitesimal_sub_one_mk hδwmk)
  have habsη : absE η = r * δ := by
    unfold absE
    rw [dif_neg hη]
  have habsδw : absE w = s * δw := by
    unfold absE
    rw [dif_neg hw]
  rw [habsδw, habsη]
  rcases lt_trichotomy (mk r) 0 with hrinf | hrfin | hrinft
  · -- infinite r
    have hr_one_lt : 1 < r := lt_of_mk_lt_mk_of_nonneg (show mk r < mk 1 by rw [mk_one]; exact hrinf) hrpos.le
    have hr_two_lt : 2 < r := lt_of_mk_lt_mk_of_nonneg (show mk r < mk 2 by rw [mk_ofNat]; exact hrinf) hrpos.le
    have hs_gt : 1 < s := by linarith [hs_lower, hr_two_lt]
    have h1s : 1 ≤ s := le_of_lt hs_gt
    have h1r : 1 ≤ r := le_of_lt hr_one_lt
    have hs_mk : mk s = mk r := by
      apply mk_eq_mk.2
      constructor
      · refine ⟨2, ?_⟩
        rw [abs_of_pos hspos, abs_of_pos hrpos, two_nsmul]
        linarith [hs_lower, h1s]
      · refine ⟨2, ?_⟩
        rw [abs_of_pos hspos, abs_of_pos hrpos, two_nsmul]
        linarith [hs_le, h1r]
    have hsr_mk : mk (s / r) = 0 := by rw [mk_div, hs_mk, ac_sub_self (mk_eq_top_iff.not.2 hrne)]
    have hsr_fin : 0 ≤ mk (s / r) := finite_of_mk_eq_zero hsr_mk
    have h2x_r_mk : 0 < mk (2 * x / r) := by
      rw [mk_div, show mk (2 * x) = mk 2 + mk x by rw [mk_mul], mk_ofNat, zero_add]
      exact ac_add_pos_of_nonneg_of_pos hfinx (ac_neg_pos hrinf)
    have h1_r2_mk : 0 < mk (1 / r ^ 2) := by
      rw [mk_div, mk_one, mk_pow, zero_sub]
      exact ac_neg_pos (nsmul_neg hrinf (by norm_num : (2:ℕ) ≠ 0))
    have hsr_sq : (s / r) ^ 2 = 1 + 2 * x / r + 1 / r ^ 2 := by
      rw [div_pow, m_sq w, hnormw]
      field_simp [hrne]
      ring
    have hsr_sub_mk : 0 < mk ((s / r) ^ 2 - 1) := by
      rw [show (s / r) ^ 2 - 1 = 2 * x / r + 1 / r ^ 2 by rw [hsr_sq]; ring]
      exact lt_of_lt_of_le (lt_min h2x_r_mk h1_r2_mk) (min_le_mk_add _ _)
    have hstd_sr_sq : stdPart ((s / r) ^ 2) = 1 := stdPart_of_infinitesimal_sub_one hsr_sub_mk
    have hstd_sr : stdPart (s / r) = 1 := by
      have hpow := stdPart_pow hsr_fin 2
      rw [hstd_sr_sq] at hpow
      exact (pow_eq_one_iff_of_nonneg (stdPart_nonneg (div_nonneg hspos.le hrpos.le)) (by norm_num)).1 hpow.symm
    have hstd_rs : stdPart (r / s) = 1 := by
      rw [show r / s = (s / r)⁻¹ by rw [inv_div], stdPart_inv, hstd_sr, inv_one]
    have h1_s_mk : 0 < mk (1 / s) := by
      rw [mk_div, mk_one, hs_mk, zero_sub]
      exact ac_neg_pos hrinf
    have hstd_1_s : stdPart (1 / s) = 0 := stdPart_eq_zero.2 (ne_of_gt h1_s_mk)
    have hrs_fin : 0 ≤ mk (r / s) := by rw [mk_div, hs_mk, ac_sub_self (mk_eq_top_iff.not.2 hrne)]
    have hure : (uQC w).re = 1 / s + (r / s) * x := by
      rw [uQC_re, hwere]
      change (1 + r * x) / s = 1 / s + (r / s) * x
      field_simp [hspos.ne']
    have huim : (uQC w).im = (r / s) * y := by
      rw [uQC_im, hweim]
      change r * y / s = (r / s) * y
      field_simp [hspos.ne']
    have hstd_ure : stdPart (uQC w).re = stdPart x := by
      rw [hure, stdPart_add (le_of_lt h1_s_mk) (finite_mul hrs_fin hfinx), hstd_1_s, zero_add,
        stdPart_mul hrs_fin hfinx, hstd_rs, one_mul]
    have hstd_uim : stdPart (uQC w).im = stdPart y := by
      rw [huim, stdPart_mul hrs_fin hfiny, hstd_rs, one_mul]
    have hstdQC_uw : stdQC (uQC w) = stdQC (uQC η) := by
      apply Complex.ext <;> simp [stdQC, hstd_ure, hstd_uim, x, y]
    have hstdU_uw : stdU uw = stdU uη := by
      apply Units.ext
      exact hstdQC_uw
    have hratio : uw * uη⁻¹ ∈ V := by
      apply MonoidHom.mem_ker.2
      rw [map_mul, map_inv, hstdU_uw, mul_inv_cancel]
    have hψratio : psi (uw * uη⁻¹) = 1 := psi_of_mem_V _ hratio
    have hψ : psi uw = psi uη := by
      rw [map_mul, map_inv] at hψratio
      exact mul_inv_eq_one.1 hψratio
    have hδweq : δw = δ := by
      dsimp [δw, δ]
      rw [hψ]
    rw [hδweq]
    by_cases hV : uη ∈ V
    · have hψη := psi_of_mem_V uη hV
      have hδ1 : δ = 1 := by
        dsimp [δ]
        rw [hψη]
        rfl
      rw [hδ1, mul_one]
      simpa using hs_le
    · have hstdx_le : stdPart x ≤ 1 := by
        have := stdPart_monotoneOn hfinx (show 0 ≤ mk (1:ℝ*) by rw [mk_one]) hx1
        simpa using this
      have hstdQC_ne : stdQC (uQC η) ≠ 1 := by
        intro h
        apply hV
        apply MonoidHom.mem_ker.2
        apply Units.ext
        exact h
      have hstdx_lt : stdPart x < 1 := by
        refine lt_of_le_of_ne hstdx_le ?_
        intro hEq
        apply hstdQC_ne
        have hn : stdPart x ^ 2 + stdPart y ^ 2 = 1 := by
          have h := stdQC_normSq uη
          change Complex.normSq (stdQC (uQC η)) = 1 at h
          rw [Complex.normSq_apply] at h
          simpa [stdQC, pow_two] using h
        rw [hEq, one_pow] at hn
        have hy2 : stdPart y ^ 2 = 0 := by linarith [hn]
        have hy0 : stdPart y = 0 := sq_eq_zero_iff.1 hy2
        apply Complex.ext
        · simpa [stdQC] using hEq
        · simpa [stdQC] using hy0
      have h1_r_mk : 0 < mk (1 / r) := by
        rw [mk_div, mk_one, zero_sub]
        exact ac_neg_pos hrinf
      have hnum_fin : 0 ≤ mk (2 * x + 1 / r) :=
        finite_add (finite_mul (by rw [mk_ofNat]) hfinx) (le_of_lt h1_r_mk)
      have hsr_eq : s - r = (1 + 2 * r * x) / (s + r) := by
        have hprod : (s - r) * (s + r) = 1 + 2 * r * x := by
          calc (s - r) * (s + r) = s ^ 2 - r ^ 2 := by ring
          _ = (1 + 2 * r * x + r ^ 2) - r ^ 2 := by rw [m_sq w, hnormw]
          _ = 1 + 2 * r * x := by ring
        have hden : s + r ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hspos hrpos.le)
        exact (eq_div_iff hden).2 hprod
      have hsr_eq2 : s - r = (2 * x + 1 / r) / (s / r + 1) := by
        rw [hsr_eq]
        have hsr_pos : 0 < s / r := div_pos hspos hrpos
        have hden1 : s / r + 1 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hsr_pos zero_le_one)
        have hden2 : s + r ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hspos hrpos.le)
        field_simp [hrne, hden1, hden2]
        ring
      have hden_fin : 0 ≤ mk (s / r + 1) := finite_add hsr_fin (by rw [mk_one])
      have hstd_den : stdPart (s / r + 1) = 2 := by
        rw [stdPart_add hsr_fin (by rw [mk_one]), hstd_sr, stdPart_one]
        norm_num
      have hden_mk : mk (s / r + 1) = 0 := mk_eq_zero_of_stdPart_ne_zero (by rw [hstd_den]; norm_num)
      have hsr_sub_fin : 0 ≤ mk (s - r) := by
        rw [hsr_eq2, mk_div, hden_mk, sub_zero]
        exact hnum_fin
      have hstd_sr_sub : stdPart (s - r) = stdPart x := by
        rw [hsr_eq2, stdPart_div hnum_fin (by rw [hden_mk, neg_zero]), hstd_den]
        have hnum : stdPart (2 * x + 1 / r) = 2 * stdPart x := by
          rw [stdPart_add (finite_mul (by rw [mk_ofNat]) hfinx) (le_of_lt h1_r_mk),
            stdPart_mul (by rw [mk_ofNat]) hfinx, stdPart_ofNat,
            stdPart_eq_zero.2 (ne_of_gt h1_r_mk), add_zero]
          norm_num
        rw [hnum]
        exact mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)
      have hstd_srδ : stdPart ((s - r) * δ) = stdPart x := by
        rw [stdPart_mul hsr_sub_fin hδfin, hstd_sr_sub, hδstd, mul_one]
      have hsrδ_lt : (s - r) * δ < 1 :=
        lt_of_stdPart_lt_stdPart (finite_mul hsr_sub_fin hδfin) (by rw [mk_one])
          (by rw [hstd_srδ, stdPart_one]; exact hstdx_lt)
      have hlt : s * δ < 1 + r * δ := by
        have h := add_lt_add_left hsrδ_lt (r * δ)
        ring_nf at h
        linarith [h]
      exact le_of_lt hlt
  · -- finite non-infinitesimal r
    have hfinr : 0 ≤ mk r := finite_of_mk_eq_zero hrfin
    have hstd_r_ne : stdPart r ≠ 0 := fun h => (stdPart_eq_zero.1 h) hrfin
    have hstd_r_pos : 0 < stdPart r := lt_of_le_of_ne (stdPart_nonneg hrpos.le) (Ne.symm hstd_r_ne)
    have hrx_fin : 0 ≤ mk (r * x) := by
      rw [mk_mul, hrfin, zero_add]
      exact hfinx
    have hry_fin : 0 ≤ mk (r * y) := by
      rw [mk_mul, hrfin, zero_add]
      exact hfiny
    have h2rx_fin : 0 ≤ mk (2 * r * x) := by
      rw [show 2 * r * x = 2 * (r * x) by ring, mk_mul, mk_ofNat, zero_add]
      exact hrx_fin
    have hr2_fin : 0 ≤ mk (r ^ 2) := by
      rw [mk_pow, hrfin, nsmul_zero]
    have hnormw_fin : 0 ≤ mk (QuadraticAlgebra.norm w) := by
      rw [hnormw]
      exact finite_add (finite_add (by rw [mk_one]) h2rx_fin) hr2_fin
    have hs_fin : 0 ≤ mk s := finite_of_sq_finite (by rw [m_sq w]; exact hnormw_fin)
    have hδw_mk : mk δw = 0 := infinitesimal_sub_one_mk hδwmk
    have hrδ_fin : 0 ≤ mk (r * δ) := by
      rw [mk_mul, hrfin, zero_add]
      exact hδfin
    have hrhs_fin : 0 ≤ mk (1 + r * δ) := finite_add (by rw [mk_one]) hrδ_fin
    have hstd_rhs : stdPart (1 + r * δ) = 1 + stdPart r := by
      rw [stdPart_add (by rw [mk_one]) hrδ_fin, stdPart_one, stdPart_mul hfinr hδfin, hδstd, mul_one]
    have hstd_rhs_pos : 0 < stdPart (1 + r * δ) := by rw [hstd_rhs]; linarith
    rcases lt_or_eq_of_le hs_fin with hs_inf | hs_eq
    · -- s infinitesimal
      have hsw_mk : 0 < mk (s * δw) := by
        rw [mk_mul, hδw_mk, add_zero]
        exact hs_inf
      have hstd_wabs : stdPart (s * δw) = 0 := stdPart_eq_zero.2 (ne_of_gt hsw_mk)
      exact le_of_lt (lt_of_stdPart_lt_stdPart (le_of_lt hsw_mk) hrhs_fin (by rw [hstd_wabs]; exact hstd_rhs_pos))
    · -- s finite non-infinitesimal
      have hs_mk : mk s = 0 := hs_eq.symm
      have hstd_s_ne : stdPart s ≠ 0 := fun h => (stdPart_eq_zero.1 h) hs_mk
      have hstd_s_pos : 0 < stdPart s := lt_of_le_of_ne (stdPart_nonneg hspos.le) (Ne.symm hstd_s_ne)
      have h1r_fin : 0 ≤ mk (1 + r) := finite_add (by rw [mk_one]) hfinr
      have hstd_1r : stdPart (1 + r) = 1 + stdPart r := by
        rw [stdPart_add (by rw [mk_one]) hfinr, stdPart_one]
      have hstd_s_le : stdPart s ≤ 1 + stdPart r := by
        have := stdPart_monotoneOn hs_fin h1r_fin hs_le
        rwa [hstd_1r] at this
      have hwabs_fin : 0 ≤ mk (s * δw) := by
        rw [mk_mul, hs_mk, hδw_mk, add_zero]
      have hstd_wabs : stdPart (s * δw) = stdPart s := by
        rw [stdPart_mul hs_fin hδwfin, hδwstd, mul_one]
      rcases lt_or_eq_of_le hstd_s_le with hstrict | heq
      · exact le_of_lt (lt_of_stdPart_lt_stdPart hwabs_fin hrhs_fin (by rw [hstd_wabs, hstd_rhs]; exact hstrict))
      · -- equality case
        have hstd_s2 : stdPart s ^ 2 = (1 + stdPart r) ^ 2 := by rw [heq]
        have hstd_norm : stdPart (QuadraticAlgebra.norm w) = 1 + 2 * stdPart r * stdPart x + stdPart r ^ 2 := by
          rw [hnormw, stdPart_add (finite_add (by rw [mk_one]) h2rx_fin) hr2_fin,
            stdPart_add (by rw [mk_one]) h2rx_fin, stdPart_one]
          have h2 : stdPart (2 * r * x) = 2 * stdPart r * stdPart x := by
            have h2fin : 0 ≤ mk (2:ℝ*) := by rw [mk_ofNat]
            have hrx : 0 ≤ mk (r * x) := hrx_fin
            rw [show 2 * r * x = 2 * (r * x) by ring, stdPart_mul h2fin hrx, stdPart_ofNat,
              stdPart_mul hfinr hfinx]
            ring
          have hr2 : stdPart (r ^ 2) = stdPart r ^ 2 := stdPart_pow hfinr 2
          rw [h2, hr2]
        have hpow := stdPart_pow hs_fin 2
        rw [m_sq w, hstd_norm] at hpow
        have hX : stdPart x = 1 := by
          have h := hpow.trans hstd_s2
          have ht := hstd_r_pos.ne'
          have h' : 2 * stdPart r * stdPart x = 2 * stdPart r * 1 := by nlinarith [h]
          exact mul_left_cancel₀ (mul_ne_zero (by norm_num) ht) h'
        have hY : stdPart y = 0 := by
          have hn : stdPart x ^ 2 + stdPart y ^ 2 = 1 := by
            have h := stdQC_normSq uη
            change Complex.normSq (stdQC (uQC η)) = 1 at h
            rw [Complex.normSq_apply] at h
            simpa [stdQC, pow_two] using h
          rw [hX, one_pow] at hn
          exact sq_eq_zero_iff.1 (by linarith [hn])
        have hstdQC_uη : stdQC (uQC η) = 1 := by
          apply Complex.ext
          · simpa [stdQC] using hX
          · simpa [stdQC] using hY
        have hstdU_uη : stdU uη = 1 := by
          apply Units.ext
          exact hstdQC_uη
        have hVη : uη ∈ V := MonoidHom.mem_ker.2 hstdU_uη
        have hψη : psi uη = 1 := psi_of_mem_V uη hVη
        have hδ1 : δ = 1 := by
          dsimp [δ]
          rw [hψη]
          rfl
        have hstd_1rx : stdPart (1 + r * x) = 1 + stdPart r := by
          rw [stdPart_add (by rw [mk_one]) hrx_fin, stdPart_one, stdPart_mul hfinr hfinx, hX, mul_one]
        have hstd_ry : stdPart (r * y) = 0 := by
          rw [stdPart_mul hfinr hfiny, hY, mul_zero]
        have hstdQC_uw : stdQC (uQC w) = 1 := by
          apply Complex.ext
          · show stdPart (uQC w).re = (1:ℂ).re
            rw [uQC_re, hwere]
            change stdPart ((1 + r * x) / s) = (1:ℂ).re
            have h1r_pos : 0 < 1 + stdPart r := by linarith [hstd_r_pos]
            rw [stdPart_div (finite_add (by rw [mk_one]) hrx_fin) (by rw [hs_mk, neg_zero]),
              hstd_1rx, heq, div_self (ne_of_gt h1r_pos)]
            rfl
          · show stdPart (uQC w).im = (1:ℂ).im
            rw [uQC_im, hweim]
            change stdPart (r * y / s) = (1:ℂ).im
            rw [stdPart_div hry_fin (by rw [hs_mk, neg_zero]), hstd_ry, zero_div]
            rfl
        have hstdU_uw : stdU uw = 1 := by
          apply Units.ext
          exact hstdQC_uw
        have hVuw : uw ∈ V := MonoidHom.mem_ker.2 hstdU_uw
        have hψuw : psi uw = 1 := psi_of_mem_V uw hVuw
        have hδw1 : δw = 1 := by
          dsimp [δw]
          rw [hψuw]
          rfl
        rw [hδw1, hδ1, mul_one, mul_one]
        exact hs_le
  · -- infinitesimal r
    have hrx_mk : 0 < mk (r * x) := by
      rw [mk_mul]
      exact add_pos_of_pos_of_nonneg hrinft hfinx
    have hry_mk : 0 < mk (r * y) := by
      rw [mk_mul]
      exact add_pos_of_pos_of_nonneg hrinft hfiny
    have hrx_fin : 0 ≤ mk (r * x) := le_of_lt hrx_mk
    have hry_fin : 0 ≤ mk (r * y) := le_of_lt hry_mk
    have hwere_mk : mk w.re = 0 := by
      rw [hwere]
      exact mk_add_eq_mk_left (by rwa [mk_one])
    have hwim_mk : 0 < mk w.im := by rwa [hweim]
    have hwere_fin : 0 ≤ mk w.re := finite_of_mk_eq_zero hwere_mk
    have hwim_fin : 0 ≤ mk w.im := le_of_lt hwim_mk
    have hstd_rx : stdPart (r * x) = 0 := stdPart_eq_zero.2 (ne_of_gt hrx_mk)
    have hstd_ry : stdPart (r * y) = 0 := stdPart_eq_zero.2 (ne_of_gt hry_mk)
    have hstd_were : stdPart w.re = 1 := by
      rw [hwere, stdPart_add (by rw [mk_one]) hrx_fin, hstd_rx, add_zero, stdPart_one]
    have hstd_weim : stdPart w.im = 0 := by rw [hweim]; exact hstd_ry
    have h2rx_mk : 0 < mk (2 * r * x) := by
      rw [show 2 * r * x = 2 * (r * x) by ring, mk_mul, mk_ofNat, zero_add]
      exact hrx_mk
    have hr2_mk : 0 < mk (r ^ 2) := by
      rw [mk_pow]
      exact nsmul_pos hrinft (by norm_num)
    have hpos : 0 < mk (QuadraticAlgebra.norm w - 1) := by
      rw [show QuadraticAlgebra.norm w - 1 = 2 * r * x + r ^ 2 by rw [hnormw]; ring]
      exact lt_of_lt_of_le (lt_min h2rx_mk hr2_mk) (min_le_mk_add _ _)
    have hnormw_mk : mk (QuadraticAlgebra.norm w) = 0 := infinitesimal_sub_one_mk hpos
    have hstdnorm : stdPart (QuadraticAlgebra.norm w) = 1 := stdPart_of_infinitesimal_sub_one hpos
    have hs_mk : mk s = 0 := by
      have hs2 : mk (s ^ 2) = 0 := by rw [m_sq w]; exact hnormw_mk
      have hfin : 0 ≤ mk s := finite_of_sq_finite (le_of_eq hs2.symm)
      by_contra hne
      have hpos' : 0 < mk s := lt_of_le_of_ne hfin (Ne.symm hne)
      have := nsmul_pos hpos' (by norm_num : (2 : ℕ) ≠ 0)
      rw [← mk_pow, hs2] at this
      exact lt_irrefl 0 this
    have hs_fin : 0 ≤ mk s := finite_of_mk_eq_zero hs_mk
    have hstd_s : stdPart s = 1 := by
      have hpow := stdPart_pow hs_fin 2
      rw [m_sq w, hstdnorm] at hpow
      exact (pow_eq_one_iff_of_nonneg (stdPart_nonneg hspos.le) (by norm_num)).1 hpow.symm
    have hstdQC_uw : stdQC (uQC w) = 1 := by
      apply Complex.ext
      · show stdPart (uQC w).re = (1:ℂ).re
        rw [uQC_re, stdPart_div hwere_fin (by rw [hs_mk, neg_zero]), hstd_were, hstd_s, div_one]
        rfl
      · show stdPart (uQC w).im = (1:ℂ).im
        rw [uQC_im, stdPart_div hwim_fin (by rw [hs_mk, neg_zero]), hstd_weim, hstd_s, zero_div]
        rfl
    have hstdU_uw : stdU uw = 1 := by
      apply Units.ext
      exact hstdQC_uw
    have hVuw : uw ∈ V := MonoidHom.mem_ker.2 hstdU_uw
    have hψuw : psi uw = 1 := psi_of_mem_V uw hVuw
    have hδw1 : δw = 1 := by
      dsimp [δw]
      rw [hψuw]
      rfl
    rw [hδw1, mul_one]
    by_cases hV : uη ∈ V
    · have hψ := psi_of_mem_V uη hV
      have hδ1 : δ = 1 := by
        dsimp [δ]
        rw [hψ]
        rfl
      rw [hδ1, mul_one]
      simpa using hs_le
    · have hstdx_le : stdPart x ≤ 1 := by
        have := stdPart_monotoneOn hfinx (show 0 ≤ mk (1:ℝ*) by rw [mk_one]) hx1
        simpa using this
      have hstdQC_ne : stdQC (uQC η) ≠ 1 := by
        intro h
        apply hV
        apply MonoidHom.mem_ker.2
        apply Units.ext
        exact h
      have hstdx_lt : stdPart x < 1 := by
        refine lt_of_le_of_ne hstdx_le ?_
        intro hEq
        apply hstdQC_ne
        have hn : stdPart x ^ 2 + stdPart y ^ 2 = 1 := by
          have h := stdQC_normSq uη
          change Complex.normSq (stdQC (uQC η)) = 1 at h
          rw [Complex.normSq_apply] at h
          simpa [stdQC, pow_two] using h
        rw [hEq, one_pow] at hn
        have hy2 : stdPart y ^ 2 = 0 := by linarith [hn]
        have hy0 : stdPart y = 0 := sq_eq_zero_iff.1 hy2
        apply Complex.ext
        · simpa [stdQC] using hEq
        · simpa [stdQC] using hy0
      have hstd_r : stdPart r = 0 := stdPart_eq_zero.2 (ne_of_gt hrinft)
      have hδ2_mk : mk (δ ^ 2) = 0 := by
        rw [mk_pow, infinitesimal_sub_one_mk hδmk, nsmul_zero]
      have hδ2_sub_fin : 0 ≤ mk (δ ^ 2 - 1) :=
        finite_sub (finite_of_mk_eq_zero hδ2_mk) (by rw [mk_one])
      have hstd_diff : 0 < stdPart (r * (δ ^ 2 - 1) - 2 * (x - δ)) := by
        have hfinr : 0 ≤ mk r := le_of_lt hrinft
        have h2fin : 0 ≤ mk (2:ℝ*) := by rw [mk_ofNat]
        have hxδfin : 0 ≤ mk (x - δ) := finite_sub hfinx hδfin
        have h1 : stdPart (r * (δ ^ 2 - 1)) = 0 := by
          rw [stdPart_mul hfinr hδ2_sub_fin, hstd_r, zero_mul]
        have h2 : stdPart (x - δ) = stdPart x - 1 := by rw [stdPart_sub hfinx hδfin, hδstd]
        have h3 : stdPart (2 * (x - δ)) = 2 * (stdPart x - 1) := by
          rw [stdPart_mul h2fin hxδfin, stdPart_ofNat, h2]
          norm_num
        rw [stdPart_sub (finite_mul hfinr hδ2_sub_fin) (finite_mul h2fin hxδfin), h1, h3]
        linarith
      have hdiff_pos : 0 < r * (δ ^ 2 - 1) - 2 * (x - δ) := by
        apply pos_of_stdPart_pos _ hstd_diff
        exact finite_sub (finite_mul (le_of_lt hrinft) hδ2_sub_fin)
          (finite_mul (by rw [mk_ofNat]) (finite_sub hfinx hδfin))
      have hkey : 2 * (x - δ) < r * (δ ^ 2 - 1) := sub_pos.1 hdiff_pos
      have hkey2 : 2 * r * (x - δ) < r ^ 2 * (δ ^ 2 - 1) := by
        have := mul_lt_mul_of_pos_left hkey hrpos
        rw [show r * (2 * (x - δ)) = 2 * r * (x - δ) by ring,
          show r * (r * (δ ^ 2 - 1)) = r ^ 2 * (δ ^ 2 - 1) by ring] at this
        exact this
      apply le_of_sq_le_sq _ (add_nonneg zero_le_one (mul_nonneg hrpos.le hδpos.le))
      rw [m_sq w, hnormw]
      have hR : (1 + r * δ) ^ 2 = 1 + 2 * r * δ + r ^ 2 * δ ^ 2 := by ring
      rw [hR]
      linarith [hkey2]

theorem absE_triangle (y z : QC) : absE (y + z) ≤ absE y + absE z := by
  by_cases hy : y = 0
  · simp [hy, absE_zero]
  have hη : y * (1 + z / y) = y + z := by
    rw [mul_add, mul_one, mul_div_cancel₀ z hy]
  have habs : absE (y + z) = absE y * absE (1 + z / y) := by
    rw [← hη, absE_mul]
  rw [habs]
  have h := absE_one_add_le (η := z / y)
  have hypos := absE_pos hy
  have := mul_le_mul_of_nonneg_left h hypos.le
  have h2 : absE y * absE (z / y) = absE z := by rw [← absE_mul, mul_div_cancel₀ z hy]
  rw [mul_add, mul_one, h2] at this
  exact this

theorem absF_nonneg (z : QC) : 0 ≤ absF z := by
  apply (show (0:E0) ≤ absF z ↔ eEquiv.symm 0 ≤ eEquiv.symm (absF z) from Iff.rfl).2
  unfold absF
  rw [map_zero, eEquiv.symm_apply_apply]
  exact absE_nonneg z

theorem absF_mul (y z : QC) : absF (y * z) = absF y * absF z := by
  unfold absF
  rw [absE_mul, map_mul]

theorem absF_fix (x : E0) (hx : 0 ≤ x) : absF x = x := by
  unfold absF
  have he : 0 ≤ eEquiv.symm x := by
    have := (show (0:E0) ≤ x ↔ eEquiv.symm 0 ≤ eEquiv.symm x from Iff.rfl).1 hx
    rwa [map_zero] at this
  have hxc : (x : QC) = algebraMap ℝ* QC (eEquiv.symm x) :=
    (congrArg Subtype.val (eEquiv.apply_symm_apply x)).symm
  rw [hxc, absE_fix he, eEquiv.apply_symm_apply]

theorem absF_triangle (y z : QC) : absF (y + z) ≤ absF y + absF z := by
  apply (show absF (y + z) ≤ absF y + absF z ↔
      eEquiv.symm (absF (y + z)) ≤ eEquiv.symm (absF y + absF z) from Iff.rfl).2
  unfold absF
  rw [eEquiv.symm_apply_apply, map_add, eEquiv.symm_apply_apply, eEquiv.symm_apply_apply]
  exact absE_triangle y z

theorem E0_ne_top : E0 ≠ ⊤ := by
  intro h
  have hmem : (QuadraticAlgebra.omega : QC) ∈ E0 := by
    rw [h]
    exact Subring.mem_top _
  change (QuadraticAlgebra.omega : QC) ∈ (algebraMap ℝ* QC).range at hmem
  obtain ⟨e, he⟩ := hmem
  have him := congrArg QuadraticAlgebra.im he
  simp [QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.omega_im] at him

theorem i_eq_omega_or_neg {i : QC} (hi : i ^ 2 = -1) :
    i = QuadraticAlgebra.omega ∨ i = -QuadraticAlgebra.omega := by
  have hri : i.re * i.re - i.im * i.im = -1 := by
    have h := congrArg QuadraticAlgebra.re hi
    simpa [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one, sub_eq_add_neg] using h
  have him : i.re * i.im + i.im * i.re = 0 := by
    have h := congrArg QuadraticAlgebra.im hi
    simpa [pow_two, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_neg, QuadraticAlgebra.im_one] using h
  by_cases him0 : i.im = 0
  · rw [him0, mul_zero, sub_zero] at hri
    have := sq_nonneg i.re
    rw [pow_two] at this
    linarith
  · have hre0 : i.re = 0 := by
      have h : i.re * i.im = 0 := by
        have h2 : (2:ℝ*) ≠ 0 := by norm_num
        have : (2:ℝ*) * (i.re * i.im) = 0 := by nlinarith [him]
        exact (mul_eq_zero.1 this).resolve_left h2
      exact (mul_eq_zero.1 h).resolve_right him0
    have him2 : i.im ^ 2 = 1 := by
      rw [hre0, mul_zero, zero_sub] at hri
      have := congrArg Neg.neg hri
      simpa [pow_two] using this
    rcases sq_eq_one_iff.1 him2 with him1 | him1
    · left
      ext
      · simpa [QuadraticAlgebra.omega_re] using hre0
      · simpa [QuadraticAlgebra.omega_im] using him1
    · right
      ext
      · simpa [QuadraticAlgebra.omega_re] using hre0
      · simpa [QuadraticAlgebra.omega_im] using him1

theorem claim_fails : ¬ Src.S_mo_264952.Claim := by
  intro hcl
  obtain ⟨i, hi, hnorm⟩ := hcl QC E0 absF E0_ne_top absF_fix absF_nonneg absF_mul absF_triangle
  have hi_eq := i_eq_omega_or_neg hi
  obtain ⟨a, b, hz, habsz⟩ := hnorm u0QC
  have hu : u u0QC u0QC_ne_zero = u0 := by
    apply Subtype.ext
    apply Units.ext
    show uQC u0QC = u0QC
    unfold uQC
    rw [u0QC_m, map_one, div_one]
  have habsE : absE u0QC = (((delta : P) : ℝ*ˣ) : ℝ*) := by
    unfold absE
    rw [dif_neg u0QC_ne_zero, u0QC_m, one_mul, hu, psi_u0]
  have hcoe : ((absF u0QC : E0) : QC) = algebraMap ℝ* QC (absE u0QC) := by
    have h := congrArg Subtype.val (eEquiv.apply_symm_apply (absF u0QC))
    have hs : eEquiv.symm (absF u0QC) = absE u0QC := eEquiv.symm_apply_apply _
    have := h.symm
    rwa [hs] at this
  have hcoe2 : ∀ c : E0, (c : QC) ^ 2 = algebraMap ℝ* QC ((eEquiv.symm c) ^ 2) := by
    intro c
    have h : (c : QC) = algebraMap ℝ* QC (eEquiv.symm c) :=
      (congrArg Subtype.val (eEquiv.apply_symm_apply c)).symm
    rw [h, ← map_pow]
  have habi : (a : QC) ^ 2 + (b : QC) ^ 2 = 1 := by
    have hca : (a : QC) = algebraMap ℝ* QC (eEquiv.symm a) :=
      (congrArg Subtype.val (eEquiv.apply_symm_apply a)).symm
    have hcb : (b : QC) = algebraMap ℝ* QC (eEquiv.symm b) :=
      (congrArg Subtype.val (eEquiv.apply_symm_apply b)).symm
    rw [hca, hcb] at hz
    have hnormhz := congrArg QuadraticAlgebra.norm hz
    rw [u0QC_norm] at hnormhz
    have hef : eEquiv.symm a ^ 2 + eEquiv.symm b ^ 2 = 1 := by
      rcases hi_eq with hi | hi
      · rw [hi] at hnormhz
        simpa [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_add,
          QuadraticAlgebra.im_add, QuadraticAlgebra.omega_re, QuadraticAlgebra.omega_im, pow_two]
          using hnormhz.symm
      · rw [hi] at hnormhz
        simpa [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_add,
          QuadraticAlgebra.im_add, QuadraticAlgebra.omega_re, QuadraticAlgebra.omega_im,
          QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, pow_two] using hnormhz.symm
    rw [hcoe2 a, hcoe2 b, ← map_add, hef, map_one]
  have hδ2 : absE u0QC ^ 2 = 1 := by
    have h := habsz
    rw [hcoe, ← map_pow, habi] at h
    have h1 : (1 : QC) = algebraMap ℝ* QC 1 := (map_one _).symm
    rw [h1] at h
    exact QuadraticAlgebra.algebraMap_injective h
  rw [habsE] at hδ2
  have hδgt : 1 < (((delta : P) : ℝ*ˣ) : ℝ*) ^ 2 := by
    have := one_lt_mul_of_lt_of_le one_lt_delta one_lt_delta.le
    rwa [pow_two]
  linarith [hδ2, hδgt]

end

end Task

/-- The merged statement is our `Claim` verbatim, so the refutation applies directly. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264952.main) := fun h => Task.claim_fails h
