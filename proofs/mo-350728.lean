import OMAStatements.S_mo_350728
import Mathlib

open MeasureTheory intervalIntegral

namespace Src.S_mo_350728

open MeasureTheory intervalIntegral

noncomputable def leftModulus (f : ℝ → ℝ) (x : ℝ) (e : Set.Ioi (0 : ℝ)) :
    ENNReal :=
  sSup (ENNReal.ofReal '' {d : ℝ | 0 ≤ d ∧
    ∀ r : ℝ, 0 < r → r ≤ d →
      (∫ t in (x - r)..x, |f t - f x| ∂volume) / r ≤ e.1})

noncomputable def rightModulus (f : ℝ → ℝ) (x : ℝ) (e : Set.Ioi (0 : ℝ)) :
    ENNReal :=
  sSup (ENNReal.ofReal '' {d : ℝ | 0 ≤ d ∧
    ∀ r : ℝ, 0 < r → r ≤ d →
      (∫ t in x..(x + r), |f t - f x| ∂volume) / r ≤ e.1})

def Claim : Prop :=
    ¬ (∀ f g : ℝ → ℝ,
      LocallyIntegrable f volume →
      LocallyIntegrable g volume →
      (∀ᵐ x ∂volume, ∀ e : Set.Ioi (0 : ℝ), leftModulus f x e = leftModulus g x e) →
      (∀ᵐ x ∂volume, ∀ e : Set.Ioi (0 : ℝ), rightModulus f x e = rightModulus g x e) →
      ∃ c : ℝ → ℝ,
        (∃ a : ℝ, ∀ᵐ x ∂volume, c x = a) ∧
          ((∀ᵐ x ∂volume, f x = g x + c x) ∨
           (∀ᵐ x ∂volume, f x = -g x + c x))) 

end Src.S_mo_350728

namespace Src.S_mo_350728

noncomputable def h1 : ℝ → ℝ := fun t =>
  if 0 < t ∧ t < 1 then (1 - t) ^ (-(2:ℝ)/3) else 0

noncomputable def h2 : ℝ → ℝ := fun t => h1 (11 - t)

noncomputable def f : ℝ → ℝ := fun t => h1 t + h2 t

noncomputable def g : ℝ → ℝ := fun t => h1 t - h2 t

lemma h1_nonneg : ∀ t, 0 ≤ h1 t := by
  intro t
  unfold h1
  split_ifs with h
  · exact Real.rpow_nonneg (le_of_lt (sub_pos.mpr h.2)) _
  · exact le_refl 0

lemma h2_nonneg : ∀ t, 0 ≤ h2 t := by
  intro t
  exact h1_nonneg (11 - t)

lemma h1_support : Function.support h1 ⊆ Set.Ioc 0 1 := by
  intro t ht
  by_cases h : 0 < t ∧ t < 1
  · exact ⟨h.1, le_of_lt h.2⟩
  · exfalso
    apply ht
    simp [h1, h]

lemma h2_support : Function.support h2 ⊆ Set.Ioc 10 11 := by
  intro t ht
  have hmem : 11 - t ∈ Function.support h1 := by
    exact ht
  have hc : 0 < 11 - t ∧ 11 - t < 1 := by
    by_cases h : 0 < 11 - t ∧ 11 - t < 1
    · exact h
    · exfalso
      apply hmem
      change h1 (11 - t) = 0
      unfold h1
      exact if_neg h
  exact ⟨by linarith, by linarith⟩

lemma h1_eq_zero_of_not {t : ℝ} (h : ¬ (0 < t ∧ t < 1)) : h1 t = 0 := by
  unfold h1
  exact if_neg h

lemma h1_zero_outside {t : ℝ} (ht : t ∉ Set.Icc 0 1) : h1 t = 0 := by
  apply h1_eq_zero_of_not
  intro h
  apply ht
  exact ⟨le_of_lt h.1, le_of_lt h.2⟩

lemma h1_zero_of_one_lt {t : ℝ} (ht : 1 < t) : h1 t = 0 := by
  apply h1_zero_outside
  intro hc
  linarith [hc.2]

lemma h2_eq_zero_of_lt_ten {t : ℝ} (ht : t < 10) : h2 t = 0 := by
  apply h1_zero_outside
  intro hc
  linarith [hc.2]

lemma h1_integrable : Integrable h1 volume := by
  have hrpow : IntervalIntegrable (fun u : ℝ => u ^ (-(2:ℝ)/3)) volume 0 1 :=
    intervalIntegrable_rpow' (by norm_num)
  have hcomp := hrpow.comp_sub_left 1 (by finiteness)
  have hcomp' : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-(2:ℝ)/3)) volume 0 1 := by
    simpa using hcomp.symm
  have hIoo : IntegrableOn (fun t : ℝ => (1 - t) ^ (-(2:ℝ)/3)) (Set.Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hcomp'
  have hIoo' : IntegrableOn h1 (Set.Ioo 0 1) volume := by
    apply hIoo.congr_fun ?_ measurableSet_Ioo
    intro t ht
    simp [h1, ht.1, ht.2]
  have hIcc : IntegrableOn h1 (Set.Icc 0 1) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioo).mpr hIoo'
  apply hIcc.integrable_of_forall_notMem_eq_zero
  intro t ht
  exact h1_zero_outside ht

lemma h2_integrable : Integrable h2 volume := by
  have hint : IntervalIntegrable h1 volume 0 1 := h1_integrable.intervalIntegrable
  have hcomp := hint.comp_sub_left 11 (by finiteness)
  have hcomp' : IntervalIntegrable h2 volume 10 11 := by
    have hsymm := hcomp.symm
    norm_num at hsymm
    exact hsymm
  have hIoo : IntegrableOn h2 (Set.Ioo 10 11) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hcomp'
  have hIcc : IntegrableOn h2 (Set.Icc 10 11) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioo).mpr hIoo
  apply hIcc.integrable_of_forall_notMem_eq_zero
  intro t ht
  apply h1_zero_outside
  intro hc
  apply ht
  exact ⟨by linarith [hc.2], by linarith [hc.1]⟩

lemma h1_pos_of_mem {x : ℝ} (hx : 0 < x ∧ x < 1) : 0 < h1 x := by
  have hxval : h1 x = (1 - x) ^ (-(2:ℝ)/3) := by simp [h1, hx.1, hx.2]
  rw [hxval]
  exact Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _

lemma h2_pos_of_mem {x : ℝ} (hx : 10 < x ∧ x < 11) : 0 < h2 x := by
  apply h1_pos_of_mem
  constructor <;> linarith

lemma f_integrable : Integrable f volume := h1_integrable.add h2_integrable

lemma g_integrable : Integrable g volume := h1_integrable.sub h2_integrable


lemma h1_integral : (∫ t in (0:ℝ)..1, h1 t ∂volume) = 3 := by
  have hcongr : (∫ t in (0:ℝ)..1, h1 t ∂volume) =
      ∫ t in (0:ℝ)..1, (1 - t) ^ (-(2:ℝ)/3) ∂volume := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    rw [Set.uIoo_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    simp [h1, ht.1, ht.2]
  have hcomp : (∫ t in (0:ℝ)..1, (1 - t) ^ (-(2:ℝ)/3) ∂volume) =
      ∫ u in (0:ℝ)..1, u ^ (-(2:ℝ)/3) ∂volume := by
    have h := integral_comp_sub_left (fun u : ℝ => u ^ (-(2:ℝ)/3)) 1 (a := 0) (b := 1)
    simpa using h
  rw [hcongr, hcomp, integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(2:ℝ)/3))]
  norm_num [Real.zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0)]

lemma h2_integral : (∫ t in (10:ℝ)..11, h2 t ∂volume) = 3 := by
  have hcomp : (∫ t in (10:ℝ)..11, h2 t ∂volume) =
      ∫ u in (0:ℝ)..1, h1 u ∂volume := by
    have h := integral_comp_sub_left h1 11 (a := 10) (b := 11)
    rw [show (11:ℝ) - 11 = 0 by norm_num, show (11:ℝ) - 10 = 1 by norm_num] at h
    exact h
  rw [hcomp]
  exact h1_integral

lemma intervalIntegral_le_of_support_subset {h : ℝ → ℝ} (hh : Integrable h volume)
    (hnn : ∀ t, 0 ≤ h t) {A B : ℝ} (hsupp : Function.support h ⊆ Set.Ioc A B)
    (a b : ℝ) (hab : a ≤ b) :
    (∫ t in a..b, h t ∂volume) ≤ ∫ t in A..B, h t ∂volume := by
  rw [intervalIntegral.integral_of_le hab]
  have hle := setIntegral_le_integral (s := Set.Ioc a b) hh
    (Filter.Eventually.of_forall hnn)
  have heq := integral_eq_integral_of_support_subset (μ := volume) (f := h) (a := A) (b := B) hsupp
  exact hle.trans_eq heq.symm

lemma abs_add_sub_le {u v a : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) :
    |u + v - a| ≤ a + u + v ∧ |u - v - a| ≤ a + u + v := by
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

lemma h1_mul_sub {x : ℝ} (hx : 0 < x ∧ x < 1) :
    (1 - x) * h1 x = (1 - x) ^ ((1:ℝ)/3) := by
  let s := 1 - x
  have hs : 0 < s := sub_pos.mpr hx.2
  have hxval : h1 x = s ^ (-(2:ℝ)/3) := by simp [h1, hx.1, hx.2, s]
  change s * h1 x = s ^ ((1:ℝ)/3)
  rw [hxval, mul_comm, ← Real.rpow_add_one hs.ne']
  congr 1
  norm_num

lemma integral_bound {u : ℝ → ℝ} (hu : Integrable u volume) (x r a : ℝ) (hr : 0 < r)
    (hpoint : ∀ t ∈ Set.Icc x (x + r), |u t - a| ≤ a + h1 t + h2 t) :
    (∫ t in x..x + r, |u t - a| ∂volume) ≤ a * r + 6 := by
  have hxle : x ≤ x + r := by linarith
  have hintU : IntervalIntegrable (fun t : ℝ => |u t - a|) volume x (x + r) :=
    (hu.intervalIntegrable.sub intervalIntegrable_const).abs
  have hintB : IntervalIntegrable (fun t : ℝ => a + h1 t + h2 t) volume x (x + r) :=
    (intervalIntegrable_const.add h1_integrable.intervalIntegrable).add
      h2_integrable.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hxle hintU hintB hpoint
  have hBint : (∫ t in x..x + r, (a + h1 t + h2 t) ∂volume) =
      a * r + (∫ t in x..x + r, h1 t ∂volume) + ∫ t in x..x + r, h2 t ∂volume := by
    rw [integral_add (intervalIntegrable_const.add h1_integrable.intervalIntegrable)
        h2_integrable.intervalIntegrable,
      integral_add intervalIntegrable_const h1_integrable.intervalIntegrable,
      intervalIntegral.integral_const]
    simp [sub_add_cancel, smul_eq_mul, mul_comm]
  have h1le := intervalIntegral_le_of_support_subset h1_integrable h1_nonneg h1_support x (x + r) hxle
  have h2le := intervalIntegral_le_of_support_subset h2_integrable h2_nonneg h2_support x (x + r) hxle
  rw [h1_integral] at h1le
  rw [h2_integral] at h2le
  calc
    (∫ t in x..x + r, |u t - a| ∂volume) ≤ ∫ t in x..x + r, (a + h1 t + h2 t) ∂volume := hmono
    _ = a * r + (∫ t in x..x + r, h1 t ∂volume) + ∫ t in x..x + r, h2 t ∂volume := hBint
    _ ≤ a * r + 3 + 3 := by linarith
    _ = a * r + 6 := by ring

lemma h1_integral_right {x : ℝ} (hx : 0 ≤ x ∧ x < 1) :
    (∫ t in x..1, h1 t ∂volume) = 3 * (1 - x) ^ ((1:ℝ)/3) := by
  have hcongr : (∫ t in x..1, h1 t ∂volume) =
      ∫ t in x..1, (1 - t) ^ (-(2:ℝ)/3) ∂volume := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    rw [Set.uIoo_of_le hx.2.le] at ht
    have ht0 : 0 < t := lt_of_le_of_lt hx.1 ht.1
    simp [h1, ht0, ht.2]
  have hcomp : (∫ t in x..1, (1 - t) ^ (-(2:ℝ)/3) ∂volume) =
      ∫ u in (0:ℝ)..(1 - x), u ^ (-(2:ℝ)/3) ∂volume := by
    have h := integral_comp_sub_left (fun u : ℝ => u ^ (-(2:ℝ)/3)) 1 (a := x) (b := 1)
    rw [show (1:ℝ) - 1 = 0 by norm_num] at h
    exact h
  rw [hcongr, hcomp, integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(2:ℝ)/3))]
  have hs : 0 < 1 - x := sub_pos.mpr hx.2
  norm_num [Real.zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0)]
  rw [div_eq_iff (by norm_num : (1:ℝ)/3 ≠ 0)]
  ring

lemma h1_deviation_integral {x : ℝ} (hx : 0 < x ∧ x < 1) :
    (∫ t in x..1, |h1 t - h1 x| ∂volume) = 2 * (1 - x) ^ ((1:ℝ)/3) := by
  let s := 1 - x
  have hs : 0 < s := sub_pos.mpr hx.2
  have hcongr : (∫ t in x..1, |h1 t - h1 x| ∂volume) =
      ∫ t in x..1, (h1 t - h1 x) ∂volume := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    rw [Set.uIoo_of_le hx.2.le] at ht
    have ht0 : 0 < t := lt_trans hx.1 ht.1
    have hle : h1 x ≤ h1 t := by
      have hxval : h1 x = s ^ (-(2:ℝ)/3) := by simp [h1, hx.1, hx.2, s]
      have htval : h1 t = (1 - t) ^ (-(2:ℝ)/3) := by simp [h1, ht0, ht.2]
      rw [hxval, htval]
      apply Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht.2)
      · dsimp [s]
        linarith [ht.1]
      · norm_num
    exact abs_of_nonneg (sub_nonneg.mpr hle)
  have hprod : s * h1 x = s ^ ((1:ℝ)/3) := by
    have hxval : h1 x = s ^ (-(2:ℝ)/3) := by simp [h1, hx.1, hx.2, s]
    rw [hxval, mul_comm]
    rw [← Real.rpow_add_one hs.ne']
    congr 1
    norm_num
  rw [hcongr, integral_sub h1_integrable.intervalIntegrable intervalIntegrable_const,
    h1_integral_right ⟨le_of_lt hx.1, hx.2⟩]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  have : (1 - x) * h1 x = s ^ ((1:ℝ)/3) := hprod
  change 3 * s ^ ((1:ℝ)/3) - (1 - x) * h1 x = 2 * s ^ ((1:ℝ)/3)
  rw [this]
  ring

lemma leftModulus_comp_sub_left (u : ℝ → ℝ) (c x : ℝ) (e : Set.Ioi (0:ℝ)) :
    leftModulus u x e = rightModulus (fun t => u (c - t)) (c - x) e := by
  have hint : ∀ r : ℝ, (∫ t in x - r..x, |u t - u x| ∂volume) =
      ∫ t in (c - x)..(c - x) + r, |u (c - t) - u (c - (c - x))| ∂volume := by
    intro r
    have h := integral_comp_sub_left (fun t : ℝ => |u t - u x|) c (a := c - x) (b := c - x + r)
    rw [show c - (c - x + r) = x - r by ring, show c - (c - x) = x by ring] at h
    rw [show c - (c - x) = x by ring]
    exact h.symm
  have hset : {d : ℝ | 0 ≤ d ∧ ∀ r : ℝ, 0 < r → r ≤ d →
      (∫ t in (x - r)..x, |u t - u x| ∂volume) / r ≤ e.1} =
      {d : ℝ | 0 ≤ d ∧ ∀ r : ℝ, 0 < r → r ≤ d →
      (∫ t in (c - x)..((c - x) + r), |(fun s => u (c - s)) t - (fun s => u (c - s)) (c - x)| ∂volume) / r ≤ e.1} := by
    ext d
    simp only [Set.mem_setOf_eq]
    apply and_congr_right
    intro hd
    apply forall_congr'
    intro r
    apply forall_congr'
    intro hr
    apply forall_congr'
    intro hrd
    rw [hint r]
  unfold leftModulus rightModulus
  rw [hset]

lemma leftModulus_congr_integrand {u v : ℝ → ℝ} {x : ℝ} (e : Set.Ioi (0:ℝ))
    (h : ∀ t, t ≤ x → |u t - u x| = |v t - v x|) :
    leftModulus u x e = leftModulus v x e := by
  have hset : {d : ℝ | 0 ≤ d ∧ ∀ r : ℝ, 0 < r → r ≤ d →
      (∫ t in (x - r)..x, |u t - u x| ∂volume) / r ≤ e.1} =
      {d : ℝ | 0 ≤ d ∧ ∀ r : ℝ, 0 < r → r ≤ d →
      (∫ t in (x - r)..x, |v t - v x| ∂volume) / r ≤ e.1} := by
    ext d
    simp only [Set.mem_setOf_eq]
    apply and_congr_right
    intro hd
    apply forall_congr'
    intro r
    apply forall_congr'
    intro hr
    apply forall_congr'
    intro hrd
    have hint : (∫ t in x - r..x, |u t - u x| ∂volume) =
        ∫ t in x - r..x, |v t - v x| ∂volume := by
      apply intervalIntegral.integral_congr
      intro t ht
      apply h t
      rw [Set.uIcc_of_le (by linarith : x - r ≤ x)] at ht
      exact ht.2
    rw [hint]
  unfold leftModulus
  rw [hset]

lemma rightModulus_congr_integrand {u v : ℝ → ℝ} {x : ℝ} (e : Set.Ioi (0:ℝ))
    (h : ∀ t, x ≤ t → |u t - u x| = |v t - v x|) :
    rightModulus u x e = rightModulus v x e := by
  have hset : {d : ℝ | 0 ≤ d ∧ ∀ r : ℝ, 0 < r → r ≤ d →
      (∫ t in x..(x + r), |u t - u x| ∂volume) / r ≤ e.1} =
      {d : ℝ | 0 ≤ d ∧ ∀ r : ℝ, 0 < r → r ≤ d →
      (∫ t in x..(x + r), |v t - v x| ∂volume) / r ≤ e.1} := by
    ext d
    simp only [Set.mem_setOf_eq]
    apply and_congr_right
    intro hd
    apply forall_congr'
    intro r
    apply forall_congr'
    intro hr
    apply forall_congr'
    intro hrd
    have hint : (∫ t in x..x + r, |u t - u x| ∂volume) =
        ∫ t in x..x + r, |v t - v x| ∂volume := by
      apply intervalIntegral.integral_congr
      intro t ht
      apply h t
      rw [Set.uIcc_of_le (by linarith : x ≤ x + r)] at ht
      exact ht.1
    rw [hint]
  unfold rightModulus
  rw [hset]

lemma rightModulus_neg (u : ℝ → ℝ) (x : ℝ) (e : Set.Ioi (0:ℝ)) :
    rightModulus (fun t => - u t) x e = rightModulus u x e := by
  apply rightModulus_congr_integrand e
  intro t ht
  rw [show -u t - -u x = -(u t - u x) by ring, abs_neg]

lemma modulus_set_equiv {A B : ℝ → ℝ} {e d0 s a : ℝ}
    (hs0 : 0 < s) (hsd : s < d0)
    (hsmall : ∀ r, 0 < r → r < d0 → A r = B r)
    (hAs : A s = 2 * a)
    (hlater : ∀ r, d0 ≤ r → A r < 2 * a ∧ B r < 2 * a) :
    ∀ d, (0 ≤ d ∧ ∀ r, 0 < r → r ≤ d → A r ≤ e) ↔
      (0 ≤ d ∧ ∀ r, 0 < r → r ≤ d → B r ≤ e) := by
  intro d
  by_cases hdlt : d < d0
  · apply and_congr_right
    intro hd
    apply forall_congr'
    intro r
    apply forall_congr'
    intro hr
    apply forall_congr'
    intro hrd
    rw [hsmall r hr (lt_of_le_of_lt hrd hdlt)]
  · have hd0 : d0 ≤ d := not_lt.mp hdlt
    have hdpos : 0 ≤ d := le_trans (le_of_lt (lt_trans hs0 hsd)) hd0
    have hA : (∀ r, 0 < r → r < d0 → A r ≤ e) →
        (0 ≤ d ∧ ∀ r, 0 < r → r ≤ d → A r ≤ e) := by
      intro Q
      refine ⟨hdpos, ?_⟩
      intro r hr hrd
      by_cases hlt : r < d0
      · exact Q r hr hlt
      · have hl := (hlater r (not_lt.mp hlt)).1
        have hs := Q s hs0 hsd
        rw [hAs] at hs
        linarith
    have hB : (∀ r, 0 < r → r < d0 → B r ≤ e) →
        (0 ≤ d ∧ ∀ r, 0 < r → r ≤ d → B r ≤ e) := by
      intro Q
      refine ⟨hdpos, ?_⟩
      intro r hr hrd
      by_cases hlt : r < d0
      · exact Q r hr hlt
      · have hl := (hlater r (not_lt.mp hlt)).2
        have hs := Q s hs0 hsd
        have hAs' : B s = 2 * a := by rw [← hsmall s hs0 hsd]; exact hAs
        rw [hAs'] at hs
        linarith
    constructor
    · intro P
      apply hB
      intro r hr hlt
      rw [← hsmall r hr hlt]
      exact P.2 r hr (le_trans hlt.le hd0)
    · intro P
      apply hA
      intro r hr hlt
      rw [hsmall r hr hlt]
      exact P.2 r hr (le_trans hlt.le hd0)

lemma right_eq_block1 {x : ℝ} (hx : 0 < x ∧ x < 1) (e : Set.Ioi (0:ℝ)) :
    rightModulus f x e = rightModulus g x e := by
  let A : ℝ → ℝ := fun r => (∫ t in x..x + r, |f t - f x| ∂volume) / r
  let B : ℝ → ℝ := fun r => (∫ t in x..x + r, |g t - g x| ∂volume) / r
  have hs : 0 < 1 - x := sub_pos.mpr hx.2
  have hsd : 1 - x < 10 - x := by linarith
  have hxval : h1 x = (1 - x) ^ (-(2:ℝ)/3) := by simp [h1, hx.1, hx.2]
  have h1xpos : 0 < h1 x := by
    rw [hxval]
    exact Real.rpow_pos_of_pos hs _
  have ha1 : 1 ≤ h1 x := by
    rw [hxval]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs (by linarith [hx.1]) (by norm_num)
  have h2x : h2 x = 0 := h2_eq_zero_of_lt_ten (by linarith [hx.2])
  have hfx : f x = h1 x := by simp [f, h2x]
  have hgx : g x = h1 x := by simp [g, h2x]
  have hsmall : ∀ r, 0 < r → r < 10 - x → A r = B r := by
    intro r hr hlt
    dsimp [A, B]
    apply congrArg (· / r)
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp
    rw [Set.uIcc_of_le (by linarith : x ≤ x + r)] at ht
    have ht10 : t < 10 := by linarith [ht.2]
    have h2t := h2_eq_zero_of_lt_ten ht10
    have hfgt : f t = g t := by simp [f, g, h2t]
    have hfgx : f x = g x := by simp [f, g, h2x]
    rw [hfgt, hfgx]
  have hAs : A (1 - x) = 2 * h1 x := by
    dsimp [A]
    rw [show x + (1 - x) = 1 by ring]
    have hcongr : (∫ t in x..1, |f t - f x| ∂volume) =
        ∫ t in x..1, |h1 t - h1 x| ∂volume := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp
      rw [Set.uIcc_of_le hx.2.le] at ht
      have ht10 : t < 10 := by linarith [ht.2]
      have h2t := h2_eq_zero_of_lt_ten ht10
      have hf1 : f t = h1 t := by simp [f, h2t]
      have hfx1 : f x = h1 x := hfx
      rw [hf1, hfx1]
    rw [hcongr, h1_deviation_integral hx, div_eq_iff hs.ne']
    calc
      2 * (1 - x) ^ ((1:ℝ)/3) = 2 * ((1 - x) * h1 x) := by rw [h1_mul_sub hx]
      _ = 2 * h1 x * (1 - x) := by ring
  have hlater : ∀ r, 10 - x ≤ r → A r < 2 * h1 x ∧ B r < 2 * h1 x := by
    intro r hrd
    have hr : 0 < r := lt_of_lt_of_le (by linarith : (0:ℝ) < 10 - x) hrd
    have h6 : 6 / r < 1 := by
      rw [div_lt_one hr]
      linarith [hx.2, hrd]
    have hdiv : ∀ u : ℝ → ℝ, Integrable u volume →
        (∀ t ∈ Set.Icc x (x + r), |u t - h1 x| ≤ h1 x + h1 t + h2 t) →
        (∫ t in x..x + r, |u t - h1 x| ∂volume) / r < 2 * h1 x := by
      intro u hu hpoint
      have hbound := integral_bound hu x r (h1 x) hr hpoint
      have hle : (∫ t in x..x + r, |u t - h1 x| ∂volume) / r ≤ h1 x + 6 / r := by
        rw [div_le_iff₀ hr]
        calc
          (∫ t in x..x + r, |u t - h1 x| ∂volume) ≤ h1 x * r + 6 := hbound
          _ = (h1 x + 6 / r) * r := by
            rw [add_mul, div_mul_cancel₀ _ hr.ne']
      exact lt_of_le_of_lt hle (by linarith)
    have hpointF : ∀ t ∈ Set.Icc x (x + r), |f t - h1 x| ≤ h1 x + h1 t + h2 t := by
      intro t ht
      have hle := (abs_add_sub_le (h1_nonneg t) (h2_nonneg t) (le_of_lt h1xpos)).1
      exact hle
    have hpointG : ∀ t ∈ Set.Icc x (x + r), |g t - h1 x| ≤ h1 x + h1 t + h2 t := by
      intro t ht
      have hle := (abs_add_sub_le (h1_nonneg t) (h2_nonneg t) (le_of_lt h1xpos)).2
      exact hle
    constructor
    · dsimp [A]
      rw [hfx]
      exact hdiv f f_integrable hpointF
    · dsimp [B]
      rw [hgx]
      exact hdiv g g_integrable hpointG
  have hset := modulus_set_equiv (e := e.1) hs hsd hsmall hAs hlater
  have hseteq : {d : ℝ | 0 ≤ d ∧ ∀ r : ℝ, 0 < r → r ≤ d →
      (∫ t in x..(x + r), |f t - f x| ∂volume) / r ≤ e.1} =
      {d : ℝ | 0 ≤ d ∧ ∀ r : ℝ, 0 < r → r ≤ d →
      (∫ t in x..(x + r), |g t - g x| ∂volume) / r ≤ e.1} := by
    ext d
    exact hset d
  unfold rightModulus
  rw [hseteq]

lemma left_eq_block1 {x : ℝ} (hx : 0 < x ∧ x < 1) (e : Set.Ioi (0:ℝ)) :
    leftModulus f x e = leftModulus g x e := by
  apply leftModulus_congr_integrand e
  intro t ht
  have ht10 : t < 10 := by linarith [ht, hx.2]
  have h2t := h2_eq_zero_of_lt_ten ht10
  have h2x := h2_eq_zero_of_lt_ten (by linarith [hx.2] : x < 10)
  have hfgt : f t = g t := by simp [f, g, h2t]
  have hfgx : f x = g x := by simp [f, g, h2x]
  rw [hfgt, hfgx]

lemma left_eq_block2 {x : ℝ} (hx : 10 < x ∧ x < 11) (e : Set.Ioi (0:ℝ)) :
    leftModulus f x e = leftModulus g x e := by
  have hR : 0 < 11 - x ∧ 11 - x < 1 := by
    constructor <;> linarith
  have hright := right_eq_block1 hR e
  have h2R : ∀ t : ℝ, h2 (11 - t) = h1 t := by
    intro t
    dsimp [h2]
    congr 1
    ring
  have hfR : (fun t : ℝ => f (11 - t)) = f := by
    funext t
    change h1 (11 - t) + h2 (11 - t) = h1 t + h2 t
    rw [h2R t]
    change h2 t + h1 t = h1 t + h2 t
    exact add_comm _ _
  have hgR : (fun t : ℝ => g (11 - t)) = (fun t : ℝ => - g t) := by
    funext t
    change h1 (11 - t) - h2 (11 - t) = -(h1 t - h2 t)
    rw [h2R t]
    change h2 t - h1 t = -(h1 t - h2 t)
    ring
  calc
    leftModulus f x e = rightModulus (fun t : ℝ => f (11 - t)) (11 - x) e :=
      leftModulus_comp_sub_left f 11 x e
    _ = rightModulus f (11 - x) e := by rw [hfR]
    _ = rightModulus g (11 - x) e := hright
    _ = rightModulus (fun t : ℝ => g (11 - t)) (11 - x) e := by
      rw [hgR]
      exact (rightModulus_neg g (11 - x) e).symm
    _ = leftModulus g x e := (leftModulus_comp_sub_left g 11 x e).symm

lemma right_eq_block2 {x : ℝ} (hx : 10 < x ∧ x < 11) (e : Set.Ioi (0:ℝ)) :
    rightModulus f x e = rightModulus g x e := by
  apply rightModulus_congr_integrand e
  intro t ht
  have ht1 : 1 < t := by linarith [ht, hx.1]
  have h1t := h1_zero_of_one_lt ht1
  have h1x := h1_zero_of_one_lt (by linarith [hx.1] : 1 < x)
  have hft : f t = h2 t := by simp [f, h1t]
  have hgt : g t = -h2 t := by simp [g, h1t]
  have hfx : f x = h2 x := by simp [f, h1x]
  have hgx : g x = -h2 x := by simp [g, h1x]
  rw [hft, hgt, hfx, hgx, show -h2 t - -h2 x = -(h2 t - h2 x) by ring, abs_neg]

lemma abs_g_eq_f : ∀ t, |g t| = f t := by
  intro t
  have hdis : h1 t = 0 ∨ h2 t = 0 := by
    by_cases h : 0 < t ∧ t < 1
    · exact Or.inr (h2_eq_zero_of_lt_ten (by linarith [h.2]))
    · exact Or.inl (h1_eq_zero_of_not h)
  rcases hdis with h | h
  · have hnn := h2_nonneg t
    simp [f, g, h, abs_of_nonneg hnn]
  · have hnn := h1_nonneg t
    simp [f, g, h, abs_of_nonneg hnn]

lemma outside_eq {x : ℝ} (hx : ¬ (0 < x ∧ x < 1) ∧ ¬ (10 < x ∧ x < 11)) (e : Set.Ioi (0:ℝ)) :
    leftModulus f x e = leftModulus g x e ∧ rightModulus f x e = rightModulus g x e := by
  have h1x := h1_eq_zero_of_not hx.1
  have h2x : h2 x = 0 := by
    apply h1_eq_zero_of_not
    intro hc
    apply hx.2
    constructor <;> linarith
  have hfx : f x = 0 := by simp [f, h1x, h2x]
  have hgx : g x = 0 := by simp [g, h1x, h2x]
  have hpoint : ∀ t, |f t - f x| = |g t - g x| := by
    intro t
    rw [hfx, hgx, sub_zero, sub_zero]
    have hnn : 0 ≤ f t := add_nonneg (h1_nonneg t) (h2_nonneg t)
    rw [abs_of_nonneg hnn, abs_g_eq_f t]
  exact ⟨leftModulus_congr_integrand e (fun t ht => hpoint t),
    rightModulus_congr_integrand e (fun t ht => hpoint t)⟩

lemma left_eq_all (x : ℝ) (e : Set.Ioi (0:ℝ)) : leftModulus f x e = leftModulus g x e := by
  by_cases h1 : 0 < x ∧ x < 1
  · exact left_eq_block1 h1 e
  · by_cases h2 : 10 < x ∧ x < 11
    · exact left_eq_block2 h2 e
    · exact (outside_eq ⟨h1, h2⟩ e).1

lemma right_eq_all (x : ℝ) (e : Set.Ioi (0:ℝ)) : rightModulus f x e = rightModulus g x e := by
  by_cases h1 : 0 < x ∧ x < 1
  · exact right_eq_block1 h1 e
  · by_cases h2 : 10 < x ∧ x < 11
    · exact right_eq_block2 h2 e
    · exact (outside_eq ⟨h1, h2⟩ e).2

lemma exists_mem_of_ae_of_measure_pos {P : ℝ → Prop} {s : Set ℝ} (hs : 0 < volume s)
    (h : ∀ᵐ x ∂volume, P x) : ∃ x ∈ s, P x := by
  by_contra hc
  push_neg at hc
  have hsub : s ⊆ {x : ℝ | ¬ P x} := fun x hx => hc x hx
  have hn := measure_mono_null hsub (ae_iff.mp h)
  rw [hn] at hs
  exact lt_irrefl 0 hs

end Src.S_mo_350728

open Src.S_mo_350728

theorem Task.claim_holds : Src.S_mo_350728.Claim := by
  unfold Claim
  intro himp
  have hleft : ∀ᵐ x ∂volume, ∀ e : Set.Ioi (0:ℝ), leftModulus f x e = leftModulus g x e :=
    Filter.Eventually.of_forall fun x e => left_eq_all x e
  have hright : ∀ᵐ x ∂volume, ∀ e : Set.Ioi (0:ℝ), rightModulus f x e = rightModulus g x e :=
    Filter.Eventually.of_forall fun x e => right_eq_all x e
  rcases himp f g f_integrable.locallyIntegrable g_integrable.locallyIntegrable hleft hright with
    ⟨c, hc, hcase⟩
  rcases hc with ⟨a, hca⟩
  have hpos1 : 0 < volume (Set.Ioo (0:ℝ) 1) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hpos2 : 0 < volume (Set.Ioo (10:ℝ) 11) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  rcases hcase with hplus | hminus
  · have hcomb : ∀ᵐ x ∂volume, f x = g x + a := by
      filter_upwards [hplus, hca] with x hx hcx
      rw [hx, hcx]
    rcases exists_mem_of_ae_of_measure_pos hpos1 hcomb with ⟨x, hxI, hxeq⟩
    have h2x := h2_eq_zero_of_lt_ten (by linarith [hxI.2] : x < 10)
    have hfx : f x = h1 x := by simp [f, h2x]
    have hgx : g x = h1 x := by simp [g, h2x]
    have ha0 : a = 0 := by
      rw [hfx, hgx] at hxeq
      linarith
    rcases exists_mem_of_ae_of_measure_pos hpos2 hcomb with ⟨y, hyI, hyeq⟩
    have h1y := h1_zero_of_one_lt (by linarith [hyI.1] : 1 < y)
    have hfy : f y = h2 y := by simp [f, h1y]
    have hgy : g y = -h2 y := by simp [g, h1y]
    have h2pos := h2_pos_of_mem ⟨hyI.1, hyI.2⟩
    rw [hfy, hgy, ha0, add_zero] at hyeq
    linarith
  · have hcomb : ∀ᵐ x ∂volume, f x = -g x + a := by
      filter_upwards [hminus, hca] with x hx hcx
      rw [hx, hcx]
    rcases exists_mem_of_ae_of_measure_pos hpos2 hcomb with ⟨y, hyI, hyeq⟩
    have h1y := h1_zero_of_one_lt (by linarith [hyI.1] : 1 < y)
    have hfy : f y = h2 y := by simp [f, h1y]
    have hgy : g y = -h2 y := by simp [g, h1y]
    have ha0 : a = 0 := by
      rw [hfy, hgy] at hyeq
      linarith
    rcases exists_mem_of_ae_of_measure_pos hpos1 hcomb with ⟨x, hxI, hxeq⟩
    have h2x := h2_eq_zero_of_lt_ten (by linarith [hxI.2] : x < 10)
    have hfx : f x = h1 x := by simp [f, h2x]
    have hgx : g x = h1 x := by simp [g, h2x]
    have h1pos := h1_pos_of_mem ⟨hxI.1, hxI.2⟩
    rw [hfx, hgx, ha0, add_zero] at hxeq
    linarith

namespace Src.S_mo_350728

lemma admissible_left_iff (u : ℝ → ℝ) (x ε : ℝ) (hε : 0 < ε) (d : ℝ) :
    (0 ≤ d ∧ ∀ r ∈ Set.Icc 0 d, (∫ t in Set.Icc (x - r) x, |u t - u x|) / r ≤ ε) ↔
      (0 ≤ d ∧ ∀ r : ℝ, 0 < r → r ≤ d →
        (∫ t in (x - r)..x, |u t - u x| ∂volume) / r ≤ (⟨ε, hε⟩ : Set.Ioi (0:ℝ)).1) := by
  apply and_congr_right
  intro hd
  constructor
  · intro h r hr hrd
    have h' := h r ⟨hr.le, hrd⟩
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)] at h'
    exact h'
  · intro h r hr
    rcases eq_or_lt_of_le hr.1 with h0 | hpos
    · rw [← h0, div_zero]
      exact hε.le
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      exact h r hpos hr.2

lemma admissible_right_iff (u : ℝ → ℝ) (x ε : ℝ) (hε : 0 < ε) (d : ℝ) :
    (0 ≤ d ∧ ∀ r ∈ Set.Icc 0 d, (∫ t in Set.Icc x (x + r), |u t - u x|) / r ≤ ε) ↔
      (0 ≤ d ∧ ∀ r : ℝ, 0 < r → r ≤ d →
        (∫ t in x..(x + r), |u t - u x| ∂volume) / r ≤ (⟨ε, hε⟩ : Set.Ioi (0:ℝ)).1) := by
  apply and_congr_right
  intro hd
  constructor
  · intro h r hr hrd
    have h' := h r ⟨hr.le, hrd⟩
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)] at h'
    exact h'
  · intro h r hr
    rcases eq_or_lt_of_le hr.1 with h0 | hpos
    · rw [← h0, div_zero]
      exact hε.le
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      exact h r hpos hr.2

lemma leftModulus_bridge (u : ℝ → ℝ) (x ε : ℝ) (hε : 0 < ε) :
    OMA.S_mo_350728.leftModulus u x ε = leftModulus u x ⟨ε, hε⟩ := by
  unfold OMA.S_mo_350728.leftModulus OMA.S_mo_350728.admissibleRadius leftModulus
  congr 2
  ext d
  exact admissible_left_iff u x ε hε d

lemma rightModulus_bridge (u : ℝ → ℝ) (x ε : ℝ) (hε : 0 < ε) :
    OMA.S_mo_350728.rightModulus u x ε = rightModulus u x ⟨ε, hε⟩ := by
  unfold OMA.S_mo_350728.rightModulus OMA.S_mo_350728.admissibleRadius rightModulus
  congr 2
  ext d
  exact admissible_right_iff u x ε hε d

end Src.S_mo_350728

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350728.main) := by
  intro hmain
  apply Task.claim_holds
  intro f g hf hg hl hr
  have hboth : ∀ᵐ x ∂volume, ∀ ε : ℝ, 0 < ε →
      OMA.S_mo_350728.leftModulus f x ε = OMA.S_mo_350728.leftModulus g x ε ∧
      OMA.S_mo_350728.rightModulus f x ε = OMA.S_mo_350728.rightModulus g x ε := by
    filter_upwards [hl, hr] with x hlx hrx ε hε
    rw [Src.S_mo_350728.leftModulus_bridge f x ε hε, Src.S_mo_350728.leftModulus_bridge g x ε hε,
      Src.S_mo_350728.rightModulus_bridge f x ε hε, Src.S_mo_350728.rightModulus_bridge g x ε hε]
    exact ⟨hlx ⟨ε, hε⟩, hrx ⟨ε, hε⟩⟩
  obtain ⟨c, hc⟩ := hmain f g hf hg hboth
  exact ⟨fun _ => c, ⟨c, Filter.Eventually.of_forall fun _ => rfl⟩, hc⟩
