import OMAStatements.S_mo_103885

namespace Src.S_mo_103885

open scoped BigOperators

def Claim : Prop :=
    ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ →
      ∃ K : ℕ, 0 < K ∧
        ∀ k : ℕ, K ≤ k →
          ∀ A : ℕ, 0 < A →
            C₁ * Real.exp ((2 ^ k : ℕ) : ℝ) ≤ (A : ℝ) →
            (A : ℝ) ≤ C₂ * Real.exp ((2 ^ k : ℕ) : ℝ) →
            (∀ p : ℕ, Nat.Prime p → p ∣ A → p ≤ 2 ^ k) →
            ∃ y₀ : ℕ, 0 < y₀ ∧ y₀ < A ∧
              ¬ (∃ s : ℕ, s < 2 ^ k ∧
                ∀ p : ℕ, Nat.Prime p →
                  p ∣ (∏ i ∈ Finset.Icc 1 k, (y₀ + A * s + i)) →
                  p ≤ 2 ^ k) 

end Src.S_mo_103885


open Finset Real

private noncomputable def w (n : ℕ) : ℝ := (Real.sqrt (n : ℝ))⁻¹

private theorem sqrt_pow (x : ℝ) (hx : 0 ≤ x) (e : ℕ) :
    Real.sqrt (x ^ e) = (Real.sqrt x) ^ e := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx e), ih, pow_succ]

private theorem w_prod_pow {ι : Type*} (s : Finset ι) (p : ι → ℕ) (e : ι → ℕ) :
    w (∏ i ∈ s, p i ^ e i) = ∏ i ∈ s, (w (p i)) ^ e i := by
  unfold w
  rw [Nat.cast_prod]
  simp_rw [Nat.cast_pow]
  rw [Real.sqrt_prod s (fun i _ => pow_nonneg (Nat.cast_nonneg _) _)]
  simp_rw [sqrt_pow _ (Nat.cast_nonneg _) _]
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← inv_pow]

private theorem inv_sqrt_sub (n : ℕ) (hn : 1 ≤ n) :
    (Real.sqrt (n : ℝ))⁻¹ ≤ 2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) := by
  set a := Real.sqrt (n : ℝ)
  set b := Real.sqrt ((n - 1 : ℕ) : ℝ)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have ha : 0 < a := Real.sqrt_pos.2 hnpos
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb : b ≤ a := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
  have hsum : 0 < a + b := by linarith
  have hsqa : a ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hsqb : b ^ 2 = ((n - 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have h1 : (a - b) * (a + b) = 1 := by
    calc (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
      _ = (n : ℝ) - ((n - 1 : ℕ) : ℝ) := by rw [hsqa, hsqb]
      _ = 1 := by rw [hcast]; ring
  have hdiff : a - b = 1 / (a + b) := eq_one_div_of_mul_eq_one_left h1
  have hle : a + b ≤ 2 * a := by linarith
  have h2 : 1 / (2 * a) ≤ a - b := by
    rw [hdiff]
    exact one_div_le_one_div_of_le hsum hle
  have h3 : a⁻¹ = 2 * (1 / (2 * a)) := by field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 (by norm_num)

private theorem sum_inv_sqrt_le (y : ℕ) :
    ∑ n ∈ Finset.Icc 1 y, (Real.sqrt (n : ℝ))⁻¹ ≤ 2 * Real.sqrt (y : ℝ) := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ y + 1)]
    have hterm := inv_sqrt_sub (y + 1) (by omega)
    have hcast : ((y + 1 - 1 : ℕ) : ℝ) = (y : ℝ) := by simp
    rw [hcast] at hterm
    calc
      ∑ n ∈ Finset.Icc 1 y, (Real.sqrt (n : ℝ))⁻¹ + (Real.sqrt ((y + 1 : ℕ) : ℝ))⁻¹
          ≤ 2 * Real.sqrt (y : ℝ) + 2 * (Real.sqrt ((y + 1 : ℕ) : ℝ) - Real.sqrt (y : ℝ)) :=
            add_le_add ih hterm
      _ = 2 * Real.sqrt ((y + 1 : ℕ) : ℝ) := by ring

private theorem w_nonneg (n : ℕ) : 0 ≤ w n := inv_nonneg.2 (Real.sqrt_nonneg _)

private theorem w_le_three_fourths {p : ℕ} (hp : Nat.Prime p) : w p ≤ 3 / 4 := by
  unfold w
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h2 : (4 / 3 : ℝ) ≤ Real.sqrt (p : ℝ) := h.trans (Real.sqrt_le_sqrt hp2)
  have hpos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hp.pos)
  calc
    (Real.sqrt (p : ℝ))⁻¹ ≤ (4 / 3 : ℝ)⁻¹ := (inv_le_inv₀ hpos (by norm_num)).2 h2
    _ = 3 / 4 := by norm_num

private theorem inv_one_sub_le_exp {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 3 / 4) :
    (1 - r)⁻¹ ≤ Real.exp (4 * r) := by
  have hden : 0 < 1 - r := by linarith
  have hinv : (1 - r)⁻¹ ≤ 4 := by
    have h14 : (1 / 4 : ℝ) ≤ 1 - r := by linarith
    have h := (inv_le_inv₀ hden (by norm_num : (0 : ℝ) < 1 / 4)).2 h14
    norm_num at h
    exact h
  have hlog : Real.log ((1 - r)⁻¹) ≤ (1 - r)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.2 hden)
  have heq : (1 - r)⁻¹ - 1 = r * (1 - r)⁻¹ := by
    field_simp
    ring
  have hle : r * (1 - r)⁻¹ ≤ 4 * r :=
    (mul_le_mul_of_nonneg_left hinv hr0).trans_eq (mul_comm _ _)
  exact Real.le_exp_of_log_le (hlog.trans (heq.trans_le hle))

private theorem geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (B : ℕ) :
    ∑ e ∈ Finset.range (B + 1), r ^ e ≤ (1 - r)⁻¹ := by
  have hne : r ≠ 1 := ne_of_lt hr1
  rw [geom_sum_eq hne]
  have hden : 0 < 1 - r := sub_pos.2 hr1
  have hrew : (r ^ (B + 1) - 1) / (r - 1) = (1 - r ^ (B + 1)) / (1 - r) := by
    have h1 : r ^ (B + 1) - 1 = -(1 - r ^ (B + 1)) := by ring
    have h2 : r - 1 = -(1 - r) := by ring
    rw [h1, h2, neg_div_neg_eq]
  rw [hrew]
  have hnum2 : 1 - r ^ (B + 1) ≤ 1 := by
    have hpow : 0 ≤ r ^ (B + 1) := pow_nonneg hr0 _
    linarith
  calc
    (1 - r ^ (B + 1)) / (1 - r) ≤ 1 / (1 - r) :=
      div_le_div_of_nonneg_right hnum2 (le_of_lt hden)
    _ = (1 - r)⁻¹ := one_div _

private theorem prod_factor_le_exp {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    ∏ p ∈ P, (1 - w p)⁻¹ ≤ Real.exp (4 * ∑ p ∈ P, w p) := by
  calc
    ∏ p ∈ P, (1 - w p)⁻¹ ≤ ∏ p ∈ P, Real.exp (4 * w p) := by
      apply Finset.prod_le_prod
      · intro p hp
        have hw := w_le_three_fourths (hP p hp)
        exact inv_nonneg.2 (le_of_lt (by linarith : (0 : ℝ) < 1 - w p))
      · intro p hp
        exact inv_one_sub_le_exp (w_nonneg p) (w_le_three_fourths (hP p hp))
    _ = Real.exp (∑ p ∈ P, 4 * w p) := by rw [← Real.exp_sum]
    _ = Real.exp (4 * ∑ p ∈ P, w p) := by rw [← Finset.mul_sum]

private theorem prod_inv_le_exp (y : ℕ) :
    ∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, (1 - w p)⁻¹ ≤ Real.exp (8 * Real.sqrt (y : ℝ)) := by
  let P := (Finset.Icc 1 y).filter Nat.Prime
  have hP : ∀ p ∈ P, Nat.Prime p := fun p hp => (Finset.mem_filter.1 hp).2
  have hsub : P ⊆ Finset.Icc 1 y := Finset.filter_subset _ _
  have hsum : ∑ p ∈ P, w p ≤ ∑ n ∈ Finset.Icc 1 y, (Real.sqrt (n : ℝ))⁻¹ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro n _ _
    exact w_nonneg n
  have hsum2 : ∑ n ∈ Finset.Icc 1 y, (Real.sqrt (n : ℝ))⁻¹ ≤ 2 * Real.sqrt (y : ℝ) :=
    sum_inv_sqrt_le y
  have hle : ∑ p ∈ P, w p ≤ 2 * Real.sqrt (y : ℝ) := hsum.trans hsum2
  calc
    ∏ p ∈ P, (1 - w p)⁻¹ ≤ Real.exp (4 * ∑ p ∈ P, w p) := prod_factor_le_exp hP
    _ ≤ Real.exp (4 * (2 * Real.sqrt (y : ℝ))) := by
      apply Real.exp_le_exp.2
      exact mul_le_mul_of_nonneg_left hle (by norm_num)
    _ = Real.exp (8 * Real.sqrt (y : ℝ)) := by ring_nf

private theorem smooth_count_le (y X : ℕ) :
    (((Finset.Icc 1 X).filter (fun n => n.primeFactors ⊆ Finset.Icc 1 y)).card : ℝ) ≤
      Real.sqrt (X : ℝ) * ∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, (1 - w p)⁻¹ := by
  set P := (Finset.Icc 1 y).filter Nat.Prime with hPdef
  set T := (Finset.Icc 1 X).filter (fun n => n.primeFactors ⊆ Finset.Icc 1 y) with hTdef
  have hP : ∀ p ∈ P, Nat.Prime p := fun p hp => (Finset.mem_filter.1 hp).2
  have hsup : ∀ n ∈ T, n.factorization.support ⊆ P := by
    intro n hn p hp
    rw [Nat.support_factorization] at hp
    have hp' := Nat.mem_primeFactors.1 hp
    have hpIcc : p ∈ Finset.Icc 1 y := (Finset.mem_filter.1 hn).2 hp
    exact Finset.mem_filter.2 ⟨hpIcc, hp'.1⟩
  have hN : ∀ n ∈ T, (∏ p : ↥P, (p : ℕ) ^ n.factorization p) = n := by
    intro n hn
    have hn0 : n ≠ 0 := by
      have h1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
      omega
    have h := Finsupp.prod_of_support_subset n.factorization (hsup n hn) (fun p e => p ^ e)
      (fun p _ => pow_zero p)
    rw [Nat.prod_factorization_pow_eq_self hn0] at h
    rw [← Finset.prod_subtype P (fun x => Iff.rfl) (fun p => p ^ n.factorization p)]
    exact h.symm
  have hexp : ∀ n ∈ T, ∀ p : ↥P, n.factorization p ≤ X := by
    intro n hn p
    have hn1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
    have hnX := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).2
    have hn0 : n ≠ 0 := by omega
    have hp := hP p.1 p.2
    have hpow : p.1 ^ n.factorization p.1 ≤ n :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd n p.1)
    have h2 : 2 ^ n.factorization p.1 ≤ p.1 ^ n.factorization p.1 :=
      Nat.pow_le_pow_left hp.two_le _
    have hlt : n.factorization p.1 < 2 ^ n.factorization p.1 := Nat.lt_two_pow_self
    exact le_of_lt (lt_of_lt_of_le hlt (le_trans h2 (le_trans hpow hnX)))
  set D := Fintype.piFinset (fun _ : ↥P => Finset.range (X + 1)) with hDdef
  have hmaps : ∀ n ∈ T, (fun p : ↥P => n.factorization p) ∈ D := by
    intro n hn
    rw [hDdef, Fintype.mem_piFinset]
    intro p
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (hexp n hn p))
  have hinj : Set.InjOn (fun (n : ℕ) (p : ↥P) => n.factorization p) ↑T := by
    intro m hm n hn hmn
    have hmN := hN m hm
    have hnN := hN n hn
    have hcong : (∏ p : ↥P, (p : ℕ) ^ m.factorization p) = ∏ p : ↥P, (p : ℕ) ^ n.factorization p := by
      apply Finset.prod_congr rfl
      intro p _
      have := congrFun hmn p
      dsimp at this
      rw [this]
    rw [hmN, hnN] at hcong
    exact hcong
  have himage_sub : T.image (fun n (p : ↥P) => n.factorization p) ⊆ D := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨n, hn, rfl⟩ := hd
    exact hmaps n hn
  have hsum_image : ∑ d ∈ T.image (fun n (p : ↥P) => n.factorization p), w (∏ p : ↥P, (p : ℕ) ^ d p) = ∑ n ∈ T, w n := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hN n hn]
  have hsumD : ∑ n ∈ T, w n ≤ ∑ d ∈ D, w (∏ p : ↥P, (p : ℕ) ^ d p) := by
    rw [← hsum_image]
    apply Finset.sum_le_sum_of_subset_of_nonneg himage_sub
    intro d _ _
    exact w_nonneg _
  have hcomp : ∑ d ∈ D, w (∏ p : ↥P, (p : ℕ) ^ d p) =
      ∏ p : ↥P, ∑ e ∈ Finset.range (X + 1), (w (p : ℕ)) ^ e := by
    have hcongr : ∀ d ∈ D, w (∏ p : ↥P, (p : ℕ) ^ d p) = ∏ p : ↥P, (w (p : ℕ)) ^ d p := by
      intro d _
      exact w_prod_pow Finset.univ _ _
    have hsum : ∑ d ∈ D, w (∏ p : ↥P, (p : ℕ) ^ d p) =
        ∑ d ∈ D, ∏ p : ↥P, (w (p : ℕ)) ^ d p := Finset.sum_congr rfl hcongr
    rw [hsum]
    exact Finset.sum_prod_piFinset _ _
  have hgeom : ∀ p ∈ P, ∑ e ∈ Finset.range (X + 1), (w p) ^ e ≤ (1 - w p)⁻¹ := by
    intro p hp
    have hw0 := w_nonneg p
    have hw1 : w p < 1 := lt_of_le_of_lt (w_le_three_fourths (hP p hp)) (by norm_num)
    exact geom_sum_le hw0 hw1 X
  have hprod_le : ∏ p ∈ P, ∑ e ∈ Finset.range (X + 1), (w p) ^ e ≤ ∏ p ∈ P, (1 - w p)⁻¹ := by
    apply Finset.prod_le_prod
    · intro p hp
      exact Finset.sum_nonneg (fun e _ => pow_nonneg (w_nonneg p) e)
    · exact hgeom
  have hattach : (∏ p : ↥P, ∑ e ∈ Finset.range (X + 1), (w (p : ℕ)) ^ e) =
      ∏ p ∈ P, ∑ e ∈ Finset.range (X + 1), (w p) ^ e :=
    (Finset.prod_subtype P (fun x => Iff.rfl) (fun p => ∑ e ∈ Finset.range (X + 1), (w p) ^ e)).symm
  have hsum_le : ∑ n ∈ T, w n ≤ ∏ p ∈ P, (1 - w p)⁻¹ := by
    calc
      ∑ n ∈ T, w n ≤ ∑ d ∈ D, w (∏ p : ↥P, (p : ℕ) ^ d p) := hsumD
      _ = ∏ p : ↥P, ∑ e ∈ Finset.range (X + 1), (w (p : ℕ)) ^ e := hcomp
      _ = ∏ p ∈ P, ∑ e ∈ Finset.range (X + 1), (w p) ^ e := hattach
      _ ≤ ∏ p ∈ P, (1 - w p)⁻¹ := hprod_le
  have hcard : (T.card : ℝ) ≤ Real.sqrt (X : ℝ) * ∑ n ∈ T, w n := by
    have h1 : (T.card : ℝ) = ∑ _n ∈ T, (1 : ℝ) := by simp
    rw [h1]
    have h2 : ∀ n ∈ T, (1 : ℝ) ≤ Real.sqrt (X : ℝ) * w n := by
      intro n hn
      have hn1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
      have hnX := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).2
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hsqrt : Real.sqrt (n : ℝ) ≤ Real.sqrt (X : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hnX)
      have hsqrtn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
      unfold w
      rw [← div_eq_mul_inv]
      exact (one_le_div hsqrtn).2 hsqrt
    calc
      ∑ _n ∈ T, (1 : ℝ) ≤ ∑ n ∈ T, Real.sqrt (X : ℝ) * w n := Finset.sum_le_sum h2
      _ = Real.sqrt (X : ℝ) * ∑ n ∈ T, w n := by rw [← Finset.mul_sum]
  calc
    (T.card : ℝ) ≤ Real.sqrt (X : ℝ) * ∑ n ∈ T, w n := hcard
    _ ≤ Real.sqrt (X : ℝ) * ∏ p ∈ P, (1 - w p)⁻¹ :=
      mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg _)

private theorem smooth_count_le_exp (y X : ℕ) :
    (((Finset.Icc 1 X).filter (fun n => n.primeFactors ⊆ Finset.Icc 1 y)).card : ℝ) ≤
      Real.sqrt (X : ℝ) * Real.exp (8 * Real.sqrt (y : ℝ)) := by
  calc
    ((Finset.Icc 1 X).filter (fun n => n.primeFactors ⊆ Finset.Icc 1 y)).card ≤
        Real.sqrt (X : ℝ) * ∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, (1 - w p)⁻¹ :=
      smooth_count_le y X
    _ ≤ Real.sqrt (X : ℝ) * Real.exp (8 * Real.sqrt (y : ℝ)) :=
      mul_le_mul_of_nonneg_left (prod_inv_le_exp y) (Real.sqrt_nonneg _)

private theorem eventually_bound (C1 C2 : ℝ) (hC1 : 0 < C1) :
    ∃ K : ℕ, 0 < K ∧ ∀ k ≥ K,
      ((3 / 2 : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ) + (1 / 2) * Real.log C2 +
          8 * Real.sqrt ((2 ^ k : ℕ) : ℝ) - Real.log (C1 / 2) < (2 ^ k : ℕ) / 2) ∧
        2 ≤ C1 * Real.exp ((2 ^ k : ℕ) : ℝ) := by
  set D := Real.log (C1 / 2) - (1 / 2) * Real.log C2 with hDdef
  have hlim1 : Filter.Tendsto (fun k : ℕ => (k : ℝ) / (2 : ℝ) ^ k) Filter.atTop (nhds 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  have hr0 : 0 ≤ Real.sqrt 2 / 2 := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hr1 : Real.sqrt 2 / 2 < 1 := by
    have h2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt (by norm_num) (by norm_num)]
      norm_num
    exact (div_lt_one (by norm_num)).2 h2
  have hlim2 : Filter.Tendsto (fun k : ℕ => (Real.sqrt 2 / 2) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have heq : ∀ k : ℕ, ((3 / 2) * Real.log 2 * k + 8 * (Real.sqrt 2) ^ k) / ((2 : ℝ) ^ k / 4) =
      (6 * Real.log 2) * ((k : ℝ) / (2 : ℝ) ^ k) + 32 * ((Real.sqrt 2 / 2) ^ k) := by
    intro k
    have h2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [div_pow]
    field_simp
    ring
  have hG : Filter.Tendsto (fun k : ℕ =>
      ((3 / 2) * Real.log 2 * k + 8 * (Real.sqrt 2) ^ k) / ((2 : ℝ) ^ k / 4)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ => (6 * Real.log 2) * ((k : ℝ) / (2 : ℝ) ^ k)) Filter.atTop
        (nhds ((6 * Real.log 2) * 0)) := hlim1.const_mul _
    have h2 : Filter.Tendsto (fun k : ℕ => 32 * ((Real.sqrt 2 / 2) ^ k)) Filter.atTop (nhds (32 * 0)) :=
      hlim2.const_mul _
    have h := h1.add h2
    simp only [mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards with k
    exact (heq k).symm
  have hP1 : ∀ᶠ k : ℕ in Filter.atTop,
      (3 / 2) * Real.log 2 * k + 8 * (Real.sqrt 2) ^ k < (2 : ℝ) ^ k / 4 := by
    filter_upwards [hG.eventually (eventually_lt_nhds zero_lt_one)] with k hk
    have hpos : 0 < (2 : ℝ) ^ k / 4 := by positivity
    exact (div_lt_one hpos).1 hk
  have hP2 : ∀ᶠ k : ℕ in Filter.atTop, -D ≤ (2 : ℝ) ^ k / 4 := by
    have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_div_const
      (by norm_num : (0 : ℝ) < 4)
    exact Filter.tendsto_atTop.1 h (-D)
  have hP3 : ∀ᶠ k : ℕ in Filter.atTop, 2 ≤ C1 * Real.exp ((2 : ℝ) ^ k) := by
    have h := Real.tendsto_exp_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    exact Filter.tendsto_atTop.1 (h.const_mul_atTop hC1) 2
  have hEv : ∀ᶠ k : ℕ in Filter.atTop,
      ((3 / 2 : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ) + (1 / 2) * Real.log C2 +
          8 * Real.sqrt ((2 ^ k : ℕ) : ℝ) - Real.log (C1 / 2) < ((2 ^ k : ℕ) : ℝ) / 2) ∧
        2 ≤ C1 * Real.exp ((2 ^ k : ℕ) : ℝ) := by
    filter_upwards [hP1, hP2, hP3] with k h1 h2 h3
    have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; ring
    have hlog : Real.log ((2 : ℝ) ^ k) = (k : ℝ) * Real.log 2 := Real.log_pow _ _
    have hsqrt : Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := sqrt_pow _ (by norm_num) k
    rw [hcast, hlog, hsqrt]
    have hL : (3 / 2 : ℝ) * ((k : ℝ) * Real.log 2) = (3 / 2) * Real.log 2 * k := by ring
    rw [hL]
    have hE4 : (2 : ℝ) ^ k / 4 ≤ (2 : ℝ) ^ k / 2 + D := by linarith
    have hmain : (3 / 2) * Real.log 2 * k + 8 * (Real.sqrt 2) ^ k - D < (2 : ℝ) ^ k / 2 := by
      have h := lt_of_lt_of_le h1 hE4
      linarith
    have heq2 : (3 / 2) * Real.log 2 * k + (1 / 2) * Real.log C2 + 8 * (Real.sqrt 2) ^ k -
        Real.log (C1 / 2) = (3 / 2) * Real.log 2 * k + 8 * (Real.sqrt 2) ^ k - D := by
      rw [hDdef]
      ring
    rw [heq2]
    exact ⟨hmain, h3⟩
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hEv
  refine ⟨max K 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun k hk => ?_⟩
  exact hK k (le_trans (le_max_left _ _) hk)

private theorem key_real_bound (C1 C2 : ℝ) (hC1 : 0 < C1) (hC2 : 0 < C2) (k : ℕ)
    (hEB : (3 / 2 : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ) + (1 / 2) * Real.log C2 +
        8 * Real.sqrt ((2 ^ k : ℕ) : ℝ) - Real.log (C1 / 2) < ((2 ^ k : ℕ) : ℝ) / 2)
    (hA2 : 2 ≤ C1 * Real.exp ((2 ^ k : ℕ) : ℝ))
    (A : ℕ) (hA0 : 0 < A)
    (hAl : C1 * Real.exp ((2 ^ k : ℕ) : ℝ) ≤ (A : ℝ))
    (hAu : (A : ℝ) ≤ C2 * Real.exp ((2 ^ k : ℕ) : ℝ)) :
    ((2 ^ k : ℕ) : ℝ) * (Real.sqrt ((2 ^ k * A : ℕ) : ℝ) * Real.exp (8 * Real.sqrt ((2 ^ k : ℕ) : ℝ))) <
      ((A - 1 : ℕ) : ℝ) := by
  set E := ((2 ^ k : ℕ) : ℝ) with hEdef
  set S := E * Real.sqrt (E * C2) * Real.exp (E / 2 + 8 * Real.sqrt E) with hSdef
  have hEpos : 0 < E := by
    rw [hEdef]
    exact_mod_cast pow_pos (by norm_num : (0 : ℕ) < 2) k
  have hyC2 : 0 ≤ E * C2 := mul_nonneg hEpos.le hC2.le
  have hXle : ((2 ^ k * A : ℕ) : ℝ) ≤ E * (C2 * Real.exp E) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hAu hEpos.le
  have hsqrtX : Real.sqrt ((2 ^ k * A : ℕ) : ℝ) ≤ Real.sqrt (E * (C2 * Real.exp E)) :=
    Real.sqrt_le_sqrt hXle
  have hsqrtE : Real.sqrt (Real.exp E) = Real.exp (E / 2) := by
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_nonneg _) (Real.exp_nonneg _)]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hsqrtX2 : Real.sqrt ((2 ^ k * A : ℕ) : ℝ) ≤ Real.sqrt (E * C2) * Real.exp (E / 2) := by
    refine hsqrtX.trans_eq ?_
    have hrew : E * (C2 * Real.exp E) = (E * C2) * Real.exp E := by ring
    rw [hrew, Real.sqrt_mul hyC2, hsqrtE]
  have hLHS : E * (Real.sqrt ((2 ^ k * A : ℕ) : ℝ) * Real.exp (8 * Real.sqrt E)) ≤
      E * ((Real.sqrt (E * C2) * Real.exp (E / 2)) * Real.exp (8 * Real.sqrt E)) := by
    apply mul_le_mul_of_nonneg_left _ hEpos.le
    exact mul_le_mul_of_nonneg_right hsqrtX2 (Real.exp_nonneg _)
  have hS : E * ((Real.sqrt (E * C2) * Real.exp (E / 2)) * Real.exp (8 * Real.sqrt E)) = S := by
    calc
      E * ((Real.sqrt (E * C2) * Real.exp (E / 2)) * Real.exp (8 * Real.sqrt E))
          = E * (Real.sqrt (E * C2) * (Real.exp (E / 2) * Real.exp (8 * Real.sqrt E))) := by ring
      _ = E * (Real.sqrt (E * C2) * Real.exp (E / 2 + 8 * Real.sqrt E)) := by rw [← Real.exp_add]
      _ = S := by rw [hSdef]; ring
  have hSpos : 0 < S := by
    rw [hSdef]
    exact mul_pos (mul_pos hEpos (Real.sqrt_pos.2 (mul_pos hEpos hC2))) (Real.exp_pos _)
  have hlogS : Real.log S = (3 / 2) * Real.log E + (1 / 2) * Real.log C2 + (E / 2 + 8 * Real.sqrt E) := by
    rw [hSdef]
    rw [Real.log_mul (mul_ne_zero hEpos.ne' (Real.sqrt_pos.2 (mul_pos hEpos hC2)).ne') (Real.exp_ne_zero _)]
    rw [Real.log_mul hEpos.ne' (Real.sqrt_pos.2 (mul_pos hEpos hC2)).ne']
    rw [Real.log_sqrt hyC2]
    rw [Real.log_mul hEpos.ne' hC2.ne']
    rw [Real.log_exp]
    ring
  have hlogR : Real.log ((C1 / 2) * Real.exp E) = Real.log (C1 / 2) + E := by
    rw [Real.log_mul (half_pos hC1).ne' (Real.exp_ne_zero _), Real.log_exp]
  have hSlt : S < (C1 / 2) * Real.exp E := by
    apply (Real.log_lt_log_iff hSpos (mul_pos (half_pos hC1) (Real.exp_pos _))).1
    rw [hlogS, hlogR]
    linarith
  have hA2' : (2 : ℝ) ≤ A := le_trans hA2 hAl
  have hRle : (C1 / 2) * Real.exp E ≤ (A : ℝ) - 1 := by
    have h1 : (C1 / 2) * Real.exp E = (C1 * Real.exp E) / 2 := by ring
    rw [h1]
    linarith
  have hcastA : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by
    rw [Nat.cast_sub hA0, Nat.cast_one]
  calc
    E * (Real.sqrt ((2 ^ k * A : ℕ) : ℝ) * Real.exp (8 * Real.sqrt E))
        ≤ E * ((Real.sqrt (E * C2) * Real.exp (E / 2)) * Real.exp (8 * Real.sqrt E)) := hLHS
    _ = S := hS
    _ < (C1 / 2) * Real.exp E := hSlt
    _ ≤ (A : ℝ) - 1 := hRle
    _ = ((A - 1 : ℕ) : ℝ) := hcastA.symm

theorem Task.claim_holds : Src.S_mo_103885.Claim := by
  intro C1 C2 hC1 hC2
  obtain ⟨K, hK0, hK⟩ := eventually_bound C1 C2 hC1
  refine ⟨K, hK0, fun k hk A hA0 hAl hAu _hAsm => ?_⟩
  obtain ⟨hEB, hA2⟩ := hK k hk
  have hk1 : 1 ≤ k := le_trans hK0 hk
  set T := (Finset.Icc 1 (2 ^ k * A)).filter (fun n => n.primeFactors ⊆ Finset.Icc 1 (2 ^ k)) with hTdef
  set Y := Finset.Ico 1 A with hYdef
  set Fs : ℕ → Finset ℕ := fun s => Y.filter (fun y0 =>
      (∏ i ∈ Finset.Icc 1 k, (y0 + A * s + i)).primeFactors ⊆ Finset.Icc 1 (2 ^ k)) with hFsdef
  set B := (Finset.range (2 ^ k)).biUnion Fs with hBdef
  have hcardY : Y.card = A - 1 := by rw [hYdef]; exact Nat.card_Ico 1 A
  have hFs : ∀ s ∈ Finset.range (2 ^ k), (Fs s).card ≤ T.card := by
    intro s hs
    apply Finset.card_le_card_of_injOn (fun y0 => y0 + A * s + 1)
    · intro y0 hy0
      have hy0F : y0 ∈ Fs s := hy0
      rw [hFsdef] at hy0F
      have hy0Y : y0 ∈ Y := (Finset.mem_filter.1 hy0F).1
      have hcond : (∏ i ∈ Finset.Icc 1 k, (y0 + A * s + i)).primeFactors ⊆ Finset.Icc 1 (2 ^ k) :=
        (Finset.mem_filter.1 hy0F).2
      rw [hYdef] at hy0Y
      have hy0Ico := Finset.mem_Ico.1 hy0Y
      have hslt : s < 2 ^ k := Finset.mem_range.1 hs
      have hprodpos : 0 < ∏ i ∈ Finset.Icc 1 k, (y0 + A * s + i) := by
        apply Finset.prod_pos
        intro i hi
        have hi1 := (Finset.mem_Icc.1 hi).1
        omega
      have hn1 : 1 ≤ y0 + A * s + 1 := by omega
      have hnX : y0 + A * s + 1 ≤ 2 ^ k * A := by
        have h1 : y0 + A * s + 1 ≤ A * (s + 1) := by
          calc
            y0 + A * s + 1 = (y0 + 1) + A * s := by ring
            _ ≤ A + A * s := Nat.add_le_add_right hy0Ico.2 _
            _ = A * (s + 1) := by ring
        have h2 : A * (s + 1) ≤ A * 2 ^ k := Nat.mul_le_mul_left A (by omega)
        have h3 : A * 2 ^ k = 2 ^ k * A := Nat.mul_comm _ _
        exact h1.trans (h2.trans_eq h3)
      have hnT : (y0 + A * s + 1).primeFactors ⊆ Finset.Icc 1 (2 ^ k) := by
        intro p hp
        have hp' := Nat.mem_primeFactors.1 hp
        have hpprod : p ∈ (∏ i ∈ Finset.Icc 1 k, (y0 + A * s + i)).primeFactors := by
          rw [Nat.mem_primeFactors]
          refine ⟨hp'.1, dvd_trans hp'.2.1 ?_, hprodpos.ne'⟩
          exact Finset.dvd_prod_of_mem _ (Finset.mem_Icc.2 ⟨le_refl 1, hk1⟩)
        exact hcond hpprod
      rw [hTdef]
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hn1, hnX⟩, hnT⟩
    · intro a _ b _ hab
      exact Nat.add_right_cancel (Nat.add_right_cancel hab)
  have hBcard : B.card ≤ 2 ^ k * T.card := by
    rw [hBdef]
    calc
      ((Finset.range (2 ^ k)).biUnion Fs).card ≤ ∑ s ∈ Finset.range (2 ^ k), (Fs s).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ Finset.range (2 ^ k), T.card := Finset.sum_le_sum (fun s hs => hFs s hs)
      _ = 2 ^ k * T.card := by simp [Finset.sum_const, Finset.card_range]
  have hTreal : (T.card : ℝ) ≤ Real.sqrt ((2 ^ k * A : ℕ) : ℝ) * Real.exp (8 * Real.sqrt ((2 ^ k : ℕ) : ℝ)) := by
    rw [hTdef]
    exact smooth_count_le_exp (2 ^ k) (2 ^ k * A)
  have hkey := key_real_bound C1 C2 hC1 hC2 k hEB hA2 A hA0 hAl hAu
  have hcardlt : (B.card : ℝ) < ((A - 1 : ℕ) : ℝ) := by
    have h1 : (B.card : ℝ) ≤ ((2 ^ k * T.card : ℕ) : ℝ) := by exact_mod_cast hBcard
    have h2 : ((2 ^ k * T.card : ℕ) : ℝ) ≤
        ((2 ^ k : ℕ) : ℝ) * (Real.sqrt ((2 ^ k * A : ℕ) : ℝ) * Real.exp (8 * Real.sqrt ((2 ^ k : ℕ) : ℝ))) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hTreal (by positivity)
    exact lt_of_le_of_lt (le_trans h1 h2) hkey
  have hcardltNat : B.card < A - 1 := by exact_mod_cast hcardlt
  have hsub : B ⊆ Y := by
    rw [hBdef]
    intro y0 hy0
    rw [Finset.mem_biUnion] at hy0
    obtain ⟨s, _hs, hy0s⟩ := hy0
    rw [hFsdef] at hy0s
    exact (Finset.mem_filter.1 hy0s).1
  have hex : ∃ y0 ∈ Y, y0 ∉ B := by
    by_contra h
    have hforall : ∀ y0 ∈ Y, y0 ∈ B := by
      intro y0 hy0
      by_contra hb
      exact h ⟨y0, hy0, hb⟩
    have hBY : B = Y := Finset.Subset.antisymm hsub hforall
    rw [hBY, hcardY] at hcardltNat
    exact lt_irrefl _ hcardltNat
  obtain ⟨y0, hy0Y, hy0B⟩ := hex
  rw [hYdef] at hy0Y
  have hy0Ico := Finset.mem_Ico.1 hy0Y
  refine ⟨y0, hy0Ico.1, hy0Ico.2, ?_⟩
  intro hbad
  obtain ⟨s, hslt, hP⟩ := hbad
  apply hy0B
  rw [hBdef]
  apply Finset.mem_biUnion.2
  refine ⟨s, Finset.mem_range.2 hslt, ?_⟩
  rw [hFsdef]
  apply Finset.mem_filter.2
  refine ⟨by rw [hYdef]; exact Finset.mem_Ico.2 ⟨hy0Ico.1, hy0Ico.2⟩, ?_⟩
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hprodpos : 0 < ∏ i ∈ Finset.Icc 1 k, (y0 + A * s + i) := by
    apply Finset.prod_pos
    intro i hi
    have hi1 := (Finset.mem_Icc.1 hi).1
    omega
  have hpprod : p ∣ ∏ i ∈ Finset.Icc 1 k, (y0 + A * s + i) := hp'.2.1
  have hle : p ≤ 2 ^ k := hP p hp'.1 hpprod
  exact Finset.mem_Icc.2 ⟨hp'.1.one_lt.le, hle⟩

namespace Src.S_mo_103885

theorem prod_range_succ_eq_Icc (k a : ℕ) :
    ∏ j ∈ Finset.range k, (a + (j + 1)) = ∏ i ∈ Finset.Icc 1 k, (a + i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, Finset.prod_Icc_succ_top (by omega), ih]

theorem exists_two_pow_between (x : ℝ) (hx : 1 ≤ x) :
    ∃ m : ℕ, x ≤ ((2 ^ m : ℕ) : ℝ) ∧ ((2 ^ m : ℕ) : ℝ) ≤ 2 * x := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + 1, ?_, ?_⟩
  · push_cast
    exact h2.le
  · push_cast
    rw [pow_succ]
    linarith

theorem two_pow_mem_smoothNumbers (m k : ℕ) (hk : 0 < k) :
    2 ^ m ∈ Nat.smoothNumbers (2 ^ k + 1) := by
  rw [Nat.mem_smoothNumbers']
  intro p hp hdvd
  have h2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hdvd)
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  rw [h2]
  exact Nat.lt_succ_of_le h2k

end Src.S_mo_103885

open Src.S_mo_103885 in
theorem OMA.solution : type_of% @OMA.S_mo_103885.main := by
  intro H
  obtain ⟨K, hK⟩ := H 1 2 one_pos (by norm_num)
  obtain ⟨K', hK'0, hK'⟩ := Task.claim_holds 1 2 one_pos two_pos
  have hk0 : 0 < max K K' := lt_of_lt_of_le hK'0 (le_max_right _ _)
  have hcast : ((2 ^ max K K' : ℕ) : ℝ) = (2 : ℝ) ^ max K K' := by push_cast; ring
  have hx : (1 : ℝ) ≤ Real.exp ((2 : ℝ) ^ max K K') :=
    Real.one_le_exp (by positivity)
  obtain ⟨m, hm1, hm2⟩ := exists_two_pow_between _ hx
  have hA0 : 0 < 2 ^ m := Nat.two_pow_pos m
  have hAl : 1 * Real.exp ((2 : ℝ) ^ max K K') ≤ ((2 ^ m : ℕ) : ℝ) := by rw [one_mul]; exact hm1
  obtain ⟨y₀, hy0, hyA, hno⟩ := hK' (max K K') (le_max_right _ _) (2 ^ m) hA0
    (by rw [hcast]; exact hAl) (by rw [hcast]; exact hm2)
    (fun p hp hdvd => by
      exact Nat.le_of_lt_succ
        (Nat.mem_smoothNumbers'.1 (two_pow_mem_smoothNumbers m (max K K') hk0) p hp hdvd))
  obtain ⟨s, hs, hsm⟩ := hK (max K K') (le_max_left _ _) hk0 (2 ^ m) hA0 hAl hm2
    (two_pow_mem_smoothNumbers m (max K K') hk0) y₀ hy0 hyA
  apply hno
  refine ⟨s, hs, fun p hp hdvd => ?_⟩
  rw [prod_range_succ_eq_Icc] at hsm
  exact Nat.le_of_lt_succ (Nat.mem_smoothNumbers'.1 hsm p hp hdvd)
