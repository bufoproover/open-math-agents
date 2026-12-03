import OMAStatements.S_mo_243941

open OMA.S_mo_243941
open scoped BigOperators

namespace OMA.MeanZeroAux
variable {𝕜 X Y : Type*} [RCLike 𝕜] [Fintype X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

lemma q_apply (f : PiLp 2 (fun _ : X => Y)) (i : X) :
    (meanZeroProjection 𝕜 X Y f).ofLp i = f.ofLp i - (Fintype.card X : 𝕜)⁻¹ • ∑ j, f.ofLp j := by
  classical
  simp [meanZeroProjection, PiLp.continuousLinearEquiv_apply, PiLp.continuousLinearEquiv_symm_apply]

lemma sqnorm (f : PiLp 2 (fun _ : X => Y)) :
    ‖f‖ ^ 2 = ∑ i, ‖f.ofLp i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ f

abbrev Contracts (𝕜 : Type*) (X : Type*) (Y : Type*) [RCLike 𝕜] [Fintype X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] : Prop :=
  ∀ f : X → Y, (∑ i, ‖f i - (Fintype.card X : 𝕜)⁻¹ • ∑ j, f j‖ ^ 2) ≤ ∑ i, ‖f i‖ ^ 2

lemma op_contract : ‖meanZeroProjection 𝕜 X Y‖ ≤ 1 ↔ Contracts 𝕜 X Y := by
  constructor
  · intro h f
    let g : PiLp 2 (fun _ : X => Y) := WithLp.toLp 2 f
    have hg := (meanZeroProjection 𝕜 X Y).le_opNorm g
    have hb : ‖meanZeroProjection 𝕜 X Y g‖ ≤ ‖g‖ := by
      simpa using hg.trans (mul_le_mul_of_nonneg_right h (norm_nonneg g))
    have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
    simpa only [sqnorm, q_apply] using hs
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => ?_
    have hs := h g.ofLp
    rw [← sqnorm g] at hs
    have hq : ‖meanZeroProjection 𝕜 X Y g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
      simpa only [sqnorm, q_apply] using hs
    rw [one_mul]
    nlinarith [norm_nonneg (meanZeroProjection 𝕜 X Y g), norm_nonneg g]

lemma q_eq_zero_of_subsingleton_index [Subsingleton X] : meanZeroProjection 𝕜 X Y = 0 := by
  ext f i
  let : Unique X := ⟨⟨i⟩, fun _ => Subsingleton.elim _ _⟩
  simp [q_apply, Fintype.card_unique, show (default : X) = i from Subsingleton.elim _ _]

lemma q_eq_zero_of_subsingleton_val [Subsingleton Y] : meanZeroProjection 𝕜 X Y = 0 := by
  ext f i
  exact Subsingleton.elim (α := Y) _ _

lemma one_le_op [Nontrivial Y] (h : 2 ≤ Fintype.card X) : 1 ≤ ‖meanZeroProjection 𝕜 X Y‖ := by
  classical
  let : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp h
  obtain ⟨i, j, hij⟩ := exists_pair_ne X
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  let f : PiLp 2 (fun _ : X => Y) :=
    WithLp.toLp 2 (fun t => (if t = i then y else 0) - (if t = j then y else 0))
  have hsum : ∑ t, f.ofLp t = 0 := by
    change ∑ t : X, ((if t = i then y else 0) - (if t = j then y else 0)) = 0
    simp [Finset.sum_sub_distrib]
  have hfix : meanZeroProjection 𝕜 X Y f = f := by
    ext t
    simp [q_apply, hsum]
  have hf : f ≠ 0 := by
    intro he
    apply hy
    have hh := congrArg (fun v : PiLp 2 (fun _ : X => Y) => v.ofLp i) he
    change (if i = i then y else 0) - (if i = j then y else 0) = (0 : Y) at hh
    simpa [hij] using hh
  have hl := (meanZeroProjection 𝕜 X Y).le_opNorm f
  rw [hfix] at hl
  by_contra! hn
  have hh := mul_lt_mul_of_pos_right hn (norm_pos_iff.mpr hf)
  rw [one_mul] at hh
  exact (not_lt_of_ge hl) hh

lemma contract_equiv {Z : Type*} [Fintype Z] (e : X ≃ Z) (h : Contracts 𝕜 X Y) : Contracts 𝕜 Z Y := by
  intro g
  have hg := h (g ∘ e)
  simp only [Function.comp_apply] at hg
  rw [Fintype.card_congr e, Equiv.sum_comp e g] at hg
  exact (Equiv.sum_comp e (fun i => ‖g i - (Fintype.card Z : 𝕜)⁻¹ • ∑ j, g j‖ ^ 2)).ge.trans
    (hg.trans (Equiv.sum_comp e (fun i => ‖g i‖ ^ 2)).le)

lemma contract_two : Contracts 𝕜 (Fin 2) Y := by
  intro f
  have h₂ : (2 : 𝕜) ≠ 0 := by norm_num
  have form (a b : Y) : a - (2 : 𝕜)⁻¹ • (a+b) = (2 : 𝕜)⁻¹ • (a-b) := by
    have he : (2 : 𝕜) * (2 : 𝕜)⁻¹ = 1 := mul_inv_cancel₀ h₂
    have ha := congrArg (fun r : 𝕜 => r • a) he
    rw [mul_comm, mul_smul, two_smul, smul_add, one_smul] at ha
    calc
      _ = ((2 : 𝕜)⁻¹ • a + (2 : 𝕜)⁻¹ • a) - (2 : 𝕜)⁻¹ • (a+b) :=
        congrArg (fun v => v - (2 : 𝕜)⁻¹ • (a+b)) ha.symm
      _ = _ := by rw [smul_sub, smul_add]; abel
  simp only [Fintype.card_fin, Fin.sum_univ_two, Nat.cast_ofNat]
  rw [form, add_comm (f 0) (f 1), form]
  simp only [norm_smul, norm_sub_rev (f 1) (f 0), norm_inv, RCLike.norm_ofNat]
  have ht := norm_sub_le (f 0) (f 1)
  have hp := pow_le_pow_left₀ (norm_nonneg _) ht 2
  norm_num at *
  nlinarith only [hp, sq_nonneg (‖f 0‖ - ‖f 1‖)]

lemma extract_three (k : ℕ) (hyp : Contracts 𝕜 (Fin (k+3)) Y) (a b c : Y) :
    ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖a-b‖ ^ 2 ≤
      ‖a+c‖ ^ 2 + ‖b-c‖ ^ 2 + ‖b-a+c‖ ^ 2 + (k : ℝ) * ‖c‖ ^ 2 := by
  let f : Fin (k+3) → Y := Fin.cons (a+c) (Fin.cons (-b+c) (Fin.cons (b-a+c) (fun _ => c)))
  have hsum : (∑ i, f i) = (k+3) • c := by
    simp only [f, Fin.sum_cons, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      add_nsmul, three_nsmul]
    abel
  have hm : (Fintype.card (Fin (k+3)) : 𝕜)⁻¹ • (∑ i, f i) = c := by
    rw [hsum, ← Nat.cast_smul_eq_nsmul 𝕜, Fintype.card_fin, smul_smul, inv_mul_cancel₀, one_smul]
    exact_mod_cast (show k+3 ≠ 0 by omega)
  have hh := hyp f
  rw [hm] at hh
  simp only [f, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_sub_cancel_right,
    sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), Finset.sum_const_zero,
    add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    norm_sub_rev b a, show -b+c = c-b by abel] at hh
  rw [show c-b-c = -b by abel, norm_neg, norm_sub_rev c b] at hh
  linarith only [hh]

lemma contract_hilbert [InnerProductSpaceable Y] : Contracts 𝕜 X Y := by
  obtain ⟨ip⟩ := nonempty_innerProductSpace 𝕜 Y
  let : InnerProductSpace 𝕜 Y := ip
  intro f
  let m : Y := (Fintype.card X : 𝕜)⁻¹ • ∑ j, f j
  change (∑ i, ‖f i-m‖ ^ 2) ≤ ∑ i, ‖f i‖ ^ 2
  have hsum : ∑ i, (f i-m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
    by_cases hc : Fintype.card X = 0
    · have : IsEmpty X := Fintype.card_eq_zero_iff.mp hc
      simp
    · rw [← Nat.cast_smul_eq_nsmul 𝕜]
      dsimp [m]
      rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hc), one_smul, sub_self]
  have hi : (∑ i, inner 𝕜 (f i-m) m) = 0 := by
    rw [← sum_inner, hsum]
    simp
  have hcross : (∑ i, RCLike.re (inner 𝕜 (f i-m) m)) = 0 := by
    change (∑ i, (RCLike.reCLM : 𝕜 →L[ℝ] ℝ) (inner 𝕜 (f i-m) m)) = 0
    rw [← map_sum, hi, map_zero]
  have hsq (i : X) : ‖f i‖ ^ 2 = (‖f i-m‖ ^ 2 + ‖m‖ ^ 2) + 2 * RCLike.re (inner 𝕜 (f i-m) m) := by
    simpa only [sub_add_cancel, add_right_comm] using norm_add_sq (𝕜 := 𝕜) (f i-m) m
  conv_rhs => simp only [hsq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

section
variable [NormedSpace ℝ Y]

lemma sq_smul_real (r : ℝ) (y : Y) : ‖r • y‖ ^ 2 = r ^ 2 * ‖y‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

lemma force_parallel (k : ℕ)
    (hyp : ∀ a b c : Y, ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖a - b‖ ^ 2 ≤
      ‖a+c‖ ^ 2 + ‖b-c‖ ^ 2 + ‖b-a+c‖ ^ 2 + (k : ℝ) * ‖c‖ ^ 2) :
    InnerProductSpaceable Y := by
  have low (x y : Y) : 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 ≤ ‖x+y‖ ^ 2 + ‖x-y‖ ^ 2 := by
    by_contra! hlt
    let e := 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 - (‖x+y‖ ^ 2 + ‖x-y‖ ^ 2)
    have he : 0 < e := sub_pos.mpr hlt
    obtain ⟨m, hm⟩ := exists_nat_gt (((k : ℝ) + 3) * ‖y‖ ^ 2 / e)
    have hme : ((k : ℝ) + 3) * ‖y‖ ^ 2 < (m : ℝ) * e := (div_lt_iff₀ he).mp hm
    have hmpos : 0 < (m : ℝ) := by
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn he.le)) (lt_of_le_of_lt (by positivity) hme)
    let u : ℝ := (m : ℝ)⁻¹
    let h : Y := u • y
    let D : ℝ := (2*u - ((k : ℝ)+3)*u^2) * ‖y‖ ^ 2
    let F : Y → ℝ := fun z => ‖z+y‖ ^ 2 - ‖z‖ ^ 2
    have step (z : Y) : F z + D ≤ F (z+h) := by
      have hh := hyp (z+y) (z+h) h
      have h₁ : z+y-(z+h) = (1-u) • y := by
        rw [sub_smul, one_smul]
        dsimp [h]
        abel
      have h₂ : z+h-(z+y)+h = (2*u-1) • y := by
        rw [sub_smul, mul_smul, two_smul, one_smul]
        dsimp [h]
        abel
      rw [h₁, h₂, add_sub_cancel_right, show z+y+h = z+h+y by abel] at hh
      simp only [sq_smul_real, show h = u • y from rfl] at hh
      dsimp only [F,D,h]
      nlinarith only [hh]
    have iter (j : ℕ) : F (x-y) + (j : ℝ) * D ≤ F (x-y+j • h) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hj := step (x-y+j • h)
        rw [Nat.cast_succ, add_mul, one_mul, succ_nsmul, ← add_assoc (x-y) (j • h) h]
        linarith only [ih, hj]
    have hmu : (m : ℝ) * u = 1 := mul_inv_cancel₀ hmpos.ne'
    have hmh : m • h = y := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, show h = u • y from rfl, smul_smul, hmu, one_smul]
    have hiter := iter m
    rw [hmh, sub_add_cancel] at hiter
    dsimp [F] at hiter
    rw [sub_add_cancel] at hiter
    have hd : (m : ℝ) * D = 2 * ‖y‖ ^ 2 - ((k : ℝ) + 3) * ‖y‖ ^ 2 * u := by
      dsimp [D]
      linear_combination ((2 - ((k : ℝ)+3)*u) * ‖y‖ ^ 2) * hmu
    rw [hd] at hiter
    have hsmall := mul_lt_mul_of_pos_right hme (inv_pos.mpr hmpos)
    change ((k : ℝ)+3)*‖y‖^2*u < (m : ℝ)*e*u at hsmall
    rw [mul_right_comm _ e, hmu, one_mul] at hsmall
    dsimp [e] at hsmall
    linarith only [hsmall, hiter]
  constructor
  intro x y
  have h := low x y
  have hh := low (x+y) (x-y)
  have h₁ : (x+y)+(x-y) = (2 : ℝ) • x := by rw [two_smul]; abel
  have h₂ : (x+y)-(x-y) = (2 : ℝ) • y := by rw [two_smul]; abel
  rw [h₁, h₂, sq_smul_real, sq_smul_real] at hh
  simp only [← pow_two]
  linarith only [h, hh]

end
end OMA.MeanZeroAux

open OMA.MeanZeroAux

theorem OMA.solution : type_of% @OMA.S_mo_243941.main := by
  intro 𝕜 X Y _ _ _ _ _
  constructor
  · intro h
    have hy : Nontrivial Y := by
      rcases subsingleton_or_nontrivial Y with (hs | ht)
      · rw [q_eq_zero_of_subsingleton_val, norm_zero] at h
        exact (zero_ne_one h).elim
      · exact ht
    have hc : 2 ≤ Fintype.card X := by
      by_contra! hh
      have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      rw [q_eq_zero_of_subsingleton_index, norm_zero] at h
      exact zero_ne_one h
    refine ⟨hy, ?_⟩
    by_cases he : Fintype.card X = 2
    · exact Or.inl he
    · have h3 : 3 ≤ Fintype.card X := by omega
      refine Or.inr ⟨h3, ?_⟩
      let k := Fintype.card X - 3
      have hk : Fintype.card X = k+3 := by dsimp [k]; omega
      have hf := contract_equiv (Fintype.equivFinOfCardEq hk) (op_contract.mp h.le)
      let : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
      exact force_parallel k (extract_three k hf)
  · rintro ⟨hy, hc⟩
    have hl : 2 ≤ Fintype.card X := by rcases hc with (h | ⟨h, _⟩) <;> omega
    refine le_antisymm (op_contract.mpr ?_) (one_le_op hl)
    rcases hc with (h | ⟨_, hi⟩)
    · exact contract_equiv (Fintype.equivFinOfCardEq h).symm contract_two
    · exact contract_hilbert