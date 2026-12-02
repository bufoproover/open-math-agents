import OMAStatements.S_mo_462586

open OMA.S_mo_462586
open scoped ZMod
namespace SqZipf
variable {p : ℕ} [NeZero p]
abbrev liftR (a : ZMod p → ℝ) := fun i => (a i : ℂ)
abbrev HasRoot (Q : ZMod p → ℝ) := ∃ D ∈ stdSimplex ℝ (ZMod p), convolution D D = Q
lemma starChar (a : ZMod p) : star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  simp only [ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Complex.star_def]
  exact (Circle.coe_inv_eq_conj _).symm
lemma conjF (f : ZMod p → ℂ) (k : ZMod p) : star (𝓕 f k) = 𝓕 (fun j => star (f j)) (-k) := by
  simp only [ZMod.dft_apply, smul_eq_mul, star_sum, star_mul', starChar, mul_neg, neg_neg]
lemma convF (d : ZMod p → ℝ) (k : ZMod p) : 𝓕 (liftR (convolution d d)) k = 𝓕 (liftR d) k ^ 2 := by
  simp only [ZMod.dft_apply,liftR,smul_eq_mul,convolution,Complex.ofReal_sum,Complex.ofReal_mul, Finset.mul_sum,pow_two,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← (Equiv.addRight j).sum_comp] <;> try simp
  apply Finset.sum_congr rfl
  intro i _
  simp only [add_mul,neg_add,AddChar.map_add_eq_mul]
  ring
lemma fourier (Q : ZMod p → ℝ) : HasRoot Q ↔ ∃ R : ZMod p → ℂ, R 0 = 1 ∧ (∀ k, R k ^ 2 = 𝓕 (liftR Q) k) ∧ (∀ k, R (-k) = star (R k)) ∧ (∀ j, 0 ≤ (𝓕⁻ R j).re) := by
  constructor
  · rintro ⟨d,hd,rfl⟩
    refine ⟨𝓕 (liftR d), ?_, fun k => (convF d k).symm, ?_, ?_⟩
    · simpa [ZMod.dft_apply_zero, liftR, ← Complex.ofReal_sum] using congrArg Complex.ofReal hd.2
    · intro k
      simp [conjF,liftR]
    · simpa [liftR] using hd.1
  · rintro ⟨R,h0,h2,hs,hpos⟩
    let d := 𝓕⁻ R
    have hd : 𝓕 d = R := ZMod.dft.apply_symm_apply R
    have hreal : (fun j => star (d j)) = d := by
      apply ZMod.dft.injective
      funext k
      simpa [hd,hs] using (conjF d (-k)).symm
    let a := fun j => (d j).re
    have ha : liftR a = d := by
      funext j
      have h := congrArg Complex.im (congrFun hreal j)
      apply Complex.ext <;> simp_all [a,liftR] <;> linarith
    refine ⟨a, ⟨hpos, ?_⟩, ?_⟩
    · have h := congrFun (show 𝓕 (liftR a) = R by rw [ha,hd]) 0
      simpa [ZMod.dft_apply_zero,liftR,← Complex.ofReal_sum,h0] using h
    · have h : liftR (convolution a a) = liftR Q := ZMod.dft.injective (funext fun k => by rw [convF,ha,hd,h2])
      exact funext fun k => Complex.ofReal_injective (congrFun h k)

open PowerSeries
lemma cmul (f g : PowerSeries ℝ) (n : ℕ) : coeff n (f*g) = ∑ i ∈ Finset.range (n+1), coeff i f * coeff (n-i) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
lemma logPos (a : ℕ → ℝ) (hp : ∀ n, 0 < a n) (h : Monotone fun n => a (n+1) / a n) : ∃ l : PowerSeries ℝ, (∀ n, 0 ≤ coeff n l) ∧ derivative ℝ (mk a) = l * mk a := by
  let A := mk a
  let l := derivative ℝ A * A⁻¹
  have h0 : constantCoeff A ≠ 0 := by simpa [A] using (hp 0).ne'
  have he : derivative ℝ A = l * A := by simp [l,mul_assoc,PowerSeries.inv_mul_cancel _ h0]
  have eqn (n : ℕ) : ∑ i ∈ Finset.range (n+1), coeff i l * a (n-i) = a (n+1) * (n+1) := by
    simpa only [A,cmul,coeff_derivative,coeff_mk] using (congrArg (coeff n) he).symm
  refine ⟨l, ?_, he⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have e := eqn 0
      simp at e ⊢
      exact nonneg_of_mul_nonneg_left (e.trans_ge (hp 1).le) (hp 0)
    | succ n =>
      let r := a (n+2) / a (n+1)
      have hr : r * a (n+1) = a (n+2) := div_mul_cancel₀ _ (hp _).ne'
      have le : (∑ i ∈ Finset.range (n+1), coeff i l * a (n+1-i)) ≤ r * (a (n+1) * (n+1)) := by
        rw [← eqn,Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        have hil := Finset.mem_range.mp hi
        have hle := (div_le_iff₀ (hp (n-i))).mp (h (show n-i ≤ n+1 by omega))
        change a (n-i+1) ≤ r * a (n-i) at hle
        rw [show n+1-i = n-i+1 by omega]
        nlinarith only [mul_le_mul_of_nonneg_left hle (ih i hil)]
      have e := eqn (n+1)
      rw [Finset.sum_range_succ] at e
      simp only [Nat.sub_self,Nat.cast_add,Nat.cast_one] at e
      apply nonneg_of_mul_nonneg_left (b := a 0) _ (hp 0)
      nlinarith only [le,e,hr, congrArg (· * (n:ℝ)) hr, hp (n+2)]
lemma odeUniq (f g l : PowerSeries ℝ) (hz : coeff 0 f = coeff 0 g) (hef : derivative ℝ f = f*l) (heg : derivative ℝ g = g*l) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hz
    | succ n =>
      have h : coeff n (f*l) = coeff n (g*l) := by
        simp only [cmul]
        exact Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.mp hi)]
      rw [← hef, ← heg, coeff_derivative, coeff_derivative] at h
      exact mul_right_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0) h
lemma seqAux (a : ℝ) (l : PowerSeries ℝ) : ∃ b : ℕ → ℝ, b 0 = a ∧ ∀ n, b (n+1) = (∑ i : Fin (n+1), b i.val * coeff (n-i.val) l) / (2*((n:ℝ)+1)) := by
  let step : (n : ℕ) → ((i : ℕ) → i < n → ℝ) → ℝ := fun n => match n with
    | 0 => fun _ => a
    | n+1 => fun g => (∑ i : Fin (n+1), g i i.isLt * coeff (n-i.val) l) / (2*((n:ℝ)+1))
  refine ⟨fun n => Nat.strongRecOn n step, ?_, fun n => ?_⟩ <;> dsimp only <;> rw [Nat.strongRecOn_eq]
lemma rootSeries (a : ℕ → ℝ) (hp : ∀ n, 0 < a n) (h : Monotone fun n => a (n+1) / a n) : ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ 0 < b 0 ∧ mk b * mk b = mk a := by
  obtain ⟨l,hl,he⟩ := logPos a hp h
  obtain ⟨b,b0,br⟩ := seqAux (Real.sqrt (a 0)) l
  have recu (n : ℕ) : b (n+1) * (2*((n:ℝ)+1)) = coeff n (mk b * l) := by
    rw [br, div_mul_cancel₀ _ (by positivity), cmul,← Fin.sum_univ_eq_sum_range]
    simp
  have hb : ∀ n, 0 ≤ b n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => rw [b0]; positivity
      | succ n => rw [br]; exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (ih i i.isLt) (hl _)) (by positivity)
  refine ⟨b,hb,b0 ▸ Real.sqrt_pos.2 (hp 0), ?_⟩
  have hd : derivative ℝ (mk b) + derivative ℝ (mk b) = mk b * l := by
    ext n
    simp only [map_add,coeff_derivative,coeff_mk]
    linarith [recu n]
  apply odeUniq _ _ l
  · simpa [b0] using Real.mul_self_sqrt (hp 0).le
  · rw [Derivation.leibniz, smul_eq_mul, ← mul_add, hd]; ring
  · rw [he,mul_comm]

lemma midpow (x s : ℝ) (hx : 0 < x) (hs : s ≤ 0) : (x+1)^s * (x+1)^s ≤ x^s * (x+2)^s := by
  rw [← Real.mul_rpow (by linarith : 0 ≤ x+1) (by linarith : 0 ≤ x+1), ← Real.mul_rpow hx.le (by linarith : 0 ≤ x+2)]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) hs
lemma quadpow (x s r : ℝ) (hx : 0 < x) (hs : s ≤ 0) : 0 ≤ (x+2)^s - 2*r*(x+1)^s + r^2*x^s := by
  have h := midpow x s hx hs
  apply nonneg_of_mul_nonneg_left (b := x^s) _ (Real.rpow_pos_of_pos hx _)
  nlinarith only [sq_nonneg (r * x^s - (x+1)^s),h]
lemma diffRatio (β d c : ℝ) (hb : 0 < β) (hd : 0 < d) (hc : 0 < c) :
    let a := fun n : ℕ => c * (((n:ℝ)+1)^(-β) - ((n:ℝ)+1+d)^(-β))
    (∀ n, 0 < a n) ∧ Monotone (fun n => a (n+1) / a n) := by
  intro a
  have hp (n : ℕ) : 0 < a n := mul_pos hc (sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith)))
  refine ⟨hp,monotone_nat_of_le_succ fun n => ?_⟩
  let r := a (n+1) / a n
  have hr : r * a n = a (n+1) := div_mul_cancel₀ _ (hp _).ne'
  let F := fun x : ℝ => (x+2)^(-β) - 2*r*(x+1)^(-β) + r^2*x^(-β)
  have derivF (x : ℝ) (hx : 0 < x) : HasDerivAt F (-β * ((x+2)^(-β-1) - 2*r*(x+1)^(-β-1) + r^2*x^(-β-1))) x := by
    have D (t : ℝ) (ht : 0 < x+t) := (((hasDerivAt_id x).add_const t).rpow_const (p := -β) (Or.inl ht.ne'))
    have D0 := (hasDerivAt_id x).rpow_const (p := -β) (Or.inl hx.ne')
    have hh := ((D 2 (by linarith)).sub ((D 1 (by linarith)).const_mul (2*r))).add (D0.const_mul (r^2))
    have hh' : HasDerivAt F _ x := hh
    convert hh' using 1 <;> first | rfl | dsimp; ring
  have anti : AntitoneOn F (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _) (fun x hx => (derivF x hx).continuousAt.continuousWithinAt) (fun x hx => (derivF x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx' := interior_subset hx
    rw [(derivF x hx').deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (quadpow _ _ _ hx' (by linarith))
  have in1 : 0 < (n:ℝ)+1 := by positivity
  have le := anti (show (n:ℝ)+1 ∈ Set.Ioi 0 from in1) (show (n:ℝ)+1+d ∈ Set.Ioi 0 from add_pos in1 hd) (by linarith)
  have hh : 0 ≤ a (n+2) - 2*r*a (n+1) + r^2*a n := by
    dsimp [a,F] at le ⊢
    push_cast
    ring_nf at le ⊢
    nlinarith only [mul_le_mul_of_nonneg_left le hc.le]
  change r ≤ a (n+2) / a (n+1)
  apply (le_div_iff₀ (hp _)).2
  nlinarith only [hh,congrArg (r * ·) hr]

lemma charNorm (a : ZMod p) : ‖ZMod.stdAddChar a‖ = 1 := Circle.norm_coe _
lemma foldF (f : ℕ → ℝ) (hf : Summable f) (k : ZMod p) : 𝓕 (liftR (fun j : ZMod p => ∑' m, f (j.val+p*m))) k = ∑' n : ℕ, ZMod.stdAddChar (-((n : ZMod p)*k)) * (f n : ℂ) := by
  let v := fun n : ℕ => ZMod.stdAddChar (-((n : ZMod p)*k)) * (f n : ℂ)
  have hv : Summable v := by
    apply Summable.of_norm
    simpa [v,Complex.norm_real,charNorm] using hf.abs
  rw [Nat.sumByResidueClasses hv p, ZMod.dft_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [v, liftR,Complex.ofReal_tsum, smul_eq_mul,tsum_mul_left]
lemma diffFold (β c : ℝ) (hb : 1 < β) :
    let w := fun n : ℕ => c * (((n:ℝ)+1)^(-β))
    let a := fun n => w n - w (n+p)
    Summable a ∧ ∀ j : ZMod p, (∑' m, a (j.val+p*m)) = w j.val := by
  intro w a
  have hw : Summable w := by
    apply Summable.mul_left
    simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (show -β < -1 by linarith))
  refine ⟨hw.sub ((summable_nat_add_iff p).2 hw), ?_⟩
  intro j
  let g := fun m : ℕ => w (j.val + p*m)
  have hg : Summable g := hw.comp_injective (fun x y e => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) (Nat.add_left_cancel e))
  have eqn (m : ℕ) : a (j.val + p*m) = g m - g (m+1) := by simp [a,g,Nat.mul_add,Nat.add_assoc]
  simp only [eqn, hg.tsum_sub ((summable_nat_add_iff 1).2 hg)]
  have e := hg.sum_add_tsum_nat_add 1
  simp at e
  change _ = g 0
  linarith
lemma sqFold (a b : ℕ → ℝ) (hs : Summable a) (hb : ∀ n, 0 ≤ b n) (hb0 : 0 < b 0) (hba : mk b * mk b = mk a) (k : ZMod p) :
    𝓕 (liftR (fun j : ZMod p => ∑' m, b (j.val+p*m))) k ^ 2 = 𝓕 (liftR (fun j : ZMod p => ∑' m, a (j.val+p*m))) k := by
  have eqn (n : ℕ) : ∑ i ∈ Finset.range (n+1), b i * b (n-i) = a n := by simpa only [cmul,coeff_mk] using congrArg (coeff n) hba
  have hsb : Summable b := by
    apply Summable.of_nonneg_of_le hb _ (hs.div_const (b 0))
    intro n
    apply (le_div_iff₀ hb0).2
    rw [← eqn]
    simpa using Finset.single_le_sum (f := fun i => b i * b (n-i)) (fun i _ => mul_nonneg (hb _) (hb _)) (Finset.self_mem_range_succ n)
  rw [foldF _ hsb,foldF _ hs,pow_two]
  let ch := fun n : ℕ => ZMod.stdAddChar (-((n : ZMod p)*k))
  let f := fun n : ℕ => ch n * (b n : ℂ)
  have hf : Summable (fun n => ‖f n‖) := by simpa [f,ch,charNorm] using hsb.abs
  change (∑' n, f n) * (∑' n, f n) = ∑' n, ch n * (a n : ℂ)
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hf]
  apply tsum_congr
  intro n
  rw [← eqn,Complex.ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : ch n = ch i * ch (n-i) := by
    conv_lhs => rw [← Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    simp [ch,add_mul,AddChar.map_add_eq_mul,add_comm]
  simp [f,h,Complex.ofReal_mul]
  ring
lemma zipf (β c : ℝ) (hb : 1 < β) (hc : 0 < c) (Q : ZMod p → ℝ) (hQ : Q ∈ stdSimplex ℝ (ZMod p)) (hq : ∀ k : ZMod p, Q k = c * Real.rpow ((k.val:ℝ)+1) (-β)) : HasRoot Q := by
  let w := fun n : ℕ => c * (((n:ℝ)+1)^(-β))
  let a := fun n : ℕ => w n - w (n+p)
  have h1 : (∀ n, 0 < a n) ∧ Monotone (fun n => a (n+1) / a n) := by
    simpa only [a,w,Nat.cast_add,mul_sub,add_right_comm _ (p:ℝ) 1] using diffRatio β p c (by linarith) (Nat.cast_pos.mpr (NeZero.pos p)) hc
  have h2 : Summable a ∧ ∀ j : ZMod p, (∑' m, a (j.val+p*m)) = w j.val := diffFold β c hb
  obtain ⟨b,hb',hb0,hba⟩ := rootSeries a h1.1 h1.2
  let d := fun j : ZMod p => ∑' m, b (j.val+p*m)
  have hpos (j) : 0 ≤ d j := tsum_nonneg fun _ => hb' _
  have heq : (fun j : ZMod p => ∑' m, a (j.val+p*m)) = Q := funext fun j => (h2.2 j).trans (hq j).symm
  have hsq (k : ZMod p) : 𝓕 (liftR d) k ^ 2 = 𝓕 (liftR Q) k := heq ▸ sqFold a b h2.1 hb' hb0 hba k
  refine ⟨d, ⟨hpos, ?_⟩, ?_⟩
  · have e := hsq 0
    simp only [ZMod.dft_apply_zero,liftR,← Complex.ofReal_sum,← Complex.ofReal_pow,Complex.ofReal_inj,hQ.2] at e
    nlinarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ => hpos j)]
  · have h : liftR (convolution d d) = liftR Q := ZMod.dft.injective (funext fun k => (convF d k).trans (hsq k))
    exact funext fun k => Complex.ofReal_injective (congrFun h k)
end SqZipf

theorem OMA.solution : type_of% @OMA.S_mo_462586.main := by
  intro p hp
  let : NeZero p := ⟨by omega⟩
  intro Q hQ
  refine ⟨SqZipf.fourier Q, ?_⟩
  rintro ⟨β,hb,c,hc,h⟩
  exact SqZipf.zipf β c hb hc Q hQ h