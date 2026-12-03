import OMAStatements.S_mo_364189

open scoped BigOperators
open MvPolynomial

namespace OMA.DetAux

section Algebra
variable {K σ I J : Type*} [Field K] (m : MonomialOrder σ)

noncomputable def term (g : I → MvPolynomial σ K) (i : I) (e : σ →₀ ℕ) :=
  monomial e (1 : K) * g i

noncomputable def cut (g : I → MvPolynomial σ K) (P : (σ →₀ ℕ) → Prop) :
    Submodule K (MvPolynomial σ K) :=
  Submodule.span K {p | ∃ i e, P (e + m.degree (g i)) ∧ p = term g i e}

lemma term_mem (g : I → MvPolynomial σ K) {P : (σ →₀ ℕ) → Prop} (i : I) (e : σ →₀ ℕ)
    (h : P (e + m.degree (g i))) : term g i e ∈ cut m g P :=
  Submodule.subset_span ⟨i, e, h, rfl⟩

lemma cut_mono (g : I → MvPolynomial σ K) {P Q : (σ →₀ ℕ) → Prop}
    (h : ∀ e, P e → Q e) : cut m g P ≤ cut m g Q :=
  Submodule.span_mono (by rintro _ ⟨i,e,he,rfl⟩; exact ⟨i,e,h _ he,rfl⟩)

lemma term_shift (g : I → MvPolynomial σ K) (i : I) (e a : σ →₀ ℕ) :
    monomial a (1 : K) * term g i e = term g i (a + e) := by
  simp [term, ← mul_assoc, monomial_mul]

lemma cut_shift (g : I → MvPolynomial σ K) {P Q : (σ →₀ ℕ) → Prop} (a : σ →₀ ℕ)
    (h : ∀ e, P e → Q (a + e)) {p} (hp : p ∈ cut m g P) :
    monomial a (1 : K) * p ∈ cut m g Q := by
  classical
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,e,he,rfl⟩ := hx
    rw [term_shift]
    exact term_mem m g i (a+e) (by simpa only [add_assoc] using h _ he)
  | zero => simp
  | add x y hx hy ihx ihy => rw [mul_add]; exact (cut m g Q).add_mem ihx ihy
  | smul r x hx ih => simpa only [mul_smul_comm] using (cut m g Q).smul_mem r ih

lemma bounded (g : I → MvPolynomial σ K) {p} (hp : p ∈ Ideal.span (Set.range g)) :
    ∃ d : m.syn, p ∈ cut m g (fun e => m.toSyn e ≤ d) := by
  classical
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    refine ⟨m.toSyn (m.degree (g i)), ?_⟩
    simpa [term] using term_mem m g (P := fun e => m.toSyn e ≤ m.toSyn (m.degree (g i))) i 0 (by simp)
  | zero => exact ⟨0, (cut m g _).zero_mem⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨u,hu⟩ := ihx
    obtain ⟨v,hv⟩ := ihy
    exact ⟨max u v, (cut m g _).add_mem (cut_mono m g (fun _ h => h.trans (le_max_left ..)) hu)
      (cut_mono m g (fun _ h => h.trans (le_max_right ..)) hv)⟩
  | smul r x hx ih =>
    obtain ⟨d,hd⟩ := ih
    change ∃ t : m.syn, r * x ∈ cut m g (fun e => m.toSyn e ≤ t)
    induction r using MvPolynomial.induction_on' with
    | monomial a b =>
      refine ⟨m.toSyn a + d, ?_⟩
      have H := cut_shift m g a (P := fun e => m.toSyn e ≤ d)
        (Q := fun e => m.toSyn e ≤ m.toSyn a + d)
        (fun e h => by rw [map_add]; exact add_le_add_right h _) hd
      simpa [smul_eq_C_mul, ← mul_assoc, C_mul_monomial] using (cut m g _).smul_mem b H
    | add r s ihr ihs =>
      obtain ⟨u,hu⟩ := ihr
      obtain ⟨v,hv⟩ := ihs
      rw [add_mul]
      exact ⟨max u v, (cut m g _).add_mem (cut_mono m g (fun _ h => h.trans (le_max_left ..)) hu)
        (cut_mono m g (fun _ h => h.trans (le_max_right ..)) hv)⟩

lemma strict_bounded (g : I → MvPolynomial σ K) {b : m.syn} {p}
    (hp : p ∈ cut m g (fun e => m.toSyn e < b)) :
    p = 0 ∨ ∃ d < b, p ∈ cut m g (fun e => m.toSyn e ≤ d) := by
  classical
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,e,h,rfl⟩ := hx
    exact Or.inr ⟨_,h, term_mem m g i e le_rfl⟩
  | zero => exact Or.inl rfl
  | add x y hx hy ihx ihy =>
    rcases ihx with rfl | ⟨u,hu,hu'⟩
    · simpa using ihy
    rcases ihy with rfl | ⟨v,hv,hv'⟩
    · exact Or.inr ⟨u,hu,by simpa using hu'⟩
    exact Or.inr ⟨max u v,max_lt hu hv, (cut m g _).add_mem (cut_mono m g (fun _ h => h.trans (le_max_left ..)) hu')
      (cut_mono m g (fun _ h => h.trans (le_max_right ..)) hv')⟩
  | smul r x hx ih =>
    rcases ih with rfl | ⟨d,hd,hx'⟩
    · simp
    exact Or.inr ⟨d,hd,(cut m g _).smul_mem r hx'⟩

lemma term_degree (g : I → MvPolynomial σ K) {i : I} (hi : m.Monic (g i)) (e : σ →₀ ℕ) :
    m.degree (term g i e) = e + m.degree (g i) := by
  classical
  rw [term, m.degree_mul (m.monic_monomial_one (d := e) (R := K)).ne_zero hi.ne_zero,
    m.degree_monomial, if_neg one_ne_zero]

lemma term_monic (g : I → MvPolynomial σ K) {i : I} (hi : m.Monic (g i)) (e : σ →₀ ℕ) :
    m.Monic (term g i e) := (m.monic_monomial_one).mul hi

abbrev Good (g : I → MvPolynomial σ K) := ∀ p ∈ Ideal.span (Set.range g),
  p ≠ 0 → ∃ i, m.degree (g i) ≤ m.degree p

noncomputable abbrev normTerm (g : I → MvPolynomial σ K) (D : σ →₀ ℕ) (a : I) :=
  term g a (D - m.degree (g a))

noncomputable abbrev lower (g : I → MvPolynomial σ K) (D : σ →₀ ℕ) :=
  cut m g (fun e => m.toSyn e < m.toSyn D)

lemma coeff_cut (g : I → MvPolynomial σ K) (hm : ∀ i, m.Monic (g i))
    {P : (σ →₀ ℕ) → Prop} {d : σ →₀ ℕ} (h : ∀ e, P e → m.toSyn e < m.toSyn d)
    {p} (hp : p ∈ cut m g P) : coeff d p = 0 := by
  classical
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,a,ha,rfl⟩ := hx
    apply m.coeff_eq_zero_of_lt
    rw [term_degree m g (hm i)]
    exact h _ ha
  | zero => simp
  | add x y hx hy ihx ihy => simp [coeff_add, ihx, ihy]
  | smul r x hx ih => simp [coeff_smul, ih]

-- The monic pair criterion via descent on the maximal term of a representation.
lemma good_of_pairs (g : I → MvPolynomial σ K) (hm : ∀ i, m.Monic (g i))
    (pair : ∀ d i j, m.degree (g i) ≤ d → m.degree (g j) ≤ d →
      normTerm m g d i - normTerm m g d j ∈ lower m g d) : Good m g := by
  classical
  intro p hp hn
  obtain ⟨b,hb⟩ := bounded m g hp
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    let d := m.toSyn.symm b
    have hd : m.toSyn d = b := m.toSyn.apply_symm_apply b
    let L := cut m g (fun e => m.toSyn e < b)
    have escape (h : p ∈ L) : ∃ i, m.degree (g i) ≤ m.degree p := by
      rcases strict_bounded m g h with h | ⟨a,ha,ha'⟩
      · exact (hn h).elim
      exact ih a ha ha'
    by_cases htop : ∃ j, m.degree (g j) ≤ d
    · obtain ⟨j,hj⟩ := htop
      by_cases hpd : m.degree p = d
      · exact ⟨j,by rwa [hpd]⟩
      let t := term g j (d - m.degree (g j))
      have hzero : coeff d p = 0 := by
        apply m.coeff_eq_zero_of_lt
        apply lt_of_le_of_ne _ (fun h => hpd (m.toSyn.injective h))
        rw [m.degree_le_iff]
        intro e he
        by_contra! h
        exact (mem_support_iff.mp he) (coeff_cut m g hm (fun _ hk => hk.trans_lt (hd ▸ h)) hb)
      have H : ∀ q ∈ cut m g (fun e => m.toSyn e ≤ b), q - coeff d q • t ∈ L := by
        intro q hq
        induction hq using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨i,a,ha,rfl⟩ := hx
          rcases ha.lt_or_eq with h | h
          · rw [m.coeff_eq_zero_of_lt (by rw [term_degree m g (hm i),hd]; exact h), zero_smul, sub_zero]
            exact term_mem m g i a h
          · have he : a + m.degree (g i) = d := m.toSyn.injective (h.trans hd.symm)
            have hh : m.degree (g i) ≤ d := he ▸ le_add_self
            have ha' : a = d - m.degree (g i) := by rw [← he, add_tsub_cancel_right]
            have hcoeff : coeff d (term g i a) = 1 := by
              rw [← he, ← term_degree m g (hm i)]
              exact (term_monic m g (hm i) a).coeff_degree
            rw [hcoeff, one_smul, ha']
            simpa only [L, t, hd, normTerm, lower] using pair d i j hh hj
        | zero => simp
        | add x y hx hy ihx ihy =>
          rw [coeff_add, add_smul, add_sub_add_comm]
          exact L.add_mem ihx ihy
        | smul r x hx ih =>
          rw [coeff_smul, smul_eq_mul, ← smul_smul, ← smul_sub]
          exact L.smul_mem r ih
      exact escape (by simpa [hzero] using H p hb)
    · apply escape
      apply Submodule.span_mono _ hb
      rintro _ ⟨i,e,he,rfl⟩
      refine ⟨i,e,lt_of_le_of_ne he ?_,rfl⟩
      intro heq
      have h : e + m.degree (g i) = d := m.toSyn.injective (heq.trans hd.symm)
      exact htop ⟨i,h ▸ le_add_self⟩

lemma inf_mul (g : I → MvPolynomial σ K) (h : J → MvPolynomial σ K)
    (hg : Good m g) (hh : Good m h) (gm : ∀ i, m.Monic (g i)) (hm : ∀ j, m.Monic (h j))
    (disj : ∀ i j, m.degree (g i) ⊓ m.degree (h j) = 0) :
    Ideal.span (Set.range g) ⊓ Ideal.span (Set.range h) = Ideal.span (Set.range g) * Ideal.span (Set.range h) := by
  classical
  apply le_antisymm _ Ideal.mul_le_inf
  intro p
  generalize ht : m.toSyn (m.degree p) = t
  induction t using WellFoundedLT.induction generalizing p with
  | ind t ih =>
    intro hp
    by_cases hp0 : p = 0
    · simp [hp0]
    obtain ⟨i,hi⟩ := hg p hp.1 hp0
    obtain ⟨j,hj⟩ := hh p hp.2 hp0
    let q := g i * h j
    have qm : m.Monic q := (gm i).mul (hm j)
    have hq : q ∈ Ideal.span (Set.range g) * Ideal.span (Set.range h) :=
      Ideal.mul_mem_mul (Ideal.subset_span ⟨i,rfl⟩) (Ideal.subset_span ⟨j,rfl⟩)
    have hqp : m.degree q ≤ m.degree p := by
      rw [show m.degree q = m.degree (g i) + m.degree (h j) from m.degree_mul (gm i).ne_zero (hm j).ne_zero]
      intro x
      have hx := DFunLike.congr_fun (disj i j) x
      change min (m.degree (g i) x) (m.degree (h j) x) = 0 at hx
      have hix := hi x
      have hjx := hj x
      change m.degree (g i) x + m.degree (h j) x ≤ m.degree p x
      omega
    have hunit : IsUnit (m.leadingCoeff q) := by rw [qm.leadingCoeff_eq_one]; exact isUnit_one
    let u := monomial (m.degree p - m.degree q) (↑hunit.unit⁻¹ * m.leadingCoeff p) * q
    have hu : u ∈ Ideal.span (Set.range g) * Ideal.span (Set.range h) := Ideal.mul_mem_left _ _ hq
    have hr : p - u ∈ Ideal.span (Set.range g) ⊓ Ideal.span (Set.range h) :=
      (Ideal.span (Set.range g) ⊓ Ideal.span (Set.range h)).sub_mem hp (Ideal.mul_le_inf hu)
    suffices p - u ∈ Ideal.span (Set.range g) * Ideal.span (Set.range h) by
      simpa using (Ideal.span (Set.range g) * Ideal.span (Set.range h)).add_mem this hu
    by_cases hd : m.degree p = 0
    · have hqd : m.degree q = 0 := le_antisymm (hd ▸ hqp) zero_le
      have hqu : q = 1 := by rw [m.eq_C_of_degree_eq_zero hqd, qm.leadingCoeff_eq_one, map_one]
      rw [Ideal.eq_top_of_isUnit_mem _ hq (hqu ▸ isUnit_one)]
      trivial
    · apply ih (m.toSyn (m.degree (p-u))) _ rfl hr
      rw [← ht]
      exact m.degree_reduce_lt hunit hqp hd

end Algebra

noncomputable def wh {σ : Type*} [LinearOrder σ] (w : σ → ℕ) :
    (σ →₀ ℕ) →+ (ℕ ×ₗ Lex (σ →₀ ℕ)) where
  toFun e := toLex (Finsupp.weight w e, toLex e)
  map_zero' := by change toLex (Finsupp.weight w 0, toLex 0) = toLex (0, toLex 0); rw [map_zero]
  map_add' a b := by
    change toLex (Finsupp.weight w (a+b), toLex (a+b)) =
      toLex (Finsupp.weight w a + Finsupp.weight w b, toLex (a+b))
    rw [map_add]

noncomputable def word {σ : Type*} [LinearOrder σ] [Finite σ] (w : σ → ℕ) : MonomialOrder σ where
  syn := AddMonoidHom.mrange (wh w)
  addCommMonoidSyn := inferInstance
  linearOrderSyn := inferInstance
  toSyn := AddEquiv.ofBijective ((wh w).codRestrict (AddMonoidHom.mrange (wh w)) (fun x => ⟨x,rfl⟩))
    ⟨fun x y h => congrArg (fun z : AddMonoidHom.mrange (wh w) => (ofLex z.val).2) h, fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  toSyn_monotone := by
    intro a b hab
    change toLex (Finsupp.weight w a, toLex a) ≤ toLex (Finsupp.weight w b, toLex b)
    have hh : Finsupp.weight w a ≤ Finsupp.weight w b := by
      conv_rhs => rw [← tsub_add_cancel_of_le hab, map_add]
      exact le_add_self
    exact Prod.Lex.toLex_mono ⟨hh, Finsupp.toLex_monotone hab⟩
  wellFoundedLT_syn := inferInstance

lemma word_lt {σ : Type*} [LinearOrder σ] [Finite σ] (w : σ → ℕ) {a b : σ →₀ ℕ}
    (h : Finsupp.weight w a < Finsupp.weight w b) : (word w).toSyn a < (word w).toSyn b := by
  change toLex (Finsupp.weight w a, toLex a) < toLex (Finsupp.weight w b, toLex b)
  exact Prod.Lex.left _ _ h

noncomputable def exponent {σ ι : Type*} [Fintype ι] (v : ι → σ) : σ →₀ ℕ :=
  ∑ i, Finsupp.single (v i) 1

lemma weight_exp {σ ι : Type*} [Fintype ι] (w : σ → ℕ) (v : ι → σ) :
    Finsupp.weight w (exponent v) = ∑ i, w (v i) := by
  simp [exponent, map_sum, Finsupp.weight_single]

lemma exp_apply {σ ι : Type*} [Fintype ι] {v : ι → σ} [DecidablePred (· ∈ Set.range v)]
    (hv : Function.Injective v) (x : σ) : exponent v x = if x ∈ Set.range v then 1 else 0 := by
  classical
  simp only [exponent, Finsupp.finsetSum_apply, Finsupp.single_apply]
  split_ifs with h
  · obtain ⟨i,rfl⟩ := h
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hv.ne hj]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun he => h ⟨i,he⟩)

lemma exp_inj {σ β : Type*} {d : ℕ} (v : Fin d × β ↪ σ) (a : Fin d → β) : Function.Injective (fun i => v (i,a i)) :=
  fun _ _ h => congrArg Prod.fst (v.injective h)

lemma mono_nat_rearr {ι : Type*} [Fintype ι] [LinearOrder ι] {r s : ι → ℕ}
    (hr : Monotone r) (hs : Monotone s) {p : Equiv.Perm ι}
    (h : ¬ Monovary (r ∘ p) s) : ∑ i, r (p i) * s i < ∑ i, r i * s i :=
  (hr.monovary hs).sum_comp_perm_mul_lt_sum_mul_iff.mpr h

section Minor
variable {σ β K : Type*} [Field K] {d : ℕ}

noncomputable def minor (v : Fin d × β → σ) (a : Fin d → β) : MvPolynomial σ K :=
  (Matrix.of fun i j => X (v (i,a j))).det

noncomputable abbrev minors [LinearOrder β] (v : Fin d × β → σ) (a : Fin d ↪o β) : MvPolynomial σ K := minor v a

lemma minor_expansion (v : Fin d × β → σ) (a : Fin d → β) :
    minor v a = ∑ p : Equiv.Perm (Fin d),
      monomial (exponent (fun i => v (p i,a i))) (↑↑(Equiv.Perm.sign p) : K) := by
  classical
  rw [minor, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro p _
  change (↑↑(Equiv.Perm.sign p) : MvPolynomial σ K) * (∏ i, X (v (p i, a i))) = _
  rw [← map_intCast (MvPolynomial.C : K →+* MvPolynomial σ K)]
  simp only [exponent, X, ← monomial_sum_one, C_mul_monomial, mul_one]

variable [LinearOrder σ] [Finite σ] [LinearOrder β]

lemma diag_perm_lt (w : σ → ℕ) (v : Fin d × β → σ) (R : Fin d → ℕ) (C : β → ℕ)
    (hw : ∀ i b, w (v (i,b)) = R i * C b) (hr : StrictMono R) (hc : StrictMono C)
    (a : Fin d ↪o β) (p : Equiv.Perm (Fin d)) (hp : p ≠ 1) :
    (word w).toSyn (exponent (fun i => v (p i,a i))) < (word w).toSyn (exponent (fun i => v (i,a i))) := by
  apply word_lt
  rw [weight_exp, weight_exp]
  simp only [hw]
  apply mono_nat_rearr hr.monotone (hc.comp a.strictMono).monotone
  intro H
  have H' : StrictMono p := by
    intro i j h
    exact hr.lt_iff_lt.mp ((H (hc (a.strictMono h))).lt_of_ne (hr.injective.ne (p.injective.ne h.ne)))
  apply hp
  exact Equiv.ext fun i => H'.apply_eq

lemma minor_lead (w : σ → ℕ) (v : Fin d × β → σ) (R : Fin d → ℕ) (C : β → ℕ)
    (hw : ∀ i b, w (v (i,b)) = R i * C b) (hr : StrictMono R) (hc : StrictMono C)
    (a : Fin d ↪o β) : (word w).degree (minor v a : MvPolynomial σ K) = exponent (fun i => v (i,a i)) ∧
    (word w).Monic (minor v a : MvPolynomial σ K) := by
  classical
  let T (p : Equiv.Perm (Fin d)) : MvPolynomial σ K :=
    monomial (exponent (fun i => v (p i,a i))) (↑↑(Equiv.Perm.sign p) : K)
  let e := exponent (fun i => v (i,a i))
  have heq : minor v a = (∑ p, T p) := minor_expansion v a
  have hlt (p : Equiv.Perm (Fin d)) (hp : p ≠ 1) := diag_perm_lt w v R C hw hr hc a p hp
  have ht1 : T 1 = monomial e 1 := by simp [T, e]
  have hcoef : coeff e (minor v a : MvPolynomial σ K) = 1 := by
    rw [heq, coeff_sum, Finset.sum_eq_single 1]
    · simp [ht1]
    · intro p _ hp
      apply (word w).coeff_eq_zero_of_lt
      exact ((word w).degree_monomial_le _).trans_lt (hlt p hp)
    · simp
  have hub : (word w).toSyn ((word w).degree (minor v a : MvPolynomial σ K)) ≤ (word w).toSyn e := by
    rw [heq]
    refine (MonomialOrder.degree_sum_le (m := word w) (s := Finset.univ) (f := T)).trans (Finset.sup_le ?_)
    intro p _
    by_cases hp : p = 1
    · subst p
      rw [ht1]
      exact (word w).degree_monomial_le _
    · exact ((word w).degree_monomial_le _).trans (le_of_lt (hlt p hp))
  have hdeg := (word w).toSyn.injective (le_antisymm hub ((word w).le_degree (mem_support_iff.mpr (hcoef.trans_ne one_ne_zero))))
  exact ⟨hdeg, by change coeff ((word w).degree _) _ = 1; rwa [hdeg]⟩

end Minor

lemma above_val {d : ℕ} (p : Fin (d+1)) (i : Fin d) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val + 1 := by
  unfold Fin.succAbove
  split <;> rename_i h <;> simp [Fin.lt_def] at h ⊢ <;> omega

lemma above_both {d : ℕ} (k i : Fin d) (h : i ≠ k) :
    k.castSucc.succAbove i = k.succ.succAbove i := by
  apply Fin.ext
  simp only [above_val, Fin.val_castSucc, Fin.val_succ]
  have hh : i.val ≠ k.val := fun he => h (Fin.ext he)
  split <;> split <;> omega

lemma pred_val {d : ℕ} (k : Fin d) (j : Fin (d+1)) :
    (k.predAbove j).val = if j.val ≤ k.val then j.val else j.val - 1 := by
  unfold Fin.predAbove
  split <;> rename_i h <;> simp [Fin.lt_def] at h ⊢ <;> omega

lemma pred_mono {d : ℕ} (k : Fin d) : Monotone k.predAbove := by
  intro i j h
  change i.val ≤ j.val at h
  change (k.predAbove i).val ≤ (k.predAbove j).val
  simp only [pred_val]
  split <;> split <;> omega

lemma pred_succ_above {d : ℕ} (k i : Fin d) : k.predAbove (k.succ.succAbove i) = i := by
  apply Fin.ext
  simp only [above_val, pred_val, Fin.val_succ]
  split <;> split <;> omega

lemma ins_strict {d : ℕ} {β : Type*} [LinearOrder β] (a b : Fin d ↪o β) (k : Fin d)
    (hab : a k < b k) (he : ∀ i ≠ k, a i = b i) :
    StrictMono (k.succ.insertNth (b k) (fun i => a i)) := by
  intro x y hxy
  rcases Fin.eq_self_or_eq_succAbove k.succ x with rfl | ⟨i,rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove k.succ y with rfl | ⟨j,rfl⟩
  · exact (lt_irrefl _ hxy).elim
  · simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have hj : k < j := by
      simp only [Fin.lt_def, above_val, Fin.val_succ] at hxy ⊢
      split at hxy <;> omega
    rw [he j hj.ne']
    exact b.strictMono hj
  · simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have hi : i ≤ k := by
      simp only [Fin.lt_def, above_val, Fin.val_succ, Fin.le_def] at hxy ⊢
      split at hxy <;> omega
    exact (a.monotone hi).trans_lt hab
  · simp only [Fin.insertNth_apply_succAbove]
    exact a.strictMono (k.succ.succAboveOrderEmb.strictMono.lt_iff_lt.mp hxy)

lemma ins_pair {d : ℕ} {β : Type*} [LinearOrder β] (a b : Fin d ↪o β) (k : Fin d)
    (he : ∀ i ≠ k, a i = b i) :
    (fun i => k.succ.insertNth (α := fun _ => β) (b k) (fun j => a j) (k.castSucc.succAbove i)) = (fun i => b i) := by
  funext i
  by_cases hi : i = k
  · subst i
    rw [Fin.succAbove_of_le_castSucc _ _ le_rfl, Fin.insertNth_apply_same]
  · rw [above_both k i hi, Fin.insertNth_apply_succAbove, he i hi]

lemma rem_lt {d : ℕ} (R : Fin d → ℕ) (hr : StrictMono R) (S : Fin (d+1) → ℕ) (hs : StrictMono S)
    (k : Fin d) (j : Fin (d+1)) (h₁ : j ≠ k.castSucc) (h₂ : j ≠ k.succ) :
    R k * S j + (∑ i, R i * S (j.succAbove i)) < ∑ j, R (k.predAbove j) * S j := by
  let p := (finSuccEquiv' j).trans (finSuccEquiv' k.succ).symm
  have hp₀ : p j = k.succ := by simp [p]
  have hp₁ (i : Fin d) : p (j.succAbove i) = k.succ.succAbove i := by simp [p]
  have H := mono_nat_rearr (hr.monotone.comp (pred_mono k)) hs.monotone (p := p)
  have H' : ¬ Monovary ((R ∘ k.predAbove) ∘ p) S := by
    intro H'
    have hne₁ : j.val ≠ k.val := fun he => h₁ (Fin.ext he)
    have hne₂ : j.val ≠ k.val + 1 := fun he => h₂ (Fin.ext he)
    by_cases hj : j.val < k.val
    · let i : Fin d := ⟨j.val, by have := k.isLt; omega⟩
      have hji : j < j.succAbove i := by
        change j.val < (j.succAbove i).val
        simp [above_val, i]
      have h := H' (hs hji)
      change R (k.predAbove (p j)) ≤ R (k.predAbove (p (j.succAbove i))) at h
      rw [hp₀, hp₁, Fin.predAbove_succ_self, pred_succ_above] at h
      exact (not_le_of_gt (hr (show i < k from hj))) h
    · let i : Fin d := ⟨j.val - 1, by have := j.isLt; omega⟩
      have hij : j.succAbove i < j := by
        change (j.succAbove i).val < j.val
        rw [above_val, if_pos (show i.val < j.val from by dsimp [i]; omega)]
        dsimp [i]
        omega
      have h := H' (hs hij)
      change R (k.predAbove (p (j.succAbove i))) ≤ R (k.predAbove (p j)) at h
      rw [hp₀, hp₁, Fin.predAbove_succ_self, pred_succ_above] at h
      exact (not_le_of_gt (hr (show k < i from by change k.val < j.val - 1; omega))) h
  have HH := H H'
  rw [Fin.sum_univ_succAbove _ j] at HH
  simpa [Function.comp_def, hp₀, hp₁, pred_succ_above] using HH

lemma erase_two {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M] (f : ι → M) (p q : ι) (hn : q ≠ p) :
    ∑ j, f j = (∑ j ∈ ((Finset.univ.erase p).erase q), f j) + f q + f p := by
  rw [Finset.sum_erase_add (Finset.univ.erase p) f (Finset.mem_erase.mpr ⟨hn,Finset.mem_univ _⟩),
    Finset.sum_erase_add Finset.univ f (Finset.mem_univ p)]

section Pairs
variable {σ β K : Type*} [LinearOrder β] [Field K] {d : ℕ}

lemma laplace (v : Fin d × β → σ) (k : Fin d) (l : Fin (d+1) → β) :
    ∑ j, ((-1 : K)^j.val) • (X (R := K) (v (k,l j)) * minor v (fun i => l (j.succAbove i))) = 0 := by
  classical
  let A : Matrix (Fin (d+1)) (Fin (d+1)) (MvPolynomial σ K) :=
    Matrix.of fun i j => X (v (Fin.cons (α := fun _ => Fin d) k id i,l j))
  have hz : A.det = 0 := Matrix.det_zero_of_row_eq (Fin.succ_ne_zero k).symm (by funext j; simp [A])
  rw [Matrix.det_succ_row_zero] at hz
  convert hz using 1
  apply Finset.sum_congr rfl
  intro j _
  simp [smul_eq_C_mul, map_pow, mul_assoc, A, minor, Matrix.submatrix]

lemma pred_special (k : Fin d) (j : Fin (d+1)) (h : j = k.castSucc ∨ j = k.succ) :
    k.predAbove j = k := by rcases h with rfl | rfl <;> simp

lemma pred_rem (k i : Fin d) (j : Fin (d+1)) (h : j = k.castSucc ∨ j = k.succ) :
    k.predAbove (j.succAbove i) = i := by
  rcases h with rfl | rfl
  · exact Fin.predAbove_succAbove k i
  · exact pred_succ_above k i

lemma special_exp (v : Fin d × β → σ) (k : Fin d) (l : Fin (d+1) → β) (j : Fin (d+1))
    (h : j = k.castSucc ∨ j = k.succ) :
    exponent (fun t => v (k.predAbove t,l t)) =
      Finsupp.single (v (k,l j)) 1 + exponent (fun i => v (i,l (j.succAbove i))) := by
  unfold exponent
  rw [Fin.sum_univ_succAbove _ j]
  simp only [pred_special k j h, pred_rem k _ j h]

-- An adjacent pair is resolved by expanding a determinant with a repeated row.
lemma adjacent_union (m : MonomialOrder σ) (v : Fin d × β ↪ σ)
    (hl : ∀ a : Fin d ↪o β, m.degree (minors (K := K) v a) = exponent (fun i => v (i,a i)))
    (k : Fin d) (l : Fin (d+1) ↪o β)
    (hlt : ∀ j : Fin (d+1), j ≠ k.castSucc → j ≠ k.succ →
      m.toSyn (Finsupp.single (v (k,l j)) 1 + exponent (fun i => v (i,l (j.succAbove i)))) <
      m.toSyn (exponent (fun t => v (k.predAbove t,l t))))
    (D : σ →₀ ℕ) (ha : m.degree (minors (K := K) v (k.castSucc.succAboveOrderEmb.trans l)) ≤ D)
    (hb : m.degree (minors (K := K) v (k.succ.succAboveOrderEmb.trans l)) ≤ D) :
    normTerm m (minors (K := K) v) D (k.castSucc.succAboveOrderEmb.trans l) -
      normTerm m (minors (K := K) v) D (k.succ.succAboveOrderEmb.trans l) ∈ lower m (minors (K := K) v) D := by
  classical
  let g := minors (K := K) v
  let p := k.castSucc
  let q := k.succ
  let a (j : Fin (d+1)) := j.succAboveOrderEmb.trans l
  let s (j : Fin (d+1)) := Finsupp.single (v (k,l j)) 1
  let E := exponent (fun t => v (k.predAbove t,l t))
  let T (j : Fin (d+1)) := term g (a j) (s j)
  have he (j : Fin (d+1)) (hj : j = p ∨ j = q) : E = s j + m.degree (g (a j)) := by
    change E = s j + m.degree (minors (K := K) v (a j))
    rw [hl]
    exact special_exp v k l j hj
  have hE : E ≤ D := by
    intro x
    let F (j : Fin (d+1)) := v (k.predAbove j,l j)
    change exponent F x ≤ D x
    have hF : Function.Injective F := fun _ _ h => l.injective (congrArg Prod.snd (v.injective h))
    rw [exp_apply hF]
    split_ifs with hx
    · obtain ⟨j,rfl⟩ := hx
      rcases Fin.eq_self_or_eq_succAbove q j with rfl | ⟨i,rfl⟩
      · have h := ha (v (k,l q))
        rw [hl] at h
        rw [exp_apply (exp_inj v (a p)), if_pos (show v (k,l q) ∈ Set.range (fun i => v (i,a p i)) from ⟨k, by
          change v (k,l (k.castSucc.succAbove k)) = _
          rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]⟩)] at h
        simpa [F,q] using h
      · have h := hb (v (i,l (q.succAbove i)))
        rw [hl] at h
        rw [exp_apply (exp_inj v (a q)), if_pos (show v (i,l (q.succAbove i)) ∈ Set.range (fun x => v (x,a q x)) from ⟨i,rfl⟩)] at h
        simpa [F,q,pred_succ_above] using h
    · exact Nat.zero_le _
  let L := lower m g E
  have hrem (j : Fin (d+1)) (h₁ : j ≠ p) (h₂ : j ≠ q) : T j ∈ L :=
    term_mem m g (a j) (s j) (by
      change m.toSyn (s j + m.degree (minors (K := K) v (a j))) < m.toSyn E
      rw [hl]
      exact hlt j h₁ h₂)
  let f (j : Fin (d+1)) := ((-1 : K)^j.val) • T j
  have hsum : (∑ j, f j) = 0 := laplace v k l
  rw [erase_two f p q (by simp [p,q,Fin.ext_iff])] at hsum
  let U := ∑ j ∈ ((Finset.univ.erase p).erase q), f j
  have hsmall : U ∈ L := by
    apply L.sum_mem
    intro j hj
    rw [Finset.mem_erase, Finset.mem_erase] at hj
    exact L.smul_mem _ (hrem j hj.2.1 hj.1)
  have hfd : f q + f p = (-1 : K)^k.val • (T p - T q) := by
    change ((-1 : K)^(k.val+1)) • T q + ((-1 : K)^k.val) • T p = _
    rw [pow_succ, mul_neg, mul_one, neg_smul, smul_sub, sub_eq_add_neg, add_comm]
  have hneg : f q + f p = -U := by
    have H : U + f q + f p = 0 := hsum
    calc
      _ = U + f q + f p - U := by abel
      _ = _ := by rw [H, zero_sub]
  have hs : (-1 : K)^k.val • (T p - T q) ∈ L := hfd ▸ (hneg ▸ L.neg_mem hsmall : f q + f p ∈ L)
  have hbase : T p - T q ∈ L := by
    have h := L.smul_mem (((-1 : K)^k.val)⁻¹) hs
    rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)), one_smul] at h
  have hshift := cut_shift m g (D-E) (P := fun e => m.toSyn e < m.toSyn E)
    (Q := fun e => m.toSyn e < m.toSyn D) (fun e h => by
      change m.toSyn (D-E+e) < m.toSyn D
      conv_rhs => rw [← tsub_add_cancel_of_le hE]
      rw [map_add, map_add]
      exact add_lt_add_right h _) hbase
  rw [mul_sub] at hshift
  have hrewrite (j : Fin (d+1)) (hj : j = p ∨ j = q) :
      monomial (D-E) (1 : K) * T j = normTerm m g D (a j) := by
    change monomial (D-E) (1 : K) * term g (a j) (s j) = term g (a j) (D - m.degree (g (a j)))
    rw [term_shift]
    apply congrArg (term g (a j))
    have eq : D-E+s j+m.degree (g (a j)) = D := by
      rw [add_assoc, ← he j hj]
      exact tsub_add_cancel_of_le hE
    have H := congrArg (fun x => x - m.degree (g (a j))) eq
    simpa only [add_tsub_cancel_right] using H
  rw [hrewrite p (Or.inl rfl), hrewrite q (Or.inr rfl)] at hshift
  exact hshift

lemma mixed_le (v : Fin d × β ↪ σ) (a b z : Fin d → β) (D : σ →₀ ℕ)
    (ha : exponent (fun i => v (i,a i)) ≤ D) (hb : exponent (fun i => v (i,b i)) ≤ D)
    (hz : ∀ i, z i = a i ∨ z i = b i) : exponent (fun i => v (i,z i)) ≤ D := by
  classical
  intro x
  rw [exp_apply (exp_inj v z)]
  split_ifs with hx
  · obtain ⟨i,rfl⟩ := hx
    change 1 ≤ D (v (i,z i))
    rcases hz i with h | h
    · have H := ha (v (i,a i))
      rw [exp_apply (exp_inj v a), if_pos ⟨i,rfl⟩] at H
      rwa [h]
    · have H := hb (v (i,b i))
      rw [exp_apply (exp_inj v b), if_pos ⟨i,rfl⟩] at H
      rwa [h]
  · exact Nat.zero_le _

lemma pair_of_adjacent (m : MonomialOrder σ) (v : Fin d × β ↪ σ) (C : β → ℕ) (hc : StrictMono C)
    (hl : ∀ a : Fin d ↪o β, m.degree (minors (K := K) v a) = exponent (fun i => v (i,a i)))
    (D : σ →₀ ℕ) (a b : Fin d ↪o β)
    (ha : m.degree (minors (K := K) v a) ≤ D) (hb : m.degree (minors (K := K) v b) ≤ D)
    (adj : ∀ (a b : Fin d ↪o β) (k : Fin d), m.degree (minors (K := K) v a) ≤ D →
      m.degree (minors (K := K) v b) ≤ D → a k < b k → (∀ i ≠ k, a i = b i) →
      normTerm m (minors (K := K) v) D b - normTerm m (minors (K := K) v) D a ∈ lower m (minors (K := K) v) D) :
    normTerm m (minors (K := K) v) D a - normTerm m (minors (K := K) v) D b ∈ lower m (minors (K := K) v) D := by
  classical
  let T := normTerm m (minors (K := K) v) D
  let L := lower m (minors (K := K) v) D
  have bounded_mix (x y z : Fin d ↪o β) (hx : m.degree (minors (K := K) v x) ≤ D)
      (hy : m.degree (minors (K := K) v y) ≤ D) (hz : ∀ i, z i = x i ∨ z i = y i) :
      m.degree (minors (K := K) v z) ≤ D := by
    rw [hl] at hx hy ⊢
    exact mixed_le v x y z D hx hy hz
  have down (x y : Fin d ↪o β) (hx : m.degree (minors (K := K) v x) ≤ D)
      (hy : m.degree (minors (K := K) v y) ≤ D) (hxy : ∀ i, y i ≤ x i) : T x - T y ∈ L := by
    generalize hw : (∑ i, C (x i)) = W
    induction W using Nat.strong_induction_on generalizing x with
    | h W ih =>
      by_cases h : x = y
      · simp [h]
      have H : ∃ i, y i ≠ x i := by
        by_contra! hh
        apply h
        ext i
        exact (hh i).symm
      let s := Finset.univ.filter fun i => y i ≠ x i
      have sn : s.Nonempty := by
        obtain ⟨i,hi⟩ := H
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      let k := s.min' sn
      have hk : y k < x k := (hxy k).lt_of_ne ((Finset.mem_filter.mp (s.min'_mem sn)).2)
      have he (i : Fin d) (hi : i < k) : x i = y i := by
        by_contra hn
        exact (not_le_of_gt hi) (s.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hn⟩))
      let f := Function.update (fun i => x i) k (y k)
      have hf' (i : Fin d) (h : i ≠ k) : f i = x i := Function.update_of_ne h ..
      have hfk : f k = y k := Function.update_self ..
      have hf : StrictMono f := by
        intro i j hij
        by_cases hi : i = k
        · subst i
          rw [hfk, hf' j hij.ne']
          exact (hxy k).trans_lt (x.strictMono hij)
        by_cases hj : j = k
        · subst j
          rw [hf' i hi, hfk, he i hij]
          exact y.strictMono hij
        rw [hf' i hi, hf' j hj]
        exact x.strictMono hij
      let z := OrderEmbedding.ofStrictMono f hf
      have hzx (i : Fin d) (h : i ≠ k) : z i = x i := hf' i h
      have hzk : z k = y k := hfk
      have hz : ∀ i, z i = x i ∨ z i = y i := by
        intro i
        by_cases hi : i = k
        · exact Or.inr (hi ▸ hzk)
        · exact Or.inl (hzx i hi)
      have hz' := bounded_mix x y z hx hy hz
      have hw' : ∑ i, C (z i) < W := by
        rw [← hw]
        apply Finset.sum_lt_sum
        · intro i _
          rcases hz i with h | h
          · rw [h]
          · rw [h]; exact hc.monotone (hxy i)
        · exact ⟨k,Finset.mem_univ _,by rw [hzk]; exact hc hk⟩
      have step : T x - T z ∈ L := adj z x k hz' hx (hzk ▸ hk) hzx
      have tail := ih _ hw' z hz' (fun i => (hz i).elim (fun h => h ▸ hxy i) (fun h => h ▸ le_rfl)) rfl
      simpa only [sub_add_sub_cancel] using L.add_mem step tail
  let z := OrderEmbedding.ofStrictMono (fun i => min (a i) (b i)) (by
    intro i j h
    exact lt_min ((min_le_left ..).trans_lt (a.strictMono h)) ((min_le_right ..).trans_lt (b.strictMono h)))
  have hz := bounded_mix a b z ha hb (fun i => min_choice (a i) (b i))
  have h₁ := down a z ha hz (fun i => min_le_left ..)
  have h₂ := down b z hb hz (fun i => min_le_right ..)
  have he : T a - T z - (T b - T z) = T a - T b := by abel
  exact he ▸ L.sub_mem h₁ h₂

variable [LinearOrder σ] [Finite σ]

lemma good_minors (w : σ → ℕ) (v : Fin d × β ↪ σ) (R : Fin d → ℕ) (C : β → ℕ)
    (hw : ∀ i b, w (v (i,b)) = R i * C b) (hr : StrictMono R) (hc : StrictMono C) :
    Good (word w) (minors (K := K) v) := by
  classical
  have h (a : Fin d ↪o β) := minor_lead (K := K) w v R C hw hr hc a
  apply good_of_pairs _ _ (fun a => (h a).2)
  intro D a b ha hb
  apply pair_of_adjacent (word w) v C hc (fun a => (h a).1) D a b ha hb
  intro x y k hx hy hk he
  let l := OrderEmbedding.ofStrictMono (k.succ.insertNth (y k) (fun i => x i)) (ins_strict x y k hk he)
  have hp : k.castSucc.succAboveOrderEmb.trans l = y := by
    apply RelEmbedding.ext
    exact congrFun (ins_pair x y k he)
  have hq : k.succ.succAboveOrderEmb.trans l = x := by
    apply RelEmbedding.ext
    intro i
    exact Fin.insertNth_apply_succAbove (α := fun _ => β) k.succ (y k) (fun j => x j) i
  have H := adjacent_union (K := K) (word w) v (fun a => (h a).1) k l (fun j h₁ h₂ => by
    apply word_lt
    rw [map_add, Finsupp.weight_single, weight_exp, weight_exp]
    simp only [one_smul, hw]
    exact rem_lt R hr (fun j => C (l j)) (hc.comp l.strictMono) k j h₁ h₂) D (hp.symm ▸ hy) (hq.symm ▸ hx)
  rwa [hp,hq] at H

end Pairs

lemma fin_lb {d : ℕ} (f : Fin d → ℕ) (hf : StrictMono f) (i : Fin d) : i.val ≤ f i := by
  suffices ∀ t : ℕ, ∀ ht : t < d, t ≤ f ⟨t, ht⟩ from this i.val i.isLt
  intro t
  induction t with
  | zero => exact fun _ => Nat.zero_le _
  | succ t ih =>
    intro ht
    have hh : t < d := by omega
    exact (Nat.succ_le_succ (ih hh)).trans (hf (show (⟨t,hh⟩ : Fin d) < ⟨t+1,ht⟩ from Nat.lt_succ_self t))

section Application
variable {K : Type*} [Field K] {n m c : ℕ}

abbrev Cols (m c : ℕ) := {j : Fin m // j.val + 1 ≠ c+1}

noncomputable def cweight (c : ℕ) (j : Fin m) := if j.val = c then 0 else j.val+1

noncomputable def firstV (n m c : ℕ) : Fin n × Cols m c ↪ (Fin n ×ₗ Fin m) where
  toFun x := (x.1,x.2.val)
  inj' := fun _ _ h => Prod.ext (congrArg (fun x : Fin n ×ₗ Fin m => (ofLex x).1) h)
    (Subtype.ext (congrArg (fun x : Fin n ×ₗ Fin m => (ofLex x).2) h))

noncomputable def secondV (h : c+1 ≤ m) : Fin (c+1) × Fin n ↪ (Fin n ×ₗ Fin m) where
  toFun x := (x.2, Fin.castLE h ((finRotate (c+1)).symm x.1))
  inj' := by
    intro a b H
    exact Prod.ext ((finRotate (c+1)).symm.injective (Fin.castLE_injective h (congrArg (fun x : Fin n ×ₗ Fin m => (ofLex x).2) H)))
      (congrArg (fun x : Fin n ×ₗ Fin m => (ofLex x).1) H)

lemma cweight_second (h : c+1 ≤ m) (i : Fin (c+1)) :
    cweight c (Fin.castLE h ((finRotate (c+1)).symm i)) = i.val := by
  by_cases hi : i = 0
  · subst i
    have hrot : (finRotate (c+1)).symm 0 = Fin.last c := by
      rw [Equiv.symm_apply_eq]
      exact finRotate_last.symm
    simp [cweight,hrot]
  · have hh := coe_finRotate_symm_of_ne_zero hi
    have hh' : i.val ≠ 0 := fun H => hi (Fin.ext H)
    have hi' := i.isLt
    simp only [cweight, Fin.val_castLE, hh]
    rw [if_neg (by omega)]
    omega

lemma spans_one :
    OMA.S_mo_364189.determinantalIdeal n ((Matrix.mvPolynomialX (Fin n) (Fin m) K).submatrix
      id (fun j : Cols m c => j.val)) = Ideal.span (Set.range (minors (K := K) (firstV n m c))) := by
  unfold OMA.S_mo_364189.determinantalIdeal
  apply congrArg Ideal.span
  ext p
  constructor
  · rintro ⟨⟨r,a⟩,rfl⟩
    refine ⟨a, ?_⟩
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    have hr : r i = i := r.strictMono.apply_eq
    change X (R := K) (i, (a j).val) = X (r i, (a j).val)
    rw [hr]
  · rintro ⟨a,rfl⟩
    exact ⟨⟨OrderEmbedding.ofStrictMono id strictMono_id,a⟩,rfl⟩

lemma spans_two (h : c+1 ≤ m) :
    OMA.S_mo_364189.determinantalIdeal (c+1) ((Matrix.mvPolynomialX (Fin n) (Fin m) K).submatrix
      id (Fin.castLE h)) = Ideal.span (Set.range (minors (K := K) (secondV (n:=n) h))) := by
  classical
  let A (a : Fin (c+1) ↪o Fin n) : Matrix (Fin (c+1)) (Fin (c+1)) (MvPolynomial (Fin n ×ₗ Fin m) K) :=
    Matrix.of fun i j => X (a i, Fin.castLE h j)
  let e := (finRotate (c+1)).symm
  let s := Units.map (Int.castRingHom (MvPolynomial (Fin n ×ₗ Fin m) K)).toMonoidHom (Equiv.Perm.sign e)
  have he (a : Fin (c+1) ↪o Fin n) : minors (secondV h) a = (s : MvPolynomial (Fin n ×ₗ Fin m) K) * (A a).det := by
    change ((A a).submatrix id e).transpose.det = _
    rw [Matrix.det_transpose, Matrix.det_permute']
    rfl
  unfold OMA.S_mo_364189.determinantalIdeal
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ ⟨⟨a,b⟩,rfl⟩
    have hb : (b : Fin (c+1) → Fin (c+1)) = id := funext fun _ => b.strictMono.apply_eq
    change ((A a).submatrix id b).det ∈ Ideal.span (Set.range (minors (K := K) (secondV h)))
    rw [hb, Matrix.submatrix_id_id]
    have ht : minors (K := K) (secondV h) a ∈ Ideal.span (Set.range (minors (K := K) (secondV (n:=n) h))) := Ideal.subset_span ⟨a,rfl⟩
    have ht' := Ideal.mul_mem_left _ (↑(s⁻¹)) ht
    simpa [he a, ← mul_assoc] using ht'
  · rintro _ ⟨a,rfl⟩
    rw [he a]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨a,OrderEmbedding.ofStrictMono id strictMono_id⟩,rfl⟩)

lemma diag_disjoint (h : c+1 ≤ m) (a : Fin n ↪o Cols m c) (b : Fin (c+1) ↪o Fin n) :
    exponent (fun i => firstV n m c (i,a i)) ⊓ exponent (fun i => secondV h (i,b i)) = 0 := by
  classical
  ext x
  change min (exponent (fun i => firstV n m c (i,a i)) x) (exponent (fun i => secondV h (i,b i)) x) = 0
  rw [exp_apply (exp_inj (firstV n m c) a), exp_apply (exp_inj (secondV h) b)]
  split_ifs with ha hb hb <;> try simp
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  have H := hi.trans hj.symm
  have H₁ : i = b j := congrArg (fun x : Fin n ×ₗ Fin m => (ofLex x).1) H
  have H₂ : (a i).val = Fin.castLE h ((finRotate (c+1)).symm j) := congrArg (fun x : Fin n ×ₗ Fin m => (ofLex x).2) H
  have hh₁ := fin_lb (fun i => (a i).val.val) a.strictMono i
  have hh₂ := fin_lb (fun j => (b j).val) b.strictMono j
  have hh₃ : (a i).val.val ≠ c := by have := (a i).property; omega
  have hh₄ : cweight c (a i).val = j.val := by rw [H₂]; exact cweight_second h j
  rw [cweight, if_neg hh₃] at hh₄
  rw [← H₁] at hh₂
  omega

end Application
end OMA.DetAux

open OMA.DetAux in
theorem OMA.solution : type_of% @OMA.S_mo_364189.main := by
  intro K _ n m c hnm hc₀ hc
  classical
  cases c with
  | zero => omega
  | succ c =>
    dsimp only
    rw [spans_one (K := K) (c := c), spans_two (K := K) (c := c)]
    let h := hc.trans hnm
    let w (x : Fin n ×ₗ Fin m) := ((ofLex x).1.val+1) * cweight c (ofLex x).2
    let R (i : Fin n) := i.val+1
    let C (j : Cols m c) := j.val.val+1
    have hr : StrictMono R := fun _ _ hij => Nat.succ_lt_succ hij
    have hC : StrictMono C := fun _ _ hij => Nat.succ_lt_succ hij
    have h₁ (i : Fin n) (j : Cols m c) : w (firstV n m c (i,j)) = R i * C j := by
      have hj : j.val.val ≠ c := by have := j.property; omega
      change R i * cweight c j.val = R i * C j
      rw [cweight, if_neg hj]
    have h₂ (i : Fin (c+1)) (j : Fin n) : w (secondV h (i,j)) = i.val * R j := by
      change R j * cweight c (Fin.castLE h ((finRotate (c+1)).symm i)) = _
      rw [cweight_second, mul_comm]
    have hs : StrictMono (Fin.val : Fin (c+1) → ℕ) := (Fin.valOrderEmb _).strictMono
    have hf := minor_lead (K := K) w (firstV n m c) R C h₁ hr hC
    have hg := minor_lead (K := K) w (secondV (n := n) h) Fin.val R h₂ hs hr
    apply OMA.DetAux.inf_mul (word w) _ _ (good_minors w _ R C h₁ hr hC)
      (good_minors w _ Fin.val R h₂ hs hr) (fun a => (hf a).2) (fun b => (hg b).2)
    intro a b
    rw [(hf a).1, (hg b).1]
    exact diag_disjoint h a b