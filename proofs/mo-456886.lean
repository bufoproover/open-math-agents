import OMAStatements.S_mo_456886

open scoped Classical

lemma oma_coord {p : ℕ} [NeZero p] (hp : p.Prime) (hp12 : 12 ≤ p) (c d : ZMod p) (hd : d ≠ 0) :
    3 * Fintype.card {x : ZMod p // ∃ z : ZMod p, c * (x^2 - z^2) = d} ≤ 2 * p := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hc : c = 0
  · subst c
    simp [Ne.symm hd]
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) h'
    omega
  let s := Finset.univ.filter (fun x : ZMod p => ∃ z : ZMod p, c * (x^2 - z^2) = d)
  let t := Finset.univ.filter (fun x : ZMod p => c * x^2 = d)
  have ht : t.card ≤ 2 := by
    by_cases he : t.Nonempty
    · obtain ⟨w,hw⟩ := he
      have hw' : c * w^2 = d := (Finset.mem_filter.mp hw).2
      have hsub : t ⊆ {w, -w} := by
        intro x hx
        have hx' : c * x^2 = d := (Finset.mem_filter.mp hx).2
        have heq : x^2 = w^2 := mul_left_cancel₀ hc (hx'.trans hw'.symm)
        have heq' : (x - w) * (x + w) = 0 := by linear_combination heq
        rcases mul_eq_zero.mp heq' with h | h
        · simp [sub_eq_zero.mp h]
        · have h' : x = -w := eq_neg_of_add_eq_zero_left h
          simp [h']
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  have hroot (x : ↥(s \ t)) : ∃ z : ZMod p, c * ((x : ZMod p)^2 - z^2) = d :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp x.property).1).2
  choose z hz using hroot
  have hzn (x : ↥(s \ t)) : z x ≠ 0 := by
    intro h
    apply (Finset.mem_sdiff.mp x.property).2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by simpa [h] using hz x⟩
  let r (x : ↥(s \ t)) (b : Bool) := if b then z x else -z x
  have hr (x : ↥(s \ t)) (b : Bool) : c * ((x : ZMod p)^2 - (r x b)^2) = d := by
    cases b <;> simpa [r] using hz x
  have hri (x : ↥(s \ t)) : Function.Injective (r x) := by
    have hn : z x ≠ -z x := by
      intro h
      have h' : (2 : ZMod p) * z x = 0 := by linear_combination h
      exact hzn x ((mul_eq_zero.mp h').resolve_left h2)
    intro a b h
    cases a <;> cases b <;> simp_all [r]
  let f : ↥(s \ t) × Bool → ZMod p := fun v => v.1.val - r v.1 v.2
  have hf : Function.Injective f := by
    rintro ⟨x,b⟩ ⟨y,e⟩ h
    change x.val - r x b = y.val - r y e at h
    have hfac (w : ↥(s \ t)) (a : Bool) :
        (c * (w.val - r w a)) * (w.val + r w a) = d := by linear_combination hr w a
    have hn : c * (x.val - r x b) ≠ 0 := by
      intro h0
      apply hd
      simpa [h0] using (hfac x b).symm
    have hs : x.val + r x b = y.val + r y e := by
      apply mul_left_cancel₀ hn
      rw [hfac, h, hfac]
    have hxy : (2 : ZMod p) * (x.val - y.val) = 0 := by linear_combination h + hs
    have hxy' : x = y := Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hxy).resolve_left h2))
    subst y
    have hbe : r x b = r x e := by linear_combination -h
    rw [hri x hbe]
  have hn := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, ZMod.card] at hn
  have hst := Finset.card_sdiff_add_card_inter s t
  have hint : (s ∩ t).card ≤ t.card := Finset.card_le_card Finset.inter_subset_right
  rw [Fintype.card_subtype]
  change 3 * s.card ≤ 2 * p
  omega

lemma oma_subcard {α γ : Type*} [Fintype α] [Fintype γ] {k l : ℕ} (q : Fin k ⊕ Fin l ≃ γ)
    (P : (Fin k ↪ α) → Prop) :
    Fintype.card {f : γ ↪ α // P ((Function.Embedding.inl.trans q.toEmbedding).trans f)} =
      Fintype.card {u : Fin k ↪ α // P u} * (Fintype.card α - k).descFactorial l := by
  classical
  let e : (γ ↪ α) ≃ Σ u : Fin k ↪ α, Fin l ↪ ↥(Set.range u)ᶜ :=
    (q.symm.embeddingCongr (Equiv.refl α)).trans Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted
  have he (f : γ ↪ α) : (e f).1 = (Function.Embedding.inl.trans q.toEmbedding).trans f := rfl
  let e' : {f : γ ↪ α // P ((Function.Embedding.inl.trans q.toEmbedding).trans f)} ≃
      {v : (Σ u : Fin k ↪ α, Fin l ↪ ↥(Set.range u)ᶜ) // P v.1} :=
    e.subtypeEquiv (fun f => by rw [he])
  let e'' : {v : (Σ u : Fin k ↪ α, Fin l ↪ ↥(Set.range u)ᶜ) // P v.1} ≃
      Σ u : {u : Fin k ↪ α // P u}, Fin l ↪ ↥(Set.range u.val)ᶜ :=
    { toFun := fun v => ⟨⟨v.val.1, v.property⟩, v.val.2⟩
      invFun := fun v => ⟨⟨v.1.val, v.2⟩, v.1.property⟩
      left_inv := by rintro ⟨⟨u,v⟩,h⟩; rfl
      right_inv := by rintro ⟨⟨u,h⟩,v⟩; rfl }
  rw [Fintype.card_congr (e'.trans e''), Fintype.card_sigma]
  have hterm (u : {u : Fin k ↪ α // P u}) :
      Fintype.card (Fin l ↪ ↥(Set.range u.val)ᶜ) = (Fintype.card α - k).descFactorial l := by
    rw [Fintype.card_embedding_eq, Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin, Fintype.card_fin]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]

lemma oma_fullcard {α γ : Type*} [Fintype α] [Fintype γ] {k l : ℕ} (q : Fin k ⊕ Fin l ≃ γ) :
    Fintype.card (γ ↪ α) = (Fintype.card α).descFactorial k * (Fintype.card α - k).descFactorial l := by
  simpa using (oma_subcard (α := α) q (fun _ => True))

lemma oma_prod {α : Type*} [Fintype α] {k : ℕ} (P : Fin k → α → Prop) (B : ℝ)
    (h : ∀ i, (Fintype.card {x : α // P i x} : ℝ) ≤ B) :
    (Fintype.card {u : Fin k ↪ α // ∀ i, P i (u i)} : ℝ) ≤ B ^ k := by
  classical
  let f : {u : Fin k ↪ α // ∀ i, P i (u i)} → (∀ i, {x : α // P i x}) :=
    fun u i => ⟨u.val i, u.property i⟩
  have hf : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    ext i
    exact congrArg Subtype.val (congrFun huv i)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_pi] at hc
  have hc' : (Fintype.card {u : Fin k ↪ α // ∀ i, P i (u i)} : ℝ) ≤
      ∏ i : Fin k, (Fintype.card {x : α // P i x} : ℝ) := by exact_mod_cast hc
  refine hc'.trans ?_
  calc
    (∏ i : Fin k, (Fintype.card {x : α // P i x} : ℝ)) ≤ ∏ _i : Fin k, B :=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => h i)
    _ = B ^ k := by simp

lemma oma_lower (p k : ℕ) (h : 4*k ≤ p) : (3*(p:ℝ)/4)^k ≤ (p.descFactorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ p)]
    have hk : (4:ℝ) * k ≤ p := by exact_mod_cast (show 4*k ≤ p by omega)
    rw [mul_comm ((p:ℝ) - k)]
    exact mul_le_mul (ih (by omega)) (by linarith) (by positivity) (by positivity)

lemma oma_sameCard {α : Type*} (x y : Fintype α) : @Fintype.card α x = @Fintype.card α y :=
  congrArg (fun h => @Fintype.card α h) (Subsingleton.elim x y)

set_option maxHeartbeats 2000000 in
lemma oma_probability {p N : ℕ} (hp : p.Prime) (hp12 : 12 ≤ p) (hNp : N ≤ p)
    (C : Fin N → ZMod p) (m : ZMod p) :
    OMA.S_mo_456886.ambiguityProbability hp C m ≤ (p:ℝ) * (8/9:ℝ)^(N/4) := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  let k := N/4
  let l := N-k
  have hkl : k + l = N := by dsimp [k, l]; omega
  let q : Fin k ⊕ Fin l ≃ Fin N := finSumFinEquiv.trans (finCongr hkl)
  let D := {a : ZMod p // a ≠ m}
  let P (a : D) (i : Fin k) (x : ZMod p) :=
    ∃ z : ZMod p, C (q (Sum.inl i)) * (x^2 - z^2) = a.val - m
  let T (a : D) := {f : Fin N ↪ ZMod p // ∀ i : Fin k, P a i (f (q (Sum.inl i)))}
  let samples := (Finset.univ : Finset (Fin N → ZMod p)).filter Function.Injective
  let A (x : Fin N → ZMod p) := ∃ a : ZMod p, a ≠ m ∧
    ∃ z : Fin N → ZMod p, Function.Injective z ∧
      ∀ i, a + C i * z i ^ 2 = m + C i * x i ^ 2
  let bad := samples.filter A
  let U := (2*(p:ℝ)/3)^k
  let L := (3*(p:ℝ)/4)^k
  let R : ℝ := (p-k).descFactorial l
  have hT (a : D) : (Fintype.card (T a) : ℝ) ≤ U * R := by
    have hc : Fintype.card (T a) = Fintype.card {u : Fin k ↪ ZMod p // ∀ i, P a i (u i)} *
        (p-k).descFactorial l := by
      have hc0 := oma_subcard (α := ZMod p) q (fun u => ∀ i, P a i (u i))
      rw [ZMod.card] at hc0
      convert hc0 using 1
      · exact oma_sameCard _ _
      · congr 1
        exact oma_sameCard _ _
    have hP (i : Fin k) : (Fintype.card {x : ZMod p // P a i x} : ℝ) ≤ 2 * (p:ℝ) / 3 := by
      have hh := oma_coord hp hp12 (C (q (Sum.inl i))) (a.val - m) (sub_ne_zero.mpr a.property)
      have hh' : (3:ℝ) * (Fintype.card {x : ZMod p // P a i x} : ℝ) ≤ 2 * (p:ℝ) := by
        exact_mod_cast hh
      linarith only [hh']
    have hu := oma_prod (P a) (2*(p:ℝ)/3) (by
      intro i
      convert hP i using 1 <;> exact congrArg (fun n : ℕ => (n : ℝ)) (oma_sameCard _ _))
    rw [hc, Nat.cast_mul]
    apply mul_le_mul_of_nonneg_right _ (show 0 ≤ R by dsimp [R]; positivity)
    convert hu using 1 <;> first | rfl | exact congrArg (fun n : ℕ => (n : ℝ)) (oma_sameCard _ _)
  have hdata (x : ↥bad) : Function.Injective x.val ∧ ∃ a : D, ∀ i, P a i (x.val (q (Sum.inl i))) := by
    have hx : x.val ∈ samples ∧ A x.val := Finset.mem_filter.mp x.property
    obtain ⟨a, ha, z, _, hz⟩ := hx.2
    refine ⟨(Finset.mem_filter.mp hx.1).2, ⟨a, ha⟩, fun i => ⟨z (q (Sum.inl i)), ?_⟩⟩
    change C (q (Sum.inl i)) * (x.val (q (Sum.inl i))^2 - z (q (Sum.inl i))^2) = a - m
    linear_combination -(hz (q (Sum.inl i)))
  choose a ha using fun x => (hdata x).2
  let f : ↥bad → Σ a : D, T a := fun x => ⟨a x, ⟨⟨x.val, (hdata x).1⟩, ha x⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun v : Σ a : D, T a => v.2.val.toFun) h
  have hb := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_sigma] at hb
  have hb' : (bad.card : ℝ) ≤ ∑ a : D, (Fintype.card (T a) : ℝ) := by exact_mod_cast hb
  have hd : (Fintype.card D : ℝ) ≤ p := by
    have h := Fintype.card_subtype_le (fun a : ZMod p => a ≠ m)
    rw [ZMod.card] at h
    exact_mod_cast h
  have hb'' : (bad.card : ℝ) ≤ (p:ℝ) * (U * R) := by
    calc
      (bad.card : ℝ) ≤ ∑ a : D, (Fintype.card (T a) : ℝ) := hb'
      _ ≤ ∑ _a : D, U * R := Finset.sum_le_sum (fun a _ => hT a)
      _ = (Fintype.card D : ℝ) * (U * R) := by simp [nsmul_eq_mul]
      _ ≤ (p:ℝ) * (U * R) := mul_le_mul_of_nonneg_right hd (by dsimp [U,R]; positivity)
  let se : ↥samples ≃ (Fin N ↪ ZMod p) :=
    { toFun := fun x => ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
      invFun := fun x => ⟨x.toFun, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.injective⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hs := Fintype.card_congr se
  rw [Fintype.card_coe, oma_fullcard q, ZMod.card] at hs
  have hs' : (samples.card : ℝ) = (p.descFactorial k : ℝ) * R := by
    rw [hs, Nat.cast_mul]
  have hpos : 0 < (samples.card : ℝ) := by
    have hp₁ : 0 < p.descFactorial k := Nat.descFactorial_pos.mpr (by omega)
    have hp₂ : 0 < (p-k).descFactorial l := Nat.descFactorial_pos.mpr (by omega)
    rw [hs]
    exact_mod_cast Nat.mul_pos hp₁ hp₂
  have hlo : L * R ≤ (samples.card : ℝ) := by
    rw [hs']
    exact mul_le_mul_of_nonneg_right (oma_lower p k (by dsimp [k]; omega)) (by dsimp [R]; positivity)
  have hU : U = (8/9:ℝ)^k * L := by
    dsimp [U,L]
    rw [← mul_pow]
    congr 1
    ring
  unfold OMA.S_mo_456886.ambiguityProbability
  change (bad.card : ℝ) / (samples.card : ℝ) ≤ (p:ℝ) * (8/9:ℝ)^k
  apply (div_le_iff₀ hpos).2
  calc
    (bad.card : ℝ) ≤ (p:ℝ) * (U * R) := hb''
    _ = (p:ℝ) * (8/9:ℝ)^k * (L * R) := by rw [hU]; ring
    _ ≤ (p:ℝ) * (8/9:ℝ)^k * (samples.card : ℝ) := by gcongr

lemma oma_analytic (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p N : ℕ), 2 ≤ p → N ≤ p → K * Real.log (p:ℝ) ≤ N →
      12 ≤ p ∧ (p:ℝ) * (8/9:ℝ)^(N/4) ≤ ε := by
  let K : ℝ := 72 * (1 + (1 + |Real.log ε|) / Real.log 2)
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro p N hp hNp hN
  have hpR : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hlog : Real.log 2 ≤ Real.log (p:ℝ) := Real.log_le_log (by norm_num) hpR
  have hratio : 1 ≤ Real.log (p:ℝ) / Real.log 2 := (le_div_iff₀ hL).2 (by simpa using hlog)
  have hmul := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 1 + |Real.log ε| by positivity)
  have hrew : K * Real.log (p:ℝ) = 72 * Real.log (p:ℝ) + 72 * ((1 + |Real.log ε|) * (Real.log (p:ℝ) / Real.log 2)) := by
    dsimp [K]
    ring
  rw [hrew] at hN
  have hbig : (72:ℝ) * Real.log (p:ℝ) + 72 * (1 + |Real.log ε|) ≤ N := by nlinarith only [hN, hmul]
  have hN12 : 12 ≤ N := by
    have h : (12:ℝ) ≤ N := by linarith [abs_nonneg (Real.log ε)]
    exact_mod_cast h
  have hK : (N:ℝ) ≤ 8 * ((N/4 : ℕ):ℝ) := by exact_mod_cast (show N ≤ 8 * (N/4) by omega)
  have hq : (8/9:ℝ) ≤ Real.exp (-(1/9:ℝ)) := by
    have h := Real.add_one_le_exp (-(1/9:ℝ))
    linarith
  have he : Real.log (p:ℝ) + -(1/9:ℝ) * ((N/4 : ℕ):ℝ) ≤ Real.log ε := by
    linarith [neg_abs_le (Real.log ε)]
  refine ⟨by omega, ?_⟩
  calc
    (p:ℝ) * (8/9:ℝ)^(N/4) ≤ (p:ℝ) * (Real.exp (-(1/9:ℝ)))^(N/4) := by gcongr
    _ = Real.exp (Real.log (p:ℝ) + -(1/9:ℝ) * ((N/4 : ℕ):ℝ)) := by
      rw [Real.exp_add, Real.exp_log (by positivity : 0 < (p:ℝ)), ← Real.exp_nat_mul, mul_comm (-(1/9:ℝ))]
    _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr he
    _ = ε := Real.exp_log hε

theorem OMA.solution : type_of% @OMA.S_mo_456886.main := by
  intro ε hε
  obtain ⟨K,hK,h⟩ := oma_analytic ε hε
  refine ⟨K,hK,?_⟩
  intro p hp N _ hNp hN m
  obtain ⟨hp12,hb⟩ := h p N hp.two_le hNp hN
  exact ⟨(oma_probability hp hp12 hNp _ m).trans hb, fun C => (oma_probability hp hp12 hNp C m).trans hb⟩
