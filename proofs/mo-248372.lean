import OMAStatements.S_mo_248372

open OMA.S_mo_248372
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.Frobenius Matrix Topology NNReal

namespace OMA.Mo248372
variable {n : ℕ}

noncomputable instance : ENormedAddMonoid (MatC n) := NormedAddGroup.toENormedAddMonoid

noncomputable def trL : MatC n →L[ℝ] ℂ :=
  (Matrix.traceLinearMap (Fin n) ℂ ℂ).restrictScalars ℝ |>.toContinuousLinearMap

noncomputable def adjL : MatC n →L[ℝ] MatC n :=
  (starLinearEquiv ℝ : MatC n ≃ₗ[ℝ] MatC n).toLinearMap.toContinuousLinearMap

@[simp] lemma adjL_apply (U : MatC n) : adjL U = Uᴴ := rfl
@[simp] lemma trL_apply (U : MatC n) : trL U = U.trace := rfl

lemma dadj {f : ℝ → MatC n} {f' : MatC n} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun t => (f t)ᴴ) f'ᴴ s t :=
  adjL.hasFDerivAt.comp_hasDerivWithinAt t hf

lemma diff_cost (G U : MatC n) : DifferentiableAt ℝ (cost G) U := by
  change DifferentiableAt ℝ (fun X : MatC n => Complex.normSq (trL (adjL X * G))) U
  simp only [Complex.normSq_apply]
  fun_prop

lemma ftc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hi : IntervalIntegrable f' volume a b) : (∫ x in a..b, f' x) = f b - f a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (fun x hx => (hd x hx).continuousWithinAt) _ hi
  intro x hx
  exact (hd x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

lemma unitL {U : MatC n} (h : InSU U) : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp h.1
lemma unitR {U : MatC n} (h : InSU U) : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp h.1

lemma dc {G : MatC n} {f : ℝ → MatC n} {D : MatC n} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f D s t) :
    HasDerivWithinAt (fun t => cost G (f t))
      (2 * ((trace ((f t)ᴴ * G)).re * (trace (Dᴴ * G)).re +
        (trace ((f t)ᴴ * G)).im * (trace (Dᴴ * G)).im)) s t := by
  have h : HasDerivWithinAt (fun t => trace ((f t)ᴴ * G)) (trace (Dᴴ * G)) s t :=
    trL.hasFDerivAt.comp_hasDerivWithinAt t ((dadj hf).mul_const G)
  have hr : HasDerivWithinAt (fun t => (trace ((f t)ᴴ * G)).re) (trace (Dᴴ * G)).re s t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t h
  have hi : HasDerivWithinAt (fun t => (trace ((f t)ᴴ * G)).im) (trace (Dᴴ * G)).im s t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t h
  have hd := ((hr.mul hr).add (hi.mul hi)).congr_deriv (show _ = 2 * ((trace ((f t)ᴴ * G)).re * (trace (Dᴴ * G)).re + (trace ((f t)ᴴ * G)).im * (trace (Dᴴ * G)).im) by ring)
  exact hd

lemma lag_eq (G X D : MatC n) (hs : Dᴴ * X = -(Xᴴ * D)) (hu : X * Xᴴ = 1) :
    (trace (Dᴴ * gradientFormula G X)).re =
      2 * ((trace (Xᴴ * G)).re * (trace (Dᴴ * G)).re +
        (trace (Xᴴ * G)).im * (trace (Dᴴ * G)).im) := by
  have trstar (M : MatC n) : trace Mᴴ = star (trace M) := by simp [trace, diag, star_sum]
  have h₁ : trace (Gᴴ * X) = star (trace (Xᴴ * G)) := by rw [← trstar, conjTranspose_mul, conjTranspose_conjTranspose]
  have h₂ : trace (Dᴴ * (X * Gᴴ * X)) = -star (trace (Dᴴ * G)) := by
    rw [← mul_assoc, ← mul_assoc, hs, neg_mul, neg_mul, trace_neg, ← trstar,
      conjTranspose_mul, conjTranspose_conjTranspose]
    congr 1
    rw [trace_mul_comm ((Xᴴ * D) * Gᴴ) X, ← mul_assoc, ← mul_assoc, hu, one_mul, trace_mul_comm]
  rw [gradientFormula, mul_sub, mul_smul_comm, mul_smul_comm, trace_sub, trace_smul, trace_smul,
    h₁, h₂, trace_mul_comm G Xᴴ]
  simp [Complex.mul_re]
  ring

lemma skewadd {A B : MatC n} (ha : Aᴴ = -A) (hb : Bᴴ = -B) (w : ℝ) :
    (A + w • B)ᴴ = -(A + w • B) := by
  change adjL (A + w • B) = _
  rw [map_add, map_smul, adjL_apply, adjL_apply, ha, hb, smul_neg]
  abel

lemma act {G A B : MatC n} {T : ℝ} {w : ℝ → ℝ} {U : ℝ → MatC n} (hT : 0 ≤ T)
    (ha : Aᴴ = -A) (hb : Bᴴ = -B) (hU : Admissible T A B w U) :
    action T G A B w U = cost G (U T) - cost G (U 0) := by
  let L (X : MatC n) : MatC n →L[ℝ] ℝ :=
    Complex.reCLM.comp (trL.comp (((ContinuousLinearMap.mul ℝ (MatC n)).flip (gradientFormula G X)).comp adjL))
  have hu : ContinuousOn U (Icc 0 T) := fun t ht => (hU.2 t ht).2.continuousWithinAt
  have hc (C : MatC n) : ContinuousOn (fun t => L (U t) (C * U t)) (Icc 0 T) := by
    change ContinuousOn (fun t => (trL (adjL (C * U t) * (trL (adjL G * U t) • G - trL (G * adjL (U t)) • (U t * adjL G * U t)))).re) (Icc 0 T)
    fun_prop
  unfold action
  apply ftc hT
  · intro t ht
    have hs : (((A + w t • B) * U t)ᴴ) * U t = -((U t)ᴴ * ((A + w t • B) * U t)) := by
      rw [conjTranspose_mul, skewadd ha hb, mul_neg, neg_mul, mul_assoc]
    rw [lag_eq G _ _ hs (unitR (hU.2 t ht).1)]
    exact dc (hU.2 t ht).2
  · change IntervalIntegrable (fun t => L (U t) ((A + w t • B) * U t)) volume 0 T
    simp only [add_mul, smul_mul_assoc, map_add, map_smul]
    rw [← uIcc_of_le hT] at hc
    exact (hc A).intervalIntegrable.add (hU.1.smul_continuousOn (hc B))

lemma skewgen {A B : MatC n} (h : GeneratesSU A B) :
    (Aᴴ = -A ∧ A.trace = 0) ∧ (Bᴴ = -B ∧ B.trace = 0) := by
  letI : LieRing (MatC n) := LieRing.ofAssociativeRing
  letI : LieAlgebra ℝ (MatC n) := by apply @LieAlgebra.ofAssociativeAlgebra
  change (↑(LieSubalgebra.lieSpan ℝ (MatC n) ({A, B} : Set (MatC n))) : Set (MatC n)) = _ at h
  have get (X : MatC n) (hx : X ∈ ({A, B} : Set (MatC n))) : Xᴴ = -X ∧ X.trace = 0 := by
    have hh := LieSubalgebra.subset_lieSpan (R := ℝ) (L := MatC n) hx
    change X ∈ (↑(LieSubalgebra.lieSpan ℝ (MatC n) ({A, B} : Set (MatC n))) : Set (MatC n)) at hh
    rw [h] at hh
    exact hh
  exact ⟨get A (by simp), get B (by simp)⟩

lemma frob_bound (X : MatC n) (h : X ∈ unitaryGroup (Fin n) ℂ) :
    ‖X‖ ≤ ((n : ℝ) * n) ^ ((1:ℝ)/2) := by
  rw [frobenius_norm_def]
  have hs : (∑ i : Fin n, ∑ j : Fin n, ‖X i j‖ ^ (2 : ℝ)) ≤ (n : ℝ) * n := by
    calc
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) := by
        gcongr with i hi j hj
        exact Real.rpow_le_one (norm_nonneg _) (entry_norm_bound_of_unitary h i j) (by norm_num)
      _ = _ := by simp
  exact Real.rpow_le_rpow (by positivity) hs (by norm_num)

lemma transport {A B : MatC n} {T ε : ℝ} {w η : ℝ → ℝ} {U V : ℝ → MatC n}
    (ha : Aᴴ = -A) (hb : Bᴴ = -B) (hU : Admissible T A B w U)
    (hV : Admissible T A B (fun t => w t + ε * η t) V) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun x => (U x)ᴴ * V x)
      (ε • (η t • (((U t)ᴴ * B * U t) * ((U t)ᴴ * V t)))) (Icc 0 T) t := by
  have hd := (dadj (hU.2 t ht).2).mul (hV.2 t ht).2
  refine hd.congr_deriv ?_
  rw [conjTranspose_mul, skewadd ha hb, mul_neg, neg_mul]
  simp only [add_smul, mul_add, add_mul, mul_assoc, mul_smul_comm, smul_mul_assoc,
    ← mul_assoc (U t) (U t)ᴴ, unitR (hU.2 t ht).1, one_mul, mul_smul]
  abel

lemma prodC {T : ℝ} {U : ℝ → MatC n} (hu : ContinuousOn U (Icc 0 T)) (B : MatC n) :
    ContinuousOn (fun t => (U t)ᴴ * B * U t) (Icc 0 T) := by
  change ContinuousOn (fun t => adjL (U t) * B * U t) (Icc 0 T)
  fun_prop

lemma endtest {G B : MatC n} {T : ℝ} (hT : 0 ≤ T) {U : ℝ → MatC n} (hu : ContinuousOn U (Icc 0 T))
    {η : ℝ → ℝ} (hη : IntervalIntegrable η volume 0 T) :
    fderiv ℝ (cost G) (U T) (U T * (∫ t in 0..T, η t • ((U t)ᴴ * B * U t))) =
    ∫ t in 0..T, (η t) * fderiv ℝ (cost G) (U T) (U T * (U t)ᴴ * B * U t) := by
  let L := (fderiv ℝ (cost G) (U T)).comp (ContinuousLinearMap.mul ℝ (MatC n) (U T))
  have hL (X : MatC n) : L X = fderiv ℝ (cost G) (U T) (U T * X) := rfl
  have hi := hη.smul_continuousOn (show ContinuousOn (fun t => (U t)ᴴ * B * U t) (uIcc 0 T) by rw [uIcc_of_le hT]; exact prodC hu B)
  rw [← hL, ← L.intervalIntegral_comp_comm hi]
  apply intervalIntegral.integral_congr
  intro t ht
  calc
    L (η t • ((U t)ᴴ * B * U t)) = η t • L ((U t)ᴴ * B * U t) := map_smul L _ _
    _ = _ := by simp only [hL, mul_assoc, smul_eq_mul]

lemma weighted {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ} {η : ℝ → ℝ}
    (ha : 0 ≤ a) (hη : IntervalIntegrable η volume 0 a) {F : ℝ → E}
    (hc : ContinuousOn F (Icc 0 a)) {D : ℝ} (hb : ∀ t ∈ Icc 0 a, ‖F t‖ ≤ D) :
    ‖∫ t in 0..a, η t • F t‖ ≤ D * (∫ t in 0..a, |η t|) := by
  have hF := hη.smul_continuousOn (show ContinuousOn F (uIcc 0 a) by rwa [uIcc_of_le ha])
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm ha).trans ?_
  refine intervalIntegral.integral_mono_on ha hF.norm (hη.abs.const_mul D) ?_
  intro t ht
  rw [norm_smul, Real.norm_eq_abs, mul_comm D]
  exact mul_le_mul_of_nonneg_left (hb t ht) (abs_nonneg _)

set_option maxHeartbeats 1000000 in
lemma endpoint {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    {T r : ℝ} (hT : 0 < T) (hr : 0 < r) {C : ℝ → E} (hc : ContinuousOn C (Icc 0 T))
    {η : ℝ → ℝ} (hη : IntervalIntegrable η volume 0 T) {P : ℝ → ℝ → E} (h0 : P 0 T = 1)
    {M : ℝ} (hM : 0 ≤ M)
    (hp : ∀ ε : ℝ, |ε| < r → P ε 0 = 1 ∧
      ∀ t ∈ Icc 0 T, ‖P ε t‖ ≤ M ∧ HasDerivWithinAt (P ε) (ε • (η t • (C t * P ε t))) (Icc 0 T) t) :
    HasDerivAt (fun ε => P ε T) (∫ t in 0..T, η t • C t) 0 := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, hT.le⟩)
  let J := ∫ t in 0..T, |η t|
  have hform (ε : ℝ) (he : |ε| < r) (t : ℝ) (ht : t ∈ Icc 0 T) :
      P ε t - 1 = ε • (∫ x in 0..t, η x • (C x * P ε x)) := by
    have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hηt : IntervalIntegrable η volume 0 t := hη.mono_set (by rwa [uIcc_of_le ht.1, uIcc_of_le hT.le])
    have hcp : ContinuousOn (P ε) (Icc 0 T) := fun x hx => ((hp ε he).2 x hx).2.continuousWithinAt
    have hh := (hc.mul hcp).mono hs
    have hi := hηt.smul_continuousOn (show ContinuousOn (fun x => C x * P ε x) (uIcc 0 t) by rwa [uIcc_of_le ht.1])
    rw [← (hp ε he).1, ← intervalIntegral.integral_smul]
    exact (ftc ht.1 (fun x hx => (((hp ε he).2 x (hs hx)).2).mono hs) (hi.smul ε)).symm
  have hclose (ε : ℝ) (he : |ε| < r) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖P ε t - 1‖ ≤ |ε| * (K * M * J) := by
    have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hηt : IntervalIntegrable η volume 0 t := hη.mono_set (by rwa [uIcc_of_le ht.1, uIcc_of_le hT.le])
    have hcp : ContinuousOn (P ε) (Icc 0 T) := fun x hx => ((hp ε he).2 x hx).2.continuousWithinAt
    have hJt : (∫ x in 0..t, |η x|) ≤ J :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (Eventually.of_forall fun x => abs_nonneg (η x)) hη.abs
    rw [hform ε he t ht, norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (weighted ht.1 hηt ((hc.mul hcp).mono hs) (D := K * M) ?_).trans ?_
    · intro x hx
      exact (norm_mul_le _ _).trans (mul_le_mul (hK x (hs hx)) ((hp ε he).2 x (hs hx)).1 (norm_nonneg _) hK0)
    · exact mul_le_mul_of_nonneg_left hJt (mul_nonneg hK0 hM)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, h0]
  apply Metric.tendsto_nhds.2
  intro δ hδ
  have hevent : ∀ᶠ ε : ℝ in 𝓝[≠] 0, |ε| < r ∧ ε ≠ 0 ∧ |ε| * (K * (K * M * J) * J) < δ := by
    have h₁ : ∀ᶠ ε : ℝ in 𝓝 0, |ε| < r := (continuous_abs.continuousAt (x := 0)).eventually_lt continuousAt_const (by simpa using hr)
    have h₂ : ContinuousAt (fun ε : ℝ => |ε| * (K * (K * M * J) * J)) 0 := by fun_prop
    have h₃ := h₂.eventually_lt continuousAt_const (show |(0:ℝ)| * (K * (K * M * J) * J) < δ by simpa)
    filter_upwards [h₁.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)), h₃.filter_mono nhdsWithin_le_nhds] with ε ha hb hd
    exact ⟨ha, by simpa using hb, hd⟩
  filter_upwards [hevent] with ε he
  rw [dist_eq_norm, hform ε he.1 T ⟨hT.le, le_rfl⟩, smul_smul, inv_mul_cancel₀ he.2.1, one_smul]
  have hcp : ContinuousOn (P ε) (Icc 0 T) := fun x hx => ((hp ε he.1).2 x hx).2.continuousWithinAt
  have hu (F : ℝ → E) (hf : ContinuousOn F (Icc 0 T)) : IntervalIntegrable (fun x => η x • F x) volume 0 T :=
    hη.smul_continuousOn (by rwa [uIcc_of_le hT.le])
  rw [← intervalIntegral.integral_sub (hu (fun x => C x * P ε x) (hc.mul hcp)) (hu _ hc)]
  have hrewrite (x : ℝ) : η x • (C x * P ε x) - η x • C x = η x • (C x * (P ε x - 1)) := by rw [mul_sub, mul_one, smul_sub]
  simp only [hrewrite]
  refine (weighted hT.le hη (hc.mul (hcp.sub continuousOn_const)) (D := K * (|ε| * (K * M * J))) ?_).trans_lt ?_
  · intro x hx
    exact (norm_mul_le _ _).trans (mul_le_mul (hK x hx) (hclose ε he.1 x hx) (norm_nonneg _) hK0)
  · change K * (|ε| * (K * M * J)) * J < δ
    calc
      _ = |ε| * (K * (K * M * J) * J) := by ring
      _ < δ := he.2.2

set_option maxHeartbeats 1000000 in
lemma action_deriv {G A B : MatC n} {T : ℝ} (hT : 0 < T) {w : ℝ → ℝ} {U : ℝ → MatC n}
    (ha : Aᴴ = -A) (hb : Bᴴ = -B) (hU : Admissible T A B w U)
    {η : ℝ → ℝ} (hη : IntervalIntegrable η volume 0 T) {V : ℝ → ℝ → MatC n}
    (hV0 : EqOn (V 0) U (Icc 0 T))
    {r : ℝ} (hr : 0 < r)
    (hV : ∀ ε : ℝ, |ε| < r → Admissible T A B (fun t => w t + ε * η t) (V ε) ∧ V ε 0 = U 0) :
    HasDerivAt (fun ε => action T G A B (fun t => w t + ε * η t) (V ε))
      (∫ t in 0..T, (η t) * fderiv ℝ (cost G) (U T) (U T * (U t)ᴴ * B * U t)) 0 := by
  let C (t : ℝ) : MatC n := (U t)ᴴ * B * U t
  let P (ε t : ℝ) : MatC n := (U t)ᴴ * V ε t
  have htT : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have ht0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hcU : ContinuousOn U (Icc 0 T) := fun t ht => (hU.2 t ht).2.continuousWithinAt
  have hp0 : P 0 T = 1 := by dsimp [P]; rw [hV0 htT, unitL (hU.2 T htT).1]
  let M := ((n : ℝ) * n) ^ ((1:ℝ)/2)
  have hp (ε : ℝ) (he : |ε| < r) : P ε 0 = 1 ∧
      ∀ t ∈ Icc 0 T, ‖P ε t‖ ≤ M ∧ HasDerivWithinAt (P ε) (ε • (η t • (C t * P ε t))) (Icc 0 T) t := by
    refine ⟨?_, fun t ht => ⟨?_, transport ha hb hU (hV ε he).1 t ht⟩⟩
    · dsimp [P]; rw [(hV ε he).2, unitL (hU.2 0 ht0).1]
    · apply frob_bound
      apply mem_unitaryGroup_iff'.2
      change ((U t)ᴴ * V ε t)ᴴ * ((U t)ᴴ * V ε t) = 1
      rw [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc, ← mul_assoc (U t) (U t)ᴴ, unitR (hU.2 t ht).1, one_mul, unitL ((hV ε he).1.2 t ht).1]
  have hp' : HasDerivAt (fun ε => P ε T) (∫ t in 0..T, η t • C t) 0 :=
    endpoint hT hr (prodC hcU B) hη hp0 (by dsimp [M]; positivity) hp
  have hVT : HasDerivAt (fun ε => V ε T) (U T * (∫ t in 0..T, η t • C t)) 0 := by
    apply (hp'.const_mul (U T)).congr_of_eventuallyEq
    filter_upwards [] with ε
    dsimp [P]
    rw [← mul_assoc, unitR (hU.2 T htT).1, one_mul]
  have hd := (diff_cost G (V 0 T)).hasFDerivAt.comp_hasDerivAt 0 hVT
  have hh : fderiv ℝ (cost G) (V 0 T) (U T * (∫ t in 0..T, η t • C t)) =
      ∫ t in 0..T, (η t) * fderiv ℝ (cost G) (U T) (U T * (U t)ᴴ * B * U t) := by
    rw [hV0 htT]
    exact endtest hT.le hcU hη
  apply ((hd.sub_const (cost G (U 0))).congr_deriv hh).congr_of_eventuallyEq
  have he : ∀ᶠ ε : ℝ in 𝓝 0, |ε| < r := (continuous_abs.continuousAt (x := 0)).eventually_lt continuousAt_const (by simpa using hr)
  filter_upwards [he] with ε hε
  exact (act hT.le ha hb (hV ε hε).1).trans (by simp only [Function.comp_apply, (hV ε hε).2])

lemma constFTC {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} {f : ℝ → E} (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt f 0 (Icc 0 T) t) (t : ℝ) (ht : t ∈ Icc 0 T) : f t = f 0 := by
  apply sub_eq_zero.mp
  rw [← ftc ht.1 (f' := fun _ => 0) (fun x hx => (hd x (Icc_subset_Icc_right ht.2 hx)).mono (Icc_subset_Icc_right ht.2)) (by simp)]
  simp

noncomputable def entryL (i j : Fin n) : MatC n →L[ℝ] ℂ :=
  (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap

lemma diff_det (X : MatC n) : DifferentiableAt ℝ (fun Y : MatC n => Y.det) X := by
  classical
  simp only [Matrix.det_apply]
  change DifferentiableAt ℝ (fun Y : MatC n => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, entryL (σ i) i Y) X
  fun_prop

lemma ddet {X H : MatC n} : HasDerivAt (fun t : ℝ => (((1 : MatC n) + t • H) * X).det) (H.trace * X.det) 0 := by
  let p := ((1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) + (Polynomial.X : Polynomial ℂ) • H.map (fun z => Polynomial.C z)).det
  have hp : HasDerivAt (fun t : ℝ => p.eval (t : ℂ)) H.trace 0 := by
    have hh : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    have hh' : HasFDerivAt (fun t : ℂ => p.eval t) ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (p.derivative.eval 0)).restrictScalars ℝ) ((↑(0 : ℝ)) : ℂ) :=
      (p.hasDerivAt (0 : ℂ)).hasFDerivAt.restrictScalars ℝ
    have h' := hh'.comp_hasDerivAt 0 (f := fun t : ℝ => (t : ℂ)) hh
    have heq : p.derivative.eval 0 = H.trace := Matrix.derivative_det_one_add_X_smul H
    simpa [Function.comp_def, heq] using h'
  have heq : (fun t : ℝ => (((1 : MatC n) + t • H) * X).det) = (fun t : ℝ => p.eval (t : ℂ) * X.det) := by
    funext t
    rw [Matrix.det_mul]
    congr 1
    change ((1 + t • H) : MatC n).det = (Polynomial.evalRingHom (t : ℂ)) p
    dsimp only [p]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul, smul_eq_mul]
    split_ifs <;> simp <;> ring
  rw [heq]
  exact hp.mul_const X.det

lemma dline {E : Type} [NormedRing E] [NormedAlgebra ℝ E] (X H : E) :
    HasDerivAt (fun t : ℝ => ((1 : E) + t • H) * X) (H * X) 0 := by
  simpa using ((hasDerivAt_const (0 : ℝ) (1 : E)).add ((hasDerivAt_id (0 : ℝ)).smul_const H)).mul_const X

lemma det_vel (X H : MatC n) : fderiv ℝ (fun Y : MatC n => Y.det) X (H * X) = H.trace * X.det := by
  let f : ℝ → MatC n := fun t => ((1 : MatC n) + t • H) * X
  have hp : HasDerivAt f (H * X) 0 := dline X H
  have hx : f 0 = X := by simp [f]
  have hd := (diff_det X).hasFDerivAt
  rw [← hx] at hd
  have hd' := hd.comp_hasDerivAt 0 hp
  rw [hx] at hd'
  exact hd'.unique ddet

lemma preserveSU {T : ℝ} {P H : ℝ → MatC n}
    (hP0 : P 0 = 1) (hH : ∀ t ∈ Icc 0 T, (H t)ᴴ = -H t ∧ (H t).trace = 0)
    (hp : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (H t * P t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, InSU (P t) := by
  have hunit (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt (fun x => (P x)ᴴ * P x) 0 (Icc 0 T) t := by
    apply ((dadj (hp t ht)).mul (hp t ht)).congr_deriv
    rw [conjTranspose_mul, (hH t ht).1, mul_neg, neg_mul, mul_assoc, neg_add_cancel]
  have hdet (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt (fun x => (P x).det) 0 (Icc 0 T) t := by
    refine ((diff_det (P t)).hasFDerivAt.comp_hasDerivWithinAt t (hp t ht)).congr_deriv ?_
    exact (det_vel _ _).trans (by rw [(hH t ht).2, zero_mul])
  intro t ht
  refine ⟨mem_unitaryGroup_iff'.2 ?_, ?_⟩
  · have h := constFTC hunit t ht
    change (P t)ᴴ * P t = (P 0)ᴴ * P 0 at h
    change (P t)ᴴ * P t = 1
    simpa only [hP0, conjTranspose_one, one_mul] using h
  · have h := constFTC hdet t ht
    change (P t).det = (P 0).det at h
    simpa [hP0] using h

lemma mulSU {X Y : MatC n} (hX : InSU X) (hY : InSU Y) : InSU (X * Y) := by
  exact ⟨(unitaryGroup (Fin n) ℂ).mul_mem hX.1 hY.1, by rw [det_mul, hX.2, hY.2, mul_one]⟩

lemma assemble {A B : MatC n} {T ε : ℝ} {w η : ℝ → ℝ} {U P : ℝ → MatC n}
    (hη : IntervalIntegrable η volume 0 T) (hU : Admissible T A B w U)
    (hp : ∀ t ∈ Icc 0 T, HasDerivWithinAt P ((ε • (η t • ((U t)ᴴ * B * U t))) * P t) (Icc 0 T) t)
    (hps : ∀ t ∈ Icc 0 T, InSU (P t)) :
    Admissible T A B (fun t => w t + ε * η t) (fun t => U t * P t) := by
  refine ⟨hU.1.add (hη.const_mul ε), fun t ht => ⟨mulSU (hU.2 t ht).1 (hps t ht), ?_⟩⟩
  refine ((hU.2 t ht).2.mul (hp t ht)).congr_deriv ?_
  simp only [smul_mul_assoc, mul_smul_comm, ← mul_assoc, unitR (hU.2 t ht).1, one_mul,
    mul_smul, add_smul, add_mul]
  abel

set_option maxHeartbeats 1000000 in
lemma pic {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) (C : ℝ → E) (hc : ContinuousOn C (Icc 0 T)) :
    ∃ r > (0 : ℝ), ∀ ε : ℝ, |ε| < r → ∃ P : ℝ → E, P 0 = 1 ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt P ((ε • C t) * P t) (Icc 0 T) t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let k : NNReal := ⟨(max M 0 + 1), by positivity⟩
  let L : NNReal := ⟨1 / (T+1), by positivity⟩
  let D : ℝ := 1 + ‖(1 : E)‖
  have hD : 0 < D := by dsimp [D]; positivity
  have hk : 0 < (k : ℝ) := by change 0 < max M 0 + 1; positivity
  have hL : 0 < (L : ℝ) := by change 0 < 1 / (T+1); positivity
  refine ⟨(L : ℝ) / (k * D), div_pos hL (mul_pos hk hD), ?_⟩
  intro ε hε
  have hb : |ε| * (k * D) ≤ (L : ℝ) := le_of_lt ((lt_div_iff₀ (mul_pos hk hD)).mp hε)
  have hCt (t) (ht : t ∈ Icc 0 T) : ‖C t‖ ≤ (k : ℝ) := le_trans (hM t ht) (by change M ≤ max M 0 + 1; linarith [le_max_left M 0])
  let z : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  let K : NNReal := ⟨|ε| * k, by positivity⟩
  have hp : IsPicardLindelof (fun t (P : E) => (ε • C t) * P) z 1 1 0 L K := by
    constructor
    · intro t ht
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro P Q
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
      change ‖(ε • C t) * (P - Q)‖ ≤ (|ε| * k) * ‖P - Q‖
      calc
        _ ≤ ‖ε • C t‖ * ‖P - Q‖ := norm_mul_le _ _
        _ ≤ _ := by rw [norm_smul, Real.norm_eq_abs]; gcongr; exact hCt t ht
    · intro P hP
      exact (hc.const_smul ε).mul continuousOn_const
    · intro t ht P hP
      have hP' : ‖P‖ ≤ D := by
        calc
          ‖P‖ = ‖P - 1 + 1‖ := by rw [sub_add_cancel]
          _ ≤ ‖P - 1‖ + ‖(1 : E)‖ := norm_add_le _ _
          _ ≤ D := add_le_add (by simpa [Metric.mem_closedBall, dist_eq_norm] using hP) le_rfl
      calc
        ‖(ε • C t) * P‖ ≤ |ε| * ‖C t‖ * ‖P‖ := by simpa only [norm_smul, Real.norm_eq_abs] using norm_mul_le (ε • C t) P
        _ ≤ |ε| * (k * D) := by rw [mul_assoc]; gcongr; exact hCt t ht
        _ ≤ L := hb
    · change (1 / (T + 1)) * max (T - 0) (0 - 0) ≤ 1 - 0
      rw [sub_zero, sub_self, max_eq_left hT.le, sub_zero, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      linarith
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt (x := (1 : E)) (by simp)

set_option maxHeartbeats 1000000 in
lemma perturb {A B : MatC n} {T : ℝ} (hT : 0 < T) {w : ℝ → ℝ} {U : ℝ → MatC n}
    (hb : Bᴴ = -B) (hbtr : B.trace = 0) (hU : Admissible T A B w U)
    {η : ℝ → ℝ} (hη : ContinuousOn η (Icc 0 T)) :
    ∃ V : ℝ → ℝ → MatC n, EqOn (V 0) U (Icc 0 T) ∧
      ∃ r > (0 : ℝ), ∀ ε : ℝ, |ε| < r → Admissible T A B (fun t => w t + ε * η t) (V ε) ∧ V ε 0 = U 0 := by
  classical
  have hcU : ContinuousOn U (Icc 0 T) := fun t ht => (hU.2 t ht).2.continuousWithinAt
  let C (t : ℝ) : MatC n := η t • ((U t)ᴴ * B * U t)
  have hc : ContinuousOn C (Icc 0 T) := hη.smul (prodC hcU B)
  have hi : IntervalIntegrable η volume 0 T := (show ContinuousOn η (uIcc 0 T) by rwa [uIcc_of_le hT.le]).intervalIntegrable
  obtain ⟨r, hr, h⟩ := pic hT C hc
  let V (ε : ℝ) : ℝ → MatC n := if hε : ε = 0 then U else if hh : |ε| < r then (fun t => U t * (h ε hh).choose t) else U
  refine ⟨V, by intro t ht; simp [V], r, hr, ?_⟩
  intro ε hε
  by_cases hz : ε = 0
  · subst ε
    simpa [V] using hU
  · simp only [V, dif_neg hz, dif_pos hε]
    obtain ⟨hp0, hp⟩ := (h ε hε).choose_spec
    refine ⟨assemble hi hU hp (preserveSU hp0 ?_ hp), by rw [hp0, mul_one]⟩
    intro t ht
    have hs : ((U t)ᴴ * B * U t)ᴴ = -((U t)ᴴ * B * U t) := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hb, neg_mul, mul_neg, mul_assoc]
    have ht' : trace ((U t)ᴴ * B * U t) = 0 := by
      rw [trace_mul_comm ((U t)ᴴ * B) (U t), ← mul_assoc, unitR (hU.2 t ht).1, one_mul, hbtr]
    constructor
    · change adjL (ε • (η t • ((U t)ᴴ * B * U t))) = _
      rw [map_smul, map_smul, adjL_apply, hs, smul_neg, smul_neg]
    · change trL (ε • (η t • ((U t)ᴴ * B * U t))) = 0
      rw [map_smul, map_smul, trL_apply, ht', smul_zero, smul_zero]

end OMA.Mo248372

open OMA.Mo248372

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_248372.main := by
  intro n hn G A B hG hgen T hT w U hU
  obtain ⟨⟨ha, hatr⟩, ⟨hb, hbtr⟩⟩ := skewgen hgen
  constructor
  · intro W V hW0 hV0 hfix
    obtain ⟨r, hr, hf⟩ := hfix
    apply (hasDerivAt_const (0 : ℝ) (cost G (U T) - cost G (U 0))).congr_of_eventuallyEq
    have he : ∀ᶠ ε : ℝ in 𝓝 0, |ε| < r := (continuous_abs.continuousAt (x := 0)).eventually_lt continuousAt_const (by simpa using hr)
    filter_upwards [he] with ε hε
    obtain ⟨had, h0, h1⟩ := hf ε hε
    exact (act hT.le ha hb had).trans (by rw [h0, h1])
  · let k (t : ℝ) : ℝ := fderiv ℝ (cost G) (U T) (U T * (U t)ᴴ * B * U t)
    change StationaryFree T G A B w U ↔ ∀ t ∈ Icc 0 T, k t = 0
    constructor
    · intro hstat t ht
      have hu : ContinuousOn U (Icc 0 T) := fun x hx => (hU.2 x hx).2.continuousWithinAt
      have hk : ContinuousOn k (Icc 0 T) := by
        let L := fderiv ℝ (cost G) (U T)
        change ContinuousOn (fun x => L (U T * adjL (U x) * B * U x)) (Icc 0 T)
        fun_prop
      have hi : IntervalIntegrable k volume 0 T := (show ContinuousOn k (uIcc 0 T) by rwa [uIcc_of_le hT.le]).intervalIntegrable
      obtain ⟨V, hV0, r, hr, hV⟩ := perturb hT hb hbtr hU hk
      have hd := action_deriv (G := G) hT ha hb hU hi hV0 hr hV
      have hzero : (∫ x in 0..T, k x * k x) = 0 := hd.unique (hstat k V hi hV0 ⟨r, hr, hV⟩)
      by_contra hne
      have hpos := intervalIntegral.integral_pos hT (hk.mul hk) (fun x _ => mul_self_nonneg (k x)) ⟨t, ht, mul_self_pos.mpr hne⟩
      exact hpos.ne' hzero
    · intro hk η V hi hV0 hvar
      obtain ⟨r, hr, hV⟩ := hvar
      have hd := action_deriv (G := G) hT ha hb hU hi hV0 hr hV
      apply hd.congr_deriv
      change (∫ t in 0..T, η t * k t) = 0
      calc
        _ = ∫ t in 0..T, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hT.le] at ht
          exact (congrArg (η t * ·) (hk t ht)).trans (mul_zero _)
        _ = _ := by simp