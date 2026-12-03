import OMAStatements.S_mo_275144

namespace OMA.P275
open OMA.S_mo_275144 Filter
open scoped Topology
universe u

noncomputable def pat (j : ℕ) : ℕ × Finset (ℕ × ℤ) := by
  classical
  exact (Encodable.decode j).getD (0, ∅)

lemma pat_enc (p : ℕ × Finset (ℕ × ℤ)) : pat (Encodable.encode p) = p := by
  simp [pat, Encodable.encodek]

noncomputable def center : ℕ → ℤ
  | 0 => 0
  | n+1 => center n + (pat n).1 + (pat (n+1)).1 + 1

lemma low_mono : StrictMono (fun j => center j - (pat j).1) := by
  apply strictMono_nat_of_lt_succ
  intro j
  simp only [center]
  have h : (0 : ℤ) ≤ (pat j).1 := Int.natCast_nonneg _
  omega

lemma blocks (j k : ℕ) (h : j < k) : center j + (pat j).1 < center k - (pat k).1 := by
  calc
    center j + (pat j).1 < center (j+1) - (pat (j+1)).1 := by simp only [center]; omega
    _ ≤ _ := low_mono.monotone (by omega)

noncomputable def bits (i : ℕ) (t : ℤ) : ℂ := by
  classical
  exact if ∃ j : ℕ, -((pat j).1 : ℤ) ≤ t - center j ∧ t - center j ≤ (pat j).1 ∧
      (i, t - center j) ∈ (pat j).2 then 1 else 0

lemma bits_block (i : ℕ) (t : ℤ) (j : ℕ) (h₁ : -((pat j).1 : ℤ) ≤ t) (h₂ : t ≤ (pat j).1) :
    bits i (t + center j) = if (i,t) ∈ (pat j).2 then 1 else 0 := by
  classical
  unfold bits
  congr 1
  apply propext
  constructor
  · rintro ⟨k, hk₁, hk₂, hk₃⟩
    have hkj : k = j := by
      rcases lt_trichotomy k j with h | h | h
      · have := blocks k j h
        omega
      · exact h
      · have := blocks j k h
        omega
    subst k
    simpa only [add_sub_cancel_right] using hk₃
  · intro h
    exact ⟨j, by simpa only [add_sub_cancel_right] using h₁,
      by simpa only [add_sub_cancel_right] using h₂, by simpa only [add_sub_cancel_right] using h⟩

noncomputable def rows (i : ℕ) : SequenceSpace := by
  classical
  refine ⟨bits i, memℓp_infty ⟨1, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  change ‖bits i n‖ ≤ 1
  unfold bits
  split <;> simp

lemma rows_apply (i : ℕ) (t : ℤ) : rows i t = bits i t := rfl

lemma rows_binary (i : ℕ) (t : ℤ) : rows i t = 0 ∨ rows i t = 1 := by
  rw [rows_apply]
  unfold bits
  split <;> simp

lemma row_ne : rows 0 ≠ 0 := by
  classical
  let j := Encodable.encode ((0, {(0, (0 : ℤ))}) : ℕ × Finset (ℕ × ℤ))
  have H : pat j = (0, {(0, 0)}) := pat_enc _
  have h := bits_block 0 0 j (by simp [H]) (by simp [H])
  rw [zero_add, H] at h
  simp at h
  intro e
  have hh := congrArg (fun x : SequenceSpace => x (center j)) e
  rw [rows_apply, h] at hh
  exact one_ne_zero hh

noncomputable def offsets (y : ℕ → SequenceSpace) (N : ℕ) : ℤ := by
  classical
  exact center (Encodable.encode (N, ((Finset.range (N+1)).product (Finset.Icc (-(N : ℤ)) (N : ℤ))).filter (fun it => y it.1 it.2 = 1)))

lemma offsets_match (y : ℕ → SequenceSpace) (hy : ∀ i t, y i t = 0 ∨ y i t = 1)
    (i : ℕ) (t : ℤ) (N : ℕ) (hi : i ≤ N) (ht₁ : -(N : ℤ) ≤ t) (ht₂ : t ≤ (N : ℤ)) :
    rows i (t + offsets y N) = y i t := by
  classical
  let F := ((Finset.range (N+1)).product (Finset.Icc (-(N : ℤ)) (N : ℤ))).filter (fun it => y it.1 it.2 = 1)
  let j := Encodable.encode (N,F)
  have H : pat j = (N,F) := pat_enc _
  change bits i (t + center j) = y i t
  rw [bits_block i t j (by simpa only [H] using ht₁) (by simpa only [H] using ht₂), H]
  have hh : (i,t) ∈ F ↔ y i t = 1 := by
    simp [F, Finset.mem_Icc, ht₁, ht₂, Nat.lt_succ_of_le hi]
  rcases hy i t with hz | ho
  · simp [hh, hz]
  · simp [hh, ho]

lemma shift_apply' (x : SequenceSpace) (n : ℤ) : shift x n = x (n-1) := rfl

noncomputable def ul (p : Ultrafilter ℕ) (c : ℕ → ℤ) (x : SequenceSpace) (n : ℤ) : ℂ :=
  (p : Filter ℕ).limUnder (fun j => x (n + c j))

lemma ul_tendsto (p : Ultrafilter ℕ) (c : ℕ → ℤ) (x : SequenceSpace) (n : ℤ) :
    Tendsto (fun j => x (n + c j)) (p : Filter ℕ) (𝓝 (ul p c x n)) := by
  apply tendsto_nhds_limUnder
  have H : ∀ j, x (n + c j) ∈ Metric.closedBall (0 : ℂ) ‖x‖ := by
    intro j
    simpa [Metric.mem_closedBall, dist_zero_right] using lp.norm_apply_le_norm ENNReal.top_ne_zero x (n + c j)
  have hmem : (↑(p.map fun j => x (n+c j)) : Filter ℂ) ≤ 𝓟 (Metric.closedBall 0 ‖x‖) := by
    change Filter.map (fun j => x (n+c j)) (p : Filter ℕ) ≤ _
    rw [Filter.le_principal_iff]
    change (fun j => x (n+c j)) ⁻¹' Metric.closedBall (0 : ℂ) ‖x‖ ∈ (p : Filter ℕ)
    exact Eventually.of_forall H
  obtain ⟨a, ha, hb⟩ := (isCompact_closedBall (0 : ℂ) ‖x‖).ultrafilter_le_nhds _ hmem
  exact ⟨a, hb⟩

lemma ul_norm (p : Ultrafilter ℕ) (c : ℕ → ℤ) (x : SequenceSpace) (n : ℤ) : ‖ul p c x n‖ ≤ ‖x‖ := by
  exact le_of_tendsto (ul_tendsto p c x n).norm (Eventually.of_forall fun j => lp.norm_apply_le_norm ENNReal.top_ne_zero x (n+c j))

noncomputable def ulVec (p : Ultrafilter ℕ) (c : ℕ → ℤ) (x : SequenceSpace) : SequenceSpace :=
  ⟨ul p c x, memℓp_infty ⟨‖x‖, by rintro _ ⟨n,rfl⟩; exact ul_norm p c x n⟩⟩

noncomputable def ulLin (p : Ultrafilter ℕ) (c : ℕ → ℤ) : SequenceSpace →ₗ[ℂ] SequenceSpace where
  toFun := ulVec p c
  map_add' x y := by
    apply lp.ext
    funext n
    change ul p c (x+y) n = ul p c x n + ul p c y n
    exact tendsto_nhds_unique (ul_tendsto p c (x+y) n) ((ul_tendsto p c x n).add (ul_tendsto p c y n))
  map_smul' a x := by
    apply lp.ext
    funext n
    change ul p c (a • x) n = a * ul p c x n
    exact tendsto_nhds_unique (ul_tendsto p c (a • x) n) (tendsto_const_nhds.mul (ul_tendsto p c x n))

noncomputable def ulOp (p : Ultrafilter ℕ) (c : ℕ → ℤ) : SequenceSpace →L[ℂ] SequenceSpace :=
  (ulLin p c).mkContinuous 1 (by
    intro x
    rw [one_mul]
    exact lp.norm_le_of_forall_le (norm_nonneg x) (ul_norm p c x))

lemma ulOp_apply (p : Ultrafilter ℕ) (c : ℕ → ℤ) (x : SequenceSpace) (n : ℤ) : ulOp p c x n = ul p c x n := rfl

noncomputable def ulB (p : Ultrafilter ℕ) (c : ℕ → ℤ) : B := by
  refine ⟨ulOp p c, ?_⟩
  change ulOp p c ∈ Set.centralizer {shift}
  intro s hs
  have h : s = shift := hs
  subst s
  ext x n
  change shift (ulOp p c x) n = ulOp p c (shift x) n
  rw [shift_apply', ulOp_apply, ulOp_apply]
  apply tendsto_nhds_unique (ul_tendsto p c x (n-1))
  have he (j : ℕ) : n + c j - 1 = n - 1 + c j := by omega
  simpa only [shift_apply', he] using ul_tendsto p c (shift x) n

lemma ulB_match (p : Ultrafilter ℕ) (c : ℕ → ℤ) (x y : SequenceSpace)
    (H : ∀ n : ℤ, (fun j => x (n+c j)) =ᶠ[(p : Filter ℕ)] fun _ => y n) :
    (ulB p c : SequenceSpace →L[ℂ] SequenceSpace) x = y := by
  apply lp.ext
  funext n
  change ul p c x n = y n
  exact tendsto_nhds_unique (ul_tendsto p c x n) (tendsto_const_nhds.congr' (H n).symm)

lemma universal (y : ℕ → SequenceSpace) (hy : ∀ i t, y i t = 0 ∨ y i t = 1) :
    ∃ a : B, ∀ i, (a : SequenceSpace →L[ℂ] SequenceSpace) (rows i) = y i := by
  refine ⟨ulB (hyperfilter ℕ) (offsets y), fun i => ulB_match _ _ _ _ fun t => ?_⟩
  apply Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [eventually_ge_atTop (max i t.natAbs)] with N hN
  have hi : i ≤ N := (le_max_left _ _).trans hN
  have ht : t.natAbs ≤ N := (le_max_right _ _).trans hN
  exact offsets_match y hy i t N hi (by omega) (by omega)

lemma closedB : IsClosed (B : Set (SequenceSpace →L[ℂ] SequenceSpace)) := by
  have h : (B : Set (SequenceSpace →L[ℂ] SequenceSpace)) = {a | shift * a = a * shift} := by
    ext a
    change a ∈ Set.centralizer {shift} ↔ _
    constructor
    · intro ha
      exact ha shift (Set.mem_singleton _)
    · intro ha b hb
      have hh : b = shift := hb
      subst b
      exact ha
  rw [h]
  exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

instance : CompleteSpace B := closedB.completeSpace_coe

section
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

noncomputable def complexIdeal (I : Ideal A) : Submodule ℂ A := I.restrictScalars ℂ

noncomputable def q (I : Ideal A) : A →L[ℂ] (A ⧸ complexIdeal I) := (complexIdeal I).mkQL

lemma q_surj (I : Ideal A) : Function.Surjective (q I) := (complexIdeal I).mkQ_surjective

lemma q_zero (I : Ideal A) (a : A) : q I a = 0 ↔ a ∈ I := Submodule.Quotient.mk_eq_zero _

noncomputable def act (I : Ideal A) (a : A) : (A ⧸ complexIdeal I) →L[ℂ] (A ⧸ complexIdeal I) :=
  (complexIdeal I).liftQL ((q I).comp (ContinuousLinearMap.mul ℂ A a)) (by
    intro b hb
    change q I (a*b) = 0
    exact (q_zero I _).mpr (I.mul_mem_left a hb))

@[simp] lemma act_q (I : Ideal A) (a b : A) : act I a (q I b) = q I (a*b) := rfl

noncomputable def rep (I : Ideal A) : A →ₙₐ[ℂ] ((A ⧸ complexIdeal I) →L[ℂ] (A ⧸ complexIdeal I)) where
  toFun := act I
  map_zero' := by
    ext x
    obtain ⟨x,rfl⟩ := q_surj I x
    simp
  map_add' a b := by
    ext x
    obtain ⟨x,rfl⟩ := q_surj I x
    simp [add_mul]
  map_mul' a b := by
    ext x
    obtain ⟨x,rfl⟩ := q_surj I x
    change act I (a*b) (q I x) = act I a (act I b (q I x))
    simp [mul_assoc]
  map_smul' r a := by
    ext x
    obtain ⟨x,rfl⟩ := q_surj I x
    simp

lemma closedCI [CompleteSpace A] (I : Ideal A) [I.IsMaximal] : IsClosed (complexIdeal I : Set A) := Ideal.IsMaximal.isClosed

lemma act_bound (I : Ideal A) (a : A) : ‖act I a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  by_contra! h
  let ε : ℝ := (‖act I a x‖ - ‖a‖ * ‖x‖) / (‖a‖ + 1)
  have hp : 0 < ‖a‖ + 1 := by positivity
  have hε : 0 < ε := div_pos (sub_pos.mpr h) hp
  obtain ⟨b, hb, hb'⟩ := Submodule.Quotient.norm_mk_lt x hε
  change q I b = x at hb
  have hle : ‖act I a x‖ ≤ ‖a‖ * ‖b‖ := by
    rw [← hb, act_q]
    exact (Submodule.Quotient.norm_mk_le (complexIdeal I) (a*b)).trans (norm_mul_le a b)
  have he : ε * (‖a‖ + 1) = ‖act I a x‖ - ‖a‖ * ‖x‖ := div_mul_cancel₀ _ hp.ne'
  have hmul := mul_le_mul_of_nonneg_left hb'.le (norm_nonneg a)
  linarith [mul_add ‖a‖ ‖x‖ ε, mul_add ε ‖a‖ 1, mul_comm ε ‖a‖]

lemma act_cont (I : Ideal A) : Continuous (act I) := by
  refine continuous_of_linear_of_bound (𝕜 := ℂ) (f := act I) (C := 1)
    (map_add (rep I)) (map_smul (rep I)) ?_
  intro a
  rw [one_mul]
  exact act_bound I a

lemma simpleRep (I : Ideal A) [hI : I.IsMaximal] (M : Submodule ℂ (A ⧸ complexIdeal I))
    (hm : M ≠ ⊥) (hi : ∀ a x, x ∈ M → act I a x ∈ M) : M = ⊤ := by
  let J : Ideal A := {
    carrier := {a | q I a ∈ M}
    zero_mem' := by simp
    add_mem' := by intro x y hx hy; change q I (x+y) ∈ M; rw [map_add]; exact M.add_mem hx hy
    smul_mem' := by intro a b hb; change q I (a*b) ∈ M; rw [← act_q]; exact hi a _ hb }
  have hIJ : I ≤ J := by
    intro a ha
    change q I a ∈ M
    rw [(q_zero I a).mpr ha]
    exact M.zero_mem
  have hex : ∃ x ∈ M, x ≠ 0 := by
    by_contra! hh
    exact hm (bot_unique fun x hx => by rw [hh x hx]; exact Submodule.zero_mem _)
  obtain ⟨x, hx, hx0⟩ := hex
  obtain ⟨a, rfl⟩ := q_surj I x
  have hJI : J ≠ I := fun h => hx0 ((q_zero I a).mpr (h ▸ (show a ∈ J from hx)))
  have hJ : J = ⊤ := hI.out.2 J (lt_of_le_of_ne hIJ (Ne.symm hJI))
  apply top_unique
  intro x _
  obtain ⟨a, rfl⟩ := q_surj I x
  exact (show a ∈ J by simp [hJ])

end

lemma lifted {A : Type} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (π : A →ₙₐ[ℂ] (X →L[ℂ] X)) (hf : ¬ FiniteDimensional ℂ X) (hc : Continuous π)
    (hs : ∀ M : Submodule ℂ X, M ≠ ⊥ → (∀ a x, x ∈ M → π a x ∈ M) → M = ⊤) :
    HasIrreducibleRepresentations.{u} A := by
  let e : X ≃L[ℂ] ULift.{u} X := (LinearIsometryEquiv.ulift ℂ X).symm.toContinuousLinearEquiv
  let d := e.conjContinuousAlgEquiv
  let π' : A →ₙₐ[ℂ] (ULift.{u} X →L[ℂ] ULift.{u} X) := d.toAlgHom.toNonUnitalAlgHom.comp π
  have hf' : ¬ FiniteDimensional ℂ (ULift.{u} X) := by
    intro H
    exact hf (FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective)
  have hc' : Continuous π' := (e.arrowCongr e).continuous.comp hc
  have hs' (M : Submodule ℂ (ULift.{u} X)) (hm : M ≠ ⊥)
      (hi : ∀ a x, x ∈ M → π' a x ∈ M) : M = ⊤ := by
    let N := M.comap e.toLinearEquiv.toLinearMap
    have hn : N ≠ ⊥ := by
      intro hh
      apply hm
      apply bot_unique
      intro x hx
      obtain ⟨y, rfl⟩ := e.surjective x
      have hy : y ∈ N := hx
      rw [hh] at hy
      have H : y = 0 := by simpa using hy
      simp [H]
    have hn' : N = ⊤ := hs N hn (by
      intro a x hx
      have H := hi a (e x) hx
      change e (π a x) ∈ M
      change d (π a) (e x) ∈ M at H
      simpa only [d, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, e.symm_apply_apply] using H)
    apply top_unique
    intro x _
    obtain ⟨y, rfl⟩ := e.surjective x
    exact (show y ∈ N by rw [hn']; trivial)
  constructor <;>
    refine ⟨ULift.{u} X, inferInstance, inferInstance, inferInstance, π', hf', hc', ?_⟩ <;>
    intro M _ hm hi <;> exact hs' M hm hi

section
variable {A E : Type} [NormedRing A] [NormedAlgebra ℂ A] [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def ev (ρ : A →ₐ[ℂ] (E →L[ℂ] E)) (x : E) : A →ₗ[ℂ] E where
  toFun a := ρ a x
  map_add' a b := by rw [map_add]; rfl
  map_smul' r a := by rw [map_smul]; rfl

lemma ev_apply (ρ : A →ₐ[ℂ] (E →L[ℂ] E)) (x : E) (a : A) : ev ρ x a = ρ a x := rfl

noncomputable def ann (ρ : A →ₐ[ℂ] (E →L[ℂ] E)) (x : E) : Ideal A where
  carrier := {a | ρ a x = 0}
  zero_mem' := by change ρ 0 x = 0; rw [map_zero]; rfl
  add_mem' := by
    intro a b ha hb
    change ρ a x = 0 at ha
    change ρ b x = 0 at hb
    change ρ (a+b) x = 0
    rw [map_add, add_apply, ha, hb, add_zero]
  smul_mem' := by
    intro a b hb
    change ρ b x = 0 at hb
    change ρ (a*b) x = 0
    rw [map_mul]
    change ρ a (ρ b x) = 0
    rw [hb, map_zero]

lemma ann_proper (ρ : A →ₐ[ℂ] (E →L[ℂ] E)) {x : E} (hx : x ≠ 0) : ann ρ x ≠ ⊤ := by
  intro h
  have h1 : (1 : A) ∈ ann ρ x := by rw [h]; trivial
  change ρ 1 x = 0 at h1
  rw [map_one] at h1
  exact hx h1

lemma infinite_rep (ρ : A →ₐ[ℂ] (E →L[ℂ] E)) (v : ℕ → E)
    (send : ∀ i, ∃ b, ρ b (v 0) = v i)
    (isolate : ∀ j, ∃ a, ∀ i, ρ a (v i) = if i=j then v 0 else 0)
    (I : Ideal A) [hI : I.IsMaximal] (hle : ann ρ (v 0) ≤ I) :
    ¬ FiniteDimensional ℂ (A ⧸ complexIdeal I) := by
  classical
  choose b hb using send
  have hq1 : q I 1 ≠ 0 := by
    intro h
    exact hI.ne_top (I.eq_top_iff_one.mpr ((q_zero I _).mp h))
  have hli : LinearIndependent ℂ (fun i => q I (b i)) := by
    apply linearIndependent_iff'.mpr
    intro s f hsum j hj
    let w : A := ∑ i ∈ s, f i • b i
    have hw : w ∈ I := (q_zero I _).mp (by simpa only [w, map_sum, map_smul] using hsum)
    obtain ⟨a, ha⟩ := isolate j
    have hab (i : ℕ) : ρ (a * b i) (v 0) = if i=j then v 0 else 0 := by
      rw [map_mul]
      change ρ a (ρ (b i) (v 0)) = _
      rw [hb]
      exact ha i
    have hav : ev ρ (v 0) (a * w) = f j • v 0 := by
      rw [show a * w = ∑ i ∈ s, f i • (a * b i) by simp [w, Finset.mul_sum]]
      simp only [map_sum, map_smul, ev_apply, hab, smul_ite, smul_zero, Finset.sum_ite_eq', if_pos hj]
    have hz : a * w - f j • (1 : A) ∈ ann ρ (v 0) := by
      change ev ρ (v 0) (a * w - f j • 1) = 0
      rw [map_sub, hav, map_smul, ev_apply, map_one]
      exact sub_self _
    have hsc : f j • (1 : A) ∈ I := by
      have H := I.sub_mem (I.mul_mem_left a hw) (hle hz)
      simpa only [sub_sub_cancel] using H
    have HQ := (q_zero I _).mpr hsc
    rw [map_smul] at HQ
    exact (smul_eq_zero.mp HQ).resolve_right hq1
  intro h
  let _ : FiniteDimensional ℂ (A ⧸ complexIdeal I) := h
  let _ : Finite ℕ := hli.finite
  exact not_finite ℕ

lemma from_pattern [CompleteSpace A] (ρ : A →ₐ[ℂ] (E →L[ℂ] E)) (v : ℕ → E)
    (h0 : v 0 ≠ 0) (send : ∀ i, ∃ b, ρ b (v 0) = v i)
    (isolate : ∀ j, ∃ a, ∀ i, ρ a (v i) = if i=j then v 0 else 0) :
    HasIrreducibleRepresentations.{u} A := by
  obtain ⟨I, hI, hle⟩ := Ideal.ne_top_iff_exists_maximal.mp (ann_proper ρ h0)
  let _ : I.IsMaximal := hI
  let _ : IsClosed (complexIdeal I : Set A) := closedCI I
  exact lifted (rep I) (infinite_rep ρ v send isolate I hle) (act_cont I) (simpleRep I)

end
end OMA.P275

open OMA.S_mo_275144 OMA.P275

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem OMA.solution : type_of% @OMA.S_mo_275144.main := by
  apply from_pattern (A := B) (E := SequenceSpace) B.val rows row_ne
  · intro i
    obtain ⟨b, hb⟩ := universal (fun _ => rows i) (fun _ => rows_binary i)
    exact ⟨b, hb 0⟩
  · intro j
    exact universal (fun i => if i=j then rows 0 else 0) (by
      intro i t
      split <;> simp [rows_binary])
