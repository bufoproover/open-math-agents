import OMAStatements.S_mo_218553

open scoped ENNReal Topology BigOperators
open Function Filter Set

namespace OMA.MO218553Proof

abbrev L (p : ℝ≥0∞) := ↥(lp (fun _ : ℕ => ℝ) p)

lemma dense_two : ∃ d : ℕ → L 2, DenseRange d := by
  classical
  let D := Σ s : Finset ℕ, (↑s → ℚ)
  letI : Nonempty D := ⟨⟨∅, fun _ => 0⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat D
  let F (s : Finset ℕ) (a : ↑s → ℝ) : L 2 := ∑ i : ↑s, lp.single 2 (i : ℕ) (a i)
  let g (z : D) : L 2 := F z.1 (fun i => (z.2 i : ℝ))
  refine ⟨g ∘ e, ?_⟩
  have hrange : range (g ∘ e) = range g := he.range_comp g
  rw [DenseRange, hrange]
  intro x
  have hfin (s : Finset ℕ) : F s (fun i => x i) ∈ closure (range g) := by
    have hcast : DenseRange (fun a : ↑s → ℚ => fun i => (a i : ℝ)) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    have hF : Continuous (F s) := by
      apply continuous_finsetSum
      intro i hi
      exact (lp.isometry_single (p := 2) (E := fun _ : ℕ => ℝ) (i : ℕ)).continuous.comp (continuous_apply i)
    refine map_mem_closure hF (hcast (fun i => x i)) ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨s, a⟩, rfl⟩
  have hs : HasSum (fun i : ℕ => lp.single 2 i (x i)) x := lp.hasSum_single (by norm_num) x
  apply isClosed_closure.mem_of_tendsto hs
  filter_upwards with s
  simpa [F, Finset.sum_attach] using hfin s

lemma surj_of_approx {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E →L[ℝ] F) (h : ∀ y : F, ∃ x : E, ‖y - q x‖ ≤ (1 / 2) * ‖y‖ ∧ ‖x‖ ≤ ‖y‖) :
    Surjective q := by
  classical
  choose g hg using h
  let R (y : F) := y - q (g y)
  intro y
  have hb : ∀ n : ℕ, ‖R^[n] y‖ ≤ (1 / 2 : ℝ)^n * ‖y‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', pow_succ', mul_assoc]
      exact (hg _).1.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  let u (n : ℕ) := g (R^[n] y)
  have hs : Summable u := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => (hg _).2.trans (hb n)) ?_
    exact summable_geometric_two.mul_right ‖y‖
  have eqn : ∀ n : ℕ, q (∑ i ∈ Finset.range n, u i) = y - R^[n] y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, map_add, ih, iterate_succ_apply', sub_add]
  have ht : Tendsto (fun n : ℕ => R^[n] y) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
    rw [← zero_mul ‖y‖]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul tendsto_const_nhds
  refine ⟨∑' n, u n, ?_⟩
  have h₁ := (q.continuous.tendsto _).comp hs.hasSum.tendsto_sum_nat
  change Tendsto (fun n : ℕ => q (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (q (∑' n, u n))) at h₁
  simp only [eqn] at h₁
  simpa using (tendsto_nhds_unique h₁ (tendsto_const_nhds.sub ht) : q (∑' n, u n) = y - 0)

lemma onto_one : ∃ q : L 1 →L[ℝ] L 2, Surjective q := by
  classical
  obtain ⟨d, hd⟩ := dense_two
  let v (n : ℕ) := if ‖d n‖ ≤ 2 then d n else 0
  have hv (n : ℕ) : ‖v n‖ ≤ 2 := by
    by_cases hn : ‖d n‖ ≤ 2 <;> simp [v, hn]
  have hs (a : L 1) : HasSum (fun n => ‖a n‖) ‖a‖ := by
    simpa using lp.hasSum_norm (p := 1) (by simp) a
  have hb (a : L 1) (n : ℕ) : ‖a n • v n‖ ≤ ‖a n‖ * 2 := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hv n) (norm_nonneg _)
  have hsN (a : L 1) : Summable (fun n => ‖a n • v n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hb a) ((hs a).summable.mul_right _)
  let q₀ : L 1 →ₗ[ℝ] L 2 :=
    { toFun := fun a => ∑' n, a n • v n
      map_add' := fun a b => by
        change (∑' n, (a n + b n) • v n) = _
        simp only [add_smul]
        exact ((hsN a).of_norm.tsum_add (hsN b).of_norm)
      map_smul' := fun c a => by
        change (∑' n, (c * a n) • v n) = _
        simp only [mul_smul]
        exact ((hsN a).of_norm.hasSum.const_smul c).tsum_eq }
  let q : L 1 →L[ℝ] L 2 := q₀.mkContinuous 2 (by
    intro a
    change ‖∑' n, a n • v n‖ ≤ 2 * ‖a‖
    calc
      _ ≤ ∑' n, ‖a n • v n‖ := norm_tsum_le_tsum_norm (hsN a)
      _ ≤ ∑' n, ‖a n‖ * 2 := (hsN a).tsum_le_tsum (hb a) ((hs a).summable.mul_right _)
      _ = _ := by rw [tsum_mul_right, (hs a).tsum_eq, mul_comm])
  have hq (n : ℕ) : q (lp.single 1 n (1 : ℝ)) = v n := by
    change (∑' i : ℕ, lp.single (E := fun _ : ℕ => ℝ) 1 n 1 i • v i) = v n
    rw [tsum_eq_single n]
    · simp
    · intro i hi
      simp [Pi.single_eq_of_ne hi]
  refine ⟨q, surj_of_approx q ?_⟩
  intro y
  by_cases hy : y = 0
  · subst y
    exact ⟨0, by simp⟩
  let w : L 2 := ‖y‖⁻¹ • y
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, hny.ne']
  have hyw : ‖y‖ • w = y := by simp [w, smul_smul, hny.ne']
  obtain ⟨n, hn⟩ := hd.exists_dist_lt w (by norm_num : (0 : ℝ) < 1 / 2)
  have hn' : ‖d n‖ ≤ 2 := by
    have hh := norm_sub_norm_le (d n) w
    rw [← dist_eq_norm, dist_comm, hw] at hh
    linarith
  refine ⟨‖y‖ • lp.single 1 n (1 : ℝ), ?_, ?_⟩
  · calc
      _ = ‖‖y‖ • (w - d n)‖ := by
        rw [map_smul, hq, show v n = d n from if_pos hn', smul_sub, hyw]
      _ = dist w (d n) * ‖y‖ := by rw [norm_smul, norm_norm, ← dist_eq_norm, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right hn.le hny.le
  · simp [norm_smul, lp.norm_single (show (0 : ℝ≥0∞) < 1 by simp)]

lemma noncompact_two : ¬ IsCompactOperator (id : L 2 → L 2) := by
  intro h
  letI : FiniteDimensional ℝ (L 2) := FiniteDimensional.of_isCompactOperator_id h
  have hl : LinearIndependent ℝ (fun i : ℕ => (lp.single 2 i (1 : ℝ) : L 2)) := by
    classical
    rw [linearIndependent_iff']
    intro s a ha i hi
    have he := congrArg (fun x : L 2 => x i) ha
    change (∑ j ∈ s, a j • (lp.single 2 j (1 : ℝ) : L 2)) i = 0 at he
    rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single i] at he
    · simpa using he
    · intro j hj hji
      simp [Pi.single_eq_of_ne hji.symm]
    · exact fun hni => (hni hi).elim
  simpa using hl.lt_aleph0_of_finiteDimensional

end OMA.MO218553Proof

open OMA.MO218553Proof

theorem OMA.solution : type_of% @OMA.S_mo_218553.main := by
  intro h
  obtain ⟨q, hq⟩ := onto_one
  let S : Submodule ℝ (L 1) := LinearMap.ker q.toLinearMap
  have hS : IsClosed (S : Set (L 1)) := q.isClosed_ker
  letI : IsClosed (S : Set (L 1)) := hS
  let Q : (L 1 ⧸ S) →L[ℝ] L 2 := S.liftQL q le_rfl
  have hi : LinearMap.ker Q.toLinearMap = ⊥ := S.ker_liftQ_eq_bot' q.toLinearMap rfl
  have hs : LinearMap.range Q.toLinearMap = ⊤ :=
    (S.range_liftQ q.toLinearMap le_rfl).trans (LinearMap.range_eq_top.mpr hq)
  let e := ContinuousLinearEquiv.ofBijective Q hi hs
  have hc : IsCompactOperator (e.symm : L 2 →L[ℝ] (L 1 ⧸ S)) :=
    h 1 2 le_rfl (by norm_num) (by simp) S hS e.symm
  have he : (fun x : L 2 => e (e.symm x)) = id := funext e.apply_symm_apply
  have hc' := hc.continuous_comp e.continuous
  change IsCompactOperator (fun x : L 2 => e (e.symm x)) at hc'
  rw [he] at hc'
  exact noncompact_two hc'
