import OMAStatements.S_mo_345734

open OMA.S_mo_345734 Filter Set MeasureTheory UniformSpace
open scoped BigOperators Topology ENNReal Classical

namespace W
variable {J : Type*}
instance : Fact (1 ≤ (1 : ENNReal)) := ⟨le_rfl⟩
noncomputable abbrev L (J : Type*) := lp (fun _ : J →₀ ℕ => ℂ) 1
noncomputable abbrev CJ (J : Type*) := ℕ → C(J → Circle, L J)
noncomputable instance : UniformSpace (FourierPolynomial J) := polynomialUniformSpace J
noncomputable def forget (x : CJ J) : JetSpace J := fun N => UniformFun.ofFun (x N)
lemma forgetOne_I : IsUniformInducing (fun x : C(J → Circle, L J) => UniformFun.ofFun x) := by
  rw [isUniformInducing_iff]
  apply le_antisymm
  · refine ((UniformFun.hasBasis_uniformity_of_basis _ _ Metric.uniformity_basis_dist).comap _).le_basis_iff Metric.uniformity_basis_dist |>.2 ?_
    intro ε he
    refine ⟨ε/2, by positivity, ?_⟩
    intro p hp
    change (∀ u : J → Circle, dist (p.1 u) (p.2 u) < ε/2) at hp
    change dist p.1 p.2 < ε
    rw [dist_eq_norm]
    have h := (ContinuousMap.norm_le_of_nonempty (p.1 - p.2)).2 (fun u => (by simpa [dist_eq_norm] using (hp u).le))
    linarith
  · refine Metric.uniformity_basis_dist.le_basis_iff ((UniformFun.hasBasis_uniformity_of_basis _ _ Metric.uniformity_basis_dist).comap _) |>.2 ?_
    intro ε he
    refine ⟨ε, he, ?_⟩
    intro p hp
    change ∀ u : J → Circle, dist (p.1 u) (p.2 u) < ε
    intro u
    change dist p.1 p.2 < ε at hp
    rw [dist_eq_norm] at hp ⊢
    exact (ContinuousMap.norm_coe_le_norm (p.1 - p.2) u).trans_lt hp
lemma forget_I : IsUniformInducing (forget (J := J)) := by
  rw [isUniformInducing_iff, Pi.uniformity, Pi.uniformity, Filter.comap_iInf]
  congr 1
  funext N
  have h := (forgetOne_I (J := J)).1
  rw [Filter.comap_comap, ← h, Filter.comap_comap]
  rfl
noncomputable def deg (α : J →₀ ℕ) := ∑ j ∈ α.support, α j
noncomputable def idx (F : Finset J) (N : ℕ) : Finset (J →₀ ℕ) := by
  classical
  exact (F.finsupp (fun _ => Finset.range (N + 1))).filter (fun α => deg α = N)
lemma mem_idx (F : Finset J) (N : ℕ) (α : J →₀ ℕ) :
    α ∈ idx F N ↔ α.support ⊆ F ∧ deg α = N := by
  simp only [idx, Finset.mem_filter, Finset.mem_finsupp_iff, Finset.mem_range]
  refine ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, ?_⟩,h.2⟩⟩
  intro j _
  by_cases hj : j ∈ α.support
  · exact Nat.lt_succ_of_le (h.2 ▸ Finset.single_le_sum (fun i _ => Nat.zero_le (α i)) hj)
  · simp [Finsupp.notMem_support_iff.1 hj]
lemma pack_apply (F : Finset J) (D : (J →₀ ℕ) → (J → Circle) → ℂ)
    (N : ℕ) (u : J → Circle) (α : J →₀ ℕ) :
    (UniformFun.toFun (packJets F D N) u : L J) α =
      if α.support ⊆ F ∧ deg α = N then D α u else 0 := by
  classical
  change ((∑ b ∈ idx F N, lp.single 1 b (D b u) : L J) : (J →₀ ℕ) → ℂ) α = _
  rw [lp.coeFn_sum]
  simp only [Finset.sum_apply, lp.single_apply, Pi.single_apply, eq_comm (a := α), Finset.sum_ite_eq', mem_idx]
lemma dc_zero (n : Frequency J) (α : J →₀ ℕ) (u : J → Circle)
    (h : ¬ α.support ⊆ n.support) : dividedCharacter n α u = 0 := by
  obtain ⟨j, hj, hj'⟩ := Finset.not_subset.1 h
  rw [dividedCharacter, Finset.prod_eq_zero hj, mul_zero]
  simp [Finsupp.notMem_support_iff.1 hj', zero_pow (Finsupp.mem_support_iff.1 hj)]
noncomputable def deriv (p : FourierPolynomial J) (α : J →₀ ℕ) (u : J → Circle) :=
  p.sum (fun n c => c * dividedCharacter n α u)
lemma poly_apply (p : FourierPolynomial J) (N : ℕ) (u : J → Circle) (α : J →₀ ℕ) :
    (UniformFun.toFun (polynomialJets p N) u : L J) α =
      if deg α = N then deriv p α u else 0 := by
  rw [polynomialJets, pack_apply]
  by_cases h : deg α = N
  · by_cases hs : α.support ⊆ p.support.biUnion (fun n => n.support)
    · simp [h, hs, deriv, Finsupp.sum]
    · simp only [h, hs, false_and, if_false, if_true, deriv, Finsupp.sum]
      symm
      apply Finset.sum_eq_zero
      intro n hn
      rw [dc_zero, mul_zero]
      exact fun hsub => hs (hsub.trans (Finset.subset_biUnion_of_mem _ hn))
  · simp [h]
noncomputable def ch (n : Frequency J) (u : J → Circle) : ℂ := ∏ j ∈ n.support, (u j : ℂ) ^ n j
noncomputable def d (n : Frequency J) (α : J →₀ ℕ) : ℂ :=
  ∏ j ∈ α.support, (Complex.I * (n j : ℂ)) ^ α j / ((α j).factorial : ℂ)
lemma dc_def (n : Frequency J) (α : J →₀ ℕ) (u : J → Circle) :
    dividedCharacter n α u = ch n u * d n α := rfl
@[simp] lemma norm_ch (n : Frequency J) (u : J → Circle) : ‖ch n u‖ = 1 := by
  simp only [ch, norm_prod, norm_zpow, Circle.norm_coe, one_zpow, Finset.prod_const_one]
@[simp] lemma d_zero (n : Frequency J) : d n 0 = 1 := by simp [d]
@[simp] lemma deg_zero : deg (0 : J →₀ ℕ) = 0 := by simp [deg]
lemma ch_cont (n : Frequency J) : Continuous (ch n) := by
  apply continuous_finsetProd
  intro j hj
  have h : Continuous (fun u : J → Circle => ((u j ^ n j : Circle) : ℂ)) :=
    continuous_subtype_val.comp ((continuous_apply j).zpow (n j))
  simpa only [Circle.coe_zpow] using h
noncomputable def jp (p : FourierPolynomial J) : CJ J := by
  classical
  intro N
  refine ⟨UniformFun.toFun (polynomialJets p N), ?_⟩
  change Continuous (fun u => ∑ α ∈ idx (p.support.biUnion (fun n => n.support)) N,
    (lp.single 1 α (∑ n ∈ p.support, p n * dividedCharacter n α u) : L J))
  apply continuous_finsetSum
  intro α _
  apply (lp.isometry_single (p := 1) (E := fun _ : J →₀ ℕ => ℂ) α).continuous.comp
  apply continuous_finsetSum
  intro n _
  exact continuous_const.mul ((ch_cont n).mul continuous_const)
lemma jp_apply (p : FourierPolynomial J) (N : ℕ) (u : J → Circle) (α : J →₀ ℕ) :
    jp p N u α = if deg α = N then deriv p α u else 0 := poly_apply p N u α
lemma jp_I : IsUniformInducing (jp (J := J)) := by
  have h : IsUniformInducing (forget ∘ jp (J := J)) := ⟨rfl⟩
  exact forget_I.of_comp_iff.mp h
noncomputable def extJ : SmoothCompletion J → CJ J := Completion.extension jp
lemma extJ_I : IsUniformInducing (extJ (J := J)) := Completion.isUniformInducing_extension jp_I
lemma extJ_poly (p : FourierPolynomial J) : extJ (p : SmoothCompletion J) = jp p :=
  Completion.extension_coe jp_I.uniformContinuous p
lemma extJ_range : IsClosed (range (extJ (J := J))) := extJ_I.isComplete_range.isClosed
lemma ch_mul (n : Frequency J) (u v : J → Circle) : ch n (u * v) = ch n u * ch n v := by
  simp only [ch, Pi.mul_apply, Circle.coe_mul, mul_zpow, Finset.prod_mul_distrib]
lemma ch_sup (n : Frequency J) (u : J → Circle) (S : Finset J) (h : n.support ⊆ S) :
    ch n u = ∏ j ∈ S, (u j : ℂ) ^ n j := by
  apply Finset.prod_subset h
  intro j _ hj
  rw [Finsupp.notMem_support_iff.1 hj, zpow_zero]
lemma ch_sub (n m : Frequency J) (u : J → Circle) : ch (n - m) u = ch n u / ch m u := by
  let S := n.support ∪ m.support
  have h : (n - m).support ⊆ S := Finsupp.support_sub
  rw [ch_sup _ _ _ h, ch_sup n u S Finset.subset_union_left,
    ch_sup m u S Finset.subset_union_right, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [Finsupp.sub_apply, zpow_sub₀ (Circle.coe_ne_zero _)]
lemma ch_update (n : Frequency J) (j : J) (hj : j ∈ n.support) :
    ∃ u : J → Circle, (∀ k, k ≠ j → u k = 1) ∧ ch n u ≠ 1 := by
  let z := Circle.exp (Real.pi / (n j : ℝ))
  let u := Function.update (fun _ : J => (1 : Circle)) j z
  refine ⟨u, fun k hk => by simp [u, hk], ?_⟩
  have hz : z ^ n j = Circle.exp Real.pi := by
    dsimp [z]
    rw [← Circle.exp_intCast_mul]
    congr 1
    have h : (n j : ℝ) ≠ 0 := by exact_mod_cast Finsupp.mem_support_iff.1 hj
    field_simp
  have hu : ch n u = (z : ℂ) ^ n j := by
    unfold ch
    rw [Finset.prod_eq_single j]
    · simp [u]
    · intro k _ hk
      simp [u, hk]
    · exact fun h => (h hj).elim
  rw [hu, ← Circle.coe_zpow, hz]
  exact fun he => Circle.exp_pi_ne_one (Circle.ext he)
noncomputable instance mTor (J : Type*) : MeasurableSpace (J → Circle) := borel _
instance bTor (J : Type*) : BorelSpace (J → Circle) := ⟨rfl⟩
noncomputable def prob (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] : Measure G :=
  Measure.haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩
instance probPr (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] : IsProbabilityMeasure (prob G) :=
  ⟨Measure.haarMeasure_self (K₀ := ⟨⟨univ, isCompact_univ⟩, by simp⟩)⟩
instance probInv (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] : (prob G).IsMulLeftInvariant := by
  unfold prob
  infer_instance
lemma intch {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (g : G → ℂ)
    (hmul : ∀ x y, g (x * y) = g x * g y) (x : G) (hx : g x ≠ 1) :
    (∫ y, g y ∂prob G) = 0 := by
  have h := integral_mul_left_eq_self (μ := prob G) g x
  simp only [hmul, integral_const_mul] at h
  have h' : (g x - 1) * (∫ y, g y ∂prob G) = 0 := by rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hx)
lemma orth (n m : Frequency J) :
    (∫ u, ch (-n) u * ch m u ∂prob (J → Circle)) = if m = n then 1 else 0 := by
  have h (u : J → Circle) : ch (-n) u * ch m u = ch (m - n) u := by
    have hh := ch_sub (0 : Frequency J) n u
    rw [zero_sub, show ch (0 : Frequency J) u = 1 by simp [ch], one_div] at hh
    rw [hh, ch_sub, div_eq_mul_inv, mul_comm]
  simp_rw [h]
  split_ifs with he
  · simp [he, ch]
  · have hn : (m - n).support.Nonempty := by
      simpa [Finset.nonempty_iff_ne_empty, sub_eq_zero] using he
    obtain ⟨j,hj⟩ := hn
    obtain ⟨u, _, hu⟩ := ch_update (m-n) j hj
    exact intch _ (ch_mul _) u hu
noncomputable def lift (F : Finset J) (v : {j // j ∉ F} → Circle) (j : J) : Circle := by
  classical
  exact if h : j ∉ F then v ⟨j,h⟩ else 1
lemma lift_cont (F : Finset J) : Continuous (lift F) := by
  apply continuous_pi
  intro j
  by_cases h : j ∉ F
  · simpa [lift, h] using (continuous_apply (⟨j,h⟩ : {j // j ∉ F}))
  · simp [lift, h, continuous_const]
lemma lift_mul (F : Finset J) (x y : {j // j ∉ F} → Circle) :
    lift F (x*y) = lift F x * lift F y := by
  funext j
  by_cases h : j ∉ F <;> simp [lift, h]
lemma lift_of (F : Finset J) (u : J → Circle) (h : ∀ j ∈ F, u j = 1) :
    lift F (fun j => u j.1) = u := by
  funext j
  by_cases hj : j ∈ F <;> simp [lift, hj, h]
lemma intLift (F : Finset J) (n : Frequency J) :
    (∫ v, ch n (lift F v) ∂prob ({j // j ∉ F} → Circle)) =
      (if n.support ⊆ F then 1 else 0 : ℂ) := by
  split_ifs with h
  · have he : ∀ v, ch n (lift F v) = 1 := by
      intro v
      unfold ch
      exact Finset.prod_eq_one (fun j hj => by simp [lift, h hj, one_zpow])
    simp [he]
  · obtain ⟨j, hj, hjF⟩ := Finset.not_subset.1 h
    obtain ⟨u, hu, hu'⟩ := ch_update n j hj
    apply intch _ (fun x y => by rw [lift_mul, ch_mul]) (fun k => u k.1)
    rw [lift_of F u (fun k hk => hu k (fun e => hjF (e ▸ hk)))]
    exact hu'
lemma cInt {I E : Type*} [NormedAddCommGroup E] {g : (I → Circle) → E} (hg : Continuous g) :
    Integrable g (prob (I → Circle)) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma meanBound {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : (I → Circle) → E} {M : ℝ} (h : ∀ v, ‖a v‖ ≤ M) :
    ‖∫ v, a v ∂prob (I → Circle)‖ ≤ M := by
  simpa using norm_integral_le_of_norm_le_const (μ := prob (I → Circle)) (Eventually.of_forall h)
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma intDist {I : Type*} {a b : (I → Circle) → E} (ha : Continuous a) (hb : Continuous b) {M : ℝ}
    (h : ∀ v, dist (a v) (b v) ≤ M) :
    dist (∫ v, a v ∂prob _) (∫ v, b v ∂prob _) ≤ M := by
  rw [dist_eq_norm, ← integral_sub (cInt ha) (cInt hb)]
  exact meanBound (fun v => by simpa only [dist_eq_norm] using h v)
noncomputable def avg (F : Finset J) (f : C(J → Circle, E)) : C(J → Circle, E) := by
  let q : C((J → Circle) × ({j // j ∉ F} → Circle), E) := ⟨fun p => f (p.1 * lift F p.2),
    f.continuous.comp (continuous_fst.mul ((lift_cont F).comp continuous_snd))⟩
  have h : Continuous (fun g : C({j // j ∉ F} → Circle, E) => ∫ v, g v ∂prob _) := by
    apply LipschitzWith.continuous (K := 1)
    exact LipschitzWith.of_dist_le_mul fun a b => by
      simpa using intDist a.continuous b.continuous (fun v => ContinuousMap.dist_apply_le_dist v)
  exact ⟨fun u => ∫ v, f (u * lift F v) ∂prob _, h.comp q.curry.continuous⟩
lemma avg_dist (F : Finset J) (f g : C(J → Circle, E)) : dist (avg F f) (avg F g) ≤ dist f g := by
  apply (ContinuousMap.dist_le_iff_of_nonempty).2
  intro u
  change dist (∫ v, f (u * lift F v) ∂prob _) (∫ v, g (u * lift F v) ∂prob _) ≤ _
  exact intDist (a := fun v => f (u * lift F v)) (b := fun v => g (u * lift F v))
    (f.continuous.comp (continuous_const.mul (lift_cont F)))
    (g.continuous.comp (continuous_const.mul (lift_cont F))) (fun _ => ContinuousMap.dist_apply_le_dist _)
lemma avg_cont (F : Finset J) : Continuous (avg (E := E) F) := by
  apply LipschitzWith.continuous (K := 1)
  exact LipschitzWith.of_dist_le_mul fun f g => by simpa using avg_dist F f g
end
noncomputable def ev (α : J →₀ ℕ) : L J →L[ℝ] ℂ := lp.evalCLM ℝ _ 1 α
noncomputable def cb (n : Frequency J) (α : J →₀ ℕ) (g : C(J → Circle, L J)) : ℂ :=
  ∫ u, ch (-n) u * g u α ∂prob (J → Circle)
lemma cb_lip (n : Frequency J) (α : J →₀ ℕ) : LipschitzWith 1 (cb n α) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one, one_mul, cb]
  apply intDist (a := fun u => ch (-n) u * f u α) (b := fun u => ch (-n) u * g u α)
  · exact (ch_cont _).mul ((ev α).continuous.comp f.continuous)
  · exact (ch_cont _).mul ((ev α).continuous.comp g.continuous)
  · intro u
    rw [dist_eq_norm, ← mul_sub, norm_mul, norm_ch, one_mul, dist_eq_norm]
    exact (lp.norm_apply_le_norm one_ne_zero (f u - g u) α).trans ((f - g).norm_coe_le_norm u)
lemma cb_norm (n : Frequency J) (α : J →₀ ℕ) (g : C(J → Circle, L J)) : ‖cb n α g‖ ≤ ‖g‖ := by
  apply meanBound (a := fun u => ch (-n) u * g u α)
  intro u
  rw [norm_mul, norm_ch, one_mul]
  exact (lp.norm_apply_le_norm one_ne_zero (g u) α).trans (g.norm_coe_le_norm u)
lemma cb_poly (n : Frequency J) (α : J →₀ ℕ) (p : FourierPolynomial J) :
    cb n α (jp p (deg α)) = p n * d n α := by
  unfold cb
  simp only [jp_apply, if_true, deriv, Finsupp.sum, dc_def, Finset.mul_sum]
  rw [integral_finsetSum _ (f := fun m u => ch (-n) u * (p m * (ch m u * d m α)))
    (fun m _ => cInt ((ch_cont _).mul (continuous_const.mul ((ch_cont _).mul continuous_const))))]
  have he (m : Frequency J) : (∫ u, ch (-n) u * (p m * (ch m u * d m α)) ∂prob (J → Circle)) =
      (p m * d m α) * (if m = n then 1 else 0) := by
    simp_rw [show ∀ u : J → Circle, ch (-n) u * (p m * (ch m u * d m α)) =
        (p m * d m α) * (ch (-n) u * ch m u) from fun u => by ring]
    rw [integral_const_mul, orth]
  simp_rw [he, mul_ite, mul_one, mul_zero]
  by_cases hn : n ∈ p.support
  · simp [hn]
  · simp [hn, Finsupp.notMem_support_iff.1 hn]
lemma cb_poly_zero (n : Frequency J) (p : FourierPolynomial J) : cb n 0 (jp p 0) = p n := by
  simpa using cb_poly n 0 p
lemma coef_eq (f : SmoothCompletion J) (n : Frequency J) :
    fourierCoefficient f n = cb n 0 (extJ f 0) := by
  have h : UniformContinuous (fun p : FourierPolynomial J => cb n 0 (jp p 0)) :=
    (cb_lip n 0).uniformContinuous.comp ((Pi.uniformContinuous_proj _ 0).comp jp_I.uniformContinuous)
  simp_rw [cb_poly_zero] at h
  exact congrFun (Completion.extension_unique h
    ((cb_lip n 0).uniformContinuous.comp ((Pi.uniformContinuous_proj _ 0).comp extJ_I.uniformContinuous))
    (fun p => by simp only [Function.comp_apply, extJ_poly, cb_poly_zero])) f
lemma cb_ext (f : SmoothCompletion J) (n : Frequency J) (α : J →₀ ℕ) :
    cb n α (extJ f (deg α)) = fourierCoefficient f n * d n α := by
  simp only [coef_eq]
  refine Completion.induction_on f (isClosed_eq ?_ ?_) ?_
  · exact (cb_lip n α).continuous.comp ((continuous_apply _).comp extJ_I.uniformContinuous.continuous)
  · exact ((cb_lip n 0).continuous.comp ((continuous_apply _).comp extJ_I.uniformContinuous.continuous)).mul continuous_const
  · intro p
    rw [extJ_poly, cb_poly, cb_poly_zero]

noncomputable def w (n : Frequency J) : ℝ := 1 + ∑ j ∈ n.support, ((n j).natAbs : ℝ)
lemma w_pos (n : Frequency J) : 0 < w n := by unfold w; positivity
lemma w_ge (n : Frequency J) (j : J) : 1 + ((n j).natAbs : ℝ) ≤ w n := by
  unfold w
  apply add_le_add_right
  by_cases hj : j ∈ n.support
  · exact Finset.single_le_sum (f := fun i => ((n i).natAbs : ℝ)) (fun _ _ => Nat.cast_nonneg _) hj
  · simp only [Finsupp.notMem_support_iff.1 hj, Int.natAbs_zero, Nat.cast_zero]
    exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
lemma norm_dc (n : Frequency J) (α : J →₀ ℕ) (u : J → Circle) : ‖dividedCharacter n α u‖ ≤ w n ^ deg α := by
  rw [dc_def, norm_mul, norm_ch, one_mul, d, norm_prod, deg, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro j _
  simp only [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast, Complex.norm_intCast]
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  apply (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos (α j))).trans
  exact pow_le_pow_left₀ (by positivity) ((le_add_of_nonneg_left zero_le_one).trans (w_ge n j)) _
lemma d_single (n : Frequency J) (j : J) (k : ℕ) :
    ‖d n (Finsupp.single j k)‖ = ((n j).natAbs : ℝ) ^ k / k.factorial := by
  by_cases hk : k = 0
  · subst k
    simp [d]
  · simp [d, Finsupp.support_single _ hk, norm_pow, Complex.norm_intCast]
lemma deg_single (j : J) (k : ℕ) : deg (Finsupp.single j k) = k := by
  by_cases hk : k = 0
  · simp [hk, deg]
  · simp [deg, Finsupp.support_single _ hk]
lemma w_pow_le (F : Finset J) (k : ℕ) (n : Frequency J) (hn : n.support ⊆ F) :
    w n ^ k ≤ ((F.card + 1 : ℕ) : ℝ)^k * (1 + ∑ j ∈ F, ((n j).natAbs : ℝ)^k) := by
  let m := F.sup (fun j => (n j).natAbs)
  have hm (j : J) (hj : j ∈ F) : (n j).natAbs ≤ m := Finset.le_sup (f := fun j => (n j).natAbs) hj
  have hw : w n ≤ ((F.card + 1 : ℕ) : ℝ) * max 1 (m : ℝ) := by
    unfold w
    push_cast
    rw [add_mul, one_mul, add_comm (1 : ℝ)]
    apply add_le_add _ (le_max_left _ _)
    calc
      _ ≤ ∑ j ∈ F, ((n j).natAbs : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => by positivity)
      _ ≤ ∑ j ∈ F, max 1 (m : ℝ) := Finset.sum_le_sum fun j hj => (Nat.cast_le.mpr (hm j hj)).trans (le_max_right _ _)
      _ = _ := by simp [nsmul_eq_mul]
  refine (pow_le_pow_left₀ (w_pos _).le hw _).trans ?_
  rw [mul_pow]
  gcongr
  by_cases h : m = 0
  · simp [h, Finset.sum_nonneg]
  · have hf : F.Nonempty := by by_contra hF; exact h (by simp [m, Finset.not_nonempty_iff_eq_empty.mp hF])
    obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup (s := F) (f := fun j => (n j).natAbs) hf
    change m = (n j).natAbs at he
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    rw [max_eq_right hm1]
    apply le_add_of_nonneg_of_le zero_le_one
    rw [he]
    exact Finset.single_le_sum (f := fun i => ((n i).natAbs : ℝ)^k) (fun i _ => by positivity) hj
lemma weight (a : Frequency J → ℂ) (x : CJ J)
    (hc : ∀ n α, cb n α (x (deg α)) = a n * d n α)
    (F : Finset J) (k : ℕ) (n : Frequency J) (hn : n.support ⊆ F) :
    w n ^ k * ‖a n‖ ≤ ((F.card+1 : ℕ) : ℝ)^k * (‖x 0‖ + F.card * (k.factorial * ‖x k‖)) := by
  have h0 : ‖a n‖ ≤ ‖x 0‖ := by
    have hh := cb_norm n 0 (x (deg (0 : J →₀ ℕ)))
    rw [hc] at hh
    simpa using hh
  have hk (j : J) : ((n j).natAbs : ℝ)^k * ‖a n‖ ≤ k.factorial * ‖x k‖ := by
    have h := cb_norm n (Finsupp.single j k) (x (deg (Finsupp.single j k)))
    rw [hc, norm_mul, d_single, deg_single] at h
    rw [mul_div_assoc', div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k), mul_comm ‖a n‖, mul_comm ‖x k‖] at h
    exact h
  have hs : (∑ j ∈ F, ((n j).natAbs : ℝ)^k * ‖a n‖) ≤ F.card * ((k.factorial : ℝ) * ‖x k‖) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (g := fun _ => (k.factorial : ℝ) * ‖x k‖) (fun j (_ : j ∈ F) => hk j)
  calc
    w n ^ k * ‖a n‖ ≤ (((F.card + 1 : ℕ) : ℝ)^k * (1 + ∑ j ∈ F, ((n j).natAbs : ℝ)^k)) * ‖a n‖ :=
      mul_le_mul_of_nonneg_right (w_pow_le F k n hn) (norm_nonneg _)
    _ = ((F.card+1 : ℕ) : ℝ)^k * (‖a n‖ + ∑ j ∈ F, ((n j).natAbs : ℝ)^k * ‖a n‖) := by
      rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h0 hs) (by positivity)
lemma rapid_ext (f : SmoothCompletion J) : rapidOnFinite (fourierCoefficient f) := by
  intro F k
  exact ⟨_, weight _ _ (cb_ext f) F k⟩
abbrev FF (F : Finset J) := {n : Frequency J // n.support ⊆ F}
set_option maxHeartbeats 1000000 in
lemma smFin (k : ℕ) (f : ℤ → ℝ) (h : Summable f) (hn : ∀ n, 0 ≤ f n) :
    Summable (fun x : Fin k → ℤ => ∏ j, f (x j)) := by
  induction k with
  | zero => exact summable_of_hasFiniteSupport (Set.toFinite _)
  | succ k ih =>
    let g (p : ℤ × (Fin k → ℤ)) := f p.1 * ∏ j, f (p.2 j)
    have h' : Summable g := by
      apply (summable_prod_of_nonneg (f := g) (fun p => mul_nonneg (hn _) (Finset.prod_nonneg fun j _ => hn _))).2
      refine ⟨fun z => ih.mul_left (f z), ?_⟩
      simp only [g, tsum_mul_left]
      exact h.mul_right _
    let R (x : Fin (k+1) → ℤ) := (x 0, fun i : Fin k => x i.succ)
    have hi : Function.Injective R := by
      intro x y he
      funext i
      refine Fin.cases (congrArg Prod.fst he) (fun j => congrFun (congrArg Prod.snd he) j) i
    have hh := h'.comp_injective hi
    simpa [g, R, Function.comp_def, Fin.prod_univ_succ] using hh
lemma smInt : Summable (fun z : ℤ => ((1 + (z.natAbs : ℝ)) ^ 2)⁻¹) := by
  have h : Summable (fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹) := by
    have hh := Real.summable_nat_pow_inv.2 (by decide : 1 < (2 : ℕ))
    have hs := hh.comp_injective Nat.succ_injective
    simpa [Function.comp_def, Nat.cast_succ, add_comm] using hs
  apply summable_int_iff_summable_nat_and_neg.mpr
  exact ⟨by simpa using h, by simpa using h⟩
lemma smW (F : Finset J) : Summable (fun n : FF F => (w n.1 ^ (2 * F.card))⁻¹) := by
  let e := (Fintype.equivFin F).symm
  let R (n : FF F) (i : Fin (Fintype.card F)) := n.1 (e i)
  have hR : Function.Injective R := by
    intro n m h
    apply Subtype.ext
    ext j
    by_cases hj : j ∈ F
    · obtain ⟨i, hi⟩ := e.surjective ⟨j,hj⟩
      have hh := congrFun h i
      simpa [R, hi] using hh
    · rw [Finsupp.notMem_support_iff.1 (fun h => hj (n.2 h)),
          Finsupp.notMem_support_iff.1 (fun h => hj (m.2 h))]
  apply ((smFin (Fintype.card F) _ smInt (fun z => by positivity)).comp_injective hR).of_nonneg_of_le
  · intro n
    exact inv_nonneg.mpr (pow_nonneg (w_pos _).le _)
  · intro n
    dsimp [Function.comp_def, R]
    rw [Finset.prod_inv_distrib, pow_mul]
    apply inv_anti₀ (Finset.prod_pos (fun i _ => by positivity))
    calc
      _ ≤ ∏ _i : Fin (Fintype.card F), w n.1 ^ 2 :=
        Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => pow_le_pow_left₀ (by positivity) (w_ge _ _) _)
      _ = _ := by simp

noncomputable def atom (n : Frequency J) (c : ℂ) : CJ J := jp (Finsupp.single n c)
lemma atom_apply (n : Frequency J) (c : ℂ) (N : ℕ) (u : J → Circle) (α : J →₀ ℕ) :
    atom n c N u α = if deg α = N then c * dividedCharacter n α u else 0 := by
  rw [atom, jp_apply]
  simp [deriv, Finsupp.sum_single_index]
lemma atom_cont (n : Frequency J) (N : ℕ) : Continuous (fun c : ℂ => atom n c N) := by
  have h : (fun c : ℂ => atom n c N) = fun c => c • atom n 1 N := by
    funext c
    ext u α
    change atom n c N u α = c * atom n 1 N u α
    simp only [atom_apply, one_mul]
    split_ifs <;> simp
  rw [h]
  exact continuous_id.smul continuous_const
lemma atom_pack (F : Finset J) (n : FF F) (c : ℂ) (N : ℕ) (u : J → Circle) :
    atom n.1 c N u = ∑ α ∈ idx F N, (lp.single 1 α (c * dividedCharacter n.1 α u) : L J) := by
  classical
  apply Subtype.ext
  funext α
  change atom n.1 c N u α = ((∑ b ∈ idx F N, lp.single 1 b (c * dividedCharacter n.1 b u) : L J) : (J →₀ ℕ) → ℂ) α
  rw [atom_apply, lp.coeFn_sum]
  simp only [Finset.sum_apply, lp.single_apply, Pi.single_apply, eq_comm (a := α), Finset.sum_ite_eq', mem_idx]
  by_cases h : deg α = N
  · by_cases hs : α.support ⊆ F
    · simp [h, hs]
    · simp [h, hs, dc_zero n.1 α u (fun hh => hs (hh.trans n.2))]
  · simp [h]
lemma atom_bound (F : Finset J) (N : ℕ) (n : FF F) (c : ℂ) :
    ‖atom n.1 c N‖ ≤ ((idx F N).card : ℝ) * (w n.1 ^ N * ‖c‖) := by
  apply (ContinuousMap.norm_le_of_nonempty _).2
  intro u
  rw [atom_pack F n c N]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _b ∈ idx F N, w n.1 ^ N * ‖c‖ := by
      apply Finset.sum_le_sum
      intro b hb
      rw [lp.norm_single (by norm_num), norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((mem_idx F N b).1 hb |>.2 ▸ norm_dc n.1 b u) (norm_nonneg _)
    _ = _ := by simp [nsmul_eq_mul]
lemma atom_bound' (F : Finset J) (N : ℕ) (n : FF F) (c : ℂ) (B : ℝ)
    (h : w n.1 ^ (N + 2 * F.card) * ‖c‖ ≤ B) :
    ‖atom n.1 c N‖ ≤ ((idx F N).card : ℝ) * B * (w n.1 ^ (2 * F.card))⁻¹ := by
  have h' : w n.1 ^ N * ‖c‖ ≤ B / w n.1 ^ (2 * F.card) := by
    apply (le_div_iff₀ (pow_pos (w_pos _) _)).2
    rw [mul_right_comm, ← pow_add]
    exact h
  simpa only [div_eq_mul_inv, ← mul_assoc] using
    (atom_bound F N n c).trans (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _))
noncomputable def partialP (F : Finset J) (a : Frequency J → ℂ) (S : Finset (FF F)) : FourierPolynomial J :=
  ∑ n ∈ S, Finsupp.single n.1 (a n.1)
lemma jp_partialP (F : Finset J) (a : Frequency J → ℂ) (S : Finset (FF F)) (N : ℕ) :
    jp (partialP F a S) N = ∑ n ∈ S, atom n.1 (a n.1) N := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    ext u α
    rw [Finset.sum_empty]
    change jp (partialP F a ∅) N u α = 0
    simp [partialP, jp_apply, deriv]
  | insert m S hm ih =>
    have hadd (p q : FourierPolynomial J) : jp (p+q) N = jp p N + jp q N := by
      ext u α
      change jp (p+q) N u α = jp p N u α + jp q N u α
      simp only [jp_apply, deriv, Finsupp.sum_add_index' (h := fun n c => c * dividedCharacter n α u) (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
      split_ifs <;> simp
    rw [partialP, Finset.sum_insert hm, hadd, Finset.sum_insert hm]
    exact congrArg (atom m.1 (a m.1) N + ·) ih
lemma partialP_apply (F : Finset J) (a : Frequency J → ℂ) (S : Finset (FF F)) (n : Frequency J) :
    partialP F a S n = if n ∈ S.image Subtype.val then a n else 0 := by
  classical
  unfold partialP
  rw [Finsupp.finsetSum_apply, ← Finset.sum_image (f := fun m => Finsupp.single m (a m) n) (fun _ _ _ _ h => Subtype.ext h)]
  simp [Finsupp.single_apply]
noncomputable def syn (a : Frequency J → ℂ) (F : Finset J) : CJ J :=
  fun N => ∑' n : FF F, atom n.1 (a n.1) N
lemma syn_summable (a : Frequency J → ℂ) (ha : rapidOnFinite a) (F : Finset J) (N : ℕ) :
    Summable (fun n : FF F => atom n.1 (a n.1) N) := by
  obtain ⟨B,hB⟩ := ha F (N + 2 * F.card)
  exact Summable.of_norm_bounded ((smW F).mul_left (((idx F N).card : ℝ) * B))
    (fun n => atom_bound' F N n _ B (hB _ n.2))
lemma syn_pack (a : Frequency J → ℂ) (ha : rapidOnFinite a) (F : Finset J) :
    forget (syn a F) = projectedJets a F := by
  funext N u
  apply Subtype.ext
  funext α
  change syn a F N u α = (UniformFun.toFun (projectedJets a F N) u : L J) α
  let φ := (ev α).comp (ContinuousMap.evalCLM ℝ u)
  have h := (syn_summable a ha F N).hasSum.map φ.toAddMonoidHom φ.continuous
  change HasSum (fun n : FF F => atom n.1 (a n.1) N u α) (syn a F N u α) at h
  rw [← h.tsum_eq, projectedJets, pack_apply]
  simp only [atom_apply]
  by_cases hN : deg α = N
  · by_cases hF : α.support ⊆ F
    · simp [hN,hF]
    · have he (b : FF F) : dividedCharacter b.1 α u = 0 := dc_zero _ _ _ (fun ht => hF (ht.trans b.2))
      simp [hN,hF,he]
  · simp [hN]
lemma syn_lim (a : Frequency J → ℂ) (ha : rapidOnFinite a) (F : Finset J) :
    Tendsto (fun S => jp (partialP F a S)) atTop (𝓝 (syn a F)) := by
  apply tendsto_pi_nhds.mpr
  intro N
  have h := (syn_summable a ha F N).hasSum
  change Tendsto (fun S : Finset (FF F) => ∑ n ∈ S, atom n.1 (a n.1) N) atTop (𝓝 (syn a F N)) at h
  simpa only [jp_partialP] using h
lemma syn_range (a : Frequency J → ℂ) (ha : rapidOnFinite a) (F : Finset J) : syn a F ∈ range extJ :=
  extJ_range.mem_of_tendsto (syn_lim a ha F) (Eventually.of_forall fun S => ⟨_, extJ_poly (partialP F a S)⟩)
noncomputable def restrictP (F : Finset J) (p : FourierPolynomial J) : FourierPolynomial J := p.filter (fun n => n.support ⊆ F)
lemma restrictP_eq (F : Finset J) (p : FourierPolynomial J)
    (h : p.support.biUnion (fun n => n.support) ⊆ F) : restrictP F p = p := by
  ext n
  rw [restrictP, Finsupp.filter_apply]
  by_cases hn : n ∈ p.support
  · rw [if_pos ((Finset.subset_biUnion_of_mem _ hn).trans h)]
  · simp [Finsupp.notMem_support_iff.1 hn]
lemma partialP_restrictP (F : Finset J) (p : FourierPolynomial J) :
    partialP F p (p.support.subtype (fun n => n.support ⊆ F)) = restrictP F p := by
  ext n
  rw [partialP_apply, restrictP, Finsupp.filter_apply]
  by_cases h : n.support ⊆ F
  · have hh : n ∈ (p.support.subtype (fun n => n.support ⊆ F)).image Subtype.val ↔ n ∈ p.support := by
      simp [Finset.mem_image, h]
    simp [hh, h, Finsupp.mem_support_iff, eq_comm]
  · simp [h, Finset.mem_image]
lemma syn_poly (F : Finset J) (p : FourierPolynomial J) (N : ℕ) : syn p F N = jp (restrictP F p) N := by
  rw [← partialP_restrictP, jp_partialP, syn]
  apply tsum_eq_sum
  intro n hn
  rw [Finsupp.notMem_support_iff.1 (by simpa using hn)]
  ext u α
  change atom n.1 0 N u α = 0
  simp [atom_apply]
lemma partialP_tendsto (F : Finset J) (a : Frequency J → ℂ) (n : Frequency J) :
    Tendsto (fun S : Finset (FF F) => partialP F a S n) atTop (𝓝 (if n.support ⊆ F then a n else 0)) := by
  apply tendsto_const_nhds.congr'
  by_cases hn : n.support ⊆ F
  · filter_upwards [eventually_ge_atTop ({⟨n,hn⟩} : Finset (FF F))] with S hS
    have hm : (⟨n,hn⟩ : FF F) ∈ S := hS (Finset.mem_singleton_self _)
    have : n ∈ S.image Subtype.val := Finset.mem_image.mpr ⟨⟨n,hn⟩,hm,rfl⟩
    simp [partialP_apply, hn, this]
  · refine Eventually.of_forall fun S => ?_
    have h : n ∉ S.image Subtype.val := by
      rintro h
      obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp h
      exact hn m.2
    simp [partialP_apply, hn, h]
lemma cb_syn (a : Frequency J → ℂ) (ha : rapidOnFinite a) (F : Finset J) (n : Frequency J) :
    cb n 0 (syn a F 0) = if n.support ⊆ F then a n else 0 := by
  have h := ((cb_lip n 0).continuous.tendsto _).comp (tendsto_pi_nhds.mp (syn_lim a ha F) 0)
  change Tendsto (fun S => cb n 0 (jp (partialP F a S) 0)) atTop (𝓝 (cb n 0 (syn a F 0))) at h
  simp only [cb_poly_zero] at h
  exact tendsto_nhds_unique h (partialP_tendsto F a n)
lemma avg_poly (F : Finset J) (p : FourierPolynomial J) (N : ℕ) : avg F (jp p N) = jp (restrictP F p) N := by
  ext u α
  change (ev α) (∫ v, jp p N (u * lift F v) ∂prob _) = _
  have hh := cInt (g := fun v => jp p N (u * lift F v))
    ((jp p N).continuous.comp (continuous_const.mul (lift_cont F)))
  rw [← (ev α).integral_comp_comm hh]
  change (∫ v, jp p N (u * lift F v) α ∂prob _) = _
  simp only [jp_apply]
  by_cases hN : deg α = N
  · simp only [hN, if_true, deriv, Finsupp.sum, dc_def, ch_mul]
    let g (n : Frequency J) (v : {j // j ∉ F} → Circle) := p n * ((ch n u * ch n (lift F v)) * d n α)
    change (∫ v, ∑ n ∈ p.support, g n v ∂prob _) = _
    rw [integral_finsetSum _ (f := g) (fun n _ => cInt (continuous_const.mul ((continuous_const.mul ((ch_cont n).comp (lift_cont F))).mul continuous_const)))]
    have he (n : Frequency J) : (∫ v, g n v ∂prob _) =
        if n.support ⊆ F then p n * (ch n u * d n α) else 0 := by
      have hg (v : {j // j ∉ F} → Circle) : g n v = (p n * (ch n u * d n α)) * ch n (lift F v) := by dsimp [g]; ring
      simp_rw [hg]
      rw [integral_const_mul, intLift, mul_ite, mul_one, mul_zero]
    simp_rw [he]
    rw [← Finset.sum_filter]
    simp only [restrictP, Finsupp.support_filter, Finsupp.filter_apply]
    apply Finset.sum_congr rfl
    intro n hn
    simp [(Finset.mem_filter.mp hn).2]
  · simp [hN]
noncomputable def approx (f : SmoothCompletion J) : Filter (FourierPolynomial J) :=
  Filter.comap (fun p : FourierPolynomial J => (p : SmoothCompletion J)) (𝓝 f)
lemma approx_neBot (f : SmoothCompletion J) : (approx f).NeBot :=
  Completion.isDenseInducing_coe.comap_nhds_neBot f
lemma approx_tendsto (f : SmoothCompletion J) (N : ℕ) :
    Tendsto (fun p : FourierPolynomial J => jp p N) (approx f) (𝓝 (extJ f N)) := by
  have h := (((continuous_apply N).comp extJ_I.uniformContinuous.continuous).tendsto f).comp
    (Filter.tendsto_comap : Tendsto (fun p : FourierPolynomial J => (p : SmoothCompletion J)) (approx f) (𝓝 f))
  change Tendsto (fun p : FourierPolynomial J => extJ p N) (approx f) (𝓝 (extJ f N)) at h
  simpa only [extJ_poly] using h
lemma avg_lim (f : SmoothCompletion J) : Tendsto (fun F : Finset J => fun N => avg F (extJ f N)) atTop (𝓝 (extJ f)) := by
  apply tendsto_pi_nhds.mpr
  intro N
  rw [Metric.tendsto_nhds]
  intro ε hε
  have := approx_neBot f
  obtain ⟨p,hp⟩ := (Metric.tendsto_nhds.mp (approx_tendsto f N) (ε/2) (by positivity)).exists
  filter_upwards [eventually_ge_atTop (p.support.biUnion (fun n => n.support))] with F hF
  have hx : avg F (jp p N) = jp p N := by rw [avg_poly, restrictP_eq _ _ hF]
  have he := avg_dist F (extJ f N) (jp p N)
  rw [hx] at he
  have htri := dist_triangle (avg F (extJ f N)) (jp p N) (extJ f N)
  rw [dist_comm (extJ f N)] at he
  exact lt_of_le_of_lt htri (by linarith)
lemma avg_syn (f : SmoothCompletion J) (F : Finset J) (N : ℕ) :
    avg F (extJ f N) = syn (fourierCoefficient f) F N := by
  have := approx_neBot f
  have hc (n : Frequency J) : Tendsto (fun p : FourierPolynomial J => p n) (approx f) (𝓝 (fourierCoefficient f n)) := by
    have h := ((cb_lip n 0).continuous.tendsto _).comp (approx_tendsto f 0)
    change Tendsto (fun p : FourierPolynomial J => cb n 0 (jp p 0)) (approx f) (𝓝 (cb n 0 (extJ f 0))) at h
    simpa only [cb_poly_zero, ← coef_eq] using h
  have hnorm (m : ℕ) : ∀ᶠ p in approx f, ‖jp p m‖ ≤ ‖extJ f m‖ + 1 := by
    have h : Iio (‖extJ f m‖ + 1) ∈ 𝓝 ‖extJ f m‖ := Iio_mem_nhds (by linarith)
    exact ((approx_tendsto f m).norm.eventually h).mono fun _ hp => le_of_lt hp
  let k := N + 2 * F.card
  let B : ℝ := ((F.card+1 : ℕ) : ℝ)^k * ((‖extJ f 0‖ + 1) + F.card * (k.factorial * (‖extJ f k‖ + 1)))
  have hB : ∀ᶠ p in approx f, ∀ n : FF F, ‖atom n.1 (p n.1) N‖ ≤ ((idx F N).card : ℝ) * B * (w n.1 ^ (2 * F.card))⁻¹ := by
    filter_upwards [hnorm 0, hnorm k] with p h0 hk
    intro n
    apply atom_bound' F N n _ B
    refine (weight p (jp p) (fun n α => cb_poly n α p) F k _ n.2).trans ?_
    dsimp only [B]
    gcongr
  have h₁ := ((avg_cont F).tendsto _).comp (approx_tendsto f N)
  change Tendsto (fun p : FourierPolynomial J => avg F (jp p N)) (approx f) (𝓝 (avg F (extJ f N))) at h₁
  have h₂ : Tendsto (fun p : FourierPolynomial J => syn p F N) (approx f) (𝓝 (syn (fourierCoefficient f) F N)) :=
    tendsto_tsum_of_dominated_convergence ((smW F).mul_left (((idx F N).card : ℝ) * B))
      (fun n => ((atom_cont n.1 N).tendsto _).comp (hc n.1)) hB
  simp only [avg_poly] at h₁
  simp only [syn_poly] at h₂
  exact tendsto_nhds_unique h₁ h₂
lemma lim_fw (f : SmoothCompletion J) : Tendsto (syn (fourierCoefficient f)) atTop (𝓝 (extJ f)) := by
  simpa only [avg_syn] using avg_lim f
end W

theorem OMA.solution : type_of% @OMA.S_mo_345734.main := by
  intro J
  open W in
  constructor
  · intro f g h
    apply extJ_I.injective
    apply tendsto_nhds_unique (lim_fw f)
    rw [h]
    exact lim_fw g
  · ext a
    constructor
    · rintro ⟨f,rfl⟩
      refine ⟨rapid_ext f, ?_⟩
      have h := forget_I.uniformContinuous.continuous.tendsto (extJ f) |>.comp (lim_fw f)
      have h' : Tendsto (projectedJets (fourierCoefficient f)) atTop (𝓝 (forget (extJ f))) := by
        simpa only [Function.comp_def, syn_pack _ (rapid_ext f)] using h
      exact h'.cauchy_map
    · rintro ⟨ha,hC⟩
      have hh : Cauchy (Filter.map (syn a) atTop) := by
        apply forget_I.cauchy_map_iff.mp
        rw [Filter.map_map]
        change Cauchy (Filter.map (projectedJets a) atTop) at hC
        simpa only [Function.comp_def, syn_pack _ ha] using hC
      obtain ⟨x, hx⟩ := CompleteSpace.complete hh
      have hx' : Tendsto (syn a) atTop (𝓝 x) := hx
      obtain ⟨f,rfl⟩ := extJ_range.mem_of_tendsto hx' (Eventually.of_forall (syn_range a ha))
      refine ⟨f, funext fun n => ?_⟩
      rw [coef_eq]
      have h1 := (((cb_lip n 0).continuous).comp (continuous_apply 0)).tendsto (extJ f) |>.comp hx'
      refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop n.support] with F hF
      simp only [Function.comp_apply, cb_syn _ ha, if_pos hF]
