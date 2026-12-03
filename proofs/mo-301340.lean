import OMAStatements.S_mo_301340

open OMA.S_mo_301340 Filter
open scoped BigOperators

lemma omaChooseAdd (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  have step (n : ℕ) : (n + 1).choose 2 = n + n.choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, step, step, ih, Nat.mul_succ]
    omega

lemma omaWeightBound (s : Counts) : totalWeight s ≤ (objectCount s).choose 2 := by
  simp [objectCount, omaChooseAdd, totalWeight, Fin.sum_univ_succ, weight, rule, Nat.add_mul,
    mul_comm]
  omega

lemma omaReactCount (s : Counts) (r : Fin 6) (h : weight s r ≠ 0) :
    objectCount (react s r) < objectCount s := by
  fin_cases r <;> simp [weight, rule] at h <;>
    simp [objectCount, react, rule] <;> omega

lemma omaAuxStep (t s : Counts) (m : ℕ) (h : objectCount s ≤ m) :
    conversionProbabilityAux t (m + 1) s = conversionProbabilityAux t m s := by
  induction m generalizing s with
  | zero =>
    have hs : objectCount s = 0 := by omega
    have hw := omaWeightBound s
    rw [hs] at hw
    have hz : totalWeight s = 0 := by simpa using hw
    simp [conversionProbabilityAux, hz]
  | succ m ih =>
    conv_lhs => rw [conversionProbabilityAux]
    conv_rhs => rw [conversionProbabilityAux]
    by_cases hz : totalWeight s = 0
    · simp only [hz, if_true]
    · simp only [if_neg hz]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      split
      · rfl
      · rename_i hr
        rw [ih (react s r) (by have := omaReactCount s r hr; omega)]

lemma omaAuxStable (t s : Counts) {m : ℕ} (h : objectCount s ≤ m) :
    conversionProbabilityAux t m s = conversionProbability t s := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [omaAuxStep t s m hm, ih]

lemma omaZeroWeights (s : Counts) (h : totalWeight s = 0) (r : Fin 6) : weight s r = 0 := by
  have hle : weight s r ≤ totalWeight s :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (weight s i)) (Finset.mem_univ r)
  omega

lemma omaDrawTerminal (t s : Counts) (h : totalWeight s = 0) (m : ℕ) :
    drawProbability t m s = targetIndicator t s := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases hp : (objectCount s).choose 2 = 0
    · simp [drawProbability, hp]
    · have hp' : ((objectCount s).choose 2 : ℚ) ≠ 0 := by exact_mod_cast hp
      simp [drawProbability, hp, h, omaZeroWeights s h, ih, hp', mul_div_cancel_left₀]

lemma omaConversionStep (t s : Counts) (h : totalWeight s ≠ 0) :
    conversionProbability t s =
      (∑ r : Fin 6, (weight s r : ℚ) * conversionProbability t (react s r)) /
        (totalWeight s : ℚ) := by
  have hs : objectCount s ≠ 0 := by
    intro h0
    have hb := omaWeightBound s
    rw [h0] at hb
    exact h (by simpa using hb)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs
  conv_lhs => unfold conversionProbability; rw [hk, conversionProbabilityAux, if_neg h]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : weight s r = 0
  · simp [hr]
  · have hlt := omaReactCount s r hr
    rw [if_neg hr, omaAuxStable t _ (by omega)]

lemma omaAffine {u v : ℕ → ℝ} {a L : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hv : Tendsto v atTop (nhds ((1 - a) * L)))
    (hrec : ∀ n, u (n + 1) = a * u n + v n) : Tendsto u atTop (nhds L) := by
  simp only [Metric.tendsto_atTop, Real.dist_eq] at hv ⊢
  intro ε he
  obtain ⟨N, hN⟩ := hv ((1 - a) * (ε / 2)) (by positivity)
  have hbound (k : ℕ) : |u (N + k) - L| ≤ a ^ k * |u N - L| + ε / 2 := by
    induction k with
    | zero => simp; positivity
    | succ k ih =>
      rw [Nat.add_succ, hrec, pow_succ]
      have heq : a * u (N + k) + v (N + k) - L =
          a * (u (N + k) - L) + (v (N + k) - (1 - a) * L) := by ring
      rw [heq]
      calc
        _ ≤ |a * (u (N + k) - L)| + |v (N + k) - (1 - a) * L| := abs_add_le _ _
        _ ≤ a * (a ^ k * |u N - L| + ε / 2) + (1 - a) * (ε / 2) := by
          rw [abs_mul, abs_of_nonneg ha]
          exact add_le_add (mul_le_mul_of_nonneg_left ih ha) (hN _ (by omega)).le
        _ = _ := by ring
  have hg : Tendsto (fun k : ℕ => a ^ k * |u N - L|) atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one ha ha').mul_const |u N - L|
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hg (ε / 2) (by positivity)
  refine ⟨N + K, fun n hn => ?_⟩
  have hb := hbound (n - N)
  have heq : N + (n - N) = n := by omega
  rw [heq] at hb
  have hlt := hK (n - N) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  linarith

lemma omaLimit (t : Counts) (k : ℕ) (s : Counts) (hk : objectCount s = k) :
    Tendsto (fun m : ℕ => (drawProbability t m s : ℝ)) atTop
      (nhds (conversionProbability t s : ℝ)) := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    by_cases hz : totalWeight s = 0
    · have he : conversionProbability t s = targetIndicator t s := by
        unfold conversionProbability
        cases objectCount s <;> simp [conversionProbabilityAux, hz]
      simpa only [omaDrawTerminal t s hz, he] using
        (tendsto_const_nhds (x := (targetIndicator t s : ℝ)) :
          Tendsto (fun _ : ℕ => (targetIndicator t s : ℝ)) atTop _)
    · let P := (objectCount s).choose 2
      let W := totalWeight s
      have hWP : W ≤ P := omaWeightBound s
      have hW : 0 < W := Nat.pos_of_ne_zero hz
      have hP : 0 < P := hW.trans_le hWP
      have hPr : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
      have hWr : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
      let a : ℝ := ((P - W : ℕ) : ℝ) / (P : ℝ)
      let u (m : ℕ) := (drawProbability t m s : ℝ)
      let f (m : ℕ) := ∑ r : Fin 6, (weight s r : ℝ) * (drawProbability t m (react s r) : ℝ)
      let v (m : ℕ) := f m / (P : ℝ)
      let S : ℝ := ∑ r : Fin 6, (weight s r : ℝ) * (conversionProbability t (react s r) : ℝ)
      have ha : a = ((P : ℝ) - (W : ℝ)) / (P : ℝ) := by
        dsimp only [a]
        rw [Nat.cast_sub hWP]
      have hlimSum : Tendsto f atTop (nhds S) := by
        apply tendsto_finsetSum
        intro r _
        by_cases hr : weight s r = 0
        · simp [hr]
        · have hlt := omaReactCount s r hr
          exact tendsto_const_nhds.mul
            (ih (objectCount (react s r)) (hlt.trans_eq hk) (react s r) rfl)
      have hlim : Tendsto v atTop (nhds (S / (P : ℝ))) := hlimSum.div_const _
      have hfix : (conversionProbability t s : ℝ) = S / (W : ℝ) := by
        rw [omaConversionStep t s hz]
        dsimp only [S, W]
        push_cast
        rfl
      have heq : S / (P : ℝ) = (1 - a) * (conversionProbability t s : ℝ) := by
        rw [ha, hfix]
        field_simp <;> ring
      rw [heq] at hlim
      change Tendsto u atTop _
      apply omaAffine (by dsimp only [a]; positivity)
        (by rw [ha, div_lt_iff₀ hPr]; linarith) hlim
      intro m
      dsimp only [u, a, v, f]
      have hp0 : (objectCount s).choose 2 ≠ 0 := hP.ne'
      rw [drawProbability, if_neg hp0]
      push_cast
      simp only [P, W]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_301340.main := by
  intro n
  exact omaLimit (target n) _ (initial n) rfl
