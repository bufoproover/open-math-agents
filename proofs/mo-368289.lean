import OMAStatements.S_mo_368289

open scoped BigOperators Topology
open Filter OMA.S_mo_368289

namespace OMACut

noncomputable def sq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2

noncomputable def q {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * x i * x j

lemma sq_cont {n : ℕ} : Continuous (sq (n := n)) := by
  unfold sq
  fun_prop

lemma q_cont {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Continuous (q A) := by
  unfold q
  fun_prop

lemma q_mid {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x v : Fin n → ℝ) (t : ℝ) :
    q A (fun i => x i + t * v i) + q A (fun i => x i - t * v i) =
      2 * q A x + (2 * t ^ 2) * q A v := by
  simp only [q, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma sq_mid {n : ℕ} (x v : Fin n → ℝ) (t : ℝ) :
    sq (fun i => x i + t * v i) + sq (fun i => x i - t * v i) =
      2 * sq x + (2 * t ^ 2) * sq v := by
  simp only [sq, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma sq_inner {n : ℕ} (x : Fin n → ℝ) : normalizedInner x x = sq x / (n : ℝ) := by
  simp [normalizedInner, sq, dotProduct, pow_two]

lemma q_inner {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    normalizedInner x (A.mulVec x) = q A x / (n : ℝ) := by
  simp [normalizedInner, q, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_left_comm]

set_option maxHeartbeats 500000 in
lemma trim {n : ℕ} (hn : 0 < (n : ℝ)) {K : ℝ} (hK : 0 < K)
    (H : (Fin n → ℝ) → ℝ) (hcont : Continuous H) (hzero : H 0 = 0)
    (hmid : ∀ (x v : Fin n → ℝ) (t : ℝ),
      H (fun i => x i + t * v i) + H (fun i => x i - t * v i) =
        2 * H x + (2 * t ^ 2) * H v)
    (hbd : ∀ x, sq x = (n : ℝ) → (∀ i, |x i| ≤ K) → H x ≤ 0) :
    ∃ Y : Finset (Fin n), (Y.card : ℝ) * K ^ 2 ≤ (n : ℝ) ∧
      ∀ v : Fin n → ℝ, (∀ i ∈ Y, v i = 0) → H v ≤ 0 := by
  classical
  let S : Set (Fin n → ℝ) := Set.Icc (fun _ => -K) (fun _ => K) ∩ (sq ⁻¹' Set.Iic (n : ℝ))
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_Iic.preimage sq_cont)
  have memS (x : Fin n → ℝ) : x ∈ S ↔ (∀ i, |x i| ≤ K) ∧ sq x ≤ (n : ℝ) := by
    change ((∀ i, -K ≤ x i) ∧ (∀ i, x i ≤ K)) ∧ sq x ≤ (n : ℝ) ↔ _
    simp only [abs_le, forall_and]
  have hz : (0 : Fin n → ℝ) ∈ S := by
    rw [memS]
    exact ⟨fun i => by simpa using hK.le, by simp [sq]⟩
  obtain ⟨z, hzS, hmax⟩ := hS.exists_isMaxOn ⟨0, hz⟩ hcont.continuousOn
  have hx : ∃ x ∈ S, sq x < (n : ℝ) ∧ IsMaxOn H S x := by
    by_cases h : 0 < H z
    · have hz' := (memS z).mp hzS
      refine ⟨z, hzS, lt_of_le_of_ne hz'.2 ?_, hmax⟩
      exact fun he => (not_le_of_gt h) (hbd z he hz'.1)
    · refine ⟨0, hz, by simpa [sq] using hn, ?_⟩
      intro y hy
      rw [hzero]
      exact (hmax hy).trans (le_of_not_gt h)
  obtain ⟨x, hxS, hxN, hxmax⟩ := hx
  let Y := Finset.univ.filter (fun i => |x i| = K)
  refine ⟨Y, ?_, ?_⟩
  · calc
      (Y.card : ℝ) * K ^ 2 = ∑ i ∈ Y, K ^ 2 := by simp
      _ = ∑ i ∈ Y, x i ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hxi : |x i| = K := (Finset.mem_filter.mp hi).2
        rw [← hxi, sq_abs]
      _ ≤ sq x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
        intro i _ _
        positivity)
      _ ≤ (n : ℝ) := hxN.le
  · intro v hv
    have localMem (w : Fin n → ℝ) (hw : ∀ i ∈ Y, w i = 0) :
        ∀ᶠ t : ℝ in 𝓝 0, (fun i => x i + t * w i) ∈ S := by
      have hc : Continuous (fun t : ℝ => fun i => x i + t * w i) := by
        fun_prop
      have hnorm : ∀ᶠ t : ℝ in 𝓝 0, sq (fun i => x i + t * w i) < (n : ℝ) := by
        apply ((sq_cont.comp hc).continuousAt.eventually_lt continuousAt_const)
        simpa using hxN
      have hcoord (i : Fin n) : ∀ᶠ t : ℝ in 𝓝 0, |x i + t * w i| ≤ K := by
        by_cases hi : i ∈ Y
        · exact Eventually.of_forall (fun t => by simpa [hw i hi] using (memS x).mp hxS |>.1 i)
        · have hi' : |x i| < K := lt_of_le_of_ne ((memS x).mp hxS |>.1 i) (by simpa [Y] using hi)
          have hci : Continuous (fun t : ℝ => |x i + t * w i|) := by fun_prop
          have he := hci.continuousAt (x := (0 : ℝ)) |>.eventually_lt (g := fun _ => K) continuousAt_const
            (by simpa using hi')
          exact he.mono (fun _ ht => ht.le)
      have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, |x i + t * w i| ≤ K := Filter.eventually_all.mpr hcoord
      filter_upwards [hnorm, hall] with t ht h'
      exact (memS _).mpr ⟨h', ht.le⟩
    have hp := localMem v hv
    have hm := localMem (fun i => -v i) (fun i hi => by simp [hv i hi])
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hp.and hm)
    have he : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    obtain ⟨hp', hm'⟩ := hball (ε / 2) he
    have hplus : H (fun i => x i + (ε / 2) * v i) ≤ H x := hxmax hp'
    have hneg : H (fun i => x i + (ε / 2) * -v i) ≤ H x := hxmax hm'
    have hminus : H (fun i => x i - (ε / 2) * v i) ≤ H x := by
      simpa only [mul_neg, ← sub_eq_add_neg] using hneg
    have hsum := hmid x v (ε / 2)
    have hmul : (2 * (ε / 2) ^ 2) * H v ≤ 0 := by linarith only [hplus, hminus, hsum]
    exact nonpos_of_mul_nonpos_right hmul (by positivity)

lemma l2_eq {n : ℕ} (hn : 0 < (n : ℝ)) (x : Fin n → ℝ) :
    normalizedL2 x = 1 ↔ sq x = (n : ℝ) := by
  rw [normalizedL2, sq_inner]
  constructor
  · intro h
    have hpos : 0 ≤ sq x / (n : ℝ) := by unfold sq; positivity
    have he := Real.sq_sqrt hpos
    rw [h, one_pow] at he
    simpa using (div_eq_iff hn.ne').mp he.symm
  · intro h
    rw [h, div_self hn.ne', Real.sqrt_one]

end OMACut

open OMACut

set_option maxHeartbeats 500000 in
theorem OMA.solution : type_of% @OMA.S_mo_368289.main := by
  classical
  refine ⟨2, by norm_num, ?_⟩
  intro n hn K α hK hα A _ _ hA
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have cut (s : ℝ) (hs : |s| = 1) :
      ∃ Y : Finset (Fin n), (Y.card : ℝ) * K ^ 2 ≤ (n : ℝ) ∧
        ∀ v : Fin n → ℝ, (∀ i ∈ Y, v i = 0) → s * q A v ≤ α * OMACut.sq v := by
    let H (x : Fin n → ℝ) := s * q A x - α * OMACut.sq x
    have hc : Continuous H := (continuous_const.mul (q_cont A)).sub (continuous_const.mul sq_cont)
    have hz : H 0 = 0 := by simp [H, q, OMACut.sq]
    have hm (x v : Fin n → ℝ) (t : ℝ) :
        H (fun i => x i + t * v i) + H (fun i => x i - t * v i) =
          2 * H x + (2 * t ^ 2) * H v := by
      dsimp only [H]
      linear_combination s * q_mid A x v t - α * sq_mid x v t
    have hb (x : Fin n → ℝ) (hx : OMACut.sq x = (n : ℝ)) (hkx : ∀ i, |x i| ≤ K) : H x ≤ 0 := by
      have hh := hA x ((l2_eq hn' x).2 hx) hkx
      rw [q_inner, abs_div, abs_of_pos hn'] at hh
      have hq := (div_le_iff₀ hn').mp hh
      apply sub_nonpos.mpr
      calc
        s * q A x ≤ |s * q A x| := le_abs_self _
        _ = |q A x| := by rw [abs_mul, hs, one_mul]
        _ ≤ α * OMACut.sq x := by rw [hx]; exact hq
    obtain ⟨Y, hy, hv⟩ := trim hn' hK H hc hz hm hb
    exact ⟨Y, hy, fun v hv' => sub_nonpos.mp (hv v hv')⟩
  obtain ⟨P, hp, hP⟩ := cut 1 (by norm_num)
  obtain ⟨M, hm, hM⟩ := cut (-1) (by norm_num)
  refine ⟨P ∪ M, ?_, ?_⟩
  · apply (le_div_iff₀ hK).2
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hn').2
    by_cases h1 : 1 ≤ K
    · have hu : ((P ∪ M).card : ℝ) ≤ (P.card : ℝ) + (M.card : ℝ) := by
        exact_mod_cast Finset.card_union_le P M
      calc
        _ ≤ ((P ∪ M).card : ℝ) * K ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          nlinarith
        _ ≤ ((P.card : ℝ) + (M.card : ℝ)) * K ^ 2 := mul_le_mul_of_nonneg_right hu (sq_nonneg K)
        _ ≤ _ := by rw [add_mul]; linarith
    · have hu : ((P ∪ M).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by simpa using Finset.card_le_univ (P ∪ M) : (P ∪ M).card ≤ n)
      calc
        _ ≤ (n : ℝ) * K := mul_le_mul_of_nonneg_right hu hK.le
        _ ≤ (n : ℝ) * 2 := mul_le_mul_of_nonneg_left (by linarith [lt_of_not_ge h1]) hn'.le
        _ = _ := mul_comm _ _
  · intro f hf
    let g := Set.indicator ((↑(P ∪ M) : Set (Fin n))ᶜ) f
    change |normalizedInner g (A.mulVec g)| ≤ 10 * α
    have hg (i : Fin n) (hi : i ∈ P ∪ M) : g i = 0 := by
      apply Set.indicator_of_notMem
      exact fun hh => hh hi
    have hp' := hP g (fun i hi => hg i (Finset.mem_union_left _ hi))
    have hm' := hM g (fun i hi => hg i (Finset.mem_union_right _ hi))
    have hq : |q A g| ≤ α * OMACut.sq g := by
      rw [abs_le]
      constructor <;> linarith
    have hsq : OMACut.sq g ≤ (n : ℝ) := by
      rw [← (l2_eq hn' f).mp hf]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ P ∪ M
      · rw [hg i hi]
        simpa using sq_nonneg (f i)
      · have hgi : g i = f i := by
          apply Set.indicator_of_mem
          exact hi
        rw [hgi]
    rw [q_inner, abs_div, abs_of_pos hn']
    apply (div_le_iff₀ hn').2
    calc
      |q A g| ≤ α * OMACut.sq g := hq
      _ ≤ α * (n : ℝ) := mul_le_mul_of_nonneg_left hsq hα
      _ ≤ (10 * α) * (n : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hn'.le
