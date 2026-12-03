import OMAStatements.S_mo_418768

open MeasureTheory Metric Set
open scoped ENNReal NNReal BigOperators

namespace OMA.S_mo_418768

abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)
abbrev Idx (N m : ℕ) := Fin N → Fin m

theorem radial {N : ℕ} {p R : ℝ} (hN : 0 < N) (hp : -(N : ℝ) < p) (hR : 0 < R) :
    (∫⁻ x : E N in ball 0 R, ENNReal.ofReal (‖x‖ ^ p)) < ⊤ := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have he : IntegrableOn (fun x : E N => ‖x‖ ^ p) (ball 0 R) := by
    refine (integrableOn_fun_norm_addHaar (volume : Measure (E N)) (f := fun y : ℝ => y ^ p)).2 ?_
    have hdim : Module.finrank ℝ (E N) = N := by simp [E]
    rw [hdim]
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      simpa using (Nat.cast_sub (R := ℝ) (show 1 ≤ N by omega))
    have hq : -1 < ((N - 1 : ℕ) : ℝ) + p := by rw [hcast]; linarith
    refine ((intervalIntegral.integrableOn_Ioo_rpow_iff hR).2 hq).congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with y hy
    rw [smul_eq_mul, ← Real.rpow_natCast, Real.rpow_add hy.1]
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) he.hasFiniteIntegral
  rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]

theorem sob_lip {N : ℕ} {c : E N} {r s : ℝ} (hN : 0 < N) (hr : 0 < r) (hs : s < 1)
    {u : E N → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) :
    MemFractionalSobolevOne (ball c r) s u := by
  refine ⟨(hu.continuous.continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set ball_subset_closedBall, ?_⟩
  let F : E N × E N → ℝ≥0∞ := fun z => ENNReal.ofReal (|u z.1 - u z.2| / dist z.1 z.2 ^ ((N : ℝ) + s))
  have hum := hu.continuous.measurable
  have hF : Measurable F := by unfold F; fun_prop
  let Q : E N → ℝ≥0∞ := fun x => ENNReal.ofReal (‖x‖ ^ (1 - ((N : ℝ) + s)))
  have hQ : Measurable Q := by unfold Q; fun_prop
  let C := ∫⁻ x in ball 0 (2 * r), Q x ∂volume
  have hC : C < ⊤ := radial hN (by linarith) (by positivity)
  change (∫⁻ z, F z ∂((volume.restrict (ball c r)).prod (volume.restrict (ball c r)))) < ⊤
  rw [lintegral_prod _ hF.aemeasurable]
  calc
    _ ≤ ∫⁻ x in ball c r, (K : ℝ≥0∞) * C ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_ball : MeasurableSet (ball c r))] with x hx
      have hm : MeasurePreserving (fun y : E N => y - x) volume volume := by
        simpa [sub_eq_add_neg] using (measurePreserving_add_right (volume : Measure (E N)) (-x))
      have hpre : (fun y : E N => y - x) ⁻¹' ball 0 (2*r) = ball x (2*r) := by
        ext y; simp [dist_eq_norm]
      have hsub : ball c r ⊆ ball x (2*r) := by
        intro y hy
        have h := dist_triangle y c x
        rw [dist_comm c x] at h
        rw [mem_ball] at hx hy ⊢
        linarith
      calc
        _ ≤ ∫⁻ y in ball c r, (K : ℝ≥0∞) * Q (y - x) ∂volume := by
          apply lintegral_mono
          intro y
          by_cases hxy : x = y
          · subst y; simp [F]
          have hd := dist_pos.mpr hxy
          have hh := hu.dist_le_mul x y
          rw [Real.dist_eq] at hh
          change ENNReal.ofReal (|u x - u y| / dist x y ^ ((N : ℝ) + s)) ≤ _
          have heq : dist x y / dist x y ^ ((N : ℝ) + s) = dist x y ^ (1 - ((N : ℝ) + s)) := by
            simpa using (Real.rpow_sub hd 1 ((N : ℝ) + s)).symm
          calc
            _ ≤ ENNReal.ofReal ((K : ℝ) * dist x y / dist x y ^ ((N : ℝ) + s)) :=
              ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hh (Real.rpow_nonneg hd.le _))
            _ = _ := by
              rw [mul_div_assoc, heq, ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]
              rw [show dist x y = ‖y - x‖ by rw [dist_comm, dist_eq_norm]]
        _ ≤ ∫⁻ y in ball x (2*r), (K : ℝ≥0∞) * Q (y - x) ∂volume := lintegral_mono_set hsub
        _ = _ := by
          rw [← hpre]
          calc
            _ = ∫⁻ y in ball 0 (2*r), (K : ℝ≥0∞) * Q y ∂volume :=
              hm.setLIntegral_comp_preimage measurableSet_ball (f := fun y => (K : ℝ≥0∞) * Q y) (measurable_const.mul hQ)
            _ = _ := lintegral_const_mul _ hQ
    _ < ⊤ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hC) measure_ball_lt_top

def gridDigit {N m : ℕ} (j₀ : Fin N) (b : Bool) (i : Idx N m) (j : Fin N) : ℕ :=
  2 * (i j).val + if j = j₀ ∧ b = true then 1 else 0

noncomputable def gridCenter {N m : ℕ} (c : E N) (t : ℝ) (j₀ : Fin N) (b : Bool) (i : Idx N m) : E N :=
  c + WithLp.toLp 2 (fun j => 4 * t * (gridDigit j₀ b i j : ℝ))

theorem grid_geom {N m : ℕ} (c : E N) {t r : ℝ} (ht : 0 < t) (j₀ : Fin N)
    (hr : (8 * (m : ℝ) * N + 1) * t < r) :
    (∀ (b : Bool) (i : Idx N m), ball (gridCenter c t j₀ b i) t ⊆ ball c r) ∧
    (∀ (b b' : Bool) (i i' : Idx N m), b ≠ b' ∨ i ≠ i' → 4*t ≤ dist (gridCenter c t j₀ b i) (gridCenter c t j₀ b' i')) ∧
    (∀ i : Idx N m, dist (gridCenter c t j₀ false i) (gridCenter c t j₀ true i) ≤ 4*t) := by
  classical
  have hcoord (b : Bool) (i : Idx N m) (j : Fin N) :
      (gridCenter c t j₀ b i).ofLp j = c.ofLp j + 4 * t * (gridDigit j₀ b i j : ℝ) := by rfl
  constructor
  · intro b i x hx
    have hsum : gridCenter c t j₀ b i - c = ∑ j : Fin N, (PiLp.single 2 j (4 * t * (gridDigit j₀ b i j : ℝ)) : E N) := by
      ext j
      simp [gridCenter]
    have hdc : dist (gridCenter c t j₀ b i) c ≤ (8 * (m : ℝ) * N) * t := by
      rw [dist_eq_norm, hsum]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ j : Fin N, (8 * (m : ℝ) * t) := by
          apply Finset.sum_le_sum
          intro j _
          simp only [PiLp.norm_single, Real.norm_eq_abs]
          rw [abs_of_nonneg (by positivity)]
          have h : gridDigit j₀ b i j ≤ 2 * m := by
            unfold gridDigit
            split <;> have := (i j).isLt <;> omega
          have h' : (gridDigit j₀ b i j : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h
          nlinarith
        _ = _ := by simp; ring
    rw [mem_ball] at hx ⊢
    linarith [dist_triangle x (gridCenter c t j₀ b i) c]
  constructor
  · intro b b' i i' hh
    have hj : ∃ j, gridDigit j₀ b i j ≠ gridDigit j₀ b' i' j := by
      by_contra! he
      have hi : i = i' := by
        funext j
        specialize he j
        unfold gridDigit at he
        apply Fin.ext
        split at he <;> split at he <;> omega
      subst i'
      have hb : b = b' := by
        specialize he j₀
        cases b <;> cases b' <;> simp [gridDigit] at he ⊢
      exact hh.elim (fun h => h hb) (fun h => h rfl)
    obtain ⟨j,hj⟩ := hj
    have hj' : 1 ≤ |(gridDigit j₀ b i j : ℝ) - (gridDigit j₀ b' i' j : ℝ)| := by
      rcases lt_or_gt_of_ne hj with h | h
      · have he : (gridDigit j₀ b i j : ℝ) + 1 ≤ (gridDigit j₀ b' i' j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
        have hh' : (gridDigit j₀ b i j : ℝ) - (gridDigit j₀ b' i' j : ℝ) ≤ 0 := by linarith
        rw [abs_of_nonpos hh']; linarith
      · have he : (gridDigit j₀ b' i' j : ℝ) + 1 ≤ (gridDigit j₀ b i j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
        have hh' : 0 ≤ (gridDigit j₀ b i j : ℝ) - (gridDigit j₀ b' i' j : ℝ) := by linarith
        rw [abs_of_nonneg hh']; linarith
    have h := PiLp.dist_apply_le (gridCenter c t j₀ b i) (gridCenter c t j₀ b' i') j
    change dist ((gridCenter c t j₀ b i).ofLp j) ((gridCenter c t j₀ b' i').ofLp j) ≤ _ at h
    rw [Real.dist_eq, hcoord, hcoord, show ∀ (a b c : ℝ), (c + 4*t*a) - (c + 4*t*b) = (4*t)*(a-b) by intros; ring,
      abs_mul, abs_of_pos (show 0 < 4*t by positivity)] at h
    exact (by simpa using (mul_le_mul_of_nonneg_left hj' (show 0 ≤ 4*t by positivity)) : 4*t ≤ _).trans h
  · intro i
    have he : gridCenter c t j₀ true i - gridCenter c t j₀ false i = (PiLp.single 2 j₀ (4*t) : E N) := by
      ext j
      by_cases h : j = j₀
      · subst j; simp [gridCenter, gridDigit]; ring
      · simp [gridCenter, gridDigit, h]
    rw [dist_comm, dist_eq_norm, he, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem dist_lt_iff_union {N : ℕ} {ι : Type} [Nonempty ι] (f : ι → E N) (x : E N) (t : ℝ) :
    infDist x (range f) < t ↔ x ∈ ⋃ i, ball (f i) t := by
  rw [infDist_lt_iff (range_nonempty f)]
  simp

theorem level_witness {N : ℕ} {ι : Type} [Nonempty ι] (a d : ι → E N) {t k l : ℝ}
    (ht : 0 < t) (hkl : k < l) (hsep : ∀ i j, 4*t ≤ dist (a i) (d j)) :
    ∃ (u : E N → ℝ) (K : ℝ≥0), LipschitzWith K u ∧
      {x | u x < k} = ⋃ i, ball (a i) t ∧ {x | l < u x} = ⋃ i, ball (d i) t := by
  let P := fun x : E N => max 0 (2*t - infDist x (range a))
  let Q := fun x : E N => max 0 (2*t - infDist x (range d))
  let C : ℝ≥0 := ⟨(l-k)/(2*t), by positivity⟩
  let u := fun x => (k+l)/2 + (C : ℝ) * (Q x - P x)
  have hv (f : ι → E N) : LipschitzWith 1 (fun x => max 0 (2*t - infDist x (range f))) := by
    simpa using (LipschitzWith.max (LipschitzWith.const (0 : ℝ)) ((LipschitzWith.const (2*t)).sub (lipschitz_infDist_pt (range f))))
  have hu : LipschitzWith (C * (1+1)) u := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := ((hv d).sub (hv a)).dist_le_mul x y
    rw [Real.dist_eq] at h ⊢
    change |Q x - P x - (Q y - P y)| ≤ _ at h
    change |(k+l)/2 + (C : ℝ) * (Q x - P x) - ((k+l)/2 + (C : ℝ) * (Q y - P y))| ≤ _
    rw [show ∀ (a b e : ℝ), e + (C : ℝ)*a - (e + (C : ℝ)*b) = (C : ℝ)*(a-b) by intros; ring, abs_mul, abs_of_nonneg C.coe_nonneg]
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h C.coe_nonneg
  refine ⟨u, _, hu, ?_⟩
  have hPQ (x : E N) : (t < P x ↔ x ∈ ⋃ i, ball (a i) t) ∧ (t < Q x ↔ x ∈ ⋃ i, ball (d i) t) := by
    constructor <;> rw [← dist_lt_iff_union] <;> change t < max 0 (2*t - _) ↔ _ < t <;>
      rw [lt_max_iff, or_iff_right ht.not_gt] <;> constructor <;> intro h <;> linarith
  have hPQzero (x : E N) : (t < P x → Q x = 0) ∧ (t < Q x → P x = 0) := by
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp ((hPQ x).1.mp h)
      have hd : 2*t ≤ infDist x (range d) := by
        apply (le_infDist (range_nonempty d)).2
        rintro _ ⟨j, rfl⟩
        have he := dist_triangle (a i) x (d j)
        rw [dist_comm (a i) x] at he
        rw [mem_ball] at hi
        linarith [hsep i j]
      exact max_eq_left (by linarith)
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp ((hPQ x).2.mp h)
      have ha : 2*t ≤ infDist x (range a) := by
        apply (le_infDist (range_nonempty a)).2
        rintro _ ⟨i, rfl⟩
        have he := dist_triangle (a i) x (d j)
        rw [dist_comm (a i) x] at he
        rw [mem_ball] at hj
        linarith [hsep i j]
      exact max_eq_left (by linarith)
  have hc : 0 < (C : ℝ) := by change 0 < (l-k)/(2*t); positivity
  have hct : (C : ℝ)*t = (l-k)/2 := by change (l-k)/(2*t)*t = _; field_simp
  have hp (x) : 0 ≤ P x := le_max_left _ _
  have hq (x) : 0 ≤ Q x := le_max_left _ _
  constructor
  · ext x
    rw [← (hPQ x).1]
    change (k+l)/2 + (C : ℝ) * (Q x - P x) < k ↔ t < P x
    constructor
    · intro h
      have he : (C : ℝ) * (Q x - P x) < (C : ℝ) * (-t) := by rw [mul_neg,hct]; linarith
      have hh : Q x - P x < -t := by
        by_contra! hn
        exact (not_le_of_gt he) (mul_le_mul_of_nonneg_left hn hc.le)
      linarith [hq x]
    · intro h
      rw [(hPQzero x).1 h]
      have he := mul_lt_mul_of_pos_left (show 0 - P x < -t by linarith) hc
      rw [mul_neg,hct] at he
      linarith
  · ext x
    rw [← (hPQ x).2]
    change l < (k+l)/2 + (C : ℝ) * (Q x - P x) ↔ t < Q x
    constructor
    · intro h
      have he : (C : ℝ)*t < (C : ℝ) * (Q x - P x) := by rw [hct]; linarith
      have hh : t < Q x - P x := by
        by_contra! hn
        exact (not_le_of_gt he) (mul_le_mul_of_nonneg_left hn hc.le)
      linarith [hp x]
    · intro h
      rw [(hPQzero x).2 h]
      have he := mul_lt_mul_of_pos_left (show t < Q x - 0 by linarith) hc
      rw [hct] at he
      linarith

theorem ball_scale {N : ℕ} (x : E N) (t : ℝ) (ht : 0 < t) :
    volume (ball x t) = ENNReal.ofReal t ^ N * volume (ball (0 : E N) 1) := by
  simpa [ENNReal.ofReal_pow ht.le] using (Measure.addHaar_ball_of_pos (volume : Measure (E N)) x ht)

theorem level_vol {N m : ℕ} (a : Idx N m → E N) {t w : ℝ} (ht : 0 < t)
    (hw : (m : ℝ)*t = w) (ha : Pairwise (fun i j => Disjoint (ball (a i) t) (ball (a j) t))) :
    volume (⋃ i, ball (a i) t) = ENNReal.ofReal w ^ N * volume (ball (0 : E N) 1) := by
  rw [measure_iUnion ha (fun _ => measurableSet_ball)]
  simp only [ball_scale _ _ ht, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  rw [← mul_assoc, ← mul_pow, ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hw]

theorem level_lower {N m : ℕ} (a d : Idx N m → E N) {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (ha : Pairwise (fun i j => Disjoint (ball (a i) t) (ball (a j) t)))
    (hsep : ∀ i, 4*t ≤ dist (a i) (d i)) (hpair : ∀ i, dist (a i) (d i) ≤ 4*t) :
    ENNReal.ofReal (1 / (6*t) ^ ((N : ℝ)+s)) * ((m : ℝ≥0∞) ^ N *
      (ENNReal.ofReal t ^ N * volume (ball (0 : E N) 1)) ^ 2) ≤
      levelInteraction s (⋃ i, ball (a i) t) (⋃ i, ball (d i) t) := by
  let R := fun i => ball (a i) t ×ˢ ball (d i) t
  let μ := (volume : Measure (E N)).prod (volume : Measure (E N))
  let K := ENNReal.ofReal (1 / (6*t) ^ ((N : ℝ)+s))
  let F : E N × E N → ℝ≥0∞ := fun z => ENNReal.ofReal (1 / dist z.2 z.1 ^ ((N : ℝ)+s))
  have hm (i) : MeasurableSet (R i) := measurableSet_ball.prod measurableSet_ball
  have hr : Pairwise (fun i j => Disjoint (R i) (R j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p pi pj
    exact Set.disjoint_left.mp (ha hij) pi.1 pj.1
  have hvol : μ (⋃ i, R i) = (m : ℝ≥0∞)^N * (ENNReal.ofReal t ^ N * volume (ball (0 : E N) 1))^2 := by
    rw [measure_iUnion hr hm]
    simp [μ, R, Measure.prod_prod, ball_scale _ _ ht, pow_two, tsum_fintype, nsmul_eq_mul]
  change K * _ ≤ ∫⁻ z, F z ∂((volume.restrict _).prod (volume.restrict _))
  rw [Measure.prod_restrict, ← hvol, ← Measure.restrict_apply_univ, ← lintegral_const]
  refine (lintegral_mono_ae ?_).trans (lintegral_mono_set ?_)
  · filter_upwards [ae_restrict_mem (μ := μ) (MeasurableSet.iUnion hm)] with p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have h₁ : dist p.1 (a i) < t := hi.1
    have h₂ : dist (d i) p.2 < t := by rw [dist_comm]; exact hi.2
    have hu : dist p.2 p.1 ≤ 6*t := by
      rw [dist_comm]
      linarith [dist_triangle p.1 (a i) p.2, dist_triangle (a i) (d i) p.2, hpair i]
    have hl : 0 < dist p.2 p.1 := by
      linarith [dist_triangle (a i) p.1 (d i), dist_triangle p.1 p.2 (d i),
        dist_comm (a i) p.1, dist_comm p.1 p.2, dist_comm p.2 (d i), hsep i]
    exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hl _) (Real.rpow_le_rpow hl.le hu (by positivity)))
  · intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    exact ⟨mem_iUnion.mpr ⟨i,hi.1⟩, mem_iUnion.mpr ⟨i,hi.2⟩⟩

theorem growth_eq (N : ℕ) {t w q V s : ℝ} (ht : 0 < t) (hq : 0 < q)
    (hqt : q*t = w) (hV : 0 ≤ V) :
    ENNReal.ofReal (1/(6*t)^((N : ℝ)+s)) * (ENNReal.ofReal q ^ N * (ENNReal.ofReal t ^ N * ENNReal.ofReal V)^2) =
      ENNReal.ofReal (((w^N*V)^2/(6*w)^((N : ℝ)+s)) * q^s) := by
  rw [← ENNReal.ofReal_pow hq.le, ← ENNReal.ofReal_pow ht.le, ← ENNReal.ofReal_mul (pow_nonneg ht.le _),
    ← ENNReal.ofReal_pow (mul_nonneg (pow_nonneg ht.le _) hV), ← ENNReal.ofReal_mul (pow_nonneg hq.le _),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(6*t)^((N : ℝ)+s))]
  congr 1
  have h1 : 6*w = (6*t)*q := by rw [← hqt]; ring
  rw [h1, Real.mul_rpow (by positivity : 0 ≤ 6*t) hq.le,
    Real.rpow_add hq, Real.rpow_natCast, ← hqt, mul_pow]
  have h2 := Real.rpow_pos_of_pos (show 0 < 6*t by positivity) ((N : ℝ)+s)
  have h3 := Real.rpow_pos_of_pos hq s
  field_simp
  ring

theorem growth_m (M : ℝ≥0∞) (hM : M < ⊤) {C s : ℝ} (hC : 0 < C) (hs : 0 < s) :
    ∃ m : ℕ, 0 < m ∧ M < ENNReal.ofReal (C * (m : ℝ)^s) := by
  let L := (M.toReal + 1) / C
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (L ^ s⁻¹)
  have hm0 : 0 < m := by exact_mod_cast ((Real.rpow_pos_of_pos hL _).trans hm)
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hL.le _) hm hs
  rw [← Real.rpow_mul hL.le, inv_mul_cancel₀ hs.ne', Real.rpow_one] at hpow
  have hmul : M.toReal + 1 < C * (m : ℝ)^s := by
    have h := (div_lt_iff₀ hC).mp hpow
    rwa [mul_comm] at h
  refine ⟨m, hm0, ?_⟩
  rw [← ENNReal.ofReal_toReal hM.ne]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)

end OMA.S_mo_418768

open OMA.S_mo_418768

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_418768.main := by
  intro N c r s k l hN hr hs hs1 hkl
  let w : ℝ := r / (16 * ((N : ℝ) + 1))
  have hw : 0 < w := by dsimp [w]; positivity
  let v := volume (ball (0 : E N) 1)
  let V := v.toReal
  have hv : ENNReal.ofReal V = volume (ball (0 : E N) 1) := ENNReal.ofReal_toReal measure_ball_lt_top.ne
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume (0 : E N) zero_lt_one).ne' measure_ball_lt_top.ne
  let C := (w ^ N * V) ^ 2 / (6*w)^((N : ℝ)+s)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨ENNReal.ofReal w ^ N * v, ENNReal.ofReal w ^ N * v, ?_⟩
  intro M hM
  obtain ⟨m, hm, hM'⟩ := growth_m M hM hC hs
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let t := w / (m : ℝ)
  have hq : 0 < (m : ℝ) := by exact_mod_cast hm
  have ht : 0 < t := div_pos hw hq
  have hqt : (m : ℝ)*t = w := by dsimp [t]; field_simp
  have htm : t ≤ w := by
    have h : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    simpa [hqt] using mul_le_mul_of_nonneg_right h ht.le
  have hmargin : (8 * (m : ℝ) * N + 1) * t < r := by
    have he : (8 * (m : ℝ) * N + 1) * t = 8*(N : ℝ)*w + t := by rw [← hqt]; ring
    have he' : 16*((N : ℝ)+1)*w = r := by dsimp [w]; field_simp
    rw [he, ← he']
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hw.le]
  let j₀ : Fin N := ⟨0,hN⟩
  obtain ⟨hsub,hsep,hpair⟩ := grid_geom c ht j₀ hmargin
  let a := gridCenter (m := m) c t j₀ false
  let d := gridCenter (m := m) c t j₀ true
  have had (i j) : 4*t ≤ dist (a i) (d j) := hsep false true i j (Or.inl (by decide))
  have hdis (b : Bool) : Pairwise (fun i j : Idx N m => Disjoint (ball (gridCenter c t j₀ b i) t) (ball (gridCenter c t j₀ b j) t)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    rw [mem_ball] at hx hy
    have he := dist_triangle (gridCenter c t j₀ b i) x (gridCenter c t j₀ b j)
    rw [dist_comm (gridCenter c t j₀ b i) x] at he
    linarith [hsep b b i j (Or.inr hij)]
  obtain ⟨u,K,hu,hA,hD⟩ := level_witness a d ht hkl had
  have hA' : {x ∈ ball c r | u x < k} = ⋃ i, ball (a i) t := by
    change ball c r ∩ {x | u x < k} = _
    rw [hA, inter_eq_right.mpr]
    exact iUnion_subset (hsub false)
  have hD' : {x ∈ ball c r | u x > l} = ⋃ i, ball (d i) t := by
    change ball c r ∩ {x | l < u x} = _
    rw [hD, inter_eq_right.mpr]
    exact iUnion_subset (hsub true)
  refine ⟨u, sob_lip hN hr hs1 hu, ?_, ?_, ?_⟩
  · rw [hA', level_vol a ht hqt (hdis false)]
  · rw [hD', level_vol d ht hqt (hdis true)]
  · rw [hA',hD']
    have hlow := level_lower a d ht hs (hdis false) (fun i => had i i) hpair
    rw [← hv, ← ENNReal.ofReal_natCast m, growth_eq N ht hq hqt hV.le] at hlow
    exact hM'.trans_le hlow
