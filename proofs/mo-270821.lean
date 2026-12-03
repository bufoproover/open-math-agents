import OMAStatements.S_mo_270821

open Polynomial

namespace OMA.DiskImage

variable {K : Type*} [NormedField K]

abbrev gnorm (r : ℝ) (p : Polynomial K) : ℝ :=
  p.gaussNorm (NormedField.toAbsoluteValue K) r

lemma gnorm_C (r : ℝ) (z : K) : gnorm r (C z) = ‖z‖ :=
  Polynomial.gaussNorm_C (NormedField.toAbsoluteValue K) r z

lemma gnorm_coeff (r : ℝ) (hr : 0 ≤ r) (p : Polynomial K) (i : ℕ) :
    ‖p.coeff i‖ * r ^ i ≤ gnorm r p :=
  Polynomial.le_gaussNorm (NormedField.toAbsoluteValue K) p hr i

lemma gnorm_linear (r : ℝ) (hr : 0 < r) (z : K) :
    gnorm r (X - C z) = max r ‖z‖ := by
  obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm (NormedField.toAbsoluteValue K) r (X - C z)
  change gnorm r (X - C z) = ‖(X - C z).coeff i‖ * r ^ i at hi
  apply le_antisymm
  · rw [hi]
    rcases i with _ | _ | i <;> simp [coeff_sub, coeff_X, coeff_C, hr.le, norm_nonneg]
  · have h₁ : (X - C z).coeff 1 = 1 := by simp [coeff_sub, coeff_X, coeff_C]
    have h₀ : (X - C z).coeff 0 = -z := by simp [coeff_sub, coeff_X, coeff_C]
    apply max_le
    · have h := gnorm_coeff r hr.le (X - C z) 1
      rwa [h₁, norm_one, pow_one, one_mul] at h
    · have h := gnorm_coeff r hr.le (X - C z) 0
      rwa [h₀, norm_neg, pow_zero, mul_one] at h

lemma mul_lt_cancel (a : ℝ) (ha : 0 < a) (x y : ℝ) : a * x < a * y ↔ x < y :=
  ⟨fun h => lt_of_not_ge (fun hn => (not_lt_of_ge (mul_le_mul_of_nonneg_left hn ha.le)) h),
    fun h => mul_lt_mul_of_pos_left h ha⟩

lemma prod_compare (u v : K → ℝ) (s : Multiset K)
    (h : ∀ z ∈ s, 0 ≤ u z ∧ u z ≤ v z ∧ 0 < v z) :
    0 ≤ (s.map u).prod ∧ 0 < (s.map v).prod ∧
    (s.map u).prod ≤ (s.map v).prod ∧
    ((s.map u).prod < (s.map v).prod ↔ ∃ z ∈ s, u z < v z) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    obtain ⟨h₀, h₁, h₂⟩ := h z (by simp)
    obtain ⟨i₀, i₁, i₂, i₃⟩ := ih (fun t ht => h t (Multiset.mem_cons_of_mem ht))
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.mem_cons]
    refine ⟨mul_nonneg h₀ i₀, mul_pos h₂ i₁, mul_le_mul h₁ i₂ i₀ h₂.le, ?_⟩
    constructor
    · intro hlt
      by_cases ht : u z < v z
      · exact ⟨z, Or.inl rfl, ht⟩
      · have he := le_antisymm h₁ (le_of_not_gt ht)
        rw [he, mul_lt_cancel _ h₂] at hlt
        obtain ⟨t, ht, hlt⟩ := i₃.mp hlt
        exact ⟨t, Or.inr ht, hlt⟩
    · rintro ⟨t, rfl | ht, hlt⟩
      · exact (mul_le_mul_of_nonneg_left i₂ h₀).trans_lt (mul_lt_mul_of_pos_right hlt i₁)
      · exact (mul_le_mul_of_nonneg_right h₁ i₀).trans_lt
          (mul_lt_mul_of_pos_left (i₃.mpr ⟨t, ht, hlt⟩) h₂)

lemma radius_increase (r : ℝ) (s : Multiset K) (h : ∀ z ∈ s, r < ‖z‖) :
    ∃ t > r, ∀ z ∈ s, t ≤ ‖z‖ := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨r + 1, by linarith, by simp⟩
  | cons z s ih =>
    obtain ⟨t, ht, hts⟩ := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
    refine ⟨min t ‖z‖, lt_min ht (h z (by simp)), ?_⟩
    intro w hw
    rcases Multiset.mem_cons.mp hw with rfl | hw
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hts w hw)

lemma coeff_sub_const (p : Polynomial K) (y : K) {i : ℕ} (hi : i ≠ 0) :
    (p - C y).coeff i = p.coeff i := by simp [coeff_sub, coeff_C, hi]

lemma gnorm_max_pos (r : ℝ) (hr : 0 < r) (p : Polynomial K) (hp : p ≠ 0)
    (h₀ : p.coeff 0 = 0) : ∃ i : ℕ, i ≠ 0 ∧ 0 < ‖p.coeff i‖ ∧
      gnorm r p = ‖p.coeff i‖ * r ^ i := by
  have hp' : 0 < gnorm r p :=
    (mul_pos (norm_pos_iff.mpr (by simpa [coeff_natDegree] using leadingCoeff_ne_zero.mpr hp))
      (pow_pos hr p.natDegree)).trans_le (gnorm_coeff r hr.le p p.natDegree)
  obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm (NormedField.toAbsoluteValue K) r p
  change gnorm r p = ‖p.coeff i‖ * r ^ i at hi
  rw [hi] at hp'
  refine ⟨i, ?_, ?_, hi⟩
  · rintro rfl
    simp [h₀] at hp'
  · exact pos_of_mul_pos_left hp' (pow_nonneg hr.le i)

section

variable [IsUltrametricDist K]

lemma gnorm_mul (r : ℝ) (hr : 0 < r) (p q : Polynomial K) :
    gnorm r (p * q) = gnorm r p * gnorm r q :=
  Polynomial.gaussNorm_mul (v := NormedField.toAbsoluteValue K)
    IsUltrametricDist.norm_add_le_max hr p q

lemma gnorm_factors (r : ℝ) (hr : 0 < r) (s : Multiset K) :
    gnorm r (s.map fun z => X - C z).prod = (s.map fun z => max r ‖z‖).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    simpa only [map_one, norm_one] using gnorm_C (K := K) r 1
  | cons z s ih => simp only [Multiset.map_cons, Multiset.prod_cons, gnorm_mul r hr,
      gnorm_linear r hr, ih]

lemma norm_sub_bound (x z : K) (r : ℝ) (hx : ‖x‖ ≤ r) :
    ‖x - z‖ ≤ max r ‖z‖ ∧ (‖x - z‖ < max r ‖z‖ ↔ ‖x - z‖ < r) := by
  by_cases hz : ‖z‖ ≤ r
  · rw [max_eq_left hz]
    refine ⟨?_, Iff.rfl⟩
    simpa [sub_eq_add_neg] using (IsUltrametricDist.norm_add_le_max x (-z)).trans
      (max_le hx (by simpa using hz))
  · have hh : ‖x‖ < ‖z‖ := hx.trans_lt (lt_of_not_ge hz)
    have he := IsUltrametricDist.dist_eq_max_of_dist_ne_dist x 0 z (by
      simpa [dist_eq_norm] using hh.ne)
    have h : ‖x - z‖ = ‖z‖ := by simpa [dist_eq_norm, max_eq_right hh.le] using he
    rw [max_eq_right (lt_of_not_ge hz).le, h]
    simp [not_lt.mpr (lt_of_not_ge hz).le]

end

variable [IsAlgClosed K]

lemma eval_roots_norm (p : Polynomial K) (x : K) :
    ‖p.eval x‖ = ‖p.leadingCoeff‖ * (p.roots.map fun z => ‖x - z‖).prod := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots x, norm_mul]
  congr 1
  generalize p.roots = s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

variable [IsUltrametricDist K]

lemma gnorm_roots (r : ℝ) (hr : 0 < r) (p : Polynomial K) :
    gnorm r p = ‖p.leadingCoeff‖ * (p.roots.map fun z => max r ‖z‖).prod := by
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
  rw [gnorm_mul r hr, gnorm_factors r hr, gnorm_C]

lemma eval_disk_bound (r : ℝ) (hr : 0 < r) (p : Polynomial K) (hp : p ≠ 0)
    (x : K) (hx : ‖x‖ ≤ r) : ‖p.eval x‖ ≤ gnorm r p ∧
      (‖p.eval x‖ < gnorm r p ↔ ∃ z ∈ p.roots, ‖x - z‖ < r) := by
  obtain ⟨_, _, hle, hlt⟩ := prod_compare (fun z : K => ‖x - z‖) (fun z => max r ‖z‖)
    p.roots (fun z _ => ⟨norm_nonneg _, (norm_sub_bound x z r hx).1, hr.trans_le (le_max_left _ _)⟩)
  have hc : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
  rw [gnorm_roots r hr, eval_roots_norm, mul_lt_cancel _ hc, hlt]
  exact ⟨mul_le_mul_of_nonneg_left hle hc.le,
    exists_congr fun z => and_congr_right fun _ => (norm_sub_bound x z r hx).2⟩

lemma disk_surj (p : Polynomial K) (r : ℝ) (hr : 0 < r) (y : K) (i : ℕ)
    (hi : i ≠ 0) (hc : 0 < ‖p.coeff i‖)
    (hy : ‖p.eval 0 - y‖ ≤ ‖p.coeff i‖ * r ^ i) :
    ∃ x : K, ‖x‖ ≤ r ∧ p.eval x = y := by
  let q := p - C y
  have hcoeff : q.coeff i = p.coeff i := coeff_sub_const p y hi
  have hq : q ≠ 0 := by
    intro h
    rw [← hcoeff, h, coeff_zero, norm_zero] at hc
    exact (lt_irrefl 0) hc
  by_contra! h
  have hfar : ∀ z ∈ q.roots, r < ‖z‖ := by
    intro z hz
    have he : p.eval z = y := by
      have hh := (mem_roots hq).mp hz
      simpa [q, IsRoot, sub_eq_zero] using hh
    exact lt_of_not_ge (fun hz' => h z hz' he)
  obtain ⟨s, hs, hfar'⟩ := radius_increase r q.roots hfar
  have hs' : 0 < s := hr.trans hs
  have hz : ‖(0 : K)‖ ≤ s := by simpa using hs'.le
  have hb := (eval_disk_bound s hs' q hq 0 hz).2
  have he : gnorm s q ≤ ‖q.eval 0‖ := le_of_not_gt fun hlt => by
    obtain ⟨z, hz, hlt⟩ := hb.mp hlt
    exact (not_lt_of_ge (hfar' z hz)) (by simpa using hlt)
  have hlt := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs hr.le hi) hc
  have hle := (gnorm_coeff s hs'.le q i).trans he
  rw [hcoeff] at hle
  have hy' : ‖q.eval 0‖ ≤ ‖p.coeff i‖ * r ^ i := by simpa [q] using hy
  exact (not_lt_of_ge (hle.trans hy')) hlt

end OMA.DiskImage

open OMA.DiskImage

theorem OMA.solution : type_of% @OMA.S_mo_270821.main := by
  classical
  intro K _ _ _ _ a r p
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · exact ⟨∅, ∅, p.eval a, r, by simp [hr]⟩
  · exact ⟨∅, ∅, p.eval a, 0, by simp⟩
  let b := p.eval a
  let f := p.taylor a
  let q := f - C b
  have hqeval (x : K) : q.eval (x - a) = p.eval x - b := by
    simp [q, f, taylor_eval_sub]
  by_cases hq : q = 0
  · have hc (x : K) : p.eval x = b := by
      simpa [hq, sub_eq_zero] using (hqeval x).symm
    refine ⟨∅, ∅, b, 0, by simp, ?_⟩
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.sdiff_empty,
      Metric.closedBall_zero]
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, _, hx⟩ => hx.symm.trans (hc x),
      fun hy => ⟨a, Metric.mem_closedBall_self hr.le, hy.symm⟩⟩
  have h₀ : q.coeff 0 = 0 := by simp [q, f, b, coeff_sub]
  let R := gnorm r q
  obtain ⟨i, hi, hci, hR⟩ := gnorm_max_pos r hr q hq h₀
  change R = ‖q.coeff i‖ * r ^ i at hR
  have hbnd (x : K) (hx : x ∈ Metric.closedBall a r) :
      p.eval x ∈ Metric.closedBall b R := by
    have hx' : ‖x - a‖ ≤ r := by simpa [dist_eq_norm] using hx
    have hh := (eval_disk_bound r hr q hq (x - a) hx').1
    rw [hqeval] at hh
    simpa [dist_eq_norm, R] using hh
  have hsurj (y : K) (hy : y ∈ Metric.closedBall b R) :
      ∃ x ∈ Metric.closedBall a r, p.eval x = y := by
    have hf : f.coeff i = q.coeff i := (coeff_sub_const f b hi).symm
    have hy' : ‖f.eval 0 - y‖ ≤ ‖f.coeff i‖ * r ^ i := by
      rw [hf, ← hR, taylor_eval]
      simpa [dist_eq_norm, b, norm_sub_rev] using hy
    obtain ⟨x, hx, he⟩ := disk_surj f r hr y i hi (by rwa [hf]) hy'
    refine ⟨x + a, ?_, (taylor_eval a p x).symm.trans he⟩
    simpa [dist_eq_norm] using hx
  by_cases hboundary : (Metric.closedBall b R \ Metric.ball b R).Nonempty
  · let S := q.roots.toFinset.filter fun z => ‖z‖ ≤ r
    let A := S.image fun z => z + a
    have hA : ∀ x ∈ A, x ∈ Metric.closedBall a r := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      simpa [dist_eq_norm] using (Finset.mem_filter.mp hz).2
    have hpre (x : K) (hx : x ∈ Metric.closedBall a r) :
        p.eval x ∈ Metric.ball b R ↔ ∃ w ∈ A, x ∈ Metric.ball w r := by
      have hx' : ‖x - a‖ ≤ r := by simpa [dist_eq_norm] using hx
      have hb := (eval_disk_bound r hr q hq (x - a) hx').2
      rw [hqeval] at hb
      rw [Metric.mem_ball, dist_eq_norm, hb]
      constructor
      · rintro ⟨z, hz, hlt⟩
        have hdist : ‖x - (z + a)‖ < r := by
          simpa [sub_sub, add_comm a z] using hlt
        have hz' : ‖z‖ ≤ r := by
          have h := dist_triangle_max (z + a) x a
          rw [dist_comm (z + a) x] at h
          have h' := h.trans (max_le (by simpa [dist_eq_norm] using hdist.le) hx)
          simpa [dist_eq_norm] using h'
        exact ⟨z + a, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨by simpa using hz, hz'⟩, rfl⟩,
          by simpa [dist_eq_norm] using hdist⟩
      · rintro ⟨w, hw, hlt⟩
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
        refine ⟨z, by simpa using (Finset.mem_filter.mp hz).1, ?_⟩
        simpa [dist_eq_norm, sub_sub, add_comm a z] using hlt
    refine ⟨A, {b}, b, R, hA, ?_⟩
    ext y
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_iUnion, exists_prop, Finset.mem_singleton,
      exists_eq_left]
    constructor
    · rintro ⟨x, ⟨hx, hnot⟩, rfl⟩
      exact ⟨hbnd x hx, fun h => hnot ((hpre x hx).mp h)⟩
    · rintro ⟨hy, hnot⟩
      obtain ⟨x, hx, rfl⟩ := hsurj y hy
      exact ⟨x, ⟨hx, fun h => hnot ((hpre x hx).mpr h)⟩, rfl⟩
  · have hr_unrealized : ¬ ∃ t : K, ‖t‖ = r := by
      rintro ⟨t, ht⟩
      apply hboundary
      refine ⟨q.coeff i * t ^ i + b, ?_⟩
      have he : dist (q.coeff i * t ^ i + b) b = R := by
        simp [dist_eq_norm, norm_mul, norm_pow, ht, hR]
      exact ⟨he.le, fun h => (not_lt_of_ge he.ge) h⟩
    refine ⟨∅, ∅, b, R, by simp, ?_⟩
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.sdiff_empty]
    ext y
    exact ⟨fun ⟨x, hx, he⟩ => he ▸ hbnd x hx, fun hy => hsurj y hy⟩