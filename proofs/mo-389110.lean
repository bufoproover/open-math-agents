import OMAStatements.S_mo_389110

open Filter Topology

universe u v

namespace OMA.S_mo_389110

noncomputable instance liftedReal : RCLike (ULift.{u} ℝ) where
  dist_eq x y := NormedField.dist_eq x.down y.down
  norm_mul x y := norm_mul x.down y.down
  lt_norm_lt x y hx hxy := by
    obtain ⟨z, hz⟩ := NormedField.exists_lt_norm_lt ℝ hx hxy
    exact ⟨ULift.up z, hz⟩
  toNormedAlgebra := inferInstance
  star := id
  star_involutive _ := rfl
  star_mul x y := mul_comm x y
  star_add _ _ := rfl
  re := { toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ => rfl }
  im := 0
  I := 0
  I_re_ax := rfl
  I_mul_I_ax := Or.inl rfl
  re_add_im_ax z := by
    change ULift.up z.down + ULift.up (0 : ℝ) * 0 = z
    simp
  ofReal_re_ax _ := rfl
  ofReal_im_ax _ := rfl
  mul_re_ax z w := by change z.down * w.down = z.down * w.down - 0 * 0; simp
  mul_im_ax _ _ := by simp
  conj_re_ax _ := rfl
  conj_im_ax _ := by simp
  conj_I_ax := by change (0 : ULift.{u} ℝ) = -0; simp
  norm_sq_eq_def_ax z := by
    change ‖z.down‖ ^ 2 = z.down * z.down + 0 * 0
    rw [Real.norm_eq_abs, sq, ← abs_mul, abs_mul_self]
    ring
  mul_im_I_ax _ := by simp
  le_iff_re_im := by
    intro z w
    change (z.down ≤ w.down) ↔ z.down ≤ w.down ∧ (0 : ℝ) = 0
    simp

noncomputable instance liftedNormedSpace : NormedSpace (ULift.{u} ℝ) (ULift.{v} ℝ) where
  toModule := ULift.module
  norm_smul_le a x := by
    change ‖a.down * x.down‖ ≤ ‖a.down‖ * ‖x.down‖
    exact (norm_mul a.down x.down).le

noncomputable def coord (i : ℕ) : Seminorm (ULift.{u} ℝ) (ℕ → ULift.{v} ℝ) :=
  (normSeminorm (ULift.{u} ℝ) (ULift.{v} ℝ)).comp (LinearMap.proj i)

noncomputable def grading (k : ℕ) : Seminorm (ULift.{u} ℝ) (ℕ → ULift.{v} ℝ) :=
  (Finset.range k).sup coord

lemma grading_mono : Monotone grading.{u,v} := by
  intro i j hij
  exact Finset.sup_mono (Finset.range_mono hij)

lemma coord_le_grading {i k : ℕ} (h : i < k) (x : ℕ → ULift.{v} ℝ) :
    coord.{u,v} i x ≤ grading.{u,v} k x :=
  Seminorm.le_finset_sup_apply (Finset.mem_range.mpr h)

lemma grading_topology : WithSeminorms grading.{u,v} := by
  have hp : WithSeminorms coord.{u,v} := by
    exact (withSeminorms_pi (ι := ℕ) (E := fun _ => ULift.{v} ℝ)
      (fun _ => norm_withSeminorms (ULift.{u} ℝ) (ULift.{v} ℝ))).congr_equiv
        (Equiv.sigmaUnique ℕ (fun _ => Fin 1)).symm
  apply hp.congr <;> apply Seminorm.IsBounded.of_real
  · intro k
    exact ⟨Finset.range k, 1, fun x => by simp [grading]⟩
  · intro i
    refine ⟨{i+1}, 1, fun x => ?_⟩
    simpa using coord_le_grading (Nat.lt_succ_self i) x

lemma grading_standard : IsStandard grading.{u,v} := by
  intro x
  let w (n i : ℕ) := if i < n then x i else 0
  let c (n : ℕ) : ℝ := max 1 (grading.{u,v} n x)
  refine ⟨w, 1, c, ?_, zero_lt_one, fun n => zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_nhds_of_eventually_eq
    exact eventually_atTop.mpr ⟨i + 1, fun n hn => if_pos (Nat.lt_of_succ_le hn)⟩
  · intro k n
    constructor
    · rw [one_mul]
      apply Seminorm.finset_sup_apply_le (apply_nonneg (grading.{u,v} k) x)
      intro i hi
      change ‖w n i‖ ≤ grading.{u,v} k x
      by_cases h : i < n
      · rw [show w n i = x i from if_pos h]
        exact coord_le_grading.{u,v} (Finset.mem_range.mp hi) x
      · simpa only [w, if_neg h, norm_zero] using apply_nonneg (grading.{u,v} k) x
    · by_cases hk : k = 0
      · subst k
        simp [grading]
      · refine le_trans ?_ (le_self_pow₀ (le_max_left 1 (grading.{u,v} n x)) hk)
        apply Seminorm.finset_sup_apply_le (zero_le_one.trans (le_max_left 1 (grading.{u,v} n x)))
        intro i hi
        change ‖w n i‖ ≤ c n
        by_cases h : i < n
        · rw [show w n i = x i from if_pos h]
          exact (coord_le_grading.{u,v} h x).trans (le_max_right 1 (grading.{u,v} n x))
        · simp only [w, if_neg h, norm_zero]
          exact zero_le_one.trans (le_max_left 1 (grading.{u,v} n x))

noncomputable def fast (i : ℕ) : ULift.{v} ℝ := ULift.up (((i + 1 : ℕ) : ℝ) ^ (i + 1))

noncomputable def line : ClosedSubmodule (ULift.{u} ℝ) (ℕ → ULift.{v} ℝ) :=
  ⟨Submodule.span (ULift.{u} ℝ) {fast},
    (Submodule.span (ULift.{u} ℝ) {fast.{v}}).closed_of_finiteDimensional⟩

lemma fast_growth (a : ULift.{u} ℝ) (c : ℝ) (ha : a ≠ 0) (hc : 0 < c) :
    ∃ k, c ^ k < grading.{u,v} k (a • fast) := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  obtain ⟨i, hi⟩ := exists_nat_gt (max c (c / ‖a‖))
  let b : ℝ := ((i + 1 : ℕ) : ℝ)
  have hib : (i : ℝ) ≤ b := by simp [b]
  have hcb : c < b := ((le_max_left _ _).trans_lt hi).trans_le hib
  have hcab : c < ‖a‖ * b := by
    rw [mul_comm]
    exact (div_lt_iff₀ ha').mp (((le_max_right _ _).trans_lt hi).trans_le hib)
  have hb : 0 < b := hc.trans hcb
  refine ⟨i+1, lt_of_lt_of_le ?_ (coord_le_grading.{u,v} (Nat.lt_succ_self i) _)⟩
  calc
    c ^ (i+1) = c ^ i * c := pow_succ _ _
    _ ≤ b ^ i * c := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hcb.le i) hc.le
    _ < b ^ i * (‖a‖ * b) := mul_lt_mul_of_pos_left hcab (pow_pos hb _)
    _ = coord.{u,v} i (a • fast) := by
      change b ^ i * (‖a‖ * b) = ‖a • fast.{v} i‖
      rw [norm_smul]
      change b ^ i * (‖a‖ * b) = ‖a‖ * |b ^ (i+1)|
      rw [abs_of_pos (pow_pos hb _), pow_succ]
      ring

lemma line_not_standard :
    ¬ IsStandard (fun k => (grading.{u,v} k).comp line.{u,v}.toSubmodule.subtype) := by
  intro h
  let x : line.{u,v} := ⟨fast, Submodule.subset_span (Set.mem_singleton fast)⟩
  obtain ⟨w, C, c, hw, hC, hc, hp⟩ := h x
  have hz (n : ℕ) : (w n : ℕ → ULift.{v} ℝ) = 0 := by
    have hm : (w n : ℕ → ULift.{v} ℝ) ∈ Submodule.span (ULift.{u} ℝ) {fast} := (w n).property
    rcases Submodule.mem_span_singleton.mp hm with ⟨a, ha⟩
    by_cases ha0 : a = 0
    · simpa [ha0] using ha.symm
    · obtain ⟨k, hk⟩ := fast_growth.{u,v} a (c n) ha0 (hc n)
      rw [ha] at hk
      exact (not_lt_of_ge (hp k n).2 hk).elim
  have he : Continuous (fun y : line.{u,v} => ((y : ℕ → ULift.{v} ℝ) 0).down) :=
    continuous_uliftDown.comp ((continuous_apply 0).comp continuous_subtype_val)
  have ht : Tendsto (fun n => ((w n : ℕ → ULift.{v} ℝ) 0).down) atTop (𝓝 ((fast.{v} 0).down)) :=
    (he.tendsto x).comp hw
  have h0 : Tendsto (fun n => ((w n : ℕ → ULift.{v} ℝ) 0).down) atTop (𝓝 (0 : ℝ)) :=
    tendsto_nhds_of_eventually_eq (Eventually.of_forall fun n => by simp [hz n])
  have := tendsto_nhds_unique ht h0
  norm_num [fast] at this

end OMA.S_mo_389110

open OMA.S_mo_389110

theorem OMA.solution : type_of% @OMA.S_mo_389110.main := by
  intro h
  exact line_not_standard (h (ULift ℝ) (ℕ → ULift ℝ) grading grading_mono grading_topology grading_standard line)
