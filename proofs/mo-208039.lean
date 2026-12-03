import OMAStatements.S_mo_208039

open OMA.S_mo_208039

lemma oma208039_two_steps (dx dy dt : ℝ) (hx : 0 < dx) (hy : 0 < dy) (ht : 0 < dt) :
    langevinStep dx dy dt
      (langevinStep dx dy dt (fun z => (PMF.pure ((0, 0) : ℤ × ℤ) z).toReal))
      (-1, 1) = -(dt * dy / (2 * dx)) := by
  classical
  norm_num [langevinStep, PMF.pure_apply, Prod.mk.injEq]
  field_simp [ne_of_gt hx, ne_of_gt hy, ne_of_gt ht] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_208039.main := by
  intro dx dy dt hx hy ht
  rintro ⟨p, hp, hstep⟩
  have h := congrFun (hstep 1) (-1, 1)
  change (p 2 (-1, 1)).toReal = _ at h
  rw [hstep 0, hp, oma208039_two_steps dx dy dt hx hy ht] at h
  have hn : 0 ≤ (p 2 (-1, 1)).toReal := ENNReal.toReal_nonneg
  rw [h] at hn
  have hpos : 0 < dt * dy / (2 * dx) := by positivity
  linarith
