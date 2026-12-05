import OMAStatements.S_mo_208039

namespace Src.S_mo_208039

noncomputable def langevinStep (dx dy dt : ℝ) (p : ℤ × ℤ → ℝ) :
    ℤ × ℤ → ℝ :=
  fun z =>
    let i := z.1
    let j := z.2
    let D := dy ^ 2 / dt
    p (i, j) + dt *
      (D / 2 * ((p (i, j + 1) - 2 * p (i, j) + p (i, j - 1)) / dy ^ 2)
        - (if j < 0 then
            (j : ℝ) * dy * ((p (i, j) - p (i - 1, j)) / dx)
          else 0)
        - (if 0 < j then
            (j : ℝ) * dy * ((p (i + 1, j) - p (i, j)) / dx)
          else 0))

def Claim : Prop := ∀ (dx dy dt : ℝ), 0 < dx → 0 < dy → 0 < dt →
    ¬ ∃ p : ℕ → PMF (ℤ × ℤ),
      p 0 = PMF.pure (0, 0) ∧
        ∀ n : ℕ,
          (fun z : ℤ × ℤ => ENNReal.toReal (p (n + 1) z)) =
            langevinStep dx dy dt (fun z => ENNReal.toReal (p n z))

end Src.S_mo_208039

theorem Task.claim_holds : Src.S_mo_208039.Claim := by
  intro dx dy dt hdx hdy hdt hex
  rcases hex with ⟨p, hp0, hrec⟩
  set q : ℕ → ℤ × ℤ → ℝ := fun n z => ENNReal.toReal (p n z) with hq
  have h0 : ∀ z : ℤ × ℤ, q 0 z = if z = ((0, 0) : ℤ × ℤ) then (1 : ℝ) else 0 := by
    intro z
    change ENNReal.toReal (p 0 z) = _
    rw [hp0, PMF.pure_apply]
    by_cases hz : z = ((0, 0) : ℤ × ℤ)
    · simp [hz]
    · simp [hz]
  have h00 : q 0 (0, 0) = 1 := by simpa using h0 (0, 0)
  have h01 : q 0 (0, 1) = 0 := by simpa using h0 (0, 1)
  have h02 : q 0 (0, 2) = 0 := by simpa using h0 (0, 2)
  have h11z : q 0 (1, 1) = 0 := by simpa using h0 (1, 1)
  have hneg : ∀ z : ℤ × ℤ, z ≠ (0, 0) → q 0 z = 0 := by
    intro z hz
    simpa [hz] using h0 z
  have hstep : ∀ (n : ℕ) (z : ℤ × ℤ), q (n + 1) z = Src.S_mo_208039.langevinStep dx dy dt (q n) z := by
    intro n z
    exact congrFun (hrec n) z
  have hq1 : q 1 (0, 1) = 1 / 2 := by
    have hz := hstep 0 (0, 1)
    unfold Src.S_mo_208039.langevinStep at hz
    dsimp at hz
    norm_num at hz
    rw [h01, h02, h00, h11z] at hz
    norm_num at hz
    field_simp [hdt.ne', hdy.ne'] at hz
    linarith
  have hm11 : q 1 (-1, 1) = 0 := by
    have hz := hstep 0 (-1, 1)
    unfold Src.S_mo_208039.langevinStep at hz
    dsimp at hz
    norm_num at hz
    rw [hneg (-1, 1) (by norm_num), hneg (-1, 2) (by norm_num), hneg (-1, 0) (by norm_num), h01] at hz
    norm_num at hz
    exact hz
  have hm12 : q 1 (-1, 2) = 0 := by
    have hz := hstep 0 (-1, 2)
    unfold Src.S_mo_208039.langevinStep at hz
    dsimp at hz
    norm_num at hz
    rw [hneg (-1, 2) (by norm_num), hneg (-1, 3) (by norm_num), hneg (-1, 1) (by norm_num), h02] at hz
    norm_num at hz
    exact hz
  have hm10 : q 1 (-1, 0) = 0 := by
    have hz := hstep 0 (-1, 0)
    unfold Src.S_mo_208039.langevinStep at hz
    dsimp at hz
    norm_num at hz
    rw [hneg (-1, 0) (by norm_num), hneg (-1, 1) (by norm_num), hneg (-1, -1) (by norm_num)] at hz
    norm_num at hz
    exact hz
  have hnn : 0 ≤ q 2 (-1, 1) := ENNReal.toReal_nonneg
  have hz := hstep 1 (-1, 1)
  unfold Src.S_mo_208039.langevinStep at hz
  dsimp at hz
  norm_num at hz
  rw [hm11, hm12, hm10, hq1] at hz
  norm_num at hz
  have hpos : 0 < dt * (dy * (1 / 2 / dx)) := by positivity
  linarith

open OMA.S_mo_208039

namespace Src.S_mo_208039

theorem step_eq_langevinStep {dx dy dt : ℝ} (hdy : dy ≠ 0) (hdt : dt ≠ 0) (p : ℤ → ℤ → ℝ) (i j : ℤ) :
    step dx dy dt p i j = langevinStep dx dy dt (fun z => p z.1 z.2) (i, j) := by
  unfold step langevinStep
  dsimp only
  split_ifs <;> field_simp <;> ring

noncomputable def iter (dx dy dt : ℝ) : ℕ → ℤ × ℤ → ℝ
  | 0 => fun z => origin z.1 z.2
  | n + 1 => langevinStep dx dy dt (iter dx dy dt n)

theorem iter_two {dx dy dt : ℝ} (hdy : dy ≠ 0) (hdt : dt ≠ 0) :
    step dx dy dt (step dx dy dt origin) (-1) 1 = iter dx dy dt 2 (-1, 1) := by
  have h1 : (fun z : ℤ × ℤ => step dx dy dt origin z.1 z.2) = iter dx dy dt 1 := by
    funext z
    exact step_eq_langevinStep hdy hdt origin z.1 z.2
  rw [step_eq_langevinStep hdy hdt, h1]
  rfl

theorem iter_two_value {dx dy dt : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) :
    iter dx dy dt 2 (-1, 1) = -(dy * dt / (2 * dx)) := by
  set q : ℕ → ℤ × ℤ → ℝ := iter dx dy dt with hq
  have h0 : ∀ z : ℤ × ℤ, q 0 z = if z = ((0, 0) : ℤ × ℤ) then (1 : ℝ) else 0 := by
    rintro ⟨a, b⟩
    simp [hq, iter, origin, Prod.ext_iff]
  have h00 : q 0 (0, 0) = 1 := by simpa using h0 (0, 0)
  have h01 : q 0 (0, 1) = 0 := by simpa using h0 (0, 1)
  have h02 : q 0 (0, 2) = 0 := by simpa using h0 (0, 2)
  have h11z : q 0 (1, 1) = 0 := by simpa using h0 (1, 1)
  have hneg : ∀ z : ℤ × ℤ, z ≠ (0, 0) → q 0 z = 0 := by
    intro z hz
    simpa [hz] using h0 z
  have hstep : ∀ (n : ℕ) (z : ℤ × ℤ), q (n + 1) z = Src.S_mo_208039.langevinStep dx dy dt (q n) z := by
    intro n z
    rfl
  have hq1 : q 1 (0, 1) = 1 / 2 := by
    have hz := hstep 0 (0, 1)
    unfold Src.S_mo_208039.langevinStep at hz
    dsimp at hz
    norm_num at hz
    rw [h01, h02, h00, h11z] at hz
    norm_num at hz
    field_simp [hdt.ne', hdy.ne'] at hz
    linarith
  have hm11 : q 1 (-1, 1) = 0 := by
    have hz := hstep 0 (-1, 1)
    unfold Src.S_mo_208039.langevinStep at hz
    dsimp at hz
    norm_num at hz
    rw [hneg (-1, 1) (by norm_num), hneg (-1, 2) (by norm_num), hneg (-1, 0) (by norm_num), h01] at hz
    norm_num at hz
    exact hz
  have hm12 : q 1 (-1, 2) = 0 := by
    have hz := hstep 0 (-1, 2)
    unfold Src.S_mo_208039.langevinStep at hz
    dsimp at hz
    norm_num at hz
    rw [hneg (-1, 2) (by norm_num), hneg (-1, 3) (by norm_num), hneg (-1, 1) (by norm_num), h02] at hz
    norm_num at hz
    exact hz
  have hm10 : q 1 (-1, 0) = 0 := by
    have hz := hstep 0 (-1, 0)
    unfold Src.S_mo_208039.langevinStep at hz
    dsimp at hz
    norm_num at hz
    rw [hneg (-1, 0) (by norm_num), hneg (-1, 1) (by norm_num), hneg (-1, -1) (by norm_num)] at hz
    norm_num at hz
    exact hz
  have hz := hstep 1 (-1, 1)
  unfold Src.S_mo_208039.langevinStep at hz
  dsimp at hz
  norm_num at hz
  rw [hm11, hm12, hm10, hq1] at hz
  norm_num at hz
  rw [hz]
  field_simp

end Src.S_mo_208039

theorem OMA.solution : type_of% @OMA.S_mo_208039.main := by
  intro dx dy dt hdx hdy hdt
  have hval : step dx dy dt (step dx dy dt origin) (-1) 1 = -(dy * dt / (2 * dx)) := by
    rw [Src.S_mo_208039.iter_two hdy.ne' hdt.ne', Src.S_mo_208039.iter_two_value hdx hdy hdt]
  refine ⟨hval, ?_⟩
  rintro ⟨p, hp0, hrec, hnn⟩
  have h2 : p 2 = step dx dy dt (step dx dy dt origin) := by
    rw [hrec 1, hrec 0, hp0]
  have hle := hnn 2 (-1) 1
  rw [h2, hval] at hle
  have hpos : 0 < dy * dt / (2 * dx) := by positivity
  linarith
