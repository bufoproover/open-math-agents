import OMAStatements.S_mo_130638

namespace Src.S_mo_130638
open scoped BigOperators

noncomputable def agmIter (β : ℝ) : ℕ → ℝ × ℝ
  | 0 => (β, 1)
  | n + 1 =>
      let p := agmIter β n
      ((p.1 + p.2) / 2, Real.sqrt (p.1 * p.2))

noncomputable def magmIter (β : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (β ^ 2, 1, 0)
  | n + 1 =>
      let p := magmIter β n
      let ξ := p.1
      let η := p.2.1
      let ζ := p.2.2
      let r := Real.sqrt ((ξ - ζ) * (η - ζ))
      ((ξ + η) / 2, ζ + r, ζ - r)

def Claim : Prop := ∀ (β : ℝ), 1 < β → ∀ (n : ℕ),
    (magmIter β n).1 =
      β ^ 2 - (∑ m ∈ Finset.range n,
        (2 : ℝ) ^ m * (((agmIter β m).1 ^ 2 - (agmIter β m).2 ^ 2) / 2)) 

end Src.S_mo_130638


open scoped BigOperators

namespace Src.S_mo_130638

lemma invariants (β : ℝ) (hβ : 1 < β) (n : ℕ) :
    (magmIter β n).1 - (magmIter β n).2.2 = (2 : ℝ) ^ n * (agmIter β n).1 ^ 2 ∧
    (magmIter β n).2.1 - (magmIter β n).2.2 = (2 : ℝ) ^ n * (agmIter β n).2 ^ 2 ∧
    0 < (agmIter β n).1 ∧ 0 < (agmIter β n).2 := by
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [agmIter, magmIter]
      · simp [agmIter, magmIter]
      · exact lt_trans zero_lt_one hβ
      · norm_num [agmIter]
  | succ n ih =>
      set p := agmIter β n with hp
      set q := magmIter β n with hq
      rcases ih with ⟨hξ, hη, hx, hy⟩
      have hA : agmIter β (n + 1) = ((p.1 + p.2) / 2, Real.sqrt (p.1 * p.2)) := by
        rw [agmIter]
      have hM : magmIter β (n + 1) =
          ((q.1 + q.2.1) / 2,
            q.2.2 + Real.sqrt ((q.1 - q.2.2) * (q.2.1 - q.2.2)),
            q.2.2 - Real.sqrt ((q.1 - q.2.2) * (q.2.1 - q.2.2))) := by
        rw [magmIter]
      have hnn : 0 ≤ (2 : ℝ) ^ n * p.1 * p.2 :=
        mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (le_of_lt hx)) (le_of_lt hy)
      have hr : Real.sqrt ((q.1 - q.2.2) * (q.2.1 - q.2.2)) = (2 : ℝ) ^ n * p.1 * p.2 := by
        rw [hξ, hη]
        have hsq : (2 : ℝ) ^ n * p.1 ^ 2 * ((2 : ℝ) ^ n * p.2 ^ 2) =
            ((2 : ℝ) ^ n * p.1 * p.2) ^ 2 := by ring
        rw [hsq]
        exact Real.sqrt_sq hnn
      have hξ' : q.1 = q.2.2 + (2 : ℝ) ^ n * p.1 ^ 2 := by linarith
      have hη' : q.2.1 = q.2.2 + (2 : ℝ) ^ n * p.2 ^ 2 := by linarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hA, hM]
        dsimp only
        rw [hr, hξ', hη', pow_succ]
        ring
      · rw [hA, hM]
        dsimp only
        rw [hr, Real.sq_sqrt (mul_nonneg (le_of_lt hx) (le_of_lt hy)), pow_succ]
        ring
      · rw [hA]
        dsimp only
        exact div_pos (add_pos hx hy) (by norm_num)
      · rw [hA]
        dsimp only
        exact Real.sqrt_pos.2 (mul_pos hx hy)

end Src.S_mo_130638

open Src.S_mo_130638

theorem Task.claim_holds : Src.S_mo_130638.Claim := by
  intro β hβ n
  induction n with
  | zero =>
      simp [magmIter]
  | succ n ih =>
      obtain ⟨hξ, hη, hx, hy⟩ := invariants β hβ n
      have hfirst : (magmIter β (n + 1)).1 =
          ((magmIter β n).1 + (magmIter β n).2.1) / 2 := by
        rw [magmIter]
      have hdiff : (magmIter β n).1 - (magmIter β n).2.1 =
          (2 : ℝ) ^ n * ((agmIter β n).1 ^ 2 - (agmIter β n).2 ^ 2) := by
        calc
          (magmIter β n).1 - (magmIter β n).2.1 =
              ((magmIter β n).1 - (magmIter β n).2.2) -
                ((magmIter β n).2.1 - (magmIter β n).2.2) := by ring
          _ = (2 : ℝ) ^ n * (agmIter β n).1 ^ 2 -
                (2 : ℝ) ^ n * (agmIter β n).2 ^ 2 := by rw [hξ, hη]
          _ = (2 : ℝ) ^ n * ((agmIter β n).1 ^ 2 - (agmIter β n).2 ^ 2) := by ring
      rw [Finset.sum_range_succ, hfirst]
      have hterm : (2 : ℝ) ^ n *
            (((agmIter β n).1 ^ 2 - (agmIter β n).2 ^ 2) / 2) =
          ((2 : ℝ) ^ n * ((agmIter β n).1 ^ 2 - (agmIter β n).2 ^ 2)) / 2 := by
        ring
      rw [hterm]
      linarith

namespace Src.S_mo_130638

theorem agm_eq_agmIter (β : ℝ) (n : ℕ) : OMA.S_mo_130638.agm β n = agmIter β n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [OMA.S_mo_130638.agm, agmIter, ih]

theorem magm_eq_magmIter (β : ℝ) (n : ℕ) : OMA.S_mo_130638.magm β n = magmIter β n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [OMA.S_mo_130638.magm, magmIter, ih]

end Src.S_mo_130638

theorem OMA.solution : type_of% @OMA.S_mo_130638.main := by
  intro β hβ n
  simp only [Src.S_mo_130638.agm_eq_agmIter, Src.S_mo_130638.magm_eq_magmIter]
  exact Task.claim_holds β hβ n
