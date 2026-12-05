import OMAStatements.S_mo_253095

namespace HR253095

def idx {n : ℕ} (i j : Fin n) : Fin n :=
  ⟨(i.val ^^^ j.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

def sgn {n : ℕ} (i j : Fin n) : ℤ :=
  let b := ([0, 1, 3, 6, 7, 4, 5, 2] : List ℕ).getD i.val 0
  let p := (b.testBit 0 && j.val.testBit 0) ^^
    (b.testBit 1 && j.val.testBit 1) ^^ (b.testBit 2 && j.val.testBit 2)
  if p then -1 else 1

lemma design (n : ℕ)
    (hrow : ∀ i j : Fin n, idx i (idx i j) = j)
    (hpair : ∀ i k j : Fin n, i ≠ k →
      let t := idx i (idx k j)
      idx i t = idx k j ∧ idx k t = idx i j ∧
        sgn i t * sgn k t = -(sgn i j * sgn k j)) :
    (∀ i j : Fin n, sgn i j = 1 ∨ sgn i j = -1) ∧
    ∀ (x : Fin n → ℝ) (i k : Fin n),
      ∑ j, ((sgn i j : ℝ) * x (idx i j)) * ((sgn k j : ℝ) * x (idx k j)) =
        if i = k then ∑ j, x j ^ 2 else 0 := by
  have hsign (i j : Fin n) : sgn i j = 1 ∨ sgn i j = -1 := by
    dsimp only [sgn]
    split <;> simp
  refine ⟨hsign, ?_⟩
  intro x i k
  let e (r : Fin n) : Fin n ≃ Fin n := ⟨idx r, idx r, hrow r, hrow r⟩
  by_cases h : i = k
  · subst k
    rw [if_pos rfl]
    calc
      _ = ∑ j, x (e i j) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        change ((sgn i j : ℝ) * x (idx i j)) * ((sgn i j : ℝ) * x (idx i j)) = x (idx i j) ^ 2
        rcases hsign i j with hj | hj <;> rw [hj] <;> push_cast <;> ring
      _ = _ := (e i).sum_comp (fun j => x j ^ 2)
  · rw [if_neg h]
    let f (j : Fin n) : ℝ :=
      ((sgn i j : ℝ) * x (idx i j)) * ((sgn k j : ℝ) * x (idx k j))
    let p := (e k).trans (e i)
    have hp (j : Fin n) : f (p j) = -f j := by
      obtain ⟨h₁, h₂, h₃⟩ := hpair i k j h
      change f (idx i (idx k j)) = -f j
      have hh : (sgn i (idx i (idx k j)) : ℝ) * (sgn k (idx i (idx k j)) : ℝ) =
          -((sgn i j : ℝ) * (sgn k j : ℝ)) := by exact_mod_cast h₃
      dsimp [f]
      rw [h₁, h₂, mul_mul_mul_comm, hh]
      ring
    change ∑ j, f j = 0
    have he : (∑ j, f (p j)) = ∑ j, f j := p.sum_comp f
    simp only [hp, Finset.sum_neg_distrib] at he
    linarith

end HR253095

theorem OMA.solution : type_of% @OMA.S_mo_253095.main := by
  intro n hn
  refine ⟨HR253095.idx, HR253095.sgn, HR253095.design n ?_ ?_⟩
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl <;> decide