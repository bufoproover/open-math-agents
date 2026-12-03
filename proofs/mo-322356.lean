import OMAStatements.S_mo_322356

open scoped BigOperators

namespace OMA.S_mo_322356

variable {α : Type*} [Fintype α] [DecidableEq α]

def pathConsEquiv (m : ℕ) : (α × (Fin m → α)) ≃ (Fin (m + 1) → α) where
  toFun p := Matrix.vecCons p.1 p.2
  invFun w := (w 0, fun i => w i.succ)
  left_inv := by
    rintro ⟨y, w⟩
    simp
  right_inv w := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma row_paths (A : Matrix α α ℝ) (m : ℕ) (x : α) :
    (∑ w : Fin m → α, ∏ t : Fin m, A (Matrix.vecCons x w t.castSucc) (w t)) =
      ∑ y : α, (A ^ m) x y := by
  induction m generalizing x with
  | zero => simp [Matrix.one_apply, Finset.sum_ite_eq']
  | succ m ih =>
    let f (w : Fin (m + 1) → α) :=
      ∏ t : Fin (m + 1), A (Matrix.vecCons x w t.castSucc) (w t)
    change (∑ w, f w) = _
    rw [← (pathConsEquiv (α := α) m).sum_comp f, Fintype.sum_prod_type]
    simp only [f, pathConsEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
      Fin.castSucc_zero, Fin.castSucc_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    simp only [← Finset.mul_sum, ih]
    simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_comm

lemma parity_weight {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (c : ι → ℝ) :
    let n := (Finset.univ.filter p).card
    (if Even n then ∏ i, c i else 0) - (if Odd n then ∏ i, c i else 0) =
      ∏ i, c i * (if p i then -1 else 1) := by
  dsimp only
  rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    one_pow, mul_one]
  by_cases h : Even (Finset.univ.filter p).card
  · have ho : ¬ Odd (Finset.univ.filter p).card := Nat.not_odd_iff_even.mpr h
    simp [h, ho, h.neg_one_pow]
  · have ho : Odd (Finset.univ.filter p).card := Nat.not_even_iff_odd.mp h
    simp [h, ho]

lemma signed_row_paths (P : Matrix α α ℝ) (a : α) (m : ℕ) (x : α) :
    let D : Matrix α α ℝ := Matrix.diagonal (fun j => if j = a then -1 else 1)
    let N (w : Fin m → α) := (Finset.univ.filter (fun t => w t = a)).card
    let W (w : Fin m → α) := ∏ t : Fin m, P (Matrix.vecCons x w t.castSucc) (w t)
    (∑ w : Fin m → α, if Even (N w) then W w else 0) -
      (∑ w : Fin m → α, if Odd (N w) then W w else 0) =
        ∑ y : α, ((P * D) ^ m) x y := by
  intro D N W
  rw [← Finset.sum_sub_distrib, ← row_paths (P * D) m x]
  apply Finset.sum_congr rfl
  intro w _
  simp only [Matrix.mul_diagonal, D]
  exact parity_weight (fun t => w t = a) (fun t => P (Matrix.vecCons x w t.castSucc) (w t))

end OMA.S_mo_322356

theorem OMA.solution : type_of% @OMA.S_mo_322356.main := by
  intro d hd ξ hξ m x
  letI : NeZero d := ⟨by rcases hd with ⟨q, hq⟩; omega⟩
  exact OMA.S_mo_322356.signed_row_paths (OMA.S_mo_322356.transition d ξ) (↑((d - 1) / 2 : ℕ)) m x
