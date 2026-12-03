import OMAStatements.S_mo_228385

open scoped BigOperators Matrix
open OMA.S_mo_228385 MvPolynomial

namespace OMA

lemma rank_down {α : Type*} {r : α → α → Prop} (p : α → Bool)
    (hp : ∀ a b, r a b → p b = true → p a = true)
    (l : List α) (hs : l.Pairwise r) (j : ℕ) (hj : j < l.length) :
    p l[j] = true ↔ j < l.countP p := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    rw [List.pairwise_cons] at hs
    cases h : p a with
    | false =>
      have hz : l.countP p = 0 := List.countP_eq_zero.mpr (fun b hb hpb => by
        have := hp a b (hs.1 b hb) hpb
        simp [h] at this)
      have hz' : (a :: l).countP p = 0 := by simp [h, hz]
      rw [hz']
      exact iff_of_false (fun hh => List.countP_eq_zero.mp hz' _ (List.getElem_mem hj) hh)
        (Nat.not_lt_zero _)
    | true =>
      have hc : (a :: l).countP p = l.countP p + 1 := by simp [h]
      cases j with
      | zero => simp [hc, h]
      | succ j =>
        simpa only [List.getElem_cons_succ, hc, Nat.succ_lt_succ_iff] using
          ih hs.2 j (by simpa using hj)

lemma rank_counts {α : Type*} [LinearOrder α] (i : α) (l : List α) :
    l.countP (fun a => decide (a ≤ i)) =
      l.countP (fun a => decide (a < i)) + l.countP (fun a => decide (a = i)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases lt_trichotomy a i with h | rfl | h
    · simp [h.le, h, h.ne, ih, Nat.add_right_comm]
    · simp [ih, Nat.add_assoc]
    · simp [h.not_ge, h.not_gt, h.ne', ih]

lemma rank_order {m n : ℕ} (x : Fin (n + 1) → Fin m) (j : Fin (n + 1)) (i : Fin m) :
    orderStatistic x j = i ↔
      (List.ofFn x).countP (fun a => decide (a < i)) < j.val + 1 ∧
        j.val + 1 ≤ (List.ofFn x).countP (fun a => decide (a < i)) +
          (List.ofFn x).countP (fun a => decide (a = i)) := by
  let l := (List.ofFn x).mergeSort (fun a b => decide (a ≤ b))
  have hperm : l.Perm (List.ofFn x) := List.mergeSort_perm _ _
  have hs : l.Pairwise (· ≤ ·) := by
    simpa only [decide_eq_true_eq] using (List.pairwise_mergeSort (le := fun (a b : Fin m) => decide (a ≤ b))
      (by simp; exact fun a b c => le_trans) (by simp; exact le_total) (List.ofFn x))
  have hj : j.val < l.length := by simpa [hperm.length_eq] using j.isLt
  have hl := rank_down (fun a : Fin m => decide (a < i)) (by
    intro a b hab; simpa using lt_of_le_of_lt hab) l hs j.val hj
  have he := rank_down (fun a : Fin m => decide (a ≤ i)) (by
    intro a b hab; simpa using le_trans hab) l hs j.val hj
  simp only [decide_eq_true_eq] at hl he
  rw [rank_counts] at he
  have hget : orderStatistic x j = l[j.val] := by
    change l.getD j.val (x j) = _
    simp only [List.getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [hget, ← (hperm.countP_eq (fun a => decide (a < i))), ← (hperm.countP_eq (fun a => decide (a = i)))]
  omega

lemma path_sum_cons {S R : Type*} [Fintype S] [AddCommMonoid R] {n : ℕ}
    (f : (Fin (n + 1) → S) → R) :
    (∑ x, f x) = ∑ a : S, ∑ y : Fin n → S, f (Fin.cons a y) := by
  classical
  let e : (S × (Fin n → S)) ≃ (Fin (n + 1) → S) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun x => (x 0, Fin.tail x)
      left_inv := by intro p; simp
      right_inv := by intro x; simp }
  exact (Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl)).symm.trans
    (Fintype.sum_prod_type (fun p => f (e p)))

lemma path_step {S R : Type*} [Fintype S] [CommSemiring R] {n : ℕ}
    (q : S → R) (A : Matrix S S R) (g : (Fin (n + 1) → S) → R) :
    (∑ x : Fin (n + 2) → S, q (x 0) *
      (∏ k : Fin (n + 1), A (x k.castSucc) (x k.succ)) * g (Fin.tail x)) =
      ∑ y : Fin (n + 1) → S, (q ᵥ* A) (y 0) *
        (∏ k : Fin n, A (y k.castSucc) (y k.succ)) * g y := by
  classical
  rw [path_sum_cons, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ,
    Fin.tail_cons, Matrix.vecMul, dotProduct, Finset.sum_mul, mul_assoc, Fin.castSucc_succ]

lemma path_plain {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]
    (A : Matrix S S R) (n : ℕ) (q : S → R) :
    (q ᵥ* A ^ n) ⬝ᵥ 1 = ∑ x : Fin (n + 1) → S,
      q (x 0) * (∏ k : Fin n, A (x k.castSucc) (x k.succ)) := by
  induction n generalizing q with
  | zero =>
    simp only [pow_zero, Matrix.vecMul_one, Fin.prod_univ_zero, mul_one, dotProduct, Pi.one_apply]
    rw [path_sum_cons]
    simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.vecMul_vecMul, ih]
    simpa using (path_step q A (fun _ : Fin (n + 1) → S => 1)).symm

lemma path_marked_zero {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]
    (A : Matrix S S R) (d : S → R) (n : ℕ) (q : S → R) :
    (q ᵥ* (Matrix.diagonal d * A ^ n)) ⬝ᵥ 1 =
      ∑ x : Fin (n + 1) → S, q (x 0) *
        (∏ k : Fin n, A (x k.castSucc) (x k.succ)) * d (x 0) := by
  rw [← Matrix.vecMul_vecMul, path_plain]
  simpa only [Matrix.vecMul_diagonal] using
    (Finset.sum_congr rfl (fun (x : Fin (n + 1) → S) _ =>
      show (q (x 0) * d (x 0)) * (∏ k : Fin n, A (x k.castSucc) (x k.succ)) =
        q (x 0) * (∏ k : Fin n, A (x k.castSucc) (x k.succ)) * d (x 0) by ac_rfl))

lemma path_marked {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]
    (A : Matrix S S R) (d : S → R) (n : ℕ) (q : S → R) (t : Fin (n + 1)) :
    (q ᵥ* (A ^ t.val * Matrix.diagonal d * A ^ (n - t.val))) ⬝ᵥ 1 =
      ∑ x : Fin (n + 1) → S, q (x 0) *
        (∏ k : Fin n, A (x k.castSucc) (x k.succ)) * d (x t) := by
  induction n generalizing q with
  | zero =>
    have ht : t = 0 := by
      apply Fin.ext
      have := t.isLt
      simp only [Fin.val_zero]
      omega
    subst t
    simpa only [Fin.val_zero, pow_zero, tsub_zero, one_mul, mul_one] using path_marked_zero A d 0 q
  | succ n ih =>
    refine Fin.cases ?_ (fun t => ?_) t
    · simpa only [Fin.val_zero, pow_zero, tsub_zero, one_mul] using path_marked_zero A d (n + 1) q
    · have hm : A ^ t.succ.val * Matrix.diagonal d * A ^ (n + 1 - t.succ.val) =
          A * (A ^ t.val * Matrix.diagonal d * A ^ (n - t.val)) := by
        rw [Fin.val_succ, Nat.add_sub_add_right, pow_succ']
        simp only [mul_assoc]
      rw [hm, ← Matrix.vecMul_vecMul, ih]
      exact (path_step q A (fun x => d (x t))).symm

noncomputable def markVal {m : ℕ} (i k : Fin m) : CountPoly :=
  if k < i then X 0 else if k = i then X 1 else 1

noncomputable def degreePair (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

lemma degreePair_def (a b : ℕ) : degreePair a b =
    Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b := rfl

lemma degreePair_eq (a b c d : ℕ) : degreePair a b = degreePair c d ↔ a = c ∧ b = d := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  constructor
  · intro h
    exact ⟨by simpa [degreePair, Finsupp.single_apply, h01, Ne.symm h01] using
      congrArg (fun f : Fin 2 →₀ ℕ => f 0) h,
      by simpa [degreePair, Finsupp.single_apply, h01, Ne.symm h01] using
        congrArg (fun f : Fin 2 →₀ ℕ => f 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma list_marks {m : ℕ} (i : Fin m) (l : List (Fin m)) :
    (l.map (markVal i)).prod =
      monomial (degreePair (l.countP (fun k => decide (k < i)))
        (l.countP (fun k => decide (k = i)))) 1 := by
  induction l with
  | nil => simp [degreePair]
  | cons k l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    rcases lt_trichotomy k i with h | rfl | h
    · simp [markVal, h, h.ne, MvPolynomial.X, monomial_mul, degreePair,
        Finsupp.single_add, add_left_comm, add_comm]
    · simp [markVal, MvPolynomial.X, monomial_mul, degreePair,
        Finsupp.single_add, add_assoc, add_comm]
    · simp [markVal, h.not_gt, h.ne']

lemma rank_monomial {n : ℕ} (j : Fin (n + 1)) (a b : ℕ) (r : ℝ)
    (ha : a < n + 2) (hb : b < n + 2) :
    rankMass j (monomial (degreePair a b) r) =
      if a < j.val + 1 ∧ j.val + 1 ≤ a + b then r else 0 := by
  classical
  unfold rankMass
  simp only [← degreePair_def, coeff_monomial, degreePair_eq]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr ha)]
  · simp only [true_and]
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_range.mpr hb)]
    · simp
    · intro k hk hne
      simp [Ne.symm hne]
  · intro k hk hne
    simp [Ne.symm hne]

noncomputable def rankLinear {n : ℕ} (j : Fin (n + 1)) : CountPoly →+ ℝ where
  toFun := rankMass j
  map_zero' := by simp [rankMass]
  map_add' f g := by
    unfold rankMass
    simp only [← Finset.sum_add_distrib, coeff_add]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    split <;> simp_all

lemma rank_sum {α : Type*} [Fintype α] {n : ℕ} (j : Fin (n + 1)) (f : α → CountPoly) :
    rankMass j (∑ x, f x) = ∑ x, rankMass j (f x) :=
  map_sum (rankLinear j) f Finset.univ

noncomputable def pathWeight {m n : ℕ} (p : Fin m → ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin (n + 1) → Fin m) : ℝ :=
  p (x 0) * ∏ k : Fin n, P (x k.castSucc) (x k.succ)

noncomputable def pathWeightPoly {m n : ℕ} (p : Fin m → ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (x : Fin (n + 1) → Fin m) : CountPoly :=
  (C (p (x 0)) * markVal i (x 0)) *
    ∏ k : Fin n, C (P (x k.castSucc) (x k.succ)) * markVal i (x k.succ)

lemma path_weight_poly {m n : ℕ} (p : Fin m → ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (x : Fin (n + 1) → Fin m) :
    pathWeightPoly p P i x = monomial (degreePair ((List.ofFn x).countP (fun k => decide (k < i)))
      ((List.ofFn x).countP (fun k => decide (k = i)))) (pathWeight p P x) := by
  have hm : (∏ k : Fin (n + 1), markVal i (x k)) =
      monomial (degreePair ((List.ofFn x).countP (fun k => decide (k < i)))
        ((List.ofFn x).countP (fun k => decide (k = i)))) 1 := by
    simpa only [List.map_ofFn, List.prod_ofFn, Function.comp_def] using list_marks i (List.ofFn x)
  rw [Fin.prod_univ_succ] at hm
  unfold pathWeightPoly pathWeight
  rw [Finset.prod_mul_distrib]
  calc
    _ = (C (p (x 0)) * ∏ k : Fin n, C (P (x k.castSucc) (x k.succ))) *
        (markVal i (x 0) * ∏ k : Fin n, markVal i (x k.succ)) := by ac_rfl
    _ = _ := by rw [hm, ← map_prod, ← map_mul, C_mul_monomial, mul_one]

lemma rank_path {m n : ℕ} (p : Fin m → ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (x : Fin (n + 1) → Fin m) (j : Fin (n + 1)) :
    rankMass j (pathWeightPoly p P i x) =
      if orderStatistic x j = i then pathWeight p P x else 0 := by
  have hcount (f : Fin m → Bool) : (List.ofFn x).countP f < n + 2 := by
    have h := List.countP_le_length (p := f) (l := List.ofFn x)
    rw [List.length_ofFn] at h
    omega
  rw [path_weight_poly, rank_monomial _ _ _ _ (hcount _) (hcount _)]
  simp only [rank_order x j i]

end OMA

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_228385.main := by
  intro m n p P hp hP q Q j
  classical
  have hq (i k : Fin m) : (q ᵥ* countMarker i) k = C (p k) * markVal i k :=
    Matrix.vecMul_diagonal q (markVal i) k
  have hA (i a b : Fin m) : (Q * countMarker i) a b = C (P a b) * markVal i b :=
    Matrix.mul_diagonal (markVal i) Q a b
  constructor
  · intro i
    dsimp only
    rw [← Matrix.vecMul_vecMul, path_plain, rank_sum]
    unfold pathProbability
    apply Finset.sum_congr rfl
    intro x hx
    simp only [hq, hA]
    by_cases h : orderStatistic x j = i
    · simpa only [pathWeight, pathWeightPoly, h, if_true] using (rank_path p P i x j).symm
    · simpa only [pathWeightPoly, h, if_false] using (rank_path p P i x j).symm
  · intro t
    have hs (i : Fin m) :
        let D := countMarker i
        let A := Q * D
        rankMass j ((q ᵥ* (D * A ^ t.val * stateProjector i * A ^ (n - t.val))) ⬝ᵥ 1) =
          ∑ x : Fin (n + 1) → Fin m,
            if x t = i ∧ orderStatistic x j = i then pathWeight p P x else 0 := by
      dsimp only
      let D := countMarker i
      let A := Q * D
      change rankMass j ((q ᵥ* (D * A ^ t.val * stateProjector i * A ^ (n - t.val))) ⬝ᵥ 1) = _
      rw [show D * A ^ t.val * stateProjector i * A ^ (n - t.val) =
        D * (A ^ t.val * stateProjector i * A ^ (n - t.val)) by simp only [mul_assoc],
        ← Matrix.vecMul_vecMul, stateProjector, path_marked, rank_sum]
      apply Finset.sum_congr rfl
      intro x hx
      dsimp only [D, A]
      simp only [hq, hA]
      change rankMass j (pathWeightPoly p P i x * (if x t = i then 1 else 0)) = _
      by_cases h : x t = i
      · simp only [h, if_true, mul_one, rank_path, true_and]
      · have hz : rankMass j 0 = 0 := (rankLinear j).map_zero
        simp only [h, if_false, mul_zero, hz, false_and]
    dsimp only at hs ⊢
    simp_rw [hs]
    rw [Finset.sum_comm]
    unfold pathProbability
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_eq_single (orderStatistic x j)]
    · by_cases h : x t = orderStatistic x j <;> simp only [pathWeight, h, and_true, if_true, if_false]
    · intro i hi hne
      simp [Ne.symm hne]
    · simp
