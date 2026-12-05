import OMAStatements.S_mo_437509

open OMA.S_mo_437509 Polynomial
open scoped BigOperators
namespace A347

abbrev A (w : List Bool) := aBits w.length w

theorem clearZeros (t : ℕ) (u : List Bool) :
    clearFirst (List.replicate t false ++ true :: u) = List.replicate (t+1) false ++ u := by
  induction t with
  | zero => rfl
  | succ t ih => simpa only [List.replicate_succ, List.cons_append, clearFirst] using congrArg (List.cons false) ih

theorem clearLen (w : List Bool) : (clearFirst w).length = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [clearFirst, ih]

theorem aFalse (w : List Bool) (h : true ∈ w) : A (false :: w) = A w + A (clearFirst w) := by
  simp only [A, List.length_cons, aBits, if_pos h, clearLen]

theorem aZeros (t : ℕ) : A (List.replicate t false) = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hm : true ∉ List.replicate t false := by simp
    simpa only [List.replicate_succ, A, List.length_cons, aBits, if_neg hm, add_zero] using ih

theorem aSum (t : ℕ) (u : List Bool) :
    A (List.replicate t false ++ true :: u) = ∑ j ∈ Finset.range (t+1), A (List.replicate j false ++ u) := by
  induction t with
  | zero => simp [A, aBits]
  | succ t ih =>
    rw [List.replicate_succ, List.cons_append, aFalse _ (List.mem_append_right _ List.mem_cons_self),
      clearZeros, ih, Finset.sum_range_succ _ (t+1)]

theorem aOnes (x t : ℕ) : A (List.replicate t false ++ List.replicate x true) = (x+t).choose t := by
  induction x generalizing t with
  | zero => simpa using aZeros t
  | succ x ih =>
    rw [List.replicate_succ, aSum]
    simp only [ih]
    induction t with
    | zero => simp
    | succ t ht =>
      rw [Finset.sum_range_succ, ht]
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        (Nat.choose_succ_succ (x+1+t) t).symm

def S : List Bool → ℕ → ℕ → ℕ
  | [], x, t => (x+t+1).choose (t+1)
  | true::l, x, t => S l x (t+1)
  | false::l, x, t => ∑ j ∈ Finset.range (t+1), S l x j

def tailBits (l : List Bool) (x : ℕ) := l.map (fun b => !b) ++ [false] ++ List.replicate x true

theorem prefixFalse (t : ℕ) (u : List Bool) :
    List.replicate t false ++ false :: u = List.replicate (t+1) false ++ u := by
  induction t with
  | zero => rfl
  | succ t ih => simpa only [List.replicate_succ, List.cons_append] using congrArg (List.cons false) ih

theorem seqA (l : List Bool) (x t : ℕ) : A (List.replicate t false ++ tailBits l x) = S l x t := by
  induction l generalizing t with
  | nil =>
    change A (List.replicate t false ++ false :: List.replicate x true) = _
    rw [prefixFalse, aOnes]
    simp [S, Nat.add_assoc]
  | cons b l ih =>
    cases b with
    | false =>
      change A (List.replicate t false ++ true :: tailBits l x) = S (false :: l) x t
      simp [aSum, ih, S]
    | true =>
      change A (List.replicate t false ++ false :: tailBits l x) = _
      rw [prefixFalse, ih]
      rfl

theorem seqZero0 (d : ℕ) (u : List Bool) (x : ℕ) : S (List.replicate d false ++ u) x 0 = S u x 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simpa [List.replicate_succ, S] using ih

theorem seqZero1 (d : ℕ) (u : List Bool) (x : ℕ) : S (List.replicate d false ++ u) x 1 = d*S u x 0 + S u x 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, List.cons_append, S, Finset.sum_range_succ, Finset.sum_range_one, seqZero0, ih]
    ring

theorem fillInfo (l : List Bool) (x : ℕ) :
    (fillRun l = l ∧ ∀ t : ℕ, (l.count true+t+2)*S l x (t+1) = (l.count true+t+2)*S l x t + x*S l x t) ∨
    ((fillRun l).count true = l.count true+1 ∧ ∀ t : ℕ, S l x (t+1) = S l x t + S (fillRun l) x t) := by
  induction l with
  | nil =>
    left
    refine ⟨rfl, fun t => ?_⟩
    simp only [List.count_nil, zero_add, S]
    rw [← Nat.add_mul]
    have hh := Nat.add_one_mul_choose_eq (x+t+1) (t+1)
    rw [show x+(t+1)+1 = x+t+1+1 by omega]
    calc
      (t+2)*((x+t+1+1).choose (t+2)) = (x+t+1+1)*((x+t+1).choose (t+1)) := by simpa [Nat.mul_comm] using hh.symm
      _ = _ := by ring
  | cons b l ih =>
    cases b with
    | false =>
      right
      refine ⟨by simp [fillRun], fun t => ?_⟩
      simp only [fillRun, S]
      rw [Finset.sum_range_succ]
    | true =>
      rcases ih with ⟨he, hs⟩ | ⟨he, hs⟩
      · left
        refine ⟨by simp [fillRun, he], fun t => ?_⟩
        simpa [List.count_cons, S, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hs (t+1)
      · right
        refine ⟨by simp [fillRun, he], fun t => ?_⟩
        simpa [fillRun, S] using hs (t+1)

def E (p : Polynomial ℕ) (x d : ℕ) := ∑ j ∈ Finset.range (d+1), x^(d-j)*p.coeff j

theorem ePad {p : Polynomial ℕ} {x d : ℕ} (h : p.coeff (d+1) = 0) : E p x (d+1) = x * E p x d := by
  unfold E
  rw [Finset.sum_range_succ, h, mul_zero, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [show d+1-j = (d-j)+1 by omega, pow_succ]
  ring

theorem stepCoeff (p q : Polynomial ℕ) (c j : ℕ) :
    (C c * X * p + q).coeff (j+1) = c * p.coeff j + q.coeff (j+1) := by
  rw [mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul]

theorem eShift (p : Polynomial ℕ) (x d c : ℕ) :
    E (C c * X * p) x (d+1) = c * E p x d := by
  calc
    _ = (∑ j ∈ Finset.range (d+1), x^(d+1-(j+1))*(C c * X * p).coeff (j+1)) +
        x^(d+1-0)*(C c * X * p).coeff 0 :=
      Finset.sum_range_succ' (fun j => x^(d+1-j)*(C c * X * p).coeff j) (d+1)
    _ = _ := by
      simp only [mul_assoc (C c), coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero, coeff_X_mul]
      rw [E, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [show d+1-(j+1) = d-j by omega]
      ring

theorem eStep (p q : Polynomial ℕ) (x d c : ℕ) :
    E (C c * X * p + q) x (d+1) = c * E p x d + E q x (d+1) := by
  have h (a b : Polynomial ℕ) : E (a+b) x (d+1) = E a x (d+1) + E b x (d+1) := by
    simp only [E, coeff_add, Nat.mul_add, Finset.sum_add_distrib]
  rw [h, eShift]

theorem eReindex (p : Polynomial ℕ) (x d : ℕ) : E p x d = ∑ k ∈ Finset.Icc 1 (d+1), x^(k-1)*p.coeff (d+1-k) := by
  unfold E
  refine Finset.sum_bij (fun j _ => d+1-j) ?_ ?_ ?_ ?_
  · intro j hj
    have := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i hi j hj he
    have := Finset.mem_range.mp hi
    have := Finset.mem_range.mp hj
    omega
  · intro k hk
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hk
    exact ⟨d+1-k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    have := Finset.mem_range.mp hj
    rw [show d+1-j-1 = d-j by omega, show d+1-(d+1-j) = j by omega]

noncomputable def P (w : List Bool) := row w.length w

theorem fillRunLen (l : List Bool) : (fillRun l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [fillRun, ih]

theorem fillLen (l : List Bool) : (fill l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [fill, ih, fillRunLen]

theorem splitZeros (l : List Bool) : (∃ d, l = List.replicate d false) ∨
    ∃ d u, l = List.replicate d false ++ true::u := by
  induction l with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons b l ih =>
    cases b with
    | true => exact Or.inr ⟨0, l, rfl⟩
    | false =>
      rcases ih with ⟨d, rfl⟩ | ⟨d, u, rfl⟩
      · exact Or.inl ⟨d+1, rfl⟩
      · exact Or.inr ⟨d+1, u, rfl⟩

theorem countPrefix (d : ℕ) (u : List Bool) : (List.replicate d false ++ u).count true = u.count true := by
  induction d with
  | zero => rfl
  | succ d ih => simpa [List.replicate_succ] using ih

theorem gapPrefix (d : ℕ) (u : List Bool) : ((List.replicate d false ++ u).takeWhile (fun b => !b)).length = d + (u.takeWhile (fun b => !b)).length := by
  induction d with
  | zero => simp
  | succ d ih => simp [List.replicate_succ, Nat.add_right_comm]

theorem fillPrefix (d : ℕ) (u : List Bool) : fill (List.replicate d false ++ u) = List.replicate d false ++ fill u := by
  induction d with
  | zero => rfl
  | succ d ih => simp [List.replicate_succ, fill, ih]

theorem rowPrefix (d : ℕ) (u : List Bool) : P (List.replicate d false ++ u) = P u := by
  induction d with
  | zero => rfl
  | succ d ih => simpa [List.replicate_succ, P, row] using ih

theorem rowStep (w : List Bool) : P (true :: w) =
    C ((w.count true+2)*((w.takeWhile (fun b => !b)).length+1)) * X * P w + P (fill w) := by
  simp only [P, List.length_cons, row, fillLen]

theorem rowBase : P [] = 1 + X := rfl

theorem baseCoeff {j : ℕ} (h : 1 < j) : (P []).coeff j = 0 := by
  rw [rowBase, coeff_add, coeff_one, coeff_X]
  simp [show j ≠ 0 by omega, show 1 ≠ j by omega]

theorem baseE (x : ℕ) : E (P []) x 1 = x+1 := by
  simp [E, rowBase, Finset.sum_range_succ, coeff_add, coeff_one, coeff_X]

theorem rowCorrect (e : ℕ) : ∀ (l : List Bool), l.length = e → ∀ x : ℕ,
    (∀ j, l.count true+2 < j → (P (true::l)).coeff j = 0) ∧
    (l.count true+2).factorial * S l x 1 = E (P (true::l)) x (l.count true+2) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro l he x
    rcases splitZeros l with ⟨d, rfl⟩ | ⟨d, u, rfl⟩
    · have hc : (List.replicate d false).count true = 0 := by simpa using countPrefix d []
      have hg : ((List.replicate d false).takeWhile (fun b => !b)).length = d := by simpa using gapPrefix d []
      have hf : fill (List.replicate d false) = List.replicate d false := by simpa [fill] using fillPrefix d []
      have hp : P (List.replicate d false) = P [] := by simpa using rowPrefix d []
      rw [rowStep, hc, hg, hf, hp, zero_add]
      constructor
      · intro j hj
        cases j with
        | zero => omega
        | succ j => rw [stepCoeff, baseCoeff (by omega), baseCoeff (by omega), mul_zero, add_zero]
      · rw [eStep (d := 1), ePad (d := 1) (baseCoeff (by decide)), baseE]
        have hseq := seqZero1 d [] x
        rw [List.append_nil] at hseq
        rw [hseq]
        simp only [S, Nat.add_zero, Nat.zero_add, Nat.choose_one_right]
        change 2*(d*(x+1)+(x+1+1).choose 2) = 2*(d+1)*(x+1)+x*(x+1)
        have hchoose : 2*(x+1+1).choose 2 = (x+1+1)*(x+1) := by
          simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq (x+1) 1).symm
        rw [Nat.mul_add, hchoose]
        ring
    · have hlen : u.length < e := by simp at he; omega
      obtain ⟨hb, hv⟩ := ih u.length hlen u rfl x
      obtain ⟨hbf, hvf⟩ := ih (fillRun u).length (by simpa [fillRunLen] using hlen) (fillRun u) rfl x
      have hc : (List.replicate d false ++ true::u).count true = u.count true+1 := by
        rw [countPrefix]
        simp
      have hrow : P (true :: (List.replicate d false ++ true::u)) =
          C ((u.count true+3)*(d+1)) * X * P (true::u) + P (true::fillRun u) := by
        rw [rowStep]
        simp [hc, fillPrefix, rowPrefix, fill, Nat.add_assoc]
      have hinfo := fillInfo u x
      have hweight : (fillRun u).count true ≤ u.count true+1 := by
        rcases hinfo with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; omega
        · rw [h]
      rw [hc, hrow]
      constructor
      · intro j hj
        cases j with
        | zero => omega
        | succ j => rw [stepCoeff, hb _ (by omega), hbf _ (by omega), mul_zero, zero_add]
      · have hseq : S (List.replicate d false ++ true::u) x 1 = d*S u x 1 + S u x 2 := by
          rw [seqZero1]
          rfl
        rw [show u.count true+1+2 = (u.count true+2)+1 by omega, hseq, eStep, ← hv, Nat.factorial_succ (u.count true+2)]
        rcases hinfo with ⟨hfill, hdiff⟩ | ⟨hfill, hdiff⟩
        · rw [hfill, ePad (hb _ (by omega)), ← hv]
          have hh := hdiff 1
          rw [show u.count true+1+2 = u.count true+2+1 by omega] at hh
          rw [Nat.mul_add, show (u.count true+2+1)*(u.count true+2).factorial*S u x 2 =
            (u.count true+2).factorial*((u.count true+2+1)*S u x 2) by ring, hh]
          ring
        · rw [hfill, show u.count true+1+2 = u.count true+2+1 by omega] at hvf
          rw [← hvf, Nat.factorial_succ (u.count true+2), hdiff 1]
          ring

end A347

open A347

theorem OMA.solution : type_of% @OMA.S_mo_437509.main := by
  intro n m hn
  let l := lowBits (Nat.log2 n) n
  dsimp only
  change (A (List.replicate 1 false ++ tailBits l (m+1)) : ℚ) =
    (1 / (((true::l).count true+1).factorial : ℚ)) *
      (∑ k ∈ Finset.Icc 1 ((true::l).count true+2), ((m+1 : ℕ) : ℚ)^(k-1)*((P (true::l)).coeff ((true::l).count true+2-k) : ℚ))
  rw [seqA, show (true::l).count true = l.count true+1 by simp,
    show l.count true+1+1 = l.count true+2 by omega, show l.count true+1+2 = l.count true+3 by omega,
    one_div, ← div_eq_inv_mul]
  apply (eq_div_iff (by positivity)).2
  rw [mul_comm]
  have h := (rowCorrect l.length l rfl (m+1)).2
  rw [eReindex] at h
  exact_mod_cast h
