import OMAStatements.S_oeis_a349827

open OMA.S_oeis_a349827

lemma oma_pow_le_prod (l : List ℕ) (h : ∀ x ∈ l, 2 ≤ x) : 2 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

lemma oma_sum_affine (l : List ℕ) (h : ∀ x ∈ l, 2 ≤ x) :
    2 ^ l.length * l.sum + 2 * 2 ^ l.length ≤ 2 * l.prod + 2 * l.length * 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ x ∈ l, 2 ≤ x := fun x hx => h x (by simp [hx])
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
    have hbp := Nat.mul_le_mul_left b (oma_pow_le_prod l hl)
    have hs := ih hl
    simp only [List.length_cons, List.prod_cons, List.sum_cons, pow_succ']
    nlinarith only [hbp, hs]

lemma oma_eight (k : ℕ) (h : 8 ≤ k) : 8 * k * k ≤ 3 * 2 ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction j with
  | zero => decide
  | succ j ih =>
    rw [← Nat.add_assoc, pow_succ]
    change 8 * (8+j+1) * (8+j+1) ≤ 3 * (2^(8+j) * 2)
    nlinarith only [ih, Nat.zero_le j, Nat.zero_le (j*j)]

lemma oma_factor_drop (l : List ℕ) (hl : ∀ x ∈ l, 2 ≤ x) (h : 3 ≤ l.length) :
    4 * (l.length * l.sum) ≤ 3 * l.prod + 128 := by
  have ha := oma_sum_affine l hl
  have hp := oma_pow_le_prod l hl
  generalize l.length = k at ha hp h ⊢
  by_cases hk : 8 ≤ k
  · have hr : 2^k * l.sum ≤ 2*k*l.prod := by
      have hh := Nat.mul_le_mul_left (2*(k-1)) hp
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
      simp only [Nat.add_sub_cancel_left] at hh
      nlinarith only [ha, hh]
    have he := Nat.mul_le_mul_right l.prod (oma_eight k hk)
    have hh := Nat.mul_le_mul_left (4*k) hr
    have hb : 2^k * (4*(k*l.sum)) ≤ 2^k * (3*l.prod) := by
      nlinarith only [he,hh]
    have hc : 4*(k*l.sum) ≤ 3*l.prod := Nat.le_of_mul_le_mul_left hb (by positivity)
    omega
  · interval_cases k <;> norm_num at ha hp ⊢ <;> omega

lemma oma_nat_drop {n : ℕ} (hn : n ≠ 0) (hl : 3 ≤ n.primeFactorsList.length) :
    4 * step n ≤ 3 * n + 128 := by
  simpa only [step, Nat.prod_primeFactorsList hn] using
    oma_factor_drop n.primeFactorsList (fun _ hx => (Nat.prime_of_mem_primeFactorsList hx).two_le) hl

lemma oma_factor_cases {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) :
    2 ≤ n.primeFactorsList.length ∧
      (3 ≤ n.primeFactorsList.length ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p*q) := by
  have hprod := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
  have hpr : ∀ p ∈ n.primeFactorsList, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactorsList hp
  generalize n.primeFactorsList = l at hprod hpr ⊢
  rcases l with _ | ⟨p, _ | ⟨q, _ | ⟨r,l⟩⟩⟩
  · simp at hprod
    omega
  · have hp := hpr p (by simp)
    simp at hprod
    exact (hnp (hprod ▸ hp)).elim
  · exact ⟨by simp, Or.inr ⟨p,q,hpr p (by simp),hpr q (by simp),by simpa using hprod.symm⟩⟩
  · exact ⟨by simp, Or.inl (by simp)⟩

lemma oma_step_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : step (p*q) = 2*(p+q) := by
  have h : [p,q].Perm (p*q).primeFactorsList :=
    Nat.primeFactorsList_unique (by simp) (by simpa using And.intro hp hq)
  simp [step, ← h.length_eq, ← h.sum_eq]

lemma oma_long_two {q : ℕ} (hq : 1 < q) (hnq : ¬ q.Prime) : 3 ≤ (2*q).primeFactorsList.length := by
  rw [(Nat.perm_primeFactorsList_mul (by decide : (2:ℕ) ≠ 0) (show q ≠ 0 by omega)).length_eq,
    List.length_append, Nat.primeFactorsList_two, List.length_singleton]
  have hh := (oma_factor_cases hq hnq).1
  omega

lemma oma_two_branch {q : ℕ} (hq : q.Prime) (h : 200 < 2*q) :
    ∃ k : ℕ, step^[k] (2*q) < 2*q := by
  have s1 : step (2*q) = 2*(q+2) := by
    simpa only [Nat.add_comm 2 q] using oma_step_pair (by decide : Nat.Prime 2) hq
  by_cases hp2 : (q+2).Prime
  · have s2 : step^[2] (2*q) = 2*(q+4) := by
      rw [show (2:ℕ) = 1+1 by rfl, Function.iterate_succ_apply, Function.iterate_one, s1,
        oma_step_pair (by decide : Nat.Prime 2) hp2]
      omega
    have hn4 : ¬ (q+4).Prime := by
      have nd (s : ℕ) (hs : s.Prime) (h3 : 3 < s) : s % 3 ≠ 0 := by
        intro ht
        exact (Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero ht) (by decide) h3) hs
      have h0 := nd q hq (by omega)
      have h2 := nd (q+2) hp2 (by omega)
      exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero (by omega : (q+4)%3 = 0))
        (by decide) (by omega)
    refine ⟨3, ?_⟩
    change step^[1+2] (2*q) < 2*q
    rw [Function.iterate_add_apply, Function.iterate_one, s2]
    have hd := oma_nat_drop (by omega : 2*(q+4) ≠ 0) (oma_long_two (by omega) hn4)
    omega
  · refine ⟨2, ?_⟩
    change step^[1+1] (2*q) < 2*q
    rw [Function.iterate_succ_apply, Function.iterate_one, s1]
    have hd := oma_nat_drop (by omega : 2*(q+2) ≠ 0) (oma_long_two (by omega) hp2)
    omega

lemma oma_large {n : ℕ} (hn : 200 < n) (hnp : ¬ n.Prime) : ∃ k : ℕ, step^[k] n < n := by
  rcases (oma_factor_cases (by omega) hnp).2 with hl | ⟨p,q,hp,hq,rfl⟩
  · refine ⟨1, ?_⟩
    rw [Function.iterate_one]
    have hd := oma_nat_drop (by omega) hl
    omega
  · by_cases hp2 : p = 2
    · subst p
      exact oma_two_branch hq hn
    by_cases hq2 : q = 2
    · subst q
      rw [mul_comm p 2] at hn ⊢
      exact oma_two_branch hp hn
    refine ⟨1, ?_⟩
    rw [Function.iterate_one, oma_step_pair hp hq]
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hb : 3*(p+q) ≤ p*q+9 := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp3
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hq3
      nlinarith only [Nat.zero_le (a*b)]
    omega

def oma_end (n : ℕ) : Bool := decide (Nat.Prime n) || [0, 27, 30, 28, 33].contains n

def oma_run (n : ℕ) : ℕ → Bool
  | 0 => oma_end n
  | k+1 => oma_end n || oma_run (step n) k

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma oma_checked : (List.range 201).all (fun n => oma_run n 30) = true := by
  decide +kernel

lemma oma_end_true {n : ℕ} (h : oma_end n = true) : terminal n := by
  simp [oma_end] at h
  unfold terminal
  tauto

lemma oma_run_true (k n : ℕ) (h : oma_run n k = true) :
    ∃ j : ℕ, terminal (step^[j] n) := by
  induction k generalizing n with
  | zero => exact ⟨0, by simpa only [Function.iterate_zero_apply] using oma_end_true h⟩
  | succ k ih =>
    rw [oma_run, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, by simpa only [Function.iterate_zero_apply] using oma_end_true h⟩
    · obtain ⟨j,hj⟩ := ih _ h
      exact ⟨j+1, by simpa only [Function.iterate_succ_apply] using hj⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a349827.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 200
    · exact oma_run_true 30 n (List.all_eq_true.mp oma_checked n (List.mem_range.mpr (by omega)))
    by_cases hp : n.Prime
    · exact ⟨0, Or.inr (Or.inl hp)⟩
    obtain ⟨k,hk⟩ := oma_large (by omega) hp
    obtain ⟨j,hj⟩ := ih _ hk
    exact ⟨j+k, by simpa only [Function.iterate_add_apply] using hj⟩
