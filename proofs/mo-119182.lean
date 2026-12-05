import OMAStatements.S_mo_119182

/-!
# Asymptotics of system of linear equations

Source: https://mathoverflow.net/questions/119182
Credit: @tbarton16

For each integer n ≥ 2, M(p) is defined for 1 ≤ p ≤ n − 1 and N(p) is
defined for 0 ≤ p ≤ n − 2. A solution is a pair of real-valued functions
on these ranges satisfying the following equations, with all coefficients
computed in the reals:

* For 2 ≤ p ≤ n − 1,
  M(p) = 1 + ((n − p − 1)/n) M(n − 1) + (2/n) N(p − 1)
  + ((p − 1)/n) M(p − 1).
* For 1 ≤ p ≤ n − 2,
  N(p) = 1 + ((n − p − 1)/n) M(n − 1) + (p/n) N(p − 1).
* M(1) = 1 + ((n − 2)/n) M(n − 1) + (2/n) N(0).
* N(0) = 1 + ((n − 1)/n) M(n − 1).

For n = 2 the system gives M(1) = 4, and for n = 3 it gives
M(2) = 33/5. The cross-post plots the values up to n = 10000 and reports
a least-squares fit of roughly 0.7 n^1.49 + 301. Computations up to
n = 1000000 suggest the claim to prove: for solutions of this system,
M(n − 1) is Θ(n^(3/2)) as n tends to infinity.

Both functions are stored on `Fin (n - 1)`: index i represents M(i + 1)
for M and N(i) for N. The terminal-value sequence is extended by zero
at n = 0 and n = 1 only to give it domain ℕ for the asymptotic statement.
-/

namespace Src.S_mo_119182

def IsSolution (n : ℕ) (hn : 2 ≤ n) (M N : Fin (n - 1) → ℝ) : Prop :=
  let last : ℝ := M ⟨n - 2, by omega⟩
  (∀ (p : ℕ) (hlo : 2 ≤ p) (hhi : p ≤ n - 1),
    M ⟨p - 1, by omega⟩ =
      1 + (((n : ℝ) - (p : ℝ) - 1) / (n : ℝ)) * last
        + ((2 : ℝ) / (n : ℝ)) * N ⟨p - 1, by omega⟩
        + (((p : ℝ) - 1) / (n : ℝ)) * M ⟨p - 2, by omega⟩) ∧
  (∀ (p : ℕ) (hlo : 1 ≤ p) (hhi : p ≤ n - 2),
    N ⟨p, by omega⟩ =
      1 + (((n : ℝ) - (p : ℝ) - 1) / (n : ℝ)) * last
        + ((p : ℝ) / (n : ℝ)) * N ⟨p - 1, by omega⟩) ∧
  (M ⟨0, by omega⟩ =
    1 + (((n : ℝ) - 2) / (n : ℝ)) * last
      + ((2 : ℝ) / (n : ℝ)) * N ⟨0, by omega⟩) ∧
  (N ⟨0, by omega⟩ = 1 + (((n : ℝ) - 1) / (n : ℝ)) * last)

def Claim : Prop :=
    ∀ (M N : (n : ℕ) → Fin (n - 1) → ℝ),
      (∀ (n : ℕ) (hn : 2 ≤ n), IsSolution n hn (M n) (N n)) →
      Asymptotics.IsTheta Filter.atTop
        (fun n : ℕ => if hn : 2 ≤ n then M n ⟨n - 2, by omega⟩ else 0)
        (fun n : ℕ => Real.rpow (n : ℝ) (3 / 2 : ℝ)) 

end Src.S_mo_119182


noncomputable def nterm (n i : ℕ) : ℝ := (n : ℝ) ^ i / (Nat.factorial i : ℝ)
noncomputable def nS (n p : ℕ) : ℝ := ∑ i ∈ Finset.range (p + 1), nterm n i
noncomputable def nT (n p : ℕ) : ℝ := ((p : ℝ) + 1 - n) * nS n p + n * nterm n p

lemma nterm_succ (n p : ℕ) : ((p : ℝ) + 1) * nterm n (p + 1) = (n : ℝ) * nterm n p := by
  unfold nterm
  have hfac : ((Nat.factorial (p + 1) : ℕ) : ℝ) = ((p : ℝ) + 1) * (Nat.factorial p : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfac]
  have hp1 : ((p : ℝ) + 1) ≠ 0 := by positivity
  have hfp : ((Nat.factorial p : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma nS_succ (n p : ℕ) : nS n (p + 1) = nS n p + nterm n (p + 1) := by
  unfold nS
  rw [Finset.sum_range_succ]

lemma nT_succ (n p : ℕ) : nT n (p + 1) = nT n p + nS n (p + 1) := by
  unfold nT
  rw [nS_succ]
  have ha := nterm_succ n p
  push_cast
  linear_combination ha

lemma solution_relation {n : ℕ} (hn : 2 ≤ n) {M N : Fin (n - 1) → ℝ}
    (hsol : Src.S_mo_119182.IsSolution n hn M N) :
    2 * (M ⟨n - 2, by omega⟩ - (n : ℝ)) * nT n (n - 2) =
      (n : ℝ) ^ 2 * nS n (n - 2) := by
  dsimp [Src.S_mo_119182.IsSolution] at hsol
  obtain ⟨hM, hN, hM1, hN0⟩ := hsol
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℕ)<2) hn)
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
  set L := M ⟨n - 2, by omega⟩ with hL
  have Nform : ∀ p : ℕ, ∀ hp : p ≤ n - 2,
      N ⟨p, by omega⟩ = L + (n - L) * ((p.factorial : ℝ) / (n : ℝ) ^ (p + 1)) * nS n p := by
    intro p
    induction p with
    | zero =>
        intro hp
        rw [hN0]
        simp [nS, nterm]
        field_simp [hn0]
        ring
    | succ p ih =>
        intro hp
        have hp' : p ≤ n - 2 := by omega
        have ih' := ih hp'
        have hrec := hN (p + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hrec
        rw [hrec, ih', nS_succ]
        unfold nterm
        have hfac : ((Nat.factorial (p + 1) : ℕ) : ℝ) = ((p : ℝ) + 1) * (Nat.factorial p : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        have hfp : ((Nat.factorial p : ℕ) : ℝ) ≠ 0 := by positivity
        have ha := nterm_succ n p
        unfold nterm at ha
        rw [hfac]
        push_cast
        field_simp [hn0, hfp]
        ring
  have Mform : ∀ p : ℕ, ∀ hp1 : 1 ≤ p, ∀ hp : p ≤ n - 1,
      M ⟨p - 1, by omega⟩ =
        L + ((p - 1).factorial : ℝ) / (n : ℝ) ^ (p - 1) * nS n (p - 1)
          + 2 * (n - L) * ((p - 1).factorial : ℝ) / (n : ℝ) ^ (p + 1) * nT n (p - 1) := by
    intro p hp1
    induction p, hp1 using Nat.le_induction with
    | base =>
        intro hp
        rw [hM1, hN0]
        simp [nS, nT, nterm]
        field_simp [hn0]
        ring
    | succ p hp1 ih =>
        intro hp
        obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
        have hsub : q + 1 + 1 - 2 = q := by omega
        simp only [Nat.add_sub_cancel, Nat.succ_sub_one, Nat.succ_eq_add_one, hsub] at ih ⊢
        have hp' : q + 1 ≤ n - 1 := by omega
        have ih' := ih hp'
        have hpN : q + 1 ≤ n - 2 := by omega
        have Nf := Nform (q + 1) hpN
        have hrec := hM (q + 1 + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel, hsub] at hrec
        rw [hrec, ih', Nf]
        rw [nS_succ, nT_succ, nS_succ]
        unfold nterm
        have hfac : ((Nat.factorial (q + 1) : ℕ) : ℝ) = ((q : ℝ) + 1) * (Nat.factorial q : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        have hfq : ((Nat.factorial q : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hfac]
        push_cast
        field_simp [hn0, hfq]
        ring
  have hMf := Mform (n - 1) (by omega) (le_refl _)
  have hidx : n - 1 - 1 = n - 2 := by omega
  simp only [hidx] at hMf
  have hn1 : n - 1 + 1 = n := by omega
  simp only [← hL, hn1] at hMf
  have hfac : ((Nat.factorial (n - 2) : ℕ) : ℝ) ≠ 0 := by positivity
  have hcancel : 0 = ((n - 2).factorial : ℝ) / (n : ℝ) ^ (n - 2) * nS n (n - 2)
      + 2 * (n - L) * ((n - 2).factorial : ℝ) / (n : ℝ) ^ n * nT n (n - 2) := by
    linarith [hMf]
  field_simp [hn0, hfac] at hcancel
  simp only [zero_mul] at hcancel
  have hbracket : nS n (n - 2) * (n : ℝ) ^ n + (n : ℝ) ^ (n - 2) * 2 * (n - L) * nT n (n - 2) = 0 := by
    have := hcancel.symm
    exact (mul_eq_zero.mp this).resolve_left hfac
  have hpow : (n : ℝ) ^ (n - 2) ≠ 0 := pow_ne_zero _ hn0
  have hsplit : (n : ℝ) ^ n = (n : ℝ) ^ (n - 2) * (n : ℝ) ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit] at hbracket
  have hfact : (n : ℝ) ^ (n - 2) * (nS n (n - 2) * (n : ℝ) ^ 2 + 2 * (n - L) * nT n (n - 2)) = 0 := by
    calc
      (n : ℝ) ^ (n - 2) * (nS n (n - 2) * (n : ℝ) ^ 2 + 2 * (n - L) * nT n (n - 2)) =
          nS n (n - 2) * ((n : ℝ) ^ (n - 2) * (n : ℝ) ^ 2) + (n : ℝ) ^ (n - 2) * 2 * (n - L) * nT n (n - 2) := by ring
      _ = 0 := hbracket
  have hinner := (mul_eq_zero.mp hfact).resolve_left hpow
  nlinarith [hinner]

lemma sum_inv_sq_le {m k : ℕ} (hm : 2 ≤ m) (h : m ≤ k) :
    ∑ j ∈ Finset.Ico m (k + 1), (1 : ℝ) / (j : ℝ) ^ 2 ≤
      1 / ((m : ℝ) - 1) - 1 / (k : ℝ) := by
  induction k, h using Nat.le_induction with
  | base =>
      rw [Finset.sum_Ico_succ_top (le_refl m)]
      simp only [Finset.Ico_self, Finset.sum_empty, zero_add]
      have hmR : (1 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (1:ℕ)<2) hm)
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
      have hden : (0:ℝ) < m * (m - 1) := by
        have hm1pos : (0:ℝ) < m - 1 := by linarith
        positivity
      have h1 : (1:ℝ) / m ^ 2 ≤ 1 / (m * (m - 1)) := by
        apply div_le_div_of_nonneg_left (by norm_num) hden
        nlinarith
      have h2 : (1:ℝ) / (m - 1) - 1 / m = 1 / (m * (m - 1)) := by
        field_simp [hm0, hm1]
        ring
      rw [h2]
      exact h1
  | succ k h ih =>
      have hkk : m ≤ k + 1 := le_trans h (Nat.le_succ k)
      rw [Finset.sum_Ico_succ_top hkk]
      have hkR : (0 : ℝ) < k := by
        have : 0 < k := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0:ℕ)<2) hm) h
        exact_mod_cast this
      have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkR
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hterm : (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
        field_simp [hk0, hk1]
        nlinarith
      push_cast at ih ⊢
      linarith

noncomputable def nP (n k j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, ((k - i : ℕ) : ℝ) / (n : ℝ)

lemma ratio_lemma {n k j : ℕ} (hn : (n : ℝ) ≠ 0) (hjk : j ≤ k) :
    nterm n (k - j) = nterm n k * nP n k j := by
  induction j with
  | zero => simp [nP]
  | succ j ih =>
      have hjk' : j ≤ k := le_trans (Nat.le_succ j) hjk
      have ih' := ih hjk'
      have hpos : 0 < k - j := by omega
      have hsucc : k - (j + 1) + 1 = k - j := by omega
      have hterm := nterm_succ n (k - (j + 1))
      rw [hsucc] at hterm
      have hkjR : ((k - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hpos)
      have hcast : ((k - (j + 1) : ℕ) : ℝ) + 1 = ((k - j : ℕ) : ℝ) := by
        have := congrArg (fun x : ℕ => (x : ℝ)) hsucc
        push_cast at this
        linarith
      rw [hcast] at hterm
      have hstep : nterm n (k - (j + 1)) = ((k - j : ℕ) : ℝ) / (n : ℝ) * nterm n (k - j) := by
        field_simp [hn, hkjR]
        linarith [hterm]
      rw [hstep, ih']
      unfold nP
      rw [Finset.prod_range_succ]
      ring

lemma A_eq_sum {n k : ℕ} (hn : (n : ℝ) ≠ 0) :
    nS n k / nterm n k = ∑ j ∈ Finset.range (k + 1), nP n k j := by
  have hak : nterm n k ≠ 0 := by
    unfold nterm
    exact div_ne_zero (pow_ne_zero _ hn) (by positivity)
  have hS : nS n k = ∑ j ∈ Finset.range (k + 1), nterm n (k - j) := by
    unfold nS
    rw [← Finset.sum_range_reflect (fun i => nterm n i) (k + 1)]
    apply Finset.sum_congr rfl
    intro i hi
    congr 2
  rw [hS, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by
    have := Finset.mem_range.mp hj
    omega
  rw [ratio_lemma hn hjk]
  field_simp [hak]

lemma sum_range_id_real (j : ℕ) :
    (∑ i ∈ Finset.range j, (i : ℝ)) = (j : ℝ) * ((j : ℝ) - 1) / 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

lemma sum_range_add_two_real (j : ℕ) :
    (∑ i ∈ Finset.range j, ((i : ℝ) + 2)) = ((j : ℝ) ^ 2 + 3 * j) / 2 := by
  rw [Finset.sum_add_distrib, sum_range_id_real]
  simp
  ring

lemma factor_eq {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n - 2) :
    ((n - 2 - i : ℕ) : ℝ) / (n : ℝ) = 1 - ((i : ℝ) + 2) / (n : ℝ) := by
  have hsum : n - 2 - i + (i + 2) = n := by omega
  have hcast := congrArg (fun x : ℕ => (x : ℝ)) hsum
  push_cast at hcast
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn0]
  linarith

lemma nP_le_exp {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2) :
    nP n (n - 2) j ≤ Real.exp (-(j : ℝ) ^ 2 / (2 * n)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnpos : (0 : ℝ) < n := by positivity
  unfold nP
  have hfactor : ∀ i ∈ Finset.range j, ((n - 2 - i : ℕ) : ℝ) / (n : ℝ) = 1 - ((i : ℝ) + 2) / (n : ℝ) := by
    intro i hi
    apply factor_eq hn
    have := Finset.mem_range.mp hi
    omega
  have hprod_le : (∏ i ∈ Finset.range j, ((n - 2 - i : ℕ) : ℝ) / (n : ℝ)) ≤
      ∏ i ∈ Finset.range j, Real.exp (-(((i : ℝ) + 2) / (n : ℝ))) := by
    apply Finset.prod_le_prod
    · intro i hi
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · intro i hi
      rw [hfactor i hi]
      exact Real.one_sub_le_exp_neg _
  refine le_trans hprod_le ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hsum := sum_range_add_two_real j
  have hdiv : (∑ i ∈ Finset.range j, -(((i : ℝ) + 2) / (n : ℝ))) =
      -(∑ i ∈ Finset.range j, ((i : ℝ) + 2)) / (n : ℝ) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
  rw [hdiv, hsum]
  have hnum : (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 + 3 * j := by
    have := Nat.cast_nonneg (α := ℝ) j
    nlinarith
  have hdivle : (j : ℝ) ^ 2 / (2 * n) ≤ ((j : ℝ) ^ 2 + 3 * j) / (2 * n) := by
    apply div_le_div_of_nonneg_right hnum
    positivity
  have heq : -(((j : ℝ) ^ 2 + 3 * j) / 2) / (n : ℝ) = -((j : ℝ) ^ 2 + 3 * j) / (2 * n) := by ring
  rw [heq, neg_div, neg_div]
  linarith

lemma one_sub_sum_le_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.prod_insert has]
      have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
      have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      have hi' : 1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) :=
        ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi)) (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
      have h1a : 0 ≤ 1 - f a := by linarith
      have hmul := mul_le_mul_of_nonneg_left hi' h1a
      have haS := mul_nonneg ha0 hs0
      nlinarith

lemma nP_nonneg {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2) : 0 ≤ nP n (n - 2) j := by
  unfold nP
  apply Finset.prod_nonneg
  intro i hi
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma nP_le_one {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2) : nP n (n - 2) j ≤ 1 := by
  unfold nP
  apply Finset.prod_le_one
  · intro i hi
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro i hi
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    have := Finset.mem_range.mp hi
    have : (n - 2 - i : ℕ) ≤ n := by omega
    exact_mod_cast this

lemma nP_lower {n m j : ℕ} (hn : 2 ≤ n) (hm : m = Nat.sqrt n) (hm1 : 1 ≤ (m : ℝ))
    (hj : j ≤ m / 4) (hj2 : j ≤ n - 2) :
    (1 : ℝ) / 2 ≤ nP n (n - 2) j := by
  have hnpos : (0 : ℝ) < n := by positivity
  have hjm : (j : ℝ) ≤ (m : ℝ) / 4 := by
    have h1 : (j : ℝ) ≤ ((m / 4 : ℕ) : ℝ) := by exact_mod_cast hj
    have h2 : ((m / 4 : ℕ) : ℝ) ≤ (m : ℝ) / 4 := Nat.cast_div_le
    linarith
  have hm2 : (m : ℝ) ^ 2 ≤ n := by
    have := Nat.sqrt_le' n
    rw [← hm] at this
    exact_mod_cast this
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjsq : (j : ℝ) ^ 2 ≤ ((m : ℝ) / 4) ^ 2 := pow_le_pow_left₀ hj0 hjm 2
  have hsum_le : (j : ℝ) ^ 2 + 3 * j ≤ n := by
    nlinarith
  have hf0 : ∀ i ∈ Finset.range j, 0 ≤ ((i : ℝ) + 2) / (n : ℝ) := by
    intro i hi
    positivity
  have hf1 : ∀ i ∈ Finset.range j, ((i : ℝ) + 2) / (n : ℝ) ≤ 1 := by
    intro i hi
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    have hir := Finset.mem_range.mp hi
    have : (i : ℕ) + 2 ≤ n := by omega
    exact_mod_cast this
  have hprod := one_sub_sum_le_prod hf0 hf1
  have hPeq : nP n (n - 2) j = ∏ i ∈ Finset.range j, (1 - ((i : ℝ) + 2) / (n : ℝ)) := by
    unfold nP
    apply Finset.prod_congr rfl
    intro i hi
    apply factor_eq hn
    have := Finset.mem_range.mp hi
    omega
  have hsumf : (∑ i ∈ Finset.range j, ((i : ℝ) + 2) / (n : ℝ)) =
      ((j : ℝ) ^ 2 + 3 * j) / 2 / (n : ℝ) := by
    rw [← Finset.sum_div, sum_range_add_two_real]
  have hbound : ((j : ℝ) ^ 2 + 3 * j) / 2 / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hnpos]
    nlinarith
  rw [hPeq]
  rw [hsumf] at hprod
  linarith

lemma A_lower {n m : ℕ} (hn : 2 ≤ n) (hlarge : 16 ≤ n) (hm : m = Nat.sqrt n) :
    (m : ℝ) / 8 ≤ nS n (n - 2) / nterm n (n - 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hm1 : (1 : ℝ) ≤ m := by
    have : 4 ≤ m := by
      rw [hm]
      exact Nat.le_sqrt.2 (by norm_num; omega)
    exact_mod_cast (le_trans (by norm_num : (1:ℕ)≤4) this)
  have hmself : m ≤ n := by rw [hm]; exact Nat.sqrt_le_self n
  have hq2 : m / 4 ≤ n - 2 := by omega
  rw [A_eq_sum hn0]
  let q := m / 4
  have hsub : Finset.range (q + 1) ⊆ Finset.range (n - 2 + 1) := by
    apply Finset.range_subset_range.mpr
    omega
  have hlow : ∀ j ∈ Finset.range (q + 1), (1 : ℝ) / 2 ≤ nP n (n - 2) j := by
    intro j hj
    apply nP_lower hn hm hm1 _ _
    · have := Finset.mem_range.mp hj
      omega
    · have := Finset.mem_range.mp hj
      omega
  have hsum_low : ∑ j ∈ Finset.range (q + 1), (1 : ℝ) / 2 ≤
      ∑ j ∈ Finset.range (q + 1), nP n (n - 2) j := by
    apply Finset.sum_le_sum
    intro j hj
    exact hlow j hj
  have hsubset_sum : ∑ j ∈ Finset.range (q + 1), nP n (n - 2) j ≤
      ∑ j ∈ Finset.range (n - 2 + 1), nP n (n - 2) j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro j hj hjn
    apply nP_nonneg hn
    have := Finset.mem_range.mp hj
    omega
  have hdm : 4 * (m / 4) + m % 4 = m := Nat.div_add_mod m 4
  have hmod : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hlt : m < 4 * (q + 1) := by
    dsimp [q]
    omega
  have hltR : (m : ℝ) < 4 * ((q : ℝ) + 1) := by
    have := hlt
    exact_mod_cast this
  have hsum_const : ∑ j ∈ Finset.range (q + 1), (1 : ℝ) / 2 = ((q : ℝ) + 1) / 2 := by
    simp
    ring
  rw [hsum_const] at hsum_low
  have : (m : ℝ) / 8 ≤ ((q : ℝ) + 1) / 2 := by linarith
  linarith

lemma tail_term_bound {n m j : ℕ} (hn : 2 ≤ n) (hmpos : 0 < (m : ℝ))
    (hj : j ∈ Finset.Ico m (n - 1)) :
    nP n (n - 2) j ≤ 8 * (n : ℝ) ^ 2 / ((m : ℝ) ^ 2 * (j : ℝ) ^ 2) := by
  have hjm_nat : m ≤ j := (Finset.mem_Ico.mp hj).1
  have hjk : j ≤ n - 2 := by
    have := (Finset.mem_Ico.mp hj).2
    omega
  have hjpos : 0 < (j : ℝ) := lt_of_lt_of_le hmpos (by exact_mod_cast hjm_nat)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hP := nP_le_exp hn hjk
  rw [neg_div] at hP
  set x := (j : ℝ) ^ 2 / (2 * n)
  have hxpos : 0 < x := by
    dsimp [x]
    positivity
  have hpow := Real.pow_div_factorial_le_exp x hxpos.le 2
  norm_num at hpow
  have hexp : Real.exp (-x) ≤ 2 / x ^ 2 := by
    rw [Real.exp_neg]
    have he : 0 < Real.exp x := Real.exp_pos _
    field_simp [ne_of_gt hxpos, ne_of_gt he]
    nlinarith [hpow]
  have hP2 : nP n (n - 2) j ≤ 2 / x ^ 2 := le_trans hP hexp
  have hxeq : 2 / x ^ 2 = 8 * (n : ℝ) ^ 2 / (j : ℝ) ^ 4 := by
    dsimp [x]
    field_simp [ne_of_gt hjpos, hn0]
    ring
  have hjm : (m : ℝ) ≤ j := by exact_mod_cast hjm_nat
  have hjsq : (m : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hmpos) hjm 2
  have hj4 : (m : ℝ) ^ 2 * (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 4 := by
    have h2 := mul_le_mul_of_nonneg_left hjsq (sq_nonneg (j : ℝ))
    nlinarith [h2]
  have hdiv4 : 8 * (n : ℝ) ^ 2 / (j : ℝ) ^ 4 ≤ 8 * (n : ℝ) ^ 2 / ((m : ℝ) ^ 2 * (j : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) (mul_pos (sq_pos_of_pos hmpos) (sq_pos_of_pos hjpos)) hj4
  exact le_trans hP2 (le_trans (le_of_eq hxeq) hdiv4)

lemma A_upper {n m : ℕ} (hn : 2 ≤ n) (hlarge : 16 ≤ n) (hm : m = Nat.sqrt n) :
    nS n (n - 2) / nterm n (n - 2) ≤ 300 * (m : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hm4 : 4 ≤ m := by
    rw [hm]
    exact Nat.le_sqrt.2 (by norm_num; omega)
  have hm2 : 2 ≤ m := le_trans (by norm_num) hm4
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℕ)<2) hm2)
  have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hm2sq : (m : ℝ) ^ 2 ≤ n := by
    have := Nat.sqrt_le' n
    rw [← hm] at this
    exact_mod_cast this
  have hmk : m ≤ n - 2 := by
    by_contra hnot
    have h1 : n - 1 ≤ m := by omega
    have h2 : (n - 1 : ℕ) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : m ^ 2 ≤ n := by
      rw [hm]
      exact Nat.sqrt_le' n
    have h2R : ((n - 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by exact_mod_cast h2
    have h3R : (m : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast h3
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      norm_num
    rw [hcast] at h2R
    have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hlarge
    have h4 : (n : ℝ) < ((n : ℝ) - 1) ^ 2 := by nlinarith
    linarith
  have hne : n - 2 + 1 = n - 1 := by omega
  rw [A_eq_sum hn0]
  have hsplit := Finset.sum_range_add_sum_Ico (fun j => nP n (n - 2) j) (show m ≤ n - 2 + 1 by omega)
  have hfirst : ∑ j ∈ Finset.range m, nP n (n - 2) j ≤ (m : ℝ) := by
    calc
      ∑ j ∈ Finset.range m, nP n (n - 2) j ≤ ∑ j ∈ Finset.range m, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        apply nP_le_one hn
        have := Finset.mem_range.mp hj
        omega
      _ = (m : ℝ) := by simp
  have hsum_tail : ∑ j ∈ Finset.Ico m (n - 1), nP n (n - 2) j ≤
      ∑ j ∈ Finset.Ico m (n - 1), 8 * (n : ℝ) ^ 2 / ((m : ℝ) ^ 2 * (j : ℝ) ^ 2) := by
    apply Finset.sum_le_sum
    intro j hj
    apply tail_term_bound hn hmpos hj
  have hfactor : ∑ j ∈ Finset.Ico m (n - 1), 8 * (n : ℝ) ^ 2 / ((m : ℝ) ^ 2 * (j : ℝ) ^ 2) =
      (8 * (n : ℝ) ^ 2 / (m : ℝ) ^ 2) * ∑ j ∈ Finset.Ico m (n - 1), 1 / (j : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hsum_inv := sum_inv_sq_le hm2 hmk
  have hkpos : (0 : ℝ) < (n - 2 : ℕ) := by
    have : 0 < n - 2 := by omega
    exact_mod_cast this
  have hinv_le : 1 / ((m : ℝ) - 1) - 1 / ((n - 2 : ℕ) : ℝ) ≤ 1 / ((m : ℝ) - 1) := by
    have : 0 ≤ 1 / ((n - 2 : ℕ) : ℝ) := by positivity
    linarith
  have hsum_inv_le : ∑ j ∈ Finset.Ico m (n - 1), 1 / (j : ℝ) ^ 2 ≤ 1 / ((m : ℝ) - 1) := by
    simpa [hne] using le_trans hsum_inv hinv_le
  have hcoef_nonneg : 0 ≤ 8 * (n : ℝ) ^ 2 / (m : ℝ) ^ 2 := by positivity
  have htail2 : (8 * (n : ℝ) ^ 2 / (m : ℝ) ^ 2) * ∑ j ∈ Finset.Ico m (n - 1), 1 / (j : ℝ) ^ 2 ≤
      (8 * (n : ℝ) ^ 2 / (m : ℝ) ^ 2) * (1 / ((m : ℝ) - 1)) := by
    apply mul_le_mul_of_nonneg_left _ hcoef_nonneg
    exact hsum_inv_le
  have hltR : (n : ℝ) < ((m : ℝ) + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt' n
    rw [← hm] at this
    exact_mod_cast this
  have hn4 : (n : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by
    have hmp1 : (m : ℝ) + 1 ≤ 2 * m := by linarith
    have hsq : ((m : ℝ) + 1) ^ 2 ≤ (2 * m) ^ 2 := pow_le_pow_left₀ (by linarith) hmp1 2
    nlinarith
  have hn2 : (n : ℝ) ^ 2 ≤ 16 * (m : ℝ) ^ 4 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg n) hn4 2
    nlinarith [h]
  have hcoef : 8 * (n : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ 128 * (m : ℝ) ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hmpos)]
    nlinarith [hn2]
  have hinv_m : 1 / ((m : ℝ) - 1) ≤ 2 / (m : ℝ) := by
    have hhalf : (0 : ℝ) < m / 2 := by positivity
    have hle : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by linarith [hm2R]
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hhalf hle
    have heq : (1 : ℝ) / (m / 2) = 2 / m := by
      field_simp [ne_of_gt hmpos]
    linarith
  have htail3 : (8 * (n : ℝ) ^ 2 / (m : ℝ) ^ 2) * (1 / ((m : ℝ) - 1)) ≤
      (128 * (m : ℝ) ^ 2) * (2 / (m : ℝ)) := by
    apply mul_le_mul hcoef hinv_m _ _
    · apply div_nonneg (by norm_num)
      linarith
    · positivity
  have heq2 : (128 * (m : ℝ) ^ 2) * (2 / (m : ℝ)) = 256 * (m : ℝ) := by
    field_simp [ne_of_gt hmpos]
    ring
  have htail : ∑ j ∈ Finset.Ico m (n - 1), nP n (n - 2) j ≤ 256 * (m : ℝ) := by
    calc
      ∑ j ∈ Finset.Ico m (n - 1), nP n (n - 2) j ≤
          ∑ j ∈ Finset.Ico m (n - 1), 8 * (n : ℝ) ^ 2 / ((m : ℝ) ^ 2 * (j : ℝ) ^ 2) := hsum_tail
      _ = (8 * (n : ℝ) ^ 2 / (m : ℝ) ^ 2) * ∑ j ∈ Finset.Ico m (n - 1), 1 / (j : ℝ) ^ 2 := hfactor
      _ ≤ (8 * (n : ℝ) ^ 2 / (m : ℝ) ^ 2) * (1 / ((m : ℝ) - 1)) := htail2
      _ ≤ (128 * (m : ℝ) ^ 2) * (2 / (m : ℝ)) := htail3
      _ = 256 * (m : ℝ) := heq2
  have hsplit' : (∑ j ∈ Finset.range m, nP n (n - 2) j) +
      (∑ j ∈ Finset.Ico m (n - 1), nP n (n - 2) j) =
      ∑ j ∈ Finset.range (n - 2 + 1), nP n (n - 2) j := by
    simpa [hne] using hsplit
  linarith

lemma nT_terminal {n : ℕ} (hn : 2 ≤ n) :
    nT n (n - 2) = (n : ℝ) * nterm n (n - 2) - nS n (n - 2) := by
  unfold nT
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn]
    norm_num
  rw [hcast]
  ring

lemma L_bounds {n : ℕ} (hn : 2 ≤ n) (hlarge : 400000 ≤ n) {M N : Fin (n - 1) → ℝ}
    (hsol : Src.S_mo_119182.IsSolution n hn M N) :
    (1 / 32 : ℝ) * (n : ℝ) * Real.sqrt n ≤ M ⟨n - 2, by omega⟩ ∧
      M ⟨n - 2, by omega⟩ ≤ 301 * (n : ℝ) * Real.sqrt n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnpos : (0 : ℝ) < n := by positivity
  have hrel := solution_relation hn hsol
  set L := M ⟨n - 2, by omega⟩ with hL
  set a := nterm n (n - 2) with ha
  have hapos : 0 < a := by
    rw [ha]
    unfold nterm
    exact div_pos (pow_pos hnpos _) (by positivity)
  set S := nS n (n - 2) with hS
  set A := S / a with hA
  set m := Nat.sqrt n with hm
  have hAlow := A_lower hn (le_trans (by norm_num : 16 ≤ 400000) hlarge) hm.symm
  have hAup := A_upper hn (le_trans (by norm_num : 16 ≤ 400000) hlarge) hm.symm
  have hm2sq : (m : ℝ) ^ 2 ≤ n := by
    have := Nat.sqrt_le' n
    rw [← hm] at this
    exact_mod_cast this
  have hltR : (n : ℝ) < ((m : ℝ) + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt' n
    rw [← hm] at this
    exact_mod_cast this
  have hmle : (m : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    exact hm2sq
  have hsqrt_le : Real.sqrt n ≤ (m : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
    exact le_of_lt hltR
  have hm1 : (1 : ℝ) ≤ m := by
    have : 4 ≤ m := by
      rw [hm]
      exact Nat.le_sqrt.2 (by norm_num; omega)
    exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 4) this)
  have hsqrt_le2 : Real.sqrt n ≤ 2 * (m : ℝ) := by linarith
  have hAlow2 : Real.sqrt n / 16 ≤ A := by
    rw [hA]
    have := hAlow
    rw [← hS, ← ha] at this
    linarith
  have hAup2 : A ≤ 300 * Real.sqrt n := by
    rw [hA]
    have := hAup
    rw [← hS, ← ha] at this
    nlinarith [hmle]
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have h600 : (600 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 600) (Nat.cast_nonneg n)]
    have : (360000 : ℝ) ≤ n := by exact_mod_cast (le_trans (by norm_num : 360000 ≤ 400000) hlarge)
    nlinarith
  have hsmul := mul_le_mul_of_nonneg_right h600 (Real.sqrt_nonneg n)
  have hnA : 300 * Real.sqrt n ≤ (n : ℝ) / 2 := by nlinarith
  have hApos : 0 < A := lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.sqrt n / 16) hAlow2
  have hAle_half : A ≤ (n : ℝ) / 2 := le_trans hAup2 hnA
  have hnA_pos : 0 < (n : ℝ) - A := by linarith
  have hT := nT_terminal hn
  have hSa : S = A * a := by
    rw [hA]
    field_simp [ne_of_gt hapos]
  have hTa : nT n (n - 2) = ((n : ℝ) - A) * a := by
    rw [hT, ← hS, hSa]
    ring
  rw [hTa] at hrel
  rw [hSa] at hrel
  have hcancel : 2 * (L - n) * ((n : ℝ) - A) = (n : ℝ) ^ 2 * A := by
    apply mul_right_cancel₀ (ne_of_gt hapos)
    calc
      2 * (L - n) * ((n : ℝ) - A) * a = 2 * (L - n) * (((n : ℝ) - A) * a) := by ring
      _ = (n : ℝ) ^ 2 * (A * a) := hrel
      _ = (n : ℝ) ^ 2 * A * a := by ring
  have hLne : L - n = (n : ℝ) ^ 2 * A / (2 * ((n : ℝ) - A)) := by
    rw [eq_div_iff (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) hnA_pos))]
    nlinarith [hcancel]
  have hnum_nonneg : 0 ≤ (n : ℝ) ^ 2 * A := mul_nonneg (sq_nonneg _) (le_of_lt hApos)
  have hden_le : 2 * ((n : ℝ) - A) ≤ 2 * n := by linarith
  have hden_ge : (n : ℝ) ≤ 2 * ((n : ℝ) - A) := by linarith
  have hf1 := div_le_div_of_nonneg_left hnum_nonneg (mul_pos (by norm_num : (0 : ℝ) < 2) hnA_pos) hden_le
  have heq1 : (n : ℝ) ^ 2 * A / (2 * n) = n * A / 2 := by
    field_simp [hn0]
  rw [heq1] at hf1
  have hLne_lower : n * A / 2 ≤ L - n := by
    rw [hLne]
    exact hf1
  have hf2 := div_le_div_of_nonneg_left hnum_nonneg hnpos hden_ge
  have heq2 : (n : ℝ) ^ 2 * A / n = n * A := by
    field_simp [hn0]
  rw [heq2] at hf2
  have hLne_upper : L - n ≤ n * A := by
    rw [hLne]
    exact hf2
  have hlower : (1 / 32 : ℝ) * n * Real.sqrt n ≤ L - n := by
    have hmul := mul_le_mul_of_nonneg_left hAlow2 (Nat.cast_nonneg n)
    have hdiv := div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 2)
    have heq : (n : ℝ) * (Real.sqrt n / 16) / 2 = (1 / 32 : ℝ) * n * Real.sqrt n := by ring
    rw [heq] at hdiv
    exact le_trans hdiv hLne_lower
  have hupper : L - n ≤ 300 * n * Real.sqrt n := by
    have hmul := mul_le_mul_of_nonneg_left hAup2 (Nat.cast_nonneg n)
    have heq : (n : ℝ) * (300 * Real.sqrt n) = 300 * n * Real.sqrt n := by ring
    rw [heq] at hmul
    exact le_trans hLne_upper hmul
  have hsqrt1 : 1 ≤ Real.sqrt n := le_trans (by norm_num) (le_trans (by norm_num : (1 : ℝ) ≤ 600) h600)
  have hn_le : (n : ℝ) ≤ n * Real.sqrt n := by
    have := mul_le_mul_of_nonneg_left hsqrt1 (Nat.cast_nonneg n)
    simpa using this
  constructor
  · linarith
  · linarith

theorem Task.claim_holds : Src.S_mo_119182.Claim := by
  intro M N hsol
  refine ⟨?_, ?_⟩
  · apply Asymptotics.IsBigO.of_bound 301
    filter_upwards [Filter.eventually_ge_atTop 400000] with n hn
    have hn2 : 2 ≤ n := le_trans (by norm_num) hn
    have hL := L_bounds hn2 hn (hsol n hn2)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℕ) < 400000) hn)
    have hf_nonneg : 0 ≤ M n ⟨n - 2, by omega⟩ :=
      le_trans (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) (Real.sqrt_nonneg n)) hL.1
    have hg_nonneg : 0 ≤ Real.rpow (n : ℝ) (3 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hg_eq : Real.rpow (n : ℝ) (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
      rw [Real.rpow_eq_pow]
      calc
        (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (1 + 1 / 2 : ℝ) := by norm_num
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_add hnpos _ _
        _ = (n : ℝ) * Real.sqrt n := by rw [Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [dif_pos hn2, Real.norm_of_nonneg hf_nonneg, Real.norm_of_nonneg hg_nonneg, hg_eq]
    have heq : (301 : ℝ) * ((n : ℝ) * Real.sqrt n) = 301 * n * Real.sqrt n := by ring
    rw [heq]
    exact hL.2
  · apply Asymptotics.IsBigO.of_bound 32
    filter_upwards [Filter.eventually_ge_atTop 400000] with n hn
    have hn2 : 2 ≤ n := le_trans (by norm_num) hn
    have hL := L_bounds hn2 hn (hsol n hn2)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℕ) < 400000) hn)
    have hf_nonneg : 0 ≤ M n ⟨n - 2, by omega⟩ :=
      le_trans (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) (Real.sqrt_nonneg n)) hL.1
    have hg_nonneg : 0 ≤ Real.rpow (n : ℝ) (3 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hg_eq : Real.rpow (n : ℝ) (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
      rw [Real.rpow_eq_pow]
      calc
        (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (1 + 1 / 2 : ℝ) := by norm_num
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_add hnpos _ _
        _ = (n : ℝ) * Real.sqrt n := by rw [Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [dif_pos hn2, Real.norm_of_nonneg hf_nonneg, Real.norm_of_nonneg hg_nonneg, hg_eq]
    have hmul := mul_le_mul_of_nonneg_left hL.1 (by norm_num : (0 : ℝ) ≤ 32)
    have heq : (32 : ℝ) * ((1 / 32 : ℝ) * n * Real.sqrt n) = n * Real.sqrt n := by ring
    rw [heq] at hmul
    exact hmul

namespace Src.S_mo_119182

theorem nterm_pos {n : ℕ} (hn : 0 < n) (p : ℕ) : 0 < nterm n p := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold nterm
  positivity

theorem nS_le {n : ℕ} (hn : 0 < n) : ∀ p : ℕ, p + 1 ≤ n → nS n p ≤ ((p : ℝ) + 1) * nterm n p := by
  intro p
  induction p with
  | zero => intro _; simp [nS, nterm]
  | succ p ih =>
    intro hp
    have h1 := ih (by omega)
    have h2 := nterm_succ n p
    have hle : (p : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : p + 1 ≤ n)
    have ht := nterm_pos hn p
    have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    have h3 : nterm n p ≤ nterm n (p + 1) := by nlinarith
    rw [nS_succ]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h3 hp1.le]

theorem coeff_nterm {n : ℕ} (hn : 0 < n) (p : ℕ) :
    ((p : ℝ) + 1) / n * nterm n (p + 1) = nterm n p := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [div_mul_eq_mul_div, nterm_succ, mul_div_cancel_left₀ _ hn0]

theorem a_mul_nterm {n : ℕ} (hn : 0 < n) :
    ∀ p : ℕ, OMA.S_mo_119182.a n p * nterm n p = nS n p := by
  intro p
  induction p with
  | zero => simp [OMA.S_mo_119182.a, nS, nterm]
  | succ p ih =>
    rw [OMA.S_mo_119182.a, nS_succ, ← ih]
    linear_combination OMA.S_mo_119182.a n p * coeff_nterm hn p

theorem b_mul_nterm {n : ℕ} (hn : 0 < n) :
    ∀ p : ℕ, OMA.S_mo_119182.b n p * nterm n p = 2 / n * nT n p := by
  intro p
  induction p with
  | zero => simp [OMA.S_mo_119182.b, nT, nS, nterm]
  | succ p ih =>
    rw [OMA.S_mo_119182.b, nT_succ]
    linear_combination 2 / (n : ℝ) * a_mul_nterm hn (p + 1) +
      OMA.S_mo_119182.b n p * coeff_nterm hn p + ih

end Src.S_mo_119182

theorem OMA.solution : type_of% @OMA.S_mo_119182.main := by
  intro n M N hn hN0 hM1 hN hM
  have hn0 : 0 < n := by omega
  have hlast : n - 2 + 1 = n - 1 := by omega
  have hsol : Src.S_mo_119182.IsSolution n hn (fun i => M (i.val + 1)) (fun i => N i.val) := by
    dsimp only [Src.S_mo_119182.IsSolution]
    rw [hlast]
    refine ⟨?_, ?_, ?_, hN0⟩
    · intro p hlo hhi
      rw [show p - 1 + 1 = p by omega, show p - 2 + 1 = p - 1 by omega]
      exact hM p hlo hhi
    · intro p hlo hhi
      exact hN p hlo hhi
    · exact hM1
  have hrel := solution_relation hn hsol
  simp only [hlast] at hrel
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have ht := Src.S_mo_119182.nterm_pos hn0 (n - 2)
  have hS := Src.S_mo_119182.nS_le hn0 (n - 2) (by omega)
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn]
    norm_num
  rw [hcast] at hS
  have hT := nT_terminal hn
  have hTpos : 0 < nT n (n - 2) := by nlinarith
  have ha := Src.S_mo_119182.a_mul_nterm hn0 (n - 2)
  have hb := Src.S_mo_119182.b_mul_nterm hn0 (n - 2)
  rw [eq_div_of_mul_eq ht.ne' ha, eq_div_of_mul_eq ht.ne' hb]
  field_simp
  linear_combination hrel
