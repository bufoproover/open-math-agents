import OMAStatements.S_mo_195442

/-!
# Convergence of random variables with hypergeometric distribution

Source: https://mathoverflow.net/questions/195442
Credit: @tbarton16

Fix an integer `a > 1`. For each positive integer `N` and each integer
`1 ≤ x` with `x + 1 < N`, put `y = x + 1`. For `z = x` and `z = y`,
draw `N` balls uniformly without replacement from a bag of
`N + (a - 1) * z` balls, of which `a * z` are white and `N - z` are black.
Let `X` and `Y` be the numbers of white balls drawn for `z = x` and
`z = y`, respectively.

The conjecture is that the expectation of `xy/X - xy/Y` tends to `1/a`
as `N` tends to infinity, uniformly over the admissible `x`. For each
real `ε > 0` there is a single natural threshold `N₀`, depending only
on `a` and `ε`, such that for every positive integer `N > N₀` and every
admissible `x`, the absolute error is less than `ε`.

The white count for `z` ranges from `z` through `min (a * z) N`, inclusive,
so both denominators are positive. Expectations are finite real sums
weighted by the hypergeometric probabilities. The expectation of the
difference depends only on the two marginal laws; no particular coupling
is required.
-/

namespace Src.S_mo_195442

noncomputable def expectedQuotient (a N z : ℕ) (c : ℝ) : ℝ :=
  (Finset.Icc z (min (a * z) N)).sum fun k =>
    (c / (k : ℝ)) *
      (((Nat.choose (a * z) k : ℝ) * (Nat.choose (N - z) (N - k) : ℝ)) /
        (Nat.choose (N + (a - 1) * z) N : ℝ))

def Claim : Prop :=
    ∀ a : ℕ, 1 < a →
      ∀ ε : ℝ, 0 < ε →
        ∃ N₀ : ℕ, ∀ N : ℕ, 0 < N → N₀ < N →
          ∀ x : ℕ, 1 ≤ x → x + 1 < N →
            let y := x + 1
            let c : ℝ := (x : ℝ) * (y : ℝ)
            |expectedQuotient a N x c - expectedQuotient a N y c - 1 / (a : ℝ)| < ε 

end Src.S_mo_195442

open Finset
open Finset.Nat

namespace Task

open Src.S_mo_195442

noncomputable def hpmf (a N z k : ℕ) : ℝ :=
  ((Nat.choose (a * z) k : ℝ) * (Nat.choose (N - z) (N - k) : ℝ)) /
    (Nat.choose (N + (a - 1) * z) N : ℝ)

noncomputable def hE (a N z : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc z (min (a * z) N), f k * hpmf a N z k

lemma expectedQuotient_eq_hE (a N z : ℕ) (c : ℝ) :
    expectedQuotient a N z c = hE a N z (fun k => c / (k : ℝ)) := by
  unfold expectedQuotient hE hpmf
  apply Finset.sum_congr rfl
  intro k hk
  ring

lemma sum_range_choose (W B N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), Nat.choose W k * Nat.choose B (N - k) = Nat.choose (W + B) N := by
  have h := Nat.add_choose_eq W B N
  calc
    ∑ k ∈ Finset.range (N + 1), Nat.choose W k * Nat.choose B (N - k)
        = ∑ ij ∈ antidiagonal N, Nat.choose W ij.1 * Nat.choose B ij.2 := by
          symm
          exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun ij => Nat.choose W ij.1 * Nat.choose B ij.2) N
    _ = Nat.choose (W + B) N := h.symm

lemma sum_range_eq_sum_Icc (z W N : ℕ) (hzN : z ≤ N) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (N + 1), f k * ((Nat.choose W k * Nat.choose (N - z) (N - k) : ℕ) : ℝ) =
      ∑ k ∈ Finset.Icc z (min W N), f k * ((Nat.choose W k * Nat.choose (N - z) (N - k) : ℕ) : ℝ) := by
  symm
  apply Finset.sum_subset
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_range]
    exact Nat.lt_succ_of_le (le_trans hk.2 (min_le_right _ _))
  · intro k hkRange hkIcc
    simp only [Finset.mem_range] at hkRange
    simp only [Finset.mem_Icc, not_and] at hkIcc
    -- show product zero
    by_cases hkz : k < z
    · have hB : N - z < N - k := by omega
      have hzero : Nat.choose (N - z) (N - k) = 0 := Nat.choose_eq_zero_of_lt hB
      simp [hzero]
    · have hkz' : z ≤ k := Nat.le_of_not_lt hkz
      -- then k > min W N
      have hmin : min W N < k := by
        by_contra hle
        exact (hkIcc hkz') (Nat.le_of_not_lt hle)
      by_cases hWN : W ≤ N
      · have hWk : W < k := by
          simpa [min_eq_left hWN] using hmin
        have hzero : Nat.choose W k = 0 := Nat.choose_eq_zero_of_lt hWk
        simp [hzero]
      · have hNW : N < W := Nat.lt_of_not_ge hWN
        have hNk : N < k := by
          simpa [min_eq_right (le_of_lt hNW)] using hmin
        omega


lemma hE_eq_range (a N z : ℕ) (hzN : z ≤ N) (f : ℕ → ℝ) :
    hE a N z f =
      (∑ k ∈ Finset.range (N + 1),
          f k * ((Nat.choose (a * z) k * Nat.choose (N - z) (N - k) : ℕ) : ℝ)) /
        (Nat.choose (N + (a - 1) * z) N : ℝ) := by
  unfold hE hpmf
  have hsum : ∀ k ∈ Finset.Icc z (min (a * z) N),
      f k * ((Nat.choose (a * z) k : ℝ) * (Nat.choose (N - z) (N - k) : ℝ) /
        (Nat.choose (N + (a - 1) * z) N : ℝ)) =
      (f k * ((Nat.choose (a * z) k * Nat.choose (N - z) (N - k) : ℕ) : ℝ)) /
        (Nat.choose (N + (a - 1) * z) N : ℝ) := by
    intro k hk
    push_cast
    ring
  rw [Finset.sum_congr rfl hsum, ← Finset.sum_div]
  congr 1
  rw [← sum_range_eq_sum_Icc z (a * z) N hzN f]

lemma sum_pmf (a N z : ℕ) (ha : 1 ≤ a) (hzN : z ≤ N) :
    ∑ k ∈ Finset.Icc z (min (a * z) N), hpmf a N z k = 1 := by
  have h := sum_range_choose (a * z) (N - z) N
  have hWB : a * z + (N - z) = N + (a - 1) * z := by
    have hle : z ≤ a * z := Nat.le_mul_of_pos_left z (by omega)
    have hsub : (a - 1) * z = a * z - z := by
      rw [Nat.sub_mul, one_mul]
    omega
  rw [hWB] at h
  have hIcc := sum_range_eq_sum_Icc z (a * z) N hzN (fun _ => (1 : ℝ))
  simp only [one_mul] at hIcc
  have hcast0 : ((Nat.choose (N + (a - 1) * z) N : ℕ) : ℝ) =
      ∑ k ∈ Finset.Icc z (min (a * z) N),
        ((Nat.choose (a * z) k * Nat.choose (N - z) (N - k) : ℕ) : ℝ) := by
    rw [← hIcc]
    have h' := h.symm
    exact_mod_cast h'
  have hcast : ((Nat.choose (N + (a - 1) * z) N : ℕ) : ℝ) =
      ∑ k ∈ Finset.Icc z (min (a * z) N),
        ((Nat.choose (a * z) k : ℝ) * (Nat.choose (N - z) (N - k) : ℝ)) := by
    rw [hcast0]
    apply Finset.sum_congr rfl
    intro k hk
    push_cast
    ring
  unfold hpmf
  rw [← Finset.sum_div]
  rw [← hcast]
  apply div_self
  have hpos : 0 < Nat.choose (N + (a - 1) * z) N := Nat.choose_pos (Nat.le_add_right _ _)
  exact_mod_cast hpos.ne'


lemma hE_const (a N z : ℕ) (ha : 1 ≤ a) (hzN : z ≤ N) (c : ℝ) :
    hE a N z (fun _ => c) = c := by
  unfold hE
  have h := sum_pmf a N z ha hzN
  calc
    ∑ k ∈ Finset.Icc z (min (a * z) N), c * hpmf a N z k
        = c * ∑ k ∈ Finset.Icc z (min (a * z) N), hpmf a N z k := by
          rw [Finset.mul_sum]
    _ = c * 1 := by rw [h]
    _ = c := mul_one _

lemma hE_add_const_mul (a N z : ℕ) (ha : 1 ≤ a) (hzN : z ≤ N) (f g : ℕ → ℝ) (c d : ℝ) :
    hE a N z (fun k => f k + c * g k + d) = hE a N z f + c * hE a N z g + d := by
  unfold hE
  calc
    ∑ k ∈ Finset.Icc z (min (a * z) N), (f k + c * g k + d) * hpmf a N z k
        = ∑ k ∈ Finset.Icc z (min (a * z) N),
            (f k * hpmf a N z k + c * (g k * hpmf a N z k) + d * hpmf a N z k) := by
          apply Finset.sum_congr rfl
          intro k hk
          ring
    _ = (∑ k ∈ Finset.Icc z (min (a * z) N), f k * hpmf a N z k) +
          c * (∑ k ∈ Finset.Icc z (min (a * z) N), g k * hpmf a N z k) +
          d * (∑ k ∈ Finset.Icc z (min (a * z) N), hpmf a N z k) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = _ := by
          rw [sum_pmf a N z ha hzN, mul_one]


lemma range_factorial1 (W B N : ℕ) (hN : 0 < N) :
    ∑ k ∈ Finset.range (N + 1), k * (Nat.choose W k * Nat.choose B (N - k)) =
      W * Nat.choose ((W - 1) + B) (N - 1) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.zero_mul, zero_mul, add_zero]
  have hN' : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hsum := sum_range_choose (W - 1) B (N - 1)
  rw [hN'] at hsum
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k < N := Finset.mem_range.mp hk
  have hchoose : Nat.choose W (k + 1) * (k + 1) = W * Nat.choose (W - 1) k := by
    have h := Nat.choose_mul (n := W) (k := k + 1) (s := 1) (by omega)
    simpa using h
  have hsub : N - (k + 1) = (N - 1) - k := by omega
  calc
    (k + 1) * (Nat.choose W (k + 1) * Nat.choose B (N - (k + 1)))
        = (Nat.choose W (k + 1) * (k + 1)) * Nat.choose B (N - (k + 1)) := by ring
    _ = (W * Nat.choose (W - 1) k) * Nat.choose B (N - (k + 1)) := by rw [hchoose]
    _ = W * (Nat.choose (W - 1) k * Nat.choose B ((N - 1) - k)) := by rw [hsub]; ring

lemma range_factorial2 (W B N : ℕ) (hN : 1 < N) :
    ∑ k ∈ Finset.range (N + 1), k * (k - 1) * (Nat.choose W k * Nat.choose B (N - k)) =
      W * (W - 1) * Nat.choose ((W - 2) + B) (N - 2) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.zero_mul, zero_mul, add_zero]
  have hN' : 0 < N - 1 := by omega
  have hR1 := range_factorial1 (W - 1) B (N - 1) hN'
  have hN'' : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
  rw [hN''] at hR1
  -- hR1 : sum over range N, k*P'(k) = (W-1)*C((W-2)+B,N-2)
  have hN2 : N - 1 - 1 = N - 2 := by omega
  rw [hN2] at hR1
  have hWsub : W - 1 - 1 = W - 2 := by omega
  rw [hWsub] at hR1
  have hR1' := congrArg (fun t => W * t) hR1
  rw [mul_assoc]
  rw [← hR1', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k < N := Finset.mem_range.mp hk
  have hchoose : Nat.choose W (k + 1) * (k + 1) = W * Nat.choose (W - 1) k := by
    have h := Nat.choose_mul (n := W) (k := k + 1) (s := 1) (by omega)
    simpa using h
  have hsub : N - (k + 1) = (N - 1) - k := by omega
  have hsub1 : k + 1 - 1 = k := by omega
  calc
    (k + 1) * ((k + 1) - 1) * (Nat.choose W (k + 1) * Nat.choose B (N - (k + 1)))
        = k * ((Nat.choose W (k + 1) * (k + 1)) * Nat.choose B (N - (k + 1))) := by rw [hsub1]; ring
    _ = k * ((W * Nat.choose (W - 1) k) * Nat.choose B (N - (k + 1))) := by rw [hchoose]
    _ = W * (k * (Nat.choose (W - 1) k * Nat.choose B ((N - 1) - k))) := by rw [hsub]; ring


lemma choose_mul_one (M N : ℕ) (hN : 0 < N) :
    Nat.choose M N * N = M * Nat.choose (M - 1) (N - 1) := by
  have h := Nat.choose_mul (n := M) (k := N) (s := 1) hN
  simpa using h

lemma choose_div_ratio1 (M N : ℕ) (hN : 0 < N) (hMN : N ≤ M) :
    ((Nat.choose (M - 1) (N - 1) : ℝ) / (Nat.choose M N : ℝ)) = (N : ℝ) / M := by
  have h := choose_mul_one M N hN
  have hD : (Nat.choose M N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hMN).ne'
  have hM : (M : ℝ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le hN hMN).ne'
  rw [div_eq_div_iff hD hM]
  rw [mul_comm ((Nat.choose (M - 1) (N - 1) : ℝ)) (M : ℝ),
    mul_comm (N : ℝ) (Nat.choose M N : ℝ)]
  exact_mod_cast h.symm

lemma choose_mul_two (M N : ℕ) (hN : 1 < N) :
    Nat.choose M N * (N * (N - 1)) = (M * (M - 1)) * Nat.choose (M - 2) (N - 2) := by
  have h1 := choose_mul_one M N (by omega)
  have h2 := choose_mul_one (M - 1) (N - 1) (by omega)
  have hsub1 : M - 1 - 1 = M - 2 := by omega
  have hsub2 : N - 1 - 1 = N - 2 := by omega
  rw [hsub1, hsub2] at h2
  calc
    Nat.choose M N * (N * (N - 1))
        = (Nat.choose M N * N) * (N - 1) := by ring
    _ = (M * Nat.choose (M - 1) (N - 1)) * (N - 1) := by rw [h1]
    _ = M * (Nat.choose (M - 1) (N - 1) * (N - 1)) := by ring
    _ = M * ((M - 1) * Nat.choose (M - 2) (N - 2)) := by rw [h2]
    _ = (M * (M - 1)) * Nat.choose (M - 2) (N - 2) := by ring

lemma choose_div_ratio2 (M N : ℕ) (hN : 1 < N) (hMN : N ≤ M) :
    ((Nat.choose (M - 2) (N - 2) : ℝ) / (Nat.choose M N : ℝ)) =
      ((N : ℝ) * (N - 1 : ℕ)) / ((M : ℝ) * (M - 1 : ℕ)) := by
  have h := choose_mul_two M N hN
  have hD : (Nat.choose M N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hMN).ne'
  have hM1 : ((M : ℝ) * (M - 1 : ℕ)) ≠ 0 := by
    have hM' : 0 < M := by omega
    have hM1' : 0 < M - 1 := by omega
    exact_mod_cast (mul_ne_zero hM'.ne' hM1'.ne')
  rw [div_eq_div_iff hD hM1]
  rw [mul_comm ((Nat.choose (M - 2) (N - 2) : ℝ)) ((M : ℝ) * (M - 1 : ℕ)),
    mul_comm ((N : ℝ) * (N - 1 : ℕ)) (Nat.choose M N : ℝ)]
  exact_mod_cast h.symm


lemma hE_id (a N z : ℕ) (ha : 1 ≤ a) (hz : 1 ≤ z) (hzN : z ≤ N) (hN : 0 < N) :
    hE a N z (fun k => (k : ℝ)) =
      ((a * z : ℕ) : ℝ) * (N : ℝ) / (N + (a - 1) * z : ℕ) := by
  have hW : 1 ≤ a * z := by
    exact Nat.mul_pos (by omega) hz
  have hrange := hE_eq_range a N z hzN (fun k => (k : ℝ))
  have hnum := range_factorial1 (a * z) (N - z) N hN
  have hsub : (a * z - 1) + (N - z) = (N + (a - 1) * z) - 1 := by
    have hWB : a * z + (N - z) = N + (a - 1) * z := by
      have hle : z ≤ a * z := Nat.le_mul_of_pos_left z (by omega)
      have hsub' : (a - 1) * z = a * z - z := by
        rw [Nat.sub_mul, one_mul]
      omega
    omega
  rw [hsub] at hnum
  have hnumR :
      (∑ k ∈ Finset.range (N + 1),
          (k : ℝ) * ((Nat.choose (a * z) k * Nat.choose (N - z) (N - k) : ℕ) : ℝ)) =
        (((a * z) * Nat.choose ((N + (a - 1) * z) - 1) (N - 1) : ℕ) : ℝ) := by
    rw [← hnum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    push_cast
    ring
  rw [hrange, hnumR]
  have hD : (Nat.choose (N + (a - 1) * z) N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  have hMN : N ≤ N + (a - 1) * z := Nat.le_add_right _ _
  have hratio := choose_div_ratio1 (N + (a - 1) * z) N hN hMN
  calc
    (((a * z) * Nat.choose ((N + (a - 1) * z) - 1) (N - 1) : ℕ) : ℝ) /
        (Nat.choose (N + (a - 1) * z) N : ℝ)
        = ((a * z : ℕ) : ℝ) *
            ((Nat.choose ((N + (a - 1) * z) - 1) (N - 1) : ℝ) /
              (Nat.choose (N + (a - 1) * z) N : ℝ)) := by
          push_cast
          ring
    _ = ((a * z : ℕ) : ℝ) * ((N : ℝ) / (N + (a - 1) * z : ℕ)) := by rw [hratio]
    _ = ((a * z : ℕ) : ℝ) * (N : ℝ) / (N + (a - 1) * z : ℕ) := by ring

lemma hE_factorial2 (a N z : ℕ) (ha : 1 ≤ a) (hz : 1 ≤ z) (hzN : z ≤ N) (hN : 1 < N)
    (hW2 : 2 ≤ a * z) :
    hE a N z (fun k => (k : ℝ) * ((k - 1 : ℕ) : ℝ)) =
      ((a * z : ℕ) : ℝ) * ((a * z - 1 : ℕ) : ℝ) *
        (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) /
          ((N + (a - 1) * z : ℕ) * ((N + (a - 1) * z - 1 : ℕ) : ℝ))) := by
  have hW : 1 ≤ a * z := by
    exact Nat.mul_pos (by omega) hz
  have hrange := hE_eq_range a N z hzN (fun k => (k : ℝ) * ((k - 1 : ℕ) : ℝ))
  have hnum := range_factorial2 (a * z) (N - z) N hN
  have hsub : (a * z - 2) + (N - z) = (N + (a - 1) * z) - 2 := by
    have hWB : a * z + (N - z) = N + (a - 1) * z := by
      have hle : z ≤ a * z := Nat.le_mul_of_pos_left z (by omega)
      have hsub' : (a - 1) * z = a * z - z := by
        rw [Nat.sub_mul, one_mul]
      omega
    omega
  rw [hsub] at hnum
  have hnumR :
      (∑ k ∈ Finset.range (N + 1),
          ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) *
            ((Nat.choose (a * z) k * Nat.choose (N - z) (N - k) : ℕ) : ℝ)) =
        (((a * z) * (a * z - 1) * Nat.choose ((N + (a - 1) * z) - 2) (N - 2) : ℕ) : ℝ) := by
    rw [← hnum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    push_cast
    ring
  rw [hrange, hnumR]
  have hD : (Nat.choose (N + (a - 1) * z) N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  have hMN : N ≤ N + (a - 1) * z := Nat.le_add_right _ _
  have hratio := choose_div_ratio2 (N + (a - 1) * z) N hN hMN
  calc
    (((a * z) * (a * z - 1) * Nat.choose ((N + (a - 1) * z) - 2) (N - 2) : ℕ) : ℝ) /
        (Nat.choose (N + (a - 1) * z) N : ℝ)
        = ((a * z : ℕ) : ℝ) * ((a * z - 1 : ℕ) : ℝ) *
            ((Nat.choose ((N + (a - 1) * z) - 2) (N - 2) : ℝ) /
              (Nat.choose (N + (a - 1) * z) N : ℝ)) := by
          push_cast
          ring
    _ = ((a * z : ℕ) : ℝ) * ((a * z - 1 : ℕ) : ℝ) *
            (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) /
              ((N + (a - 1) * z : ℕ) * ((N + (a - 1) * z - 1 : ℕ) : ℝ))) := by
          rw [hratio]


lemma range_shift_succ (W B N : ℕ) (hB : B ≤ N) :
    ∑ k ∈ Finset.range (N + 1), Nat.choose (W + 1) (k + 1) * Nat.choose B (N - k) =
      Nat.choose ((W + 1) + B) (N + 1) := by
  have h := sum_range_choose (W + 1) B (N + 1)
  have hsucc := Finset.sum_range_succ'
    (fun k => Nat.choose (W + 1) k * Nat.choose B (N + 1 - k)) (N + 1)
  have hz : Nat.choose B (N + 1) = 0 := by
    apply Nat.choose_eq_zero_of_lt
    omega
  have hzero : Nat.choose (W + 1) 0 * Nat.choose B (N + 1 - 0) = 0 := by
    rw [Nat.sub_zero, hz, mul_zero]
  rw [hzero, add_zero] at hsucc
  rw [← h, hsucc]
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k < N + 1 := Finset.mem_range.mp hk
  have hsub : N + 1 - (k + 1) = N - k := by omega
  rw [hsub]

lemma hE_A (a N z : ℕ) (ha : 1 ≤ a) (hz : 1 ≤ z) (hzN : z ≤ N) :
    hE a N z (fun k => 1 / ((k : ℝ) + 1)) =
      ((N + (a - 1) * z : ℕ) + 1 : ℕ) /
        (((N + 1 : ℕ) : ℝ) * (((a * z + 1 : ℕ) : ℝ))) := by
  have hB : N - z ≤ N := Nat.sub_le _ _
  have hW : 1 ≤ a * z := Nat.mul_pos (by omega) hz
  have hrange := hE_eq_range a N z hzN (fun k => 1 / ((k : ℝ) + 1))
  have hshift := range_shift_succ (a * z) (N - z) N hB
  have hWB : a * z + (N - z) = N + (a - 1) * z := by
    have hle : z ≤ a * z := Nat.le_mul_of_pos_left z (by omega)
    have hsub' : (a - 1) * z = a * z - z := by
      rw [Nat.sub_mul, one_mul]
    omega
  have hM1 : (a * z + 1) + (N - z) = (N + (a - 1) * z) + 1 := by omega
  rw [hM1] at hshift
  have hnumR :
      (∑ k ∈ Finset.range (N + 1),
          (1 / ((k : ℝ) + 1)) *
            ((Nat.choose (a * z) k * Nat.choose (N - z) (N - k) : ℕ) : ℝ)) =
        ((Nat.choose ((N + (a - 1) * z) + 1) (N + 1) : ℕ) : ℝ) /
          ((a * z + 1 : ℕ) : ℝ) := by
    rw [← hshift]
    rw [Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    have hchoose := choose_mul_one (a * z + 1) (k + 1) (by omega)
    have hsub : a * z + 1 - 1 = a * z := by omega
    have hsubk : k + 1 - 1 = k := by omega
    rw [hsub, hsubk] at hchoose
    have hchooseR :
        ((Nat.choose (a * z + 1) (k + 1) : ℝ)) * ((k + 1 : ℕ) : ℝ) =
          ((a * z + 1 : ℕ) : ℝ) * (Nat.choose (a * z) k : ℝ) := by
      exact_mod_cast hchoose
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hW1 : ((a * z + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    -- goal after field_simp: polynomial identity
    have hchooseR' : ((Nat.choose (a * z + 1) (k + 1) : ℝ)) * ((k : ℝ) + 1) =
        ((a * z : ℝ) + 1) * (Nat.choose (a * z) k : ℝ) := by
      push_cast at hchooseR
      exact hchooseR
    nlinarith [hchooseR']
  rw [hrange, hnumR]
  have hMN : N + 1 ≤ (N + (a - 1) * z) + 1 := by omega
  have hratio := choose_div_ratio1 ((N + (a - 1) * z) + 1) (N + 1) (by omega) hMN
  have hsubM : (N + (a - 1) * z) + 1 - 1 = N + (a - 1) * z := by omega
  have hsubN : N + 1 - 1 = N := by omega
  rw [hsubM, hsubN] at hratio
  -- hratio : C(M,N)/C(M+1,N+1) = (N+1)/(M+1)
  have hD : (Nat.choose (N + (a - 1) * z) N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  have hD1 : (Nat.choose ((N + (a - 1) * z) + 1) (N + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hMN).ne'
  have hM1R : ((N + (a - 1) * z : ℕ) + 1 : ℕ) ≠ 0 := by positivity
  have hN1R : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hinv : ((Nat.choose ((N + (a - 1) * z) + 1) (N + 1) : ℝ) /
        (Nat.choose (N + (a - 1) * z) N : ℝ)) =
        (((N + (a - 1) * z : ℕ) + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
    rw [div_eq_div_iff hD hN1R]
    -- C(M+1,N+1)*(N+1) = (M+1)*C(M,N), inverse of hratio
    have hr := hratio
    rw [div_eq_div_iff hD1 (by positivity : (((N + (a - 1) * z : ℕ) + 1 : ℕ) : ℝ) ≠ 0)] at hr
    -- hr : C(M,N)*(M+1) = (N+1)*C(M+1,N+1)
    nlinarith [hr]
  calc
    ((Nat.choose ((N + (a - 1) * z) + 1) (N + 1) : ℝ) /
          ((a * z + 1 : ℕ) : ℝ)) /
        (Nat.choose (N + (a - 1) * z) N : ℝ)
        = ((Nat.choose ((N + (a - 1) * z) + 1) (N + 1) : ℝ) /
            (Nat.choose (N + (a - 1) * z) N : ℝ)) /
            ((a * z + 1 : ℕ) : ℝ) := by ring
    _ = ((((N + (a - 1) * z : ℕ) + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) /
            ((a * z + 1 : ℕ) : ℝ) := by rw [hinv]
    _ = (((N + (a - 1) * z : ℕ) + 1 : ℕ) : ℝ) /
            (((N + 1 : ℕ) : ℝ) * (((a * z + 1 : ℕ) : ℝ))) := by ring


lemma F_identity (a N x : ℕ) (ha : 1 < a) (hN : 0 < N) (hx : 1 ≤ x) (hxN : x + 1 < N) :
    ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) *
        (hE a N x (fun k => 1 / ((k : ℝ) + 1)) -
          hE a N (x + 1) (fun k => 1 / ((k : ℝ) + 1))) =
      ((x : ℝ) * ((x + 1 : ℕ) : ℝ) * ((a : ℝ) * N + 1)) /
        (((N + 1 : ℕ) : ℝ) * ((a * x + 1 : ℕ) : ℝ) * ((a * (x + 1) + 1 : ℕ) : ℝ)) := by
  have ha1 : 1 ≤ a := by omega
  have hxN' : x ≤ N := by omega
  have hyN : x + 1 ≤ N := by omega
  have hx1 : 1 ≤ x + 1 := by omega
  rw [hE_A a N x ha1 hx hxN', hE_A a N (x + 1) ha1 hx1 hyN]
  have hMy : N + (a - 1) * (x + 1) = (N + (a - 1) * x) + (a - 1) := by
    rw [Nat.mul_succ]
    omega
  have hWy : a * (x + 1) = a * x + a := by rw [Nat.mul_succ]
  have hD1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hDx : ((a * x + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hDy : ((a * (x + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hMy, hWy]
  push_cast
  field_simp
  -- polynomial identity after clearing denominators
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have hsub : ((a : ℝ) - 1) * (x + 1) = ((a : ℝ) - 1) * x + ((a : ℝ) - 1) := by ring
  ring_nf
  have hcasta : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub ha1]
    simp
  rw [hcasta]
  ring


lemma hE_congr (a N z : ℕ) (f g : ℕ → ℝ)
    (h : ∀ k ∈ Finset.Icc z (min (a * z) N), f k = g k) :
    hE a N z f = hE a N z g := by
  unfold hE
  apply Finset.sum_congr rfl
  intro k hk
  rw [h k hk]

lemma hE_sub_const (a N z : ℕ) (ha : 1 ≤ a) (hzN : z ≤ N) (f : ℕ → ℝ) (c : ℝ) :
    hE a N z (fun k => f k - c) = hE a N z f - c := by
  have h := hE_add_const_mul a N z ha hzN f (fun _ => (0 : ℝ)) 0 (-c)
  simp only [zero_mul, add_zero] at h
  convert h using 2
  · ext k
    ring
  · ring

lemma f_taylor (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    1 / (u * (u + 1)) - 1 / (v * (v + 1)) -
        (1 / ((v + 1) ^ 2) - 1 / (v ^ 2)) * (u - v) =
      (u - v) ^ 2 * (1 / (v ^ 2 * u) - 1 / ((v + 1) ^ 2 * (u + 1))) := by
  have hu1 : u + 1 ≠ 0 := by positivity
  have hv1 : v + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma hE_second_order (a N z : ℕ) (ha : 1 ≤ a) (hz : 1 ≤ z) (hzN : z ≤ N)
    (μ : ℝ) (hμ : hE a N z (fun k => (k : ℝ)) = μ) (hμpos : 0 < μ) :
    hE a N z (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1))) - 1 / (μ * (μ + 1)) =
      hE a N z (fun k =>
        ((k : ℝ) - μ) ^ 2 *
          (1 / (μ ^ 2 * (k : ℝ)) - 1 / ((μ + 1) ^ 2 * ((k : ℝ) + 1)))) := by
  have hpos : ∀ k ∈ Finset.Icc z (min (a * z) N), (0 : ℝ) < k := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < z) hk.1)
  have hcongr : ∀ k ∈ Finset.Icc z (min (a * z) N),
      (1 / ((k : ℝ) * ((k : ℝ) + 1)) - 1 / (μ * (μ + 1))) =
        (((k : ℝ) - μ) ^ 2 *
            (1 / (μ ^ 2 * (k : ℝ)) - 1 / ((μ + 1) ^ 2 * ((k : ℝ) + 1))) +
          (1 / ((μ + 1) ^ 2) - 1 / (μ ^ 2)) * ((k : ℝ) - μ) + 0) := by
    intro k hk
    have ht := f_taylor (k : ℝ) μ (hpos k hk) hμpos
    linarith
  have hE1 := hE_congr a N z
    (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)) - 1 / (μ * (μ + 1)))
    (fun k =>
      ((k : ℝ) - μ) ^ 2 *
          (1 / (μ ^ 2 * (k : ℝ)) - 1 / ((μ + 1) ^ 2 * ((k : ℝ) + 1))) +
        (1 / ((μ + 1) ^ 2) - 1 / (μ ^ 2)) * ((k : ℝ) - μ) + 0)
    hcongr
  rw [hE_sub_const a N z ha hzN, hE_add_const_mul a N z ha hzN] at hE1
  have hmean : hE a N z (fun k => (k : ℝ) - μ) = 0 := by
    rw [hE_sub_const a N z ha hzN, hμ, sub_self]
  rw [hmean, mul_zero] at hE1
  simpa using hE1


lemma hE_var (a N z : ℕ) (ha : 1 < a) (hz : 1 ≤ z) (hzN : z < N) (hN : 1 < N) :
    hE a N z (fun k =>
        ((k : ℝ) - ((a * z : ℕ) : ℝ) * (N : ℝ) / (N + (a - 1) * z : ℕ)) ^ 2) =
      (N : ℝ) * ((a * z : ℕ) : ℝ) * ((N - z : ℕ) : ℝ) * (((a - 1) * z : ℕ) : ℝ) /
        (((N + (a - 1) * z : ℕ) : ℝ) ^ 2 * ((N + (a - 1) * z - 1 : ℕ) : ℝ)) := by
  have ha1 : 1 ≤ a := by omega
  have hzN' : z ≤ N := by omega
  have hW2 : 2 ≤ a * z := by
    have := Nat.mul_le_mul ha hz
    simpa using this
  let μ : ℝ := ((a * z : ℕ) : ℝ) * (N : ℝ) / (N + (a - 1) * z : ℕ)
  have hμ := hE_id a N z ha1 hz hzN' (by omega)
  have hF2 := hE_factorial2 a N z ha1 hz hzN' hN hW2
  have hcongr : ∀ k ∈ Finset.Icc z (min (a * z) N),
      ((k : ℝ) - μ) ^ 2 =
        (k : ℝ) * ((k - 1 : ℕ) : ℝ) + (1 - 2 * μ) * (k : ℝ) + μ ^ 2 := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk1 : 1 ≤ k := by omega
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1]
      simp
    rw [hcast]
    ring
  have hE1 := hE_congr a N z
    (fun k => ((k : ℝ) - μ) ^ 2)
    (fun k => (k : ℝ) * ((k - 1 : ℕ) : ℝ) + (1 - 2 * μ) * (k : ℝ) + μ ^ 2)
    hcongr
  rw [hE_add_const_mul a N z ha1 hzN', hF2, hμ] at hE1
  -- hE1 : hE var = F2 + (1-2μ)*μ + μ^2
  set M : ℝ := ((N + (a - 1) * z : ℕ) : ℝ) with hMdef
  set W : ℝ := ((a * z : ℕ) : ℝ) with hWdef
  set B : ℝ := ((N - z : ℕ) : ℝ) with hBdef
  set m : ℝ := (((a - 1) * z : ℕ) : ℝ) with hmdef
  have hM : M = (N : ℝ) + m := by
    rw [hMdef, hmdef]
    push_cast
    ring
  have hWB : W + B = M := by
    rw [hWdef, hBdef, hMdef]
    have hWBnat : a * z + (N - z) = N + (a - 1) * z := by
      have hle : z ≤ a * z := Nat.le_mul_of_pos_left z (by omega)
      have hsub' : (a - 1) * z = a * z - z := by
        rw [Nat.sub_mul, one_mul]
      omega
    exact_mod_cast hWBnat
  have hWm : W - m = (z : ℝ) := by
    rw [hWdef, hmdef]
    have hsub' : (a - 1) * z = a * z - z := by
      rw [Nat.sub_mul, one_mul]
    have hle : z ≤ a * z := Nat.le_mul_of_pos_left z (by omega)
    have hnat : a * z - (a - 1) * z = z := by omega
    have hcast : ((a * z - (a - 1) * z : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (by
      rw [hsub']
      exact Nat.sub_le _ _)] at hcast
  have hNB : (N : ℝ) - B = z := by
    rw [hBdef]
    rw [Nat.cast_sub hzN']
    ring
  have hMpos : (0 : ℝ) < M := by
    rw [hMdef]
    positivity
  have hM1pos : (0 : ℝ) < M - 1 := by
    have h1 : 1 < N + (a - 1) * z := by
      have hm : 1 ≤ (a - 1) * z := Nat.mul_pos (by omega) hz
      omega
    have hcast : ((N + (a - 1) * z - 1 : ℕ) : ℝ) = M - 1 := by
      rw [hMdef]
      rw [Nat.cast_sub (by omega)]
      simp
    rw [← hcast]
    have : 0 < N + (a - 1) * z - 1 := by omega
    exact_mod_cast this
  have hWc : ((a * z - 1 : ℕ) : ℝ) = W - 1 := by
    rw [hWdef]
    rw [Nat.cast_sub (by omega)]
    simp
  have hNc : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have hM1c : ((N + (a - 1) * z - 1 : ℕ) : ℝ) = M - 1 := by
    rw [hMdef]
    rw [Nat.cast_sub (by omega)]
    simp
  -- rewrite hE1 in terms of M,W,B,m
  dsimp [μ] at hE1
  rw [hM1c]
  change hE a N z (fun k => ((k : ℝ) - W * (N : ℝ) / M) ^ 2) =
      (N : ℝ) * W * B * m / (M ^ 2 * (M - 1))
  rw [hE1]
  rw [hWc, hNc, hM1c]
  -- now pure rational identity in M,W,B,m,N,z
  have hK :
      M * ((W - 1) * ((N : ℝ) - 1) + (M - 1)) - W * (N : ℝ) * (M - 1) = m * B := by
    have hinner : (W - 1) * ((N : ℝ) - 1) + (M - 1) = W * N - W - N + M := by ring
    rw [hinner]
    have h1 : M * (W * N - W - N + M) - W * N * (M - 1) = W * N - M * (W + N - M) := by ring
    rw [h1]
    have h2 : W + (N : ℝ) - M = z := by
      linarith [hM, hWm]
    rw [h2]
    -- W N - M z = m B
    have h3 : W * (N : ℝ) - M * z = m * B := by
      rw [hM]
      have hWz : W - (z : ℝ) = m := by linarith [hWm]
      have hNB' : (N : ℝ) - B = z := hNB
      calc
        W * (N : ℝ) - ((N : ℝ) + m) * z
            = (W - z) * N - m * z := by ring
        _ = m * N - m * z := by rw [hWz]
        _ = m * (N - z) := by ring
        _ = m * B := by rw [← hNB']; ring
    exact h3
  have hfield :
      W * (W - 1) * ((N : ℝ) * ((N : ℝ) - 1) / (M * (M - 1))) +
          (1 - 2 * (W * N / M)) * (W * N / M) + (W * N / M) ^ 2 =
        (W * N * (M * ((W - 1) * (N - 1) + (M - 1)) - W * N * (M - 1))) /
          (M ^ 2 * (M - 1)) := by
    field_simp [hMpos.ne', hM1pos.ne']
    ring
  rw [hfield, hK]
  ring


lemma hE_var_le (a N z : ℕ) (ha : 1 < a) (hz : 1 ≤ z) (hzN : z < N) (hN : 1 < N) :
    hE a N z (fun k =>
        ((k : ℝ) - ((a * z : ℕ) : ℝ) * (N : ℝ) / (N + (a - 1) * z : ℕ)) ^ 2) ≤
      (((a - 1) * z : ℕ) : ℝ) := by
  rw [hE_var a N z ha hz hzN hN]
  set M : ℝ := ((N + (a - 1) * z : ℕ) : ℝ) with hMdef
  set W : ℝ := ((a * z : ℕ) : ℝ) with hWdef
  set B : ℝ := ((N - z : ℕ) : ℝ) with hBdef
  set m : ℝ := (((a - 1) * z : ℕ) : ℝ) with hmdef
  have hm1 : 1 ≤ (a - 1) * z := Nat.mul_pos (by omega) hz
  have hM1c : ((N + (a - 1) * z - 1 : ℕ) : ℝ) = M - 1 := by
    rw [hMdef]
    rw [Nat.cast_sub (by omega)]
    simp
  rw [hM1c]
  have hMpos : 0 < M := by
    rw [hMdef]
    positivity
  have hM1pos : 0 < M - 1 := by
    have : 1 < N + (a - 1) * z := by omega
    rw [← hM1c]
    have : 0 < N + (a - 1) * z - 1 := by omega
    exact_mod_cast this
  have hNle : (N : ℝ) ≤ M - 1 := by
    have hnat : N ≤ N + (a - 1) * z - 1 := by omega
    rw [← hM1c]
    exact_mod_cast hnat
  have hWle : W ≤ M := by
    have hnat : a * z ≤ N + (a - 1) * z := by
      have hle : z ≤ a * z := Nat.le_mul_of_pos_left z (by omega)
      have hsub' : (a - 1) * z = a * z - z := by
        rw [Nat.sub_mul, one_mul]
      omega
    rw [hWdef, hMdef]
    exact_mod_cast hnat
  have hBle : B ≤ M := by
    have hnat : N - z ≤ N + (a - 1) * z := by omega
    rw [hBdef, hMdef]
    exact_mod_cast hnat
  have hB0 : 0 ≤ B := by positivity
  have hW0 : 0 ≤ W := by positivity
  have hN0 : 0 ≤ (N : ℝ) := by positivity
  have hm0 : 0 ≤ m := by positivity
  have h1 : (N : ℝ) / (M - 1) ≤ 1 := by
    rw [div_le_one (by linarith : (0 : ℝ) < M - 1)]
    exact hNle
  have h2 : W / M ≤ 1 := by
    rw [div_le_one hMpos]
    exact hWle
  have h3 : B / M ≤ 1 := by
    rw [div_le_one hMpos]
    exact hBle
  have h1nn : 0 ≤ (N : ℝ) / (M - 1) := by positivity
  have h2nn : 0 ≤ W / M := by positivity
  have h3nn : 0 ≤ B / M := by positivity
  have hprod : (N : ℝ) / (M - 1) * (W / M) * (B / M) ≤ 1 := by
    have h12 : (N : ℝ) / (M - 1) * (W / M) ≤ 1 := by
      calc
        (N : ℝ) / (M - 1) * (W / M) ≤ 1 * 1 := by
          exact mul_le_mul h1 h2 h2nn (by norm_num)
        _ = 1 := one_mul _
    have h12nn : 0 ≤ (N : ℝ) / (M - 1) * (W / M) := by positivity
    calc
      (N : ℝ) / (M - 1) * (W / M) * (B / M) ≤ 1 * 1 := by
        exact mul_le_mul h12 h3 h3nn (by norm_num)
      _ = 1 := one_mul _
  calc
    (N : ℝ) * W * B * m / (M ^ 2 * (M - 1))
        = ((N : ℝ) / (M - 1) * (W / M) * (B / M)) * m := by
          field_simp [hMpos.ne', hM1pos.ne']
    _ ≤ 1 * m := by
          exact mul_le_mul_of_nonneg_right hprod hm0
    _ = m := one_mul _


lemma mean_bounds (a N z : ℕ) (ha : 1 < a) (hz : 1 ≤ z) (hzN : z < N) :
    (z : ℝ) ≤ ((a * z : ℕ) : ℝ) * (N : ℝ) / (N + (a - 1) * z : ℕ) ∧
      ((a * z : ℕ) : ℝ) * (N : ℝ) / (N + (a - 1) * z : ℕ) ≤ ((a * z : ℕ) : ℝ) := by
  have ha1 : 1 ≤ a := by omega
  have hzN' : z ≤ N := by omega
  have hMpos : (0 : ℝ) < (N + (a - 1) * z : ℕ) := by
    have : 0 < N + (a - 1) * z := by omega
    exact_mod_cast this
  have hNM : (N : ℝ) ≤ (N + (a - 1) * z : ℕ) := by
    exact_mod_cast Nat.le_add_right N _
  have hMaN : ((N + (a - 1) * z : ℕ) : ℝ) ≤ (a : ℝ) * N := by
    have hnat : N + (a - 1) * z ≤ a * N := by
      have hsub' : (a - 1) * z = a * z - z := by
        rw [Nat.sub_mul, one_mul]
      have h1 : (a - 1) * z ≤ (a - 1) * N := Nat.mul_le_mul_left _ hzN'
      have h2 : (a - 1) * N + N = a * N := by
        have hsub'' : (a - 1) * N = a * N - N := by
          rw [Nat.sub_mul, one_mul]
        have hNaN : N ≤ a * N := Nat.le_mul_of_pos_left N (by omega)
        omega
      have hNaN : N ≤ a * N := Nat.le_mul_of_pos_left N (by omega)
      omega
    exact_mod_cast hnat
  have hW0 : (0 : ℝ) ≤ ((a * z : ℕ) : ℝ) := by positivity
  constructor
  · have hratio : (1 : ℝ) / a ≤ (N : ℝ) / (N + (a - 1) * z : ℕ) := by
      rw [div_le_div_iff₀ (by exact_mod_cast (lt_trans (by omega : 0 < 1) ha)) hMpos]
      -- 1*M ≤ N*a
      have := hMaN
      nlinarith
    have hWpos : (0 : ℝ) ≤ ((a * z : ℕ) : ℝ) := hW0
    calc
      (z : ℝ) = ((a * z : ℕ) : ℝ) * (1 / a) := by
        push_cast
        field_simp
      _ ≤ ((a * z : ℕ) : ℝ) * ((N : ℝ) / (N + (a - 1) * z : ℕ)) := by
        exact mul_le_mul_of_nonneg_left hratio hWpos
      _ = ((a * z : ℕ) : ℝ) * (N : ℝ) / (N + (a - 1) * z : ℕ) := by ring
  · calc
      ((a * z : ℕ) : ℝ) * (N : ℝ) / (N + (a - 1) * z : ℕ)
          = ((a * z : ℕ) : ℝ) * ((N : ℝ) / (N + (a - 1) * z : ℕ)) := by ring
      _ ≤ ((a * z : ℕ) : ℝ) * 1 := by
        exact mul_le_mul_of_nonneg_left ((div_le_one hMpos).2 hNM) hW0
      _ = ((a * z : ℕ) : ℝ) := mul_one _

lemma support_bounds (a N z : ℕ) (ha : 1 < a) (hz : 1 ≤ z) (hzN : z < N)
    (k : ℕ) (hk : k ∈ Finset.Icc z (min (a * z) N)) :
    (((a * z : ℕ) : ℝ) * (N : ℝ) / (N + (a - 1) * z : ℕ)) / a ≤ (k : ℝ) ∧
      (k : ℝ) ≤ a * (((a * z : ℕ) : ℝ) * (N : ℝ) / (N + (a - 1) * z : ℕ)) := by
  have hmean := mean_bounds a N z ha hz hzN
  have hkI := Finset.mem_Icc.mp hk
  have hWle : (k : ℝ) ≤ ((a * z : ℕ) : ℝ) := by
    have : k ≤ a * z := le_trans hkI.2 (min_le_left _ _)
    exact_mod_cast this
  have hzle : (z : ℝ) ≤ k := by exact_mod_cast hkI.1
  have haR : (0 : ℝ) < a := by exact_mod_cast (lt_trans (by omega : 0 < 1) ha)
  constructor
  · have hμle : ((a * z : ℕ) : ℝ) * (N : ℝ) / (N + (a - 1) * z : ℕ) ≤ a * z := by
      exact le_trans hmean.2 (by
        push_cast
        exact le_rfl)
    have : ((a * z : ℕ) : ℝ) * (N : ℝ) / (N + (a - 1) * z : ℕ) / a ≤ (z : ℝ) := by
      rw [div_le_iff₀ haR]
      calc
        ((a * z : ℕ) : ℝ) * (N : ℝ) / (N + (a - 1) * z : ℕ) ≤ ((a * z : ℕ) : ℝ) := hmean.2
        _ = (z : ℝ) * a := by push_cast; ring
    exact le_trans this hzle
  · have hμge : (z : ℝ) ≤ ((a * z : ℕ) : ℝ) * (N : ℝ) / (N + (a - 1) * z : ℕ) := hmean.1
    calc
      (k : ℝ) ≤ ((a * z : ℕ) : ℝ) := hWle
      _ = a * (z : ℝ) := by push_cast; ring
      _ ≤ a * (((a * z : ℕ) : ℝ) * (N : ℝ) / (N + (a - 1) * z : ℕ)) := by
        exact mul_le_mul_of_nonneg_left hμge (le_of_lt haR)


lemma H_bound (a μ k : ℝ) (ha : 1 < a) (hμ : 1 ≤ μ)
    (h1 : μ / a ≤ k) (h2 : k ≤ a * μ) :
    |1 / (μ ^ 2 * k) - 1 / ((μ + 1) ^ 2 * (k + 1))| ≤
      ((3 * a + 4) * a ^ 2) / μ ^ 4 := by
  have haR : (0 : ℝ) < a := lt_trans (by norm_num) ha
  have hμpos : 0 < μ := lt_of_lt_of_le (by norm_num) hμ
  have hkpos : 0 < k := by
    have : 0 < μ / a := div_pos hμpos haR
    exact lt_of_lt_of_le this h1
  have hk1 : 0 < k + 1 := by positivity
  have hμ1 : 0 < μ + 1 := by positivity
  have hH : 1 / (μ ^ 2 * k) - 1 / ((μ + 1) ^ 2 * (k + 1)) =
      (μ ^ 2 + 2 * μ * k + 2 * μ + k + 1) /
        (μ ^ 2 * k * ((μ + 1) ^ 2 * (k + 1))) := by
    field_simp
    ring
  have hP : μ ^ 2 + 2 * μ * k + 2 * μ + k + 1 ≤ (3 * a + 4) * μ ^ 2 := by
    have hμle : μ ≤ μ ^ 2 := by nlinarith
    have h1le : (1 : ℝ) ≤ μ ^ 2 := by nlinarith
    nlinarith
  have hP0 : 0 ≤ μ ^ 2 + 2 * μ * k + 2 * μ + k + 1 := by positivity
  have hQ : μ ^ 6 / a ^ 2 ≤ μ ^ 2 * k * ((μ + 1) ^ 2 * (k + 1)) := by
    have hkge : μ / a ≤ k := h1
    have hk1ge : μ / a ≤ k + 1 := by linarith
    have hμ2 : μ ^ 2 ≤ (μ + 1) ^ 2 := by nlinarith
    have hμ2pos : 0 < μ ^ 2 := by positivity
    have hkpos' : 0 < μ / a := div_pos hμpos haR
    have h1' : μ ^ 2 * (μ / a) ≤ μ ^ 2 * k := by
      exact mul_le_mul_of_nonneg_left hkge (le_of_lt hμ2pos)
    have h2' : μ ^ 2 * (μ / a) * μ ^ 2 ≤ μ ^ 2 * k * (μ + 1) ^ 2 := by
      have hA : 0 ≤ μ ^ 2 * (μ / a) := by positivity
      calc
        μ ^ 2 * (μ / a) * μ ^ 2 ≤ μ ^ 2 * k * μ ^ 2 := by
          exact mul_le_mul_of_nonneg_right h1' (le_of_lt hμ2pos)
        _ ≤ μ ^ 2 * k * (μ + 1) ^ 2 := by
          exact mul_le_mul_of_nonneg_left hμ2 (by positivity)
    have h3' : μ ^ 2 * (μ / a) * μ ^ 2 * (μ / a) ≤
        μ ^ 2 * k * (μ + 1) ^ 2 * (k + 1) := by
      have hA : 0 ≤ μ ^ 2 * (μ / a) * μ ^ 2 := by positivity
      calc
        μ ^ 2 * (μ / a) * μ ^ 2 * (μ / a) ≤ μ ^ 2 * k * (μ + 1) ^ 2 * (μ / a) := by
          exact mul_le_mul_of_nonneg_right h2' (le_of_lt hkpos')
        _ ≤ μ ^ 2 * k * (μ + 1) ^ 2 * (k + 1) := by
          exact mul_le_mul_of_nonneg_left hk1ge (by positivity)
    calc
      μ ^ 6 / a ^ 2 = μ ^ 2 * (μ / a) * μ ^ 2 * (μ / a) := by
        field_simp
      _ ≤ μ ^ 2 * k * (μ + 1) ^ 2 * (k + 1) := h3'
      _ = μ ^ 2 * k * ((μ + 1) ^ 2 * (k + 1)) := by ring
  have hQpos : 0 < μ ^ 6 / a ^ 2 := by positivity
  have hHnonneg : 0 ≤ 1 / (μ ^ 2 * k) - 1 / ((μ + 1) ^ 2 * (k + 1)) := by
    rw [hH]
    exact div_nonneg hP0 (by positivity)
  rw [abs_of_nonneg hHnonneg, hH]
  calc
    (μ ^ 2 + 2 * μ * k + 2 * μ + k + 1) /
        (μ ^ 2 * k * ((μ + 1) ^ 2 * (k + 1)))
        ≤ ((3 * a + 4) * μ ^ 2) / (μ ^ 6 / a ^ 2) := by
          exact div_le_div₀ (by positivity) hP hQpos hQ
    _ = ((3 * a + 4) * a ^ 2) / μ ^ 4 := by
          field_simp


lemma hpmf_nonneg (a N z k : ℕ) : 0 ≤ hpmf a N z k := by
  unfold hpmf
  positivity

lemma hE_mono (a N z : ℕ) (f g : ℕ → ℝ)
    (h : ∀ k ∈ Finset.Icc z (min (a * z) N), f k ≤ g k) :
    hE a N z f ≤ hE a N z g := by
  unfold hE
  apply Finset.sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_right (h k hk) (hpmf_nonneg a N z k)

lemma hE_abs (a N z : ℕ) (f : ℕ → ℝ) :
    |hE a N z f| ≤ hE a N z (fun k => |f k|) := by
  unfold hE
  calc
    |∑ k ∈ Finset.Icc z (min (a * z) N), f k * hpmf a N z k|
        ≤ ∑ k ∈ Finset.Icc z (min (a * z) N), |f k * hpmf a N z k| := by
          exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.Icc z (min (a * z) N), |f k| * hpmf a N z k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [abs_mul, abs_of_nonneg (hpmf_nonneg a N z k)]


lemma hE_const_mul (a N z : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    hE a N z (fun k => c * f k) = c * hE a N z f := by
  unfold hE
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

lemma B_error (a N z : ℕ) (ha : 1 < a) (hz : 1 ≤ z) (hzN : z < N) (hN : 1 < N)
    (c : ℝ) (hc : 0 ≤ c) (hcz : c ≤ 2 * (z : ℝ) ^ 2)
    (μ : ℝ) (hμdef : μ = ((a * z : ℕ) : ℝ) * (N : ℝ) / (N + (a - 1) * z : ℕ)) :
    |c * ((hE a N z (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) - 1 / (μ * (μ + 1)))| ≤
      2 * ((3 * (a : ℝ) + 4) * a ^ 2) * ((a : ℝ) - 1) / z := by
  have ha1 : 1 ≤ a := by omega
  have hzN' : z ≤ N := by omega
  have hμ := hE_id a N z ha1 hz hzN' (by omega)
  rw [← hμdef] at hμ
  have hmean := mean_bounds a N z ha hz hzN
  rw [← hμdef] at hmean
  have hμge : (z : ℝ) ≤ μ := hmean.1
  have hμ1 : 1 ≤ μ := le_trans (by exact_mod_cast hz) hμge
  have hμpos : 0 < μ := lt_of_lt_of_le (by norm_num) hμ1
  have hsecond := hE_second_order a N z ha1 hz hzN' μ hμ hμpos
  have hbound : ∀ k ∈ Finset.Icc z (min (a * z) N),
      |((k : ℝ) - μ) ^ 2 *
          (1 / (μ ^ 2 * (k : ℝ)) - 1 / ((μ + 1) ^ 2 * ((k : ℝ) + 1)))| ≤
        ((3 * (a : ℝ) + 4) * a ^ 2 / μ ^ 4) * ((k : ℝ) - μ) ^ 2 := by
    intro k hk
    have hsb := support_bounds a N z ha hz hzN k hk
    rw [← hμdef] at hsb
    have hH := H_bound (a : ℝ) μ (k : ℝ) (by exact_mod_cast ha) hμ1 hsb.1 hsb.2
    have hsq : 0 ≤ ((k : ℝ) - μ) ^ 2 := sq_nonneg _
    rw [abs_mul, abs_of_nonneg hsq]
    calc
      ((k : ℝ) - μ) ^ 2 *
          |1 / (μ ^ 2 * (k : ℝ)) - 1 / ((μ + 1) ^ 2 * ((k : ℝ) + 1))|
          ≤ ((k : ℝ) - μ) ^ 2 * ((3 * (a : ℝ) + 4) * a ^ 2 / μ ^ 4) := by
            exact mul_le_mul_of_nonneg_left hH hsq
      _ = ((3 * (a : ℝ) + 4) * a ^ 2 / μ ^ 4) * ((k : ℝ) - μ) ^ 2 := by ring
  have hEbound :
      hE a N z (fun k =>
          |((k : ℝ) - μ) ^ 2 *
            (1 / (μ ^ 2 * (k : ℝ)) - 1 / ((μ + 1) ^ 2 * ((k : ℝ) + 1)))|) ≤
        ((3 * (a : ℝ) + 4) * a ^ 2 / μ ^ 4) *
          hE a N z (fun k => ((k : ℝ) - μ) ^ 2) := by
    have hmono := hE_mono a N z _ _ hbound
    rwa [hE_const_mul] at hmono
  have habs := hE_abs a N z (fun k =>
      ((k : ℝ) - μ) ^ 2 *
        (1 / (μ ^ 2 * (k : ℝ)) - 1 / ((μ + 1) ^ 2 * ((k : ℝ) + 1))))
  have hBsub :
      hE a N z (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1))) - 1 / (μ * (μ + 1)) =
        hE a N z (fun k =>
          ((k : ℝ) - μ) ^ 2 *
            (1 / (μ ^ 2 * (k : ℝ)) - 1 / ((μ + 1) ^ 2 * ((k : ℝ) + 1)))) := hsecond
  have hBabs :
      |hE a N z (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1))) - 1 / (μ * (μ + 1))| ≤
        ((3 * (a : ℝ) + 4) * a ^ 2 / μ ^ 4) *
          hE a N z (fun k => ((k : ℝ) - μ) ^ 2) := by
    rw [hBsub]
    exact le_trans habs hEbound
  have hv := hE_var_le a N z ha hz hzN hN
  rw [← hμdef] at hv
  have hcastm : (((a - 1) * z : ℕ) : ℝ) = ((a - 1 : ℕ) : ℝ) * z := by
    push_cast
    ring
  rw [hcastm] at hv
  have hC0 : 0 ≤ (3 * (a : ℝ) + 4) * a ^ 2 := by positivity
  have hμ4 : (z : ℝ) ^ 4 ≤ μ ^ 4 := by
    exact pow_le_pow_left₀ (by positivity) hμge 4
  have hzR : (0 : ℝ) < z := by exact_mod_cast hz
  have hvμ :
      ((3 * (a : ℝ) + 4) * a ^ 2 / μ ^ 4) *
          hE a N z (fun k => ((k : ℝ) - μ) ^ 2) ≤
        ((3 * (a : ℝ) + 4) * a ^ 2 / μ ^ 4) * (((a - 1 : ℕ) : ℝ) * z) := by
    have hcoef : 0 ≤ (3 * (a : ℝ) + 4) * a ^ 2 / μ ^ 4 := by positivity
    exact mul_le_mul_of_nonneg_left hv hcoef
  have hstep :
      ((3 * (a : ℝ) + 4) * a ^ 2 / μ ^ 4) * (((a - 1 : ℕ) : ℝ) * z) ≤
        ((3 * (a : ℝ) + 4) * a ^ 2 / (z : ℝ) ^ 4) * (((a - 1 : ℕ) : ℝ) * z) := by
    have hnn : 0 ≤ ((a - 1 : ℕ) : ℝ) * z := by positivity
    have hcoef : (3 * (a : ℝ) + 4) * a ^ 2 / μ ^ 4 ≤
        (3 * (a : ℝ) + 4) * a ^ 2 / (z : ℝ) ^ 4 := by
      exact div_le_div_of_nonneg_left hC0 (by positivity) hμ4
    exact mul_le_mul_of_nonneg_right hcoef hnn
  have hBerr :
      |hE a N z (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1))) - 1 / (μ * (μ + 1))| ≤
        ((3 * (a : ℝ) + 4) * a ^ 2 / (z : ℝ) ^ 4) * (((a - 1 : ℕ) : ℝ) * z) :=
    le_trans hBabs (le_trans hvμ hstep)
  have hcasta : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub ha1]
    simp
  rw [hcasta] at hBerr
  have hBerr2 :
      c * |hE a N z (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1))) - 1 / (μ * (μ + 1))| ≤
        c * (((3 * (a : ℝ) + 4) * a ^ 2 / (z : ℝ) ^ 4) * (((a : ℝ) - 1) * z)) := by
    exact mul_le_mul_of_nonneg_left hBerr hc
  have hfinal :
      c * (((3 * (a : ℝ) + 4) * a ^ 2 / (z : ℝ) ^ 4) * (((a : ℝ) - 1) * z)) ≤
        2 * ((3 * (a : ℝ) + 4) * a ^ 2) * ((a : ℝ) - 1) / z := by
    have ha1' : 0 ≤ (a : ℝ) - 1 := by
      exact_mod_cast (Nat.sub_pos_of_lt ha).le
    have hcoef : 0 ≤ (3 * (a : ℝ) + 4) * a ^ 2 / (z : ℝ) ^ 4 * (((a : ℝ) - 1) * z) := by positivity
    calc
      c * (((3 * (a : ℝ) + 4) * a ^ 2 / (z : ℝ) ^ 4) * (((a : ℝ) - 1) * z))
          ≤ (2 * (z : ℝ) ^ 2) *
              (((3 * (a : ℝ) + 4) * a ^ 2 / (z : ℝ) ^ 4) * (((a : ℝ) - 1) * z)) := by
            exact mul_le_mul_of_nonneg_right hcz hcoef
      _ = 2 * ((3 * (a : ℝ) + 4) * a ^ 2) * ((a : ℝ) - 1) / z := by
            field_simp [hzR.ne']
  rw [abs_mul, abs_of_nonneg hc]
  exact le_trans hBerr2 hfinal


lemma F_bound (a N x : ℕ) (ha : 1 < a) (hN : 0 < N) (hx : 1 ≤ x) (hxN : x + 1 < N) :
    |((x : ℝ) * ((x + 1 : ℕ) : ℝ) * ((a : ℝ) * N + 1)) /
        (((N + 1 : ℕ) : ℝ) * ((a * x + 1 : ℕ) : ℝ) * ((a * (x + 1) + 1 : ℕ) : ℝ)) -
        1 / (a : ℝ)| ≤
      ((a : ℝ) - 1) / ((a : ℝ) ^ 2 * ((N + 1 : ℕ) : ℝ)) +
        (4 * (a : ℝ) + 1) / ((a : ℝ) ^ 3 * x) := by
  have ha1 : 1 ≤ a := by omega
  have haR : (0 : ℝ) < a := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) ha1)
  have ha1' : (0 : ℝ) ≤ (a : ℝ) - 1 := by
    exact_mod_cast (Nat.sub_pos_of_lt ha).le
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hxR
  have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  have hDx : (0 : ℝ) < ((a * x + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hDy : (0 : ℝ) < ((a * (x + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  set S : ℝ := (x : ℝ) * ((x + 1 : ℕ) : ℝ) /
      (((a * x + 1 : ℕ) : ℝ) * ((a * (x + 1) + 1 : ℕ) : ℝ)) with hSdef
  have hS0 : 0 ≤ S := by
    rw [hSdef]
    positivity
  have hden : (a : ℝ) ^ 2 * ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) ≤
      ((a * x + 1 : ℕ) : ℝ) * ((a * (x + 1) + 1 : ℕ) : ℝ) := by
    have hax : (0 : ℝ) ≤ (a : ℝ) * x := mul_nonneg haR.le hxpos.le
    push_cast
    nlinarith
  have hS : S ≤ 1 / (a : ℝ) ^ 2 := by
    rw [hSdef, div_le_div_iff₀ (mul_pos hDx hDy) (by positivity : (0 : ℝ) < a ^ 2)]
    nlinarith [hden]
  have hSdiff_eq : 1 / (a : ℝ) ^ 2 - S =
      (a * (2 * (x : ℝ) + 1) + 1) /
        ((a : ℝ) ^ 2 * (((a * x + 1 : ℕ) : ℝ) * ((a * (x + 1) + 1 : ℕ) : ℝ))) := by
    rw [hSdef]
    field_simp [hDx.ne', hDy.ne', haR.ne']
    push_cast
    ring
  have hnum : a * (2 * (x : ℝ) + 1) + 1 ≤ (4 * a + 1) * x := by
    have h1 : (a : ℝ) ≤ a * x := by
      have := mul_le_mul_of_nonneg_left hxR haR.le
      simpa using this
    nlinarith
  have hdenlow : (a : ℝ) ^ 4 * x ^ 2 ≤
      a ^ 2 * (((a * x + 1 : ℕ) : ℝ) * ((a * (x + 1) + 1 : ℕ) : ℝ)) := by
    have h1 : (a : ℝ) * x ≤ ((a * x + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h2 : (a : ℝ) * x ≤ ((a * (x + 1) + 1 : ℕ) : ℝ) := by
      have hax : (0 : ℝ) ≤ a * x := mul_nonneg haR.le hxpos.le
      push_cast
      nlinarith
    have hmul := mul_le_mul h1 h2 (mul_nonneg haR.le hxpos.le) hDx.le
    calc
      (a : ℝ) ^ 4 * (x : ℝ) ^ 2 = a ^ 2 * ((a * x) * (a * x)) := by ring
      _ ≤ a ^ 2 * (((a * x + 1 : ℕ) : ℝ) * ((a * (x + 1) + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
  have hSdiff : 1 / (a : ℝ) ^ 2 - S ≤ (4 * a + 1) / (a ^ 4 * x) := by
    rw [hSdiff_eq]
    have hdenpos : (0 : ℝ) < a ^ 2 *
        (((a * x + 1 : ℕ) : ℝ) * ((a * (x + 1) + 1 : ℕ) : ℝ)) := by positivity
    have hRHSpos : (0 : ℝ) < a ^ 4 * x := by positivity
    rw [div_le_div_iff₀ hdenpos hRHSpos]
    calc
      (a * (2 * (x : ℝ) + 1) + 1) * (a ^ 4 * x) ≤ ((4 * a + 1) * x) * (a ^ 4 * x) :=
        mul_le_mul_of_nonneg_right hnum hRHSpos.le
      _ = (4 * a + 1) * (a ^ 4 * x ^ 2) := by ring
      _ ≤ (4 * a + 1) *
          (a ^ 2 * (((a * x + 1 : ℕ) : ℝ) * ((a * (x + 1) + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hdenlow (by positivity)
  have hRabs : |((a : ℝ) * N + 1) / ((N + 1 : ℕ) : ℝ) - a| = (a - 1) / ((N + 1 : ℕ) : ℝ) := by
    have heq : ((a : ℝ) * N + 1) / ((N + 1 : ℕ) : ℝ) - a = -(a - 1) / ((N + 1 : ℕ) : ℝ) := by
      field_simp [hN1.ne']
      push_cast
      ring
    rw [heq, abs_div, abs_neg, abs_of_nonneg ha1', abs_of_pos hN1]
  have hF : ((x : ℝ) * ((x + 1 : ℕ) : ℝ) * ((a : ℝ) * N + 1)) /
        (((N + 1 : ℕ) : ℝ) * ((a * x + 1 : ℕ) : ℝ) * ((a * (x + 1) + 1 : ℕ) : ℝ)) -
        1 / (a : ℝ) =
      (((a : ℝ) * N + 1) / ((N + 1 : ℕ) : ℝ) - a) * S + a * (S - 1 / (a : ℝ) ^ 2) := by
    rw [hSdef]
    field_simp [hN1.ne', hDx.ne', hDy.ne', haR.ne']
    push_cast
    ring
  calc
    |((x : ℝ) * ((x + 1 : ℕ) : ℝ) * ((a : ℝ) * N + 1)) /
        (((N + 1 : ℕ) : ℝ) * ((a * x + 1 : ℕ) : ℝ) * ((a * (x + 1) + 1 : ℕ) : ℝ)) -
        1 / (a : ℝ)| =
        |(((a : ℝ) * N + 1) / ((N + 1 : ℕ) : ℝ) - a) * S + a * (S - 1 / (a : ℝ) ^ 2)| := by
          rw [hF]
    _ ≤ |(((a : ℝ) * N + 1) / ((N + 1 : ℕ) : ℝ) - a) * S| + |a * (S - 1 / (a : ℝ) ^ 2)| :=
          abs_add_le _ _
    _ = (a - 1) / ((N + 1 : ℕ) : ℝ) * S + a * (1 / (a : ℝ) ^ 2 - S) := by
          rw [abs_mul, abs_mul, abs_of_pos haR, hRabs, abs_of_nonneg hS0,
            abs_of_nonpos (by linarith : S - 1 / (a : ℝ) ^ 2 ≤ 0)]
          ring
    _ ≤ (a - 1) / ((N + 1 : ℕ) : ℝ) * (1 / (a : ℝ) ^ 2) + a * ((4 * a + 1) / (a ^ 4 * x)) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hS (div_nonneg ha1' hN1.le)
          · exact mul_le_mul_of_nonneg_left hSdiff haR.le
    _ = (a - 1) / ((a : ℝ) ^ 2 * ((N + 1 : ℕ) : ℝ)) + (4 * (a : ℝ) + 1) / (a ^ 3 * x) := by
          field_simp [haR.ne', hxpos.ne']


lemma mean_diff (a N x : ℕ) (ha : 1 < a) (hN : 0 < N) (hx : 1 ≤ x) (hxN : x + 1 < N) :
    ((a * (x + 1) : ℕ) : ℝ) * N / (N + (a - 1) * (x + 1) : ℕ) -
        ((a * x : ℕ) : ℝ) * N / (N + (a - 1) * x : ℕ) =
      (a : ℝ) * N ^ 2 /
        (((N + (a - 1) * x : ℕ) : ℝ) * ((N + (a - 1) * (x + 1) : ℕ) : ℝ)) := by
  have ha1 : 1 ≤ a := by omega
  have hDx : (0 : ℝ) < ((N + (a - 1) * x : ℕ) : ℝ) := by
    have : 0 < N + (a - 1) * x := by omega
    exact_mod_cast this
  have hDy : (0 : ℝ) < ((N + (a - 1) * (x + 1) : ℕ) : ℝ) := by
    have : 0 < N + (a - 1) * (x + 1) := by omega
    exact_mod_cast this
  have hcasta : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub ha1]
    simp
  field_simp [hDx.ne', hDy.ne']
  push_cast
  rw [hcasta]
  ring


lemma f_mean_diff_bound (a N x : ℕ) (ha : 1 < a) (hN : 0 < N) (hx : 1 ≤ x) (hxN : x + 1 < N)
    (μx μy : ℝ)
    (hμx : μx = ((a * x : ℕ) : ℝ) * N / (N + (a - 1) * x : ℕ))
    (hμy : μy = ((a * (x + 1) : ℕ) : ℝ) * N / (N + (a - 1) * (x + 1) : ℕ)) :
    |(x : ℝ) * ((x + 1 : ℕ) : ℝ) * (1 / (μx * (μx + 1)) - 1 / (μy * (μy + 1)))| ≤
      (a : ℝ) * (3 * a + 1) / x := by
  have ha1 : 1 ≤ a := by omega
  have haR : (0 : ℝ) < a := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) ha1)
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hxR
  have hyR : (1 : ℝ) ≤ ((x + 1 : ℕ) : ℝ) := by
    have : (1 : ℕ) ≤ x + 1 := by omega
    exact_mod_cast this
  have hypos : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := lt_of_lt_of_le (by norm_num) hyR
  have hxN' : x < N := by omega
  have hyN : x + 1 < N := hxN
  have hxb := mean_bounds a N x ha hx hxN'
  have hyb := mean_bounds a N (x + 1) ha (by omega) hyN
  rw [← hμx] at hxb
  rw [← hμy] at hyb
  have hμxpos : 0 < μx := lt_of_lt_of_le hxpos hxb.1
  have hμypos : 0 < μy := lt_of_lt_of_le hypos hyb.1
  have hDx : (0 : ℝ) < ((N + (a - 1) * x : ℕ) : ℝ) := by
    have : 0 < N + (a - 1) * x := by omega
    exact_mod_cast this
  have hDy : (0 : ℝ) < ((N + (a - 1) * (x + 1) : ℕ) : ℝ) := by
    have : 0 < N + (a - 1) * (x + 1) := by omega
    exact_mod_cast this
  have hdiff := mean_diff a N x ha hN hx hxN
  rw [← hμx, ← hμy] at hdiff
  have hND : (N : ℝ) ^ 2 / (((N + (a - 1) * x : ℕ) : ℝ) *
      ((N + (a - 1) * (x + 1) : ℕ) : ℝ)) ≤ 1 := by
    have hNDx : (N : ℝ) ≤ ((N + (a - 1) * x : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right N _
    have hNDy : (N : ℝ) ≤ ((N + (a - 1) * (x + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right N _
    have hN2 : (N : ℝ) ^ 2 ≤ ((N + (a - 1) * x : ℕ) : ℝ) *
        ((N + (a - 1) * (x + 1) : ℕ) : ℝ) := by
      have := mul_le_mul hNDx hNDy (by positivity) hDx.le
      nlinarith
    rw [div_le_one (mul_pos hDx hDy)]
    exact hN2
  have hdiffle : μy - μx ≤ a := by
    rw [hdiff]
    have := mul_le_mul_of_nonneg_left hND haR.le
    simpa [mul_div_assoc] using this
  have hdiffnonneg : 0 ≤ μy - μx := by
    rw [hdiff]
    positivity
  have hsum : μy + μx + 1 ≤ (3 * a + 1) * x := by
    have hxup : μx ≤ (a : ℝ) * x := by
      have := hxb.2
      push_cast at this
      exact this
    have hyup : μy ≤ (a : ℝ) * ((x + 1 : ℕ) : ℝ) := by
      have := hyb.2
      exact_mod_cast this
    have h1 : (a : ℝ) ≤ a * x := by
      have := mul_le_mul_of_nonneg_left hxR haR.le
      simpa using this
    push_cast at hyup ⊢
    nlinarith
  have hsumnonneg : 0 ≤ μy + μx + 1 := by positivity
  have hdenpos : 0 < μx * (μx + 1) * (μy * (μy + 1)) := by positivity
  have hf : 1 / (μx * (μx + 1)) - 1 / (μy * (μy + 1)) =
      (μy - μx) * (μy + μx + 1) / (μx * (μx + 1) * (μy * (μy + 1))) := by
    field_simp [hμxpos.ne', hμypos.ne', (by positivity : μx + 1 ≠ 0), (by positivity : μy + 1 ≠ 0)]
    ring
  have hden' : ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) ^ 2 ≤
      μx * (μx + 1) * (μy * (μy + 1)) := by
    have h1 : (x : ℝ) ^ 2 ≤ μx * (μx + 1) := by
      have hsq : (x : ℝ) ^ 2 ≤ μx ^ 2 := pow_le_pow_left₀ hxpos.le hxb.1 2
      have := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1) : μx ≤ μx + 1) hμxpos.le
      nlinarith
    have h2 : ((x + 1 : ℕ) : ℝ) ^ 2 ≤ μy * (μy + 1) := by
      have hsq : ((x + 1 : ℕ) : ℝ) ^ 2 ≤ μy ^ 2 := pow_le_pow_left₀ hypos.le hyb.1 2
      have := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1) : μy ≤ μy + 1) hμypos.le
      nlinarith
    calc
      ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) ^ 2 = x ^ 2 * ((x + 1 : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ μx * (μx + 1) * (μy * (μy + 1)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
  have hcpos : (0 : ℝ) < x * ((x + 1 : ℕ) : ℝ) := mul_pos hxpos hypos
  have hnumbound : x * ((x + 1 : ℕ) : ℝ) * ((μy - μx) * (μy + μx + 1)) ≤
      x * ((x + 1 : ℕ) : ℝ) * (a * ((3 * a + 1) * x)) := by
    apply mul_le_mul_of_nonneg_left _ hcpos.le
    exact mul_le_mul hdiffle hsum hsumnonneg haR.le
  have hB0 : 0 ≤ x * ((x + 1 : ℕ) : ℝ) * (a * ((3 * a + 1) * x)) := by positivity
  have hLHSeq : x * ((x + 1 : ℕ) : ℝ) * (1 / (μx * (μx + 1)) - 1 / (μy * (μy + 1))) =
      (x * ((x + 1 : ℕ) : ℝ) * ((μy - μx) * (μy + μx + 1))) /
        (μx * (μx + 1) * (μy * (μy + 1))) := by
    rw [hf]
    ring
  have hfnonneg : 0 ≤ 1 / (μx * (μx + 1)) - 1 / (μy * (μy + 1)) := by
    rw [hf]
    exact div_nonneg (mul_nonneg hdiffnonneg hsumnonneg) hdenpos.le
  have hcfnonneg : 0 ≤ x * ((x + 1 : ℕ) : ℝ) *
      (1 / (μx * (μx + 1)) - 1 / (μy * (μy + 1))) := mul_nonneg hcpos.le hfnonneg
  rw [abs_of_nonneg hcfnonneg, hLHSeq]
  calc
    (x * ((x + 1 : ℕ) : ℝ) * ((μy - μx) * (μy + μx + 1))) /
        (μx * (μx + 1) * (μy * (μy + 1)))
        ≤ (x * ((x + 1 : ℕ) : ℝ) * (a * ((3 * a + 1) * x))) /
            (μx * (μx + 1) * (μy * (μy + 1))) :=
          div_le_div_of_nonneg_right hnumbound hdenpos.le
    _ ≤ (x * ((x + 1 : ℕ) : ℝ) * (a * ((3 * a + 1) * x))) /
            ((x * ((x + 1 : ℕ) : ℝ)) ^ 2) :=
          div_le_div_of_nonneg_left hB0 (pow_pos hcpos 2) hden'
    _ = a * ((3 * a + 1) * x) / (x * ((x + 1 : ℕ) : ℝ)) := by
          field_simp [hcpos.ne']
    _ ≤ a * ((3 * a + 1) * x) / (x * x) := by
          have hxy : (x : ℝ) * x ≤ x * ((x + 1 : ℕ) : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ hxpos.le
            exact_mod_cast Nat.le_succ x
          exact div_le_div_of_nonneg_left (by positivity) (mul_pos hxpos hxpos) hxy
    _ = a * (3 * a + 1) / x := by
          field_simp [hxpos.ne']


lemma cB_diff_bound (a N x : ℕ) (ha : 1 < a) (hN : 1 < N) (hx : 1 ≤ x) (hxN : x + 1 < N)
    (μx μy : ℝ)
    (hμx : μx = ((a * x : ℕ) : ℝ) * N / (N + (a - 1) * x : ℕ))
    (hμy : μy = ((a * (x + 1) : ℕ) : ℝ) * N / (N + (a - 1) * (x + 1) : ℕ)) :
    |(x : ℝ) * ((x + 1 : ℕ) : ℝ) *
        ((hE a N x (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) -
          hE a N (x + 1) (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1))))| ≤
      (4 * ((3 * (a : ℝ) + 4) * a ^ 2) * ((a : ℝ) - 1) + a * (3 * a + 1)) / x := by
  have hxN' : x < N := by omega
  have hyN : x + 1 < N := hxN
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hxR
  have hyR : (1 : ℝ) ≤ ((x + 1 : ℕ) : ℝ) := by
    have : (1 : ℕ) ≤ x + 1 := by omega
    exact_mod_cast this
  have hypos : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := lt_of_lt_of_le (by norm_num) hyR
  have hc0 : (0 : ℝ) ≤ x * ((x + 1 : ℕ) : ℝ) := mul_nonneg hxpos.le hypos.le
  have hczx : (x : ℝ) * ((x + 1 : ℕ) : ℝ) ≤ 2 * (x : ℝ) ^ 2 := by
    push_cast
    nlinarith
  have hczy : (x : ℝ) * ((x + 1 : ℕ) : ℝ) ≤ 2 * ((x + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast
    nlinarith
  have hxB := B_error a N x ha hx hxN' hN (x * ((x + 1 : ℕ) : ℝ)) hc0 hczx μx hμx
  have hyB := B_error a N (x + 1) ha (by omega) hyN hN (x * ((x + 1 : ℕ) : ℝ)) hc0 hczy μy hμy
  have hf := f_mean_diff_bound a N x ha (by omega) hx hxN μx μy hμx hμy
  have hC0 : (0 : ℝ) ≤ 2 * ((3 * (a : ℝ) + 4) * a ^ 2) * ((a : ℝ) - 1) := by
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (le_of_lt ha)
    positivity
  have hxy : (x : ℝ) ≤ ((x + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ x
  have hyB' : |x * ((x + 1 : ℕ) : ℝ) *
        ((hE a N (x + 1) (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) -
          1 / (μy * (μy + 1)))| ≤
        2 * ((3 * (a : ℝ) + 4) * a ^ 2) * ((a : ℝ) - 1) / x := by
    exact le_trans hyB (div_le_div_of_nonneg_left hC0 hxpos hxy)
  have hdecomp : x * ((x + 1 : ℕ) : ℝ) *
        ((hE a N x (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) -
          hE a N (x + 1) (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) =
      x * ((x + 1 : ℕ) : ℝ) * ((hE a N x (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) -
          1 / (μx * (μx + 1))) +
        (-(x * ((x + 1 : ℕ) : ℝ) * ((hE a N (x + 1) (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) -
          1 / (μy * (μy + 1)))) +
          x * ((x + 1 : ℕ) : ℝ) * (1 / (μx * (μx + 1)) - 1 / (μy * (μy + 1)))) := by
    ring
  rw [hdecomp]
  calc
    |x * ((x + 1 : ℕ) : ℝ) * ((hE a N x (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) -
          1 / (μx * (μx + 1))) +
        (-(x * ((x + 1 : ℕ) : ℝ) * ((hE a N (x + 1) (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) -
          1 / (μy * (μy + 1)))) +
          x * ((x + 1 : ℕ) : ℝ) * (1 / (μx * (μx + 1)) - 1 / (μy * (μy + 1))))|
        ≤ |x * ((x + 1 : ℕ) : ℝ) * ((hE a N x (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) -
          1 / (μx * (μx + 1)))| +
          |-(x * ((x + 1 : ℕ) : ℝ) * ((hE a N (x + 1) (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) -
          1 / (μy * (μy + 1)))) +
          x * ((x + 1 : ℕ) : ℝ) * (1 / (μx * (μx + 1)) - 1 / (μy * (μy + 1)))| :=
            abs_add_le _ _
    _ ≤ |x * ((x + 1 : ℕ) : ℝ) * ((hE a N x (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) -
          1 / (μx * (μx + 1)))| +
          (|-(x * ((x + 1 : ℕ) : ℝ) * ((hE a N (x + 1) (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) -
          1 / (μy * (μy + 1))))| +
          |x * ((x + 1 : ℕ) : ℝ) * (1 / (μx * (μx + 1)) - 1 / (μy * (μy + 1)))|) :=
            add_le_add_right (abs_add_le _ _) _
    _ = |x * ((x + 1 : ℕ) : ℝ) * ((hE a N x (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) -
          1 / (μx * (μx + 1)))| +
          (|x * ((x + 1 : ℕ) : ℝ) * ((hE a N (x + 1) (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) -
          1 / (μy * (μy + 1)))| +
          |x * ((x + 1 : ℕ) : ℝ) * (1 / (μx * (μx + 1)) - 1 / (μy * (μy + 1)))|) := by
            rw [abs_neg]
    _ ≤ (2 * ((3 * (a : ℝ) + 4) * a ^ 2) * ((a : ℝ) - 1) / x) +
          ((2 * ((3 * (a : ℝ) + 4) * a ^ 2) * ((a : ℝ) - 1) / x) + a * (3 * a + 1) / x) := by
            exact add_le_add hxB (add_le_add hyB' hf)
    _ = (4 * ((3 * (a : ℝ) + 4) * a ^ 2) * ((a : ℝ) - 1) + a * (3 * a + 1)) / x := by
            ring


lemma hE_add (a N z : ℕ) (f g : ℕ → ℝ) :
    hE a N z (fun k => f k + g k) = hE a N z f + hE a N z g := by
  unfold hE
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

lemma expected_decomp (a N z : ℕ) (hz : 1 ≤ z) (hzN : z ≤ N) (c : ℝ) :
    hE a N z (fun k => c / (k : ℝ)) =
      c * hE a N z (fun k => 1 / ((k : ℝ) + 1)) +
        c * hE a N z (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1))) := by
  have hcong := hE_congr a N z (fun k => c / (k : ℝ))
    (fun k => c * (1 / ((k : ℝ) + 1)) + c * (1 / ((k : ℝ) * ((k : ℝ) + 1)))) (by
      intro k hk
      have hkz : z ≤ k := (Finset.mem_Icc.mp hk).1
      have hkpos : (0 : ℝ) < k := by
        exact_mod_cast lt_of_lt_of_le hz hkz
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hkpos.ne', hk1])
  rw [hcong, hE_add, hE_const_mul, hE_const_mul]

lemma D_eq_F_plus_B (a N x : ℕ) (ha : 1 < a) (hN : 0 < N) (hx : 1 ≤ x) (hxN : x + 1 < N) :
    expectedQuotient a N x ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) -
        expectedQuotient a N (x + 1) ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) =
      ((x : ℝ) * ((x + 1 : ℕ) : ℝ) * ((a : ℝ) * N + 1)) /
          (((N + 1 : ℕ) : ℝ) * ((a * x + 1 : ℕ) : ℝ) * ((a * (x + 1) + 1 : ℕ) : ℝ)) +
        (x : ℝ) * ((x + 1 : ℕ) : ℝ) *
          ((hE a N x (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) -
            hE a N (x + 1) (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) := by
  have hxN' : x ≤ N := by omega
  have hyN : x + 1 ≤ N := by omega
  rw [expectedQuotient_eq_hE, expectedQuotient_eq_hE,
    expected_decomp a N x hx hxN', expected_decomp a N (x + 1) (by omega) hyN,
    ← F_identity a N x ha hN hx hxN]
  ring


lemma large_x_bound (a N x : ℕ) (ha : 1 < a) (hN : 1 < N) (hx : 1 ≤ x) (hxN : x + 1 < N) :
    |expectedQuotient a N x ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) -
        expectedQuotient a N (x + 1) ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) - 1 / (a : ℝ)| ≤
      ((a : ℝ) - 1) / ((a : ℝ) ^ 2 * ((N + 1 : ℕ) : ℝ)) +
        (((4 * a + 1) / a ^ 3) +
          (4 * ((3 * (a : ℝ) + 4) * a ^ 2) * ((a : ℝ) - 1) + a * (3 * a + 1))) / x := by
  have hD := D_eq_F_plus_B a N x ha (by omega) hx hxN
  have hF := F_bound a N x ha (by omega) hx hxN
  have hcB := cB_diff_bound a N x ha hN hx hxN
    (((a * x : ℕ) : ℝ) * N / (N + (a - 1) * x : ℕ))
    (((a * (x + 1) : ℕ) : ℝ) * N / (N + (a - 1) * (x + 1) : ℕ)) rfl rfl
  have hdecomp : expectedQuotient a N x ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) -
        expectedQuotient a N (x + 1) ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) - 1 / (a : ℝ) =
      (((x : ℝ) * ((x + 1 : ℕ) : ℝ) * ((a : ℝ) * N + 1)) /
          (((N + 1 : ℕ) : ℝ) * ((a * x + 1 : ℕ) : ℝ) * ((a * (x + 1) + 1 : ℕ) : ℝ)) -
        1 / (a : ℝ)) +
        (x : ℝ) * ((x + 1 : ℕ) : ℝ) *
          ((hE a N x (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) -
            hE a N (x + 1) (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) := by
    rw [hD]
    ring
  rw [hdecomp]
  calc
    |(((x : ℝ) * ((x + 1 : ℕ) : ℝ) * ((a : ℝ) * N + 1)) /
          (((N + 1 : ℕ) : ℝ) * ((a * x + 1 : ℕ) : ℝ) * ((a * (x + 1) + 1 : ℕ) : ℝ)) -
        1 / (a : ℝ)) +
        (x : ℝ) * ((x + 1 : ℕ) : ℝ) *
          ((hE a N x (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) -
            hE a N (x + 1) (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1))))|
        ≤ |((x : ℝ) * ((x + 1 : ℕ) : ℝ) * ((a : ℝ) * N + 1)) /
          (((N + 1 : ℕ) : ℝ) * ((a * x + 1 : ℕ) : ℝ) * ((a * (x + 1) + 1 : ℕ) : ℝ)) -
        1 / (a : ℝ)| +
        |(x : ℝ) * ((x + 1 : ℕ) : ℝ) *
          ((hE a N x (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) -
            hE a N (x + 1) (fun k => 1 / ((k : ℝ) * ((k : ℝ) + 1))))| := abs_add_le _ _
    _ ≤ (((a : ℝ) - 1) / ((a : ℝ) ^ 2 * ((N + 1 : ℕ) : ℝ)) +
          (4 * (a : ℝ) + 1) / (a ^ 3 * x)) +
          ((4 * ((3 * (a : ℝ) + 4) * a ^ 2) * ((a : ℝ) - 1) + a * (3 * a + 1)) / x) :=
          add_le_add hF hcB
    _ = ((a : ℝ) - 1) / ((a : ℝ) ^ 2 * ((N + 1 : ℕ) : ℝ)) +
        (((4 * a + 1) / a ^ 3) +
          (4 * ((3 * (a : ℝ) + 4) * a ^ 2) * ((a : ℝ) - 1) + a * (3 * a + 1))) / x := by
          ring


lemma hE_const_sub (a N z : ℕ) (ha : 1 ≤ a) (hzN : z ≤ N) (c : ℝ) :
    hE a N z (fun k => c - (k : ℝ)) = c - hE a N z (fun k => (k : ℝ)) := by
  have h := hE_add_const_mul a N z ha hzN (fun _ => c) (fun k => (k : ℝ)) (-1) 0
  have hc := hE_const a N z ha hzN c
  simp only [add_zero, neg_mul, one_mul] at h
  rw [hc] at h
  simpa [sub_eq_add_neg] using h

lemma bounded_z_error (a N z : ℕ) (ha : 1 < a) (hz : 1 ≤ z) (hzN : z < N) (hN : 1 < N)
    (c : ℝ) (hc : 0 ≤ c) :
    |hE a N z (fun k => c / (k : ℝ)) - c / ((a : ℝ) * z)| ≤
      (c / z) * ((a : ℝ) * ((a : ℝ) - 1) * z ^ 2 / N) := by
  have ha1 : 1 ≤ a := by omega
  have hzN' : z ≤ N := by omega
  have haR : (0 : ℝ) < a := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) ha1)
  have hzR : (0 : ℝ) < z := by exact_mod_cast hz
  have hNR : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) (le_of_lt hN))
  have hMpos : (0 : ℝ) < ((N + (a - 1) * z : ℕ) : ℝ) := by
    have : 0 < N + (a - 1) * z := by omega
    exact_mod_cast this
  have hNM : (N : ℝ) ≤ ((N + (a - 1) * z : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right N _
  have hμ := hE_id a N z ha1 hz hzN' (by omega)
  have hcasta : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub ha1]
    simp
  have hμdiff : (a : ℝ) * z - ((a * z : ℕ) : ℝ) * N / (N + (a - 1) * z : ℕ) =
      (a : ℝ) * ((a : ℝ) - 1) * z ^ 2 / ((N + (a - 1) * z : ℕ) : ℝ) := by
    have hM : ((N + (a - 1) * z : ℕ) : ℝ) = N + ((a : ℝ) - 1) * z := by
      push_cast
      rw [hcasta]
    rw [hM]
    have hM' : (N : ℝ) + (a - 1) * z ≠ 0 := by
      have : (0 : ℝ) < N + (a - 1) * z := by
        rw [← hM]
        exact hMpos
      exact this.ne'
    push_cast
    have hA : (a : ℝ) * z * (N + (a - 1) * z) - (a : ℝ) * z * N =
        a * (a - 1) * z ^ 2 := by ring
    have hfrac : (a : ℝ) * z - (a : ℝ) * z * N / (N + (a - 1) * z) =
        ((a : ℝ) * z * (N + (a - 1) * z) - (a : ℝ) * z * N) / (N + (a - 1) * z) := by
      field_simp [hM']
      rw [sub_div]
      have hM'' : (N : ℝ) + z * (a - 1) ≠ 0 := by
        rwa [mul_comm ((a:ℝ) - 1) (z:ℝ)] at hM'
      rw [div_self hM'']
    rw [hfrac, hA]
  have hμdiffle : (a : ℝ) * z - ((a * z : ℕ) : ℝ) * N / (N + (a - 1) * z : ℕ) ≤
      (a : ℝ) * ((a : ℝ) - 1) * z ^ 2 / N := by
    rw [hμdiff]
    apply div_le_div_of_nonneg_left _ hNR hNM
    have : (0 : ℝ) ≤ (a : ℝ) - 1 := by
      exact_mod_cast (Nat.sub_pos_of_lt ha).le
    positivity
  have hμdiffnonneg : 0 ≤ (a : ℝ) * z - ((a * z : ℕ) : ℝ) * N / (N + (a - 1) * z : ℕ) := by
    rw [hμdiff]
    have : (0 : ℝ) ≤ (a : ℝ) - 1 := by
      exact_mod_cast (Nat.sub_pos_of_lt ha).le
    positivity
  have hsub := hE_sub_const a N z ha1 hzN' (fun k => c / (k : ℝ)) (c / ((a : ℝ) * z))
  have hpoint : ∀ k ∈ Finset.Icc z (min (a * z) N),
      |c / (k : ℝ) - c / ((a : ℝ) * z)| ≤ (c / z) * ((a : ℝ) * z - k) := by
    intro k hk
    have hkz : z ≤ k := (Finset.mem_Icc.mp hk).1
    have hkmin : k ≤ min (a * z) N := (Finset.mem_Icc.mp hk).2
    have hkupper : k ≤ a * z := le_trans hkmin (Nat.min_le_left _ _)
    have hkpos : (0 : ℝ) < k := by exact_mod_cast lt_of_lt_of_le hz hkz
    have hkzR : (z : ℝ) ≤ k := by exact_mod_cast hkz
    have hkupperR : (k : ℝ) ≤ a * z := by exact_mod_cast hkupper
    have hdiff : (0 : ℝ) ≤ a * z - k := sub_nonneg.mpr hkupperR
    have hcz : 0 ≤ c / z := div_nonneg hc hzR.le
    rcases eq_or_lt_of_le hkupper with heq | hlt
    · have heqR : (k : ℝ) = a * z := by exact_mod_cast heq
      rw [heqR]
      simp
    · have h1 : (1 : ℝ) ≤ a * z - k := by
        have := Nat.sub_pos_of_lt hlt
        have hcast : ((a * z - k : ℕ) : ℝ) = a * z - k := by
          rw [Nat.cast_sub hkupper]
          push_cast
          ring
        rw [← hcast]
        exact_mod_cast this
      have hck : c / k ≤ c / z := div_le_div_of_nonneg_left hc hzR hkzR
      have hcaz : c / (a * z) ≤ c / z := by
        apply div_le_div_of_nonneg_left hc hzR
        have : (1 : ℝ) ≤ a := by exact_mod_cast ha1
        nlinarith
      have hcaznonneg : 0 ≤ c / (a * z) := div_nonneg hc (mul_pos haR hzR).le
      have hcknonneg : 0 ≤ c / k := div_nonneg hc hkpos.le
      have habs : |c / k - c / (a * z)| ≤ c / z := by
        rw [abs_le]
        constructor <;> linarith
      exact le_trans habs (le_mul_of_one_le_right hcz h1)
  have habs := hE_abs a N z (fun k => c / (k : ℝ) - c / ((a : ℝ) * z))
  have hmono := hE_mono a N z _ _ hpoint
  have hconstsub := hE_const_sub a N z ha1 hzN' (a * z : ℝ)
  have hmul := hE_const_mul a N z (c / z) (fun k => (a : ℝ) * z - k)
  rw [hconstsub] at hmul
  calc
    |hE a N z (fun k => c / (k : ℝ)) - c / ((a : ℝ) * z)|
        = |hE a N z (fun k => c / (k : ℝ) - c / ((a : ℝ) * z))| := by
          rw [hsub]
    _ ≤ hE a N z (fun k => |c / (k : ℝ) - c / ((a : ℝ) * z)|) := habs
    _ ≤ hE a N z (fun k => (c / z) * ((a : ℝ) * z - k)) := hmono
    _ = (c / z) * ((a : ℝ) * z - hE a N z (fun k => (k : ℝ))) := hmul
    _ = (c / z) * ((a : ℝ) * z - ((a * z : ℕ) : ℝ) * N / (N + (a - 1) * z : ℕ)) := by
          rw [hμ]
    _ ≤ (c / z) * ((a : ℝ) * ((a : ℝ) - 1) * z ^ 2 / N) :=
          mul_le_mul_of_nonneg_left hμdiffle (div_nonneg hc hzR.le)


lemma bounded_x_bound (a N x : ℕ) (ha : 1 < a) (hN : 1 < N) (hx : 1 ≤ x) (hxN : x + 1 < N) :
    |expectedQuotient a N x ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) -
        expectedQuotient a N (x + 1) ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) - 1 / (a : ℝ)| ≤
      ((x + 1 : ℕ) : ℝ) * ((a : ℝ) * ((a : ℝ) - 1) * x ^ 2 / N) +
        (x : ℝ) * ((a : ℝ) * ((a : ℝ) - 1) * ((x + 1 : ℕ) : ℝ) ^ 2 / N) := by
  have hxN' : x < N := by omega
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  have hypos : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := by
    have : 0 < x + 1 := by omega
    exact_mod_cast this
  have haR : (0 : ℝ) < a := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) (le_of_lt ha))
  have hc : (0 : ℝ) ≤ x * ((x + 1 : ℕ) : ℝ) := mul_nonneg hxpos.le hypos.le
  have hxerr := bounded_z_error a N x ha hx hxN' hN (x * ((x + 1 : ℕ) : ℝ)) hc
  have hyerr := bounded_z_error a N (x + 1) ha (by omega) hxN hN (x * ((x + 1 : ℕ) : ℝ)) hc
  have hcx : (x : ℝ) * ((x + 1 : ℕ) : ℝ) / x = ((x + 1 : ℕ) : ℝ) := by
    field_simp [hxpos.ne']
  have hcy : (x : ℝ) * ((x + 1 : ℕ) : ℝ) / ((x + 1 : ℕ) : ℝ) = x := by
    field_simp [hypos.ne']
  rw [hcx] at hxerr
  rw [hcy] at hyerr
  rw [expectedQuotient_eq_hE, expectedQuotient_eq_hE]
  have htarget : (x : ℝ) * ((x + 1 : ℕ) : ℝ) / ((a : ℝ) * x) -
        (x : ℝ) * ((x + 1 : ℕ) : ℝ) / ((a : ℝ) * ((x + 1 : ℕ) : ℝ)) - 1 / (a : ℝ) = 0 := by
    field_simp [hxpos.ne', hypos.ne', haR.ne']
    push_cast
    ring
  have hdecomp : hE a N x (fun k => (x : ℝ) * ((x + 1 : ℕ) : ℝ) / (k : ℝ)) -
        hE a N (x + 1) (fun k => (x : ℝ) * ((x + 1 : ℕ) : ℝ) / (k : ℝ)) - 1 / (a : ℝ) =
      (hE a N x (fun k => (x : ℝ) * ((x + 1 : ℕ) : ℝ) / (k : ℝ)) -
          (x : ℝ) * ((x + 1 : ℕ) : ℝ) / ((a : ℝ) * x)) -
        (hE a N (x + 1) (fun k => (x : ℝ) * ((x + 1 : ℕ) : ℝ) / (k : ℝ)) -
          (x : ℝ) * ((x + 1 : ℕ) : ℝ) / ((a : ℝ) * ((x + 1 : ℕ) : ℝ))) := by
    linarith [htarget]
  rw [hdecomp]
  exact le_trans (abs_sub _ _) (add_le_add hxerr hyerr)


theorem claim_holds : Src.S_mo_195442.Claim := by
  intro a ha ε hε
  have ha1 : 1 ≤ a := by omega
  have haR : (0 : ℝ) < a := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) ha1)
  have ha1' : (0 : ℝ) ≤ (a : ℝ) - 1 := by
    exact_mod_cast (Nat.sub_pos_of_lt ha).le
  set C : ℝ := ((4 * (a : ℝ) + 1) / a ^ 3) +
      (4 * ((3 * (a : ℝ) + 4) * a ^ 2) * ((a : ℝ) - 1) + a * (3 * a + 1)) with hCdef
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * C / ε)
  have hKpos : (0 : ℝ) < K := by
    exact lt_of_le_of_lt (div_nonneg (mul_nonneg (by norm_num) hC0) hε.le) hK
  have hKbound : C / K < ε / 2 := by
    have h2 : 2 * C < K * ε := (div_lt_iff₀ hε).mp hK
    rw [div_lt_iff₀ hKpos]
    linarith
  set BK : ℝ := ((K + 1 : ℕ) : ℝ) * ((a : ℝ) * ((a : ℝ) - 1) * K ^ 2) +
      (K : ℝ) * ((a : ℝ) * ((a : ℝ) - 1) * ((K + 1 : ℕ) : ℝ) ^ 2) with hBKdef
  have hA0 : 0 ≤ (a : ℝ) * ((a : ℝ) - 1) := mul_nonneg haR.le ha1'
  have hBK0 : 0 ≤ BK := by
    rw [hBKdef]
    have h1 : 0 ≤ ((K + 1 : ℕ) : ℝ) * ((a : ℝ) * ((a : ℝ) - 1) * K ^ 2) := by positivity
    have h2 : 0 ≤ (K : ℝ) * ((a : ℝ) * ((a : ℝ) - 1) * ((K + 1 : ℕ) : ℝ) ^ 2) := by positivity
    exact add_nonneg h1 h2
  obtain ⟨N1, hN1⟩ := exists_nat_gt (2 * ((a : ℝ) - 1) / (a ^ 2 * ε))
  obtain ⟨N2, hN2⟩ := exists_nat_gt (BK / ε)
  refine ⟨max 1 (max N1 N2), ?_⟩
  intro N hNpos hNgt x hx hxN
  show |expectedQuotient a N x ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) -
        expectedQuotient a N (x + 1) ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) - 1 / (a : ℝ)| < ε
  have h1N : 1 < N := lt_of_le_of_lt (le_max_left _ _) hNgt
  have hN1lt : N1 < N := lt_of_le_of_lt
    (le_trans (le_max_left N1 N2) (le_max_right 1 (max N1 N2))) hNgt
  have hN2lt : N2 < N := lt_of_le_of_lt
    (le_trans (le_max_right N1 N2) (le_max_right 1 (max N1 N2))) hNgt
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hNp : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  have hA_N : ((a : ℝ) - 1) / ((a : ℝ) ^ 2 * ((N + 1 : ℕ) : ℝ)) < ε / 2 := by
    have hN1R : (N1 : ℝ) < N := by exact_mod_cast hN1lt
    have hlt : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self N
    have hgt : 2 * ((a : ℝ) - 1) / (a ^ 2 * ε) < ((N + 1 : ℕ) : ℝ) :=
      lt_trans (lt_trans hN1 hN1R) hlt
    have hden : (0 : ℝ) < a ^ 2 * ε := by positivity
    have h2 := (div_lt_iff₀ hden).mp hgt
    rw [div_lt_iff₀ (mul_pos (by positivity : (0:ℝ) < a ^ 2) hNp)]
    nlinarith
  have hBK_N : BK / N < ε := by
    have hN2R : (N2 : ℝ) < N := by exact_mod_cast hN2lt
    have hgt : BK / ε < N := lt_trans hN2 hN2R
    have h2 := (div_lt_iff₀ hε).mp hgt
    rw [div_lt_iff₀ hNR]
    nlinarith
  have hlarge := large_x_bound a N x ha h1N hx hxN
  rw [← hCdef] at hlarge
  have hbound := bounded_x_bound a N x ha h1N hx hxN
  by_cases hxK : K ≤ x
  · have hCx : C / x ≤ C / K := div_le_div_of_nonneg_left hC0 hKpos (by exact_mod_cast hxK)
    calc
      |expectedQuotient a N x ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) -
            expectedQuotient a N (x + 1) ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) - 1 / (a : ℝ)|
          ≤ ((a : ℝ) - 1) / ((a : ℝ) ^ 2 * ((N + 1 : ℕ) : ℝ)) + C / x := hlarge
      _ < ε / 2 + ε / 2 := add_lt_add hA_N (lt_of_le_of_lt hCx hKbound)
      _ = ε := add_halves ε
  · have hxK' : x < K := lt_of_not_ge hxK
    have hxxK : (x : ℝ) ≤ K := by exact_mod_cast le_of_lt hxK'
    have hyyK : ((x + 1 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (le_of_lt hxK') 1
    have hx2 : (x : ℝ) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by positivity) hxxK 2
    have hy2 : ((x + 1 : ℕ) : ℝ) ^ 2 ≤ ((K + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hyyK 2
    have hterm1 : ((x + 1 : ℕ) : ℝ) * ((a : ℝ) * ((a : ℝ) - 1) * x ^ 2 / N) ≤
        ((K + 1 : ℕ) : ℝ) * ((a : ℝ) * ((a : ℝ) - 1) * K ^ 2 / N) := by
      apply mul_le_mul hyyK _ (by positivity) (by positivity)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 hA0) hNR.le
    have hterm2 : (x : ℝ) * ((a : ℝ) * ((a : ℝ) - 1) * ((x + 1 : ℕ) : ℝ) ^ 2 / N) ≤
        (K : ℝ) * ((a : ℝ) * ((a : ℝ) - 1) * ((K + 1 : ℕ) : ℝ) ^ 2 / N) := by
      apply mul_le_mul hxxK _ (by positivity) (by positivity)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy2 hA0) hNR.le
    have hle : ((x + 1 : ℕ) : ℝ) * ((a : ℝ) * ((a : ℝ) - 1) * x ^ 2 / N) +
          (x : ℝ) * ((a : ℝ) * ((a : ℝ) - 1) * ((x + 1 : ℕ) : ℝ) ^ 2 / N) ≤ BK / N := by
      rw [hBKdef]
      have hsplit : ((K + 1 : ℕ) : ℝ) * ((a : ℝ) * ((a : ℝ) - 1) * K ^ 2 / N) +
            (K : ℝ) * ((a : ℝ) * ((a : ℝ) - 1) * ((K + 1 : ℕ) : ℝ) ^ 2 / N) =
          (((K + 1 : ℕ) : ℝ) * ((a : ℝ) * ((a : ℝ) - 1) * K ^ 2) +
            (K : ℝ) * ((a : ℝ) * ((a : ℝ) - 1) * ((K + 1 : ℕ) : ℝ) ^ 2)) / N := by
        ring
      exact le_trans (add_le_add hterm1 hterm2) (le_of_eq hsplit)
    exact lt_of_le_of_lt (le_trans hbound hle) hBK_N

end Task

namespace Src.S_mo_195442.Bridge

lemma mul_reciprocalMean (a N z : ℕ) (ha : 1 ≤ a) (hz : z ≤ N) (c : ℝ) :
    c * OMA.S_mo_195442.reciprocalMean a N z = expectedQuotient a N z c := by
  unfold OMA.S_mo_195442.reciprocalMean OMA.S_mo_195442.average OMA.S_mo_195442.mass
    expectedQuotient
  have hden : a * z + (N - z) = N + (a - 1) * z := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel, add_mul, one_mul]
    omega
  rw [hden, Finset.mul_sum]
  symm
  calc
    _ = ∑ k ∈ Finset.Icc z (min (a * z) N), c * ((Nat.choose (a * z) k : ℝ) *
          (Nat.choose (N - z) (N - k) : ℝ) / (Nat.choose (N + (a - 1) * z) N : ℝ) *
            (1 / (k : ℝ))) :=
      Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by
      apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_range]
        omega
      · intro k hkN hk
        simp only [Finset.mem_range] at hkN
        simp only [Finset.mem_Icc, not_and_or, not_le] at hk
        rcases hk with hk | hk
        · rw [Nat.choose_eq_zero_of_lt (by omega : N - z < N - k)]
          simp
        · rw [Nat.choose_eq_zero_of_lt (by omega : a * z < k)]
          simp

end Src.S_mo_195442.Bridge

open Src.S_mo_195442 Src.S_mo_195442.Bridge in
theorem OMA.solution : type_of% @OMA.S_mo_195442.main := by
  intro a ha ε hε
  obtain ⟨N₀, hN₀⟩ := Task.claim_holds a ha ε hε
  refine ⟨N₀ + 1, fun N hN x hx hxN => ?_⟩
  have h := hN₀ N (by omega) (by omega) x hx hxN
  dsimp only at h
  push_cast at h
  rw [mul_sub, mul_reciprocalMean a N x (by omega) (by omega),
    mul_reciprocalMean a N (x + 1) (by omega) (by omega)]
  exact h
