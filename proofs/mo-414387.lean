import OMAStatements.S_mo_414387

namespace OMA.S_mo_414387
open scoped BigOperators

lemma counter_cos_tel (x : ℝ) (k : ℕ) :
    Real.sin x * (1 + 2 * ∑ j ∈ Finset.range k, Real.cos (2 * ((j : ℝ) + 1) * x)) =
      Real.sin ((2 * (k : ℝ) + 1) * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h (y : ℝ) : Real.sin (y + x) - Real.sin (y - x) =
        2 * Real.sin x * Real.cos y := by
      rw [Real.sin_add, Real.sin_sub]
      ring
    have hp := h (2 * ((k : ℝ) + 1) * x)
    rw [show 2 * ((k : ℝ) + 1) * x + x = (2 * ((k : ℝ) + 1) + 1) * x by ring,
      show 2 * ((k : ℝ) + 1) * x - x = (2 * (k : ℝ) + 1) * x by ring] at hp
    linear_combination ih - hp

lemma counter_cos (k m : ℕ) (hm : 1 ≤ m) (hlt : m < 2*k+1) :
    1 + 2 * ∑ j ∈ Finset.range k,
       Real.cos ((2 * Real.pi * ((j : ℝ) + 1) / (2 * (k : ℝ) + 1)) * (m : ℝ)) = 0 := by
  let x := Real.pi * (m : ℝ) / (2 * (k : ℝ) + 1)
  have hd : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hm' : (m : ℝ) < 2 * (k : ℝ) + 1 := by exact_mod_cast hlt
  have hxp : 0 < x := by dsimp [x]; positivity
  have hxlt : x < Real.pi := (div_lt_iff₀ hd).2 (by nlinarith [Real.pi_pos])
  have hxmul : (2 * (k : ℝ) + 1) * x = (m : ℝ) * Real.pi := by
    dsimp [x]
    field_simp
  have h := counter_cos_tel x k
  rw [hxmul, Real.sin_nat_mul_pi] at h
  have hs := (mul_eq_zero.mp h).resolve_left (Real.sin_pos_of_pos_of_lt_pi hxp hxlt).ne'
  convert hs using 2
  apply congrArg (fun t : ℝ => 2 * t)
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  dsimp [x]
  ring

noncomputable def counterHeight (N j : ℕ) : ℝ :=
  if j < N / 2 then Real.exp (-(N : ℝ)) / ((N : ℝ) + 1) else 1 + (N : ℝ) + (j : ℝ)

noncomputable def counterAngle (N j : ℕ) : ℝ :=
  if j < N / 2 then 2 * Real.pi * ((j : ℝ) + 1) / (2 * ((N / 2 : ℕ) : ℝ) + 1)
  else Real.pi / 8

noncomputable def counterC (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  Fin.cases 0 (fun j => counterHeight N j.val) i

noncomputable def counterG (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  Fin.cases 0 (fun j => counterAngle N j.val) i

lemma counter_split (f : ℕ → ℝ) (N k : ℕ) (hk : k ≤ N) :
    (∑ j ∈ Finset.range N, f j) =
      (∑ j ∈ Finset.range k, f j) + ∑ j ∈ Finset.range (N-k), f (k+j) := by
  calc
    _ = ∑ j ∈ Finset.range (k+(N-k)), f j := by rw [Nat.add_sub_of_le hk]
    _ = _ := Finset.sum_range_add f k (N-k)

lemma counter_fourier (N m : ℕ) (hm : 1 ≤ m) (hlt : m < 2 * (N / 2) + 1) :
    |1 + 2 * ∑ j : Fin N, Real.exp (-(counterC N j.succ * (m : ℝ))) *
        Real.cos (counterG N j.succ * (m : ℝ))| ≤ 3 * Real.exp (-(m : ℝ)) := by
  let k := N / 2
  let δ := Real.exp (-(N : ℝ)) / ((N : ℝ) + 1)
  let f (j : ℕ) := Real.exp (-(counterHeight N j * (m : ℝ))) *
        Real.cos (counterAngle N j * (m : ℝ))
  let R := ∑ j ∈ Finset.range (N-k), f (k+j)
  have hk : k ≤ N := by omega
  have hmN : m ≤ N := by omega
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
  change |1 + 2 * ∑ j : Fin N, f j.val| ≤ _
  rw [Fin.sum_univ_eq_sum_range, counter_split f N k hk]
  have hgrid : (∑ j ∈ Finset.range k, f j) =
      Real.exp (-(δ * (m : ℝ))) * ∑ j ∈ Finset.range k,
        Real.cos ((2 * Real.pi * ((j : ℝ) + 1) / (2 * (k : ℝ) + 1)) * (m : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < N / 2 := Finset.mem_range.mp hj
    simp [f, counterHeight, counterAngle, if_pos hj', δ, k]
  rw [hgrid]
  have hcos := counter_cos k m hm hlt
  rw [show 1 + 2 * (Real.exp (-(δ * (m : ℝ))) *
      (∑ j ∈ Finset.range k,
        Real.cos ((2 * Real.pi * ((j : ℝ) + 1) / (2 * (k : ℝ) + 1)) * (m : ℝ))) + R) =
      (1 - Real.exp (-(δ * (m : ℝ)))) + 2 * R by
      linear_combination Real.exp (-(δ * (m : ℝ))) * hcos]
  have hsmall : |1 - Real.exp (-(δ * (m : ℝ)))| ≤ Real.exp (-(m : ℝ)) := by
    have hd : 0 ≤ δ * (m : ℝ) := by dsimp [δ]; positivity
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)))]
    calc
      _ ≤ δ * (m : ℝ) := by linarith [Real.add_one_le_exp (-(δ * (m : ℝ)))]
      _ ≤ Real.exp (-(N : ℝ)) := by
        dsimp [δ]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
      _ ≤ Real.exp (-(m : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have htail : |R| ≤ Real.exp (-(m : ℝ)) := by
    dsimp [R]
    calc
      _ ≤ ∑ j ∈ Finset.range (N-k), |f (k+j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (N-k), Real.exp (-(m : ℝ)) * Real.exp (-(N : ℝ)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : ¬ k + j < N / 2 := by omega
        simp only [f, counterHeight, if_neg hj', abs_mul, abs_of_pos (Real.exp_pos _)]
        calc
          _ ≤ Real.exp (-((1 + (N : ℝ) + ((k+j : ℕ) : ℝ)) * (m : ℝ))) :=
            mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
          _ ≤ Real.exp (-(m : ℝ)) * Real.exp (-(N : ℝ)) := by
            rw [← Real.exp_add, Real.exp_le_exp]
            have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sub_nonneg.mpr hm')
            have hjm := mul_nonneg (Nat.cast_nonneg (α := ℝ) (k+j)) (by linarith : (0 : ℝ) ≤ m)
            linarith
      _ ≤ Real.exp (-(m : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.exp_neg (x := (N : ℝ))]
        have hb : ((N-k : ℕ) : ℝ) ≤ Real.exp (N : ℝ) := by
          have hnk : ((N-k : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N k
          linarith [Real.add_one_le_exp (N : ℝ)]
        rw [mul_left_comm, ← div_eq_mul_inv]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) ((div_le_one (Real.exp_pos _)).2 hb)
  calc
    _ ≤ |1 - Real.exp (-(δ * (m : ℝ)))| + |2 * R| := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith

lemma counter_count (N : ℕ) : N - N / 2 ≤ intervalCount (counterG N) 0 (Real.pi / 4) := by
  classical
  let e : Fin (N - N / 2) ↪ Fin (N + 1) ⊕ Fin N :=
    ⟨fun j => Sum.inl (Fin.succ ⟨N / 2 + j.val, by have := j.isLt; omega⟩), by
      intro a b hab
      have he := congrArg Fin.val (Sum.inl.inj hab)
      change N / 2 + a.val + 1 = N / 2 + b.val + 1 at he
      exact Fin.ext (by omega)⟩
  let hp : 0 < 2 * Real.pi := by positivity
  have hmod : toIcoMod hp 0 (Real.pi / 8) = Real.pi / 8 := by
    apply (toIcoMod_eq_self hp).2
    simp only [Set.mem_Ico, zero_add]
    constructor <;> linarith [Real.pi_pos]
  unfold intervalCount
  refine le_trans (b := (Finset.univ.map e).card) ?_ ?_
  · simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin, le_refl]
  · apply Finset.card_le_card
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change toIcoMod hp 0 (counterAngle N (N / 2 + j.val)) ∈ Set.Ico 0 (Real.pi / 4)
    rw [counterAngle, if_neg (by omega : ¬ N / 2 + j.val < N / 2), hmod]
    constructor <;> linarith [Real.pi_pos]

end OMA.S_mo_414387

open OMA.S_mo_414387 Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414387.main) := by
  intro h
  let M (N : ℕ) := 2 * (N / 2) + 1
  have hzero (N : ℕ) : counterC N 0 = 0 ∧ counterG N 0 = 0 := ⟨rfl, rfl⟩
  have hpos (N : ℕ) (j : Fin N) : 0 < counterC N j.succ ∧ 0 < counterG N j.succ := by
    change 0 < counterHeight N j.val ∧ 0 < counterAngle N j.val
    by_cases hj : j.val < N / 2 <;>
      simp only [counterHeight, counterAngle, hj, if_true, if_false] <;>
      constructor <;> positivity
  have hM : ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      L * (N : ℝ) ≤ (M N : ℝ) ∧ (M N : ℝ) ≤ U * (N : ℝ) := by
    refine ⟨1, 2, by norm_num, by norm_num, 1, ?_⟩
    intro N hN
    have hl : N ≤ M N := by dsimp [M]; omega
    have hu : M N ≤ 2 * N := by dsimp [M]; omega
    constructor
    · rw [one_mul]; exact_mod_cast hl
    · exact_mod_cast hu
  have ht := h counterC counterG M hzero hpos hM
    ⟨3, by norm_num, fun N _ m hm hlt => counter_fourier N m hm hlt⟩
    0 (Real.pi / 4) le_rfl (by positivity) (by linarith [Real.pi_pos])
  have hlim : (1 / 5 : ℝ) ≤ (Real.pi / 4 - 0) / (2 * Real.pi) := by
    apply ge_of_tendsto ht
    refine eventually_atTop.mpr ⟨2, ?_⟩
    intro N hN
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have htwice : N ≤ 2 * (N - N / 2) := by omega
    have htwice' : (N : ℝ) ≤ 2 * ((N - N / 2 : ℕ) : ℝ) := by exact_mod_cast htwice
    have hc : ((N - N / 2 : ℕ) : ℝ) ≤ (intervalCount (counterG N) 0 (Real.pi / 4) : ℝ) := by
      exact_mod_cast counter_count N
    change (1 / 5 : ℝ) ≤ (intervalCount (counterG N) 0 (Real.pi / 4) : ℝ) / (2 * (N : ℝ) + 1)
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have hratio : (Real.pi / 4 - 0) / (2 * Real.pi) = 1 / 8 := by
    rw [sub_zero]
    field_simp [Real.pi_ne_zero] <;> norm_num
  rw [hratio] at hlim
  norm_num at hlim
