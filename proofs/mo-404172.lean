import OMAStatements.S_mo_404172

open scoped BigOperators ArithmeticFunction.zeta
open Polynomial ArithmeticFunction
open OMA.S_mo_404172 (phase)

abbrev omaCRT (q b d M : ℕ) := (Finset.Icc 1 M).filter
  (fun a => Nat.ModEq d a 0 ∧ Nat.ModEq q a b)

abbrev omaR (q b d : ℕ) := WithTop.untopD 0 (omaCRT q b d (d * q)).min

abbrev omaN (q b d M : ℕ) := if omaR q b d ≤ M then 1 + (M - omaR q b d) / (d * q) else 0

lemma oma_reindex {q b d M : ℕ} (hd : 0 < d) (hq : 0 < q) (hc : d.Coprime q)
    (f : ℕ → ℂ) :
    ∑ a ∈ omaCRT q b d M, f a = ∑ j ∈ Finset.range (omaN q b d M), f (omaR q b d + d * q * j) := by
  let c := Nat.chineseRemainder hc 0 b
  have hc' := Nat.chineseRemainder_lt_mul hc 0 b hd.ne' hq.ne'
  have hm := mul_pos hd hq
  have hex : (omaCRT q b d (d * q)).Nonempty := by
    by_cases hz : (c : ℕ) = 0
    · have h : Nat.ModEq (d * q) (d * q) c := by rw [hz]; exact Nat.modulus_modEq_zero
      exact ⟨d * q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, le_rfl⟩,
        (h.of_dvd (dvd_mul_right d q)).trans c.property.1,
        (h.of_dvd (dvd_mul_left q d)).trans c.property.2⟩⟩
    · exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hz, hc'.le⟩, c.property⟩⟩
  obtain ⟨r, hr⟩ := Finset.min_of_nonempty hex
  have hr' : omaR q b d = r := by
    change WithTop.untopD 0 (omaCRT q b d (d * q)).min = r
    rw [hr]
    rfl
  have ⟨hi, hrd, hrq⟩ := Finset.mem_filter.mp (Finset.mem_of_min hr)
  obtain ⟨hrpos, hrle⟩ := Finset.mem_Icc.mp hi
  simp only [omaN, hr']
  symm
  refine Finset.sum_bij (fun j _ => r + d * q * j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    have hle : r + d * q * j ≤ M := by
      split at hj'
      next h =>
        have hh := (Nat.le_div_iff_mul_le hm).mp (show j ≤ (M - r) / (d * q) by omega)
        rw [Nat.mul_comm] at hh
        omega
      next => omega
    have h : Nat.ModEq (d * q) (r + d * q * j) r :=
      ((Nat.modEq_iff_exists_eq_add (Nat.le_add_right r _)).mpr ⟨j, rfl⟩).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩,
      (h.of_dvd (dvd_mul_right d q)).trans hrd, (h.of_dvd (dvd_mul_left q d)).trans hrq⟩
  · intro j _ i _ he
    exact mul_left_cancel₀ hm.ne' (Nat.add_left_cancel he)
  · intro a ha
    obtain ⟨hai, had, haq⟩ := Finset.mem_filter.mp ha
    obtain ⟨hapos, hale⟩ := Finset.mem_Icc.mp hai
    have he := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hrd.trans had.symm, hrq.trans haq.symm⟩
    have hle : r ≤ a := he.le_of_lt_add (by omega)
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_exists_eq_add hle).mp he
    refine ⟨j, Finset.mem_range.mpr ?_, hj.symm⟩
    rw [if_pos (hle.trans hale)]
    have hmul : j * (d * q) ≤ M - r := by rw [Nat.mul_comm j]; omega
    have := (Nat.le_div_iff_mul_le hm).mpr hmul
    omega

lemma oma_intcast (a : ℤ) : Int.castRingHom ℂ a = (a : ℂ) := rfl

lemma oma_mu_sum {m : ℕ} : (∑ d ∈ m.divisors, (moebius d : ℂ)) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℤ => F m) moebius_mul_coe_zeta
  change ((moebius * ↑zeta : ArithmeticFunction ℤ) m) = (1 : ArithmeticFunction ℤ) m at h
  rw [coe_mul_zeta_apply, one_apply] at h
  simpa only [map_sum, oma_intcast, Int.cast_ite, Int.cast_one, Int.cast_zero] using
    congrArg (Int.castRingHom ℂ) h

lemma oma_mobius {M q b : ℕ} (hM : 0 < M) (hb : b.Coprime q) (f : ℕ → ℂ) :
    ∑ a ∈ (Finset.Icc 1 M).filter (fun a => a.Coprime M ∧ Nat.ModEq q a b), f a =
      ∑ d ∈ M.divisors.filter (fun d => d.Coprime q), (moebius d : ℂ) *
        ∑ a ∈ omaCRT q b d M, f a := by
  let D := M.divisors.filter (fun d => d.Coprime q)
  change _ = ∑ d ∈ D, (moebius d : ℂ) * ∑ a ∈ omaCRT q b d M, f a
  simp only [omaCRT, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero, Nat.modEq_zero_iff_dvd]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases hab : Nat.ModEq q a b
  · have haq : a.Coprime q := hab.gcd_eq.trans hb
    have hg : (a.gcd M) ≠ 0 := (Nat.gcd_pos_of_pos_right a hM).ne'
    have he : D.filter (fun d => d ∣ a) = (a.gcd M).divisors := by
      ext d
      simp only [D, Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact ⟨fun h => ⟨⟨h.2, h.1.1.1⟩, hg⟩,
        fun h => ⟨⟨⟨h.1.2, hM.ne'⟩, haq.coprime_dvd_left h.1.1⟩, h.1.1⟩⟩
    simp only [hab, and_true]
    rw [← Finset.sum_filter, he, ← Finset.sum_mul, oma_mu_sum]
    by_cases hh : a.gcd M = 1 <;> simp [Nat.Coprime, hh]
  · simp [hab]

lemma oma_cyc {M t : ℕ} (hM : 0 < M) (P : Polynomial ℤ) :
    eval₂ (Int.castRingHom ℂ) (phase t M) P = 0 ↔
      modByMonic P (cyclotomic (M / M.gcd t) ℤ) = 0 := by
  let g := M.gcd t
  let n := M / g
  let s := t / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left t hM
  have hn : 0 < n := Nat.div_pos (Nat.gcd_le_left t hM) hg
  have hs : s.Coprime n := (Nat.coprime_div_gcd_div_gcd hg).symm
  have heM : n * g = M := Nat.div_mul_cancel (Nat.gcd_dvd_left M t)
  have het : s * g = t := Nat.div_mul_cancel (Nat.gcd_dvd_right M t)
  have hrat : (t : ℂ) / (M : ℂ) = (s : ℂ) / (n : ℂ) := by
    have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have eM : (n : ℂ) * (g : ℂ) = (M : ℂ) := by exact_mod_cast heM
    have et : (s : ℂ) * (g : ℂ) = (t : ℂ) := by exact_mod_cast het
    rw [← eM, ← et]
    field_simp
  have hz : IsPrimitiveRoot (phase t M) n := by
    unfold phase
    rw [mul_div_assoc, hrat]
    exact Complex.isPrimitiveRoot_exp_of_coprime s n hn.ne' hs
  rw [modByMonic_eq_zero_iff_dvd (cyclotomic.monic n ℤ), cyclotomic_eq_minpoly hz hn]
  exact minpoly.isIntegrallyClosed_dvd_iff (IsPrimitiveRoot.isIntegral hz hn) P

lemma oma_phase_pow (M t a : ℕ) : phase (t * a) M = phase t M ^ a := by
  unfold phase
  rw [← Complex.exp_nat_mul, Nat.cast_mul]
  congr 1
  ring

lemma oma_geom (x : ℂ) (n : ℕ) : (∑ j ∈ Finset.range n, x ^ j) =
    if x = 1 then (n : ℂ) else (1 - x ^ n) / (1 - x) := by
  split
  next h => simp [h]
  next h =>
    rw [geom_sum_eq h]
    rw [← neg_sub (x ^ n) 1, ← neg_sub x 1, neg_div_neg_eq]

theorem OMA.solution : type_of% @OMA.S_mo_404172.main := by
  intro h k l q b
  dsimp only
  intro hk hq _ _ hb
  let M := k / k.gcd l
  let t := h * (l / l.gcd k)
  let z := phase t M
  let D := M.divisors.filter (fun d => d.Coprime q)
  let S := ∑ a ∈ (Finset.Icc 1 M).filter (fun a => a.Coprime M ∧ Nat.ModEq q a b), phase (t * a) M
  let P : Polynomial ℤ := ∑ d ∈ D, C (moebius d) * X ^ (omaR q b d) *
    (∑ j ∈ Finset.range (omaN q b d M), X ^ (d * q * j))
  change S = (∑ d ∈ D, (moebius d : ℂ) * z ^ (omaR q b d) *
    (if z ^ (d * q) = 1 then (omaN q b d M : ℂ) else
      (1 - z ^ (d * q * omaN q b d M)) / (1 - z ^ (d * q)))) ∧
    (S ≠ 0 ↔ modByMonic P (cyclotomic (M / M.gcd t) ℤ) ≠ 0)
  have H : S = ∑ d ∈ D, (moebius d : ℂ) * z ^ (omaR q b d) *
    ∑ j ∈ Finset.range (omaN q b d M), (z ^ (d * q)) ^ j := by
    unfold S
    rw [oma_mobius (M := M) hk hb]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hdM, hc⟩ := Finset.mem_filter.mp hd
    rw [oma_reindex (Nat.pos_of_mem_divisors hdM) hq hc]
    simp only [oma_phase_pow, ← show z = phase t M from rfl, pow_add, pow_mul, ← Finset.mul_sum, mul_assoc] <;> rfl
  constructor
  · rw [H]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [oma_geom, ← pow_mul]
  · have hP : eval₂ (Int.castRingHom ℂ) z P = S := by
      rw [H]
      simp only [P, eval₂_finsetSum, eval₂_mul, eval₂_C, oma_intcast, eval₂_pow, eval₂_X, pow_mul]
    rw [← hP]
    exact not_congr (oma_cyc hk P)