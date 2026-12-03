import OMAStatements.S_mo_224035

namespace OMA.S_mo_224035

open AlgebraicGeometry

def primeKey (i : Nat.Primes × ℕ+) : ℕ := (i.1 : ℕ) ^ i.2.val

def powerKey (r : ℕ+) (i : Nat.Primes × ℕ+) : ℕ := (i.1 : ℕ) ^ (r.val * i.2.val)

lemma primeKey_inj : Function.Injective primeKey := by
  intro i j h
  obtain ⟨hp, hm⟩ := Nat.Prime.pow_inj' i.1.2 j.1.2 (Nat.ne_of_gt i.2.pos)
    (Nat.ne_of_gt j.2.pos) h
  exact Prod.ext (Subtype.ext hp) (Subtype.ext hm)

lemma powerKey_inj (r : ℕ+) : Function.Injective (powerKey r) := by
  intro i j h
  obtain ⟨hp, hm⟩ := Nat.Prime.pow_inj' i.1.2 j.1.2
    (Nat.ne_of_gt (Nat.mul_pos r.pos i.2.pos))
    (Nat.ne_of_gt (Nat.mul_pos r.pos j.2.pos)) h
  exact Prod.ext (Subtype.ext hp) (Subtype.ext (Nat.eq_of_mul_eq_mul_left r.pos hm))

lemma coeff_at_key (X : Scheme) (i : Nat.Primes × ℕ+) :
    arithmeticZetaLogCoeffs X (primeKey i) = (pointCount X i.1 i.2.val : ℂ) / (i.2.val : ℂ) := by
  unfold arithmeticZetaLogCoeffs
  rw [tsum_eq_single i]
  · simp [primeKey]
  · intro j hj
    exact if_neg (fun h => hj (primeKey_inj h))

lemma coeff_off_keys (X : Scheme) (n : ℕ) (hn : n ∉ Set.range primeKey) :
    arithmeticZetaLogCoeffs X n = 0 := by
  unfold arithmeticZetaLogCoeffs
  have h : ∀ i : Nat.Primes × ℕ+, (i.1 : ℕ) ^ i.2.val ≠ n := fun i hi => hn ⟨i, hi⟩
  simp [h]

lemma powerKey_is_power (r : ℕ+) (i : Nat.Primes × ℕ+) :
    ∃ k : ℕ+, k.val ^ r.val = powerKey r i := by
  refine ⟨⟨primeKey i, pow_pos i.1.2.pos _⟩, ?_⟩
  change ((i.1 : ℕ) ^ i.2.val) ^ r.val = (i.1 : ℕ) ^ (r.val * i.2.val)
  rw [← pow_mul, Nat.mul_comm]

lemma primeKey_power_mem (r : ℕ+) (i : Nat.Primes × ℕ+)
    (h : ∃ k : ℕ+, k.val ^ r.val = primeKey i) : primeKey i ∈ Set.range (powerKey r) := by
  obtain ⟨k, hk⟩ := h
  have hd := congrArg (fun n : ℕ => n.factorization (i.1 : ℕ)) hk
  change (k.val ^ r.val).factorization (i.1 : ℕ) =
    ((i.1 : ℕ) ^ i.2.val).factorization (i.1 : ℕ) at hd
  rw [Nat.factorization_pow, i.1.2.factorization_pow] at hd
  simp at hd
  have hm : 0 < k.val.factorization (i.1 : ℕ) := by
    by_contra! hh
    have hz : k.val.factorization (i.1 : ℕ) = 0 := by omega
    have hi := i.2.pos
    simp [hz] at hd
    omega
  exact ⟨(i.1, ⟨_, hm⟩), congrArg (fun t : ℕ => (i.1 : ℕ) ^ t) hd⟩

lemma term_off_powerKeys (X : Scheme) (r : ℕ+) (s : ℂ) (n : ℕ)
    (hn : n ∉ Set.range (powerKey r)) :
    LSeries.term (perfectPowerPart r (arithmeticZetaLogCoeffs X)) s n = 0 := by
  classical
  by_cases hh : ∃ k : ℕ+, k.val ^ r.val = n
  · have hz : n ∉ Set.range primeKey := by
      rintro ⟨i, rfl⟩
      exact hn (primeKey_power_mem r i hh)
    simp [LSeries.term_def, perfectPowerPart, hh, coeff_off_keys X n hz]
  · simp [LSeries.term_def, perfectPowerPart, hh]

lemma term_at_powerKey (X : Scheme) (r : ℕ+) (s : ℂ) (p : Nat.Primes) (m : ℕ+) :
    (r.val : ℂ) * LSeries.term (perfectPowerPart r (arithmeticZetaLogCoeffs X)) s
      (powerKey r (p, m)) =
      (pointCount X p (r.val * m.val) : ℂ) / (m.val : ℂ) *
        Complex.cpow (((p : ℕ) ^ r.val : ℕ) : ℂ) (-(s * (m.val : ℂ))) := by
  classical
  let k : ℕ+ := ⟨r.val * m.val, Nat.mul_pos r.pos m.pos⟩
  have hc := coeff_at_key X (p, k)
  change arithmeticZetaLogCoeffs X (powerKey r (p, m)) =
    (pointCount X p (r.val * m.val) : ℂ) / ((r.val * m.val : ℕ) : ℂ) at hc
  have hn : powerKey r (p, m) ≠ 0 := pow_ne_zero _ p.2.ne_zero
  rw [LSeries.term_of_ne_zero hn, perfectPowerPart, if_pos (powerKey_is_power r (p, m)), hc]
  change (r.val : ℂ) * (_ / ((↑(powerKey r (p, m)) : ℂ) ^ s)) = _
  have hpow : (↑(powerKey r (p, m)) : ℂ) ^ s =
    (↑((p : ℕ) ^ r.val) : ℂ) ^ (s * (m.val : ℂ)) := by
    rw [mul_comm s, Complex.natCast_cpow_natCast_mul]
    simp [powerKey, pow_mul]
  rw [hpow]
  change _ = _ * ((↑((p : ℕ) ^ r.val) : ℂ) ^ (-(s * (m.val : ℂ))))
  rw [Complex.cpow_neg, Nat.cast_mul]
  have hr : (r.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt r.pos)
  have hm : (m.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt m.pos)
  have hcancel (z : ℂ) : (r.val : ℂ) * (z / ((r.val : ℂ) * (m.val : ℂ))) = z / (m.val : ℂ) := by
    field_simp
  rw [← mul_div_assoc, hcancel, div_eq_mul_inv]

lemma exp_hasProd {α : Type*} {g : α → ℂ} {z : ℂ} (h : HasSum g z) :
    HasProd (fun i => Complex.exp (g i)) (Complex.exp z) := by
  simpa only [HasProd, Function.comp_def, Complex.exp_sum] using
    (Complex.continuous_exp.tendsto z).comp h

end OMA.S_mo_224035

open OMA.S_mo_224035

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_224035.main := by
  intro X _ _ r s hs
  classical
  let f := LSeries.term (perfectPowerPart r (arithmeticZetaLogCoeffs X)) s
  have hf : Summable f := by
    apply hs.of_norm_bounded
    intro n
    by_cases h : ∃ k : ℕ+, k.val ^ r.val = n
    · simp [f, LSeries.term_def, perfectPowerPart, h]
    · simp [f, LSeries.term_def, perfectPowerPart, h]
  have he : (Set.range (powerKey r)).indicator f = f := by
    funext n
    by_cases hn : n ∈ Set.range (powerKey r)
    · exact Set.indicator_of_mem hn _
    · rw [Set.indicator_of_notMem hn]
      exact (term_off_powerKeys X r s n hn).symm
  have hi : HasSum ((Set.range (powerKey r)).indicator f) (tsum f) := by
    rw [he]
    exact hf.hasSum
  have hsum : HasSum (f ∘ powerKey r) (tsum f) :=
    (Function.Injective.hasSum_range_iff (f := f) (powerKey_inj r)).mp
      ((hasSum_subtype_iff_indicator (f := f) (s := Set.range (powerKey r))).mpr hi)
  have hscaled := hsum.mul_left (r.val : ℂ)
  have houter := hscaled.prod_fiberwise (fun p => (hscaled.summable.prod_factor p).hasSum)
  simpa only [Function.comp_apply, localZeta, term_at_powerKey, f, LSeries] using exp_hasProd houter
