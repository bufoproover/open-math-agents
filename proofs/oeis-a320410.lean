import OMAStatements.S_oeis_a320410

namespace OMA.CF410
open OMA.S_oeis_a320410

lemma bounds {x : ℝ} {n : ℕ} {a : ℤ} (h : quotientAt x n = a) :
    (a : ℝ) ≤ complete x n ∧ complete x n < (a : ℝ) + 1 := by
  unfold quotientAt at h
  rw [← h]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

lemma step {x : ℝ} {n : ℕ} {a : ℤ} (h : quotientAt x n = a) :
    complete x n = (a : ℝ) + (complete x (n+1))⁻¹ := by
  change complete x n = (a : ℝ) + ((complete x n - (quotientAt x n : ℝ))⁻¹)⁻¹
  rw [h, inv_inv]
  ring

lemma smallIndex (n : ℕ) (hn : n ≤ 3) :
    ¬ ∃ k : ℕ, 0 < k ∧ n % 2^(k+3) = 2^(k+2) := by
  rintro ⟨k, _, he⟩
  have hp : (4 : ℕ) ≤ 2^(k+2) := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 2 ≤ k+2))
  have hle := Nat.mod_le n (2^(k+3))
  omega

lemma invBound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  simpa only [one_div] using one_div_le_one_div_of_le ha hab

end OMA.CF410

open OMA.S_oeis_a320410 OMA.CF410

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a320410.main) := by
  rintro ⟨t, hs, _, ht⟩
  have h (n : ℕ) (hn : n ≤ 3) : quotientAt t n = 1 := ht n (smallIndex n hn)
  have b (n : ℕ) (hn : n ≤ 3) : (1 : ℝ) ≤ complete t n ∧ complete t n < 2 := by
    simpa [one_add_one_eq_two] using bounds (h n hn)
  have e (n : ℕ) (hn : n ≤ 3) : complete t n = 1 + (complete t (n+1))⁻¹ := by
    simpa using step (h n hn)
  have b2 : (3/2 : ℝ) ≤ complete t 2 := by
    have hi := invBound (by linarith [(b 3 (by decide)).1] : 0 < complete t 3)
      (b 3 (by decide)).2.le
    rw [e 2 (by decide)]
    change (3/2 : ℝ) ≤ 1 + (complete t 3)⁻¹
    norm_num at hi
    linarith
  have b1 : complete t 1 ≤ (5/3 : ℝ) := by
    have hi := invBound (by norm_num : (0 : ℝ) < 3/2) b2
    rw [e 1 (by decide)]
    change 1 + (complete t 2)⁻¹ ≤ (5/3 : ℝ)
    norm_num at hi
    linarith
  have bt : (8/5 : ℝ) ≤ t := by
    have hi := invBound (by linarith [(b 1 (by decide)).1] : 0 < complete t 1) b1
    rw [show t = complete t 0 from rfl, e 0 (by decide)]
    change (8/5 : ℝ) ≤ 1 + (complete t 1)⁻¹
    norm_num at hi
    linarith
  have hsix (n : ℕ) (hn : n ≤ 3) : quotientAt (4*t) n = 6 := by rw [hs, h n hn, mul_one]
  have bl : (6 : ℝ) ≤ complete (4*t) 1 := by simpa using (bounds (hsix 1 (by decide))).1
  have eu : 4*t = 6 + (complete (4*t) 1)⁻¹ := by
    change complete (4*t) 0 = _
    simpa using step (hsix 0 (by decide))
  have hi := invBound (by norm_num : (0 : ℝ) < 6) bl
  norm_num at hi
  linarith
