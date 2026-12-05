import OMAStatements.S_mo_62498

open OMA.S_mo_62498 Polynomial
open scoped BigOperators

lemma oma62498_length (xs : List BinaryPoly) (k : ℕ) (a : BinaryPoly) :
    (samples xs k a).length = xs.length.choose k := by
  induction xs generalizing k a with
  | nil => cases k <;> simp [samples]
  | cons x xs ih =>
    cases k with
    | zero => simp [samples, ih]
    | succ k =>
      simp only [samples, List.length_append, ih, List.length_cons, Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one, Nat.add_comm]

lemma oma62498_hit (F : Finset BinaryPoly) (hF : ∀ q ∈ F, Irreducible q)
    (p : BinaryPoly) :
    (∃ q ∈ F, q ∣ p) ↔ ¬ IsCoprime (∏ q ∈ F, q) p := by
  classical
  rw [IsCoprime.prod_left_iff]
  simp only [not_forall, exists_prop]
  exact exists_congr fun q => and_congr_right fun hq => (hF q hq).dvd_iff_not_isCoprime

lemma oma62498_coprime_sub {M r a : BinaryPoly} (h : M ∣ r - a) :
    IsCoprime M r ↔ IsCoprime M a := by
  obtain ⟨c, hc⟩ := h
  have hr : r = a + M * c := by
    calc
      r = a + (r - a) := by ring
      _ = _ := by rw [hc]
  rw [hr]
  constructor
  · rintro ⟨u, v, huv⟩
    exact ⟨u + v * c, v, by linear_combination huv⟩
  · rintro ⟨u, v, huv⟩
    exact ⟨u - v * c, v, by linear_combination huv⟩

lemma oma62498_hits (M : BinaryPoly) (xs : List BinaryPoly) (k : ℕ)
    (r a : BinaryPoly) (h : M ∣ r - a) :
    (by
      classical
      exact ((samples xs k a).filter (fun p => decide (¬ IsCoprime M p))).length : ℕ) =
      countHits M xs k r := by
  classical
  induction xs generalizing k r a with
  | nil =>
    cases k with
    | zero =>
      by_cases ha : IsCoprime M a <;>
        simp [samples, countHits, oma62498_coprime_sub h, ha]
    | succ k => simp [samples, countHits]
  | cons x xs ih =>
    cases k with
    | zero => simpa only [samples, countHits] using ih 0 r a h
    | succ k =>
      have hh : M ∣ ((r + x) %ₘ M) - (a + x) := by
        rw [show (r + x) %ₘ M - (a + x) = ((r + x) %ₘ M - (r + x)) + (r - a) by ring]
        exact dvd_add (dvd_modByMonic_sub (r + x) M) h
      simp only [samples, countHits, List.filter_append, List.length_append, ih _ _ _ h, ih _ _ _ hh]

theorem OMA.solution : type_of% @OMA.S_mo_62498.main := by
  classical
  intro lo hi d w F hF
  dsimp only
  constructor
  · rw [oma62498_length, List.length_map, List.length_range]
  · have hI : ∀ q ∈ F, Irreducible q := fun q hq => ((hF q).mp hq).1
    simp only [oma62498_hit F hI]
    rw [oma62498_hits _ _ _ _ _ (dvd_modByMonic_sub (X ^ d) (∏ q ∈ F, q))]
