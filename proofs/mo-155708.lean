import OMAStatements.S_mo_155708

namespace Src.S_mo_155708

def Claim : Prop :=
    ∃ D : ℝ, 2 < D ∧
      ∀ n : ℕ, 2 ≤ n →
        ∀ C : Finset (EuclideanSpace ℝ (Fin 2)), C.card = 2 * n →
          (∀ p ∈ C, ∀ q ∈ C, p ≠ q → D ≤ dist p q) →
          ∃ (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
            (S : Finset (EuclideanSpace ℝ (Fin 2))),
            0 < r ∧ S ⊆ C ∧ S.card = n ∧
              (∀ p ∈ S, dist x p ≤ r - 1) ∧
              (∀ p ∈ C, p ∉ S → r + 1 ≤ dist x p) 

end Src.S_mo_155708


open Src.S_mo_155708

lemma dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, dist_eq_norm, Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt]
  positivity

lemma pack_strip (S : Finset (EuclideanSpace ℝ (Fin 2))) (D L h y0 : ℝ)
    (hD : 0 < D) (hL : 0 ≤ L) (hh : 0 ≤ h)
    (hmem : ∀ p ∈ S, 0 ≤ p 0 ∧ p 0 ≤ L ∧ y0 ≤ p 1 ∧ p 1 ≤ y0 + h)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → D ≤ dist p q) :
    S.card ≤ (Nat.floor (L / (D/2)) + 1) * (Nat.floor (h / (D/2)) + 1) := by
  let s := D / 2
  have hs : 0 < s := by positivity
  let f : EuclideanSpace ℝ (Fin 2) → ℕ × ℕ := fun p =>
    (Nat.floor (p 0 / s), Nat.floor ((p 1 - y0) / s))
  have hcardT : (Finset.Icc 0 (Nat.floor (L / s)) ×ˢ Finset.Icc 0 (Nat.floor (h / s))).card =
      (Nat.floor (L / s) + 1) * (Nat.floor (h / s) + 1) := by
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.sub_zero, Nat.sub_zero]
  rw [← hcardT]
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    have hm := hmem p hp
    have hp0 : 0 ≤ p 0 / s := div_nonneg hm.1 hs.le
    have hp1 : 0 ≤ (p 1 - y0) / s := div_nonneg (sub_nonneg.mpr hm.2.2.1) hs.le
    have hle0 : p 0 / s ≤ L / s := div_le_div_of_nonneg_right hm.2.1 hs.le
    have hle1 : (p 1 - y0) / s ≤ h / s := by
      apply div_le_div_of_nonneg_right _ hs.le
      linarith [hm.2.2.2]
    dsimp [f]
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.floor_mono hle0⟩,
       Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.floor_mono hle1⟩⟩
  · intro p hp q hq hpq
    by_contra hne
    have hd := hsep p hp q hq hne
    have hmP := hmem p hp
    have hmQ := hmem q hq
    have hsq : 0 < s := hs
    have hpx0 : 0 ≤ p 0 / s := div_nonneg hmP.1 hs.le
    have hqx0 : 0 ≤ q 0 / s := div_nonneg hmQ.1 hs.le
    have hpy0 : 0 ≤ (p 1 - y0) / s := div_nonneg (sub_nonneg.mpr hmP.2.2.1) hs.le
    have hqy0 : 0 ≤ (q 1 - y0) / s := div_nonneg (sub_nonneg.mpr hmQ.2.2.1) hs.le
    have hx := congrArg Prod.fst hpq
    have hy := congrArg Prod.snd hpq
    dsimp [f] at hx hy
    have hpxI := (Nat.floor_eq_iff hpx0).mp rfl
    have hqxI := (Nat.floor_eq_iff hqx0).mp hx.symm
    have hpyI := (Nat.floor_eq_iff hpy0).mp rfl
    have hqyI := (Nat.floor_eq_iff hqy0).mp hy.symm
    have hpxI' := hpxI
    have hqxI' := hqxI
    have hpyI' := hpyI
    have hqyI' := hqyI
    have hp0lo : (Nat.floor (p 0 / s) : ℝ) * s ≤ p 0 := by
      have := mul_le_mul_of_nonneg_right hpxI'.1 hs.le
      rwa [div_mul_cancel₀ _ (ne_of_gt hs)] at this
    have hp0hi : p 0 < ((Nat.floor (p 0 / s) : ℝ) + 1) * s := by
      have := mul_lt_mul_of_pos_right hpxI'.2 hs
      rwa [div_mul_cancel₀ _ (ne_of_gt hs)] at this
    have hq0lo : (Nat.floor (p 0 / s) : ℝ) * s ≤ q 0 := by
      have := mul_le_mul_of_nonneg_right hqxI'.1 hs.le
      rwa [div_mul_cancel₀ _ (ne_of_gt hs)] at this
    have hq0hi : q 0 < ((Nat.floor (p 0 / s) : ℝ) + 1) * s := by
      have := mul_lt_mul_of_pos_right hqxI'.2 hs
      rwa [div_mul_cancel₀ _ (ne_of_gt hs)] at this
    have hp1lo : (Nat.floor ((p 1 - y0) / s) : ℝ) * s ≤ p 1 - y0 := by
      have := mul_le_mul_of_nonneg_right hpyI'.1 hs.le
      rwa [div_mul_cancel₀ _ (ne_of_gt hs)] at this
    have hp1hi : p 1 - y0 < ((Nat.floor ((p 1 - y0) / s) : ℝ) + 1) * s := by
      have := mul_lt_mul_of_pos_right hpyI'.2 hs
      rwa [div_mul_cancel₀ _ (ne_of_gt hs)] at this
    have hq1lo : (Nat.floor ((p 1 - y0) / s) : ℝ) * s ≤ q 1 - y0 := by
      have := mul_le_mul_of_nonneg_right hqyI'.1 hs.le
      rwa [div_mul_cancel₀ _ (ne_of_gt hs)] at this
    have hq1hi : q 1 - y0 < ((Nat.floor ((p 1 - y0) / s) : ℝ) + 1) * s := by
      have := mul_lt_mul_of_pos_right hqyI'.2 hs
      rwa [div_mul_cancel₀ _ (ne_of_gt hs)] at this
    have hdx : |p 0 - q 0| < s := by
      have hlt : p 0 - q 0 < s := by
        have heq : ((Nat.floor (p 0 / s) : ℝ) + 1) * s - (Nat.floor (p 0 / s) : ℝ) * s = s := by ring
        linarith
      have hgt : -s < p 0 - q 0 := by
        have heq : ((Nat.floor (p 0 / s) : ℝ) + 1) * s - (Nat.floor (p 0 / s) : ℝ) * s = s := by ring
        linarith
      exact abs_lt.mpr ⟨hgt, hlt⟩
    have hdy : |p 1 - q 1| < s := by
      have hlt : p 1 - q 1 < s := by
        have heq : ((Nat.floor ((p 1 - y0) / s) : ℝ) + 1) * s - (Nat.floor ((p 1 - y0) / s) : ℝ) * s = s := by ring
        linarith
      have hgt : -s < p 1 - q 1 := by
        have heq : ((Nat.floor ((p 1 - y0) / s) : ℝ) + 1) * s - (Nat.floor ((p 1 - y0) / s) : ℝ) * s = s := by ring
        linarith
      exact abs_lt.mpr ⟨hgt, hlt⟩
    have hdx2 : (p 0 - q 0)^2 < s^2 := by
      apply sq_lt_sq.mpr
      simpa [abs_of_pos hs] using hdx
    have hdy2 : (p 1 - q 1)^2 < s^2 := by
      apply sq_lt_sq.mpr
      simpa [abs_of_pos hs] using hdy
    have hsD : s = D / 2 := rfl
    have hs2 : 2 * s^2 = D^2 / 2 := by rw [hsD]; ring
    have hdsq := dist_sq p q
    have hdist2 : dist p q ^ 2 < D^2 := by
      rw [hdsq]
      have hlt : (p 0 - q 0)^2 + (p 1 - q 1)^2 < 2 * s^2 := by
        have := add_lt_add hdx2 hdy2
        have heq : s^2 + s^2 = 2 * s^2 := by ring
        linarith
      have hDsq : 0 < D^2 := sq_pos_of_pos hD
      linarith
    have hD2 : D^2 ≤ dist p q ^ 2 := pow_le_pow_left₀ (le_of_lt hD) hd 2
    exact not_lt_of_ge hD2 hdist2

lemma abs_coord_zero_sub_le_dist (p q : EuclideanSpace ℝ (Fin 2)) :
    |p 0 - q 0| ≤ dist p q := by
  have h := dist_sq p q
  have hsq : (p 0 - q 0)^2 ≤ dist p q ^ 2 := by
    rw [h]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have := sq_le_sq.mp hsq
  simpa [abs_of_nonneg dist_nonneg] using this

lemma abs_coord_one_sub_le_dist (p q : EuclideanSpace ℝ (Fin 2)) :
    |p 1 - q 1| ≤ dist p q := by
  have h := dist_sq p q
  have hsq : (p 1 - q 1)^2 ≤ dist p q ^ 2 := by
    rw [h]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have := sq_le_sq.mp hsq
  simpa [abs_of_nonneg dist_nonneg] using this

lemma exists_dist_on_segment (x p q : EuclideanSpace ℝ (Fin 2)) (rho : ℝ)
    (h1 : dist x p ≤ rho) (h2 : rho ≤ dist x q) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, dist x (p + t • (q - p)) = rho := by
  let f : ℝ → ℝ := fun t => dist x (p + t • (q - p))
  have hcp : Continuous (fun t:ℝ => p + t • (q - p)) := by
    apply Continuous.add continuous_const
    apply Continuous.smul continuous_id continuous_const
  have hc : Continuous f := by
    exact Continuous.dist continuous_const hcp
  have hmem : rho ∈ Set.Icc (f 0) (f 1) := by
    have hf0 : f 0 = dist x p := by simp [f]
    have hf1 : f 1 = dist x q := by simp [f]
    rw [hf0,hf1]
    exact ⟨h1,h2⟩
  have him := intermediate_value_Icc zero_le_one hc.continuousOn hmem
  rcases him with ⟨t,ht,hdist⟩
  exact ⟨t,ht,hdist⟩

lemma exists_finset_real_spacing (u v s : ℝ) (K : ℕ)
    (hK : 0 < K) (hs : 0 < s) (hlen : (K - 1 : ℝ) * s ≤ v - u) :
    ∃ H : Finset ℝ, H.card = K ∧ (∀ y ∈ H, u ≤ y ∧ y ≤ v) ∧
      ∀ y ∈ H, ∀ z ∈ H, y ≠ z → s ≤ |y - z| := by
  let f : ℕ → ℝ := fun i => u + (i : ℝ) * s
  have hinj : Function.Injective f := by
    intro i j hij
    dsimp [f] at hij
    have h := add_left_cancel hij
    have h' := mul_right_cancel₀ (ne_of_gt hs) h
    exact_mod_cast h'
  refine ⟨(Finset.range K).image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    have hiK : i < K := Finset.mem_range.mp hi
    have hiR : (i : ℝ) ≤ (K - 1 : ℝ) := by
      have h := Nat.le_pred_of_lt hiK
      have := (Nat.cast_le (α:=ℝ)).mpr h
      simpa [Nat.cast_pred hK] using this
    constructor
    · have : 0 ≤ (i : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) hs.le
      linarith
    · have : (i : ℝ) * s ≤ (K - 1 : ℝ) * s := mul_le_mul_of_nonneg_right hiR hs.le
      linarith
  · intro y hy z hz hyz
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
    have hij : i ≠ j := by
      intro h
      apply hyz
      rw [h]
    have hsub : f i - f j = ((i : ℝ) - j) * s := by
      dsimp [f]
      ring
    rw [hsub, abs_mul, abs_of_pos hs]
    have habs : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rcases Nat.lt_or_ge i j with hlt | hge
      · have hpos : (0 : ℝ) < (j : ℝ) - i := by
          have := (Nat.cast_lt (α:=ℝ)).mpr hlt
          linarith
        have h1 : (1 : ℝ) ≤ (j : ℝ) - i := by
          have h := Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_of_lt hlt)
          have := (Nat.cast_le (α:=ℝ)).mpr h
          simpa [Nat.cast_sub (le_of_lt hlt)] using this
        rw [abs_of_neg (by linarith : (i : ℝ) - j < 0)]
        linarith
      · have hlt : j < i := Nat.lt_of_le_of_ne hge (fun h => hij h.symm)
        have h1 : (1 : ℝ) ≤ (i : ℝ) - j := by
          have h := Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_of_lt hlt)
          have := (Nat.cast_le (α:=ℝ)).mpr h
          simpa [Nat.cast_sub (le_of_lt hlt)] using this
        rw [abs_of_pos (by linarith : (0 : ℝ) < (i : ℝ) - j)]
        exact h1
    exact le_mul_of_one_le_left hs.le habs

noncomputable def mk (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp] lemma mk_zero (x y : ℝ) : mk x y 0 = x := by simp [mk]
@[simp] lemma mk_one (x y : ℝ) : mk x y 1 = y := by simp [mk]

noncomputable def grid (N : ℕ) (δ : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).image
    (fun ij => mk ((ij.1 : ℝ) * δ) ((ij.2 : ℝ) * δ))

lemma mem_grid {N : ℕ} {δ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ grid N δ ↔ ∃ i ≤ N, ∃ j ≤ N, p = mk ((i : ℝ) * δ) ((j : ℝ) * δ) := by
  constructor
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨ij, hij, rfl⟩
    rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
    exact ⟨ij.1, Nat.le_of_lt_succ (Finset.mem_range.mp hi),
      ij.2, Nat.le_of_lt_succ (Finset.mem_range.mp hj), rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    apply Finset.mem_image.mpr
    exact ⟨(i, j), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
       Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩, rfl⟩

lemma grid_card {N : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (grid N δ).card = (N + 1) * (N + 1) := by
  rw [grid, Finset.card_image_of_injOn]
  · simp [Finset.card_product, Finset.card_range]
  · intro ij hij kl hkl h
    have h0 : mk ((ij.1 : ℝ) * δ) ((ij.2 : ℝ) * δ) 0 =
        mk ((kl.1 : ℝ) * δ) ((kl.2 : ℝ) * δ) 0 := congrArg (fun p => p 0) h
    have h1 : mk ((ij.1 : ℝ) * δ) ((ij.2 : ℝ) * δ) 1 =
        mk ((kl.1 : ℝ) * δ) ((kl.2 : ℝ) * δ) 1 := congrArg (fun p => p 1) h
    simp only [mk_zero, mk_one] at h0 h1
    have hi : ij.1 = kl.1 := by
      have := mul_right_cancel₀ (ne_of_gt hδ) h0
      exact_mod_cast this
    have hj : ij.2 = kl.2 := by
      have := mul_right_cancel₀ (ne_of_gt hδ) h1
      exact_mod_cast this
    exact Prod.ext hi hj

lemma exists_grid_near {N : ℕ} {δ L : ℝ} (hδ : 0 < δ) (hL : L = (N : ℝ) * δ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp0 : 0 ≤ p 0) (hp0L : p 0 ≤ L)
    (hp1 : 0 ≤ p 1) (hp1L : p 1 ≤ L) :
    ∃ q ∈ grid N δ, dist p q ≤ 2 * δ := by
  let i := Nat.floor (p 0 / δ)
  let j := Nat.floor (p 1 / δ)
  have hpx : 0 ≤ p 0 / δ := div_nonneg hp0 hδ.le
  have hpy : 0 ≤ p 1 / δ := div_nonneg hp1 hδ.le
  have hiN : i ≤ N := Nat.floor_le_of_le (by
    rw [div_le_iff₀ hδ]
    calc p 0 ≤ L := hp0L
         _ = (N : ℝ) * δ := hL)
  have hjN : j ≤ N := Nat.floor_le_of_le (by
    rw [div_le_iff₀ hδ]
    calc p 1 ≤ L := hp1L
         _ = (N : ℝ) * δ := hL)
  refine ⟨mk ((i : ℝ) * δ) ((j : ℝ) * δ), mem_grid.mpr ⟨i, hiN, j, hjN, rfl⟩, ?_⟩
  have hi := Nat.floor_le hpx
  have hi' := Nat.lt_floor_add_one (p 0 / δ)
  have hj := Nat.floor_le hpy
  have hj' := Nat.lt_floor_add_one (p 1 / δ)
  have h0lo : (i : ℝ) * δ ≤ p 0 := by
    have := mul_le_mul_of_nonneg_right hi hδ.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hδ)] at this
  have h0hi : p 0 < ((i : ℝ) + 1) * δ := by
    have := mul_lt_mul_of_pos_right hi' hδ
    rwa [div_mul_cancel₀ _ (ne_of_gt hδ)] at this
  have h1lo : (j : ℝ) * δ ≤ p 1 := by
    have := mul_le_mul_of_nonneg_right hj hδ.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hδ)] at this
  have h1hi : p 1 < ((j : ℝ) + 1) * δ := by
    have := mul_lt_mul_of_pos_right hj' hδ
    rwa [div_mul_cancel₀ _ (ne_of_gt hδ)] at this
  have ha0 : |p 0 - (i : ℝ) * δ| ≤ δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr h0lo)]
    have : (i : ℝ) * δ + δ = ((i : ℝ) + 1) * δ := by ring
    linarith
  have ha1 : |p 1 - (j : ℝ) * δ| ≤ δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr h1lo)]
    have : (j : ℝ) * δ + δ = ((j : ℝ) + 1) * δ := by ring
    linarith
  have hsq0 : (p 0 - mk ((i : ℝ) * δ) ((j : ℝ) * δ) 0)^2 ≤ δ^2 := by
    simp only [mk_zero]
    exact sq_le_sq.mpr (by simpa [abs_of_pos hδ] using ha0)
  have hsq1 : (p 1 - mk ((i : ℝ) * δ) ((j : ℝ) * δ) 1)^2 ≤ δ^2 := by
    simp only [mk_one]
    exact sq_le_sq.mpr (by simpa [abs_of_pos hδ] using ha1)
  have hdsq := dist_sq p (mk ((i : ℝ) * δ) ((j : ℝ) * δ))
  have hle : dist p (mk ((i : ℝ) * δ) ((j : ℝ) * δ)) ^ 2 ≤ (2 * δ)^2 := by
    rw [hdsq]
    have heq : (2 * δ)^2 = δ^2 + δ^2 + 2 * δ^2 := by ring
    have hnn : 0 ≤ 2 * δ^2 := mul_nonneg (by norm_num) (sq_nonneg δ)
    linarith
  have := sq_le_sq.mp hle
  simpa [abs_of_nonneg dist_nonneg, abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) hδ)] using this

lemma exists_grid_round {N : ℕ} {δ L s : ℝ} (hδ : 0 < δ) (hL : L = (N : ℝ) * δ)
    (H : Finset (EuclideanSpace ℝ (Fin 2)))
    (hQ : ∀ p ∈ H, 0 ≤ p 0 ∧ p 0 ≤ L ∧ 0 ≤ p 1 ∧ p 1 ≤ L)
    (hsep : ∀ p ∈ H, ∀ q ∈ H, p ≠ q → s ≤ dist p q)
    (hgap : 0 < s - 4 * δ) :
    ∃ H' : Finset (EuclideanSpace ℝ (Fin 2)), H' ⊆ grid N δ ∧ H'.card = H.card ∧
      (∀ p ∈ H', ∀ q ∈ H', p ≠ q → s - 4 * δ ≤ dist p q) ∧
      (∀ q ∈ H', ∃ p ∈ H, dist p q ≤ 2 * δ) := by
  classical
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p =>
    if hp : p ∈ H then
      Classical.choose (exists_grid_near hδ hL (hQ p hp).1 (hQ p hp).2.1 (hQ p hp).2.2.1 (hQ p hp).2.2.2)
    else p
  have hf : ∀ p ∈ H, f p ∈ grid N δ ∧ dist p (f p) ≤ 2 * δ := by
    intro p hp
    dsimp [f]
    rw [dif_pos hp]
    exact Classical.choose_spec (exists_grid_near hδ hL (hQ p hp).1 (hQ p hp).2.1 (hQ p hp).2.2.1 (hQ p hp).2.2.2)
  refine ⟨H.image f, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact (hf p hp).1
  · apply Finset.card_image_of_injOn
    intro p hp q hq hpq
    by_contra hne
    have hsdist := hsep p hp q hq hne
    have hfp := hf p hp
    have hfq := hf q hq
    have ht1 := dist_triangle p (f p) q
    have ht2 := dist_triangle (f p) (f q) q
    have hzero : dist (f p) (f q) = 0 := by rw [hpq, dist_self]
    have hle : dist p q ≤ 4 * δ := by
      have hsym : dist (f q) q = dist q (f q) := dist_comm _ _
      linarith
    linarith
  · intro p hp q hq hpq
    rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
    rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
    have hne : p' ≠ q' := by
      intro h
      apply hpq
      rw [h]
    have hsdist := hsep p' hp' q' hq' hne
    have hfp := hf p' hp'
    have hfq := hf q' hq'
    have ht1 := dist_triangle p' (f p') q'
    have ht2 := dist_triangle (f p') (f q') q'
    have hsym : dist (f q') q' = dist q' (f q') := dist_comm _ _
    linarith
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact ⟨p, hp, (hf p hp).2⟩

lemma cap_two_strips {S : Finset (EuclideanSpace ℝ (Fin 2))} {D L h0 : ℝ}
    (hD : 0 < D) (hL : 0 ≤ L)
    (hmem : ∀ p ∈ S, 0 ≤ p 0 ∧ p 0 ≤ L)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → D ≤ dist p q)
    {u1 v1 u2 v2 : ℝ}
    (hcov : ∀ p ∈ S, (u1 ≤ p 1 ∧ p 1 ≤ v1) ∨ (u2 ≤ p 1 ∧ p 1 ≤ v2))
    (hlen : max 0 (v1 - u1) + max 0 (v2 - u2) < h0) :
    S.card ≤ 2 * ((Nat.floor (L / (D / 2)) + 1) * (Nat.floor (h0 / (D / 2)) + 1)) := by
  classical
  let P1 : EuclideanSpace ℝ (Fin 2) → Prop := fun p => u1 ≤ p 1 ∧ p 1 ≤ v1
  have hsplit : (S.filter P1).card + (S.filter (fun p => ¬ P1 p)).card = S.card :=
    Finset.card_filter_add_card_filter_not P1
  have h1nonneg : 0 ≤ max 0 (v1 - u1) := le_max_left _ _
  have h2nonneg : 0 ≤ max 0 (v2 - u2) := le_max_left _ _
  have h1le : max 0 (v1 - u1) ≤ h0 := by linarith
  have h2le : max 0 (v2 - u2) ≤ h0 := by linarith
  have hfloor : ∀ h : ℝ, 0 ≤ h → h ≤ h0 → Nat.floor (h / (D / 2)) ≤ Nat.floor (h0 / (D / 2)) := by
    intro h hh hle
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right hle (by positivity)
  have hS1 : (S.filter P1).card ≤
      (Nat.floor (L / (D / 2)) + 1) * (Nat.floor (h0 / (D / 2)) + 1) := by
    have hp := pack_strip (S.filter P1) D L (max 0 (v1 - u1)) u1 hD hL h1nonneg
      (fun p hp => by
        have hm := hmem p (Finset.mem_filter.mp hp).1
        have hc := (Finset.mem_filter.mp hp).2
        dsimp [P1] at hc
        exact ⟨hm.1, hm.2, hc.1, by
          have := le_max_right 0 (v1 - u1)
          linarith⟩)
      (fun p hp q hq hpq => hsep p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq)
    refine le_trans hp ?_
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (hfloor _ h1nonneg h1le) 1)
  have hS2 : (S.filter (fun p => ¬ P1 p)).card ≤
      (Nat.floor (L / (D / 2)) + 1) * (Nat.floor (h0 / (D / 2)) + 1) := by
    have hp := pack_strip (S.filter (fun p => ¬ P1 p)) D L (max 0 (v2 - u2)) u2 hD hL h2nonneg
      (fun p hp => by
        have hm := hmem p (Finset.mem_filter.mp hp).1
        have hc := hcov p (Finset.mem_filter.mp hp).1
        have hnot := (Finset.mem_filter.mp hp).2
        have hc2 : u2 ≤ p 1 ∧ p 1 ≤ v2 := by
          rcases hc with h | h
          · exact False.elim (hnot h)
          · exact h
        exact ⟨hm.1, hm.2, hc2.1, by
          have := le_max_right 0 (v2 - u2)
          linarith⟩)
      (fun p hp q hq hpq => hsep p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq)
    refine le_trans hp ?_
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (hfloor _ h2nonneg h2le) 1)
  rw [← hsplit]
  exact le_trans (Nat.add_le_add hS1 hS2) (by rw [two_mul])

lemma coord_sq_between {a L X : ℝ} (hL : 0 ≤ L) (hX0 : 0 ≤ X) (hXL : X ≤ L) :
    (max 0 (max (-a) (a - L)))^2 ≤ (X - a)^2 ∧
      (X - a)^2 ≤ (max |a| |L - a|)^2 := by
  have habs : max 0 (max (-a) (a - L)) ≤ |X - a| := by
    apply max_le
    · exact abs_nonneg _
    · apply max_le
      · have h1 : -a ≤ X - a := by linarith
        exact le_trans h1 (le_abs_self _)
      · have h1 : a - L ≤ -(X - a) := by linarith
        exact le_trans h1 (neg_le_abs _)
  have habs2 : |X - a| ≤ max |a| |L - a| := by
    rw [abs_le]
    constructor
    · have hmax : - max |a| |L - a| ≤ - |a| := by
        have := le_max_left |a| |L - a|
        linarith
      have h1 : - |a| ≤ -a := by
        have := le_abs_self a
        linarith
      have h2 : -a ≤ X - a := by linarith
      linarith
    · have h1 : X - a ≤ L - a := by linarith
      have h2 : L - a ≤ |L - a| := le_abs_self _
      have h3 : |L - a| ≤ max |a| |L - a| := le_max_right _ _
      linarith
  constructor
  · exact sq_le_sq.mpr (by
      rwa [abs_of_nonneg (le_max_left 0 (max (-a) (a - L)))])
  · exact sq_le_sq.mpr (by
      rwa [abs_of_nonneg (le_trans (abs_nonneg a) (le_max_left |a| |L - a|))])

lemma exists_coord_min {a L : ℝ} (hL : 0 ≤ L) :
    ∃ X : ℝ, 0 ≤ X ∧ X ≤ L ∧ |X - a| = max 0 (max (-a) (a - L)) := by
  by_cases ha0 : a < 0
  · refine ⟨0, le_refl _, hL, ?_⟩
    have h1 : max (-a) (a - L) = -a := by
      apply max_eq_left
      linarith
    have h2 : max 0 (-a) = -a := max_eq_right (by linarith)
    simp [h1, h2, abs_of_neg ha0]
  · by_cases haL : a ≤ L
    · refine ⟨a, le_of_not_gt ha0, haL, ?_⟩
      have hm : max (-a) (a - L) ≤ 0 := by
        apply max_le <;> linarith
      have h0 : max 0 (max (-a) (a - L)) = 0 := max_eq_left hm
      simp [h0]
    · refine ⟨L, hL, le_refl _, ?_⟩
      have hlt : L < a := lt_of_not_ge haL
      have h1 : max (-a) (a - L) = a - L := by
        apply max_eq_right
        linarith
      have h2 : max 0 (a - L) = a - L := max_eq_right (by linarith)
      rw [h1, h2, abs_of_neg (by linarith : L - a < 0)]
      ring

lemma exists_coord_max {a L : ℝ} (hL : 0 ≤ L) :
    ∃ X : ℝ, 0 ≤ X ∧ X ≤ L ∧ |X - a| = max |a| |L - a| := by
  by_cases h : |L - a| ≤ |a|
  · refine ⟨0, le_refl _, hL, ?_⟩
    simp [max_eq_left h, abs_neg]
  · refine ⟨L, hL, le_refl _, ?_⟩
    have h' : |a| ≤ |L - a| := le_of_lt (lt_of_not_ge h)
    simp [max_eq_right h']

lemma dist_mk_eq_sqrt (c : EuclideanSpace ℝ (Fin 2)) (X y : ℝ) :
    dist c (mk X y) = Real.sqrt ((X - c 0)^2 + (y - c 1)^2) := by
  have h := dist_sq c (mk X y)
  simp only [mk_zero, mk_one] at h
  have h2 : dist c (mk X y) ^ 2 = (X - c 0)^2 + (y - c 1)^2 := by
    rw [h]
    ring
  rw [← h2]
  exact (Real.sqrt_sq dist_nonneg).symm

lemma Y_quadratic {L r w : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (c p : EuclideanSpace ℝ (Fin 2))
    (hp0 : 0 ≤ p 0) (hp0L : p 0 ≤ L)
    (hA : r ≤ dist c p ∧ dist c p ≤ r + w) :
    r^2 - (max |c 0| |L - c 0|)^2 ≤ (p 1 - c 1)^2 ∧
      (p 1 - c 1)^2 ≤ (r + w)^2 - (max 0 (max (-(c 0)) (c 0 - L)))^2 := by
  have hc := coord_sq_between (a:=c 0) hL hp0 hp0L
  have hdsq := dist_sq c p
  have hr2 : r^2 ≤ dist c p ^ 2 := pow_le_pow_left₀ hr hA.1 2
  have hrw : dist c p ^ 2 ≤ (r + w)^2 := pow_le_pow_left₀ dist_nonneg hA.2 2
  have hsum : dist c p ^ 2 = (p 0 - c 0)^2 + (p 1 - c 1)^2 := by
    rw [hdsq]
    ring
  constructor
  · have h1 : dist c p ^ 2 ≤ (max |c 0| |L - c 0|)^2 + (p 1 - c 1)^2 := by
      rw [hsum]
      have h2 : (p 0 - c 0)^2 = (c 0 - p 0)^2 := by ring
      have h3 := hc.2
      have h4 : (p 0 - c 0)^2 ≤ (max |c 0| |L - c 0|)^2 := h3
      linarith
    linarith
  · have h1 : (max 0 (max (-(c 0)) (c 0 - L)))^2 + (p 1 - c 1)^2 ≤ dist c p ^ 2 := by
      rw [hsum]
      have h3 := hc.1
      have h4 : (max 0 (max (-(c 0)) (c 0 - L)))^2 ≤ (p 0 - c 0)^2 := h3
      linarith
    linarith

lemma Y_of_quadratic {L r w y : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (c : EuclideanSpace ℝ (Fin 2)) (hy0 : 0 ≤ y) (hyL : y ≤ L)
    (hA : r^2 - (max |c 0| |L - c 0|)^2 ≤ (y - c 1)^2)
    (hB : (y - c 1)^2 ≤ (r + w)^2 - (max 0 (max (-(c 0)) (c 0 - L)))^2) :
    ∃ p : EuclideanSpace ℝ (Fin 2),
      0 ≤ p 0 ∧ p 0 ≤ L ∧ 0 ≤ p 1 ∧ p 1 ≤ L ∧ p 1 = y ∧
        r ≤ dist c p ∧ dist c p ≤ r + w := by
  obtain ⟨Xm, hXm0, hXmL, hXm⟩ := exists_coord_min (a:=c 0) hL
  obtain ⟨Xe, hXe0, hXeL, hXe⟩ := exists_coord_max (a:=c 0) hL
  let m := mk Xm y
  let e := mk Xe y
  have hdm : dist c m = Real.sqrt ((Xm - c 0)^2 + (y - c 1)^2) := dist_mk_eq_sqrt c Xm y
  have hde : dist c e = Real.sqrt ((Xe - c 0)^2 + (y - c 1)^2) := dist_mk_eq_sqrt c Xe y
  have hXm2 : (Xm - c 0)^2 = (max 0 (max (-(c 0)) (c 0 - L)))^2 := by
    rw [← hXm]
    exact (sq_abs _).symm
  have hXe2 : (Xe - c 0)^2 = (max |c 0| |L - c 0|)^2 := by
    rw [← hXe]
    exact (sq_abs _).symm
  have hmd : dist c m ^ 2 = (max 0 (max (-(c 0)) (c 0 - L)))^2 + (y - c 1)^2 := by
    rw [dist_sq]
    dsimp [m, e]
    simp only [mk_zero, mk_one]
    have hsub : (c 0 - Xm)^2 = (Xm - c 0)^2 := by ring
    have hsuby : (c 1 - y)^2 = (y - c 1)^2 := by ring
    rw [hsub, hsuby, hXm2]
  have hed : dist c e ^ 2 = (max |c 0| |L - c 0|)^2 + (y - c 1)^2 := by
    rw [dist_sq]
    dsimp [m, e]
    simp only [mk_zero, mk_one]
    have hsub : (c 0 - Xe)^2 = (Xe - c 0)^2 := by ring
    have hsuby : (c 1 - y)^2 = (y - c 1)^2 := by ring
    rw [hsub, hsuby, hXe2]
  have hrw_nonneg : 0 ≤ r + w := add_nonneg hr hw
  have hmd_le : dist c m ≤ r + w := by
    have hsq : dist c m ^ 2 ≤ (r + w)^2 := by
      rw [hmd]
      linarith
    have := sq_le_sq.mp hsq
    simpa [abs_of_nonneg dist_nonneg, abs_of_nonneg hrw_nonneg] using this
  have hde_ge : r ≤ dist c e := by
    have hsq : r^2 ≤ dist c e ^ 2 := by
      rw [hed]
      linarith
    have := sq_le_sq.mp hsq
    simpa [abs_of_nonneg hr, abs_of_nonneg dist_nonneg] using this
  have hdm_de : dist c m ≤ dist c e := by
    have hcoord := coord_sq_between (a:=c 0) hL hXm0 hXmL
    have hsq : dist c m ^ 2 ≤ dist c e ^ 2 := by
      rw [hmd, hed]
      have h1 := hcoord.2
      rw [hXm2] at h1
      linarith
    have := sq_le_sq.mp hsq
    simpa [abs_of_nonneg dist_nonneg] using this
  let rho := max r (dist c m)
  have hrho_r : r ≤ rho := le_max_left _ _
  have hrho_dm : dist c m ≤ rho := le_max_right _ _
  have hrho_de : rho ≤ dist c e := max_le hde_ge hdm_de
  have hrho_rw : rho ≤ r + w := max_le (le_add_of_nonneg_right hw) hmd_le
  obtain ⟨t, ht, hdist⟩ := exists_dist_on_segment c m e rho hrho_dm hrho_de
  refine ⟨m + t • (e - m), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcoord : (m + t • (e - m)) 0 = Xm + t * (Xe - Xm) := by
      simp [m, e]
    rw [hcoord]
    have h1 : 0 ≤ (1 - t) * Xm := mul_nonneg (sub_nonneg.mpr ht.2) hXm0
    have h2 : 0 ≤ t * Xe := mul_nonneg ht.1 hXe0
    have heq : Xm + t * (Xe - Xm) = (1 - t) * Xm + t * Xe := by ring
    rw [heq]
    exact add_nonneg h1 h2
  · have hcoord : (m + t • (e - m)) 0 = Xm + t * (Xe - Xm) := by
      simp [m, e]
    rw [hcoord]
    have h1 : (1 - t) * Xm ≤ (1 - t) * L := mul_le_mul_of_nonneg_left hXmL (sub_nonneg.mpr ht.2)
    have h2 : t * Xe ≤ t * L := mul_le_mul_of_nonneg_left hXeL ht.1
    have heq : Xm + t * (Xe - Xm) = (1 - t) * Xm + t * Xe := by ring
    have hLsum : (1 - t) * L + t * L = L := by ring
    rw [heq]
    linarith
  · have hcoord : (m + t • (e - m)) 1 = y + t * (y - y) := by
      simp [m, e]
    rw [hcoord]
    simpa using hy0
  · have hcoord : (m + t • (e - m)) 1 = y + t * (y - y) := by
      simp [m, e]
    rw [hcoord]
    simpa using hyL
  · have hcoord : (m + t • (e - m)) 1 = y + t * (y - y) := by
      simp [m, e]
    rw [hcoord]
    ring
  · rw [hdist]
    exact hrho_r
  · rw [hdist]
    exact hrho_rw

lemma abs_coord_sub_le_dist (p q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |p i - q i| ≤ dist p q := by
  fin_cases i
  · exact abs_coord_zero_sub_le_dist p q
  · exact abs_coord_one_sub_le_dist p q

lemma chain_of_coords {L r w s : ℝ} {K : ℕ} {c : EuclideanSpace ℝ (Fin 2)}
    {i : Fin 2} {Hc : Finset ℝ}
    (hcard : Hc.card = K)
    (hbounds : ∀ y ∈ Hc, 0 ≤ y ∧ y ≤ L)
    (hspacing : ∀ y ∈ Hc, ∀ z ∈ Hc, y ≠ z → s ≤ |y - z|)
    (hY : ∀ y ∈ Hc, ∃ p : EuclideanSpace ℝ (Fin 2),
      0 ≤ p 0 ∧ p 0 ≤ L ∧ 0 ≤ p 1 ∧ p 1 ≤ L ∧ p i = y ∧
        r ≤ dist c p ∧ dist c p ≤ r + w) :
    ∃ H : Finset (EuclideanSpace ℝ (Fin 2)), H.card = K ∧
      (∀ p ∈ H, 0 ≤ p 0 ∧ p 0 ≤ L ∧ 0 ≤ p 1 ∧ p 1 ≤ L ∧
        r ≤ dist c p ∧ dist c p ≤ r + w) ∧
      ∀ p ∈ H, ∀ q ∈ H, p ≠ q → s ≤ dist p q := by
  classical
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun y =>
    if hy : y ∈ Hc then Classical.choose (hY y hy) else c
  have hf : ∀ y ∈ Hc, 0 ≤ (f y) 0 ∧ (f y) 0 ≤ L ∧ 0 ≤ (f y) 1 ∧ (f y) 1 ≤ L ∧
      (f y) i = y ∧ r ≤ dist c (f y) ∧ dist c (f y) ≤ r + w := by
    intro y hy
    dsimp [f]
    rw [dif_pos hy]
    exact Classical.choose_spec (hY y hy)
  refine ⟨Hc.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, hcard]
    intro y hy z hz hyz
    by_contra hne
    have h1 := (hf y hy).2.2.2.2.1
    have h2 := (hf z hz).2.2.2.2.1
    have : y = z := by
      rw [← h1, ← h2, hyz]
    exact hne this
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
    exact ⟨(hf y hy).1, (hf y hy).2.1, (hf y hy).2.2.1, (hf y hy).2.2.2.1,
      (hf y hy).2.2.2.2.2.1, (hf y hy).2.2.2.2.2.2⟩
  · intro p hp q hq hpq
    rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨z, hz, rfl⟩
    have hyz : y ≠ z := by
      intro h
      apply hpq
      rw [h]
    have hcoord : |(f y) i - (f z) i| = |y - z| := by
      rw [(hf y hy).2.2.2.2.1, (hf z hz).2.2.2.2.1]
    have hle := abs_coord_sub_le_dist (f y) (f z) i
    rw [hcoord] at hle
    exact le_trans (hspacing y hy z hz hyz) hle

lemma fiber_inner_of_not_Y {L r w yp : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) (hw : 0 < w)
    (c : EuclideanSpace ℝ (Fin 2))
    (hY : ¬ ∃ p : EuclideanSpace ℝ (Fin 2),
      0 ≤ p 0 ∧ p 0 ≤ L ∧ 0 ≤ p 1 ∧ p 1 ≤ L ∧ p 1 = yp ∧
        r ≤ dist c p ∧ dist c p ≤ r + w)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : 0 ≤ p 0) (hp0L : p 0 ≤ L) (hp1 : 0 ≤ p 1) (hp1L : p 1 ≤ L)
    (hp1y : p 1 = yp) (hpdist : dist c p < r)
    {p' : EuclideanSpace ℝ (Fin 2)}
    (hp'0 : 0 ≤ p' 0) (hp'0L : p' 0 ≤ L) (hp'1 : 0 ≤ p' 1) (hp'1L : p' 1 ≤ L)
    (hp'1y : p' 1 = yp) :
    dist c p' < r := by
  by_contra h
  have hdist : r ≤ dist c p' := le_of_not_gt h
  by_cases hle : dist c p' ≤ r + w
  · exact hY ⟨p', hp'0, hp'0L, hp'1, hp'1L, hp'1y, hdist, hle⟩
  · have hgt : r + w < dist c p' := lt_of_not_ge hle
    let rho := r + w / 2
    have hrho1 : dist c p ≤ rho := by
      have : r ≤ rho := by
        dsimp [rho]
        linarith
      linarith
    have hrho2 : rho ≤ dist c p' := by
      dsimp [rho]
      linarith
    obtain ⟨t, ht, hdist2⟩ := exists_dist_on_segment c p p' rho hrho1 hrho2
    apply hY
    refine ⟨p + t • (p' - p), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hcoord : (p + t • (p' - p)) 0 = p 0 + t * (p' 0 - p 0) := by simp
      rw [hcoord]
      have h1 : 0 ≤ (1 - t) * p 0 := mul_nonneg (sub_nonneg.mpr ht.2) hp0
      have h2 : 0 ≤ t * p' 0 := mul_nonneg ht.1 hp'0
      have heq : p 0 + t * (p' 0 - p 0) = (1 - t) * p 0 + t * p' 0 := by ring
      rw [heq]
      exact add_nonneg h1 h2
    · have hcoord : (p + t • (p' - p)) 0 = p 0 + t * (p' 0 - p 0) := by simp
      rw [hcoord]
      have h1 : (1 - t) * p 0 ≤ (1 - t) * L := mul_le_mul_of_nonneg_left hp0L (sub_nonneg.mpr ht.2)
      have h2 : t * p' 0 ≤ t * L := mul_le_mul_of_nonneg_left hp'0L ht.1
      have heq : p 0 + t * (p' 0 - p 0) = (1 - t) * p 0 + t * p' 0 := by ring
      have hLsum : (1 - t) * L + t * L = L := by ring
      rw [heq]
      linarith
    · have hcoord : (p + t • (p' - p)) 1 = p 1 + t * (p' 1 - p 1) := by simp
      rw [hcoord, hp1y, hp'1y]
      have heq : yp + t * (yp - yp) = yp := by ring
      rw [heq]
      simpa [hp1y] using hp1
    · have hcoord : (p + t • (p' - p)) 1 = p 1 + t * (p' 1 - p 1) := by simp
      rw [hcoord, hp1y, hp'1y]
      have heq : yp + t * (yp - yp) = yp := by ring
      rw [heq]
      simpa [hp1y] using hp1L
    · have hcoord : (p + t • (p' - p)) 1 = p 1 + t * (p' 1 - p 1) := by simp
      rw [hcoord, hp1y, hp'1y]
      ring
    · rw [hdist2]
      dsimp [rho]
      linarith
    · rw [hdist2]
      dsimp [rho]
      linarith

lemma fiber_outer_of_not_Y {L r w yp : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) (hw : 0 < w)
    (c : EuclideanSpace ℝ (Fin 2))
    (hY : ¬ ∃ p : EuclideanSpace ℝ (Fin 2),
      0 ≤ p 0 ∧ p 0 ≤ L ∧ 0 ≤ p 1 ∧ p 1 ≤ L ∧ p 1 = yp ∧
        r ≤ dist c p ∧ dist c p ≤ r + w)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : 0 ≤ p 0) (hp0L : p 0 ≤ L) (hp1 : 0 ≤ p 1) (hp1L : p 1 ≤ L)
    (hp1y : p 1 = yp) (hpdist : r + w < dist c p)
    {p' : EuclideanSpace ℝ (Fin 2)}
    (hp'0 : 0 ≤ p' 0) (hp'0L : p' 0 ≤ L) (hp'1 : 0 ≤ p' 1) (hp'1L : p' 1 ≤ L)
    (hp'1y : p' 1 = yp) :
    r + w < dist c p' := by
  by_contra h
  have hdist : dist c p' ≤ r + w := le_of_not_gt h
  by_cases hge : r ≤ dist c p'
  · exact hY ⟨p', hp'0, hp'0L, hp'1, hp'1L, hp'1y, hge, hdist⟩
  · have hlt : dist c p' < r := lt_of_not_ge hge
    let rho := r + w / 2
    have hrho1 : dist c p' ≤ rho := by
      dsimp [rho]
      have : r ≤ rho := by
        dsimp [rho]
        linarith
      linarith
    have hrho2 : rho ≤ dist c p := by
      dsimp [rho]
      linarith
    obtain ⟨t, ht, hdist2⟩ := exists_dist_on_segment c p' p rho hrho1 hrho2
    apply hY
    refine ⟨p' + t • (p - p'), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hcoord : (p' + t • (p - p')) 0 = p' 0 + t * (p 0 - p' 0) := by simp
      rw [hcoord]
      have h1 : 0 ≤ (1 - t) * p' 0 := mul_nonneg (sub_nonneg.mpr ht.2) hp'0
      have h2 : 0 ≤ t * p 0 := mul_nonneg ht.1 hp0
      have heq : p' 0 + t * (p 0 - p' 0) = (1 - t) * p' 0 + t * p 0 := by ring
      rw [heq]
      exact add_nonneg h1 h2
    · have hcoord : (p' + t • (p - p')) 0 = p' 0 + t * (p 0 - p' 0) := by simp
      rw [hcoord]
      have h1 : (1 - t) * p' 0 ≤ (1 - t) * L := mul_le_mul_of_nonneg_left hp'0L (sub_nonneg.mpr ht.2)
      have h2 : t * p 0 ≤ t * L := mul_le_mul_of_nonneg_left hp0L ht.1
      have heq : p' 0 + t * (p 0 - p' 0) = (1 - t) * p' 0 + t * p 0 := by ring
      have hLsum : (1 - t) * L + t * L = L := by ring
      rw [heq]
      linarith
    · have hcoord : (p' + t • (p - p')) 1 = p' 1 + t * (p 1 - p' 1) := by simp
      rw [hcoord, hp1y, hp'1y]
      have heq : yp + t * (yp - yp) = yp := by ring
      rw [heq]
      simpa [hp'1y] using hp'1
    · have hcoord : (p' + t • (p - p')) 1 = p' 1 + t * (p 1 - p' 1) := by simp
      rw [hcoord, hp1y, hp'1y]
      have heq : yp + t * (yp - yp) = yp := by ring
      rw [heq]
      simpa [hp'1y] using hp'1L
    · have hcoord : (p' + t • (p - p')) 1 = p' 1 + t * (p 1 - p' 1) := by simp
      rw [hcoord, hp1y, hp'1y]
      ring
    · rw [hdist2]
      dsimp [rho]
      linarith
    · rw [hdist2]
      dsimp [rho]
      linarith

lemma segment_bounds {L : ℝ} {p q : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hp0 : 0 ≤ p 0) (hp0L : p 0 ≤ L) (hp1 : 0 ≤ p 1) (hp1L : p 1 ≤ L)
    (hq0 : 0 ≤ q 0) (hq0L : q 0 ≤ L) (hq1 : 0 ≤ q 1) (hq1L : q 1 ≤ L)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (p + t • (q - p)) 0 ∧ (p + t • (q - p)) 0 ≤ L ∧
      0 ≤ (p + t • (q - p)) 1 ∧ (p + t • (q - p)) 1 ≤ L := by
  have hcoord0 : (p + t • (q - p)) 0 = p 0 + t * (q 0 - p 0) := by simp
  have hcoord1 : (p + t • (q - p)) 1 = p 1 + t * (q 1 - p 1) := by simp
  have heq0 : p 0 + t * (q 0 - p 0) = (1 - t) * p 0 + t * q 0 := by ring
  have heq1 : p 1 + t * (q 1 - p 1) = (1 - t) * p 1 + t * q 1 := by ring
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcoord0, heq0]
    exact add_nonneg (mul_nonneg h1t hp0) (mul_nonneg ht0 hq0)
  · rw [hcoord0, heq0]
    have h1 := mul_le_mul_of_nonneg_left hp0L h1t
    have h2 := mul_le_mul_of_nonneg_left hq0L ht0
    have hsum : (1 - t) * L + t * L = L := by ring
    linarith
  · rw [hcoord1, heq1]
    exact add_nonneg (mul_nonneg h1t hp1) (mul_nonneg ht0 hq1)
  · rw [hcoord1, heq1]
    have h1 := mul_le_mul_of_nonneg_left hp1L h1t
    have h2 := mul_le_mul_of_nonneg_left hq1L ht0
    have hsum : (1 - t) * L + t * L = L := by ring
    linarith

lemma segment_coord {p q : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (i : Fin 2) :
    (p + t • (q - p)) i = p i + t * (q i - p i) := by simp

lemma fiber_dichotomy {L r w : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) (hw : 0 < w)
    (c : EuclideanSpace ℝ (Fin 2))
    (S T : Finset (EuclideanSpace ℝ (Fin 2)))
    (hSQ : ∀ p ∈ S, 0 ≤ p 0 ∧ p 0 ≤ L ∧ 0 ≤ p 1 ∧ p 1 ≤ L)
    (hTQ : ∀ p ∈ T, 0 ≤ p 0 ∧ p 0 ≤ L ∧ 0 ≤ p 1 ∧ p 1 ≤ L)
    (hSin : ∀ p ∈ S, dist c p < r)
    (hTout : ∀ p ∈ T, r + w < dist c p) :
    (∀ X : ℝ, 0 ≤ X ∧ X ≤ L → ∃ p : EuclideanSpace ℝ (Fin 2),
      0 ≤ p 0 ∧ p 0 ≤ L ∧ 0 ≤ p 1 ∧ p 1 ≤ L ∧ p 0 = X ∧
        r ≤ dist c p ∧ dist c p ≤ r + w) ∨
    ((∀ p ∈ S, ∃ q : EuclideanSpace ℝ (Fin 2),
      0 ≤ q 0 ∧ q 0 ≤ L ∧ 0 ≤ q 1 ∧ q 1 ≤ L ∧ q 1 = p 1 ∧
        r ≤ dist c q ∧ dist c q ≤ r + w) ∨
     (∀ p ∈ T, ∃ q : EuclideanSpace ℝ (Fin 2),
      0 ≤ q 0 ∧ q 0 ≤ L ∧ 0 ≤ q 1 ∧ q 1 ≤ L ∧ q 1 = p 1 ∧
        r ≤ dist c q ∧ dist c q ≤ r + w)) := by
  by_cases hi : ∃ p ∈ S, ¬ ∃ q : EuclideanSpace ℝ (Fin 2),
      0 ≤ q 0 ∧ q 0 ≤ L ∧ 0 ≤ q 1 ∧ q 1 ≤ L ∧ q 1 = p 1 ∧
        r ≤ dist c q ∧ dist c q ≤ r + w
  · by_cases ho : ∃ p ∈ T, ¬ ∃ q : EuclideanSpace ℝ (Fin 2),
      0 ≤ q 0 ∧ q 0 ≤ L ∧ 0 ≤ q 1 ∧ q 1 ≤ L ∧ q 1 = p 1 ∧
        r ≤ dist c q ∧ dist c q ≤ r + w
    · left
      intro X hX
      rcases hi with ⟨pi, hpi, hypi⟩
      rcases ho with ⟨po, hpo, hypo⟩
      have hpiQ := hSQ pi hpi
      have hpoQ := hTQ po hpo
      have hinner : dist c (mk X (pi 1)) < r := by
        apply fiber_inner_of_not_Y hL hr hw c hypi hpiQ.1 hpiQ.2.1 hpiQ.2.2.1 hpiQ.2.2.2
          rfl (hSin pi hpi)
        · exact hX.1
        · exact hX.2
        · exact hpiQ.2.2.1
        · exact hpiQ.2.2.2
        · rfl
      have houter : r + w < dist c (mk X (po 1)) := by
        apply fiber_outer_of_not_Y hL hr hw c hypo hpoQ.1 hpoQ.2.1 hpoQ.2.2.1 hpoQ.2.2.2
          rfl (hTout po hpo)
        · exact hX.1
        · exact hX.2
        · exact hpoQ.2.2.1
        · exact hpoQ.2.2.2
        · rfl
      let rho := r + w / 2
      have hrho1 : dist c (mk X (pi 1)) ≤ rho := by
        dsimp [rho]
        have : r ≤ rho := by
          dsimp [rho]
          linarith
        linarith
      have hrho2 : rho ≤ dist c (mk X (po 1)) := by
        dsimp [rho]
        linarith
      obtain ⟨t, ht, hdist⟩ := exists_dist_on_segment c (mk X (pi 1)) (mk X (po 1)) rho hrho1 hrho2
      refine ⟨mk X (pi 1) + t • (mk X (po 1) - mk X (pi 1)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hb := segment_bounds (L:=L) (p:=mk X (pi 1)) (q:=mk X (po 1)) (t:=t)
          hX.1 hX.2 hpiQ.2.2.1 hpiQ.2.2.2 hX.1 hX.2 hpoQ.2.2.1 hpoQ.2.2.2 ht.1 ht.2
        exact hb.1
      · have hb := segment_bounds (L:=L) (p:=mk X (pi 1)) (q:=mk X (po 1)) (t:=t)
          hX.1 hX.2 hpiQ.2.2.1 hpiQ.2.2.2 hX.1 hX.2 hpoQ.2.2.1 hpoQ.2.2.2 ht.1 ht.2
        exact hb.2.1
      · have hb := segment_bounds (L:=L) (p:=mk X (pi 1)) (q:=mk X (po 1)) (t:=t)
          hX.1 hX.2 hpiQ.2.2.1 hpiQ.2.2.2 hX.1 hX.2 hpoQ.2.2.1 hpoQ.2.2.2 ht.1 ht.2
        exact hb.2.2.1
      · have hb := segment_bounds (L:=L) (p:=mk X (pi 1)) (q:=mk X (po 1)) (t:=t)
          hX.1 hX.2 hpiQ.2.2.1 hpiQ.2.2.2 hX.1 hX.2 hpoQ.2.2.1 hpoQ.2.2.2 ht.1 ht.2
        exact hb.2.2.2
      · have hcoord := segment_coord (p:=mk X (pi 1)) (q:=mk X (po 1)) (t:=t) (0:Fin 2)
        rw [hcoord]
        simp
      · rw [hdist]
        dsimp [rho]
        linarith
      · rw [hdist]
        dsimp [rho]
        linarith
    · right
      right
      intro p hp
      by_contra hY
      exact ho ⟨p, hp, hY⟩
  · right
    left
    intro p hp
    by_contra hY
    exact hi ⟨p, hp, hY⟩

lemma vertical_chain {L r w s b A B α β u v : ℝ} {K : ℕ}
    (hL : 0 ≤ L) (hr : 0 ≤ r) (hw : 0 ≤ w) (hs : 0 < s) (hK : 0 < K)
    (c : EuclideanSpace ℝ (Fin 2)) (hb : b = c 1)
    (hα : α = Real.sqrt (max A 0)) (hβ : β = Real.sqrt (max B 0)) (hBnn : 0 ≤ B)
    (hAdef : A = r^2 - (max |c 0| |L - c 0|)^2)
    (hBdef : B = (r + w)^2 - (max 0 (max (-(c 0)) (c 0 - L)))^2)
    (hlen : (K - 1 : ℝ) * s ≤ v - u)
    (hyQ : ∀ y : ℝ, u ≤ y → y ≤ v → 0 ≤ y ∧ y ≤ L)
    (hraw : ∀ y : ℝ, u ≤ y → y ≤ v → α ≤ |y - b| ∧ |y - b| ≤ β) :
    ∃ H : Finset (EuclideanSpace ℝ (Fin 2)), H.card = K ∧
      (∀ p ∈ H, 0 ≤ p 0 ∧ p 0 ≤ L ∧ 0 ≤ p 1 ∧ p 1 ≤ L ∧
        r ≤ dist c p ∧ dist c p ≤ r + w) ∧
      ∀ p ∈ H, ∀ q ∈ H, p ≠ q → s ≤ dist p q := by
  obtain ⟨Hc, hcard, hbounds, hspacing⟩ := exists_finset_real_spacing u v s K hK hs hlen
  apply chain_of_coords (i:=1) hcard
    (fun y hy => hyQ y (hbounds y hy).1 (hbounds y hy).2) hspacing
  intro y hy
  have hyI := hbounds y hy
  have hyQ' := hyQ y hyI.1 hyI.2
  have hraw' := hraw y hyI.1 hyI.2
  have hα2 : α^2 = max A 0 := by
    rw [hα]
    exact Real.sq_sqrt (le_max_right _ _)
  have hβ2 : β^2 = B := by
    rw [hβ]
    simpa [max_eq_left hBnn] using Real.sq_sqrt (le_max_right B 0)
  have hsq1 : α^2 ≤ (y - b)^2 := by
    apply sq_le_sq.mpr
    simpa [abs_of_nonneg (Real.sqrt_nonneg _), hα] using hraw'.1
  have hsq2 : (y - b)^2 ≤ β^2 := by
    apply sq_le_sq.mpr
    have hβnn : 0 ≤ β := by
      rw [hβ]
      exact Real.sqrt_nonneg _
    simpa [abs_of_nonneg hβnn] using hraw'.2
  have hA : r^2 - (max |c 0| |L - c 0|)^2 ≤ (y - c 1)^2 := by
    have h1 : A ≤ max A 0 := le_max_left _ _
    have h2 : max A 0 ≤ α^2 := by rw [hα2]
    have h3 : A ≤ (y - b)^2 := le_trans h1 (le_trans h2 hsq1)
    rw [hAdef] at h3
    simpa [hb] using h3
  have hB : (y - c 1)^2 ≤ (r + w)^2 - (max 0 (max (-(c 0)) (c 0 - L)))^2 := by
    have h3 : (y - b)^2 ≤ B := le_trans hsq2 (le_of_eq hβ2)
    rw [hBdef] at h3
    simpa [hb] using h3
  have hY := Y_of_quadratic hL hr hw c hyQ'.1 hyQ'.2 hA hB
  rcases hY with ⟨p, hp0, hp0L, hp1, hp1L, hp1y, hdist1, hdist2⟩
  exact ⟨p, hp0, hp0L, hp1, hp1L, by simpa using hp1y, hdist1, hdist2⟩

lemma annulus_chain {D L hcap r w : ℝ} {nmin K : ℕ}
    (hD : 0 < D) (hL : 0 < L) (hcap_pos : 0 < hcap) (hr : 0 < r) (hw : 0 < w)
    (hK : 0 < K)
    (hKL : (K - 1 : ℝ) * (4 * D) ≤ L)
    (hKh : (K - 1 : ℝ) * (4 * D) ≤ hcap / 2)
    (nmin_pos : 0 < nmin)
    (cap : ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ p ∈ S, 0 ≤ p 0 ∧ p 0 ≤ L) →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → D ≤ dist p q) →
      ∀ u1 v1 u2 v2 : ℝ,
        (∀ p ∈ S, (u1 ≤ p 1 ∧ p 1 ≤ v1) ∨ (u2 ≤ p 1 ∧ p 1 ≤ v2)) →
        max 0 (v1 - u1) + max 0 (v2 - u2) < hcap → S.card < nmin)
    (c : EuclideanSpace ℝ (Fin 2))
    (S T : Finset (EuclideanSpace ℝ (Fin 2)))
    (hSQ : ∀ p ∈ S, 0 ≤ p 0 ∧ p 0 ≤ L ∧ 0 ≤ p 1 ∧ p 1 ≤ L)
    (hTQ : ∀ p ∈ T, 0 ≤ p 0 ∧ p 0 ≤ L ∧ 0 ≤ p 1 ∧ p 1 ≤ L)
    (hSsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → D ≤ dist p q)
    (hTsep : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → D ≤ dist p q)
    (hScard : nmin ≤ S.card) (hTcard : nmin ≤ T.card)
    (hSin : ∀ p ∈ S, dist c p < r)
    (hTout : ∀ p ∈ T, r + w < dist c p) :
    ∃ H : Finset (EuclideanSpace ℝ (Fin 2)), H.card = K ∧
      (∀ p ∈ H, 0 ≤ p 0 ∧ p 0 ≤ L ∧ 0 ≤ p 1 ∧ p 1 ≤ L ∧
        r ≤ dist c p ∧ dist c p ≤ r + w) ∧
      ∀ p ∈ H, ∀ q ∈ H, p ≠ q → 4 * D ≤ dist p q := by
  rcases fiber_dichotomy hL.le hr.le hw c S T hSQ hTQ hSin hTout with hhoriz | hside
  · obtain ⟨Hc, hcard, hbounds, hspacing⟩ :=
      exists_finset_real_spacing 0 L (4 * D) K hK (by positivity) (by simpa using hKL)
    apply chain_of_coords (i:=0) hcard hbounds hspacing
    intro y hy
    have hyI := hbounds y hy
    have hp := hhoriz y hyI
    rcases hp with ⟨p, hp0, hp0L, hp1, hp1L, hp0y, hdist1, hdist2⟩
    exact ⟨p, hp0, hp0L, hp1, hp1L, by simpa using hp0y, hdist1, hdist2⟩
  · have side_case : ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
        (∀ p ∈ S, 0 ≤ p 0 ∧ p 0 ≤ L ∧ 0 ≤ p 1 ∧ p 1 ≤ L) →
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → D ≤ dist p q) →
        nmin ≤ S.card →
        (∀ p ∈ S, ∃ q : EuclideanSpace ℝ (Fin 2),
          0 ≤ q 0 ∧ q 0 ≤ L ∧ 0 ≤ q 1 ∧ q 1 ≤ L ∧ q 1 = p 1 ∧
            r ≤ dist c q ∧ dist c q ≤ r + w) →
        ∃ H : Finset (EuclideanSpace ℝ (Fin 2)), H.card = K ∧
          (∀ p ∈ H, 0 ≤ p 0 ∧ p 0 ≤ L ∧ 0 ≤ p 1 ∧ p 1 ≤ L ∧
            r ≤ dist c p ∧ dist c p ≤ r + w) ∧
          ∀ p ∈ H, ∀ q ∈ H, p ≠ q → 4 * D ≤ dist p q := by
      intro S hSQ hSsep hScard hside
      let b := c 1
      let dx := max 0 (max (-(c 0)) (c 0 - L))
      let dmax := max |c 0| |L - c 0|
      let A := r^2 - dmax^2
      let B := (r + w)^2 - dx^2
      let α := Real.sqrt (max A 0)
      let β := Real.sqrt (max B 0)
      have hSnonempty : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le nmin_pos hScard)
      have hBnn : 0 ≤ B := by
        rcases hSnonempty with ⟨p, hp⟩
        rcases hside p hp with ⟨q, hq0, hq0L, hq1, hq1L, hqy, hqA⟩
        have hq := Y_quadratic hL.le hr.le hw.le c q hq0 hq0L hqA
        have hu : 0 ≤ (q 1 - c 1)^2 := sq_nonneg _
        exact le_trans hu hq.2
      have hcoord := coord_sq_between (a:=c 0) hL.le (X:=0) (le_refl 0) hL.le
      have hAB : A ≤ B := by
        have hrw : r^2 ≤ (r + w)^2 := pow_le_pow_left₀ hr.le (le_add_of_nonneg_right hw.le) 2
        have hsq : dx^2 ≤ dmax^2 := le_trans hcoord.1 hcoord.2
        dsimp [A, B]
        linarith
      have hα2 : α^2 = max A 0 := by
        dsimp [α]
        exact Real.sq_sqrt (le_max_right _ _)
      have hβ2 : β^2 = B := by
        dsimp [β]
        simpa [max_eq_left hBnn] using Real.sq_sqrt (le_max_right B 0)
      let u1 := max 0 (b - β)
      let v1 := min L (b - α)
      let u2 := max 0 (b + α)
      let v2 := min L (b + β)
      have hcov : ∀ p ∈ S, (u1 ≤ p 1 ∧ p 1 ≤ v1) ∨ (u2 ≤ p 1 ∧ p 1 ≤ v2) := by
        intro p hp
        rcases hside p hp with ⟨q, hq0, hq0L, hq1, hq1L, hqy, hqA⟩
        have hq := Y_quadratic hL.le hr.le hw.le c q hq0 hq0L hqA
        have hu : A ≤ (p 1 - b)^2 ∧ (p 1 - b)^2 ≤ B := by
          simpa [A, B, dx, dmax, b, hqy] using hq
        have hmaxA : max A 0 ≤ (p 1 - b)^2 := max_le hu.1 (sq_nonneg _)
        have hsq1 : α^2 ≤ (p 1 - b)^2 := by rw [hα2]; exact hmaxA
        have hsq2 : (p 1 - b)^2 ≤ β^2 := by rw [hβ2]; exact hu.2
        have hαnn : 0 ≤ α := Real.sqrt_nonneg _
        have hβnn : 0 ≤ β := Real.sqrt_nonneg _
        have hαabs : α ≤ |p 1 - b| := by
          have := sq_le_sq.mp hsq1
          simpa [abs_of_nonneg hαnn] using this
        have hβabs : |p 1 - b| ≤ β := by
          have := sq_le_sq.mp hsq2
          simpa [abs_of_nonneg hβnn] using this
        have hpQ := hSQ p hp
        by_cases hsign : 0 ≤ p 1 - b
        · right
          have habs : |p 1 - b| = p 1 - b := abs_of_nonneg hsign
          rw [habs] at hαabs hβabs
          constructor
          · apply max_le hpQ.2.2.1
            linarith
          · apply le_min hpQ.2.2.2
            linarith
        · left
          have hneg : p 1 - b < 0 := lt_of_not_ge hsign
          have habs : |p 1 - b| = -(p 1 - b) := abs_of_neg hneg
          rw [habs] at hαabs hβabs
          constructor
          · apply max_le hpQ.2.2.1
            linarith
          · apply le_min hpQ.2.2.2
            linarith
      have int_case : ∀ u v : ℝ,
          (∀ y : ℝ, u ≤ y → y ≤ v → 0 ≤ y ∧ y ≤ L) →
          (∀ y : ℝ, u ≤ y → y ≤ v → α ≤ |y - b| ∧ |y - b| ≤ β) →
          (K - 1 : ℝ) * (4 * D) ≤ v - u →
          ∃ H : Finset (EuclideanSpace ℝ (Fin 2)), H.card = K ∧
            (∀ p ∈ H, 0 ≤ p 0 ∧ p 0 ≤ L ∧ 0 ≤ p 1 ∧ p 1 ≤ L ∧
              r ≤ dist c p ∧ dist c p ≤ r + w) ∧
            ∀ p ∈ H, ∀ q ∈ H, p ≠ q → 4 * D ≤ dist p q := by
        intro u v hyQ hraw hlen
        exact vertical_chain hL.le hr.le hw.le (by positivity) hK c rfl rfl rfl
          hBnn rfl rfl hlen hyQ hraw
      by_cases hsum : max 0 (v1 - u1) + max 0 (v2 - u2) < hcap
      · have hcardlt := cap S (fun p hp => ⟨(hSQ p hp).1, (hSQ p hp).2.1⟩)
          hSsep u1 v1 u2 v2 hcov hsum
        exact False.elim (not_lt_of_ge hScard hcardlt)
      · have hge : hcap ≤ max 0 (v1 - u1) + max 0 (v2 - u2) := le_of_not_gt hsum
        have hsplit : hcap / 2 ≤ max 0 (v1 - u1) ∨ hcap / 2 ≤ max 0 (v2 - u2) := by
          by_contra h
          push_neg at h
          linarith
        rcases hsplit with h1 | h2
        · apply int_case u1 v1
          · intro y hy1 hy2
            have hu1 : 0 ≤ u1 := le_max_left _ _
            have hv1 : v1 ≤ L := min_le_left _ _
            exact ⟨le_trans hu1 hy1, le_trans hy2 hv1⟩
          · intro y hy1 hy2
            have hraw1 : b - β ≤ y := le_trans (le_max_right _ _) hy1
            have hraw2 : y ≤ b - α := le_trans hy2 (min_le_right _ _)
            have hαnn : 0 ≤ α := Real.sqrt_nonneg _
            have hneg : y - b ≤ 0 := by linarith
            have habs : |y - b| = -(y - b) := abs_of_nonpos hneg
            rw [habs]
            constructor <;> linarith
          · have hpos : 0 < max 0 (v1 - u1) := lt_of_lt_of_le (half_pos hcap_pos) h1
            have hv : 0 ≤ v1 - u1 := by
              by_contra hlt
              have hmax : max 0 (v1 - u1) = 0 := max_eq_left (le_of_lt (lt_of_not_ge hlt))
              linarith
            have hmax : max 0 (v1 - u1) = v1 - u1 := max_eq_right hv
            have := le_trans hKh h1
            rwa [hmax] at this
        · apply int_case u2 v2
          · intro y hy1 hy2
            have hu2 : 0 ≤ u2 := le_max_left _ _
            have hv2 : v2 ≤ L := min_le_left _ _
            exact ⟨le_trans hu2 hy1, le_trans hy2 hv2⟩
          · intro y hy1 hy2
            have hraw1 : b + α ≤ y := le_trans (le_max_right _ _) hy1
            have hraw2 : y ≤ b + β := le_trans hy2 (min_le_right _ _)
            have hαnn : 0 ≤ α := Real.sqrt_nonneg _
            have hposb : 0 ≤ y - b := by linarith
            have habs : |y - b| = y - b := abs_of_nonneg hposb
            rw [habs]
            constructor <;> linarith
          · have hpos : 0 < max 0 (v2 - u2) := lt_of_lt_of_le (half_pos hcap_pos) h2
            have hv : 0 ≤ v2 - u2 := by
              by_contra hlt
              have hmax : max 0 (v2 - u2) = 0 := max_eq_left (le_of_lt (lt_of_not_ge hlt))
              linarith
            have hmax : max 0 (v2 - u2) = v2 - u2 := max_eq_right hv
            have := le_trans hKh h2
            rwa [hmax] at this
    rcases hside with hS | hT
    · exact side_case S hSQ hSsep hScard hS
    · exact side_case T hTQ hTsep hTcard hT

lemma card_nonpattern {Q : Type*} [Fintype Q] [DecidableEq Q] (p : Q) :
    Fintype.card {g : Q → Bool // g ≠ (fun q => if q = p then false else true)} =
      2 ^ Fintype.card Q - 1 := by
  rw [Fintype.card_subtype_compl]
  have hfun : Fintype.card (Q → Bool) = 2 ^ Fintype.card Q := by
    rw [Fintype.card_fun, Fintype.card_bool]
  have hpat : Fintype.card {g : Q → Bool // g = (fun q => if q = p then false else true)} = 1 :=
    Fintype.card_subtype_eq _
  rw [hfun, hpat]

lemma good_iff_pattern {P ι : Type*} [DecidableEq P]
    (N : ι → Finset P) (p : ι → P) (hpN : ∀ i, p i ∈ N i)
    (f : P → Bool) (i : ι) :
    (f (p i) = false ∧ ∀ q ∈ N i, q ≠ p i → f q = true) ↔
      (fun q : ↥(N i) => f q.val) =
        (fun q : ↥(N i) => if q = ⟨p i, hpN i⟩ then false else true) := by
  constructor
  · intro h
    funext q
    by_cases hq : q = ⟨p i, hpN i⟩
    · have hqval : q.val = p i := congrArg Subtype.val hq
      simp [hq, hqval, h.1]
    · have hne : q.val ≠ p i := by
        intro hv
        apply hq
        exact Subtype.ext hv
      simp [hq, h.2 q.val q.2 hne]
  · intro h
    constructor
    · have hc := congrFun h ⟨p i, hpN i⟩
      simpa using hc
    · intro q hq hne
      have hc := congrFun h ⟨q, hq⟩
      have hqne : (⟨q, hq⟩ : ↥(N i)) ≠ ⟨p i, hpN i⟩ := by
        intro he
        exact hne (congrArg Subtype.val he)
      simpa [hqne] using hc

lemma card_zero_good_le {P ι : Type*} [Fintype P] [DecidableEq P]
    [Fintype ι] [DecidableEq ι]
    (N : ι → Finset P) (p : ι → P) (hpN : ∀ i, p i ∈ N i) :
    (Finset.univ.filter (fun f : P → Bool => ∀ i,
        ¬ (f (p i) = false ∧ ∀ q ∈ N i, q ≠ p i → f q = true))).card ≤
      (∏ i, (2 ^ (N i).card - 1)) *
        2 ^ (Finset.univ \ Finset.univ.biUnion N).card := by
  classical
  let U : Finset P := Finset.univ.biUnion N
  let O : Finset P := Finset.univ \ U
  let pat : ∀ i, ↥(N i) → Bool := fun i q => if q = ⟨p i, hpN i⟩ then false else true
  let T0 := (∀ i, {g : ↥(N i) → Bool // g ≠ pat i}) × (↥O → Bool)
  let Bad0 := {f : P → Bool // ∀ i,
    ¬ (f (p i) = false ∧ ∀ q ∈ N i, q ≠ p i → f q = true)}
  let R : Bad0 → T0 := fun f =>
    (fun i => ⟨fun q => f.val q.val, fun h =>
        f.property i ((good_iff_pattern N p hpN f.val i).mpr h)⟩,
      fun q => f.val q.val)
  have hR : Function.Injective R := by
    intro f g hfg
    apply Subtype.ext
    funext x
    by_cases hxU : x ∈ U
    · rcases Finset.mem_biUnion.mp hxU with ⟨i, _, hxi⟩
      have h1 := congrArg Prod.fst hfg
      have h2 := congrFun h1 i
      have h3 := congrArg Subtype.val h2
      have h4 := congrFun h3 ⟨x, hxi⟩
      exact h4
    · have hxO : x ∈ O := by
        dsimp [O]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxU⟩
      have h1 := congrArg Prod.snd hfg
      exact congrFun h1 ⟨x, hxO⟩
  have hcard := Fintype.card_le_of_injective R hR
  have hT : Fintype.card T0 = (∏ i, (2 ^ (N i).card - 1)) * 2 ^ O.card := by
    dsimp [T0]
    rw [Fintype.card_prod, Fintype.card_pi]
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      rw [card_nonpattern]
      simp
    · rw [Fintype.card_fun, Fintype.card_bool]
      simp
  have hBad : (Finset.univ.filter (fun f : P → Bool => ∀ i,
        ¬ (f (p i) = false ∧ ∀ q ∈ N i, q ≠ p i → f q = true))).card =
      Fintype.card Bad0 := by
    dsimp [Bad0]
    rw [Fintype.card_subtype]
  rw [hBad]
  exact le_trans hcard (le_of_eq hT)

lemma card_exactly_one_good_le {P ι : Type*} [Fintype P] [DecidableEq P]
    [Fintype ι] [DecidableEq ι]
    (N : ι → Finset P) (p : ι → P) (hpN : ∀ i, p i ∈ N i) (i : ι) :
    (Finset.univ.filter (fun f : P → Bool =>
        (f (p i) = false ∧ ∀ q ∈ N i, q ≠ p i → f q = true) ∧
          ∀ j, j ≠ i → ¬ (f (p j) = false ∧ ∀ q ∈ N j, q ≠ p j → f q = true))).card ≤
      (∏ j : {j // j ≠ i}, (2 ^ (N j.val).card - 1)) *
        2 ^ (Finset.univ \ Finset.univ.biUnion N).card := by
  classical
  let U : Finset P := Finset.univ.biUnion N
  let O : Finset P := Finset.univ \ U
  let pat : ∀ j, ↥(N j) → Bool := fun j q => if q = ⟨p j, hpN j⟩ then false else true
  let T1 := (∀ j : {j // j ≠ i}, {g : ↥(N j.val) → Bool // g ≠ pat j.val}) × (↥O → Bool)
  let Exact_i := {f : P → Bool //
    (f (p i) = false ∧ ∀ q ∈ N i, q ≠ p i → f q = true) ∧
      ∀ j, j ≠ i → ¬ (f (p j) = false ∧ ∀ q ∈ N j, q ≠ p j → f q = true)}
  let R : Exact_i → T1 := fun f =>
    (fun j => ⟨fun q => f.val q.val, fun h =>
        f.property.2 j.val j.property ((good_iff_pattern N p hpN f.val j.val).mpr h)⟩,
      fun q => f.val q.val)
  have hR : Function.Injective R := by
    intro f g hfg
    apply Subtype.ext
    funext x
    by_cases hxU : x ∈ U
    · rcases Finset.mem_biUnion.mp hxU with ⟨j, _, hxj⟩
      by_cases hji : j = i
      · subst j
        have hfpat := (good_iff_pattern N p hpN f.val i).mp f.property.1
        have hgpat := (good_iff_pattern N p hpN g.val i).mp g.property.1
        have h1 := congrFun hfpat ⟨x, hxj⟩
        have h2 := congrFun hgpat ⟨x, hxj⟩
        exact h1.trans h2.symm
      · have h1 := congrArg Prod.fst hfg
        have h2 := congrFun h1 ⟨j, hji⟩
        have h3 := congrArg Subtype.val h2
        have h4 := congrFun h3 ⟨x, hxj⟩
        exact h4
    · have hxO : x ∈ O := by
        dsimp [O]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxU⟩
      have h1 := congrArg Prod.snd hfg
      exact congrFun h1 ⟨x, hxO⟩
  have hcard := Fintype.card_le_of_injective R hR
  have hT : Fintype.card T1 = (∏ j : {j // j ≠ i}, (2 ^ (N j.val).card - 1)) * 2 ^ O.card := by
    dsimp [T1]
    rw [Fintype.card_prod, Fintype.card_pi]
    congr 1
    · apply Finset.prod_congr rfl
      intro j _
      rw [card_nonpattern]
      simp
    · rw [Fintype.card_fun, Fintype.card_bool]
      simp
  have hExact : (Finset.univ.filter (fun f : P → Bool =>
        (f (p i) = false ∧ ∀ q ∈ N i, q ≠ p i → f q = true) ∧
          ∀ j, j ≠ i → ¬ (f (p j) = false ∧ ∀ q ∈ N j, q ≠ p j → f q = true))).card =
      Fintype.card Exact_i := by
    dsimp [Exact_i]
    rw [Fintype.card_subtype]
  rw [hExact]
  exact le_trans hcard (le_of_eq hT)

lemma prod_subtype_ne_mul {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (f : ι → M) (i : ι) :
    (∏ j : {j // j ≠ i}, f j.val) * f i = ∏ j, f j := by
  have hsub : (∏ j ∈ Finset.univ.filter (· ≠ i), f j) =
      ∏ j : {j // j ≠ i}, f j.val := by
    apply Finset.prod_subtype
    intro x
    simp
  have hfilter : (∏ j ∈ Finset.univ.filter (· = i), f j) = f i := by
    rw [Finset.filter_eq']
    simp
  have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ (· = i) f
  rw [hfilter] at hsplit
  rw [← hsub]
  simpa [mul_comm] using hsplit

lemma card_bad_le {P ι : Type*} [Fintype P] [DecidableEq P]
    [Fintype ι] [DecidableEq ι]
    (N : ι → Finset P) (p : ι → P) (hpN : ∀ i, p i ∈ N i) :
    (Finset.univ.filter (fun f : P → Bool =>
        (Finset.univ.filter (fun i =>
          f (p i) = false ∧ ∀ q ∈ N i, q ≠ p i → f q = true)).card ≤ 1)).card ≤
      (∏ i, (2 ^ (N i).card - 1)) *
          2 ^ (Finset.univ \ Finset.univ.biUnion N).card +
        ∑ i, (∏ j : {j // j ≠ i}, (2 ^ (N j.val).card - 1)) *
          2 ^ (Finset.univ \ Finset.univ.biUnion N).card := by
  classical
  let Good : (P → Bool) → ι → Prop := fun f i =>
    f (p i) = false ∧ ∀ q ∈ N i, q ≠ p i → f q = true
  let Bad0 := Finset.univ.filter (fun f : P → Bool => ∀ i, ¬ Good f i)
  let Exact : ι → Finset (P → Bool) := fun i =>
    Finset.univ.filter (fun f : P → Bool => Good f i ∧ ∀ j, j ≠ i → ¬ Good f j)
  have hsub : (Finset.univ.filter (fun f : P → Bool =>
        (Finset.univ.filter (Good f)).card ≤ 1)) ⊆
      Bad0 ∪ Finset.univ.biUnion Exact := by
    intro f hf
    have hfcard := (Finset.mem_filter.mp hf).2
    by_cases hzero : (Finset.univ.filter (Good f)).card = 0
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, fun i hi => by
        have hempty := Finset.card_eq_zero.mp hzero
        have hmem : i ∈ Finset.univ.filter (Good f) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty _ hmem⟩
    · have hone : (Finset.univ.filter (Good f)).card = 1 := by omega
      rcases Finset.card_eq_one.mp hone with ⟨i, hi⟩
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      exact ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have himem : i ∈ Finset.univ.filter (Good f) := by
          rw [hi]
          exact Finset.mem_singleton_self _
        have hgi := (Finset.mem_filter.mp himem).2
        exact ⟨hgi, fun j hji hj => by
          have : j ∈ Finset.univ.filter (Good f) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          rw [hi] at this
          exact hji (Finset.mem_singleton.mp this)⟩⟩⟩
  have hcard := Finset.card_le_card hsub
  have hunion := Finset.card_union_le Bad0 (Finset.univ.biUnion Exact)
  have hbi := Finset.card_biUnion_le (s:=Finset.univ) (t:=Exact)
  have hzero := card_zero_good_le N p hpN
  have hexact : ∀ i, (Exact i).card ≤
      (∏ j : {j // j ≠ i}, (2 ^ (N j.val).card - 1)) *
        2 ^ (Finset.univ \ Finset.univ.biUnion N).card := by
    intro i
    exact card_exactly_one_good_le N p hpN i
  calc
    (Finset.univ.filter (fun f : P → Bool =>
        (Finset.univ.filter (Good f)).card ≤ 1)).card
        ≤ (Bad0 ∪ Finset.univ.biUnion Exact).card := hcard
    _ ≤ Bad0.card + (Finset.univ.biUnion Exact).card := hunion
    _ ≤ Bad0.card + ∑ i, (Exact i).card := Nat.add_le_add_left hbi _
    _ ≤ (∏ i, (2 ^ (N i).card - 1)) *
          2 ^ (Finset.univ \ Finset.univ.biUnion N).card +
        ∑ i, (∏ j : {j // j ≠ i}, (2 ^ (N j.val).card - 1)) *
          2 ^ (Finset.univ \ Finset.univ.biUnion N).card := by
        exact Nat.add_le_add hzero (Finset.sum_le_sum (fun i _ => hexact i))

lemma factor_bound {m M : ℕ} (hm : 1 ≤ m) (hM : m ≤ M) :
    ((2 ^ m - 1 : ℕ) : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ M) * (2 : ℝ) ^ m := by
  have hpow : (2 : ℝ) ^ m ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hM
  have hMpos : (0 : ℝ) < 2 ^ M := by positivity
  have hdiv : (2 : ℝ) ^ m / 2 ^ M ≤ 1 := (div_le_one hMpos).mpr hpow
  have hq : (1 / 2 : ℝ) ^ M = 1 / 2 ^ M := by
    rw [div_pow]
    norm_num
  have hcast : ((2 ^ m - 1 : ℕ) : ℝ) = 2 ^ m - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow m 2 (by norm_num))]
    norm_num
  rw [hcast, hq]
  have heq : (1 / 2 ^ M) * (2 : ℝ) ^ m = 2 ^ m / 2 ^ M := by ring
  nlinarith

lemma prod_factor_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (M : ℕ) (hm : ∀ i, 1 ≤ m i) (hM : ∀ i, m i ≤ M) :
    (∏ i, ((2 ^ m i - 1 : ℕ) : ℝ)) ≤
      (1 - (1 / 2 : ℝ) ^ M) ^ Fintype.card ι * ∏ i, (2 : ℝ) ^ m i := by
  rw [← Finset.card_univ]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _
    exact Nat.cast_nonneg _
  · intro i _
    exact factor_bound (hm i) (hM i)

lemma card_subtype_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by
  simp [Fintype.card_subtype_compl]

lemma total_partition {P ι : Type*} [Fintype P] [DecidableEq P]
    [Fintype ι] [DecidableEq ι]
    (N : ι → Finset P)
    (hdisj : ∀ i j : ι, i ≠ j → Disjoint (N i) (N j)) :
    (∏ i, (2 : ℝ) ^ (N i).card) *
        2 ^ (Finset.univ \ Finset.univ.biUnion N).card =
      2 ^ Fintype.card P := by
  have hpair : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint N := by
    intro i _ j _ hne
    exact hdisj i j hne
  have hU : (Finset.univ.biUnion N).card = ∑ i, (N i).card :=
    Finset.card_biUnion hpair
  have hsub : Finset.univ.biUnion N ⊆ Finset.univ := Finset.subset_univ _
  have hO : (Finset.univ \ Finset.univ.biUnion N).card =
      Fintype.card P - (Finset.univ.biUnion N).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hsum : (Finset.univ.biUnion N).card +
      (Finset.univ \ Finset.univ.biUnion N).card = Fintype.card P := by
    rw [hO]
    exact Nat.add_sub_of_le (Finset.card_le_card hsub)
  have hprod := Finset.prod_pow_eq_pow_sum Finset.univ (fun i => (N i).card) (2 : ℝ)
  rw [← hU] at hprod
  have hprod2 : (∏ i, (2 : ℝ) ^ (N i).card) *
        2 ^ (Finset.univ \ Finset.univ.biUnion N).card =
      (2 : ℝ) ^ (Finset.univ.biUnion N).card *
        2 ^ (Finset.univ \ Finset.univ.biUnion N).card :=
    congrArg (· * 2 ^ (Finset.univ \ Finset.univ.biUnion N).card) hprod
  rw [← pow_add, hsum] at hprod2
  exact hprod2

lemma card_bad_real_le {P ι : Type*} [Fintype P] [DecidableEq P]
    [Fintype ι] [DecidableEq ι]
    (N : ι → Finset P) (p : ι → P) (hpN : ∀ i, p i ∈ N i)
    (hdisj : ∀ i j : ι, i ≠ j → Disjoint (N i) (N j))
    (M : ℕ) (hM : ∀ i, (N i).card ≤ M)
    (hK : 0 < Fintype.card ι) :
    ((Finset.univ.filter (fun f : P → Bool =>
        (Finset.univ.filter (fun i =>
          f (p i) = false ∧ ∀ q ∈ N i, q ≠ p i → f q = true)).card ≤ 1)).card : ℝ) ≤
      (Fintype.card ι + 1) * (1 - (1 / 2 : ℝ) ^ M) ^ (Fintype.card ι - 1) *
        2 ^ Fintype.card P := by
  classical
  let K := Fintype.card ι
  let a := 1 - (1 / 2 : ℝ) ^ M
  let T := (2 : ℝ) ^ Fintype.card P
  let O := Finset.univ \ Finset.univ.biUnion N
  have hK1 : 1 ≤ K := hK
  have hm1 : ∀ i, 1 ≤ (N i).card := fun i => Finset.card_pos.mpr ⟨p i, hpN i⟩
  have hq_le : (1 / 2 : ℝ) ^ M ≤ 1 := by
    apply pow_le_one₀
    · norm_num
    · norm_num
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    linarith
  have ha_le : a ≤ 1 := by
    dsimp [a]
    have : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
    linarith
  have hO_nonneg : (0 : ℝ) ≤ 2 ^ O.card := by positivity
  have hP_nonneg : ∀ i, (0 : ℝ) ≤ (2 : ℝ) ^ (N i).card := fun i => by positivity
  have hPne_nonneg : ∀ i, (0 : ℝ) ≤ ∏ j : {j // j ≠ i}, (2 : ℝ) ^ (N j.val).card := by
    intro i
    exact Finset.prod_nonneg (fun j _ => hP_nonneg j.val)
  have htotal := total_partition N hdisj
  have hbad := card_bad_le N p hpN
  have hbadR : ((Finset.univ.filter (fun f : P → Bool =>
        (Finset.univ.filter (fun i =>
          f (p i) = false ∧ ∀ q ∈ N i, q ≠ p i → f q = true)).card ≤ 1)).card : ℝ) ≤
      (∏ i, ((2 ^ (N i).card - 1 : ℕ) : ℝ)) * 2 ^ O.card +
        ∑ i, (∏ j : {j // j ≠ i}, ((2 ^ (N j.val).card - 1 : ℕ) : ℝ)) * 2 ^ O.card := by
    have := (Nat.cast_le (α:=ℝ)).mpr hbad
    push_cast at this
    exact this
  have hzero : (∏ i, ((2 ^ (N i).card - 1 : ℕ) : ℝ)) * 2 ^ O.card ≤ a ^ K * T := by
    have hprod := prod_factor_bound (m := fun i => (N i).card) M hm1 hM
    have hmul := mul_le_mul_of_nonneg_right hprod hO_nonneg
    have hre : (a ^ K * ∏ i, (2 : ℝ) ^ (N i).card) * 2 ^ O.card = a ^ K * T := by
      dsimp [T]
      rw [← htotal]
      ring
    rwa [hre] at hmul
  have hexact : ∀ i, (∏ j : {j // j ≠ i}, ((2 ^ (N j.val).card - 1 : ℕ) : ℝ)) * 2 ^ O.card ≤
      a ^ (K - 1) * T := by
    intro i
    have hprod := prod_factor_bound (m := fun j : {j // j ≠ i} => (N j.val).card) M
      (fun j => hm1 j.val) (fun j => hM j.val)
    rw [card_subtype_ne] at hprod
    have hmul := mul_le_mul_of_nonneg_right hprod hO_nonneg
    have hsplit := prod_subtype_ne_mul (fun j => (2 : ℝ) ^ (N j).card) i
    have hfactor1 : (1 : ℝ) ≤ 2 ^ (N i).card := by
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hm1 i)
      have h1 : (1 : ℝ) ≤ 2 ^ 1 := by norm_num
      exact le_trans h1 h
    have hPne_le : (∏ j : {j // j ≠ i}, (2 : ℝ) ^ (N j.val).card) ≤
        ∏ j, (2 : ℝ) ^ (N j).card := by
      rw [← hsplit]
      exact le_mul_of_one_le_right (hPne_nonneg i) hfactor1
    have hout := mul_le_mul_of_nonneg_right hPne_le hO_nonneg
    have ha_pow_nonneg : 0 ≤ a ^ (K - 1) := pow_nonneg ha_nonneg _
    have hstep := mul_le_mul_of_nonneg_left hout ha_pow_nonneg
    have hre : a ^ (K - 1) * ((∏ j : {j // j ≠ i}, (2 : ℝ) ^ (N j.val).card) * 2 ^ O.card) ≤
        a ^ (K - 1) * T := by
      dsimp [T]
      rw [← htotal]
      exact hstep
    have hpre : (∏ j : {j // j ≠ i}, ((2 ^ (N j.val).card - 1 : ℕ) : ℝ)) * 2 ^ O.card ≤
        a ^ (K - 1) * ((∏ j : {j // j ≠ i}, (2 : ℝ) ^ (N j.val).card) * 2 ^ O.card) := by
      calc
        (∏ j : {j // j ≠ i}, ((2 ^ (N j.val).card - 1 : ℕ) : ℝ)) * 2 ^ O.card
            ≤ (a ^ (K - 1) * ∏ j : {j // j ≠ i}, (2 : ℝ) ^ (N j.val).card) * 2 ^ O.card := hmul
        _ = a ^ (K - 1) * ((∏ j : {j // j ≠ i}, (2 : ℝ) ^ (N j.val).card) * 2 ^ O.card) := by ring
    exact le_trans hpre hre
  have hzero' : a ^ K * T ≤ a ^ (K - 1) * T := by
    have hpow : a ^ K ≤ a ^ (K - 1) := pow_le_pow_of_le_one ha_nonneg ha_le (Nat.sub_le K 1)
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  have hsum : (∑ i, (∏ j : {j // j ≠ i}, ((2 ^ (N j.val).card - 1 : ℕ) : ℝ)) * 2 ^ O.card) ≤
      (K : ℝ) * (a ^ (K - 1) * T) := by
    calc
      (∑ i, (∏ j : {j // j ≠ i}, ((2 ^ (N j.val).card - 1 : ℕ) : ℝ)) * 2 ^ O.card)
          ≤ ∑ i, (a ^ (K - 1) * T) := Finset.sum_le_sum (fun i _ => hexact i)
      _ = (K : ℝ) * (a ^ (K - 1) * T) := by
          rw [Finset.sum_const, Finset.card_univ]
          simp [K]
  have hT_nonneg : 0 ≤ T := by positivity
  have ha_pow_nonneg : 0 ≤ a ^ (K - 1) := pow_nonneg ha_nonneg _
  calc
    ((Finset.univ.filter (fun f : P → Bool =>
        (Finset.univ.filter (fun i =>
          f (p i) = false ∧ ∀ q ∈ N i, q ≠ p i → f q = true)).card ≤ 1)).card : ℝ)
        ≤ (∏ i, ((2 ^ (N i).card - 1 : ℕ) : ℝ)) * 2 ^ O.card +
            ∑ i, (∏ j : {j // j ≠ i}, ((2 ^ (N j.val).card - 1 : ℕ) : ℝ)) * 2 ^ O.card := hbadR
    _ ≤ a ^ (K - 1) * T + (K : ℝ) * (a ^ (K - 1) * T) :=
        add_le_add (le_trans hzero hzero') hsum
    _ = ((K : ℝ) + 1) * (a ^ (K - 1) * T) := by ring
    _ = ((K : ℝ) + 1) * a ^ (K - 1) * T := by ring

lemma exists_coloring_hit_all {P A : Type*} [Fintype P] [DecidableEq P]
    [Fintype A] [DecidableEq A]
    {ι : A → Type*} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    (N : ∀ a, ι a → Finset P) (p : ∀ a, ι a → P)
    (hpN : ∀ a i, p a i ∈ N a i)
    (hdisj : ∀ a i j, i ≠ j → Disjoint (N a i) (N a j))
    (M : ℕ) (hM : ∀ a i, (N a i).card ≤ M)
    (K : ℕ) (hKcard : ∀ a, Fintype.card (ι a) = K) (hK : 0 < K)
    (hcount : (Fintype.card A : ℝ) *
        ((K + 1 : ℝ) * (1 - (1 / 2 : ℝ) ^ M) ^ (K - 1) * 2 ^ Fintype.card P) <
          2 ^ Fintype.card P) :
    ∃ f : P → Bool, ∀ a, 2 ≤ (Finset.univ.filter (fun i =>
      f (p a i) = false ∧ ∀ q ∈ N a i, q ≠ p a i → f q = true)).card := by
  classical
  let Bad : A → Finset (P → Bool) := fun a =>
    Finset.univ.filter (fun f =>
      (Finset.univ.filter (fun i =>
        f (p a i) = false ∧ ∀ q ∈ N a i, q ≠ p a i → f q = true)).card ≤ 1)
  have hbad : ∀ a, ((Bad a).card : ℝ) ≤
      (K + 1 : ℝ) * (1 - (1 / 2 : ℝ) ^ M) ^ (K - 1) * 2 ^ Fintype.card P := by
    intro a
    have h := card_bad_real_le (N a) (p a) (hpN a) (hdisj a) M (hM a) (by
      rw [hKcard a]
      exact hK)
    rwa [hKcard a] at h
  have hUcard : ((Finset.univ.biUnion Bad).card : ℝ) ≤
      (Fintype.card A : ℝ) *
        ((K + 1 : ℝ) * (1 - (1 / 2 : ℝ) ^ M) ^ (K - 1) * 2 ^ Fintype.card P) := by
    have h1 := Finset.card_biUnion_le (s:=Finset.univ) (t:=Bad)
    have h1R : ((Finset.univ.biUnion Bad).card : ℝ) ≤ ∑ a, ((Bad a).card : ℝ) := by
      exact_mod_cast h1
    have h2 : (∑ a, ((Bad a).card : ℝ)) ≤
        ∑ a, ((K + 1 : ℝ) * (1 - (1 / 2 : ℝ) ^ M) ^ (K - 1) * 2 ^ Fintype.card P) :=
      Finset.sum_le_sum (fun a _ => hbad a)
    have h3 : (∑ _a : A, ((K + 1 : ℝ) * (1 - (1 / 2 : ℝ) ^ M) ^ (K - 1) * 2 ^ Fintype.card P)) =
        (Fintype.card A : ℝ) *
          ((K + 1 : ℝ) * (1 - (1 / 2 : ℝ) ^ M) ^ (K - 1) * 2 ^ Fintype.card P) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_trans h1R (le_trans h2 (le_of_eq h3))
  by_contra h
  push_neg at h
  have hsub : (Finset.univ : Finset (P → Bool)) ⊆ Finset.univ.biUnion Bad := by
    intro f _
    rcases h f with ⟨a, ha⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨a, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  have hcard := Finset.card_le_card hsub
  have hcardR : ((Finset.univ : Finset (P → Bool)).card : ℝ) ≤
      (Finset.univ.biUnion Bad).card := by
    exact_mod_cast hcard
  have hT : ((Finset.univ : Finset (P → Bool)).card : ℝ) = 2 ^ Fintype.card P := by
    rw [Finset.card_univ]
    simp [Fintype.card_fun, Fintype.card_bool]
  linarith

lemma pack_strip_xy {S : Finset (EuclideanSpace ℝ (Fin 2))} {D L h x0 y0 : ℝ}
    (hD : 0 < D) (hL : 0 ≤ L) (hh : 0 ≤ h)
    (hmem : ∀ p ∈ S, x0 ≤ p 0 ∧ p 0 ≤ x0 + L ∧ y0 ≤ p 1 ∧ p 1 ≤ y0 + h)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → D ≤ dist p q) :
    S.card ≤ (Nat.floor (L / (D / 2)) + 1) * (Nat.floor (h / (D / 2)) + 1) := by
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p =>
    mk (p 0 - x0) (p 1 - y0)
  have hTinj : Function.Injective T := by
    intro p q hpq
    have h0 := congrArg (fun p => p 0) hpq
    have h1 := congrArg (fun p => p 1) hpq
    simp [T] at h0 h1
    apply PiLp.ext
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have hdist : ∀ p q, dist (T p) (T q) = dist p q := by
    intro p q
    have h1 := dist_sq (T p) (T q)
    have h2 := dist_sq p q
    have hsq : dist (T p) (T q) ^ 2 = dist p q ^ 2 := by
      rw [h1, h2]
      simp [T]
    have habs := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
    simpa [abs_of_nonneg dist_nonneg] using habs
  have hcard : (S.image T).card = S.card := Finset.card_image_of_injective _ hTinj
  rw [← hcard]
  apply pack_strip (S.image T) D L h 0 hD hL hh
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    have hm := hmem q hq
    simp [T]
    constructor
    · linarith
    constructor
    · linarith
    constructor
    · linarith
    · linarith
  · intro p hp q hq hpq
    rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
    rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
    have hne : p' ≠ q' := by
      intro h
      apply hpq
      rw [h]
    rw [hdist]
    exact hsep p' hp' q' hq' hne

lemma abs_natCast_sub_mul_ge {δ : ℝ} (hδ : 0 < δ) {i j : ℕ} (hij : i ≠ j) :
    δ ≤ |((i : ℝ) - (j : ℝ)) * δ| := by
  rcases lt_or_gt_of_ne hij with h | h
  · have h1 : (1 : ℝ) ≤ (j : ℝ) - (i : ℝ) := by
      have hlt : (i : ℝ) < (j : ℝ) := by exact_mod_cast h
      have hnat : 1 ≤ j - i := Nat.one_le_iff_ne_zero.mpr (by omega)
      have : (1 : ℝ) ≤ ((j - i : ℕ) : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_sub (le_of_lt h)] at this
    have hneg : ((i : ℝ) - (j : ℝ)) * δ < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr (by exact_mod_cast h)) hδ
    rw [abs_of_neg hneg]
    have := mul_le_mul_of_nonneg_right h1 hδ.le
    nlinarith
  · have h1 : (1 : ℝ) ≤ (i : ℝ) - (j : ℝ) := by
      have hlt : (j : ℝ) < (i : ℝ) := by exact_mod_cast h
      have hnat : 1 ≤ i - j := Nat.one_le_iff_ne_zero.mpr (by omega)
      have : (1 : ℝ) ≤ ((i - j : ℕ) : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_sub (le_of_lt h)] at this
    have hpos : 0 < ((i : ℝ) - (j : ℝ)) * δ :=
      mul_pos (sub_pos.mpr (by exact_mod_cast h)) hδ
    rw [abs_of_pos hpos]
    have := mul_le_mul_of_nonneg_right h1 hδ.le
    nlinarith

lemma grid_dist_ge {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ grid N δ) (hq : q ∈ grid N δ)
    (hpq : p ≠ q) : δ ≤ dist p q := by
  rcases mem_grid.mp hp with ⟨i, hi, j, hj, rfl⟩
  rcases mem_grid.mp hq with ⟨k, hk, l, hl, rfl⟩
  by_contra hlt
  have hlt' : dist (mk ((i : ℝ) * δ) ((j : ℝ) * δ)) (mk ((k : ℝ) * δ) ((l : ℝ) * δ)) < δ :=
    lt_of_not_ge hlt
  have h0 := abs_coord_sub_le_dist (mk ((i : ℝ) * δ) ((j : ℝ) * δ))
    (mk ((k : ℝ) * δ) ((l : ℝ) * δ)) 0
  have h1 := abs_coord_sub_le_dist (mk ((i : ℝ) * δ) ((j : ℝ) * δ))
    (mk ((k : ℝ) * δ) ((l : ℝ) * δ)) 1
  simp only [mk_zero, mk_one] at h0 h1
  have hik : i = k := by
    by_contra hne
    have := abs_natCast_sub_mul_ge hδ hne
    have hrew : ((i : ℝ) - (k : ℝ)) * δ = (i : ℝ) * δ - (k : ℝ) * δ := by ring
    rw [hrew] at this
    linarith
  have hjl : j = l := by
    by_contra hne
    have := abs_natCast_sub_mul_ge hδ hne
    have hrew : ((j : ℝ) - (l : ℝ)) * δ = (j : ℝ) * δ - (l : ℝ) * δ := by ring
    rw [hrew] at this
    linarith
  apply hpq
  rw [hik, hjl]

lemma neighborhood_card_le {N : ℕ} {δ D : ℝ} (hδ : 0 < δ) (hD : 0 < D)
    (p : ↥(grid N δ)) :
    ((Finset.univ : Finset ↥(grid N δ)).filter
      (fun q => dist p.val q.val ≤ D)).card ≤
      (Nat.floor ((2 * D) / (δ / 2)) + 1) * (Nat.floor ((2 * D) / (δ / 2)) + 1) := by
  classical
  let S : Finset (EuclideanSpace ℝ (Fin 2)) :=
    ((Finset.univ : Finset ↥(grid N δ)).filter (fun q => dist p.val q.val ≤ D)).image Subtype.val
  have hcard : S.card = ((Finset.univ : Finset ↥(grid N δ)).filter
      (fun q => dist p.val q.val ≤ D)).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  rw [← hcard]
  apply pack_strip_xy (x0 := p.val 0 - D) (y0 := p.val 1 - D) (L := 2 * D) (h := 2 * D)
    hδ (by positivity) (by positivity)
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
    have hdist := (Finset.mem_filter.mp hq').2
    have h0 := abs_coord_sub_le_dist p.val q'.val 0
    have h1 := abs_coord_sub_le_dist p.val q'.val 1
    have h0' := abs_le.mp (le_trans h0 hdist)
    have h1' := abs_le.mp (le_trans h1 hdist)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro q hq q' hq' hqq'
    rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hq' with ⟨b, hb, rfl⟩
    exact grid_dist_ge hδ a.property b.property hqq'

lemma local_minima_separated {P : Type*} [Fintype P] [DecidableEq P]
    (d : P → P → ℝ) (D : ℝ) (f : P → Bool) :
    ∀ p ∈ (Finset.univ.filter (fun p =>
        f p = false ∧ ∀ q, d p q ≤ D → q ≠ p → f q = true)),
      ∀ q ∈ (Finset.univ.filter (fun p =>
        f p = false ∧ ∀ q, d p q ≤ D → q ≠ p → f q = true)),
        p ≠ q → D ≤ d p q := by
  intro p hp q hq hpq
  by_contra hlt
  have hlt' : d p q < D := lt_of_not_ge hlt
  have hpf := (Finset.mem_filter.mp hp).2
  have hqf := (Finset.mem_filter.mp hq).2
  have := hpf.2 q hlt'.le (fun h => hpq h.symm)
  rw [hqf.1] at this
  simp at this

lemma exists_maximal_extension {P : Type*} [Fintype P] [DecidableEq P]
    (d : P → P → ℝ) (hdsym : ∀ p q, d p q = d q p) (D : ℝ) (L : Finset P)
    (hL : ∀ p ∈ L, ∀ q ∈ L, p ≠ q → D ≤ d p q) :
    ∃ G : Finset P, L ⊆ G ∧
      (∀ p ∈ G, ∀ q ∈ G, p ≠ q → D ≤ d p q) ∧
      ∀ q : P, q ∉ G → ∃ g ∈ G, d q g < D := by
  classical
  let F : Finset (Finset P) := Finset.univ.powerset.filter (fun G =>
    L ⊆ G ∧ ∀ p ∈ G, ∀ q ∈ G, p ≠ q → D ≤ d p q)
  have hFne : F.Nonempty := by
    refine ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩⟩
    exact ⟨Finset.Subset.refl _, hL⟩
  obtain ⟨G, hG, hmax⟩ := Finset.exists_max_image F Finset.card hFne
  have hG' := (Finset.mem_filter.mp hG).2
  refine ⟨G, hG'.1, hG'.2, ?_⟩
  intro q hqG
  by_contra hcon
  have hall : ∀ g ∈ G, D ≤ d q g := by
    intro g hg
    by_contra hlt
    apply hcon
    exact ⟨g, hg, lt_of_not_ge hlt⟩
  have hinsert : insert q G ∈ F := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩
    · exact Finset.Subset.trans hG'.1 (Finset.subset_insert q G)
    · intro p hp p' hp' hpp'
      rcases Finset.mem_insert.mp hp with rfl | hpG
      · rcases Finset.mem_insert.mp hp' with rfl | hp'G
        · exact False.elim (hpp' rfl)
        · exact hall p' hp'G
      · rcases Finset.mem_insert.mp hp' with rfl | hp'G
        · rw [hdsym]
          exact hall p hpG
        · exact hG'.2 p hpG p' hp'G hpp'
  have hcard := hmax (insert q G) hinsert
  rw [Finset.card_insert_of_notMem hqG] at hcard
  omega

lemma card_le_of_maximal_cover {P : Type*} [DecidableEq P]
    (d : P → P → ℝ) (hdsym : ∀ p q, d p q = d q p)
    (hdtri : ∀ a b c, d a c ≤ d a b + d b c)
    (D : ℝ) (G Q : Finset P)
    (hcov : ∀ q ∈ Q, ∃ g ∈ G, d q g < D)
    (hQsep : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → 2 * D ≤ d q q') :
    Q.card ≤ G.card := by
  classical
  let f : P → P := fun q => if hq : q ∈ Q then Classical.choose (hcov q hq) else q
  have hf : ∀ q ∈ Q, f q ∈ G ∧ d q (f q) < D := by
    intro q hq
    dsimp [f]
    rw [dif_pos hq]
    exact Classical.choose_spec (hcov q hq)
  apply Finset.card_le_card_of_injOn f
  · intro q hq
    exact (hf q hq).1
  · intro q hq q' hq' hff
    by_contra hne
    have h1 := (hf q hq).2
    have htri := hdtri q (f q) q'
    have h2 : d (f q) q' < D := by
      have := (hf q' hq').2
      rw [← hff] at this
      rwa [hdsym] at this
    have hsep := hQsep q hq q' hq' hne
    linarith

lemma exists_even_erase {α ι : Type*} [DecidableEq α] (G L : Finset α) (hLG : L ⊆ G)
    (H : ι → Finset α) (hH : ∀ i, 2 ≤ (L ∩ H i).card) (hne : G.Nonempty) :
    ∃ C ⊆ G, Even C.card ∧ (∀ i, (C ∩ H i).Nonempty) ∧ G.card ≤ C.card + 1 := by
  classical
  by_cases hEven : Even G.card
  · refine ⟨G, Finset.Subset.refl _, hEven, ?_, by omega⟩
    intro i
    have hsub : L ∩ H i ⊆ G ∩ H i := Finset.inter_subset_inter_right hLG
    have hcard := Finset.card_le_card hsub
    exact Finset.card_pos.mp (lt_of_lt_of_le (by norm_num : 0 < 2) (le_trans (hH i) hcard))
  · obtain ⟨g, hg⟩ := hne
    refine ⟨G.erase g, Finset.erase_subset _ _, ?_, ?_, ?_⟩
    · have hodd := Nat.not_even_iff_odd.mp hEven
      obtain ⟨k, hk⟩ := hodd
      have hcard := Finset.card_erase_of_mem hg
      exact ⟨k, by omega⟩
    · intro i
      by_contra hempty
      have hE : (G.erase g ∩ H i) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
      have hsub : L ∩ H i ⊆ {g} := by
        intro x hx
        have hxG := hLG (Finset.mem_inter.mp hx).1
        have hxH := (Finset.mem_inter.mp hx).2
        by_cases hxg : x = g
        · exact Finset.mem_singleton.mpr hxg
        · exfalso
          apply hempty
          exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hxg, hxG⟩, hxH⟩⟩
      have hle := Finset.card_le_card hsub
      have h2 := hH i
      simp at hle
      omega
    · have hcard := Finset.card_erase_of_mem hg
      have hpos : 0 < G.card := Finset.card_pos.mpr ⟨g, hg⟩
      omega

noncomputable def prmN (D : ℝ) (K : ℕ) : ℕ := Nat.ceil (10000000000 * (K : ℝ) * D)
noncomputable def prmδ (D : ℝ) : ℝ := 1 / 10000
noncomputable def prmL (D : ℝ) (K : ℕ) : ℝ := (prmN D K : ℝ) * prmδ D
noncomputable def prmM (D : ℝ) : ℕ :=
  (Nat.floor ((2 * D) / (prmδ D / 2)) + 1) * (Nat.floor ((2 * D) / (prmδ D / 2)) + 1)
noncomputable def prmR (D : ℝ) (K : ℕ) : ℝ := 1000 * (prmL D K ^ 2 + 1)
noncomputable def prmNc (D : ℝ) (K : ℕ) : ℕ := Nat.ceil (2 * prmR D K / (1 / 1000 : ℝ))
noncomputable def prmNt (D : ℝ) (K : ℕ) : ℕ := Nat.ceil (4 * prmL D K / (1 / 1000 : ℝ))
noncomputable def prmCD (D : ℝ) : ℝ := 8000000000000000000 * D ^ 2 + 2000002
noncomputable def prmCDt (D : ℝ) : ℝ := 8000000000 * D + 2
noncomputable def boundA (D : ℝ) (K : ℕ) : ℝ :=
  (prmCD D * (K : ℝ) ^ 2) ^ 2 * (prmCDt D * (K : ℝ))

lemma exists_large_K (D : ℝ) (hD : 2 < D) :
    ∃ K : ℕ, 1 ≤ K ∧
      boundA D K * ((K : ℝ) + 1) *
        (1 - (1 / 2 : ℝ) ^ prmM D) ^ (K - 1) < 1 := by
  classical
  have hDpos : 0 < D := by linarith
  let M := prmM D
  let a : ℝ := 1 - (1 / 2 : ℝ) ^ M
  have hMpos : 0 < M := by
    dsimp [M, prmM]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hM1 : 1 ≤ M := hMpos
  have hpowle : (1 / 2 : ℝ) ^ M ≤ 1 / 2 := by
    have := pow_le_pow_of_le_one (a:=(1 / 2 : ℝ)) (by norm_num) (by norm_num) hM1
    rwa [pow_one] at this
  have ha_half : (1 / 2 : ℝ) ≤ a := by
    dsimp [a]
    linarith
  have ha_pos : 0 < a := by linarith
  have ha_lt : a < 1 := by
    dsimp [a]
    have : 0 < (1 / 2 : ℝ) ^ M := pow_pos (by norm_num) _
    linarith
  have ha_nonneg : 0 ≤ a := ha_pos.le
  let B := prmCD D ^ 2 * prmCDt D
  have hCDpos : 0 < prmCD D := by
    dsimp [prmCD]
    have : 0 ≤ D ^ 2 := sq_nonneg _
    nlinarith
  have hCDtpos : 0 < prmCDt D := by
    dsimp [prmCDt]
    linarith
  have hBpos : 0 < B := mul_pos (pow_pos hCDpos 2) hCDtpos
  have htend : Filter.Tendsto (fun K : ℕ => (K : ℝ) ^ 6 * a ^ K) Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 6 ha_nonneg ha_lt
  have htend2 : Filter.Tendsto (fun K : ℕ => 4 * B * ((K : ℝ) ^ 6 * a ^ K)) Filter.atTop (nhds (4 * B * 0)) :=
    htend.const_mul _
  have hev := htend2.eventually_lt
    (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1))
    (by simp)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  have hKge : N ≤ max N 1 := le_max_left _ _
  have hK1 : 1 ≤ max N 1 := le_max_right _ _
  have hlt := hN _ hKge
  have hK1R : (1 : ℝ) ≤ (max N 1 : ℕ) := by exact_mod_cast hK1
  have hKpos : 0 < ((max N 1 : ℕ) : ℝ) := by linarith
  have hboundA : boundA D (max N 1) = B * ((max N 1 : ℕ) : ℝ) ^ 5 := by
    dsimp [boundA, B]
    ring
  have hKsucc : ((max N 1 : ℕ) : ℝ) + 1 ≤ 2 * ((max N 1 : ℕ) : ℝ) := by linarith
  have haK : a ^ (max N 1 - 1) ≤ 2 * a ^ max N 1 := by
    have hsub : max N 1 - 1 + 1 = max N 1 := Nat.sub_add_cancel hK1
    have hpow : a ^ max N 1 = a ^ (max N 1 - 1) * a := by
      conv_lhs => rw [← hsub]
      exact pow_succ _ _
    have hdiv : a ^ (max N 1 - 1) = a ^ max N 1 / a := by
      rw [hpow]
      field_simp
    rw [hdiv]
    apply (div_le_iff₀ ha_pos).mpr
    have hpowpos : 0 < a ^ max N 1 := pow_pos ha_pos _
    nlinarith
  have haKnonneg : 0 ≤ a ^ (max N 1 - 1) := pow_nonneg ha_nonneg _
  have hK5nonneg : 0 ≤ ((max N 1 : ℕ) : ℝ) ^ 5 := pow_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 1) hK1R) 5
  have hK6nonneg : 0 ≤ ((max N 1 : ℕ) : ℝ) ^ 6 := pow_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 1) hK1R) 6
  have hstep : boundA D (max N 1) * (((max N 1 : ℕ) : ℝ) + 1) * a ^ (max N 1 - 1) ≤
      4 * B * (((max N 1 : ℕ) : ℝ) ^ 6 * a ^ max N 1) := by
    rw [hboundA]
    have h1 : B * ((max N 1 : ℕ) : ℝ) ^ 5 * (((max N 1 : ℕ) : ℝ) + 1) ≤ B * ((max N 1 : ℕ) : ℝ) ^ 5 * (2 * ((max N 1 : ℕ) : ℝ)) := by
      apply mul_le_mul_of_nonneg_left hKsucc
      exact mul_nonneg hBpos.le hK5nonneg
    have h2 : B * ((max N 1 : ℕ) : ℝ) ^ 5 * (2 * ((max N 1 : ℕ) : ℝ)) * a ^ (max N 1 - 1) ≤
        B * ((max N 1 : ℕ) : ℝ) ^ 5 * (2 * ((max N 1 : ℕ) : ℝ)) * (2 * a ^ max N 1) := by
      apply mul_le_mul_of_nonneg_left haK
      exact mul_nonneg (mul_nonneg hBpos.le hK5nonneg) (mul_nonneg (by norm_num) hKpos.le)
    calc
      B * ((max N 1 : ℕ) : ℝ) ^ 5 * (((max N 1 : ℕ) : ℝ) + 1) * a ^ (max N 1 - 1)
          ≤ B * ((max N 1 : ℕ) : ℝ) ^ 5 * (2 * ((max N 1 : ℕ) : ℝ)) * a ^ (max N 1 - 1) :=
            mul_le_mul_of_nonneg_right h1 haKnonneg
      _ ≤ B * ((max N 1 : ℕ) : ℝ) ^ 5 * (2 * ((max N 1 : ℕ) : ℝ)) * (2 * a ^ max N 1) := h2
      _ = 4 * B * (((max N 1 : ℕ) : ℝ) ^ 6 * a ^ max N 1) := by ring
  have := lt_of_le_of_lt hstep hlt
  simpa [M, a] using this

noncomputable def shiftedGrid (R s : ℝ) (Nc : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (grid Nc s).image (fun p => mk (p 0 - R) (p 1 - R))

lemma shiftedGrid_card {R s : ℝ} {Nc : ℕ} (hs : 0 < s) :
    (shiftedGrid R s Nc).card = (Nc + 1) * (Nc + 1) := by
  rw [shiftedGrid, Finset.card_image_of_injOn]
  · exact grid_card hs
  · intro p hp q hq hpq
    have h0 := congrArg (fun p => p 0) hpq
    have h1 := congrArg (fun p => p 1) hpq
    simp only [mk_zero, mk_one] at h0 h1
    have h0' : p 0 = q 0 := by
      have := congrArg (· + R) h0
      simpa using this
    have h1' : p 1 = q 1 := by
      have := congrArg (· + R) h1
      simpa using this
    apply PiLp.ext
    intro i
    fin_cases i
    · exact h0'
    · exact h1'

lemma dist_translate (c q : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    dist (mk (q 0 - R) (q 1 - R)) c = dist q (mk (c 0 + R) (c 1 + R)) := by
  have h1 := dist_sq (mk (q 0 - R) (q 1 - R)) c
  have h2 := dist_sq q (mk (c 0 + R) (c 1 + R))
  have hsq : dist (mk (q 0 - R) (q 1 - R)) c ^ 2 = dist q (mk (c 0 + R) (c 1 + R)) ^ 2 := by
    rw [h1, h2]
    simp only [mk_zero, mk_one]
    ring
  have habs := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
  simpa [abs_of_nonneg dist_nonneg] using habs

lemma exists_shiftedGrid_near {R s : ℝ} {Nc : ℕ} (hs : 0 < s) (hNc : 2 * R ≤ (Nc : ℝ) * s)
    {c : EuclideanSpace ℝ (Fin 2)} (hc0 : -R ≤ c 0 ∧ c 0 ≤ R) (hc1 : -R ≤ c 1 ∧ c 1 ≤ R) :
    ∃ q ∈ shiftedGrid R s Nc, dist c q ≤ 2 * s := by
  have hL : (Nc : ℝ) * s = (Nc : ℝ) * s := rfl
  have hp0 : 0 ≤ (mk (c 0 + R) (c 1 + R)) 0 := by simp; linarith
  have hp0L : (mk (c 0 + R) (c 1 + R)) 0 ≤ (Nc : ℝ) * s := by
    simp
    linarith
  have hp1 : 0 ≤ (mk (c 0 + R) (c 1 + R)) 1 := by simp; linarith
  have hp1L : (mk (c 0 + R) (c 1 + R)) 1 ≤ (Nc : ℝ) * s := by
    simp
    linarith
  obtain ⟨q, hq, hdist⟩ := exists_grid_near hs hL hp0 hp0L hp1 hp1L
  refine ⟨mk (q 0 - R) (q 1 - R), ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
  · calc
      dist c (mk (q 0 - R) (q 1 - R)) = dist (mk (q 0 - R) (q 1 - R)) c := dist_comm _ _
      _ = dist q (mk (c 0 + R) (c 1 + R)) := dist_translate c q R
      _ = dist (mk (c 0 + R) (c 1 + R)) q := dist_comm _ _
      _ ≤ 2 * s := hdist

noncomputable def tNet (L s : ℝ) (Nt : ℕ) : Finset ℝ :=
  (Finset.range (Nt + 1)).image (fun i : ℕ => (i : ℝ) * s - 2 * L)

lemma tNet_card {L s : ℝ} {Nt : ℕ} (hs : 0 < s) : (tNet L s Nt).card = Nt + 1 := by
  rw [tNet, Finset.card_image_of_injOn]
  · simp
  · intro i hi j hj hij
    have h : (i : ℝ) * s = (j : ℝ) * s := by linarith
    have := mul_right_cancel₀ (ne_of_gt hs) h
    exact_mod_cast this

lemma exists_tNet_near {L s : ℝ} {Nt : ℕ} (hs : 0 < s) (hL : 0 ≤ L)
    (hNt : 4 * L ≤ (Nt : ℝ) * s) {t : ℝ} (ht : -2 * L ≤ t ∧ t ≤ 2 * L) :
    ∃ t' ∈ tNet L s Nt, |t - t'| ≤ 2 * s := by
  have hp0 : 0 ≤ (mk (t + 2 * L) 0) 0 := by simp; linarith
  have hp0L : (mk (t + 2 * L) 0) 0 ≤ (Nt : ℝ) * s := by simp; linarith
  have hp1 : 0 ≤ (mk (t + 2 * L) 0) 1 := by simp
  have hp1L : (mk (t + 2 * L) 0) 1 ≤ (Nt : ℝ) * s := by
    simp only [mk_one]
    exact mul_nonneg (Nat.cast_nonneg _) hs.le
  obtain ⟨q, hq, hdist⟩ := exists_grid_near hs rfl hp0 hp0L hp1 hp1L
  rcases mem_grid.mp hq with ⟨i, hi, j, hj, rfl⟩
  refine ⟨(i : ℝ) * s - 2 * L, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
  · have h0 := abs_coord_sub_le_dist (mk (t + 2 * L) 0) (mk ((i : ℝ) * s) ((j : ℝ) * s)) 0
    simp only [mk_zero] at h0
    have hle : |(t + 2 * L) - (i : ℝ) * s| ≤ 2 * s := le_trans h0 hdist
    have hrew : (t + 2 * L) - (i : ℝ) * s = t - ((i : ℝ) * s - 2 * L) := by ring
    rwa [hrew] at hle

lemma dist_zero_le {L : ℝ} (hL : 0 ≤ L) {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : 0 ≤ p 0) (hp0L : p 0 ≤ L) (hp1 : 0 ≤ p 1) (hp1L : p 1 ≤ L) :
    dist p 0 ≤ 2 * L := by
  have hsq := dist_sq p 0
  have h0 : |p 0| ≤ L := abs_le.mpr ⟨by linarith, hp0L⟩
  have h1 : |p 1| ≤ L := abs_le.mpr ⟨by linarith, hp1L⟩
  have h0sq : p 0 ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hL] using h0)
  have h1sq : p 1 ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hL] using h1)
  have hle : dist p 0 ^ 2 ≤ (2 * L) ^ 2 := by
    rw [hsq]
    simp only [PiLp.zero_apply, sub_zero]
    nlinarith
  have := sq_le_sq.mp hle
  simpa [abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * L)] using this

lemma h_approx_linear {L : ℝ} (hL : 0 ≤ L) {p c : EuclideanSpace ℝ (Fin 2)}
    (hp0 : 0 ≤ p 0) (hp0L : p 0 ≤ L) (hp1 : 0 ≤ p 1) (hp1L : p 1 ≤ L)
    (hF : 0 < dist c 0) :
    |(dist c p - dist c 0) + (c 0 * p 0 + c 1 * p 1) / dist c 0| ≤
      6 * L ^ 2 / dist c 0 := by
  set F := dist c 0
  set d := dist c p
  set h := d - F
  set dot := c 0 * p 0 + c 1 * p 1
  set P0 := p 0 ^ 2 + p 1 ^ 2
  have hFnn : 0 ≤ F := hF.le
  have hdnn : 0 ≤ d := dist_nonneg
  have h0 : |p 0| ≤ L := abs_le.mpr ⟨by linarith, hp0L⟩
  have h1 : |p 1| ≤ L := abs_le.mpr ⟨by linarith, hp1L⟩
  have hc0 : |c 0| ≤ F := by
    have := abs_coord_sub_le_dist c 0 0
    simpa [F, dist_zero_right] using this
  have hc1 : |c 1| ≤ F := by
    have := abs_coord_sub_le_dist c 0 1
    simpa [F, dist_zero_right] using this
  have hdp0 : dist p 0 ≤ 2 * L := dist_zero_le hL hp0 hp0L hp1 hp1L
  have hhnn : |h| ≤ 2 * L := by
    have hsub := abs_dist_sub_le p 0 c
    have hd : dist p c = d := dist_comm _ _
    have h0c : dist 0 c = F := dist_comm _ _
    have hle := le_trans hsub hdp0
    rwa [hd, h0c] at hle
  have hP0nn : 0 ≤ P0 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hP0le : P0 ≤ 2 * L ^ 2 := by
    have h0sq : p 0 ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hL] using h0)
    have h1sq : p 1 ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hL] using h1)
    dsimp [P0]
    nlinarith
  have hdot : |dot| ≤ 2 * F * L := by
    have h0p : |c 0 * p 0| ≤ F * L := by
      rw [abs_mul]
      exact mul_le_mul hc0 h0 (abs_nonneg _) hFnn
    have h1p : |c 1 * p 1| ≤ F * L := by
      rw [abs_mul]
      exact mul_le_mul hc1 h1 (abs_nonneg _) hFnn
    dsimp [dot]
    exact le_trans (abs_add_le _ _) (by linarith)
  have hprod : h * (d + F) = P0 - 2 * dot := by
    have hd2 := dist_sq c p
    have hF2 := dist_sq c 0
    have hsq : d ^ 2 - F ^ 2 = P0 - 2 * dot := by
      dsimp [d, F, P0, dot]
      rw [hd2, hF2]
      simp only [PiLp.zero_apply, sub_zero]
      ring
    have hfac : h * (d + F) = d ^ 2 - F ^ 2 := by
      dsimp [h]
      ring
    rw [hfac, hsq]
  have hid : (h + dot / F) * (F * (d + F)) = F * P0 + dot * h := by
    have hFne : F ≠ 0 := ne_of_gt hF
    calc
      (h + dot / F) * (F * (d + F)) = h * F * (d + F) + dot * (d + F) := by
        field_simp [hFne]
      _ = F * (h * (d + F)) + dot * (d + F) := by ring
      _ = F * (P0 - 2 * dot) + dot * (d + F) := by rw [hprod]
      _ = F * P0 + dot * h := by dsimp [h]; ring
  have hdenpos : 0 < F * (d + F) := mul_pos hF (by linarith)
  have hF2pos : 0 < F ^ 2 := pow_pos hF 2
  have hden : F ^ 2 ≤ F * (d + F) := by
    have : F * F ≤ F * (d + F) := mul_le_mul_of_nonneg_left (by linarith) hFnn
    simpa [pow_two] using this
  have hnum : |F * P0 + dot * h| ≤ 6 * F * L ^ 2 := by
    have h1 := abs_add_le (F * P0) (dot * h)
    have h2 : |F * P0| = F * P0 := abs_of_nonneg (mul_nonneg hFnn hP0nn)
    have h3 : |dot * h| = |dot| * |h| := abs_mul _ _
    have h4 : |dot| * |h| ≤ (2 * F * L) * (2 * L) := by
      exact mul_le_mul hdot hhnn (abs_nonneg _) (by positivity)
    have h5 : F * P0 ≤ F * (2 * L ^ 2) := mul_le_mul_of_nonneg_left hP0le hFnn
    nlinarith
  have heq : h + dot / F = (F * P0 + dot * h) / (F * (d + F)) := by
    apply (eq_div_iff (ne_of_gt hdenpos)).mpr
    exact hid
  rw [heq, abs_div, abs_of_pos hdenpos]
  have hdiv := div_le_div₀ (by positivity : (0:ℝ) ≤ 6 * F * L ^ 2) hnum hF2pos hden
  refine le_trans hdiv ?_
  have hFne : F ≠ 0 := ne_of_gt hF
  exact le_of_eq (by field_simp [hFne])

lemma h_center_lipschitz (c q p : EuclideanSpace ℝ (Fin 2)) :
    |(dist c p - dist c 0) - (dist q p - dist q 0)| ≤ 2 * dist c q := by
  have h1 : |dist c p - dist q p| ≤ dist c q := abs_dist_sub_le c q p
  have h2 : |dist c 0 - dist q 0| ≤ dist c q := abs_dist_sub_le c q 0
  have hrew : (dist c p - dist c 0) - (dist q p - dist q 0) =
      (dist c p - dist q p) - (dist c 0 - dist q 0) := by ring
  rw [hrew]
  have := abs_sub_le (dist c p - dist q p) 0 (dist c 0 - dist q 0)
  simp only [sub_zero, zero_sub, abs_neg] at this
  exact le_trans this (by linarith)

lemma exists_net_center_approx {L R s : ℝ} {Nc : ℕ} (hL : 0 ≤ L) (hR : 0 < R)
    (hs : 0 < s) (hNc : 2 * R ≤ (Nc : ℝ) * s) (c : EuclideanSpace ℝ (Fin 2)) :
    ∃ q ∈ shiftedGrid R s Nc, ∀ p : EuclideanSpace ℝ (Fin 2),
      0 ≤ p 0 → p 0 ≤ L → 0 ≤ p 1 → p 1 ≤ L →
        |(dist c p - dist c 0) - (dist q p - dist q 0)| ≤ 12 * L ^ 2 / R + 4 * s := by
  have hterm : 0 ≤ 12 * L ^ 2 / R := by positivity
  by_cases hcase : dist c 0 ≤ R
  · have hc0 : |c 0| ≤ R := le_trans (by simpa [dist_zero_right] using abs_coord_sub_le_dist c 0 0) hcase
    have hc1 : |c 1| ≤ R := le_trans (by simpa [dist_zero_right] using abs_coord_sub_le_dist c 0 1) hcase
    have hc0' := abs_le.mp hc0
    have hc1' := abs_le.mp hc1
    obtain ⟨q, hq, hdist⟩ := exists_shiftedGrid_near hs hNc ⟨hc0'.1, hc0'.2⟩ ⟨hc1'.1, hc1'.2⟩
    exact ⟨q, hq, fun p hp0 hp0L hp1 hp1L =>
      le_trans (h_center_lipschitz c q p) (by linarith)⟩
  · have hFgt : R < dist c 0 := lt_of_not_ge hcase
    have hFpos : 0 < dist c 0 := lt_trans hR hFgt
    set F := dist c 0
    let c' := mk ((R / F) * c 0) ((R / F) * c 1)
    have hFne : F ≠ 0 := ne_of_gt hFpos
    have hRne : R ≠ 0 := ne_of_gt hR
    have hdist' : dist c' 0 = R := by
      have hsq : dist c' 0 ^ 2 = R ^ 2 := by
        rw [dist_sq c' 0]
        simp only [c', mk_zero, mk_one, PiLp.zero_apply, sub_zero]
        have hF2 : F ^ 2 = c 0 ^ 2 + c 1 ^ 2 := by
          rw [dist_sq c 0]
          simp only [PiLp.zero_apply, sub_zero]
        calc
          (R / F * c 0) ^ 2 + (R / F * c 1) ^ 2 = (R / F) ^ 2 * (c 0 ^ 2 + c 1 ^ 2) := by ring
          _ = (R / F) ^ 2 * F ^ 2 := by rw [← hF2]
          _ = R ^ 2 := by field_simp [hFne]
      have habs := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
      simpa [abs_of_nonneg dist_nonneg, abs_of_pos hR] using habs
    have hcoord0 : |c' 0| ≤ R := by
      have h := abs_coord_sub_le_dist c' 0 0
      simpa [hdist', dist_zero_right] using h
    have hcoord1 : |c' 1| ≤ R := by
      have h := abs_coord_sub_le_dist c' 0 1
      simpa [hdist', dist_zero_right] using h
    have hcoord0' := abs_le.mp hcoord0
    have hcoord1' := abs_le.mp hcoord1
    obtain ⟨q, hq, hdist⟩ := exists_shiftedGrid_near hs hNc ⟨hcoord0'.1, hcoord0'.2⟩ ⟨hcoord1'.1, hcoord1'.2⟩
    refine ⟨q, hq, fun p hp0 hp0L hp1 hp1L => ?_⟩
    have h1 := h_approx_linear hL hp0 hp0L hp1 hp1L hFpos
    have h2 := h_approx_linear hL hp0 hp0L hp1 hp1L (hdist'.symm ▸ hR)
    rw [hdist'] at h2
    change |(dist c p - F) + (c 0 * p 0 + c 1 * p 1) / F| ≤ 6 * L ^ 2 / F at h1
    have hle1 : 6 * L ^ 2 / F ≤ 6 * L ^ 2 / R := by
      apply div_le_div_of_nonneg_left (by positivity) hR (le_of_lt hFgt)
    have hdot' : ((R / F) * c 0 * p 0 + (R / F) * c 1 * p 1) / R =
        (c 0 * p 0 + c 1 * p 1) / F := by
      field_simp [hFne, hRne]
    have hfar : |(dist c p - F) - (dist c' p - R)| ≤ 12 * L ^ 2 / R := by
      have hrew : (dist c p - F) - (dist c' p - R) =
          ((dist c p - F) + (c 0 * p 0 + c 1 * p 1) / F) -
            ((dist c' p - R) + (c' 0 * p 0 + c' 1 * p 1) / R) := by
        simp only [c', mk_zero, mk_one]
        rw [hdot']
        ring
      rw [hrew]
      have hsub := abs_sub_le ((dist c p - F) + (c 0 * p 0 + c 1 * p 1) / F) 0
        ((dist c' p - R) + (c' 0 * p 0 + c' 1 * p 1) / R)
      simp only [sub_zero, zero_sub, abs_neg] at hsub
      have := le_trans hsub (add_le_add (le_trans h1 hle1) h2)
      have hsum : 6 * L ^ 2 / R + 6 * L ^ 2 / R = 12 * L ^ 2 / R := by ring
      exact le_trans this (le_of_eq hsum)
    have hcenter : |(dist c' p - dist c' 0) - (dist q p - dist q 0)| ≤ 4 * s :=
      le_trans (h_center_lipschitz c' q p) (by linarith)
    rw [hdist'] at hcenter
    have hadd := abs_add_le ((dist c p - F) - (dist c' p - R)) ((dist c' p - R) - (dist q p - dist q 0))
    have hrew2 : (dist c p - F) - (dist q p - dist q 0) =
        ((dist c p - F) - (dist c' p - R)) + ((dist c' p - R) - (dist q p - dist q 0)) := by ring
    rw [hrew2]
    exact le_trans hadd (by linarith)

lemma net_error_bound {L : ℝ} (hL : 0 ≤ L) :
    12 * L ^ 2 / (1000 * (L ^ 2 + 1)) + 4 * (1 / 1000 : ℝ) ≤ 1 / 16 := by
  have hfrac : L ^ 2 / (L ^ 2 + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) (by positivity)
  have hrew : 12 * L ^ 2 / (1000 * (L ^ 2 + 1)) = (12 / 1000 : ℝ) * (L ^ 2 / (L ^ 2 + 1)) := by
    have hpos : 0 < L ^ 2 + 1 := by positivity
    field_simp [hpos.ne']
  rw [hrew]
  have hnn : 0 ≤ (12 / 1000 : ℝ) := by norm_num
  have := mul_le_mul_of_nonneg_left hfrac hnn
  norm_num at this ⊢
  linarith

lemma prmL_bounds {D : ℝ} {K : ℕ} (hD : 2 < D) (hK : 1 ≤ K) :
    1000000 * (K : ℝ) * D ≤ prmL D K ∧ prmL D K ≤ 2000000 * (K : ℝ) * D := by
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast hK
  have hDpos : 0 < D := by linarith
  have hxpos : 0 < 10000000000 * (K : ℝ) * D := by positivity
  have hceil := Nat.le_ceil (10000000000 * (K : ℝ) * D)
  have hlt := Nat.ceil_lt_add_one hxpos.le
  have hδ : prmδ D = 1 / 10000 := rfl
  have hδpos : 0 < prmδ D := by
    rw [hδ]
    norm_num
  constructor
  · have := mul_le_mul_of_nonneg_right hceil hδpos.le
    have hx : (10000000000 * (K : ℝ) * D) * prmδ D = 1000000 * (K : ℝ) * D := by
      rw [hδ]
      ring
    rw [hx] at this
    exact this
  · have hlt' : prmL D K < (10000000000 * (K : ℝ) * D + 1) * prmδ D := by
      apply mul_lt_mul_of_pos_right hlt (by
      rw [hδ]
      norm_num)
    have hx : (10000000000 * (K : ℝ) * D + 1) * prmδ D = 1000000 * (K : ℝ) * D + 1 / 10000 := by
      rw [hδ]
      ring
    rw [hx] at hlt'
    have hbig : (1 / 10000 : ℝ) ≤ 1000000 * (K : ℝ) * D := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast hK
      nlinarith
    linarith

noncomputable def prmHcap (D : ℝ) (K : ℕ) : ℝ := 16 * (K : ℝ) * D
noncomputable def prmNmin (D : ℝ) (K : ℕ) : ℕ :=
  2 * ((Nat.floor (prmL D K / (D / 2)) + 1) * (Nat.floor (prmHcap D K / (D / 2)) + 1)) + 1

lemma prmδ_small {D : ℝ} (hD : 2 < D) : 2 * D < 4 * D - 4 * prmδ D := by
  have hδ : prmδ D = 1 / 10000 := rfl
  rw [hδ]
  linarith

lemma exists_H_of_ST {D : ℝ} {K : ℕ} (hD : 2 < D) (hK : 1 ≤ K)
    (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (S T : Finset (EuclideanSpace ℝ (Fin 2)))
    (hSQ : ∀ p ∈ S, 0 ≤ p 0 ∧ p 0 ≤ prmL D K ∧ 0 ≤ p 1 ∧ p 1 ≤ prmL D K)
    (hTQ : ∀ p ∈ T, 0 ≤ p 0 ∧ p 0 ≤ prmL D K ∧ 0 ≤ p 1 ∧ p 1 ≤ prmL D K)
    (hSsep : ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → D ≤ dist p p')
    (hTsep : ∀ p ∈ T, ∀ p' ∈ T, p ≠ p' → D ≤ dist p p')
    (hScard : prmNmin D K ≤ S.card) (hTcard : prmNmin D K ≤ T.card)
    (hSin : ∀ p ∈ S, dist q p < t - 1 / 2 + dist q 0)
    (hTout : ∀ p ∈ T, t + 1 / 2 + dist q 0 < dist q p) :
    ∃ H' : Finset (EuclideanSpace ℝ (Fin 2)), H' ⊆ grid (prmN D K) (prmδ D) ∧ H'.card = K ∧
      (∀ p ∈ H', ∀ p' ∈ H', p ≠ p' → 2 * D < dist p p') ∧
      ∀ p ∈ H', t - 1 / 2 - 2 * prmδ D ≤ dist q p - dist q 0 ∧
        dist q p - dist q 0 ≤ t + 1 / 2 + 2 * prmδ D := by
  have hDpos : 0 < D := by linarith
  have hKpos : 0 < K := hK
  have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hLbounds := prmL_bounds hD hK
  have hLpos : 0 < prmL D K := by
    have := hLbounds.1
    have : 0 < 10000 * (K : ℝ) * D := by positivity
    linarith
  have hcappos : 0 < prmHcap D K := by
    dsimp [prmHcap]
    positivity
  have hnminpos : 0 < prmNmin D K := by
    dsimp [prmNmin]
    omega
  have hrpos : 0 < t - 1 / 2 + dist q 0 := by
    have hSne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hnminpos hScard)
    obtain ⟨p, hp⟩ := hSne
    have := hSin p hp
    have hnn : 0 ≤ dist q p := dist_nonneg
    linarith
  have hKL : ((K : ℝ) - 1) * (4 * D) ≤ prmL D K := by
    have h1 : (K : ℝ) - 1 ≤ K := by linarith
    have h2 : ((K : ℝ) - 1) * (4 * D) ≤ (K : ℝ) * (4 * D) := by
      apply mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (K : ℝ) * (4 * D) ≤ 1000000 * (K : ℝ) * D := by nlinarith [hK1R, hDpos.le]
    linarith [hLbounds.1]
  have hKh : ((K : ℝ) - 1) * (4 * D) ≤ prmHcap D K / 2 := by
    have h1 : (K : ℝ) - 1 ≤ K := by linarith
    have h2 : ((K : ℝ) - 1) * (4 * D) ≤ (K : ℝ) * (4 * D) := by
      apply mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (K : ℝ) * (4 * D) ≤ prmHcap D K / 2 := by
      dsimp [prmHcap]
      nlinarith [hK1R, hDpos.le]
    linarith
  have cap : ∀ S' : Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ p ∈ S', 0 ≤ p 0 ∧ p 0 ≤ prmL D K) →
      (∀ p ∈ S', ∀ q' ∈ S', p ≠ q' → D ≤ dist p q') →
      ∀ u1 v1 u2 v2 : ℝ,
        (∀ p ∈ S', (u1 ≤ p 1 ∧ p 1 ≤ v1) ∨ (u2 ≤ p 1 ∧ p 1 ≤ v2)) →
        max 0 (v1 - u1) + max 0 (v2 - u2) < prmHcap D K → S'.card < prmNmin D K := by
    intro S' hmem hsep u1 v1 u2 v2 hcov hlen
    have := cap_two_strips hDpos hLpos.le hmem hsep hcov hlen
    exact lt_of_le_of_lt this (Nat.lt_succ_self _)
  have hgridL : prmL D K = (prmN D K : ℝ) * prmδ D := rfl
  have hTout' : ∀ p ∈ T, (t - 1 / 2 + dist q 0) + 1 < dist q p := by
    intro p hp
    have := hTout p hp
    linarith
  obtain ⟨H, hHcard, hHbounds, hHsep⟩ := annulus_chain hDpos hLpos hcappos hrpos (by norm_num : (0:ℝ) < 1) hKpos hKL hKh hnminpos cap q S T hSQ hTQ hSsep hTsep hScard hTcard hSin hTout'
  have hδpos : 0 < prmδ D := by
    rw [show prmδ D = 1 / 10000 from rfl]
    norm_num
  have hgap : 0 < 4 * D - 4 * prmδ D := by
    have := prmδ_small hD
    linarith
  obtain ⟨H', hH'sub, hH'card, hH'sep, hH'near⟩ := exists_grid_round hδpos hgridL H
    (fun p hp => ⟨(hHbounds p hp).1, (hHbounds p hp).2.1, (hHbounds p hp).2.2.1, (hHbounds p hp).2.2.2.1⟩)
    hHsep hgap
  refine ⟨H', hH'sub, by rw [hH'card, hHcard], ?_, ?_⟩
  · intro p hp p' hp' hpp'
    exact lt_of_lt_of_le (prmδ_small hD) (hH'sep p hp p' hp' hpp')
  · intro p hp
    obtain ⟨p₀, hp₀, hnear⟩ := hH'near p hp
    have hb := hHbounds p₀ hp₀
    have htri1 := dist_triangle q p₀ p
    have htri2 := dist_triangle q p p₀
    have hsym : dist p p₀ = dist p₀ p := dist_comm _ _
    constructor <;> linarith

lemma prmNc_bound {D : ℝ} {K : ℕ} (hD : 2 < D) (hK : 1 ≤ K) :
    ((prmNc D K : ℝ) + 1) ≤ prmCD D * (K : ℝ) ^ 2 := by
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast hK
  have hDpos : 0 < D := by linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hL := prmL_bounds hD hK
  have hLnn : 0 ≤ prmL D K := le_trans (by positivity) hL.1
  have hsq : prmL D K ^ 2 ≤ (2000000 * (K : ℝ) * D) ^ 2 := by
    apply sq_le_sq.mpr
    have hpos : 0 ≤ 2000000 * (K : ℝ) * D := by positivity
    simpa [abs_of_nonneg hLnn, abs_of_nonneg hpos] using hL.2
  have hR : prmR D K ≤ 4000000000000000 * (K : ℝ) ^ 2 * D ^ 2 + 1000 := by
    dsimp [prmR]
    nlinarith
  have hxpos : 0 < 2 * prmR D K / (1 / 1000 : ℝ) := by
    have : 0 < prmR D K := by
      dsimp [prmR]
      positivity
    positivity
  have hceil := Nat.ceil_lt_add_one hxpos.le
  have hbound : 2 * prmR D K / (1 / 1000 : ℝ) ≤
      8000000000000000000 * (K : ℝ) ^ 2 * D ^ 2 + 2000000 := by
    have : 2 * prmR D K / (1 / 1000 : ℝ) = 2000 * prmR D K := by ring
    rw [this]
    nlinarith
  have hlt : (prmNc D K : ℝ) < 2 * prmR D K / (1 / 1000 : ℝ) + 1 := hceil
  have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hCD : prmCD D * (K : ℝ) ^ 2 =
      8000000000000000000 * D ^ 2 * (K : ℝ) ^ 2 + 2000002 * (K : ℝ) ^ 2 := by
    dsimp [prmCD]
    ring
  rw [hCD]
  nlinarith

lemma prmNt_bound {D : ℝ} {K : ℕ} (hD : 2 < D) (hK : 1 ≤ K) :
    ((prmNt D K : ℝ) + 1) ≤ prmCDt D * (K : ℝ) := by
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast hK
  have hDpos : 0 < D := by linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hL := prmL_bounds hD hK
  have hxpos : 0 < 4 * prmL D K / (1 / 1000 : ℝ) := by
    have : 0 < prmL D K := by
      have := hL.1
      nlinarith [hKpos, hDpos]
    positivity
  have hceil := Nat.ceil_lt_add_one hxpos.le
  have hbound : 4 * prmL D K / (1 / 1000 : ℝ) ≤ 8000000000 * (K : ℝ) * D := by
    have : 4 * prmL D K / (1 / 1000 : ℝ) = 4000 * prmL D K := by ring
    rw [this]
    nlinarith [hL.2]
  have hlt : (prmNt D K : ℝ) < 4 * prmL D K / (1 / 1000 : ℝ) + 1 := hceil
  have hCDt : prmCDt D * (K : ℝ) = 8000000000 * D * (K : ℝ) + 2 * (K : ℝ) := by
    dsimp [prmCDt]
    ring
  rw [hCDt]
  nlinarith

lemma card_net_bound {D : ℝ} {K : ℕ} (hD : 2 < D) (hK : 1 ≤ K) :
    (((shiftedGrid (prmR D K) (1 / 1000 : ℝ) (prmNc D K)).card *
      (tNet (prmL D K) (1 / 1000 : ℝ) (prmNt D K)).card : ℕ) : ℝ) ≤ boundA D K := by
  have hs : (0 : ℝ) < 1 / 1000 := by norm_num
  have hNc := prmNc_bound hD hK
  have hNt := prmNt_bound hD hK
  rw [shiftedGrid_card hs, tNet_card hs]
  push_cast
  have hCDpos : 0 < prmCD D := by
    dsimp [prmCD]
    have : 0 ≤ D ^ 2 := sq_nonneg _
    nlinarith [hD]
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast hK
  have hbase : 0 ≤ (prmNc D K : ℝ) + 1 := by positivity
  have hCDK : 0 ≤ prmCD D * (K : ℝ) ^ 2 := mul_nonneg hCDpos.le (sq_nonneg _)
  have hsq : ((prmNc D K : ℝ) + 1) * ((prmNc D K : ℝ) + 1) ≤
      (prmCD D * (K : ℝ) ^ 2) * (prmCD D * (K : ℝ) ^ 2) :=
    mul_le_mul hNc hNc hbase hCDK
  have hmul := mul_le_mul hsq hNt (by positivity) (mul_nonneg hCDK hCDK)
  dsimp [boundA]
  nlinarith

noncomputable def netA0 (D : ℝ) (K : ℕ) : Type :=
  ↥(shiftedGrid (prmR D K) (1 / 1000 : ℝ) (prmNc D K)) ×
    ↥(tNet (prmL D K) (1 / 1000 : ℝ) (prmNt D K))

def relevant (D : ℝ) (K : ℕ) (a : netA0 D K) : Prop :=
  ∃ S T : Finset (EuclideanSpace ℝ (Fin 2)),
    (∀ p ∈ S, 0 ≤ p 0 ∧ p 0 ≤ prmL D K ∧ 0 ≤ p 1 ∧ p 1 ≤ prmL D K) ∧
    (∀ p ∈ T, 0 ≤ p 0 ∧ p 0 ≤ prmL D K ∧ 0 ≤ p 1 ∧ p 1 ≤ prmL D K) ∧
    (∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → D ≤ dist p p') ∧
    (∀ p ∈ T, ∀ p' ∈ T, p ≠ p' → D ≤ dist p p') ∧
    prmNmin D K ≤ S.card ∧ prmNmin D K ≤ T.card ∧
    (∀ p ∈ S, dist a.1.val p < a.2.val - 1 / 2 + dist a.1.val 0) ∧
    (∀ p ∈ T, a.2.val + 1 / 2 + dist a.1.val 0 < dist a.1.val p)

lemma relevant_of_separator {D : ℝ} {K : ℕ} (hD : 2 < D) (hK : 1 ≤ K)
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (S T : Finset (EuclideanSpace ℝ (Fin 2)))
    (hSQ : ∀ p ∈ S, 0 ≤ p 0 ∧ p 0 ≤ prmL D K ∧ 0 ≤ p 1 ∧ p 1 ≤ prmL D K)
    (hTQ : ∀ p ∈ T, 0 ≤ p 0 ∧ p 0 ≤ prmL D K ∧ 0 ≤ p 1 ∧ p 1 ≤ prmL D K)
    (hSsep : ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → D ≤ dist p p')
    (hTsep : ∀ p ∈ T, ∀ p' ∈ T, p ≠ p' → D ≤ dist p p')
    (hScard : prmNmin D K ≤ S.card) (hTcard : prmNmin D K ≤ T.card)
    (hSin : ∀ p ∈ S, dist c p ≤ r - 1)
    (hTout : ∀ p ∈ T, r + 1 ≤ dist c p) :
    ∃ a : netA0 D K,
      (∀ p : EuclideanSpace ℝ (Fin 2), 0 ≤ p 0 → p 0 ≤ prmL D K → 0 ≤ p 1 → p 1 ≤ prmL D K →
        |(dist c p - dist c 0) - (dist a.1.val p - dist a.1.val 0)| ≤ 1 / 16) ∧
      |(r - dist c 0) - a.2.val| ≤ 1 / 16 ∧
      relevant D K a := by
  have hDpos : 0 < D := by linarith
  have hL := prmL_bounds hD hK
  have hLpos : 0 < prmL D K := by
    have hKpos : 0 < (K : ℝ) := by exact_mod_cast hK
    nlinarith [hL.1, hDpos]
  have hRpos : 0 < prmR D K := by
    dsimp [prmR]
    positivity
  have hs : (0 : ℝ) < 1 / 1000 := by norm_num
  have hNcside : 2 * prmR D K ≤ (prmNc D K : ℝ) * (1 / 1000 : ℝ) := by
    have hle := Nat.le_ceil (2 * prmR D K / (1 / 1000 : ℝ))
    have := mul_le_mul_of_nonneg_right hle hs.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hs)] at this
  have hNtside : 4 * prmL D K ≤ (prmNt D K : ℝ) * (1 / 1000 : ℝ) := by
    have hle := Nat.le_ceil (4 * prmL D K / (1 / 1000 : ℝ))
    have := mul_le_mul_of_nonneg_right hle hs.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hs)] at this
  obtain ⟨q, hq, happrox⟩ := exists_net_center_approx hLpos.le hRpos hs hNcside c
  have herr : 12 * prmL D K ^ 2 / prmR D K + 4 * (1 / 1000 : ℝ) ≤ 1 / 16 := by
    have := net_error_bound hLpos.le
    simpa [prmR] using this
  have hSne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by
    dsimp [prmNmin]
    omega) hScard)
  have hTne : T.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by
    dsimp [prmNmin]
    omega) hTcard)
  obtain ⟨pS, hpS⟩ := hSne
  obtain ⟨pT, hpT⟩ := hTne
  have hrev : ∀ p ∈ S ∪ T, |dist c p - dist c 0| ≤ 2 * prmL D K := by
    intro p hp
    have hpQ := Finset.mem_union.mp hp
    have hbounds := hpQ.elim (hSQ p) (hTQ p)
    have hsub := abs_dist_sub_le p 0 c
    have hd : dist p c = dist c p := dist_comm _ _
    have h0 : dist 0 c = dist c 0 := dist_comm _ _
    have hle := le_trans hsub (dist_zero_le hLpos.le hbounds.1 hbounds.2.1 hbounds.2.2.1 hbounds.2.2.2)
    rwa [hd, h0] at hle
  have hSrev := hrev pS (Finset.mem_union_left _ hpS)
  have hTrev := hrev pT (Finset.mem_union_right _ hpT)
  have hSin' := hSin pS hpS
  have hTout' := hTout pT hpT
  have hSle := (abs_le.mp hSrev).1
  have hTle := (abs_le.mp hTrev).2
  have htlo : -2 * prmL D K ≤ r - dist c 0 := by linarith
  have hthi : r - dist c 0 ≤ 2 * prmL D K := by linarith
  obtain ⟨t', ht', hterr⟩ := exists_tNet_near hs hLpos.le hNtside ⟨htlo, hthi⟩
  have hterr' : |(r - dist c 0) - t'| ≤ 1 / 16 := le_trans hterr (by norm_num)
  refine ⟨⟨⟨q, hq⟩, ⟨t', ht'⟩⟩, ?_, hterr', ?_⟩
  · intro p hp0 hp0L hp1 hp1L
    exact le_trans (happrox p hp0 hp0L hp1 hp1L) herr
  · refine ⟨S, T, hSQ, hTQ, hSsep, hTsep, hScard, hTcard, ?_, ?_⟩
    · intro p hp
      have hpQ := hSQ p hp
      have ha := le_trans (happrox p hpQ.1 hpQ.2.1 hpQ.2.2.1 hpQ.2.2.2) herr
      have ha' := abs_le.mp ha
      have ht'le := abs_le.mp hterr'
      have hdist := hSin p hp
      have hle := ha'.1
      have hle2 := ha'.2
      have : dist q p - dist q 0 ≤ (r - dist c 0) - 1 + 1 / 16 := by linarith
      have : dist q p - dist q 0 ≤ t' - 7 / 8 := by linarith
      linarith
    · intro p hp
      have hpQ := hTQ p hp
      have ha := le_trans (happrox p hpQ.1 hpQ.2.1 hpQ.2.2.1 hpQ.2.2.2) herr
      have ha' := abs_le.mp ha
      have ht'le := abs_le.mp hterr'
      have hdist := hTout p hp
      have : (r - dist c 0) + 1 - 1 / 16 ≤ dist q p - dist q 0 := by linarith
      have : t' + 7 / 8 ≤ dist q p - dist q 0 := by linarith
      linarith

lemma exists_Q0 {D : ℝ} {K : ℕ} (hD : 2 < D) (hK : 1 ≤ K) :
    ∃ Q0 : Finset (EuclideanSpace ℝ (Fin 2)), Q0 ⊆ grid (prmN D K) (prmδ D) ∧
      (∀ p ∈ Q0, ∀ p' ∈ Q0, p ≠ p' → 2 * D ≤ dist p p') ∧
      2 * prmNmin D K + 1 ≤ Q0.card := by
  have hDpos : 0 < D := by linarith
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hδ : prmδ D = 1 / 10000 := rfl
  have hδpos : 0 < prmδ D := by
    rw [hδ]
    norm_num
  have hL := prmL_bounds hD hK
  have hLpos : 0 < prmL D K := by nlinarith [hL.1, hKpos, hDpos]
  let J := Nat.ceil (2 * D / prmδ D)
  have hJpos : 0 < J := by
    apply Nat.ceil_pos.mpr
    exact div_pos (by positivity) hδpos
  have hJRpos : 0 < (J : ℝ) := by exact_mod_cast hJpos
  let Δ := (J : ℝ) * prmδ D
  have hΔpos : 0 < Δ := mul_pos hJRpos hδpos
  have hΔge : 2 * D ≤ Δ := by
    have hle := Nat.le_ceil (2 * D / prmδ D)
    have := mul_le_mul_of_nonneg_right hle hδpos.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hδpos)] at this
  have hΔlt : Δ < (5 / 2 : ℝ) * D := by
    have hxpos : 0 < 2 * D / prmδ D := div_pos (by positivity) hδpos
    have hlt := Nat.ceil_lt_add_one hxpos.le
    have := mul_lt_mul_of_pos_right hlt hδpos
    have hrew : (2 * D / prmδ D + 1) * prmδ D = 2 * D + prmδ D := by
      field_simp [ne_of_gt hδpos]
    rw [hrew] at this
    have hδlt : prmδ D < D / 2 := by
      rw [hδ]
      linarith
    linarith
  let M0 := Nat.floor ((prmN D K : ℝ) / (J : ℝ))
  have hM0nn : 0 ≤ (prmN D K : ℝ) / (J : ℝ) := by positivity
  have hM0le : (M0 : ℝ) ≤ (prmN D K : ℝ) / (J : ℝ) := Nat.floor_le hM0nn
  have hM0lt : (prmN D K : ℝ) / (J : ℝ) < (M0 : ℝ) + 1 := Nat.lt_floor_add_one _
  have hM0J : (M0 : ℝ) * (J : ℝ) ≤ prmN D K := by
    have := mul_le_mul_of_nonneg_right hM0le hJRpos.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hJRpos)] at this
  have hM0Jnat : M0 * J ≤ prmN D K := by exact_mod_cast hM0J
  refine ⟨grid M0 Δ, ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_grid.mp hp with ⟨i, hi, j, hj, rfl⟩
    apply mem_grid.mpr
    refine ⟨i * J, ?_, j * J, ?_, ?_⟩
    · exact le_trans (Nat.mul_le_mul_right _ hi) hM0Jnat
    · exact le_trans (Nat.mul_le_mul_right _ hj) hM0Jnat
    · congr 1
      · dsimp [Δ]
        push_cast
        ring
      · dsimp [Δ]
        push_cast
        ring
  · intro p hp p' hp' hpp'
    exact le_trans hΔge (grid_dist_ge hΔpos hp hp' hpp')
  · have hNJ : (prmN D K : ℝ) / (J : ℝ) = prmL D K / Δ := by
      dsimp [Δ, prmL]
      field_simp [ne_of_gt hJRpos, ne_of_gt hδpos]
    have hbig : 400000 * (K : ℝ) < prmL D K / Δ := by
      apply (lt_div_iff₀ hΔpos).mpr
      have hΔlt' : Δ < (5 / 2 : ℝ) * D := hΔlt
      have hmul : 400000 * (K : ℝ) * Δ < 400000 * (K : ℝ) * ((5 / 2) * D) := by
        apply mul_lt_mul_of_pos_left hΔlt' (by positivity)
      have hrew : 400000 * (K : ℝ) * ((5 / 2) * D) = 1000000 * (K : ℝ) * D := by ring
      rw [hrew] at hmul
      linarith [hL.1]
    have hM0big : 400000 * (K : ℝ) < (M0 : ℝ) + 1 := by
      rw [← hNJ] at hbig
      linarith
    have hcard : (grid M0 Δ).card = (M0 + 1) * (M0 + 1) := grid_card hΔpos
    have hnmin : prmNmin D K ≤ 300000000 * (K : ℝ) ^ 2 := by
      have hfloor1 : (Nat.floor (prmL D K / (D / 2)) : ℝ) ≤ prmL D K / (D / 2) :=
        Nat.floor_le (div_nonneg hLpos.le (by positivity))
      have hfloor2 : (Nat.floor (prmHcap D K / (D / 2)) : ℝ) ≤ prmHcap D K / (D / 2) :=
        Nat.floor_le (div_nonneg (by dsimp [prmHcap]; positivity) (by positivity))
      have h1 : prmL D K / (D / 2) ≤ 4000000 * (K : ℝ) := by
        apply (div_le_iff₀ (by positivity : (0:ℝ) < D / 2)).mpr
        nlinarith [hL.2]
      have h2 : prmHcap D K / (D / 2) ≤ 32 * (K : ℝ) := by
        apply (div_le_iff₀ (by positivity : (0:ℝ) < D / 2)).mpr
        dsimp [prmHcap]
        nlinarith [hK1, hDpos]
      have hcast : (prmNmin D K : ℝ) =
          2 * (((Nat.floor (prmL D K / (D / 2)) : ℝ) + 1) *
            ((Nat.floor (prmHcap D K / (D / 2)) : ℝ) + 1)) + 1 := by
        dsimp [prmNmin]
        push_cast
        ring
      rw [hcast]
      have hf1nn : 0 ≤ (Nat.floor (prmL D K / (D / 2)) : ℝ) := by positivity
      have hf2nn : 0 ≤ (Nat.floor (prmHcap D K / (D / 2)) : ℝ) := by positivity
      have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hcardR : ((grid M0 Δ).card : ℝ) = ((M0 : ℝ) + 1) ^ 2 := by
      rw [hcard]
      push_cast
      ring
    have hQ0big : (160000000000 : ℝ) * (K : ℝ) ^ 2 ≤ (grid M0 Δ).card := by
      rw [hcardR]
      have := mul_le_mul (le_of_lt hM0big) (le_of_lt hM0big) (by positivity) (by positivity)
      nlinarith
    have hfinal : (2 * (prmNmin D K : ℝ) + 1) ≤ (grid M0 Δ).card := by
      have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
      nlinarith
    exact_mod_cast hfinal

lemma exists_good_coloring {D : ℝ} {K : ℕ} (hD : 2 < D) (hK : 1 ≤ K)
    (hcount : boundA D K * ((K : ℝ) + 1) *
      (1 - (1 / 2 : ℝ) ^ prmM D) ^ (K - 1) < 1) :
    ∃ f : (↥(grid (prmN D K) (prmδ D))) → Bool,
      ∀ a : {a : netA0 D K // relevant D K a},
        ∃ H' : Finset (EuclideanSpace ℝ (Fin 2)), H' ⊆ grid (prmN D K) (prmδ D) ∧
          H'.card = K ∧
          (∀ p ∈ H', ∀ p' ∈ H', p ≠ p' → 2 * D < dist p p') ∧
          (∀ p ∈ H', a.1.2.val - 1 / 2 - 2 * prmδ D ≤ dist a.1.1.val p - dist a.1.1.val 0 ∧
            dist a.1.1.val p - dist a.1.1.val 0 ≤ a.1.2.val + 1 / 2 + 2 * prmδ D) ∧
          2 ≤ ((Finset.univ.filter (fun p : ↥(grid (prmN D K) (prmδ D)) =>
              f p = false ∧ ∀ q : ↥(grid (prmN D K) (prmδ D)),
                dist p.val q.val ≤ D → q ≠ p → f q = true)) ∩
            (H'.subtype (· ∈ grid (prmN D K) (prmδ D)))).card := by
  classical
  have hDpos : 0 < D := by linarith
  have hδpos : 0 < prmδ D := by
    rw [show prmδ D = 1 / 10000 from rfl]
    norm_num
  have hexH : ∀ a : {a : netA0 D K // relevant D K a},
      ∃ H' : Finset (EuclideanSpace ℝ (Fin 2)), H' ⊆ grid (prmN D K) (prmδ D) ∧ H'.card = K ∧
        (∀ p ∈ H', ∀ p' ∈ H', p ≠ p' → 2 * D < dist p p') ∧
        ∀ p ∈ H', a.1.2.val - 1 / 2 - 2 * prmδ D ≤ dist a.1.1.val p - dist a.1.1.val 0 ∧
          dist a.1.1.val p - dist a.1.1.val 0 ≤ a.1.2.val + 1 / 2 + 2 * prmδ D := by
    intro a
    rcases a.2 with ⟨S, T, hSQ, hTQ, hSsep, hTsep, hScard, hTcard, hSin, hTout⟩
    exact exists_H_of_ST hD hK a.1.1.val a.1.2.val S T hSQ hTQ hSsep hTsep hScard hTcard hSin hTout
  let A := {a : netA0 D K // relevant D K a}
  let P := ↥(grid (prmN D K) (prmδ D))
  letI : Fintype (netA0 D K) := by
    dsimp [netA0]
    infer_instance
  letI : Fintype A := by
    dsimp [A]
    infer_instance
  let ι : A → Type := fun a =>
    ↥((Classical.choose (hexH a)).subtype (· ∈ grid (prmN D K) (prmδ D)))
  let p : ∀ a : A, ι a → P := fun a i => i.val
  let N : ∀ a : A, ι a → Finset P := fun a i =>
    Finset.univ.filter (fun q : P => dist i.val.val q.val ≤ D)
  have hιcard : ∀ a : A, Fintype.card (ι a) = K := by
    intro a
    have spec := Classical.choose_spec (hexH a)
    dsimp [ι]
    rw [Fintype.card_coe, Finset.card_subtype, Finset.filter_true_of_mem (fun p hp => spec.1 hp), spec.2.1]
  have hpN : ∀ a : A, ∀ i : ι a, p a i ∈ N a i := by
    intro a i
    dsimp [p, N]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [dist_nonneg, hDpos.le]⟩
  have hdisj : ∀ a : A, ∀ i j : ι a, i ≠ j → Disjoint (N a i) (N a j) := by
    intro a i j hij
    have spec := Classical.choose_spec (hexH a)
    apply Finset.disjoint_left.mpr
    intro q hqi hqj
    have hqi' := (Finset.mem_filter.mp hqi).2
    have hqj' := (Finset.mem_filter.mp hqj).2
    have hpne : i.val.val ≠ j.val.val := by
      intro h
      apply hij
      apply Subtype.ext
      apply Subtype.ext
      exact h
    have hHi : i.val.val ∈ Classical.choose (hexH a) := (Finset.mem_subtype.mp i.property)
    have hHj : j.val.val ∈ Classical.choose (hexH a) := (Finset.mem_subtype.mp j.property)
    have hsep := spec.2.2.1 i.val.val hHi j.val.val hHj hpne
    have htri := dist_triangle i.val.val q.val j.val.val
    have hsym : dist q.val j.val.val = dist j.val.val q.val := dist_comm _ _
    linarith
  have hM : ∀ a : A, ∀ i : ι a, (N a i).card ≤ prmM D := by
    intro a i
    dsimp [N, prmM]
    exact neighborhood_card_le hδpos hDpos i.val
  have hA0card : Fintype.card (netA0 D K) =
      (shiftedGrid (prmR D K) (1 / 1000 : ℝ) (prmNc D K)).card *
        (tNet (prmL D K) (1 / 1000 : ℝ) (prmNt D K)).card := by
    dsimp [netA0]
    rw [Fintype.card_prod]
    simp
  have hAcard : (Fintype.card A : ℝ) ≤ boundA D K := by
    have hsub : Fintype.card A ≤ Fintype.card (netA0 D K) := Fintype.card_subtype_le _
    have hnet := card_net_bound hD hK
    have hsubR : (Fintype.card A : ℝ) ≤ (Fintype.card (netA0 D K) : ℝ) := by exact_mod_cast hsub
    rw [hA0card] at hsubR
    exact le_trans hsubR hnet
  have hPcard : 0 < (2 : ℝ) ^ Fintype.card P := pow_pos (by norm_num) _
  have hMnn : 0 ≤ prmM D := Nat.cast_nonneg _
  have ha_nonneg : 0 ≤ (1 - (1 / 2 : ℝ) ^ prmM D) := by
    have hM1 : 1 ≤ prmM D := by
      dsimp [prmM]
      exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have := pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hM1
    rw [pow_one] at this
    linarith
  have hapow_nonneg : 0 ≤ (1 - (1 / 2 : ℝ) ^ prmM D) ^ (K - 1) := pow_nonneg ha_nonneg _
  have hK1nonneg : 0 ≤ (K : ℝ) + 1 := by positivity
  have hcount' : (Fintype.card A : ℝ) *
      ((K + 1 : ℝ) * (1 - (1 / 2 : ℝ) ^ prmM D) ^ (K - 1) * 2 ^ Fintype.card P) <
        2 ^ Fintype.card P := by
    have h1 := mul_le_mul_of_nonneg_right hAcard (mul_nonneg hK1nonneg hapow_nonneg)
    have h2 := mul_le_mul_of_nonneg_right h1 hPcard.le
    have hlt := mul_lt_mul_of_pos_right hcount hPcard
    have hrewrite : boundA D K * ((K : ℝ) + 1) *
        (1 - (1 / 2 : ℝ) ^ prmM D) ^ (K - 1) * 2 ^ Fintype.card P =
        boundA D K * ((K : ℝ) + 1) *
          (1 - (1 / 2 : ℝ) ^ prmM D) ^ (K - 1) * 2 ^ Fintype.card P := rfl
    calc
      (Fintype.card A : ℝ) *
          ((K + 1 : ℝ) * (1 - (1 / 2 : ℝ) ^ prmM D) ^ (K - 1) * 2 ^ Fintype.card P)
          = (Fintype.card A : ℝ) * ((K : ℝ) + 1) *
            (1 - (1 / 2 : ℝ) ^ prmM D) ^ (K - 1) * 2 ^ Fintype.card P := by ring
      _ ≤ boundA D K * ((K : ℝ) + 1) *
            (1 - (1 / 2 : ℝ) ^ prmM D) ^ (K - 1) * 2 ^ Fintype.card P := by
            have hA' : (Fintype.card A : ℝ) * ((K : ℝ) + 1) ≤ boundA D K * ((K : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right hAcard hK1nonneg
            have hA'' : (Fintype.card A : ℝ) * ((K : ℝ) + 1) *
                (1 - (1 / 2 : ℝ) ^ prmM D) ^ (K - 1) ≤
                boundA D K * ((K : ℝ) + 1) *
                  (1 - (1 / 2 : ℝ) ^ prmM D) ^ (K - 1) :=
              mul_le_mul_of_nonneg_right hA' hapow_nonneg
            exact mul_le_mul_of_nonneg_right hA'' hPcard.le
      _ < 1 * 2 ^ Fintype.card P := hlt
      _ = 2 ^ Fintype.card P := one_mul _
  obtain ⟨f, hf⟩ := exists_coloring_hit_all (A := A) (ι := ι) (N := N) (p := p) hpN hdisj
    (prmM D) hM K hιcard hK hcount'
  refine ⟨f, fun a => ⟨Classical.choose (hexH a), ?_⟩⟩
  have spec := Classical.choose_spec (hexH a)
  refine ⟨spec.1, spec.2.1, spec.2.2.1, spec.2.2.2, ?_⟩
  have hhit := hf a
  let H'' := (Classical.choose (hexH a)).subtype (· ∈ grid (prmN D K) (prmδ D))
  have hsub : (Finset.univ.filter (fun i : ι a =>
      f (p a i) = false ∧ ∀ q ∈ N a i, q ≠ p a i → f q = true)).image (fun i => i.val) ⊆
      (Finset.univ.filter (fun p : P =>
        f p = false ∧ ∀ q : P, dist p.val q.val ≤ D → q ≠ p → f q = true)) ∩ H'' := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have higood := (Finset.mem_filter.mp hi).2
    apply Finset.mem_inter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, higood.1, ?_⟩, i.property⟩
    intro q hqdist hqne
    apply higood.2 q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqdist⟩) hqne
  have hcardim : ((Finset.univ.filter (fun i : ι a =>
      f (p a i) = false ∧ ∀ q ∈ N a i, q ≠ p a i → f q = true)).image (fun i => i.val)).card =
      (Finset.univ.filter (fun i : ι a =>
      f (p a i) = false ∧ ∀ q ∈ N a i, q ≠ p a i → f q = true)).card := by
    apply Finset.card_image_of_injective
    intro i j hij
    exact Subtype.ext hij
  have hcardle := Finset.card_le_card hsub
  rw [hcardim] at hcardle
  exact le_trans hhit hcardle

lemma exists_bad_constellation (D : ℝ) (hD : 2 < D) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ C : Finset (EuclideanSpace ℝ (Fin 2)), C.card = 2 * n ∧
      (∀ p ∈ C, ∀ q ∈ C, p ≠ q → D ≤ dist p q) ∧
      ∀ (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (S : Finset (EuclideanSpace ℝ (Fin 2))),
        0 < r → S ⊆ C → S.card = n →
        (∀ p ∈ S, dist x p ≤ r - 1) →
        (∀ p ∈ C, p ∉ S → r + 1 ≤ dist x p) → False := by
  classical
  obtain ⟨K, hK, hcount⟩ := exists_large_K D hD
  obtain ⟨f, hf⟩ := exists_good_coloring hD hK hcount
  let A := {a : netA0 D K // relevant D K a}
  let P := ↥(grid (prmN D K) (prmδ D))
  let Lset : Finset P := Finset.univ.filter (fun p : P =>
    f p = false ∧ ∀ q : P, dist p.val q.val ≤ D → q ≠ p → f q = true)
  have hDpos : 0 < D := by linarith
  have hLsep : ∀ p ∈ Lset, ∀ q ∈ Lset, p ≠ q → D ≤ dist p.val q.val := by
    intro p hp q hq hpq
    exact local_minima_separated (fun p q : P => dist p.val q.val) D f p hp q hq hpq
  obtain ⟨G, hLG, hGsep, hGcover⟩ := exists_maximal_extension (fun p q : P => dist p.val q.val)
    (fun p q => dist_comm _ _) D Lset hLsep
  obtain ⟨Q0, hQ0sub, hQ0sep, hQ0card⟩ := exists_Q0 hD hK
  let Q0P : Finset P := Q0.subtype (· ∈ grid (prmN D K) (prmδ D))
  have hQ0Pcard : Q0P.card = Q0.card := by
    dsimp [Q0P]
    rw [Finset.card_subtype, Finset.filter_true_of_mem (fun p hp => hQ0sub hp)]
  have hQ0Psep : ∀ q ∈ Q0P, ∀ q' ∈ Q0P, q ≠ q' → 2 * D ≤ dist q.val q'.val := by
    intro q hq q' hq' hqq'
    apply hQ0sep q.val (Finset.mem_subtype.mp hq) q'.val (Finset.mem_subtype.mp hq')
    intro h
    apply hqq'
    exact Subtype.ext h
  have hQ0cover : ∀ q ∈ Q0P, ∃ g ∈ G, dist q.val g.val < D := by
    intro q hq
    by_cases hqG : q ∈ G
    · exact ⟨q, hqG, by simpa using hDpos⟩
    · exact hGcover q hqG
  have hcardQ0 := card_le_of_maximal_cover (fun p q : P => dist p.val q.val)
    (fun p q => dist_comm _ _) (fun a b c => dist_triangle _ _ _) D G Q0P hQ0cover hQ0Psep
  have hexHhit : ∀ a : A, ∃ H' : Finset (EuclideanSpace ℝ (Fin 2)), H' ⊆ grid (prmN D K) (prmδ D) ∧
      H'.card = K ∧
      (∀ p ∈ H', ∀ p' ∈ H', p ≠ p' → 2 * D < dist p p') ∧
      (∀ p ∈ H', a.1.2.val - 1 / 2 - 2 * prmδ D ≤ dist a.1.1.val p - dist a.1.1.val 0 ∧
        dist a.1.1.val p - dist a.1.1.val 0 ≤ a.1.2.val + 1 / 2 + 2 * prmδ D) ∧
      2 ≤ (Lset ∩ (H'.subtype (· ∈ grid (prmN D K) (prmδ D)))).card := hf
  let H'' : A → Finset P := fun a =>
    (Classical.choose (hexHhit a)).subtype (· ∈ grid (prmN D K) (prmδ D))
  have hHhit : ∀ a : A, 2 ≤ (Lset ∩ H'' a).card := by
    intro a
    exact (Classical.choose_spec (hexHhit a)).2.2.2.2
  have hPne : Nonempty P := by
    refine ⟨⟨mk 0 0, ?_⟩⟩
    apply mem_grid.mpr
    exact ⟨0, Nat.zero_le _, 0, Nat.zero_le _, by simp⟩
  have hGne : G.Nonempty := by
    by_contra h
    have hGe : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    obtain ⟨p⟩ := hPne
    have hpG : p ∉ G := by simp [hGe]
    obtain ⟨g, hg, _⟩ := hGcover p hpG
    simp [hGe] at hg
  obtain ⟨C0, hC0sub, hC0even, hC0hit, hC0card⟩ := exists_even_erase G Lset hLG H'' hHhit hGne
  have hC0sep : ∀ p ∈ C0, ∀ q ∈ C0, p ≠ q → D ≤ dist p.val q.val := by
    intro p hp q hq hpq
    exact hGsep p (hC0sub hp) q (hC0sub hq) hpq
  have hnmin2 : 2 ≤ prmNmin D K := by
    have hL := prmL_bounds hD hK
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hf1 : 1 ≤ Nat.floor (prmL D K / (D / 2)) := by
      apply Nat.le_floor
      apply (le_div_iff₀ (by positivity : (0:ℝ) < D / 2)).mpr
      nlinarith [hL.1, hK1, hDpos]
    have hf2 : 1 ≤ Nat.floor (prmHcap D K / (D / 2)) := by
      apply Nat.le_floor
      apply (le_div_iff₀ (by positivity : (0:ℝ) < D / 2)).mpr
      dsimp [prmHcap]
      nlinarith [hK1, hDpos]
    dsimp [prmNmin]
    nlinarith
  have hQ0Pcard' : 2 * prmNmin D K + 1 ≤ Q0P.card := by
    rw [hQ0Pcard]
    exact hQ0card
  have hGcard : 2 * prmNmin D K + 1 ≤ G.card := le_trans hQ0Pcard' hcardQ0
  have hC0card' : 2 * prmNmin D K ≤ C0.card := by omega
  obtain ⟨n, hn⟩ := hC0even
  have hnn : C0.card = 2 * n := by omega
  have hnminle : prmNmin D K ≤ n := by omega
  have hn2 : 2 ≤ n := le_trans hnmin2 hnminle
  refine ⟨n, hn2, C0.image Subtype.val, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Subtype.val_injective, hnn]
  · intro p hp q hq hpq
    rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
    rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
    exact hC0sep p' hp' q' hq' (fun h => hpq (congrArg Subtype.val h))
  · intro x r S hr hSsub hScard hSin hTout
    have hgridbounds : ∀ p ∈ C0.image Subtype.val,
        0 ≤ p 0 ∧ p 0 ≤ prmL D K ∧ 0 ≤ p 1 ∧ p 1 ≤ prmL D K := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
      rcases mem_grid.mp p'.property with ⟨i, hi, j, hj, hval⟩
      have hiN : (i : ℝ) * prmδ D ≤ prmL D K := by
        have hδpos : 0 < prmδ D := by
          rw [show prmδ D = 1 / 10000 from rfl]
          norm_num
        have hiR : (i : ℝ) ≤ prmN D K := by exact_mod_cast hi
        have := mul_le_mul_of_nonneg_right hiR hδpos.le
        simpa [prmL] using this
      have hjN : (j : ℝ) * prmδ D ≤ prmL D K := by
        have hδpos : 0 < prmδ D := by
          rw [show prmδ D = 1 / 10000 from rfl]
          norm_num
        have hjR : (j : ℝ) ≤ prmN D K := by exact_mod_cast hj
        have := mul_le_mul_of_nonneg_right hjR hδpos.le
        simpa [prmL] using this
      have hδpos : 0 < prmδ D := by
        rw [show prmδ D = 1 / 10000 from rfl]
        norm_num
      constructor
      · have : (0 : ℝ) ≤ (i : ℝ) * prmδ D := mul_nonneg (Nat.cast_nonneg _) hδpos.le
        simpa [hval] using this
      constructor
      · simpa [hval] using hiN
      constructor
      · have : (0 : ℝ) ≤ (j : ℝ) * prmδ D := mul_nonneg (Nat.cast_nonneg _) hδpos.le
        simpa [hval] using this
      · simpa [hval] using hjN
    let T := (C0.image Subtype.val) \ S
    have hTcard : T.card = n := by
      dsimp [T]
      have hScard' : S.card = n := hScard
      have hCcard : (C0.image Subtype.val).card = 2 * n := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, hnn]
      have := Finset.card_sdiff_add_card_eq_card hSsub
      omega
    have hSsep : ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → D ≤ dist p p' := by
      intro p hp p' hp' hpp'
      rcases Finset.mem_image.mp (hSsub hp) with ⟨p₀, hp₀, rfl⟩
      rcases Finset.mem_image.mp (hSsub hp') with ⟨q₀, hq₀, rfl⟩
      exact hC0sep p₀ hp₀ q₀ hq₀ (fun h => hpp' (congrArg Subtype.val h))
    have hTsep : ∀ p ∈ T, ∀ p' ∈ T, p ≠ p' → D ≤ dist p p' := by
      intro p hp p' hp' hpp'
      have hpC := Finset.mem_sdiff.mp hp |>.1
      have hp'C := Finset.mem_sdiff.mp hp' |>.1
      rcases Finset.mem_image.mp hpC with ⟨p₀, hp₀, rfl⟩
      rcases Finset.mem_image.mp hp'C with ⟨q₀, hq₀, rfl⟩
      exact hC0sep p₀ hp₀ q₀ hq₀ (fun h => hpp' (congrArg Subtype.val h))
    have hSQ : ∀ p ∈ S, 0 ≤ p 0 ∧ p 0 ≤ prmL D K ∧ 0 ≤ p 1 ∧ p 1 ≤ prmL D K :=
      fun p hp => hgridbounds p (hSsub hp)
    have hTQ : ∀ p ∈ T, 0 ≤ p 0 ∧ p 0 ≤ prmL D K ∧ 0 ≤ p 1 ∧ p 1 ≤ prmL D K :=
      fun p hp => hgridbounds p (Finset.mem_sdiff.mp hp).1
    have hScard' : prmNmin D K ≤ S.card := by omega
    have hTcard' : prmNmin D K ≤ T.card := by omega
    have hTout' : ∀ p ∈ T, r + 1 ≤ dist x p := by
      intro p hp
      exact hTout p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2
    obtain ⟨a, happrox, htapprox, hrel⟩ := relevant_of_separator hD hK x r S T hSQ hTQ hSsep hTsep hScard' hTcard' hSin hTout'
    have hhit := hC0hit ⟨a, hrel⟩
    obtain ⟨pP, hpP⟩ := hhit
    have hpPinter := Finset.mem_inter.mp hpP
    have hpPC0 := hpPinter.1
    have hpPH := hpPinter.2
    have spec := Classical.choose_spec (hexHhit ⟨a, hrel⟩)
    have hH'mem : pP.val ∈ Classical.choose (hexHhit ⟨a, hrel⟩) := by
      exact Finset.mem_subtype.mp hpPH
    have hH'bounds := spec.2.2.2.1 pP.val hH'mem
    have happroxP := happrox pP.val (hgridbounds pP.val (Finset.mem_image.mpr ⟨pP, hpPC0, rfl⟩)).1
      (hgridbounds pP.val (Finset.mem_image.mpr ⟨pP, hpPC0, rfl⟩)).2.1
      (hgridbounds pP.val (Finset.mem_image.mpr ⟨pP, hpPC0, rfl⟩)).2.2.1
      (hgridbounds pP.val (Finset.mem_image.mpr ⟨pP, hpPC0, rfl⟩)).2.2.2
    have hδsmall : prmδ D = 1 / 10000 := rfl
    have happroxP' := abs_le.mp happroxP
    have htapprox' := abs_le.mp htapprox
    have hlower : r - dist x 0 - 1 < dist x pP.val - dist x 0 := by linarith
    have hupper : dist x pP.val - dist x 0 < r - dist x 0 + 1 := by linarith
    by_cases hpS : pP.val ∈ S
    · have := hSin pP.val hpS
      linarith
    · have hpC : pP.val ∈ C0.image Subtype.val := Finset.mem_image.mpr ⟨pP, hpPC0, rfl⟩
      have := hTout pP.val hpC hpS
      linarith

theorem Task.claim_fails : ¬ Src.S_mo_155708.Claim := by
  intro hC
  obtain ⟨D, hD, hall⟩ := hC
  obtain ⟨n, hn, C, hcard, hsep, hno⟩ := exists_bad_constellation D hD
  obtain ⟨x, r, S, hr, hSsub, hScard, hSin, hTout⟩ := hall n hn C hcard hsep
  exact hno x r S hr hSsub hScard hSin hTout

namespace Src.S_mo_155708

theorem claim_of_merged
    (h : ∃ D : ℝ, 2 < D ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ x : Fin (2 * n) → OMA.S_mo_155708.Point,
        (∀ i j, i ≠ j → D ≤ dist (x i) (x j)) → OMA.S_mo_155708.CircleSeparates n x) :
    Claim := by
  obtain ⟨D, hD, hall⟩ := h
  refine ⟨D, hD, fun n hn C hcard hsep => ?_⟩
  let e : Fin (2 * n) ≃ C := (C.equivFinOfCardEq hcard).symm
  let x : Fin (2 * n) → EuclideanSpace ℝ (Fin 2) := fun i => (e i).1
  have hinj : Function.Injective x := fun i j hij => e.injective (Subtype.ext hij)
  obtain ⟨o, r, I, hr, hIcard, hin, hout⟩ :=
    hall n hn x (fun i j hij => hsep _ (e i).2 _ (e j).2 (fun h => hij (hinj h)))
  refine ⟨o, r, I.map ⟨x, hinj⟩, hr, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hp
    exact (e i).2
  · rw [Finset.card_map, hIcard]
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
    have := hin i hi
    rw [Function.Embedding.coeFn_mk, dist_comm]
    linarith
  · intro p hp hpS
    let i := e.symm ⟨p, hp⟩
    have hxi : x i = p := by simp [x, i]
    have hiI : i ∉ I := fun hiI => hpS (Finset.mem_map.mpr ⟨i, hiI, hxi⟩)
    have := hout i hiI
    rw [hxi, dist_comm] at this
    exact this

end Src.S_mo_155708

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155708.main) :=
  fun h => Task.claim_fails (Src.S_mo_155708.claim_of_merged h)
