import OMAStatements.S_mo_299949

open Matrix Polynomial
open scoped BigOperators

namespace OMA.S_mo_299949

theorem power_prod {r : ℕ} (a b : Fin r → ℂ)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ r → ∑ j, a j ^ k = ∑ j, b j ^ k) :
    ∏ j, (X - C (a j)) = ∏ j, (X - C (b j)) := by
  classical
  let E (c : Fin r → ℂ) (k : ℕ) := MvPolynomial.eval c (MvPolynomial.esymm (Fin r) ℂ k)
  have hn (c : Fin r → ℂ) (k : ℕ) :
      (k : ℂ) * E c k = (-1) ^ (k + 1) *
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun p => p.1 < k),
          (-1) ^ p.1 * E c p.1 * ∑ j, c j ^ p.2 := by
    simpa only [E, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
      MvPolynomial.psum, MvPolynomial.eval_X] using
      congrArg (MvPolynomial.eval c) (MvPolynomial.mul_esymm_eq_sum (Fin r) ℂ k)
  have he : ∀ k ≤ r, E a k = E b k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases h0 : k = 0
      · subst k
        simp [E]
      · apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr h0 : (k : ℂ) ≠ 0)
        rw [hn a, hn b]
        congr 1
        apply Finset.sum_congr rfl
        intro p hp
        have hlt := (Finset.mem_filter.mp hp).2
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
        rw [ih p.1 hlt (by omega), h p.2 (by omega) (by omega)]
  have hex (c : Fin r → ℂ) : (∏ j, (X - C (c j))) =
      ∑ k ∈ Finset.range (r + 1), (-1) ^ k * X ^ (r-k) * C (E c k) := by
    rw [Finset.prod_sub, Finset.sum_powerset]
    simp only [Finset.card_univ, Fintype.card_fin]
    apply Finset.sum_congr rfl
    intro k hk
    have hE : E c k = ∑ t ∈ Finset.powersetCard k Finset.univ, ∏ j ∈ t, c j := by
      simp only [E, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]
    rw [hE, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_powersetCard.mp ht
    simp only [Finset.prod_const, Finset.card_sdiff_of_subset ht'.1, Finset.card_univ,
      Fintype.card_fin, ht'.2, map_prod]
  rw [hex a, hex b]
  exact Finset.sum_congr rfl fun k hk => by rw [he k (by have := Finset.mem_range.mp hk; omega)]

theorem power_test {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) (hH : H.IsHermitian) (a : Fin r → ℂ) :
    H.charpoly = ∏ j, (X - C (a j)) ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ r → (H ^ k).trace = ∑ j, a j ^ k := by
  classical
  let b : Fin r → ℂ := fun j => (hH.eigenvalues j : ℂ)
  have hcp : H.charpoly = ∏ j, (X - C (b j)) := hH.charpoly_eq
  have htrace (k : ℕ) : (H ^ k).trace = ∑ j, b j ^ k := by
    have hdiag : H = Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary (Matrix.diagonal b) := hH.spectral_theorem
    rw [hdiag, ← map_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp [Matrix.diagonal_pow, Matrix.trace]
  constructor
  · intro hp k _ _
    rw [htrace]
    have roots (c : Fin r → ℂ) : (∏ j, (X - C (c j))).roots = Finset.univ.val.map c := by
      rw [Polynomial.roots_prod]
      · simp
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    rw [hcp] at hp
    have hr := congrArg Polynomial.roots hp
    rw [roots, roots] at hr
    change (Finset.univ.val.map (fun j : Fin r => b j ^ k)).sum = (Finset.univ.val.map (fun j : Fin r => a j ^ k)).sum
    simpa only [Multiset.map_map, Function.comp_def] using congrArg (fun s : Multiset ℂ => (s.map (fun x => x ^ k)).sum) hr
  · intro h
    rw [hcp]
    apply power_prod
    intro k h1 h2
    rw [← htrace, h k h1 h2]

theorem basis_matrix {n r : ℕ} (S : Submodule ℂ (Fin n → ℂ)) (hs : Module.finrank ℂ S = r) :
    ∃ Q : Matrix (Fin n) (Fin r) ℂ, Q.conjTranspose * Q = 1 ∧ LinearMap.range (Matrix.toLin' Q) = S := by
  classical
  let e : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] (Fin n → ℂ) := WithLp.linearEquiv 2 ℂ _
  let T := S.comap e.toLinearMap
  have hfin : Module.finrank ℂ T = r :=
    (Submodule.comap_equiv_self_of_inj_of_le e.injective (by rw [LinearMap.range_eq_top.mpr e.surjective]; exact le_top) : T ≃ₗ[ℂ] S).finrank_eq.trans hs
  let b := (stdOrthonormalBasis ℂ T).reindex (finCongr hfin)
  let Q : Matrix (Fin n) (Fin r) ℂ := Matrix.of fun i j => e (b j : EuclideanSpace ℂ (Fin n)) i
  refine ⟨Q, ?_, ?_⟩
  · ext i j
    have hij := (orthonormal_iff_ite.mp b.orthonormal) i j
    change inner ℂ (b i : EuclideanSpace ℂ (Fin n)) (b j : EuclideanSpace ℂ (Fin n)) = _ at hij
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hij
    simpa [Q, e, Matrix.mul_apply, dotProduct, Matrix.one_apply] using hij
  · rw [Matrix.range_toLin']
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact (b j).property
    · intro x hx
      let y : T := ⟨e.symm x, by simpa [T] using hx⟩
      have hy := b.toBasis.sum_repr y
      have h := congrArg (fun z : T => e (z : EuclideanSpace ℂ (Fin n))) hy
      change (e.toLinearMap.comp T.subtype) _ = _ at h
      rw [map_sum] at h
      simp only [map_smul] at h
      rw [← show e (y : EuclideanSpace ℂ (Fin n)) = x from e.apply_symm_apply x, ← h]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem compress {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ) (hq : Q.conjTranspose * Q = 1)
    (A : Matrix (Fin n) (Fin n) ℂ) (ha : A.IsHermitian)
    (hr : LinearMap.range (Matrix.toLin' A) = LinearMap.range (Matrix.toLin' Q)) :
    Q * (Q.conjTranspose * A * Q) * Q.conjTranspose = A := by
  have h : Q * Q.conjTranspose * A = A := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    have hx : Matrix.toLin' A x ∈ LinearMap.range (Matrix.toLin' Q) := by
      rw [← hr]
      exact LinearMap.mem_range_self _ _
    obtain ⟨y, hy⟩ := hx
    rw [Matrix.toLin'_mul_apply, ← hy, ← Matrix.toLin'_mul_apply, Matrix.mul_assoc, hq, Matrix.mul_one]
  have h' := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ha.eq] at h'
  calc
    _ = (Q * Q.conjTranspose * A) * Q * Q.conjTranspose := by simp only [Matrix.mul_assoc]
    _ = A := by rw [h, Matrix.mul_assoc, h']

theorem inflate_poly {n r : ℕ} (hnr : r ≤ n) (Q : Matrix (Fin n) (Fin r) ℂ)
    (hq : Q.conjTranspose * Q = 1) (H : Matrix (Fin r) (Fin r) ℂ) :
    (Q * H * Q.conjTranspose).charpoly = X ^ (n-r) * H.charpoly := by
  rw [Matrix.charpoly_mul_comm_of_le (Q * H) Q.conjTranspose (by simpa using hnr),
    ← Matrix.mul_assoc, hq, Matrix.one_mul]
  simp

theorem inflate_range {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ)
    (hq : Q.conjTranspose * Q = 1) (H : Matrix (Fin r) (Fin r) ℂ)
    (a : Fin r → ℂ) (ha : ∀ j, a j ≠ 0)
    (hp : H.charpoly = ∏ j, (X - C (a j))) :
    LinearMap.range (Matrix.toLin' (Q * H * Q.conjTranspose)) = LinearMap.range (Matrix.toLin' Q) := by
  have h0 : H.charpoly.eval 0 ≠ 0 := by
    rw [hp, Polynomial.eval_prod]
    simp [Finset.prod_ne_zero_iff, ha]
  have hdet : H.det ≠ 0 := by
    intro hz
    apply h0
    rw [Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg, hz, mul_zero]
  have hh : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    exact ⟨Matrix.toLin' (H * Q.conjTranspose) y, by rw [Matrix.mul_assoc, ← Matrix.toLin'_mul_apply]⟩
  · rintro x ⟨y, rfl⟩
    refine ⟨Matrix.toLin' (Q * H⁻¹) y, ?_⟩
    rw [← Matrix.toLin'_mul_apply]
    have he : (Q * H * Q.conjTranspose) * (Q * H⁻¹) = Q := by
      calc
        _ = Q * H * (Q.conjTranspose * Q) * H⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Q := by rw [hq, Matrix.mul_one, Matrix.mul_assoc, hh, Matrix.mul_one]
    rw [he]

end OMA.S_mo_299949

open OMA.S_mo_299949

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_299949.main := by
  intro n r hnr a ha S hs
  obtain ⟨Q, hQ, hr⟩ := basis_matrix S hs
  refine ⟨Q, hQ, hr, ?_⟩
  intro d
  let c : Fin r → ℂ := fun j => (a j : ℂ)
  constructor
  · rintro ⟨A, hA, hd, hp, hR⟩
    let H := Q.conjTranspose * A * Q
    have hc : Q * H * Q.conjTranspose = A := compress Q hQ A hA (hR.trans hr.symm)
    have hH : H.IsHermitian := by
      show H.conjTranspose = H
      simp [H, Matrix.conjTranspose_mul, hA.eq, Matrix.mul_assoc]
    refine ⟨H, hH, by rw [hc, hd], ?_⟩
    have hh := inflate_poly hnr Q hQ H
    rw [hc, hp] at hh
    have hh' := mul_left_cancel₀ (pow_ne_zero (n-r) (X_ne_zero : (X : Polynomial ℂ) ≠ 0)) hh.symm
    exact (power_test H hH c).mp hh'
  · rintro ⟨H, hH, hd, ht⟩
    have hp : H.charpoly = ∏ j, (X - C (c j)) := (power_test H hH c).mpr ht
    refine ⟨Q * H * Q.conjTranspose, ?_, hd, ?_, ?_⟩
    · show (Q * H * Q.conjTranspose).conjTranspose = _
      simp [Matrix.conjTranspose_mul, hH.eq, Matrix.mul_assoc]
    · rw [inflate_poly hnr Q hQ H, hp]
    · rw [← hr]
      exact inflate_range Q hQ H c (fun j => Complex.ofReal_ne_zero.mpr (ha j)) hp