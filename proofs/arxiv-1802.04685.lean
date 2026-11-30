import OMAStatements.S_arxiv_1802_04685
import Mathlib


/-!
# The two-dimensional Centralizer Conjecture

Source: https://arxiv.org/abs/1802.04685
Credit: @tbarton16

Let D be an integral domain of characteristic zero, and let A, B, and w
belong to D[x,y]. If the Jacobian determinant of A and B is invertible in
D[x,y] and the Jacobian determinant of A and w is zero, then w belongs to
D[A]. This means that there exists a univariate polynomial f over D whose
evaluation at A is w.

The variables x and y are indexed by 0 and 1 in Fin 2, respectively. The
Jacobian determinant of P and Q is `P_x * Q_y - P_y * Q_x`, where the
subscripts denote formal partial derivatives.
-/

namespace Src.S_arxiv_1802_04685

noncomputable def jacobianDet {D : Type*} [CommRing D]
    (P Q : MvPolynomial (Fin 2) D) : MvPolynomial (Fin 2) D :=
  MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
    MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q

def Claim : Prop := ∀ (D : Type*) [CommRing D] [IsDomain D] [CharZero D]
    (A B w : MvPolynomial (Fin 2) D),
    IsUnit (jacobianDet A B) → jacobianDet A w = 0 →
    ∃ f : Polynomial D, Polynomial.aeval A f = w 

end Src.S_arxiv_1802_04685

open MvPolynomial Polynomial
open Src.S_arxiv_1802_04685
variable {D : Type*} [CommRing D] [IsDomain D] [CharZero D]
noncomputable def evPoly (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R →ₐ[R] R[X] :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (Polynomial.X : R[X]) else 0)

lemma pderiv_comm (i j : Fin 2) (p : MvPolynomial (Fin 2) D) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  ext m
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv]
  have h : m + Finsupp.single j 1 + Finsupp.single i 1 = m + Finsupp.single i 1 + Finsupp.single j 1 := by
    rw [add_assoc, add_assoc, add_comm (Finsupp.single j 1) (Finsupp.single i 1)]
  rw [h]
  by_cases hij : i = j
  · subst j; ring
  · have hji : j ≠ i := fun h => hij h.symm
    have hi0 : (Finsupp.single j (1:ℕ) : Fin 2 →₀ ℕ) i = 0 := Finsupp.single_eq_of_ne hij
    have hj0 : (Finsupp.single i (1:ℕ) : Fin 2 →₀ ℕ) j = 0 := Finsupp.single_eq_of_ne hji
    have hii : (m + Finsupp.single j (1:ℕ) : Fin 2 →₀ ℕ) i = m i := by simp [Finsupp.add_apply, hi0]
    have hjj : (m + Finsupp.single i (1:ℕ) : Fin 2 →₀ ℕ) j = m j := by simp [Finsupp.add_apply, hj0]
    rw [hii, hjj]
    ring
lemma pderiv_aeval (i : Fin 2) (A : MvPolynomial (Fin 2) D) (P : D[X]) :
    pderiv i (Polynomial.aeval A P) = Polynomial.aeval A P.derivative * pderiv i A := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    rw [hp, hq]
    simp [add_mul]
  | monomial n a =>
    cases n with
    | zero => simp [Polynomial.aeval_monomial]
    | succ n =>
      simp only [Polynomial.aeval_monomial, derivative_monomial_succ]
      rw [pderiv_mul, pderiv_pow]
      simp [algebraMap_eq, map_mul, map_add, map_one, pderiv_C, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

lemma totalDegree_pderiv_le (i : Fin 2) (p : MvPolynomial (Fin 2) D) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  unfold totalDegree
  apply Finset.sup_le
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
  have hcoeff : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h
    exact hm (by rw [h, zero_mul])
  have hmem : m + Finsupp.single i 1 ∈ p.support := MvPolynomial.mem_support_iff.mpr hcoeff
  have hle := Finset.le_sup (α := ℕ) (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hmem
  have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) =
      m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simp [Finsupp.sum_single_index]
  omega
lemma exists_pderiv_ne_zero_and_totalDegree {A : MvPolynomial (Fin 2) D} (hA : 0 < A.totalDegree) :
    ∃ i : Fin 2, pderiv i A ≠ 0 ∧ (pderiv i A).totalDegree = A.totalDegree - 1 := by
  classical
  have hne : A.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [totalDegree, h] at hA
  unfold totalDegree at hA ⊢
  obtain ⟨m, hmmem, hmdeg⟩ := A.support.exists_mem_eq_sup hne (fun m : Fin 2 →₀ ℕ => m.sum fun _ e => e)
  have hex : ∃ i : Fin 2, m i ≠ 0 := by
    by_contra h
    push_neg at h
    have hm0 : m = 0 := Finsupp.ext fun i => h i
    rw [hm0, Finsupp.sum_zero_index] at hmdeg
    omega
  obtain ⟨i, hi⟩ := hex
  set m' := m - Finsupp.single i 1 with hm'
  have hid : m' + Finsupp.single i 1 = m := Finsupp.sub_add_single_one_cancel hi
  have hcoeff : A.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hmmem
  have hm'i : m' i = m i - 1 := by simp [hm']
  have h1 : m' i + 1 = m i := by omega
  have hcast : ((m' i : D) + 1) ≠ 0 := by
    have h2 : ((m' i + 1 : ℕ) : D) = (m' i : D) + 1 := by norm_cast
    rw [← h2, h1]
    exact Nat.cast_ne_zero.mpr hi
  have hcoeff' : (pderiv i A).coeff m' ≠ 0 := by
    rw [coeff_pderiv, hid]
    exact mul_ne_zero hcoeff hcast
  have hmem' : m' ∈ (pderiv i A).support := MvPolynomial.mem_support_iff.mpr hcoeff'
  have hle := Finset.le_sup (α := ℕ) (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hmem'
  have hsum : m.sum (fun _ e => e) = m'.sum (fun _ e => e) + 1 := by
    rw [← hid]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simp [Finsupp.sum_single_index]
  have hdeg : (pderiv i A).totalDegree = A.totalDegree - 1 := by
    unfold totalDegree
    exact le_antisymm (totalDegree_pderiv_le i A) (by omega)
  have hne' : pderiv i A ≠ 0 := by
    intro hz
    apply hcoeff'
    rw [hz]
    rfl
  exact ⟨i, hne', hdeg⟩
lemma eq_C_of_forall_pderiv_eq_zero {p : MvPolynomial (Fin 2) D} (h : ∀ i, pderiv i p = 0) :
    p = MvPolynomial.C (p.coeff 0) := by
  apply totalDegree_eq_zero_iff_eq_C.mp
  by_contra hne
  have hpos : 0 < p.totalDegree := Nat.pos_of_ne_zero hne
  obtain ⟨i, hi, -⟩ := exists_pderiv_ne_zero_and_totalDegree hpos
  exact hi (h i)

lemma exists_derivative_eq {K : Type*} [Field K] [CharZero K] (P : K[X]) :
    ∃ Q : K[X], Q.derivative = P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨qp, hqp⟩ := hp
    obtain ⟨qq, hqq⟩ := hq
    exact ⟨qp + qq, by rw [derivative_add, hqp, hqq]⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n + 1) (a / (n + 1 : K)), ?_⟩
    rw [derivative_monomial_succ]
    congr 1
    apply div_mul_cancel₀
    simpa using (Nat.cast_ne_zero (R := K)).mpr (Nat.succ_ne_zero n)
lemma centralizer_field_aux {K : Type*} [Field K] [CharZero K]
    (A B : MvPolynomial (Fin 2) K) (hJ : IsUnit (jacobianDet A B)) :
    ∀ n (w : MvPolynomial (Fin 2) K), w.totalDegree ≤ n → jacobianDet A w = 0 →
      ∃ P : K[X], Polynomial.aeval A P = w := by
  have hApos : 0 < A.totalDegree := by
    by_contra h
    have hdeg : A.totalDegree = 0 := Nat.eq_zero_of_not_pos h
    have hAC : A = MvPolynomial.C (A.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hdeg
    have hp0 : pderiv 0 A = 0 := by rw [hAC]; simp
    have hp1 : pderiv 1 A = 0 := by rw [hAC]; simp
    have hJ0 : jacobianDet A B = 0 := by
      unfold jacobianDet
      rw [hp0, hp1]
      simp
    exact hJ.ne_zero hJ0
  obtain ⟨iA, hAi, hAideg⟩ := exists_pderiv_ne_zero_and_totalDegree hApos
  obtain ⟨j', hj'⟩ := hJ.exists_right_inv
  set U := j' * pderiv 1 B with hU
  set V := - j' * pderiv 0 B with hV
  have hBez : U * pderiv 0 A + V * pderiv 1 A = 1 := by
    have : U * pderiv 0 A + V * pderiv 1 A = j' * jacobianDet A B := by
      unfold jacobianDet
      rw [hU, hV]
      ring
    rw [this, mul_comm, hj']
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hwn hw
    by_cases hC : w = MvPolynomial.C (w.coeff 0)
    · refine ⟨Polynomial.C (w.coeff 0), ?_⟩
      rw [Polynomial.aeval_C, algebraMap_eq]
      exact hC.symm
    · have hwpos : 0 < w.totalDegree := by
        by_contra h
        exact hC (totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos h))
      have hjw : pderiv 0 A * pderiv 1 w = pderiv 1 A * pderiv 0 w := by
        unfold jacobianDet at hw
        exact sub_eq_zero.mp hw
      set H := U * pderiv 0 w + V * pderiv 1 w with hH
      have hH0 : H * pderiv 0 A = pderiv 0 w := by
        calc
          H * pderiv 0 A = U * pderiv 0 A * pderiv 0 w + V * (pderiv 0 A * pderiv 1 w) := by
            rw [hH]; ring
          _ = U * pderiv 0 A * pderiv 0 w + V * (pderiv 1 A * pderiv 0 w) := by rw [hjw]
          _ = (U * pderiv 0 A + V * pderiv 1 A) * pderiv 0 w := by ring
          _ = pderiv 0 w := by rw [hBez, one_mul]
      have hjw' : pderiv 0 w * pderiv 1 A = pderiv 1 w * pderiv 0 A := by
        rw [mul_comm (pderiv 0 w), mul_comm (pderiv 1 w)]
        exact hjw.symm
      have hH1 : H * pderiv 1 A = pderiv 1 w := by
        calc
          H * pderiv 1 A = U * (pderiv 0 w * pderiv 1 A) + V * pderiv 1 A * pderiv 1 w := by
            rw [hH]; ring
          _ = U * (pderiv 1 w * pderiv 0 A) + V * pderiv 1 A * pderiv 1 w := by rw [hjw']
          _ = (U * pderiv 0 A + V * pderiv 1 A) * pderiv 1 w := by ring
          _ = pderiv 1 w := by rw [hBez, one_mul]
      have hHAi : H * pderiv iA A = pderiv iA w := by
        fin_cases iA
        · simpa using hH0
        · simpa using hH1
      have hJH : jacobianDet A H = 0 := by
        have h1 := congrArg (pderiv 1) hH0
        rw [pderiv_mul] at h1
        have h2 := congrArg (pderiv 0) hH1
        rw [pderiv_mul] at h2
        have hcA : pderiv 1 (pderiv 0 A) = pderiv 0 (pderiv 1 A) := pderiv_comm 1 0 A
        have hcw : pderiv 1 (pderiv 0 w) = pderiv 0 (pderiv 1 w) := pderiv_comm 1 0 w
        rw [hcA, hcw] at h1
        have h3 : pderiv 1 H * pderiv 0 A = pderiv 0 H * pderiv 1 A := by
          have h4 := h1.trans h2.symm
          exact add_right_cancel h4
        unfold jacobianDet
        rw [sub_eq_zero]
        rw [mul_comm (pderiv 0 A) (pderiv 1 H), mul_comm (pderiv 1 A) (pderiv 0 H)]
        exact h3
      have hHne : H ≠ 0 := by
        intro hZ
        apply hC
        apply eq_C_of_forall_pderiv_eq_zero
        refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
        · rw [← hH0, hZ, zero_mul]
        · rw [← hH1, hZ, zero_mul]
      have hdegH : H.totalDegree + (A.totalDegree - 1) ≤ w.totalDegree - 1 := by
        have hmul := totalDegree_mul_of_isDomain hHne hAi
        rw [hHAi, hAideg] at hmul
        have hwpd := totalDegree_pderiv_le iA w
        omega
      have hHlt : H.totalDegree < w.totalDegree := by
        have := Nat.sub_lt hwpos hApos
        omega
      obtain ⟨P, hP⟩ := ih H.totalDegree (lt_of_lt_of_le hHlt hwn) H le_rfl hJH
      obtain ⟨Q, hQ⟩ := exists_derivative_eq P
      have hHall : ∀ i, H * pderiv i A = pderiv i w := Fin.forall_fin_two.mpr ⟨hH0, hH1⟩
      have hdiff : ∀ i, pderiv i (w - Polynomial.aeval A Q) = 0 := by
        intro i
        rw [map_sub, pderiv_aeval, hQ, hP, hHall i]
        exact sub_self _
      have hwc := eq_C_of_forall_pderiv_eq_zero hdiff
      set c := (w - Polynomial.aeval A Q).coeff 0 with hc
      have hw_eq : w = Polynomial.aeval A Q + MvPolynomial.C c := by
        rw [← hwc]
        exact (add_sub_cancel _ _).symm
      refine ⟨Q + Polynomial.C c, ?_⟩
      rw [map_add, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, ← hw_eq]
lemma centralizer_field {K : Type*} [Field K] [CharZero K]
    (A B w : MvPolynomial (Fin 2) K) (hJ : IsUnit (jacobianDet A B)) (hw : jacobianDet A w = 0) :
    ∃ P : K[X], Polynomial.aeval A P = w :=
  centralizer_field_aux A B hJ w.totalDegree w le_rfl hw

lemma ev_coeff (p : MvPolynomial (Fin 2) D) (n : ℕ) :
    (evPoly D p).coeff n =
      p.coeff (Finsupp.single 0 n) := by
  classical
  unfold evPoly
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp [hp, hq, Polynomial.coeff_add, MvPolynomial.coeff_add]
  | monomial d c =>
    by_cases hd1 : d 1 = 0
    · have hd : d = Finsupp.single 0 (d 0) := by
        ext i
        fin_cases i
        · simp
        · simpa using hd1
      rw [hd]
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_single_index (by simp)]
      have hcond : (Finsupp.single (0 : Fin 2) (d 0) = Finsupp.single (0 : Fin 2) n) ↔ n = d 0 := by
        rw [Finsupp.single_eq_single_iff]
        constructor
        · rintro (⟨-, h⟩ | ⟨h1, h2⟩)
          · exact h.symm
          · exact h2.trans h1.symm
        · intro h
          exact Or.inl ⟨rfl, h.symm⟩
      simp only [if_true, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
      by_cases h1 : n = d 0
      · simp [h1, hcond]
      · simp [h1, hcond]
    · have h1mem : 1 ∈ d.support := Finsupp.mem_support_iff.mpr hd1
      have hprod : (d.prod fun i k => (if i = 0 then (Polynomial.X : D[X]) else 0) ^ k) = 0 := by
        unfold Finsupp.prod
        apply Finset.prod_eq_zero h1mem
        simp [hd1]
      rw [MvPolynomial.aeval_monomial, hprod, mul_zero, Polynomial.coeff_zero]
      have hne : d ≠ Finsupp.single 0 n := by
        intro h
        apply hd1
        rw [h]
        simp
      simp [MvPolynomial.coeff_monomial, hne]

variable {L : Type*} [CommRing L] [IsDomain L]
lemma coeff_trailing_aeval {A : L[X]} (h0 : A.coeff 0 = 0) {a : L} (ha : A.coeff 1 = a)
    (P : L[X]) (hP : P ≠ 0) :
    P.coeff P.natTrailingDegree * a ^ P.natTrailingDegree =
      (Polynomial.aeval A P).coeff P.natTrailingDegree := by
  classical
  set k := P.natTrailingDegree with hk
  obtain ⟨A₁, hA₁⟩ := X_dvd_iff.mpr h0
  have hA0 : A = Polynomial.X * A₁ := hA₁
  have hcoeff : A₁.coeff 0 = a := by
    have h1 := coeff_X_mul A₁ 0
    rw [← hA0] at h1
    rw [← ha]
    simpa using h1.symm
  have hkdvd : Polynomial.X ^ k ∣ P := by
    apply X_pow_dvd_iff.mpr
    intro d hd
    exact coeff_eq_zero_of_lt_natTrailingDegree hd
  obtain ⟨Q, hQ⟩ := hkdvd
  have hAk : A ^ k = Polynomial.X ^ k * A₁ ^ k := by
    rw [hA0]; exact mul_pow Polynomial.X A₁ k
  have hae : Polynomial.aeval A P = Polynomial.X ^ k * (A₁ ^ k * Polynomial.aeval A Q) := by
    rw [hQ, map_mul, map_pow, Polynomial.aeval_X, hAk]
    ring
  have hcoeff0 : (Polynomial.aeval A Q).coeff 0 = Q.coeff 0 := by
    rw [coeff_zero_eq_aeval_zero, coeff_zero_eq_aeval_zero Q]
    have h1 := aeval_algHom_apply (Polynomial.aeval (0 : L)) A Q
    rw [← coeff_zero_eq_aeval_zero A, h0] at h1
    exact h1.symm
  have hcoeffQ : Q.coeff 0 = P.coeff k := by
    have h1 := coeff_X_pow_mul Q k 0
    rw [← hQ] at h1
    simpa using h1.symm
  have hpow : (A₁ ^ k).coeff 0 = a ^ k := by
    rw [coeff_zero_eq_aeval_zero, map_pow, ← coeff_zero_eq_aeval_zero A₁, hcoeff]
  calc
    P.coeff k * a ^ k = (A₁ ^ k).coeff 0 * (Polynomial.aeval A Q).coeff 0 := by
      rw [hpow, hcoeff0, hcoeffQ]
      ring
    _ = (A₁ ^ k * Polynomial.aeval A Q).coeff 0 := (mul_coeff_zero _ _).symm
    _ = (Polynomial.X ^ k * (A₁ ^ k * Polynomial.aeval A Q)).coeff (0 + k) := (coeff_X_pow_mul _ k 0).symm
    _ = (Polynomial.aeval A P).coeff k := by rw [← hae]; simp

lemma support_sub_trailing {R : Type*} [CommRing R] (P : R[X]) (hP : P ≠ 0) :
    (P - Polynomial.C (P.coeff P.natTrailingDegree) * Polynomial.X ^ P.natTrailingDegree).support.card < P.support.card := by
  classical
  set k := P.natTrailingDegree
  have hk : P.coeff k ≠ 0 := (coeff_natTrailingDegree_ne_zero).2 hP
  have hkmem : k ∈ P.support := by
    rw [Polynomial.mem_support_iff]; exact hk
  have hsub : (P - Polynomial.C (P.coeff k) * Polynomial.X ^ k).support ⊆ P.support.erase k := by
    intro j hj
    rw [Polynomial.mem_support_iff] at hj
    by_cases hjk : j = k
    · subst j
      simp [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow] at hj
    · rw [Finset.mem_erase]
      refine ⟨hjk, Polynomial.mem_support_iff.mpr ?_⟩
      simpa [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, hjk] using hj
  have hcardle : (P - Polynomial.C (P.coeff k) * Polynomial.X ^ k).support.card ≤ (P.support.erase k).card :=
    Finset.card_le_card hsub
  have herase : (P.support.erase k).card = P.support.card - 1 := Finset.card_erase_of_mem hkmem
  have hpos : 0 < P.support.card := Finset.card_pos.mpr ⟨k, hkmem⟩
  rw [herase] at hcardle
  exact lt_of_le_of_lt hcardle (Nat.sub_lt hpos zero_lt_one)

lemma weak_descent_gen {D : Type*} [CommRing D] {L : Type*} [CommRing L] [IsDomain L]
    (φ : D →+* L) {A : D[X]} (h0 : A.coeff 0 = 0) {a : D} (ha : A.coeff 1 = a) :
    ∀ n (P : L[X]) (r : ℕ), P.support.card ≤ n →
      (∃ W : D[X], W.map φ = (Polynomial.C (φ a)) ^ r * Polynomial.aeval (A.map φ) P) →
      ∃ N ≥ r, ∃ Q : D[X], Q.map φ = (Polynomial.C (φ a)) ^ N * P := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P r hcard hP
    by_cases hP0 : P = 0
    · exact ⟨r, le_refl r, 0, by simp [hP0]⟩
    · classical
      set k := P.natTrailingDegree with hk
      have hkcoeff : P.coeff k ≠ 0 := (coeff_natTrailingDegree_ne_zero).2 hP0
      set P₁ := P - Polynomial.C (P.coeff k) * Polynomial.X ^ k with hP₁def
      have hcard₁ : P₁.support.card < P.support.card := by
        simpa [hP₁def, hk] using support_sub_trailing P hP0
      have hcard₁n : P₁.support.card < n := lt_of_lt_of_le hcard₁ hcard
      obtain ⟨W, hW⟩ := hP
      have h0L : (A.map φ).coeff 0 = 0 := by rw [Polynomial.coeff_map]; exact congrArg φ h0 |>.trans (map_zero φ)
      have haL : (A.map φ).coeff 1 = φ a := by rw [Polynomial.coeff_map]; exact congrArg φ ha
      have hcoeff := congrArg (fun p : L[X] => p.coeff k) hW
      rw [Polynomial.coeff_map, ← Polynomial.C_pow, Polynomial.coeff_C_mul, ← coeff_trailing_aeval h0L haL P hP0] at hcoeff
      -- hcoeff : φ (W.coeff k) = (φ a)^r * (P.coeff k * (φ a)^k)
      have hd : φ (W.coeff k) = φ (a ^ (r + k)) * P.coeff k := by
        rw [hcoeff, map_pow]
        ring
      have hP₁ : ∃ W₁ : D[X], W₁.map φ = (Polynomial.C (φ a)) ^ (r + k) * Polynomial.aeval (A.map φ) P₁ := by
        refine ⟨Polynomial.C (a ^ k) * W - Polynomial.C (W.coeff k) * A ^ k, ?_⟩
        rw [hP₁def]
        simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
          aeval_sub, aeval_mul, Polynomial.aeval_X, map_pow]
        rw [hW, hd]
        simp only [Polynomial.C_pow, Polynomial.C_mul, Polynomial.aeval_C, Polynomial.algebraMap_eq, map_mul]
        simp only [map_pow, Polynomial.C_pow]
        ring
      obtain ⟨N, hN, Q₁, hQ₁⟩ := ih P₁.support.card hcard₁n P₁ (r + k) le_rfl hP₁
      refine ⟨N, le_trans (Nat.le_add_right r k) hN, Q₁ + Polynomial.C (a ^ (N - (r + k)) * W.coeff k) * Polynomial.X ^ k, ?_⟩
      have hNs : r + k + (N - (r + k)) = N := Nat.add_sub_cancel' hN
      have hcoeffN : φ (a ^ (N - (r + k)) * W.coeff k) = (φ a) ^ N * P.coeff k := by
        calc
          φ (a ^ (N - (r + k)) * W.coeff k) = (φ a) ^ (N - (r + k)) * ((φ a) ^ (r + k) * P.coeff k) := by
            rw [map_mul, map_pow, hd, map_pow]
          _ = (φ a) ^ ((N - (r + k)) + (r + k)) * P.coeff k := by rw [← mul_assoc, ← pow_add]
          _ = (φ a) ^ N * P.coeff k := by rw [Nat.sub_add_cancel hN]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X]
      rw [hQ₁, hcoeffN, hP₁def]
      simp only [Polynomial.C_pow, Polynomial.C_mul]
      ring

lemma MvPolynomial.constantCoeff_pderiv (p : MvPolynomial (Fin 2) D) (i : Fin 2) :
    MvPolynomial.constantCoeff (pderiv i p) = p.coeff (Finsupp.single i 1) := by
  rw [MvPolynomial.constantCoeff_eq, coeff_pderiv]
  simp

lemma MvPolynomial.constantCoeff_jacobianDet (A B : MvPolynomial (Fin 2) D) :
    MvPolynomial.constantCoeff (jacobianDet A B) =
      A.coeff (Finsupp.single 0 1) * B.coeff (Finsupp.single 1 1) -
        A.coeff (Finsupp.single 1 1) * B.coeff (Finsupp.single 0 1) := by
  unfold jacobianDet
  simp only [map_sub, map_mul, MvPolynomial.constantCoeff_pderiv]

lemma isCoprime_linear_of_isUnit_jacobian {A B : MvPolynomial (Fin 2) D}
    (hJ : IsUnit (jacobianDet A B)) :
    IsCoprime (A.coeff (Finsupp.single 0 1)) (A.coeff (Finsupp.single 1 1)) := by
  have hunit : IsUnit (MvPolynomial.constantCoeff (jacobianDet A B)) := hJ.map MvPolynomial.constantCoeff
  rw [MvPolynomial.constantCoeff_jacobianDet] at hunit
  obtain ⟨v, hv⟩ := hunit.exists_right_inv
  refine ⟨B.coeff (Finsupp.single 1 1) * v, - B.coeff (Finsupp.single 0 1) * v, ?_⟩
  have hrw : B.coeff (Finsupp.single 1 1) * v * A.coeff (Finsupp.single 0 1) +
      - B.coeff (Finsupp.single 0 1) * v * A.coeff (Finsupp.single 1 1) =
      v * (A.coeff (Finsupp.single 0 1) * B.coeff (Finsupp.single 1 1) -
        A.coeff (Finsupp.single 1 1) * B.coeff (Finsupp.single 0 1)) := by
    ring
  rw [hrw, mul_comm v, hv]

lemma ev_map {K : Type*} [CommRing K] (φ : D →+* K) (p : MvPolynomial (Fin 2) D) :
    (evPoly D p).map φ = evPoly K (p.map φ) := by
  unfold evPoly
  rw [← Polynomial.coe_mapRingHom φ]
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.aeval_eq_eval₂Hom,
    MvPolynomial.map_eval₂Hom, MvPolynomial.eval₂Hom_map_hom]
  have hHom : (mapRingHom φ).comp (algebraMap D D[X]) = (algebraMap K K[X]).comp φ := by
    ext c
    simp [Polynomial.algebraMap_eq]
  have hX : (fun i : Fin 2 => mapRingHom φ (if i = 0 then (Polynomial.X : D[X]) else 0)) =
      (fun i : Fin 2 => if i = 0 then (Polynomial.X : K[X]) else 0) := by
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  rw [hHom, hX]

lemma weak_descent_eval {K : Type*} [CommRing K] [IsDomain K] (φ : D →+* K)
    (A w : MvPolynomial (Fin 2) D) (P : K[X])
    (h : Polynomial.aeval (A.map φ) P = w.map φ)
    (h0 : MvPolynomial.constantCoeff A = 0) (a : D)
    (ha : A.coeff (Finsupp.single 0 1) = a) :
    ∃ N : ℕ, ∃ Q : D[X], Q.map φ = (Polynomial.C (φ a)) ^ N * P := by
  have hA0 : (evPoly D A).coeff 0 = 0 := by
    rw [ev_coeff]
    simp [Finsupp.single_zero, ← MvPolynomial.constantCoeff_eq, h0]
  have hA1 : (evPoly D A).coeff 1 = a := by
    rw [ev_coeff, ha]
  have hmap : (evPoly D A).map φ = evPoly K (A.map φ) := ev_map φ A
  have hP : Polynomial.aeval ((evPoly D A).map φ) P = (evPoly D w).map φ := by
    rw [hmap]
    have h1 := Polynomial.aeval_algHom_apply (evPoly K) (A.map φ) P
    rw [h1, h]
    exact (ev_map φ w).symm
  obtain ⟨N, -, Q, hQ⟩ := weak_descent_gen φ hA0 hA1 (P.support.card) P 0 le_rfl
    ⟨evPoly D w, by rw [pow_zero, one_mul]; exact hP.symm⟩
  exact ⟨N, Q, hQ⟩

lemma exists_aeval_eq_of_isUnit_jacobian {A B w : MvPolynomial (Fin 2) D}
    (hJ : IsUnit (jacobianDet A B)) (hw : jacobianDet A w = 0) :
    ∃ f : D[X], Polynomial.aeval A f = w := by
  let K := FractionRing D
  let φ : D →+* K := algebraMap D K
  have hφinj : Function.Injective φ := IsFractionRing.injective D K
  have hmapJ : (jacobianDet A B).map φ = jacobianDet (A.map φ) (B.map φ) := by
    unfold jacobianDet
    simp [pderiv_map]
  have hmapw : (jacobianDet A w).map φ = jacobianDet (A.map φ) (w.map φ) := by
    unfold jacobianDet
    simp [pderiv_map]
  have hJK : IsUnit (jacobianDet (A.map φ) (B.map φ)) := by
    rw [← hmapJ]
    exact hJ.map (MvPolynomial.map φ)
  have hwK : jacobianDet (A.map φ) (w.map φ) = 0 := by
    rw [← hmapw, hw, map_zero]
  obtain ⟨P, hP⟩ := centralizer_field (A.map φ) (B.map φ) (w.map φ) hJK hwK
  set c := MvPolynomial.constantCoeff A with hc
  set A' := A - MvPolynomial.C c with hA'
  set P' := P.comp (Polynomial.X + Polynomial.C (φ c)) with hP'def
  have hA'map : A'.map φ + MvPolynomial.C (φ c) = A.map φ := by
    simp [hA', map_sub, sub_add_cancel]
  have hP' : Polynomial.aeval (A'.map φ) P' = w.map φ := by
    rw [hP'def, Polynomial.aeval_comp]
    have h1 : Polynomial.aeval (A'.map φ) (Polynomial.X + Polynomial.C (φ c)) = A.map φ := by
      rw [map_add, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
      exact hA'map
    rw [h1, hP]
  have h0' : MvPolynomial.constantCoeff A' = 0 := by
    simp [hA', hc]
  have ha' : A'.coeff (Finsupp.single 0 1) = A.coeff (Finsupp.single 0 1) := by
    have hsne : Finsupp.single (0 : Fin 2) 1 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    rw [hA', MvPolynomial.coeff_sub, MvPolynomial.coeff_C_of_ne_zero hsne, sub_zero]
  obtain ⟨N, Qa, hQa⟩ := weak_descent_eval φ A' w P' hP' h0' _ ha'
  set s := Equiv.swap (0 : Fin 2) 1 with hs
  set A'' := MvPolynomial.renameEquiv D s A' with hA''
  set w'' := MvPolynomial.renameEquiv D s w with hw''
  have hP'' : Polynomial.aeval (A''.map φ) P' = w''.map φ := by
    have hmap'' : A''.map φ = MvPolynomial.rename s (A'.map φ) := by
      simp [hA'', map_rename]
    rw [hmap'']
    have h1 : Polynomial.aeval (MvPolynomial.rename s (A'.map φ)) P' =
        MvPolynomial.rename s (Polynomial.aeval (A'.map φ) P') :=
      Polynomial.aeval_algHom_apply (MvPolynomial.renameEquiv K s).toAlgHom (A'.map φ) P'
    rw [h1, hP']
    exact (map_rename φ s w).symm
  have h0'' : MvPolynomial.constantCoeff A'' = 0 := by
    simp [hA'', MvPolynomial.renameEquiv_apply, h0']
  have hb'' : A''.coeff (Finsupp.single 0 1) = A.coeff (Finsupp.single 1 1) := by
    have hcoeff := coeff_rename_mapDomain s (Equiv.injective s) A' (Finsupp.single 1 1)
    rw [Finsupp.mapDomain_single] at hcoeff
    have hs1 : s 1 = 0 := by simp [hs]
    rw [hs1] at hcoeff
    have h1 : A'.coeff (Finsupp.single 1 1) = A.coeff (Finsupp.single 1 1) := by
      have hsne : Finsupp.single (1 : Fin 2) 1 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      rw [hA', MvPolynomial.coeff_sub, MvPolynomial.coeff_C_of_ne_zero hsne, sub_zero]
    simp only [hA'', MvPolynomial.renameEquiv_apply]
    rw [hcoeff, h1]
  obtain ⟨M, Qb, hQb⟩ := weak_descent_eval φ A'' w'' P' hP'' h0'' _ hb''
  have hcop : IsCoprime (A.coeff (Finsupp.single 0 1)) (A.coeff (Finsupp.single 1 1)) :=
    isCoprime_linear_of_isUnit_jacobian hJ
  obtain ⟨u, v, huv⟩ := (hcop.pow (m := N) (n := M))
  set R := Polynomial.C u * Qa + Polynomial.C v * Qb with hRdef
  have huvK : φ u * (φ (A.coeff (Finsupp.single 0 1))) ^ N +
      φ v * (φ (A.coeff (Finsupp.single 1 1))) ^ M = 1 := by
    have h := congrArg φ huv
    simpa [map_add, map_mul, map_pow] using h
  have hRP' : R.map φ = P' := by
    rw [hRdef, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hQa,
      Polynomial.map_mul, Polynomial.map_C, hQb]
    calc
      Polynomial.C (φ u) * ((Polynomial.C (φ (A.coeff (Finsupp.single 0 1)))) ^ N * P') +
          Polynomial.C (φ v) * ((Polynomial.C (φ (A.coeff (Finsupp.single 1 1)))) ^ M * P') =
          (Polynomial.C (φ u) * (Polynomial.C (φ (A.coeff (Finsupp.single 0 1)))) ^ N +
            Polynomial.C (φ v) * (Polynomial.C (φ (A.coeff (Finsupp.single 1 1)))) ^ M) * P' := by
            ring
      _ = Polynomial.C (φ u * (φ (A.coeff (Finsupp.single 0 1))) ^ N +
            φ v * (φ (A.coeff (Finsupp.single 1 1))) ^ M) * P' := by
            simp [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow]
      _ = P' := by rw [huvK, Polynomial.C_1, one_mul]
  have hcomp : (algebraMap K (MvPolynomial (Fin 2) K)).comp φ =
      (MvPolynomial.map φ).comp (algebraMap D (MvPolynomial (Fin 2) D)) := by
    ext c
    simp [MvPolynomial.algebraMap_eq]
  have hmapR := Polynomial.map_aeval_eq_aeval_map (ψ := MvPolynomial.map φ) hcomp R A'
  rw [hRP', hP'] at hmapR
  have hinj : Function.Injective (MvPolynomial.map φ) := MvPolynomial.map_injective (σ := Fin 2) (f := φ) hφinj
  have hR : Polynomial.aeval A' R = w := hinj hmapR
  refine ⟨R.comp (Polynomial.X - Polynomial.C c), ?_⟩
  rw [Polynomial.aeval_comp]
  have h1 : Polynomial.aeval A (Polynomial.X - Polynomial.C c) = A' := by
    simp [hA', Polynomial.aeval_sub, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  rw [h1, hR]

theorem Task.claim_holds : Src.S_arxiv_1802_04685.Claim := by
  intro D _ _ _ A B w hJ hw
  exact exists_aeval_eq_of_isUnit_jacobian hJ hw

theorem Src.S_arxiv_1802_04685.jac_eq_jacobianDet {R : Type*} [CommRing R] (P Q : MvPolynomial (Fin 2) R) :
    OMA.S_arxiv_1802_04685.jac P Q = Src.S_arxiv_1802_04685.jacobianDet P Q := rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_04685.main := by
  intro D _ _ _ A B w hJ hw _
  obtain ⟨d, hd, hJd⟩ := hJ
  rw [Src.S_arxiv_1802_04685.jac_eq_jacobianDet] at hJd hw
  have hJ' : IsUnit (Src.S_arxiv_1802_04685.jacobianDet A B) := by
    rw [hJd]
    exact hd.map MvPolynomial.C
  obtain ⟨f, hf⟩ := Task.claim_holds D A B w hJ' hw
  exact ⟨f, hf.symm⟩
