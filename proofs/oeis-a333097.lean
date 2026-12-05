import OMAStatements.S_oeis_a333097

open scoped BigOperators
open Finset
namespace OMA

section
open Polynomial

noncomputable abbrev phi : Polynomial ℤ := X^2 + X + 1
noncomputable abbrev psi : Polynomial ℤ := 1-X^2

lemma degPhi : phi.natDegree = 2 := by
  unfold phi
  compute_degree <;> norm_num

lemma degPsi : psi.natDegree ≤ 2 := by
  unfold psi
  compute_degree

lemma powDeg {f : Polynomial ℤ} {n : ℕ} (hf : f.natDegree ≤ n) (h : ℕ) : (f^h).natDegree ≤ n*h := by
  simpa [Nat.mul_comm] using (natDegree_pow_le (p:=f) (n:=h)).trans (Nat.mul_le_mul_left h hf)

lemma reflectPow {f : Polynomial ℤ} {n : ℕ} (hf : f.natDegree ≤ n) (h : ℕ) :
    reflect (n*h) (f^h) = (reflect n f)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.mul_succ, pow_succ, reflect_mul (f^h) f (powDeg hf h) hf, ih, pow_succ]

lemma reflectPhi : reflect 2 phi = phi := by
  have h : reflect 2 (X : Polynomial ℤ) = X := by
    conv_lhs => rw [← pow_one (X : Polynomial ℤ), reflect_monomial, revAt_le (by omega)]
    norm_num
  simp [phi, h, revAt_le]
  ring

lemma reflectPsi : reflect 2 psi = -psi := by
  simp [psi, revAt_le]

lemma oddRoot {S : Type} [CommRing S] (z : S) (hz : z^2+z+1=0) {p : ℕ}
    (hodd : Odd p) (hp3 : p % 3 = 1 ∨ p % 3 = 2) : (1+z)^p=1+z^p := by
  have hz3 : z^3 = 1 := by linear_combination (z-1)*hz
  have hz' : 1 + z = (-1)*z^2 := by linear_combination hz
  have hzpow : z^p = z^(p%3) := by
    conv_lhs => rw [← Nat.mod_add_div p 3, pow_add, pow_mul, hz3, one_pow, mul_one]
  rw [hz', mul_pow, hodd.neg_one_pow, show (z^2)^p = (z^p)^2 by rw [← pow_mul, ← pow_mul, mul_comm 2 p], hzpow]
  rcases hp3 with h|h
  · rw [h, pow_one]
    linear_combination -hz
  · rw [h]
    have h4 : (z^2)^2 = z := by rw [← pow_mul, show 2*2=3+1 by decide, pow_add, hz3, one_mul, pow_one]
    rw [h4]
    linear_combination -hz

lemma primeNotThree (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : ¬3 ∣ p := fun hh => by
  rcases hp.eq_one_or_self_of_dvd 3 hh with h|h <;> omega

lemma carry_aux (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ R T : Polynomial ℤ, (1 + X)^p = 1 + X^p + C (p : ℤ) * R ∧ R = phi*T ∧
      R.natDegree ≤ p ∧ reflect p R = R ∧ R.coeff 0 = 0 := by
  let D : Polynomial ℤ := (1+X)^p - (1+X^p)
  let f := Ideal.Quotient.mk (Ideal.span ({phi} : Set (Polynomial ℤ)))
  let z := f X
  have hz : z^2 + z + 1 = 0 := by
    have hh : f phi = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    simpa [phi, z] using hh
  have hp3 : p % 3 = 1 ∨ p % 3 = 2 := by have := primeNotThree p hp h5; omega
  have hdiv : phi ∣ D := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f D = 0
    simp only [D,map_sub,map_pow,map_add,map_one, ← show z = f X from rfl]
    rw [oddRoot z hz (hp.odd_of_ne_two (by omega)) hp3, sub_self]
  obtain ⟨U,hU⟩ := hdiv
  letI : Fact p.Prime := ⟨hp⟩
  let g := Int.castRingHom (ZMod p)
  have hzero : D.map g = 0 := by simp [D, add_pow_char]
  have hUzero : U.map g = 0 := by
    rw [hU, Polynomial.map_mul] at hzero
    refine (mul_eq_zero.mp hzero).resolve_left ?_
    have ee : (phi.map g).coeff 2 = 1 := by
      rw [coeff_map]
      norm_num [phi, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
    exact fun h => by simpa [h] using ee
  obtain ⟨T,hT⟩ : C (p : ℤ) ∣ U := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have hh := congrArg (fun f : Polynomial (ZMod p) => f.coeff i) hUzero
    rw [coeff_map, coeff_zero] at hh
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (U.coeff i) p).mp hh
  let R := phi*T
  have hR : D = C (p : ℤ)*R := by rw [hU,hT]; dsimp [R]; ring
  have hDdeg : D.natDegree ≤ p := by
    dsimp [D]
    apply (max_self p ▸ (natDegree_sub_le_of_le (m:=p) (n:=p) (R:=ℤ))) <;> compute_degree
  have hpC : C (p : ℤ) ≠ (0 : Polynomial ℤ) := by simp [hp.ne_zero]
  have hRdeg : R.natDegree ≤ p := by
    by_cases h : R = 0
    · simp [h]
    rw [hR, natDegree_mul hpC h, natDegree_C, zero_add] at hDdeg
    exact hDdeg
  have h1 : reflect 1 (1+X : Polynomial ℤ) = 1+X := by simp [add_comm]
  have h2 : reflect p (1+X^p : Polynomial ℤ) = 1+X^p := by simp [add_comm]
  refine ⟨R,T,sub_eq_iff_eq_add'.mp hR,rfl,hRdeg,?_,?_⟩
  · apply mul_left_cancel₀ hpC
    rw [← reflect_C_mul, ← hR]
    simpa only [D,reflect_sub,h2,sub_left_inj, h1, one_mul] using
      (show reflect (1*p) ((1+X : Polynomial ℤ)^p) = (reflect 1 (1+X))^p from reflectPow (by compute_degree) p)
  · have e : D.coeff 0 = (C (p : ℤ) * R).coeff 0 := congrArg (fun f : Polynomial ℤ => f.coeff 0) hR
    rw [coeff_C_mul] at e
    have e0 : D.coeff 0 = 0 := by
      rw [← constantCoeff_apply D]
      simp only [D, map_sub, map_pow, map_add, map_one, constantCoeff_apply, coeff_X_zero,
        add_zero, one_pow, zero_pow hp.ne_zero, sub_self]
    rw [e0, eq_comm, mul_eq_zero] at e
    exact e.resolve_left (by exact_mod_cast hp.ne_zero)

lemma antiPolynomial (p : ℕ) (hp : 0 < p) (R T : Polynomial ℤ) (hR : R = phi*T)
    (hd : R.natDegree ≤ p) (hr : reflect p R = R) (h0 : R.coeff 0 = 0)
    (h : ℕ) (hh : 0 < h) :
    ∃ D : Polynomial ℤ, phi*D=psi*R^h ∧
      (∀ i ≤ h, D.coeff ((h-i)*p) = -D.coeff (i*p)) ∧
      (∀ i, i ∉ Ioo 0 h → D.coeff (i*p) = 0) := by
  let D := psi*T*R^(h-1)
  have H : phi*D=psi*R^h := by
    dsimp [D]
    rw [show phi*(psi*T*R^(h-1)) = psi*((phi*T)*R^(h-1)) by ring, ← hR, ← pow_succ', show h-1+1=h by omega]
  have hne : phi ≠ 0 := by intro h; simpa [h] using degPhi
  have hdR : (R^h).natDegree ≤ p*h := powDeg hd h
  have hdD : D.natDegree ≤ p*h := by
    by_cases hz : D = 0
    · simp [hz]
    have hle := natDegree_mul_le (p := psi) (q := R^h)
    rw [← H, natDegree_mul hne hz, degPhi] at hle
    have := degPsi
    omega
  have Href : reflect (p*h) D = -D := by
    apply mul_left_cancel₀ hne
    rw [← reflectPhi, ← reflect_mul phi D degPhi.le hdD, H,
      reflect_mul psi (R^h) degPsi hdR, reflectPsi, reflectPow hd, hr,
      neg_mul, ← H, mul_neg, reflectPhi]
  have hd0 : D.coeff 0 = 0 := by
    have he : (phi*D).coeff 0 = (psi*R^h).coeff 0 := congrArg (fun f : Polynomial ℤ => f.coeff 0) H
    have he0 : (psi*R^h).coeff 0 = 0 := by
      rw [← constantCoeff_apply, map_mul, map_pow, constantCoeff_apply R, h0, zero_pow hh.ne', mul_zero]
    rw [mul_coeff_zero, he0] at he
    simpa [phi, Polynomial.coeff_X_pow] using he
  have ha : ∀ i ≤ h, D.coeff ((h-i)*p) = -D.coeff (i*p) := by
    intro i hi
    have he : (reflect (p*h) D).coeff (i*p) = (-D).coeff (i*p) := congrArg (fun f : Polynomial ℤ => f.coeff (i*p)) Href
    have hi' : i*p ≤ p*h := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right p hi
    rw [coeff_reflect, revAt_le hi', coeff_neg, Nat.mul_comm p h, ← Nat.mul_sub_right_distrib] at he
    exact he
  refine ⟨D,H,ha,?_⟩
  intro i hi
  rw [mem_Ioo] at hi
  rcases Nat.lt_trichotomy i h with hl|he|hg
  · have : i = 0 := by omega
    simpa [this] using hd0
  · simpa [he,hd0] using ha 0 (Nat.zero_le h)
  · apply coeff_eq_zero_of_natDegree_lt
    exact hdD.trans_lt (by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hg hp)

end

lemma choose_square (M L h i : ℕ) (hi : i ≤ h) (hh : h ≤ M + L) :
    h.factorial * ((M + L).choose h * (M + L - h).choose (M-i) * (if i ≤ M then 1 else 0)) =
      (M + L).choose M * M.descFactorial i * L.descFactorial (h-i) := by
  by_cases hm : i ≤ M
  · simp only [if_pos hm, mul_one]
    by_cases hl : h-i ≤ L
    · have hmi : M-i ≤ M+L-h := by omega
      have e1 := Nat.choose_mul_factorial_mul_factorial hh
      have e2 := Nat.choose_mul_factorial_mul_factorial hmi
      have e3 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right M L)
      have e4 := Nat.factorial_mul_descFactorial hm
      have e5 := Nat.factorial_mul_descFactorial hl
      rw [show M+L-M=L by omega] at e3
      rw [show M+L-h-(M-i)=L-(h-i) by omega] at e2
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos (M-i)) (Nat.factorial_pos (L-(h-i))))
      calc
        _ = (M+L).choose h * h.factorial * (M+L-h).factorial := by rw [← e2]; ring
        _ = (M+L).factorial := e1
        _ = (M+L).choose M * M.factorial * L.factorial := e3.symm
        _ = _ := by rw [← e4, ← e5]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : M+L-h < M-i), Nat.descFactorial_of_lt (by omega : L < h-i)]
      simp
  · rw [if_neg hm, mul_zero, mul_zero, Nat.descFactorial_of_lt (by omega : M < i), mul_zero, zero_mul]

lemma factorial_cancel (p h k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hh : 3 ≤ h) (x : ℤ)
    (hx : (p : ℤ) ^ (3*k) ∣ (h.factorial : ℤ) * x) :
    (p : ℤ) ^ (3*k+3) ∣ (p : ℤ)^h * x := by
  letI : Fact p.Prime := ⟨hp⟩
  have hd : padicValNat p h.factorial + 3 ≤ h := by
    have e := sub_one_mul_padicValNat_factorial (p := p) h
    have g : 4 * padicValNat p h.factorial ≤ h := (Nat.mul_le_mul_right _ (by omega : 4 ≤ p - 1)).trans (e.le.trans (Nat.sub_le ..))
    omega
  have hpc : ((p : ℤ)^ (3*k+3)) ∣ (p : ℤ) ^ (h - padicValNat p h.factorial) * ((h.factorial : ℤ) * x) := by
    obtain ⟨b,hb⟩ := hx
    rw [hb, ← mul_assoc, ← pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have hf : h.factorial = p ^ padicValNat p h.factorial * h.factorial.divMaxPow p := (Nat.pow_padicValNat_mul_divMaxPow _ _).symm
  have hcast : (h.factorial : ℤ) = (p : ℤ)^padicValNat p h.factorial * (h.factorial.divMaxPow p : ℤ) := by exact_mod_cast hf
  rw [hcast, ← mul_assoc, ← mul_assoc, ← pow_add, show h - padicValNat p h.factorial + padicValNat p h.factorial = h by omega,
    mul_right_comm] at hpc
  refine IsCoprime.dvd_of_dvd_mul_right ?_ hpc
  apply IsCoprime.pow_left
  apply Int.isCoprime_iff_nat_coprime.mpr
  simp only [Int.natAbs_natCast]
  apply hp.coprime_iff_not_dvd.mpr
  intro hdvd
  have hhf : p ^ (padicValNat p h.factorial + 1) ∣ h.factorial := by
    conv_rhs => rw [hf]
    rw [pow_succ]
    exact Nat.mul_dvd_mul_left _ hdvd
  have := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (Nat.factorial_ne_zero h)).mp hhf
  omega

def fallTail (x : ℤ) (i : ℕ) : ℤ := ∏ j ∈ range (i-1), (x - ((j+1 : ℕ) : ℤ))

lemma castDesc (M i : ℕ) : (M.descFactorial i : ℤ) = ∏ j ∈ range i, ((M : ℤ) - j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.descFactorial_succ, prod_range_succ, Nat.cast_mul, ← ih, mul_comm]
    by_cases h : i ≤ M
    · rw [Nat.cast_sub h]
    · rw [Nat.descFactorial_of_lt (by omega : M < i)]
      simp

lemma castDescPos (M i : ℕ) (hi : 0 < i) : (M.descFactorial i : ℤ) = M * fallTail M i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [castDesc, prod_range_succ']
  simp [fallTail, mul_comm]

lemma antiSum (h : ℕ) (D : ℕ → ℤ) (hD : ∀ i ≤ h, D (h-i) = -D i) (x : ℤ) :
    ∑ i ∈ Ioo 0 h, D i * fallTail x i * fallTail x (h-i) = 0 := by
  let f := fun i => D i * fallTail x i * fallTail x (h-i)
  change ∑ i ∈ Ioo 0 h, f i = 0
  have H : ∑ i ∈ Ioo 0 h, f i = ∑ i ∈ Ioo 0 h, -f i := by
    apply Finset.sum_bij (fun i _ => h-i)
    · intro i hi
      rw [mem_Ioo] at *
      omega
    · intro i hi j hj hij
      rw [mem_Ioo] at hi hj
      omega
    · intro i hi
      rw [mem_Ioo] at hi
      exact ⟨h-i,mem_Ioo.mpr (by omega),by omega⟩
    · intro i hi
      rw [mem_Ioo] at hi
      dsimp [f]
      rw [hD i (by omega), show h-(h-i)=i by omega]
      ring
  rw [sum_neg_distrib] at H
  omega

lemma fall_dvd (w : ℕ) (M L h : ℕ) (D : ℕ → ℤ)
    (hD : ∀ i ≤ h, D (h-i) = -D i) (hm : w ∣ M) (hl : w ∣ L) :
    (w : ℤ)^3 ∣ ∑ i ∈ Ioo 0 h, D i * (M.descFactorial i : ℤ) * (L.descFactorial (h-i) : ℤ) := by
  have hd : (w : ℤ) ∣ ∑ i ∈ Ioo 0 h, D i * fallTail M i * fallTail L (h-i) := by
    let f := Int.castRingHom (ZMod w)
    have he : f (M : ℤ) = f (L : ℤ) := by
      rw [show f (M : ℤ) = 0 by exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hm),
        show f (L : ℤ) = 0 by exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hl)]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change f _ = 0
    rw [← map_zero f, ← antiSum h D hD M]
    simp only [map_sum, map_mul, fallTail, map_prod, map_sub, he]
  have H : (∑ i ∈ Ioo 0 h, D i * (M.descFactorial i : ℤ) * (L.descFactorial (h-i) : ℤ)) =
      (M : ℤ) * L * ∑ i ∈ Ioo 0 h, D i * fallTail M i * fallTail L (h-i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mem_Ioo] at hi
    rw [castDescPos M i hi.1, castDescPos L (h-i) (by omega)]
    ring
  rw [H, pow_succ, pow_two]
  exact mul_dvd_mul (mul_dvd_mul (by exact_mod_cast hm) (by exact_mod_cast hl)) hd

lemma chunk (p M L h k : ℕ) (D : ℕ → ℤ) (hp : p.Prime) (h5 : 5 ≤ p)
    (hm : p^k ∣ M) (hl : p^k ∣ L) (hh : 3 ≤ h) (hle : h ≤ M+L)
    (ha : ∀ i ≤ h, D (h-i) = -D i) (hs : ∀ i, i ∉ Ioo 0 h → D i = 0) :
    (p : ℤ)^(3*k+3) ∣ (p : ℤ)^h * ((M+L).choose h * ∑ i ∈ range (M+1), D i * ((M+L-h).choose (M-i) : ℤ)) := by
  classical
  apply factorial_cancel p h k hp h5 hh
  let f := fun i => D i * ((M+L-h).choose (M-i) : ℤ) * (if i ≤ M then 1 else 0)
  have e : ∑ i ∈ range (M+1), D i * ((M+L-h).choose (M-i) : ℤ) = ∑ i ∈ Ioo 0 h, f i := by
    calc
      _ = ∑ i ∈ range (M+1), f i := by
        apply sum_congr rfl
        intro i hi
        simp [f, show i ≤ M by simpa using hi]
      _ = ∑ i ∈ range (M+1) ∪ Ioo 0 h, f i := by
        apply sum_subset (subset_union_left)
        intro i _ hi
        simp [f, show ¬i ≤ M by simpa using hi]
      _ = _ := by
        symm
        apply sum_subset (subset_union_right)
        intro i _ hi
        simp [f, hs i hi]
  rw [e, ← mul_assoc, mul_sum]
  have e2 : (∑ i ∈ Ioo 0 h, ((h.factorial : ℤ) * (M+L).choose h) * f i) =
      ((M+L).choose M : ℤ) * ∑ i ∈ Ioo 0 h, D i * (M.descFactorial i : ℤ) * (L.descFactorial (h-i) : ℤ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mem_Ioo] at hi
    have H := congrArg (fun x : ℕ => (x : ℤ)) (choose_square M L h i (by omega) hle)
    by_cases hm : i ≤ M
    · simp only [if_pos hm, mul_one, Nat.cast_mul] at H
      dsimp [f]
      rw [if_pos hm, mul_one]
      linear_combination D i * H
    · rw [Nat.descFactorial_of_lt (by omega : M < i)]
      simp [f, hm]
  rw [e2]
  apply dvd_mul_of_dvd_right _ _
  simpa [Nat.cast_pow, pow_mul, Nat.mul_comm] using fall_dvd (p^k) M L h D ha hm hl

open PowerSeries

noncomputable abbrev B : PowerSeries ℤ := 1+X
noncomputable abbrev J : PowerSeries ℤ := B.invOfUnit 1
noncomputable abbrev G : PowerSeries ℤ := PowerSeries.mk fun _ => 1
noncomputable abbrev W : PowerSeries ℤ := (1-X)*J
noncomputable abbrev Y : PowerSeries ℤ := X*J^2
noncomputable abbrev Cat : PowerSeries ℤ := map (Nat.castRingHom ℤ) catalanSeries
noncomputable def Q : PowerSeries ℤ := PowerSeries.mk fun i => if i = 0 then 1 else if 3 ∣ i then 2 else -1

lemma Qmul : (X^2+X+1) * Q = 1-X^2 := by
  ext i
  rw [add_mul, add_mul, one_mul, map_add, map_add, map_sub, coeff_X_pow, coeff_X_pow_mul']
  rcases i with _|_|_|i
  · norm_num [Q, coeff_one]
  · norm_num [Q, coeff_one]
  · norm_num [Q, coeff_one]
  · rw [coeff_succ_X_mul]
    simp only [if_pos (by omega : 2 ≤ i+1+1+1), show i+1+1+1-2=i+1 by omega,
      Q, coeff_mk, Nat.succ_ne_zero, if_false, coeff_one]
    norm_num
    split_ifs <;> omega

lemma Qscale (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (i : ℕ) : coeff (i*p) Q = coeff i Q := by
  simp [Q, hp.ne_zero, Nat.prime_three.dvd_mul, primeNotThree p hp h5]

lemma BJ : B*J = 1 := mul_invOfUnit _ _ (by simp)
lemma Ysub : HasSubst Y := HasSubst.of_constantCoeff_zero' (by simp)
noncomputable def S : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ := substAlgHom Ysub

@[simp] lemma SX : S X = Y := substAlgHom_X Ysub

lemma coeff_comp (n : ℕ) (F K : PowerSeries ℤ) :
    coeff n (K * S F) = ∑ i ∈ range (n+1), coeff i F * coeff n (K * Y^i) := by
  let H := PowerSeries.mk fun i => coeff (i+(n+1)) F
  have hH : F = X^(n+1)*H + (↑(trunc (n+1) F) : PowerSeries ℤ) := eq_X_pow_mul_shift_add_trunc (n+1) F
  conv_lhs => rw [hH]
  rw [map_add S, map_mul S, map_pow S, SX, mul_add, map_add]
  have hz : coeff n (K * (Y^(n+1)*S H)) = 0 := by
    dsimp only [Y]
    rw [mul_pow, show K * (X^(n+1)*(J^2)^(n+1)*S H) = X^(n+1)*(K*(J^2)^(n+1)*S H) by ring,
      coeff_X_pow_mul', if_neg (by omega)]
  rw [hz, zero_add, trunc_apply, Nat.Ico_zero_eq_range, S, substAlgHom_coe]
  simp only [map_sum, Polynomial.aeval_monomial]
  rw [mul_sum, map_sum]
  apply sum_congr rfl
  intro i hi
  change coeff n (K * (algebraMap ℤ (PowerSeries ℤ) (coeff i F) * Y^i)) = _
  rw [PowerSeries.algebraMap_apply, show algebraMap ℤ ℤ (coeff i F) = coeff i F by simp,
    show K * (C (coeff i F) * Y^i) = C (coeff i F) * (K*Y^i) by ring, coeff_C_mul]

lemma bincoeff (n i : ℕ) : coeff i (B^n) = n.choose i := by
  have H := Polynomial.coeff_one_add_X_pow ℤ n i
  rw [← Polynomial.coeff_coe] at H
  simpa only [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X] using H

lemma weight_term (n i : ℕ) (hi : i ≤ n) :
    coeff n ((W*B^(2*n))*Y^i) = if i = n then 1 else 0 := by
  have hpow : J^(2*i)*B^(2*i) = 1 := by rw [← mul_pow, mul_comm J, BJ, one_pow]
  have hfact : W*B^(2*n)*Y^i = X^i*(W*B^(2*(n-i))) := by
    rw [mul_pow, ← pow_mul, show 2*n=2*i+2*(n-i) by omega, pow_add]
    calc
      _ = X^i*(W*B^(2*(n-i))*(J^(2*i)*B^(2*i))) := by ring
      _ = _ := by rw [hpow, mul_one]
  rw [hfact, coeff_X_pow_mul', if_pos hi]
  by_cases hn : i = n
  · subst i
    simp
  · rw [if_neg hn]
    obtain ⟨d,hd⟩ : ∃ d, n-i=d+1 := ⟨n-i-1,by omega⟩
    rw [hd, show 2*(d+1)=1+(2*d+1) by omega, pow_add, pow_one, ← mul_assoc]
    have hw : W*B=1-X := by rw [mul_assoc, mul_comm J, BJ, mul_one]
    rw [hw, sub_mul, one_mul, map_sub, coeff_succ_X_mul, bincoeff, bincoeff,
      ← Nat.choose_symm (n:=2*d+1) (k:=d) (by omega), show 2*d+1-d=d+1 by omega, sub_self]

lemma residue (n : ℕ) (F : PowerSeries ℤ) : coeff n ((W*B^(2*n))*S F) = coeff n F := by
  rw [coeff_comp, sum_eq_single n]
  · simp [weight_term n n (le_refl n)]
  · intro i hi hin
    rw [weight_term n i (by simpa using hi), if_neg hin, mul_zero]
  · simp

lemma Cat_eq : Cat = 1 + X * Cat^2 := by
  have h := congrArg (map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
  simpa [Cat, add_comm, mul_comm] using h.symm

lemma S_Cat : S Cat = B := by
  let F := S Cat
  have hf : F = 1+Y*F^2 := by
    have h := congrArg S Cat_eq
    simpa only [map_add, map_one, map_mul, map_pow, SX] using h
  have hb : B = 1+Y*B^2 := by
    have h2 : J^2*B^2=1 := by rw [← mul_pow, mul_comm J, BJ, one_pow]
    rw [mul_assoc, h2, mul_one]
  have hh : (1-Y*(F+B))*(F-B)=0 := by linear_combination (hf-hb)
  have hne : 1-Y*(F+B) ≠ 0 := by
    intro h
    have he := congrArg (constantCoeff (R:=ℤ)) h
    simp at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hne)

lemma geom_inv : (1-X)*G = 1 := by
  ext i
  rw [sub_mul, one_mul, map_sub]
  cases i <;> simp [coeff_one]

lemma reduce (m n : ℕ) : coeff n (Cat^(m*n)*G) = coeff n (Q*B^((m+2)*n)) := by
  have hgeom : (1-Y)*S G=1 := by
    simpa only [map_mul, map_sub, map_one, SX] using congrArg S geom_inv
  have hYS : (1-Y)*B^2 = X^2+X+1 := by
    have h2 : J^2*B^2=1 := by rw [← mul_pow, mul_comm J, BJ, one_pow]
    rw [sub_mul, one_mul, mul_assoc, h2, mul_one]
    ring
  have hW : W * B^2 = 1-X^2 := by
    rw [pow_two, ← mul_assoc, mul_assoc (1-X), mul_comm J, BJ, mul_one]
    ring
  have hQ' : W * S G = Q := by
    have hn : (X^2+X+1 : PowerSeries ℤ) ≠ 0 := by
      intro h
      have hh := congrArg (constantCoeff (R:=ℤ)) h
      simp at hh
    apply mul_left_cancel₀ hn
    rw [Qmul, ← hYS]
    calc
      _ = ((1-Y)*S G)*(W*B^2) := by ring
      _ = _ := by rw [hgeom, one_mul, hW]
  have he := residue n (Cat^(m*n)*G)
  rw [map_mul S, map_pow S, S_Cat] at he
  rw [show (W*B^(2*n))*(B^(m*n)*S G) = (W*S G)*B^((m+2)*n) by rw [Nat.add_mul, pow_add]; ring, hQ'] at he
  exact he.symm

lemma product_scale (F G : PowerSeries ℤ) (p M : ℕ) (hp : p ≠ 0) :
    coeff (M*p) (F * PowerSeries.expand p hp G) =
      ∑ i ∈ range (M+1), coeff (i*p) F * coeff (M-i) G := by
  classical
  rw [mul_comm F, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (PowerSeries.expand p hp G) * coeff j F)]
  simp only [PowerSeries.coeff_expand, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  trans ∑ i ∈ range (M+1), coeff ((M-i)*p) F * coeff i G
  · apply Finset.sum_bij (fun i _ => i/p)
    · intro i hi
      rw [mem_filter,mem_range] at hi
      have e := Nat.div_mul_cancel hi.2
      apply mem_range.mpr
      by_contra! hl
      have ht := Nat.mul_le_mul_right p hl
      have hp' : 0 < p := Nat.pos_of_ne_zero hp
      rw [Nat.add_mul, one_mul, e] at ht
      omega
    · intro i hi j hj hij
      rw [mem_filter] at hi hj
      calc i = i/p*p := (Nat.div_mul_cancel hi.2).symm
        _ = j := by rw [hij, Nat.div_mul_cancel hj.2]
    · intro i hi
      refine ⟨i*p,?_,by simp [hp]⟩
      rw [mem_range] at hi
      simp only [mem_filter, mem_range, dvd_mul_left, and_true]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (by omega))
    · intro i hi
      rw [mem_filter,mem_range] at hi
      have hh : M*p-i = (M-i/p)*p := by rw [Nat.mul_sub_right_distrib, Nat.div_mul_cancel hi.2]
      rw [hh, mul_comm]
  · rw [← sum_range_reflect]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    simp [show M-(M-i)=i by omega]

lemma poscore (p M L k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hm : p^k ∣ M) (hl : p^k ∣ L) :
    Int.ModEq ((p : ℤ)^(3*k+3)) (coeff (M*p) (Q*B^((M+L)*p))) (coeff M (Q*B^(M+L))) := by
  obtain ⟨Rp,T,hRp,hRT,hd,hr,h0⟩ := carry_aux p hp h5
  let R : PowerSeries ℤ := Rp
  have hR : B^p = (1+X^p) + C (p : ℤ)*R := by
    simpa only [R, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_mul, Polynomial.coe_C]
      using congrArg (fun f : Polynomial ℤ => (f : PowerSeries ℤ)) hRp
  have hhyp (h : ℕ) (hh : 0 < h) : ∃ D : PowerSeries ℤ, Q*R^h=D ∧
      (∀ i ≤ h, coeff ((h-i)*p) D = -coeff (i*p) D) ∧
      (∀ i, i ∉ Ioo 0 h → coeff (i*p) D = 0) := by
    obtain ⟨D,hD,haD,h0D⟩ := antiPolynomial p hp.pos Rp T hRT hd hr h0 h hh
    refine ⟨D,?_,by simpa using haD,by simpa using h0D⟩
    have H : (X^2+X+1)*(↑D : PowerSeries ℤ) = (1-X^2)*R^h := by
      simpa [phi,psi,R] using congrArg (fun f : Polynomial ℤ => (f : PowerSeries ℤ)) hD
    have Hne : (X^2+X+1 : PowerSeries ℤ) ≠ 0 := by
      intro h
      have he := congrArg (constantCoeff (R:=ℤ)) h
      simp at he
    apply mul_left_cancel₀ Hne
    rw [← mul_assoc, Qmul, H]
  have hb : ∀ d : ℕ, (1+X^p : PowerSeries ℤ)^d = PowerSeries.expand p hp.ne_zero (B^d) := by
    intro d
    simp [B, PowerSeries.expand_X]
  have ha : coeff (M*p) (Q*(1+X^p)^(M+L)) = coeff M (Q*B^(M+L)) := by
    rw [hb, product_scale]
    have hs := product_scale Q (B^(M+L)) 1 M (by decide)
    simpa [Qscale p hp h5] using hs.symm
  apply Int.modEq_iff_dvd.mpr
  rw [← ha, Nat.mul_comm (M+L) p, pow_mul, hR, add_comm (1+X^p : PowerSeries ℤ) (C (p : ℤ)*R),
    add_pow (C (p : ℤ)*R) (1+X^p), sum_range_succ', mul_add, map_add, mul_sum, map_sum]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
  rw [show ∀ x y : ℤ, x-(y+x)= -y by intros; ring]
  apply dvd_neg.mpr
  apply dvd_sum
  intro j hj
  rw [mem_range] at hj
  let h := j+1
  have hpos : 0 < h := by omega
  have hle : h ≤ M+L := by dsimp [h]; omega
  obtain ⟨D,hD,haD,h0D⟩ := hhyp h hpos
  change (p : ℤ)^(3*k+3) ∣ coeff (M*p) (Q*((C (p : ℤ)*R)^h*(1+X^p)^(M+L-h)*((M+L).choose h : PowerSeries ℤ)))
  rw [mul_pow, ← map_pow (PowerSeries.C : ℤ →+* PowerSeries ℤ),
    show Q*(C ((p : ℤ)^h)*R^h*(1+X^p)^(M+L-h)*((M+L).choose h : PowerSeries ℤ)) =
      C ((p : ℤ)^h) * ((Q*R^h)*(1+X^p)^(M+L-h) * ((M+L).choose h : PowerSeries ℤ)) by ring,
    coeff_C_mul, ← map_natCast (PowerSeries.C : ℤ →+* PowerSeries ℤ), coeff_mul_C, hD, hb, product_scale]
  simp only [bincoeff, mul_comm (∑ i ∈ range (M+1), _)]
  by_cases hh : 3 ≤ h
  · exact chunk p M L h k (fun i => coeff (i*p) D) hp h5 hm hl hh hle haD h0D
  · have hz : ∀ i, coeff (i*p) D = 0 := by
      intro i
      by_cases hi : i ∈ Ioo 0 h
      · rw [mem_Ioo] at hi
        have H := haD i (by omega)
        rw [show h-i=i by omega] at H
        omega
      · exact h0D i hi
    simp [hz]

open S_oeis_a333097

lemma cat_bridge (r j : ℕ) (hr : 0 < r) :
    catalanPow r j = (↑(coeff j (Cat^r) : ℤ) : ℚ) := by
  have he := residue j (Cat^r)
  rw [map_pow S, S_Cat, mul_assoc, ← pow_add] at he
  have H : W * B^(2*j+r) = (1-X)*B^(r+2*j-1) := by
    rw [show 2*j+r=1+(r+2*j-1) by omega, pow_add, pow_one, ← mul_assoc]
    rw [mul_assoc (1-X), mul_comm J, BJ, mul_one]
  rw [H, sub_mul, one_mul, map_sub] at he
  unfold catalanPow
  rw [← he, Int.cast_sub, bincoeff, Int.cast_natCast]
  cases j with
  | zero =>
    have hn : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
    simp [div_self hn]
  | succ j =>
    rw [coeff_succ_X_mul, bincoeff, Int.cast_natCast]
    let N := r + 2 * (j+1) - 1
    change (r : ℚ) * (N.choose (j+1) : ℚ) / ((r : ℚ) + ((j+1 : ℕ) : ℚ)) = _
    have hN : ((N-j : ℕ) : ℚ) = (r : ℚ) + ((j+1 : ℕ) : ℚ) := by
      rw [show N-j=r+(j+1) by dsimp [N]; omega, Nat.cast_add]
    have hh := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq N j)
    simp only [Nat.cast_mul] at hh
    rw [hN] at hh
    apply (div_eq_iff (by positivity)).2
    change (r : ℚ) * (N.choose (j+1) : ℚ) = ((N.choose (j+1) : ℚ) - (N.choose j : ℚ)) * _
    linear_combination -hh

lemma a_bridge (n : ℕ) (hn : 0 < n) : a n = (↑(coeff n (Q*B^(7*n)) : ℤ) : ℚ) := by
  rw [← reduce 5 n]
  rw [a, if_neg hn.ne', coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (Cat^(5*n)) * coeff j G), Int.cast_sum]
  apply sum_congr rfl
  intro j hj
  simp [cat_bridge (5*n) j (by omega)]

end OMA

open OMA.S_oeis_a333097

theorem OMA.solution : type_of% @OMA.S_oeis_a333097.main := by
  intro p n k hp h5 hn hk
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_sub_one, pow_succ, ← mul_assoc, show 3*(r+1)=3*r+3 by omega]
  let M := n*p^r
  change ∃ z : ℤ, a (M*p) - a M = (p : ℚ)^(3*r+3) * (z : ℚ)
  have hM : 0 < M := by dsimp [M]; exact Nat.mul_pos hn (pow_pos hp.pos _)
  rw [a_bridge _ (Nat.mul_pos hM hp.pos), a_bridge _ hM, ← mul_assoc]
  have hA : 7*M = M+6*M := by ring
  rw [hA]
  have hm : p^r ∣ M := dvd_mul_left _ _
  have hh := Int.modEq_iff_dvd.mp (poscore p M (6*M) r hp h5 hm (dvd_mul_of_dvd_right hm _))
  obtain ⟨z,hz⟩ := dvd_neg.mpr hh
  refine ⟨z,?_⟩
  rw [neg_sub] at hz
  exact_mod_cast hz
