import OMAStatements.S_oeis_a346119
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution

open Function Finset PowerSeries

namespace OMA.A346119

abbrev Grid := ℤ → ℤ → ℤ
abbrev End := Module.End ℤ Grid

def T : End where
  toFun g i j := i * g (i-1) j + j * g i (j-1) + j * g i j - 2*j * g (i+1) (j-1) +
    (1-4*j) * g (i+1) j + (1-2*j) * g (i+1) (j+1)
  map_add' g h := by ext i j; simp only [Pi.add_apply]; ring
  map_smul' c g := by ext i j; simp only [Pi.smul_apply, RingHom.id_apply, zsmul_eq_mul]; ring

def base : Grid := fun i j => if i = 0 ∧ j = 0 then 1 else 0
def delta (u v : ℤ) : Grid := fun i j => base (u-i) (v-j)
def seq (n : ℕ) : ℤ := (T^n) base 0 0
def A : End := T^6 - 1
def df (r j : ℕ) : ℤ := (A^j) ((T^r) base) 0 0

def kern : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ
  | 0, _, _, a, b => base a b
  | n+1, i, j, a, b =>
    if a.natAbs > n+1 ∨ b.natAbs > n+1 then 0 else
    i * kern n (i-1) j (a+1) b + j * kern n i (j-1) a (b+1) + j * kern n i j a b -
    2*j * kern n (i+1) (j-1) (a-1) (b+1) +
    (1-4*j) * kern n (i+1) j (a-1) b + (1-2*j) * kern n (i+1) (j+1) (a-1) (b-1)

def ak (i j a b : ℤ) : ℤ := kern 6 i j a b - base a b
def loss (a b : ℤ) : ℕ := if a+b ≤ -4 then 2 else if a+b ≤ 0 then 1 else 0

lemma T_apply (g : Grid) (i j : ℤ) : T g i j =
    i * g (i-1) j + j * g i (j-1) + j * g i j - 2*j * g (i+1) (j-1) +
    (1-4*j) * g (i+1) j + (1-2*j) * g (i+1) (j+1) := rfl

lemma locality (n : ℕ) (g h : Grid) (i j : ℤ)
    (he : ∀ u v : ℤ, (u-i).natAbs ≤ n → (v-j).natAbs ≤ n → i+j ≤ u+v+n → g u v = h u v) :
    (T^n) g i j = (T^n) h i j := by
  induction n generalizing i j with
  | zero => simpa using he i j (by simp) (by simp) (by simp)
  | succ n ih =>
    have hh (p q : ℤ) (hp : (p-i).natAbs ≤ 1) (hq : (q-j).natAbs ≤ 1) (hpq : i+j ≤ p+q+1) :
        (T^n) g p q = (T^n) h p q := by
      apply ih
      intro u v hu hv huv
      exact he u v (by omega) (by omega) (by omega)
    simp only [pow_succ', Module.End.mul_apply, T_apply]
    rw [hh (i-1) j, hh i (j-1), hh i j, hh (i+1) (j-1), hh (i+1) j, hh (i+1) (j+1)] <;> omega

lemma kern_apply (n : ℕ) (i j u v : ℤ) :
    kern n i j (u-i) (v-j) = (T^n) (delta u v) i j := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    rw [kern]
    split_ifs with h
    · trans (T^(n+1)) 0 i j
      · simp
      · apply locality
        intro p q hp hq _
        simp only [Pi.zero_apply, delta, base]
        split_ifs <;> omega
    · simp only [pow_succ', Module.End.mul_apply, T_apply, ← ih]
      rw [show u-(i-1)=u-i+1 by omega, show v-(j-1)=v-j+1 by omega,
          show u-(i+1)=u-i-1 by omega, show v-(j+1)=v-j-1 by omega]

lemma delta_zero : delta 0 0 = base := by ext i j; simp [delta, base]

lemma kern_base (n : ℕ) (i j : ℤ) : kern n i j (-i) (-j) = (T^n) base i j := by
  simpa [delta_zero] using kern_apply n i j 0 0

lemma ak_apply (i j u v : ℤ) : ak i j (u-i) (v-j) = A (delta u v) i j := by
  rw [ak, kern_apply]
  rfl

lemma pow_nonneg (n : ℕ) (g h : Grid) (m : ℤ)
    (he : ∀ i j : ℤ, 0 ≤ i → 0 ≤ j → g i j ≡ h i j [ZMOD m])
    (i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) : (T^n) g i j ≡ (T^n) h i j [ZMOD m] := by
  induction n generalizing i j with
  | zero => simpa only [pow_zero, Module.End.one_apply] using he i j hi hj
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply, T_apply]
    have h₁ : i * (T^n) g (i-1) j ≡ i * (T^n) h (i-1) j [ZMOD m] := by
      by_cases hz : i = 0
      · simp [hz]
      · exact (ih (i-1) j (by omega) hj).mul_left i
    have h₂ : j * (T^n) g i (j-1) ≡ j * (T^n) h i (j-1) [ZMOD m] := by
      by_cases hz : j = 0
      · simp [hz]
      · exact (ih i (j-1) hi (by omega)).mul_left j
    have h₃ : 2*j * (T^n) g (i+1) (j-1) ≡ 2*j * (T^n) h (i+1) (j-1) [ZMOD m] := by
      by_cases hz : j = 0
      · simp [hz]
      · exact (ih (i+1) (j-1) (by omega) (by omega)).mul_left (2*j)
    exact (((((h₁.add h₂).add ((ih i j hi hj).mul_left j)).sub h₃).add
      ((ih (i+1) j (by omega) hj).mul_left (1-4*j))).add
      ((ih (i+1) (j+1) (by omega) (by omega)).mul_left (1-2*j)))

lemma kern_mod (n : ℕ) (i j i' j' a b : ℤ) (hi : i ≡ i' [ZMOD 4]) (hj : j ≡ j' [ZMOD 4]) :
    kern n i j a b ≡ kern n i' j' a b [ZMOD 4] := by
  induction n generalizing i j i' j' a b with
  | zero => rfl
  | succ n ih =>
    simp only [kern]
    split_ifs with h
    · rfl
    · exact (((((hi.mul (ih _ _ _ _ _ _ (hi.sub (Int.ModEq.refl 1)) hj)).add
        (hj.mul (ih _ _ _ _ _ _ hi (hj.sub (Int.ModEq.refl 1))))).add
        (hj.mul (ih _ _ _ _ _ _ hi hj))).sub
        ((hj.mul_left 2).mul (ih _ _ _ _ _ _ (hi.add (Int.ModEq.refl 1)) (hj.sub (Int.ModEq.refl 1))))).add
        (((Int.ModEq.refl 1).sub (hj.mul_left 4)).mul (ih _ _ _ _ _ _ (hi.add (Int.ModEq.refl 1)) hj))).add
        (((Int.ModEq.refl 1).sub (hj.mul_left 2)).mul (ih _ _ _ _ _ _ (hi.add (Int.ModEq.refl 1)) (hj.add (Int.ModEq.refl 1))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
lemma cert : ∀ i j : Fin 4, ∀ a b : Fin 13,
    let x : ℤ := (a : ℕ) - 6
    let y : ℤ := (b : ℕ) - 6
    ak (i : ℕ) (j : ℕ) x y % (2 ^ loss x y) = 0 := by
  decide +kernel

lemma cert_dvd (i j a b : ℤ) (ha : a.natAbs ≤ 6) (hb : b.natAbs ≤ 6) :
    (2 : ℤ)^loss a b ∣ ak i j a b := by
  let I : Fin 4 := ⟨(i%4).toNat, by omega⟩
  let J : Fin 4 := ⟨(j%4).toNat, by omega⟩
  let X : Fin 13 := ⟨(a+6).toNat, by omega⟩
  let Y : Fin 13 := ⟨(b+6).toNat, by omega⟩
  have h := cert I J X Y
  change ak (↑(i%4).toNat) (↑(j%4).toNat) (↑(a+6).toNat-6) (↑(b+6).toNat-6) % _ = 0 at h
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ i%4), Int.toNat_of_nonneg (by omega : 0 ≤ j%4),
      Int.toNat_of_nonneg (by omega : 0 ≤ a+6), Int.toNat_of_nonneg (by omega : 0 ≤ b+6), add_sub_cancel_right, add_sub_cancel_right] at h
  have h₁ : i ≡ i%4 [ZMOD 4] := by simp [Int.ModEq]
  have h₂ : j ≡ j%4 [ZMOD 4] := by simp [Int.ModEq]
  have hm : ak i j a b ≡ ak (i%4) (j%4) a b [ZMOD 4] := (kern_mod 6 i j _ _ a b h₁ h₂).sub (Int.ModEq.refl _)
  have hd : (2:ℤ)^loss a b ∣ 4 := by unfold loss; split_ifs <;> decide
  exact Int.dvd_of_emod_eq_zero ((hm.of_dvd hd).trans (by simpa [Int.ModEq] using h) : ak i j a b ≡ 0 [ZMOD (2:ℤ)^loss a b])

lemma representation (g : Grid) (i j : ℤ) : A g i j =
    ∑ u ∈ Icc (i-6) (i+6), ∑ v ∈ Icc (j-6) (j+6), g u v * A (delta u v) i j := by
  let p : Grid := ∑ u ∈ Icc (i-6) (i+6), ∑ v ∈ Icc (j-6) (j+6), (g u v) • delta u v
  have he (u v : ℤ) (hu : (u-i).natAbs ≤ 6) (hv : (v-j).natAbs ≤ 6) : g u v = p u v := by
    have hu' : u ∈ Icc (i-6) (i+6) := by rw [mem_Icc]; omega
    have hv' : v ∈ Icc (j-6) (j+6) := by rw [mem_Icc]; omega
    simp only [p, Finset.sum_apply, zsmul_eq_mul]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp [delta, base]
      · intro y hy hne
        simp [delta, base, sub_eq_zero, hne]
      · simp [hv']
    · intro x hx hne
      simp [delta, base, sub_eq_zero, hne]
    · simp [hu']
  calc
    A g i j = A p i j := by
      change (T^6) g i j - g i j = (T^6) p i j - p i j
      rw [he i j (by simp) (by simp), locality 6 g p i j (fun u v hu hv _ => he u v hu hv)]
    _ = _ := by
      simp only [p, map_sum, Finset.sum_apply]
      apply sum_congr rfl
      intro u hu
      apply sum_congr rfl
      intro v hv
      rw [map_smul]
      simp [Pi.smul_apply]

def weight (w : ℤ) (g : Grid) : Prop := ∀ i j : ℤ, 0 ≤ i → 0 ≤ j → ∀ k : ℕ,
    4*(k:ℤ) < i+j+w → (2:ℤ)^(k+1) ∣ g i j

lemma weight_base : weight 0 base := by
  intro i j hi hj k hk
  have h : ¬(i=0 ∧ j=0) := by omega
  simp [base, h]

lemma weight_T (w : ℤ) (g : Grid) (hg : weight w g) : weight (w-1) (T g) := by
  intro i j hi hj k hk
  rw [T_apply]
  have h₁ : (2:ℤ)^(k+1) ∣ i * g (i-1) j := by
    by_cases h : i=0
    · simp [h]
    · exact dvd_mul_of_dvd_right (hg _ _ (by omega) hj k (by omega)) _
  have h₂ (x : ℤ) (hx : i ≤ x) (a : ℤ) : (2:ℤ)^(k+1) ∣ a*j * g x (j-1) := by
    by_cases h : j=0
    · simp [h]
    · exact dvd_mul_of_dvd_right (hg _ _ (by omega) (by omega) k (by omega)) _
  have h₃ (x y : ℤ) (hx : i ≤ x) (hy : j ≤ y) (a : ℤ) : (2:ℤ)^(k+1) ∣ a * g x y :=
    dvd_mul_of_dvd_right (hg _ _ (by omega) (by omega) k (by omega)) _
  simpa only [one_mul] using (((((h₁.add (h₂ i le_rfl 1)).add (h₃ i j le_rfl le_rfl j)).sub (h₂ (i+1) (by omega) 2)).add
    (h₃ (i+1) j (by omega) le_rfl (1-4*j))).add (h₃ (i+1) (j+1) (by omega) (by omega) (1-2*j)))

lemma weight_A (w : ℤ) (g : Grid) (hg : weight w g) : weight (w+1) (A g) := by
  intro i j hi hj k hk
  rw [representation]
  apply dvd_sum
  intro u hu
  apply dvd_sum
  intro v hv
  have hz (h : u < 0 ∨ v < 0 ∨ u+v+6 < i+j) : A (delta u v) i j = 0 := by
    have h₁ : (T^6) (delta u v) i j = 0 := by
      trans (T^6) 0 i j
      · rcases h with hn | hn | hn
        · simpa [Int.ModEq] using pow_nonneg 6 (delta u v) 0 0 (by
            intro p q hp hq
            simp [Int.ModEq, delta, base, sub_eq_zero, show u ≠ p by omega]) i j hi hj
        · simpa [Int.ModEq] using pow_nonneg 6 (delta u v) 0 0 (by
            intro p q hp hq
            simp [Int.ModEq, delta, base, sub_eq_zero, show v ≠ q by omega]) i j hi hj
        · apply locality
          intro p q _ _ hpq
          simp only [delta, base, Pi.zero_apply]
          split_ifs <;> omega
      · simp
    have h₂ : delta u v i j = 0 := by simp only [delta, base]; split_ifs <;> omega
    change (T^6) (delta u v) i j - delta u v i j = 0
    simp [h₁, h₂]
  by_cases hh : u < 0 ∨ v < 0 ∨ u+v+6 < i+j
  · simp [hz hh]
  have hd := cert_dvd i j (u-i) (v-j) (by rw [mem_Icc] at hu; omega) (by rw [mem_Icc] at hv; omega)
  rw [ak_apply] at hd
  let d := loss (u-i) (v-j)
  have he : 1 ≤ 4*(d:ℤ) + u-i + (v-j) := by dsimp [d,loss]; split_ifs <;> omega
  by_cases hkd : d ≤ k
  · have hgg := hg u v (by omega) (by omega) (k-d) (by omega)
    have hp := mul_dvd_mul hgg hd
    change (2:ℤ)^(k-d+1) * 2^d ∣ _ at hp
    rw [← pow_add, show k-d+1+d = k+1 by omega] at hp
    exact hp
  · exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (by omega : k+1 ≤ d)) hd) _

lemma weight_seq (r : ℕ) : weight (-(r:ℤ)) ((T^r) base) := by
  induction r with
  | zero => simpa using weight_base
  | succ r ih => simpa [pow_succ', Module.End.mul_apply, sub_eq_add_neg, add_comm, Nat.cast_succ] using weight_T _ _ ih

lemma weight_df (r j : ℕ) : weight ((j:ℤ)-r) ((A^j) ((T^r) base)) := by
  induction j with
  | zero => simpa using weight_seq r
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, show ((j+1:ℕ):ℤ)-(r:ℤ) = (j:ℤ)-r+1 by omega]
    exact weight_A _ _ ih

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
lemma threeCert : ∀ i j : Fin 7, let a : ℤ := (i:ℕ); let b : ℤ := (j:ℕ)
    kern 6 a b (-a) (-b) ≡ base a b [ZMOD 3] := by decide +kernel

lemma three_base (i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) : (T^6) base i j ≡ base i j [ZMOD 3] := by
  by_cases h : i ≤ 6 ∧ j ≤ 6
  · have hc := threeCert ⟨i.toNat, by omega⟩ ⟨j.toNat, by omega⟩
    change kern 6 (↑i.toNat) (↑j.toNat) (-↑i.toNat) (-↑j.toNat) ≡ base (↑i.toNat) (↑j.toNat) [ZMOD 3] at hc
    rwa [Int.toNat_of_nonneg hi, Int.toNat_of_nonneg hj, kern_base] at hc
  · have hz : (T^6) base i j = 0 := by
      trans (T^6) 0 i j
      · apply locality
        intro u v hu hv _
        simp only [base, Pi.zero_apply]
        split_ifs <;> omega
      · simp
    simp [hz, base, show ¬(i=0 ∧ j=0) by omega]

lemma three_period (r m : ℕ) : seq (6*m+r) ≡ seq r [ZMOD 3] := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : seq (6*m+r+6) ≡ seq (6*m+r) [ZMOD 3] := by
      unfold seq
      rw [pow_add, Module.End.mul_apply]
      exact pow_nonneg _ _ _ 3 three_base 0 0 le_rfl le_rfl
    rw [show 6*(m+1)+r = 6*m+r+6 by omega]
    exact h.trans ih

lemma seq_kern (n : ℕ) : seq n = kern n 0 0 0 0 := (kern_base n 0 0).symm

lemma zero_small : seq 1 = 0 ∧ seq 4 = 0 := by rw [seq_kern, seq_kern]; decide +kernel

lemma threeSmall : ∀ r : Fin 6, (r:ℕ) ≠ 1 → (r:ℕ) ≠ 4 → kern r 0 0 0 0 % 3 ≠ 0 := by decide +kernel

lemma exists_F : ∃ F : PowerSeries ℚ, constantCoeff F = 1 ∧
    F^2 = (2 : PowerSeries ℚ)*X*exp ℚ - 2*exp ℚ + 3 := by
  let G := (2 : PowerSeries ℚ)*X*exp ℚ - 2*exp ℚ + 3 - 1
  have hg : constantCoeff G = 0 := by
    dsimp [G]
    rw [show (2 : PowerSeries ℚ) = 1+1 by ring, show (3 : PowerSeries ℚ) = 1+1+1 by ring]
    simp only [map_add, map_sub, map_mul, map_one, constantCoeff_X, constantCoeff_exp, mul_zero, mul_one]
    norm_num
  let h := HasSubst.of_constantCoeff_zero' hg
  let b := PowerSeries.binomialSeries ℚ (1/2 : ℚ)
  have hb : b^2 = 1 + X := by
    dsimp [b]
    rw [pow_two, ← binomialSeries_add, show (1/2:ℚ)+1/2 = (↑(1:ℕ):ℚ) by norm_num]
    exact (binomialSeries_nat (A := ℚ) 1).trans (pow_one _)
  let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom h
  let F := φ b
  have hs : F^2 = 1 + G := by
    dsimp only [F]
    rw [← map_pow, hb, map_add, map_one, show φ X = G from substAlgHom_X h]
  have hc := congrArg (constantCoeff (R := ℚ)) hs
  simp only [map_pow, map_add, map_one, hg, add_zero] at hc
  have hc' : (constantCoeff F - 1) * (constantCoeff F + 1) = 0 := by linear_combination hc
  have hg' : 1 + G = (2 : PowerSeries ℚ)*X*exp ℚ - 2*exp ℚ + 3 := by dsimp [G]; ring
  rcases mul_eq_zero.mp hc' with hc' | hc'
  · exact ⟨F, sub_eq_zero.mp hc', hs.trans hg'⟩
  · refine ⟨-F, ?_, ?_⟩
    · rw [map_neg]; linarith
    · rw [neg_sq, hs, hg']

noncomputable abbrev D := derivative ℚ
noncomputable def jet (S : PowerSeries ℚ) (n : ℕ) : ℚ := constantCoeff ((D^[n]) S)

lemma jet_coeff (S : PowerSeries ℚ) (n : ℕ) : jet S n = (n.factorial : ℚ) * coeff n S :=
  constantCoeff_iterate_derivative S n

lemma jet_step (S : PowerSeries ℚ) (n : ℕ) : jet S (n+1) = jet (D S) n := by
  simp [jet, Function.iterate_succ_apply]

lemma jet_add (S U : PowerSeries ℚ) (n : ℕ) : jet (S+U) n = jet S n + jet U n := by
  simp [jet_coeff, mul_add]

lemma jet_smul (S : PowerSeries ℚ) (c : ℚ) (n : ℕ) : jet (c • S) n = c * jet S n := by
  simp [jet_coeff, mul_left_comm]

lemma jet_mul (S U : PowerSeries ℚ) (n : ℕ) :
    jet (S*U) n = ∑ k ∈ range (n+1), (n.choose k : ℚ) * jet S k * jet U (n-k) := by
  simp only [jet_coeff, coeff_mul, mul_sum]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (n.factorial:ℚ) * (coeff i S * coeff j U)) n]
  apply sum_congr rfl
  intro k hk
  have h := Nat.choose_mul_factorial_mul_factorial (n := n) (k := k) (by simpa using hk)
  have hc : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n-k).factorial : ℚ) = (n.factorial : ℚ) := by exact_mod_cast h
  linear_combination - (coeff k S * coeff (n-k) U) * hc

lemma deriv_square (F : PowerSeries ℚ)
    (hs : F^2 = (2 : PowerSeries ℚ)*X*exp ℚ - 2*exp ℚ + 3) : F * D F = X * exp ℚ := by
  have h := congrArg (fun S => D S) hs
  have h2 : D (2 : PowerSeries ℚ) = 0 := by rw [show (2 : PowerSeries ℚ) = 1+1 by ring]; simp
  have h3 : D (3 : PowerSeries ℚ) = 0 := by rw [show (3 : PowerSeries ℚ) = 1+1+1 by ring]; simp
  simp only [derivative_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one, map_add, map_sub,
    Derivation.leibniz, h2, h3, derivative_X, derivative_exp, smul_eq_mul] at h
  have h' : (2 : PowerSeries ℚ) * (F * D F - X * exp ℚ) = 0 := by linear_combination h
  have hne : (2 : PowerSeries ℚ) ≠ 0 := by
    intro hz
    have hh := congrArg (constantCoeff (R := ℚ)) hz
    rw [show (2 : PowerSeries ℚ) = 1+1 by ring, map_add, map_one] at hh
    norm_num at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hne)

lemma deriv_vars (F : PowerSeries ℚ) (h₀ : constantCoeff F = 1)
    (hs : F^2 = (2 : PowerSeries ℚ)*X*exp ℚ - 2*exp ℚ + 3) :
    ∃ V : PowerSeries ℚ, constantCoeff V = 0 ∧
      D F = X * (1+V) * F ∧ D V = (1+V) - 2*X*(1+V)^2 := by
  let U := exp ℚ * (F^2)⁻¹
  have hInv : F^2 * (F^2)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [h₀])
  have hF : F ≠ 0 := by intro h; simp [h] at h₀
  have hUF : U * F^2 = exp ℚ := by rw [show U * F^2 = exp ℚ * (F^2 * (F^2)⁻¹) by dsimp [U]; ring, hInv, mul_one]
  have hd := deriv_square F hs
  have hdF : D F = X*U*F := by
    apply mul_left_cancel₀ hF
    rw [hd]
    calc X * exp ℚ = X * (U * F^2) := by rw [hUF]
         _ = F * (X*U*F) := by ring
  have hU : constantCoeff U = 1 := by
    have h := congrArg constantCoeff hUF
    simpa [h₀] using h
  refine ⟨U-1, by simp [hU], ?_, ?_⟩
  · rw [hdF]; ring
  · have he := congrArg (fun S => D S) hUF
    simp only [Derivation.leibniz, derivative_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one, derivative_exp, smul_eq_mul] at he
    have hDU : D U = U - 2*X*U^2 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hF)
      rw [hdF, ← hUF] at he
      linear_combination he
    simp only [map_sub, derivative_one, sub_zero]
    rw [hDU]
    ring

noncomputable def mon (F V : PowerSeries ℚ) (i j : ℕ) : PowerSeries ℚ := F * X^i * V^j

lemma deriv_mon (F V : PowerSeries ℚ)
    (hF : D F = X * (1+V) * F) (hV : D V = (1+V) - 2*X*(1+V)^2) (i j : ℕ) :
    D (mon F V i j) = (i:ℚ) • mon F V (i-1) j + (j:ℚ) • mon F V i (j-1) +
      (j:ℚ) • mon F V i j + (-2*(j:ℚ)) • mon F V (i+1) (j-1) +
      (1-4*(j:ℚ)) • mon F V (i+1) j + (1-2*(j:ℚ)) • mon F V (i+1) (j+1) := by
  simp only [mon, Derivation.leibniz, derivative_pow, derivative_X, hF, hV, smul_eq_mul,
    Algebra.smul_def, map_sub, map_mul, map_one, map_ofNat, map_neg, map_natCast, pow_succ]
  cases j <;> simp [pow_succ] <;> ring

lemma agree (F V : PowerSeries ℚ) (h₀ : constantCoeff F = 1) (hv₀ : constantCoeff V = 0)
    (hF : D F = X * (1+V) * F) (hV : D V = (1+V) - 2*X*(1+V)^2)
    (n i j : ℕ) : jet (mon F V i j) n = ((T^n) base i j : ℤ) := by
  induction n generalizing i j with
  | zero => cases i <;> cases j <;> simp [jet, mon, base, h₀, hv₀, pow_succ] <;> omega
  | succ n ih =>
    simp only [jet_step, deriv_mon F V hF hV, jet_add, jet_smul, ih, pow_succ', Module.End.mul_apply]
    rw [T_apply]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_one, Int.cast_ofNat, Int.cast_natCast]
    cases i <;> cases j <;> simp [Nat.cast_succ] <;> ring

lemma seq_jet (F : PowerSeries ℚ) (h₀ : constantCoeff F = 1)
    (hs : F^2 = (2 : PowerSeries ℚ)*X*exp ℚ - 2*exp ℚ + 3) (n : ℕ) : jet F n = seq n := by
  obtain ⟨V,hv,hF,hV⟩ := deriv_vars F h₀ hs
  simpa [mon, seq] using agree F V h₀ hv hF hV n 0 0

lemma jet_xexp (n : ℕ) : jet (X * exp ℚ) n = n := by
  cases n with
  | zero => simp [jet]
  | succ n =>
    rw [jet_coeff, coeff_succ_X_mul, coeff_exp, Nat.factorial_succ]
    simp [Nat.cast_mul, Nat.factorial_ne_zero]

lemma square_rec (F : PowerSeries ℚ) (h₀ : constantCoeff F = 1)
    (hD : F * D F = X * exp ℚ) (n : ℕ) :
    2 * jet F (n+1) = 2 * n - ∑ k : Fin n, ((n+1).choose (k.val+1):ℚ) * jet F (k.val+1) * jet F (n-k.val) := by
  have hd : D (F^2) = (2:ℚ) • (X * exp ℚ) := by
    rw [derivative_pow, ← hD, show (2:ℚ) = 1+1 by norm_num, add_smul, one_smul]
    simp
    ring
  have h := jet_mul F F (n+1)
  rw [← pow_two, jet_step, hd, jet_smul, jet_xexp, sum_range_succ, sum_range_succ'] at h
  have hz : jet F 0 = 1 := h₀
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_self,
    Nat.sub_zero, hz, mul_one] at h
  rw [← Fin.sum_univ_eq_sum_range] at h
  simp only [Nat.add_sub_add_right] at h
  linarith

lemma eq_a (f : ℕ → ℤ) (h0 : f 0 = 1)
    (h : ∀ n, 2 * f (n+1) = 2 * (n:ℤ) - ∑ k : Fin n, ((n+1).choose (k.val+1):ℤ) * f (k.val+1) * f (n-k.val))
    (n : ℕ) : OMA.S_oeis_a346119.a n = f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [OMA.S_oeis_a346119.a, h0]
    | succ n =>
      rw [OMA.S_oeis_a346119.a]
      have he : (∑ k : Fin n, ((n+1).choose (k.val+1):ℤ) * OMA.S_oeis_a346119.a (k.val+1) * OMA.S_oeis_a346119.a (n-k.val)) =
          ∑ k : Fin n, ((n+1).choose (k.val+1):ℤ) * f (k.val+1) * f (n-k.val) := by
        apply sum_congr rfl
        intro k _
        have hk := k.isLt
        rw [ih _ (by omega), ih _ (by omega)]
      rw [he]
      have hh := h n
      omega

lemma rec_jet (F : PowerSeries ℚ) (h₀ : constantCoeff F = 1) (hD : F * D F = X * exp ℚ) (n : ℕ) :
    jet F (n+1) = (n:ℚ) - ∑ k ∈ range n, (n.choose (k+1):ℚ) * jet F (k+1) * jet F (n-k) := by
  have h := jet_mul F (D F) n
  rw [hD, jet_xexp, Finset.sum_range_succ'] at h
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, ← jet_step] at h
  have hzero : jet F 0 = 1 := h₀
  rw [hzero, one_mul] at h
  have hh : (∑ k ∈ range n, (n.choose (k+1):ℚ) * jet F (k+1) * jet F (n-(k+1)+1)) =
      ∑ k ∈ range n, (n.choose (k+1):ℚ) * jet F (k+1) * jet F (n-k) := by
    apply sum_congr rfl
    intro k hk
    rw [show n-(k+1)+1 = n-k by simp only [mem_range] at hk; omega]
  rw [hh] at h
  linarith

def calcSeq : ℕ → List ℤ
  | 0 => [1]
  | n+1 => let l := calcSeq n
    l ++ [((n:ℤ) - ∑ k ∈ range n, (n.fast_choose (k+1):ℤ) * l[k+1]! * l[n-k]!) % 256]

lemma calc_len (n : ℕ) : (calcSeq n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [calcSeq, ih]

lemma calc_correct (f : ℕ → ℤ) (h₀ : f 0 = 1)
    (h : ∀ n : ℕ, f (n+1) = (n:ℤ) - ∑ k ∈ range n, (n.choose (k+1):ℤ) * f (k+1) * f (n-k))
    (n k : ℕ) (hk : k ≤ n) : (calcSeq n)[k]! ≡ f k [ZMOD 256] := by
  induction n generalizing k with
  | zero =>
    have he : k = 0 := by omega
    subst k
    simp [calcSeq, h₀]
  | succ n ih =>
    by_cases hkn : k ≤ n
    · change ( (calcSeq n) ++ [_] )[k]! ≡ f k [ZMOD 256]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by rw [calc_len]; omega), ← List.getElem!_eq_getElem?_getD]
      exact ih k hkn
    · have he : k = n+1 := by omega
      subst k
      rw [calcSeq, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by rw [calc_len]), calc_len, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some, ← Nat.choose_eq_fast_choose]
      rw [h n]
      have hadd : (∑ i ∈ range n, (n.choose (i+1):ℤ) * (calcSeq n)[i+1]! * (calcSeq n)[n-i]!) ≡
          (∑ i ∈ range n, (n.choose (i+1):ℤ) * f (i+1) * f (n-i)) [ZMOD 256] := by
        apply Int.ModEq.sum
        intro i hi
        simp only [mem_range] at hi
        exact ((Int.ModEq.refl _).mul (ih (i+1) (by omega))).mul (ih (n-i) (by omega))
      simpa only [Int.ModEq, Int.emod_emod] using (Int.ModEq.refl (n:ℤ)).sub hadd

def diffNum (r j : ℕ) (l : List ℤ) : ℤ := ∑ i ∈ range (j+1), (-1:ℤ)^(j-i) * (j.fast_choose i : ℤ) * l[r+6*i]!

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
lemma smallCert : let l := calcSeq 196
    ∀ j : Fin 32, 2 ≤ (j:ℕ) →
      diffNum 1 j l % ((4 * (j:ℕ).gcd 64 : ℕ):ℤ) = 0 ∧ diffNum 4 j l % ((4 * (j:ℕ).gcd 64 : ℕ):ℤ) = 0 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
lemma firstCert : let l := calcSeq 196; diffNum 1 1 l % 4 = 2 ∧ diffNum 4 1 l % 4 = 2 := by decide +kernel

lemma binom (B : End) (c : ℤ) (g : Grid) (n : ℕ) :
    ((B+(c:End))^n) g 0 0 = ∑ k ∈ range (n+1), c^(n-k) * (n.choose k:ℤ) * (B^k) g 0 0 := by
  have h : Commute B (c:End) := Commute.intCast_right
  rw [h.add_pow n]
  simp only [LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, ← Int.cast_pow]
  apply sum_congr rfl
  intro k hk
  rw [show (n.choose k:End) = ((n.choose k:ℤ):End) by exact Int.cast_natCast _]
  simp only [Module.End.intCast_apply]
  rw [map_smul, map_smul]
  change c^(n-k) * ((n.choose k:ℤ) * (B^k) g 0 0) = _
  ring

lemma df_mod (hh : ∀ i ≤ 196, (calcSeq 196)[i]! ≡ seq i [ZMOD 256]) (r j : ℕ) (hr : r+6*j ≤ 196) :
    diffNum r j (calcSeq 196) ≡ df r j [ZMOD 256] := by
  have he : A = T^6 + ((-1:ℤ):End) := by simp [A, sub_eq_add_neg]
  unfold df diffNum
  rw [he, binom]
  apply Int.ModEq.sum
  intro i hi
  simp only [← Nat.choose_eq_fast_choose, ← Module.End.mul_apply, ← pow_mul, ← pow_add]
  rw [show 6*i+r = r+6*i by omega]
  apply Int.ModEq.mul_left
  apply hh
  simp only [mem_range] at hi
  omega

lemma odd_cancel (q : ℕ) (hq : Odd q) (s : ℕ) (z : ℤ) (hd : (2:ℤ)^s ∣ (q:ℤ)*z) :
    (2:ℤ)^s ∣ z := by
  obtain ⟨k,hk⟩ := hq
  have hc : IsCoprime (2:ℤ) (q:ℤ) := ⟨-(k:ℤ), 1, by omega⟩
  exact (hc.pow_left).dvd_of_dvd_mul_left hd

lemma tail_term (m j s t q : ℕ) (hm : 2^s ∣ m) (hj : 0 < j) (he : j = 2^t*q) (hq : Odd q)
    (z : ℤ) (hz : (2:ℤ)^(t+2) ∣ z) : (2:ℤ)^(s+2) ∣ (m.choose j : ℤ)*z := by
  have ht : j * m.choose j = m * (m-1).choose (j-1) := by
    cases m with
    | zero => simp [Nat.choose_eq_zero_of_lt hj]
    | succ m =>
      have h := Nat.add_one_mul_choose_eq m (j-1)
      rw [show j-1+1=j by omega] at h
      simpa [mul_comm] using h.symm
  have ht' : (j:ℤ)*(m.choose j:ℤ) = (m:ℤ)*((m-1).choose (j-1):ℤ) := by exact_mod_cast ht
  have hme : (2:ℤ)^s ∣ (m:ℤ) := by exact_mod_cast hm
  have he' : (j:ℤ) = (2:ℤ)^t*(q:ℤ) := by exact_mod_cast he
  have hmul : (2:ℤ)^s * (2:ℤ)^(t+2) ∣ ((m:ℤ)*((m-1).choose (j-1):ℤ))*z := mul_dvd_mul (dvd_mul_of_dvd_left hme _) hz
  rw [← ht', he', show (2:ℤ)^s*2^(t+2) = (2:ℤ)^t*2^(s+2) by rw [← pow_add, ← pow_add]; congr 1; omega,
      show (2:ℤ)^t*(q:ℤ)*(m.choose j:ℤ)*z = 2^t*((q:ℤ)*((m.choose j:ℤ)*z)) by ring] at hmul
  exact odd_cancel q hq _ _ ((mul_dvd_mul_iff_left (by positivity : (2:ℤ)^t ≠ 0)).mp hmul)

lemma large_bound (j t r : ℕ) (hr : r ≤ 4) (hj : 32 ≤ j) (ht : 2^t ≤ j) :
    4*((t:ℤ)+1) < (j:ℤ)-r := by
  have hb (u : ℕ) : 4*(u+6+1)+4 < 2^(u+6) := by
    induction u with
    | zero => decide
    | succ u ih => rw [show u+1+6=u+6+1 by omega, pow_succ]; omega
  by_cases h : t ≤ 5
  · omega
  · have hh := hb (t-6)
    rw [show t-6+6=t by omega] at hh
    omega

lemma first_term (m s q : ℕ) (he : m = 2^s*q) (hq : Odd q) (z : ℤ) (hz : z % 4 = 2) :
    ¬ (2:ℤ)^(s+2) ∣ (m:ℤ)*z := by
  intro h
  have he' : (m:ℤ) = (2:ℤ)^s*(q:ℤ) := by exact_mod_cast he
  rw [he', pow_add, mul_assoc] at h
  have h' := (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^s ≠ 0)).mp h
  have hz' := odd_cancel q hq 2 z h'
  omega

lemma gcd_pow_small (j t q : ℕ) (hj : 0 < j) (hsmall : j < 32) (he : j = 2^t*q) (hq : Odd q) :
    j.gcd 64 = 2^t := by
  have ht : 2^t ≤ j := Nat.le_of_dvd hj ⟨q, he⟩
  have ht' : t ≤ 6 := by
    by_contra! h
    have hp : 2^7 ≤ (2:ℕ)^t := Nat.pow_le_pow_right (by decide) h
    omega
  obtain ⟨k, hk⟩ := hq
  have hn : ¬2 ∣ q := by omega
  have hc : q.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hn).symm
  rw [he, show (64:ℕ) = 2^t * 2^(6-t) by rw [← pow_add, Nat.add_sub_of_le ht']; decide, Nat.gcd_mul_left, (hc.pow_right _).gcd_eq_one, mul_one]

lemma df_tail (hh : ∀ i ≤ 196, (calcSeq 196)[i]! ≡ seq i [ZMOD 256])
    (r j t q : ℕ) (hr : r = 1 ∨ r = 4) (hj : 2 ≤ j) (he : j = 2^t*q) (hq : Odd q) :
    (2:ℤ)^(t+2) ∣ df r j := by
  have hr' : r ≤ 4 := by omega
  have ht : 2^t ≤ j := Nat.le_of_dvd (by omega) ⟨q, he⟩
  by_cases hsmall : j < 32
  · have hm := df_mod hh r j (by omega)
    have hd : (2:ℤ)^(t+2) ∣ 256 := by
      have h : t+2 ≤ 8 := by
        by_contra! h
        have hp : (2:ℕ)^7 ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact pow_dvd_pow _ h
    have hc := smallCert ⟨j,hsmall⟩ hj
    have hc' : diffNum r j (calcSeq 196) % ((4*j.gcd 64:ℕ):ℤ) = 0 := by
      rcases hr with rfl | rfl
      · exact hc.1
      · exact hc.2
    rw [gcd_pow_small j t q (by omega) hsmall he hq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc'
    change diffNum r j (calcSeq 196) % (4 * (2:ℤ)^t) = 0 at hc'
    rw [show (4:ℤ)*2^t = 2^(t+2) by rw [pow_add]; ring] at hc'
    exact Int.dvd_of_emod_eq_zero ((hm.of_dvd hd).symm.trans (by simpa [Int.ModEq] using hc') : df r j ≡ 0 [ZMOD (2:ℤ)^(t+2)])
  · exact weight_df r j 0 0 le_rfl le_rfl (t+1) (by simpa using large_bound j t r hr' (by omega) ht)

lemma splitSum (f : ℕ → ℤ) (m : ℕ) (hm : m ≠ 0) :
    (∑ j ∈ range (m+1), f j) = f 0 + f 1 + ∑ j ∈ range (m-1), f (j+2) := by
  cases m with
  | zero => contradiction
  | succ m =>
    rw [sum_range_succ', sum_range_succ']
    simp [add_assoc, add_comm, add_left_comm]

lemma nonzero_class (hh : ∀ i ≤ 196, (calcSeq 196)[i]! ≡ seq i [ZMOD 256])
    (r m : ℕ) (hr : r = 1 ∨ r = 4) (hm : m ≠ 0) : seq (6*m+r) ≠ 0 := by
  obtain ⟨s, q, ho, he⟩ := Nat.exists_eq_two_pow_mul_odd hm
  have hexp : seq (6*m+r) = ∑ j ∈ range (m+1), (m.choose j:ℤ)*df r j := by
    have h := binom A 1 ((T^r) base) m
    have hA : A+(↑(1:ℤ):End) = T^6 := by simp [A]
    rw [hA, ← Module.End.mul_apply, ← pow_mul, ← pow_add] at h
    simpa only [one_pow, one_mul, df, seq] using h
  have hzer : df r 0 = 0 := by
    have hz : seq r = 0 := by rcases hr with rfl | rfl; exact zero_small.1; exact zero_small.2
    simpa [df, seq] using hz
  have hfirst : df r 1 % 4 = 2 := by
    have hmod := (df_mod hh r 1 (by omega)).of_dvd (by decide : (4:ℤ) ∣ 256)
    have hc : diffNum r 1 (calcSeq 196) % 4 = 2 := by rcases hr with rfl | rfl; exact firstCert.1; exact firstCert.2
    rw [Int.ModEq, hc] at hmod
    exact hmod.symm
  rw [hexp, splitSum _ m hm, hzer, mul_zero, zero_add, Nat.choose_one_right]
  have htail : (2:ℤ)^(s+2) ∣ ∑ j ∈ range (m-1), (m.choose (j+2):ℤ)*df r (j+2) := by
    apply dvd_sum
    intro j hj
    obtain ⟨t, w, ho', he'⟩ := Nat.exists_eq_two_pow_mul_odd (show j+2 ≠ 0 by omega)
    exact tail_term m (j+2) s t w ⟨q,he⟩ (by omega) he' ho' _ (df_tail hh r (j+2) t w hr (by omega) he' ho')
  intro hz
  have h := dvd_sub (show (2:ℤ)^(s+2) ∣ (m:ℤ)*df r 1 + _ by rw [hz]; exact dvd_zero _) htail
  rw [add_sub_cancel_right] at h
  exact first_term m s q he ho _ hfirst h

end OMA.A346119

open OMA.A346119

theorem OMA.solution : type_of% @OMA.S_oeis_a346119.main := by
  obtain ⟨F,h₀,hs⟩ := exists_F
  have hb : seq 0 = 1 := by rw [seq_kern]; decide
  have hD := deriv_square F hs
  have hEq : ∀ n, OMA.S_oeis_a346119.a n = seq n := eq_a seq hb (by
    intro n
    have h := square_rec F h₀ hD n
    simp only [seq_jet F h₀ hs] at h
    exact_mod_cast h)
  intro n
  rw [hEq n]
  have hh : ∀ i ≤ 196, (calcSeq 196)[i]! ≡ seq i [ZMOD 256] := by
    apply calc_correct seq hb
    intro k
    have h := rec_jet F h₀ hD k
    simp only [seq_jet F h₀ hs] at h
    exact_mod_cast h
  constructor
  · intro hz
    let r := n%6
    let m := n/6
    have hn : n = 6*m+r := by omega
    have hr : r < 6 := Nat.mod_lt _ (by decide)
    by_cases he : r = 1 ∨ r = 4
    · have hm : m = 0 := by
        by_contra h
        exact nonzero_class hh r m he h (hn ▸ hz)
      omega
    · have hc := three_period r m
      rw [← hn, hz, seq_kern] at hc
      exact False.elim (threeSmall ⟨r,hr⟩ (fun e => he (Or.inl e)) (fun e => he (Or.inr e)) hc.symm)
  · rintro (rfl | rfl)
    · exact zero_small.1
    · exact zero_small.2
