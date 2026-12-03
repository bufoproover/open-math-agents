import OMAStatements.S_mo_378817
import Mathlib.FieldTheory.RatFunc.Degree
namespace OMA
open Polynomial S_mo_378817

structure PD (R : Type*) [CommRing R] where
  d : R → R
  add : ∀ x y, d (x + y) = d x + d y
  mul : ∀ x y, d (x * y) = x * d y + y * d x

namespace PD
variable {R : Type*} [CommRing R] (D : PD R)
@[simp] theorem zero : D.d 0 = 0 := by
  have h := D.add 0 0
  exact add_right_cancel (by simpa only [zero_add] using h.symm : D.d 0 + D.d 0 = 0 + D.d 0)
@[simp] theorem one : D.d 1 = 0 := by
  have h := D.mul 1 1
  simp only [mul_one, one_mul] at h
  exact add_left_cancel (show D.d 1 + D.d 1 = D.d 1 + 0 by rw [add_zero, ← h])
def trivial : PD R := ⟨fun _ => 0, by simp, by simp⟩
def lin (E : PD R) (a b : R) : PD R where
  d x := a * D.d x + b * E.d x
  add x y := by rw [D.add, E.add]; ring
  mul x y := by rw [D.mul, E.mul]; ring
@[simp] theorem pow (a : R) (n : ℕ) : D.d (a ^ n) = (n : R) * a ^ (n-1) * D.d a := by
  cases n with
  | zero => simp
  | succ n =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ a (n+1), D.mul, ih, pow_succ a n]
      simp only [Nat.cast_succ, Nat.add_sub_cancel]
      ring

theorem inv {F : Type*} [Field F] (D : PD F) (a : F) : D.d a⁻¹ = -(D.d a) / a ^ 2 := by
  by_cases ha : a = 0
  · simp [ha]
  have h := D.mul a a⁻¹
  rw [mul_inv_cancel₀ ha, D.one] at h
  apply (eq_div_iff (pow_ne_zero 2 ha)).2
  have hh : a * (a * D.d a⁻¹ + a⁻¹ * D.d a) = 0 := by rw [← h, mul_zero]
  rw [mul_add, ← mul_assoc a a⁻¹, mul_inv_cancel₀ ha, one_mul] at hh
  linear_combination hh

theorem div {F : Type*} [Field F] (D : PD F) (a b : F) (hb : b ≠ 0) :
    D.d (a / b) = (b * D.d a - a * D.d b) / b ^ 2 := by
  rw [div_eq_mul_inv a b, D.mul, D.inv]
  field_simp
  ring

theorem bracket (a b e f : R) (hef : e * a^5 + f * b^5 = 1) (u : R) (hu : u * 6 = 1) :
    b * D.d a - a * D.d b = u * (e*b-f*a) * D.d (a^6+b^6) + (a^6+b^6)*(f*D.d a-e*D.d b) := by
  simp only [D.add, D.pow]
  norm_num
  linear_combination -(b * D.d a - a * D.d b) * hef - (e * b - f * a) * (a ^ 5 * D.d a + b ^ 5 * D.d b) * hu

theorem regular_aux (E : PD R) (a b c d m n H u : R) (hu : u * 6 = 1)
    (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (hA : a ^ 6 + b ^ 6 = H*n^3) (hB : c ^ 6 + d ^ 6 = H*m^3) :
    H*n*m^2 ∣ (b * D.d a - a * D.d b)*(d * E.d c - c * E.d d) -
      (b * E.d a - a * E.d b)*(d * D.d c - c * D.d d) := by
  obtain ⟨e, f, hef⟩ := (hab.pow_left (m := 5)).pow_right (n := 5)
  obtain ⟨g, i, hgi⟩ := (hcd.pow_left (m := 5)).pow_right (n := 5)
  let v := u*(e*b-f*a)
  let w := u*(g*d-i*c)
  have h₁ (B : PD R) : b*B.d a-a*B.d b = n^2 * (v*n*B.d H + H*(v*3*B.d n + n*(f*B.d a-e*B.d b))) := by
    rw [B.bracket a b e f hef u hu, hA, B.mul, B.pow]
    norm_num
    dsimp [v]
    ring
  have h₂ (B : PD R) : d*B.d c-c*B.d d = m^2 * (w*m*B.d H + H*(w*3*B.d m + m*(i*B.d c-g*B.d d))) := by
    rw [B.bracket c d g i hgi u hu, hB, B.mul, B.pow]
    norm_num
    dsimp [w]
    ring
  rw [h₁ D, h₁ E, h₂ D, h₂ E]
  generalize v*3*D.d n+n*(f*D.d a-e*D.d b) = r₁
  generalize v*3*E.d n+n*(f*E.d a-e*E.d b) = r₂
  generalize w*3*D.d m+m*(i*D.d c-g*D.d d) = s₁
  generalize w*3*E.d m+m*(i*E.d c-g*E.d d) = s₂
  refine ⟨n*(v*n*(D.d H*s₂-E.d H*s₁)+w*m*(E.d H*r₁-D.d H*r₂)+H*(r₁*s₂-r₂*s₁)), ?_⟩
  ring
end PD

lemma mul_snd {R : Type*} [CommRing R] (a b : TrivSqZeroExt R R) :
    (a*b).snd = a.fst*b.snd+b.fst*a.snd := by simp [smul_eq_mul, mul_comm]
def pair {R : Type*} [CommRing R] (a b : R) : TrivSqZeroExt R R := TrivSqZeroExt.inl a + TrivSqZeroExt.inr b
@[simp] lemma pair_fst {R : Type*} [CommRing R] (a b : R) : (pair a b).fst = a := by simp [pair]
@[simp] lemma pair_snd {R : Type*} [CommRing R] (a b : R) : (pair a b).snd = b := by simp [pair]
noncomputable def jet {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (D : PD R) : R →+* TrivSqZeroExt S S where
  toFun x := pair (f x) (f (D.d x))
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' a b := by apply TrivSqZeroExt.ext <;> simp [D.add]
  map_mul' a b := by apply TrivSqZeroExt.ext <;> simp [D.mul, mul_comm]
@[simp] lemma jet_fst {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (D : PD R) (a : R) : (jet f D a).fst = f a := pair_fst ..
@[simp] lemma jet_snd {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (D : PD R) (a : R) : (jet f D a).snd = f (D.d a) := pair_snd ..

variable {K : Type*} [Field K]
noncomputable abbrev polIn : Polynomial K →+* RatFunc K := algebraMap _ _
lemma polIn_nonzero {p : Polynomial K} (hp : p ≠ 0) : polIn p ≠ 0 :=
  fun h => hp ((IsFractionRing.injective _ _) (h.trans (map_zero polIn).symm))

noncomputable def polyJet (D : PD K) (v : Polynomial K) : Polynomial K →+* TrivSqZeroExt (Polynomial K) (Polynomial K) :=
  Polynomial.eval₂RingHom (jet Polynomial.C D) (pair Polynomial.X v)
@[simp] lemma polyJet_C (D : PD K) (v : Polynomial K) (a : K) : polyJet D v (C a) = jet C D a := by
  change Polynomial.eval₂ _ _ (C a) = _
  rw [Polynomial.eval₂_C]
@[simp] lemma polyJet_X (D : PD K) (v : Polynomial K) : polyJet D v X = pair X v := by
  change Polynomial.eval₂ _ _ X = _
  rw [Polynomial.eval₂_X]
lemma polyJet_fst (D : PD K) (v p : Polynomial K) : (polyJet D v p).fst = p := by
  have hh : (TrivSqZeroExt.fstHom (Polynomial K) (Polynomial K) (Polynomial K)).toRingHom.comp (polyJet D v) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro a
      change (polyJet D v (C a)).fst = C a
      simp
    · change (polyJet D v X).fst = X
      simp
  exact DFunLike.congr_fun hh p
lemma jetUnit (z : TrivSqZeroExt K K) (hz : z.fst ≠ 0) : IsUnit z := by
  let w := pair z.fst⁻¹ (-z.snd / z.fst^2)
  refine IsUnit.of_mul_eq_one (b := w) ?_
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul, show w.fst = z.fst⁻¹ from pair_fst .., TrivSqZeroExt.fst_one, mul_inv_cancel₀ hz]
  · rw [mul_snd, show w.fst = z.fst⁻¹ from pair_fst ..,
      show w.snd = -z.snd / z.fst^2 from pair_snd .., TrivSqZeroExt.snd_one]
    field_simp
    ring
noncomputable def locJet (D : PD (Polynomial K)) : RatFunc K →+* TrivSqZeroExt (RatFunc K) (RatFunc K) :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial K)) (g := jet polIn D)
    (fun y => jetUnit _ (by rw [jet_fst]; exact polIn_nonzero (mem_nonZeroDivisors_iff_ne_zero.mp y.property)))
lemma locJet_fst (D : PD (Polynomial K)) (x : RatFunc K) : (locJet D x).fst = x := by
  have hh : (TrivSqZeroExt.fstHom (RatFunc K) (RatFunc K) (RatFunc K)).toRingHom.comp (locJet D) = RingHom.id _ := by
    apply IsFractionRing.ringHom_ext (A := Polynomial K)
    intro y
    simp [locJet]
  exact DFunLike.congr_fun hh x
noncomputable def PD.ofJet {R : Type*} [CommRing R] (f : R →+* TrivSqZeroExt R R)
    (hf : ∀ x, (f x).fst = x) : PD R where
  d x := (f x).snd
  add a b := by simp
  mul a b := by rw [map_mul, mul_snd, hf, hf]
noncomputable def PD.poly (D : PD K) (v : Polynomial K) : PD (Polynomial K) :=
  PD.ofJet (polyJet D v) (polyJet_fst D v)
noncomputable def PD.rat (P : PD (Polynomial K)) : PD (RatFunc K) :=
  PD.ofJet (locJet P) (locJet_fst P)
@[simp] lemma PD.rat_map (P : PD (Polynomial K)) (a : Polynomial K) :
    P.rat.d (polIn a) = polIn (P.d a) := by simp [PD.rat, PD.ofJet, locJet]
@[simp] lemma PD.poly_C (D : PD K) (v : Polynomial K) (a : K) :
    (D.poly v).d (C a) = C (D.d a) := by simp [PD.poly, PD.ofJet]
@[simp] lemma PD.poly_X (D : PD K) (v : Polynomial K) :
    (D.poly v).d X = v := by simp [PD.poly, PD.ofJet]
@[simp] lemma PD.rat_poly_C (D : PD K) (v : Polynomial K) (a : K) :
    (D.poly v).rat.d (RatFunc.C a) = RatFunc.C (D.d a) :=
  ((D.poly v).rat_map (C a)).trans (congrArg polIn (D.poly_C v a))
@[simp] lemma PD.rat_poly_X (D : PD K) (v : Polynomial K) :
    (D.poly v).rat.d RatFunc.X = polIn v :=
  ((D.poly v).rat_map X).trans (congrArg polIn (D.poly_X v))

def PD.form {F : Type*} [Field F] (D E : PD F) (x y z : F) : F :=
  (D.d x * E.d y - E.d x * D.d y) / ((x^6+1)*z^2)

lemma regular_split (x y z : RatFunc K) (h : (x^6+1)*z^3 = y^6+1) :
    let a := x.num; let b := x.denom; let c := y.num; let d := y.denom
    let U := z * polIn d ^ 2 / polIn b ^ 2
    let m := U.num; let n := U.denom
    ∃ H : Polynomial K, a^6+b^6 = H*n^3 ∧ c^6+d^6 = H*m^3 := by
  dsimp only
  set a := x.num
  set b := x.denom
  set c := y.num
  set d := y.denom
  set U := z * (polIn d)^2 / (polIn b)^2
  set m := U.num
  set n := U.denom
  have hb : polIn b ≠ 0 := polIn_nonzero x.denom_ne_zero
  have hd : polIn d ≠ 0 := polIn_nonzero y.denom_ne_zero
  have hn : polIn n ≠ 0 := polIn_nonzero U.denom_ne_zero
  have hu : polIn m / polIn n = z * (polIn d)^2 / (polIn b)^2 := U.num_div_denom
  have hh : (a^6+b^6)*m^3 = (c^6+d^6)*n^3 := by
    apply IsFractionRing.injective (Polynomial K) (RatFunc K)
    simp only [map_mul, map_add, map_pow]
    have h₁ : x * polIn b = polIn a := (div_eq_iff hb).mp x.num_div_denom |>.symm
    have h₂ : y * polIn d = polIn c := (div_eq_iff hd).mp y.num_div_denom |>.symm
    rw [← h₁, ← h₂]
    have he : polIn m * (polIn b)^2 = z * (polIn d)^2 * polIn n := (div_eq_div_iff hn (pow_ne_zero 2 hb)).mp hu
    have he₃ := congrArg (fun v : RatFunc K => v^3) he
    linear_combination (x^6+1)*he₃ + (polIn d)^6 * (polIn n)^3 * h
  have hc := U.isCoprime_num_denom
  have hc' : IsCoprime (n^3) (m^3) := (hc.symm.pow_left (m := 3)).pow_right (n := 3)
  have hdiv : n^3 ∣ a^6+b^6 := hc'.dvd_of_dvd_mul_right ⟨c^6+d^6, by rw [hh, mul_comm]⟩
  obtain ⟨H, hH⟩ := hdiv
  have hn' : n^3 ≠ 0 := pow_ne_zero 3 U.denom_ne_zero
  refine ⟨H, hH.trans (mul_comm _ _), ?_⟩
  apply mul_right_cancel₀ hn'
  rw [← hh, hH]
  ring

set_option maxHeartbeats 2000000 in
lemma bridge (D E : RatFunc K → RatFunc K) (D' E' : Polynomial K → Polynomial K)
    (hD : ∀ (a b : Polynomial K) (_hb : polIn b ≠ 0), D (polIn a / polIn b) = (polIn b * polIn (D' a) - polIn a * polIn (D' b)) / polIn b^2)
    (hE : ∀ (a b : Polynomial K) (_hb : polIn b ≠ 0), E (polIn a / polIn b) = (polIn b * polIn (E' a) - polIn a * polIn (E' b)) / polIn b^2)
    (x y z : RatFunc K) (hx : x^6+1 ≠ 0) (hz : z ≠ 0)
    (a b c d m n H : Polynomial K)
    (ha : polIn a / polIn b = x) (hc : polIn c / polIn d = y)
    (hb : polIn b ≠ 0) (hd : polIn d ≠ 0) (hn : polIn n ≠ 0)
    (hu : polIn m / polIn n = z * polIn d^2 / polIn b^2)
    (hA : a^6+b^6 = H*n^3)
    (hJ : H*n*m^2 ∣ (b*D' a-a*D' b)*(d*E' c-c*E' d)-(b*E' a-a*E' b)*(d*D' c-c*D' d)) :
    ∃ p : Polynomial K, (D x * E y - E x * D y) / ((x^6+1)*z^2) = polIn p := by
  obtain ⟨q, hq⟩ := hJ
  have he : z = (polIn m / polIn n) * polIn b^2 / polIn d^2 := by
    rw [hu]
    field_simp
  have hf : (x^6+1)*z^2 * (polIn b^2*polIn d^4) = polIn (H*n*m^2) := by
    have hmap := congrArg (fun a : Polynomial K => polIn a) hA
    simp only [map_add, map_pow, map_mul] at hmap ⊢
    rw [← ha, he]
    field_simp
    linear_combination polIn m^2 * hmap
  have hq' := congrArg (fun a : Polynomial K => polIn a) hq
  simp only [map_mul, map_sub, map_pow] at hq'
  refine ⟨q*d^2, ?_⟩
  rw [← ha, ← hc, hD a b hb, hE a b hb, hD c d hd, hE c d hd, ha]
  rw [map_mul, map_pow]
  apply (div_eq_iff (mul_ne_zero hx (pow_ne_zero 2 hz))).2
  have hf' : polIn q * ((x^6+1)*z^2) * (polIn b^2*polIn d^4) = polIn q * polIn (H*n*m^2) := by
    rw [mul_assoc, hf]
  simp only [map_mul, map_pow] at hf'
  have hh :
      (polIn b * polIn (D' a) - polIn a * polIn (D' b)) * (polIn d * polIn (E' c) - polIn c * polIn (E' d)) -
        (polIn b * polIn (E' a) - polIn a * polIn (E' b)) * (polIn d * polIn (D' c) - polIn c * polIn (D' d)) =
      (polIn q * polIn d^2 * ((x^6+1)*z^2)) * (polIn b^2 * polIn d^2) := by
    rw [hq']
    linear_combination -hf'
  field_simp
  linear_combination hh

set_option maxHeartbeats 2000000 in
lemma regular (D E : PD (Polynomial K)) (x y z : RatFunc K)
    (h6 : (6 : K) ≠ 0) (h : (x^6+1)*z^3 = y^6+1) (hx : x^6+1 ≠ 0) (hz : z ≠ 0) :
    ∃ p : Polynomial K, D.rat.form E.rat x y z = polIn p := by
  obtain ⟨H,hA,hB⟩ := regular_split x y z h
  let U := z * polIn y.denom ^ 2 / polIn x.denom ^ 2
  have hcast : C (6:K) = 6 := map_natCast C 6
  have hunit : C ((6:K)⁻¹) * 6 = 1 := by
    rw [← hcast, ← map_mul, inv_mul_cancel₀ h6, map_one]
  have hJ := D.regular_aux E x.num x.denom y.num y.denom U.num U.denom H _ hunit
    x.isCoprime_num_denom y.isCoprime_num_denom hA hB
  apply bridge D.rat.d E.rat.d D.d E.d _ _ x y z hx hz x.num x.denom y.num y.denom U.num U.denom H
    x.num_div_denom y.num_div_denom (polIn_nonzero x.denom_ne_zero) (polIn_nonzero y.denom_ne_zero)
    (polIn_nonzero U.denom_ne_zero) U.num_div_denom hA hJ
  · intro a b hb
    rw [D.rat.div _ _ hb, PD.rat_map, PD.rat_map]
  · intro a b hb
    rw [E.rat.div _ _ hb, PD.rat_map, PD.rat_map]

noncomputable def flipPoly : Polynomial K →+* RatFunc K :=
  Polynomial.eval₂RingHom RatFunc.C (RatFunc.X : RatFunc K)⁻¹
@[simp] lemma flipPoly_C (a : K) : flipPoly (C a) = RatFunc.C a := by
  change Polynomial.eval₂ _ _ (C a) = _
  simp
@[simp] lemma flipPoly_X : flipPoly (X : Polynomial K) = RatFunc.X⁻¹ := by
  change Polynomial.eval₂ _ _ X = _
  simp
lemma flipMon (n : ℕ) (a : K) : flipPoly (monomial n a) = RatFunc.C a * (RatFunc.X : RatFunc K)⁻¹ ^ n := by
  change Polynomial.eval₂ RatFunc.C (RatFunc.X : RatFunc K)⁻¹ (monomial n a) = _
  exact Polynomial.eval₂_monomial ..
lemma degree_add_nonpos (u v : RatFunc K) (hu : u.intDegree ≤ 0) (hv : v.intDegree ≤ 0) :
    (u+v).intDegree ≤ 0 := by
  by_cases h₂ : v = 0
  · simpa only [h₂, add_zero] using hu
  by_cases hsum : u + v = 0
  · rw [hsum, RatFunc.intDegree_zero]
  exact le_trans (RatFunc.intDegree_add_le h₂ hsum) (max_le hu hv)
set_option maxHeartbeats 1000000 in
theorem flipPoly_degree (p : Polynomial K) : (flipPoly p).intDegree ≤ 0 := by
  have hx := inv_ne_zero (RatFunc.X_ne_zero (K := K))
  have hh (n : ℕ) : ((RatFunc.X : RatFunc K)⁻¹ ^ n).intDegree = -(n : ℤ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hx) hx, ih]
      simp
      omega
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add]
    exact degree_add_nonpos (flipPoly a) (flipPoly b) ha hb
  | monomial n a =>
    rw [flipMon]
    by_cases ha : a = 0
    · rw [ha, map_zero, zero_mul, RatFunc.intDegree_zero]
    rw [RatFunc.intDegree_mul ((_root_.map_ne_zero RatFunc.C).2 ha) (pow_ne_zero _ hx), RatFunc.intDegree_C, zero_add, hh]
    omega
lemma flipPoly_injective : Function.Injective (flipPoly : Polynomial K →+* RatFunc K) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  induction p using Polynomial.recOnHorner with
  | M0 => rfl
  | MC p a hp0 ha ih =>
    exfalso
    have ht : flipPoly p = -(RatFunc.C a) := by
      simpa only [map_add, flipPoly_C, eq_neg_iff_add_eq_zero] using hp
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hp0
    rw [hq, map_mul, flipPoly_X] at ht
    have hn : flipPoly q ≠ 0 := by
      intro hz
      simp [hz, ha] at ht
    have hd := congrArg RatFunc.intDegree ht
    rw [RatFunc.intDegree_mul (inv_ne_zero RatFunc.X_ne_zero) hn] at hd
    simp at hd
    have := flipPoly_degree q
    omega
  | MX p h ih =>
    rw [map_mul, flipPoly_X] at hp
    simp [ih ((mul_eq_zero.mp hp).resolve_right (inv_ne_zero RatFunc.X_ne_zero))]
noncomputable def flip : RatFunc K →+* RatFunc K := IsFractionRing.lift flipPoly_injective
@[simp] lemma flip_poly (p : Polynomial K) : flip (polIn p) = flipPoly p := IsFractionRing.lift_algebraMap _ _
@[simp] lemma flip_X : flip (RatFunc.X : RatFunc K) = RatFunc.X⁻¹ := (flip_poly (X : Polynomial K)).trans flipPoly_X
@[simp] lemma flip_C (a : K) : flip (RatFunc.C a) = RatFunc.C a := (flip_poly (C a)).trans (flipPoly_C a)

set_option maxHeartbeats 2000000 in
lemma flip_chain (D : PD (RatFunc K)) (c : RatFunc K)
    (hC : ∀ a : K, D.d (RatFunc.C a) = flip c * flip (D.d (RatFunc.C a)))
    (hX : D.d (RatFunc.X⁻¹) = flip c * flip (D.d RatFunc.X)) (x : RatFunc K) :
    D.d (flip x) = flip c * flip (D.d x) := by
  let B := D.lin PD.trivial c 0
  have hh : (jet (RingHom.id _) D).comp flip = jet flip B := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial K))
    apply Polynomial.ringHom_ext
    · intro a
      apply TrivSqZeroExt.ext
      · simp only [RingHom.comp_apply, jet_fst, RingHom.id_apply]
      · change (jet (RingHom.id _) D (flip (RatFunc.C a))).snd = (jet flip B (RatFunc.C a)).snd
        simpa [B, PD.lin, PD.trivial] using hC a
    · apply TrivSqZeroExt.ext
      · simp only [RingHom.comp_apply, jet_fst, RingHom.id_apply]
      · change (jet (RingHom.id _) D (flip RatFunc.X)).snd = (jet flip B RatFunc.X).snd
        simpa [B, PD.lin, PD.trivial] using hX
  have h := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hh x)
  simp only [RingHom.comp_apply, jet_snd, RingHom.id_apply, B, PD.lin, PD.trivial, mul_zero, add_zero, map_mul] at h
  exact h

noncomputable def dt (K : Type*) [Field K] : PD (Polynomial K) := PD.trivial.poly 1
noncomputable def ds (k : Type*) [Field k] : PD (Polynomial (RatFunc k)) := (dt k).rat.poly 0

set_option maxHeartbeats 2000000 in
lemma form_zero {k : Type*} [Field k] (x y z : RatFunc (RatFunc k))
    (h6 : (6 : RatFunc k) ≠ 0) (h : (x^6+1)*z^3 = y^6+1) (hx : x^6+1 ≠ 0) (hz : z ≠ 0) :
    (dt (RatFunc k)).rat.form (ds k).rat x y z = 0 := by
  let D := (dt (RatFunc k)).rat
  let E := (ds k).rat
  let t : RatFunc (RatFunc k) := RatFunc.X
  change D.form E x y z = 0
  have ht : t ≠ 0 := RatFunc.X_ne_zero
  have hD (v) : D.d (flip v) = (-(t^2)⁻¹) * flip (D.d v) := by
    have hc : flip (-t^2) = -(t^2)⁻¹ := by simp only [t, map_neg,map_pow,flip_X,inv_pow]
    rw [← hc]
    apply flip_chain
    · simp [D, dt, PD.trivial]
    · rw [D.inv]
      simp [D, dt, hc, t, div_eq_mul_inv]
  have hE (v) : E.d (flip v) = flip (E.d v) := by
    have hh := flip_chain E 1 (by intro a; simp [E, ds]) (by rw [E.inv]; simp [E, ds]) v
    simpa using hh
  obtain ⟨p, hp⟩ := regular (dt (RatFunc k)) (ds k) x y z h6 h hx hz
  have h' : ((flip x)^6+1)*(flip z)^3 = (flip y)^6+1 := by
    simpa only [map_mul, map_add, map_one, map_pow] using congrArg (fun u => flip u) h
  have hx' : (flip x)^6+1 ≠ 0 := by
    rw [← map_pow, ← map_one flip, ← map_add]
    exact (_root_.map_ne_zero flip).2 hx
  obtain ⟨q,hq⟩ := regular (dt (RatFunc k)) (ds k) (flip x) (flip y) (flip z) h6 h' hx' ((_root_.map_ne_zero flip).2 hz)
  change D.form E x y z = polIn p at hp
  change D.form E (flip x) (flip y) (flip z) = polIn q at hq
  have hh : D.form E (flip x) (flip y) (flip z) = (-(t^2)⁻¹) * flip (D.form E x y z) := by
    unfold PD.form
    rw [hD x, hD y, hE x, hE y]
    simp only [map_div₀, map_mul, map_sub, map_add, map_pow, map_one]
    ring
  rw [hp, flip_poly, hq] at hh
  by_contra hne
  have hp0 : flipPoly p ≠ 0 := by
    intro hpz
    apply hne
    rw [hp, show p = 0 from flipPoly_injective (hpz.trans (map_zero flipPoly).symm), map_zero]
  have htz : -(t^2)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 ht))
  have hdeg := congrArg RatFunc.intDegree hh
  rw [RatFunc.intDegree_polynomial, RatFunc.intDegree_mul htz hp0,
    RatFunc.intDegree_neg, RatFunc.intDegree_inv, pow_two t, RatFunc.intDegree_mul ht ht] at hdeg
  simp [t] at hdeg
  have := flipPoly_degree p
  omega

variable (k : Type*) [Field k]
noncomputable def poly2Equiv : MvPolynomial (Fin 2) k ≃+* Polynomial (Polynomial k) :=
  ((MvPolynomial.finSuccEquiv k 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1)))).toRingEquiv
noncomputable def rational2 : MvPolynomial (Fin 2) k →+* RatFunc (RatFunc k) :=
  (algebraMap (Polynomial (RatFunc k)) (RatFunc (RatFunc k))).comp
    ((Polynomial.mapRingHom (algebraMap (Polynomial k) (RatFunc k))).comp (poly2Equiv k).toRingHom)
lemma rational2_inj : Function.Injective (rational2 k) :=
  (IsFractionRing.injective (Polynomial (RatFunc k)) _).comp
    ((Polynomial.map_injective _ (IsFractionRing.injective (Polynomial k) _)).comp (poly2Equiv k).injective)
lemma rational2_X0 : rational2 k (MvPolynomial.X 0) = RatFunc.X := by
  simp [rational2, poly2Equiv, MvPolynomial.finSuccEquiv_X_zero]
lemma rational2_X1 : rational2 k (MvPolynomial.X 1) = RatFunc.C (RatFunc.X : RatFunc k) := by
  have h : (1 : Fin 2) = (0 : Fin 1).succ := rfl
  change (algebraMap (Polynomial (RatFunc k)) (RatFunc (RatFunc k))) (Polynomial.map (algebraMap (Polynomial k) (RatFunc k))
    ((Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1))) ((MvPolynomial.finSuccEquiv k 1) (MvPolynomial.X 1)))) = _
  rw [h, MvPolynomial.finSuccEquiv_X_succ]
  simp
lemma rational2_C (a : k) : rational2 k (MvPolynomial.C a) = RatFunc.C (RatFunc.C a) := by
  simp [rational2, poly2Equiv, MvPolynomial.finSuccEquiv_apply]
lemma transfer (p : ℕ) [CharP k p] (h2 : p ≠ 2) (h3 : p ≠ 3) : (6 : RatFunc k) ≠ 0 := by
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap RatFunc.C_injective p
  have hp := CharP.char_is_prime_or_zero (RatFunc k) p
  intro hh
  have hd : p ∣ 6 := (CharP.cast_eq_zero_iff (RatFunc k) p 6).mp hh
  rcases hp with hp | rfl
  · have hb := Nat.le_of_dvd (by decide : 0 < 6) hd
    interval_cases p <;> norm_num at *
  · norm_num at hd

set_option maxHeartbeats 2000000 in
lemma surface_extract :
    let A := SurfaceCoordinateRing k
    let P := MvPolynomial (Fin 2) k
    letI : Algebra k (FractionRing A) := ((algebraMap A (FractionRing A)).comp (algebraMap k A)).toAlgebra
    letI : Algebra k (FractionRing P) := ((algebraMap P (FractionRing P)).comp (algebraMap k P)).toAlgebra
    (FractionRing A ≃ₐ[k] FractionRing P) →
    ∃ f : MvPolynomial (Fin 3) k →+* RatFunc (RatFunc k),
      (∀ a, f (MvPolynomial.C a) = RatFunc.C (RatFunc.C a)) ∧
      (f (MvPolynomial.X 0)^6 + 1)* f (MvPolynomial.X 2)^3 = f (MvPolynomial.X 1)^6 + 1 ∧
      f (MvPolynomial.X 0)^6 + 1 ≠ 0 ∧ f (MvPolynomial.X 2) ≠ 0 ∧
      (∃ a b, f a / f b = RatFunc.X) ∧ (∃ a b, f a / f b = RatFunc.C (RatFunc.X : RatFunc k)) := by
  dsimp only
  let A := SurfaceCoordinateRing k
  let P := MvPolynomial (Fin 2) k
  letI : Algebra k (FractionRing A) := ((algebraMap A (FractionRing A)).comp (algebraMap k A)).toAlgebra
  letI : Algebra k (FractionRing P) := ((algebraMap P (FractionRing P)).comp (algebraMap k P)).toAlgebra
  intro e
  let L := IsFractionRing.lift (K := FractionRing P) (rational2_inj k)
  let I := Ideal.span {surfacePolynomial k}
  let toF := L.comp e.toRingHom
  let g := toF.comp (algebraMap A (FractionRing A))
  let f := g.comp (Ideal.Quotient.mk I)
  let ev : MvPolynomial (Fin 3) k →+* k := MvPolynomial.eval (fun i => if i = 2 then 1 else 0)
  have h0 : ev (MvPolynomial.X 0) = 0 := by simp [ev, show (0 : Fin 3) ≠ 2 by decide]
  have h1 : ev (MvPolynomial.X 1) = 0 := by simp [ev, show (1 : Fin 3) ≠ 2 by decide]
  have h2 : ev (MvPolynomial.X 2) = 1 := by simp [ev]
  have hev : ev (surfacePolynomial k) = 0 := by simp [surfacePolynomial, h0, h1, h2]
  have hker : I ≤ RingHom.ker ev := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hev))
  let ev' : A →+* k := Ideal.Quotient.lift I ev (fun a ha => hker ha)
  have hg : Function.Injective g := L.injective.comp (e.injective.comp (IsLocalization.injective (FractionRing A) (le_refl _)))
  have hfrac (i : Fin 2) : ∃ a b, f a / f b = rational2 k (MvPolynomial.X i) := by
    let z := e.symm (algebraMap P (FractionRing P) (MvPolynomial.X i))
    obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj (nonZeroDivisors A) z
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective (b : A)
    have hunit := (IsLocalization.map_units (FractionRing A) b).map toF
    have hz : toF z = rational2 k (MvPolynomial.X i) := by
      change L (e (e.symm _)) = _
      rw [e.apply_symm_apply, IsFractionRing.lift_algebraMap]
    have hh := congrArg toF hab
    simp only [map_mul] at hh
    refine ⟨a', b', (div_eq_iff ?_).2 ?_⟩
    · change toF ((algebraMap A (FractionRing A)) (Ideal.Quotient.mk I b')) ≠ 0
      rw [hb']
      exact hunit.ne_zero
    · change toF ((algebraMap A (FractionRing A)) (Ideal.Quotient.mk I a')) = _ * toF ((algebraMap A (FractionRing A)) (Ideal.Quotient.mk I b'))
      rw [ha', hb', ← hz]
      exact hh.symm
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    have he := e.commutes a
    change e ((algebraMap A (FractionRing A)) ((Ideal.Quotient.mk I) (MvPolynomial.C a))) = (algebraMap P (FractionRing P)) (MvPolynomial.C a) at he
    change L (e ((algebraMap A (FractionRing A)) ((Ideal.Quotient.mk I) (MvPolynomial.C a)))) = _
    rw [he, IsFractionRing.lift_algebraMap, rational2_C]
  · have hf : f (surfacePolynomial k) = 0 := by
      change g (Ideal.Quotient.mk I _) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
    simpa only [surfacePolynomial, map_sub, map_mul, map_pow, map_add, map_one, sub_eq_zero] using hf
  · intro h
    have hh : f (MvPolynomial.X 0 ^ 6 + 1) = f 0 := by simpa only [map_add, map_pow, map_one, map_zero] using h
    have hh' := congrArg ev' (hg hh)
    change ev (MvPolynomial.X 0 ^ 6 + 1) = ev 0 at hh'
    simp [h0] at hh'
  · intro h
    have hh : f (MvPolynomial.X 2) = f 0 := by simpa only [map_zero] using h
    have hh' := congrArg ev' (hg hh)
    change ev (MvPolynomial.X 2) = ev 0 at hh'
    simp [h2] at hh'
  · simpa only [rational2_X0] using hfrac 0
  · simpa only [rational2_X1] using hfrac 1

set_option maxHeartbeats 2000000 in
lemma obstruction (h6 : (6 : RatFunc k) ≠ 0)
    (f : MvPolynomial (Fin 3) k →+* RatFunc (RatFunc k))
    (hC : ∀ a, f (MvPolynomial.C a) = RatFunc.C (RatFunc.C a))
    (h : (f (MvPolynomial.X 0)^6 + 1)* f (MvPolynomial.X 2)^3 = f (MvPolynomial.X 1)^6 + 1)
    (hx : f (MvPolynomial.X 0)^6 + 1 ≠ 0) (hz : f (MvPolynomial.X 2) ≠ 0)
    (ht : ∃ a b, f a / f b = RatFunc.X) (hs : ∃ a b, f a / f b = RatFunc.C (RatFunc.X : RatFunc k)) : False := by
  let F := RatFunc (RatFunc k)
  let D := (dt (RatFunc k)).rat
  let E := (ds k).rat
  let t : F := RatFunc.X
  let s : F := RatFunc.C (RatFunc.X : RatFunc k)
  let x := f (MvPolynomial.X 0)
  let y := f (MvPolynomial.X 1)
  let z := f (MvPolynomial.X 2)
  have h6F : (6 : F) ≠ 0 := by
    rw [← (show RatFunc.C (6 : RatFunc k) = (6 : F) from map_natCast RatFunc.C 6)]
    exact (_root_.map_ne_zero RatFunc.C).2 h6
  have h3F : (3 : F) ≠ 0 := by
    intro hh
    apply h6F
    linear_combination 2 * hh
  have hDt : D.d t = 1 := by simp [D,t,dt]
  have hEt : E.d t = 0 := by simp [E,t,ds]
  have hDs : D.d s = 0 := by simp [D,s,dt,PD.trivial]
  have hEs : E.d s = 1 := by simp [E,s,ds,dt]
  have kill (a b : F) (h₀ : (D.lin E a b).d x = 0) (h₁ : (D.lin E a b).d y = 0) : a = 0 ∧ b = 0 := by
    let B := D.lin E a b
    change B.d x = 0 at h₀
    change B.d y = 0 at h₁
    have h₂ : B.d z = 0 := by
      have hh := congrArg B.d h
      change B.d ((x^6+1)*z^3) = B.d (y^6+1) at hh
      simp only [B.add, B.mul, B.pow, B.one, h₀, h₁, mul_zero, add_zero] at hh
      norm_num at hh
      rcases hh with hh | (hh | hh) | hh
      · exact (hx hh).elim
      · exact (h3F hh).elim
      · exact (hz hh).elim
      · exact hh
    have hall (q : MvPolynomial (Fin 3) k) : B.d (f q) = 0 := by
      have hh : (jet (RingHom.id F) B).comp f = (jet (RingHom.id F) PD.trivial).comp f := by
        apply MvPolynomial.ringHom_ext
        · intro c
          apply TrivSqZeroExt.ext
          · simp only [RingHom.comp_apply, jet_fst]
          · simp [hC, B, PD.lin, PD.trivial, D, E, dt, ds]
        · intro i
          apply TrivSqZeroExt.ext
          · simp only [RingHom.comp_apply, jet_fst]
          · simp only [RingHom.comp_apply, jet_snd, RingHom.id_apply, PD.trivial]
            fin_cases i
            · exact h₀
            · exact h₁
            · exact h₂
      have he := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hh q)
      simpa only [RingHom.comp_apply, jet_snd, RingHom.id_apply, PD.trivial] using he
    have hquot (u v : MvPolynomial (Fin 3) k) : B.d (f u / f v) = 0 := by
      by_cases hv : f v = 0
      · simp [hv]
      rw [B.div _ _ hv, hall, hall]
      simp
    obtain ⟨u,v,hu⟩ := ht
    obtain ⟨r,q,hr⟩ := hs
    have hbt := hquot u v
    have hbs := hquot r q
    change f u / f v = t at hu
    change f r / f q = s at hr
    rw [hu] at hbt
    rw [hr] at hbs
    exact ⟨by simpa [B,PD.lin,hDt,hEt] using hbt, by simpa [B,PD.lin,hDs,hEs] using hbs⟩
  have hj := form_zero x y z h6 h hx hz
  have hj' : D.d x * E.d y - E.d x * D.d y = 0 := by
    exact (div_eq_zero_iff.mp hj).resolve_right (mul_ne_zero hx (pow_ne_zero 2 hz))
  have hxr := kill (E.d x) (-D.d x) (by simp only [PD.lin]; ring) (by simp only [PD.lin]; linear_combination -hj')
  have hyr := kill (E.d y) (-D.d y) (by simp only [PD.lin]; linear_combination hj') (by simp only [PD.lin]; ring)
  have hh := kill 1 0 (by simpa [PD.lin] using hxr.2) (by simpa [PD.lin] using hyr.2)
  exact one_ne_zero hh.1

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_378817.main := by
  intro k _ _ p _ h2 h3
  dsimp only
  rintro ⟨e⟩
  obtain ⟨f,hC,h,hx,hz,ht,hs⟩ := OMA.surface_extract k e
  exact OMA.obstruction k (OMA.transfer k p h2 h3) f hC h hx hz ht hs