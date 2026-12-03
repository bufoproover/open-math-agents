import OMAStatements.S_mo_296160
import Mathlib.Algebra.Field.MinimalAxioms

open Polynomial OMA.S_mo_296160 Matrix QuaternionAlgebra
namespace OMAWork
abbrev M (A : Type) := Matrix (Fin 2) (Fin 2) A
abbrev R (K : Type) := PowerSeries K
abbrev G (K : Type) [Field K] := (M (R K))ˣ
abbrev Q := QuaternionAlgebra P 1 1 X
lemma twoC {A : Type} [Ring A] [CharP A 2] : (2 : A) = 0 := CharP.ofNat_eq_zero A 2
lemma addC {A : Type} [Ring A] [CharP A 2] (x : A) : x + x = 0 := by rw [← two_mul, twoC, zero_mul]
lemma negC {A : Type} [Ring A] [CharP A 2] (x : A) : -x = x := neg_eq_iff_add_eq_zero.mpr (addC x)
lemma cases2 (i : Fin 2) : i=0 ∨ i=1 := by omega
lemma ext2 {K : Type} {A B : M K} (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  apply Matrix.ext; intro i j; rcases cases2 i with rfl|rfl <;> rcases cases2 j with rfl|rfl <;> assumption

lemma ne2 (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert
noncomputable def hp (k : Fin 3) : P := X^4 + (if k=0 then X else if k=1 then X^3 else X^3+X^2+X) + 1
lemma classify (h : P) (hi : Irreducible h) (hd : h.natDegree = 4) : ∃ k : Fin 3, h = hp k := by
  have hl : h.leadingCoeff = 1 := (ne2 _).resolve_left (leadingCoeff_ne_zero.mpr hi.ne_zero)
  have h4 : h.coeff 4 = 1 := by rwa [← hd, coeff_natDegree]
  have hpoly : h = X^4 + C (h.coeff 3)*X^3 + C (h.coeff 2)*X^2 + C (h.coeff 1)*X + C (h.coeff 0) := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow' h (n := 5) (by omega)]
    simp [Finset.sum_range_succ,h4]; ring
  have bad (d : P) (hpos : 0 < d.natDegree) (hlt : d.natDegree < 4) : ¬ d ∣ h := by
    rintro ⟨b,hb⟩
    have db : d ≠ 0 := by rintro rfl; simp at hpos
    have bb : b ≠ 0 := by rintro rfl; exact hi.ne_zero (by simpa using hb)
    have ub := (hi.isUnit_or_isUnit hb).resolve_left (fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega)
    have z := natDegree_eq_zero_of_isUnit ub
    rw [hb,natDegree_mul db bb] at hd
    omega
  have hn0 : h.coeff 0 ≠ 0 := fun hc => bad X (by simp) (by simp) (X_dvd_iff.mpr hc)
  have hc0 : h.coeff 0 = 1 := (ne2 _).resolve_left hn0
  have hn1 : eval 1 h ≠ 0 := by
    intro hc
    have de : (X - C (1 : ZMod 2)).natDegree = 1 := by compute_degree; decide
    exact bad _ (by omega) (by omega) (dvd_iff_isRoot.mpr hc)
  have hn2 : ¬ (X^2+X+1 : P) ∣ h := by
    have d : (X^2+X+1 : P).natDegree = 2 := by compute_degree; decide
    exact bad _ (by omega) (by omega)
  rcases ne2 (h.coeff 3) with e3|e3 <;> rcases ne2 (h.coeff 2) with e2|e2 <;> rcases ne2 (h.coeff 1) with e1|e1 <;>
    simp only [hc0,e3,e2,e1,map_zero, map_one,zero_mul,one_mul,add_zero] at hpoly
  all_goals first
    | exact ⟨0, by simpa [hp] using hpoly⟩
    | exact ⟨1, by simpa [hp] using hpoly⟩
    | exact ⟨2, by simpa [hp,add_assoc] using hpoly⟩
    | exfalso; apply hn1; rw [hpoly]; simp; decide
    | exfalso; apply hn2; rw [hpoly]; refine ⟨X^2+X+1, ?_⟩; linear_combination -(X^3+X^2+X) * (twoC (A := P))

structure F (k : Fin 3) where
  v : Fin 16
  deriving DecidableEq, Fintype

def mask (k : Fin 3) : Nat := ![3,9,15] k
def fmAux (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, a, b => Nat.xor (if b % 2 = 1 then a else 0)
      (fmAux m n (Nat.xor ((a*2)%16) (if 8 ≤ a then m else 0)) (b/2))
def f (k : Fin 3) (a : Nat) : F k := ⟨Fin.ofNat 16 a⟩
instance (k : Fin 3) : Zero (F k) := ⟨f k 0⟩
instance (k : Fin 3) : One (F k) := ⟨f k 1⟩
instance (k : Fin 3) : Add (F k) := ⟨fun a b => f k (Nat.xor a.v b.v)⟩
instance (k : Fin 3) : Neg (F k) := ⟨id⟩
instance (k : Fin 3) : Mul (F k) := ⟨fun a b => f k (fmAux (mask k) 4 a.v b.v)⟩
def fPow {k : Fin 3} (a : F k) : Nat → F k
  | 0 => 1
  | n+1 => a * fPow a n
instance (k : Fin 3) : Inv (F k) := ⟨fun a => fPow a 14⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma fAx (k : Fin 3) :
    (∀ a b c : F k, a + b + c = a + (b + c)) ∧
    (∀ a : F k, 0 + a = a) ∧ (∀ a : F k, -a + a = 0) ∧
    (∀ a b c : F k, a * b * c = a * (b * c)) ∧
    (∀ a b : F k, a * b = b * a) ∧ (∀ a : F k, 1 * a = a) ∧
    (∀ a : F k, a ≠ 0 → a * a⁻¹ = 1) ∧ ((0 : F k)⁻¹ = 0) ∧
    (∀ a b c : F k, a * (b + c) = a * b + a * c) ∧ ((0 : F k) ≠ 1) := by
  fin_cases k <;> decide +kernel
instance (k : Fin 3) : Field (F k) :=
  let a := fAx k
  Field.ofMinimalAxioms _ a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1
    a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.1 ⟨0,1,a.2.2.2.2.2.2.2.2.2⟩
instance (k : Fin 3) : CharP (F k) 2 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr (by
  fin_cases k <;> decide +kernel)
def θ (k : Fin 3) : F k := f k 2
def ω (k : Fin 3) : F k := f k (![6,10,12] k)
lemma finiteInfo (k : Fin 3) : (ω k)^2 = 1 + ω k ∧ θ k ≠ 0 ∧ θ k ≠ 1 ∧
    (θ k + 1)^15 = 1 ∧ (∀ a : F k, a^16 = a) ∧ (θ k)^2 ≠ 1 := by
  fin_cases k <;> decide +kernel

lemma unit_pow_val {A : Type} [Monoid A] (x : Aˣ) (n : Nat) : (↑(x^n) : A) = (↑x : A)^n := (Units.coeHom A).map_pow x n
section
variable {K : Type} [Field K]
noncomputable def c0 : M (R K) →+* M K := (PowerSeries.constantCoeff (R := K)).mapMatrix
noncomputable def mc : M K →+* M (R K) := (PowerSeries.C (R := K)).mapMatrix
noncomputable def dn : G K →* (R K)ˣ := Units.map Matrix.detMonoidHom
lemma dn_det (g : G K) : ((dn g : (R K)ˣ) : R K) = (g : M (R K)).det := rfl
lemma dn_comm (p g : G K) : dn (p*g*p⁻¹*g⁻¹) = 1 := by
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_comm (dn p) (dn g),mul_assoc (dn g),mul_inv_cancel,mul_one,mul_inv_cancel]
lemma c0_smul (r : R K) (A : M (R K)) : c0 (r • A) = PowerSeries.constantCoeff r • c0 A := by
  apply Matrix.ext; intro i j; simp [c0]
lemma shiftM (A : M (R K)) : ∃ B : M (R K), A = mc (c0 A) + (PowerSeries.X : R K) • B := by
  choose b hb using (fun i j => PowerSeries.X_dvd_iff.mpr (show PowerSeries.constantCoeff (A i j - PowerSeries.C (PowerSeries.constantCoeff (A i j))) = 0 by simp))
  refine ⟨b, ?_⟩
  apply Matrix.ext; intro i j; exact eq_add_of_sub_eq' (hb i j)
lemma val_inv_c0 {g : G K} {A B : M K} (hA : c0 (g : M (R K)) = A) (hB : A * B = 1) :
    c0 (↑(g⁻¹) : M (R K)) = B := by
  have h := congrArg c0 (Units.inv_mul g)
  rw [map_mul, hA, map_one] at h
  rw [← mul_one (c0 (↑(g⁻¹) : M (R K))), ← hB, ← mul_assoc, h, one_mul]
lemma word_res (g : Fin 3 → G K) (n : Nat) : c0 (↑((g 0*g 1*g 2)^n) : M (R K)) =
    (c0 (↑(g 0) : M (R K))*c0 (↑(g 1) : M (R K))*c0 (↑(g 2) : M (R K)))^n := by
  simp only [unit_pow_val,Units.val_mul,map_mul,map_pow]
lemma word_det (g : Fin 3 → G K) (n : Nat) : (↑((g 0*g 1*g 2)^n) : M (R K)).det =
    ((↑(g 0) : M (R K)).det*(↑(g 1) : M (R K)).det*(↑(g 2) : M (R K)).det)^n := by
  simp only [unit_pow_val,Units.val_mul,Matrix.det_mul,Matrix.det_pow]
lemma det_pow_u (g : G K) (n : Nat) : (↑(g^n) : M (R K)).det = (↑g : M (R K)).det^n := by
  simp only [unit_pow_val,Matrix.det_pow]

def near (n : Nat) (A B : M (R K)) : Prop := ∃ V : M (R K), A = B + (PowerSeries.X : R K)^n • V
lemma near_entry {n : Nat} {A B : M (R K)} (h : near n A B) (i j : Fin 2) : (PowerSeries.X : R K)^n ∣ A i j - B i j := by
  obtain ⟨V,hV⟩ := h
  exact ⟨V i j, by rw [hV]; simp [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,add_sub_cancel_left]⟩
lemma near_trans {n : Nat} {A B C : M (R K)} : near n A B → near n B C → near n A C := by
  rintro ⟨V,h⟩ ⟨W,h'⟩; exact ⟨W+V, by rw [h,h',smul_add,add_assoc]⟩
lemma near_symm {n : Nat} {A B : M (R K)} : near n A B → near n B A := by
  rintro ⟨V,h⟩; exact ⟨-V, by rw [h,smul_neg,add_neg_cancel_right]⟩
lemma near_mul {n : Nat} {A B : M (R K)} (h : near n A B) (C : M (R K)) : near n (C*A) (C*B) := by
  obtain ⟨V,hV⟩ := h; exact ⟨C*V, by rw [hV,mul_add,Matrix.mul_smul]⟩
lemma near_1 {A B : M (R K)} (h : c0 A = c0 B) : near 1 A B := by
  obtain ⟨V,hV⟩ := shiftM (A-B)
  rw [map_sub,h,sub_self,map_zero,zero_add] at hV
  exact ⟨V, by rw [pow_one]; exact eq_add_of_sub_eq' hV⟩
lemma near_next {n : Nat} {A B V W : M (R K)} (hA : A = 1 + (PowerSeries.X : R K)^n • V)
    (hB : B = 1 + (PowerSeries.X : R K)^n • W) (h : c0 V = c0 W) : near (n+1) A B := by
  obtain ⟨Z,hZ⟩ := near_1 h
  exact ⟨Z, by rw [hA,hB,hZ,pow_one,smul_add,smul_smul,← pow_succ,add_assoc]⟩
lemma det_near (t : R K) (V : M (R K)) : (1 + t • V).det = 1 + t * (V 0 0+V 1 1) + t^2*V.det := by
  simp [Matrix.det_fin_two, Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]; ring
lemma trace_near {n : Nat} (hn : 0 < n) {V : M (R K)} (h : (1 + (PowerSeries.X : R K)^n • V).det=1) :
    c0 V 0 0 + c0 V 1 1 = 0 := by
  rw [det_near] at h
  have hh : (PowerSeries.X : R K)^n * (V 0 0+V 1 1+(PowerSeries.X : R K)^n*V.det) = 0 := by linear_combination h
  have hhh := (mul_eq_zero.mp hh).resolve_left (pow_ne_zero n PowerSeries.X_ne_zero)
  simpa [c0, zero_pow (Nat.ne_of_gt hn)] using congrArg (PowerSeries.constantCoeff (R := K)) hhh
lemma trace_one (A : M (R K)) : PowerSeries.coeff 1 ((1 + (PowerSeries.X : R K) • A).det) = c0 A 0 0 + c0 A 1 1 := by
  rw [det_near]
  simp [PowerSeries.coeff_one_mul,PowerSeries.coeff_X_pow,c0]

variable (H : Subgroup (G K))
def gr (n : Nat) (U : M K) : Prop := ∃ g ∈ H, dn g = 1 ∧ ∃ V : M (R K),
    (g : M (R K)) = 1 + (PowerSeries.X : R K)^n • V ∧ c0 V = U
lemma dense1 (base : ∀ A : M K, A.det = 1 → ∃ g ∈ H, dn g = 1 ∧ c0 (g : M (R K)) = A)
    (layers : ∀ n > 0, ∀ A : M K, A 0 0 + A 1 1 = 0 → gr H n A)
    (n : Nat) (A : M (R K)) (hA : A.det = 1) : ∃ g ∈ H, dn g = 1 ∧ near n A (g : M (R K)) := by
  induction n with
  | zero => exact ⟨1,H.one_mem,map_one _,A-1,by simp⟩
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      have hed : (c0 A).det = 1 := by
        change ((PowerSeries.constantCoeff (R := K)).mapMatrix A).det = 1
        rw [← RingHom.map_det,hA,map_one]
      obtain ⟨g,hg,hd,h⟩ := base (c0 A) hed
      exact ⟨g,hg,hd,near_1 h.symm⟩
    obtain ⟨g,hg,hd,V,hV⟩ := ih
    let B : M (R K) := (↑(g⁻¹) : M (R K)) * A
    let W := (↑(g⁻¹) : M (R K)) * V
    have hB : B = 1 + (PowerSeries.X : R K)^n • W := by
      dsimp [B,W]; rw [hV,mul_add,Matrix.mul_smul,Units.inv_mul]
    have hBdet : B.det = 1 := by
      have hd' : dn g⁻¹ = 1 := by simp [hd]
      dsimp [B]; rw [Matrix.det_mul,hA,mul_one,← dn_det,hd']; rfl
    have hh := trace_near (Nat.pos_of_ne_zero hn) (hB ▸ hBdet)
    obtain ⟨u,hu,hdu,W',hW',rW'⟩ := layers n (Nat.pos_of_ne_zero hn) (c0 W) hh
    have he : near (n+1) B (u : M (R K)) := near_next hB hW' rW'.symm
    refine ⟨g*u,H.mul_mem hg hu,by simp [hd,hdu],?_⟩
    simpa only [B,Units.val_mul,← mul_assoc,Units.mul_inv,one_mul] using near_mul he (g : M (R K))
lemma integrate_det (n : Nat) (hn : n ≠ 0) (A : M (R K)) (t : R K) (ht : IsUnit t)
    (h : (PowerSeries.X : R K)^n ∣ A.det-t) : ∃ B : M (R K), B.det=t ∧ near n A B := by
  have hd : PowerSeries.constantCoeff A.det = PowerSeries.constantCoeff t := by
    have hh := PowerSeries.X_dvd_iff.mp ((dvd_pow_self _ hn).trans h)
    exact sub_eq_zero.mp (by simpa only [map_sub] using hh)
  obtain ⟨u,hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (hd ▸ PowerSeries.isUnit_constantCoeff _ ht : IsUnit (PowerSeries.constantCoeff A.det))
  let s : R K := t * ↑u⁻¹
  let D : M (R K) := !![s,0;0,1]
  have hs : s * A.det = t := by rw [← hu]; simp [s,mul_assoc]
  refine ⟨D*A, by rw [Matrix.det_mul]; simpa [D,det_fin_two_of] using hs, ?_⟩
  have hq : (PowerSeries.X : R K)^n ∣ 1-s := by
    have hq' : (1 : R K)-s = (A.det-t)*↑u⁻¹ := by rw [sub_mul,← hu,Units.mul_inv]
    exact hq' ▸ h.mul_right _
  obtain ⟨v,hv⟩ := hq
  use !![v,0;0,0] * A
  apply eq_add_of_sub_eq'
  rw [← Matrix.smul_mul]
  calc A - D*A = (1-D)*A := by simp [sub_mul]
    _ = _ := by congr 1; apply ext2 <;> simp [D, Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,hv]

def up (b : K) : M K := !![1,b;0,1]
def lo (b : K) : M K := !![1,0;b,1]
def eu (b : K) : M K := !![0,b;0,0]
def el (b : K) : M K := !![0,0;b,0]
def tu (a b : K) : M K := !![a,b;0,a]
def dg (a : K) : M K := !![a,0;0,a⁻¹]
def sw : M K := !![0,1;1,0]
lemma based_of_transv (P₁ : M K → Prop) (mulP : ∀ A B, P₁ A → P₁ B → P₁ (A*B))
    (hup : ∀ b, P₁ (up b)) (hlo : ∀ b, P₁ (lo b)) (A : M K) (hA : A.det=1) : P₁ A := by
  let A' : Matrix.SpecialLinearGroup (Fin 2) K := ⟨A,hA⟩
  refine Matrix.SL2.transvection_induction (fun s => P₁ s.val) ?_ (fun a b => mulP a.val b.val) A'
  intro i j hij b
  rcases cases2 i with rfl|rfl <;> rcases cases2 j with rfl|rfl <;> try exact (hij rfl).elim
  · convert hup b using 1
    apply ext2 <;> simp [Matrix.SpecialLinearGroup.transvection_coe,up,Matrix.single]
  · convert hlo b using 1
    apply ext2 <;> simp [Matrix.SpecialLinearGroup.transvection_coe,lo,Matrix.single]
lemma sw_inv : (sw : M K) * sw = 1 := by
  apply ext2 <;> simp only [sw,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one] <;> simp
lemma dg_inv (a : K) (ha : a ≠ 0) : dg a * dg a⁻¹ = (1 : M K) := by
  apply ext2 <;> simp only [dg,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one] <;> simp [mul_inv_cancel₀ ha,inv_mul_cancel₀ ha]
lemma conj_tu (a b s : K) (hs : s ≠ 0) : dg s * tu a b * dg s⁻¹ = tu a (s^2*b) := by
  have hh : s*a*s⁻¹ = a := by rw [mul_comm s a, mul_assoc, mul_inv_cancel₀ hs, mul_one]
  have hh' : s⁻¹*a*s = a := by rw [mul_comm s⁻¹ a, mul_assoc, inv_mul_cancel₀ hs, mul_one]
  apply ext2 <;> simp only [tu,dg,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one] <;> simp [hh,hh'] <;> ring
lemma conj_up (b s : K) (hs : s ≠ 0) : dg s * up b * dg s⁻¹ = up (s^2*b) := conj_tu 1 b s hs
lemma up_add (b c : K) : up b * up c = up (b+c) := by
  apply ext2 <;> simp only [up,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one] <;> simp [add_comm]
lemma conj_swap (b : K) : (sw : M K) * up b * sw = lo b := by
  apply ext2 <;> simp only [up,lo,sw,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one] <;> simp
lemma conj_eu (b : K) : (sw : M K) * eu b * sw = el b := by
  apply ext2 <;> simp only [sw,eu,el,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one] <;> simp
lemma diag_sum (a b c : K) : (tu a 0 + eu b) + el c = !![a,b;c,a] := by simp [tu,eu,el]

variable [CharP K 2]
instance : CharP (R K) 2 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr (by
  have h : ((2:ℕ):K)=0 := twoC
  simpa only [map_natCast,map_zero] using congrArg (PowerSeries.C (R := K)) h)
lemma up_inv (b : K) : up b * up b = (1 : M K) := by rw [up_add,addC]; simp [up,Matrix.one_fin_two]
lemma lo_inv (b : K) : lo b * lo b = (1 : M K) := by
  apply ext2 <;> simp only [lo,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one] <;> simp [addC]
lemma conj_lo_eu (b : K) : lo 1 * eu b * lo 1 + eu b + el b = tu b 0 := by
  apply ext2 <;> simp only [lo,eu,el,tu,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one] <;> simp [addC]
lemma add_tu (a b c : K) : tu a b + tu a c = eu (b+c) := by apply ext2 <;> simp [tu,eu,addC]
lemma seed_formula (A : M K) (s : K) : A - up s * A * up s = tu (s*A 1 0) (s*(A 0 0+A 1 1)+s^2*A 1 0) := by
  apply ext2 <;> simp only [up,tu,Matrix.mul_apply,Fin.sum_univ_two,Matrix.sub_apply,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,sub_eq_add_neg,negC] <;>
    ring_nf <;> simp [twoC]
lemma step_formula (A : M K) : A * eu 1 - eu 1 * A = tu (A 1 0) (A 0 0 + A 1 1) := by
  apply ext2 <;> simp only [eu,tu,Matrix.mul_apply,Fin.sum_univ_two,Matrix.sub_apply,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,sub_eq_add_neg,negC] <;> simp
lemma norm1_base (base : ∀ A : M K, A.det = 1 → ∃ g ∈ H, c0 (g : M (R K)) = A)
    (q : K) (hq : q ≠ 0) (hqq : q^2 ≠ 1) (A : M K) (hA : A.det = 1) :
    ∃ g ∈ H, dn g = 1 ∧ c0 (g : M (R K)) = A := by
  obtain ⟨g,hg,rg⟩ := base (dg q) (by simp [dg,det_fin_two_of, mul_inv_cancel₀ hq])
  obtain ⟨w,hw,rw'⟩ := base sw (by simp [sw,det_fin_two_of,negC])
  have hupper (b : K) : ∃ u ∈ H, dn u = 1 ∧ c0 (u : M (R K)) = up b := by
    let a := b/(q^2-1)
    obtain ⟨u,hu,ru⟩ := base (up a) (by simp [up,det_fin_two_of])
    refine ⟨g*u*g⁻¹*u⁻¹,H.mul_mem (H.mul_mem (H.mul_mem hg hu) (H.inv_mem hg)) (H.inv_mem hu), dn_comm _ _,?_⟩
    simp only [Units.val_mul,map_mul,rg,ru,val_inv_c0 rg (dg_inv q hq),val_inv_c0 ru (up_inv a),conj_up _ _ hq,up_add]
    congr 1
    calc q^2*a+a = (q^2-1)*a := by rw [sub_mul,sub_eq_add_neg,one_mul,negC]
      _ = b := mul_div_cancel₀ _ (sub_ne_zero.mpr hqq)
  have hlower (b : K) : ∃ u ∈ H, dn u = 1 ∧ c0 (u : M (R K)) = lo b := by
    obtain ⟨u,hu,du,ru⟩ := hupper b
    refine ⟨w*u*w⁻¹,H.mul_mem (H.mul_mem hw hu) (H.inv_mem hw),by simp [du],?_⟩
    simp only [Units.val_mul,map_mul,rw',ru,val_inv_c0 rw' sw_inv,conj_swap]
  apply based_of_transv (fun A => ∃ g ∈ H, dn g = 1 ∧ c0 (g : M (R K)) = A) _ hupper hlower A hA
  rintro A₁ A₂ ⟨u,hu,du,ru⟩ ⟨v,hv,dv,rv⟩
  exact ⟨u*v,H.mul_mem hu hv,by simp [du,dv],by simp only [Units.val_mul,map_mul,ru,rv]⟩

lemma gr_add {n : Nat} (hn : 0 < n) {A B : M K} (ha : gr H n A) (hb : gr H n B) : gr H n (A+B) := by
  obtain ⟨g,hg,dg,V,hV,rV⟩ := ha
  obtain ⟨g',hg',dg',W,hW,rW⟩ := hb
  refine ⟨g*g',H.mul_mem hg hg',by simp [dg,dg'], V+W+(PowerSeries.X : R K)^n • (V*W), ?_, ?_⟩
  · rw [Units.val_mul,hV,hW]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    abel
  · simp [c0_smul, zero_pow (Nat.ne_of_gt hn), rV, rW]
lemma gr_conj {n : Nat} {V A B : M K} (hV : gr H n V) {p : G K} (hp : p ∈ H)
    (hA : c0 (p : M (R K)) = A) (hB : A*B=1) : gr H n (A*V*B) := by
  obtain ⟨g,hg,dg,W,hw,rw'⟩ := hV
  refine ⟨p*g*p⁻¹,H.mul_mem (H.mul_mem hp hg) (H.inv_mem hp), by simp [dg], (p : M (R K))*W*↑(p⁻¹), ?_, ?_⟩
  · simp only [Units.val_mul,hw,mul_add, mul_one,add_mul, Matrix.mul_smul,Matrix.smul_mul,Units.mul_inv]
  · rw [map_mul,map_mul,hA,rw',val_inv_c0 hA hB]
lemma comm_core {n : Nat} {p g : G K} (hp : p ∈ H) (hg : g ∈ H) {D : M (R K)}
    (he : (p : M (R K))*↑g-↑g*↑p = (PowerSeries.X : R K)^n • D) :
    gr H n (c0 (D * ((p⁻¹ : G K) : M (R K)) * ((g⁻¹ : G K) : M (R K)))) := by
  let W : M (R K) := D * ((p⁻¹ : G K) : M (R K)) * ((g⁻¹ : G K) : M (R K))
  change gr H n (c0 W)
  refine ⟨p*g*p⁻¹*g⁻¹,H.mul_mem (H.mul_mem (H.mul_mem hp hg) (H.inv_mem hp)) (H.inv_mem hg),
    dn_comm p g, W, ?_, Eq.refl (c0 W)⟩
  apply eq_add_of_sub_eq'
  change (p : M (R K)) * (g : M (R K)) * ((p⁻¹ : G K) : M (R K)) * ((g⁻¹ : G K) : M (R K)) - 1 = _
  calc _ = ((p : M (R K))*↑g-↑g*↑p) * ((p⁻¹ : G K) : M (R K)) * ((g⁻¹ : G K) : M (R K)) := by
          rw [sub_mul,sub_mul,mul_assoc (g : M (R K)) _ _, Units.mul_inv, mul_one, Units.mul_inv]
       _ = _ := by rw [he,Matrix.smul_mul,Matrix.smul_mul]
lemma c0_near {n : Nat} (hn : 0 < n) {g : G K} {V : M (R K)}
    (h : (g : M (R K)) = 1 + (PowerSeries.X : R K)^n • V) : c0 (g : M (R K)) = 1 := by
  simp [h,c0_smul,zero_pow (Nat.ne_of_gt hn)]
lemma comm_gr {n m : Nat} (hn : 0 < n) (hm : 0 < m) {p g : G K} (hp : p ∈ H) (hg : g ∈ H)
    {U V : M (R K)} (hu : (p : M (R K)) = 1 + (PowerSeries.X : R K)^n • U)
    (hv : (g : M (R K)) = 1 + (PowerSeries.X : R K)^m • V) : gr H (n+m) (c0 U * c0 V - c0 V * c0 U) := by
  have eq1 : (p : M (R K))*↑g-↑g*↑p = (PowerSeries.X : R K)^(n+m) • (U*V-V*U) := by
    rw [hu,hv]
    simp only [add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_add,smul_sub,Nat.add_comm m n]
    abel
  simpa only [map_mul,map_sub,val_inv_c0 (c0_near hn hu) (one_mul (1 : M K)),
    val_inv_c0 (c0_near hm hv) (one_mul (1 : M K)),mul_one] using comm_core H hp hg eq1
lemma comm_seed {p g : G K} (hp : p ∈ H) (hg : g ∈ H) {V : M (R K)}
    (hpv : (p : M (R K)) = 1 + (PowerSeries.X : R K)^1 • V) {A B : M K}
    (hA : c0 (g : M (R K)) = A) (hB : A*B=1) : gr H 1 (c0 V - A*c0 V*B) := by
  have eq1 : (p : M (R K))*↑g-↑g*↑p = (PowerSeries.X : R K)^1 • (V*↑g-↑g*V) := by
    rw [hpv]; simp [add_mul,mul_add,smul_sub]
  simpa only [map_mul,map_sub,hA,val_inv_c0 hA hB,
    val_inv_c0 (c0_near (by decide) hpv) (one_mul (1 : M K)),mul_one,one_mul,sub_mul,mul_assoc,hB] using comm_core H hp hg eq1
lemma gr_spanning (base : ∀ A : M K, A.det = 1 → ∃ g ∈ H, c0 (g : M (R K)) = A)
    (q : K) (hq : q ≠ 0) (hqq : q^2 ≠ 1) (sqrt : ∀ a : K, ∃ s : K, s^2 = a)
    {n : Nat} (hn : 0 < n) {a b : K} (hb : b ≠ 0) (hh : gr H n (tu a b)) :
    ∀ A : M K, A 0 0 + A 1 1 = 0 → gr H n A := by
  have liftD (s : K) (hs : s ≠ 0) := base (dg s) (by simp [dg, det_fin_two_of, mul_inv_cancel₀ hs])
  obtain ⟨g,hg,rg⟩ := liftD q hq
  have f1 := gr_conj H hh hg rg (dg_inv q hq)
  rw [conj_tu a b q hq] at f1
  have fl := gr_add H hn hh f1
  rw [add_tu] at fl
  let t := b+q^2*b
  change gr H n (eu t) at fl
  have ht : t ≠ 0 := by
    change b+q^2*b ≠ 0
    rw [show b+q^2*b = (1+q^2)*b by ring, show 1+q^2 = q^2-1 by simp [sub_eq_add_neg,negC,add_comm]]
    exact mul_ne_zero (sub_ne_zero.mpr hqq) hb
  have allU (x : K) : gr H n (eu x) := by
    by_cases hx : x = 0
    · subst x; exact ⟨1,H.one_mem,by simp,0,by simp,by apply ext2 <;> simp [eu]⟩
    obtain ⟨s,hs⟩ := sqrt (x/t)
    have hs' : s ≠ 0 := by
      intro h; rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at hs
      exact div_ne_zero hx ht hs.symm
    obtain ⟨g,hg,rg⟩ := liftD s hs'
    have e : dg s * eu t * dg s⁻¹ = eu x := by
      change dg s * tu 0 t * dg s⁻¹ = tu 0 x
      rw [conj_tu _ _ _ hs',hs,div_mul_cancel₀ _ ht]
    simpa only [e] using gr_conj H fl hg rg (dg_inv s hs')
  obtain ⟨v,hv,rv⟩ := base sw (by simp [sw,det_fin_two_of,negC])
  have allL (x : K) : gr H n (el x) := by simpa only [conj_eu] using gr_conj H (allU x) hv rv sw_inv
  obtain ⟨w,hw,rw'⟩ := base (lo 1) (by simp [lo,det_fin_two_of])
  have allD (x : K) : gr H n (tu x 0) := by
    have j1 := gr_conj H (allU x) hw rw' (lo_inv 1)
    simpa only [conj_lo_eu] using gr_add H hn (gr_add H hn j1 (allU x)) (allL x)
  intro A hA
  have hh' : A 1 1 = A 0 0 := by
    calc A 1 1 = -(A 0 0) := eq_neg_of_add_eq_zero_right (by simpa only [add_comm] using hA)
         _ = A 0 0 := negC _
  have hx := gr_add H hn (gr_add H hn (allD (A 0 0)) (allU (A 0 1))) (allL (A 1 0))
  rw [diag_sum] at hx
  convert hx using 1
  apply ext2 <;> simp [hh']
lemma layers_all (base : ∀ A : M K, A.det = 1 → ∃ g ∈ H, c0 (g : M (R K)) = A)
    (q : K) (hq : q ≠ 0) (hq1 : q ≠ 1) (hqq : q^2 ≠ 1) (sqrt : ∀ a : K, ∃ s : K, s^2 = a)
    {p : G K} (hp : p ∈ H) {U : M (R K)} (hpU : (p : M (R K)) = 1 + (PowerSeries.X : R K)^1 • U)
    (ht : c0 U 0 0 + c0 U 1 1 ≠ 0) : ∀ n > 0, ∀ A : M K, A 0 0 + A 1 1 = 0 → gr H n A := by
  have init : ∀ A : M K, A 0 0+A 1 1 = 0 → gr H 1 A := by
    let t := c0 U 0 0 + c0 U 1 1
    let c := c0 U 1 0
    have hex : ∃ s : K, s*t+s^2*c ≠ 0 := by
      by_cases h : t+c=0
      · have he : c=t := (eq_neg_of_add_eq_zero_right (by simpa only [add_comm] using h)).trans (negC _)
        refine ⟨q,?_⟩
        rw [he,show q*t+q^2*t=q*t*(1+q) by ring]
        exact mul_ne_zero (mul_ne_zero hq ht) (by simpa [sub_eq_add_neg,negC,add_comm] using sub_ne_zero.mpr hq1)
      · exact ⟨1,by simpa using h⟩
    obtain ⟨s,hs⟩ := hex
    obtain ⟨v,hv,rv⟩ := base (up s) (by simp [up,det_fin_two_of])
    have hseed := comm_seed H hp hv hpU rv (up_inv s)
    rw [seed_formula] at hseed
    exact gr_spanning H base q hq hqq sqrt (by decide) hs hseed
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; exact init
    have hpos := Nat.pos_of_ne_zero h
    obtain ⟨v,hv,_,V,hV,rV⟩ := ih hpos (eu 1) (by simp [eu])
    have hs := comm_gr H (by decide) hpos hp hv hpU hV
    rw [rV,step_formula,Nat.add_comm] at hs
    exact gr_spanning H base q hq hqq sqrt hn ht hs
end

section
variable {K : Type} [Field K]
noncomputable def tv (t : K) : R K := PowerSeries.C t + PowerSeries.X
@[simp] lemma tv_c1 (t : K) : PowerSeries.coeff 1 (tv t) = 1 := by simp [tv]
@[simp] lemma tv_const (t : K) : PowerSeries.constantCoeff (tv t) = t := by simp [tv]
lemma tv_unit (t : K) (ht : t ≠ 0) : IsUnit (tv t) := by
  rw [PowerSeries.isUnit_iff_constantCoeff,tv_const]; exact isUnit_iff_ne_zero.mpr ht
lemma c1_pow (x : R K) (n : Nat) : PowerSeries.coeff 1 (x^(n+1)) = ((n : K)+1)*PowerSeries.coeff 1 x*(PowerSeries.constantCoeff x)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ x (n+1),PowerSeries.coeff_one_mul,ih,map_pow,Nat.cast_succ,pow_succ]; ring
variable [CharP K 2]
lemma pow_trace (t : K) (ht : t ≠ 0) (n : Nat) (hodd : Odd (n+1)) : PowerSeries.coeff 1 ((tv t)^(n+1)) ≠ 0 := by
  rw [c1_pow,tv_c1,tv_const,mul_one]
  apply mul_ne_zero _ (pow_ne_zero _ ht)
  intro h
  have h' : (2 : ℕ) ∣ n+1 := (CharP.cast_eq_zero_iff K 2 _).mp (by simpa using h)
  obtain ⟨m,hm⟩ := hodd; obtain ⟨j,hj⟩ := h'; omega
lemma seed_word (H : Subgroup (G K)) (g : Fin 3 → G K) (x : Fin 3 → M K)
    (t : K) (ht : t ≠ 0) (hg : ∀ i, g i ∈ H) (gd : ∀ i, (g i : M (R K)).det = (tv t)^15)
    (gr' : ∀ i, c0 (g i : M (R K)) = x i) (n m : Nat)
    (hn : (15+15+15)*n=m+1) (hm : Odd (m+1)) (hx : (x 0*x 1*x 2)^n=1) :
    ∃ p ∈ H, ∃ U : M (R K), (p : M (R K)) = 1+(PowerSeries.X : R K)^1 • U ∧ c0 U 0 0+c0 U 1 1 ≠ 0 := by
  let p : G K := (g 0*g 1*g 2)^n
  have pm : p ∈ H := H.pow_mem (H.mul_mem (H.mul_mem (hg 0) (hg 1)) (hg 2)) n
  have pr : c0 (p : M (R K))=1 := by
    refine (word_res g n).trans ?_
    rw [gr' 0,gr' 1,gr' 2,hx]
  have pd : (p : M (R K)).det = (tv t)^(m+1) := by
    refine (word_det g n).trans ?_
    rw [gd 0,gd 1,gd 2,← pow_add,← pow_add,← pow_mul,hn]
  obtain ⟨U,hU⟩ := shiftM (p : M (R K))
  rw [pr,map_one] at hU
  refine ⟨p,pm,U,by simpa only [pow_one] using hU,?_⟩
  have j : PowerSeries.coeff 1 ((p : M (R K)).det) ≠ 0 := by rw [pd]; exact pow_trace _ ht _ hm
  rw [hU,trace_one] at j
  exact j
lemma clear_exp (t : R K) (ht : PowerSeries.constantCoeff t ^ 15 = 1) (l : Nat) : (PowerSeries.X : R K)^l ∣ t^(15*2^l)-1 := by
  have main (n : Nat) : (PowerSeries.X : R K)^(n+1) ∣ t^(15*2^n)-1 := by
    induction n with
    | zero => simp [PowerSeries.X_dvd_iff,ht]
    | succ n ih =>
      rw [pow_succ (2:ℕ) n,← mul_assoc,pow_mul]
      have eq (v : R K) : v^2-1 = (v-1)^2 := by linear_combination (v-1) * (twoC (A := R K))
      rw [eq]
      apply dvd_trans (pow_dvd_pow _ (show n+1+1 ≤ (n+1)*2 by omega))
      rw [pow_mul]; exact pow_dvd_pow_of_dvd ih 2
  exact (pow_dvd_pow (PowerSeries.X : R K) (Nat.le_succ l)).trans (main l)

def zhom : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
noncomputable def ev0 (t : K) : P →+* K := eval₂RingHom zhom t
noncomputable def ev (t : K) : P →+* R K := eval₂RingHom (PowerSeries.C.comp zhom) (tv t)
@[simp] lemma evX (t : K) : ev t X = tv t := eval₂_X _ _
@[simp] lemma evC (t : K) (a : ZMod 2) : ev t (C a) = PowerSeries.C (zhom a) := eval₂_C _ _
@[simp] lemma ev0X (t : K) : ev0 t X = t := eval₂_X _ _
@[simp] lemma ev0C (t : K) (a : ZMod 2) : ev0 t (C a) = zhom a := eval₂_C _ _
lemma ev0_eq (t : K) (p : P) : PowerSeries.constantCoeff (ev t p) = ev0 t p := by
  change ((PowerSeries.constantCoeff (R := K)).comp (ev t)) p = ev0 t p
  congr 1; apply Polynomial.ringHom_ext <;> simp
lemma ev_ker {t : K} {h : P} (hi : Irreducible h) (hr : ev0 t h = 0) (a : P) : ev0 t a = 0 ↔ h ∣ a := by
  constructor
  · intro ha
    rcases dvd_or_isCoprime h a hi with hh | ⟨x,y,hx⟩
    · exact hh
    · have ee := congrArg (ev0 t) hx; simp [ha,hr] at ee
  · rintro ⟨b,rfl⟩; simp [hr]
lemma ev_simple {t : K} {h : P} (hr : ev0 t h = 0) (hs : PowerSeries.coeff 1 (ev t h) ≠ 0) : ∃ u : R K, IsUnit u ∧ ev t h = PowerSeries.X * u := by
  have hh : (PowerSeries.X : R K) ∣ ev t h := PowerSeries.X_dvd_iff.mpr (by rwa [ev0_eq])
  obtain ⟨u,hu⟩ := hh
  refine ⟨u,PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ?_),hu⟩
  rwa [hu,PowerSeries.coeff_one_mul,PowerSeries.constantCoeff_X,PowerSeries.coeff_one_X,one_mul,mul_zero,add_zero] at hs
set_option maxHeartbeats 1000000 in
lemma ev_dvd_ind {t : K} {h : P} (ker : ∀ a, ev0 t a = 0 ↔ h ∣ a)
    (hs : ∃ u : R K, IsUnit u ∧ ev t h = PowerSeries.X * u) (l : Nat) (a : P) :
    (PowerSeries.X : R K)^l ∣ ev t a ↔ h^l ∣ a := by
  obtain ⟨u,hu,hue⟩ := hs
  constructor
  · induction l generalizing a with
    | zero => simp
    | succ l ih =>
      intro hx
      have hz : (PowerSeries.X : R K) ∣ ev t a := (dvd_pow_self (PowerSeries.X : R K) (Nat.succ_ne_zero l)).trans hx
      rw [PowerSeries.X_dvd_iff, ev0_eq] at hz
      obtain ⟨b,rfl⟩ := (ker a).mp hz
      rw [map_mul,hue,mul_assoc,pow_succ',mul_dvd_mul_iff_left PowerSeries.X_ne_zero] at hx
      have hh : (PowerSeries.X : R K)^l ∣ ev t b := (hu.dvd_mul_left).mp hx
      rw [pow_succ']; exact mul_dvd_mul_left h (ih _ hh)
  · rintro ⟨b,rfl⟩
    rw [map_mul,map_pow,hue,mul_pow,mul_assoc]; exact dvd_mul_right _ _
end

lemma hroot (k : Fin 3) : ev0 (θ k) (hp k) = 0 := by
  fin_cases k <;> simp [hp] <;> decide +kernel
lemma hder (k : Fin 3) : PowerSeries.coeff 1 (ev (θ k) (hp k)) ≠ 0 := by
  fin_cases k <;> simp [hp]
  all_goals rw [c1_pow _ 3]
  all_goals try rw [c1_pow _ 2]
  all_goals try rw [c1_pow _ 1]
  all_goals simp only [tv_c1,tv_const]
  all_goals decide +kernel

noncomputable def T : P := X+1
noncomputable def qn (q : Q) : P := normForm q.re q.imI q.imJ q.imK
lemma norm_eq (q : Q) : (q * star q).re = qn q := by
  simp [qn,normForm,negC]
  linear_combination -X*q.imK^2*(twoC (A := P))
lemma qn_mul (p q : Q) : qn (p*q) = qn p*qn q := by
  have h : (p*q)*star (p*q) = ((qn p*qn q : P) : Q) := by
    rw [star_mul, mul_assoc, ← mul_assoc q, mul_star_eq_coe, norm_eq,
      coe_commutes, ← mul_assoc, mul_star_eq_coe, norm_eq, ← coe_mul]
  simpa only [norm_eq, re_coe] using congrArg QuaternionAlgebra.re h
noncomputable def q0 (q : Q) : Prop := eval 0 q.re = 1 ∧ eval 0 q.imI = 0
lemma q0_mul {p q : Q} (hp : q0 p) (hq : q0 q) : q0 (p*q) := by
  obtain ⟨a,b⟩ := hp; obtain ⟨c,d⟩ := hq; simp [q0,eval_add,eval_sub,eval_mul,a,b,c,d]
lemma q0_star {q : Q} (hq : q0 q) : q0 (star q) := by
  obtain ⟨a,b⟩ := hq; simp [q0,eval_add,eval_neg,a,b]
lemma q0_T (n : Nat) : q0 ((T^n : P) : Q) := by
  simp only [q0,re_coe,imI_coe]; simp [T,eval_pow,eval_add]
lemma qn_star (q : Q) : qn (star q) = qn q := by rw [← norm_eq, star_star, star_comm_self', norm_eq]
lemma qn_scalar (p : P) : qn (p : Q) = p^2 := by simp [qn,normForm]

section
variable {A : Type} [CommRing A] (e : P →+* A) (w : A)
noncomputable def qm (q : Q) : M A := !![e q.re+w*e q.imI, e q.imJ+w*e q.imK;
    e X*(e q.imJ+(1-w)*e q.imK), e q.re+(1-w)*e q.imI]
lemma qm_mul (hw : w^2 = 1+w) (p q : Q) : qm e w (p*q) = qm e w p * qm e w q := by
  rcases p with ⟨a,b,c,d⟩; rcases q with ⟨aa,bb,cc,dd⟩
  apply ext2 <;> simp only [qm,mk_mul_mk,one_mul,map_add,map_sub,map_mul,
      Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  · linear_combination (-(e b*e bb)+e X*e d*e dd)*hw
  · linear_combination (-(e b*e dd)+e d*e bb)*hw
  · linear_combination (e X*(-e b*e dd+e d*e bb))*hw
  · linear_combination (-(e b*e bb)+e X*e d*e dd)*hw
noncomputable def qhom (hw : w^2 = 1+w) : Q →+* M A where
  toFun := qm e w
  map_mul' := qm_mul e w hw
  map_zero' := by apply ext2 <;> simp [qm]
  map_one' := by simp [qm,Matrix.one_fin_two]
  map_add' p q := by apply ext2 <;> simp [qm,Matrix.add_apply] <;> ring
lemma qm_scalar (p : P) (q : Q) : qm e w ((p : Q)*q) = e p • qm e w q := by
  apply ext2 <;> simp [qm,QuaternionAlgebra.coe_mul_eq_smul,Matrix.smul_apply,smul_eq_mul] <;> ring
lemma qm_coe (p : P) : qm e w (p : Q) = e p • (1 : M A) := by
  apply ext2 <;> simp [qm,Matrix.smul_apply,Matrix.one_fin_two]
lemma qm_det [CharP A 2] (hw : w^2 = 1+w) (q : Q) : (qm e w q).det = e (qn q) := by
  simp [qm,qn,normForm,det_fin_two_of,sub_eq_add_neg,negC]
  linear_combination (e q.imI^2+e X*e q.imK^2) * hw +
    (e q.re*w*e q.imI+e X*e q.imJ*w*e q.imK+(e q.imI^2+e X*e q.imK^2)*w) * (twoC (A := A))
lemma qm_dvd [CharP A 2] (hx : IsUnit (e X)) (m : A) (q : Q) (h : ∀ i j, m ∣ qm e w q i j) :
    (m ∣ e q.re) ∧ (m ∣ e q.imI) ∧ (m ∣ e q.imJ) ∧ (m ∣ e q.imK) := by
  have a : m ∣ e q.re+w*e q.imI := by simpa [qm] using h 0 0
  have b : m ∣ e q.re+(1-w)*e q.imI := by simpa [qm] using h 1 1
  have c : m ∣ e q.imJ+w*e q.imK := by simpa [qm] using h 0 1
  have d : m ∣ e q.imJ+(1-w)*e q.imK := hx.dvd_mul_left.mp (by simpa [qm] using h 1 0)
  have sum (x y : A) : (x+w*y)+(x+(1-w)*y) = y := by linear_combination x*(twoC (A := A))
  have hb := dvd_add a b; rw [sum] at hb
  have hd := dvd_add c d; rw [sum] at hd
  exact ⟨by simpa using dvd_sub a (hb.mul_left w),hb,by simpa using dvd_sub c (hd.mul_left w),hd⟩
noncomputable def glob (hw : w^2=1+w) : Subgroup (M A)ˣ where
  carrier := {g | ∃ q : Q, ∃ s r : Nat, q0 q ∧ qn q = T^r ∧ (e T)^s • (g : M A) = qm e w q}
  one_mem' := by
    refine ⟨1,0,0,by simp [q0],by simp [qn,normForm],?_⟩
    simp only [pow_zero,one_smul,Units.val_one]
    exact (qhom e w hw).map_one.symm
  mul_mem' := by
    rintro g g' ⟨q,s,r,hq,hr,he⟩ ⟨q',s',r',hq',hr',he'⟩
    refine ⟨q*q',s+s',r+r',q0_mul hq hq',by rw [qn_mul,hr,hr',pow_add],?_⟩
    rw [qm_mul e w hw,← he,← he',Units.val_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_add]
  inv_mem' := by
    rintro g ⟨q,s,r,hq,hr,he⟩
    refine ⟨((T^s : P) : Q)*star q,r,s*2+r,q0_mul (q0_T _) (q0_star hq),?_ ,?_⟩
    · rw [qn_mul,qn_scalar,qn_star,hr,← pow_mul,pow_add]
    · have hs : (e T)^s • ((g : M A) * qm e w (star q)) = (e T)^r • (1 : M A) := by
        rw [← Matrix.smul_mul,he,← qm_mul e w hw,mul_star_eq_coe,norm_eq,hr,qm_coe,map_pow]
      have hs' := congrArg (fun B : M A => (↑(g⁻¹) : M A) * B) hs
      change (↑(g⁻¹) : M A) * ((e T)^s • ((g : M A) * qm e w (star q))) =
        (↑(g⁻¹) : M A) * ((e T)^r • (1 : M A)) at hs'
      rw [Matrix.mul_smul,Matrix.mul_smul,← mul_assoc,Units.inv_mul,one_mul,mul_one] at hs'
      rw [qm_scalar,map_pow,hs']
lemma global_unit [CharP A 2] (hw : w^2=1+w) (ht : IsUnit (e T)) (q : Q) (r : ℕ) (h0 : q0 q) (hn : qn q = T^r) :
    ∃ g ∈ glob e w hw, (g : M A) = qm e w q ∧ (g : M A).det = (e T)^r := by
  have de : (qm e w q).det = (e T)^r := by rw [qm_det e w hw,hn,map_pow]
  obtain ⟨g,rg⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (de ▸ ht.pow r : IsUnit (qm e w q).det)
  exact ⟨g,⟨q,0,r,h0,hn,by simpa⟩,rg,rg.symm ▸ de⟩
end

noncomputable def qg (i : Fin 3) : Q := ![⟨1,0,1,0⟩,⟨1,0,0,1⟩,⟨1,0,1,1⟩] i
lemma qg_good (i : Fin 3) : q0 (qg i) ∧ qn (qg i) = T := by
  fin_cases i <;> simp [qg,q0,qn,normForm,T,addC,add_comm]
def gw (k i : Fin 3) : M (F k) :=
  let w := ω k
  let u := ![1,w,w+1] i
  let v := ![1,w+1,w] i
  let s := (θ k + 1)^7
  !![s,s*u;s*(θ k)*v,s]
def wUp (k : Fin 3) : List (Fin 3) := ![[1,2,1,2,1],[1,2,1,2,1,2,1,2,1,2,1],[1,2,1,2,1,2,1]] k
def wDg (k : Fin 3) : List (Fin 3) := ![[0,1,0,1,2,1,0,1,2,0,2,0,2],[0,1,2,0,1,2,0,2,0,2,0,2,1],[0,2,1,2,1,0,2,0,2,1]] k
def wSw (k : Fin 3) : List (Fin 3) := ![[1,0,2,0,1,0,2,0,1],[1,2,0,2,0,2,1,0,2,1,2],[0,1,2,0,1,0,2,1,0]] k
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma words (k : Fin 3) : ((wUp k).map (gw k)).prod = up 1 ∧
  ((wDg k).map (gw k)).prod = dg (θ k) ∧ ((wSw k).map (gw k)).prod = sw := by
  fin_cases k <;> decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma oddword (k : Fin 3) : (gw k 0 * gw k 1 * gw k 2)^255 = 1 := by fin_cases k <;> decide +kernel
def sel {k : Fin 3} (b : Bool) (x : F k) := if b then x else 0
lemma spanF (k : Fin 3) : ∀ a : F k, ∃ b c d e : Bool,
  a = sel b 1 + sel c ((θ k)^2) + sel d ((θ k)^4) + sel e ((θ k)^6) := by fin_cases k <;> decide +kernel

lemma finite_base (k : Fin 3) (H : Subgroup (G (F k)))
    (gen : ∀ i, ∃ g ∈ H, c0 (g : M (R (F k))) = gw k i) : ∀ A : M (F k), A.det=1 → ∃ g ∈ H, c0 (g : M (R (F k))) = A := by
  let P₁ (A : M (F k)) : Prop := ∃ g ∈ H, c0 (g : M (R (F k))) = A
  have mulP : ∀ A B, P₁ A → P₁ B → P₁ (A*B) := by
    rintro A B ⟨g,hg,rg⟩ ⟨j,hj,rj⟩; exact ⟨g*j,H.mul_mem hg hj,by simp only [Units.val_mul,map_mul,rg,rj]⟩
  have oneP : P₁ 1 := ⟨1,H.one_mem,map_one _⟩
  have wordP (l : List (Fin 3)) : P₁ (l.map (gw k)).prod := by
    induction l with
    | nil => exact oneP
    | cons i l ih => exact mulP _ _ (gen i) ih
  have uP : P₁ (up 1) := (words k).1 ▸ wordP (wUp k)
  have dP : P₁ (dg (θ k)) := (words k).2.1 ▸ wordP (wDg k)
  have sP : P₁ sw := (words k).2.2 ▸ wordP (wSw k)
  obtain ⟨v,hv,rv⟩ := dP
  have dP : P₁ (dg (θ k)) := ⟨v,hv,rv⟩
  have vn : θ k ≠ 0 := (finiteInfo k).2.1
  have viP : P₁ (dg (θ k)⁻¹) := ⟨v⁻¹,H.inv_mem hv,val_inv_c0 rv (dg_inv _ vn)⟩
  have po (n : ℕ) : P₁ (up ((θ k)^(2*n))) := by
    induction n with
    | zero => simpa using uP
    | succ n ih =>
      have hh := mulP _ _ (mulP _ _ dP ih) viP
      rw [conj_up _ _ vn,← pow_add,show 2 + 2*n = 2*(n+1) by omega] at hh
      exact hh
  have sup (b : Bool) (s : F k) (hs : P₁ (up s)) : P₁ (up (sel b s)) := by
    cases b
    · simpa [sel,up,Matrix.one_fin_two] using oneP
    · exact hs
  have upP (b : F k) : P₁ (up b) := by
    obtain ⟨b₀,b₁,b₂,b₃,rfl⟩ := spanF k b
    have hh := mulP _ _ (mulP _ _ (mulP _ _ (sup b₀ 1 uP) (sup b₁ _ (po 1))) (sup b₂ _ (po 2))) (sup b₃ _ (po 3))
    simpa only [up_add] using hh
  have loP (b : F k) : P₁ (lo b) := by simpa only [conj_swap] using mulP _ _ (mulP _ _ sP (upP b)) sP
  exact based_of_transv P₁ mulP upP loP

lemma clear_glob {K : Type} [Field K] [CharP K 2] (e : P →+* R K) (w : R K) (hw : w^2=1+w)
    (ht : PowerSeries.constantCoeff (e T)^15=1) (l : Nat) {g : G K} (hg : g ∈ glob e w hw) :
    ∃ q : Q, q0 q ∧ (∃ r : ℕ, qn q = T^r) ∧ near l (qm e w q) (g : M (R K)) := by
  obtain ⟨q,s,r,h0,hn,he⟩ := hg
  let B : ℕ := 15*2^l
  let m : ℕ := B*(s+1)
  have hm : s ≤ m := by
    have hB : 0 < B := by dsimp [B]; positivity
    calc s ≤ s+1 := Nat.le_succ _
      _ = 1*(s+1) := (one_mul _).symm
      _ ≤ m := Nat.mul_le_mul_right (s+1) hB
  let n := m-s
  refine ⟨((T^n : P) : Q)*q,q0_mul (q0_T n) h0,⟨n*2+r,?_⟩,?_⟩
  · rw [qn_mul,qn_scalar,hn,← pow_mul,pow_add]
  · rw [qm_scalar,map_pow,← he,smul_smul,← pow_add]
    change near l ((e T)^(m-s+s) • (g : M (R K))) (g : M (R K))
    rw [Nat.sub_add_cancel hm]
    have hd : (PowerSeries.X : R K)^l ∣ (e T)^m-1 := by
      rw [show m=B*(s+1) by rfl,pow_mul]
      exact (clear_exp _ ht l).trans (by simpa using sub_dvd_pow_sub_pow ((e T)^B) 1 (s+1))
    obtain ⟨z,hz⟩ := hd
    use z • (g : M (R K))
    apply eq_add_of_sub_eq'
    rw [smul_smul,← hz,sub_smul,one_smul]

lemma final_lift {K : Type} [Field K] [CharP K 2] (e : P →+* R K) (w : R K) (hw : w^2=1+w)
    (htu : IsUnit (e T)) (hxu : IsUnit (e X)) (ht15 : PowerSeries.constantCoeff (e T)^15=1)
    (h : P) (r l : ℕ) (hl : l ≠ 0) (a b c d : P)
    (ek : ∀ x : P, (PowerSeries.X : R K)^l ∣ e x ↔ h^l ∣ x)
    (dd : ∀ A : M (R K), A.det = 1 → ∃ g ∈ glob e w hw, near l A (g : M (R K)))
    (hh : h^l ∣ normForm a b c d - (X+1)^r) :
    ∃ A B C D : P, (A,B,C,D) ∈ Lambda ∧ (h^l ∣ A-a) ∧ (h^l ∣ B-b) ∧ (h^l ∣ C-c) ∧ (h^l ∣ D-d) := by
  let H := glob e w hw
  let q : Q := ⟨a,b,c,d⟩
  have he : (PowerSeries.X : R K)^l ∣ (qm e w q).det-(e T)^r := by
    rw [qm_det e w hw,← map_pow,← map_sub]
    exact (ek _).mpr hh
  obtain ⟨B,hBd,hB⟩ := integrate_det l hl (qm e w q) _ (htu.pow r) he
  obtain ⟨j,hj,_,jdet⟩ := global_unit e w hw htu (qg 0) 1 (qg_good 0).1 (by simpa only [pow_one] using (qg_good 0).2)
  rw [pow_one] at jdet
  let v := j^r
  have vd : (v : M (R K)).det = (e T)^r := (det_pow_u j r).trans (congrArg (fun x => x^r) jdet)
  have Bd' : ((↑(v⁻¹) : M (R K))*B).det=1 := by
    rw [Matrix.det_mul,hBd,← vd,← Matrix.det_mul,Units.inv_mul,Matrix.det_one]
  obtain ⟨z,hz,hzn⟩ := dd _ Bd'
  have hBz : near l B ((v*z : G K) : M (R K)) := by
    simpa only [Units.val_mul,← mul_assoc,Units.mul_inv,one_mul] using near_mul hzn (v : M (R K))
  obtain ⟨q',hq0,hn',hqn⟩ := clear_glob e w hw ht15 l (H.mul_mem (H.pow_mem hj _) hz)
  have hn := near_trans hqn (near_symm (near_trans hB hBz))
  have dh (i j : Fin 2) : (PowerSeries.X : R K)^l ∣ qm e w (q'-q) i j := by
    change (PowerSeries.X : R K)^l ∣ (qhom e w hw (q'-q)) i j
    rw [map_sub]
    exact near_entry hn i j
  obtain ⟨d0,d1,d2,d3⟩ := qm_dvd e w hxu _ _ dh
  refine ⟨q'.re,q'.imI,q'.imJ,q'.imK,?_ ,(ek _).mp d0,(ek _).mp d1,(ek _).mp d2,(ek _).mp d3⟩
  obtain ⟨ha,hb⟩ := hq0
  exact ⟨hn',X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero,eval_sub,eval_one,ha,sub_self]),
    X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using hb)⟩
end OMAWork

open OMAWork

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 1024 in
theorem OMA.solution : type_of% @OMA.S_mo_296160.main := by
  intro h hi hd r l a b c d hh
  by_cases hl : l=0
  · subst l
    refine ⟨1,0,0,0,⟨⟨0,by simp [normForm]⟩,by simp,by simp⟩,?_,?_,?_,?_⟩ <;> simp
  obtain ⟨k,rfl⟩ := classify h hi hd
  let K := F k
  let e := ev (θ k)
  let w := PowerSeries.C (ω k)
  let t := ev (θ k) T
  obtain ⟨hω,hθ,hθ1,hf,sq,hθ2⟩ := finiteInfo k
  have hw : w^2=1+w := by simpa only [map_pow,map_add,map_one] using congrArg (PowerSeries.C (R := K)) hω
  have ht : t = tv (θ k + 1) := by simp [t,T,tv,add_comm,add_left_comm]
  have ht0 : θ k + 1 ≠ 0 := by simpa [sub_eq_add_neg,negC] using sub_ne_zero.mpr hθ1
  have htu : IsUnit t := ht ▸ tv_unit _ ht0
  have hxu : IsUnit (e X) := by simpa [e] using tv_unit _ hθ
  let H := glob e w hw
  have gen (i : Fin 3) : ∃ g ∈ H, (g : M (R K)).det = t^15 ∧ c0 (g : M (R K)) = gw k i := by
    let q := ((T^7 : P) : Q)*qg i
    have hnorm : qn q = T^15 := by
      dsimp [q]; rw [qn_mul,qn_scalar,(qg_good i).2,← pow_mul,← pow_succ]
    obtain ⟨g,hg,hval,hdet⟩ := global_unit e w hw htu q 15 (q0_mul (q0_T 7) (qg_good i).1) hnorm
    refine ⟨g,hg,hdet,?_⟩
    rw [hval,qm_scalar,c0_smul,map_pow,map_pow]
    change PowerSeries.constantCoeff t ^ 7 • c0 (qm e w (qg i)) = gw k i
    rw [ht,tv_const]
    have hw' : 1+(ω k+1)=ω k := by
      calc 1+(ω k+1) = ω k + (1+1) := by abel
        _ = ω k := by simp [addC]
    fin_cases i <;> apply ext2 <;> simp [gw,c0,qm,qg,e,w,sub_eq_add_neg,negC,Matrix.smul_apply,smul_eq_mul,mul_assoc,add_comm,hw']
  choose g hg gd gr' using gen
  have base := finite_base k H (fun i => ⟨g i,hg i,gr' i⟩)
  have hgd (i : Fin 3) : (g i : M (R K)).det = (tv (θ k+1))^15 :=
    (gd i).trans (congrArg (fun s => s^15) ht)
  obtain ⟨p,pm,U,hU,pt⟩ := seed_word H g (gw k) _ ht0 hg hgd gr' 255 11474 rfl (by decide) (oddword k)
  have ls := layers_all H base (θ k) hθ hθ1 hθ2 (fun x => ⟨x^8,by rw [← pow_mul]; exact sq x⟩) pm hU pt
  have base1 := norm1_base H base (θ k) hθ hθ2
  have ek := ev_dvd_ind (ev_ker hi (hroot k)) (ev_simple (hroot k) (hder k)) l
  have ht15 : PowerSeries.constantCoeff (e T)^15=1 := by change PowerSeries.constantCoeff t ^ 15 = 1; rwa [ht,tv_const]
  refine final_lift e w hw htu hxu ht15 (hp k) r l hl a b c d ek ?_ hh
  intro A hA
  obtain ⟨z,hz,_,hn⟩ := dense1 H base1 ls l A hA
  exact ⟨z,hz,hn⟩