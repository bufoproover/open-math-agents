import OMAStatements.S_mo_408153

namespace OMA.S_mo_408153

open Polynomial
abbrev Circle := AddCircle (1 : ℚ)
noncomputable def qmk : ℚ →+ Circle := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))

lemma qmk_zero_iff (x : ℚ) : qmk x = 0 ↔ ∃ z : ℤ, x = z := by
  change (QuotientAddGroup.mk x : Circle) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  simp [AddSubgroup.mem_zmultiples_iff, eq_comm]

noncomputable def frac (d : ℕ) : ℤ →+ Circle where
  toFun x := qmk ((x : ℚ) / d)
  map_zero' := by simp
  map_add' a b := by push_cast; rw [add_div, map_add]

lemma frac_zero_iff {d : ℕ} (hd : d ≠ 0) (x : ℤ) : frac d x = 0 ↔ (d : ℤ) ∣ x := by
  change qmk ((x : ℚ) / d) = 0 ↔ _
  rw [qmk_zero_iff]
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  constructor
  · rintro ⟨z,hz⟩
    use z
    have hh := (div_eq_iff hd').mp hz
    rw [mul_comm] at hh
    exact_mod_cast hh
  · rintro ⟨z,hz⟩
    use z
    apply (div_eq_iff hd').mpr
    rw [mul_comm]
    exact_mod_cast hz

lemma frac_eq_iff {d : ℕ} (hd : d ≠ 0) {x y : ℤ} : frac d x = frac d y ↔ (d : ℤ) ∣ x-y := by
  rw [← sub_eq_zero, ← map_sub, frac_zero_iff hd]

lemma frac_mul_smul {d e : ℕ} (he : e ≠ 0) (x : ℤ) : e • frac (d * e) x = frac d x := by
  change e • qmk ((x : ℚ) / ((d * e : ℕ) : ℚ)) = qmk ((x : ℚ) / d)
  rw [← map_nsmul]
  congr 1
  push_cast
  rw [nsmul_eq_mul]
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he
  by_cases hd : d = 0
  · simp [hd]
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  field_simp

lemma frac_annihilate (d : ℕ) (x : ℤ) : d • frac d x = 0 := by
  by_cases hd : d = 0
  · simp [hd]
  simpa only [one_mul, (frac_zero_iff one_ne_zero x).mpr (one_dvd _)] using
    frac_mul_smul (d := 1) hd x

lemma delta_dvd_iff (S : Subsemigroup ℤ) (n : ℕ) (d : ℤ) :
    d ∣ (delta S n : ℤ) ↔ ∀ a : S, d ∣ (a : ℤ)^n - 1 := by
  rw [delta, Int.dvd_natAbs]
  let I : Ideal ℤ := Ideal.span (Set.range (fun a : S => (a : ℤ)^n - 1))
  change d ∣ Submodule.IsPrincipal.generator I ↔ _
  have hI : Ideal.span {Submodule.IsPrincipal.generator I} = I :=
    Submodule.IsPrincipal.span_singleton_generator I
  constructor
  · intro h a
    apply dvd_trans h
    rw [← Ideal.mem_span_singleton, hI]
    exact Ideal.subset_span ⟨a, rfl⟩
  · intro h
    rw [← Ideal.mem_span_singleton]
    apply Ideal.span_le.mpr _ (Submodule.IsPrincipal.generator_mem I)
    rintro x ⟨a, rfl⟩
    exact Ideal.mem_span_singleton.mpr (h a)

noncomputable def char (S : Subsemigroup ℤ) (n d : ℕ) (a : S) : Circle :=
  frac (d^2) ((a : ℤ)^n-1)

lemma gen_eval (S : Subsemigroup ℤ) (n : ℕ) :
    polynomialClass S (generatorPolynomial S n) = char S n (delta S n) := by
  funext a
  simp [polynomialClass, generatorPolynomial, qmk, frac, char, div_eq_inv_mul]

def logarithmic (S : Subsemigroup ℤ) : AddSubgroup (S → Circle) where
  carrier := {f | ∀ a b, f (a*b) = f a + f b}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    change ∀ a b, f (a*b) = f a + f b at hf
    change ∀ a b, g (a*b) = g a + g b at hg
    intro a b
    change f (a*b) + g (a*b) = (f a + g a) + (f b + g b)
    rw [hf, hg]; abel
  neg_mem' {f} hf := by
    change ∀ a b, f (a*b) = f a + f b at hf
    intro a b
    change -f (a*b) = -f a + -f b
    rw [hf, neg_add]

lemma char_add {S : Subsemigroup ℤ} {n d : ℕ} (hd : d ≠ 0)
    (h : ∀ a : S, (d : ℤ) ∣ (a : ℤ)^n - 1) : char S n d ∈ logarithmic S := by
  intro a b
  simp only [char, ← map_add]
  rw [frac_eq_iff (pow_ne_zero _ hd), Nat.cast_pow]
  change (d : ℤ)^2 ∣ ((a : ℤ) * (b : ℤ))^n - 1 - (((a : ℤ)^n - 1) + ((b : ℤ)^n - 1))
  rw [show ((a : ℤ) * (b : ℤ))^n - 1 - (((a : ℤ)^n - 1) + ((b : ℤ)^n - 1)) =
    ((a : ℤ)^n-1)*((b : ℤ)^n-1) by rw [mul_pow]; ring, pow_two]
  exact mul_dvd_mul (h a) (h b)

noncomputable def polyHom (S : Subsemigroup ℤ) : ℚ[X] →+ (S → Circle) where
  toFun := polynomialClass S
  map_zero' := by ext a; simp [polynomialClass]
  map_add' P Q := by ext a; simp [polynomialClass]

lemma psi_eq (S : Subsemigroup ℤ) : psi S = ((polyHom S).range ⊓ logarithmic S : AddSubgroup (S → Circle)) := by
  ext f
  change ((∃ P, f = polynomialClass S P) ∧ (∀ a b, f (a*b) = f a + f b)) ↔
    ((∃ P, polynomialClass S P = f) ∧ (∀ a b, f (a*b) = f a + f b))
  exact and_congr_left' ⟨fun ⟨P,h⟩ => ⟨P,h.symm⟩, fun ⟨P,h⟩ => ⟨P,h.symm⟩⟩

lemma psiZero_le (S : Subsemigroup ℤ) : psiZero S ≤ (polyHom S).range ⊓ logarithmic S := by
  apply (AddSubgroup.closure_le _).mpr
  rintro f ⟨n, _, hn, rfl⟩
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [gen_eval]
  exact char_add hn ((delta_dvd_iff S n _).mp (dvd_refl _))

lemma scaled_mem {S : Subsemigroup ℤ} {n d : ℕ} (hn : 0 < n)
    (h : ∀ a : S, (d : ℤ) ∣ (a : ℤ)^n - 1) : char S n d ∈ psiZero S := by
  by_cases hΔ : delta S n = 0
  · have H : char S n d = 0 := by
      funext a
      have hz := (delta_dvd_iff S n (delta S n)).mp (dvd_refl _) a
      simp [hΔ] at hz
      simp [char, hz]
    rw [H]; exact (psiZero S).zero_mem
  have hdiv := (delta_dvd_iff S n (d : ℤ)).mpr h
  obtain ⟨e,he⟩ : d ∣ delta S n := by exact_mod_cast hdiv
  have he0 : e ≠ 0 := by rintro rfl; simp_all
  have hgen : polynomialClass S (generatorPolynomial S n) ∈ psiZero S :=
    AddSubgroup.subset_closure ⟨n,hn,hΔ,rfl⟩
  convert (psiZero S).nsmul_mem hgen (e^2) using 1
  funext a
  change char S n d a = e^2 • polynomialClass S (generatorPolynomial S n) a
  rw [gen_eval, he]
  simp only [char, mul_pow, frac_mul_smul (pow_ne_zero _ he0)]

lemma char_eq_iff {S : Subsemigroup ℤ} {n d : ℕ} (hd : d ≠ 0) (a b : S) :
    char S n d a = char S n d b ↔ (d : ℤ)^2 ∣ (a : ℤ)^n-(b : ℤ)^n := by
  simp only [char, frac_eq_iff (pow_ne_zero _ hd), Nat.cast_pow, sub_sub_sub_cancel_right]

lemma clear_denom (P : ℚ[X]) : ∃ d : ℕ, 0 < d ∧ ∃ Q : ℤ[X], ∀ x : ℤ,
    qmk (P.eval (x : ℚ)) = frac d (Q.eval x) := by
  obtain ⟨b,hb,hP⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  let R := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
  have hr (x : ℤ) : ((R.eval x : ℤ) : ℚ) = (b : ℚ) * P.eval (x : ℚ) := by
    have H := congrArg (fun p : ℚ[X] => p.eval (x : ℚ)) hP
    simpa [R, Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.eval_smul, Algebra.smul_def] using H
  by_cases hb' : 0 ≤ b
  · refine ⟨b.natAbs, Int.natAbs_pos.mpr hb0, R, fun x => ?_⟩
    change qmk (P.eval (x : ℚ)) = qmk (((R.eval x : ℤ) : ℚ) / b.natAbs)
    congr 1
    apply (eq_div_iff (by exact_mod_cast (Int.natAbs_pos.mpr hb0).ne')).mpr
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hb', hr, mul_comm]
  · refine ⟨b.natAbs, Int.natAbs_pos.mpr hb0, -R, fun x => ?_⟩
    change qmk (P.eval (x : ℚ)) = qmk ((((-R).eval x : ℤ) : ℚ) / b.natAbs)
    congr 1
    apply (eq_div_iff (by exact_mod_cast (Int.natAbs_pos.mpr hb0).ne')).mpr
    rw [← Int.cast_natCast, show (b.natAbs : ℤ) = -b by omega, eval_neg]
    push_cast
    rw [hr]
    ring

lemma odd_lift {p : ℕ} (hp : p.Prime) (ho : Odd p) {x y : ℤ} (hxy : (p : ℤ) ∣ x-y)
    (hx : ¬ (p : ℤ) ∣ x) (j k : ℕ) :
    (p : ℤ)^(k+j) ∣ x^(p^j)-y^(p^j) ↔ (p : ℤ)^k ∣ x-y := by
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity,
    Int.emultiplicity_pow_sub_pow hp ho hxy hx,
    emultiplicity_pow_self hp.ne_zero (by simpa using hp.ne_one), Nat.cast_add]
  exact ENat.add_le_add_iff_right (by simp)

lemma two_lift {x y : ℤ} (hxy : (4 : ℤ) ∣ x-y) (hx : ¬ (2 : ℤ) ∣ x) (j k : ℕ) :
    (2 : ℤ)^(k+j) ∣ x^(2^j)-y^(2^j) ↔ (2 : ℤ)^k ∣ x-y := by
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity,
    Int.two_pow_two_pow_sub_pow_two_pow j hxy hx, Nat.cast_add]
  exact ENat.add_le_add_iff_right (by simp)

lemma fermat_int {p : ℕ} (hp : p.Prime) {x : ℤ} (hx : ¬ (p : ℤ) ∣ x) :
    (p : ℤ) ∣ x^(p-1)-1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : (x : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  rw [ZMod.pow_card_sub_one_eq_one hn, sub_self]

lemma square_four {x : ℤ} (hx : ¬ (2 : ℤ) ∣ x) : (4 : ℤ) ∣ x^2-1 := by
  have hx' : x%2 = 1 := by omega
  refine ⟨(x/2)*(x/2+1), ?_⟩
  have h : x = 2*(x/2)+1 := by omega
  conv_lhs => rw [h]
  ring

lemma bezout_mem {A : Type*} [AddCommGroup A] (K : AddSubgroup A) {a b : ℕ}
    (hc : a.Coprime b) {x : A} (ha : a • x ∈ K) (hb : b • x ∈ K) : x ∈ K := by
  have H := Nat.gcd_eq_gcd_ab a b
  rw [show a.gcd b = 1 from hc, Nat.cast_one, mul_comm (a : ℤ), mul_comm (b : ℤ)] at H
  have h := K.add_mem (K.zsmul_mem ha (a.gcdA b)) (K.zsmul_mem hb (a.gcdB b))
  rw [← natCast_zsmul x a, ← natCast_zsmul x b, ← mul_zsmul, ← mul_zsmul, ← add_zsmul, ← H, one_zsmul] at h
  exact h

def powPos {M : Type*} [Semigroup M] (a : M) : ℕ → M
  | 0 => a
  | i+1 => powPos a i * a

lemma powPos_log {M A : Type*} [Semigroup M] [AddMonoid A] (a : M) (i : ℕ) (f : M → A)
    (hf : ∀ x y, f (x*y) = f x + f y) : f (powPos a i) = (i+1) • f a := by
  induction i with
  | zero => simp [powPos]
  | succ i ih =>
    simpa only [powPos, hf, ih] using (succ_nsmul (f a) (i+1)).symm

lemma powPos_int {S : Subsemigroup ℤ} (a : S) (i : ℕ) :
    ((powPos a i : S) : ℤ) = (a : ℤ)^(i+1) := by
  induction i with
  | zero => simp [powPos]
  | succ i ih =>
    change ((powPos a i : S) : ℤ) * (a : ℤ) = _
    rw [ih, pow_succ (a : ℤ) (i+1)]

lemma poly_congr {d : ℕ} {x y : ℤ} (Q : ℤ[X]) (h : (d : ℤ) ∣ x-y) :
    (d : ℤ) ∣ Q.eval x-Q.eval y := by
  have h' := (ZMod.intCast_eq_intCast_iff_dvd_sub y x d).mpr h
  let r := Int.castRingHom (ZMod d)
  have H := congrArg (fun t : ZMod d => Q.eval₂ r t) h'
  change Q.eval₂ r (r y) = Q.eval₂ r (r x) at H
  rw [Polynomial.eval₂_at_apply, Polynomial.eval₂_at_apply] at H
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub (Q.eval y) (Q.eval x) d).mp H

lemma frac_repr (d : ℕ) (z : ℤ) : frac d z = z • frac d 1 := by
  have h := map_zsmul (frac d) z (1 : ℤ)
  rwa [show z • (1 : ℤ) = z by simp] at h

lemma frac_torsion {d : ℕ} (hd : 0 < d) (x : Circle) (hx : d • x = 0) :
    ∃ z : ℤ, frac d z = x := by
  have : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩
  obtain ⟨m,_,hx'⟩ := (AddCircle.nsmul_eq_zero_iff hd).mp hx
  use m
  change (QuotientAddGroup.mk (((m : ℤ) : ℚ) / d) : Circle) = x
  simpa using hx'

lemma circle_extend {A : Type} [AddCommGroup A] (K : AddSubgroup A) (l : K →+ Circle) :
    ∃ H : A →+ Circle, ∀ x : K, H x = l x := by
  have : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩
  have : Module.Injective ℤ Circle := Module.Baer.iff_injective.mp (Module.Baer.of_divisible Circle)
  obtain ⟨H,hH⟩ := Module.Injective.extension_property ℤ Circle K A
    K.subtype.toIntLinearMap Subtype.val_injective l.toIntLinearMap
  exact ⟨H.toAddMonoidHom, fun x => LinearMap.congr_fun hH x⟩

lemma combine_chars {M : Type} [Semigroup M] {d e : ℕ}
    (hd : 0 < d) (he : 0 < e) (f g h : M → Circle)
    (hf : ∀ a b, f (a*b) = f a + f b)
    (hg : ∀ a b, g (a*b) = g a + g b)
    (hh : ∀ a b, h (a*b) = h a + h b)
    (hg0 : ∀ a, d • g a = 0) (hh0 : ∀ a, e • h a = 0)
    (hsep : ∀ a b, g a = g b → h a = h b → f a = f b) :
    ∃ u v : ℤ, f = u • g + v • h := by
  classical
  by_cases hm : Nonempty M
  swap
  · exact ⟨0, 0, funext fun a => (hm ⟨a⟩).elim⟩
  let t : M → Circle × Circle := fun a => (g a,h a)
  have ht (a b : M) : t (a*b) = t a + t b := Prod.ext (hg a b) (hh a b)
  let D := d*e
  have hD : 0 < D := Nat.mul_pos hd he
  have ht0 (a : M) : D • t a = 0 := by
    apply Prod.ext
    · change (d*e) • g a = 0
      rw [mul_nsmul, hg0, nsmul_zero]
    · change (d*e) • h a = 0
      rw [Nat.mul_comm, mul_nsmul, hh0, nsmul_zero]
  have hr (a : M) (i : ℕ) : (i+1) • t a ∈ Set.range t := ⟨powPos a i,powPos_log a i t ht⟩
  let K : AddSubgroup (Circle × Circle) := {
    carrier := Set.range t
    zero_mem' := by
      obtain ⟨a⟩ := hm
      simpa [Nat.sub_add_cancel hD, ht0] using hr a (D-1)
    add_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a*b,ht a b⟩
    neg_mem' := by
      rintro _ ⟨a,rfl⟩
      have hneg : (2*D-1) • t a = -t a := by
        apply add_right_cancel (b := t a)
        rw [← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ 2*D), Nat.mul_comm 2 D,
          mul_nsmul, ht0, nsmul_zero, neg_add_cancel]
      have hle : 1 ≤ 2*D-1 := by omega
      simpa only [Nat.sub_add_cancel hle, hneg] using hr a (2*D-1-1)
  }
  let l₀ : K → Circle := fun x => f x.property.choose
  have hl (a : M) (x : K) (ha : t a = x.val) : l₀ x = f a := by
    have heq : t x.property.choose = t a := x.property.choose_spec.trans ha.symm
    exact hsep _ _ (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  let l : K →+ Circle := {
    toFun := l₀
    map_zero' := by
      obtain ⟨a,ha⟩ := (0 : K).property
      have h' : l₀ (0 : K) = f a := hl a 0 ha
      have ht' : t (a*a) = 0 := by rw [ht, show t a = 0 from ha, zero_add]
      have h'' : l₀ (0 : K) = f (a*a) := hl (a*a) 0 ht'
      rw [hf, ← h'] at h''
      exact (left_eq_add.mp h'')
    map_add' x y := by
      obtain ⟨a,ha⟩ := x.property
      obtain ⟨b,hb⟩ := y.property
      rw [hl a x ha, hl b y hb, hl (a*b) (x+y) (by change _ = x.val + y.val; rw [ht, ha, hb]), hf]
  }
  obtain ⟨H,hH⟩ := circle_extend K l
  have htH (a : M) : H (t a) = f a := (hH ⟨t a,⟨a,rfl⟩⟩).trans (hl a _ rfl)
  have hup : d • H (frac d 1, 0) = 0 := by
    rw [← map_nsmul, show d • (frac d 1, (0 : Circle)) = 0 from Prod.ext (frac_annihilate d 1) (nsmul_zero _), map_zero]
  have hvp : e • H (0, frac e 1) = 0 := by
    rw [← map_nsmul, show e • ((0 : Circle), frac e 1) = 0 from Prod.ext (nsmul_zero _) (frac_annihilate e 1), map_zero]
  obtain ⟨u,hu⟩ := frac_torsion hd _ hup
  obtain ⟨v,hv⟩ := frac_torsion he _ hvp
  refine ⟨u,v,?_⟩
  funext a
  obtain ⟨x,hx⟩ := frac_torsion hd (g a) (hg0 a)
  obtain ⟨y,hy⟩ := frac_torsion he (h a) (hh0 a)
  change f a = u • g a + v • h a
  rw [← htH]
  change H (g a, h a) = _
  rw [← hx, ← hy, frac_repr d x, frac_repr e y]
  have hxy : (x • frac d 1, y • frac e 1) = x • (frac d 1, (0 : Circle)) + y • ((0 : Circle), frac e 1) := by ext <;> simp
  rw [hxy, map_add, map_zsmul, map_zsmul, ← hu, ← hv, frac_repr d u, frac_repr e v]
  simp only [smul_comm x u, smul_comm y v]

lemma combine_mem {S : Subsemigroup ℤ} {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    {f g h : S → Circle} (hf : f ∈ logarithmic S) (hg : g ∈ psiZero S) (hh : h ∈ psiZero S)
    (hg0 : ∀ a, d • g a = 0) (hh0 : ∀ a, e • h a = 0)
    (hsep : ∀ a b, g a = g b → h a = h b → f a = f b) : f ∈ psiZero S := by
  obtain ⟨u,v,rfl⟩ := combine_chars hd he f g h hf (psiZero_le S hg).2 (psiZero_le S hh).2 hg0 hh0 hsep
  exact (psiZero S).add_mem ((psiZero S).zsmul_mem hg u) ((psiZero S).zsmul_mem hh v)

lemma prime_power_mem {S : Subsemigroup ℤ} {p : ℕ} (hp : p.Prime) (k : ℕ) (Q : ℤ[X])
    (hf : (fun a : S => frac (p^k) (Q.eval a)) ∈ logarithmic S) :
    (fun a : S => frac (p^k) (Q.eval a)) ∈ psiZero S := by
  let f : S → Circle := fun a => frac (p^k) (Q.eval a)
  change f ∈ psiZero S
  have hlog (a b : S) : f (a*b) = f a + f b := hf a b
  have hcongr (a b : S) (h : (p : ℤ)^k ∣ (a : ℤ)-(b : ℤ)) : f a = f b := by
    apply (frac_eq_iff (pow_ne_zero _ hp.ne_zero)).mpr
    exact poly_congr Q (by simpa only [Nat.cast_pow] using h)
  by_cases hu : ∀ a : S, ¬ (p : ℤ) ∣ (a : ℤ)
  swap
  · push Not at hu
    obtain ⟨a,ha⟩ := hu
    let c := powPos a k
    have hc : (p : ℤ)^k ∣ (c : ℤ) := by
      rw [show (c : ℤ) = (a : ℤ)^(k+1) from powPos_int a k, pow_succ]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ha k) _
    have H : f = 0 := by
      funext b
      have hcb : (p : ℤ)^k ∣ ((c*b : S) : ℤ) - (c : ℤ) := by
        change (p : ℤ)^k ∣ (c : ℤ)*(b : ℤ) - (c : ℤ)
        exact dvd_sub (dvd_mul_of_dvd_left hc _) hc
      have heq := hcongr (c*b) c hcb
      rw [hlog] at heq
      exact add_left_cancel (heq.trans (add_zero _).symm)
    rw [H]
    exact (psiZero S).zero_mem
  have hpunit (a : S) (n : ℕ) : ¬ (p : ℤ) ∣ (a : ℤ)^n := by
    have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_pow]
    exact pow_ne_zero _ (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hu a))
  by_cases hp2 : p = 2
  · subst p
    let n := 2 * 2^(k+1)
    let d := 2^(k+1)
    have hd : 0 < d := pow_pos (by norm_num) _
    have hn : 0 < n := Nat.mul_pos (by norm_num) hd
    have hdvd (a : S) : (d : ℤ) ∣ (a : ℤ)^n-1 := by
      have H := (two_lift (square_four (hu a)) (hpunit a 2) (k+1) 0).mpr (one_dvd _)
      simpa [n, d, pow_mul] using H
    have hs (a : S) : ((2 : ℕ) : ℤ) ∣ (a : ℤ)^1-1 := by
      have hh := hu a
      simp only [Nat.cast_ofNat, pow_one] at *
      omega
    refine combine_mem (pow_pos hd 2) (by norm_num : 0 < (2:ℕ)^2) hf
      (scaled_mem hn hdvd) (scaled_mem (n := 1) (by decide) hs)
      (fun a => frac_annihilate _ _) (fun a => frac_annihilate _ _) ?_
    intro a b hgab hsab
    have h4 : (4 : ℤ) ∣ (a : ℤ)-(b : ℤ) := by
      simpa using (char_eq_iff (by decide : (2:ℕ) ≠ 0) a b).mp hsab
    have h4sq : (4 : ℤ) ∣ (a : ℤ)^2-(b : ℤ)^2 := by
      simpa only [sub_sub_sub_cancel_right] using dvd_sub (square_four (hu a)) (square_four (hu b))
    have hbig := (char_eq_iff hd.ne' a b).mp hgab
    change ((2^(k+1) : ℕ) : ℤ)^2 ∣ (a : ℤ)^(2*2^(k+1))-(b : ℤ)^(2*2^(k+1)) at hbig
    push_cast at hbig
    rw [← pow_mul, Nat.mul_two, pow_mul (a : ℤ) 2, pow_mul (b : ℤ) 2] at hbig
    have hsq := (two_lift h4sq (hpunit a 2) (k+1) (k+1)).mp hbig
    apply hcongr a b
    simpa using (two_lift h4 (hu a) 1 k).mp (by simpa using hsq)
  · let m := p-1
    let n := m*p^k
    let d := p^k
    have hm : 0 < m := by dsimp [m]; have := hp.two_le; omega
    have ho : Odd p := hp.odd_of_ne_two hp2
    have hd : 0 < d := pow_pos hp.pos _
    have hn : 0 < n := Nat.mul_pos hm hd
    have hfer (a : S) : (p : ℤ) ∣ (a : ℤ)^m-1 := fermat_int hp (hu a)
    have hdvd (a : S) : (d : ℤ) ∣ (a : ℤ)^n-1 := by
      have H := (odd_lift hp ho (hfer a) (hpunit a m) k 0).mpr (one_dvd _)
      simpa [n, d, pow_mul] using H
    refine combine_mem (pow_pos hd 2) Nat.one_pos hf (scaled_mem hn hdvd) (psiZero S).zero_mem
      (fun a => frac_annihilate _ _) (fun a => by simp) ?_
    intro a b hgab _
    have hmod : (p : ℤ) ∣ (a : ℤ)^m-(b : ℤ)^m := by
      simpa only [sub_sub_sub_cancel_right] using dvd_sub (hfer a) (hfer b)
    have hbig := (char_eq_iff hd.ne' a b).mp hgab
    change ((p^k : ℕ) : ℤ)^2 ∣ (a : ℤ)^(m*p^k)-(b : ℤ)^(m*p^k) at hbig
    push_cast at hbig
    rw [← pow_mul, Nat.mul_two, pow_mul (a : ℤ) m, pow_mul (b : ℤ) m] at hbig
    have hmall := (odd_lift hp ho hmod (hpunit a m) k k).mp hbig
    have hm' : m-1+1 = m := Nat.sub_add_cancel hm
    have H := hcongr (powPos a (m-1)) (powPos b (m-1)) (by simpa only [powPos_int, hm'] using hmall)
    rw [powPos_log a _ f hlog, powPos_log b _ f hlog, hm'] at H
    have hcop : m.Coprime (p^k) := hp.coprime_pow_of_not_dvd (by
      intro hh
      have := Nat.le_of_dvd hm hh
      dsimp [m] at this
      omega : ¬p ∣ m)
    have hzero : f a-f b ∈ (⊥ : AddSubgroup Circle) := by
      apply bezout_mem _ hcop
      · rw [nsmul_sub, H, sub_self]; exact AddSubgroup.zero_mem _
      · rw [nsmul_sub, frac_annihilate, frac_annihilate, sub_self]; exact AddSubgroup.zero_mem _
    exact sub_eq_zero.mp (AddSubgroup.mem_bot.mp hzero)

lemma rational_mem {S : Subsemigroup ℤ} (d : ℕ) : 0 < d → ∀ Q : ℤ[X],
    (fun a : S => frac d (Q.eval a)) ∈ logarithmic S →
    (fun a : S => frac d (Q.eval a)) ∈ psiZero S := by
  induction d using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    intro _ Q hQ
    exact prime_power_mem hp k Q hQ
  | coprime a b ha hb hab iha ihb =>
    intro _ Q hQ
    let f : S → Circle := fun x => frac (a*b) (Q.eval x)
    change f ∈ psiZero S
    have hfA : a • f = fun x : S => frac b (Q.eval x) := by
      funext x
      change a • frac (a*b) (Q.eval x) = _
      rw [Nat.mul_comm, frac_mul_smul (by omega : a ≠ 0)]
    have hfB : b • f = fun x : S => frac a (Q.eval x) := by
      funext x
      exact frac_mul_smul (by omega : b ≠ 0) _
    apply bezout_mem _ hab
    · rw [hfA]
      exact ihb (by omega) Q (hfA ▸ (logarithmic S).nsmul_mem hQ a)
    · rw [hfB]
      exact iha (by omega) Q (hfB ▸ (logarithmic S).nsmul_mem hQ b)

end OMA.S_mo_408153

open OMA.S_mo_408153

theorem OMA.solution : type_of% @OMA.S_mo_408153.main := by
  intro S
  rw [psi_eq]
  apply le_antisymm
  · rintro _ ⟨⟨P,rfl⟩,hP⟩
    obtain ⟨d,hd,Q,hQ⟩ := clear_denom P
    have H : polyHom S P = fun a : S => frac d (Q.eval a) := funext (fun a => hQ a)
    rw [H] at hP ⊢
    exact rational_mem d hd Q hP
  · exact psiZero_le S
