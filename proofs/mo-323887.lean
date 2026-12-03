import OMAStatements.S_mo_323887
import Mathlib.GroupTheory.SemidirectProduct

namespace OMA.Ore
open QuadraticAlgebra
open scoped nonZeroDivisors

abbrev R := QuadraticAlgebra ℤ 10 0
abbrev K := QuadraticAlgebra ℚ 10 0

lemma rat_square : ¬ IsSquare (10 : ℚ) := by
  have h : ¬ IsSquare (10 : ℤ) := by
    rintro ⟨a, ha⟩
    have h₁ : a ≤ 3 := by nlinarith
    have h₂ : -3 ≤ a := by nlinarith
    interval_cases a <;> norm_num at ha
  exact fun e => h (Rat.isSquare_intCast_iff.mp (by exact_mod_cast e))

instance noRoot : Fact (∀ r : ℚ, r ^ 2 ≠ (10 : ℚ) + 0 * r) :=
  ⟨fun r hr => rat_square ⟨r, by simpa [pow_two] using hr.symm⟩⟩

noncomputable instance kField : Field K := by
  change Field (QuadraticAlgebra ℚ 10 0)
  infer_instance

def incl : R →+* K where
  toFun x := ⟨x.re, x.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [re_mul, im_mul]

noncomputable instance rkAlg : Algebra R K := incl.toAlgebra

lemma incl_inj : Function.Injective incl := by
  intro x y h
  ext
  · have e := congrArg (fun z : K => z.re) h
    change (x.re : ℚ) = (y.re : ℚ) at e
    exact_mod_cast e
  · have e := congrArg (fun z : K => z.im) h
    change (x.im : ℚ) = (y.im : ℚ) at e
    exact_mod_cast e

instance rDomain : IsDomain R := incl_inj.isDomain incl

instance rFrac : IsFractionRing R K := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    apply isUnit_iff_ne_zero.mpr
    change incl (x : R) ≠ 0
    exact fun e => (mem_nonZeroDivisors_iff_ne_zero.mp x.property) (incl_inj (e.trans incl.map_zero.symm))
  · intro x
    let d : ℕ := x.re.den * x.im.den
    have hd : d ≠ 0 := mul_ne_zero x.re.den_nz x.im.den_nz
    refine ⟨(⟨x.re.num * x.im.den, x.im.num * x.re.den⟩, ⟨⟨d, 0⟩, ?_⟩), ?_⟩
    · apply mem_nonZeroDivisors_iff_ne_zero.mpr
      intro e
      have ee : (d : ℤ) = 0 := congrArg (fun z : R => z.re) e
      exact hd (by exact_mod_cast ee)
    · change x * incl ⟨(d : ℤ), 0⟩ = incl ⟨x.re.num * x.im.den, x.im.num * x.re.den⟩
      ext <;> simp [incl, re_mul, im_mul, d]
      · rw [← mul_assoc, Rat.mul_den_eq_num]
      · rw [mul_comm (x.re.den : ℚ), ← mul_assoc, Rat.mul_den_eq_num]
  · intro x y e
    exact ⟨1, by simp [show x = y from incl_inj e]⟩

instance towerR : IsScalarTower ℤ R K :=
  IsScalarTower.of_algebraMap_eq fun x => by simp

def conj : K →+* K where
  toFun z := ⟨z.re, -z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp <;> ring
  map_mul' _ _ := by ext <;> simp [re_mul, im_mul] <;> ring

lemma alg_re (q : ℚ) : (algebraMap ℚ K q).re = q := rfl
lemma alg_im (q : ℚ) : (algebraMap ℚ K q).im = 0 := rfl

lemma trace_norm (z : K) (hz : IsIntegral ℤ z) :
    (∃ t : ℤ, (t : ℚ) = 2 * z.re) ∧ (∃ n : ℤ, (n : ℚ) = z.re ^ 2 - 10 * z.im ^ 2) := by
  have hs : IsIntegral ℤ (conj z) := hz.map (show K →ₐ[ℤ] K from
    { conj with commutes' := fun r => by simp })
  have helper (q : ℚ) (hq : IsIntegral ℤ (algebraMap ℚ K q)) : ∃ m : ℤ, (m : ℚ) = q := by
    let f : ℚ →ₐ[ℤ] K := { algebraMap ℚ K with commutes' := fun r => by simp }
    exact (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp
      ((isIntegral_algHom_iff f (algebraMap ℚ K).injective).mp hq)
  constructor
  · apply helper
    have e : algebraMap ℚ K (2 * z.re) = z + conj z := by
      ext <;> simp [conj] <;> ring
    rw [e]
    exact hz.add hs
  · apply helper
    have e : algebraMap ℚ K (z.re ^ 2 - 10 * z.im ^ 2) = z * conj z := by
      ext <;> simp only [alg_re, alg_im, re_mul, im_mul] <;> simp [conj] <;> ring
    rw [e]
    exact hz.mul hs

lemma rat_int (q : ℚ) (k : ℤ) (hq : (10 : ℚ) * q ^ 2 = k) : ∃ m : ℤ, (m : ℚ) = q := by
  have hden : (10 : ℤ) * q.num ^ 2 = k * (q.den : ℤ) ^ 2 := by
    have hh : (10 : ℚ) * (q.num : ℚ) ^ 2 = (k : ℚ) * (q.den : ℚ) ^ 2 := by
      rw [← Rat.mul_den_eq_num, mul_pow, ← mul_assoc, hq]
    exact_mod_cast hh
  have hc : IsCoprime (q.den : ℤ) q.num := (Rat.isCoprime_num_den q).symm
  have hdiv : (q.den : ℤ) ^ 2 ∣ (10 : ℤ) := by
    apply (hc.pow_left (m := 2) |>.pow_right (n := 2)).dvd_of_dvd_mul_right
    exact ⟨k, by rw [hden, mul_comm]⟩
  have hd : q.den ≤ 3 := by
    have hb := Int.natAbs_le_of_dvd_ne_zero hdiv (by decide)
    simp at hb
    nlinarith
  have hp := q.den_pos
  have hh : q.den = 1 := by
    have hj : q.den = 1 ∨ q.den = 2 ∨ q.den = 3 := by omega
    rcases hj with hj | hj | hj
    · exact hj
    · norm_num [hj] at hdiv
    · norm_num [hj] at hdiv
  exact ⟨q.num, Rat.coe_int_num_of_den_eq_one hh⟩

lemma mod_four_even (a b n : ℤ) (h : a ^ 2 - 10 * b ^ 2 = 4 * n) : 2 ∣ a ∧ 2 ∣ b := by
  have hm := congrArg (fun x : ℤ => x % 4) h
  change (a ^ 2 - 10 * b ^ 2) % 4 = (4 * n) % 4 at hm
  simp only [pow_two] at hm
  rw [Int.sub_emod, Int.mul_emod a a, Int.mul_emod 10 (b*b),
    Int.mul_emod b b, Int.mul_emod 4 n] at hm
  have ha : 0 ≤ a % 4 ∧ a % 4 < 4 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hb : 0 ≤ b % 4 ∧ b % 4 < 4 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hrs : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hrt : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases hrs with ha' | ha' | ha' | ha' <;> rcases hrt with hb' | hb' | hb' | hb' <;>
    norm_num [ha', hb'] at hm <;> omega

instance dedekindR : IsDedekindDomain R := by
  refine (isDedekindDomain_iff R K).mpr ⟨inferInstance, IsNoetherianRing.of_finite ℤ R,
    Ring.DimensionLEOne.of_isIntegral ℤ R, ?_⟩
  intro z hz
  obtain ⟨⟨t, ht⟩, ⟨n, hn⟩⟩ := trace_norm z (isIntegral_trans (R := ℤ) z hz)
  obtain ⟨b, hb⟩ := rat_int (2 * z.im) (t ^ 2 - 4 * n) (by push_cast; rw [ht, hn]; ring)
  have he : t ^ 2 - 10 * b ^ 2 = 4 * n := by
    have e : (t : ℚ) ^ 2 - 10 * (b : ℚ) ^ 2 = 4 * (n : ℚ) := by rw [ht, hb, hn]; ring
    exact_mod_cast e
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := mod_four_even t b n he
  refine ⟨⟨i, j⟩, ?_⟩
  have hi' : (t : ℚ) = 2 * (i : ℚ) := by exact_mod_cast hi
  have hj' : (b : ℚ) = 2 * (j : ℚ) := by exact_mod_cast hj
  apply QuadraticAlgebra.ext
  · change (i : ℚ) = z.re
    linarith
  · change (j : ℚ) = z.im
    linarith

abbrev dedekindDistrib {A : Type*} [CommRing A] [IsDedekindDomain A] : DistribLattice (Ideal A) where
  le_sup_inf := by
    intro I J M
    let L := I ⊔ (J ⊔ M)
    by_cases hL : L = 0
    · have hI : I = ⊥ := by
        apply le_antisymm _ bot_le
        simpa [hL] using (show I ≤ L from le_sup_left)
      have hJ : J = ⊥ := by
        apply le_antisymm _ bot_le
        simpa [hL] using (show J ≤ L from le_sup_left.trans le_sup_right)
      simp [hI, hJ]
    suffices e : L * ((I ⊔ J) ⊓ (I ⊔ M)) = L * (I ⊔ (J ⊓ M)) by
      exact (mul_left_cancel₀ hL e).le
    have e₁ : (I ⊔ J) ⊔ (I ⊔ M) = L := by ac_rfl
    have e₂ : L * (J ⊓ M) = I * (J ⊓ M) ⊔ J * M := by
      rw [show L = I ⊔ (J ⊔ M) from rfl, Ideal.sup_mul, Ideal.sup_mul_inf]
    have hs : I * (J ⊓ M) ≤ L * I := by
      rw [mul_comm L I]
      exact Ideal.mul_mono_right (inf_le_left.trans (le_sup_left.trans le_sup_right))
    calc
      _ = (I ⊔ J) * (I ⊔ M) := e₁ ▸ Ideal.sup_mul_inf (I ⊔ J) (I ⊔ M)
      _ = (I * I ⊔ I * J ⊔ I * M) ⊔ J * M := by
        simp only [Ideal.mul_sup, Ideal.sup_mul, mul_comm J I, sup_assoc, sup_comm, sup_left_comm]
      _ = L * I ⊔ J * M := by
        simp only [L, Ideal.sup_mul, mul_comm J I, mul_comm M I, sup_assoc, sup_comm, sup_left_comm]
      _ = _ := by rw [Ideal.mul_sup L I, e₂, ← sup_assoc, sup_eq_left.mpr hs]

def u : Rˣ where
  val := ⟨3, 1⟩
  inv := ⟨-3, 1⟩
  val_inv := by ext <;> norm_num [re_mul, im_mul]
  inv_val := by ext <;> norm_num [re_mul, im_mul]

def act : Rˣ →* MulAut (Multiplicative R) where
  toFun c :=
    { toFun := fun x => Multiplicative.ofAdd ((c : R) * x.toAdd)
      invFun := fun x => Multiplicative.ofAdd ((↑c⁻¹ : R) * x.toAdd)
      left_inv := fun x => by simp [← mul_assoc]
      right_inv := fun x => by simp [← mul_assoc]
      map_mul' := fun x y => by
        change (c : R) * (x.toAdd + y.toAdd) = _
        exact mul_add _ _ _ }
  map_one' := by
    apply MulEquiv.ext
    intro x
    change Multiplicative.ofAdd ((1 : R) * x.toAdd) = x
    simp
  map_mul' a b := by
    apply MulEquiv.ext
    intro x
    change (↑a * ↑b : R) * x.toAdd = ↑a * (↑b * x.toAdd)
    exact mul_assoc _ _ _

abbrev G := SemidirectProduct (Multiplicative R) Rˣ act
def trn (x : R) : G := SemidirectProduct.inl (Multiplicative.ofAdd x)
def scl (c : Rˣ) : G := SemidirectProduct.inr c

def lift (I : Ideal R) : Subgroup G where
  carrier := {g | g.left.toAdd ∈ I}
  one_mem' := I.zero_mem
  mul_mem' := fun {x _} hx hy => I.add_mem hx (I.mul_mem_left (x.right : R) hy)
  inv_mem' := fun {x} hx => I.mul_mem_left (↑x.right⁻¹ : R) (I.neg_mem hx)

abbrev H := lift ⊥

lemma scl_mem {T : Subgroup G} (hT : H ≤ T) (c : Rˣ) : scl c ∈ T := hT (by
  change (0 : R) ∈ (⊥ : Ideal R)
  exact (⊥ : Ideal R).zero_mem)

lemma trn_equiv {T : Subgroup G} (hT : H ≤ T) (g : G) : g ∈ T ↔ trn g.left.toAdd ∈ T := by
  have e : trn g.left.toAdd * scl g.right = g := by
    apply SemidirectProduct.ext <;> simp [trn, scl]
  constructor
  · intro hg
    have hg' : trn g.left.toAdd * scl g.right ∈ T := e.symm ▸ hg
    simpa only [mul_inv_cancel_right] using T.mul_mem hg' (T.inv_mem (scl_mem hT g.right))
  · intro hg
    exact e ▸ T.mul_mem hg (scl_mem hT g.right)

def restrictAdd (T : Subgroup G) : AddSubgroup R where
  carrier := {x | trn x ∈ T}
  zero_mem' := by change (1 : G) ∈ T; exact T.one_mem
  add_mem' hx hy := by
    change trn (_ + _) ∈ T
    rw [show ∀ x y : R, trn (x + y) = trn x * trn y from fun x y =>
      SemidirectProduct.inl.map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)]
    exact T.mul_mem hx hy
  neg_mem' hx := by
    change trn (-_) ∈ T
    rw [show ∀ x : R, trn (-x) = (trn x)⁻¹ from fun x =>
      SemidirectProduct.inl.map_inv (Multiplicative.ofAdd x)]
    exact T.inv_mem hx

lemma u_mul_mem {T : Subgroup G} (hT : H ≤ T) {x : R} (hx : x ∈ restrictAdd T) :
    (u : R) * x ∈ restrictAdd T := by
  have e : scl u * trn x * (scl u)⁻¹ = trn ((u : R) * x) := by
    apply SemidirectProduct.ext
    · have h (c : Rˣ) : (act c) (1 : Multiplicative R) = 1 := map_one (act c)
      simp only [scl, trn, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
        SemidirectProduct.left_inl, SemidirectProduct.mul_right, SemidirectProduct.right_inr,
        SemidirectProduct.right_inl, SemidirectProduct.inv_left, inv_one, h, one_mul, mul_one]
      rfl
    · simp [scl, trn]
  change trn ((u : R) * x) ∈ T
  rw [← e]
  exact T.mul_mem (T.mul_mem (scl_mem hT u) hx) (T.inv_mem (scl_mem hT u))

def restrict (T : Subgroup G) (hT : H ≤ T) : Ideal R where
  carrier := restrictAdd T
  zero_mem' := (restrictAdd T).zero_mem
  add_mem' := (restrictAdd T).add_mem
  smul_mem' r x hx := by
    change r * x ∈ restrictAdd T
    have e : r * x = (r.re - 3 * r.im) • x + r.im • ((u : R) * x) := by
      ext <;> simp [u, re_mul, im_mul, zsmul_eq_mul] <;> ring
    rw [e]
    exact (restrictAdd T).add_mem ((restrictAdd T).zsmul_mem hx _)
      ((restrictAdd T).zsmul_mem (u_mul_mem hT hx) _)

lemma lift_restrict (T : Subgroup G) (hT : H ≤ T) : lift (restrict T hT) = T := by
  ext g
  exact (trn_equiv hT g).symm

lemma lift_le_lift {I J : Ideal R} : lift I ≤ lift J ↔ I ≤ J := by
  constructor
  · intro h x hx
    exact (h (show trn x ∈ lift I from hx) : trn x ∈ lift J)
  · intro h x hx
    exact h (show x.left.toAdd ∈ I from hx)

lemma lift_inf (I J : Ideal R) : lift (I ⊓ J) = lift I ⊓ lift J := rfl

lemma lift_sup (I J : Ideal R) : lift (I ⊔ J) = lift I ⊔ lift J := by
  have hT : H ≤ lift I ⊔ lift J := (lift_le_lift.mpr bot_le).trans le_sup_left
  apply le_antisymm _ (sup_le (lift_le_lift.mpr le_sup_left) (lift_le_lift.mpr le_sup_right))
  let L := restrict (lift I ⊔ lift J) hT
  have e : lift L = lift I ⊔ lift J := lift_restrict _ _
  have hI : lift I ≤ lift L := by rw [e]; exact le_sup_left
  have hJ : lift J ≤ lift L := by rw [e]; exact le_sup_right
  rw [← e]
  exact lift_le_lift.mpr (sup_le (lift_le_lift.mp hI) (lift_le_lift.mp hJ))

lemma distrib (A B C : Subgroup G) (ha : H ≤ A) (hb : H ≤ B) (hc : H ≤ C) :
    A ⊓ (B ⊔ C) = A ⊓ B ⊔ A ⊓ C := by
  have e : restrict A ha ⊓ (restrict B hb ⊔ restrict C hc) =
      restrict A ha ⊓ restrict B hb ⊔ restrict A ha ⊓ restrict C hc :=
    @inf_sup_left (Ideal R) dedekindDistrib _ _ _
  simpa only [lift_inf, lift_sup, lift_restrict] using congrArg lift e

def P : Ideal R where
  carrier := {x | 2 ∣ x.re}
  zero_mem' := by change (2 : ℤ) ∣ 0; simp
  add_mem' hx hy := dvd_add hx hy
  smul_mem' r x hx := by
    change 2 ∣ x.re at hx
    obtain ⟨k, hk⟩ := hx
    change 2 ∣ (r * x).re
    refine ⟨r.re * k + 5 * r.im * x.im, ?_⟩
    simp [re_mul, hk]
    ring

abbrev a : R := ⟨2, 0⟩
abbrev b : R := ⟨0, 1⟩
abbrev S : Set G := {trn a, trn b}

lemma norm_formula (x : R) : norm x = x.re ^ 2 - 10 * x.im ^ 2 := by
  simp [norm_def, pow_two]
  ring

lemma impossible (x : R) (hx : x ∈ P) (ha : x ∣ a) (hb : x ∣ b) : False := by
  have h₄ : norm x ∣ (4 : ℤ) := by
    obtain ⟨y, hy⟩ := ha
    refine ⟨norm y, ?_⟩
    rw [← map_mul, ← hy]
    norm_num [norm_formula, a]
  have h₁₀ : norm x ∣ (-10 : ℤ) := by
    obtain ⟨y, hy⟩ := hb
    refine ⟨norm y, ?_⟩
    rw [← map_mul, ← hy]
    norm_num [norm_formula, b]
  have h₂ : norm x ∣ (2 : ℤ) := by
    have hh := dvd_add (dvd_mul_of_dvd_right h₄ 3) h₁₀
    norm_num at hh
    exact hh
  have ht : 2 ∣ norm x := by
    change 2 ∣ x.re at hx
    rw [norm_formula]
    exact dvd_sub (dvd_pow hx (by decide)) ⟨5 * x.im ^ 2, by ring⟩
  have hbound := Int.natAbs_le_of_dvd_ne_zero h₂ (by decide)
  have hn : norm x ≠ 0 := by intro e; rw [e] at h₂; norm_num at h₂
  have hs : norm x = 2 ∨ norm x = -2 := by omega
  have hs' : (norm x) % 5 = 2 ∨ (norm x) % 5 = 3 := by rcases hs with h | h <;> norm_num [h]
  rw [norm_formula, Int.sub_emod, pow_two, Int.mul_emod x.re x.re, Int.mul_emod 10] at hs'
  have hh : 0 ≤ x.re % 5 ∧ x.re % 5 < 5 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hc : x.re % 5 = 0 ∨ x.re % 5 = 1 ∨ x.re % 5 = 2 ∨
      x.re % 5 = 3 ∨ x.re % 5 = 4 := by omega
  rcases hc with e | e | e | e | e <;> norm_num [e] at hs'

lemma no_gen (g : G) : H ⊔ Subgroup.closure S ≠ H ⊔ Subgroup.closure {g} := by
  intro e
  have hP : H ⊔ Subgroup.closure S ≤ lift P := by
    refine sup_le (lift_le_lift.mpr bot_le) ((Subgroup.closure_le (lift P)).mpr ?_)
    intro z hz
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · change (2 : ℤ) ∣ 2
      simp
    · change (2 : ℤ) ∣ 0
      simp
  have hg : g ∈ H ⊔ Subgroup.closure ({g} : Set G) :=
    Subgroup.mem_sup_right (Subgroup.mem_closure_singleton_self g)
  have hp : g.left.toAdd ∈ P := hP (e.symm ▸ hg)
  let J := Ideal.span ({g.left.toAdd} : Set R)
  have hJ : H ⊔ Subgroup.closure ({g} : Set G) ≤ lift J := by
    refine sup_le (lift_le_lift.mpr bot_le) ((Subgroup.closure_le (lift J)).mpr ?_)
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hgen : ∀ z ∈ S, z.left.toAdd ∈ J := fun z hz =>
    hJ (e ▸ Subgroup.mem_sup_right (Subgroup.subset_closure hz))
  have ha : a ∈ J := hgen (trn a) (by simp)
  have hb : b ∈ J := hgen (trn b) (by simp)
  exact impossible _ hp (Ideal.mem_span_singleton.mp ha) (Ideal.mem_span_singleton.mp hb)

end OMA.Ore

open OMA.Ore in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323887.main) := by
  intro h
  let f : ULift G ≃* G := { Equiv.ulift with map_mul' := fun _ _ => rfl }
  let F := f.mapSubgroup
  let H' := F.symm H
  have eH : F H' = H := F.apply_symm_apply H
  have hd : ∀ A ∈ Set.Icc H' ⊤, ∀ B ∈ Set.Icc H' ⊤, ∀ C ∈ Set.Icc H' ⊤,
      A ⊓ (B ⊔ C) = A ⊓ B ⊔ A ⊓ C := by
    intro A ha B hb C hc
    apply F.injective
    simp only [F.map_sup, F.map_inf]
    exact distrib (F A) (F B) (F C) (eH ▸ F.monotone ha.1)
      (eH ▸ F.monotone hb.1) (eH ▸ F.monotone hc.1)
  have hS : S.Finite := (Set.finite_singleton _).insert _
  obtain ⟨g, hg⟩ := h (ULift G) H' hd (f.symm '' S) (hS.image _)
  apply no_gen (f g)
  have eS : f '' (f.symm '' S) = S := by simp [Set.image_image]
  have hc (T : Set (ULift G)) : F (Subgroup.closure T) = Subgroup.closure (f '' T) :=
    MonoidHom.map_closure f.toMonoidHom T
  simpa only [F.map_sup, eH, hc, eS, Set.image_singleton] using congrArg F hg
