import OMAStatements.S_mo_358529
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

namespace MixedExample
open OMA.S_mo_358529 MulOpposite
open scoped TensorProduct

section
variable (T : Type) [Ring T]

def lmul : T →ₐ[ℤ] Module.End ℤ T where
  toFun a := LinearMap.mulLeft ℤ a
  map_one' := by ext z; simp
  map_mul' a b := by ext z; simp [mul_assoc]
  map_zero' := by ext z; simp
  map_add' a b := by ext z; simp [add_mul]
  commutes' r := by ext z; simp

def rmul : Tᵐᵒᵖ →ₐ[ℤ] Module.End ℤ T where
  toFun b := LinearMap.mulRight ℤ b.unop
  map_one' := by ext z; simp
  map_mul' a b := by ext z; simp [mul_assoc]
  map_zero' := by ext z; simp
  map_add' a b := by ext z; simp [mul_add]
  commutes' r := by ext z; simp [Int.cast_comm]

lemma commute_mul (a : T) (b : Tᵐᵒᵖ) : Commute (lmul T a) (rmul T b) := by
  ext z
  simp [lmul, rmul, mul_assoc]

lemma bimodule_tmul (a b z : T) :
    letI := bimoduleAction T
    (a ⊗ₜ[ℤ] op b) • z = a * (z * b) := by
  change ((Algebra.TensorProduct.lift (lmul T) (rmul T) (commute_mul T)) (a ⊗ₜ[ℤ] op b)) z = _
  rw [Algebra.TensorProduct.lift_tmul]
  rfl
end

abbrev R := ZMod 4
abbrev K := ZMod 2
abbrev S := R × R
abbrev V := R × K
def red : R →+* K := ZMod.castHom (by decide : 2 ∣ 4) K
def left : S →+* V := (RingHom.fst _ _).prod (red.comp (RingHom.snd _ _))
def right : S →+* V := (RingHom.snd _ _).prod (red.comp (RingHom.fst _ _))
instance : Module S V := Module.compHom V left
instance : Module Sᵐᵒᵖ V := Module.compHom V (right.fromOpposite (fun _ _ => mul_comm _ _))
instance : SMulCommClass S Sᵐᵒᵖ V where
  smul_comm a b c := show left a * (right b.unop * c) = right b.unop * (left a * c) by ac_rfl
abbrev A := TrivSqZeroExt S V
instance : Finite A := Finite.of_injective (fun a : A => (a.fst, a.snd)) (by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  cases h
  rfl)
instance : Finite Aᵐᵒᵖ := Finite.of_injective MulOpposite.unop MulOpposite.unop_injective

def mk (a b x : R) (y : K) : A := ⟨(a,b),(x,y)⟩
def e : A := mk 1 0 0 0
def f : A := mk 0 1 0 0
def x : A := mk 0 0 1 0
def y : A := mk 0 0 0 1
lemma mul_mk (a b c d p q : R) (r s : K) :
  mk a b p r * mk c d q s = mk (a*c) (b*d) (a*q+d*p) (red b*s+red c*r) := rfl
lemma add_mk (a b c d p q : R) (r s : K) :
  mk a b p r + mk c d q s = mk (a+c) (b+d) (p+q) (r+s) := rfl
@[simp] lemma mk_zero : mk 0 0 0 0 = (0 : A) := rfl

abbrev B := A ⊗[ℤ] Aᵐᵒᵖ
noncomputable instance : Ring B := Algebra.TensorProduct.instRing
noncomputable instance : Module B A := bimoduleAction A
noncomputable def t (a b : A) : B := TensorProduct.tmul ℤ a (op b)
lemma t_smul (a b z : A) : t a b • z = a * (z * b) := bimodule_tmul A a b z
lemma t_mul (a b c d : A) : t a b * t c d = t (a*c) (d*b) := Algebra.TensorProduct.tmul_mul_tmul _ _ _ _
lemma t_add_left (a b c : A) : t (a+b) c = t a c + t b c := TensorProduct.add_tmul _ _ _
lemma t_add_right (a b c : A) : t a (b+c) = t a b + t a c := TensorProduct.tmul_add _ _ _
lemma t_zero (a : A) : t 0 a = 0 := TensorProduct.zero_tmul _ _
lemma t_zero' (a : A) : t a 0 = 0 := TensorProduct.tmul_zero _ _
lemma slide (n : ℕ) (a b : A) : t (n • a) b = t a (n • b) := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, t_zero, t_zero']
  | succ n ih => rw [succ_nsmul, succ_nsmul, t_add_left, t_add_right, ih]
lemma nat_R (a : R) : ∃ n : ℕ, a = n := ⟨a.val, (ZMod.natCast_zmod_val _).symm⟩
lemma nat_K (a : K) : ∃ n : ℕ, a = n := ⟨a.val, (ZMod.natCast_zmod_val _).symm⟩
lemma smul_mk (n : ℕ) (a b p : R) (r : K) :
  n • mk a b p r = mk (n*a) (n*b) (n*p) (n*r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ih, add_mk]; simp [Nat.cast_succ, add_mul]
noncomputable def h : B := t x e + t f x + t y f + t e y
lemma h_left (a b p : R) (r : K) :
    t (mk a b p r) 1 * h =
    t (mk 0 0 a 0) e + t (mk 0 b p 0) x + t (mk 0 0 0 (red b)) f + t (mk a 0 0 r) y := by
  rw [h, mul_add, mul_add, mul_add]
  simp only [t_mul, mul_one, one_mul, e, f, x, y, mul_mk, mul_zero, zero_mul, add_zero, zero_add, map_zero, map_one]
lemma h_right (a b p : R) (r : K) :
    t 1 (mk a b p r) * h =
    t x (mk a 0 p 0) + t f (mk 0 0 b 0) + t y (mk 0 b 0 r) + t e (mk 0 0 0 (red a)) := by
  rw [h, mul_add, mul_add, mul_add]
  simp only [t_mul, mul_one, one_mul, e, f, x, y, mul_mk, mul_zero, zero_mul, add_zero, zero_add, map_zero, map_one]
lemma h_comm (z : A) : t z 1 * h = t 1 z * h := by
  obtain ⟨⟨a,b⟩,p,r⟩ := z
  change t (mk a b p r) 1 * h = t 1 (mk a b p r) * h
  rw [h_left, h_right]
  obtain ⟨a,rfl⟩ := nat_R a
  obtain ⟨b,rfl⟩ := nat_R b
  obtain ⟨p,rfl⟩ := nat_R p
  obtain ⟨r,rfl⟩ := nat_K r
  simp only [map_natCast]
  have h1 (m n : ℕ) : mk 0 (m : R) n 0 = m • f + n • x := by
    simp only [f, x, smul_mk, add_mk, mul_one, mul_zero, zero_add, add_zero]
  have h2 (m n : ℕ) : mk (m : R) 0 0 n = m • e + n • y := by
    simp only [e, y, smul_mk, add_mk, mul_one, mul_zero, zero_add, add_zero]
  have h3 (m n : ℕ) : mk (m : R) 0 n 0 = m • e + n • x := by
    simp only [e, x, smul_mk, add_mk, mul_one, mul_zero, zero_add, add_zero]
  have h4 (m n : ℕ) : mk 0 (m : R) 0 n = m • f + n • y := by
    simp only [f, y, smul_mk, add_mk, mul_one, mul_zero, zero_add, add_zero]
  have hx (n : ℕ) : mk 0 0 n 0 = n • x := by
    simp only [x, smul_mk, mul_one, mul_zero]
  have hy (n : ℕ) : mk 0 0 0 n = n • y := by
    simp only [y, smul_mk, mul_one, mul_zero]
  simp only [h1 b p, h2 a r, h3 a p, h4 b r, hx, hy, t_add_left, t_add_right, slide]
  ac_rfl

set_option synthInstance.maxHeartbeats 200000 in
noncomputable def emb : A →ₗ[B] B where
  toFun z := t z 1 * h
  map_add' a b := by rw [t_add_left, add_mul]
  map_smul' c z := by
    change t (c • z : A) 1 * h = c * (t z 1 * h)
    induction c using TensorProduct.induction_on with
    | zero => simp only [zero_smul, t_zero, zero_mul]
    | add a b ih jh => rw [add_smul, t_add_left, add_mul, ih, jh, add_mul]
    | tmul a b =>
      change t (t a b.unop • z) 1 * h = t a b.unop * (t z 1 * h)
      rw [t_smul, ← mul_assoc a, ← mul_assoc, t_mul, one_mul]
      calc
        _ = t (a*z) 1 * (t b.unop 1 * h) := by rw [← mul_assoc, t_mul, mul_one]
        _ = t (a*z) 1 * (t 1 b.unop * h) := by rw [h_comm]
        _ = _ := by rw [← mul_assoc, t_mul, mul_one, mul_one]

def pe : A →+ R := ⟨⟨fun a => a.fst.1, rfl⟩, fun _ _ => rfl⟩
def pf : A →+ R := ⟨⟨fun a => a.fst.2, rfl⟩, fun _ _ => rfl⟩
def px : A →+ R := ⟨⟨fun a => a.snd.1, rfl⟩, fun _ _ => rfl⟩
def py : A →+ K := ⟨⟨fun a => a.snd.2, rfl⟩, fun _ _ => rfl⟩
lemma pe_mk (a b p : R) (r : K) : pe (mk a b p r) = a := rfl
lemma pf_mk (a b p : R) (r : K) : pf (mk a b p r) = b := rfl
lemma px_mk (a b p : R) (r : K) : px (mk a b p r) = p := rfl
lemma py_mk (a b p : R) (r : K) : py (mk a b p r) = r := rfl

noncomputable def pair {C : Type} [Ring C] (p q : A →+ C) : B →ₗ[ℤ] C :=
  (LinearMap.mul' ℤ C).comp (TensorProduct.map p.toIntLinearMap
    (q.comp (MulOpposite.opAddEquiv.symm.toAddMonoidHom)).toIntLinearMap)
lemma pair_t {C : Type} [Ring C] (p q : A →+ C) (a b : A) :
    pair p q (t a b) = p a * q b := by
  simp only [pair, t]
  rfl

lemma emb_inj : Function.Injective emb := by
  rintro ⟨⟨a,b⟩,p,r⟩ ⟨⟨a',b'⟩,p',r'⟩ hab
  change t (mk a b p r) 1 * h = t (mk a' b' p' r') 1 * h at hab
  rw [h_left, h_left] at hab
  have ha : a = a' := by
    simpa only [map_add, pair_t, e, f, x, y, px_mk, pe_mk, mul_one, mul_zero, zero_mul, add_zero] using congrArg (pair px pe) hab
  have hb : b = b' := by
    simpa only [map_add, pair_t, e, f, x, y, pf_mk, px_mk, mul_one, mul_zero, zero_mul, add_zero, zero_add] using congrArg (pair pf px) hab
  have hp : p = p' := by
    simpa only [map_add, pair_t, e, f, x, y, px_mk, mul_one, mul_zero, zero_mul, add_zero, zero_add] using congrArg (pair px px) hab
  have hr : r = r' := by
    simpa only [map_add, pair_t, e, f, x, y, py_mk, mul_one, mul_zero, zero_mul, add_zero, zero_add] using congrArg (pair py py) hab
  subst a' b' p' r'
  rfl

structure Pack where
  carrier : Type
  ag : AddCommGroup carrier
  mdl : @Module B carrier inferInstance ag.toAddCommMonoid

noncomputable def pack : ℕ → Pack
  | 0 => ⟨A, inferInstance, inferInstance⟩
  | _+1 => ⟨B ⧸ emb.range, inferInstance, inferInstance⟩

lemma is_syz : IsBimoduleSyzygy A 1 := by
  unfold IsBimoduleSyzygy
  refine ⟨fun i => (pack i.val).carrier, fun i => (pack i.val).ag,
    fun i => (pack i.val).mdl, fun _ => B, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact emb
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact emb.range.mkQ
  · exact ⟨LinearEquiv.refl B A⟩
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact ⟨emb_inj, emb.range.mkQ_surjective, Submodule.ker_mkQ _⟩

def sndRing : A →+* R where
  toFun a := a.fst.2
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
instance : Module A R := Module.compHom R sndRing
instance : Module A K := Module.compHom K (red.comp sndRing)

def yMap : K →ₗ[A] A where
  toFun r := mk 0 0 0 r
  map_add' a b := by simp only [add_mk, add_zero]
  map_smul' a r := by
    obtain ⟨⟨a,b⟩,p,s⟩ := a
    change mk 0 0 0 (red b * r) = mk a b p s * mk 0 0 0 r
    simp only [mul_mk, mul_zero, zero_mul, map_zero, add_zero]

lemma k_cases (a : K) : a = 0 ∨ a = 1 := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a
lemma cast_double (b : R) (r : K) :
    (2 : R) * (↑(red b * r).val : R) = b * ((2 : R) * (↑r.val : R)) :=
  (show ∀ (b : ZMod 4) (r : ZMod 2),
    (2 : ZMod 4) * ↑(red b * r).val = b * (2 * ↑r.val) by decide) b r

def doubleMap : K →ₗ[A] R where
  toFun r := 2 * (↑r.val : R)
  map_add' a b := by
    rcases k_cases a with rfl | rfl <;> rcases k_cases b with rfl | rfl <;> rfl
  map_smul' a r := cast_double (sndRing a) r

lemma double_inj : Function.Injective doubleMap := by
  intro a b h
  rcases k_cases a with rfl | rfl <;> rcases k_cases b with rfl | rfl
  · rfl
  · exact False.elim ((show (0 : ZMod 4) ≠ 2 by decide) h)
  · exact False.elim ((show (2 : ZMod 4) ≠ 0 by decide) h)
  · rfl

lemma no_embed (I : Type) [AddCommGroup I] [Module A I] [Module.Injective A I]
    [Module.Projective A I] (i : A →ₗ[A] I) (mi : Function.Injective i) : False := by
  obtain ⟨q, hq⟩ := Module.Injective.extension_property A I K R doubleMap double_inj (i.comp yMap)
  have hq' := DFunLike.congr_fun hq (1 : K)
  change q (2 : R) = i y at hq'
  have hd : (2 : R) = (2 : ℕ) • (1 : R) := by simp
  rw [hd, map_nsmul] at hq'
  obtain ⟨P, _, _, _, l, s, hs⟩ := (Module.Projective.iff_split (R := A) (P := I)).mp inferInstance
  let b := Module.Free.chooseBasis A P
  have hh : ∀ c d : A, y * c = (2 : ℕ) • d → y * c = 0 := by
    rintro ⟨⟨a,b⟩,p,r⟩ ⟨⟨a',b'⟩,p',r'⟩ hh
    change mk 0 0 0 1 * mk a b p r = (2 : ℕ) • mk a' b' p' r' at hh
    change mk 0 0 0 1 * mk a b p r = 0
    rw [mul_mk] at hh ⊢
    simp only [zero_mul, mul_zero, zero_add, mul_one, map_zero] at hh ⊢
    have hz := congrArg (fun w : A => w.snd.2) hh
    change red a = (2 : ℕ) • r' at hz
    have hzero : (2 : ℕ) • r' = 0 := by
      rcases k_cases r' with rfl | rfl <;> rfl
    rw [hz, hzero, mk_zero]
  have hz (j : Module.Free.ChooseBasisIndex A P) : (b.coord j) (l (i y)) = 0 := by
    let g := (b.coord j).comp (l.comp i)
    have h1 : g y = y * g 1 := by simpa using (g.map_smul y (1 : A))
    have h2 : g y = (2 : ℕ) • ((b.coord j) (l (q (1 : R)))) := by
      change (b.coord j) (l (i y)) = _
      rw [← hq', map_nsmul, map_nsmul]
    change g y = 0
    rw [h1]
    exact hh _ _ (h1.symm.trans h2)
  have z : l (i y) = 0 := by
    apply b.repr.injective
    apply Finsupp.ext
    intro j
    simpa [Module.Basis.coord_apply] using hz j
  have hz' := DFunLike.congr_fun hs (i y)
  change s (l (i y)) = i y at hz'
  rw [z, map_zero] at hz'
  have hy := mi (hz'.symm.trans i.map_zero.symm)
  exact (show (1 : ZMod 2) ≠ 0 by decide) (congrArg (fun a : A => a.snd.2) hy)

lemma no_dom : ¬ HasDomDimGe A 1 := by
  rintro ⟨D, _, _, I, _, _, pr, inj, ι, π, ⟨eqv⟩, seq⟩
  have := pr (0 : Fin 1)
  have := inj (0 : Fin 1)
  exact no_embed (I 0) ((ι 0).comp eqv.symm.toLinearMap) ((seq 0).1.comp eqv.symm.injective)
end MixedExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358529.main) := by
  intro h
  exact MixedExample.no_dom (h MixedExample.A 1 (by decide) MixedExample.is_syz)
