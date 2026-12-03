import OMAStatements.S_mo_288915

namespace OMA.M288915

open MulOpposite

universe a b
variable {R : Type}

abbrev S (R : Type) := R × R
abbrev B (R : Type) := R × S R
abbrev N (R : Type) := S R × S R

def diag (r : R) : S R := (r, r)

variable [Ring R]

@[simp] lemma diag_zero : diag (0 : R) = 0 := rfl
@[simp] lemma diag_one : diag (1 : R) = 1 := rfl
@[simp] lemma diag_add (x y : R) : diag (x + y) = diag x + diag y := rfl
@[simp] lemma diag_mul (x y : R) : diag (x * y) = diag x * diag y := rfl

instance leftModule : Module (B R) (N R) where
  smul b n := (diag b.1 * n.1, b.2 * n.2)
  one_smul n := by change ((diag (1 : R) * _, (1 : S R) * _) : N R) = n; simp
  mul_smul x y n := by
    change ((diag (x.1 * y.1) * n.1, (x.2 * y.2) * n.2) : N R) =
      (diag x.1 * (diag y.1 * n.1), x.2 * (y.2 * n.2))
    simp [mul_assoc]
  smul_zero x := by change ((diag x.1 * 0, x.2 * 0) : N R) = 0; simp
  smul_add x n m := by
    change ((diag x.1 * (n.1 + m.1), x.2 * (n.2 + m.2)) : N R) =
      (diag x.1 * n.1 + diag x.1 * m.1, x.2 * n.2 + x.2 * m.2)
    simp [mul_add]
  zero_smul n := by change ((diag (0 : R) * n.1, 0 * n.2) : N R) = 0; simp
  add_smul x y n := by
    change ((diag (x.1 + y.1) * n.1, (x.2 + y.2) * n.2) : N R) =
      (diag x.1 * n.1 + diag y.1 * n.1, x.2 * n.2 + y.2 * n.2)
    simp [add_mul]

instance rightModule : Module (B R)ᵐᵒᵖ (N R) where
  smul x n := (n.1 * x.unop.2, n.2 * diag x.unop.1)
  one_smul n := by change ((n.1 * 1, n.2 * diag (1 : R)) : N R) = n; simp
  mul_smul x y n := by
    change ((n.1 * (y.unop.2 * x.unop.2), n.2 * diag (y.unop.1 * x.unop.1)) : N R) =
      ((n.1 * y.unop.2) * x.unop.2, (n.2 * diag y.unop.1) * diag x.unop.1)
    simp [mul_assoc]
  smul_zero x := by change ((0 * x.unop.2, 0 * diag x.unop.1) : N R) = 0; simp
  smul_add x n m := by
    change (((n.1 + m.1) * x.unop.2, (n.2 + m.2) * diag x.unop.1) : N R) =
      (n.1 * x.unop.2 + m.1 * x.unop.2, n.2 * diag x.unop.1 + m.2 * diag x.unop.1)
    simp [add_mul]
  zero_smul n := by change ((n.1 * 0, n.2 * diag (0 : R)) : N R) = 0; simp
  add_smul x y n := by
    change ((n.1 * (x.unop.2 + y.unop.2), n.2 * diag (x.unop.1 + y.unop.1)) : N R) =
      (n.1 * x.unop.2 + n.1 * y.unop.2, n.2 * diag x.unop.1 + n.2 * diag y.unop.1)
    simp [mul_add]

instance : SMulCommClass (B R) (B R)ᵐᵒᵖ (N R) where
  smul_comm x y n := by
    change ((diag x.1 * (n.1 * y.unop.2), x.2 * (n.2 * diag y.unop.1)) : N R) =
      ((diag x.1 * n.1) * y.unop.2, (x.2 * n.2) * diag y.unop.1)
    simp [mul_assoc]

-- Two diagonal blocks and two off-diagonal blocks whose products vanish.
abbrev A (R : Type) := ULift.{a} (TrivSqZeroExt (B R) (N R))
abbrev X (R : Type) := ULift.{b} R

def p (x : A R) : R := x.down.fst.1
def q (x : A R) : S R := x.down.fst.2
def u (x : A R) : S R := x.down.snd.1
def v (x : A R) : S R := x.down.snd.2

def mk (r : R) (s t w : S R) : A R := ⟨((r,s),(t,w))⟩

@[simp] lemma p_mk {T : Type} (r : T) (s t w : S T) : p (mk.{a} r s t w) = r := rfl
@[simp] lemma q_mk {T : Type} (r : T) (s t w : S T) : q (mk.{a} r s t w) = s := rfl
@[simp] lemma u_mk {T : Type} (r : T) (s t w : S T) : u (mk.{a} r s t w) = t := rfl
@[simp] lemma v_mk {T : Type} (r : T) (s t w : S T) : v (mk.{a} r s t w) = w := rfl
@[simp] lemma p_zero : p (0 : A.{a} R) = 0 := rfl
@[simp] lemma q_zero : q (0 : A.{a} R) = 0 := rfl
@[simp] lemma u_zero : u (0 : A.{a} R) = 0 := rfl
@[simp] lemma v_zero : v (0 : A.{a} R) = 0 := rfl
@[simp] lemma p_add (x y : A R) : p (x + y) = p x + p y := rfl
@[simp] lemma q_add (x y : A R) : q (x + y) = q x + q y := rfl
@[simp] lemma u_add (x y : A R) : u (x + y) = u x + u y := rfl
@[simp] lemma v_add (x y : A R) : v (x + y) = v x + v y := rfl
@[simp] lemma p_mul (x y : A R) : p (x*y) = p x * p y := rfl
@[simp] lemma q_mul (x y : A R) : q (x*y) = q x * q y := rfl
@[simp] lemma u_mul (x y : A R) : u (x*y) = diag (p x) * u y + u x * q y := rfl
@[simp] lemma v_mul (x y : A R) : v (x*y) = q x * v y + v x * diag (p y) := rfl

lemma coordinates {T : Type} {x y : A T} (hp : p x = p y) (hq : q x = q y)
    (hu : u x = u y) (hv : v x = v y) : x = y :=
  ULift.ext _ _ (TrivSqZeroExt.ext (Prod.ext hp hq) (Prod.ext hu hv))

def arrow (t : S R) : A R := mk 0 0 t 0

@[simp] lemma mul_arrow (x : A R) (t : S R) : x * arrow t = arrow (diag (p x) * t) := by
  apply coordinates <;> simp [arrow]

@[simp] lemma arrow_mul (t : S R) (x : A R) : arrow t * x = arrow (t * q x) := by
  apply coordinates <;> simp [arrow]

@[simp] lemma arrow_add (s t : S R) : arrow.{a} (s+t) = arrow s + arrow t := by
  apply coordinates <;> simp [arrow]

@[simp] lemma arrow_zero : arrow.{a} (0 : S R) = 0 := rfl
@[simp] lemma u_arrow (t : S R) : u (arrow.{a} t) = t := rfl

def proj : A R →+* R where
  toFun := p
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

instance baseModule : Module (A R) R := Module.compHom R proj

abbrev D (R : Type) [Ring R] := Module.Dual (A.{a} R) (X.{b} R)
abbrev DD (R : Type) [Ring R] := OMA.S_mo_288915.Bidual (A.{a} R) (X.{b} R)

def dual (t : S R) : D.{a,b} R where
  toFun x := arrow (diag x.down * t)
  map_add' x y := by change arrow (diag (x.down + y.down) * t) = _; simp [add_mul]
  map_smul' y x := by
    change arrow (diag (p y * x.down) * t) = y * arrow (diag x.down * t)
    simp [mul_assoc]

@[simp] lemma dual_apply (t : S R) (x : X.{b} R) : dual.{a,b} t x = arrow (diag x.down * t) := rfl

@[simp] lemma dual_zero : dual.{a,b} (0 : S R) = 0 := by
  apply LinearMap.ext
  intro x
  simp

@[simp] lemma dual_smul (y : A.{a} R) (t : S R) : op y • dual.{a,b} t = dual (t * q y) := by
  apply LinearMap.ext
  intro x
  change arrow (diag x.down * t) * y = arrow (diag x.down * (t * q y))
  simp [mul_assoc]

lemma dual_value (f : D.{a,b} R) : f 1 = arrow (u (f 1)) := by
  have kill (y : A.{a} R) (hy : p y = 0) : y * f 1 = 0 := by
    have h := f.map_smul y (1 : X R)
    change f (ULift.up (p y * 1)) = y * f 1 at h
    have hz : (ULift.up (0 : R) : X.{b} R) = 0 := rfl
    simpa [hy, hz] using h.symm
  have h₁ := kill (mk 0 1 0 0) rfl
  have h₂ := kill (mk 0 0 0 1) rfl
  have hp : p (f 1) = 0 := by
    simpa [diag] using congrArg (fun y : A.{a} R => (v y).1) h₂
  have hq : q (f 1) = 0 := by simpa using congrArg q h₁
  have hv : v (f 1) = 0 := by simpa using congrArg v h₁
  apply coordinates <;> simp [arrow, hp, hq, hv]

lemma dual_eta (f : D.{a,b} R) : dual (u (f 1)) = f := by
  apply LinearMap.ext
  intro x
  have h := f.map_smul (mk x.down 0 0 0) (1 : X R)
  change f (ULift.up (x.down * 1)) = mk x.down 0 0 0 * f 1 at h
  rw [dual_value f] at h
  simpa using h.symm

lemma dual_coord_smul (y : (A.{a} R)ᵐᵒᵖ) (f : D.{a,b} R) :
    u ((y • f) 1) = u (f 1) * q y.unop := by
  change u (f 1 * y.unop) = _
  conv_lhs => rw [dual_value f]
  simp

def bidual (t : S R) : DD.{a,b} R where
  toFun f := arrow (t * u (f 1))
  map_add' f g := by simp [mul_add]
  map_smul' y f := by
    change arrow (t * u ((y • f) 1)) = arrow (t * u (f 1)) * y.unop
    rw [dual_coord_smul, arrow_mul, mul_assoc]

@[simp] lemma bidual_apply (t : S R) (f : D.{a,b} R) : bidual t f = arrow (t * u (f 1)) := rfl

@[simp] lemma bidual_at_dual (t s : S R) : bidual.{a,b} t (dual s) = arrow (t * s) := by
  change arrow (t * u (arrow (diag (1 : R) * s))) = _
  simp

lemma bidual_value (F : DD.{a,b} R) : F (dual 1) = arrow (u (F (dual 1))) := by
  have kill (y : A.{a} R) (hy : q y = 0) : F (dual 1) * y = 0 := by
    have h := F.map_smul (op y) (dual 1)
    change F (op y • dual 1) = F (dual 1) * y at h
    simpa [hy] using h.symm
  have h₁ := kill (mk 1 0 0 0) rfl
  have h₂ := kill (mk 0 0 0 1) rfl
  have hp : p (F (dual 1)) = 0 := by simpa using congrArg p h₁
  have hq : q (F (dual 1)) = 0 := by simpa using congrArg v h₂
  have hv : v (F (dual 1)) = 0 := by simpa using congrArg v h₁
  apply coordinates <;> simp [arrow, hp, hq, hv]

lemma bidual_eta (F : DD.{a,b} R) : bidual (u (F (dual 1))) = F := by
  apply LinearMap.ext
  intro f
  have h := F.map_smul (op (mk (0 : R) (u (f 1)) 0 0)) (dual 1)
  change F (op (mk (0 : R) (u (f 1)) 0 0) • dual 1) = F (dual 1) * _ at h
  rw [dual_smul, q_mk, one_mul, dual_eta] at h
  rw [bidual_value F] at h
  simpa using h.symm

lemma bidual_bijective : Function.Bijective (bidual.{a,b} (R := R)) := by
  constructor
  · intro s t h
    have h' := congrArg (fun F : DD.{a,b} R => u (F (dual 1))) h
    simpa only [bidual_at_dual, u_arrow, mul_one] using h'
  · intro F
    exact ⟨_, bidual_eta F⟩

lemma not_surj [Nontrivial R] :
    ¬ Function.Surjective (OMA.S_mo_288915.evaluation (A.{a} R) (X.{b} R)) := by
  rintro h
  obtain ⟨x, hx⟩ := h (bidual (1, 0))
  have hx' : arrow.{a} (diag x.down) = arrow ((1, 0) : S R) := by
    have he := congrArg (fun F : DD.{a,b} R => F (dual 1)) hx
    change dual 1 x = bidual (1, 0) (dual.{a,b} 1) at he
    simpa only [dual_apply, bidual_at_dual, mul_one] using he
  have hxy : diag x.down = ((1, 0) : S R) := congrArg u hx'
  exact one_ne_zero ((congrArg Prod.fst hxy).symm.trans (congrArg Prod.snd hxy))

lemma module_fp : Module.FinitePresentation (A.{a} R) (X.{b} R) := by
  let f := LinearMap.toSpanSingleton (A.{a} R) (X.{b} R) 1
  have hf (x : A.{a} R) : (f x).down = p x := mul_one _
  refine Module.finitePresentation_of_surjective f (fun r => ?_) ?_
  · refine ⟨mk r.down 0 0 0, ULift.ext _ _ ?_⟩
    rw [hf, p_mk]
  · let e : A.{a} R := mk 0 1 0 0
    let w : A.{a} R := mk 0 0 0 1
    let T : Set (A.{a} R) := {e, w}
    have he : e ∈ Submodule.span (A.{a} R) T := Submodule.subset_span (by simp [T])
    have hw : w ∈ Submodule.span (A.{a} R) T := Submodule.subset_span (by simp [T])
    have hker (x : A.{a} R) : x ∈ LinearMap.ker f ↔ p x = 0 := by
      rw [LinearMap.mem_ker, ← hf]
      exact ⟨congrArg ULift.down, ULift.ext _ _⟩
    have hs : Submodule.span (A.{a} R) T = LinearMap.ker f := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        intro x hx
        have hx' : x = e ∨ x = w := by simpa [T] using hx
        rcases hx' with rfl | rfl <;> simp [hker, e, w]
      · intro x hx
        have hx' := (hker x).mp hx
        have hsum : x * e + mk 0 (v x) 0 0 * w = x := by
          apply coordinates <;> simp [e, w, hx']
        have hm := (Submodule.span (A.{a} R) T).add_mem
          ((Submodule.span (A.{a} R) T).smul_mem x he)
          ((Submodule.span (A.{a} R) T).smul_mem (mk 0 (v x) 0 0) hw)
        change x * e + mk 0 (v x) 0 0 * w ∈ Submodule.span (A.{a} R) T at hm
        rwa [hsum] at hm
    rw [← hs]
    exact Submodule.fg_span ((Set.finite_singleton w).insert e)

def bidualMap (l r : R) : X.{b} R →ₗ[A.{a} R] DD.{a,b} R where
  toFun x := bidual (x.down * l, x.down * r)
  map_add' x y := by
    apply LinearMap.ext
    intro f
    change arrow ((((x.down + y.down) * l, (x.down + y.down) * r) : S R) * u (f 1)) =
      arrow (((x.down * l, x.down * r) : S R) * u (f 1)) +
      arrow (((y.down * l, y.down * r) : S R) * u (f 1))
    have h : (((x.down + y.down) * l, (x.down + y.down) * r) : S R) =
        (x.down * l, x.down * r) + (y.down * l, y.down * r) :=
      Prod.ext (add_mul _ _ _) (add_mul _ _ _)
    rw [h, add_mul, arrow_add]
  map_smul' y x := by
    apply LinearMap.ext
    intro f
    change arrow ((((p y * x.down) * l, (p y * x.down) * r) : S R) * u (f 1)) =
      y * arrow (((x.down * l, x.down * r) : S R) * u (f 1))
    have h : (((p y * x.down) * l, (p y * x.down) * r) : S R) =
        diag (p y) * (x.down * l, x.down * r) :=
      Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
    rw [h, mul_assoc, mul_arrow]

lemma bidualMap_bijective (l r : R) (h : Function.Bijective (fun x : R => (x*l, x*r))) :
    Function.Bijective (bidualMap.{a,b} l r) :=
  bidual_bijective.comp (h.comp Equiv.ulift.bijective)

-- Endomorphisms of integer sequences split into their two restrictions.
abbrev V := ℕ → ℤ
abbrev E := Module.End ℤ V

def cut (k : ℕ) : E where
  toFun f n := f (2*n+k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def put (k : ℕ) : E where
  toFun f n := if n % 2 = k then f (n / 2) else 0
  map_add' f g := by
    funext n
    change (if n % 2 = k then f (n / 2) + g (n / 2) else 0) = _
    by_cases h : n % 2 = k <;> simp [h]
  map_smul' c f := by
    funext n
    change (if n % 2 = k then c • f (n / 2) else 0) = _
    by_cases h : n % 2 = k <;> simp [h]

@[simp] lemma cut_apply (k : ℕ) (f : V) (n : ℕ) : cut k f n = f (2*n+k) := rfl
@[simp] lemma put_apply (k : ℕ) (f : V) (n : ℕ) :
    put k f n = if n % 2 = k then f (n / 2) else 0 := rfl

lemma cut_put (k j : ℕ) (hk : k < 2) : cut k * put j = if k = j then (1 : E) else 0 := by
  apply LinearMap.ext
  intro f
  funext n
  have hmod : (2*n+k)%2 = k := by omega
  have hdiv : (2*n+k)/2 = n := by omega
  by_cases h : k = j
  · rw [if_pos h]
    change put j f (2*n+k) = f n
    simp only [put_apply, hmod, hdiv, if_pos h]
  · rw [if_neg h]
    change put j f (2*n+k) = 0
    simp only [put_apply, hmod, if_neg h]

lemma put_cut : put 0 * cut 0 + put 1 * cut 1 = (1 : E) := by
  apply LinearMap.ext
  intro f
  funext n
  change put 0 (cut 0 f) n + put 1 (cut 1 f) n = f n
  by_cases h : n % 2 = 0
  · have h' : n % 2 ≠ 1 := by omega
    have hn : 2*(n/2)+0 = n := by omega
    simp only [put_apply, if_pos h, if_neg h', cut_apply, hn, add_zero]
  · have h' : n % 2 = 1 := by omega
    have hn : 2*(n/2)+1 = n := by omega
    simp only [put_apply, if_neg h, if_pos h', cut_apply, hn, zero_add]

lemma split_bijective : Function.Bijective (fun x : E => (x * put 0, x * put 1)) := by
  have h00 : cut 0 * put 0 = 1 := by simpa using cut_put 0 0 (by omega)
  have h01 : cut 0 * put 1 = 0 := by simpa using cut_put 0 1 (by omega)
  have h10 : cut 1 * put 0 = 0 := by simpa using cut_put 1 0 (by omega)
  have h11 : cut 1 * put 1 = 1 := by simpa using cut_put 1 1 (by omega)
  constructor
  · apply Function.LeftInverse.injective (g := fun fg : E × E => fg.1 * cut 0 + fg.2 * cut 1)
    intro x
    change (x * put 0) * cut 0 + (x * put 1) * cut 1 = x
    simp only [mul_assoc, ← mul_add, put_cut, mul_one]
  · rintro ⟨f, g⟩
    refine ⟨f * cut 0 + g * cut 1, Prod.ext ?_ ?_⟩ <;>
      simp [add_mul, mul_assoc, h00, h01, h10, h11]

end OMA.M288915

open OMA.M288915

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288915.main) := by
  intro h
  have hh := h (A E) (X E) (Or.inr module_fp)
  exact not_surj ((hh.mpr ⟨LinearEquiv.ofBijective (bidualMap (put 0) (put 1))
    (bidualMap_bijective _ _ split_bijective)⟩).2)
