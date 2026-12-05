import OMAStatements.S_mo_382510
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

open OMA.S_mo_382510
open Filter Asymptotics
open scoped TensorProduct BigOperators Topology
namespace OMA.Counter
universe u v
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
abbrev L := Unit ⊕ Bool
abbrev A := L × Bool
def deg (a : A) : ℤ := if a.2 then 1 else 0
def side (a : L) : Bool := match a with
  | .inl _ => false
  | .inr _ => true
abbrev W (n : ℕ) := Fin n → A
abbrev Labels (n : ℕ) := Fin n → L
def labels {n : ℕ} (w : W n) : Labels n := fun j => (w j).1
def lo {n : ℕ} (i : Fin (n-1)) : Fin n := ⟨i, by have := i.isLt; omega⟩
def hi {n : ℕ} (i : Fin (n-1)) : Fin n := ⟨i.val+1, by have := i.isLt; omega⟩
def bad {n : ℕ} (i : Fin (n-1)) (w : Labels n) : Prop := side (w (lo i)) = side (w (hi i))
instance {n} (i : Fin (n-1)) (w : Labels n) : Decidable (bad i w) := inferInstanceAs (Decidable (_ = _ : Prop))
def good {n : ℕ} (l : Labels n) := ∀ i, ¬ bad i l
instance {n} (l : Labels n) : Decidable (good l) := Fintype.decidableForallFintype
abbrev Good (n : ℕ) := {w : W n // good (labels w)}
def changeBit {n : ℕ} (w : W n) (i : Fin n) (t : Bool) : W n := Function.update w i ((w i).1,t)
@[simp] lemma label_change {n} (w : W n) (i : Fin n) (t : Bool) : labels (changeBit w i t) = labels w := by
  ext j
  by_cases h : j=i <;> simp [labels, changeBit, h]
@[simp] lemma bit_same {n} (w : W n) (i : Fin n) (t : Bool) : (changeBit w i t i).2 = t := by simp [changeBit]
@[simp] lemma bit_other {n} (w : W n) {i j : Fin n} (h : j ≠ i) (t : Bool) : (changeBit w i t j).2 = (w j).2 := by simp [changeBit, h]
lemma change_back {n} (w : W n) (i : Fin n) (t : Bool) : changeBit (changeBit w i t) i (w i).2 = w := by
  funext j
  by_cases h : j=i <;> simp [changeBit, h]
lemma changes_comm {n} (w : W n) {i j : Fin n} (h : i ≠ j) (t s : Bool) :
    changeBit (changeBit w i t) j s = changeBit (changeBit w j s) i t := by
  have h' := Ne.symm h
  simp only [changeBit, Function.update_of_ne h, Function.update_of_ne h']
  rw [Function.update_comm h]

noncomputable def G (B : Module.Basis A K V) (j : ℤ) : Submodule K V :=
  Submodule.span K (Set.range (fun a : {a : A // deg a = j} => B a.1))
lemma memG (B : Module.Basis A K V) (a : A) : B a ∈ G B (deg a) :=
  Submodule.subset_span ⟨⟨a,rfl⟩, rfl⟩
noncomputable def decomp (B : Module.Basis A K V) : V →ₗ[K] DirectSum ℤ (fun j => G B j) :=
  B.constr K (fun a => DirectSum.lof K ℤ (fun j => G B j) (deg a) ⟨B a, memG B a⟩)
noncomputable instance (B : Module.Basis A K V) : DirectSum.Decomposition (G B) := by
  apply DirectSum.Decomposition.ofLinearMap (G B) (decomp B)
  · apply B.ext
    intro a
    simp [decomp]
  · apply DirectSum.linearMap_ext
    intro j
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.coeLinearMap_lof]
    obtain ⟨x, hx⟩ := x
    induction hx using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨⟨a,ha⟩,rfl⟩ := hy
        subst j
        simp [decomp]
    | zero => change decomp B 0 = DirectSum.lof K ℤ _ j 0; simp
    | add x y hx hy ix iy =>
        change decomp B (x+y) = _
        rw [map_add, ix, iy, ← map_add]
        rfl
    | smul c x hx ix =>
        change decomp B (c • x) = _
        rw [map_smul, ix, ← map_smul]
        rfl

noncomputable def d (B : Module.Basis A K V) : Module.End K (V ⊗[K] V) :=
  (B.tensorProduct B).constr K (fun (a,b) =>
    if side a.1 = side b.1 ∧ a.2 ≠ true then B (a.1,true) ⊗ₜ[K] B b else 0)
@[simp] lemma d_on (B : Module.Basis A K V) (a b : A) :
    d B (B a ⊗ₜ[K] B b) =
      if side a.1 = side b.1 ∧ a.2 ≠ true then B (a.1,true) ⊗ₜ[K] B b else 0 := by
  rw [← Module.Basis.tensorProduct_apply]
  simp only [d, Module.Basis.constr_basis]
lemma d_sq (B : Module.Basis A K V) : (d B).comp (d B) = 0 := by
  apply (B.tensorProduct B).ext
  rintro ⟨a,b⟩
  simp only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, LinearMap.zero_apply]
  rw [d_on]
  split <;> simp
lemma tmul_grade (B : Module.Basis A K V) (a b : A) :
    B a ⊗ₜ[K] B b ∈ pairGrade (G B) (deg a + deg b) := by
  apply (le_iSup (fun p => LinearMap.range (TensorProduct.map (G B p).subtype (G B (deg a + deg b - p)).subtype)) (deg a))
  have hb : B b ∈ G B (deg a + deg b - deg a) := by simpa using memG B b
  exact ⟨(⟨B a,memG B a⟩ : G B (deg a)) ⊗ₜ[K] (⟨B b,hb⟩ : G B (deg a + deg b - deg a)), by simp⟩
lemma d_grade (B : Module.Basis A K V) (j : ℤ) :
    (pairGrade (G B) j).map (d B) ≤ pairGrade (G B) (j+1) := by
  rw [Submodule.map_le_iff_le_comap]
  apply iSup_le
  intro p x hx
  obtain ⟨z,rfl⟩ := hx
  change d B (TensorProduct.map (G B p).subtype (G B (j-p)).subtype z) ∈ pairGrade (G B) (j+1)
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa using (pairGrade (G B) (j+1)).add_mem hx hy
  | tmul x y =>
    simp only [TensorProduct.map_tmul, Submodule.subtype_apply]
    obtain ⟨x,hx⟩ := x
    obtain ⟨y,hy⟩ := y
    change d B (x ⊗ₜ[K] y) ∈ pairGrade (G B) (j+1)
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x₁ x₂ h₁ h₂ ih₁ ih₂ =>
      simpa [TensorProduct.add_tmul] using (pairGrade (G B) (j+1)).add_mem ih₁ ih₂
    | smul c x hx ih =>
      rw [← TensorProduct.smul_tmul' (R := K) c x y, map_smul]
      exact (pairGrade (G B) (j+1)).smul_mem c ih
    | mem x hx =>
      obtain ⟨⟨a,ha⟩,rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | zero => simp
      | add y₁ y₂ h₁ h₂ ih₁ ih₂ =>
        simpa [TensorProduct.tmul_add] using (pairGrade (G B) (j+1)).add_mem ih₁ ih₂
      | smul c y hy ih => simpa using (pairGrade (G B) (j+1)).smul_mem c ih
      | mem y hy =>
        obtain ⟨⟨b,hb⟩,rfl⟩ := hy
        rw [d_on]
        split
        · rename_i h
          have ha₀ : deg a = 0 := by cases hbit : a.2 <;> simp_all [deg]
          change deg a = p at ha
          change deg b = j-p at hb
          have hh : deg (a.1,true) + deg b = j+1 := by change 1 + deg b = j+1; omega
          rw [←hh]
          exact tmul_grade B _ _
        · exact Submodule.zero_mem _
lemma parity_id (B : Module.Basis A K V) (hK : (-1 : K) = 1) : parity (G B) = LinearMap.id := by
  have h : DirectSum.toModule K ℤ V (fun j => ((-1 : K)^j) • (G B j).subtype) = DirectSum.coeLinearMap (G B) := by
    simp only [hK, one_zpow, one_smul]
    rfl
  unfold parity
  rw [h]
  apply LinearMap.ext
  intro x
  exact (DirectSum.decomposeLinearEquiv (G B)).symm_apply_apply x

noncomputable def BW (B : Module.Basis A K V) (n : ℕ) : Module.Basis (W n) K (TensorPower K n V) :=
  Basis.piTensorProduct (fun _ : Fin n => B)
@[simp] lemma BW_on (B : Module.Basis A K V) {n : ℕ} (w : W n) :
    BW B n w = PiTensorProduct.tprod K (fun j => B (w j)) := by simp [BW, Basis.piTensorProduct_apply]
lemma mul_on {p q : ℕ} (x : Fin p → V) (y : Fin q → V) :
    TensorPower.mulEquiv (PiTensorProduct.tprod K x ⊗ₜ[K] PiTensorProduct.tprod K y) =
      PiTensorProduct.tprod K (Fin.append x y) := by
  simpa only [TensorPower.gMul_def] using TensorPower.tprod_mul_tprod K x y

def join {α : Type*} {p q n : ℕ} (h : p+q=n) (x : Fin p → α) (y : Fin q → α) : Fin n → α :=
  Fin.append x y ∘ Fin.cast h.symm
@[simp] lemma join_l {α : Type*} {p q n : ℕ} (h : p+q=n) (x : Fin p → α) (y : Fin q → α) (j : Fin p) :
    join h x y (Fin.cast h (Fin.castAdd q j)) = x j := by simp [join]
@[simp] lemma join_r {α : Type*} {p q n : ℕ} (h : p+q=n) (x : Fin p → α) (y : Fin q → α) (j : Fin q) :
    join h x y (Fin.cast h (Fin.natAdd p j)) = y j := by simp [join]
lemma join_ext {α : Type*} {p q n : ℕ} (h : p+q=n) (x y : Fin n → α)
    (hl : ∀ j : Fin p, x (Fin.cast h (Fin.castAdd q j)) = y (Fin.cast h (Fin.castAdd q j)))
    (hr : ∀ j : Fin q, x (Fin.cast h (Fin.natAdd p j)) = y (Fin.cast h (Fin.natAdd p j))) : x = y := by
  subst n
  funext j
  exact Fin.addCases hl hr j
lemma block_on {p q n : ℕ} (h : p+q=n) (f : Module.End K (TensorPower K p V))
    (g : Module.End K (TensorPower K q V)) (x : Fin p → V) (y : Fin q → V) :
    blockMap h f g (PiTensorProduct.tprod K (join h x y)) =
    TensorPower.cast K V h (TensorPower.mulEquiv (f (PiTensorProduct.tprod K x) ⊗ₜ[K] g (PiTensorProduct.tprod K y))) := by
  subst n
  rw [TensorPower.cast_refl]
  simp only [LinearEquiv.refl_apply]
  change TensorPower.mulEquiv (TensorProduct.map f g (TensorPower.mulEquiv.symm (PiTensorProduct.tprod K (Fin.append x y)))) = _
  rw [←mul_on, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
lemma combine {p q n : ℕ} (h : p+q=n) (x : Fin p → V) (y : Fin q → V) :
    TensorPower.cast K V h (TensorPower.mulEquiv (PiTensorProduct.tprod K x ⊗ₜ[K] PiTensorProduct.tprod K y)) =
    PiTensorProduct.tprod K (join h x y) := by rw [mul_on, TensorPower.cast_tprod]; rfl
lemma pair_on (x y : V) : pairPower (x ⊗ₜ[K] y) = PiTensorProduct.tprod K (Fin.cons x (fun _ : Fin 1 => y)) := by
  have hp (z : V) : (PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => V) 0).symm z =
      PiTensorProduct.tprod K (fun _ : Fin 1 => z) := by
    rw [PiTensorProduct.subsingletonEquiv_symm_apply]
    congr 1
    funext j
    have : j = 0 := Subsingleton.elim _ _
    simp [this]
  unfold pairPower
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, hp]
  rw [mul_on (K := K) (fun _ : Fin 1 => x) (fun _ : Fin 1 => y)]
  congr 1
  funext j
  fin_cases j <;> rfl

lemma adjacent_on (B : Module.Basis A K V) (hK : (-1 : K) = 1)
    {n : ℕ} (i : Fin (n-1)) (w : W n) : adjacent (G B) (d B) n i (BW B n w) =
      if bad i (labels w) ∧ (w (lo i)).2 ≠ true then BW B n (changeBit w (lo i) true) else 0 := by
  have hi' := i.isLt
  let h : i.val + 2 + (n-(i.val+2)) = n := by omega
  let x : Fin i.val → V := fun j => B (w (Fin.cast h (Fin.castAdd (n-(i.val+2)) (Fin.castAdd 2 j))))
  let y : Fin 2 → V := Fin.cons (B (w (lo i))) (fun _ : Fin 1 => B (w (hi i)))
  let z : Fin (n-(i.val+2)) → V := fun j => B (w (Fin.cast h (Fin.natAdd (i.val+2) j)))
  have hh : join h (join rfl x y) z = fun j => B (w j) := by
    apply join_ext h
    · intro j
      rw [join_l]
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp [join, x, Fin.append_left]
      · rw [show join rfl x y (Fin.natAdd i.val k) = y k from Fin.append_right x y k]
        fin_cases k <;> rfl
    · intro j; exact join_r h _ _ j
  simp only [BW_on]
  rw [←hh]
  unfold adjacent
  rw [block_on h, block_on rfl]
  simp only [parity_id B hK, PiTensorProduct.map_tprod, LinearMap.id_apply, TensorPower.cast_refl, LinearEquiv.refl_apply,
    LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  change TensorPower.cast K V h (TensorPower.mulEquiv (TensorPower.mulEquiv
      (PiTensorProduct.tprod K x ⊗ₜ[K] pairPower (d B (pairPower.symm (PiTensorProduct.tprod K y)))) ⊗ₜ[K] PiTensorProduct.tprod K z)) = _
  have hy : PiTensorProduct.tprod K y = pairPower (B (w (lo i)) ⊗ₜ[K] B (w (hi i))) := (pair_on _ _).symm
  rw [hy, LinearEquiv.symm_apply_apply, d_on]
  change _ = if side (w (lo i)).1 = side (w (hi i)).1 ∧ (w (lo i)).2 ≠ true then _ else _
  split
  · rw [pair_on, mul_on, combine]
    congr 1
    apply join_ext h
    · intro j
      rw [join_l]
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · have hk : Fin.cast h (Fin.castAdd (n-(i.val+2)) (Fin.castAdd 2 k)) ≠ lo i := by
          intro e
          have he := congrArg Fin.val e
          change k.val = i.val at he
          omega
        simp [x, changeBit, hk]
      · fin_cases k
        · have e : Fin.cast h (Fin.castAdd (n-(i.val+2)) (Fin.natAdd i.val (0 : Fin 2))) = lo i := rfl
          simp [e, changeBit]
        · have e : Fin.cast h (Fin.castAdd (n-(i.val+2)) (Fin.natAdd i.val (1 : Fin 2))) = hi i := rfl
          have ne : hi i ≠ lo i := by intro e; have := congrArg Fin.val e; simp [lo,hi] at this
          simp [e, changeBit, ne]
    · intro j
      rw [join_r]
      have he : Fin.cast h (Fin.natAdd (i.val+2) j) ≠ lo i := by
        intro e
        have e' := congrArg Fin.val e
        change i.val+2+j.val = i.val at e'
        omega
      simp [z, changeBit, he]
  · simp

section Ops
variable {n : ℕ} (B : Module.Basis (W n) K V)
noncomputable def op (i : Fin n) (t : Bool) : Module.End K V :=
  B.constr K (fun w => if (w i).2 = t then 0 else B (changeBit w i t))
noncomputable def mask (p : Labels n → Prop) : Module.End K V := by
  classical
  exact B.constr K (fun w => if p (labels w) then B w else 0)
@[simp] lemma op_on (i : Fin n) (t : Bool) (w : W n) :
    op B i t (B w) = if (w i).2 = t then 0 else B (changeBit w i t) := by simp only [op, Module.Basis.constr_basis]
@[simp] lemma mask_on (p : Labels n → Prop) (w : W n) :
    mask B p (B w) = @ite _ (p (labels w)) (Classical.propDecidable _) (B w) 0 := by
  simp only [mask, Module.Basis.constr_basis]
lemma op_comm {i j : Fin n} (h : i ≠ j) (t s : Bool) : op B i t * op B j s = op B j s * op B i t := by
  apply B.ext
  intro w
  simp only [Module.End.mul_apply, op_on]
  by_cases h₁ : (w i).2 = t <;> by_cases h₂ : (w j).2 = s <;>
    simp [h₁,h₂,h,Ne.symm h, changes_comm]
lemma op_cancel (i : Fin n) : op B i true * op B i false + op B i false * op B i true = 1 := by
  apply B.ext
  intro w
  have ht := change_back w i true
  have hf := change_back w i false
  cases hb : (w i).2 <;> simp_all [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply]
lemma mask_op (p : Labels n → Prop) (i : Fin n) (t : Bool) : mask B p * op B i t = op B i t * mask B p := by
  classical
  apply B.ext
  intro w
  by_cases hp : p (labels w) <;> by_cases ht : (w i).2 = t <;> simp [Module.End.mul_apply,hp,ht]
lemma mask_mul (p q : Labels n → Prop) : mask B p * mask B q = mask B (fun l => p l ∧ q l) := by
  classical
  apply B.ext
  intro w
  by_cases hp : p (labels w) <;> by_cases hq : q (labels w) <;> simp [Module.End.mul_apply,hp,hq]
lemma add_self_zero (hK : (-1 : K) = 1) (x : V) : x + x = 0 := by
  have h : -x = x := by simpa using congrArg (fun a : K => a • x) hK
  calc x + x = -x + x := congrArg (· + x) h.symm
       _ = 0 := neg_add_cancel x
noncomputable def pick (l : Labels n) : Option (Fin (n-1)) := by
  classical
  exact if h : ∃ j, bad j l then some (Classical.choose h) else none
lemma pick_good (l : Labels n) (h : good l) : pick l = none := by
  have hh : ¬∃ j, bad j l := fun ⟨j,hj⟩ => h j hj
  simp [pick, hh]
lemma pick_some (l : Labels n) (h : ¬good l) : ∃ j, pick l = some j := by
  classical
  have hh : ∃ j, bad j l := by simpa [good] using h
  exact ⟨Classical.choose hh, by simp [pick, hh]⟩
lemma pick_bad (l : Labels n) (i : Fin (n-1)) (h : pick l = some i) : bad i l := by
  classical
  by_cases hh : ∃ j, bad j l
  · have hi : Classical.choose hh = i := by simpa [pick,hh] using h
    exact hi ▸ Classical.choose_spec hh
  · simp [pick,hh] at h
noncomputable def edge (i : Fin (n-1)) : Module.End K V := op B (lo i) true * mask B (bad i)
@[simp] lemma edge_on (i : Fin (n-1)) (w : W n) : edge B i (B w) =
    if bad i (labels w) ∧ (w (lo i)).2 ≠ true then B (changeBit w (lo i) true) else 0 := by
  by_cases h : bad i (labels w) <;> by_cases ht : (w (lo i)).2 = true <;> simp [edge,Module.End.mul_apply,h,ht]
noncomputable def hedge (i : Fin (n-1)) : Module.End K V := op B (lo i) false * mask B (fun l => pick l = some i)
lemma masked_prod (p q : Labels n → Prop) (i j : Fin n) (t s : Bool) :
    (op B i t * mask B p) * (op B j s * mask B q) =
    (op B i t * op B j s) * mask B (fun l => p l ∧ q l) := by
  rw [←mul_assoc, mul_assoc (op B i t), mask_op, ←mul_assoc (op B i t), mul_assoc, mask_mul]
lemma lo_ne {i j : Fin (n-1)} (h : i ≠ j) : lo i ≠ lo j := by
  intro e
  have he := congrArg Fin.val e
  exact h (Fin.ext (show i.val = j.val from he))
lemma edge_comm {i j : Fin (n-1)} (h : i ≠ j) : edge B i * edge B j = edge B j * edge B i := by
  simp only [edge, masked_prod]
  rw [op_comm B (lo_ne h)]
  congr 2
  exact funext (fun _ => propext and_comm)
lemma mixed (hK : (-1 : K) = 1) (i j : Fin (n-1)) :
    edge B i * hedge B j + hedge B j * edge B i = if i=j then mask B (fun l => pick l = some j) else 0 := by
  simp only [edge, hedge, masked_prod]
  rw [show (fun l => pick l = some j ∧ bad i l) = (fun l => bad i l ∧ pick l = some j) from funext (fun l => propext and_comm), ←add_mul]
  split
  · subst i
    rw [op_cancel, one_mul]
    congr 2
    exact funext (fun l => propext ⟨And.right, fun h => ⟨pick_bad l j h,h⟩⟩)
  · rename_i h
    rw [op_comm B (lo_ne h) true false]
    apply B.ext
    intro w
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.zero_apply]
    exact add_self_zero hK _
noncomputable def DD : Module.End K V := ∑ i, edge B i
noncomputable def HH : Module.End K V := ∑ i, hedge B i
lemma homotopy (hK : (-1 : K) = 1) : DD B * HH B + HH B * DD B + mask B good = 1 := by
  classical
  have e : DD B * HH B + HH B * DD B = ∑ j : Fin (n-1), mask B (fun l => pick l = some j) := by
    simp only [DD, HH, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun x i => edge B i * hedge B x), ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_add_distrib]
    simp [mixed B hK]
  rw [e]
  apply B.ext
  intro w
  simp only [LinearMap.add_apply, LinearMap.sum_apply, mask_on, Module.End.one_apply]
  by_cases hg : good (labels w)
  · simp [hg, pick_good _ hg]
  · obtain ⟨j,hj⟩ := pick_some _ hg
    simp [hg,hj]

noncomputable def I : (Good n → K) →ₗ[K] V := (Pi.basisFun K (Good n)).constr K (fun w => B w.1)
noncomputable def P : V →ₗ[K] (Good n → K) :=
  B.constr K (fun w => if hw : good (labels w) then Pi.basisFun K (Good n) ⟨w,hw⟩ else 0)
@[simp] lemma P_on (w : W n) : P B (B w) =
    if hw : good (labels w) then Pi.basisFun K (Good n) ⟨w,hw⟩ else 0 := by simp only [P,Module.Basis.constr_basis]
lemma PI : (P B).comp (I B) = LinearMap.id := by
  apply (Pi.basisFun K (Good n)).ext
  intro w
  simp only [I,LinearMap.comp_apply,Module.Basis.constr_basis,LinearMap.id_apply,P_on,dif_pos w.2]
lemma IP : (I B).comp (P B) = mask B good := by
  classical
  apply B.ext
  intro w
  simp only [I,LinearMap.comp_apply,P_on,mask_on]
  split <;> simp_all
lemma PD : (P B).comp (DD B) = 0 := by
  apply B.ext
  intro w
  simp only [DD, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [edge_on]
  split
  · rename_i h
    rw [P_on, dif_neg]
    simpa only [label_change] using (show ¬good (labels w) from fun hg => hg i h.1)
  · exact map_zero _
lemma DI : (DD B).comp (I B) = 0 := by
  apply (Pi.basisFun K (Good n)).ext
  intro w
  simp only [DD,I,LinearMap.comp_apply,Module.Basis.constr_basis,LinearMap.sum_apply,LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  simp only [edge_on, w.2 i, false_and, if_false]
end Ops

variable {U : Type*} [AddCommGroup U] [Module K U]
lemma cohom_iso (D H : Module.End K V) (I : U →ₗ[K] V) (P : V →ₗ[K] U)
    (hDP : P.comp D = 0) (hDI : D.comp I = 0) (hPI : P.comp I = LinearMap.id)
    (hDH : D.comp H + H.comp D + I.comp P = LinearMap.id) :
    Module.finrank K (↥(LinearMap.ker D) ⧸ (LinearMap.range D).comap (LinearMap.ker D).subtype) =
      Module.finrank K U := by
  let Q := P.comp (LinearMap.ker D).subtype
  have hs : Function.Surjective Q := by
    intro x
    refine ⟨⟨I x,?_⟩,?_⟩
    · exact LinearMap.congr_fun hDI x
    · exact LinearMap.congr_fun hPI x
  have he : (LinearMap.range D).comap (LinearMap.ker D).subtype = LinearMap.ker Q := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := hx
      change P (x : V) = 0
      change D y = (x : V) at hy
      rw [←hy]
      exact LinearMap.congr_fun hDP y
    · intro hx
      have hp : P (x : V) = 0 := hx
      have hd : D (x : V) = 0 := x.property
      refine ⟨H (x : V), ?_⟩
      have hh := LinearMap.congr_fun hDH (x : V)
      simpa [hp,hd] using hh
  rw [he]
  exact LinearEquiv.finrank_eq (Q.quotKerEquivOfSurjective hs)
lemma adjacent_edge (B : Module.Basis A K V) (hK : (-1 : K) = 1) {n : ℕ} (i : Fin (n-1)) :
    adjacent (G B) (d B) n i = edge (BW B n) i := by
  apply (BW B n).ext
  intro w
  rw [adjacent_on B hK, edge_on]
lemma anti (B : Module.Basis A K V) (hK : (-1 : K) = 1) :
    (adjacent (G B) (d B) 3 0).comp (adjacent (G B) (d B) 3 1) +
    (adjacent (G B) (d B) 3 1).comp (adjacent (G B) (d B) 3 0) = 0 := by
  simp only [adjacent_edge B hK]
  let E := edge (BW B 3)
  change E 0 * E 1 + E 1 * E 0 = 0
  rw [show E 0 * E 1 = E 1 * E 0 from edge_comm _ (by decide)]
  ext x
  exact add_self_zero hK _
set_option maxHeartbeats 2000000 in
lemma cohom_count (B : Module.Basis A K V) (hK : (-1 : K) = 1) (n : ℕ) :
    cohomologyDim (G B) (d B) n = Fintype.card (Good n) := by
  let T := BW B n
  have he : totalDifferential (G B) (d B) n = DD T := by
    unfold totalDifferential DD
    exact Finset.sum_congr rfl (fun i _ => adjacent_edge B hK i)
  unfold cohomologyDim
  dsimp only
  rw [he]
  exact (cohom_iso (DD T) (HH T) (I T) (P T) (PD T) (DI T) (PI T) (by rw [IP]; exact homotopy T hK)).trans
    (Module.finrank_eq_card_basis (Pi.basisFun K (Good n)))

lemma good_cons {n : ℕ} (a : A) (w : W (n+1)) :
    good (labels (Fin.cons a w)) ↔ side a.1 ≠ side (w 0).1 ∧ good (labels w) := by
  change (∀ i : Fin (n+1), ¬ bad i (labels (Fin.cons a w))) ↔ _
  rw [Fin.forall_fin_succ]
  rfl

def prependE (n : ℕ) : Good (n+1+2) ≃ Σ w : Good (n+1),
    {p : A × A // side p.1.1 ≠ side p.2.1 ∧ side p.2.1 ≠ side (w.1 0).1} where
  toFun w := by
    have e : Fin.cons (w.1 0) (Fin.cons ((Fin.tail w.1) 0) (Fin.tail (Fin.tail w.1))) = w.1 := by
      rw [Fin.cons_self_tail, Fin.cons_self_tail]
    have hg := w.2
    rw [←e, good_cons (n := n+1), good_cons (n := n)] at hg
    exact ⟨⟨Fin.tail (Fin.tail w.1),hg.2.2⟩,⟨(w.1 0,(Fin.tail w.1) 0),hg.1,hg.2.1⟩⟩
  invFun x := ⟨Fin.cons x.2.1.1 (Fin.cons x.2.1.2 x.1.1), by
    rw [good_cons (n := n+1), good_cons (n := n)]
    exact ⟨x.2.2.1,x.2.2.2,x.1.2⟩⟩
  left_inv w := by
    apply Subtype.ext
    change Fin.cons (w.1 0) (Fin.cons ((Fin.tail w.1) 0) (Fin.tail (Fin.tail w.1))) = w.1
    rw [Fin.cons_self_tail, Fin.cons_self_tail]
  right_inv x := by
    obtain ⟨⟨w,hw⟩,⟨p,hp⟩⟩ := x
    rfl
lemma card_prefix (s : Bool) : Fintype.card {p : A × A // side p.1.1 ≠ side p.2.1 ∧ side p.2.1 ≠ s} = 8 := by
  cases s <;> decide
lemma card_rec (n : ℕ) : Fintype.card (Good (n+1+2)) = 8 * Fintype.card (Good (n+1)) := by
  rw [Fintype.card_congr (prependE n), Fintype.card_sigma]
  simp only [card_prefix, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  omega
lemma count1 : Fintype.card (Good 1) = 6 := by decide
lemma count2 : Fintype.card (Good 2) = 16 := by decide
lemma count_pos (n : ℕ) : 0 < Fintype.card (Good n) := by
  let w : W n := fun j => if j.val % 2 = 0 then (.inl (), false) else (.inr false,false)
  have hg : good (labels w) := by
    intro i
    change side (w (lo i)).1 ≠ side (w (hi i)).1
    have h : i.val % 2 = 0 ↔ ¬((i.val+1) % 2 = 0) := by omega
    by_cases e : i.val % 2 = 0
    · have e' := h.mp e
      simp [w, lo, hi, e, e',side]
    · have e' : (i.val+1) % 2 = 0 := by omega
      simp [w, lo, hi, e, e',side]
  exact Fintype.card_pos_iff.mpr ⟨⟨w,hg⟩⟩

lemma ratios (f : ℕ → ℂ) (C a : ℂ) (b : ℤ) (hf : ∀ᶠ n in atTop, f n ≠ 0)
    (H : IsEquivalent atTop f (fun n : ℕ => C * a^n * (n : ℂ)^b)) :
    Tendsto (fun n : ℕ => f (n+1)/f n) atTop (𝓝 a) := by
  let g := fun n : ℕ => C * a^n * (n : ℂ)^b
  have Hg : IsEquivalent atTop f g := H
  have hC : C ≠ 0 := by
    intro hc
    have hh : f =ᶠ[atTop] 0 := isEquivalent_zero_iff_eventually_zero.mp (H.trans_eventuallyEq (Filter.Eventually.of_forall (by intro n; simp [hc])))
    obtain ⟨n,hn,hz⟩ := (hf.and hh).exists
    exact hn hz
  have ha : a ≠ 0 := by
    intro ha
    have hh : f =ᶠ[atTop] 0 := isEquivalent_zero_iff_eventually_zero.mp (H.trans_eventuallyEq (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      simp [ha, zero_pow (Nat.ne_of_gt hn)]))
    obtain ⟨n,hn,hz⟩ := (hf.and hh).exists
    exact hn hz
  have hn : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_inv, Complex.norm_natCast, Function.comp_def] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht : Tendsto (fun n : ℕ => a * (1 + (n : ℂ)⁻¹)^b) atTop (𝓝 a) := by
    have Hn : Tendsto (fun n : ℕ => 1 + (n : ℂ)⁻¹) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add hn
    have Hpow := Hn.zpow₀ b (Or.inl (by norm_num : (1 : ℂ) ≠ 0))
    simpa using (tendsto_const_nhds (x := a)).mul Hpow
  have hs : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  apply ((Hg.comp_tendsto hs).div Hg).symm.tendsto_nhds
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have h2 : (n : ℂ) + 1 = (1 + (n : ℂ)⁻¹) * (n : ℂ) := by field_simp
  change a * (1 + (n : ℂ)⁻¹)^b = g (n+1)/g n
  simp only [g, Nat.cast_add, Nat.cast_one, pow_succ]
  rw [h2, mul_zpow]
  field_simp [hC, ha, h1, zpow_ne_zero b h1]

lemma oscillate (f : ℕ → ℂ) (ha₁ : f 1 = 6) (ha₂ : f 2 = 16)
    (h : ∀ n, 0 < n → f (n+2) = 8 * f n) (fpos : ∀ n, 0 < n → f n ≠ 0)
    (C a : ℂ) (b : ℤ) : ¬ IsEquivalent atTop f (fun n : ℕ => C * a^n * (n : ℂ)^b) := by
  intro H
  have ht := ratios f C a b (by filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn; exact fpos n hn) H
  have hodd : ∀ k : ℕ, f (2*k+2) = (8/3 : ℂ) * f (2*k+1) := by
    intro k
    induction k with
    | zero => norm_num [ha₁,ha₂]
    | succ k ih =>
      have e₁ : 2*(k+1)+2 = (2*k+2)+2 := by omega
      have e₂ : 2*(k+1)+1 = (2*k+1)+2 := by omega
      rw [e₁,e₂,h (2*k+2) (by omega),h (2*k+1) (by omega),ih]
      ring
  have heven : ∀ k : ℕ, f (2*k+3) = 3 * f (2*k+2) := by
    intro k
    rw [show 2*k+3 = (2*k+1)+2 by omega, h _ (by omega), hodd]
    ring
  have ht_sub (c : ℕ) : Tendsto (fun n : ℕ => 2*n+c) atTop atTop := by
    apply tendsto_atTop_mono (fun n => show n ≤ 2*n+c by omega) tendsto_id
  have t1 := ht.comp (ht_sub 1)
  have t2 := ht.comp (ht_sub 2)
  have e1 : (fun n : ℕ => f ((2*n+1)+1) / f (2*n+1)) = fun _ => (8/3 : ℂ) := by
    funext n
    rw [show 2*n+1+1 = 2*n+2 by omega, hodd, mul_div_cancel_right₀ _ (fpos _ (by omega))]
  have e2 : (fun n : ℕ => f ((2*n+2)+1) / f (2*n+2)) = fun _ => (3 : ℂ) := by
    funext n
    rw [show 2*n+2+1 = 2*n+3 by omega, heven, mul_div_cancel_right₀ _ (fpos _ (by omega))]
  rw [show ((fun n => f (n+1)/f n) ∘ (fun n => 2*n+1)) = _ from e1] at t1
  rw [show ((fun n => f (n+1)/f n) ∘ (fun n => 2*n+2)) = _ from e2] at t2
  have h1 := tendsto_nhds_unique t1 tendsto_const_nhds
  have h2 := tendsto_nhds_unique t2 tendsto_const_nhds
  exact (by norm_num : (8/3 : ℂ) ≠ 3) (h1.symm.trans h2)

abbrev Kx := ULift.{u} (ZMod 2)
abbrev Vx := ULift.{v} (A → ZMod 2)
noncomputable def vxE : Vx.{v} ≃ₗ[Kx.{u}] (A → Kx.{u}) where
  toFun x a := ULift.up (x.down a)
  invFun x := ULift.up (fun a => (x a).down)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
noncomputable def bx : Module.Basis A Kx.{u} Vx.{v} := (Pi.basisFun Kx.{u} A).map vxE.symm
lemma ch2 : (-1 : Kx.{u}) = 1 := by
  apply ULift.ext
  change (-1 : ZMod 2) = 1
  decide
end OMA.Counter

open OMA.Counter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382510.main) := by
  intro h
  obtain ⟨C,a,b,_,hh⟩ := @h Kx Vx _ _ _ (Module.Finite.of_basis bx) (G bx) _ (d bx) (d_sq bx) (d_grade bx) (anti bx ch2)
  simp only [cohom_count bx ch2] at hh
  refine oscillate (fun n => (Fintype.card (Good n) : ℂ)) (by simp [count1]) (by simp [count2]) ?_ ?_ C a b hh
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [card_rec]
    push_cast
    rfl
  · intro n _
    exact_mod_cast Nat.ne_of_gt (count_pos n)