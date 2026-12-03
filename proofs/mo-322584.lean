import OMAStatements.S_mo_322584

namespace Counter
open MvPolynomial OMA.S_mo_322584
open scoped TensorProduct
universe u v w
abbrev K := ZMod 2
def L := ULift.{u} K
instance lField : Field L.{u} := inferInstanceAs (Field (ULift.{u} K))
def dn (s : L.{u}) : K := ULift.down s
def eqK : L.{u} ≃+* K := ULift.ringEquiv
abbrev V := ULift.{v} Bool
abbrev P := MvPolynomial V.{v} K
abbrev ix : V.{v} := ⟨false⟩
abbrev iy : V.{v} := ⟨true⟩
noncomputable def D (i : V.{v}) := pderiv (R := K) i
noncomputable def x : P.{v} := X ix
noncomputable def y : P.{v} := X iy
lemma D_mul (i : V.{v}) (a b : P.{v}) : D i (a*b) = D i a*b+a*D i b := pderiv_mul
@[simp] lemma D_xx : D ix (x ^ 2 : P.{v}) = 0 := by
  simp [D, x, pow_two, ← two_mul, show (2 : P.{v}) = 0 by exact CharP.cast_eq_zero P 2]
lemma D_sq (i : V.{v}) (p : P.{v}) : D i (D i p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    simp only [D, pderiv_monomial, Finsupp.tsub_apply, Finsupp.single_eq_same]
    have h : (↑(m i) : K) * ↑(m i - 1) = 0 := by
      rw [← Nat.cast_mul, CharP.cast_eq_zero_iff K 2]
      exact even_iff_two_dvd.mp (Nat.even_mul_pred_self _)
    rw [mul_assoc, h, mul_zero, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
lemma D_comm (p : P.{v}) : D iy (D ix p) = D ix (D iy p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    simp only [D, pderiv_monomial, Finsupp.tsub_apply,
      Finsupp.single_eq_of_ne (by decide : iy.{v} ≠ ix), Finsupp.single_eq_of_ne (by decide : ix.{v} ≠ iy), Nat.sub_zero]
    rw [tsub_right_comm, mul_right_comm]
  | add p q hp hq => simp only [map_add, hp, hq]
noncomputable def starMul (p q : P.{v}) : P.{v} := p * q + x ^ 2 * D iy p * D ix q
lemma star_assoc (p q r : P.{v}) : starMul (starMul p q) r = starMul p (starMul q r) := by
  have hy : D iy (x ^ 2 : P.{v}) = 0 := by simp [D, x, pow_two]
  simp only [starMul, map_add, D_mul, D_xx, hy, D_sq, D_comm, zero_mul, mul_zero, zero_add, add_zero]
  ring

def J := P.{v}
def pol (a : J.{v}) : P.{v} := a
def up (p : P.{v}) : J.{v} := p
lemma pol_inj : Function.Injective pol.{v} := fun _ _ h => h
noncomputable instance jAdd : AddCommGroup J.{v} := inferInstanceAs (AddCommGroup P.{v})
noncomputable instance jMod : Module K J.{v} := inferInstanceAs (Module K P.{v})
noncomputable instance jRing : Ring J.{v} where
  __ := jAdd
  one := up 1
  mul a b := up (starMul (pol a) (pol b))
  mul_assoc a b c := pol_inj (star_assoc _ _ _)
  one_mul a := pol_inj (by change starMul 1 (pol a) = _; simp [starMul])
  mul_one a := pol_inj (by change starMul (pol a) 1 = _; simp [starMul])
  zero_mul a := pol_inj (by change starMul 0 (pol a) = 0; simp [starMul])
  mul_zero a := pol_inj (by change starMul (pol a) 0 = 0; simp [starMul])
  left_distrib a b c := pol_inj (by
    change starMul (pol a) (pol b + pol c) = starMul (pol a) (pol b) + starMul (pol a) (pol c)
    simp [starMul]; ring)
  right_distrib a b c := pol_inj (by
    change starMul (pol a + pol b) (pol c) = starMul (pol a) (pol c) + starMul (pol b) (pol c)
    simp [starMul]; ring)
noncomputable instance ljAlg : Algebra L.{u} J.{v} := by
  letI : Module L.{u} J.{v} := Module.compHom J.{v} eqK.toRingHom
  exact Algebra.ofModule
    (fun s a b => pol_inj (show starMul (dn s • pol a) (pol b) = dn s • starMul (pol a) (pol b) by simp [starMul, smul_add]))
    (fun s a b => pol_inj (show starMul (pol a) (dn s • pol b) = dn s • starMul (pol a) (pol b) by simp [starMul, smul_add]))
noncomputable instance lpAlg : Algebra L.{u} P.{v} := ((algebraMap K P.{v}).comp eqK.toRingHom).toAlgebra
lemma psmul (s : L.{u}) (p : P.{v}) : s • p = dn s • p := by
  rw [Algebra.smul_def s, Algebra.smul_def (dn s)]
  rfl
lemma smooth : Algebra.Smooth L.{u} P.{v} := by
  let e : MvPolynomial V.{v} L.{u} ≃ₐ[L.{u}] P.{v} :=
    { MvPolynomial.mapEquiv V.{v} eqK with
      commutes' := fun r => by
        change MvPolynomial.mapEquiv V.{v} eqK (C r) = C (dn r)
        rw [MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
        rfl }
  let : Algebra.Smooth L.{u} (MvPolynomial V.{v} L.{u}) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.of_equiv e

abbrev wt : V.{v} → ℕ := Pi.single iy 1
noncomputable def S (n : ℕ) : Submodule L.{u} P.{v} where
  carrier := {p | p ∈ weightedHomogeneousSubmodule K wt n}
  zero_mem' := (weightedHomogeneousSubmodule K wt n).zero_mem
  add_mem' := (weightedHomogeneousSubmodule K wt n).add_mem
  smul_mem' s p hp := by
    change s • p ∈ weightedHomogeneousSubmodule K wt n
    rw [psmul]
    exact (weightedHomogeneousSubmodule K wt n).smul_mem _ hp
lemma grad : Nonempty (GradedAlgebra S.{u,v}) := by
  let g := weightedGradedAlgebra K wt.{v}
  exact ⟨{ one_mem := g.toGradedMonoid.one_mem
           mul_mem := fun _ _ _ _ ha hb => g.toGradedMonoid.mul_mem ha hb
           decompose' := g.toDecomposition.decompose'
           left_inv := g.toDecomposition.left_inv
           right_inv := g.toDecomposition.right_inv }⟩

def B (n : ℕ) (p : P.{v}) : Prop := ∀ m : V.{v} →₀ ℕ, n < m iy → coeff m p = 0
noncomputable def F (n : ℕ) : Submodule L.{u} J.{v} where
  carrier := {a | B n (pol a)}
  zero_mem' := by intro m hm; exact coeff_zero m
  add_mem' := by
    intro a b ha hb m hm
    change coeff m (pol a + pol b) = 0
    rw [coeff_add, ha m hm, hb m hm, add_zero]
  smul_mem' := by
    intro s a ha m hm
    change coeff m (dn s • pol a) = 0
    rw [coeff_smul, ha m hm, smul_zero]
lemma monoF : Monotone F.{u,v} := fun _ _ h _ ha m hm => ha m (h.trans_lt hm)
lemma oneF : (1 : J.{v}) ∈ F.{u,v} 0 := by
  intro m hm
  change coeff m (1 : P.{v}) = 0
  have h : m ≠ 0 := by rintro rfl; simp at hm
  have hc : (C (1 : K) : P.{v}) = 1 := map_one C
  rw [← hc, MvPolynomial.coeff_C, if_neg (Ne.symm h)]
lemma exhaustF (a : J.{v}) : ∃ i, a ∈ F.{u,v} i := by
  refine ⟨degreeOf iy (pol a), fun m hm => ?_⟩
  exact notMem_support_iff.mp (notMem_support_of_degreeOf_lt iy hm)
lemma coeff_mul_zero {p q : P.{v}} {m : V.{v} →₀ ℕ}
    (h : ∀ a b, a + b = m → coeff a p = 0 ∨ coeff b q = 0) : coeff m (p*q) = 0 := by
  classical
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ⟨a,b⟩ hab
  rcases h a b (Finset.HasAntidiagonal.mem_antidiagonal.mp hab) with ha | hb
  · simp [ha]
  · simp [hb]
lemma Bmul {i j : ℕ} {p q : P.{v}} (hp : B i p) (hq : B j q) : B (i+j) (p*q) := by
  intro m hm
  apply coeff_mul_zero
  intro a b hab
  have h := DFunLike.congr_fun hab iy
  change a iy + b iy = m iy at h
  by_cases ha : i < a iy
  · exact Or.inl (hp _ ha)
  · exact Or.inr (hq _ (by omega))
lemma Bdiff {i j : ℕ} {p q : P.{v}} (hp : B i p) (hq : B j q) (m : V.{v} →₀ ℕ) (hm : i+j ≤ m iy) :
    coeff m (x ^ 2 * D iy p * D ix q) = 0 := by
  have hq' : B j (D ix q) := by
    intro a ha
    rw [D, coeff_pderiv, hq, zero_mul]
    simpa [Finsupp.single_eq_of_ne (by decide : iy.{v} ≠ ix)] using ha
  have hx : B 0 (x ^ 2 : P.{v}) := by
    intro a ha
    rw [x, X_pow_eq_monomial, coeff_monomial, if_neg]
    intro h
    rw [← h, Finsupp.single_eq_of_ne (by decide : iy.{v} ≠ ix)] at ha
    exact (lt_irrefl _ ha)
  have hb := Bmul hx hq'
  rw [mul_right_comm]
  apply coeff_mul_zero
  intro a b hab
  have h := DFunLike.congr_fun hab iy
  change a iy + b iy = m iy at h
  by_cases ha : j < a iy
  · exact Or.inl (hb _ (by simpa using ha))
  · refine Or.inr ?_
    rw [D, coeff_pderiv, hp, zero_mul]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    omega
lemma mulF {i j : ℕ} {a b : J.{v}} (ha : a ∈ F.{u,v} i) (hb : b ∈ F.{u,v} j) : a*b ∈ F.{u,v} (i+j) := by
  intro m hm
  change coeff m (starMul (pol a) (pol b)) = 0
  rw [starMul, coeff_add, Bmul ha hb m hm, Bdiff ha hb m hm.le, add_zero]
lemma filt : IsRingFiltration F.{u,v} (fun i => ⨆ j < i, F.{u,v} j) where
  mono := monoF.{u,v}
  is_le h := le_iSup_of_le _ (le_iSup_of_le h le_rfl)
  is_sup _ _ h := iSup_le fun i => iSup_le (h i)
  one_mem := oneF.{u,v}
  mul_mem := fun _ _ _ _ ha hb => mulF.{u,v} ha hb
noncomputable def pr (n : ℕ) : F.{u,v} n →ₗ[L.{u}] S.{u,v} n where
  toFun a := ⟨weightedHomogeneousComponent wt n (pol a), weightedHomogeneousComponent_mem _ _ _⟩
  map_add' a b := by apply Subtype.ext; exact map_add (weightedHomogeneousComponent wt n) (pol a) (pol b)
  map_smul' s a := by
    apply Subtype.ext
    change weightedHomogeneousComponent wt n (dn s • pol a) = s • weightedHomogeneousComponent wt n (pol a)
    rw [psmul, map_smul]
lemma prcoeff (n : ℕ) (a : F.{u,v} n) (m : V.{v} →₀ ℕ) :
    coeff m (pr.{u,v} n a : P.{v}) = if m iy = n then coeff m (pol a) else 0 := by
  change coeff m (weightedHomogeneousComponent wt n (pol a)) = _
  rw [coeff_weightedHomogeneousComponent, Finsupp.weight_single_one_apply]
lemma prsurj (n : ℕ) : Function.Surjective (pr.{u,v} n) := by
  intro p
  have hp : IsWeightedHomogeneous wt (p : P.{v}) n := p.property
  refine ⟨⟨up p, fun m hm => hp.coeff_eq_zero m (by rw [Finsupp.weight_single_one_apply]; omega)⟩, ?_⟩
  exact Subtype.ext hp.weightedHomogeneousComponent_same
lemma prker (n : ℕ) (a : F.{u,v} n) : pr.{u,v} n a = 0 ↔ (a : J.{v}) ∈ (⨆ j < n, F.{u,v} j) := by
  have hchar : pr.{u,v} n a = 0 ↔ ∀ m : V.{v} →₀ ℕ, n ≤ m iy → coeff m (pol a) = 0 := by
    constructor
    · intro h m hm
      by_cases he : m iy = n
      · have hzero := congrArg (fun q : S.{u,v} n => coeff m (q : P.{v})) h
        simpa [prcoeff, he] using hzero
      · exact a.property m (by omega)
    · intro h
      apply Subtype.ext
      apply MvPolynomial.ext
      intro m
      change coeff m (pr.{u,v} n a : P.{v}) = coeff m (0 : P.{v})
      rw [prcoeff, coeff_zero]
      split <;> rename_i he
      · exact h m he.ge
      · rfl
  rw [hchar]
  cases n with
  | zero =>
    have hh : (⨆ j < 0, F.{u,v} j) = ⊥ := by simp
    rw [hh, Submodule.mem_bot]
    constructor
    · intro h
      apply pol_inj
      apply MvPolynomial.ext
      intro m
      exact (h m (Nat.zero_le _)).trans (coeff_zero m).symm
    · intro h m _
      rw [h]
      exact coeff_zero m
  | succ n =>
    have hh : (⨆ j < n+1, F.{u,v} j) = F.{u,v} n := le_antisymm
      (iSup_le fun j => iSup_le fun hj => monoF.{u,v} (Nat.lt_succ_iff.mp hj))
      (le_iSup_of_le n (le_iSup_of_le (Nat.lt_succ_self n) le_rfl))
    rw [hh]
    exact forall_congr' fun m => by rw [Nat.succ_le_iff]
lemma prmul (i j : ℕ) (a : F.{u,v} i) (b : F.{u,v} j) :
    (pr.{u,v} (i+j) ⟨(a : J.{v}) * (b : J.{v}), mulF.{u,v} a.property b.property⟩ : P.{v}) =
      (pr.{u,v} i a : P.{v}) * (pr.{u,v} j b : P.{v}) := by
  classical
  apply MvPolynomial.ext
  intro m
  rw [prcoeff]
  by_cases hm : m iy = i+j
  · rw [if_pos hm]
    change coeff m (starMul (pol a) (pol b)) = _
    rw [starMul, coeff_add, Bdiff a.property b.property m hm.ge, add_zero, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro ⟨s,t⟩ hst
    have ht' := Finset.HasAntidiagonal.mem_antidiagonal.mp hst
    have h := DFunLike.congr_fun ht' iy
    change s iy + t iy = m iy at h
    simp only [prcoeff]
    by_cases hs : s iy = i <;> by_cases ht : t iy = j
    · simp [hs, ht]
    · omega
    · omega
    · by_cases hs' : i < s iy
      · have hp := a.property s hs'
        simp [hs, hp]
      · have ht'' : j < t iy := by omega
        have hp := b.property t ht''
        simp [ht, hp]
  · rw [if_neg hm, coeff_mul]
    symm
    apply Finset.sum_eq_zero
    intro ⟨s,t⟩ hst
    have ht' := Finset.HasAntidiagonal.mem_antidiagonal.mp hst
    have h := DFunLike.congr_fun ht' iy
    change s iy + t iy = m iy at h
    simp only [prcoeff]
    by_cases hs : s iy = i <;> by_cases ht : t iy = j
    · omega
    all_goals simp [hs, ht]
lemma hasGraded : HasSmoothAssociatedGraded L.{u} J.{v} := by
  refine ⟨F.{u,v}, P.{v}, inferInstance, lpAlg, S.{u,v}, pr.{u,v}, filt.{u,v}, exhaustF.{u,v}, grad, smooth, prsurj.{u,v}, prker.{u,v}, ?_, ?_⟩
  · exact ⟨oneF.{u,v}, (isWeightedHomogeneous_one K wt).weightedHomogeneousComponent_same⟩
  · exact fun i j a b => ⟨mulF.{u,v} a.property b.property, prmul.{u,v} i j a b⟩

noncomputable def epsP : P.{v} →+* K := eval (fun _ => 0)
@[simp] lemma eps_x : epsP (x : P.{v}) = 0 := by simp [epsP, x]
@[simp] lemma eps_y : epsP (y : P.{v}) = 0 := by simp [epsP, y]
@[simp] lemma eps_smul (r : K) (a : P.{v}) : epsP (r • a) = r * epsP a := by
  rw [Algebra.smul_def r, map_mul]
  simp [epsP]
noncomputable def epsJ : J.{v} →+* K where
  toFun a := epsP (pol a)
  map_zero' := map_zero epsP
  map_one' := map_one epsP
  map_add' a b := map_add epsP (pol a) (pol b)
  map_mul' a b := by change epsP (starMul (pol a) (pol b)) = _; simp [starMul]
noncomputable def eps : J.{v} →+* L.{u} := eqK.symm.toRingHom.comp epsJ
noncomputable def ell : J.{v} →ₗ[L.{u}] L.{u} where
  toFun a := eqK.symm (epsP (D ix (pol a)))
  map_add' a b := by change eqK.symm (epsP (D ix (pol a + pol b))) = _; simp
  map_smul' s a := by
    change eqK.symm (epsP ((D ix).toLinearMap (dn s • pol a))) = s * _
    rw [map_smul, eps_smul, map_mul]
    rfl
lemma ell_mul (a b : J.{v}) : ell.{u,v} (a*b) = eps a * ell b + ell a * eps b := by
  apply eqK.injective
  change epsP (D ix (starMul (pol a) (pol b))) = epsP (pol a) * epsP (D ix (pol b)) + epsP (D ix (pol a)) * epsP (pol b)
  simp [starMul, add_comm, mul_comm]
@[simp] lemma ell_x : ell.{u,v} (up x) = 1 := by
  change eqK.symm (epsP (D ix (x : P.{v}))) = 1
  simp [D, x]
@[simp] lemma ell_y : ell.{u,v} (up y) = 0 := by
  change eqK.symm (epsP (D ix (y : P.{v}))) = 0
  simp [D, y]
lemma relation : (up y : J.{v}) * up x - up x * up y = up x * up x := by
  apply pol_inj
  change starMul (y : P.{v}) x - starMul x y = starMul x x
  simp [starMul, D, x, y, pow_two, mul_comm]

abbrev N := ULift.{w} K
instance nMod : Module L.{u} N.{w} := Module.compHom N.{w} eqK.toRingHom
noncomputable def epsOp : J.{v}ᵐᵒᵖ →+* K where
  toFun a := epsJ a.unop
  map_one' := epsJ.map_one
  map_zero' := epsJ.map_zero
  map_add' a b := epsJ.map_add _ _
  map_mul' a b := by change epsJ (b.unop * a.unop) = _; rw [map_mul, mul_comm]
noncomputable instance nLeft : Module J.{v} N.{w} := Module.compHom N.{w} epsJ
noncomputable instance nRight : Module J.{v}ᵐᵒᵖ N.{w} := Module.compHom N.{w} epsOp
instance nComm : SMulCommClass J.{v} J.{v}ᵐᵒᵖ N.{w} where
  smul_comm a b m := by
    change epsJ a • (epsJ b.unop • m) = epsJ b.unop • (epsJ a • m)
    simp [smul_smul, mul_comm]
lemma epsJ_smul (s : L.{u}) (a : J.{v}) : epsJ (s • a) = dn s * epsJ a := eps_smul _ _
instance nTower : IsScalarTower L.{u} J.{v} N.{w} where
  smul_assoc s a m := by
    change epsJ (s • a) • m = dn s • (epsJ a • m)
    rw [epsJ_smul, mul_smul]
instance nTowerOp : IsScalarTower L.{u} J.{v}ᵐᵒᵖ N.{w} where
  smul_assoc s a m := by
    change epsJ (s • a.unop) • m = dn s • (epsJ a.unop • m)
    rw [epsJ_smul, mul_smul]
noncomputable def e : N.{w} →ₗ[L.{u}] L.{u} where
  toFun m := eqK.symm m.down
  map_add' a b := eqK.symm.map_add _ _
  map_smul' s a := by change eqK.symm (dn s * a.down) = s * eqK.symm a.down; rw [map_mul]; rfl
lemma e_left (a : J.{v}) (m : N.{w}) : e.{u,w} (a • m) = eps a * e m := eqK.symm.map_mul _ _
lemma e_right (a : J.{v}) (m : N.{w}) : e.{u,w} (MulOpposite.op a • m) = eps a * e m := eqK.symm.map_mul _ _
lemma left_x : (up x : J.{v}) • (1 : N.{w}) = 0 := by change epsP (x : P.{v}) • (1 : N.{w}) = 0; simp
lemma left_y : (up y : J.{v}) • (1 : N.{w}) = 0 := by change epsP (y : P.{v}) • (1 : N.{w}) = 0; simp
lemma right_x : MulOpposite.op (up x : J.{v}) • (1 : N.{w}) = 0 := left_x
lemma right_y : MulOpposite.op (up y : J.{v}) • (1 : N.{w}) = 0 := left_y

section
variable {k A M : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
noncomputable def form (l : A →ₗ[k] k) : MultilinearMap k (fun _ : Fin 2 => A) k :=
  (MultilinearMap.mkPiAlgebra k (Fin 2) k).compLinearMap (fun _ => l)
noncomputable def test (l : A →ₗ[k] k) (e : M →ₗ[k] k) : HochschildChain k A M 2 →ₗ[k] k :=
  (TensorProduct.lift (LinearMap.mul k k)).comp (TensorProduct.map e (PiTensorProduct.lift (form l)))
@[simp] lemma test_pure (l : A →ₗ[k] k) (e : M →ₗ[k] k) (m : M) (a : Fin 2 → A) :
    test l e (hochschildPure k A M 2 m a) = e m * (l (a 0) * l (a 1)) := by
  simp [test, hochschildPure, form, Fin.prod_univ_two]
lemma test_anti (l : A →ₗ[k] k) (e : M →ₗ[k] k) (z : LieChain k A M 2) :
    test l e (antisymmetrize k A M 2 z) = 0 := by
  have h : (PiTensorProduct.lift (form l)).comp (exteriorPower.toTensorPower k A 2) = 0 := by
    apply exteriorPower.linearMap_ext
    ext a
    change (PiTensorProduct.lift (form l)) (exteriorPower.toTensorPower k A 2 (exteriorPower.ιMulti k 2 a)) = 0
    rw [exteriorPower.toTensorPower_apply_ιMulti]
    change ((PiTensorProduct.lift (form l)).compAlternatingMap
      (MultilinearMap.alternatization (PiTensorProduct.tprod k))) a = 0
    rw [← LinearMap.compMultilinearMap_alternatization]
    have hform : (PiTensorProduct.lift (form l)).compMultilinearMap (PiTensorProduct.tprod k) = form l := by
      ext b
      exact PiTensorProduct.lift.tprod b
    rw [hform]
    let f := (MultilinearMap.mkPiAlgebra k (Fin 2) k).alternatization
    have hf : (form l).alternatization a = f (fun i => l (a i)) := by
      simp only [f, form, MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply]
    rw [hf]
    have h1 : f (fun _ => 1) = 0 := f.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
    calc
      f (fun i => l (a i)) = f (fun i => l (a i) • (1 : k)) := by simp
      _ = 0 := by
        change f.toMultilinearMap (fun i => l (a i) • (1 : k)) = 0
        rw [MultilinearMap.map_smul_univ]
        change (∏ i, l (a i)) • f (fun _ => 1) = 0
        rw [h1, smul_zero]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul m z =>
    have hz := DFunLike.congr_fun h z
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hz
    simp [antisymmetrize, test, hz]
  | add x y hx hy => simp [hx, hy]

lemma linear_one (m : M) : ∃ f : A →ₗ[k] HochschildChain k A M 1,
    ∀ a, f a = hochschildPure k A M 1 m (fun _ => a) := by
  have hup (a b : A) : Function.update (fun _ : Fin 1 => a) 0 b = fun _ => b := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact Function.update_self ..
  let t : A →ₗ[k] TensorPower k 1 A :=
    { toFun := fun a => PiTensorProduct.tprod k (fun _ => a)
      map_add' := by
        intro a b
        simpa only [hup] using
          (PiTensorProduct.tprod k : MultilinearMap k (fun _ : Fin 1 => A) (TensorPower k 1 A)).map_update_add
            (fun _ => a) 0 a b
      map_smul' := by
        intro s a
        simpa only [hup, RingHom.id_apply] using
          (PiTensorProduct.tprod k : MultilinearMap k (fun _ : Fin 1 => A) (TensorPower k 1 A)).map_update_smul
            (fun _ => a) 0 s a }
  exact ⟨(TensorProduct.mk k M (TensorPower k 1 A) m).comp t, fun _ => rfl⟩

variable [Module A M] [Module Aᵐᵒᵖ M]
lemma test_boundary (l : A →ₗ[k] k) (e : M →ₗ[k] k) (ε : A →+* k)
    (hl : ∀ a b, l (a*b) = ε a * l b + l a * ε b)
    (he : ∀ a m, e (a • m) = ε a * e m)
    (ho : ∀ a m, e (MulOpposite.op a • m) = ε a * e m)
    {w : HochschildChain k A M 3} {z : HochschildChain k A M 2}
    (h : (w,z) ∈ hochschildBoundary k A M 2) : test l e z = 0 := by
  change (w,z) ∈ (Submodule.span k _) at h
  change test l e (w,z).2 = 0
  generalize (w,z) = p at h ⊢
  induction h using Submodule.span_induction with
  | mem p hp =>
    rcases hp with ⟨⟨m,a⟩,rfl⟩
    simp [hochschildBoundaryPure, Fin.sum_univ_two, he, ho, hl, Fin.last, Fin.succ, Fin.castSucc]
    ring
  | zero => simp
  | add p q hp hq ihp ihq => simp [ihp, ihq]
  | smul s p hp ihp => simp [ihp]
noncomputable def pair (a b : A) : Fin 2 → A := Fin.cons a (fun _ => b)
lemma bpair (m : M) (a b : A) : hochschildBoundaryPure k A M 1 m (pair a b) =
    hochschildPure k A M 1 (MulOpposite.op a • m) (fun _ => b) -
    hochschildPure k A M 1 m (fun _ => a*b) + hochschildPure k A M 1 (b • m) (fun _ => a) := by
  have h (i : Fin 1) : i = 0 := Subsingleton.elim _ _
  simp [hochschildBoundaryPure, pair, Fin.last, Fin.succ, Fin.castSucc, sub_eq_add_neg, h]
lemma pure_mem (n : ℕ) (m : M) (a : Fin (n+1) → A) :
    (hochschildPure k A M (n+1) m a, hochschildBoundaryPure k A M n m a) ∈ hochschildBoundary k A M n :=
  Submodule.subset_span ⟨(m,a), rfl⟩
lemma obstruction (l : A →ₗ[k] k) (e : M →ₗ[k] k) (ε : A →+* k)
    (hl : ∀ a b, l (a*b) = ε a * l b + l a * ε b)
    (he : ∀ a m, e (a • m) = ε a * e m)
    (ho : ∀ a m, e (MulOpposite.op a • m) = ε a * e m)
    (m : M) (x y : A) (hm : e m = 1) (hx : l x = 1) (hy : l y = 0)
    (rel : y*x - x*y = x*x)
    (mx : x • m = 0) (my : y • m = 0)
    (ox : MulOpposite.op x • m = 0) (oy : MulOpposite.op y • m = 0) :
    ∃ z : HochschildChain k A M 2,
      IsCycle k (hochschildBoundary k A M) 2 z ∧
      ∀ (c : LieChain k A M 2) (w : HochschildChain k A M 3),
        (w, z - antisymmetrize k A M 2 c) ∉ hochschildBoundary k A M 2 := by
  let z := hochschildPure k A M 2 m (pair y x) - hochschildPure k A M 2 m (pair x y) -
    hochschildPure k A M 2 m (pair x x)
  refine ⟨z, ?_, ?_⟩
  · change (z, 0) ∈ hochschildBoundary k A M 1
    have h := (hochschildBoundary k A M 1).sub_mem
      ((hochschildBoundary k A M 1).sub_mem (pure_mem 1 m (pair y x)) (pure_mem 1 m (pair x y)))
      (pure_mem 1 m (pair x x))
    obtain ⟨f,hf⟩ := linear_one (k := k) (A := A) m
    simp only [Prod.mk_sub_mk, bpair, mx, my, ox, oy, hochschildPure, TensorProduct.zero_tmul, add_zero, zero_sub] at h
    simp only [hochschildPure] at hf
    rw [← hf, ← hf, ← hf] at h
    have hb : -f (y*x) - -f (x*y) - -f (x*x) = 0 := calc
      _ = -f (y*x - x*y - x*x) := by simp only [map_sub]; abel
      _ = 0 := by simp [rel]
    rwa [hb] at h
  · intro c w h
    have hz := test_boundary l e ε hl he ho h
    simp [z, test_anti, pair, hm, hx, hy] at hz
end
end Counter

open Counter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322584.main) := by
  intro h
  have hh := h L J hasGraded N
  obtain ⟨z, hz, hb⟩ := obstruction ell e eps ell_mul e_left e_right 1 (up x) (up y)
    rfl ell_x ell_y relation left_x left_y right_x right_y
  obtain ⟨c, w, _, hw⟩ := hh 2 z hz
  exact hb c w hw
