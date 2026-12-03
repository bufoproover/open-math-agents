import OMAStatements.S_mo_27926

namespace OMA.MO27926
open MvPolynomial
universe u v
abbrev P := MvPolynomial Bool (ZMod 2)
abbrev D := FractionRing P

noncomputable def swP : P ≃+* P := (MvPolynomial.renameEquiv (ZMod 2) (Equiv.swap false true)).toRingEquiv
noncomputable def sw : D ≃+* D := IsFractionRing.ringEquivOfRingEquiv swP

theorem sw_sq (z : D) : sw (sw z) = z := by
  have h : swP.trans swP = RingEquiv.refl P := by
    apply RingEquiv.toRingHom_injective
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [swP]
    · intro i
      simp [swP]
  have hh := (IsFractionRing.ringEquivOfRingEquiv_comp D D D swP swP).symm.trans
    (congrArg (IsFractionRing.ringEquivOfRingEquiv (K := D) (L := D)) h)
  rw [IsFractionRing.ringEquivOfRingEquiv_refl] at hh
  exact DFunLike.congr_fun hh z

def S : Subring P where
  carrier := {p | pderiv true p = 0}
  zero_mem' := map_zero _
  one_mem' := (pderiv true).map_one_eq_zero
  add_mem' := by
    intro a b ha hb
    change pderiv true (a + b) = 0
    rw [map_add, show pderiv true a = 0 from ha, show pderiv true b = 0 from hb, add_zero]
  neg_mem' := by
    intro a ha
    change pderiv true (-a) = 0
    rw [map_neg, show pderiv true a = 0 from ha, neg_zero]
  mul_mem' := by
    intro a b ha hb
    change pderiv true (a * b) = 0
    rw [pderiv_mul, show pderiv true a = 0 from ha, show pderiv true b = 0 from hb]
    simp

noncomputable def inc : FractionRing S →+* D :=
  IsFractionRing.lift (g := (algebraMap P D).comp S.subtype)
    ((IsFractionRing.injective P D).comp S.subtype_injective)

noncomputable def C : Subfield D := inc.fieldRange

theorem inc_val (s : S) : inc (algebraMap S (FractionRing S) s) = algebraMap P D s.val :=
  IsFractionRing.lift_algebraMap _ _

theorem ofS (p : P) (hp : pderiv true p = 0) : algebraMap P D p ∈ C :=
  ⟨algebraMap S (FractionRing S) ⟨p, hp⟩, inc_val ⟨p, hp⟩⟩

theorem sq_mem (z : D) : z ^ 2 ∈ C := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective P z
  rw [div_pow, ← map_pow, ← map_pow]
  have h (p : P) : pderiv true (p ^ 2) = 0 := by
    rw [pow_two, pderiv_mul, mul_comm (pderiv true p), ← two_mul,
      show (2 : P) = 0 from CharP.cast_eq_zero P 2, zero_mul]
  exact C.div_mem (ofS _ (h a)) (ofS _ (h b))

theorem y_not_mem : algebraMap P D (X true) ∉ C := by
  rintro ⟨r, hr⟩
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective S r
  rw [map_div₀, inc_val, inc_val] at hr
  have hb : algebraMap P D b.val ≠ 0 := by
    intro hb
    rw [hb, div_zero] at hr
    exact X_ne_zero true ((IsFractionRing.injective P D) (hr.symm.trans (map_zero _).symm))
  have h := (IsFractionRing.injective P D) ((div_eq_iff hb).mp hr |>.trans (map_mul _ _ _).symm)
  have hd := congrArg (fun p : P => pderiv true p) h
  change pderiv true a.val = pderiv true (X true * b.val) at hd
  have ha0 : pderiv true a.val = 0 := a.prop
  have hb0 : pderiv true b.val = 0 := b.prop
  rw [ha0, pderiv_mul, pderiv_X_self, hb0] at hd
  simp at hd
  exact hb (by rw [← hd, map_zero])

noncomputable def Fix : Subfield D where
  carrier := {a | sw a = a}
  zero_mem' := map_zero sw
  one_mem' := map_one sw
  add_mem' := by intro a b ha hb; exact (map_add sw a b).trans (congrArg₂ (· + ·) ha hb)
  neg_mem' := by intro a ha; exact (map_neg sw a).trans (congrArg Neg.neg ha)
  mul_mem' := by intro a b ha hb; exact (map_mul sw a b).trans (congrArg₂ (· * ·) ha hb)
  inv_mem' := by intro a ha; exact (map_inv₀ sw a).trans (congrArg Inv.inv ha)

abbrev K := ULift.{u} Fix
abbrev U := ULift.{v} D
abbrev M := AlgebraicClosure U.{v}

noncomputable instance : Algebra K.{u} D := ULift.algebra' Fix D

instance : Algebra.IsAlgebraic K.{u} D := by
  constructor
  intro z
  let s : K.{u} := ⟨⟨z + sw z, by change sw (z + sw z) = _; rw [map_add, sw_sq, add_comm]⟩⟩
  let p : K.{u} := ⟨⟨z * sw z, by change sw (z * sw z) = _; rw [map_mul, sw_sq, mul_comm]⟩⟩
  let q : Polynomial K.{u} := Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p
  refine ⟨q, ?_, ?_⟩
  · intro h
    have hz := congrArg (fun r : Polynomial K.{u} => r.coeff 2) h
    simp [q, Polynomial.coeff_mul_X] at hz
  · simp only [q, map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    change z ^ 2 - (z + sw z) * z + z * sw z = 0
    ring

instance : CharP U.{v} 2 := by
  let f : U.{v} ≃+* D := ULift.ringEquiv
  exact f.toRingHom.charP f.injective 2

instance : IsPurelyInseparable C D := by
  apply (isPurelyInseparable_iff_pow_mem C 2).2
  intro z
  exact ⟨1, ⟨⟨z ^ 2, sq_mem z⟩, rfl⟩⟩

noncomputable def swU : U.{v} ≃+* U.{v} := (ULift.ringEquiv.trans sw).trans ULift.ringEquiv.symm

section
variable (E : Type v) [Field E] [Algebra K.{u} E] [Algebra U.{v} E] [IsAlgClosure U.{v} E]
  [IsScalarTower K.{u} U.{v} E]

noncomputable def act : E ≃ₐ[K.{u}] E where
  __ := IsAlgClosure.equivOfEquiv E E swU
  commutes' k := by
    change IsAlgClosure.equivOfEquiv E E swU (algebraMap K.{u} E k) = _
    rw [IsScalarTower.algebraMap_apply K.{u} U.{v} E, IsAlgClosure.equivOfEquiv_algebraMap]
    exact congrArg (algebraMap U.{v} E) (ULift.down_injective k.down.prop)

theorem act_up (z : D) :
    act E (algebraMap U.{v} E ⟨z⟩) = algebraMap U.{v} E ⟨sw z⟩ :=
  IsAlgClosure.equivOfEquiv_algebraMap E E swU ⟨z⟩
end

section
variable (k c d e : Type*) [Field k] [Field c] [Field d] [Field e] [CharP e 2] [Algebra k d]
  [Algebra c d] [Algebra k e] [Algebra d e] [Algebra c e]
  [IsScalarTower k d e] [IsScalarTower c d e]

noncomputable def coef (hsq : ∀ z : d, z ^ (2 : ℕ) ∈ (algebraMap c d).range) : IntermediateField k e :=
  ((separableClosure c e).toSubfield.comap (frobenius e 2)).toIntermediateField (by
    intro a
    rw [Subfield.mem_comap, frobenius_def, IsScalarTower.algebraMap_apply k d e, ← map_pow]
    obtain ⟨b, hb⟩ := hsq (algebraMap k d a)
    rw [← hb, ← IsScalarTower.algebraMap_apply c d e]
    exact (separableClosure c e).algebraMap_mem b)

theorem sep_le_coef (hsq : ∀ z : d, z ^ (2 : ℕ) ∈ (algebraMap c d).range)
    [Algebra.IsAlgebraic k e] [Algebra.IsAlgebraic c e] :
    separableClosure k e ≤ coef k c d e hsq := by
  apply (separableClosure_le_iff k e (coef k c d e hsq)).2
  have : CharP (coef k c d e hsq) 2 := (algebraMap (coef k c d e hsq) e).charP (algebraMap (coef k c d e hsq) e).injective 2
  have : CharP (separableClosure c e) 2 :=
    (algebraMap (separableClosure c e) e).charP (algebraMap (separableClosure c e) e).injective 2
  apply (isPurelyInseparable_iff_pow_mem (coef k c d e hsq) 2).2
  intro z
  obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem (separableClosure c e) 2 z
  have hp : (z ^ 2 ^ n) ^ (2 : ℕ) ∈ separableClosure c e := by
    rw [← ha]
    exact pow_mem a.prop 2
  exact ⟨n, ⟨⟨_, hp⟩, rfl⟩⟩

theorem mk_witness [IsAlgClosed e] [Algebra.IsAlgebraic k e] [Algebra.IsAlgebraic c e]
    [IsPurelyInseparable c d] (hsq : ∀ z : d, z ^ (2 : ℕ) ∈ (algebraMap c d).range)
    (g : e ≃ₐ[k] e) (x y : d) (hx : x ∈ (algebraMap c d).range)
    (hy : y ∉ (algebraMap c d).range) (hg : g (algebraMap d e x) = algebraMap d e y) :
    ∃ (T : IntermediateField k e), separableClosure k e ≤ T ∧ ∃ z ∈ T, g z ∉ T := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap d e x) (show 0 < 2 from by decide)
  refine ⟨coef k c d e hsq, sep_le_coef k c d e hsq, z, ?_, ?_⟩
  · change z ^ (2 : ℕ) ∈ separableClosure c e
    obtain ⟨a, rfl⟩ := hx
    rw [hz, ← IsScalarTower.algebraMap_apply c d e]
    exact (separableClosure c e).algebraMap_mem a
  · intro h
    change (g z) ^ (2 : ℕ) ∈ separableClosure c e at h
    rw [← map_pow, hz, hg] at h
    exact hy (IsPurelyInseparable.inseparable c y
      ((map_mem_separableClosure_iff (IsScalarTower.toAlgHom c d e)).mp h))
end

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 300000 in
theorem closureKM : IsAlgClosure K.{u} M.{v} := by
  have : Algebra.IsAlgebraic K.{u} U.{v} :=
    (ULift.algEquiv : U.{v} ≃ₐ[K.{u}] D).symm.isAlgebraic
  exact IsAlgClosure.ofAlgebraic K.{u} U.{v} M.{v}

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 300000 in
theorem witness : ∃ (T : IntermediateField K.{u} M.{v}), separableClosure K.{u} M.{v} ≤ T ∧
    ∃ (g : M.{v} ≃ₐ[K.{u}] M.{v}) (z : M.{v}), z ∈ T ∧ g z ∉ T := by
  have : Algebra.IsAlgebraic C D := IsPurelyInseparable.isAlgebraic C D
  have : Algebra.IsAlgebraic C U.{v} :=
    (ULift.algEquiv : U.{v} ≃ₐ[C] D).symm.isAlgebraic
  have : IsAlgClosure K.{u} M.{v} := closureKM
  have : IsAlgClosure C M.{v} := IsAlgClosure.ofAlgebraic C U.{v} M.{v}
  let g : M.{v} ≃ₐ[K.{u}] M.{v} := act M.{v}
  have hg (a : D) : g (algebraMap D M.{v} a) = algebraMap D M.{v} (sw a) := act_up.{u,v} M.{v} a
  let x := algebraMap P D (X false)
  let y := algebraMap P D (X true)
  have hxy : sw x = y := by
    dsimp only [x, y, sw]
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    simp [swP]
  have hy : y ∉ (algebraMap C D).range := by
    rintro ⟨a, ha⟩
    have ha' : (a : D) = y := ha
    have hm : y ∈ C := ha' ▸ a.prop
    exact y_not_mem hm
  obtain ⟨T, hT, z, hz, hgz⟩ := mk_witness K.{u} C D M.{v}
    (fun a => ⟨⟨_, sq_mem a⟩, rfl⟩) g x y
    ⟨⟨_, ofS (X false) (pderiv_X_of_ne (by decide))⟩, rfl⟩ hy (hxy ▸ hg x)
  exact ⟨T, hT, g, z, hz, hgz⟩

instance : TopologicalSpace M.{v} := ⊥
instance : DiscreteTopology M.{v} := ⟨rfl⟩

end OMA.MO27926

open OMA.MO27926 in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 300000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_27926.main) := by
  intro h
  have h' := @h K M inferInstance inferInstance inferInstance closureKM inferInstance inferInstance
  obtain ⟨T, hT, g, z, hz, hgz⟩ := witness
  have hh := h' PUnit PUnit (fun _ => Set.univ) (fun _ => T)
    (fun _ => isClosed_univ) (fun _ => hT) g (ContinuousMap.const PUnit z) (fun _ _ _ => hz)
  exact hgz (hh.2 PUnit.unit (x := PUnit.unit) (Set.mem_univ _))
