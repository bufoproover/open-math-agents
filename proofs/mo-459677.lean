import OMAStatements.S_mo_459677

open scoped BigOperators
open Module
namespace OMA.WeylSign
open OMA.S_mo_459677
abbrev W (k : Type*) [CommRing k] := WeylAlgebra k 1
abbrev Gen := Fin 1 ⊕ Fin 1
abbrev F (k : Type*) [CommRing k] := FreeAlgebra k Gen
section
variable {k : Type*} [Field k]
abbrev rel (a b : F k) : Prop :=
  let x := fun i : Fin 1 => FreeAlgebra.ι k (Sum.inl i : Gen)
  let d := fun i : Fin 1 => FreeAlgebra.ι k (Sum.inr i : Gen)
  ∃ i j : Fin 1,
    (a = x i * x j ∧ b = x j * x i) ∨
    (a = d i * d j ∧ b = d j * d i) ∨
    (a = d i * x j ∧ b = x j * d i + (if i = j then 1 else 0))
abbrev mk : F k →ₐ[k] W k := RingQuot.mkAlgHom k rel
abbrev x : W k := mk (FreeAlgebra.ι k (Sum.inl 0 : Gen))
abbrev d : W k := mk (FreeAlgebra.ι k (Sum.inr 0 : Gen))
theorem dx : (d : W k) * x = x * d + 1 := by
  simpa only [map_mul, map_add, map_one] using
    (RingQuot.mkAlgHom_rel k (s := rel)
      (x := FreeAlgebra.ι k (Sum.inr 0 : Gen) * FreeAlgebra.ι k (Sum.inl 0 : Gen))
      (y := FreeAlgebra.ι k (Sum.inl 0 : Gen) * FreeAlgebra.ι k (Sum.inr 0 : Gen) + 1)
      ⟨0, 0, Or.inr (Or.inr ⟨rfl, by simp⟩)⟩)
noncomputable def lift {B : Type*} [Ring B] [Algebra k B] (u v : B) (h : v * u = u * v + 1) : W k →ₐ[k] B :=
  RingQuot.liftAlgHom k (s := rel) ⟨FreeAlgebra.lift k (Sum.elim (fun _ => u) (fun _ => v) : Gen → B), by
    rintro a b ⟨i, j, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    all_goals simp [Subsingleton.elim i j, h]⟩
@[simp] theorem lift_x {B : Type*} [Ring B] [Algebra k B] (u v : B) (h : v * u = u * v + 1) :
    lift (k := k) u v h x = u := by
  unfold lift
  simp
@[simp] theorem lift_d {B : Type*} [Ring B] [Algebra k B] (u v : B) (h : v * u = u * v + 1) :
    lift (k := k) u v h d = v := by
  unfold lift
  simp
theorem ind (P : W k → Prop) (hc : ∀ c : k, P (algebraMap k (W k) c))
    (hx : P x) (hd : P d) (ha : ∀ a b, P a → P b → P (a + b))
    (hm : ∀ a b, P a → P b → P (a * b)) (a : W k) : P a := by
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective k rel a
  induction b using FreeAlgebra.induction with
  | grade0 c => simpa only [AlgHom.commutes] using hc c
  | grade1 i =>
    rcases i with i | i
    · rw [Subsingleton.elim i (0 : Fin 1)]; exact hx
    · rw [Subsingleton.elim i (0 : Fin 1)]; exact hd
  | add a b ha' hb' => rw [map_add]; exact ha _ _ ha' hb'
  | mul a b ha' hb' => rw [map_mul]; exact hm _ _ ha' hb'
noncomputable def negHom : W k →ₐ[k] W k := lift (-x) (-d) (by
  rw [neg_mul_neg (d : W k) x, neg_mul_neg (x : W k) d, dx])
@[simp] theorem negHom_x : negHom (x : W k) = -x := lift_x _ _ _
@[simp] theorem negHom_d : negHom (d : W k) = -d := lift_d _ _ _
theorem negHom_inv (a : W k) : negHom (negHom a) = a := by
  induction a using ind with
  | hc c => simp
  | hx => simp
  | hd => simp
  | ha a b ha hb => simp [ha, hb]
  | hm a b ha hb => simp [ha, hb]
noncomputable def sign : W k ≃ₐ[k] W k :=
  AlgEquiv.ofAlgHom negHom negHom (AlgHom.ext negHom_inv) (AlgHom.ext negHom_inv)
@[simp] theorem sign_app (a : W k) : sign a = negHom a := rfl
theorem sign_sq : (sign : W k ≃ₐ[k] W k) * sign = 1 := by
  apply AlgEquiv.ext
  intro a
  exact negHom_inv a
noncomputable def G : Subgroup (W k ≃ₐ[k] W k) where
  carrier := {g | g = 1 ∨ g = sign}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul _)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl sign_sq
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right sign_sq)
instance : Finite ↥(G (k := k)) := by
  classical
  apply Finite.of_surjective (fun b : Bool => if b then ⟨sign, Or.inr rfl⟩ else ⟨1, Or.inl rfl⟩)
  rintro ⟨g, (h | h)⟩
  · exact ⟨false, Subtype.ext h.symm⟩
  · exact ⟨true, Subtype.ext h.symm⟩
noncomputable abbrev S := invariantSubalgebra (G (k := k))
theorem memS (a : W k) : a ∈ S ↔ negHom a = a := by
  change (∀ g : ↥(G (k := k)), g.val a = a) ↔ _
  constructor
  · intro h
    exact h ⟨sign, Or.inr rfl⟩
  · rintro h ⟨g, (hg | hg)⟩
    · change g a = a
      rw [hg]
      rfl
    · change g a = a
      simpa [hg] using h

abbrev P (k : Type*) [CommRing k] := MvPolynomial (Fin 2) k
abbrev E (k : Type*) [CommRing k] := Module.End k (P k)
open MvPolynomial
noncomputable def op (i j : Fin 2) (c : k) : E k :=
  Algebra.lmul k (P k) (X i) + c • (pderiv j).toLinearMap
theorem op_apply (i j : Fin 2) (c : k) (p : P k) :
    op i j c p = X i * p + C c * pderiv j p := by
  simp [op, C_mul']
theorem op_same (i j : Fin 2) (h : i ≠ j) (c e : k) : op i j c * op i j e = op i j e * op i j c := by
  apply LinearMap.ext
  intro p
  have hz : pderiv j (X i : P k) = 0 := pderiv_X_of_ne h
  simp only [Module.End.mul_apply, op_apply, map_add, pderiv_mul,
    pderiv_C, hz, zero_mul, zero_add]
  ring
theorem pd_comm (i j : Fin 2) (p : P k) : pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a t ha =>
    have hX (l : Fin 2) : pderiv l (X t : P k) = if t = l then 1 else 0 := by
      by_cases h : t = l <;> simp [h]
    simp only [pderiv_mul, map_add, hX]
    split_ifs <;> simp only [map_zero, pderiv_one, ha] <;> ring
theorem op_cross (c e : k) :
    op 1 0 e * op 0 1 c = op 0 1 c * op 1 0 e + (e - c) • (1 : E k) := by
  apply LinearMap.ext
  intro p
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    op_apply, map_add, pderiv_mul, pderiv_C,
    pderiv_X_self, one_mul, zero_mul, zero_add, ← C_mul', map_sub, pd_comm (0 : Fin 2) 1]
  ring

variable [CharZero k]
noncomputable abbrev half : k := (2 : k)⁻¹
theorem half_add : (half : k) + half = 1 := by field_simp; ring
noncomputable def rho : W k →ₐ[k] E k :=
  lift (op 0 1 (-half)) (op 1 0 half) (by rw [op_cross, sub_neg_eq_add, half_add, one_smul])
@[simp] theorem rho_x : rho (x : W k) = op 0 1 (-half) := lift_x _ _ _
@[simp] theorem rho_d : rho (d : W k) = op 1 0 half := lift_d _ _ _
theorem comm_rho (r : E k) (hx : Commute (rho x) r) (hd : Commute (rho d) r) (a : W k) :
    Commute (rho a) r := by
  induction a using ind with
  | hc c => rw [AlgHom.commutes]; exact Algebra.commutes c r
  | hx => exact hx
  | hd => exact hd
  | ha a b ha hb => rw [map_add]; exact ha.add_left hb
  | hm a b ha hb => rw [map_mul]; exact ha.mul_left hb
noncomputable def tr : W k →+ k where
  toFun a := constantCoeff (rho a 1)
  map_zero' := by simp
  map_add' a b := by simp
@[simp] theorem tr_one : tr (1 : W k) = 1 := by simp [tr]
theorem tr_op {y : W k} {i j : Fin 2} {c : k}
    (hy : rho y = op i j c) (hr : ∀ a : W k, Commute (rho a) (op i j (-c))) (b : W k) :
    tr (y * b + b * y) = 0 := by
  have hv : op i j c (1 : P k) = op i j (-c) 1 := by simp [op_apply]
  have he : rho b (op i j c 1) = op i j (-c) (rho b 1) := by
    rw [hv]
    exact congrArg (fun f : E k => f 1) (hr b).eq
  change constantCoeff (rho (y * b + b * y) 1) = 0
  simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, hy, he]
  simp [op_apply, map_neg]
theorem tr_twist (a b : W k) : tr (a * b) = tr (b * negHom a) := by
  induction a using ind generalizing b with
  | hc c => rw [AlgHom.commutes, Algebra.commutes c b]
  | hx =>
    rw [negHom_x, mul_neg b (x : W k), map_neg (tr (k := k)) (b * x),
      eq_neg_iff_add_eq_zero, ← map_add (tr (k := k)) (x * b) (b * x)]
    apply tr_op rho_x
    apply comm_rho
    · rw [rho_x]; exact op_same 0 1 (by decide) _ _
    · rw [rho_d, neg_neg]; exact (op_cross (half : k) half).trans (by simp)
  | hd =>
    rw [negHom_d, mul_neg b (d : W k), map_neg (tr (k := k)) (b * d),
      eq_neg_iff_add_eq_zero, ← map_add (tr (k := k)) (d * b) (b * d)]
    apply tr_op rho_d
    apply comm_rho
    · rw [rho_x]; exact ((op_cross (-(half : k)) (-half)).trans (by simp)).symm
    · rw [rho_d]; exact op_same 1 0 (by decide) _ _
  | ha a a' ha hb => simp [add_mul, mul_add, ha, hb]
  | hm a a' ha hb =>
    rw [mul_assoc a a' b, ha, mul_assoc a' b, hb, mul_assoc b, map_mul negHom a a']

noncomputable instance modS : Module ↥(S (k := k)) (W k) := S.val.toRingHom.toModule
noncomputable abbrev hW : W k := algebraMap k (W k) half
theorem hW_add : (hW : W k) + hW = 1 := by rw [← map_add, half_add, map_one]
noncomputable def ev (a : W k) : W k := (a + negHom a) * hW
noncomputable def od (a : W k) : W k := (a - negHom a) * hW

theorem ev_add_od (a : W k) : ev a + od a = a := by
  rw [ev, od, ← add_mul, show a + negHom a + (a - negHom a) = a + a by abel,
    add_mul, ← mul_add, hW_add, mul_one]

noncomputable def f0 : W k →ₗ[↥(S (k := k))] ↥(S (k := k)) where
  toFun a := ⟨ev a, (memS _).2 (by simp [ev, negHom_inv, add_comm])⟩
  map_add' a b := by
    apply Subtype.ext
    change ev (a + b) = ev a + ev b
    simp only [ev, map_add, ← add_mul]
    congr 1
    abel
  map_smul' r a := by
    apply Subtype.ext
    change ev (r.val * a) = r.val * ev a
    rw [ev, map_mul, (memS _).1 r.property, ← mul_add, mul_assoc, ev]

noncomputable def fodd (y : W k) (hy : negHom y = -y) : W k →ₗ[↥(S (k := k))] ↥(S (k := k)) where
  toFun a := ⟨od a * y, (memS _).2 (by
    simp only [od, map_mul, map_sub, negHom_inv, AlgHom.commutes, hy]
    rw [← neg_sub a (negHom a), neg_mul (a - negHom a) hW]
    exact neg_mul_neg ((a - negHom a) * hW) y)⟩
  map_add' a b := by
    apply Subtype.ext
    change od (a + b) * y = od a * y + od b * y
    simp only [od, map_add, ← add_mul]
    congr 2
    abel
  map_smul' r a := by
    apply Subtype.ext
    change od (r.val * a) * y = r.val * (od a * y)
    rw [od, map_mul, (memS _).1 r.property, ← mul_sub, od]
    simp only [mul_assoc]

noncomputable def frameF : Fin 3 → W k →ₗ[↥(S (k := k))] ↥(S (k := k)) :=
  ![f0 (k := k), fodd (d : W k) negHom_d, fodd (-x : W k) (by rw [map_neg negHom, negHom_x])]
noncomputable def frameV : Fin 3 → W k := ![1, x, d]
theorem frame_eq (a : W k) : ∑ j, frameF j a • frameV j = a := by
  rw [Fin.sum_univ_three]
  change ev a * 1 + (od a * d) * x + (od a * -x) * d = a
  calc
    _ = ev a + od a := by
      rw [mul_one, mul_assoc (od a) d x, dx, mul_neg (od a) x,
        neg_mul (od a * x) d, mul_assoc (od a) x d, mul_add, mul_one]
      abel
    _ = a := ev_add_od a

noncomputable def strace : ↥(S (k := k)) →+ k := tr.comp S.val.toAddMonoidHom
@[simp] theorem strace_val (a : ↥(S (k := k))) : strace a = tr a.val := rfl

theorem frame_trace : ∑ j, strace (frameF j (frameV j : W k)) = 0 := by
  rw [Fin.sum_univ_three]
  change tr (ev (1 : W k)) + tr (od x * d) + tr (od d * -x) = 0
  have hev : ev (1 : W k) = 1 := by simp only [ev, map_one, add_mul, one_mul, hW_add]
  have hod (a : W k) (ha : negHom a = -a) : od a = a := by
    rw [od, ha, sub_neg_eq_add, add_mul, ← mul_add, hW_add, mul_one]
  rw [hev, hod x negHom_x, hod d negHom_d, mul_neg (d : W k) x, dx,
    map_neg (tr (k := k)) (x * d + 1), map_add (tr (k := k)) (x * d) 1]
  abel
end

theorem trace_frame {R M K ι ϕ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup K] [Fintype ι] [Fintype ϕ] (b : Basis ι R M)
    (t : R →+ K) (ht : ∀ a c, t (a * c) = t (c * a))
    (f : ϕ → M →ₗ[R] R) (v : ϕ → M) (hv : ∀ m, ∑ j, f j m • v j = m) :
    (∑ _ : ι, t 1) = ∑ j, t (f j (v j)) := by
  classical
  calc
    (∑ _ : ι, t 1) = ∑ i, t (b.repr (b i) i) := by simp
    _ = ∑ i, ∑ j, t (f j (b i) * b.repr (v j) i) := by
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => rw [← hv (b i)]
      simp
    _ = ∑ j, ∑ i, t (b.repr (v j) i * f j (b i)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact ht _ _
    _ = ∑ j, t (f j (v j)) := by
      apply Finset.sum_congr rfl
      intro j _
      simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (fun m => t (f j m)) (b.sum_repr (v j))

theorem trace_impossible {R M K ϕ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Field K] [CharZero K] [Fintype ϕ] [Nontrivial M] [Module.Free R M] [Module.Finite R M]
    (t : R →+ K) (ht : ∀ a c, t (a * c) = t (c * a)) (h1 : t 1 = 1)
    (f : ϕ → M →ₗ[R] R) (v : ϕ → M) (hv : ∀ m, ∑ j, f j m • v j = m)
    (hz : ∑ j, t (f j (v j)) = 0) : False := by
  classical
  let ι := Module.Free.ChooseBasisIndex R M
  let b : Basis ι R M := Module.Free.chooseBasis R M
  letI : Fintype ι := Fintype.ofFinite _
  have he := (trace_frame b t ht f v hv).trans hz
  have hc : (Fintype.card ι : K) = 0 := by simpa [h1] using he
  have hn : Fintype.card ι = 0 := by exact_mod_cast hc
  haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
  have hs : Subsingleton M := ⟨fun a c => b.repr.injective (by ext i; exact isEmptyElim i)⟩
  exact not_nontrivial_iff_subsingleton.mpr hs inferInstance
end OMA.WeylSign

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459677.main) := by
  intro h
  let K := AlgebraicClosure (ULift ℚ)
  letI : CharZero K := ⟨by
    intro a b hab
    have he : (a : ULift ℚ) = (b : ULift ℚ) := (algebraMap (ULift ℚ) K).injective (by simpa only [map_natCast] using hab)
    exact Nat.cast_injective (R := ℚ) (by simpa using congrArg ULift.down he)⟩
  open OMA.WeylSign in
  obtain ⟨hf, hm⟩ := h K 1 G
  haveI : Nontrivial (OMA.WeylSign.W K) := ⟨⟨1, 0, by
    intro he
    have ht := congrArg (OMA.WeylSign.tr (k := K)) he
    simpa using ht⟩⟩
  haveI : Module.Free ↥(OMA.WeylSign.S (k := K)) (OMA.WeylSign.W K) := hf
  haveI : Module.Finite ↥(OMA.WeylSign.S (k := K)) (OMA.WeylSign.W K) := hm
  open OMA.WeylSign in
  exact trace_impossible (R := ↥(S (k := K))) (M := W K) (strace (k := K)) (fun a b => by
    change tr (a.val * b.val) = tr (b.val * a.val)
    rw [tr_twist, (memS _).1 a.property]) tr_one frameF frameV frame_eq frame_trace