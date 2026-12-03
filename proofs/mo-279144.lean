import OMAStatements.S_mo_279144
import Mathlib.Algebra.SkewMonoidAlgebra.Basic

open scoped BigOperators
namespace OMA279144
open Polynomial SkewMonoidAlgebra MulOpposite
universe u
abbrev G := Multiplicative ℤ

noncomputable def shift (K : Type) [CommRing K] (g : G) : Polynomial K :=
  X + C (g.toAdd : K)

noncomputable instance action (K : Type) [CommRing K] : MulSemiringAction G (Polynomial K) where
  smul g p := p.comp (shift K g)
  one_smul p := by change p.comp (X + C ((0 : ℤ) : K)) = p; simp
  mul_smul g h p := by
    change p.comp (shift K (g * h)) = (p.comp (shift K h)).comp (shift K g)
    rw [Polynomial.comp_assoc]
    congr 1
    simp only [shift, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    change X + C (((g.toAdd + h.toAdd : ℤ) : K)) = (X + C (g.toAdd : K)) + C (h.toAdd : K)
    rw [Int.cast_add, map_add, add_assoc]
  smul_zero g := (Polynomial.compRingHom (shift K g)).map_zero
  smul_add g := (Polynomial.compRingHom (shift K g)).map_add
  smul_one g := (Polynomial.compRingHom (shift K g)).map_one
  smul_mul g := (Polynomial.compRingHom (shift K g)).map_mul

abbrev B (K : Type) [CommRing K] := SkewMonoidAlgebra (Polynomial K) G

lemma smul_eq_comp (K : Type) [CommRing K] (g : G) (p : Polynomial K) :
    g • p = p.comp (shift K g) := rfl

@[simp] lemma smul_C (K : Type) [CommRing K] (g : G) (r : K) :
    g • (C r : Polynomial K) = C r := by rw [smul_eq_comp, C_comp]

noncomputable instance compat (K : Type) [CommRing K] : SMulCommClass G K (Polynomial K) where
  smul_comm g r p := by simp [smul_eq_comp, Algebra.smul_def]

noncomputable def changeCoeffs {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) : B K →+* B L :=
  liftNCRingHom (singleOneRingHom.comp (Polynomial.mapRingHom f)) (SkewMonoidAlgebra.of _ _) (by
    intro p g
    change single 1 ((g • p).map f) * single g 1 = single g 1 * single 1 (p.map f)
    simp only [single_mul_single, one_mul, mul_one, smul_one, smul_eq_comp]
    rw [Polynomial.map_comp]
    simp [shift])

@[simp] lemma change_single {K L : Type} [CommRing K] [CommRing L] (f : K →+* L)
    (g : G) (p : Polynomial K) : changeCoeffs f (single g p) = single g (p.map f) := by
  change liftNC _ _ (single g p) = _
  rw [liftNC_single]
  change single 1 (p.map f) * single g 1 = _
  simp [single_mul_single]

@[simp] lemma change_coeff {K L : Type} [CommRing K] [CommRing L] (f : K →+* L)
    (q : B K) (g : G) : (changeCoeffs f q).coeff g = (q.coeff g).map f := by
  classical
  induction q using SkewMonoidAlgebra.induction_on' with
  | single h p => by_cases he : h = g <;> simp [coeff_single, he, Ne.symm]
  | add x y hx hy => simp [hx, hy]

lemma square_coeff (p : B ℝ) (g : G) (H : ∀ h ∈ p.support, Multiplicative.toAdd h ≤ g.toAdd) :
    (p * p).coeff (g * g) = p.coeff g * g • p.coeff g := by
  classical
  rw [SkewMonoidAlgebra.coeff_mul]
  change (∑ a ∈ p.support, ∑ b ∈ p.support,
    if a * b = g * g then p.coeff a * a • p.coeff b else 0) = _
  rw [Finset.sum_eq_single g]
  · rw [Finset.sum_eq_single g]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hg
      simp [SkewMonoidAlgebra.notMem_support_iff.mp hg]
  · intro a ha hag
    apply Finset.sum_eq_zero
    intro b hb
    have hne : a * b ≠ g * g := by
      intro e
      have e' : a.toAdd + b.toAdd = g.toAdd + g.toAdd := congrArg Multiplicative.toAdd e
      have he : a.toAdd = g.toAdd := by have := H a ha; have := H b hb; omega
      exact hag he
    simp [hne]
  · intro hg
    apply Finset.sum_eq_zero
    intro b hb
    simp [SkewMonoidAlgebra.notMem_support_iff.mp hg]

lemma nd_shift (g : G) (p : Polynomial ℝ) : (g • p).natDegree = p.natDegree := by
  have h : (shift ℝ g).natDegree = 1 := by unfold shift; exact natDegree_X_add_C _
  rw [smul_eq_comp, Polynomial.natDegree_comp, h, mul_one]

lemma lc_shift (g : G) (p : Polynomial ℝ) : (g • p).leadingCoeff = p.leadingCoeff := by
  have h : (shift ℝ g).natDegree = 1 := by unfold shift; exact natDegree_X_add_C _
  have h' : (shift ℝ g).leadingCoeff = 1 := (monic_X_add_C _).leadingCoeff
  rw [smul_eq_comp, Polynomial.leadingCoeff_comp (by rw [h]; decide), h', one_pow, mul_one]

lemma square_poly_coeff (g : G) (p : Polynomial ℝ) (d : ℕ) (h : p.natDegree ≤ d) :
    (p * g • p).coeff (d+d) = if p.natDegree = d then p.leadingCoeff * p.leadingCoeff else 0 := by
  by_cases e : p.natDegree = d
  · rw [if_pos e, ← e]
    by_cases hp : p = 0
    · simp [hp]
    · have hp' : g • p ≠ 0 := by
        intro h0
        have := lc_shift g p
        rw [h0, leadingCoeff_zero] at this
        exact hp (leadingCoeff_eq_zero.mp this.symm)
      have hnd : (p * g • p).natDegree = p.natDegree + p.natDegree := by
        rw [Polynomial.natDegree_mul hp hp', nd_shift]
      rw [← hnd, ← Polynomial.leadingCoeff, leadingCoeff_mul, lc_shift]
  · rw [if_neg e]
    apply coeff_eq_zero_of_natDegree_lt
    calc
      _ ≤ p.natDegree + (g • p).natDegree := natDegree_mul_le
      _ < d + d := by rw [nd_shift]; omega

lemma reality (n : ℕ) (p : Fin n → B ℝ) (h : ∑ i, p i * p i = 0) : ∀ i, p i = 0 := by
  classical
  intro j
  by_contra hj
  let s := Finset.univ.biUnion (fun i => (p i).support)
  have hs : s.Nonempty := by
    have hnj : (p j).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using hj)
    obtain ⟨g, hg⟩ := hnj
    exact ⟨g, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hg⟩⟩
  obtain ⟨g,hg,hmax⟩ := Finset.exists_max_image s Multiplicative.toAdd hs
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hg
  have hkg : (p k).coeff g ≠ 0 := SkewMonoidAlgebra.mem_support_iff.mp hk
  have he (i : Fin n) : (p i * p i).coeff (g*g) = (p i).coeff g * g • (p i).coeff g :=
    square_coeff _ _ (fun a ha => hmax _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩))
  obtain ⟨l, _, hl⟩ := Finset.exists_max_image Finset.univ (fun i => ((p i).coeff g).natDegree) ⟨k, Finset.mem_univ k⟩
  let d := ((p l).coeff g).natDegree
  have hd (i : Fin n) : ((p i).coeff g).natDegree ≤ d := hl i (Finset.mem_univ i)
  have hnon : ∃ i, ((p i).coeff g).natDegree = d ∧ (p i).coeff g ≠ 0 := by
    by_cases hh : (p l).coeff g = 0
    · exact ⟨k, le_antisymm (hd k) (by simp [d, hh]), hkg⟩
    · exact ⟨l, rfl, hh⟩
  obtain ⟨i, hi, hin⟩ := hnon
  let F : B ℝ →+ ℝ := { toFun := fun q => (q.coeff (g*g)).coeff (d+d),
                          map_zero' := by simp, map_add' := by intros; simp }
  have hs0 := congrArg F h
  rw [_root_.map_sum, map_zero] at hs0
  have hform (j : Fin n) : F (p j * p j) = if ((p j).coeff g).natDegree = d then
    ((p j).coeff g).leadingCoeff * ((p j).coeff g).leadingCoeff else 0 := by
    change ((p j * p j).coeff (g*g)).coeff (d+d) = _
    rw [he, square_poly_coeff _ _ _ (hd j)]
  have hnn (j : Fin n) : 0 ≤ F (p j * p j) := by
    rw [hform]
    split
    · exact mul_self_nonneg _
    · exact le_rfl
  have hpos : 0 < F (p i * p i) := by
    rw [hform, if_pos hi]
    exact mul_self_pos.mpr (leadingCoeff_ne_zero.mpr hin)
  have hh := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  linarith

@[simp] lemma change_alg {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (r : K) :
    changeCoeffs f (algebraMap K (B K) r) = algebraMap L (B L) (f r) := by
  change changeCoeffs f (single 1 (C r)) = single 1 (C (f r))
  simp

abbrev BC := ULift.{u} (B ℂ)
noncomputable def emb : B ℝ →+* BC.{u} :=
  ULift.ringEquiv.symm.toRingHom.comp (changeCoeffs Complex.ofRealHom)
noncomputable def conj0 : B ℂ →+* B ℂ := changeCoeffs Complex.conjAe.toRingEquiv.toRingHom
noncomputable def conjugate : BC.{u} →+* BC.{u} :=
  ULift.ringEquiv.symm.toRingHom.comp (conj0.comp ULift.ringEquiv.toRingHom)

@[simp] lemma conjugate_conjugate (x : BC.{u}) : conjugate (conjugate x) = x := by
  apply ULift.ext
  change conj0 (conj0 x.down) = x.down
  apply SkewMonoidAlgebra.ext
  intro g
  apply Polynomial.ext
  intro n
  simp [conj0]

@[simp] lemma conjugate_emb (x : B ℝ) : conjugate.{u} (emb x) = emb x := by
  apply ULift.ext
  change conj0 (changeCoeffs Complex.ofRealHom x) = changeCoeffs Complex.ofRealHom x
  apply SkewMonoidAlgebra.ext
  intro g
  apply Polynomial.ext
  intro n
  simp [conj0]

lemma emb_injective : Function.Injective emb.{u} := by
  intro x y h
  apply SkewMonoidAlgebra.ext
  intro g
  apply Polynomial.ext
  intro n
  have hh := congrArg (fun p : BC.{u} => (p.down.coeff g).coeff n) h
  change ((changeCoeffs Complex.ofRealHom x).coeff g).coeff n =
    ((changeCoeffs Complex.ofRealHom y).coeff g).coeff n at hh
  have hf : Function.Injective Complex.ofRealHom := Complex.ofReal_injective
  exact hf (by simpa only [change_coeff, Polynomial.coeff_map] using hh)

@[simp] lemma conjugate_smul (r : ℂ) (x : BC.{u}) :
    conjugate (r • x) = star r • conjugate x := by
  apply ULift.ext
  change conj0 (r • x.down) = star r • conj0 x.down
  simp [Algebra.smul_def, conj0]

lemma emb_rs (r : ℝ) (x : B ℝ) : emb.{u} (r • x) = (r : ℂ) • emb x := by
  apply ULift.ext
  change changeCoeffs Complex.ofRealHom (r • x) = (r : ℂ) • changeCoeffs Complex.ofRealHom x
  simp [Algebra.smul_def]

abbrev Ambient := BC.{u} × (BC.{u})ᵐᵒᵖ

noncomputable instance ambientStar : StarRing Ambient.{u} where
  star x := (conjugate (unop x.2), op (conjugate x.1))
  star_involutive x := by rcases x with ⟨x,y⟩; simp
  star_mul x y := by
    apply Prod.ext
    · change conjugate (unop y.2 * unop x.2) = conjugate (unop y.2) * conjugate (unop x.2)
      simp
    · change op (conjugate (x.1 * y.1)) = op (conjugate x.1 * conjugate y.1)
      simp
  star_add x y := by
    apply Prod.ext
    · change conjugate (unop x.2 + unop y.2) = conjugate (unop x.2) + conjugate (unop y.2)
      simp
    · change op (conjugate (x.1 + y.1)) = op (conjugate x.1 + conjugate y.1)
      simp

noncomputable instance ambientStarModule : StarModule ℂ Ambient.{u} where
  star_smul r x := by
    apply Prod.ext
    · change conjugate (r • unop x.2) = star r • conjugate (unop x.2)
      simp
    · change op (conjugate (r • x.1)) = op (star r • conjugate x.1)
      simp

noncomputable instance ambientReal : Module ℝ Ambient.{u} := Module.compHom _ (algebraMap ℝ ℂ)

noncomputable def diag : B ℝ →ₗ[ℝ] Ambient.{u} where
  toFun x := (emb x, op (emb x))
  map_add' x y := by
    apply Prod.ext
    · exact emb.map_add x y
    · change op (emb (x+y)) = op (emb x + emb y)
      simp
  map_smul' r x := by
    apply Prod.ext
    · exact emb_rs r x
    · change op (emb (r • x)) = op ((r : ℂ) • emb x)
      rw [emb_rs]

@[simp] lemma diag_one : diag.{u} 1 = 1 := by
  apply Prod.ext
  · exact emb.map_one
  · change op (emb 1) = op 1
    rw [map_one]

@[simp] lemma diag_star (x : B ℝ) : star (diag.{u} x) = diag x := by
  change (conjugate (emb x), op (conjugate (emb x))) = (emb x, op (emb x))
  rw [conjugate_emb]

lemma diag_symm (x y : B ℝ) : diag.{u} (x*y+y*x) = diag x * diag y + diag y * diag x := by
  apply Prod.ext
  · change emb (x*y+y*x) = emb x * emb y + emb y * emb x
    simp
  · change op (emb (x*y+y*x)) = op (emb y * emb x + emb x * emb y)
    simp [add_comm]

noncomputable def S : StarSubalgebra ℂ Ambient.{u} := StarAlgebra.adjoin ℂ (Set.range diag)
abbrev A := ↥S.{u}

noncomputable instance aReal : Module ℝ A.{u} := Module.compHom _ (algebraMap ℝ ℂ)

noncomputable def liftDiag : B ℝ →ₗ[ℝ] A.{u} where
  toFun x := ⟨diag x, StarAlgebra.subset_adjoin ℂ (Set.range diag) ⟨x, rfl⟩⟩
  map_add' x y := Subtype.ext (diag.map_add x y)
  map_smul' r x := Subtype.ext (diag.map_smul r x)

noncomputable def J : Submodule ℝ A.{u} := LinearMap.range liftDiag

lemma adjoin_J : StarAlgebra.adjoin ℂ (J.{u} : Set A) = ⊤ := by
  apply StarSubalgebra.map_injective (f := S.subtype) Subtype.val_injective
  rw [StarAlgHom.map_adjoin]
  have hi : S.subtype '' (J.{u} : Set A) = Set.range diag := by
    ext a
    constructor
    · rintro ⟨b, ⟨p, rfl⟩, rfl⟩
      exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨liftDiag p, ⟨p, rfl⟩, rfl⟩
  rw [hi]
  change S = _
  ext a
  constructor
  · intro ha
    exact ⟨⟨a,ha⟩, by trivial, rfl⟩
  · rintro ⟨b, _, rfl⟩
    exact b.property

lemma reality_J (n : ℕ) (x : Fin n → J.{u})
    (h : ∑ i, (x i : A) * (x i : A) = 0) : ∀ i, x i = 0 := by
  classical
  have hr (i : Fin n) : ∃ p, liftDiag p = (x i : A) := (x i).property
  choose p hp using hr
  let F : A.{u} →+ BC.{u} := { toFun := fun a => a.val.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hh := congrArg F h
  rw [_root_.map_sum, map_zero] at hh
  have he (i : Fin n) : F ((x i : A) * (x i : A)) = emb (p i * p i) := by
    rw [← hp i]
    change emb (p i) * emb (p i) = emb (p i * p i)
    rw [map_mul]
  simp only [he, ← _root_.map_sum, ← map_zero emb] at hh
  have hz := reality n p (emb_injective hh)
  intro i
  apply Subtype.ext
  rw [← hp i, hz i, map_zero]
  rfl

noncomputable def Xb : B ℝ := single 1 X
noncomputable def U : B ℝ := SkewMonoidAlgebra.of _ _ (Multiplicative.ofAdd 1)
noncomputable def V : B ℝ := SkewMonoidAlgebra.of _ _ (Multiplicative.ofAdd 1)⁻¹

lemma UV : U * V = 1 := by rw [U, V, ← map_mul, mul_inv_cancel, map_one]
lemma VU : V * U = 1 := by rw [U, V, ← map_mul, inv_mul_cancel, map_one]

lemma comm : U * Xb - Xb * U = U := by
  apply sub_eq_iff_eq_add.mpr
  change single (Multiplicative.ofAdd (1 : ℤ)) (1 : Polynomial ℝ) * single 1 X = _
  change _ = single (Multiplicative.ofAdd (1 : ℤ)) (1 : Polynomial ℝ) + single 1 X * single (Multiplicative.ofAdd (1 : ℤ)) 1
  simp only [single_mul_single, mul_one, one_mul, smul_one, smul_eq_comp, X_comp]
  rw [← single_add]
  congr 1
  change X + C (((1 : ℤ) : ℝ)) = 1 + X
  simp [add_comm]

lemma diag_comm : diag.{u} U * diag Xb - diag Xb * diag U = (emb U, op (-emb U)) := by
  have h : emb.{u} U * emb Xb - emb Xb * emb U = emb U := by
    simpa only [map_sub, map_mul] using congrArg emb.{u} comm
  apply Prod.ext
  · exact h
  · change op (emb Xb * emb U - emb U * emb Xb) = op (-emb U)
    exact congrArg op (by simpa only [neg_sub] using congrArg Neg.neg h)

noncomputable def witness : A.{u} := (liftDiag U * liftDiag Xb - liftDiag Xb * liftDiag U) * liftDiag V

lemma witness_val : witness.{u}.val = (1, op (-1 : BC.{u})) := by
  change (diag U * diag Xb - diag Xb * diag U) * diag V = _
  rw [diag_comm]
  apply Prod.ext
  · change emb U * emb V = 1
    rw [← map_mul, UV, map_one]
  · change op (emb V * -emb U) = op (-1 : BC.{u})
    apply congrArg op
    have h : emb.{u} V * emb U = 1 := by rw [← map_mul, VU, map_one]
    exact (mul_neg (emb.{u} V) (emb U)).trans (congrArg Neg.neg h)

lemma witness_norm : star witness.{u} * witness = -1 := by
  apply Subtype.ext
  change star witness.val * witness.val = (-1 : Ambient.{u})
  rw [witness_val]
  apply Prod.ext
  · change conjugate (-1) * 1 = (-1 : BC.{u})
    simp
  · change op ((-1 : BC.{u}) * conjugate 1) = op (-1 : BC.{u})
    simp

end OMA279144

open OMA279144 in
theorem OMA.solution : type_of% @OMA.S_mo_279144.main := by
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    J, ?_, ?_, ?_, reality_J, adjoin_J, ?_⟩
  · exact ⟨1, Subtype.ext diag_one⟩
  · rintro ⟨_, ⟨x, rfl⟩⟩
    exact Subtype.ext (diag_star x)
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨(1 / 2 : ℝ) • (x*y+y*x), Subtype.ext ?_⟩
    change diag ((1 / 2 : ℝ) • (x*y+y*x)) = _
    rw [LinearMap.map_smul, diag_symm]
    rfl
  · exact ⟨1, fun _ => witness, by simpa using witness_norm⟩
