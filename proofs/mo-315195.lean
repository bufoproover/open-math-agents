import OMAStatements.S_mo_315195

open OMA.S_mo_315195

namespace KleinCounter

def sgn {n : ℕ} (b : Bool) (i : Fin (n+2)) : ℤ :=
  if b = true ∧ i = 0 then -1 else 1

noncomputable def shift {n : ℕ} (d : ℝ) (i : Fin (n+2)) : ℝ :=
  if i = 0 then d else if i = 1 then 1/2 else 0

def carry {n : ℕ} (b e : Bool) (i : Fin (n+2)) : ℤ :=
  if b = true ∧ e = true ∧ i = 1 then 1 else 0

lemma sgn_sq {n : ℕ} (b : Bool) (i : Fin (n+2)) :
    (sgn b i : ℝ) * (sgn b i : ℝ) = 1 := by
  unfold sgn
  split <;> norm_num

lemma sgn_sq_int {n : ℕ} (b : Bool) (i : Fin (n+2)) : sgn b i * sgn b i = 1 := by
  unfold sgn
  split <;> norm_num

noncomputable def lin {n : ℕ} (b : Bool) : Coords (n+2) ≃ₗ[ℝ] Coords (n+2) where
  toFun x i := (sgn b i : ℝ) * x i
  invFun x i := (sgn b i : ℝ) * x i
  left_inv x := by funext i; dsimp; rw [← mul_assoc, sgn_sq, one_mul]
  right_inv x := by funext i; dsimp; rw [← mul_assoc, sgn_sq, one_mul]
  map_add' x y := by funext i; exact mul_add ..
  map_smul' r x := by funext i; change _ * (r * x i) = r * (_ * x i); ring

noncomputable def elem {n : ℕ} (d : ℝ) (b : Bool) (z : Fin (n+2) → ℤ) : AffineGroup (n+2) :=
  (lin b).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ _ (fun i => (z i : ℝ) + if b then shift d i else 0))

lemma elem_apply {n : ℕ} (d : ℝ) (b : Bool) (z : Fin (n+2) → ℤ) (x : Coords (n+2)) (i : Fin (n+2)) :
    elem d b z x i = ((z i : ℝ) + if b then shift d i else 0) + (sgn b i : ℝ) * x i := rfl

lemma elem_lin {n : ℕ} (d : ℝ) (b : Bool) (z : Fin (n+2) → ℤ) (x : Coords (n+2)) (i : Fin (n+2)) :
    (elem d b z).linear x i = (sgn b i : ℝ) * x i := rfl

lemma distinct {n : ℕ} : (0 : Fin (n+2)) ≠ 1 := by
  intro h
  have hh := congrArg Fin.val h
  change 0 = 1 at hh
  omega

lemma prod_elem {n : ℕ} (d : ℝ) (b e : Bool) (z w : Fin (n+2) → ℤ) :
    elem d b z * elem d e w = elem d (b ^^ e) (fun i => z i + sgn b i * w i + carry b e i) := by
  apply DFunLike.ext
  intro x
  funext i
  change elem d b z (elem d e w x) i = _
  simp only [elem_apply, Int.cast_add, Int.cast_mul]
  have h01 : (0 : Fin (n+2)) ≠ 1 := distinct
  have h10 := Ne.symm h01
  by_cases h0 : i = 0
  · subst i
    cases b <;> cases e <;> norm_num [sgn, shift, carry, h01] <;> ring
  · by_cases h1 : i = 1
    · subst i
      cases b <;> cases e <;> norm_num [sgn, shift, carry, h10] <;> ring
    · cases b <;> cases e <;> norm_num [sgn, shift, carry, h0, h1] <;> ring

lemma lattice_elem {n : ℕ} (d : ℝ) (z : Fin (n+2) → ℤ) :
    elem d false z = integerTranslations (n+2) (Multiplicative.ofAdd z) := by
  apply DFunLike.ext
  intro x
  funext i
  rw [elem_apply]
  change _ = (z i : ℝ) + x i
  simp [sgn]

lemma one_elem {n : ℕ} (d : ℝ) : elem (n := n) d false 0 = 1 := by
  rw [lattice_elem]
  exact (integerTranslations (n+2)).map_one

lemma inv_elem {n : ℕ} (d : ℝ) (b : Bool) (z : Fin (n+2) → ℤ) :
    (elem d b z)⁻¹ = elem d b (fun i => sgn b i * (-(z i + carry b b i))) := by
  apply inv_eq_of_mul_eq_one_right
  rw [prod_elem, Bool.xor_self]
  convert one_elem (n := n) d using 2
  funext i
  simp only [← mul_assoc, sgn_sq_int, one_mul, Pi.zero_apply]
  ring

noncomputable def deck (n : ℕ) (d : ℝ) : Subgroup (AffineGroup (n+2)) where
  carrier := {g | ∃ (b : Bool) (z : Fin (n+2) → ℤ), elem d b z = g}
  one_mem' := ⟨false, 0, one_elem d⟩
  mul_mem' := by
    rintro _ _ ⟨b,z,rfl⟩ ⟨e,w,rfl⟩
    exact ⟨b ^^ e, _, (prod_elem d b e z w).symm⟩
  inv_mem' := by
    rintro _ ⟨b,z,rfl⟩
    exact ⟨b, _, (inv_elem d b z).symm⟩

noncomputable def mk {n : ℕ} (d : ℝ) (b : Bool) (z : Fin (n+2) → ℤ) : deck n d :=
  ⟨elem d b z, b, z, rfl⟩

lemma mk_surj {n : ℕ} (d : ℝ) (g : deck n d) : ∃ (b : Bool) (z : Fin (n+2) → ℤ), mk d b z = g := by
  obtain ⟨b,z,h⟩ := g.property
  exact ⟨b,z,Subtype.ext h⟩

lemma mk_one {n : ℕ} (d : ℝ) : mk (n := n) d false 0 = 1 :=
  Subtype.ext (one_elem d)

lemma mk_mul {n : ℕ} (d : ℝ) (b e : Bool) (z w : Fin (n+2) → ℤ) :
    mk d b z * mk d e w = mk d (b ^^ e) (fun i => z i + sgn b i * w i + carry b e i) :=
  Subtype.ext (prod_elem d b e z w)

lemma lattice_le {n : ℕ} (d : ℝ) : lattice (n+2) ≤ deck n d := by
  rintro _ ⟨z,rfl⟩
  exact ⟨false, Multiplicative.toAdd z, lattice_elem d _⟩

lemma lat_mk {n : ℕ} (d : ℝ) (z : Fin (n+2) → ℤ) :
    latticeElement (lattice_le d) z = mk d false z := Subtype.ext (lattice_elem d z).symm

lemma half_no_int (z : ℤ) (h : (z : ℝ) = 1/2) : False := by
  have hh : (2 : ℝ) * (z : ℝ) = 1 := by linarith
  have hi : (2 : ℤ) * z = 1 := by exact_mod_cast hh
  omega

lemma linear_ne {n : ℕ} (d : ℝ) (z : Fin (n+2) → ℤ) :
    (elem d true z).linear ≠ LinearEquiv.refl ℝ (Coords (n+2)) := by
  intro h
  have hh := congrArg (fun f : Coords (n+2) ≃ₗ[ℝ] Coords (n+2) => f (fun _ => 1) 0) h
  change (elem d true z).linear (fun _ => 1) 0 = (1 : ℝ) at hh
  norm_num [elem_lin, sgn] at hh

lemma isFlat {n : ℕ} (d : ℝ) : IsFlatDeckGroup (deck n d) := by
  classical
  refine ⟨lattice_le d, ?_, ?_, ?_⟩
  · let H := (lattice (n+2)).comap (deck n d).subtype
    have hs : Function.Surjective (fun b : Bool => (QuotientGroup.mk (mk d b 0) : (deck n d) ⧸ H)) := by
      intro q
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨b,z,rfl⟩ := mk_surj d g
      refine ⟨b, ?_⟩
      have hp : mk d b 0 * mk d false (fun i => sgn b i * z i) = mk d b z := by
        rw [mk_mul]
        cases b <;> congr 1 <;> funext i <;> simp [carry, ← mul_assoc, sgn_sq_int]
      rw [← hp]
      symm
      apply QuotientGroup.mk_mul_of_mem
      exact ⟨_, (lattice_elem d _).symm⟩
    let := Finite.of_surjective _ hs
    exact Subgroup.finiteIndex_of_finite_quotient
  · intro g hg
    obtain ⟨b,z,rfl⟩ := mk_surj d g
    cases b
    · exact ⟨_, (lattice_elem d z).symm⟩
    · exact (linear_ne d z hg).elim
  · intro g x hg
    obtain ⟨b,z,rfl⟩ := mk_surj d g
    change elem d b z x = x at hg
    cases b
    · have hz : z = 0 := by
        funext i
        have hi := congrFun hg i
        simp [elem_apply, sgn] at hi
        simpa using hi
      apply Subtype.ext
      simpa [mk, hz] using (one_elem (n := n) d)
    · have hi := congrFun hg (1 : Fin (n+2))
      have h10 : (1 : Fin (n+2)) ≠ 0 := Ne.symm distinct
      simp [elem_apply, sgn, shift, h10] at hi
      exact (half_no_int (-z 1) (by push_cast; linarith)).elim

lemma mk_inj {n : ℕ} (d : ℝ) (b e : Bool) (z w : Fin (n+2) → ℤ)
    (h : mk d b z = mk d e w) : b = e ∧ z = w := by
  have hl := congrArg (fun g : deck n d => g.val.linear (fun _ => 1) 0) h
  change (elem d b z).linear (fun _ => 1) 0 = (elem d e w).linear (fun _ => 1) 0 at hl
  have hb : b = e := by
    cases b <;> cases e <;> norm_num [elem_lin, sgn] at hl <;> rfl
  subst e
  refine ⟨rfl, ?_⟩
  funext i
  have hv := congrArg (fun g : deck n d => g.val 0 i) h
  change elem d b z 0 i = elem d b w 0 i at hv
  simpa [elem_apply] using hv

noncomputable def rep {n : ℕ} {d : ℝ} (g : deck n d) : Bool × (Fin (n+2) → ℤ) :=
  ⟨Classical.choose (mk_surj d g), Classical.choose (Classical.choose_spec (mk_surj d g))⟩

lemma rep_spec {n : ℕ} {d : ℝ} (g : deck n d) : mk d (rep g).1 (rep g).2 = g :=
  Classical.choose_spec (Classical.choose_spec (mk_surj d g))

def incl (i : Fin 2) : Fin 3 := ⟨i.val, by omega⟩

noncomputable def push (d e : ℝ) (g : deck 1 d) : deck 0 e :=
  mk e (rep g).1 (fun i => (rep g).2 (incl i))

lemma push_mk (d e : ℝ) (b : Bool) (z : Fin 3 → ℤ) :
    push d e (mk d b z) = mk e b (fun i => z (incl i)) := by
  have he := mk_inj d _ _ _ _ (rep_spec (mk d b z))
  simp only [push, he.1, he.2]

noncomputable def hom (d e : ℝ) : deck 1 d →* deck 0 e where
  toFun := push d e
  map_one' := by
    rw [← mk_one (n := 1) d, push_mk]
    exact mk_one e
  map_mul' g h := by
    obtain ⟨b,z,rfl⟩ := mk_surj d g
    obtain ⟨a,w,rfl⟩ := mk_surj d h
    simp only [mk_mul, push_mk]
    congr 1
    funext i
    cases b <;> cases a <;> fin_cases i <;> rfl

lemma hom_surj (d e : ℝ) : Function.Surjective (hom d e) := by
  intro g
  obtain ⟨b,z,rfl⟩ := mk_surj e g
  refine ⟨mk d b (fun i => if h : i.val < 2 then z ⟨i.val,h⟩ else 0), ?_⟩
  change push d e _ = _
  rw [push_mk]
  congr 1
  funext i
  have hi : (incl i).val < 2 := i.isLt
  rw [dif_pos hi]
  rfl

lemma cover_proj {n : ℕ} {H G : Subgroup (AffineGroup n)} (h : H ≤ G) (x : Coords n) :
    cover h (projection H x) = projection G x := rfl

end KleinCounter

open KleinCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315195.main) := by
  intro h
  let d : ℝ := 1/2
  obtain ⟨c,hc,Ttilde,That,hT,hD⟩ := h 3 2 (by omega) (deck 1 d) (deck 0 0)
    (isFlat d) (isFlat 0) (hom d 0) (hom_surj d 0)
  have hcoeff (i : Fin 3) : c i (0 : Fin 2) = (Pi.single i (1 : ℤ) : Fin 3 → ℤ) 0 := by
    have hi := hc i
    change push d 0 (latticeElement (lattice_le d) (Pi.single i (1 : ℤ))) =
      latticeElement (lattice_le 0) (c i) at hi
    rw [lat_mk, lat_mk, push_mk] at hi
    exact (congrFun (mk_inj 0 _ _ _ _ hi).2 (0 : Fin 2)).symm
  have hlin (x : Coords 3) : linearT c x (0 : Fin 2) = x 0 := by
    change (Matrix.toLin' (Matrix.of (fun (j : Fin 2) (i : Fin 3) => (c i j : ℝ)))) x 0 = x 0
    rw [Matrix.toLin'_apply]
    change (∑ i : Fin 3, (c i (0 : Fin 2) : ℝ) * x i) = x 0
    simp [hcoeff, Pi.single_apply]
  let y := elem (n := 1) d true 0 (0 : Coords 3)
  have hsrc : projection (deck 1 d) y = projection (deck 1 d) 0 := by
    apply Quotient.sound
    exact ⟨mk d true 0, rfl⟩
  have comm (x : Coords 3) : That (projection (deck 1 d) x) = projection (deck 0 0) (linearT c x) := by
    have hx := hD (projection (lattice 3) x)
    rw [hT x, cover_proj, cover_proj] at hx
    exact hx
  have htgt : projection (deck 0 0) (linearT c y) = projection (deck 0 0) 0 := by
    rw [← (linearT c).map_zero, ← comm, ← comm, hsrc]
  have hrel := Quotient.exact htgt
  change (∃ g : deck 0 (0 : ℝ), g.val 0 = linearT c y) at hrel
  obtain ⟨g,hg⟩ := hrel
  obtain ⟨b,z,rfl⟩ := mk_surj 0 g
  have hh := congrFun hg (0 : Fin 2)
  change elem 0 b z 0 (0 : Fin 2) = linearT c y (0 : Fin 2) at hh
  rw [hlin] at hh
  dsimp only [y] at hh
  apply half_no_int (z 0)
  cases b <;> simpa [elem_apply, shift, d] using hh