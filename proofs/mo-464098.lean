import OMAStatements.S_mo_464098

open AlgebraicGeometry AlgebraicGeometry.AffineSpace CategoryTheory Limits

namespace OMA.S_mo_464098

universe u

variable {k : Type u} [Field k]

lemma top_comp_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : Z.presheaf.obj (Opposite.op ⊤)) :
    (f ≫ g).appTop a = f.appTop (g.appTop a) := by
  rw [Scheme.Hom.comp_appTop]
  rfl

noncomputable def shiftVec {R : Type u} [CommRing R]
    (t : R) (x : ULift.{u} (Fin 3) → R) (i : ULift.{u} (Fin 3)) : R :=
  x i + (if i.down = 1 then t + x ⟨0⟩ * t ^ 2 else if i.down = 2 then x ⟨0⟩ * t else 0)

noncomputable abbrev tcoord {X : Scheme.{u}} (f : X ⟶ Ga k) :=
  f.appTop (coord (Base k) (⟨⟩ : PUnit.{u+1}))

noncomputable abbrev xcoord {X : Scheme.{u}} (f : X ⟶ A3 k) (i : ULift.{u} (Fin 3)) :=
  f.appTop (coord (Base k) i)

noncomputable abbrev leftProj (k : Type u) [Field k] : GaTimesA3 k ⟶ Ga k := pullback.fst _ _
noncomputable abbrev rightProj (k : Type u) [Field k] : GaTimesA3 k ⟶ A3 k := pullback.snd _ _

noncomputable def twistMap (k : Type u) [Field k] : GaTimesA3 k ⟶ A3 k :=
  homOfVector (rightProj k ≫ A3 k ↘ Base k)
    (shiftVec (tcoord (leftProj k)) (xcoord (rightProj k)))

lemma twist_coords {X : Scheme.{u}} (f : X ⟶ GaTimesA3 k) (i : ULift.{u} (Fin 3)) :
    xcoord (f ≫ twistMap k) i = shiftVec (tcoord (f ≫ leftProj k)) (xcoord (f ≫ rightProj k)) i := by
  change (f ≫ twistMap k).appTop _ = _
  rw [top_comp_apply]
  simp only [twistMap, homOfVector_appTop_coord, shiftVec, tcoord, xcoord, top_comp_apply]
  split_ifs <;> simp

noncomputable def twist (k : Type u) [Field k] : GaAction k where
  act := twistMap k
  is_over := by simp [twistMap]
  unital := by
    have hL : zeroTimesId k ≫ leftProj k = A3 k ↘ Base k ≫ gaZero k := pullback.lift_fst _ _ _
    have hR : zeroTimesId k ≫ rightProj k = 𝟙 (A3 k) := pullback.lift_snd _ _ _
    have ht : tcoord (A3 k ↘ Base k ≫ gaZero k) = 0 := by
      change (_ ≫ gaZero k).appTop _ = _
      rw [top_comp_apply, gaZero, homOfVector_appTop_coord, map_zero]
    apply AffineSpace.hom_ext
    · rw [Category.assoc, twistMap, homOfVector_over, ← Category.assoc, hR]
    · intro i
      change xcoord (zeroTimesId k ≫ twistMap k) i = _
      rw [twist_coords, hL, hR, ht]
      simp [shiftVec, xcoord]

lemma shift_add {R : Type u} [CommRing R] (h₂ : (2 : R) = 0) (s t : R)
    (x : ULift.{u} (Fin 3) → R) (i : ULift.{u} (Fin 3)) :
    shiftVec (s + t) x i = shiftVec s (shiftVec t x) i := by
  have hh : (s + t)^2 = s^2 + t^2 := by
    calc
      _ = s^2 + t^2 + 2 * (s * t) := by ring
      _ = _ := by rw [h₂, zero_mul, add_zero]
  simp only [shiftVec, hh, Fin.reduceEq, ↓reduceIte, add_zero]
  split_ifs <;> ring

lemma twist_pair_over {X : Scheme.{u}} (p : X ⟶ Ga k) (z : X ⟶ A3 k)
    (h : p ≫ Ga k ↘ Base k = z ≫ A3 k ↘ Base k) :
    (pullback.lift p z h ≫ twistMap k) ≫ A3 k ↘ Base k = z ≫ A3 k ↘ Base k := by
  rw [Category.assoc, twistMap, homOfVector_over, ← Category.assoc]
  exact congrArg (fun j => j ≫ (A3 k ↘ Base k)) (pullback.lift_snd p z h)

lemma twist_pair_coords {X : Scheme.{u}} (p : X ⟶ Ga k) (z : X ⟶ A3 k)
    (h : p ≫ Ga k ↘ Base k = z ≫ A3 k ↘ Base k) (i : ULift.{u} (Fin 3)) :
    xcoord (pullback.lift p z h ≫ twistMap k) i = shiftVec (tcoord p) (xcoord z) i := by
  rw [twist_coords, show pullback.lift p z h ≫ leftProj k = p from pullback.lift_fst p z h,
    show pullback.lift p z h ≫ rightProj k = z from pullback.lift_snd p z h]

lemma twist_assoc [CharP k 2] {X : Scheme.{u}} (f g : X ⟶ Ga k) (x : X ⟶ A3 k)
    (hf : f ≫ Ga k ↘ Base k = x ≫ A3 k ↘ Base k)
    (hg : g ≫ Ga k ↘ Base k = x ≫ A3 k ↘ Base k) :
    let gx := pullback.lift g x hg ≫ twistMap k
    let fg := pullback.lift f g (hf.trans hg.symm) ≫ gaAdd k
    ∃ (hfg : fg ≫ Ga k ↘ Base k = x ≫ A3 k ↘ Base k)
      (hfgx : f ≫ Ga k ↘ Base k = gx ≫ A3 k ↘ Base k),
      pullback.lift fg x hfg ≫ twistMap k = pullback.lift f gx hfgx ≫ twistMap k := by
  intro gx fg
  have hfg : fg ≫ Ga k ↘ Base k = x ≫ A3 k ↘ Base k := by
    dsimp only [fg]
    rw [Category.assoc, gaAdd, homOfVector_over, ← Category.assoc, pullback.lift_fst, hf]
  have hft : tcoord fg = tcoord f + tcoord g := by
    change (_ ≫ gaAdd k).appTop _ = _
    rw [top_comp_apply, gaAdd, homOfVector_appTop_coord, map_add, ← top_comp_apply, ← top_comp_apply,
      pullback.lift_fst, pullback.lift_snd]
  let C : k →+* X.presheaf.obj (Opposite.op ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (x ≫ A3 k ↘ Base k).appTop).hom
  have h₂ : (2 : X.presheaf.obj (Opposite.op ⊤)) = 0 := by
    simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using congrArg C (CharP.cast_eq_zero k 2)
  refine ⟨hfg, hf.trans (twist_pair_over g x hg).symm, ?_⟩
  apply AffineSpace.hom_ext
  · rw [twist_pair_over, twist_pair_over, twist_pair_over]
  · intro i
    change xcoord (pullback.lift fg x hfg ≫ twistMap k) i = xcoord (pullback.lift f gx _ ≫ twistMap k) i
    simp only [twist_pair_coords, hft, gx]
    have hcoord : xcoord (pullback.lift g x hg ≫ twistMap k) = shiftVec (tcoord g) (xcoord x) :=
      funext (twist_pair_coords g x hg)
    rw [hcoord]
    exact shift_add h₂ _ _ _ _

lemma shift_inj {R : Type u} [CommRing R] (s t : R) (x : ULift.{u} (Fin 3) → R)
    (h : ∀ i, shiftVec s x i = shiftVec t x i) : s = t := by
  have h1 : s + x ⟨0⟩ * s ^ 2 = t + x ⟨0⟩ * t ^ 2 := by
    simpa [shiftVec] using h ⟨1⟩
  have h2 : x ⟨0⟩ * s = x ⟨0⟩ * t := by
    simpa [shiftVec] using h ⟨2⟩
  have h3 : x ⟨0⟩ * (s ^ 2 - t ^ 2) = 0 := by
    calc
      _ = (x ⟨0⟩ * s - x ⟨0⟩ * t) * (s + t) := by ring
      _ = 0 := by rw [h2, sub_self, zero_mul]
  have h4 : x ⟨0⟩ * s ^ 2 = x ⟨0⟩ * t ^ 2 := sub_eq_zero.mp (by rwa [mul_sub] at h3)
  exact add_right_cancel (by simpa only [h4] using h1)

lemma twist_free : (twist k).IsFree := by
  constructor
  intro X f g h
  have hr : f ≫ rightProj k = g ≫ rightProj k := by
    have hh := congrArg (fun j => j ≫ pullback.snd (A3 k ↘ Base k) (A3 k ↘ Base k)) h
    simpa only [Category.assoc, shear, pullback.lift_snd] using hh
  have ha : f ≫ twistMap k = g ≫ twistMap k := by
    have hh := congrArg (fun j => j ≫ pullback.fst (A3 k ↘ Base k) (A3 k ↘ Base k)) h
    simpa only [Category.assoc, shear, pullback.lift_fst, twist] using hh
  apply pullback.hom_ext
  · change f ≫ leftProj k = g ≫ leftProj k
    apply AffineSpace.hom_ext
    · rw [Category.assoc, Category.assoc]
      have hc : leftProj k ≫ Ga k ↘ Base k = rightProj k ≫ A3 k ↘ Base k := pullback.condition
      rw [hc, ← Category.assoc, ← Category.assoc, hr]
    · intro i
      cases i
      change tcoord (f ≫ leftProj k) = tcoord (g ≫ leftProj k)
      apply shift_inj _ _ (xcoord (g ≫ rightProj k))
      intro i
      have hh := congrArg (fun j => xcoord j i) ha
      simpa only [twist_coords, hr] using hh
  · exact hr

lemma translation_coord_zero {X : Scheme.{u}} (q : X ⟶ GaTimesA3 k) :
    xcoord (q ≫ translationAction k) ⟨0⟩ =
      xcoord (q ≫ rightProj k) ⟨0⟩ + tcoord (q ≫ leftProj k) := by
  simp only [xcoord, tcoord, top_comp_apply, translationAction, homOfVector_appTop_coord,
    if_true, map_add]

lemma conjugate_coord {X : Scheme.{u}} (q : X ⟶ GaTimesA3 k)
    (φ : A3 k ⟶ A3 k) (hφ : IsAutoOver φ)
    (h : (twist k).act ≫ φ = idTimes φ hφ.2 ≫ translationAction k) :
    xcoord ((q ≫ twistMap k) ≫ φ) ⟨0⟩ =
      xcoord ((q ≫ rightProj k) ≫ φ) ⟨0⟩ + tcoord (q ≫ leftProj k) := by
  change IsIso φ ∧ φ ≫ A3 k ↘ Base k = A3 k ↘ Base k at hφ
  have hl : idTimes φ hφ.2 ≫ leftProj k = leftProj k := by
    unfold idTimes leftProj
    rw [pullback.map, pullback.lift_fst, Category.comp_id]
  have hr : idTimes φ hφ.2 ≫ rightProj k = rightProj k ≫ φ := by
    unfold idTimes rightProj
    rw [pullback.map, pullback.lift_snd]
  change twistMap k ≫ φ = _ at h
  rw [Category.assoc, h, ← Category.assoc, translation_coord_zero,
    Category.assoc q, Category.assoc q, hr, hl, ← Category.assoc]

noncomputable def readTop (R : Type u) [CommRing R] :
    (Spec (CommRingCat.of R)).presheaf.obj (Opposite.op ⊤) →+* R :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom

noncomputable def writeTop (R : Type u) [CommRing R] :
    R →+* (Spec (CommRingCat.of R)).presheaf.obj (Opposite.op ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

lemma read_write {R : Type u} [CommRing R] (r : R) : readTop R (writeTop R r) = r := by
  change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom) r = r
  simp

lemma read_inj (R : Type u) [CommRing R] : Function.Injective (readTop R) := by
  intro a b h
  have hh := congrArg (writeTop R) h
  change ((Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).inv) a =
    ((Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).inv) b at hh
  simpa using hh

lemma read_natural {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (a : (Spec (CommRingCat.of R)).presheaf.obj (Opposite.op ⊤)) :
    readTop S ((Spec.map (CommRingCat.ofHom f)).appTop a) = f (readTop R a) := by
  change ((Spec.map (CommRingCat.ofHom f)).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom) a = _
  rw [Scheme.ΓSpecIso_naturality]
  rfl

lemma read_xcomp {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (x : Spec (CommRingCat.of R) ⟶ A3 k) (i : ULift.{u} (Fin 3)) :
    readTop S (xcoord (Spec.map (CommRingCat.ofHom f) ≫ x) i) = f (readTop R (xcoord x i)) := by
  simp only [xcoord, top_comp_apply, read_natural]

lemma read_shift {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (t : R) (x : ULift.{u} (Fin 3) → R) (i : ULift.{u} (Fin 3)) :
    f (shiftVec t x i) = shiftVec (f t) (fun j => f (x j)) i := by
  unfold shiftVec
  split_ifs <;> simp

set_option maxHeartbeats 800000 in
lemma twist_not_conjugate : ¬ (twist k).IsConjugateToTranslation := by
  rintro ⟨φ, hφ, h⟩
  let P := Polynomial k
  let K := FractionRing P
  let A : P →+* K := algebraMap P K
  let F := Spec.map (CommRingCat.ofHom A)
  let b : Spec (CommRingCat.of P) ⟶ Base k := Spec.map (CommRingCat.ofHom (algebraMap k P))
  let xv : ULift.{u} (Fin 3) → P := fun i => if i.down = 0 then Polynomial.X else 0
  let yv : ULift.{u} (Fin 3) → P := fun i => if i.down = 0 then Polynomial.X else if i.down = 2 then -1 else 0
  let x : Spec (CommRingCat.of P) ⟶ A3 k := homOfVector b (fun i => writeTop P (xv i))
  let y : Spec (CommRingCat.of P) ⟶ A3 k := homOfVector b (fun i => writeTop P (yv i))
  let a : K := A Polynomial.X
  have ha : a ≠ 0 := by
    intro hh
    apply Polynomial.X_ne_zero (R := k)
    apply IsFractionRing.injective P K
    rw [map_zero]
    exact hh
  let t : K := -a⁻¹
  have hmul : A Polynomial.X * t = -1 := by
    change a * -a⁻¹ = -1
    rw [mul_neg, mul_inv_cancel₀ ha]
  let g : Spec (CommRingCat.of K) ⟶ Ga k :=
    homOfVector ((F ≫ x) ≫ A3 k ↘ Base k) (fun _ => writeTop K t)
  have hg : g ≫ Ga k ↘ Base k = (F ≫ x) ≫ A3 k ↘ Base k := homOfVector_over _ _
  let q : Spec (CommRingCat.of K) ⟶ GaTimesA3 k := pullback.lift g (F ≫ x) hg
  have hqL : q ≫ leftProj k = g := pullback.lift_fst _ _ _
  have hqR : q ≫ rightProj k = F ≫ x := pullback.lift_snd _ _ _
  have ht : readTop K (tcoord g) = t := by
    simp only [tcoord, g, homOfVector_appTop_coord, read_write]
  have hx (i) : readTop K (xcoord (F ≫ x) i) = A (xv i) := by
    simp only [F, read_xcomp, x, xcoord, homOfVector_appTop_coord, read_write]
  have hyc (i) : readTop K (xcoord (F ≫ y) i) = A (yv i) := by
    simp only [F, read_xcomp, y, xcoord, homOfVector_appTop_coord, read_write]
  have hy : q ≫ twistMap k = F ≫ y := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, twistMap, homOfVector_over, ← Category.assoc, hqR]
      simp only [Category.assoc, x, y, homOfVector_over]
    · intro i
      apply read_inj K
      change readTop K (xcoord (q ≫ twistMap k) i) = readTop K (xcoord (F ≫ y) i)
      rw [twist_coords, hqL, hqR, read_shift, ht, hyc]
      simp only [hx]
      rcases i with ⟨i⟩
      fin_cases i <;> simp [xv, yv, shiftVec, hmul]
      rw [pow_two, ← mul_assoc, hmul, neg_one_mul, add_neg_cancel]
  have hh := congrArg (readTop K) (conjugate_coord q φ hφ h)
  rw [hy, hqR, hqL, map_add, ht, Category.assoc, Category.assoc] at hh
  change readTop K (xcoord (Spec.map (CommRingCat.ofHom A) ≫ (y ≫ φ)) ⟨0⟩) =
    readTop K (xcoord (Spec.map (CommRingCat.ofHom A) ≫ (x ≫ φ)) ⟨0⟩) + t at hh
  rw [read_xcomp, read_xcomp] at hh
  let p : P := readTop P (xcoord (x ≫ φ) ⟨0⟩)
  let r : P := readTop P (xcoord (y ≫ φ) ⟨0⟩)
  change A r = A p + t at hh
  have hz : A (Polynomial.X * (p - r)) = A 1 := by
    rw [map_mul, map_sub, hh, map_one]
    have hd : A p - (A p + t) = -t := by ring
    rw [hd, mul_neg, hmul, neg_neg]
  have hp : (Polynomial.X : Polynomial k) * ((p : Polynomial k) - (r : Polynomial k)) = 1 :=
    IsFractionRing.injective P K hz
  have hzero := congrArg (fun f : Polynomial k => Polynomial.eval (0 : k) f) hp
  change Polynomial.eval (0 : k) (Polynomial.X * ((p : Polynomial k) - (r : Polynomial k))) =
    Polynomial.eval (0 : k) (1 : Polynomial k) at hzero
  rw [Polynomial.eval_mul, Polynomial.eval_X, zero_mul, Polynomial.eval_one] at hzero
  exact zero_ne_one hzero

end OMA.S_mo_464098

open OMA.S_mo_464098 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464098.main) := by
  intro h
  let k := AlgebraicClosure (ULift (ZMod 2))
  have : CharP k 2 := charP_of_injective_algebraMap (algebraMap (ULift (ZMod 2)) k).injective 2
  have hk : ringChar k ≠ 0 := by rw [ringChar.eq k 2]; decide
  exact twist_not_conjugate (h k hk (twist k) twist_free)
