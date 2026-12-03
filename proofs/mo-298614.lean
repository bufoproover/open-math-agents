import OMAStatements.S_mo_298614

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry MonObj Polynomial
universe u
namespace OMA.W

structure Tw (R : Type*) where
  x : R
  y : R
lemma tw_ext {R : Type*} {a b : Tw R} (hx : a.x = b.x) (hy : a.y = b.y) : a = b := by
  cases a; cases b; cases hx; cases hy; rfl

section
variable {R : Type*} [CommRing R] [Fact ((2 : R) = 0)]
lemma sq_add (a b : R) : (a+b)^2 = a^2+b^2 := by
  rw [add_sq, (Fact.out : (2 : R) = 0)]; ring
lemma add_self0 (a : R) : a + a = 0 := by
  rw [← two_mul, (Fact.out : (2 : R) = 0), zero_mul]
instance : CommGroup (Tw R) where
  mul a b := ⟨a.x+b.x,a.y+b.y+a.x*b.x+(a.x*b.x)^2⟩
  one := ⟨0,0⟩
  inv a := ⟨a.x,a.y+a.x*a.x+(a.x*a.x)^2⟩
  mul_assoc a b c := by
    apply tw_ext
    · exact add_assoc ..
    · change (a.y + b.y + a.x*b.x + (a.x*b.x)^2) + c.y + (a.x+b.x)*c.x + ((a.x+b.x)*c.x)^2 = _
      change _ = a.y + (b.y+c.y+b.x*c.x+(b.x*c.x)^2) + a.x*(b.x+c.x) + (a.x*(b.x+c.x))^2
      rw [add_mul, mul_add a.x b.x c.x, sq_add, sq_add]; ring
  one_mul a := by
    apply tw_ext
    · exact zero_add _
    · change 0+a.y+0*a.x+(0*a.x)^2 = a.y; simp
  mul_one a := by
    apply tw_ext
    · exact add_zero _
    · change a.y+0+a.x*0+(a.x*0)^2 = a.y; simp
  inv_mul_cancel a := by
    apply tw_ext
    · exact add_self0 _
    · change a.y+a.x*a.x+(a.x*a.x)^2+a.y+a.x*a.x+(a.x*a.x)^2 = 0
      rw [show a.y+a.x*a.x+(a.x*a.x)^2+a.y+a.x*a.x+(a.x*a.x)^2 =
        (a.y+a.x*a.x+(a.x*a.x)^2)+(a.y+a.x*a.x+(a.x*a.x)^2) by ring, add_self0]
  mul_comm a b := by
    apply tw_ext
    · exact add_comm ..
    · change a.y+b.y+a.x*b.x+(a.x*b.x)^2 = b.y+a.y+b.x*a.x+(b.x*a.x)^2; ring
@[simp] lemma mul_x (a b : Tw R) : (a*b).x = a.x+b.x := rfl
@[simp] lemma mul_y (a b : Tw R) : (a*b).y = a.y+b.y+a.x*b.x+(a.x*b.x)^2 := rfl
@[simp] lemma one_x : (1 : Tw R).x = 0 := rfl
@[simp] lemma one_y : (1 : Tw R).y = 0 := rfl
lemma double (a : Tw R) : a*a = ⟨0,a.x^2+a.x^4⟩ := by
  apply tw_ext
  · exact add_self0 _
  · simp only [mul_y, add_self0, zero_add]; ring
end

section
variable (K : Type u) [Field K] [CharP K 2]
noncomputable abbrev S := Spec (CommRingCat.of K)
noncomputable abbrev X := Over.mk (AffineSpace (ULift.{u} (Fin 2)) (S K) ↘ S K)
noncomputable abbrev R (T : Over (S K)) := Γ(T.left, ⊤)
noncomputable def base (T : Over (S K)) : K →+* R K T :=
  (T.hom.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
instance (T : Over (S K)) : Fact ((2 : R K T) = 0) := ⟨by
  have h : (2 : K) = 0 := CharP.cast_eq_zero K 2
  rw [← map_ofNat (base K T) 2, h, map_zero]⟩
lemma base_nat {T U : Over (S K)} (f : T ⟶ U) (c : K) : f.left.appTop (base K U c) = base K T c := by
  change f.left.appTop (U.hom.appTop _) = T.hom.appTop _
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Over.w]
noncomputable abbrev pts : (Over (S K))ᵒᵖ ⥤ CommGrpCat.{u} where
  obj T := CommGrpCat.of (Tw (R K T.unop))
  map {T U} f := CommGrpCat.ofHom {
    toFun := fun p => ⟨f.unop.left.appTop p.x, f.unop.left.appTop p.y⟩
    map_one' := by apply tw_ext <;> exact map_zero _
    map_mul' := by intro a b; apply tw_ext
                   · exact map_add _ _ _
                   · change f.unop.left.appTop (a.y+b.y+a.x*b.x+(a.x*b.x)^2) = _
                     simp only [map_add, map_mul, map_pow]; rfl }
  map_id T := by
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    apply tw_ext <;> change (𝟙 T.unop.left : T.unop.left ⟶ T.unop.left).appTop _ = _ <;> simp
  map_comp f g := by
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    apply tw_ext <;> change (g.unop.left ≫ f.unop.left).appTop _ = _ <;>
      rw [Scheme.Hom.comp_appTop] <;> rfl
noncomputable def equiv (T : Over (S K)) : (T ⟶ X K) ≃ Tw (R K T) where
  toFun f := ⟨f.left.appTop (AffineSpace.coord (S K) (ULift.up 0)),
             f.left.appTop (AffineSpace.coord (S K) (ULift.up 1))⟩
  invFun p := Over.homMk (AffineSpace.homOfVector T.hom
    (fun i : ULift.{u} (Fin 2) => if i.down = 0 then p.x else p.y)) (by simp)
  left_inv f := by
    apply Over.OverMorphism.ext
    apply AffineSpace.hom_ext
    · exact (AffineSpace.homOfVector_over ..).trans (Over.w f).symm
    · intro i
      change (AffineSpace.homOfVector T.hom _).appTop _ = _
      rw [AffineSpace.homOfVector_appTop_coord]
      obtain ⟨i⟩ := i
      fin_cases i <;> rfl
  right_inv p := by apply tw_ext <;> change (AffineSpace.homOfVector _ _).appTop _ = _ <;>
                      rw [AffineSpace.homOfVector_appTop_coord] <;> rfl
noncomputable def repr : (pts K ⋙ forget CommGrpCat).RepresentableBy (X K) where
  homEquiv := equiv K _
  homEquiv_comp {Y Z} f g := by
    apply tw_ext <;> change (f.left ≫ g.left).appTop _ = _ <;>
      rw [Scheme.Hom.comp_appTop] <;> rfl
noncomputable def group : CommGrp (Over (S K)) :=
  letI := CommGrpObj.ofRepresentableBy (X K) (pts K) (repr K)
  ⟨X K⟩
lemma geom : Smooth (X K).hom ∧ LocallyOfFiniteType (X K).hom ∧ QuasiCompact (X K).hom ∧ ConnectedSpace ↥(X K).left := by
  have h : Smooth (AffineSpace (ULift.{u} (Fin 2)) (S K) ↘ S K) := by
    have heq := HasRingHomProperty.eq_affineLocally (P := @Smooth.{u}) (Q := @RingHom.Smooth)
    have : MorphismProperty.RespectsIso (@Smooth.{u}) := heq.symm ▸ affineLocally_respectsIso _ RingHom.Smooth.respectsIso
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := @Smooth) (AffineSpace.SpecIso (ULift.{u} (Fin 2)) (CommRingCat.of K)).inv, AffineSpace.SpecIso_inv_over, HasRingHomProperty.Spec_iff (P := @Smooth)]
    apply RingHom.smooth_algebraMap.mpr
    exact ⟨inferInstanceAs (Algebra.FormallySmooth K (MvPolynomial (ULift.{u} (Fin 2)) K)), inferInstanceAs (Algebra.FinitePresentation K (MvPolynomial (ULift.{u} (Fin 2)) K))⟩
  exact ⟨h, inferInstanceAs (LocallyOfFiniteType (AffineSpace (ULift.{u} (Fin 2)) (S K) ↘ S K)), inferInstanceAs (QuasiCompact (AffineSpace (ULift.{u} (Fin 2)) (S K) ↘ S K)), inferInstanceAs (ConnectedSpace (AffineSpace (ULift.{u} (Fin 2)) (S K)))⟩
noncomputable abbrev GG := (group K).toGrp
noncomputable abbrev E := OMA.S_mo_298614.EndRing (group K)
noncomputable def get (e : E K) : GG K ⟶ GG K := (e.app (op (GG K))).hom (𝟙 (GG K))
noncomputable def encode (m : GG K ⟶ GG K) : E K :=
  Functor.whiskerRight (yonedaCommGrpGrp.map (InducedCategory.homMk m : group K ⟶ group K)) commGroupAddCommGroupEquivalence.functor
lemma get_encode (m : GG K ⟶ GG K) : get K (encode K m) = m := by
  change 𝟙 _ ≫ m = m; simp
lemma get_app (e : E K) {H : Grp (Over (S K))} (m : H ⟶ GG K) : (e.app (op H)).hom m = m ≫ get K e := by
  have h := e.naturality m.op
  have h' := congrArg (fun f => f.hom (𝟙 (GG K))) h
  change (e.app (op H)).hom (m ≫ 𝟙 (GG K)) = m ≫ get K e at h'
  simpa using h'
lemma get_mul (e d : E K) : get K (e*d) = get K d ≫ get K e := get_app K e (get K d)
noncomputable def repIso : yonedaGrpObj (GG K).X ≅ pts K ⋙ forget₂ CommGrpCat GrpCat :=
  yonedaGrpObjIsoOfRepresentableBy (X K) (pts K ⋙ forget₂ CommGrpCat GrpCat) (repr K)
noncomputable def act (e : E K) (T : Over (S K)) : Tw (R K T) →* Tw (R K T) :=
  ((repIso K).hom.app (op T)).hom.comp
    (((yonedaGrp.map (get K e)).app (op T)).hom.comp ((repIso K).inv.app (op T)).hom)
lemma act_def (e : E K) (T : Over (S K)) (p : Tw (R K T)) :
    act K e T p = equiv K T ((equiv K T).symm p ≫ (get K e).hom.hom) := rfl
lemma act_mul (e d : E K) (T : Over (S K)) (p : Tw (R K T)) :
    act K (e*d) T p = act K e T (act K d T p) := by
  rw [act_def, act_def, act_def, Equiv.symm_apply_apply, get_mul, Grp.comp_hom_hom]
  exact congrArg (equiv K T) (Category.assoc ..).symm
lemma equiv_mul (T : Over (S K)) (f g : T ⟶ (GG K).X) :
    equiv K T (f*g) = equiv K T f * equiv K T g := ((repIso K).hom.app (op T)).hom.map_mul f g
lemma equiv_one (T : Over (S K)) : equiv K T (1 : T ⟶ (GG K).X) = 1 := ((repIso K).hom.app (op T)).hom.map_one
lemma act_add (e d : E K) (T : Over (S K)) (p : Tw (R K T)) :
    act K (e+d) T p = act K e T p * act K d T p := by
  let f : T ⟶ (GG K).X := (equiv K T).symm p
  let g : (GG K).X ⟶ (GG K).X := (get K e).hom.hom
  let k : (GG K).X ⟶ (GG K).X := (get K d).hom.hom
  have hh : f ≫ (g * k) = (f ≫ g) * (f ≫ k) := MonObj.comp_mul f g k
  exact (congrArg (fun q : T ⟶ (GG K).X => equiv K T q) hh).trans (equiv_mul K T _ _)
lemma act_zero (T : Over (S K)) (p : Tw (R K T)) : act K 0 T p = 1 := by
  let f : T ⟶ (GG K).X := (equiv K T).symm p
  have hh : f ≫ (1 : (GG K).X ⟶ (GG K).X) = 1 := MonObj.comp_one f
  exact (congrArg (fun q : T ⟶ (GG K).X => equiv K T q) hh).trans (equiv_one K T)
lemma act_nat (e : E K) {T U : Over (S K)} (f : T ⟶ U) (p : Tw (R K U)) :
    (pts K).map f.op (act K e U p) = act K e T ((pts K).map f.op p) := by
  have hn (g : U ⟶ X K) : (pts K).map f.op (equiv K U g) = equiv K T (f ≫ g) := ((repr K).homEquiv_comp f g).symm
  have he : (pts K).map f.op p = equiv K T (f ≫ (equiv K U).symm p) := by rw [← hn, Equiv.apply_symm_apply]
  rw [act_def, hn, he, act_def, Equiv.symm_apply_apply]
  exact congrArg (equiv K T) (Category.assoc ..).symm
noncomputable def fromNat (α : pts K ⟶ pts K) : E K :=
  encode K (yonedaGrpFullyFaithful.preimage (X := GG K) (Y := GG K) ((repIso K).hom ≫
    Functor.whiskerRight α (forget₂ CommGrpCat GrpCat) ≫ (repIso K).inv))
lemma act_fromNat (α : pts K ⟶ pts K) (T : Over (S K)) (p : Tw (R K T)) : act K (fromNat K α) T p = α.app (op T) p := by
  unfold act fromNat
  rw [get_encode, Functor.FullyFaithful.map_preimage]
  change equiv K T ((equiv K T).symm (α.app (op T) (equiv K T ((equiv K T).symm p)))) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
noncomputable def j (c : K) : E K := fromNat K {
  app T := CommGrpCat.ofHom {
    toFun := fun p => ⟨0,base K T.unop c * p.x⟩
    map_one' := by apply tw_ext <;> simp
    map_mul' := by intro a b; apply tw_ext <;> simp [mul_add] }
  naturality T U f := by
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    apply tw_ext
    · change (0 : R K U.unop) = f.unop.left.appTop 0
      exact (map_zero (f.unop.left.appTop).hom).symm
    · change base K U.unop c * f.unop.left.appTop p.x = f.unop.left.appTop (base K T.unop c * p.x)
      rw [map_mul, base_nat] }
lemma act_j (c : K) (T : Over (S K)) (p : Tw (R K T)) : act K (j K c) T p = ⟨0,base K T c * p.x⟩ := by
  unfold j; rw [act_fromNat]; rfl
noncomputable abbrev aff (A : Type u) [CommRing A] [Algebra K A] : Over (S K) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K A)))
noncomputable def global (A : Type u) [CommRing A] [Algebra K A] : R K (aff K A) ≃+* A :=
  (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv
lemma global_base {A : Type u} [CommRing A] [Algebra K A] (c : K) :
    global K A (base K (aff K A) c) = algebraMap K A c := by
  change (Scheme.ΓSpecIso (CommRingCat.of A)).hom ((Spec.map (CommRingCat.ofHom (algebraMap K A))).appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c)) = _
  rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]; simp
noncomputable def pull {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) : aff K B ⟶ aff K A :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) = Spec.map (CommRingCat.ofHom (algebraMap K B))
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact f.commutes c)
lemma global_pull {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (v : R K (aff K A)) :
    global K B ((pull K f).left.appTop v) = f (global K A v) := by
  change (Scheme.ΓSpecIso (CommRingCat.of B)).hom ((Spec.map (CommRingCat.ofHom f.toRingHom)).appTop v) = _
  rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]; rfl
section
variable (A : Type u) [CommRing A] [Algebra K A] [Fact ((2 : A) = 0)]
noncomputable def coords : Tw (R K (aff K A)) ≃* Tw A where
  toFun p := ⟨global K A p.x, global K A p.y⟩
  invFun p := ⟨(global K A).symm p.x, (global K A).symm p.y⟩
  left_inv p := by apply tw_ext <;> exact RingEquiv.symm_apply_apply _ _
  right_inv p := by apply tw_ext <;> exact RingEquiv.apply_symm_apply _ _
  map_mul' a b := by apply tw_ext <;> simp only [mul_x,mul_y] <;> simp [map_add,map_mul,map_pow]
noncomputable def calcAct (e : E K) : Tw A →* Tw A :=
  (coords K A).toMonoidHom.comp ((act K e (aff K A)).comp (coords K A).symm.toMonoidHom)
lemma calc_mul (e d : E K) (p : Tw A) : calcAct K A (e*d) p = calcAct K A e (calcAct K A d p) := by
  simp only [calcAct, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, act_mul]
lemma calc_add (e d : E K) (p : Tw A) : calcAct K A (e+d) p = calcAct K A e p * calcAct K A d p := by
  simp only [calcAct, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, act_add, map_mul]
lemma calc_zero (p : Tw A) : calcAct K A 0 p = 1 := by
  simp only [calcAct, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, act_zero, map_one]
lemma calc_j (c : K) (p : Tw A) : calcAct K A (j K c) p = ⟨0,algebraMap K A c * p.x⟩ := by
  simp only [calcAct, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, act_j]
  apply tw_ext
  · exact map_zero _
  · change global K A (base K (aff K A) c * (global K A).symm p.x) = _
    rw [map_mul, global_base, RingEquiv.apply_symm_apply]
lemma calc_nat {B : Type u} [CommRing B] [Algebra K B] [Fact ((2 : B) = 0)]
    (e : E K) (f : A →ₐ[K] B) (p : Tw A) :
    (⟨f (calcAct K A e p).x, f (calcAct K A e p).y⟩ : Tw B) = calcAct K B e ⟨f p.x,f p.y⟩ := by
  have hn (q : Tw (R K (aff K A))) :
      coords K B ((pts K).map (pull K f).op q) = ⟨f ((coords K A q).x), f ((coords K A q).y)⟩ := by
    apply tw_ext <;> exact global_pull K f _
  have hq : (pts K).map (pull K f).op ((coords K A).symm p) = (coords K B).symm ⟨f p.x,f p.y⟩ := by
    apply (coords K B).injective
    rw [hn, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  simpa only [hn, hq, calcAct, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] using
    congrArg (coords K B) (act_nat K e (pull K f) ((coords K A).symm p))
lemma calc_double (e : E K) (p : Tw A) :
    calcAct K A e ⟨0,p.x^2+p.x^4⟩ = ⟨0,(calcAct K A e p).x^2+(calcAct K A e p).x^4⟩ := by
  simpa only [double] using (calcAct K A e).map_mul p p
end
end

open Polynomial
section
variable (K : Type u) [Field K] [CharP K 2]
instance {A : Type*} [CommRing A] [CharP A 2] : Fact ((2 : A) = 0) := ⟨CharP.cast_eq_zero A 2⟩
noncomputable def B (e : E K) : K[X] := (calcAct K K[X] e ⟨0,Polynomial.X⟩).y
lemma axis_comp (e : E K) (v : K[X]) :
    calcAct K K[X] e ⟨0,v⟩ =
      ⟨(calcAct K K[X] e ⟨0,Polynomial.X⟩).x.comp v,(B K e).comp v⟩ := by
  simpa only [map_zero, aeval_X, comp_eq_aeval, B] using
    (calc_nat K K[X] e (aeval v) ⟨0,Polynomial.X⟩).symm
lemma axis_x (e : E K) : (calcAct K K[X] e ⟨0,Polynomial.X⟩).x = 0 := by
  have h := calc_double K K[X] e ⟨Polynomial.X,0⟩
  change calcAct K K[X] e ⟨0,Polynomial.X^2+Polynomial.X^4⟩ = _ at h
  rw [axis_comp] at h
  have h' : (calcAct K K[X] e ⟨0,Polynomial.X⟩).x.comp (Polynomial.X^2+Polynomial.X^4) = 0 := congrArg Tw.x h
  rcases Polynomial.comp_eq_zero_iff.mp h' with h' | ⟨_, h'⟩
  · exact h'
  · have hh : ((Polynomial.X : K[X])^2 + Polynomial.X^4).natDegree = 4 := by
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt] <;> simp
    rw [h', natDegree_C] at hh
    omega
lemma axis (e : E K) (v : K[X]) : calcAct K K[X] e ⟨0,v⟩ = ⟨0,(B K e).comp v⟩ := by
  rw [axis_comp, axis_x, zero_comp]
lemma Badd (e : E K) (v w : K[X]) : (B K e).comp (v+w) = (B K e).comp v + (B K e).comp w := by
  have h := (calcAct K K[X] e).map_mul ⟨0,v⟩ ⟨0,w⟩
  have h' : (Tw.mk 0 v * Tw.mk 0 w : Tw K[X]) = ⟨0,v+w⟩ := by apply tw_ext <;> simp
  rw [h', axis, axis, axis] at h
  simpa using congrArg Tw.y h
lemma Bdouble (e : E K) :
    (B K e).comp (Polynomial.X^2+Polynomial.X^4) =
      (calcAct K K[X] e ⟨Polynomial.X,0⟩).x^2 + (calcAct K K[X] e ⟨Polynomial.X,0⟩).x^4 := by
  have h := calc_double K K[X] e ⟨Polynomial.X,0⟩
  change calcAct K K[X] e ⟨0,Polynomial.X^2+Polynomial.X^4⟩ = _ at h
  rw [axis] at h
  exact congrArg Tw.y h
lemma right_binary (e : E K) : (calcAct K K e ⟨1,0⟩).x = 0 ∨ (calcAct K K e ⟨1,0⟩).x = 1 := by
  let a := (calcAct K K e ⟨1,0⟩).x
  have h := calc_double K K e ⟨1,0⟩
  change calcAct K K e ⟨0,(1:K)^2+1^4⟩ = ⟨0,a^2+a^4⟩ at h
  rw [one_pow, one_pow, add_self0] at h
  change calcAct K K e 1 = _ at h
  rw [map_one] at h
  have h' : a^2+a^4 = 0 := (congrArg Tw.y h).symm
  have hh : a^2*(a+1)^2 = 0 := by
    rw [show a^2*(a+1)^2 = a^2+a^4 by rw [sq_add]; ring, h']
  have z (x : K) (hx : x^2 = 0) : x = 0 := by
    by_contra hn
    exact pow_ne_zero _ hn hx
  rcases mul_eq_zero.mp hh with hz | ho
  · exact Or.inl (z a hz)
  · exact Or.inr (add_right_cancel ((z (a+1) ho).trans (add_self0 (1:K)).symm))

variable [IsAlgClosed K]
noncomputable def ff : K ≃+* K := frobeniusEquiv K 2
noncomputable def root : ℕ → K ≃+* K
  | 0 => RingEquiv.refl _
  | i+1 => (root i).trans (ff K).symm
lemma rr (i : ℕ) (a : K) : root K (i+1) a = (ff K).symm (root K i a) := rfl
lemma ff_sq (a : K) : (ff K).symm (a^2) = a := (ff K).symm_apply_apply a
lemma root_pow (i : ℕ) (a : K) : root K i (a ^ (2 ^ i)) = a := by
  induction i with
  | zero => simp [root]
  | succ i ih => rw [rr, Nat.pow_succ, pow_mul, map_pow, ih, ff_sq]
noncomputable def weight (n : ℕ) : K →+ K := by
  classical
  exact if h : ∃ i : ℕ, n = 2^i then (root K h.choose).toAddMonoidHom else 0
lemma weight_pow (i : ℕ) : weight K (2^i) = (root K i).toAddMonoidHom := by
  classical
  let h : ∃ j : ℕ, 2^i = 2^j := ⟨i,rfl⟩
  rw [weight, dif_pos h]
  congr 2
  exact (Nat.pow_right_injective (by decide : 1 < 2)) h.choose_spec.symm
lemma power_double (n : ℕ) : (∃ i : ℕ, 2*n = 2^i) ↔ ∃ i : ℕ, n = 2^i := by
  constructor
  · rintro ⟨i,hi⟩
    cases i with
    | zero => simp at hi
    | succ i => rw [pow_succ'] at hi; exact ⟨i, by omega⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i+1, (pow_succ' _ _).symm⟩
noncomputable def L : K[X] →+ K :=
  (Finsupp.liftAddHom (weight K)).comp {
    toFun := fun p => p.toFinsupp.coeff
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
@[simp] lemma Lmon (n : ℕ) (a : K) : L K (monomial n a) = weight K n a := by
  change Finsupp.liftAddHom (weight K) (Finsupp.single n a) = _
  rw [Finsupp.liftAddHom_apply, Finsupp.sum_single_index]; simp
lemma LCX (c : K) : L K (C c * Polynomial.X) = c := by
  rw [C_mul_X_eq_monomial, Lmon, show (1:ℕ) = 2^0 by rfl, weight_pow]
  rfl
lemma weight_double (n : ℕ) (a : K) : weight K (2*n) a = (ff K).symm (weight K n a) := by
  classical
  by_cases h : ∃ i : ℕ, n = 2^i
  · obtain ⟨i,rfl⟩ := h
    rw [← pow_succ', weight_pow, weight_pow]
    exact rr K i a
  · rw [weight, dif_neg (mt (power_double n).mp h), weight, dif_neg h]
    simp
lemma Lcomp (p : K[X]) : L K (p.comp (Polynomial.X^2)) = (ff K).symm (L K p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp,hq]
  | monomial n a =>
    rw [show (monomial n a).comp ((Polynomial.X : K[X])^2) = monomial (2*n) a by
      simp only [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, pow_mul]]
    simpa using weight_double K n a
lemma Lsq (p : K[X]) : L K (p^2) = L K p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_pow_char, hp,hq]
  | monomial n a =>
    rw [pow_two, monomial_mul_monomial, ← pow_two, ← two_mul, Lmon, Lmon, weight_double]
    classical
    by_cases h : ∃ i : ℕ, n = 2^i
    · obtain ⟨i,rfl⟩ := h
      rw [weight_pow]
      change (ff K).symm (root K i (a^2)) = root K i a
      rw [map_pow, ff_sq]
    · simp [weight, h]
lemma Lscale (p : K[X]) (c : K) : L K (p.comp (C c * Polynomial.X)) = c * L K p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp,hq, mul_add]
  | monomial n a =>
    rw [show (monomial n a).comp (C c * Polynomial.X) = monomial n (a * c^n) by
      simp only [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, map_pow, map_mul, mul_assoc]]
    rw [Lmon, Lmon]
    classical
    by_cases h : ∃ i : ℕ, n = 2^i
    · obtain ⟨i,rfl⟩ := h
      rw [weight_pow]
      change root K i (a * c ^ (2 ^ i)) = _
      rw [map_mul, root_pow, mul_comm]; rfl
    · simp [weight, h]
lemma left_binary (e : E K) : L K (B K e) = 0 ∨ L K (B K e) = 1 := by
  have h := congrArg (L K) (Bdouble K e)
  have L4 (p : K[X]) : L K (p^4) = L K p := by rw [show p^4 = (p^2)^2 by ring, Lsq, Lsq]
  have C4 (p : K[X]) : L K (p.comp (Polynomial.X^4)) = (ff K).symm ((ff K).symm (L K p)) := by
    have hx : (Polynomial.X : K[X])^4 = (Polynomial.X^2).comp (Polynomial.X^2) := by simp [pow_comp, ← pow_mul]
    rw [hx, ← comp_assoc, Lcomp, Lcomp]
  simp only [Badd, map_add, Lcomp, C4, Lsq, L4, add_self0] at h
  have h' := congrArg (ff K) (congrArg (ff K) h)
  simp only [map_add, map_zero, RingEquiv.apply_symm_apply] at h'
  change (L K (B K e))^2 + L K (B K e) = 0 at h'
  have hh : L K (B K e) * (L K (B K e)+1) = 0 := by simpa [mul_add, pow_two] using h'
  rcases mul_eq_zero.mp hh with hz | ho
  · exact Or.inl hz
  · exact Or.inr (add_right_cancel (ho.trans (add_self0 (1:K)).symm))
end

lemma noethAux {A K : Type*} [Ring A] (h : IsNoetherianRing A) (j : K → A)
    (P : Finset K → A → Prop) (hz : ∀ s, P s 0)
    (ha : ∀ s a b, P s a → P s b → P s (a+b))
    (hm : ∀ s c, c ∈ s → ∀ r, P s (r*j c))
    (hf : ∀ s, ∃ c, ¬ P s (j c)) : False := by
  classical
  let I := Submodule.span A (Set.range j)
  obtain ⟨t, ht⟩ := h.noetherian I
  have ht' : (↑t : Set A) ⊆ I := by rw [← ht]; exact Submodule.subset_span
  obtain ⟨v, hv, hv'⟩ := Submodule.subset_span_finite_of_subset_span ht'
  have cs : ∀ x : v, ∃ c, j c = x := fun x => hv x.property
  choose c hc using cs
  let s : Finset K := v.attach.image c
  obtain ⟨d, hd⟩ := hf s
  apply hd
  have hmem : j d ∈ Submodule.span A (v : Set A) :=
    (show I ≤ _ from ht ▸ Submodule.span_le.mpr hv') (Submodule.subset_span ⟨d,rfl⟩)
  have H (x : A) (hx : x ∈ Submodule.span A (v : Set A)) : ∀ r : A, P s (r * x) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro r
      have hcx : j (c ⟨x,hx⟩) = x := hc _
      rw [← hcx]
      exact hm s _ (Finset.mem_image.mpr ⟨⟨x,hx⟩, Finset.mem_attach _ _, rfl⟩) r
    | zero => simp [hz]
    | add x y hx hy px py => exact fun r => by rw [mul_add]; exact ha s _ _ (px r) (py r)
    | smul r x hx px => exact fun a => by change P s (a * (r*x)); rw [← mul_assoc]; exact px _
  simpa using H (j d) hmem 1

section
variable (K : Type u) [Field K] [CharP K 2] [IsAlgClosed K]
noncomputable instance : Algebra (ZMod 2) K := (ZMod.castHom (dvd_refl 2) K).toAlgebra
noncomputable abbrev V (s : Finset K) : Submodule (ZMod 2) K := Submodule.span (ZMod 2) (↑s : Set K)
lemma finiteSpan (s : Finset K) : ∃ c, c ∉ V K s := by
  have : Finite (V K s) := Module.finite_of_finite (ZMod 2)
  exact Set.Finite.exists_notMem (Set.toFinite _)

def good {A : Type*} [CommRing A] (s : Finset K) (l : A →+ K) (p : Tw A) : Prop :=
  p.x = 0 ∧ l p.y ∈ V K s
lemma good_one {A : Type*} [CommRing A] [Fact ((2 : A) = 0)] (s : Finset K) (l : A →+ K) :
    good K s l 1 := ⟨rfl, by rw [one_y, map_zero]; exact (V K s).zero_mem⟩
lemma good_mul {A : Type*} [CommRing A] [Fact ((2 : A) = 0)] (s : Finset K) (l : A →+ K)
    (p q : Tw A) (hp : good K s l p) (hq : good K s l q) : good K s l (p*q) := by
  obtain ⟨hp,hp'⟩ := hp
  obtain ⟨hq,hq'⟩ := hq
  exact ⟨by simp [hp,hq], by simpa [hp,hq] using (V K s).add_mem hp' hq'⟩
set_option maxHeartbeats 1000000 in
lemma notLeft (h : IsNoetherianRing (E K)) : False := by
  let t : Tw K[X] := ⟨Polynomial.X,0⟩
  apply noethAux h (j K) (fun s e => good K s (L K) (calcAct K K[X] e t))
  · intro s; rw [calc_zero]; exact good_one K s _
  · intro s a b ha hb
    rw [calc_add]
    exact good_mul K s _ _ _ ha hb
  · intro s c hc r
    rw [calc_mul, calc_j]
    change good K s (L K) (calcAct K K[X] r ⟨0,C c * Polynomial.X⟩)
    rw [axis]
    refine ⟨rfl, ?_⟩
    change L K ((B K r).comp (C c * Polynomial.X)) ∈ V K s
    rw [Lscale]
    rcases left_binary K r with hz | ho
    · simp [hz]
    · simpa [ho] using (Submodule.subset_span hc : c ∈ V K s)
  · intro s
    obtain ⟨c,hc⟩ := finiteSpan K s
    refine ⟨c, fun hh => hc ?_⟩
    have hv := hh.2
    change L K (calcAct K K[X] (j K c) t).y ∈ V K s at hv
    rw [calc_j] at hv
    change L K (C c * Polynomial.X) ∈ V K s at hv
    rwa [LCX] at hv
set_option maxHeartbeats 1000000 in
lemma notRight (h : IsNoetherianRing (E K)ᵐᵒᵖ) : False := by
  let t : Tw K := ⟨1,0⟩
  apply noethAux h (fun c => MulOpposite.op (j K c))
    (fun s e => good K s (AddMonoidHom.id K) (calcAct K K (MulOpposite.unop e) t))
  · intro s; rw [MulOpposite.unop_zero, calc_zero]; exact good_one K s _
  · intro s a b ha hb
    rw [MulOpposite.unop_add, calc_add]
    exact good_mul K s _ _ _ ha hb
  · intro s c hc r
    change good K s (AddMonoidHom.id K) (calcAct K K (j K c * MulOpposite.unop r) t)
    rw [calc_mul, calc_j]
    refine ⟨rfl, ?_⟩
    change c * (calcAct K K (MulOpposite.unop r) t).x ∈ V K s
    rcases right_binary K (MulOpposite.unop r) with hz | ho
    · change (calcAct K K (MulOpposite.unop r) t).x = 0 at hz
      simp [hz]
    · change (calcAct K K (MulOpposite.unop r) t).x = 1 at ho
      simpa [ho] using (Submodule.subset_span hc : c ∈ V K s)
  · intro s
    obtain ⟨c,hc⟩ := finiteSpan K s
    refine ⟨c, fun hh => hc ?_⟩
    have hv := hh.2
    change (calcAct K K (j K c) t).y ∈ V K s at hv
    rw [calc_j] at hv
    change c * (1 : K) ∈ V K s at hv
    rwa [mul_one] at hv
lemma refuteField (h : ∀ G : OMA.S_mo_298614.CommGroupScheme K,
    Smooth G.toGrp.X.hom → LocallyOfFiniteType G.toGrp.X.hom → QuasiCompact G.toGrp.X.hom →
    ConnectedSpace ↥G.toGrp.X.left → IsNoetherianRing (OMA.S_mo_298614.EndRing G) ∨
      IsNoetherianRing (OMA.S_mo_298614.EndRing G)ᵐᵒᵖ) : False := by
  obtain ⟨hs,hf,hq,hc⟩ := geom K
  rcases h (group K) hs hf hq hc with hl | hr
  · exact notLeft K hl
  · exact notRight K hr
end
instance : CharP (AlgebraicClosure (ULift.{u} (ZMod 2))) 2 :=
  charP_of_injective_ringHom (algebraMap (ULift.{u} (ZMod 2)) (AlgebraicClosure (ULift.{u} (ZMod 2)))).injective 2
end OMA.W

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298614.main) := by
  intro h
  have hh := @h (AlgebraicClosure (ULift (ZMod 2))) _ _
  exact OMA.W.refuteField _ hh
