import OMAStatements.S_mo_379144

open CategoryTheory Category Limits Preadditive MonoidalCategory GradedObject.Monoidal
open scoped MonoidalCategory TensorProduct
universe u w
namespace OMA
abbrev VS (k : Type u) [Field k] := ModuleCat.{u} k
abbrev GV (k : Type u) [Field k] := GradedObject ℤ (VS k)
variable {k : Type u} [Field k]

lemma v_split (A B : VS k) (p : A ⟶ B) [Epi p] : ∃ s : B ⟶ A, s ≫ p = 𝟙 B := by
  let : Module.Projective k B := Module.Projective.of_basis (Module.Basis.ofVectorSpace k B)
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective p.hom
    (LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp inferInstance))
  exact ⟨ModuleCat.ofHom s, ModuleCat.hom_ext hs⟩

set_option maxHeartbeats 1000000 in
lemma lifted [HasDerivedCategory.{w} (VS k)] (X : DerivedCategory (VS k)) (a : ℤ → ℤ) :
    ∃ f : X ⟶ X, ∀ n : ℤ, (DerivedCategory.homologyFunctor (VS k) n).map f = a n • 𝟙 _ := by
  let Q : CochainComplex (VS k) ℤ ⥤ DerivedCategory (VS k) := DerivedCategory.Q
  let K := Q.objPreimage X
  let e : Q.obj K ≅ X := Q.objObjPreimageIso X
  have h₁ (n : ℤ) : ∃ r : K.X n ⟶ K.cycles n, K.iCycles n ≫ r = 𝟙 _ := by
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (K.iCycles n).hom
      (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective _).mp inferInstance))
    exact ⟨ModuleCat.ofHom r, ModuleCat.hom_ext hr⟩
  choose r hr using h₁
  choose s hs using fun n => v_split _ _ (K.homologyπ n)
  let F : K ⟶ K :=
    { f := fun n => a n • (r n ≫ K.homologyπ n ≫ s n ≫ K.iCycles n)
      comm' := by
        intro i j hij
        rw [comp_zsmul, zsmul_comp]
        have z : K.d i j ≫ r j ≫ K.homologyπ j ≫ s j ≫ K.iCycles j = 0 := by
          rw [← K.toCycles_i i j, assoc, ← assoc (K.iCycles j), hr j, id_comp,
            K.toCycles_comp_homologyπ_assoc, zero_comp]
        simp [z] }
  have hF (n : ℤ) : HomologicalComplex.homologyMap F n = a n • 𝟙 _ := by
    apply (cancel_epi (K.homologyπ n)).mp
    rw [HomologicalComplex.homologyπ_naturality]
    have he : HomologicalComplex.cyclesMap F n = a n • (K.homologyπ n ≫ s n) := by
      apply (cancel_mono (K.iCycles n)).mp
      rw [HomologicalComplex.cyclesMap_i, zsmul_comp]
      change K.iCycles n ≫ (a n • (r n ≫ K.homologyπ n ≫ s n ≫ K.iCycles n)) = _
      rw [comp_zsmul, ← assoc (K.iCycles n), hr n, id_comp, assoc]
    rw [he, zsmul_comp, comp_zsmul]
    simp [assoc, hs n]
  refine ⟨e.inv ≫ Q.map F ≫ e.hom, fun n => ?_⟩
  let H := DerivedCategory.homologyFunctor (VS k) n
  let t : H.obj (Q.obj K) ≅ K.homology n := (DerivedCategory.homologyFunctorFactors (VS k) n).app K
  have hQ : H.map (Q.map F) = a n • 𝟙 (H.obj (Q.obj K)) := by
    apply (cancel_mono t.hom).mp
    calc
      _ = t.hom ≫ HomologicalComplex.homologyMap F n :=
        DerivedCategory.homologyFunctorFactors_hom_naturality (C := VS k) F n
      _ = _ := by simp only [hF n, comp_zsmul, zsmul_comp, comp_id, id_comp]
  change H.map _ = _
  rw [Functor.map_comp, Functor.map_comp, hQ]
  simp only [zsmul_comp, comp_zsmul, id_comp, ← Functor.map_comp, e.inv_hom_id]
  rw [H.map_id]

abbrev sg (i j : ℤ) : ℤ := ((i*j).negOnePow : ℤ)
lemma sg_mul (i j : ℤ) : sg i j * sg j i = 1 := by
  unfold sg
  rw [mul_comm j i, ← Units.val_mul, ← Int.negOnePow_add, ← two_mul]
  simp
lemma sg_add (i j l : ℤ) : sg i (j+l) = sg i j * sg i l := by
  unfold sg
  rw [mul_add, Int.negOnePow_add, Units.val_mul]
lemma sg_add' (i j l : ℤ) : sg (i+j) l = sg j l * sg i l := by
  unfold sg
  rw [add_mul, Int.negOnePow_add, Units.val_mul, mul_comm]
lemma int_sign (m : ℤ) : (m.negOnePow : ℤ) = (-1 : ℤ)^m.natAbs := by
  simpa only [Int.cast_id] using Int.coe_negOnePow ℤ m
lemma sg_diag (i : ℤ) : sg i (-i) = (-1 : ℤ)^i.natAbs := by
  unfold sg
  rw [mul_neg, Int.negOnePow_neg, Int.negOnePow_mul_self, int_sign]

noncomputable def bh (A B : GV k) : A ⊗ B ⟶ B ⊗ A := fun n =>
  tensorObjDesc (fun i j h => sg i j • ((β_ (A i) (B j)).hom ≫
    ιTensorObj B A j i n ((add_comm j i).trans h)))
lemma bh_ι (A B : GV k) (i j n : ℤ) (h : i+j=n) :
    ιTensorObj A B i j n h ≫ bh A B n = sg i j • ((β_ (A i) (B j)).hom ≫
    ιTensorObj B A j i n ((add_comm j i).trans h)) := by apply ι_tensorObjDesc
lemma vs_zsmul {A B : VS k} (a : ℤ) (f : A ⟶ B) (x : A) :
    (a • f) x = (a : k) • f x := by
  rw [Int.cast_smul_eq_zsmul]
  rfl
lemma vb_at (A B : VS k) (x : A) (y : B) : (β_ A B).hom (x ⊗ₜ[k] y) = y ⊗ₜ[k] x := rfl
lemma bh_at (A B : GV k) (i j n : ℤ) (h : i+j=n) (x : A i) (y : B j) :
    bh A B n (ιTensorObj A B i j n h (x ⊗ₜ[k] y)) =
      (sg i j : k) • ιTensorObj B A j i n ((add_comm j i).trans h) (y ⊗ₜ[k] x) := by
  have he := congrArg (fun f : A i ⊗ B j ⟶ (B ⊗ A : GV k) n => f (x ⊗ₜ[k] y)) (bh_ι A B i j n h)
  simpa only [ModuleCat.comp_apply, vs_zsmul, vb_at] using he
lemma gv_ext {A B : GV k} (f g : A ⟶ B) (h : ∀ n, f n = g n) : f = g := funext h
lemma gid_at (A : GV k) (i : ℤ) (x : A i) : (𝟙 A) i x = x := rfl
lemma gc_at {A B C : GV k} (f : A ⟶ B) (g : B ⟶ C) (i : ℤ) (x : A i) :
    (f ≫ g) i x = g i (f i x) := rfl
lemma bh_sym (A B : GV k) : bh A B ≫ bh B A = 𝟙 _ := by
  apply gv_ext
  intro n
  apply tensorObj_ext
  intro i j h
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  change bh B A n (bh A B n (ιTensorObj A B i j n h (x ⊗ₜ[k] y))) = _
  simp only [bh_at, map_smul, smul_smul, ← Int.cast_mul, sg_mul, Int.cast_one, one_smul]
  rfl
lemma th_at {A B C D : GV k} (f : A ⟶ C) (g : B ⟶ D) (i j n : ℤ) (h : i+j=n)
    (x : A i) (y : B j) : (f ⊗ₘ g) n (ιTensorObj A B i j n h (x ⊗ₜ[k] y)) =
        ιTensorObj C D i j n h (f i x ⊗ₜ[k] g j y) := by
  change (GradedObject.Monoidal.tensorHom f g) n _ = _
  have he := congrArg (fun t : A i ⊗ B j ⟶ (C ⊗ D : GV k) n => t (x ⊗ₜ[k] y)) (ι_tensorHom f g i j n h)
  simpa only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] using he
lemma bh_nat {A B C D : GV k} (f : A ⟶ C) (g : B ⟶ D) :
    (f ⊗ₘ g) ≫ bh C D = bh A B ≫ (g ⊗ₘ f) := by
  apply gv_ext
  intro n
  apply tensorObj_ext
  intro i j h
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  change ((f ⊗ₘ g) ≫ bh C D) n (ιTensorObj A B i j n h (x ⊗ₜ[k] y)) =
    (bh A B ≫ (g ⊗ₘ f)) n (ιTensorObj A B i j n h (x ⊗ₜ[k] y))
  simp only [gc_at, th_at, bh_at, map_smul]
lemma ash_at (A B C : GV k) (i j l n : ℤ) (h : i+j+l=n) (x : A i) (y : B j) (z : C l) :
    (α_ A B C).hom n (ιTensorObj₃' A B C i j l n h (x ⊗ₜ[k] y ⊗ₜ[k] z)) =
      ιTensorObj₃ A B C i j l n h (x ⊗ₜ[k] (y ⊗ₜ[k] z)) := by
  change (GradedObject.Monoidal.associator A B C).hom n _ = _
  have he := congrArg (fun f : (A i ⊗ B j) ⊗ C l ⟶ (A ⊗ (B ⊗ C) : GV k) n => f (x ⊗ₜ[k] y ⊗ₜ[k] z))
    (ιTensorObj₃'_associator_hom A B C i j l n h)
  simpa only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.associator_hom_apply] using he
lemma asi_at (A B C : GV k) (i j l n : ℤ) (h : i+j+l=n) (x : A i) (y : B j) (z : C l) :
    (α_ A B C).inv n (ιTensorObj₃ A B C i j l n h (x ⊗ₜ[k] (y ⊗ₜ[k] z))) =
      ιTensorObj₃' A B C i j l n h (x ⊗ₜ[k] y ⊗ₜ[k] z) := by
  change (GradedObject.Monoidal.associator A B C).inv n _ = _
  have he := congrArg (fun f : A i ⊗ (B j ⊗ C l) ⟶ ((A ⊗ B) ⊗ C : GV k) n => f (x ⊗ₜ[k] (y ⊗ₜ[k] z)))
    (ιTensorObj₃_associator_inv A B C i j l n h)
  simpa only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.associator_inv_apply] using he
lemma i3_at (A B C : GV k) (i j l n d : ℤ) (h : i+j+l=n) (hd : j+l=d)
    (x : A i) (y : B j) (z : C l) :
    ιTensorObj₃ A B C i j l n h (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      ιTensorObj A (B ⊗ C) i d n (by omega) (x ⊗ₜ[k] ιTensorObj B C j l d hd (y ⊗ₜ[k] z)) := by
  subst d
  rfl
lemma i3'_at (A B C : GV k) (i j l n d : ℤ) (h : i+j+l=n) (hd : i+j=d)
    (x : A i) (y : B j) (z : C l) :
    ιTensorObj₃' A B C i j l n h (x ⊗ₜ[k] y ⊗ₜ[k] z) =
      ιTensorObj (A ⊗ B) C d l n (by omega) (ιTensorObj A B i j d hd (x ⊗ₜ[k] y) ⊗ₜ[k] z) := by
  subst d
  rfl

set_option maxHeartbeats 700000 in
lemma bh_hex (A B C : GV k) :
    (α_ A B C).hom ≫ bh A (B ⊗ C) ≫ (α_ B C A).hom =
      (bh A B ⊗ₘ 𝟙 C) ≫ (α_ B A C).hom ≫ (𝟙 B ⊗ₘ bh A C) := by
  apply gv_ext
  intro n
  apply tensorObj₃'_ext
  intro i j l h
  apply ModuleCat.hom_ext
  apply TensorProduct.ext_threefold
  intro x y z
  change ((α_ A B C).hom ≫ bh A (B ⊗ C) ≫ (α_ B C A).hom) n (ιTensorObj₃' A B C i j l n h (x ⊗ₜ[k] y ⊗ₜ[k] z)) =
    ((bh A B ⊗ₘ 𝟙 C) ≫ (α_ B A C).hom ≫ (𝟙 B ⊗ₘ bh A C)) n (ιTensorObj₃' A B C i j l n h (x ⊗ₜ[k] y ⊗ₜ[k] z))
  simp only [gc_at]
  conv_lhs =>
    rw [ash_at, i3_at _ _ _ _ _ _ _ _ _ rfl, bh_at, map_smul,
        ← i3'_at B C A j l i n _ (by omega) rfl, ash_at, i3_at _ _ _ _ _ _ _ _ _ (show l+i=i+l by omega)]
  conv_rhs =>
    rw [i3'_at _ _ _ _ _ _ _ _ _ rfl, th_at, bh_at, gid_at, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul,
        ← i3'_at B A C j i l n _ (by omega) (show j+i=i+j by omega), ash_at, i3_at _ _ _ _ _ _ _ _ _ rfl,
        th_at, gid_at, bh_at, TensorProduct.tmul_smul, map_smul]
  rw [sg_add, Int.cast_mul, smul_smul]

set_option maxHeartbeats 700000 in
lemma bh_hex' (A B C : GV k) :
    (α_ A B C).inv ≫ bh (A ⊗ B) C ≫ (α_ C A B).inv =
      (𝟙 A ⊗ₘ bh B C) ≫ (α_ A C B).inv ≫ (bh A C ⊗ₘ 𝟙 B) := by
  apply gv_ext
  intro n
  apply tensorObj₃_ext
  intro i j l h
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x yz
  change ((α_ A B C).inv ≫ bh (A ⊗ B) C ≫ (α_ C A B).inv) n (ιTensorObj₃ A B C i j l n h (x ⊗ₜ[k] yz)) =
    ((𝟙 A ⊗ₘ bh B C) ≫ (α_ A C B).inv ≫ (bh A C ⊗ₘ 𝟙 B)) n (ιTensorObj₃ A B C i j l n h (x ⊗ₜ[k] yz))
  induction yz using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
  | tmul y z =>
    simp only [gc_at]
    conv_lhs =>
      rw [asi_at, i3'_at _ _ _ _ _ _ _ _ _ rfl, bh_at, map_smul,
        ← i3_at C A B l i j n _ (by omega) rfl, asi_at, i3'_at _ _ _ _ _ _ _ _ _ (show l+i=i+l by omega)]
    conv_rhs =>
      rw [i3_at _ _ _ _ _ _ _ _ _ rfl, th_at, bh_at, gid_at, TensorProduct.tmul_smul, map_smul, map_smul, map_smul,
        ← i3_at A C B i l j n _ (by omega) (show l+j=j+l by omega), asi_at, i3'_at _ _ _ _ _ _ _ _ _ rfl,
        th_at, gid_at, bh_at, ← TensorProduct.smul_tmul', map_smul]
    rw [sg_add', Int.cast_mul, smul_smul]

noncomputable abbrev sb (k : Type u) [Field k] : SymmetricCategory (GV k) where
  braiding A B := ⟨bh A B, bh B A, bh_sym A B, bh_sym B A⟩
  symmetry := bh_sym
  braiding_naturality_left f Z := by simpa only [tensorHom_id, id_tensorHom] using bh_nat f (𝟙 Z)
  braiding_naturality_right X _ _ g := by simpa only [tensorHom_id, id_tensorHom] using bh_nat (𝟙 X) g
  hexagon_forward A B C := by simpa only [tensorHom_id, id_tensorHom] using bh_hex A B C
  hexagon_reverse A B C := by simpa only [tensorHom_id, id_tensorHom] using bh_hex' A B C

noncomputable abbrev U (k : Type u) [Field k] : GV k := 𝟙_ (GV k)
noncomputable abbrev ui (k : Type u) [Field k] : U k 0 ≅ 𝟙_ (VS k) := tensorUnit₀
noncomputable def oneU (k : Type u) [Field k] : U k 0 := (ui k).inv (1 : k)
abbrev gd (V : GV k) : GV k := fun l => ModuleCat.of k (Module.Dual k (V (-l)))
noncomputable def di (V : GV k) (l i : ℤ) (h : l+i=0) : ModuleCat.of k (Module.Dual k (V i)) ≅ gd V l :=
  eqToIso (congrArg (fun n => ModuleCat.of k (Module.Dual k (V n))) (show i = -l by omega))
noncomputable def e0 (V : GV k) : (gd V ⊗ V : GV k) 0 ⟶ U k 0 :=
  tensorObjDesc (fun l i h => (di V l i h).inv ▷ V i ≫ ModuleCat.ofHom (contractLeft k (V i)) ≫ (ui k).inv)
noncomputable def ev (V : GV k) : gd V ⊗ V ⟶ U k := fun n => if h : n = 0 then h.symm ▸ e0 V else 0
lemma ev_at0 (V : GV k) (l i : ℤ) (h : l+i=0) (y : gd V l) (x : V i) :
    ev V 0 (ιTensorObj (gd V) V l i 0 h (y ⊗ₜ[k] x)) =
      (ui k).inv (((di V l i h).inv y : Module.Dual k (V i)) x) := by
  have e : ev V 0 = e0 V := dif_pos rfl
  rw [e]
  exact congrArg (fun f : gd V l ⊗ V i ⟶ U k 0 => f (y ⊗ₜ[k] x))
    (ι_tensorObjDesc (fun l i h => (di V l i h).inv ▷ V i ≫ ModuleCat.ofHom (contractLeft k (V i)) ≫ (ui k).inv) l i h)
lemma ev_zero (V : GV k) (n : ℤ) (h : n ≠ 0) : ev V n = 0 := dif_neg h
noncomputable abbrev bs (V : GV k) (F : ∀ i : ℤ, Module.Finite k (V i)) (i : ℤ) :
    Module.Basis (Fin (Module.finrank k (V i))) k (V i) :=
  letI := F i
  Module.finBasis k (V i)
noncomputable def bt (V : GV k) (F : ∀ i : ℤ, Module.Finite k (V i)) (i : ℤ)
    (a : Fin (Module.finrank k (V i))) : (V ⊗ gd V : GV k) 0 :=
    ιTensorObj V (gd V) i (-i) 0 (add_neg_cancel i)
      (bs V F i a ⊗ₜ[k] (di V (-i) i (neg_add_cancel i)).hom ((bs V F i).coord a))
noncomputable def cv (V : GV k) (F : ∀ i : ℤ, Module.Finite k (V i)) (S : Finset ℤ) : (V ⊗ gd V : GV k) 0 :=
  ∑ i ∈ S, ∑ a, bt V F i a
noncomputable def co (V : GV k) (F : ∀ i : ℤ, Module.Finite k (V i)) (S : Finset ℤ) : U k ⟶ V ⊗ gd V :=
  fun n => if h : n = 0 then h.symm ▸ ((ui k).hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (cv V F S))) else 0
lemma iso_h_i {A B : VS k} (e : A ≅ B) (x : B) : e.hom (e.inv x) = x :=
  congrArg (fun f : B ⟶ B => f x) e.inv_hom_id
lemma iso_i_h {A B : VS k} (e : A ≅ B) (x : A) : e.inv (e.hom x) = x :=
  congrArg (fun f : A ⟶ A => f x) e.hom_inv_id
lemma co_at (V : GV k) (F : ∀ i : ℤ, Module.Finite k (V i)) (S : Finset ℤ) : co V F S 0 (oneU k) = cv V F S := by
  have e : co V F S 0 = (ui k).hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (cv V F S)) := dif_pos rfl
  rw [e]
  change (ui k).hom ((ui k).inv (1 : k)) • cv V F S = cv V F S
  rw [iso_h_i, one_smul]
lemma vzero (V : GV k) (S : Finset ℤ) (Z : ∀ i ∉ S, IsZero (V i)) (n : ℤ) (h : n ∉ S) (x : V n) : x = 0 :=
  congrArg (fun f : V n ⟶ V n => f x) ((Z n h).eq_of_src (𝟙 _) 0)
lemma duzero (V : GV k) (S : Finset ℤ) (Z : ∀ i ∉ S, IsZero (V i)) (n : ℤ) (h : -n ∉ S) (y : gd V n) : y = 0 := by
  ext x
  rw [vzero V S Z (-n) h x]
  simp
lemma lu_at (A : GV k) (n : ℤ) (x : A n) :
    (λ_ A).inv n x = ιTensorObj (U k) A 0 n n (zero_add n) (oneU k ⊗ₜ[k] x) :=
  congrArg (fun f : A n ⟶ (U k ⊗ A : GV k) n => f x) (leftUnitor_inv_apply A n)
lemma ru_at (A : GV k) (n : ℤ) (x : A n) :
    (ρ_ A).inv n x = ιTensorObj A (U k) n 0 n (add_zero n) (x ⊗ₜ[k] oneU k) :=
  congrArg (fun f : A n ⟶ (A ⊗ U k : GV k) n => f x) (rightUnitor_inv_apply A n)
lemma ui_smul (r : k) : (ui k).inv r = r • oneU k := by
  rw [oneU, ← map_smul]
  congr 1
  exact (mul_one r).symm
noncomputable def trR (V : GV k) (n : ℤ) : (V ⊗ gd V : GV k) 0 ⊗ V n ⟶ (V ⊗ U k : GV k) n :=
  ιTensorObj (V ⊗ gd V) V 0 n n (zero_add n) ≫ (α_ V (gd V) V).hom n ≫ (𝟙 V ⊗ₘ ev V) n
noncomputable def trL (V : GV k) (n : ℤ) : gd V n ⊗ (V ⊗ gd V : GV k) 0 ⟶ (U k ⊗ gd V : GV k) n :=
  ιTensorObj (gd V) (V ⊗ gd V) n 0 n (add_zero n) ≫ (α_ (gd V) V (gd V)).inv n ≫ (ev V ⊗ₘ 𝟙 (gd V)) n
lemma tR_same (V : GV k) (F : ∀ i : ℤ, Module.Finite k (V i)) (n : ℤ)
    (a : Fin (Module.finrank k (V n))) (x : V n) :
    trR V n (bt V F n a ⊗ₜ[k] x) = (ρ_ V).inv n (((bs V F n).coord a x) • bs V F n a) := by
  simp only [trR, ModuleCat.comp_apply, bt]
  rw [← i3'_at V (gd V) V n (-n) n n 0 (by omega) (add_neg_cancel n), ash_at,
    i3_at V (gd V) V n (-n) n n 0 (by omega) (neg_add_cancel n), th_at, gid_at,
    ev_at0, iso_i_h, ru_at, ui_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
lemma tL_same (V : GV k) (F : ∀ i : ℤ, Module.Finite k (V i)) (n : ℤ)
    (a : Fin (Module.finrank k (V n))) (x : gd V (-n)) :
    trL V (-n) (x ⊗ₜ[k] bt V F n a) = (λ_ (gd V)).inv (-n)
      (((di V (-n) n (neg_add_cancel n)).inv x : Module.Dual k (V n)) (bs V F n a) •
        (di V (-n) n (neg_add_cancel n)).hom ((bs V F n).coord a)) := by
  simp only [trL, ModuleCat.comp_apply, bt]
  rw [← i3_at (gd V) V (gd V) (-n) n (-n) (-n) 0 (by omega) (add_neg_cancel n), asi_at,
    i3'_at (gd V) V (gd V) (-n) n (-n) (-n) 0 (by omega) (neg_add_cancel n), th_at, gid_at,
    ev_at0, lu_at, ui_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
lemma tR_off (V : GV k) (F : ∀ i : ℤ, Module.Finite k (V i)) (n i : ℤ) (hi : i ≠ n)
    (a : Fin (Module.finrank k (V i))) (x : V n) : trR V n (bt V F i a ⊗ₜ[k] x) = 0 := by
  simp only [trR, ModuleCat.comp_apply, bt]
  rw [← i3'_at V (gd V) V i (-i) n n 0 (by omega) (add_neg_cancel i), ash_at,
    i3_at V (gd V) V i (-i) n n (-i+n) (by omega) rfl, th_at, gid_at, ev_zero V (-i+n) (by omega)]
  simp
lemma tL_off (V : GV k) (F : ∀ i : ℤ, Module.Finite k (V i)) (n i : ℤ) (hi : i ≠ n)
    (a : Fin (Module.finrank k (V i))) (x : gd V (-n)) : trL V (-n) (x ⊗ₜ[k] bt V F i a) = 0 := by
  simp only [trL, ModuleCat.comp_apply, bt]
  rw [← i3_at (gd V) V (gd V) (-n) i (-i) (-n) 0 (by omega) (add_neg_cancel i), asi_at,
    i3'_at (gd V) V (gd V) (-n) i (-i) (-n) (-n+i) (by omega) rfl, th_at, gid_at, ev_zero V (-n+i) (by omega)]
  simp
lemma dual_recon (V : GV k) (F : ∀ i : ℤ, Module.Finite k (V i)) (n : ℤ) (x : gd V (-n)) :
    (∑ a, ((di V (-n) n (neg_add_cancel n)).inv x : Module.Dual k (V n)) (bs V F n a) •
      (di V (-n) n (neg_add_cancel n)).hom ((bs V F n).coord a)) = x := by
  let e := di V (-n) n (neg_add_cancel n)
  let y : Module.Dual k (V n) := e.inv x
  have hy : (∑ a, y (bs V F n a) • (bs V F n).coord a) = y := by
    apply (bs V F n).ext
    intro a
    simp
  have he : e.hom (∑ a, y (bs V F n a) • (bs V F n).coord a) = x :=
    (congrArg (fun z : Module.Dual k (V n) => e.hom z) hy).trans (iso_h_i e x)
  simpa only [map_sum, map_smul, y, e] using he

set_option maxHeartbeats 1200000 in
noncomputable abbrev gp (V : GV k) (F : ∀ i : ℤ, Module.Finite k (V i)) (S : Finset ℤ)
    (Z : ∀ i ∉ S, IsZero (V i)) : ExactPairing V (gd V) where
  coevaluation' := co V F S
  evaluation' := ev V
  evaluation_coevaluation' := by
    apply gv_ext
    intro n
    let e : (U k ⊗ V : GV k) n ≅ V n := (GradedObject.eval n).mapIso (λ_ V)
    apply (cancel_epi e.inv).mp
    apply ModuleCat.hom_ext
    ext x
    change ((co V F S ▷ V) ≫ (α_ V (gd V) V).hom ≫ V ◁ ev V) n ((λ_ V).inv n x) =
      (ρ_ V).inv n ((λ_ V).hom n ((λ_ V).inv n x))
    rw [show (λ_ V).hom n ((λ_ V).inv n x) = x from iso_h_i e x]
    by_cases hn : n ∈ S
    · simp only [← tensorHom_id, ← id_tensorHom, gc_at]
      rw [lu_at, th_at, co_at, gid_at]
      change trR V n (cv V F S ⊗ₜ[k] x) = _
      simp only [cv, TensorProduct.sum_tmul, map_sum]
      rw [Finset.sum_eq_single n]
      · simp only [tR_same, ← map_sum, Module.Basis.coord_apply, Module.Basis.sum_repr]
      · intro i hi hne
        simp [tR_off V F n i hne]
      · exact fun h => (h hn).elim
    · rw [vzero V S Z n hn x]
      simp
  coevaluation_evaluation' := by
    apply gv_ext
    intro l
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, -n = l := ⟨-l, neg_neg l⟩
    let e : (gd V ⊗ U k : GV k) (-n) ≅ gd V (-n) := (GradedObject.eval (-n)).mapIso (ρ_ (gd V))
    apply (cancel_epi e.inv).mp
    apply ModuleCat.hom_ext
    ext x
    change ((gd V ◁ co V F S) ≫ (α_ (gd V) V (gd V)).inv ≫ (ev V ▷ gd V)) (-n) ((ρ_ (gd V)).inv (-n) x) =
      (λ_ (gd V)).inv (-n) ((ρ_ (gd V)).hom (-n) ((ρ_ (gd V)).inv (-n) x))
    rw [show (ρ_ (gd V)).hom (-n) ((ρ_ (gd V)).inv (-n) x) = x from iso_h_i e x]
    by_cases hn : n ∈ S
    · simp only [← tensorHom_id, ← id_tensorHom, gc_at]
      rw [ru_at, th_at, co_at, gid_at]
      change trL V (-n) (x ⊗ₜ[k] cv V F S) = _
      simp only [cv, TensorProduct.tmul_sum, map_sum]
      rw [Finset.sum_eq_single n]
      · let φ : gd V (-n) ⟶ (U k ⊗ gd V : GV k) (-n) := (λ_ (gd V)).inv (-n)
        let z (a : Fin (Module.finrank k (V n))) : gd V (-n) :=
          ((di V (-n) n (neg_add_cancel n)).inv x : Module.Dual k (V n)) (bs V F n a) •
            (di V (-n) n (neg_add_cancel n)).hom ((bs V F n).coord a)
        calc
          _ = ∑ a, φ (z a) := Finset.sum_congr rfl (fun a _ => tL_same V F n a x)
          _ = φ (∑ a, z a) := (map_sum φ.hom z Finset.univ).symm
          _ = _ := congrArg (fun y => φ y) (dual_recon V F n x)
      · intro i hi hne
        simp [tL_off V F n i hne]
      · exact fun h => (h hn).elim
    · rw [duzero V S Z (-n) (by simpa using hn) x]
      simp

lemma trace_term (V : GV k) (F : ∀ i : ℤ, Module.Finite k (V i)) (a : ℤ → ℤ)
    (g : V ⟶ V) (hg : ∀ i, g i = a i • 𝟙 (V i)) (i : ℤ) (b : Fin (Module.finrank k (V i))) :
    ev V 0 (bh V (gd V) 0 ((g ⊗ₘ 𝟙 (gd V)) 0 (bt V F i b))) =
      (ui k).inv (((-1 : ℤ)^i.natAbs * a i : ℤ) : k) := by
  unfold bt
  rw [th_at, gid_at, hg i, vs_zsmul, ModuleCat.id_apply, ← TensorProduct.smul_tmul']
  simp only [map_smul]
  rw [bh_at, map_smul, ev_at0, iso_i_h]
  have hd : (bs V F i).coord b (bs V F i b) = (1 : k) := by simp
  rw [hd]
  change (a i : k) • (sg i (-i) : k) • oneU k = _
  rw [ui_smul, sg_diag, Int.cast_mul, smul_smul, mul_comm (a i : k)]

set_option maxHeartbeats 1000000 in
lemma trace_sum (V : GV k) (F : ∀ i : ℤ, Module.Finite k (V i)) (S : Finset ℤ) (a : ℤ → ℤ)
    (g : V ⟶ V) (hg : ∀ i, g i = a i • 𝟙 (V i)) (n : ℤ) :
    (co V F S ≫ (g ⊗ₘ 𝟙 (gd V)) ≫ bh V (gd V) ≫ ev V) n =
      (∑ i ∈ S, (-1 : ℤ)^i.natAbs * a i * (Module.finrank k (V i) : ℤ)) • 𝟙 (U k n) := by
  by_cases hn : n = 0
  · subst n
    apply (cancel_mono (ui k).hom).mp
    apply (cancel_epi (ui k).inv).mp
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    let T : (V ⊗ gd V : GV k) 0 ⟶ 𝟙_ (VS k) := (g ⊗ₘ 𝟙 (gd V)) 0 ≫ bh V (gd V) 0 ≫ ev V 0 ≫ (ui k).hom
    have hT (i : ℤ) (b : Fin (Module.finrank k (V i))) : T (bt V F i b) = (((-1 : ℤ)^i.natAbs * a i : ℤ) : k) :=
      (congrArg (fun x : U k 0 => (ui k).hom x) (trace_term V F a g hg i b)).trans (iso_h_i (ui k) _)
    change T (co V F S 0 (oneU k)) = (ui k).hom
      (((∑ i ∈ S, (-1 : ℤ)^i.natAbs * a i * (Module.finrank k (V i) : ℤ)) • 𝟙 (U k 0)) (oneU k))
    rw [co_at, vs_zsmul, ModuleCat.id_apply, map_smul,
      show (ui k).hom (oneU k) = (1 : k) from iso_h_i (ui k) (1 : k)]
    simp only [cv, map_sum, hT, smul_eq_mul, mul_one, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply Finset.sum_congr rfl
    intro i hi
    exact mul_comm _ _
  · exact (isInitialTensorUnitApply n hn).hom_ext _ _
end OMA

open OMA
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_379144.main := by
  intro k hk
  let := HasDerivedCategory.standard (VS k)
  refine ⟨sb k, ?_, ?_⟩
  · intro A B i j n h
    change ιTensorObj A B i j n h ≫ bh A B n = _
    rw [bh_ι, sg, int_sign]
  · intro X V F S Z j hj
    let a : ℤ → ℤ := fun n => Ring.choose n j
    obtain ⟨f, hf⟩ := lifted (k := k) X a
    refine ⟨f, gd V, gp V F S Z, hf, ?_⟩
    intro n
    let g : V ⟶ V := fun n => (DerivedCategory.homologyFunctor (VS k) n).map f
    change (co V F S ≫ (g ▷ gd V) ≫ bh V (gd V) ≫ ev V) n = _
    rw [← tensorHom_id]
    exact trace_sum V F S a g hf n
