import OMAStatements.S_mo_447365

namespace OMA.S_mo_447365
open CategoryTheory
open scoped Topology TensorProduct MonoidalCategory

lemma local_of_eventual {X Y : Type*} [TopologicalSpace X] {f : X → Y}
    (h : ∀ x, ∀ᶠ y in 𝓝 x, f y = f x) : IsLocallyConstant f := by
  intro s
  rw [isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [h x] with y hy
  exact show f y ∈ s from hy ▸ hx

section
variable {G V W : Type*} [Group G]
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

lemma repr_inv (π : Representation ℂ G V) (g : G) (v : V) :
    π g (π g⁻¹ v) = v := by
  change ((π g * π g⁻¹) v) = _
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

variable [TopologicalSpace G]

lemma fixed_average (π : Representation ℂ G V) (hπ : IsSmooth π)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (v : V) :
    ∃ w : Representation.invariants (π.comp K.toSubgroup.subtype),
      ∀ f : Module.Dual ℂ V, (∀ k : K, f (π k v) = f v) → f w.1 = f v := by
  classical
  letI : TopologicalSpace V := ⊥
  letI : DiscreteTopology V := ⟨rfl⟩
  let orbit := (fun g : G => π g v) '' (K : Set G)
  have hfin : orbit.Finite := (hK.image (hπ v).continuous).finite (IsDiscrete.univ.mono (Set.subset_univ _))
  let s := hfin.toFinset
  have m (x : V) : x ∈ s ↔ ∃ g ∈ K, π g v = x := hfin.mem_toFinset
  have hv : v ∈ s := (m v).2 ⟨1, K.one_mem, by simp⟩
  have positive : (s.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨v, hv⟩).ne'
  refine ⟨⟨(s.card : ℂ)⁻¹ • ∑ x ∈ s, x, ?_⟩, ?_⟩
  · rw [Representation.mem_invariants]
    intro k
    change π k ((s.card : ℂ)⁻¹ • ∑ x ∈ s, x) = _
    rw [map_smul, map_sum]
    have hinj : Function.Injective (π k) := by
      have hh (x : V) : π ((k : G)⁻¹) (π k x) = x := by
        simpa only [inv_inv] using repr_inv π ((k : G)⁻¹) x
      intro x y he
      exact (hh x).symm.trans ((congrArg (π ((k : G)⁻¹)) he).trans (hh y))
    have himg : s.image (π k) = s := by
      ext y
      rw [Finset.mem_image, m]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨g, hg, rfl⟩ := (m x).mp hx
        exact ⟨k * g, K.mul_mem k.property hg, by rw [map_mul]; rfl⟩
      · rintro ⟨g, hg, rfl⟩
        refine ⟨π ((k : G)⁻¹) (π g v), (m _).mpr ⟨(k : G)⁻¹ * g, K.mul_mem (K.inv_mem k.property) hg, ?_⟩, repr_inv π _ _⟩
        rw [map_mul]
        rfl
    rw [← Finset.sum_image (f := fun x => x) hinj.injOn, himg]
  · intro f hf
    change f ((s.card : ℂ)⁻¹ • ∑ x ∈ s, x) = _
    rw [map_smul, map_sum]
    have e : ∀ x ∈ s, f x = f v := fun x hx => by
      obtain ⟨g, hg, rfl⟩ := (m x).1 hx
      exact hf ⟨g, hg⟩
    rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ positive, one_mul]

variable [IsTopologicalGroup G]

lemma part_smooth (π : Representation ℂ G V) : IsSmooth (smoothPart π).toRepresentation := by
  intro v
  apply local_of_eventual
  intro x
  change ∀ᶠ y in 𝓝 x, (smoothPart π).toRepresentation y v = (smoothPart π).toRepresentation x v
  have h : ∀ᶠ y in 𝓝 x, π y v.val = π x v.val :=
    (v.property ({π x v.val} : Set V)).mem_nhds (by rfl)
  exact h.mono fun y hy => Subtype.ext hy

lemma curry_smooth (π : Representation ℂ G V) (ρ : Representation ℂ G W)
    (hρ : IsSmooth ρ) : HasCurrying π ρ := by
  let τ := Representation.trivial ℂ G ℂ
  let S := smoothPart π.dual
  let C := fun f : (ρ.tprod π).IntertwiningMap τ => TensorProduct.curry f.toLinearMap
  have equiv (f : (ρ.tprod π).IntertwiningMap τ) (g : G) (w : W) :
      C f (ρ g w) = π.dual g (C f w) := by
    ext v
    change f (ρ g w ⊗ₜ[ℂ] v) = f (w ⊗ₜ[ℂ] π g⁻¹ v)
    have e := LinearMap.congr_fun (f.isIntertwining' g) (w ⊗ₜ[ℂ] π g⁻¹ v)
    simpa [repr_inv] using e
  have mem (f : (ρ.tprod π).IntertwiningMap τ) (w : W) : C f w ∈ S.toSubmodule := by
    change IsLocallyConstant (fun g : G => π.dual g (C f w))
    simp_rw [← equiv]
    intro s
    exact hρ w ((C f) ⁻¹' s)
  let fw (f : (ρ.tprod π).IntertwiningMap τ) : ρ.IntertwiningMap S.toRepresentation :=
    ⟨(C f).codRestrict S.toSubmodule (mem f), fun g => by
      apply LinearMap.ext
      intro w
      exact Subtype.ext (equiv f g w)⟩
  let lift (f : ρ.IntertwiningMap S.toRepresentation) : (W ⊗[ℂ] V) →ₗ[ℂ] ℂ :=
    TensorProduct.lift (S.toSubmodule.subtype.comp f.toLinearMap)
  let bw (f : ρ.IntertwiningMap S.toRepresentation) : (ρ.tprod π).IntertwiningMap τ :=
    ⟨lift f, fun g => by
      apply TensorProduct.ext'
      intro w v
      have e := congrArg Subtype.val (LinearMap.congr_fun (f.isIntertwining' g) w)
      change (↑(f (ρ g w)) : Module.Dual ℂ V) = π.dual g (f w).val at e
      simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
        lift, TensorProduct.lift.tmul]
      change (↑(f (ρ g w)) : Module.Dual ℂ V) (π g v) = (f w).val v
      rw [e]
      change (f w).val (π g⁻¹ (π g v)) = _
      simpa only [inv_inv] using congrArg (f w).val (repr_inv π g⁻¹ v)⟩
  refine ⟨{ toFun := fw, invFun := bw, left_inv := ?_, right_inv := ?_,
            map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro f g
    ext w v
    rfl
  · intro c f
    ext w v
    rfl
  · intro f
    apply Representation.IntertwiningMap.ext_iff.mpr
    apply TensorProduct.ext'
    intro w v
    simp [bw, lift, fw, C]
  · intro f
    ext w v
    simp [bw, lift, fw, C]
  · intro f w v
    rfl

lemma part_adm (π : Representation ℂ G V) (hπ : IsAdmissible π) :
    IsAdmissible (smoothPart π.dual).toRepresentation := by
  let S := smoothPart π.dual
  refine ⟨part_smooth _, ?_⟩
  intro K hK
  let U := Representation.invariants (π.comp K.toSubgroup.subtype)
  let T := Representation.invariants (S.toRepresentation.comp K.toSubgroup.subtype)
  letI : FiniteDimensional ℂ U := hπ.2 K hK
  let restriction : T →ₗ[ℂ] Module.Dual ℂ U :=
    { toFun := fun f => f.1.val.comp U.subtype
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have inj : Function.Injective restriction := by
    intro f g he
    apply Subtype.ext
    apply Subtype.ext
    ext v
    obtain ⟨w, hw⟩ := fixed_average π hπ.1 K hK v
    have fix (a : T) (k : K) : a.1.val (π k v) = a.1.val v := by
      have ee := (Representation.mem_invariants _ _).mp a.property k⁻¹
      have ee' := congrArg (fun b : S.toSubmodule => b.val v) ee
      change a.1.val (π (((k : G)⁻¹)⁻¹) v) = _ at ee'
      simpa only [inv_inv] using ee'
    exact (hw _ (fix f)).symm.trans ((LinearMap.congr_fun he w).trans (hw _ (fix g)))
  exact FiniteDimensional.of_injective restriction inj
end

universe u

def Coin := Multiplicative (ZMod 2)
instance : Group Coin := inferInstanceAs (Group (Multiplicative (ZMod 2)))
instance : Finite Coin := inferInstanceAs (Finite (Multiplicative (ZMod 2)))
instance : TopologicalSpace Coin := ⊥
instance : DiscreteTopology Coin := ⟨rfl⟩

abbrev CantorGroup := ℕ → ULift.{u} Coin
abbrev Csv := ℕ →₀ ℂ

lemma cg_nhds (K : OpenSubgroup CantorGroup.{u}) :
    ∃ s : Finset ℕ, ∀ x : CantorGroup.{u}, (∀ i ∈ s, x i = 1) → x ∈ K := by
  have h := K.isOpen.mem_nhds (show (1 : CantorGroup.{u}) ∈ K from K.one_mem)
  rw [nhds_pi, Filter.mem_pi] at h
  obtain ⟨s, hs, t, ht, hsub⟩ := h
  refine ⟨hs.toFinset, fun x hx => hsub ?_⟩
  intro i hi
  rw [hx i (hs.mem_toFinset.mpr hi)]
  exact mem_of_mem_nhds (ht i)

noncomputable def sgnCoin (a : Coin) : ℂ := if Multiplicative.toAdd a = 0 then 1 else -1

lemma sgn_one : sgnCoin (1 : Coin) = 1 := by
  change (if (0 : ZMod 2) = 0 then (1 : ℂ) else -1) = 1
  simp

lemma sgn_mul (a b : Coin) : sgnCoin (a * b) = sgnCoin a * sgnCoin b := by
  let s (x : ZMod 2) : ℂ := if x = 0 then 1 else -1
  change s (Multiplicative.toAdd a + Multiplicative.toAdd b) = s (Multiplicative.toAdd a) * s (Multiplicative.toAdd b)
  generalize Multiplicative.toAdd a = x, Multiplicative.toAdd b = y
  have cases2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases cases2 x with rfl | rfl <;> rcases cases2 y with rfl | rfl <;> simp [s, h11]

lemma sgn_sq (a : Coin) : sgnCoin a * sgnCoin a = 1 := by
  unfold sgnCoin
  split <;> simp

noncomputable def cOp (g : CantorGroup.{u}) (v : Csv) : Csv :=
  Finsupp.onFinset v.support (fun i => sgnCoin (g i).down * v i) (by
    intro i hi
    by_contra h
    exact hi (by simp [Finsupp.notMem_support_iff.mp h]))

lemma cOp_apply (g : CantorGroup.{u}) (v : Csv) (i : ℕ) :
    cOp g v i = sgnCoin (g i).down * v i := rfl

noncomputable def cRep : Representation ℂ CantorGroup.{u} Csv where
  toFun g :=
    { toFun := cOp g
      map_add' := by
        intro x y
        ext i
        simp [cOp_apply, mul_add]
      map_smul' := by
        intro c v
        ext i
        simp [cOp_apply, mul_left_comm] }
  map_one' := by
    apply LinearMap.ext
    intro v
    ext i
    change cOp.{u} 1 v i = v i
    rw [cOp_apply]
    change sgnCoin 1 * v i = v i
    simp [sgn_one]
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro v
    ext i
    change cOp (g * h) v i = cOp g (cOp h v) i
    simp only [cOp_apply]
    change sgnCoin ((g i).down * (h i).down) * v i = _
    rw [sgn_mul, mul_assoc]

lemma cRep_apply (g : CantorGroup.{u}) (v : Csv) (i : ℕ) :
    cRep g v i = sgnCoin (g i).down * v i := rfl

lemma cRep_sm : IsSmooth (cRep.{u}) := by
  intro v
  apply local_of_eventual
  intro g
  have h := set_pi_mem_nhds (x := g) v.support.finite_toSet
    (s := fun i => {(g i)}) (fun i _ => IsOpen.mem_nhds (isOpen_discrete _) (Set.mem_singleton _))
  filter_upwards [h] with x hx
  ext i
  simp only [cRep_apply]
  by_cases hm : i ∈ v.support
  · rw [show x i = g i from hx i hm]
  · rw [Finsupp.notMem_support_iff.mp hm, mul_zero, mul_zero]

lemma cRep_adm : IsAdmissible (cRep.{u}) := by
  refine ⟨cRep_sm, fun K _ => ?_⟩
  obtain ⟨s, hs⟩ := cg_nhds K
  let T := Representation.invariants (cRep.comp K.toSubgroup.subtype)
  let L : T →ₗ[ℂ] (↥s → ℂ) :=
    { toFun := fun v i => v.1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective L := by
    intro x y e
    have hz (v : T) (i : ℕ) (hi : i ∉ s) : v.1 i = 0 := by
      let g : CantorGroup.{u} := Function.update 1 i (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)))
      have hg : g ∈ K := by
        apply hs
        intro j hj
        have hji : j ≠ i := fun he => hi (he ▸ hj)
        simp [g, Function.update_of_ne hji]
      have hfix := congrArg (fun v : Csv => v i)
        ((Representation.mem_invariants _ _).mp v.property ⟨g, hg⟩)
      change cRep g v.1 i = v.1 i at hfix
      rw [cRep_apply, show g i = _ from Function.update_self ..] at hfix
      change sgnCoin (Multiplicative.ofAdd (1 : ZMod 2)) * v.1 i = _ at hfix
      simp [sgnCoin] at hfix
      linear_combination (-(1 / 2 : ℂ)) * hfix
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ s
    · exact congrArg (fun f : ↥s → ℂ => f ⟨i, hi⟩) e
    · rw [hz x i hi, hz y i hi]
  exact FiniteDimensional.of_injective L inj

lemma cRep_single (g : CantorGroup.{u}) (i : ℕ) :
    cRep g (Finsupp.single i 1) = sgnCoin (g i).down • (Finsupp.single i 1 : Csv) := by
  ext j
  simp only [cRep_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst j
    rfl
  · simp [Finsupp.single_eq_of_ne (Ne.symm h)]

section
variable {G : Type u} [Group G]

noncomputable def actionOf (π : Representation ℂ G Csv) : Action (ModuleCat.{0} ℂ) G :=
  { V := ModuleCat.of ℂ Csv
    ρ :=
      { toFun := fun g => ModuleCat.ofHom (π g)
        map_one' := by rw [map_one]; rfl
        map_mul' := by intro g h; rw [map_mul]; rfl } }

lemma tensor_action_apply (π : Representation ℂ G Csv) (g : G) (x y : Csv) :
    actionRepresentation (actionOf π ⊗ actionOf π) g (x ⊗ₜ[ℂ] y) =
    π g x ⊗ₜ[ℂ] π g y := by
  change TensorProduct.map (π g) (π g) (x ⊗ₜ[ℂ] y) = _
  rw [TensorProduct.map_tmul]

variable [TopologicalSpace G]

lemma cg_not_neutral (π : Representation ℂ G Csv) (hπ : IsAdmissible π)
    (signs : G → ℕ → ℂ)
    (hs : ∀ g i, π g (Finsupp.single i 1) = signs g i • (Finsupp.single i 1 : Csv))
    (hsq : ∀ g i, signs g i * signs g i = 1)
    [CompactSpace G] : ¬ AdmissibleIsNeutralTannakian G := by
  rintro ⟨h, -⟩
  let P : ObjectProperty (Action (ModuleCat.{0} ℂ) G) := fun A => IsAdmissible (actionRepresentation A)
  letI : P.IsMonoidal := h
  have hm : P (actionOf π) := hπ
  have hh : P (actionOf π ⊗ actionOf π) := ObjectProperty.prop_tensor hm hm
  let K : OpenSubgroup G := ⊤
  have hK : IsCompact (K : Set G) := isCompact_univ
  let T := Representation.invariants ((actionRepresentation (actionOf π ⊗ actionOf π)).comp K.toSubgroup.subtype)
  letI : FiniteDimensional ℂ T := hh.2 K hK
  let b : Module.Basis ℕ ℂ Csv := Finsupp.basisSingleOne
  let w (i : ℕ) : T := ⟨b i ⊗ₜ[ℂ] b i, by
    rw [Representation.mem_invariants]
    intro g
    change actionRepresentation (actionOf π ⊗ actionOf π) g.val (b i ⊗ₜ[ℂ] b i) = _
    rw [tensor_action_apply]
    let e : Csv := Finsupp.single i 1
    change π g e ⊗ₜ[ℂ] π g e = e ⊗ₜ[ℂ] e
    have he : π g e = signs g i • e := hs g i
    rw [he, TensorProduct.smul_tmul, smul_smul, hsq, one_smul]⟩
  have hb : LinearIndependent ℂ (fun i : ℕ => (b i ⊗ₜ[ℂ] b i)) := by
    have he : (fun i : ℕ => b i ⊗ₜ[ℂ] b i) = (fun i : ℕ => (b.tensorProduct b) (i, i)) := by
      funext i
      exact (Module.Basis.tensorProduct_apply b b i i).symm
    rw [he]
    exact (b.tensorProduct b).linearIndependent.comp (fun i : ℕ => (i, i)) (fun _ _ e => congrArg Prod.fst e)
  have hw : LinearIndependent ℂ w := by
    apply LinearIndependent.of_comp T.subtype
    exact hb
  exact Module.Finite.not_linearIndependent_of_infinite w hw
end

lemma counterexample : ¬ (∀ (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G],
    AdmissibleIsNeutralTannakian G) := by
  intro h
  exact cg_not_neutral cRep.{u} cRep_adm.{u} (fun g i => sgnCoin (g i).down) cRep_single
    (fun g i => sgn_sq (g i).down) (h CantorGroup.{u})

end OMA.S_mo_447365

open OMA.S_mo_447365

theorem OMA.solution : type_of% @OMA.S_mo_447365.main := by
  refine ⟨?_, counterexample⟩
  intro G _ _ _ _ _ _
  refine ⟨?_, ?_⟩
  · intro V hV
    exact ⟨part_smooth _, fun W hW => curry_smooth _ _ hW⟩
  · intro V hV
    exact ⟨part_adm _ hV, fun W hW => curry_smooth _ _ hW.1⟩
