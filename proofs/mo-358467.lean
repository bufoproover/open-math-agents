import OMAStatements.S_mo_358467

namespace OMA.S_mo_358467

open TensorProduct

section
variable {G : Type*} [AddCommGroup G] [Module ℝ G]

noncomputable def cxConj (G : Type*) [AddCommGroup G] [Module ℝ G] :
    (ℂ ⊗[ℝ] G) →ₗ[ℝ] (ℂ ⊗[ℝ] G) :=
  TensorProduct.map Complex.conjAe.toLinearMap LinearMap.id

lemma cxConj_invol : Function.Involutive (cxConj G) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c g => simp [cxConj]
  | add x y hx hy => simp [map_add, hx, hy]

lemma cxConj_smul (c : ℂ) (x : ℂ ⊗[ℝ] G) :
    cxConj G (c • x) = (star c : ℂ) • cxConj G x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul d g => simp [cxConj, TensorProduct.smul_tmul', smul_eq_mul, map_mul]
  | add x y hx hy => simp [smul_add, map_add, hx, hy]

noncomputable def cxBar (H : Submodule ℂ (ℂ ⊗[ℝ] G)) : Submodule ℂ (ℂ ⊗[ℝ] G) where
  carrier := {x | cxConj G x ∈ H}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change cxConj G (x + y) ∈ H
    rw [map_add]
    exact H.add_mem hx hy
  smul_mem' := by
    intro c x hx
    change cxConj G (c • x) ∈ H
    rw [cxConj_smul]
    exact H.smul_mem (star c) hx

lemma cxBar_mem {H : Submodule ℂ (ℂ ⊗[ℝ] G)} {x : ℂ ⊗[ℝ] G} :
    x ∈ cxBar H ↔ cxConj G x ∈ H := Iff.rfl

lemma cxBar_real (H : Submodule ℂ (ℂ ⊗[ℝ] G)) :
    (cxBar H).restrictScalars ℝ = conjugateSubspace H := by
  ext x
  change cxConj G x ∈ H ↔ x ∈ (H.restrictScalars ℝ).map (cxConj G)
  rw [Submodule.mem_map]
  constructor
  · intro hx
    exact ⟨cxConj G x, hx, cxConj_invol x⟩
  · rintro ⟨y, hy, rfl⟩
    rw [cxConj_invol]
    exact hy

lemma cxBar_dim (H : Submodule ℂ (ℂ ⊗[ℝ] G)) :
    Module.finrank ℂ (cxBar H) = Module.finrank ℂ H := by
  have e := Submodule.equivMapOfInjective (cxConj G) cxConj_invol.injective (H.restrictScalars ℝ)
  have he : Module.finrank ℝ (H.restrictScalars ℝ) =
      Module.finrank ℝ ((cxBar H).restrictScalars ℝ) := by
    rw [cxBar_real]
    exact e.finrank_eq
  change Module.finrank ℝ H = Module.finrank ℝ (cxBar H) at he
  rw [← Module.finrank_mul_finrank ℝ ℂ H, ← Module.finrank_mul_finrank ℝ ℂ (cxBar H),
    Complex.finrank_real_complex] at he
  omega

lemma cxLine_dim [FiniteDimensional ℝ G] {n : ℕ} (hg : Module.finrank ℝ G = 2 * n + 1)
    (H : Submodule ℂ (ℂ ⊗[ℝ] G)) (hd : Module.finrank ℂ H = n + 1)
    (hs : H.restrictScalars ℝ ⊔ conjugateSubspace H = ⊤) :
    Module.finrank ℂ (H ⊓ cxBar H : Submodule ℂ (ℂ ⊗[ℝ] G)) = 1 := by
  have htop : H ⊔ cxBar H = ⊤ := by
    rw [← cxBar_real] at hs
    apply top_unique
    intro x _
    have hx : x ∈ H.restrictScalars ℝ ⊔ (cxBar H).restrictScalars ℝ := by rw [hs]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨a, ha, b, hb, hab⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq H (cxBar H)
  rw [htop, finrank_top, Module.finrank_baseChange, hg, cxBar_dim, hd] at hdim
  omega

end
end OMA.S_mo_358467

open OMA.S_mo_358467 TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_358467.main := by
  classical
  intro n G _ _ _ hg h hd hs
  let H := h.toSubmodule
  let L := H ⊓ cxBar H
  have hL : Module.finrank ℂ L = 1 := cxLine_dim hg H hd hs
  have hspan {x : ℂ ⊗[ℝ] G} (hx : x ∈ L) (hn : x ≠ 0) :
      L = Submodule.span ℂ {x} := eq_span_singleton_of_mem_of_finrank_eq_one hL hx hn
  constructor
  · rintro ⟨k, hkh, hkdim, hkdisj⟩
    let W := (LieSubalgebra.ofLe hkh).toSubmodule
    have hW : Module.finrank ℂ W = n :=
      ((LieSubalgebra.equivOfLe hkh).toLinearEquiv.finrank_eq).symm.trans hkdim
    have hQ : Module.finrank ℂ (h ⧸ W) = Module.finrank ℂ ℂ := by
      rw [Module.finrank_self, Submodule.finrank_quotient, hd, hW]
      omega
    let e := LinearEquiv.ofFinrankEq (h ⧸ W) ℂ hQ
    let f := e.toLinearMap.comp W.mkQ
    have hf (x : h) : f x = 0 ↔ (x : ℂ ⊗[ℝ] G) ∈ k := by
      change e (W.mkQ x) = 0 ↔ _
      rw [map_eq_zero_iff e e.injective]
      change (Submodule.Quotient.mk x : h ⧸ W) = 0 ↔ _
      rw [Submodule.Quotient.mk_eq_zero]
      exact LieSubalgebra.mem_ofLe hkh x
    have hLb : L ≠ ⊥ := by
      intro he
      rw [he, finrank_bot] at hL
      omega
    obtain ⟨z, hzL, hz0⟩ := (Submodule.ne_bot_iff L).mp hLb
    have hzbar : cxConj G z ∈ L := by
      change cxConj G z ∈ H ⊓ cxBar H
      refine ⟨hzL.2, cxBar_mem.mpr ?_⟩
      rw [cxConj_invol]
      exact hzL.1
    have hzk : z ∉ k := by
      intro hzk
      have hLk : L ≤ k.toSubmodule := by
        rw [hspan hzL hz0, Submodule.span_le]
        simpa using hzk
      have hzck : z ∈ conjugateSubspace k.toSubmodule := by
        rw [← cxBar_real]
        exact cxBar_mem.mpr (hLk hzbar)
      have hzboth : z ∈ k.toSubmodule.restrictScalars ℝ ⊓ conjugateSubspace k.toSubmodule :=
        ⟨hzk, hzck⟩
      rw [hkdisj] at hzboth
      exact hz0 ((Submodule.mem_bot ℝ).mp hzboth)
    let zh : h := ⟨z, hzL.1⟩
    refine ⟨f, ⟨zh, ?_, fun hfz => hzk ((hf zh).mp hfz)⟩, ?_⟩
    · rw [← cxBar_real]
      exact hzL.2
    · intro x y hx hy
      exact (hf ⁅x, y⁆).mpr (k.lie_mem ((hf x).mp hx) ((hf y).mp hy))
  · rintro ⟨f, ⟨z, hz, hfz⟩, hf⟩
    let K : LieSubalgebra ℂ h := ⟨f.ker, fun hx hy => hf _ _ hx hy⟩
    let k := K.map h.incl
    have hmem (x : ℂ ⊗[ℝ] G) : x ∈ k ↔ ∃ y : h, f y = 0 ∧ (y : ℂ ⊗[ℝ] G) = x :=
      LieSubalgebra.mem_map h.incl K x
    have hkh : k ≤ h := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := (hmem x).mp hx
      exact y.property
    refine ⟨k, hkh, ?_, ?_⟩
    · have he := Submodule.equivMapOfInjective H.subtype Subtype.val_injective f.ker
      have hdim : Module.finrank ℂ f.ker = Module.finrank ℂ k := he.finrank_eq
      have hsurj : Function.Surjective f := by
        intro c
        refine ⟨(c / f z) • z, ?_⟩
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfz]
      have hr := f.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hd, hdim] at hr
      omega
    · apply bot_unique
      intro x hx
      have hxk : x ∈ k := hx.1
      have hxck : x ∈ conjugateSubspace k.toSubmodule := hx.2
      rw [← cxBar_real] at hxck
      have hxL : x ∈ L := ⟨hkh hxk, cxBar_mem.mpr (hkh (cxBar_mem.mp hxck))⟩
      by_contra hxb
      have hx0 : x ≠ 0 := fun h0 => hxb ((Submodule.mem_bot ℝ).mpr h0)
      have hzL : (z : ℂ ⊗[ℝ] G) ∈ L := by
        rw [← cxBar_real] at hz
        exact ⟨z.property, hz⟩
      have hLk : L ≤ k.toSubmodule := by
        rw [hspan hxL hx0, Submodule.span_le]
        simpa using hxk
      obtain ⟨y, hy, hyz⟩ := (hmem z).mp (hLk hzL)
      exact hfz ((Subtype.ext hyz : y = z) ▸ hy)
