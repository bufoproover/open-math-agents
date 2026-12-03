import OMAStatements.S_mo_313306

namespace OMA.S_mo_313306

universe u v w

abbrev CJ := ULift.{u} (Fin 5)
abbrev CW := CJ.{u} → ℚ

def e (k : Fin 5) : CW.{u} := Pi.single (ULift.up k) 1

@[simp] lemma e_apply (k j : Fin 5) : e k (ULift.up j : CJ.{u}) = if j = k then 1 else 0 := by
  by_cases h : j = k
  · subst j
    simp [e]
  · rw [if_neg h]
    exact Pi.single_eq_of_ne (fun he => h (congrArg ULift.down he)) _

noncomputable def C {α : Type} (g : Fin 5 → α) (i : α) : Submodule ℚ CW.{u} :=
  Pi.spanSubset ℚ {k : CJ.{u} | g k.down = i}

abbrev idx {α : Type} (g : Fin 5 → α) (i : α) := ULift.{v} {k : Fin 5 // g k = i}

lemma memC {α : Type} {g : Fin 5 → α} {i : α} {x : CW.{u}} :
    x ∈ C g i ↔ ∀ k : Fin 5, g k ≠ i → x (ULift.up k) = 0 := by
  rw [C, Pi.mem_spanSubset_iff]
  constructor
  · intro h k hk
    exact h (ULift.up k) hk
  · rintro h ⟨k⟩ hk
    exact h k hk

lemma e_mem {α : Type} {g : Fin 5 → α} {i : α} {k : Fin 5} (hk : g k = i) :
    e k ∈ C.{u} g i := by
  apply memC.mpr
  intro j hj
  rw [e_apply, if_neg (fun h => hj (by simpa only [h] using hk))]

lemma c_span {α : Type} (g : Fin 5 → α) (i : α) :
    Submodule.span ℚ (Set.range fun k : idx.{v} g i => Pi.basisFun ℚ CJ.{u} (ULift.up k.down.val)) = C g i := by
  unfold C Pi.spanSubset
  congr 1
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨ULift.up k.down.val, k.down.property, rfl⟩
  · rintro ⟨⟨k⟩, hk, rfl⟩
    exact ⟨⟨⟨k, hk⟩⟩, rfl⟩

noncomputable def cb {α : Type} (g : Fin 5 → α) (i : α) :
    Module.Basis (idx.{v} g i) ℚ ↥(C.{u} g i) :=
  (Module.Basis.span ((Pi.basisFun ℚ CJ.{u}).linearIndependent.comp
      (fun k : idx.{v} g i => (ULift.up k.down.val : CJ.{u})) (by
        rintro ⟨⟨j, hj⟩⟩ ⟨⟨k, hk⟩⟩ h
        have hh : j = k := congrArg ULift.down h
        subst k
        rfl))).map (LinearEquiv.ofEq _ _ (c_span g i))

lemma cb_val {α : Type} (g : Fin 5 → α) (i : α) (k : idx.{v} g i) :
    (cb g i k : CW.{u}) = e k.down.val := by
  simp [cb, e, Pi.basisFun_apply]

lemma c_internal {α : Type} [DecidableEq α] (g : Fin 5 → α) :
    DirectSum.IsInternal (C.{u} g) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro i
    apply disjoint_iff_inf_le.mpr
    intro x hx
    rw [Submodule.mem_bot]
    funext j
    rcases j with ⟨k⟩
    change x (ULift.up k) = 0
    by_cases h : g k = i
    · have hl : (⨆ j, ⨆ (_ : j ≠ i), C g j) ≤
          LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : CJ.{u} => ℚ) (ULift.up k)) := by
        refine iSup_le fun j => iSup_le fun hj y hy => ?_
        exact memC.mp hy k (h.trans_ne hj.symm)
      exact hl hx.2
    · exact memC.mp hx.1 k h
  · apply (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun ℚ CJ.{u})).mpr
    rintro ⟨k⟩
    rw [Pi.basisFun_apply]
    exact (le_iSup (C g) (g k)) (e_mem (g := g) rfl)

def gv (k : Fin 5) : ℤ := if k.val < 3 then 1 else 0

def gx (k : Fin 5) : Fin 3 := if k.val < 2 then 0 else if k.val = 2 then 1 else 2

def cd : CW.{u} →ₗ[ℚ] CW.{u} where
  toFun x j := if j.down = 0 then x (ULift.up 3) else if j.down = 1 then x (ULift.up 4)
    else if j.down = 2 then x (ULift.up 3) + x (ULift.up 4) else 0
  map_add' x y := by
    funext j
    rcases j with ⟨j⟩
    fin_cases j <;> simp <;> ring
  map_smul' a x := by
    funext j
    rcases j with ⟨j⟩
    fin_cases j <;> simp <;> ring

lemma cda (x : CW.{u}) (k : Fin 5) :
    cd x (ULift.up k) = if k = 0 then x (ULift.up 3) else if k = 1 then x (ULift.up 4)
      else if k = 2 then x (ULift.up 3) + x (ULift.up 4) else 0 := rfl

lemma cd_zero_of (x : CW.{u}) (h3 : x (ULift.up 3) = 0) (h4 : x (ULift.up 4) = 0) : cd x = 0 := by
  funext j
  rcases j with ⟨k⟩
  simp [cda, h3, h4]

lemma cd_e3 : cd (e 3 : CW.{u}) = e 0 + e 2 := by
  funext j
  rcases j with ⟨k⟩
  fin_cases k <;> norm_num [cda, Pi.add_apply, Fin.ext_iff]

lemma cd_e4 : cd (e 4 : CW.{u}) = e 1 + e 2 := by
  funext j
  rcases j with ⟨k⟩
  fin_cases k <;> norm_num [cda, Pi.add_apply, Fin.ext_iff]

lemma cd_on_x (x : CW.{u}) (j : Fin 3) (hj : j ≠ 2) (hx : x ∈ C gx j) : cd x = 0 := by
  apply cd_zero_of
  · exact memC.mp hx 3 (show gx 3 ≠ j from Ne.symm hj)
  · exact memC.mp hx 4 (show gx 4 ≠ j from Ne.symm hj)

lemma c_adm : Admissible (ι := idx.{v} gv) (κ := idx.{w} gx)
    1 (C.{u} gv) (C gx) cd (cb gv) (cb gx) := by
  refine ⟨c_internal gv, c_internal gx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    funext j
    rcases j with ⟨k⟩
    apply memC.mp hx k
    unfold gv
    split <;> omega
  · apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    funext j
    rcases j with ⟨k⟩
    change x (ULift.up k) = 0
    have hv : x ∈ C gv 1 := hx.1
    have hs : x ∈ C gx 2 := hx.2
    fin_cases k
    · exact memC.mp hs 0 (by decide)
    · exact memC.mp hs 1 (by decide)
    · exact memC.mp hs 2 (by decide)
    · exact memC.mp hv 3 (by decide)
    · exact memC.mp hv 4 (by decide)
  · apply LinearMap.ext
    intro x
    change cd (cd x) = 0
    apply cd_zero_of <;> rfl
  · intro i y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    by_cases h : i = 0
    · subst i
      apply memC.mpr
      intro k hk
      fin_cases k <;> (try norm_num [gv] at hk) <;> norm_num [cda, Fin.ext_iff]
    · rw [cd_zero_of x (memC.mp hx 3 (show gv 3 ≠ i from Ne.symm h))
        (memC.mp hx 4 (show gv 4 ≠ i from Ne.symm h))]
      exact Submodule.zero_mem _
  · intro i hi hi' k
    have ih : i = 0 := by omega
    subst i
    rw [cb_val]
    rcases k with ⟨⟨k, hk⟩⟩
    change cd (e k) ≠ 0
    fin_cases k
    · exact False.elim ((by decide : gv 0 ≠ 0) hk)
    · exact False.elim ((by decide : gv 1 ≠ 0) hk)
    · exact False.elim ((by decide : gv 2 ≠ 0) hk)
    · change cd (e 3) ≠ 0
      intro he
      have hh := congrFun he (ULift.up 0)
      norm_num [cd_e3, Pi.add_apply, Fin.ext_iff] at hh
    · change cd (e 4) ≠ 0
      intro he
      have hh := congrFun he (ULift.up 1)
      norm_num [cd_e4, Pi.add_apply, Fin.ext_iff] at hh
  · intro i hi hi' j hj y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    rw [cd_on_x x j hj hx.2]
    exact Submodule.zero_mem _
  · intro k
    simp only [cb_val]
    rcases k with ⟨⟨k, hk⟩⟩
    change gx k = 2 at hk
    fin_cases k
    · exact False.elim ((by decide : gx 0 ≠ 2) hk)
    · exact False.elim ((by decide : gx 1 ≠ 2) hk)
    · exact False.elim ((by decide : gx 2 ≠ 2) hk)
    · refine ⟨0, by norm_num, by norm_num, e_mem (show gv 3 = 0 by decide),
        ⟨⟨0, by decide⟩⟩, ⟨⟨2, by decide⟩⟩, 1, 1, by norm_num, by norm_num, ?_⟩
      norm_num [cb_val]
      exact cd_e3
    · refine ⟨0, by norm_num, by norm_num, e_mem (show gv 4 = 0 by decide),
        ⟨⟨1, by decide⟩⟩, ⟨⟨2, by decide⟩⟩, 1, 1, by norm_num, by norm_num, ?_⟩
      norm_num [cb_val]
      exact cd_e4

lemma c_b1 : (C.{u} gv 0 ⊓ C gx 0).map cd = ⊥ := by
  apply le_antisymm _ bot_le
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  rw [cd_on_x x 0 (by decide) hx.2]
  exact Submodule.zero_mem _

end OMA.S_mo_313306

open OMA.S_mo_313306

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313306.main) := by
  intro h
  have H := (h CW (idx gv) (idx gx)).1 1 (C gv) (C gx) cd (cb gv) (cb gx) c_adm 1 (by norm_num) (by norm_num)
  change Module.finrank ℚ ↥((C gv 0).map cd ⊓ ((C gv 1 ⊓ C gx 0) ⊓ LinearMap.ker cd)) =
    Module.finrank ℚ ↥((C gv 0 ⊓ C gx 0).map cd) at H
  rw [c_b1, finrank_bot, Submodule.finrank_eq_zero] at H
  have hmem : (e 0 - e 1) ∈ (C gv 0).map cd ⊓ ((C gv 1 ⊓ C gx 0) ⊓ LinearMap.ker cd) := by
    refine ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · apply Submodule.mem_map.mpr
      refine ⟨e 3 - e 4, Submodule.sub_mem _ (e_mem (by decide)) (e_mem (by decide)), ?_⟩
      rw [map_sub, cd_e3, cd_e4, add_sub_add_right_eq_sub]
    · exact Submodule.sub_mem _ (e_mem (by decide)) (e_mem (by decide))
    · exact Submodule.sub_mem _ (e_mem (by decide)) (e_mem (by decide))
    · apply LinearMap.mem_ker.mpr
      apply cd_zero_of <;> norm_num [Pi.sub_apply, Fin.ext_iff]
  rw [H, Submodule.mem_bot] at hmem
  have hz := congrFun hmem (ULift.up 0)
  norm_num [Pi.sub_apply] at hz
