import OMAStatements.S_mo_156682

namespace Src.S_mo_156682

def Claim : Prop :=
    ∃ (G : Type) (grp : Group G),
      letI := grp
      Finite G ∧ IsSimpleGroup G ∧
        ∃ x : G,
          orderOf x = 8 ∧
          IsConj (x ^ (2 : ℕ)) (x ^ (-2 : ℤ)) ∧
          ¬ IsConj x (x ^ (3 : ℕ)) ∧
          ¬ IsConj x (x ^ (5 : ℕ)) ∧
          ¬ IsConj x (x ^ (7 : ℕ))

end Src.S_mo_156682

open Matrix Matrix.SpecialLinearGroup

variable {ι F : Type*} [Field F] [DecidableEq ι] [Fintype ι]

lemma diag2n_decompose {i j : ι} (hij : i ≠ j) (a : F) (ha : a ≠ 0) :
    diag2n hij a ha = SpecialLinearGroup.transvection hij a *
      SpecialLinearGroup.transvection hij.symm (- a⁻¹) *
      SpecialLinearGroup.transvection hij a *
      SpecialLinearGroup.transvection hij (-1) *
      SpecialLinearGroup.transvection hij.symm 1 *
      SpecialLinearGroup.transvection hij (-1) := by
  apply Subtype.ext
  change diagonal (fun k => if k = i then a else if k = j then a⁻¹ else 1) =
    (1 + single i j a) * (1 + single j i (-a⁻¹)) * (1 + single i j a) *
      (1 + single i j (-1)) * (1 + single j i 1) * (1 + single i j (-1))
  simp only [mul_add, add_mul, one_mul, mul_one, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ hij, single_mul_single_of_ne _ _ _ _ hij.symm,
    add_zero, zero_add]
  have hji : j ≠ i := Ne.symm hij
  ext k l
  by_cases hk : k = i
  · subst k
    by_cases hl : l = i
    · subst l
      simp [hij, hji, ha, Matrix.one_apply, single_apply, diagonal_apply]
    · by_cases hlj : l = j
      · subst l
        simp [hij, hji, ha, Matrix.one_apply, single_apply, diagonal_apply]
      · have hil : i ≠ l := fun h => hl h.symm
        have hjl : j ≠ l := fun h => hlj h.symm
        simp [hil, hjl, ha, Matrix.one_apply, single_apply, diagonal_apply]
  · by_cases hki : k = j
    · subst k
      by_cases hl : l = i
      · subst l
        simp [hij, hji, ha, Matrix.one_apply, single_apply, diagonal_apply]
      · by_cases hlj : l = j
        · subst l
          simp [hij, hji, ha, Matrix.one_apply, single_apply, diagonal_apply]
        · have hil : i ≠ l := fun h => hl h.symm
          have hjl : j ≠ l := fun h => hlj h.symm
          simp [hil, hjl, hij, hji, ha, Matrix.one_apply, single_apply, diagonal_apply]
    · have hik : i ≠ k := fun h => hk h.symm
      have hjk : j ≠ k := fun h => hki h.symm
      by_cases hl : l = i
      · subst l
        simp [hk, hki, hik, hjk, hij, hji, ha, Matrix.one_apply, single_apply, diagonal_apply]
      · by_cases hlj : l = j
        · subst l
          simp [hk, hki, hik, hjk, hij, hji, ha, Matrix.one_apply, single_apply, diagonal_apply]
        · by_cases hkl : k = l
          · subst l
            simp [hk, hki, hik, hjk, ha, Matrix.one_apply, single_apply, diagonal_apply]
          · simp [hk, hki, hik, hjk, hkl, ha, Matrix.one_apply, single_apply, diagonal_apply]

open scoped LinearAlgebra.Projectivization

section Generation

variable {ι F : Type*} [Field F] [DecidableEq ι] [Fintype ι] [Nontrivial ι]

/-- A transvection `transvection hij b` lies in `lineStab (span F {Pi.single i 1})`. -/
lemma transvection_mem_lineStab {i j : ι} (hij : i ≠ j) (b : F) :
    SpecialLinearGroup.transvection hij b ∈
      SpecialLinearGroup.lineStab (Submodule.span F {(Pi.single i (1 : F) : ι → F)}) :=
  fun w ↦ Submodule.mem_span_singleton.2 ⟨b * w j, by simp [mul_smul,
    Matrix.SpecialLinearGroup.smul_def, Matrix.SpecialLinearGroup.transvection_coe,
    add_smul, Matrix.single_mulVec_eq]⟩

lemma transvection_mem_iSup_lineStab {i j : ι} (hij : i ≠ j) (b : F) :
    SpecialLinearGroup.transvection hij b ∈
      ⨆ p : ℙ F (ι → F), SpecialLinearGroup.lineStab p.submodule := by
  have hsub : SpecialLinearGroup.lineStab (Submodule.span F {(Pi.single i (1 : F) : ι → F)}) ≤
      ⨆ p : ℙ F (ι → F), SpecialLinearGroup.lineStab p.submodule := by
    rw [← Projectivization.submodule_mk (K := F) _
      (Pi.single_ne_zero_iff.2 (one_ne_zero : (1 : F) ≠ 0))]
    exact le_iSup_iff.2 fun b hb => hb _
  exact hsub (transvection_mem_lineStab hij b)

lemma diag2n_mem_iSup_lineStab {i j : ι} (hij : i ≠ j) (a : F) (ha : a ≠ 0) :
    SpecialLinearGroup.diag2n hij a ha ∈
      ⨆ p : ℙ F (ι → F), SpecialLinearGroup.lineStab p.submodule := by
  rw [diag2n_decompose hij a ha]
  exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem
    (transvection_mem_iSup_lineStab hij a)
    (transvection_mem_iSup_lineStab hij.symm (-a⁻¹)))
    (transvection_mem_iSup_lineStab hij a))
    (transvection_mem_iSup_lineStab hij (-1)))
    (transvection_mem_iSup_lineStab hij.symm 1))
    (transvection_mem_iSup_lineStab hij (-1))

lemma iSup_lineStab_eq_top :
    (⨆ p : ℙ F (ι → F), SpecialLinearGroup.lineStab p.submodule) =
      (⊤ : Subgroup (SpecialLinearGroup ι F)) := by
  refine le_antisymm le_top fun M _ ↦ ?_
  exact SpecialLinearGroup.diagonal_transvection_induction'
    (fun M ↦ M ∈ ⨆ p : ℙ F (ι → F), SpecialLinearGroup.lineStab p.submodule) M
    (fun i j hij c hc ↦ diag2n_mem_iSup_lineStab hij c hc)
    (fun i j hij a ↦ transvection_mem_iSup_lineStab hij a)
    (fun A B hA hB ↦ mul_mem hA hB)

/-- The Iwasawa generator property for PSL. -/
lemma PSL_iSup_iwasawaT_eq_top :
    iSup (PSL.iwasawaT (F := F) (ι := ι)) = ⊤ := by
  have step1 : iSup (PSL.iwasawaT (F := F) (ι := ι)) =
      Subgroup.map (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup ι F)))
        (⨆ p : ℙ F (ι → F), SpecialLinearGroup.lineStab p.submodule) := by
    rw [Subgroup.map_iSup]
  rw [step1, iSup_lineStab_eq_top]
  exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)

end Generation

section Perfect

variable {ι F : Type*} [Field F] [DecidableEq ι] [Fintype ι]

open scoped commutatorElement

lemma transvection_commutator {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j)
    (c : F) :
    ⁅SpecialLinearGroup.transvection hik c, SpecialLinearGroup.transvection hkj 1⁆ =
      SpecialLinearGroup.transvection hij c := by
  rw [commutatorElement_def, SpecialLinearGroup.transvection_inv hik c,
    SpecialLinearGroup.transvection_inv hkj 1]
  apply Subtype.ext
  change (1 + single i k c) * (1 + single k j 1) * (1 + single i k (-c)) *
      (1 + single k j (-1)) = 1 + single i j c
  simp only [mul_add, add_mul, one_mul, mul_one, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ hik.symm, single_mul_single_of_ne _ _ _ _ hij.symm,
    single_mul_single_of_ne _ _ _ _ hkj.symm, add_zero, zero_add]
  have hji : j ≠ i := Ne.symm hij
  have hki : k ≠ i := Ne.symm hik
  have hjk : j ≠ k := Ne.symm hkj
  ext p q
  by_cases hp : p = i
  · subst p
    by_cases hq : q = j
    · subst q
      simp [hij, hji, hik, hki, hkj, hjk, Matrix.one_apply, single_apply]
    · by_cases hqk : q = k
      · subst q
        simp [hij, hji, hik, hki, hkj, hjk, Matrix.one_apply, single_apply]
      · by_cases hqi : q = i
        · subst q
          simp [hij, hji, hik, hki, hkj, hjk, Matrix.one_apply, single_apply]
        · have hiq : i ≠ q := fun h => hqi h.symm
          have hjq : j ≠ q := fun h => hq h.symm
          have hkq : k ≠ q := fun h => hqk h.symm
          simp [hiq, hjq, hkq, Matrix.one_apply, single_apply]
  · by_cases hpk : p = k
    · subst p
      by_cases hq : q = j
      · subst q
        simp [hij, hji, hik, hki, hkj, hjk, Matrix.one_apply, single_apply]
      · by_cases hqk : q = k
        · subst q
          simp [hij, hji, hik, hki, hkj, hjk, Matrix.one_apply, single_apply]
        · have hjq : j ≠ q := fun h => hq h.symm
          have hkq : k ≠ q := fun h => hqk h.symm
          simp [hik, hki, hjq, hkq, Matrix.one_apply, single_apply]
    · have hip : i ≠ p := fun h => hp h.symm
      have hkp : k ≠ p := fun h => hpk h.symm
      by_cases hq : q = j
      · subst q
        by_cases hpj : p = j
        · subst p
          simp [hij, hji, hik, hki, hkj, hjk, Matrix.one_apply, single_apply]
        · simp [hp, hpk, hip, hkp, hpj, Matrix.one_apply, single_apply]
      · by_cases hqk : q = k
        · subst q
          simp [hp, hpk, hip, hkp, Matrix.one_apply, single_apply]
        · by_cases hpq : p = q
          · subst q
            simp [hp, hpk, hip, hkp, Matrix.one_apply, single_apply]
          · simp [hp, hpk, hip, hkp, hpq, Matrix.one_apply, single_apply]

lemma exists_third (h3 : 3 ≤ Fintype.card ι) (i j : ι) :
    ∃ k : ι, k ≠ i ∧ k ≠ j := by
  have hcard : ({i, j} : Finset ι).card < Fintype.card ι := by
    have hle : ({i, j} : Finset ι).card ≤ 2 :=
      (Finset.card_insert_le i {j}).trans (by simp)
    exact lt_of_le_of_lt hle (lt_of_lt_of_le (by norm_num) h3)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨k, fun h => hk ?_, fun h => hk ?_⟩
  · exact h.symm ▸ Finset.mem_insert_self i {j}
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j) |> fun hm => h.symm ▸ hm

lemma transvection_mem_commutator' (h3 : 3 ≤ Fintype.card ι) {i j : ι} (hij : i ≠ j)
    (c : F) :
    SpecialLinearGroup.transvection hij c ∈ commutator (SpecialLinearGroup ι F) := by
  obtain ⟨k, hki, hkj⟩ := exists_third h3 i j
  have hik : i ≠ k := fun h => hki h.symm
  rw [← transvection_commutator hij hik hkj c]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

lemma diag2n_mem_commutator (h3 : 3 ≤ Fintype.card ι) {i j : ι} (hij : i ≠ j)
    (a : F) (ha : a ≠ 0) :
    SpecialLinearGroup.diag2n hij a ha ∈ commutator (SpecialLinearGroup ι F) := by
  rw [diag2n_decompose hij a ha]
  exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem
    (transvection_mem_commutator' h3 hij a)
    (transvection_mem_commutator' h3 hij.symm (-a⁻¹)))
    (transvection_mem_commutator' h3 hij a))
    (transvection_mem_commutator' h3 hij (-1)))
    (transvection_mem_commutator' h3 hij.symm 1))
    (transvection_mem_commutator' h3 hij (-1))

lemma SL_isPerfect (h3 : 3 ≤ Fintype.card ι) :
    Group.IsPerfect (SpecialLinearGroup ι F) := ⟨by
  haveI : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1
    (lt_of_lt_of_le (by norm_num) h3)
  apply eq_top_iff.2
  intro M _
  exact SpecialLinearGroup.diagonal_transvection_induction'
    (fun M ↦ M ∈ commutator (SpecialLinearGroup ι F)) M
    (fun i j hij c hc ↦ diag2n_mem_commutator h3 hij c hc)
    (fun i j hij a ↦ transvection_mem_commutator' h3 hij a)
    (fun A B hA hB ↦ mul_mem hA hB)⟩

lemma PSL_isPerfect (h3 : 3 ≤ Fintype.card ι) :
    Group.IsPerfect (Matrix.ProjectiveSpecialLinearGroup ι F) := by
  have := SL_isPerfect (F := F) h3
  infer_instance

lemma PSL_commutator_eq_top (h3 : 3 ≤ Fintype.card ι) :
    commutator (Matrix.ProjectiveSpecialLinearGroup ι F) = ⊤ :=
  (PSL_isPerfect h3).commutator_eq_top

end Perfect

section Simple

variable {ι F : Type*} [Field F] [DecidableEq ι] [Fintype ι] [Nontrivial ι]

/-- `PSL ι F` is nontrivial whenever `ι` has at least two elements. -/
instance PSL_nontrivial' :
    Nontrivial (Matrix.ProjectiveSpecialLinearGroup ι F) := by
  obtain ⟨i₁, i₂, hij⟩ := exists_pair_ne ι
  set g : SpecialLinearGroup ι F := SpecialLinearGroup.transvection hij 1
  refine ⟨⟨(QuotientGroup.mk g : Matrix.ProjectiveSpecialLinearGroup ι F),
    1, fun h ↦ one_ne_zero (α := F) ?_⟩⟩
  rwa [QuotientGroup.eq_one_iff, SpecialLinearGroup.transvection_mem_center_iff] at h

open MulAction

/-- The Iwasawa structure on PSL. -/
noncomputable abbrev PSL_Iwasawa :
    IwasawaStructure (Matrix.ProjectiveSpecialLinearGroup ι F) (ℙ F (ι → F)) where
  T := PSL.iwasawaT
  is_comm p := by
    have hSL : IsMulCommutative (SpecialLinearGroup.lineStab p.submodule) := by
      rw [← Projectivization.mk_rep p, Projectivization.submodule_mk]
      exact SpecialLinearGroup.lineStab_isMulCommutative_of_span p.rep p.rep_nonzero
    exact Subgroup.map_isMulCommutative _ _
  is_conj g p := by
    obtain ⟨g_SL, rfl⟩ := QuotientGroup.mk_surjective g
    rw [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]
    change Subgroup.map _ _ = _
    rw [PSL.smul_submodule, SpecialLinearGroup.lineStab_smul,
      PSL.iwasawaT_map_conj]
  is_generator := PSL_iSup_iwasawaT_eq_top

theorem PSL_isSimpleGroup (h3 : 3 ≤ Fintype.card ι) :
    IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup ι F) :=
  MulAction.IwasawaStructure.isSimpleGroup
    (PSL_commutator_eq_top h3) PSL_Iwasawa inferInstance

end Simple

section F9

open Polynomial

noncomputable abbrev F9poly : (ZMod 3)[X] := X ^ 2 + 1

lemma F9poly_irreducible : Irreducible F9poly := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have h : F9poly.natDegree = 2 := by
      have : F9poly = X ^ 2 + C 1 := by simp [F9poly]
      rw [this, natDegree_X_pow_add_C]
    simp [h]
  · intro x
    have hlt : x.val < 3 := ZMod.val_lt x
    have hcases : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
    have hx0 : (0 : ZMod 3).val = 0 := rfl
    have hx1 : (1 : ZMod 3).val = 1 := ZMod.val_cast_of_lt (by norm_num)
    have hx2 : (2 : ZMod 3).val = 2 := ZMod.val_cast_of_lt (by norm_num)
    rcases hcases with h | h | h
    · have hx : x = 0 := ZMod.val_injective 3 (h.trans hx0.symm)
      subst x
      dsimp [IsRoot, F9poly]
      rw [eval_add, eval_pow, eval_X, eval_one]
      decide
    · have hx : x = 1 := ZMod.val_injective 3 (h.trans hx1.symm)
      subst x
      dsimp [IsRoot, F9poly]
      rw [eval_add, eval_pow, eval_X, eval_one]
      decide
    · have hx : x = 2 := ZMod.val_injective 3 (h.trans hx2.symm)
      subst x
      dsimp [IsRoot, F9poly]
      rw [eval_add, eval_pow, eval_X, eval_one]
      decide

instance F9poly_fact : Fact (Irreducible F9poly) := ⟨F9poly_irreducible⟩

abbrev F9 := AdjoinRoot F9poly

instance F9_charP : CharP F9 3 :=
  charP_of_injective_algebraMap (R := ZMod 3) (A := F9)
    (by rw [AdjoinRoot.algebraMap_eq]; exact AdjoinRoot.coe_injective') 3

end F9

section Zeta

open Polynomial

noncomputable abbrev zeta : F9 := 1 + AdjoinRoot.root F9poly

lemma root_sq : (AdjoinRoot.root F9poly) ^ 2 = -1 := by
  have hroot : (AdjoinRoot.root F9poly) ^ 2 + 1 = 0 := by
    have h := AdjoinRoot.aeval_eq (R := ZMod 3) (f := F9poly) F9poly
    rw [AdjoinRoot.mk_self] at h
    have h2 : aeval (AdjoinRoot.root F9poly) F9poly =
        (AdjoinRoot.root F9poly) ^ 2 + 1 := by
      dsimp [F9poly]
      rw [map_add, aeval_X_pow, aeval_one]
    rw [h2] at h
    exact h
  calc (AdjoinRoot.root F9poly) ^ 2 = (AdjoinRoot.root F9poly ^ 2 + 1) - 1 := by ring
    _ = 0 - 1 := by rw [hroot]
    _ = -1 := zero_sub _

lemma three_eq_zero : (3 : F9) = 0 := by
  have h := CharP.cast_eq_zero F9 3
  simpa using h

lemma two_eq_neg_one : (2 : F9) = -1 := by
  calc (2 : F9) = 3 - 1 := by norm_num
    _ = 0 - 1 := by rw [three_eq_zero]
    _ = -1 := zero_sub _

lemma zeta_sq : zeta ^ 2 = 2 * AdjoinRoot.root F9poly := by
  calc zeta ^ 2 = (AdjoinRoot.root F9poly ^ 2 + 1) + 2 * AdjoinRoot.root F9poly := by
        simp [zeta]
        ring
    _ = 0 + 2 * AdjoinRoot.root F9poly := by
        have hroot : (AdjoinRoot.root F9poly) ^ 2 + 1 = 0 := by
          calc (AdjoinRoot.root F9poly) ^ 2 + 1 = -1 + 1 := by rw [root_sq]
            _ = 0 := neg_add_cancel 1
        rw [hroot]
    _ = 2 * AdjoinRoot.root F9poly := zero_add _

lemma zeta_four : zeta ^ 4 = -1 := by
  calc zeta ^ 4 = (zeta ^ 2) ^ 2 := by ring
    _ = (2 * AdjoinRoot.root F9poly) ^ 2 := by rw [zeta_sq]
    _ = (-1 * AdjoinRoot.root F9poly) ^ 2 := by rw [two_eq_neg_one]
    _ = AdjoinRoot.root F9poly ^ 2 := by ring
    _ = -1 := root_sq

lemma zeta_four_ne_one : zeta ^ 4 ≠ 1 := by
  haveI : Fact (2 < 3) := ⟨by norm_num⟩
  rw [zeta_four]
  exact CharP.neg_one_ne_one F9 3

lemma zeta_eight : zeta ^ 8 = 1 := by
  calc zeta ^ 8 = (zeta ^ 4) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [zeta_four]
    _ = 1 := by simp

lemma zeta_order : orderOf zeta = 8 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime_pow (p := 2) (n := 2)
  · simpa using zeta_four_ne_one
  · simpa using zeta_eight

end Zeta

section Numeral

lemma natCast_eq_of_mod {a b : ℕ} (h : a % 3 = b) : (a : F9) = b := by
  have hmod := CharP.cast_eq_mod (R := F9) (p := 3) a
  rw [h] at hmod
  exact hmod

end Numeral

section Powers

open Polynomial

lemma neg_two_eq_one : (-2 : F9) = 1 := by
  have h : ((2 : ℕ) : F9) = 2 := by simp
  calc (-2 : F9) = -(2 : F9) := by simp
    _ = -(-1) := by rw [two_eq_neg_one]
    _ = 1 := neg_neg 1

lemma neg_one_eq_two : (-1 : F9) = 2 := two_eq_neg_one.symm

lemma zeta_three : zeta ^ 3 = 1 + 2 * AdjoinRoot.root F9poly := by
  calc zeta ^ 3 = zeta * zeta ^ 2 := by ring
    _ = (1 + AdjoinRoot.root F9poly) * (2 * AdjoinRoot.root F9poly) := by rw [zeta_sq]
    _ = 2 * AdjoinRoot.root F9poly + 2 * AdjoinRoot.root F9poly ^ 2 := by ring
    _ = 2 * AdjoinRoot.root F9poly + 2 * (-1) := by rw [root_sq]
    _ = 2 * AdjoinRoot.root F9poly + 1 := by
        have h22 : (2 : F9) * (-1) = 1 := by rw [two_eq_neg_one]; simp
        rw [h22]
    _ = 1 + 2 * AdjoinRoot.root F9poly := by ring

lemma zeta_five : zeta ^ 5 = 2 + 2 * AdjoinRoot.root F9poly := by
  calc zeta ^ 5 = zeta * zeta ^ 4 := by ring
    _ = (1 + AdjoinRoot.root F9poly) * (-1) := by rw [zeta_four]
    _ = (-1) + (-1) * AdjoinRoot.root F9poly := by ring
    _ = 2 + 2 * AdjoinRoot.root F9poly := by rw [neg_one_eq_two]

lemma zeta_six : zeta ^ 6 = AdjoinRoot.root F9poly := by
  calc zeta ^ 6 = zeta ^ 4 * zeta ^ 2 := by ring
    _ = (-1) * (2 * AdjoinRoot.root F9poly) := by rw [zeta_four, zeta_sq]
    _ = (-2) * AdjoinRoot.root F9poly := by ring
    _ = 1 * AdjoinRoot.root F9poly := by rw [neg_two_eq_one]
    _ = AdjoinRoot.root F9poly := one_mul _

lemma zeta_seven : zeta ^ 7 = 2 + AdjoinRoot.root F9poly := by
  calc zeta ^ 7 = zeta * zeta ^ 6 := by ring
    _ = (1 + AdjoinRoot.root F9poly) * AdjoinRoot.root F9poly := by rw [zeta_six]
    _ = AdjoinRoot.root F9poly + AdjoinRoot.root F9poly ^ 2 := by ring
    _ = AdjoinRoot.root F9poly + (-1) := by rw [root_sq]
    _ = (-1) + AdjoinRoot.root F9poly := by ring
    _ = 2 + AdjoinRoot.root F9poly := by rw [neg_one_eq_two]

lemma zeta_nine : zeta ^ 9 = zeta := by
  calc zeta ^ 9 = zeta ^ 8 * zeta := by ring
    _ = 1 * zeta := by rw [zeta_eight]
    _ = zeta := one_mul _

lemma zeta_ten : zeta ^ 10 = zeta ^ 2 := by
  calc zeta ^ 10 = zeta ^ 8 * zeta ^ 2 := by ring
    _ = 1 * zeta ^ 2 := by rw [zeta_eight]
    _ = zeta ^ 2 := one_mul _

lemma zeta_fourteen : zeta ^ 14 = zeta ^ 6 := by
  calc zeta ^ 14 = zeta ^ 8 * zeta ^ 6 := by ring
    _ = 1 * zeta ^ 6 := by rw [zeta_eight]
    _ = zeta ^ 6 := one_mul _

lemma zeta_fifteen : zeta ^ 15 = zeta ^ 7 := by
  calc zeta ^ 15 = zeta ^ 8 * zeta ^ 7 := by ring
    _ = 1 * zeta ^ 7 := by rw [zeta_eight]
    _ = zeta ^ 7 := one_mul _

lemma zeta_twentyone : zeta ^ 21 = zeta ^ 5 := by
  calc zeta ^ 21 = (zeta ^ 8) ^ 2 * zeta ^ 5 := by ring
    _ = 1 ^ 2 * zeta ^ 5 := by rw [zeta_eight]
    _ = zeta ^ 5 := by simp

end Powers

section XMatrix

open Matrix

noncomputable abbrev xdiag : Fin 5 → F9 := ![1, zeta, zeta ^ 2, zeta ^ 2, zeta ^ 3]

lemma xdiag_det : (Matrix.diagonal xdiag).det = 1 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_five]
  simp only [xdiag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons]
  calc (1 : F9) * zeta * zeta ^ 2 * zeta ^ 2 * zeta ^ 3 = zeta ^ 8 := by ring
    _ = 1 := zeta_eight

noncomputable abbrev x : SpecialLinearGroup (Fin 5) F9 :=
  ⟨Matrix.diagonal xdiag, xdiag_det⟩

lemma x_coe : (x : Matrix (Fin 5) (Fin 5) F9) = Matrix.diagonal xdiag := rfl

lemma trace_x : Matrix.trace (x : Matrix (Fin 5) (Fin 5) F9) =
    AdjoinRoot.root F9poly := by
  rw [x_coe, Matrix.trace_diagonal]
  simp only [xdiag, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.tail_cons]
  rw [zeta_sq, zeta_three]
  have h7 : (7 : F9) = 1 := natCast_eq_of_mod (by norm_num)
  have h3 := three_eq_zero
  calc (1 : F9) + (1 + AdjoinRoot.root F9poly) + 2 * AdjoinRoot.root F9poly +
        2 * AdjoinRoot.root F9poly + (1 + 2 * AdjoinRoot.root F9poly)
      = (3 : F9) + 7 * AdjoinRoot.root F9poly := by ring
    _ = 0 + 1 * AdjoinRoot.root F9poly := by rw [h3, h7]
    _ = AdjoinRoot.root F9poly := by simp

end XMatrix

section XTraces

open Matrix

lemma trace_x_pow (k : ℕ) :
    Matrix.trace ((x ^ k : SpecialLinearGroup (Fin 5) F9).1) = ∑ i, (xdiag i) ^ k := by
  change Matrix.trace ((x : Matrix (Fin 5) (Fin 5) F9) ^ k) = _
  rw [x_coe, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp

lemma trace_x_three : Matrix.trace ((x ^ 3 : SpecialLinearGroup (Fin 5) F9).1) =
    2 * AdjoinRoot.root F9poly := by
  rw [trace_x_pow]
  simp only [xdiag, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.tail_cons]
  have hsq3 : (zeta ^ 2) ^ 3 = zeta ^ 6 := by rw [← pow_mul]
  have hcube3 : (zeta ^ 3) ^ 3 = zeta ^ 9 := by rw [← pow_mul]
  rw [one_pow, hsq3, hcube3, zeta_six, zeta_nine, zeta_three]
  dsimp [zeta]
  have h5 : (5 : F9) = 2 := natCast_eq_of_mod (by norm_num)
  calc (1 : F9) + (1 + 2 * AdjoinRoot.root F9poly) + AdjoinRoot.root F9poly +
        AdjoinRoot.root F9poly + (1 + AdjoinRoot.root F9poly)
      = 3 + 5 * AdjoinRoot.root F9poly := by ring
    _ = 0 + 2 * AdjoinRoot.root F9poly := by rw [three_eq_zero, h5]
    _ = 2 * AdjoinRoot.root F9poly := zero_add _

end XTraces

section XTraces2

open Matrix

lemma trace_x_five : Matrix.trace ((x ^ 5 : SpecialLinearGroup (Fin 5) F9).1) =
    2 + AdjoinRoot.root F9poly := by
  rw [trace_x_pow]
  simp only [xdiag, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.tail_cons]
  have hsq5 : (zeta ^ 2) ^ 5 = zeta ^ 10 := by rw [← pow_mul]
  have hcube5 : (zeta ^ 3) ^ 5 = zeta ^ 15 := by rw [← pow_mul]
  rw [one_pow, hsq5, hcube5, zeta_ten, zeta_fifteen, zeta_sq, zeta_five, zeta_seven]
  have h7 : (7 : F9) = 1 := natCast_eq_of_mod (by norm_num)
  have h5 : (5 : F9) = 2 := natCast_eq_of_mod (by norm_num)
  calc (1 : F9) + (2 + 2 * AdjoinRoot.root F9poly) + 2 * AdjoinRoot.root F9poly +
        2 * AdjoinRoot.root F9poly + (2 + AdjoinRoot.root F9poly)
      = 5 + 7 * AdjoinRoot.root F9poly := by ring
    _ = 2 + 1 * AdjoinRoot.root F9poly := by rw [h5, h7]
    _ = 2 + AdjoinRoot.root F9poly := by simp

lemma trace_x_seven : Matrix.trace ((x ^ 7 : SpecialLinearGroup (Fin 5) F9).1) =
    2 + 2 * AdjoinRoot.root F9poly := by
  rw [trace_x_pow]
  simp only [xdiag, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.tail_cons]
  have hsq7 : (zeta ^ 2) ^ 7 = zeta ^ 14 := by rw [← pow_mul]
  have hcube7 : (zeta ^ 3) ^ 7 = zeta ^ 21 := by rw [← pow_mul]
  rw [one_pow, hsq7, hcube7, zeta_fourteen, zeta_twentyone, zeta_six, zeta_five, zeta_seven]
  have h5 : (5 : F9) = 2 := natCast_eq_of_mod (by norm_num)
  calc (1 : F9) + (2 + AdjoinRoot.root F9poly) + AdjoinRoot.root F9poly +
        AdjoinRoot.root F9poly + (2 + 2 * AdjoinRoot.root F9poly)
      = 5 + 5 * AdjoinRoot.root F9poly := by ring
    _ = 2 + 2 * AdjoinRoot.root F9poly := by rw [h5]

end XTraces2

section TraceDistinct

lemma root_ne_zero : AdjoinRoot.root F9poly ≠ 0 := by
  intro h
  have hsq : (AdjoinRoot.root F9poly) ^ 2 = 0 := by rw [h]; simp
  rw [root_sq] at hsq
  exact (neg_ne_zero.mpr one_ne_zero) hsq

lemma two_ne_zero_F9 : (2 : F9) ≠ 0 := by
  rw [two_eq_neg_one]
  exact neg_ne_zero.mpr one_ne_zero

lemma trace_x_ne_trace_x_three :
    Matrix.trace (x : Matrix (Fin 5) (Fin 5) F9) ≠
      Matrix.trace ((x ^ 3 : SpecialLinearGroup (Fin 5) F9).1) := by
  rw [trace_x, trace_x_three]
  intro h
  have hsub : AdjoinRoot.root F9poly - 2 * AdjoinRoot.root F9poly = 0 :=
    sub_eq_zero.mpr h
  have hmul : (-1 : F9) * AdjoinRoot.root F9poly = 0 := by
    calc (-1 : F9) * AdjoinRoot.root F9poly =
        AdjoinRoot.root F9poly - 2 * AdjoinRoot.root F9poly := by ring
      _ = 0 := hsub
  exact root_ne_zero ((mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr one_ne_zero))

lemma trace_x_ne_trace_x_five :
    Matrix.trace (x : Matrix (Fin 5) (Fin 5) F9) ≠
      Matrix.trace ((x ^ 5 : SpecialLinearGroup (Fin 5) F9).1) := by
  rw [trace_x, trace_x_five]
  intro h
  have h0 : (0 : F9) + AdjoinRoot.root F9poly = 2 + AdjoinRoot.root F9poly := by
    rw [zero_add]
    exact h
  exact two_ne_zero_F9 (add_right_cancel h0).symm

lemma trace_x_ne_trace_x_seven :
    Matrix.trace (x : Matrix (Fin 5) (Fin 5) F9) ≠
      Matrix.trace ((x ^ 7 : SpecialLinearGroup (Fin 5) F9).1) := by
  rw [trace_x, trace_x_seven]
  intro h
  have hsub : AdjoinRoot.root F9poly - 2 * AdjoinRoot.root F9poly = 2 := by
    calc AdjoinRoot.root F9poly - 2 * AdjoinRoot.root F9poly =
        (2 + 2 * AdjoinRoot.root F9poly) - 2 * AdjoinRoot.root F9poly := by rw [← h]
      _ = 2 := by ring
  have hneg : - AdjoinRoot.root F9poly = 2 := by
    calc - AdjoinRoot.root F9poly =
        AdjoinRoot.root F9poly - 2 * AdjoinRoot.root F9poly := by ring
      _ = 2 := hsub
  have hr1 : AdjoinRoot.root F9poly = 1 := by
    calc AdjoinRoot.root F9poly = - (- AdjoinRoot.root F9poly) := by simp
      _ = -2 := by rw [hneg]
      _ = 1 := neg_two_eq_one
  have hrsq : (AdjoinRoot.root F9poly) ^ 2 = 1 := by rw [hr1]; simp
  rw [root_sq] at hrsq
  haveI : Fact (2 < 3) := ⟨by norm_num⟩
  exact (CharP.neg_one_ne_one F9 3) hrsq

end TraceDistinct

section F9Card

open Polynomial

lemma F9poly_monic : F9poly.Monic := by
  have h : F9poly = X ^ 2 + C 1 := by
    dsimp [F9poly]
    simp
  rw [h]
  exact monic_X_pow_add_C _ (by norm_num)

noncomputable instance F9_fintype : Fintype F9 := by
  let pb := AdjoinRoot.powerBasis' F9poly_monic
  exact Fintype.ofEquiv _ pb.basis.repr.toEquiv.symm

lemma F9_card : Fintype.card F9 = 9 := by
  let pb := AdjoinRoot.powerBasis' F9poly_monic
  have h : Fintype.card F9 = Fintype.card (Fin pb.dim →₀ ZMod 3) :=
    Fintype.card_congr pb.basis.repr.toEquiv
  rw [h, Fintype.card_finsupp]
  have hdim : pb.dim = 2 := by
    change F9poly.natDegree = 2
    have hpoly : F9poly = X ^ 2 + C 1 := by
      dsimp [F9poly]
      simp
    rw [hpoly, natDegree_X_pow_add_C]
  rw [hdim]
  simp

end F9Card

section Center

lemma SL_center_eq_bot :
    Subgroup.center (SpecialLinearGroup (Fin 5) F9) = ⊥ := by
  apply eq_bot_iff.mpr
  intro A hA
  obtain ⟨r, hr5, hscalar⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  have hcard5 : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  rw [hcard5] at hr5
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num : (5 : ℕ) ≠ 0)] at hr5
    exact one_ne_zero hr5.symm
  have hr8 : r ^ (Fintype.card F9 - 1) = 1 :=
    FiniteField.pow_card_sub_one_eq_one r hr0
  rw [F9_card] at hr8
  change r ^ 8 = 1 at hr8
  have h25 : r ^ 25 = 1 := by
    calc r ^ 25 = (r ^ 5) ^ 5 := by ring
      _ = 1 ^ 5 := by rw [hr5]
      _ = 1 := one_pow _
  have h24 : r ^ 24 = 1 := by
    calc r ^ 24 = (r ^ 8) ^ 3 := by ring
      _ = 1 ^ 3 := by rw [hr8]
      _ = 1 := one_pow _
  have hr1 : r = 1 := by
    calc r = r ^ (25 - 24) := by norm_num
      _ = r ^ 25 * (r ^ 24)⁻¹ := by rw [pow_sub₀ r hr0 (by norm_num : 24 ≤ 25)]
      _ = 1 * (1 : F9)⁻¹ := by rw [h25, h24]
      _ = 1 := by simp
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  change (A : Matrix (Fin 5) (Fin 5) F9) = 1
  rw [← hscalar, hr1]
  exact map_one _

end Center

section PSLFinite

lemma PSL_finite : Finite (Matrix.ProjectiveSpecialLinearGroup (Fin 5) F9) := by
  infer_instance

end PSLFinite

section XOrder

lemma x_pow_eight : x ^ 8 = 1 := by
  apply Subtype.ext
  change (x : Matrix (Fin 5) (Fin 5) F9) ^ 8 = 1
  rw [x_coe, Matrix.diagonal_pow]
  have h16 : zeta ^ 16 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [zeta_order]; exact ⟨2, rfl⟩)
  have h24 : zeta ^ 24 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [zeta_order]; exact ⟨3, rfl⟩)
  have hx8 : xdiag ^ 8 = 1 := by
    funext i
    fin_cases i <;> simp [xdiag, ← pow_mul, zeta_eight, h16, h24]
  rw [hx8, Matrix.diagonal_one']

lemma x_pow_four_ne_one : x ^ 4 ≠ 1 := by
  intro h
  have hentry : ((x ^ 4 : SpecialLinearGroup (Fin 5) F9).1) 1 1 = zeta ^ 4 := by
    change ((x : Matrix (Fin 5) (Fin 5) F9) ^ 4) 1 1 = _
    rw [x_coe, Matrix.diagonal_pow]
    simp [xdiag]
  rw [h] at hentry
  simp at hentry
  exact zeta_four_ne_one hentry.symm

lemma x_order : orderOf x = 8 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime_pow (p := 2) (n := 2)
  · change ¬ x ^ 4 = 1
    exact x_pow_four_ne_one
  · change x ^ 8 = 1
    exact x_pow_eight

end XOrder

section GMatrix

open Matrix

def sigma : Equiv.Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 2 3

lemma sigma_sign : Equiv.Perm.sign sigma = 1 := by
  rw [sigma, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide)]
  simp

lemma sigma_inv_sign : Equiv.Perm.sign sigma⁻¹ = 1 := by
  rw [Equiv.Perm.sign_inv, sigma_sign]

noncomputable abbrev g : SpecialLinearGroup (Fin 5) F9 :=
  ⟨sigma.permMatrix F9, by rw [Matrix.det_permutation, sigma_sign]; simp⟩

noncomputable abbrev ginv : SpecialLinearGroup (Fin 5) F9 :=
  ⟨sigma⁻¹.permMatrix F9, by rw [Matrix.det_permutation, sigma_inv_sign]; simp⟩

lemma g_mul_ginv : g * ginv = 1 := by
  apply Subtype.ext
  change sigma.permMatrix F9 * sigma⁻¹.permMatrix F9 = 1
  rw [← Matrix.permMatrix_mul]
  simp

lemma ginv_eq_inv : ginv = g⁻¹ := (inv_eq_of_mul_eq_one_right g_mul_ginv).symm

lemma permMatrix_conj_diagonal :
    sigma.permMatrix F9 * Matrix.diagonal (xdiag ^ 2) * sigma⁻¹.permMatrix F9 =
      Matrix.diagonal ((xdiag ^ 2) ∘ sigma) := by
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_submatrix]
  simp only [Equiv.Perm.inv_def, Equiv.symm_symm, Function.comp_id, Function.id_comp]
  rw [Matrix.submatrix_diagonal_equiv]

end GMatrix

section GConj

open Matrix

lemma permMatrix_conj_mul_diagonal :
    (sigma.permMatrix F9 * Matrix.diagonal (xdiag ^ 2) * sigma⁻¹.permMatrix F9) *
      Matrix.diagonal (xdiag ^ 2) = 1 := by
  rw [permMatrix_conj_diagonal, Matrix.diagonal_mul_diagonal]
  have hfun : ∀ i, ((xdiag ^ 2) ∘ sigma) i * (xdiag ^ 2) i = 1 := by
    intro i
    fin_cases i <;> simp [xdiag, sigma, Equiv.swap_apply_def, Pi.pow_apply, ← pow_mul, ← pow_add, zeta_eight]
  have h : (fun i => ((xdiag ^ 2) ∘ sigma) i * (xdiag ^ 2) i) = 1 := funext hfun
  rw [h, Matrix.diagonal_one']

lemma g_conj_x_sq : g * x ^ 2 * ginv = (x ^ 2)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext
  change (sigma.permMatrix F9 * (x : Matrix (Fin 5) (Fin 5) F9) ^ 2 *
      sigma⁻¹.permMatrix F9) * (x : Matrix (Fin 5) (Fin 5) F9) ^ 2 = 1
  rw [x_coe, Matrix.diagonal_pow]
  exact permMatrix_conj_mul_diagonal

lemma g_conj_x_sq' : g * x ^ 2 * g⁻¹ = (x ^ 2)⁻¹ := by
  rw [← ginv_eq_inv]
  exact g_conj_x_sq

lemma isConj_x_sq : IsConj (x ^ 2) (x ^ 2)⁻¹ := by
  refine ⟨toUnits g, ?_⟩
  change g * x ^ 2 = (x ^ 2)⁻¹ * g
  calc g * x ^ 2 = (g * x ^ 2) * g⁻¹ * g := (inv_mul_cancel_right _ _).symm
    _ = (x ^ 2)⁻¹ * g := by rw [g_conj_x_sq']

end GConj

section ConjReflect

open Matrix

lemma mk_injective :
    Function.Injective (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 5) F9))) := by
  rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk']
  exact SL_center_eq_bot

lemma isConj_PSL_iff {a b : SpecialLinearGroup (Fin 5) F9} :
    IsConj (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 5) F9)) a)
      (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 5) F9)) b) ↔ IsConj a b := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SpecialLinearGroup (Fin 5) F9)) (c : Matrix.ProjectiveSpecialLinearGroup (Fin 5) F9)
    refine ⟨toUnits g, ?_⟩
    apply mk_injective
    change QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 5) F9)) (g * a) =
      QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 5) F9)) (b * g)
    rw [map_mul, map_mul, hg]
    exact hc
  · exact (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 5) F9))).map_isConj

lemma trace_eq_of_isConj {a b : SpecialLinearGroup (Fin 5) F9} (h : IsConj a b) :
    Matrix.trace (a : Matrix (Fin 5) (Fin 5) F9) =
      Matrix.trace (b : Matrix (Fin 5) (Fin 5) F9) := by
  obtain ⟨c, hc⟩ := h
  have hconj : (c : SpecialLinearGroup (Fin 5) F9) * a *
      (c : SpecialLinearGroup (Fin 5) F9)⁻¹ = b := by
    calc (c : SpecialLinearGroup (Fin 5) F9) * a *
          (c : SpecialLinearGroup (Fin 5) F9)⁻¹ =
        (b * (c : SpecialLinearGroup (Fin 5) F9)) *
          (c : SpecialLinearGroup (Fin 5) F9)⁻¹ := by rw [hc]
      _ = b := mul_inv_cancel_right _ _
  have hconj_mat : (c : SpecialLinearGroup (Fin 5) F9).1 * a.1 *
      ((c : SpecialLinearGroup (Fin 5) F9)⁻¹).1 = b.1 := by
    have := congr_arg Subtype.val hconj
    simpa using this
  have hunit : IsUnit (c : SpecialLinearGroup (Fin 5) F9).1 := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp
  have hmatinv : (c : SpecialLinearGroup (Fin 5) F9).1⁻¹ =
      ((c : SpecialLinearGroup (Fin 5) F9)⁻¹).1 := by
    apply Matrix.inv_eq_right_inv
    calc (c : SpecialLinearGroup (Fin 5) F9).1 * ((c : SpecialLinearGroup (Fin 5) F9)⁻¹).1 =
        ((c : SpecialLinearGroup (Fin 5) F9) * (c : SpecialLinearGroup (Fin 5) F9)⁻¹).1 := by
          exact (Matrix.SpecialLinearGroup.coe_mul (c : SpecialLinearGroup (Fin 5) F9)
            (c : SpecialLinearGroup (Fin 5) F9)⁻¹).symm
      _ = (1 : SpecialLinearGroup (Fin 5) F9).1 := by rw [mul_inv_cancel]
      _ = 1 := rfl
  rw [← hmatinv] at hconj_mat
  calc Matrix.trace a.1 = Matrix.trace ((c : SpecialLinearGroup (Fin 5) F9).1 * a.1 *
        (c : SpecialLinearGroup (Fin 5) F9).1⁻¹) := (Matrix.trace_conj hunit a.1).symm
    _ = Matrix.trace b.1 := by rw [hconj_mat]

end ConjReflect

section PSLProperties

noncomputable abbrev PSL5 := Matrix.ProjectiveSpecialLinearGroup (Fin 5) F9

noncomputable abbrev mkSL : SpecialLinearGroup (Fin 5) F9 →* PSL5 :=
  QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 5) F9))

noncomputable abbrev xG : PSL5 := mkSL x

lemma PSL_isConj_x_sq : IsConj (xG ^ 2) (xG ^ (-2 : ℤ)) := by
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num,
    zpow_neg_coe_of_pos _ (by norm_num : 0 < 2)]
  have h := mkSL.map_isConj isConj_x_sq
  simpa [map_pow, map_inv] using h

lemma PSL_not_isConj_x_three : ¬ IsConj xG (xG ^ 3) := by
  intro h
  have h' : IsConj (mkSL x) (mkSL (x ^ 3)) := by simpa [map_pow] using h
  exact trace_x_ne_trace_x_three (trace_eq_of_isConj (isConj_PSL_iff.mp h'))

lemma PSL_not_isConj_x_five : ¬ IsConj xG (xG ^ 5) := by
  intro h
  have h' : IsConj (mkSL x) (mkSL (x ^ 5)) := by simpa [map_pow] using h
  exact trace_x_ne_trace_x_five (trace_eq_of_isConj (isConj_PSL_iff.mp h'))

lemma PSL_not_isConj_x_seven : ¬ IsConj xG (xG ^ 7) := by
  intro h
  have h' : IsConj (mkSL x) (mkSL (x ^ 7)) := by simpa [map_pow] using h
  exact trace_x_ne_trace_x_seven (trace_eq_of_isConj (isConj_PSL_iff.mp h'))

lemma xG_order : orderOf xG = 8 := by
  rw [← x_order]
  exact orderOf_injective mkSL mk_injective x

end PSLProperties

theorem Task.claim_holds : Src.S_mo_156682.Claim := by
  refine ⟨PSL5, inferInstance, PSL_finite,
    PSL_isSimpleGroup (ι := Fin 5) (F := F9) (by norm_num : 3 ≤ Fintype.card (Fin 5)),
    xG, xG_order, PSL_isConj_x_sq, PSL_not_isConj_x_three, PSL_not_isConj_x_five,
    PSL_not_isConj_x_seven⟩

theorem OMA.solution : type_of% @OMA.S_mo_156682.main := by
  obtain ⟨G, grp, hfin, hsimple, x, hord, hconj, h3, h5, h7⟩ := Task.claim_holds
  letI := grp
  refine ⟨G, grp, hfin, hsimple, x, hord, ?_, h3, h5, h7⟩
  have e : x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by
    rw [_root_.zpow_neg, zpow_ofNat]
  simpa [e] using hconj
