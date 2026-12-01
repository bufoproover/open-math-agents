import OMAStatements.S_mo_153479


/-!
# Sum of projective submodules of a projective over a semihereditary ring

Source: https://mathoverflow.net/questions/153479
Credit: @tbarton16

Let `R` be a right semihereditary ring and `P` a projective right `R`-module.
The finitely generated submodules of `P` are projective and form a lattice.
If `F` is a finitely generated submodule of `P` and `S` is a projective
submodule of `P`, not necessarily finitely generated, must `F + S` be
projective? The author suspects a negative answer. The author is especially
interested in the right Noetherian case, where `F ∩ S` is finitely generated
and hence projective, so `F + S` has projective dimension at most one.
No Noetherian hypothesis is imposed in the general question.

Rings are associative and unital. Right `R`-modules are represented as left
modules over `Rᵐᵒᵖ`, with the right regular module represented by the left
regular module over `Rᵐᵒᵖ`. Right semihereditary means that every finitely
generated right ideal is projective. The sum `F + S` is the submodule
supremum `F ⊔ S`. The negative answer asserts that a counterexample exists,
with ring and module carriers taken in `Type`.
-/

namespace Src.S_mo_153479

def RightSemihereditary (R : Type) [Ring R] : Prop :=
  ∀ I : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, I.FG → Module.Projective Rᵐᵒᵖ I

def Claim : Prop :=
    ¬ (∀ (R : Type) [Ring R], RightSemihereditary R →
      ∀ (P : Type) [AddCommGroup P] [Module Rᵐᵒᵖ P],
        Module.Projective Rᵐᵒᵖ P →
        ∀ F S : Submodule Rᵐᵒᵖ P,
          F.FG → Module.Projective Rᵐᵒᵖ S →
            Module.Projective Rᵐᵒᵖ ↥(F ⊔ S)) 

end Src.S_mo_153479


open DirectSum

namespace Task

/-- Reduction from a projective left ideal with a nonprojective image to a counterexample. -/
theorem reduction {Λ : Type} [Ring Λ]
    (S : Submodule Λ Λ) (hS : Module.Projective Λ ↥S)
    (C : Type) [AddCommGroup C] [Module Λ C] (hC : Module.Projective Λ C)
    (φ : S →ₗ[Λ] C) (N : Submodule Λ C) (hN : LinearMap.range φ = N)
    (hNnp : ¬ Module.Projective Λ ↥N) :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module Λ P) (_ : Module.Projective Λ P)
      (F S' : Submodule Λ P), F.FG ∧ Module.Projective Λ ↥S' ∧
        ¬ Module.Projective Λ ↥(F ⊔ S') := by
  classical
  refine ⟨Λ × C, inferInstance, inferInstance, inferInstance,
    Submodule.prod ⊤ ⊥, LinearMap.range (LinearMap.prod S.subtype φ), ?_, ?_, ?_⟩
  · -- F is finitely generated
    refine Submodule.fg_def.mpr ⟨{(1, 0)}, Set.finite_singleton _, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      exact Submodule.mem_prod.mpr ⟨Submodule.mem_top, by simp⟩
    · intro hx
      obtain ⟨h1, h2⟩ := Submodule.mem_prod.mp hx
      have hx2 : x.2 = 0 := by simpa using h2
      refine Submodule.mem_span_singleton.mpr ⟨x.1, ?_⟩
      ext <;> simp [hx2]
  · -- S' is projective
    let i : S →ₗ[Λ] Λ × C := LinearMap.prod S.subtype φ
    have hi : Function.Injective i := by
      intro x y hxy
      have h1 := congrArg Prod.fst hxy
      exact Subtype.ext h1
    have e : S ≃ₗ[Λ] LinearMap.range i := LinearEquiv.ofInjective i hi
    exact Module.Projective.of_equiv' e
  · -- F ⊔ S' is not projective
    intro hproj
    -- identify the supremum with Λ × N
    have hsup : Submodule.prod ⊤ ⊥ ⊔ LinearMap.range (LinearMap.prod S.subtype φ) =
        Submodule.prod ⊤ N := by
      apply le_antisymm
      · refine sup_le ?_ ?_
        · intro x hx
          obtain ⟨h1, h2⟩ := Submodule.mem_prod.mp hx
          have hx2 : x.2 = 0 := by simpa using h2
          exact Submodule.mem_prod.mpr ⟨Submodule.mem_top, hx2.symm ▸ N.zero_mem⟩
        · rintro x ⟨s, rfl⟩
          refine Submodule.mem_prod.mpr ⟨Submodule.mem_top, ?_⟩
          rw [← hN]
          exact ⟨s, rfl⟩
      · intro x hx
        obtain ⟨h1, h2⟩ := Submodule.mem_prod.mp hx
        rw [← hN] at h2
        obtain ⟨s, hs⟩ := h2
        -- x = (x.1 - s.1, 0) + (s.1, φ s)
        have hdecomp : x = (x.1 - s.1, 0) + (s.1, φ s) := by
          ext <;> simp [hs]
        rw [hdecomp]
        apply Submodule.add_mem_sup
        · exact Submodule.mem_prod.mpr ⟨Submodule.mem_top, Submodule.zero_mem _⟩
        · exact ⟨s, rfl⟩
    -- if the supremum is projective, N is a direct summand and hence projective
    have hp : Module.Projective Λ ↥(Submodule.prod ⊤ N) := hsup ▸ hproj
    apply hNnp
    -- split off N from Λ × N
    let p : Submodule Λ (Λ × C) := Submodule.prod ⊤ N
    let inc : N →ₗ[Λ] p :=
      { toFun := fun n => ⟨(0, n.1), Submodule.mem_prod.mpr ⟨Submodule.mem_top, n.2⟩⟩
        map_add' := by intros; ext <;> simp
        map_smul' := by intros; ext <;> simp }
    let pr : p →ₗ[Λ] N :=
      { toFun := fun x => ⟨x.1.2, (Submodule.mem_prod.mp x.2).2⟩
        map_add' := by intros; ext <;> simp
        map_smul' := by intros; ext <;> simp }
    have hsplit : pr.comp inc = LinearMap.id := by
      ext n <;> simp [inc, pr]
    exact Module.Projective.of_split inc pr hsplit


section EndIdeals

variable {V : Type} [AddCommGroup V] [Module ℚ V]

/-- The left ideal of `(End ℚ V)ᵐᵒᵖ` corresponding to the right ideal of endomorphisms
whose range is contained in `B`. -/
def L (B : Submodule ℚ V) : Submodule (Module.End ℚ V)ᵐᵒᵖ (Module.End ℚ V)ᵐᵒᵖ where
  carrier := {x | LinearMap.range x.unop ≤ B}
  add_mem' := by
    intro x y hx hy
    exact (LinearMap.range_add_le x.unop y.unop).trans (sup_le hx hy)
  zero_mem' := by
    exact LinearMap.range_zero.le.trans bot_le
  smul_mem' := by
    intro a x hx
    change LinearMap.range (a * x).unop ≤ B
    rw [MulOpposite.unop_mul]
    exact (LinearMap.range_comp_le_range a.unop x.unop).trans hx

lemma mem_L (B : Submodule ℚ V) (x : (Module.End ℚ V)ᵐᵒᵖ) :
    x ∈ L B ↔ LinearMap.range x.unop ≤ B := Iff.rfl

lemma L_mono {B C : Submodule ℚ V} (h : B ≤ C) : L B ≤ L C := by
  intro x hx
  exact hx.trans h

lemma factor_end {f g : Module.End ℚ V} (h : LinearMap.range f ≤ LinearMap.range g) :
    ∃ a : Module.End ℚ V, g * a = f := by
  classical
  obtain ⟨s, hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  refine ⟨s.comp (f.codRestrict (LinearMap.range g) (fun v => h (LinearMap.mem_range_self f v))), ?_⟩
  ext v
  have hs' : ∀ z : LinearMap.range g, g (s z) = z := by
    intro z
    have hz := LinearMap.congr_fun hs z
    exact congrArg Subtype.val hz
  change g (s (f.codRestrict (LinearMap.range g) _ v)) = f v
  exact hs' _

lemma span_singleton_eq_L (x : (Module.End ℚ V)ᵐᵒᵖ) :
    Submodule.span (Module.End ℚ V)ᵐᵒᵖ {x} = L (LinearMap.range x.unop) := by
  ext y
  rw [Submodule.mem_span_singleton, mem_L]
  constructor
  · rintro ⟨a, rfl⟩
    change LinearMap.range (a * x).unop ≤ LinearMap.range x.unop
    rw [MulOpposite.unop_mul]
    exact LinearMap.range_comp_le_range a.unop x.unop
  · intro hy
    obtain ⟨a, ha⟩ := factor_end (f := y.unop) (g := x.unop) hy
    refine ⟨MulOpposite.op a, ?_⟩
    change MulOpposite.op a * x = y
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_mul]
    change x.unop * a = y.unop
    exact ha

lemma projective_span_singleton_idempotent {Λ : Type} [Ring Λ] {e : Λ}
    (he : IsIdempotentElem e) :
    Module.Projective Λ (Submodule.span Λ {e}) := by
  classical
  let s : Λ →ₗ[Λ] Submodule.span Λ {e} :=
    { toFun := fun a => ⟨a * e, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩⟩
      map_add' := by intro a b; ext; simp [add_mul]
      map_smul' := by intro c a; ext; simp [mul_assoc] }
  refine Module.Projective.of_split (Submodule.span Λ {e}).subtype s ?_
  ext ⟨x, hx⟩
  -- s (subtype x) = x because x*e = x for x in span{e}
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  -- x = a • e = a*e
  change (a * e) * e = a * e
  rw [mul_assoc, he.eq]

lemma projective_L (B : Submodule ℚ V) :
    Module.Projective (Module.End ℚ V)ᵐᵒᵖ (L B) := by
  classical
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl B
  let e := B.projection q hq
  have he : IsIdempotentElem (MulOpposite.op e) := by
    change MulOpposite.op e * MulOpposite.op e = MulOpposite.op e
    rw [← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (Submodule.isIdempotentElem_projection hq)
  have hrange : LinearMap.range (MulOpposite.op e).unop = B := Submodule.range_projection hq
  have hL : L B = Submodule.span (Module.End ℚ V)ᵐᵒᵖ {MulOpposite.op e} := by
    have hsp := span_singleton_eq_L (V := V) (MulOpposite.op e)
    rw [hrange] at hsp
    exact hsp.symm
  rw [hL]
  exact projective_span_singleton_idempotent he

noncomputable def directSumMap {ι : Type} [Fintype ι] (C : ι → Submodule ℚ V) :
    (⨁ i, ↥(C i)) →ₗ[ℚ] V := by
  classical exact DFinsupp.lsum ℕ (fun i => (C i).subtype)

lemma directSumMap_range {ι : Type} [Fintype ι] (C : ι → Submodule ℚ V) :
    LinearMap.range (directSumMap C) = ⨆ i, C i := by
  classical
  change LinearMap.range (DFinsupp.lsum ℕ fun i => (C i).subtype) = _
  exact (Submodule.iSup_eq_range_dfinsupp_lsum C).symm

lemma directSumMap_injective {ι : Type} [Fintype ι] {C : ι → Submodule ℚ V}
    (hC : iSupIndep C) : Function.Injective (directSumMap C) := by
  classical
  exact hC.dfinsupp_lsum_injective

lemma directSumMap_apply {ι : Type} [Fintype ι] (C : ι → Submodule ℚ V)
    (x : ⨁ i, ↥(C i)) : directSumMap C x = ∑ i, (x i : V) := by
  classical
  change DFinsupp.lsum ℕ (fun i => (C i).subtype) x = _
  rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]
  apply DFinsupp.sum_of_support_subset (s := Finset.univ) (Finset.subset_univ _)
  intro i hi
  simp

lemma unop_sum {ι : Type} (s : Finset ι) (f : ι → (Module.End ℚ V)ᵐᵒᵖ) :
    (∑ i ∈ s, f i).unop = ∑ i ∈ s, (f i).unop := by
  classical
  exact map_sum (AddMonoidHom.mk' (fun a : (Module.End ℚ V)ᵐᵒᵖ => MulOpposite.unop a)
    (fun a b => MulOpposite.unop_add a b)) f s

lemma L_iSup_of_iSupIndep {ι : Type} [Fintype ι] (C : ι → Submodule ℚ V)
    (hC : iSupIndep C) :
    L (⨆ i, C i) = ⨆ i, L (C i) := by
  classical
  apply le_antisymm
  · intro x hx
    let S := ⨆ i, C i
    let g : (⨁ i, ↥(C i)) →ₗ[ℚ] ↥S :=
      (directSumMap C).codRestrict S (by
        intro z
        change (directSumMap C) z ∈ ⨆ i, C i
        rw [← directSumMap_range C]
        exact LinearMap.mem_range_self (directSumMap C) z)
    have hg_inj : Function.Injective g := by
      intro a b hab
      apply directSumMap_injective hC
      exact congrArg Subtype.val hab
    have hg_surj : Function.Surjective g := by
      intro y
      have hy : (y : V) ∈ LinearMap.range (directSumMap C) := by
        rw [directSumMap_range C]
        exact y.2
      obtain ⟨z, hz⟩ := hy
      exact ⟨z, Subtype.ext hz⟩
    let e := LinearEquiv.ofBijective g ⟨hg_inj, hg_surj⟩
    change LinearMap.range x.unop ≤ S at hx
    let xS : V →ₗ[ℚ] ↥S := x.unop.codRestrict S (fun v => hx (LinearMap.mem_range_self x.unop v))
    let z := e.symm.comp xS
    let y : ι → Module.End ℚ V := fun i => (C i).subtype.comp ((DFinsupp.lapply i).comp z)
    have hy_range : ∀ i, LinearMap.range (y i) ≤ C i := by
      intro i
      rintro _ ⟨v, rfl⟩
      exact (z v i).2
    have hsum : x.unop = ∑ i, y i := by
      ext v
      have hzv : e (z v) = xS v := LinearEquiv.apply_symm_apply e (xS v)
      have hzv' : directSumMap C (z v) = x.unop v := congrArg Subtype.val hzv
      rw [directSumMap_apply] at hzv'
      rw [← hzv', LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i hi
      rfl
    have hxeq : x = ∑ i, MulOpposite.op (y i) := by
      apply MulOpposite.unop_injective
      rw [unop_sum]
      exact hsum
    rw [hxeq]
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.mem_iSup_of_mem i
    exact hy_range i
  · apply iSup_le
    intro i
    apply L_mono
    exact le_iSup C i



lemma exists_sup_complement {D C : Submodule ℚ V} (hD : D ≤ C) :
    ∃ C' ≤ C, D ⊔ C' = C ∧ Disjoint D C' := by
  classical
  obtain ⟨E, hE⟩ := Submodule.exists_isCompl D
  refine ⟨C ⊓ E, inf_le_left, ?_, ?_⟩
  · apply le_antisymm
    · exact sup_le hD inf_le_left
    · intro c hc
      have htop : c ∈ D ⊔ E := by
        rw [hE.sup_eq_top]
        trivial
      obtain ⟨d, hd, e, he, hde⟩ := Submodule.mem_sup.mp htop
      have heC : e ∈ C := by
        have hsub := Submodule.sub_mem C hc (hD hd)
        have hee : e = c - d := by rw [← hde]; simp
        rwa [hee]
      exact Submodule.mem_sup.mpr ⟨d, hd, e, ⟨heC, he⟩, hde⟩
  · rw [disjoint_iff_inf_le]
    intro x hx
    have hxDE : x ∈ D ⊓ E := ⟨hx.1, hx.2.2⟩
    rw [hE.inf_eq_bot] at hxDE
    exact hxDE

lemma L_sup (B C : Submodule ℚ V) : L B ⊔ L C = L (B ⊔ C) := by
  classical
  apply le_antisymm
  · exact sup_le (L_mono le_sup_left) (L_mono le_sup_right)
  · obtain ⟨C', hC'le, hDsup, hDdisj⟩ :=
      exists_sup_complement (D := B ⊓ C) (C := C) inf_le_right
    have hdisj : Disjoint B C' := by
      rw [disjoint_iff_inf_le]
      intro x hx
      have hxC : x ∈ C := hC'le hx.2
      have hxD : x ∈ B ⊓ C := ⟨hx.1, hxC⟩
      exact (disjoint_iff_inf_le.mp hDdisj) ⟨hxD, hx.2⟩
    have hsup : B ⊔ C' = B ⊔ C := by
      apply le_antisymm
      · exact sup_le le_sup_left (hC'le.trans le_sup_right)
      · have hC : C ≤ B ⊔ C' := by
          rw [← hDsup]
          exact sup_le_sup_right inf_le_left C'
        exact sup_le le_sup_left hC
    let C2 : Fin 2 → Submodule ℚ V := fun i => if i = 0 then B else C'
    have hC2_0 : C2 0 = B := if_pos rfl
    have hC2_1 : C2 1 = C' := by norm_num [C2]
    have hC2sup : (⨆ i, C2 i) = B ⊔ C' := by
      apply le_antisymm
      · apply iSup_le
        intro i
        fin_cases i
        · exact hC2_0.le.trans le_sup_left
        · exact hC2_1.le.trans le_sup_right
      · exact sup_le (hC2_0.symm.le.trans (le_iSup C2 0)) (hC2_1.symm.le.trans (le_iSup C2 1))
    have hC2ind : iSupIndep C2 := by
      apply (iSupIndep_pair (t := C2) (i := 0) (j := 1) (by decide)
        (Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩)).mpr
      rw [hC2_0, hC2_1]
      exact hdisj
    have hdecomp := L_iSup_of_iSupIndep C2 hC2ind
    have hL2sup : (⨆ i, L (C2 i)) = L B ⊔ L C' := by
      apply le_antisymm
      · apply iSup_le
        intro i
        fin_cases i
        · exact (congrArg L hC2_0).le.trans le_sup_left
        · exact (congrArg L hC2_1).le.trans le_sup_right
      · exact sup_le ((congrArg L hC2_0).symm.le.trans (le_iSup (fun i => L (C2 i)) 0))
          ((congrArg L hC2_1).symm.le.trans (le_iSup (fun i => L (C2 i)) 1))
    have hEq : L (B ⊔ C) = L B ⊔ L C' := by
      rw [← hsup, ← hC2sup, hdecomp, hL2sup]
    rw [hEq]
    exact sup_le_sup_left (L_mono hC'le) (L B)

lemma L_bot : L (⊥ : Submodule ℚ V) = ⊥ := by
  ext x
  simp only [L, Submodule.mem_mk, Set.mem_setOf_eq, Submodule.mem_bot]
  constructor
  · intro h
    have : LinearMap.range x.unop = ⊥ := bot_unique h
    have hx0 : x.unop = 0 := LinearMap.range_eq_bot.mp this
    exact MulOpposite.unop_injective (by simpa using hx0)
  · intro h
    rw [h]
    exact LinearMap.range_zero.le

lemma L_biSup_finite {ι : Type} (s : Finset ι) (D : ι → Submodule ℚ V) :
    L (⨆ i ∈ s, D i) = ⨆ i ∈ s, L (D i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [L_bot]
  | @insert a s has ih =>
    rw [Finset.iSup_insert, Finset.iSup_insert, ← L_sup, ih]
lemma refine_sequence (A : ℕ → Submodule ℚ V) :
    ∃ C : ℕ → Submodule ℚ V,
      (∀ n, C n ≤ A n) ∧ iSupIndep C ∧
        (⨆ n, L (C n)) = ⨆ n, L (A n) := by
  classical
  let prev : ℕ → Submodule ℚ V := fun n => ⨆ m ∈ Finset.range n, A m
  let B : ℕ → Submodule ℚ V := fun n => A n ⊓ prev n
  choose D hD using fun n => Submodule.exists_isCompl (B n)
  let C : ℕ → Submodule ℚ V := fun n => A n ⊓ D n
  have hprev : ∀ n, prev n = ⨆ m ∈ Finset.range n, A m := fun n => rfl
  have hB : ∀ n, B n = A n ⊓ prev n := fun n => rfl
  have hC : ∀ n, C n = A n ⊓ D n := fun n => rfl
  have C_le_A : ∀ n, C n ≤ A n := by intro n; rw [hC]; exact inf_le_left
  have B_le_A : ∀ n, B n ≤ A n := by intro n; rw [hB]; exact inf_le_left
  have B_le_prev : ∀ n, B n ≤ prev n := by intro n; rw [hB]; exact inf_le_right
  have hcompl : ∀ n, IsCompl (B n) (D n) := hD
  have A_eq : ∀ n, A n = B n ⊔ C n := by
    intro n
    apply le_antisymm
    · intro a ha
      have htop : a ∈ B n ⊔ D n := by
        rw [(hcompl n).sup_eq_top]
        trivial
      obtain ⟨b, hb, d, hd, hdecomp⟩ := Submodule.mem_sup.mp htop
      have hdA : d ∈ A n := by
        have hsub := Submodule.sub_mem (A n) ha (B_le_A n hb)
        -- a = b + d, so d = a - b
        have : d = a - b := by rw [← hdecomp]; simp
        rw [this]
        exact hsub
      exact Submodule.mem_sup.mpr ⟨b, hb, d, ⟨hdA, hd⟩, hdecomp⟩
    · exact sup_le (B_le_A n) (C_le_A n)
  have prev_succ : ∀ n, prev (n + 1) = prev n ⊔ A n := by
    intro n
    rw [hprev, hprev, Finset.range_add_one, Finset.iSup_insert]
    exact sup_comm _ _
  have hpart : ∀ n, (⨆ m ∈ Finset.range n, C m) = prev n := by
    intro n
    induction n with
    | zero => simp [hprev]
    | succ n ih =>
      rw [Finset.range_add_one, Finset.iSup_insert, ih, prev_succ]
      apply le_antisymm
      · exact (sup_le_sup_right (C_le_A n) (prev n)).trans_eq (sup_comm _ _)
      · have hA : A n ≤ prev n ⊔ C n := by
          rw [A_eq n]
          exact sup_le_sup_right (B_le_prev n) (C n)
        apply sup_le
        · exact le_sup_right
        · exact hA.trans_eq (sup_comm _ _)
  have disjoint : ∀ n, Disjoint (C n) (prev n) := by
    intro n
    rw [disjoint_iff_inf_le]
    intro x hx
    obtain ⟨⟨hxA, hxD⟩, hxprev⟩ := hx
    have hxB : x ∈ B n := ⟨hxA, hxprev⟩
    have hxinf : x ∈ B n ⊓ D n := ⟨hxB, hxD⟩
    rw [(hcompl n).inf_eq_bot] at hxinf
    exact hxinf
  have hfin : ∀ s : Finset ℕ, ∀ v : ℕ → V,
      (∀ i ∈ s, v i ∈ C i) → ∑ i ∈ s, v i = 0 → ∀ i ∈ s, v i = 0 := by
    intro s
    induction s using Finset.induction_on_max with
    | empty =>
      intro v hv hs i hi
      exact (Finset.notMem_empty i hi).elim
    | insert a s hlt ih =>
      intro v hv hs i hi
      have has : a ∉ s := by
        intro h
        exact (lt_irrefl a (hlt a h)).elim
      rw [Finset.sum_insert has] at hs
      have hsum_prev : ∑ x ∈ s, v x ∈ prev a := by
        have hle : (⨆ x ∈ s, C x) ≤ prev a := by
          apply iSup_le
          intro x
          apply iSup_le
          intro hx
          have hxa : x ∈ Finset.range a := Finset.mem_range.mpr (hlt x hx)
          have hA : A x ≤ prev a :=
            le_iSup_of_le x (le_iSup_of_le hxa le_rfl)
          exact (C_le_A x).trans hA
        have hmem : ∑ x ∈ s, v x ∈ ⨆ x ∈ s, C x := by
          apply Submodule.sum_mem
          intro x hx
          exact Submodule.mem_iSup_of_mem x
            (Submodule.mem_iSup_of_mem hx (hv x (Finset.mem_insert_of_mem hx)))
        exact hle hmem
      have hva : v a = -∑ x ∈ s, v x := eq_neg_of_add_eq_zero_left hs
      have hva_C : v a ∈ C a := hv a (Finset.mem_insert_self a s)
      have hva_prev : v a ∈ prev a := hva ▸ (prev a).neg_mem hsum_prev
      have hva0 : v a = 0 :=
        (Submodule.disjoint_def.mp (disjoint a)) (v a) hva_C hva_prev
      have hs0 : ∑ x ∈ s, v x = 0 := by
        rw [hva0] at hs
        simpa using hs
      by_cases hia : i = a
      · subst hia
        exact hva0
      · have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hia
        exact ih v (fun x hx => hv x (Finset.mem_insert_of_mem hx)) hs0 i his
  have hCind : iSupIndep C := by
    apply (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero C).mpr
    intro s v hv hs i hi
    exact hfin s v hv hs i hi
  have hL : (⨆ n, L (C n)) = ⨆ n, L (A n) := by
    apply le_antisymm
    · apply iSup_le
      intro n
      exact L_mono (C_le_A n) |>.trans (le_iSup (fun n => L (A n)) n)
    · apply iSup_le
      intro n
      -- A n ≤ finite sum of C m for m ≤ n
      let s := Finset.range (n + 1)
      have hA : A n ≤ ⨆ m ∈ s, C m := by
        change A n ≤ ⨆ m ∈ Finset.range (n + 1), C m
        rw [hpart (n + 1)]
        exact le_iSup_of_le n (le_iSup_of_le (Finset.mem_range.mpr (Nat.lt_succ_self n)) le_rfl)
      have hCsub : iSupIndep (fun m : ↥s => C m) :=
        hCind.comp (f := Subtype.val) Subtype.val_injective
      have hdecomp := L_iSup_of_iSupIndep (V := V) (C := fun m : ↥s => C m) hCsub
      have hiSup : (⨆ m : ↥s, C m) = ⨆ m ∈ s, C m := by
        exact iSup_subtype'' (↑s) C
      have hiSupL : (⨆ m : ↥s, L (C m)) = ⨆ m ∈ s, L (C m) := by
        exact iSup_subtype'' (↑s) (fun m => L (C m))
      have hA' : A n ≤ ⨆ m : ↥s, C m := hiSup.symm ▸ hA
      have hLA : L (A n) ≤ L (⨆ m : ↥s, C m) := L_mono hA'
      have : L (A n) ≤ ⨆ m : ↥s, L (C m) := hLA.trans_eq hdecomp
      have : L (A n) ≤ ⨆ m ∈ s, L (C m) := hiSupL ▸ this
      exact this.trans (iSup_le fun m => iSup_le fun hm => le_iSup (fun n => L (C n)) m)
  exact ⟨C, C_le_A, hCind, hL⟩


lemma finite_indep_of_chain {R : Type} [Ring R] {P : Type} [AddCommGroup P] [Module R P]
    {ι : Type} [LinearOrder ι] (C PA : ι → Submodule R P)
    (hdisj : ∀ a, Disjoint (C a) (PA a))
    (hmono : ∀ y a, y < a → C y ≤ PA a) :
    ∀ s : Finset ι, ∀ v : ι → P,
      (∀ i ∈ s, v i ∈ C i) → ∑ i ∈ s, v i = 0 → ∀ i ∈ s, v i = 0 := by
  intro s
  induction s using Finset.induction_on_max with
  | empty =>
    intro v hv hs i hi
    exact (Finset.notMem_empty i hi).elim
  | insert a s hlt ih =>
    intro v hv hs i hi
    have has : a ∉ s := by
      intro h
      exact (lt_irrefl a (hlt a h)).elim
    rw [Finset.sum_insert has] at hs
    have hsum_PA : ∑ x ∈ s, v x ∈ PA a := by
      apply Submodule.sum_mem
      intro x hx
      exact hmono x a (hlt x hx) (hv x (Finset.mem_insert_of_mem hx))
    have hva : v a = -∑ x ∈ s, v x := eq_neg_of_add_eq_zero_left hs
    have hva_C : v a ∈ C a := hv a (Finset.mem_insert_self a s)
    have hva_PA : v a ∈ PA a := hva ▸ (PA a).neg_mem hsum_PA
    have hva0 : v a = 0 :=
      (Submodule.disjoint_def.mp (hdisj a)) (v a) hva_C hva_PA
    have hs0 : ∑ x ∈ s, v x = 0 := by
      rw [hva0] at hs
      simpa using hs
    by_cases hia : i = a
    · subst hia
      exact hva0
    · have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hia
      exact ih v (fun x hx => hv x (Finset.mem_insert_of_mem hx)) hs0 i his

section Kaplansky

variable {R : Type} [Ring R] {P : Type} [AddCommGroup P] [Module R P]

/-- One step of closing a set of indices under supports. -/
def clStep (supp : P → Finset P) (S : Set P) : ℕ → Set P
  | 0 => S
  | n + 1 => clStep supp S n ∪ {y | ∃ a ∈ clStep supp S n, y ∈ supp a}

/-- The closure of a set of indices under supports. -/
def closure (supp : P → Finset P) (S : Set P) : Set P := ⋃ n, clStep supp S n

/-- A set of indices is closed if it contains the support of each of its elements. -/
def Closed (supp : P → Finset P) (A : Set P) : Prop :=
  ∀ a ∈ A, ∀ y ∈ supp a, y ∈ A

lemma subset_closure (supp : P → Finset P) (S : Set P) : S ⊆ closure supp S := by
  intro x hx
  exact Set.mem_iUnion.mpr ⟨0, hx⟩

lemma closed_closure (supp : P → Finset P) (S : Set P) : Closed supp (closure supp S) := by
  intro a ha y hy
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
  exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨a, hn, hy⟩⟩

lemma closure_least {supp : P → Finset P} {S T : Set P}
    (hT : Closed supp T) (hS : S ⊆ T) : closure supp S ⊆ T := by
  have hsteps : ∀ n, clStep supp S n ⊆ T := by
    intro n
    induction n with
    | zero => exact hS
    | succ n ih =>
      intro x hx
      cases hx with
      | inl h => exact ih h
      | inr h =>
        obtain ⟨a, ha, hxa⟩ := h
        exact hT a (ih ha) x hxa
  intro x hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  exact hsteps n hn

lemma countable_closure {supp : P → Finset P} {S : Set P} (hS : S.Countable) :
    (closure supp S).Countable := by
  apply Set.countable_iUnion
  intro n
  induction n with
  | zero => exact hS
  | succ n ih =>
    apply Set.Countable.union ih
    have hset : {y | ∃ a ∈ clStep supp S n, y ∈ supp a} =
        ⋃ a ∈ clStep supp S n, (supp a : Set P) := by
      ext y
      simp
    rw [hset]
    exact Set.Countable.biUnion ih (fun a ha => Set.Finite.countable (Finset.finite_toSet _))

/-- Projection onto the span of a set of indices, using a dual basis. -/
noncomputable def proj (s : P →ₗ[R] P →₀ R) (A : Set P) : P →ₗ[R] P := by
  classical
  exact
    { toFun := fun p => Finsupp.linearCombination R id ((s p).filter (· ∈ A))
      map_add' := by
        intro p q
        rw [map_add, Finsupp.filter_add, map_add]
      map_smul' := by
        intro c p
        simp [map_smul, Finsupp.filter_smul] }

lemma proj_eq_self_of_mem {s : P →ₗ[R] P →₀ R}
    (hleft : Function.LeftInverse (Finsupp.linearCombination R id) s)
    {A : Set P} (hA : Closed (fun p => (s p).support) A) {a : P} (ha : a ∈ A) :
    proj s A a = a := by
  classical
  have hfilter : (s a).filter (· ∈ A) = s a := by
    apply (Finsupp.filter_eq_self_iff _ _).mpr
    intro y hy
    exact hA a ha y (Finsupp.mem_support_iff.mpr hy)
  change Finsupp.linearCombination R id ((s a).filter (· ∈ A)) = a
  rw [hfilter]
  exact hleft a

lemma proj_mem (s : P →ₗ[R] P →₀ R) (A : Set P) (p : P) :
    proj s A p ∈ Submodule.span R A := by
  classical
  have hsupp : ((s p).filter (· ∈ A)) ∈ Finsupp.supported R R A := by
    intro y hy
    exact (Finset.mem_filter.mp hy).2
  let F : Finsupp.supported R R A := ⟨(s p).filter (· ∈ A), hsupp⟩
  have hmem := (Finsupp.linearCombinationOn P P R id A F).2
  dsimp [Finsupp.linearCombinationOn] at hmem
  change Finsupp.linearCombination R id ((s p).filter (· ∈ A)) ∈ Submodule.span R A
  simpa [F, Set.image_id] using hmem

lemma proj_eq_self_on_span {s : P →ₗ[R] P →₀ R}
    (hleft : Function.LeftInverse (Finsupp.linearCombination R id) s)
    {A : Set P} (hA : Closed (fun p => (s p).support) A) :
    ∀ p ∈ Submodule.span R A, proj s A p = p := by
  classical
  let Q : Submodule R P := LinearMap.ker (proj s A - LinearMap.id (R := R) (M := P))
  have hAQ : A ⊆ Q := by
    intro a ha
    change (proj s A - LinearMap.id (R := R) (M := P)) a = 0
    rw [LinearMap.sub_apply, LinearMap.id_apply, proj_eq_self_of_mem hleft hA ha, sub_self]
  have hspan : Submodule.span R A ≤ Q := Submodule.span_le.mpr hAQ
  intro p hp
  have hpQ := hspan hp
  change (proj s A - LinearMap.id (R := R) (M := P)) p = 0 at hpQ
  rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hpQ
  exact hpQ

lemma proj_idem {s : P →ₗ[R] P →₀ R}
    (hleft : Function.LeftInverse (Finsupp.linearCombination R id) s)
    {A : Set P} (hA : Closed (fun p => (s p).support) A) (p : P) :
    proj s A (proj s A p) = proj s A p :=
  proj_eq_self_on_span hleft hA (proj s A p) (proj_mem s A p)


lemma kaplansky_countably_generated (hP : Module.Projective R P) :
    ∃ C : P → Submodule R P,
      iSupIndep C ∧ iSup C = ⊤ ∧
        ∀ x, ∃ S : Set P, S.Countable ∧ Submodule.span R S = C x := by
  classical
  obtain ⟨s, hleft⟩ := hP.out
  let supp : P → Finset P := fun p => (s p).support
  obtain ⟨r, hwo, hord⟩ := Cardinal.exists_ord_eq P
  haveI := hwo
  letI := IsWellOrder.linearOrder r
  haveI : WellFoundedLT P := ⟨IsWellFounded.wf (r := r)⟩
  let S : P → Set P := fun x => ⋃ y ∈ {y | y < x}, closure supp {y}
  let Splus : P → Set P := fun x => S x ∪ closure supp {x}
  have S_closed : ∀ x, Closed supp (S x) := by
    intro x a ha y hy
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp ha
    obtain ⟨hzlt, hza⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hzlt, closed_closure supp {z} a hza y hy⟩⟩
  have Splus_closed : ∀ x, Closed supp (Splus x) := by
    intro x a ha y hy
    cases ha with
    | inl hSa => exact Or.inl (S_closed x a hSa y hy)
    | inr hca => exact Or.inr (closed_closure supp {x} a hca y hy)
  have S_sub_Splus : ∀ x, S x ⊆ Splus x := fun x => Set.subset_union_left
  have mem_Splus : ∀ x, x ∈ Splus x := by
    intro x
    exact Or.inr (subset_closure supp {x} (Set.mem_singleton x))
  have S_mono : ∀ {x y : P}, x ≤ y → S x ⊆ S y := by
    intro x y hxy z hz
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hwlt, hwz⟩ := Set.mem_iUnion.mp hw
    exact Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨lt_of_lt_of_le hwlt hxy, hwz⟩⟩
  have S_eq_iUnion_Splus : ∀ x, S x = ⋃ y ∈ {y | y < x}, Splus y := by
    intro x
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hz
      obtain ⟨hylt, hyz⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hylt, Or.inr hyz⟩⟩
    · intro hz
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hz
      obtain ⟨hylt, hyz⟩ := Set.mem_iUnion.mp hy
      cases hyz with
      | inl hSy => exact S_mono (le_of_lt hylt) hSy
      | inr hcl => exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hylt, hcl⟩⟩
  let PA : P → Submodule R P := fun x => Submodule.span R (S x)
  let PPA : P → Submodule R P := fun x => Submodule.span R (Splus x)
  let C : P → Submodule R P := fun x => PPA x ⊓ LinearMap.ker (proj s (S x))
  have hPA_le_PPA : ∀ x, PA x ≤ PPA x := fun x => Submodule.span_mono (S_sub_Splus x)
  have hPPA_eq : ∀ x, PPA x = PA x ⊔ C x := by
    intro x
    apply le_antisymm
    · intro p hp
      have hproj_mem : proj s (S x) p ∈ PA x := proj_mem s (S x) p
      have hproj_PPA : proj s (S x) p ∈ PPA x := hPA_le_PPA x hproj_mem
      have hdiff_ker : p - proj s (S x) p ∈ LinearMap.ker (proj s (S x)) := by
        change proj s (S x) (p - proj s (S x) p) = 0
        rw [map_sub, proj_idem hleft (S_closed x) p, sub_self]
      have hdiff_PPA : p - proj s (S x) p ∈ PPA x := Submodule.sub_mem _ hp hproj_PPA
      have hdiff_C : p - proj s (S x) p ∈ C x := ⟨hdiff_PPA, hdiff_ker⟩
      have hdecomp : p = proj s (S x) p + (p - proj s (S x) p) := by simp
      rw [hdecomp]
      exact Submodule.add_mem_sup hproj_mem hdiff_C
    · exact sup_le (hPA_le_PPA x) inf_le_left
  have hdisj : ∀ x, Disjoint (PA x) (C x) := by
    intro x
    rw [disjoint_iff_inf_le]
    intro p hp
    obtain ⟨hpPA, hpPPA, hpker⟩ := hp
    have hproj : proj s (S x) p = p := proj_eq_self_on_span hleft (S_closed x) p hpPA
    have hker : proj s (S x) p = 0 := hpker
    exact hproj.symm.trans hker
  have hC_countable : ∀ x, ∃ T : Set P, T.Countable ∧ Submodule.span R T = C x := by
    intro x
    let T := (fun p => p - proj s (S x) p) '' closure supp {x}
    have hTcount : T.Countable := (countable_closure (Set.countable_singleton x)).image _
    refine ⟨T, hTcount, ?_⟩
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨y, hy, rfl⟩
      have hyPPA : y ∈ PPA x := Submodule.subset_span (Or.inr hy)
      have hproj_PPA : proj s (S x) y ∈ PPA x := hPA_le_PPA x (proj_mem s (S x) y)
      have hyC_PPA : y - proj s (S x) y ∈ PPA x := Submodule.sub_mem _ hyPPA hproj_PPA
      have hyker : y - proj s (S x) y ∈ LinearMap.ker (proj s (S x)) := by
        change proj s (S x) (y - proj s (S x) y) = 0
        rw [map_sub, proj_idem hleft (S_closed x) y, sub_self]
      exact ⟨hyC_PPA, hyker⟩
    · intro c hc
      obtain ⟨hcPPA, hcker⟩ := hc
      have hPPA_span : PPA x = PA x ⊔ Submodule.span R (closure supp {x}) := by
        change Submodule.span R (S x ∪ closure supp {x}) = _
        rw [Submodule.span_union]
      rw [hPPA_span] at hcPPA
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hcPPA
      have hproj_a : proj s (S x) a = a := proj_eq_self_on_span hleft (S_closed x) a ha
      have hproj_c : proj s (S x) (a + b) = 0 := hcker
      rw [map_add, hproj_a] at hproj_c
      have ha_eq : a = -proj s (S x) b := eq_neg_of_add_eq_zero_left hproj_c
      have hc_eq : a + b = b - proj s (S x) b := by rw [ha_eq]; simp [sub_eq_add_neg, add_comm]
      rw [hc_eq]
      have hmap : Submodule.map (LinearMap.id - proj s (S x)) (Submodule.span R (closure supp {x})) =
          Submodule.span R T := by
        rw [Submodule.map_span]
        congr 1
      have hb' : b - proj s (S x) b ∈
          Submodule.map (LinearMap.id - proj s (S x)) (Submodule.span R (closure supp {x})) :=
        ⟨b, hb, by simp [LinearMap.sub_apply]⟩
      rw [hmap] at hb'
      exact hb'
  have hPA_decomp : ∀ x, PA x = ⨆ y ∈ {y | y < x}, C y := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      have hS := S_eq_iUnion_Splus x
      have hPAunion : PA x = ⨆ y ∈ {y | y < x}, PPA y := by
        change Submodule.span R (S x) = _
        rw [hS, Submodule.span_iUnion₂]
      rw [hPAunion]
      apply le_antisymm
      · apply iSup_le
        intro y
        apply iSup_le
        intro hy
        rw [hPPA_eq y, ih y hy]
        apply sup_le
        · apply iSup_le
          intro z
          apply iSup_le
          intro hz
          exact le_iSup_of_le z (le_iSup_of_le (lt_trans (show z < y from hz) (show y < x from hy)) le_rfl)
        · exact le_iSup_of_le y (le_iSup_of_le hy le_rfl)
      · apply iSup_le
        intro y
        apply iSup_le
        intro hy
        exact inf_le_left.trans (le_iSup_of_le y (le_iSup_of_le hy le_rfl))
  have hmono_chain : ∀ y x, y < x → C y ≤ PA x := by
    intro y x hyx
    have hsub : Splus y ⊆ S x := by
      intro z hz
      cases hz with
      | inl hSy => exact S_mono (le_of_lt hyx) hSy
      | inr hcl => exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hyx, hcl⟩⟩
    exact inf_le_left.trans (Submodule.span_mono hsub)
  have hindep : iSupIndep C := by
    apply (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero C).mpr
    exact finite_indep_of_chain C PA (fun a => (hdisj a).symm) hmono_chain
  have htop : iSup C = ⊤ := by
    apply eq_top_iff.mpr
    intro p hp
    have hp_eq : Finsupp.linearCombination R id (s p) = p := hleft p
    have hp_sum : p = (s p).sum (fun y c => c • y) := by
      rw [← Finsupp.linearCombination_apply]
      exact hp_eq.symm
    rw [hp_sum]
    apply Submodule.sum_mem
    intro y hy
    have hy_iSup : y ∈ ⨆ z, C z := by
      have hyPPA : y ∈ PPA y := Submodule.subset_span (mem_Splus y)
      rw [hPPA_eq y, hPA_decomp y] at hyPPA
      obtain ⟨a, ha, c, hc, hyac⟩ := Submodule.mem_sup.mp hyPPA
      have hbounded : (⨆ z ∈ {z | z < y}, C z) ≤ ⨆ z, C z :=
        iSup_le fun z => iSup_le fun hz => le_iSup C z
      rw [← hyac]
      exact add_mem (hbounded ha) (le_iSup C y hc)
    exact Submodule.smul_mem _ _ hy_iSup
  exact ⟨C, hindep, htop, hC_countable⟩


lemma range_le_of_mem_iSup_L {ι : Type} {C : ι → Submodule ℚ V}
    {x : (Module.End ℚ V)ᵐᵒᵖ} (hx : x ∈ ⨆ i, L (C i)) :
    LinearMap.range x.unop ≤ ⨆ i, C i := by
  classical
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hx
  suffices H : ∀ f : ι →₀ (Module.End ℚ V)ᵐᵒᵖ,
      (∀ i, f i ∈ L (C i)) →
        LinearMap.range (f.sum (fun _ xi => xi)).unop ≤ ⨆ i, C i from H f hf
  intro f
  induction f using Finsupp.induction with
  | zero => intro hf; simp
  | @single_add a b f ha hb ih =>
    intro hf
    have hsum : (Finsupp.single a b + f).sum (fun _ xi => xi) =
        b + f.sum (fun _ xi => xi) := by
      rw [Finsupp.sum_add_index' (fun i => rfl) (fun i x y => rfl),
        Finsupp.sum_single_index rfl]
    rw [hsum, MulOpposite.unop_add]
    apply (LinearMap.range_add_le _ _).trans
    apply sup_le
    · have hba : (Finsupp.single a b + f) a = b := by
        rw [Finsupp.add_apply, Finsupp.single_apply, if_pos rfl,
          Finsupp.notMem_support_iff.mp ha, add_zero]
      have hbL : b ∈ L (C a) := hba ▸ hf a
      exact hbL.trans (le_iSup C a)
    · apply ih
      intro i
      by_cases hia' : i = a
      · subst hia'
        have : f i = 0 := Finsupp.notMem_support_iff.mp ha
        rw [this]
        exact Submodule.zero_mem _
      · have hia : (Finsupp.single a b + f) i = f i := by
          rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hia'), zero_add]
        exact hia ▸ hf i

lemma range_le_of_mem_biSup_L {ι : Type} {p : ι → Prop} {C : ι → Submodule ℚ V}
    {x : (Module.End ℚ V)ᵐᵒᵖ} (hx : x ∈ ⨆ i, ⨆ _ : p i, L (C i)) :
    LinearMap.range x.unop ≤ ⨆ i, ⨆ _ : p i, C i := by
  classical
  have hx' : x ∈ ⨆ i : {i // p i}, L (C i) := by
    rw [iSup_subtype]
    exact hx
  have := range_le_of_mem_iSup_L hx'
  rwa [iSup_subtype] at this
lemma iSupIndep_L {ι : Type} {C : ι → Submodule ℚ V} (hC : iSupIndep C) :
    iSupIndep (fun i => L (C i)) := by
  classical
  rw [iSupIndep_def] at hC ⊢
  intro i
  apply Submodule.disjoint_def.mpr
  intro x hx1 hx2
  have hrange1 : LinearMap.range x.unop ≤ C i := hx1
  have hrange2 : LinearMap.range x.unop ≤ ⨆ j, ⨆ _ : j ≠ i, C j :=
    range_le_of_mem_biSup_L hx2
  have hdisj := hC i
  have hinf : LinearMap.range x.unop ≤ C i ⊓ ⨆ j, ⨆ _ : j ≠ i, C j :=
    le_inf hrange1 hrange2
  have hbot : C i ⊓ ⨆ j, ⨆ _ : j ≠ i, C j = ⊥ := disjoint_iff.mp hdisj
  rw [hbot] at hinf
  have : LinearMap.range x.unop = ⊥ := bot_unique hinf
  -- x.unop = 0
  have hx0 : x.unop = 0 := LinearMap.range_eq_bot.mp this
  exact MulOpposite.unop_injective (by simpa using hx0)
lemma combine_iSupIndep {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    {ι : Type} {κ : ι → Type} {C : ι → Submodule R M} {D : ∀ i, κ i → Submodule R M}
    (hC : iSupIndep C) (hD : ∀ i, iSupIndep (D i)) (hDsum : ∀ i, ⨆ k, D i k = C i) :
    iSupIndep (fun p : Σ i, κ i => D p.1 p.2) := by
  classical
  rw [iSupIndep_def] at hC ⊢
  have hD' : ∀ i, ∀ k, Disjoint (D i k) (⨆ l, ⨆ _ : l ≠ k, D i l) :=
    fun i => iSupIndep_def.mp (hD i)
  intro p
  let A := ⨆ j, ⨆ _ : j ≠ p.fst, C j
  let B := ⨆ l, ⨆ _ : l ≠ p.snd, D p.fst l
  have hDp_C : D p.fst p.snd ≤ C p.fst := by
    have hle := le_iSup (D p.fst) p.snd
    rwa [hDsum p.fst] at hle
  have hB_C : B ≤ C p.fst := by
    apply iSup_le
    intro l
    apply iSup_le
    intro hl
    have hle := le_iSup (D p.fst) l
    rwa [hDsum p.fst] at hle
  have hC_A : Disjoint (C p.fst) A := hC p.fst
  have hD_B : Disjoint (D p.fst p.snd) B := hD' p.fst p.snd
  have hsum_le : (⨆ q, ⨆ _ : q ≠ p, D q.fst q.snd) ≤ A ⊔ B := by
    apply iSup_le
    intro q
    apply iSup_le
    intro hqp
    cases q with
    | mk qj ql =>
      dsimp at hqp ⊢
      by_cases hji : qj = p.fst
      · subst hji
        have hlk : ql ≠ p.snd := by
          intro hlk
          apply hqp
          cases hlk
          rfl
        exact (le_iSup_of_le ql (le_iSup_of_le hlk (le_rfl : D p.fst ql ≤ D p.fst ql))).trans le_sup_right
      · have hCjq : D qj ql ≤ C qj := by
          have hle := le_iSup (D qj) ql
          rwa [hDsum qj] at hle
        have hCjA : C qj ≤ A := le_iSup_of_le qj (le_iSup_of_le hji (le_rfl : C qj ≤ C qj))
        exact (hCjq.trans hCjA).trans le_sup_left
  have hdisj_AB : Disjoint (D p.fst p.snd) (A ⊔ B) := by
    apply Submodule.disjoint_def.mpr
    intro x hxp hxAB
    have hxC : x ∈ C p.fst := hDp_C hxp
    have hA_C : A ⊓ C p.fst = ⊥ := by
      rw [inf_comm]
      exact disjoint_iff.mp hC_A
    have hmod : (A ⊔ B) ⊓ C p.fst = B := by
      rw [sup_comm A B, sup_inf_assoc_of_le A hB_C, hA_C, sup_bot_eq]
    have hxinf : x ∈ (A ⊔ B) ⊓ C p.fst := ⟨hxAB, hxC⟩
    rw [hmod] at hxinf
    exact (Submodule.disjoint_def.mp hD_B) x hxp hxinf
  exact hdisj_AB.mono_right hsum_le
lemma combine_iSup {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    {ι : Type} {κ : ι → Type} {C : ι → Submodule R M} {D : ∀ i, κ i → Submodule R M}
    (hDsum : ∀ i, ⨆ k, D i k = C i) :
    iSup (fun p : Σ i, κ i => D p.1 p.2) = iSup C := by
  apply le_antisymm
  · apply iSup_le
    intro p
    have hle : D p.1 p.2 ≤ C p.1 := by
      rw [← hDsum p.1]
      exact le_iSup (D p.1) p.2
    exact hle.trans (le_iSup C p.1)
  · apply iSup_le
    intro i
    rw [← hDsum i]
    apply iSup_le
    intro k
    exact le_iSup (fun p : Σ i, κ i => D p.1 p.2) ⟨i, k⟩

lemma refine_countably_generated_ideal {J : Submodule (Module.End ℚ V)ᵐᵒᵖ (Module.End ℚ V)ᵐᵒᵖ}
    (hJ : ∃ S : Set (Module.End ℚ V)ᵐᵒᵖ, S.Countable ∧ Submodule.span (Module.End ℚ V)ᵐᵒᵖ S = J)
    (hN : ∀ x ∈ J, LinearMap.range x.unop ≤ W ∧ (LinearMap.range x.unop).carrier.Countable) :
    ∃ D : ℕ → Submodule ℚ V,
      (∀ n, D n ≤ W ∧ (D n).carrier.Countable) ∧
      iSupIndep (fun n => L (D n)) ∧
      (⨆ n, L (D n)) = J := by
  classical
  obtain ⟨S, hScount, hSspan⟩ := hJ
  have hgen : ∃ gen : ℕ → (Module.End ℚ V)ᵐᵒᵖ,
      Submodule.span (Module.End ℚ V)ᵐᵒᵖ (Set.range gen) = J := by
    by_cases hS : S.Nonempty
    · haveI : Nonempty ↥S := hS.to_subtype
      haveI : Countable ↥S := hScount
      obtain ⟨gen0, hgen0⟩ := exists_surjective_nat (↥S)
      refine ⟨fun n => (gen0 n : (Module.End ℚ V)ᵐᵒᵖ), ?_⟩
      have hrange : Set.range (fun n => (gen0 n : (Module.End ℚ V)ᵐᵒᵖ)) = S := by
        ext x
        constructor
        · rintro ⟨n, rfl⟩
          exact (gen0 n).2
        · intro hx
          obtain ⟨n, hn⟩ := hgen0 ⟨x, hx⟩
          exact ⟨n, by simpa using congrArg Subtype.val hn⟩
      rw [hrange, hSspan]
    · refine ⟨fun _ => 0, ?_⟩
      have hSe : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
      have hJ0 : J = ⊥ := by rw [← hSspan, hSe, Submodule.span_empty]
      have hrange : Set.range (fun _ : ℕ => (0 : (Module.End ℚ V)ᵐᵒᵖ)) = {0} := by
        ext x
        simp
      rw [hrange, hJ0]
      exact Submodule.span_singleton_eq_bot.mpr rfl
  obtain ⟨gen, hgen⟩ := hgen
  let A : ℕ → Submodule ℚ V := fun n => LinearMap.range (gen n).unop
  have hA_sum : (⨆ n, L (A n)) = J := by
    have hL : ∀ n, L (A n) = Submodule.span (Module.End ℚ V)ᵐᵒᵖ {gen n} := by
      intro n
      exact (span_singleton_eq_L (gen n)).symm
    calc ⨆ n, L (A n) = ⨆ n, Submodule.span (Module.End ℚ V)ᵐᵒᵖ {gen n} := iSup_congr hL
      _ = Submodule.span (Module.End ℚ V)ᵐᵒᵖ (Set.range gen) :=
          (Submodule.span_range_eq_iSup (v := gen)).symm
      _ = J := hgen
  obtain ⟨C, C_le_A, hCind, hCsum⟩ := refine_sequence A
  refine ⟨C, ?_, iSupIndep_L hCind, hCsum.trans hA_sum⟩
  intro n
  have hgenJ : gen n ∈ J := by
    have hmem : gen n ∈ Submodule.span (Module.End ℚ V)ᵐᵒᵖ (Set.range gen) :=
      Submodule.subset_span (R := (Module.End ℚ V)ᵐᵒᵖ) ⟨n, rfl⟩
    rwa [hgen] at hmem
  have hrange := hN (gen n) hgenJ
  exact ⟨(C_le_A n).trans hrange.1,
    Set.Countable.mono (SetLike.coe_subset_coe.mpr (C_le_A n)) hrange.2⟩

lemma map_kaplansky {N : Submodule (Module.End ℚ V)ᵐᵒᵖ (Module.End ℚ V)ᵐᵒᵖ}
    (hN : Module.Projective (Module.End ℚ V)ᵐᵒᵖ ↥N) :
    ∃ C : ↥N → Submodule (Module.End ℚ V)ᵐᵒᵖ (Module.End ℚ V)ᵐᵒᵖ,
      iSupIndep C ∧ iSup C = N ∧
        ∀ x, ∃ S : Set (Module.End ℚ V)ᵐᵒᵖ, S.Countable ∧
          Submodule.span (Module.End ℚ V)ᵐᵒᵖ S = C x := by
  classical
  obtain ⟨C0, hind0, htop0, hcount0⟩ := kaplansky_countably_generated hN
  refine ⟨fun x => (C0 x).map N.subtype, ?_, ?_, ?_⟩
  · apply (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mpr
    intro s v hv hs x hx
    have hmem : ∀ x ∈ s, ∃ w ∈ C0 x, N.subtype w = v x := by
      intro x hx
      exact hv x hx
    choose w hwC hwv using hmem
    let w' : ↥N → ↥N := fun x => if h : x ∈ s then w x h else 0
    have hw'C : ∀ x ∈ s, w' x ∈ C0 x := by
      intro x hx
      simp [w', hx, hwC x hx]
    have hw'v : ∀ x ∈ s, N.subtype (w' x) = v x := by
      intro x hx
      simp [w', hx, hwv x hx]
    have hsum : N.subtype (∑ x ∈ s, w' x) = ∑ x ∈ s, v x := by
      rw [map_sum]
      exact Finset.sum_congr rfl hw'v
    have hw0 : ∑ x ∈ s, w' x = 0 := by
      apply N.subtype_injective
      rw [hsum]
      exact hs
    have hwx0 : w' x = 0 := by
      apply (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero C0).mp hind0 s w' hw'C hw0 x hx
    have hvx := congrArg N.subtype hwx0
    rw [hw'v x hx] at hvx
    exact hvx.trans (map_zero N.subtype)
  · rw [← Submodule.map_iSup, htop0, Submodule.map_top, Submodule.range_subtype]
  · intro x
    obtain ⟨S0, hS0count, hS0span⟩ := hcount0 x
    refine ⟨N.subtype '' S0, hS0count.image _, ?_⟩
    rw [← Submodule.map_span, hS0span]

lemma N_decomp {N : Submodule (Module.End ℚ V)ᵐᵒᵖ (Module.End ℚ V)ᵐᵒᵖ}
    (hNproj : Module.Projective (Module.End ℚ V)ᵐᵒᵖ ↥N)
    (hNrange : ∀ x ∈ N, LinearMap.range x.unop ≤ W ∧
      (LinearMap.range x.unop).carrier.Countable) :
    ∃ (ι : Type) (D : ι → Submodule ℚ V),
      (∀ i, D i ≤ W ∧ (D i).carrier.Countable) ∧
      iSupIndep (fun i => L (D i)) ∧
      iSup (fun i => L (D i)) = N := by
  classical
  obtain ⟨C, hindC, htopC, hcountC⟩ := map_kaplansky hNproj
  have href : ∀ x : ↥N, ∃ D : ℕ → Submodule ℚ V,
      (∀ n, D n ≤ W ∧ (D n).carrier.Countable) ∧
      iSupIndep (fun n => L (D n)) ∧
      (⨆ n, L (D n)) = C x := by
    intro x
    apply refine_countably_generated_ideal (J := C x) (hcountC x)
    intro y hy
    have hCx_le : C x ≤ N := by
      rw [← htopC]
      exact le_iSup C x
    exact hNrange y (hCx_le hy)
  choose D hDprop hindD hDsum using href
  refine ⟨Σ x : ↥N, ℕ, fun p => D p.1 p.2, ?_, ?_, ?_⟩
  · intro p
    exact hDprop p.1 p.2
  · exact combine_iSupIndep hindC (fun x => hindD x) hDsum
  · exact (combine_iSup (C := C) (D := fun x n => L (D x n)) hDsum).trans htopC

lemma countable_iSup {ι : Type} [Countable ι] (D : ι → Submodule ℚ V)
    (hD : ∀ i, (D i).carrier.Countable) :
    (⨆ i, D i).carrier.Countable := by
  classical
  have hunion : (⋃ i, (D i).carrier).Countable := Set.countable_iUnion hD
  have hspan : Submodule.span ℚ (⋃ i, (D i).carrier) = ⨆ i, D i := by
    rw [Submodule.span_iUnion]
    apply iSup_congr
    intro i
    exact Submodule.span_eq (D i)
  haveI : Countable ↥(⋃ i, (D i).carrier) := hunion
  have hcount : Countable
      (Submodule.span ℚ (Set.range (Subtype.val : ↥(⋃ i, (D i).carrier) → V))) := inferInstance
  have hrange : Set.range (Subtype.val : ↥(⋃ i, (D i).carrier) → V) =
      ⋃ i, (D i).carrier := Subtype.range_val
  rw [hrange] at hcount
  rw [← hspan]
  exact hcount

lemma countable_biSup_finite {ι : Type} (F : Finset ι) (D : ι → Submodule ℚ V)
    (hD : ∀ i ∈ F, (D i).carrier.Countable) :
    (⨆ i ∈ F, D i).carrier.Countable := by
  classical
  have h : (⨆ i ∈ F, D i) = ⨆ i : ↥F, D i :=
    (iSup_subtype (p := fun i => i ∈ F) (f := fun i : {i // i ∈ F} => D i.1)).symm
  rw [h]
  apply countable_iSup
  intro i
  exact hD i.1 i.2

lemma countable_span_singleton (w : V) : (ℚ ∙ w).carrier.Countable := by
  have h : (ℚ ∙ w).carrier = Set.range (fun q : ℚ => q • w) := by
    ext x
    exact Submodule.mem_span_singleton
  rw [h]
  exact Set.countable_range _

lemma no_principal_decomposition {W : Submodule ℚ V} (hW : ¬ W.carrier.Countable)
    (N : Submodule (Module.End ℚ V)ᵐᵒᵖ (Module.End ℚ V)ᵐᵒᵖ)
    (hNdef : ∀ x, x ∈ N ↔ LinearMap.range x.unop ≤ W ∧
      (LinearMap.range x.unop).carrier.Countable)
    {ι : Type} (D : ι → Submodule ℚ V)
    (hD : ∀ i, D i ≤ W ∧ (D i).carrier.Countable)
    (hind : iSupIndep (fun i => L (D i)))
    (hsup : iSup (fun i => L (D i)) = N) : False := by
  classical
  have key : ∀ (F : Finset ι) (j : ι), j ∉ F →
      D j ≤ ⨆ i ∈ F, D i → D j = ⊥ := by
    intro F j hj hle
    have hL1 : L (D j) ≤ L (⨆ i ∈ F, D i) := L_mono hle
    rw [L_biSup_finite F D] at hL1
    have hL2 : (⨆ i ∈ F, L (D i)) ≤ ⨆ i, ⨆ _ : i ≠ j, L (D i) := by
      apply iSup_le
      intro i
      apply iSup_le
      intro hi
      have hij : i ≠ j := by
        intro h
        subst h
        exact hj hi
      exact le_iSup_of_le i (le_iSup_of_le hij (le_rfl : L (D i) ≤ L (D i)))
    have hdisj := (iSupIndep_def.mp hind) j
    have hbot : L (D j) = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      exact (Submodule.disjoint_def.mp hdisj) x hx (hL1.trans hL2 hx)
    by_contra hDj
    obtain ⟨q, hq⟩ := Submodule.exists_isCompl (D j)
    let e := (D j).projection q hq
    have heL : MulOpposite.op e ∈ L (D j) := by
      change LinearMap.range e ≤ D j
      rw [Submodule.range_projection hq]
    have he0 : MulOpposite.op e = 0 := by
      rw [hbot] at heL
      exact heL
    have he : e = 0 := MulOpposite.op_injective he0
    have hrange : LinearMap.range e = ⊥ := by
      rw [he]
      exact LinearMap.range_zero
    rw [Submodule.range_projection hq] at hrange
    exact hDj hrange
  have hE : ∃ E : Submodule ℚ V, E ≤ W ∧ E.carrier.Countable ∧
      ∀ F : Finset ι, ¬ E ≤ ⨆ i ∈ F, D i := by
    by_cases hI : {i | D i ≠ ⊥}.Finite
    · let F0 := hI.toFinset
      let E0 := ⨆ i ∈ F0, D i
      have hE0count : E0.carrier.Countable := by
        apply countable_biSup_finite F0 D
        intro i hi
        exact (hD i).2
      have hnotsub : ¬ W.carrier ⊆ E0.carrier := by
        intro hsub
        apply hW
        exact Set.Countable.mono hsub hE0count
      obtain ⟨w, hwW, hwE0⟩ := Set.not_subset.mp hnotsub
      refine ⟨ℚ ∙ w, (Submodule.span_singleton_le_iff_mem w W).mpr hwW,
        countable_span_singleton w, ?_⟩
      intro F hEF
      have hF_le : (⨆ i ∈ F, D i) ≤ E0 := by
        apply iSup_le
        intro i
        apply iSup_le
        intro hi
        by_cases hDi : D i = ⊥
        · rw [hDi]
          exact bot_le
        · have hiF0 : i ∈ F0 := hI.mem_toFinset.mpr hDi
          exact le_iSup_of_le i (le_iSup_of_le hiF0 le_rfl)
      exact hwE0 (hF_le (hEF (Submodule.mem_span_singleton_self w)))
    · have hIinf : {i | D i ≠ ⊥}.Infinite := Set.not_finite.mp hI
      let e := hIinf.natEmbedding
      let j : ℕ → ι := fun n => (e n : ι)
      let E := ⨆ n, D (j n)
      have hE_le : E ≤ W := iSup_le fun n => (hD (j n)).1
      have hEcount : E.carrier.Countable := countable_iSup (fun n => D (j n)) (fun n => (hD (j n)).2)
      refine ⟨E, hE_le, hEcount, ?_⟩
      intro F hEF
      have hjinj : Function.Injective j := by
        intro a b hab
        exact e.injective (Subtype.ext hab)
      have hrange_inf : (Set.range j).Infinite := Set.infinite_range_of_injective hjinj
      obtain ⟨a, ha_range, ha_F⟩ := hrange_inf.exists_notMem_finset F
      obtain ⟨n, rfl⟩ := ha_range
      have hle : D (j n) ≤ ⨆ i ∈ F, D i := (le_iSup (fun n => D (j n)) n).trans hEF
      have hzero := key F (j n) ha_F hle
      exact (e n).2 hzero
  obtain ⟨E, hE_le, hEcount, hEnot⟩ := hE
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl E
  let e := E.projection q hq
  have hrange : LinearMap.range e = E := Submodule.range_projection hq
  have heN : MulOpposite.op e ∈ N := by
    apply (hNdef _).mpr
    constructor
    · rw [MulOpposite.unop_op, hrange]
      exact hE_le
    · rw [MulOpposite.unop_op, hrange]
      exact hEcount
  have hesup : MulOpposite.op e ∈ ⨆ i, L (D i) := hsup ▸ heN
  obtain ⟨f, hf, hfsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hesup
  let F := f.support
  have hmemF : MulOpposite.op e ∈ ⨆ i ∈ F, L (D i) := by
    rw [← hfsum]
    rw [Finsupp.sum]
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (hf i))
  have hrangele : LinearMap.range e ≤ ⨆ i ∈ F, D i := by
    have hb := range_le_of_mem_biSup_L (p := fun i => i ∈ F) hmemF
    rw [MulOpposite.unop_op] at hb
    exact hb
  rw [hrange] at hrangele
  exact hEnot F hrangele

lemma rightSemihereditary_End (V : Type) [AddCommGroup V] [Module ℚ V] :
    Src.S_mo_153479.RightSemihereditary (Module.End ℚ V) := by
  classical
  intro I hI
  obtain ⟨s, hsfin, hsspan⟩ := Submodule.fg_def.mp hI
  let F := hsfin.toFinset
  have hFcoe : (F : Set (Module.End ℚ V)ᵐᵒᵖ) = s := hsfin.coe_toFinset
  have hIeq : I = ⨆ x ∈ s, Submodule.span (Module.End ℚ V)ᵐᵒᵖ {x} := by
    rw [← hsspan]
    exact Submodule.span_eq_iSup_of_singleton_spans s
  have hIeqF : (⨆ x ∈ s, Submodule.span (Module.End ℚ V)ᵐᵒᵖ {x}) =
      ⨆ x ∈ F, Submodule.span (Module.End ℚ V)ᵐᵒᵖ {x} := by
    apply le_antisymm
    · apply iSup_le
      intro x
      apply iSup_le
      intro hx
      exact le_iSup_of_le x (le_iSup_of_le (hsfin.mem_toFinset.mpr hx) le_rfl)
    · apply iSup_le
      intro x
      apply iSup_le
      intro hx
      exact le_iSup_of_le x (le_iSup_of_le (hsfin.mem_toFinset.mp hx) le_rfl)
  have hIL : (⨆ x ∈ F, Submodule.span (Module.End ℚ V)ᵐᵒᵖ {x}) =
      ⨆ x ∈ F, L (LinearMap.range x.unop) := by
    apply iSup_congr
    intro x
    apply iSup_congr
    intro hx
    exact span_singleton_eq_L x
  have hLsum : (⨆ x ∈ F, L (LinearMap.range x.unop)) =
      L (⨆ x ∈ F, LinearMap.range x.unop) :=
    (L_biSup_finite F (fun x => LinearMap.range x.unop)).symm
  have hIfinal : I = L (⨆ x ∈ F, LinearMap.range x.unop) :=
    hIeq.trans (hIeqF.trans (hIL.trans hLsum))
  rw [hIfinal]
  exact projective_L _
end Kaplansky
lemma countable_sup (B C : Submodule ℚ V) (hB : B.carrier.Countable) (hC : C.carrier.Countable) :
    (B ⊔ C).carrier.Countable := by
  classical
  let D : Bool → Submodule ℚ V := fun b => if b then B else C
  have hD : ∀ b, (D b).carrier.Countable := by
    intro b
    cases b
    · exact hC
    · exact hB
  have h := countable_iSup D hD
  have hsup : (⨆ b, D b) = B ⊔ C := by
    apply le_antisymm
    · apply iSup_le
      intro b
      cases b
      · exact le_sup_right
      · exact le_sup_left
    · apply sup_le
      · exact le_iSup_of_le true le_rfl
      · exact le_iSup_of_le false le_rfl
  rwa [hsup] at h

lemma projective_iSup {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    {ι : Type} (C : ι → Submodule R M)
    (hC : ∀ i, Module.Projective R (C i)) (hi : iSupIndep C) :
    Module.Projective R (↥(⨆ i, C i)) := by
  classical
  let f := DFinsupp.lsum ℕ (fun i => (C i).subtype)
  have hf_inj : Function.Injective f := hi.dfinsupp_lsum_injective
  have hf_range : LinearMap.range f = ⨆ i, C i := (Submodule.iSup_eq_range_dfinsupp_lsum C).symm
  let fc := f.codRestrict (⨆ i, C i) (by
    intro x
    rw [← hf_range]
    exact LinearMap.mem_range_self f x)
  have hfc_inj : Function.Injective fc := fun a b h => hf_inj (congrArg Subtype.val h)
  have hfc_surj : Function.Surjective fc := by
    intro y
    have hy : (y : M) ∈ LinearMap.range f := by
      rw [hf_range]
      exact y.2
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  let e := LinearEquiv.ofBijective fc ⟨hfc_inj, hfc_surj⟩
  haveI : Module.Projective R (⨁ i, ↥(C i)) := Module.Projective.directSum
  exact Module.Projective.of_equiv' e

lemma phi_iSup {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    {ι : Type} (C : ι → Submodule R M) (hC : iSupIndep C)
    {N : Type} [AddCommGroup N] [Module R N]
    (φ : ∀ i, ↥(C i) →ₗ[R] N) :
    ∃ Φ : ↥(⨆ i, C i) →ₗ[R] N, LinearMap.range Φ = ⨆ i, LinearMap.range (φ i) := by
  classical
  let f := DFinsupp.lsum ℕ (fun i => (C i).subtype)
  have hf_inj : Function.Injective f := hC.dfinsupp_lsum_injective
  have hf_range : LinearMap.range f = ⨆ i, C i := (Submodule.iSup_eq_range_dfinsupp_lsum C).symm
  let fc := f.codRestrict (⨆ i, C i) (by
    intro x
    rw [← hf_range]
    exact LinearMap.mem_range_self f x)
  have hfc_inj : Function.Injective fc := fun a b h => hf_inj (congrArg Subtype.val h)
  have hfc_surj : Function.Surjective fc := by
    intro y
    have hy : (y : M) ∈ LinearMap.range f := by
      rw [hf_range]
      exact y.2
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  let e := LinearEquiv.ofBijective fc ⟨hfc_inj, hfc_surj⟩
  let g := DFinsupp.lsum ℕ φ
  refine ⟨g.comp e.symm.toLinearMap, ?_⟩
  have hrange : LinearMap.range (g.comp e.symm.toLinearMap) = LinearMap.range g := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨e.symm x, rfl⟩
    · rintro _ ⟨x, rfl⟩
      refine ⟨e x, ?_⟩
      simp
  rw [hrange]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hsum : g x = ∑ i ∈ x.support, φ i (x i) := by
      rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]
      apply DFinsupp.sum_of_support_subset (s := x.support) (Finset.Subset.refl _)
      intro i hi
      simp
    rw [hsum]
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.mem_iSup_of_mem i ⟨x i, rfl⟩
  · apply iSup_le
    intro i
    rintro _ ⟨x, rfl⟩
    refine ⟨DFinsupp.single i x, ?_⟩
    exact DFinsupp.lsum_single ℕ φ i x
end EndIdeals


section Concrete

/-- The auxiliary countable-dimensional space whose countable subspaces index the
independent copies. -/
abbrev W0 := ℝ →₀ ℚ

/-- Countable-dimensional subspaces of `W0`. -/
abbrev I := {D : Submodule ℚ W0 // D.carrier.Countable}

/-- The index set of the basis of the ambient vector space. -/
abbrev Idx := ℝ ⊕ (I × ℕ)

/-- The ambient vector space. -/
abbrev V := Idx →₀ ℚ

/-- The inclusion of the auxiliary space as the left summand. -/
noncomputable def ι : W0 →ₗ[ℚ] V := Finsupp.lmapDomain ℚ ℚ (Sum.inl : ℝ → Idx)

/-- The left summand, an uncountable subspace. -/
noncomputable def W : Submodule ℚ V := LinearMap.range ι

/-- The independent copy indexed by `D`. -/
noncomputable def B (D : I) : Submodule ℚ V :=
  Finsupp.supported ℚ ℚ (Set.range fun n : ℕ => Sum.inr (D, n))

lemma factor_linear {B : Type} [AddCommGroup B] [Module ℚ B]
    {f : V →ₗ[ℚ] V} {g : B →ₗ[ℚ] V} (h : LinearMap.range f ≤ LinearMap.range g) :
    ∃ a : V →ₗ[ℚ] B, g.comp a = f := by
  classical
  obtain ⟨s, hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  refine ⟨s.comp (f.codRestrict (LinearMap.range g) (fun v => h (LinearMap.mem_range_self f v))), ?_⟩
  refine LinearMap.ext (fun v => ?_)
  have hs' : ∀ z : LinearMap.range g, g (s z) = z := by
    intro z
    have hz := LinearMap.congr_fun hs z
    exact congrArg Subtype.val hz
  exact hs' _

lemma exists_surj_D (D : I) : ∃ g : ℕ → ↥D.1, Function.Surjective g := by
  haveI : Nonempty ↥D.1 := ⟨0, D.1.zero_mem⟩
  haveI : Countable ↥D.1 := D.2
  exact exists_surjective_nat _

lemma exists_s (D : I) :
    ∃ s : V →ₗ[ℚ] V, LinearMap.range (s.comp (B D).subtype) = D.1.map ι := by
  classical
  obtain ⟨g, hg_surj⟩ := exists_surj_D D
  let u : ℕ → Idx := fun n => Sum.inr (D, n)
  have u_inj : Function.Injective u := by
    intro a b h
    have h' := Sum.inr_injective h
    exact congrArg Prod.snd h'
  let v : Idx → V := fun i =>
    if h : i ∈ Set.range u then ι (g (Classical.choose h) : W0) else 0
  let s : V →ₗ[ℚ] V := Finsupp.linearCombination ℚ v
  refine ⟨s, ?_⟩
  have hv_image : v '' Set.range u = ι '' Set.range (fun n => (g n : W0)) := by
    ext z
    constructor
    · rintro ⟨i, ⟨n, rfl⟩, rfl⟩
      refine ⟨(g n : W0), ⟨n, rfl⟩, ?_⟩
      have hu_mem : u n ∈ Set.range u := ⟨n, rfl⟩
      have hchoose : Classical.choose hu_mem = n :=
        u_inj (Classical.choose_spec hu_mem)
      simp [v, dif_pos hu_mem, hchoose]
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      refine ⟨u n, ⟨n, rfl⟩, ?_⟩
      have hu_mem : u n ∈ Set.range u := ⟨n, rfl⟩
      have hchoose : Classical.choose hu_mem = n :=
        u_inj (Classical.choose_spec hu_mem)
      simp [v, dif_pos hu_mem, hchoose]
  have hg_span : Submodule.span ℚ (Set.range (fun n => (g n : W0))) = D.1 := by
    have hrange : Set.range (fun n => (g n : W0)) = D.1.carrier := by
      ext x
      constructor
      · rintro ⟨n, rfl⟩
        exact (g n).2
      · intro hx
        obtain ⟨n, hn⟩ := hg_surj ⟨x, hx⟩
        exact ⟨n, by simpa using congrArg Subtype.val hn⟩
    rw [hrange]
    exact D.1.span_eq
  have hspan_map : Submodule.span ℚ (ι '' Set.range (fun n => (g n : W0))) = D.1.map ι := by
    rw [← Submodule.map_span, hg_span]
  have hrange_s : LinearMap.range (s.comp (B D).subtype) = Submodule.span ℚ (v '' Set.range u) := by
    let LCO := Finsupp.linearCombinationOn Idx V ℚ v (Set.range u)
    have hLCO : LinearMap.range LCO = ⊤ := Finsupp.linearCombinationOn_range (α := Idx) (M := V) ℚ (Set.range u)
    apply le_antisymm
    · rintro _ ⟨b, rfl⟩
      exact (LCO ⟨b.1, b.2⟩).2
    · intro y hy
      have hy' : (⟨y, hy⟩ : Submodule.span ℚ (v '' Set.range u)) ∈ LinearMap.range LCO := by
        rw [hLCO]
        trivial
      obtain ⟨F, hF⟩ := hy'
      exact ⟨⟨F.1, F.2⟩, congrArg Subtype.val hF⟩
  rw [hrange_s, hv_image, hspan_map]

lemma exists_phi (s : V →ₗ[ℚ] V) (Bs : Submodule ℚ V) :
    ∃ φ : ↥(L Bs) →ₗ[(Module.End ℚ V)ᵐᵒᵖ] (Module.End ℚ V)ᵐᵒᵖ,
      LinearMap.range φ = L (LinearMap.range (s.comp Bs.subtype)) := by
  classical
  let φ : ↥(L Bs) →ₗ[(Module.End ℚ V)ᵐᵒᵖ] (Module.End ℚ V)ᵐᵒᵖ :=
    { toFun := fun x => MulOpposite.op (s.comp x.1.unop)
      map_add' := by
        intro x y
        change MulOpposite.op (s.comp (x + y).1.unop) =
          MulOpposite.op (s.comp x.1.unop) + MulOpposite.op (s.comp y.1.unop)
        rw [← MulOpposite.op_add]
        congr 1
        rw [show (x + y).1 = x.1 + y.1 from rfl, MulOpposite.unop_add, LinearMap.comp_add]
      map_smul' := by
        intro c x
        change MulOpposite.op (s.comp (c • x).1.unop) =
          c • MulOpposite.op (s.comp x.1.unop)
        rw [smul_eq_mul]
        rw [show (c • x).1 = c * x.1 from rfl, MulOpposite.unop_mul]
        change MulOpposite.op (s.comp (x.1.unop.comp c.unop)) =
          c * MulOpposite.op (s.comp x.1.unop)
        rw [← LinearMap.comp_assoc]
        change MulOpposite.op ((s.comp x.1.unop) * c.unop) =
          c * MulOpposite.op (s.comp x.1.unop)
        rw [MulOpposite.op_mul, MulOpposite.op_unop] }
  refine ⟨φ, ?_⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    -- range (s.comp x.1.unop) ≤ range (s.comp Bs.subtype)
    have hx2 : ∀ c, x.1.unop c ∈ Bs := fun c => x.2 (LinearMap.mem_range_self _ c)
    have hxB : Bs.subtype.comp (x.1.unop.codRestrict Bs hx2) = x.1.unop :=
      LinearMap.subtype_comp_codRestrict _ _ _
    change LinearMap.range (s.comp x.1.unop) ≤ LinearMap.range (s.comp Bs.subtype)
    rw [← hxB, ← LinearMap.comp_assoc]
    exact LinearMap.range_comp_le_range _ _
  · intro hy
    obtain ⟨a, ha⟩ := factor_linear (B := ↥Bs) (f := y.unop) (g := s.comp Bs.subtype) hy
    let x_end := Bs.subtype.comp a
    have hx_range : LinearMap.range x_end ≤ Bs := by
      rintro _ ⟨v, rfl⟩
      exact (a v).2
    let x : ↥(L Bs) := ⟨MulOpposite.op x_end, hx_range⟩
    refine ⟨x, ?_⟩
    change MulOpposite.op (s.comp x_end) = y
    have hcomp : s.comp x_end = y.unop := by
      change s.comp (Bs.subtype.comp a) = y.unop
      rw [← LinearMap.comp_assoc]
      exact ha
    rw [hcomp]
    exact MulOpposite.op_unop y


lemma iSupIndep_B : iSupIndep B := by
  classical
  apply (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero B).mpr
  intro s v hv hs D hD
  ext i
  by_cases hi : i ∈ (v D).support
  · -- i is in the D-copy basis range
    have hiD : i ∈ Set.range (fun n : ℕ => Sum.inr (D, n)) := hv D hD hi
    obtain ⟨n, hnD⟩ := hiD
    have hev : (∑ E ∈ s, v E) i = 0 := by
      rw [hs]
      rfl
    rw [Finsupp.finset_sum_apply] at hev
    have hsum : ∑ E ∈ s, v E i = v D i := by
      apply Finset.sum_eq_single D
      · intro E hE hED
        -- i not in support of v E
        have hiE : i ∉ Set.range (fun n : ℕ => Sum.inr (E, n)) := by
          rintro ⟨m, hmn⟩
          have hEq : Sum.inr (E, m) = Sum.inr (D, n) := hmn.trans hnD.symm
          have h' := Sum.inr_injective hEq
          exact hED (congrArg Prod.fst h')
        have : i ∉ (v E).support := by
          intro hiEs
          exact hiE (hv E hE hiEs)
        exact Finsupp.notMem_support_iff.mp this
      · intro hDnot
        exact (hDnot hD).elim
    rw [hsum] at hev
    exact hev
  · exact Finsupp.notMem_support_iff.mp hi
lemma ι_injective : Function.Injective ι := by
  exact Finsupp.mapDomain_injective Sum.inl_injective

lemma W_not_countable : ¬ W.carrier.Countable := by
  classical
  intro hW
  haveI : Countable ↥W.carrier := hW
  let w : ℝ → ↥W.carrier := fun r =>
    ⟨ι (Finsupp.single r (1 : ℚ)), ⟨Finsupp.single r (1 : ℚ), rfl⟩⟩
  have hw_inj : Function.Injective w := by
    intro a b h
    have h' := Subtype.ext_iff.mp h
    have := ι_injective h'
    exact Finsupp.single_left_injective (one_ne_zero : (1 : ℚ) ≠ 0) this
  have hR : Countable ℝ := hw_inj.countable
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hR)

/-- The nonprojective right ideal: endomorphisms with countable range inside `W`. -/
noncomputable def N : Submodule (Module.End ℚ V)ᵐᵒᵖ (Module.End ℚ V)ᵐᵒᵖ where
  carrier := {x | LinearMap.range x.unop ≤ W ∧ (LinearMap.range x.unop).carrier.Countable}
  add_mem' := by
    intro x y hx hy
    refine ⟨(LinearMap.range_add_le x.unop y.unop).trans (sup_le hx.1 hy.1), ?_⟩
    have hsup : (LinearMap.range x.unop ⊔ LinearMap.range y.unop).carrier.Countable :=
      countable_sup _ _ hx.2 hy.2
    exact Set.Countable.mono
      (SetLike.coe_subset_coe.mpr (LinearMap.range_add_le x.unop y.unop)) hsup
  zero_mem' := by
    refine ⟨LinearMap.range_zero.le.trans bot_le, ?_⟩
    exact Set.Countable.mono (SetLike.coe_subset_coe.mpr (LinearMap.range_zero.le))
      (Set.finite_singleton 0).countable
  smul_mem' := by
    intro a x hx
    refine ⟨?_, ?_⟩
    · change LinearMap.range (a * x).unop ≤ W
      rw [MulOpposite.unop_mul]
      exact (LinearMap.range_comp_le_range a.unop x.unop).trans hx.1
    · change (LinearMap.range (a * x).unop).carrier.Countable
      rw [MulOpposite.unop_mul]
      exact Set.Countable.mono
        (SetLike.coe_subset_coe.mpr (LinearMap.range_comp_le_range a.unop x.unop)) hx.2

lemma mem_N (x : (Module.End ℚ V)ᵐᵒᵖ) :
    x ∈ N ↔ LinearMap.range x.unop ≤ W ∧ (LinearMap.range x.unop).carrier.Countable := Iff.rfl

lemma N_eq_iSup : N = ⨆ D : I, L (D.1.map ι) := by
  classical
  apply le_antisymm
  · intro x hx
    let E := LinearMap.range x.unop
    have hE_le : E ≤ W := hx.1
    have hEcount : E.carrier.Countable := hx.2
    let D0 := E.comap ι
    have hD0count : D0.carrier.Countable :=
      hEcount.preimage ι_injective
    let D : I := ⟨D0, hD0count⟩
    have hDmap : D0.map ι = E := by
      rw [Submodule.map_comap_eq]
      exact inf_eq_right.mpr hE_le
    have hxL : x ∈ L E := (mem_L E x).mpr le_rfl
    have : x ∈ L (D.1.map ι) := hDmap.symm ▸ hxL
    exact Submodule.mem_iSup_of_mem D this
  · apply iSup_le
    intro D
    intro x hx
    change LinearMap.range x.unop ≤ D.1.map ι at hx
    refine ⟨hx.trans LinearMap.map_le_range, ?_⟩
    -- range x ≤ D.map ι; D.map ι countable (image of countable D)
    have hDcount : (D.1.map ι).carrier.Countable := by
      -- map carrier = ι '' D.carrier
      have : (D.1.map ι).carrier = ι '' D.1.carrier := Submodule.map_coe ι D.1
      rw [this]
      exact D.2.image ι
    exact Set.Countable.mono (SetLike.coe_subset_coe.mpr hx) hDcount
end Concrete

/-- The negative answer to the question. -/
theorem claim_holds : Src.S_mo_153479.Claim := by
  classical
  intro h
  -- The ring is the endomorphism ring of the concrete vector space.
  let A := Module.End ℚ V
  let Λ := Aᵐᵒᵖ
  have hRSE : Src.S_mo_153479.RightSemihereditary A := rightSemihereditary_End V
  -- The projective right ideal, as a left ideal of the opposite ring.
  let S : Submodule Λ Λ := ⨆ D : I, L (B D)
  have hLind : iSupIndep (fun D : I => L (B D)) := iSupIndep_L iSupIndep_B
  have hSproj : Module.Projective Λ ↥S :=
    projective_iSup (fun D : I => L (B D)) (fun D => projective_L (B D)) hLind
  -- Choose the maps witnessing that each summand has image the corresponding
  -- countable-dimensional piece of `W`.
  choose s hs using exists_s
  choose φ hφ using fun D : I => exists_phi (s D) (B D)
  have hφ' : ∀ D : I, LinearMap.range (φ D) = L (D.1.map ι) := by
    intro D
    rw [hφ D, hs D]
  obtain ⟨Φ, hΦ⟩ := phi_iSup (fun D : I => L (B D)) hLind (N := Λ) φ
  have hΦN : LinearMap.range Φ = N :=
    hΦ.trans ((iSup_congr hφ').trans N_eq_iSup.symm)
  -- The image is not projective.
  have hNnp : ¬ Module.Projective Λ ↥N := by
    intro hNproj
    obtain ⟨ι0, D0, hD0, hind0, hsup0⟩ :=
      N_decomp hNproj (by intro x hx; exact hx)
    exact no_principal_decomposition W_not_countable N (fun x => mem_N x) D0 hD0 hind0 hsup0
  -- Reduce to the original statement.
  have hC : Module.Projective Λ Λ := inferInstance
  obtain ⟨P, hPadd, hPmod, hPproj, F, S', hF, hS', hsum⟩ :=
    reduction S hSproj Λ hC Φ N hΦN hNnp
  letI := hPadd
  letI := hPmod
  exact hsum (h A hRSE P hPproj F S' hF hS')
end Task

namespace Src.S_mo_153479.Bridge

theorem rightSemihereditary_iff (R : Type) [Ring R] :
    OMA.S_mo_153479.RightSemihereditary R ↔ RightSemihereditary R := Iff.rfl

end Src.S_mo_153479.Bridge

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_153479.main) := by
  intro H
  apply Task.claim_holds
  intro R _ hR P _ _ hP F S hF hS
  haveI := hP
  exact H R ((Src.S_mo_153479.Bridge.rightSemihereditary_iff R).2 hR) P F S hF hS
