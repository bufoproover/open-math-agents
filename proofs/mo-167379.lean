import OMAStatements.S_mo_167379

namespace Src.S_mo_167379

def Claim : Prop := ∀ {A : Type*} {B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (M : Matrix A B ℝ) (G' : A → Set B),
    let V : Submodule ℝ (B → ℝ) := Submodule.span ℝ (Set.range (fun i : A => M i))
    let U : A → Submodule ℝ (B → ℝ) :=
      fun i => V ⊓ Submodule.pi (G' i)ᶜ (fun _ => (⊥ : Submodule ℝ ℝ))
    (∃ P : Matrix.GeneralLinearGroup A ℝ,
      ∀ i : A, Function.support (fun j : B => ((P : Matrix A A ℝ) * M) i j) = G' i) ↔
      (∀ (i : A) (j : B), j ∈ G' i → ∃ v : B → ℝ, v ∈ U i ∧ v j ≠ 0) ∧
      (∀ I : Finset A,
        Module.finrank ℝ ↥V + I.card ≤ Fintype.card A + Module.finrank ℝ ↥(I.sup U))

end Src.S_mo_167379

open Submodule

namespace Task

universe u v

lemma sup_map_aux {A : Type*} {E Q : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup Q] [Module ℝ Q] (f : E →ₗ[ℝ] Q) (U : A → Submodule ℝ E)
    (I : Finset A) :
    I.sup (fun i => (U i).map f) = (I.sup U).map f := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
      rw [Finset.sup_insert, Finset.sup_insert, ih, Submodule.map_sup]

lemma core_select {A : Type*} [DecidableEq A]
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (U : A → Submodule ℝ E) (s : Finset A) :
    (∀ I : Finset A, I ⊆ s →
      (Module.finrank ℝ E : ℤ) + I.card ≤ s.card + Module.finrank ℝ ↥(I.sup U)) →
    ∃ w : A → E, (∀ i ∈ s, w i ∈ U i) ∧
      Submodule.span ℝ (w '' (s : Set A)) = ⊤ := by
  classical
  induction s using Finset.induction_on generalizing E U with
  | empty =>
      intro H
      refine ⟨fun _ => 0, ?_, ?_⟩
      · simp
      · have h := H ∅ (Finset.empty_subset _)
        rw [Finset.sup_empty, finrank_bot] at h
        simp at h
        have hs : Subsingleton E := (Module.finrank_eq_zero_iff_of_free ℝ E).mp h
        rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty]
        rw [Submodule.eq_top_iff']
        intro x
        exact (Submodule.mem_bot ℝ).mpr (Subsingleton.elim x 0)
  | insert a s ha ih =>
      intro H
      have hcard_insert : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
      have hproper : ∀ I : {I : Finset A // I ⊆ s ∧
            (Module.finrank ℝ ↥(I.sup U) : ℤ) =
              (Module.finrank ℝ E : ℤ) - (insert a s).card + I.card},
            (I.1.sup U).comap (U a).subtype ≠ ⊤ := by
        intro I
        rw [Ne, Submodule.comap_subtype_eq_top]
        intro hle
        have hsup : (insert a I.1).sup U = I.1.sup U := by
          rw [Finset.sup_insert]
          exact sup_eq_right.mpr hle
        have hIsub : insert a I.1 ⊆ insert a s := Finset.insert_subset_insert a I.2.1
        have hia : a ∉ I.1 := fun hia => ha (I.2.1 hia)
        have hcardI : (insert a I.1).card = I.1.card + 1 := Finset.card_insert_of_notMem hia
        have hHall := H (insert a I.1) hIsub
        rw [hsup, hcardI] at hHall
        have ht := I.2.2
        have hHall' : (Module.finrank ℝ E : ℤ) + ((I.1.card : ℤ) + 1) ≤
            (insert a s).card + (Module.finrank ℝ ↥(I.1.sup U) : ℤ) := by
          push_cast at hHall
          exact hHall
        omega
      haveI : Finite {I : Finset A // I ⊆ s ∧
            (Module.finrank ℝ ↥(I.sup U) : ℤ) =
              (Module.finrank ℝ E : ℤ) - (insert a s).card + I.card} := by
        apply Finite.of_injective
          (fun I => (⟨I.1, Finset.mem_powerset.mpr I.2.1⟩ : ↥s.powerset))
        intro x y h
        apply Subtype.ext
        exact congrArg (fun z : ↥s.powerset => z.1) h
      obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
        (fun I : {I : Finset A // I ⊆ s ∧
            (Module.finrank ℝ ↥(I.sup U) : ℤ) =
              (Module.finrank ℝ E : ℤ) - (insert a s).card + I.card} =>
            (I.1.sup U).comap (U a).subtype) hproper
      let wa : E := x.1
      have hwa : wa ∈ U a := x.2
      have hwa_avoid : ∀ I : Finset A, I ⊆ s →
          (Module.finrank ℝ ↥(I.sup U) : ℤ) =
            (Module.finrank ℝ E : ℤ) - (insert a s).card + I.card →
          wa ∉ I.sup U := by
        intro I hIs ht hwmem
        apply hx ⟨I, hIs, ht⟩
        exact hwmem
      let W : Submodule ℝ E := Submodule.span ℝ {wa}
      let Q := E ⧸ W
      let U' : A → Submodule ℝ Q := fun i => (U i).map W.mkQ
      have H' : ∀ I : Finset A, I ⊆ s →
          (Module.finrank ℝ Q : ℤ) + I.card ≤
            s.card + Module.finrank ℝ ↥(I.sup U') := by
        intro I hIs
        have hIsub' : I ⊆ insert a s := hIs.trans (Finset.subset_insert a s)
        have hHall := H I hIsub'
        have hsupmap : I.sup U' = (I.sup U).map W.mkQ := sup_map_aux W.mkQ U I
        let f := W.mkQ.comp (I.sup U).subtype
        have hrange : LinearMap.range f = I.sup U' := by
          rw [hsupmap]
          change LinearMap.range (W.mkQ.comp (I.sup U).subtype) = (I.sup U).map W.mkQ
          rw [LinearMap.range_comp, Submodule.range_subtype]
        have hrn := LinearMap.finrank_range_add_finrank_ker f
        have hrange_fin : Module.finrank ℝ ↥(LinearMap.range f) =
            Module.finrank ℝ ↥(I.sup U') := by rw [hrange]
        have hker_le : Module.finrank ℝ ↥(LinearMap.ker f) ≤ Module.finrank ℝ ↥W := by
          let g : LinearMap.ker f →ₗ[ℝ] ↥W := LinearMap.codRestrict W
            ((I.sup U).subtype.comp (LinearMap.ker f).subtype) (by
              intro x
              have hx0 : f x.1 = 0 := LinearMap.mem_ker.mp x.2
              exact (Submodule.Quotient.mk_eq_zero W).mp hx0)
          have hg : Function.Injective g := by
            intro x y hxy
            apply Subtype.ext
            apply Subtype.ext
            exact congrArg (fun z : ↥W => z.1) hxy
          exact LinearMap.finrank_le_finrank_of_injective hg
        have hquot := W.finrank_quotient_add_finrank
        set r := Module.finrank ℝ E
        set m := (insert a s).card
        set dimU := Module.finrank ℝ ↥(I.sup U)
        set d := Module.finrank ℝ ↥W
        set dimQ := Module.finrank ℝ Q
        set dimU' := Module.finrank ℝ ↥(I.sup U')
        set kerdim := Module.finrank ℝ ↥(LinearMap.ker f)
        have hrnZ : (dimU' : ℤ) + kerdim = dimU := by
          rw [hrange_fin] at hrn
          exact_mod_cast hrn
        have hkerZ : (kerdim : ℤ) ≤ d := by exact_mod_cast hker_le
        have hquotZ : (dimQ : ℤ) + d = r := by exact_mod_cast hquot
        by_cases htight : (dimU : ℤ) = r - m + I.card
        · have hwa_not : wa ∉ I.sup U := hwa_avoid I hIs htight
          have hwa_ne : wa ≠ 0 := fun h0 => hwa_not (h0 ▸ (I.sup U).zero_mem)
          have hWfin : d = 1 := by
            dsimp [d, W]
            exact finrank_span_singleton hwa_ne
          have hWinf : W ⊓ I.sup U = ⊥ := by
            rw [eq_bot_iff]
            intro y hy
            obtain ⟨hyW, hyI⟩ := hy
            dsimp [W] at hyW
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyW
            by_cases hc : c = 0
            · simp [hc]
            · exfalso
              apply hwa_not
              exact ((I.sup U).smul_mem_iff hc).mp hyI
          have hker_bot : LinearMap.ker f = ⊥ := by
            rw [eq_bot_iff]
            intro x hx
            have hxW : x.1 ∈ W := (Submodule.Quotient.mk_eq_zero W).mp (LinearMap.mem_ker.mp hx)
            have hxI : x.1 ∈ I.sup U := x.2
            have hmem : x.1 ∈ W ⊓ I.sup U := ⟨hxW, hxI⟩
            rw [hWinf] at hmem
            have hx0 : x.1 = 0 := (Submodule.mem_bot ℝ).mp hmem
            exact (Submodule.mem_bot ℝ).mpr (Subtype.ext hx0)
          have hker_fin : kerdim = 0 := by
            dsimp [kerdim]
            rw [hker_bot]
            exact finrank_bot ℝ ↥(I.sup U)
          rw [hWfin] at hquotZ
          have hker_finZ : (kerdim : ℤ) = 0 := by exact_mod_cast hker_fin
          omega
        · have hdim_gt : (dimU : ℤ) ≥ r - m + I.card + 1 := by omega
          omega
      obtain ⟨w', hw'mem, hw'span⟩ := ih U' H'
      have hpre : ∀ i ∈ s, ∃ w : E, w ∈ U i ∧ W.mkQ w = w' i := by
        intro i hi
        have hmem := hw'mem i hi
        change w' i ∈ (U i).map W.mkQ at hmem
        rcases Submodule.mem_map.mp hmem with ⟨w, hwU, hw⟩
        exact ⟨w, hwU, hw⟩
      choose w hwU hwQ using hpre
      let wt : A → E := fun i => if hi : i ∈ s then w i hi else 0
      have hwt_mem : ∀ i ∈ s, wt i ∈ U i := by
        intro i hi
        dsimp [wt]
        rw [dif_pos hi]
        exact hwU i hi
      have hwt_q : ∀ i ∈ s, W.mkQ (wt i) = w' i := by
        intro i hi
        dsimp [wt]
        rw [dif_pos hi]
        exact hwQ i hi
      let wfin : A → E := Function.update wt a wa
      have hwfin_mem : ∀ i ∈ insert a s, wfin i ∈ U i := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · simpa [wfin] using hwa
        · have hia : i ≠ a := fun h => ha (h.symm ▸ his)
          have hup : wfin i = wt i := Function.update_of_ne hia _ _
          rw [hup]
          exact hwt_mem i his
      refine ⟨wfin, hwfin_mem, ?_⟩
      let S : Submodule ℝ E := Submodule.span ℝ (wfin '' (insert a s : Set A))
      have hWle : W ≤ S := by
        have hwa_mem : wa ∈ S := by
          apply Submodule.subset_span
          refine ⟨a, ?_, ?_⟩
          · simp
          · simp [wfin]
        exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwa_mem)
      have hmap : S.map W.mkQ = ⊤ := by
        dsimp [S]
        rw [Submodule.map_span]
        have himg : W.mkQ '' (wfin '' (insert a s : Set A)) =
            insert 0 (w' '' (s : Set A)) := by
          ext y
          constructor
          · rintro ⟨x, ⟨i, hi, rfl⟩, rfl⟩
            have hmem_ins := Finset.mem_insert.mp (by simpa using hi)
            by_cases hia : i = a
            · subst i
              left
              have hupd : wfin a = wa := Function.update_self a wa wt
              rw [hupd]
              exact (Submodule.Quotient.mk_eq_zero W).mpr
                (Submodule.subset_span (Set.mem_singleton _))
            · right
              have his : i ∈ s := by
                rcases hmem_ins with h | h
                · exact absurd h hia
                · exact h
              refine ⟨i, his, ?_⟩
              have hup : wfin i = wt i := Function.update_of_ne hia _ _
              rw [hup]
              exact (hwt_q i his).symm
          · intro hy
            rcases hy with rfl | ⟨i, his, rfl⟩
            · refine ⟨wa, ⟨a, ?_, ?_⟩, ?_⟩
              · simp
              · simp [wfin]
              · exact (Submodule.Quotient.mk_eq_zero W).mpr
                  (Submodule.subset_span (Set.mem_singleton _))
            · have hia : i ≠ a := fun h => ha (h.symm ▸ his)
              refine ⟨wt i, ⟨i, ?_, ?_⟩, ?_⟩
              · simp [his]
              · have hup : wfin i = wt i := Function.update_of_ne hia _ _
                exact hup
              · exact hwt_q i his
        rw [himg]
        have hspan0 : Submodule.span ℝ (insert 0 (w' '' (s : Set A))) =
            Submodule.span ℝ (w' '' (s : Set A)) := by
          apply le_antisymm
          · apply Submodule.span_le.mpr
            intro y hy
            rcases hy with rfl | hy
            · exact Submodule.zero_mem _
            · exact Submodule.subset_span hy
          · exact Submodule.span_mono (Set.subset_insert _ _)
        rw [hspan0]
        exact hw'span
      have hsup : W ⊔ S = ⊤ := (Submodule.map_mkQ_eq_top W S).mp hmap
      have hS : S = ⊤ := by rwa [sup_eq_right.mpr hWle] at hsup
      simpa [S] using hS

lemma hall_of_spanning {A E : Type*} [Fintype A] [DecidableEq A] [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] (U : A → Submodule ℝ E) (w : A → E)
    (hw : ∀ i, w i ∈ U i) (hsp : Submodule.span ℝ (Set.range w) = ⊤)
    (I : Finset A) :
    Module.finrank ℝ E + I.card ≤ Fintype.card A + Module.finrank ℝ ↥(I.sup U) := by
  classical
  let W := I.sup U
  let Q := E ⧸ W
  let q : A → Q := fun i => W.mkQ (w i)
  have hmap : (Submodule.span ℝ (Set.range w)).map W.mkQ = ⊤ := by
    rw [hsp, Submodule.map_top, Submodule.range_mkQ]
  have hspanQ : Submodule.span ℝ (Set.range q) = ⊤ := by
    rw [Submodule.map_span] at hmap
    have himg : W.mkQ '' Set.range w = Set.range q := by
      ext y
      simp [q, Set.range_comp]
    rwa [himg] at hmap
  have hq_zero : ∀ i ∈ I, q i = 0 := by
    intro i hi
    dsimp [q]
    apply (Submodule.Quotient.mk_eq_zero W).mpr
    exact SetLike.le_def.mp (Finset.le_sup hi) (hw i)
  let J := {i : A // i ∉ I}
  have hspanJ : Submodule.span ℝ (Set.range (fun j : J => q j.1)) = ⊤ := by
    apply le_antisymm le_top
    rw [← hspanQ]
    apply Submodule.span_le.mpr
    rintro y ⟨i, rfl⟩
    by_cases hi : i ∈ I
    · rw [hq_zero i hi]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hfinQ : Module.finrank ℝ Q ≤ Fintype.card J := by
    have h := finrank_range_le_card (R := ℝ) (fun j : J => q j.1)
    dsimp [Set.finrank] at h
    rwa [hspanJ, finrank_top] at h
  have hcardJ : Fintype.card J = Fintype.card A - I.card := by
    dsimp [J]
    rw [Fintype.card_subtype_compl]
    congr 1
    exact Fintype.card_coe I
  have hquot := W.finrank_quotient_add_finrank
  dsimp [Q, W] at hquot hfinQ
  have hIcard : I.card ≤ Fintype.card A := Finset.card_le_univ I
  omega

lemma adjust_one {A E : Type*} [Fintype A] [DecidableEq A] [AddCommGroup E]
    [Module ℝ E] (i : A) (w u : A → E)
    (hsp : Submodule.span ℝ (Set.range w) = ⊤) (bad : Finset ℝ) :
    ∃ t ∉ bad,
      Submodule.span ℝ (Set.range (Function.update w i (w i + t • u i))) = ⊤ := by
  classical
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range (Function.update w i 0))
  have hS_le : S ≤ Submodule.span ℝ (Set.range w) := by
    apply Submodule.span_le.mpr
    rintro x ⟨j, rfl⟩
    by_cases hji : j = i
    · subst j
      simpa [Function.update_self] using Submodule.zero_mem (Submodule.span ℝ (Set.range w))
    · apply Submodule.subset_span
      exact ⟨j, by simp [Function.update_of_ne hji]⟩
  have hSup : S ⊔ Submodule.span ℝ {w i} = ⊤ := by
    have hle : Submodule.span ℝ (Set.range w) ≤ S ⊔ Submodule.span ℝ {w i} := by
      apply Submodule.span_le.mpr
      rintro x ⟨j, rfl⟩
      by_cases hji : j = i
      · subst j
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · apply Submodule.mem_sup_left
        apply Submodule.subset_span
        exact ⟨j, by simp [Function.update_of_ne hji]⟩
    rw [hsp] at hle
    exact top_le_iff.mp hle
  have hupd : ∀ t : ℝ, Submodule.span ℝ (Set.range (Function.update w i (w i + t • u i))) =
      S ⊔ Submodule.span ℝ {w i + t • u i} := by
    intro t
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨j, rfl⟩
      by_cases hji : j = i
      · subst j
        simpa [Function.update_self] using
          Submodule.mem_sup_right (Submodule.mem_span_singleton_self (w i + t • u i))
      · apply Submodule.mem_sup_left
        apply Submodule.subset_span
        exact ⟨j, by simp [Function.update_of_ne hji]⟩
    · apply sup_le
      · apply Submodule.span_le.mpr
        rintro x ⟨j, rfl⟩
        by_cases hji : j = i
        · subst j
          simpa [Function.update_self] using
            Submodule.zero_mem (Submodule.span ℝ (Set.range (Function.update w i (w i + t • u i))))
        · apply Submodule.subset_span
          exact ⟨j, by simp [Function.update_of_ne hji]⟩
      · apply Submodule.span_le.mpr
        rw [Set.singleton_subset_iff]
        apply Submodule.subset_span
        exact ⟨i, by simp⟩
  have hgood : ∀ t : ℝ, w i + t • u i ∉ S →
      Submodule.span ℝ (Set.range (Function.update w i (w i + t • u i))) = ⊤ := by
    intro t ht
    rw [hupd t]
    have hw_i : w i ∈ S ⊔ Submodule.span ℝ {w i + t • u i} := by
      have hu : u i ∈ S ⊔ Submodule.span ℝ {w i} := by
        rw [hSup]
        exact Submodule.mem_top
      rcases Submodule.mem_sup.mp hu with ⟨s0, hs0, z, hz, hsz⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hnew : w i + t • u i = (1 + t * c) • w i + t • s0 := by
        rw [← hsz]
        module
      have hcoef : 1 + t * c ≠ 0 := by
        intro hc0
        apply ht
        have hnew0 : w i + t • u i = t • s0 := by
          rw [hnew, hc0, zero_smul, zero_add]
        rw [hnew0]
        exact S.smul_mem t hs0
      have hsub : (1 + t * c) • w i = (w i + t • u i) - t • s0 := by
        rw [hnew]
        module
      have hw_i_eq : w i = (1 + t * c)⁻¹ • ((w i + t • u i) - t • s0) := by
        rw [← hsub]
        rw [inv_smul_smul₀ hcoef]
      have hmem_new : w i + t • u i ∈ S ⊔ Submodule.span ℝ {w i + t • u i} :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      have hmem_s : s0 ∈ S ⊔ Submodule.span ℝ {w i + t • u i} :=
        Submodule.mem_sup_left hs0
      have hrhs : (1 + t * c)⁻¹ • ((w i + t • u i) - t • s0) ∈
          S ⊔ Submodule.span ℝ {w i + t • u i} := by
        apply Submodule.smul_mem
        apply Submodule.sub_mem
        · exact hmem_new
        · exact Submodule.smul_mem _ t hmem_s
      rw [← hw_i_eq] at hrhs
      exact hrhs
    have hw_span : Submodule.span ℝ {w i} ≤ S ⊔ Submodule.span ℝ {w i + t • u i} := by
      apply Submodule.span_le.mpr
      rw [Set.singleton_subset_iff]
      exact hw_i
    apply eq_top_iff.mpr
    have hidem : S ⊔ (S ⊔ Submodule.span ℝ {w i + t • u i}) =
        S ⊔ Submodule.span ℝ {w i + t • u i} := by
      rw [← sup_assoc, sup_idem]
    calc
      ⊤ = S ⊔ Submodule.span ℝ {w i} := hSup.symm
      _ ≤ S ⊔ (S ⊔ Submodule.span ℝ {w i + t • u i}) := sup_le_sup_left hw_span S
      _ = S ⊔ Submodule.span ℝ {w i + t • u i} := hidem
  have hbad_unique : ∀ t₁ t₂ : ℝ, t₁ ≠ t₂ →
      Submodule.span ℝ (Set.range (Function.update w i (w i + t₁ • u i))) ≠ ⊤ →
      Submodule.span ℝ (Set.range (Function.update w i (w i + t₂ • u i))) ≠ ⊤ → False := by
    intro t₁ t₂ hne h1 h2
    have hn1 : w i + t₁ • u i ∈ S := by
      by_contra c
      exact h1 (hgood t₁ c)
    have hn2 : w i + t₂ • u i ∈ S := by
      by_contra c
      exact h2 (hgood t₂ c)
    have huS : u i ∈ S := by
      have hsub : (t₁ - t₂) • u i ∈ S := by
        have h := S.sub_mem hn1 hn2
        have heq : (t₁ - t₂) • u i = (w i + t₁ • u i) - (w i + t₂ • u i) := by module
        rw [heq]
        exact h
      have hsmul := S.smul_mem (t₁ - t₂)⁻¹ hsub
      rwa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at hsmul
    have hwS : w i ∈ S := by
      have h := S.sub_mem hn1 (S.smul_mem t₁ huS)
      have heq : w i = (w i + t₁ • u i) - t₁ • u i := by module
      rwa [heq]
    have hStop : S = ⊤ := by
      have hle : S ⊔ Submodule.span ℝ {w i} ≤ S := by
        apply sup_le le_rfl
        apply Submodule.span_le.mpr
        rw [Set.singleton_subset_iff]
        exact hwS
      rw [hSup] at hle
      exact top_le_iff.mp hle
    apply h1
    rw [hupd t₁, hStop]
    simp
  by_cases hex : ∃ t₀ : ℝ, Submodule.span ℝ (Set.range (Function.update w i (w i + t₀ • u i))) ≠ ⊤
  · rcases hex with ⟨t₀, ht₀⟩
    obtain ⟨t, ht⟩ := Finset.exists_notMem (insert t₀ bad)
    refine ⟨t, ?_, ?_⟩
    · intro hmem
      exact ht (Finset.mem_insert_of_mem hmem)
    · by_contra hfail
      apply hbad_unique t t₀ ?_ hfail ht₀
      intro h
      apply ht
      rw [h]
      exact Finset.mem_insert_self t₀ bad
  · push_neg at hex
    obtain ⟨t, ht⟩ := Finset.exists_notMem bad
    exact ⟨t, ht, hex t⟩

lemma adjust_all {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (V : Submodule ℝ (B → ℝ)) (G : A → Set B) (U : A → Submodule ℝ ↥V)
    (hUzero : ∀ i, ∀ v ∈ U i, ∀ j ∉ G i, (v : B → ℝ) j = 0)
    (w u : A → ↥V)
    (hsp : Submodule.span ℝ (Set.range w) = ⊤)
    (hwU : ∀ i, w i ∈ U i) (huU : ∀ i, u i ∈ U i)
    (hgood : ∀ i, Function.support (fun j => ((u i : B → ℝ) j)) = G i)
    (s : Finset A) :
    ∃ w' : A → ↥V, Submodule.span ℝ (Set.range w') = ⊤ ∧
      (∀ i ∈ s, Function.support (fun j => ((w' i : B → ℝ) j)) = G i) ∧
      (∀ i, w' i ∈ U i) ∧ ∀ i ∉ s, w' i = w i := by
  classical
  induction s using Finset.induction_on generalizing w u with
  | empty =>
      exact ⟨w, hsp, by simp, hwU, by simp⟩
  | insert i s hi ih =>
      let bad : Finset ℝ := Finset.univ.image (fun j : B =>
        if (u i : B → ℝ) j = 0 then 0 else - (w i : B → ℝ) j / (u i : B → ℝ) j)
      obtain ⟨t, htbad, hsp1⟩ := adjust_one i w u hsp bad
      let w1 : A → ↥V := Function.update w i (w i + t • u i)
      have hw1U : ∀ j, w1 j ∈ U j := by
        intro j
        by_cases hji : j = i
        · subst j
          dsimp [w1]
          rw [Function.update_self]
          exact (U i).add_mem (hwU i) ((U i).smul_mem t (huU i))
        · dsimp [w1]
          rw [Function.update_of_ne hji]
          exact hwU j
      have hsupp1 : Function.support (fun j => ((w1 i : B → ℝ) j)) = G i := by
        ext j
        simp only [Function.mem_support]
        have hw1j : (w1 i : B → ℝ) j = (w i : B → ℝ) j + t * (u i : B → ℝ) j := by
          dsimp [w1]
          rw [Function.update_self]
          rfl
        constructor
        · intro hj
          by_contra hjG
          have hw0 : (w i : B → ℝ) j = 0 := hUzero i (w i) (hwU i) j hjG
          have hu0 : (u i : B → ℝ) j = 0 := hUzero i (u i) (huU i) j hjG
          rw [hw1j, hw0, hu0, mul_zero, add_zero] at hj
          exact hj rfl
        · intro hjG
          have huj : (u i : B → ℝ) j ≠ 0 := by
            have hmem : j ∈ Function.support (fun j => ((u i : B → ℝ) j)) := by
              rw [hgood i]
              exact hjG
            exact hmem
          intro hzero
          apply htbad
          have hbadmem : (if (u i : B → ℝ) j = 0 then 0 else
              - (w i : B → ℝ) j / (u i : B → ℝ) j) ∈ bad := by
            apply Finset.mem_image.mpr
            exact ⟨j, Finset.mem_univ j, rfl⟩
          have h1 : (w i : B → ℝ) j + t * (u i : B → ℝ) j = 0 := by
            rw [← hw1j]
            exact hzero
          have hval : (if (u i : B → ℝ) j = 0 then 0 else
              - (w i : B → ℝ) j / (u i : B → ℝ) j) = t := by
            rw [if_neg huj]
            have htimes : t * (u i : B → ℝ) j = - (w i : B → ℝ) j := by
              linarith [h1]
            calc
              - (w i : B → ℝ) j / (u i : B → ℝ) j =
                  (t * (u i : B → ℝ) j) / (u i : B → ℝ) j := by rw [htimes]
              _ = t := by field_simp [huj]
          rwa [hval] at hbadmem
      obtain ⟨w', hsp', hsupp', hw'U, hagree⟩ := ih w1 u hsp1 hw1U huU hgood
      refine ⟨w', hsp', ?_, hw'U, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst j
          have h := hagree i hi
          rw [h]
          exact hsupp1
        · exact hsupp' j (by
            rcases Finset.mem_insert.mp hj with h | h
            · exact absurd h hji
            · exact h)
      · intro j hj
        have hjs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
        have hji : j ≠ i := fun h => hj (h.symm ▸ Finset.mem_insert_self i s)
        rw [hagree j hjs]
        dsimp [w1]
        rw [Function.update_of_ne hji]

lemma matrix_of_rowspace {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (M W : Matrix A B ℝ) (hWmem : ∀ i, W i ∈ Submodule.span ℝ (Set.range (fun i => M i)))
    (hWspan : Submodule.span ℝ (Set.range (fun i => W i)) =
      Submodule.span ℝ (Set.range (fun i => M i))) :
    ∃ P : Matrix.GeneralLinearGroup A ℝ, (P : Matrix A A ℝ) * M = W := by
  classical
  set V := Submodule.span ℝ (Set.range (fun i => M i))
  let vM : A → ↥V := fun i => ⟨M i, Submodule.subset_span (Set.mem_range_self i)⟩
  let vW : A → ↥V := fun i => ⟨W i, hWmem i⟩
  let T_M := Fintype.linearCombination ℝ vM
  let T_W := Fintype.linearCombination ℝ vW
  have hspanM : Submodule.span ℝ (Set.range vM) = ⊤ := by
    apply Submodule.map_injective_of_injective V.subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    have himg : V.subtype '' Set.range vM = Set.range (fun i => M i) := by
      ext x
      simp [vM]
    rw [himg]
  have hspanW : Submodule.span ℝ (Set.range vW) = ⊤ := by
    apply Submodule.map_injective_of_injective V.subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    have himg : V.subtype '' Set.range vW = Set.range (fun i => W i) := by
      ext x
      simp [vW]
    rw [himg]
    exact hWspan
  have hsurjM : Function.Surjective T_M := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact hspanM
  have hsurjW : Function.Surjective T_W := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact hspanW
  obtain ⟨S_M, hS_M⟩ := LinearMap.exists_rightInverse_of_surjective T_M
    (LinearMap.range_eq_top.mpr hsurjM)
  obtain ⟨S_W, hS_W⟩ := LinearMap.exists_rightInverse_of_surjective T_W
    (LinearMap.range_eq_top.mpr hsurjW)
  have hrM := LinearMap.finrank_range_add_finrank_ker T_M
  have hrW := LinearMap.finrank_range_add_finrank_ker T_W
  have hrangeM : Module.finrank ℝ ↥(LinearMap.range T_M) = Module.finrank ℝ ↥V := by
    rw [LinearMap.range_eq_top.mpr hsurjM, finrank_top]
  have hrangeW : Module.finrank ℝ ↥(LinearMap.range T_W) = Module.finrank ℝ ↥V := by
    rw [LinearMap.range_eq_top.mpr hsurjW, finrank_top]
  have hker : Module.finrank ℝ ↥(LinearMap.ker T_W) =
      Module.finrank ℝ ↥(LinearMap.ker T_M) := by
    omega
  let ψ := LinearEquiv.ofFinrankEq (LinearMap.ker T_W) (LinearMap.ker T_M) hker
  let p_W : (A → ℝ) →ₗ[ℝ] (A → ℝ) := LinearMap.id - S_W ∘ₗ T_W
  have hpW : ∀ x, p_W x ∈ LinearMap.ker T_W := by
    intro x
    rw [LinearMap.mem_ker]
    have hsec : (T_W ∘ₗ S_W) (T_W x) = T_W x := by
      rw [hS_W]
      rfl
    have hsub : T_W (p_W x) = T_W x - (T_W ∘ₗ S_W) (T_W x) := by
      simp [p_W]
    rw [hsub, hsec, sub_self]
  let p_W_ker : (A → ℝ) →ₗ[ℝ] LinearMap.ker T_W := LinearMap.codRestrict _ p_W hpW
  let Q : (A → ℝ) →ₗ[ℝ] (A → ℝ) :=
    S_M ∘ₗ T_W + (LinearMap.ker T_M).subtype ∘ₗ ψ.toLinearMap ∘ₗ p_W_ker
  have hQ_apply : ∀ x, Q x = S_M (T_W x) +
      (LinearMap.ker T_M).subtype (ψ ⟨p_W x, hpW x⟩) := by
    intro x
    rfl
  have hT_M_ker : ∀ z : LinearMap.ker T_M,
      T_M ((LinearMap.ker T_M).subtype z) = 0 := by
    intro z
    exact LinearMap.mem_ker.mp z.2
  have hQT : T_M ∘ₗ Q = T_W := by
    apply LinearMap.ext
    intro x
    have hsec : (T_M ∘ₗ S_M) (T_W x) = T_W x := by
      rw [hS_M]
      rfl
    change T_M (Q x) = T_W x
    rw [hQ_apply]
    rw [map_add, hT_M_ker]
    have hcomp : T_M (S_M (T_W x)) = (T_M ∘ₗ S_M) (T_W x) := rfl
    rw [hcomp, hsec, add_zero]
  have hQinj : Function.Injective Q := by
    have hker0 : ∀ x, Q x = 0 → x = 0 := by
      intro x hx
      have hT : T_W x = 0 := by
        have h := congrArg T_M hx
        have hQTx : T_M (Q x) = T_W x := LinearMap.congr_fun hQT x
        rw [hQTx] at h
        simpa using h
      have hp : p_W x = x := by
        dsimp [p_W]
        rw [hT]
        simp
      have hx' : (LinearMap.ker T_M).subtype (ψ ⟨p_W x, hpW x⟩) = 0 := by
        have hQx := hQ_apply x
        rw [hT, map_zero, zero_add] at hQx
        rw [hQx] at hx
        exact hx
      have hψ0 : ψ ⟨p_W x, hpW x⟩ = 0 := Submodule.subtype_injective _ hx'
      have hp0 : (⟨p_W x, hpW x⟩ : LinearMap.ker T_W) = 0 :=
        ψ.injective (by simpa using hψ0)
      have hp0' : p_W x = 0 := congrArg Subtype.val hp0
      rwa [hp] at hp0'
    intro x y hxy
    have hsub : x - y ∈ LinearMap.ker Q := by
      rw [LinearMap.mem_ker, map_sub, hxy, sub_self]
    have hxy0 := hker0 _ (LinearMap.mem_ker.mp hsub)
    exact sub_eq_zero.mp hxy0
  have hdetQ : LinearMap.det Q ≠ 0 := by
    rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hbot
    apply hbot
    exact LinearMap.ker_eq_bot.mpr hQinj
  let Q' := LinearMap.toMatrix' Q
  let P := Q'.transpose
  have hdetP : Matrix.det P ≠ 0 := by
    dsimp [P, Q']
    rw [Matrix.det_transpose, LinearMap.det_toMatrix']
    exact hdetQ
  let Pgl := Matrix.GeneralLinearGroup.mkOfDetNeZero P hdetP
  have hrow : ∀ i, vW i = ∑ k, Q' k i • vM k := by
    intro i
    have h1 := LinearMap.congr_fun hQT (Pi.single i 1)
    change T_M (Q (Pi.single i 1)) = T_W (Pi.single i 1) at h1
    have hQsingle : Q (Pi.single i 1) = Q'.col i := by
      ext k
      simp [Q', Matrix.col_apply, LinearMap.toMatrix'_apply]
    rw [hQsingle] at h1
    have hTW : T_W (Pi.single i 1) = vW i := by
      dsimp [T_W]
      rw [Fintype.linearCombination_apply_single]
      simp
    have hTM : T_M (Q'.col i) = ∑ k, Q' k i • vM k := by
      simp [T_M, Fintype.linearCombination_apply, Matrix.col_apply]
    rw [hTW, hTM] at h1
    exact h1.symm
  have hWM : P * M = W := by
    ext i j
    have h := congrArg (fun v : ↥V => (v : B → ℝ) j) (hrow i)
    dsimp [vW] at h
    have hsum : ((∑ k, Q' k i • vM k : ↥V) : B → ℝ) j =
        ∑ k, Q' k i * M k j := by
      simp [vM, Submodule.coe_sum, Submodule.coe_smul, Pi.smul_apply]
    calc
      (P * M) i j = ∑ k, P i k * M k j := Matrix.mul_apply
      _ = ∑ k, Q' k i * M k j := by
        apply Finset.sum_congr rfl
        intro k hk
        rfl
      _ = W i j := by
        rw [← hsum]
        exact h.symm
  refine ⟨Pgl, ?_⟩
  simpa [Pgl] using hWM

theorem claim_holds : Src.S_mo_167379.Claim := by
  intro A B _ _ _ M G'
  dsimp
  let V := Submodule.span ℝ (Set.range (fun i : A => M i))
  let U : A → Submodule ℝ (B → ℝ) := fun i =>
    V ⊓ Submodule.pi (G' i)ᶜ (fun _ => (⊥ : Submodule ℝ ℝ))
  have hsup_of : ∀ I : Finset A,
      (I.sup U).submoduleOf V = I.sup (fun i => (U i).submoduleOf V) := by
    intro I
    induction I using Finset.induction_on with
    | empty => simp [Submodule.submoduleOf]
    | insert i I hi ih =>
        have hUi : U i ≤ V := inf_le_left
        have hI : I.sup U ≤ V := Finset.sup_le (fun j _ => inf_le_left)
        rw [Finset.sup_insert, Finset.sup_insert,
          Submodule.submoduleOf_sup_of_le hUi hI, ih]
  have hdim_of : ∀ I : Finset A,
      Module.finrank ℝ ↥(I.sup (fun i => (U i).submoduleOf V)) =
        Module.finrank ℝ ↥(I.sup U) := by
    intro I
    rw [← hsup_of I]
    exact LinearEquiv.finrank_eq
      (Submodule.submoduleOfEquivOfLe (Finset.sup_le (fun j _ => inf_le_left)))
  constructor
  · rintro ⟨P, hP⟩
    have hrow_mem : ∀ i, ((P : Matrix A A ℝ) * M) i ∈ V := by
      intro i
      have hrow : ((P : Matrix A A ℝ) * M) i =
          ∑ k, (P : Matrix A A ℝ) i k • M k := by
        ext j
        simp [Matrix.mul_apply, Matrix.smul_apply, Finset.sum_apply]
      rw [hrow]
      apply Submodule.sum_mem
      intro k _
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
    have hmemU : ∀ i, ((P : Matrix A A ℝ) * M) i ∈ U i := by
      intro i
      refine ⟨hrow_mem i, ?_⟩
      intro j hj
      apply (Submodule.mem_bot ℝ).mpr
      by_contra hne
      have hnot : j ∉ Function.support (fun j => ((P : Matrix A A ℝ) * M) i j) := by
        rw [hP i]
        exact hj
      exact hnot (by simpa [Function.mem_support] using hne)
    let w : A → ↥V := fun i => ⟨((P : Matrix A A ℝ) * M) i, hrow_mem i⟩
    have hM_eq : M = (P⁻¹ : Matrix.GeneralLinearGroup A ℝ).1 * ((P : Matrix A A ℝ) * M) := by
      rw [← Matrix.mul_assoc, Units.inv_mul P, Matrix.one_mul]
    have hMrow_mem : ∀ i, M i ∈
        Submodule.span ℝ (Set.range (fun i => ((P : Matrix A A ℝ) * M) i)) := by
      intro i
      have hrow : M i = ∑ k, (P⁻¹ : Matrix.GeneralLinearGroup A ℝ).1 i k •
          (((P : Matrix A A ℝ) * M) k) := by
        have h := congrArg (fun N : Matrix A B ℝ => N i) hM_eq
        rw [h]
        ext j
        simp [Matrix.mul_apply, Matrix.smul_apply, Finset.sum_apply]
      rw [hrow]
      apply Submodule.sum_mem
      intro k _
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
    have hsp_w : Submodule.span ℝ (Set.range w) = ⊤ := by
      apply Submodule.map_injective_of_injective V.subtype_injective
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
      have himg : V.subtype '' Set.range w =
          Set.range (fun i => ((P : Matrix A A ℝ) * M) i) := by
        ext x
        simp [w]
      rw [himg]
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro x ⟨i, rfl⟩
        exact hrow_mem i
      · apply Submodule.span_le.mpr
        rintro x ⟨i, rfl⟩
        exact hMrow_mem i
    refine ⟨?_, ?_⟩
    · intro i j hj
      refine ⟨((P : Matrix A A ℝ) * M) i, hmemU i, ?_⟩
      have hmem : j ∈ Function.support (fun j => ((P : Matrix A A ℝ) * M) i j) := by
        rw [hP i]
        exact hj
      exact hmem
    · intro I
      have h := hall_of_spanning (fun i => (U i).submoduleOf V) w
        (fun i => hmemU i) hsp_w I
      rwa [hdim_of I] at h
  · rintro ⟨h1, h2⟩
    have hu : ∀ i, ∃ u : ↥V, u ∈ (U i).submoduleOf V ∧
        Function.support (fun j => ((u : B → ℝ) j)) = G' i := by
      intro i
      let ι := {j // j ∈ G' i}
      have hfin : ∀ j : ι, ∃ x ∈ U i,
          (LinearMap.proj j.1 : (B → ℝ) →ₗ[ℝ] ℝ) x ≠ 0 := by
        intro j
        exact h1 i j.1 j.2
      obtain ⟨x, hxU, hx⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
        (p := U i) (f := fun j : ι => (LinearMap.proj j.1 : (B → ℝ) →ₗ[ℝ] ℝ)) hfin
      have hxV : x ∈ V := SetLike.le_def.mp inf_le_left hxU
      refine ⟨⟨x, hxV⟩, hxU, ?_⟩
      ext j
      simp only [Function.mem_support]
      constructor
      · intro hj
        by_contra hjG
        have hx0 : x j = 0 := (Submodule.mem_bot ℝ).mp (hxU.2 j hjG)
        exact hj hx0
      · intro hjG
        exact hx ⟨j, hjG⟩
    choose u huU husupp using hu
    have hHall : ∀ I : Finset A, I ⊆ Finset.univ →
        (Module.finrank ℝ ↥V : ℤ) + I.card ≤
          (Finset.univ : Finset A).card +
            Module.finrank ℝ ↥(I.sup (fun i => (U i).submoduleOf V)) := by
      intro I _
      have h := h2 I
      rw [Finset.card_univ, hdim_of I]
      exact_mod_cast h
    obtain ⟨w0, hw0mem, hw0span⟩ :=
      core_select (fun i => (U i).submoduleOf V) (Finset.univ : Finset A) hHall
    have hsp0 : Submodule.span ℝ (Set.range w0) = ⊤ := by
      simpa [Finset.coe_univ, Set.image_univ] using hw0span
    have hUzero : ∀ i, ∀ v ∈ (U i).submoduleOf V, ∀ j ∉ G' i, (v : B → ℝ) j = 0 := by
      intro i v hv j hjG
      exact (Submodule.mem_bot ℝ).mp (hv.2 j hjG)
    obtain ⟨w', hsp', hsupp', hw'U, _⟩ := adjust_all V G'
      (fun i => (U i).submoduleOf V) hUzero w0 u hsp0
      (fun i => hw0mem i (Finset.mem_univ i)) huU husupp Finset.univ
    let Wmat : Matrix A B ℝ := fun i j => ((w' i : B → ℝ) j)
    have hWmem : ∀ i, Wmat i ∈ V := by
      intro i
      exact (w' i).2
    have hWspan : Submodule.span ℝ (Set.range (fun i => Wmat i)) = V := by
      have hmap := congrArg (Submodule.map V.subtype) hsp'
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
      have himg : V.subtype '' Set.range w' = Set.range (fun i => Wmat i) := by
        ext x
        simp [Wmat]
      rwa [himg] at hmap
    obtain ⟨P, hP⟩ := matrix_of_rowspace M Wmat hWmem hWspan
    refine ⟨P, ?_⟩
    intro i
    rw [hP]
    exact hsupp' i (Finset.mem_univ i)

end Task

namespace Src.S_mo_167379

open Matrix

theorem rows_span_of_unit {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (hP : IsUnit P) :
    Submodule.span ℝ (Set.range (fun i => (P * M) i)) =
      Submodule.span ℝ (Set.range (fun i => M i)) := by
  have hrow : ∀ (Q : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin m) (Fin n) ℝ) (i : Fin m),
      (Q * N) i ∈ Submodule.span ℝ (Set.range (fun i => N i)) := by
    intro Q N i
    have h : (Q * N) i = ∑ k, Q i k • N k := by
      ext j
      simp [Matrix.mul_apply, Finset.sum_apply]
    rw [h]
    apply Submodule.sum_mem
    intro k _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
  obtain ⟨Q, rfl⟩ := hP
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact hrow _ M i
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    have hM : M = (Q⁻¹ : (Matrix (Fin m) (Fin m) ℝ)ˣ).1 * ((Q : Matrix (Fin m) (Fin m) ℝ) * M) := by
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    have h := hrow (Q⁻¹ : (Matrix (Fin m) (Fin m) ℝ)ˣ).1 ((Q : Matrix (Fin m) (Fin m) ℝ) * M) i
    rwa [← hM] at h

theorem hall_of_rows {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (G' : Fin m → Set (Fin n))
    (rows : Fin m → Fin n → ℝ)
    (hrows : ∀ i j, j ∉ G' i → rows i j = 0)
    (hspan : Submodule.span ℝ (Set.range rows) = Submodule.span ℝ (Set.range (fun i => M i)))
    (I : Finset (Fin m)) :
    let V : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range (fun i => M i))
    let U : Fin m → Submodule ℝ (Fin n → ℝ) :=
      fun i => V ⊓ Submodule.pi (G' i)ᶜ (fun _ => (⊥ : Submodule ℝ ℝ))
    Module.finrank ℝ ↥V + I.card ≤ Fintype.card (Fin m) + Module.finrank ℝ ↥(I.sup U) := by
  intro V U
  have hrowV : ∀ i, rows i ∈ V := by
    intro i
    change rows i ∈ Submodule.span ℝ (Set.range (fun i => M i))
    rw [← hspan]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hmemU : ∀ i, rows i ∈ U i := by
    intro i
    refine ⟨hrowV i, ?_⟩
    intro j hj
    exact (Submodule.mem_bot ℝ).mpr (hrows i j hj)
  have hsup_of : ∀ I : Finset (Fin m),
      (I.sup U).submoduleOf V = I.sup (fun i => (U i).submoduleOf V) := by
    intro I
    induction I using Finset.induction_on with
    | empty => simp [Submodule.submoduleOf]
    | insert i I hi ih =>
        have hUi : U i ≤ V := inf_le_left
        have hI : I.sup U ≤ V := Finset.sup_le (fun j _ => inf_le_left)
        rw [Finset.sup_insert, Finset.sup_insert,
          Submodule.submoduleOf_sup_of_le hUi hI, ih]
  have hdim_of : ∀ I : Finset (Fin m),
      Module.finrank ℝ ↥(I.sup (fun i => (U i).submoduleOf V)) =
        Module.finrank ℝ ↥(I.sup U) := by
    intro I
    rw [← hsup_of I]
    exact LinearEquiv.finrank_eq
      (Submodule.submoduleOfEquivOfLe (Finset.sup_le (fun j _ => inf_le_left)))
  let w : Fin m → ↥V := fun i => ⟨rows i, hrowV i⟩
  have hsp_w : Submodule.span ℝ (Set.range w) = ⊤ := by
    apply Submodule.map_injective_of_injective V.subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    have himg : V.subtype '' Set.range w = Set.range rows := by
      ext x
      simp [w]
    rw [himg]
    exact hspan
  have h := Task.hall_of_spanning (fun i => (U i).submoduleOf V) w (fun i => hmemU i) hsp_w I
  rwa [hdim_of I] at h

end Src.S_mo_167379

theorem OMA.solution : type_of% @OMA.S_mo_167379.main := by
  intro m n M edge
  classical
  have hC := Task.claim_holds (A := Fin m) (B := Fin n) M (fun i => {j | edge i j})
  dsimp only at hC
  constructor
  · rintro ⟨P, hPu, hP⟩
    exact ⟨P * M, hP, Src.S_mo_167379.rows_span_of_unit M P hPu⟩
  · rintro ⟨rows, hrows, hspan⟩
    have hspan' : Submodule.span ℝ (Set.range rows) =
        Submodule.span ℝ (Set.range (fun i => M i)) := hspan
    have hzero : ∀ i j, j ∉ {j | edge i j} → rows i j = 0 := by
      intro i j hj
      by_contra hne
      exact hj ((hrows i j).mpr hne)
    obtain ⟨P, hP⟩ := hC.mpr ⟨fun i j hj => ⟨rows i,
      ⟨hspan' ▸ Submodule.subset_span (Set.mem_range_self i),
        fun k hk => (Submodule.mem_bot ℝ).mpr (hzero i k hk)⟩, (hrows i j).mp hj⟩,
      fun I => Src.S_mo_167379.hall_of_rows M (fun i => {j | edge i j}) rows hzero hspan' I⟩
    refine ⟨(P : Matrix (Fin m) (Fin m) ℝ), P.isUnit, fun i j => ?_⟩
    have h := congrArg (fun s : Set (Fin n) => j ∈ s) (hP i)
    simp only [Function.mem_support, Set.mem_setOf_eq, eq_iff_iff] at h
    exact h.symm
