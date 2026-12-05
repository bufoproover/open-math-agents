import OMAStatements.S_mo_446786

open Set Topology TopologicalSpace MeasureTheory

namespace OMA.Aux446786

universe u v

abbrev C := ℕ → Fin 2
instance : MeasurableSpace C := borel C
instance : BorelSpace C := ⟨rfl⟩

abbrev Label := {s : Set C // MeasurableSet s}
abbrev G := FreeAbelianGroup (ULift.{u} Label)
instance : TopologicalSpace G.{u} := ⊥
instance : DiscreteTopology G.{u} := ⟨rfl⟩

abbrev X := G.{u} × C
instance : MeasurableSpace X.{u} := borel X.{u}
instance : BorelSpace X.{u} := ⟨rfl⟩

noncomputable def mu : Measure X.{u} := Measure.addHaar
instance : mu.{u}.Regular := by unfold mu; infer_instance
instance : mu.{u}.IsOpenPosMeasure := by unfold mu; infer_instance

lemma openCode {A : Set X.{u}} (hA : IsOpen A) :
    ∃ (q : G.{u} → C) (V : Set (C × C)), MeasurableSet V ∧
      ∀ g x, (g, x) ∈ A ↔ (q g, x) ∈ V := by
  classical
  obtain ⟨B, hB, _, hb⟩ := exists_countable_basis C
  let : Encodable B := hB.toEncodable
  let S (n : ℕ) : Set C := ((Encodable.decode (α := B) n).map Subtype.val).getD ∅
  have hs (n : ℕ) : IsOpen (S n) := by
    unfold S
    cases Encodable.decode (α := B) n with
    | none => exact isOpen_empty
    | some b => exact hb.isOpen b.property
  let q (g : G.{u}) (n : ℕ) : Fin 2 := if S n ⊆ (fun x => (g, x)) ⁻¹' A then 1 else 0
  refine ⟨q, ⋃ n : ℕ, {p : C × C | p.1 n = 1 ∧ p.2 ∈ S n}, ?_, ?_⟩
  · apply MeasurableSet.iUnion
    intro n
    have hc : Continuous (fun p : C × C => p.1 n) := (continuous_apply n).comp continuous_fst
    exact (isClosed_singleton.preimage hc).measurableSet.inter ((hs n).preimage continuous_snd).measurableSet
  · intro g x
    simp only [mem_iUnion, mem_ofPred_eq, q, ite_eq_left_iff, Fin.zero_ne_one, imp_false, not_not]
    constructor
    · intro hx
      have ho : IsOpen ((fun x : C => (g, x)) ⁻¹' A) := hA.preimage (continuous_const.prodMk continuous_id)
      obtain ⟨b, hbB, hxb, hsub⟩ := hb.exists_subset_of_mem_open hx ho
      exact ⟨Encodable.encode (⟨b, hbB⟩ : B), by simpa [S] using hsub, by simpa [S] using hxb⟩
    · rintro ⟨n, hn, hx⟩
      exact hn hx

lemma borelCode {A : Set X.{u}} (hA : MeasurableSet A) :
    ∃ (q : G.{u} → C) (V : Set (C × C)), MeasurableSet V ∧
      ∀ g x, (g, x) ∈ A ↔ (q g, x) ∈ V := by
  change @MeasurableSet X.{u} (MeasurableSpace.generateFrom {s | IsOpen s}) A at hA
  refine MeasurableSpace.generateFrom_induction _ (fun A _ => ∃ (q : G.{u} → C)
    (V : Set (C × C)), MeasurableSet V ∧ ∀ g x, (g, x) ∈ A ↔ (q g, x) ∈ V) ?_ ?_ ?_ ?_ A hA
  · exact fun s hs _ => openCode hs
  · exact ⟨fun _ _ => 0, ∅, MeasurableSet.empty, by simp⟩
  · rintro s _ ⟨q, V, hV, hq⟩
    exact ⟨q, Vᶜ, hV.compl, by simpa only [mem_compl_iff] using fun g x => not_congr (hq g x)⟩
  · intro s _ hh
    choose q V hV hq using hh
    let r (n : ℕ) (p : C × C) : C × C := (fun k => p.1 (Nat.pair n k), p.2)
    refine ⟨fun g k => q (Nat.unpair k).1 g (Nat.unpair k).2,
      ⋃ n, r n ⁻¹' V n, MeasurableSet.iUnion (fun n => ?_), ?_⟩
    · have hc : Continuous (r n) := (continuous_pi fun k =>
        (continuous_apply (Nat.pair n k)).comp continuous_fst).prodMk continuous_snd
      exact hc.measurable (hV n)
    · intro g x
      simp [r, hq]

noncomputable def E : Set X.{u} := {p | ∃ s : Label, FreeAbelianGroup.of (ULift.up s) = p.1 ∧ p.2 ∈ s.val}

lemma E_not_measurable : ¬ MeasurableSet E.{u} := by
  intro hE
  obtain ⟨q, V, hV, hq⟩ := borelCode hE
  let s : Label := ⟨(fun x : C => (x, x)) ⁻¹' Vᶜ, (continuous_id.prodMk continuous_id).measurable hV.compl⟩
  let g : G.{u} := FreeAbelianGroup.of (ULift.up s)
  have hs (x : C) : (g, x) ∈ E ↔ x ∈ s.val := by
    constructor
    · rintro ⟨t, ht, hx⟩
      have : t = s := congrArg ULift.down (FreeAbelianGroup.of_injective ht)
      simpa [this] using hx
    · exact fun hx => ⟨s, rfl, hx⟩
  have he := (hs (q g)).symm.trans (hq g (q g))
  change ((q g, q g) ∉ V ↔ (q g, q g) ∈ V) at he
  exact not_iff_self he

lemma E_section (g : G.{u}) : MeasurableSet ((fun x : C => (g, x)) ⁻¹' E) := by
  classical
  by_cases h : ∃ s : Label, FreeAbelianGroup.of (ULift.up s) = g
  · obtain ⟨s, hs⟩ := h
    convert s.property using 1
    ext x
    constructor
    · rintro ⟨t, ht, hx⟩
      have he : t = s := congrArg ULift.down (FreeAbelianGroup.of_injective (ht.trans hs.symm))
      simpa [he] using hx
    · exact fun hx => ⟨s, hs, hx⟩
  · convert (MeasurableSet.empty : MeasurableSet (∅ : Set C)) using 1
    ext x
    constructor
    · rintro ⟨s, hs, _⟩
      exact (h ⟨s, hs⟩).elim
    · simp

lemma countable_proj {U : Set X.{u}} (hU : IsOpen U) (hfin : mu U < ⊤) :
    (Prod.fst '' U).Countable := by
  let D (g : G.{u}) : Set X.{u} := U ∩ Prod.fst ⁻¹' {g}
  have hd (g : G.{u}) : IsOpen (D g) := hU.inter ((isOpen_discrete _).preimage continuous_fst)
  have hp : Pairwise (Function.onFun Disjoint D) := by
    intro g h hne
    apply Set.disjoint_left.mpr
    intro p hg hh
    exact hne ((Set.mem_singleton_iff.mp hg.2).symm.trans (Set.mem_singleton_iff.mp hh.2))
  have hbound : mu (⋃ g, D g) ≠ ⊤ := ne_of_lt ((measure_mono (iUnion_subset fun _ => inter_subset_left)).trans_lt hfin)
  apply (mu.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top (fun g => (hd g).measurableSet) hp hbound).mono
  rintro g ⟨p, hp, rfl⟩
  exact (hd p.1).measure_pos mu ⟨p, hp, rfl⟩

lemma E_local : S_mo_446786.LocallyBorel mu.{u} E := by
  intro A hA hfin
  obtain ⟨U, hAU, hU, hfinU⟩ := A.exists_isOpen_lt_of_lt ⊤ hfin
  let I := Prod.fst '' U
  have hI : I.Countable := countable_proj hU hfinU
  let B := ⋃ g ∈ I, ({g} : Set G.{u}) ×ˢ ((fun x : C => (g, x)) ⁻¹' E)
  have hE : MeasurableSet B := by
    apply MeasurableSet.biUnion hI
    intro g _
    exact ((isOpen_discrete ({g} : Set G.{u})).preimage continuous_fst).measurableSet.inter
      (continuous_snd.measurable (E_section g))
  have heq : E ∩ A = B ∩ A := by
    apply Set.ext
    intro p
    simp only [B, mem_inter_iff, mem_iUnion, mem_prod, mem_singleton_iff, mem_preimage]
    constructor
    · rintro ⟨he, ha⟩
      exact ⟨⟨p.1, ⟨p, hAU ha, rfl⟩, rfl, he⟩, ha⟩
    · rintro ⟨⟨g, _, rfl, he⟩, ha⟩
      exact ⟨he, ha⟩
  rw [heq]
  exact hE.inter hA

abbrev Y := ULift.{v} (Fin 2)
instance : TopologicalSpace Y.{v} := ⊥
instance : DiscreteTopology Y.{v} := ⟨rfl⟩
instance : MeasurableSpace Y.{v} := borel Y.{v}
instance : BorelSpace Y.{v} := ⟨rfl⟩
instance : MeasurableSpace (X.{u} × Y.{v}) := borel (X.{u} × Y.{v})
instance : BorelSpace (X.{u} × Y.{v}) := ⟨rfl⟩

abbrev y0 : Y.{v} := ULift.up 0
abbrev y1 : Y.{v} := ULift.up 1

noncomputable def nu : Measure Y.{v} := Measure.dirac y0
noncomputable def rho : Measure (X.{u} × Y.{v}) := mu.map (fun x => (x, y0))

lemma nu_regular : nu.{v}.Regular := by
  refine { lt_top_of_isCompact := ?_, outerRegular := ?_, innerRegular := ?_ }
  · intro K hK
    unfold nu
    exact measure_lt_top _ _
  · intro A hA r hr
    exact ⟨A, Subset.rfl, isOpen_discrete _, hr⟩
  · intro U hU r hr
    have h0 : y0 ∈ U := by
      by_contra hh
      simp [nu, hU.measurableSet, hh] at hr
    refine ⟨{y0}, singleton_subset_iff.mpr h0, isCompact_singleton, ?_⟩
    simpa [nu, Measure.dirac_apply, hU.measurableSet, h0] using hr

lemma rho_regular : rho.{u,v}.Regular := by
  let j (x : X.{u}) : X.{u} × Y.{v} := (x, y0)
  have hc : Continuous j := continuous_id.prodMk continuous_const
  have hv (A : Set (X.{u} × Y.{v})) (hA : MeasurableSet A) : rho A = mu (j ⁻¹' A) := Measure.map_apply hc.measurable hA
  refine { lt_top_of_isCompact := ?_, outerRegular := ?_, innerRegular := ?_ }
  · intro K hK
    rw [hv K hK.isClosed.measurableSet]
    have hh : j ⁻¹' K ⊆ Prod.fst '' K := fun x hx => ⟨j x, hx, rfl⟩
    exact (measure_mono hh).trans_lt ((hK.image continuous_fst).measure_lt_top)
  · intro A hA r hr
    rw [hv A hA] at hr
    obtain ⟨U, hUsub, hU, hUm⟩ := (j ⁻¹' A).exists_isOpen_lt_of_lt r hr
    let V := U ×ˢ ({y0} : Set Y.{v}) ∪ (univ ×ˢ ({y0} : Set Y.{v})ᶜ)
    have ho : IsOpen V := (hU.prod (isOpen_discrete _)).union (isOpen_univ.prod (isOpen_discrete _))
    refine ⟨V, ?_, ho, ?_⟩
    · rintro ⟨x, y⟩ ha
      by_cases hy : y = y0
      · subst y
        exact Or.inl ⟨hUsub ha, rfl⟩
      · exact Or.inr ⟨mem_univ _, hy⟩
    · rw [hv V ho.measurableSet]
      simpa [V, j, preimage_union, preimage_ofPred_eq] using hUm
  · change (mu.map j).InnerRegularWRT IsCompact IsOpen
    exact (inferInstance : mu.{u}.Regular).innerRegular.map hc.measurable.aemeasurable
      (fun _ ho => ho.preimage hc) (fun _ hk => hk.image hc) (fun _ ho => ho.measurableSet)

lemma rectangles (K : Set X.{u}) (L : Set Y.{v}) (hK : IsCompact K) (hL : IsCompact L) :
    rho (K ×ˢ L) = mu K * nu L := by
  have hc : Continuous (fun x : X.{u} => (x, (y0 : Y.{v}))) := continuous_id.prodMk continuous_const
  rw [rho, Measure.map_apply hc.measurable (hK.prod hL).isClosed.measurableSet, nu, Measure.dirac_apply' _ hL.isClosed.measurableSet]
  by_cases h : y0 ∈ L
  · have e : (fun x : X.{u} => (x, (y0 : Y.{v}))) ⁻¹' (K ×ˢ L) = K := by ext x; simp [h]
    simp [e, h]
  · have e : (fun x : X.{u} => (x, (y0 : Y.{v}))) ⁻¹' (K ×ˢ L) = ∅ := by ext x; simp [h]
    simp [e, h]

end OMA.Aux446786

open OMA.Aux446786

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446786.main) := by
  intro h
  have hres := h X Y mu nu rho (by infer_instance) nu_regular rho_regular rectangles E ({y1} : Set Y)
    E_local (fun A hA _ => (isOpen_discrete _).measurableSet.inter hA)
  have hB : MeasurableSet (univ ×ˢ ({y1} : Set Y) : Set (X × Y)) :=
    (isOpen_univ.prod (isOpen_discrete _)).measurableSet
  have hz : rho (univ ×ˢ ({y1} : Set Y)) = 0 := by
    have hc : Continuous (fun x : X => (x, y0)) := continuous_id.prodMk continuous_const
    rw [rho, Measure.map_apply hc.measurable hB]
    have e : (fun x : X => (x, y0)) ⁻¹' (univ ×ˢ ({y1} : Set Y)) = ∅ := by
      ext x
      simp [y0, y1]
    rw [e, measure_empty]
  have hm := hres _ hB (by simp [hz])
  have hc : Continuous (fun x : X => (x, y1)) := continuous_id.prodMk continuous_const
  apply E_not_measurable
  have e : (fun x : X => (x, y1)) ⁻¹' ((E ×ˢ ({y1} : Set Y)) ∩ (univ ×ˢ ({y1} : Set Y))) = E := by
    ext x
    simp
  rw [← e]
  exact hc.measurable hm
