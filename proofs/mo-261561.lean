import OMAStatements.S_mo_261561

open OMA.S_mo_261561 MeasureTheory
open scoped ENNReal

abbrev omaRay (t : ℝ) : LowerRealOpens := lowerRealRay (ENNReal.ofReal t)

lemma oma_ray_anti : Antitone omaRay := by
  intro s t h x hx
  exact (ENNReal.ofReal_le_ofReal h).trans_lt hx

lemma oma_mass (a : ℝ) (d : ℝ≥0∞) :
    (∫⁻ t, (Set.Iio a).indicator (fun _ => d) t ∂(volume.restrict (Set.Ici (0 : ℝ)))) =
      d * ENNReal.ofReal a := by
  rw [lintegral_indicator measurableSet_Iio, setLIntegral_const, Measure.restrict_apply measurableSet_Iio]
  have h : Set.Iio a ∩ Set.Ici 0 = Set.Ico 0 a := by ext t; simp [and_comm]
  rw [h, Real.volume_Ico, sub_zero]

lemma oma_diff {A : Locale} (μ : A → ℝ≥0∞) (hm : Monotone μ)
    (f : FrameHom LowerRealOpens A) (U V : A)
    (hfin : integratedValuation A μ f (U ⊓ V) ≠ ⊤) :
    (∫⁻ t, μ (U ⊓ f (omaRay t)) - μ ((U ⊓ V) ⊓ f (omaRay t))
      ∂(volume.restrict (Set.Ici (0 : ℝ)))) =
      integratedValuation A μ f U - integratedValuation A μ f (U ⊓ V) := by
  have hanti : Antitone (fun t => μ ((U ⊓ V) ⊓ f (omaRay t))) := by
    intro s t h
    exact hm (inf_le_inf_left _ (OrderHomClass.monotone f (oma_ray_anti h)))
  exact lintegral_sub hanti.measurable hfin (Filter.Eventually.of_forall fun t =>
    hm (inf_le_inf_right _ inf_le_left))

lemma oma_cross {A : Locale} {μ : A → ℝ≥0∞}
    (hμ : IsProbabilityValuation A μ)
    (hr : ∀ U V : A, μ U = μ (U ⊓ V) → U ≤ V)
    {f g : FrameHom LowerRealOpens A}
    (hf : IsProbabilityValuation A (integratedValuation A μ f))
    (heq : integratedValuation A μ f = integratedValuation A μ g)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : f (omaRay b) ≤ g (omaRay a) := by
  classical
  rcases hμ with ⟨_, ht, hm, _, hmod⟩
  have hfinite (W : A) : μ W < ⊤ := by
    calc μ W ≤ μ ⊤ := hm le_top
         _ = 1 := ht
         _ < ⊤ := ENNReal.one_lt_top
  have hcut (W V : A) : μ W - μ (W ⊓ V) = μ (W ⊔ V) - μ V := by
    calc
      μ W - μ (W ⊓ V) = (μ W + μ V) - (μ (W ⊓ V) + μ V) :=
        (ENNReal.add_sub_add_eq_sub_right (hfinite V).ne).symm
      _ = μ (W ⊔ V) - μ V := by
        rw [hmod W V, add_comm (μ (W ⊓ V)) (μ V),
          ENNReal.add_sub_add_eq_sub_right (hfinite (W ⊓ V)).ne]
  have hff (W : A) : integratedValuation A μ f W ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (hf.2.2.1 (show W ≤ ⊤ from le_top))
      (hf.2.1.symm ▸ ENNReal.one_lt_top))
  have hfg (W : A) : integratedValuation A μ g W ≠ ⊤ := heq ▸ hff W
  let U := f (omaRay b)
  let V := g (omaRay a)
  let d := μ U - μ (U ⊓ V)
  change U ≤ V
  by_contra hn
  have hd : d ≠ 0 := by
    intro hz
    exact hn (hr U V (le_antisymm (tsub_eq_zero_iff_le.mp hz) (hm inf_le_left)))
  have hdt : d ≠ ⊤ := (lt_of_le_of_lt tsub_le_self (hfinite U)).ne
  let m : Measure ℝ := volume.restrict (Set.Ici 0)
  let D (k : FrameHom LowerRealOpens A) (t : ℝ) :=
    μ (U ⊓ k (omaRay t)) - μ ((U ⊓ V) ⊓ k (omaRay t))
  have hleft : d * ENNReal.ofReal b ≤ ∫⁻ t, D f t ∂m := by
    rw [← oma_mass]
    apply lintegral_mono
    intro t
    by_cases htb : t ∈ Set.Iio b
    · have hU : U ≤ f (omaRay t) := OrderHomClass.monotone f (oma_ray_anti (le_of_lt htb))
      rw [Set.indicator_of_mem htb]
      dsimp only [D]
      rw [inf_eq_left.mpr hU, inf_eq_left.mpr (inf_le_left.trans hU)]
    · rw [Set.indicator_of_notMem htb]
      exact zero_le
  have hright : (∫⁻ t, D g t ∂m) ≤ d * ENNReal.ofReal a := by
    rw [← oma_mass]
    apply lintegral_mono
    intro t
    have hmeet : (U ⊓ V) ⊓ g (omaRay t) = (U ⊓ g (omaRay t)) ⊓ V := inf_right_comm ..
    dsimp only [D]
    rw [hmeet]
    by_cases hta : t ∈ Set.Iio a
    · rw [Set.indicator_of_mem hta, hcut]
      change _ ≤ μ U - μ (U ⊓ V)
      rw [hcut U V]
      exact tsub_le_tsub_right (hm (sup_le_sup_right inf_le_left V)) _
    · have ht' : a ≤ t := le_of_not_gt hta
      have hV : g (omaRay t) ≤ V := OrderHomClass.monotone g (oma_ray_anti ht')
      rw [Set.indicator_of_notMem hta, inf_eq_left.mpr (inf_le_right.trans hV), tsub_self]
  have hsame : (∫⁻ t, D f t ∂m) = ∫⁻ t, D g t ∂m := by
    change (∫⁻ t, μ (U ⊓ f (omaRay t)) - μ ((U ⊓ V) ⊓ f (omaRay t)) ∂m) =
      ∫⁻ t, μ (U ⊓ g (omaRay t)) - μ ((U ⊓ V) ⊓ g (omaRay t)) ∂m
    rw [oma_diff μ hm f U V (hff _), oma_diff μ hm g U V (hfg _), heq]
  have hlt := ENNReal.mul_lt_mul_right hd hdt
    ((ENNReal.ofReal_lt_ofReal_iff (ha.trans_lt hab)).mpr hab)
  exact (not_le_of_gt hlt) (hleft.trans (hsame.le.trans hright))

lemma oma_ray_join (a : ℝ) : omaRay a = ⨆ b : {b : ℝ // a < b}, omaRay b := by
  let _ : TopologicalSpace ENNReal := Topology.upper ENNReal
  apply TopologicalSpace.Opens.ext
  rw [TopologicalSpace.Opens.coe_iSup]
  apply Set.ext
  intro x
  change ENNReal.ofReal a < x ↔ x ∈ ⋃ b : {b : ℝ // a < b}, Set.Ioi (ENNReal.ofReal b)
  rw [Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨b, _, hab, hbx⟩ := ENNReal.lt_iff_exists_real_btwn.mp hx
    have hab' : a < b := lt_of_not_ge fun h => hab.not_ge (ENNReal.ofReal_le_ofReal h)
    exact ⟨⟨b, hab'⟩, hbx⟩
  · rintro ⟨b, hb⟩
    exact (ENNReal.ofReal_le_ofReal b.2.le).trans_lt hb

lemma oma_open_ext {A : Locale} {f g : FrameHom LowerRealOpens A}
    (hr : ∀ t : ENNReal, f (lowerRealRay t) = g (lowerRealRay t)) : f = g := by
  let _ : TopologicalSpace ENNReal := Topology.upper ENNReal
  have hgen (s : Set ENNReal)
      (hs : TopologicalSpace.GenerateOpen
        {s : Set ENNReal | ∃ a : ENNReal, (Set.Iic a)ᶜ = s} s) :
      f (⟨s, hs⟩ : LowerRealOpens) = g (⟨s, hs⟩ : LowerRealOpens) := by
    induction hs with
    | basic s h =>
      rcases h with ⟨t, rfl⟩
      have he : (⟨(Set.Iic t)ᶜ, TopologicalSpace.GenerateOpen.basic _ ⟨t, rfl⟩⟩ : LowerRealOpens) =
          lowerRealRay t := by
        apply TopologicalSpace.Opens.ext
        apply Set.ext
        intro x
        change (¬ x ≤ t) ↔ t < x
        exact not_le
      rw [he]
      exact hr t
    | univ =>
      change f ⊤ = g ⊤
      simp only [map_top]
    | inter s t hs ht ihs iht =>
      change f ((⟨s, hs⟩ : LowerRealOpens) ⊓ ⟨t, ht⟩) =
        g ((⟨s, hs⟩ : LowerRealOpens) ⊓ ⟨t, ht⟩)
      rw [map_inf, map_inf, ihs, iht]
    | sUnion S hS ih =>
      let W (i : S) : LowerRealOpens := ⟨i, hS i i.2⟩
      have he : (⟨⋃₀ S, TopologicalSpace.GenerateOpen.sUnion S hS⟩ : LowerRealOpens) =
          ⨆ i : S, W i := by
        apply TopologicalSpace.Opens.ext
        rw [TopologicalSpace.Opens.coe_iSup]
        change ⋃₀ S = ⋃ i : S, (i : Set ENNReal)
        exact Set.sUnion_eq_iUnion
      rw [he, map_iSup, map_iSup]
      exact congrArg iSup (funext fun i : S => ih i i.2)
  apply FrameHom.ext
  rintro ⟨s, hs⟩
  exact hgen s hs

lemma oma_ray_le {A : Locale} {f g : FrameHom LowerRealOpens A}
    (h : ∀ a b : ℝ, 0 ≤ a → a < b → f (omaRay b) ≤ g (omaRay a))
    (a : ℝ) (ha : 0 ≤ a) : f (omaRay a) ≤ g (omaRay a) := by
  conv_lhs => rw [oma_ray_join a, map_iSup]
  exact iSup_le fun b => h a b ha b.2

theorem OMA.solution : type_of% @OMA.S_mo_261561.main := by
  intro A μ hμ hr f g hf hg h
  let _ : TopologicalSpace ENNReal := Topology.upper ENNReal
  apply oma_open_ext
  intro t
  by_cases ht : t = ⊤
  · subst t
    have e : lowerRealRay ⊤ = (⊥ : LowerRealOpens) := by
      apply TopologicalSpace.Opens.ext
      change Set.Ioi (⊤ : ENNReal) = ∅
      exact Set.Ioi_top
    rw [e, map_bot, map_bot]
  · rw [← ENNReal.ofReal_toReal ht]
    change f (omaRay t.toReal) = g (omaRay t.toReal)
    exact le_antisymm
      (oma_ray_le (fun _ _ => oma_cross hμ hr hf h) _ ENNReal.toReal_nonneg)
      (oma_ray_le (fun _ _ => oma_cross hμ hr hg h.symm) _ ENNReal.toReal_nonneg)