import OMAStatements.S_mo_262941

open MeasureTheory Set Metric TopologicalSpace
open OMA.S_mo_262941
open scoped ENNReal NNReal

lemma omaMeasureFormula {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (s : Set X) {d : ℝ} (hd : 0 < d) :
    Measure.hausdorffMeasure d s = ⨆ (r : ℝ≥0∞) (_ : 0 < r),
      ⨅ (t : ℕ → Set X) (_ : s ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r),
        ∑' n, ediam (t n) ^ d := by
  rw [Measure.hausdorffMeasure_apply]
  congr 1
  funext r
  congr 1
  funext hr
  congr 1
  funext t
  congr 1
  funext ht
  congr 1
  funext htr
  congr 1
  funext n
  by_cases h : (t n).Nonempty
  · simp [h]
  · simp [not_nonempty_iff_eq_empty.mp h, ENNReal.zero_rpow_of_pos hd]

lemma omaOpenCover {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {s : Set X} {d : ℝ} (hd : 0 < d) (hs : Measure.hausdorffMeasure d s = 0)
    {r ε : ℝ≥0∞} (hr : 0 < r) (hrt : r ≠ ⊤) (hε : 0 < ε) :
    ∃ u : ℕ → Set X, (∀ i, IsOpen (u i)) ∧ s ⊆ ⋃ i, u i ∧
      (∀ i, ediam (u i) ≤ r) ∧ (∑' i, ediam (u i) ^ d) ≤ ε := by
  classical
  let a : ℝ≥0∞ := (4 : ℝ≥0∞) ^ d
  have a0 : 0 < a := ENNReal.rpow_pos (by norm_num) (by norm_num)
  have atp : a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hd.le (by norm_num)
  have hhalf : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  have hcut : 0 < ε / 2 / a := ENNReal.div_pos hhalf.ne' atp
  have hr4 : 0 < r / 4 := ENNReal.div_pos hr.ne' (by norm_num)
  have hfind : (⨅ (t : ℕ → Set X) (_ : s ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r / 4),
        ∑' n, ediam (t n) ^ d) < ε / 2 / a := by
    apply lt_of_le_of_lt _ hcut
    rw [← hs, omaMeasureFormula s hd]
    exact le_iSup_of_le (r / 4) (le_iSup_of_le hr4 le_rfl)
  simp only [iInf_lt_iff] at hfind
  obtain ⟨t, hst, htr, htsum⟩ := hfind
  obtain ⟨b, hb, hbsum⟩ := ENNReal.exists_pos_sum_of_countable hhalf.ne' ℕ
  have hopen (i : ℕ) : ∃ v : Set X, IsOpen v ∧ t i ⊆ v ∧ ediam v ≤ r ∧
      ediam v ^ d ≤ a * ediam (t i) ^ d + (b i : ℝ≥0∞) := by
    by_cases hi : (t i).Nonempty
    · obtain ⟨x, hx⟩ := hi
      let c : ℝ≥0∞ := (b i : ℝ≥0∞) ^ d⁻¹
      have hc : 0 < c := ENNReal.rpow_pos (by exact_mod_cast hb i) ENNReal.coe_ne_top
      have hcp : c ^ d = (b i : ℝ≥0∞) := by
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hd.ne', ENNReal.rpow_one]
      let ρ : ℝ≥0∞ := max (2 * ediam (t i)) (min (r / 2) (c / 2))
      have hρ : 0 < ρ := lt_of_lt_of_le (lt_min (ENNReal.div_pos hr.ne' (by norm_num))
        (ENNReal.div_pos hc.ne' (by norm_num))) (le_max_right _ _)
      have hcalc : 2 * ρ = max (4 * ediam (t i)) (min r c) := by
        dsimp [ρ]
        rw [mul_max_of_nonneg _ _ zero_le, mul_min_of_nonneg _ _ zero_le]
        rw [mul_comm 2 (r / 2), mul_comm 2 (c / 2),
          ENNReal.div_mul_cancel (by norm_num) (by norm_num),
          ENNReal.div_mul_cancel (by norm_num) (by norm_num), ← mul_assoc]
        norm_num
      refine ⟨eball x ρ, isOpen_eball, ?_, ?_, ?_⟩
      · intro y hy
        have hy' := edist_le_ediam_of_mem hy hx
        change edist y x < ρ
        by_cases hzero : ediam (t i) = 0
        · exact lt_of_le_of_lt (hy'.trans_eq hzero) hρ
        · have hlt : ediam (t i) < 2 * ediam (t i) := by
            rw [two_mul]
            exact ENNReal.lt_add_right
              (ne_top_of_le_ne_top (ENNReal.div_ne_top hrt (by norm_num)) (htr i)) hzero
          exact hy'.trans_lt (hlt.trans_le (le_max_left _ _))
      · calc
          ediam (eball x ρ) ≤ 2 * ρ := ediam_eball_le
          _ = _ := hcalc
          _ ≤ r := max_le (by
            calc
              _ ≤ 4 * (r / 4) := by gcongr; exact htr i
              _ = _ := by rw [mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)])
            (min_le_left _ _)
      · have hle : ediam (eball x ρ) ≤ max (4 * ediam (t i)) c :=
          ediam_eball_le.trans (hcalc.le.trans (max_le_max le_rfl (min_le_right _ _)))
        calc
          _ ≤ (max (4 * ediam (t i)) c) ^ d := ENNReal.rpow_le_rpow hle hd.le
          _ = max ((4 * ediam (t i)) ^ d) (c ^ d) := (ENNReal.monotone_rpow_of_nonneg hd.le).map_max
          _ ≤ _ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hd.le, hcp]
            exact max_le le_self_add le_add_self
    · refine ⟨∅, isOpen_empty, ?_, by simp, ?_⟩
      · simp [not_nonempty_iff_eq_empty.mp hi]
      · simp [ENNReal.zero_rpow_of_pos hd]
  choose u huo htu hur hub using hopen
  refine ⟨u, huo, hst.trans (iUnion_mono htu), hur, ?_⟩
  calc
    _ ≤ ∑' i, (a * ediam (t i) ^ d + (b i : ℝ≥0∞)) := ENNReal.tsum_le_tsum hub
    _ = a * (∑' i, ediam (t i) ^ d) + ∑' i, (b i : ℝ≥0∞) := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ ≤ ε / 2 + ε / 2 := add_le_add (by
      have hh := (ENNReal.lt_div_iff_mul_lt (Or.inl a0.ne') (Or.inl atp)).mp htsum
      simpa [mul_comm a] using hh.le) hbsum.le
    _ = ε := ENNReal.add_halves ε

lemma omaNullHull {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {s : Set X} {d : ℝ} (hd : 0 < d) (hs : Measure.hausdorffMeasure d s = 0) :
    ∃ U : ℕ → Set X, (∀ i, IsOpen (U i)) ∧ s ⊆ ⋂ i, U i ∧
      Measure.hausdorffMeasure d (⋂ i, U i) = 0 := by
  let w (n : ℕ) : ℝ≥0∞ := (↑(n + 1) : ℝ≥0∞)⁻¹
  have hp (n : ℕ) : 0 < w n := by
    dsimp [w]
    exact ENNReal.inv_pos.mpr (by simp)
  have ht (n : ℕ) : w n ≠ ⊤ := by
    dsimp [w]
    exact ENNReal.inv_ne_top.mpr (by simp)
  choose u huo hsu hud hus using fun n => omaOpenCover hd hs (hp n) (ht n) (hp n)
  refine ⟨fun n => ⋃ i, u n i, fun n => isOpen_iUnion (huo n), subset_iInter hsu, ?_⟩
  rw [omaMeasureFormula _ hd]
  refine le_antisymm (iSup_le fun r => iSup_le fun hr => ?_) zero_le
  let v := ⨅ (t : ℕ → Set X) (_ : (⋂ n, ⋃ i, u n i) ⊆ ⋃ n, t n)
        (_ : ∀ n, ediam (t n) ≤ r), ∑' n, ediam (t n) ^ d
  change v ≤ 0
  by_contra! hv
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (lt_min hr hv).ne'
  have hn' : w n < min r v := (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)).trans_lt hn
  have hvw : v ≤ w n :=
    iInf_le_of_le (u n) (iInf_le_of_le (iInter_subset _ n)
      (iInf_le_of_le (fun i => (hud n i).trans (lt_min_iff.mp hn').1.le) (hus n)))
  exact (lt_min_iff.mp hn').2.not_ge hvw

lemma omaAuxDim (n : ℕ) : dimH (univ : Set (Rn n)) = n := by
  rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]

lemma omaRectNowhere {A : Set (Rn 2)} (h : Rectifiable 1 A) : IsNowhereDense A := by
  classical
  obtain ⟨C, hC, f, ⟨L, hf⟩, rfl⟩ := h
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  have hM := e.lipschitz
  let f' : Rn 1 → Fin 2 → ℝ := fun x => if hx : x ∈ C then e (f ⟨x, hx⟩) else 0
  have hf' : LipschitzOnWith (‖e.toContinuousLinearMap‖₊ * L) f' C := by
    intro x hx y hy
    have hh := (hM (f ⟨x, hx⟩) (f ⟨y, hy⟩)).trans
      (show (‖e.toContinuousLinearMap‖₊ : ℝ≥0∞) * edist (f ⟨x, hx⟩) (f ⟨y, hy⟩) ≤
        _ * ((L : ℝ≥0∞) * edist x y) from by gcongr; exact hf ⟨x, hx⟩ ⟨y, hy⟩)
    simpa [f', hx, hy, ENNReal.coe_mul, mul_assoc] using hh
  obtain ⟨g, hg, heq⟩ := hf'.extend_pi
  let G := e.symm ∘ g
  have hG := e.symm.lipschitz.comp hg
  have hcC := Metric.isCompact_of_isClosed_isBounded isClosed_closure hC.closure
  have hclosed : IsClosed (G '' closure C) := (hcC.image hG.continuous).isClosed
  have hsub : closure (range f) ⊆ G '' closure C := by
    apply closure_minimal _ hclosed
    rintro _ ⟨x, rfl⟩
    refine ⟨x, subset_closure x.property, ?_⟩
    have hx := heq x.property
    change f' x = g x at hx
    rw [show G x = e.symm (g x) from rfl, ← hx]
    simp [f', x.property]
  have hd : dimH (closure (range f)) ≤ 1 := calc
    _ ≤ dimH (G '' closure C) := dimH_mono hsub
    _ ≤ dimH (closure C) := hG.dimH_image_le _
    _ ≤ dimH (univ : Set (Rn 1)) := dimH_mono (subset_univ _)
    _ = 1 := by simpa using omaAuxDim 1
  change interior (closure (range f)) = ∅
  by_contra hn
  have he := Real.dimH_of_nonempty_interior (nonempty_iff_ne_empty.mpr hn)
  rw [finrank_euclideanSpace_fin] at he
  rw [he] at hd
  norm_num at hd

lemma omaNotRect {E : Set (Rn 2)} (he : IsGδ E) (hd : Dense E) :
    ¬CountablyRectifiable 1 E := by
  rintro ⟨A, hA, hEq⟩
  have hc (i : ℕ) : IsOpen ((closure (A i))ᶜ) ∧ Dense ((closure (A i))ᶜ) :=
    isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_closure, (omaRectNowhere (hA i)).closure⟩
  have hr : E ∩ (⋂ i, (closure (A i))ᶜ) ∈ residual (Rn 2) :=
    Filter.inter_mem (residual_of_dense_Gδ he hd)
      (residual_of_dense_Gδ (IsGδ.iInter fun i => (hc i).1.isGδ)
        (dense_iInter_of_isOpen (fun i => (hc i).1) (fun i => (hc i).2)))
  obtain ⟨x, hxE, hx⟩ := (dense_of_mem_residual hr).nonempty
  rw [hEq, mem_iUnion] at hxE
  obtain ⟨i, hi⟩ := hxE
  exact (mem_iInter.mp hx i) (subset_closure hi)

noncomputable def omaAppend {m n : ℕ} : (Rn m × Rn n) →L[ℝ] Rn (m+n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (Fin.append (WithLp.ofLp x.1) (WithLp.ofLp x.2))
      map_add' := by
        intro x y
        ext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        all_goals simp
      map_smul' := by
        intro r x
        ext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        all_goals simp }

lemma omaProductNull (s : Set (Rn 2)) (hs : s.Countable) :
    Measure.hausdorffMeasure 2 (euclideanProduct s (univ : Set (Rn 1))) = 0 := by
  have : Countable s := hs.to_subtype
  let f (x : s) (y : Rn 1) : Rn 3 := omaAppend (x, y)
  have hf (x : s) : dimH (range (f x)) ≤ 1 := by
    have hl : LipschitzWith 0 (fun _ : Rn 1 => (x : Rn 2)) := by
      intro a b
      simp
    have hh := (omaAppend (m := 2) (n := 1)).lipschitz.comp
      (hl.prodMk (LipschitzWith.id : LipschitzWith 1 (id : Rn 1 → Rn 1)))
    have hh' : LipschitzWith _ (f x) := hh
    exact hh'.dimH_range_le.trans_eq (by simpa using omaAuxDim 1)
  have hz (x : s) : Measure.hausdorffMeasure 2 (range (f x)) = 0 := by
    exact hausdorffMeasure_of_dimH_lt (d := 2) ((hf x).trans_lt (by norm_num))
  apply measure_mono_null _ (measure_iUnion_null hz)
  rintro _ ⟨⟨x,y⟩, ⟨hx,hy⟩, rfl⟩
  exact mem_iUnion.mpr ⟨⟨x,hx⟩, ⟨y,rfl⟩⟩

lemma omaCounterSet :
    ∃ E : Set (Rn 2), IsGδ E ∧ Dense E ∧ Measure.hausdorffMeasure 1 E = 0 ∧
      Measure.hausdorffMeasure 2 (euclideanProduct E (univ : Set (Rn 1))) = 0 := by
  obtain ⟨s, hs, hds⟩ := TopologicalSpace.exists_countable_dense (Rn 2)
  let : NullSingletonClass (Measure.hausdorffMeasure 1 : Measure (Rn 2)) :=
    Measure.nullSingletonClass_hausdorff _ (by norm_num)
  obtain ⟨W, hWo, hWs, hWz⟩ := omaNullHull (by norm_num : (0 : ℝ) < 1) (hs.measure_zero _)
  obtain ⟨U, hUo, hUs, hUz⟩ := omaNullHull (by norm_num : (0 : ℝ) < 2) (omaProductNull s hs)
  let V (i j : ℕ) : Set (Rn 2) := {x | ∀ y ∈ closedBall (0 : Rn 1) (j : ℝ), omaAppend (x,y) ∈ U i}
  have hVo (i j : ℕ) : IsOpen (V i j) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hp : ({x} : Set (Rn 2)) ×ˢ closedBall (0 : Rn 1) (j : ℝ) ⊆ omaAppend ⁻¹' U i := by
      rintro ⟨z,y⟩ ⟨hz,hy⟩
      have he : z = x := hz
      subst z
      exact hx y hy
    obtain ⟨a, b, hao, hbo, ha, hb, hab⟩ := generalized_tube_lemma isCompact_singleton
      (isCompact_closedBall _ _) ((hUo i).preimage omaAppend.continuous) hp
    exact Filter.mem_of_superset (hao.mem_nhds (ha (mem_singleton x)))
      (fun z hz y hy => hab ⟨hz, hb hy⟩)
  let E := (⋂ i, W i) ∩ ⋂ i : ℕ × ℕ, V i.1 i.2
  have hsE : s ⊆ E := by
    intro x hx
    refine ⟨hWs hx, mem_iInter.mpr fun i y _ => ?_⟩
    exact mem_iInter.mp (hUs ⟨(x,y), ⟨hx, mem_univ y⟩, rfl⟩) i.1
  refine ⟨E, (IsGδ.iInter fun i => (hWo i).isGδ).inter
    (IsGδ.iInter fun i => (hVo i.1 i.2).isGδ), hds.mono hsE,
    measure_mono_null inter_subset_left hWz, measure_mono_null ?_ hUz⟩
  rintro _ ⟨⟨x,y⟩, ⟨hx,_⟩, rfl⟩
  obtain ⟨j, hj⟩ := exists_nat_ge (dist y (0 : Rn 1))
  exact mem_iInter.mpr fun i => (mem_iInter.mp hx.2 (i,j)) y (mem_closedBall.mpr hj)

lemma omaHRNull (d a : ℕ) (E : Set (Rn a)) (h : Measure.hausdorffMeasure (d : ℝ) E = 0) :
    HausdorffRectifiable d E := by
  have hK : CountablyRectifiable d ({0} : Set (Rn a)) := by
    refine ⟨fun _ => {0}, fun _ => ?_, by simp⟩
    refine ⟨{0}, (finite_singleton _).isBounded, fun _ => 0, ⟨0, ?_⟩, ?_⟩
    · intro x y
      simp
    · ext x
      constructor
      · rintro ⟨y, rfl⟩
        simp
      · rintro (rfl : x = 0)
        exact ⟨⟨0, by simp⟩, rfl⟩
  exact ⟨⟨{0}, hK, measure_mono_null sdiff_subset h⟩, h ▸ ENNReal.zero_lt_top⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262941.main) := by
  intro h
  obtain ⟨E, he, hd, hz, hp⟩ := omaCounterSet
  apply omaNotRect he hd
  refine h 1 2 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) E
    he.measurableSet (omaHRNull 1 2 E (by simpa using hz)) ?_
  intro F _ _
  have hsub : euclideanProduct E F ⊆ euclideanProduct E (univ : Set (Rn 1)) :=
    image_mono (prod_mono subset_rfl (subset_univ F))
  exact omaHRNull 2 3 _ (by simpa using measure_mono_null hsub hp)
