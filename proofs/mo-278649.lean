import OMAStatements.S_mo_278649

namespace OMA.S_mo_278649
open MeasureTheory Topology Filter
open scoped Matrix Pointwise ENNReal
abbrev IntSL2 := Matrix.SpecialLinearGroup (Fin 2) ℤ
abbrev intMap : IntSL2 →* RealSL2 := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)
abbrev intGroup : Subgroup RealSL2 := intMap.range
abbrev matR (g : RealSL2) := (g : Matrix (Fin 2) (Fin 2) ℝ)
lemma intMap_inj : Function.Injective intMap := by
  intro a b h
  apply Subtype.ext
  ext i j
  have h' := congrArg (fun g : RealSL2 => matR g i j) h
  change ((a.val i j : ℤ) : ℝ) = ((b.val i j : ℤ) : ℝ) at h'
  exact_mod_cast h'
noncomputable def intEquiv : IntSL2 ≃ intGroup :=
  Equiv.ofBijective (fun g => ⟨intMap g, ⟨g, rfl⟩⟩)
    ⟨fun _ _ h => intMap_inj (congrArg Subtype.val h), fun g => by
      rcases g with ⟨g, a, rfl⟩
      exact ⟨a, rfl⟩⟩

lemma genericFD {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (S : Subgroup G) [DiscreteTopology S] [Countable S]
    (D : Set G) (hD : MeasurableSet D) (hc : ∀ x : G, ∃ s : S, s • x ∈ D)
    (μ : Measure G) : ∃ F ⊆ D, IsFundamentalDomain S F μ := by
  classical
  have hOne : IsOpen ({1} : Set S) := isOpen_discrete _
  obtain ⟨V, hVo, hV⟩ := isOpen_induced_iff.mp hOne
  have hV1 : (1 : G) ∈ V := by
    change (1 : S) ∈ (Subtype.val ⁻¹' V)
    rw [hV]
    simp
  have hNB : {p : G × G | p.1 * p.2⁻¹ ∈ V} ∈ 𝓝 ((1 : G), (1 : G)) := by
    apply (continuous_fst.mul continuous_snd.inv).continuousAt.preimage_mem_nhds
    exact hVo.mem_nhds (by simpa using hV1)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hNB
  obtain ⟨U, hUs, hUo, hU1⟩ := mem_nhds_iff.mp (inter_mem hA hB)
  let W (r : G) := (fun x : G => x * r) ⁻¹' U
  have hWo (r : G) : IsOpen (W r) := hUo.preimage (continuous_id.mul continuous_const)
  have hWc : (⋃ r : G, W r) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨x⁻¹, by simpa [W] using hU1⟩
  obtain ⟨C, hCc, hC⟩ := TopologicalSpace.isOpen_iUnion_countable W hWo
  have : Countable C := hCc.to_subtype
  have : Nonempty C := by
    have hx : (1 : G) ∈ ⋃ i ∈ C, W i := by rw [hC, hWc]; trivial
    obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨⟨i, hi⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat C
  let A' (n : ℕ) := D ∩ W (f n)
  have hAm (n : ℕ) : MeasurableSet (A' n) := hD.inter (hWo _).measurableSet
  have hUni (n : ℕ) {x : G} (s t : S) (hs : s • x ∈ A' n) (ht : t • x ∈ A' n) : s = t := by
    have hs' : (s : G) * x * (f n : G) ∈ U := hs.2
    have ht' : (t : G) * x * (f n : G) ∈ U := ht.2
    have hst := hAB (show ((s : G) * x * (f n : G), (t : G) * x * (f n : G)) ∈ A ×ˢ B from
      ⟨(hUs hs').1, (hUs ht').2⟩)
    have hst' : (s * t⁻¹ : S) ∈ Subtype.val ⁻¹' V := by
      change (s : G) * (t : G)⁻¹ ∈ V
      change ((s : G) * x * (f n : G)) * ((t : G) * x * (f n : G))⁻¹ ∈ V at hst
      convert hst using 1 <;> group
    rw [hV] at hst'
    have he := Set.mem_singleton_iff.mp hst'
    calc
      s = (s * t⁻¹) * t := by group
      _ = t := by rw [he, one_mul]
  let E (n : ℕ) := {x : G | x ∈ A' n ∧ ∀ k < n, ∀ s : S, s • x ∉ A' k}
  have hEm (n : ℕ) : MeasurableSet (E n) := by
    have he : E n = A' n ∩ ⋂ (k : ℕ) (_ : k < n) (s : S), (fun x : G => s • x) ⁻¹' (A' k)ᶜ := by
      ext x
      simp [E]
    rw [he]
    exact (hAm n).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun s => ((hAm k).compl).preimage ((continuous_const.mul continuous_id : Continuous fun x : G => (s : G) * x).measurable))
  refine ⟨⋃ n, E n, ?_, IsFundamentalDomain.mk' (MeasurableSet.iUnion hEm).nullMeasurableSet ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact hn.1.1
  intro x
  have hx : ∃ n : ℕ, ∃ s : S, s • x ∈ A' n := by
    obtain ⟨s, hs⟩ := hc x
    have hx : s • x ∈ ⋃ i ∈ C, W i := by rw [hC, hWc]; trivial
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨n, hn⟩ := hf ⟨i, hi⟩
    exact ⟨n, s, hs, by simpa [hn] using hx⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hx
  have hmin {t : S} {n : ℕ} (ht : t • x ∈ E n) : Nat.find hx = n := by
    refine le_antisymm (Nat.find_min' hx ⟨t, ht.1⟩) (le_of_not_gt fun hlt => ?_)
    exact ht.2 _ hlt (s * t⁻¹) (by simpa [mul_smul] using hs)
  refine ⟨s, Set.mem_iUnion.mpr ⟨Nat.find hx, hs, ?_⟩, ?_⟩
  · intro k hk t ht
    exact Nat.find_min hx hk ⟨t * s, by simpa [mul_smul] using ht⟩
  · intro t ht
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ht
    have he := hmin hn
    subst n
    exact hUni _ t s hn.1 hs

lemma strip_finite {G : Type*} [Group G] [MeasurableSpace G] [MeasurableConstSMul G G]
    (μ : Measure G) [SMulInvariantMeasure G G μ]
    (x y : G → ℝ) (hx : Measurable x) (hy : Measurable y)
    (d : ℕ → G) (t : ℝ → G)
    (hdx : ∀ n g, x (d n * g) = (4:ℝ)^n * x g)
    (hdy : ∀ n g, y (d n * g) = (4:ℝ)^n * y g)
    (htx : ∀ b g, x (t b * g) = x g + b)
    (hty : ∀ b g, y (t b * g) = y g)
    (hC : μ {g | x g ∈ Set.Icc 0 2 ∧ y g ∈ Set.Icc (1/2) 2} < ⊤) :
    μ {g | x g ∈ Set.Ico (-1) 1 ∧ 1/2 ≤ y g} < ⊤ := by
  let C : Set G := {g | x g ∈ Set.Icc 0 2 ∧ y g ∈ Set.Icc (1/2) 2}
  let B (n : ℕ) : Set G := {g | x g ∈ Set.Ico (-(1 / (4:ℝ)^n)) (1 / (4:ℝ)^n) ∧ y g ∈ Set.Icc (1/2) 2}
  have hB (n : ℕ) : MeasurableSet (B n) :=
    (measurableSet_Ico.preimage hx).inter (measurableSet_Icc.preimage hy)
  have hb (n : ℕ) : μ (B n) ≤ μ C * ((4 : ℝ≥0∞)⁻¹)^n := by
    let N : ℕ := 4 ^ n
    let b (i : Fin N) : ℝ := (2 * (i.val : ℝ) + 1) / (4:ℝ)^n
    let A (i : Fin N) : Set G := t (b i) • B n
    have hp : 0 < (4:ℝ)^n := by positivity
    have hA (i : Fin N) {g : G} (hg : g ∈ A i) :
        x g ∈ Set.Ico (2 * (i.val : ℝ) / (4:ℝ)^n) (2 * ((i.val : ℝ)+1) / (4:ℝ)^n) ∧
        y g ∈ Set.Icc (1/2) 2 := by
      obtain ⟨a, ha, rfl⟩ := Set.mem_smul_set.mp hg
      change x (t (b i) * a) ∈ _ ∧ y (t (b i) * a) ∈ _
      rw [htx, hty]
      refine ⟨⟨?_, ?_⟩, ha.2⟩
      · dsimp [b]
        linarith only [ha.1.1, show (2 * (i.val : ℝ) + 1) / 4^n = 2 * (i.val : ℝ) / 4^n + 1 / 4^n by ring]
      · dsimp [b]
        linarith only [ha.1.2, show 2 * ((i.val : ℝ)+1) / 4^n = (2 * (i.val : ℝ) + 1) / 4^n + 1 / 4^n by ring]
    have hsub : (⋃ i, A i) ⊆ C := by
      intro g hg
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
      obtain ⟨⟨hL, hR⟩, hY⟩ := hA i hi
      have hi' : (i.val : ℝ) + 1 ≤ (4:ℝ)^n := by
        exact_mod_cast (show i.val + 1 ≤ 4^n from i.isLt)
      refine ⟨⟨le_trans (by positivity) hL, le_trans hR.le ?_⟩, hY⟩
      exact (div_le_iff₀ hp).mpr (by linarith)
    have hdj : Pairwise (Function.onFun Disjoint A) := by
      have aux (i j : Fin N) (hij : i < j) : Disjoint (A i) (A j) := by
        refine Set.disjoint_left.mpr (fun {g} hi hj => ?_)
        have hij' : (i.val : ℝ)+1 ≤ (j.val : ℝ) := by
          exact_mod_cast (show i.val + 1 ≤ j.val from hij)
        have hle : 2 * ((i.val : ℝ)+1) / (4:ℝ)^n ≤ 2 * (j.val : ℝ) / (4:ℝ)^n :=
          div_le_div_of_nonneg_right (by linarith) hp.le
        exact (not_lt_of_ge ((hA j hj).1.1.trans' hle)) (hA i hi).1.2
      intro i j hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact aux _ _ h
      · exact (aux _ _ h).symm
    have hm := measure_mono (μ := μ) hsub
    rw [measure_iUnion hdj (fun i => (hB n).const_smul (t (b i)))] at hm
    have hm' : (4 : ℝ≥0∞)^n * μ (B n) ≤ μ C := by
      simpa [A, measure_smul, tsum_fintype, Finset.sum_const, nsmul_eq_mul, N] using hm
    rw [← ENNReal.inv_pow, ← ENNReal.div_eq_inv_mul.trans (mul_comm _ _)]
    apply (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))).2
    simpa [mul_comm] using hm'
  have hcover : {g | x g ∈ Set.Ico (-1) 1 ∧ 1/2 ≤ y g} ⊆ ⋃ n, d n • B n := by
    intro g hg
    have hg' : 1 ≤ 2 * y g := by linarith [hg.2]
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hg' (show (1:ℝ) < 4 by norm_num)
    rw [pow_succ] at hn'
    let a := (d n)⁻¹ * g
    have hea : d n * a = g := by simp [a]
    have hxa := hdx n a
    have hya := hdy n a
    rw [hea] at hxa hya
    have hp : 0 < (4:ℝ)^n := by positivity
    have hxa' : x a = x g / (4:ℝ)^n := by rw [hxa]; field_simp
    have hya' : y a = y g / (4:ℝ)^n := by rw [hya]; field_simp
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_smul_set.mpr ⟨a, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hea⟩⟩
    · rw [hxa', ← neg_div]
      exact div_le_div_of_nonneg_right hg.1.1 hp.le
    · rw [hxa']
      exact div_lt_div_of_pos_right hg.1.2 hp
    · rw [hya', le_div_iff₀ hp]
      linarith
    · rw [hya', div_le_iff₀ hp]
      linarith
  calc
    _ ≤ μ (⋃ n, d n • B n) := measure_mono hcover
    _ ≤ ∑' n, μ (d n • B n) := measure_iUnion_le _
    _ ≤ ∑' n, μ C * ((4 : ℝ≥0∞)⁻¹)^n := ENNReal.tsum_le_tsum fun n => by rw [measure_smul]; exact hb n
    _ < ⊤ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      exact ENNReal.mul_lt_top hC (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (by norm_num)))

lemma closedSL : IsClosed {a : Matrix (Fin 2) (Fin 2) ℝ | a.det = 1} :=
  isClosed_eq continuous_id.matrix_det continuous_const
instance : LocallyCompactSpace RealSL2 := by
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    (inferInstance : LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  exact closedSL.isClosedEmbedding_subtypeVal.locallyCompactSpace
instance : SecondCountableTopology RealSL2 := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    (inferInstance : SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  exact closedSL.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
noncomputable instance : MeasurableSpace RealSL2 := borel RealSL2
instance : BorelSpace RealSL2 := ⟨rfl⟩
noncomputable def stdHaar : Measure RealSL2 := Measure.haar
instance : stdHaar.IsHaarMeasure := by
  unfold stdHaar
  infer_instance
noncomputable def tri (r b : ℝ) (hr : r ≠ 0) : RealSL2 :=
  ⟨!![r, b; 0, r⁻¹], by simp [Matrix.det_fin_two, hr]⟩
lemma coe_smul_real (g : RealSL2) (z : UpperHalfPlane) :
    ((g • z : UpperHalfPlane) : ℂ) = ((matR g 0 0 : ℂ) * (z : ℂ) + (matR g 0 1 : ℂ)) /
      ((matR g 1 0 : ℂ) * (z : ℂ) + (matR g 1 1 : ℂ)) := by
  change ((g.toGL • z : UpperHalfPlane) : ℂ) = _
  rw [UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  rfl
lemma tri_smul_coe (r b : ℝ) (hr : r ≠ 0) (z : UpperHalfPlane) :
    ((tri r b hr • z : UpperHalfPlane) : ℂ) = (r : ℂ)^2 * (z : ℂ) + (b : ℂ) * r := by
  rw [coe_smul_real]
  change ((r : ℂ) * (z : ℂ) + (b : ℂ)) / ((0 : ℂ) * (z : ℂ) + ((r⁻¹ : ℝ) : ℂ)) = _
  simp [div_eq_mul_inv]
  ring
lemma tri_smul_x (r b : ℝ) (hr : r ≠ 0) (z : UpperHalfPlane) :
    (tri r b hr • z).re = r^2 * z.re + b*r := by
  change Complex.re (((tri r b hr • z : UpperHalfPlane) : ℂ)) = _
  rw [tri_smul_coe, pow_two]
  simp [Complex.mul_re, pow_two]
lemma tri_smul_y (r b : ℝ) (hr : r ≠ 0) (z : UpperHalfPlane) :
    (tri r b hr • z).im = r^2 * z.im := by
  change Complex.im (((tri r b hr • z : UpperHalfPlane) : ℂ)) = _
  rw [tri_smul_coe, pow_two]
  simp [Complex.mul_im, Complex.mul_re, pow_two]
lemma action_I (g : RealSL2) :
    let a := matR g 0 0
    let b := matR g 0 1
    let c := matR g 1 0
    let d := matR g 1 1
    (g • UpperHalfPlane.I).re = (a*c+b*d)/(c^2+d^2) ∧
    (g • UpperHalfPlane.I).im = 1/(c^2+d^2) := by
  dsimp only
  have hd : matR g 0 0 * matR g 1 1 - matR g 0 1 * matR g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  have he : ((g • UpperHalfPlane.I : UpperHalfPlane) : ℂ) = _ := coe_smul_real g _
  simp only [UpperHalfPlane.coe_I] at he
  constructor
  · change Complex.re (((g • UpperHalfPlane.I : UpperHalfPlane) : ℂ)) = _
    rw [he, Complex.div_re]
    simp [Complex.mul_re, Complex.mul_im, Complex.normSq]
    ring
  · change Complex.im (((g • UpperHalfPlane.I : UpperHalfPlane) : ℂ)) = _
    rw [he, Complex.div_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero,
      Complex.normSq_apply, ← sub_div]
    rw [hd]
    ring
noncomputable def rx (g : RealSL2) : ℝ := (g • UpperHalfPlane.I).re
noncomputable def ry (g : RealSL2) : ℝ := (g • UpperHalfPlane.I).im
lemma rx_cont : Continuous rx := UpperHalfPlane.continuous_re.comp (continuous_id.smul continuous_const)
lemma ry_cont : Continuous ry := UpperHalfPlane.continuous_im.comp (continuous_id.smul continuous_const)
lemma small_compact : IsCompact {g : RealSL2 | rx g ∈ Set.Icc 0 2 ∧ ry g ∈ Set.Icc (1/2) 2} := by
  have hf := closedSL.isClosedEmbedding_subtypeVal
  let box : Set (Fin 2 → Fin 2 → ℝ) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-8) 8
  have hb : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hb' : IsCompact (Subtype.val ⁻¹' box : Set RealSL2) := hf.isCompact_preimage hb
  refine hb'.of_isClosed_subset ((isClosed_Icc.preimage rx_cont).inter (isClosed_Icc.preimage ry_cont)) ?_
  intro g hg
  have hxy := action_I g
  have hd : matR g 0 0 * matR g 1 1 - matR g 0 1 * matR g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  let c := matR g 1 0
  let d := matR g 1 1
  let a := matR g 0 0
  let b := matR g 0 1
  change a*d-b*c=1 at hd
  change rx g = (a*c+b*d)/(c^2+d^2) ∧ ry g = 1/(c^2+d^2) at hxy
  have hs : 0 < c^2+d^2 := by
    rcases lt_or_eq_of_le (show 0 ≤ c^2+d^2 by positivity) with h | h
    · exact h
    · have hc : c=0 := by nlinarith [sq_nonneg c, sq_nonneg d]
      have hd' : d=0 := by nlinarith [sq_nonneg c, sq_nonneg d]
      simp [hc, hd'] at hd
  have hy := hg.2.1
  rw [hxy.2, le_div_iff₀ hs] at hy
  have ha : a = rx g*c+ry g*d := by
    rw [hxy.1, hxy.2]
    field_simp
    linear_combination d*hd
  have hb : b = rx g*d-ry g*c := by
    rw [hxy.1, hxy.2]
    field_simp
    linear_combination -c*hd
  have hc : |c| ≤ 3/2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg d, sq_nonneg (c - 3/2), sq_nonneg (c + 3/2)]
  have hd' : |d| ≤ 3/2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg c, sq_nonneg (d - 3/2), sq_nonneg (d + 3/2)]
  have hx : |rx g| ≤ 2 := by rw [abs_of_nonneg hg.1.1]; exact hg.1.2
  have hy' : |ry g| ≤ 2 := by rw [abs_of_nonneg (by linarith [hg.2.1])]; exact hg.2.2
  change _ ∈ Set.pi Set.univ _
  intro i _ j _
  fin_cases i <;> fin_cases j
  · change -(8:ℝ) ≤ a ∧ a ≤ 8
    rw [← abs_le, ha]
    have hh := abs_add_le (rx g * c) (ry g * d)
    rw [abs_mul, abs_mul] at hh
    nlinarith [mul_le_mul hx hc (abs_nonneg _) (by norm_num), mul_le_mul hy' hd' (abs_nonneg _) (by norm_num)]
  · change -(8:ℝ) ≤ b ∧ b ≤ 8
    rw [← abs_le, hb, sub_eq_add_neg]
    have hh := abs_add_le (rx g * d) (-(ry g * c))
    rw [abs_neg, abs_mul, abs_mul] at hh
    nlinarith [mul_le_mul hx hd' (abs_nonneg _) (by norm_num), mul_le_mul hy' hc (abs_nonneg _) (by norm_num)]
  · change -(8:ℝ) ≤ c ∧ c ≤ 8
    rw [← abs_le]; linarith
  · change -(8:ℝ) ≤ d ∧ d ≤ 8
    rw [← abs_le]; linarith
lemma modular_lattice : IsLattice intGroup := by
  let D : Set RealSL2 := {g | rx g ∈ Set.Ico (-1) 1 ∧ 1/2 ≤ ry g}
  have hD : MeasurableSet D := (measurableSet_Ico.preimage rx_cont.measurable).inter
    (measurableSet_Ici.preimage ry_cont.measurable)
  have hc (g : RealSL2) : ∃ s : intGroup, s • g ∈ D := by
    obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd (g • UpperHalfPlane.I)
    refine ⟨intEquiv γ, ?_⟩
    change ((intMap γ * g) • UpperHalfPlane.I).re ∈ Set.Ico (-1) 1 ∧
      1/2 ≤ ((intMap γ * g) • UpperHalfPlane.I).im
    rw [mul_smul]
    change (γ • (g • UpperHalfPlane.I)).re ∈ Set.Ico (-1) 1 ∧
      1/2 ≤ (γ • (g • UpperHalfPlane.I)).im
    have hx := abs_le.mp hγ.2
    have hy := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hγ
    refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    nlinarith [(γ • (g • UpperHalfPlane.I)).im_pos]
  have hd : stdHaar D < ⊤ := by
    refine strip_finite stdHaar rx ry rx_cont.measurable ry_cont.measurable
      (fun n => tri ((2:ℝ)^n) 0 (by positivity)) (fun b => tri 1 b one_ne_zero) ?_ ?_ ?_ ?_ small_compact.measure_lt_top
    · intro n g
      change ((tri ((2:ℝ)^n) 0 _ * g) • UpperHalfPlane.I).re = _
      rw [mul_smul, tri_smul_x, zero_mul, add_zero, ← pow_mul, mul_comm n, pow_mul]
      norm_num [rx]
    · intro n g
      change ((tri ((2:ℝ)^n) 0 _ * g) • UpperHalfPlane.I).im = _
      rw [mul_smul, tri_smul_y, ← pow_mul, mul_comm n, pow_mul]
      norm_num [ry]
    · intro b g
      change ((tri 1 b _ * g) • UpperHalfPlane.I).re = _
      rw [mul_smul, tri_smul_x]
      simp [rx]
    · intro b g
      change ((tri 1 b _ * g) • UpperHalfPlane.I).im = _
      rw [mul_smul, tri_smul_y]
      simp [ry]
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable IntSL2 := (show Function.Injective (fun a : IntSL2 => a.val) from Subtype.val_injective).countable
  have : Countable intGroup := Countable.of_equiv IntSL2 intEquiv
  obtain ⟨F, hFD, hF⟩ := genericFD intGroup D hD hc stdHaar
  exact ⟨inferInstance, stdHaar, inferInstance, F, hF, (measure_mono hFD).trans_lt hd⟩

noncomputable def u (g : RealSL2) : ℂ :=
  ((matR g 0 0 : ℂ) + matR g 1 1 + Complex.I * ((matR g 0 1 : ℂ) - matR g 1 0)) / 2
noncomputable def v (g : RealSL2) : ℂ :=
  ((matR g 0 0 : ℂ) - matR g 1 1 - Complex.I * ((matR g 0 1 : ℂ) + matR g 1 0)) / 2
lemma cayley_entries (g : RealSL2) : cayleyConjugate g = !![u g, v g; star (v g), star (u g)] := by
  let T : Matrix (Fin 2) (Fin 2) ℂ := !![1, -Complex.I; 1, Complex.I]
  have ht : T⁻¹ = !![1/2, 1/2; Complex.I/2, -Complex.I/2] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]
  change T * ((matR g).map Complex.ofReal) * T⁻¹ = _
  rw [ht]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T, u, v, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq, div_eq_mul_inv]
lemma u_inv (g : RealSL2) : u g⁻¹ = star (u g) := by
  simp [u, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ring
lemma v_inv (g : RealSL2) : v g⁻¹ = -v g := by
  simp [v, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ring
lemma seed_one (m : ℤ) (g : RealSL2) : seed m 1 g = (u g) ^ (-m) * (-v g / u g) := by
  simp [seed, cayley_entries, u_inv, v_inv, automorphyFactor, discAction]
lemma u_S (g : RealSL2) : u (g * intMap ModularGroup.S) = -Complex.I * u g := by
  simp [u, ModularGroup.coe_S, Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring_nf
  simp [Complex.I_sq, div_eq_mul_inv]
lemma v_S (g : RealSL2) : v (g * intMap ModularGroup.S) = Complex.I * v g := by
  simp [v, ModularGroup.coe_S, Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring_nf
  simp [Complex.I_sq, div_eq_mul_inv]
lemma seed_right_S (k : ℕ) (g : RealSL2) : seed (4 * (k : ℤ)) 1 (g * intMap ModularGroup.S) = -seed (4 * (k : ℤ)) 1 g := by
  rw [seed_one, seed_one, u_S, v_S, mul_zpow]
  have hI : (-Complex.I) ^ (4 : ℤ) = 1 := by norm_num [show Complex.I ^ 4 = 1 by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq]
  rw [neg_mul_eq_mul_neg, zpow_mul, hI, one_zpow, one_mul]
  have hv : -(Complex.I * v g) / (-Complex.I * u g) = v g / u g := by
    rw [← neg_mul, mul_div_mul_left _ _ (neg_ne_zero.mpr Complex.I_ne_zero)]
  rw [hv]
  simp only [neg_div, mul_neg, neg_neg]
lemma right_vanish (k : ℕ) (g : RealSL2) : rightAverage intGroup (4 * (k : ℤ)) 1 g = 0 := by
  unfold rightAverage
  rw [← intEquiv.tsum_eq (fun γ : intGroup => seed (4 * (k : ℤ)) 1 (g * (γ : RealSL2)))]
  change (∑' γ : IntSL2, seed (4 * (k : ℤ)) 1 (g * intMap γ)) = 0
  have h := (Equiv.mulRight ModularGroup.S).tsum_eq (fun γ : IntSL2 => seed (4 * (k : ℤ)) 1 (g * intMap γ))
  change (∑' γ : IntSL2, seed (4 * (k : ℤ)) 1 (g * intMap (γ * ModularGroup.S))) = _ at h
  simp only [map_mul, ← mul_assoc, seed_right_S, tsum_neg] at h
  linear_combination -(1/2 : ℂ) * h
lemma norm_u_formula (g : RealSL2) :
    4 * ‖u g‖^2 = (matR g 0 0)^2 + (matR g 0 1)^2 + (matR g 1 0)^2 + (matR g 1 1)^2 + 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  have hd := g.property
  rw [Matrix.det_fin_two] at hd
  rw [u, div_eq_mul_inv, Complex.normSq_mul]
  norm_num [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  linear_combination 2 * hd
lemma norm_uv (g : RealSL2) : ‖v g‖ ≤ ‖u g‖ := by
  have hd := g.property
  rw [Matrix.det_fin_two] at hd
  have hv : 4 * ‖v g‖^2 = (matR g 0 0)^2 + (matR g 0 1)^2 + (matR g 1 0)^2 + (matR g 1 1)^2 - 2 := by
    rw [← Complex.normSq_eq_norm_sq, v, div_eq_mul_inv, Complex.normSq_mul]
    norm_num [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    linear_combination -2 * hd
  have hu := norm_u_formula g
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

noncomputable def g0 : RealSL2 := ⟨!![2, 0; 0, 1/2], by norm_num [Matrix.det_fin_two]⟩
noncomputable abbrev H (γ : IntSL2) := intMap γ * g0
abbrev e (γ : IntSL2) (i j : Fin 2) : ℝ := (γ.val i j : ℤ)
lemma H_entries (γ : IntSL2) (i j : Fin 2) :
    matR (H γ) i j = e γ i j * (if j = 0 then 2 else 1/2) := by
  change (matR (intMap γ) * (!![2,0;0,1/2] : Matrix (Fin 2) (Fin 2) ℝ)) i j = _
  fin_cases j <;> simp [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.mul_apply, Fin.sum_univ_two]
lemma det_int (γ : IntSL2) : e γ 0 0 * e γ 1 1 - e γ 0 1 * e γ 1 0 = 1 := by
  have hh := γ.property
  rw [Matrix.det_fin_two] at hh
  exact_mod_cast hh
noncomputable def col (γ : IntSL2) (j : Fin 2) : ℝ := e γ 0 j ^ 2 + e γ 1 j ^ 2
lemma col_ge (γ : IntSL2) (j : Fin 2) : 1 ≤ col γ j := by
  have h : (γ.val 0 j)^2+(γ.val 1 j)^2 ≠ 0 := by
    intro he
    have h0 : γ.val 0 j = 0 := by nlinarith [sq_nonneg (γ.val 1 j)]
    have h1 : γ.val 1 j = 0 := by nlinarith [sq_nonneg (γ.val 0 j)]
    have hd := γ.property
    change γ.val.det = 1 at hd
    rw [Matrix.det_fin_two] at hd
    fin_cases j <;> exact (by norm_num at h0 h1; simp [h0,h1] at hd)
  have h' : 1 ≤ (γ.val 0 j)^2+(γ.val 1 j)^2 := by
    have hh : 0 ≤ (γ.val 0 j)^2+(γ.val 1 j)^2 := by positivity
    omega
  unfold col
  exact_mod_cast h'
lemma rot_pow (a c : ℤ) (h : (a:ℝ)^2 + (c:ℝ)^2 = 1) :
    ((a:ℂ) - Complex.I * (c:ℂ)) ^ 4 = 1 := by
  have ha := (sq_le_sq₀ (abs_nonneg (a:ℝ)) (show 0 ≤ (1:ℝ) by norm_num)).mp
    (by rw [sq_abs]; nlinarith [sq_nonneg (c:ℝ)])
  have hc := (sq_le_sq₀ (abs_nonneg (c:ℝ)) (show 0 ≤ (1:ℝ) by norm_num)).mp
    (by rw [sq_abs]; nlinarith [sq_nonneg (a:ℝ)])
  obtain ⟨ha0, ha1⟩ := abs_le.mp ha
  obtain ⟨hc0, hc1⟩ := abs_le.mp hc
  have ha0' : -1 ≤ a := by exact_mod_cast ha0
  have ha1' : a ≤ 1 := by exact_mod_cast ha1
  have hc0' : -1 ≤ c := by exact_mod_cast hc0
  have hc1' : c ≤ 1 := by exact_mod_cast hc1
  interval_cases a <;> interval_cases c <;> (try norm_num at h) <;> norm_num
lemma rot_entries (γ : IntSL2) (hh : col γ 0 = 1 ∧ col γ 1 = 1) :
    u (H γ) = ((e γ 0 0 : ℂ) - Complex.I * (e γ 1 0 : ℂ)) * (5/4) ∧
    v (H γ) = ((e γ 0 0 : ℂ) - Complex.I * (e γ 1 0 : ℂ)) * (3/4) := by
  have h0 := hh.1
  have h1 := hh.2
  unfold col at h0 h1
  have hd := det_int γ
  have hsum : (e γ 0 0 - e γ 1 1)^2+(e γ 0 1+e γ 1 0)^2 = 0 := by nlinarith
  have ha : e γ 1 1 = e γ 0 0 := by nlinarith [sq_nonneg (e γ 0 1 + e γ 1 0)]
  have hb : e γ 0 1 = -e γ 1 0 := by nlinarith [sq_nonneg (e γ 0 0 - e γ 1 1)]
  constructor <;> simp [u, v, H_entries, ha, hb] <;> ring
noncomputable def weight (a : ℤ) : ℝ := ((max 1 |(a:ℝ)|)^2)⁻¹
lemma weight_summable : Summable weight := by
  have h := Real.summable_abs_int_rpow (b := 2) (by norm_num)
  apply h.congr_cofinite
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with a ha
  have h1 : 1 ≤ |(a : ℝ)| := by
    have hp : 0 < |a| := abs_pos.mpr ha
    have hh : 1 ≤ |a| := by omega
    exact_mod_cast hh
  simp [weight, max_eq_right h1, Real.rpow_neg (abs_nonneg _)]
noncomputable def M (γ : IntSL2) : ℝ := 5^8 *
  (weight (γ.val 0 0) * (weight (γ.val 0 1) * (weight (γ.val 1 0) * weight (γ.val 1 1))))
lemma bound_summable : Summable M := by
  have hp : (0 : ℤ → ℝ) ≤ weight := fun a => by change 0 ≤ weight a; unfold weight; positivity
  have h := weight_summable.mul_of_nonneg weight_summable hp hp
  have h' := weight_summable.mul_of_nonneg h hp (fun x => mul_nonneg (hp _) (hp _))
  have h'' := weight_summable.mul_of_nonneg h' hp (fun x => mul_nonneg (hp _) (mul_nonneg (hp _) (hp _)))
  apply (h''.mul_left (5^8)).comp_injective
    (i := fun γ : IntSL2 => (γ.val 0 0, γ.val 0 1, γ.val 1 0, γ.val 1 1))
  intro a b hab
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrArg Prod.fst hab
  · exact congrArg (fun p => p.2.1) hab
  · exact congrArg (fun p => p.2.2.1) hab
  · exact congrArg (fun p => p.2.2.2) hab
noncomputable def Q (γ : IntSL2) : ℂ := (5/4) / u (H γ)
noncomputable def F (k : ℕ) (γ : IntSL2) : ℂ := Q γ ^ (4*(k+2)) * (-v (H γ) / u (H γ))
lemma norm_H (γ : IntSL2) : 4 * ‖u (H γ)‖^2 = 4 * col γ 0 + (1/4)*col γ 1 + 2 := by
  rw [norm_u_formula]
  simp [H_entries, col]
  ring
lemma norm_H_ge (γ : IntSL2) : (5/4:ℝ) ≤ ‖u (H γ)‖ := by
  have hg := norm_H γ
  apply (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 5/4) (norm_nonneg _)).mp
  nlinarith only [hg, col_ge γ 0, col_ge γ 1]
lemma norm_Q_le (γ : IntSL2) : ‖Q γ‖ ≤ 1 := by
  rw [Q, norm_div, div_le_iff₀ (by linarith [norm_H_ge γ])]
  simpa [norm_div] using norm_H_ge γ
lemma norm_Q_lt (γ : IntSL2) (hg : ¬ (col γ 0 = 1 ∧ col γ 1 = 1)) : ‖Q γ‖ < 1 := by
  have hh : (5/4:ℝ) < ‖u (H γ)‖ := by
    have hf := norm_H γ
    apply (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 5/4) (norm_nonneg _)).mp
    by_cases he : col γ 0 = 1
    · have hn : col γ 1 ≠ 1 := fun h => hg ⟨he, h⟩
      have hh := lt_of_le_of_ne (col_ge γ 1) (Ne.symm hn)
      nlinarith only [hf, hh, he]
    · have hh := lt_of_le_of_ne (col_ge γ 0) (Ne.symm he)
      nlinarith only [hf, hh, col_ge γ 1]
  rw [Q, norm_div, div_lt_iff₀ (by linarith)]
  simpa [norm_div] using hh
lemma norm_Q_entry (γ : IntSL2) (i j : Fin 2) : ‖Q γ‖ ≤ 5 / max 1 |e γ i j| := by
  have hh := norm_H γ
  have hu := norm_H_ge γ
  have hpos : 0 < ‖u (H γ)‖ := by linarith
  have he : |e γ i j| ≤ 4 * ‖u (H γ)‖ := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    unfold col at hh
    have ha := sq_nonneg (e γ 0 0)
    have hb := sq_nonneg (e γ 0 1)
    have hc := sq_nonneg (e γ 1 0)
    have hd := sq_nonneg (e γ 1 1)
    fin_cases i <;> fin_cases j
    · change e γ 0 0 ^ 2 ≤ _; nlinarith only [hh, ha, hb, hc, hd]
    · change e γ 0 1 ^ 2 ≤ _; nlinarith only [hh, ha, hb, hc, hd]
    · change e γ 1 0 ^ 2 ≤ _; nlinarith only [hh, ha, hb, hc, hd]
    · change e γ 1 1 ^ 2 ≤ _; nlinarith only [hh, ha, hb, hc, hd]
  have hm := max_le (show 1 ≤ 4* ‖u (H γ)‖ by linarith) he
  rw [Q, norm_div, div_le_div_iff₀ hpos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  norm_num [norm_div]
  linarith
lemma F_bound (k : ℕ) (γ : IntSL2) : ‖F k γ‖ ≤ M γ := by
  have hu := norm_H_ge γ
  have hv : ‖-v (H γ) / u (H γ)‖ ≤ 1 := by
    rw [norm_div, norm_neg, div_le_iff₀ (by linarith), one_mul]
    exact norm_uv _
  have he (i j : Fin 2) : ‖Q γ‖^2 ≤ (5:ℝ)^2 * weight (γ.val i j) := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) (norm_Q_entry γ i j) 2
    rw [div_pow, div_eq_mul_inv] at hp
    exact hp
  unfold F M
  rw [norm_mul, norm_pow]
  calc
    _ ≤ ‖Q γ‖^(4*(k+2)) := mul_le_of_le_one_right (by positivity) hv
    _ ≤ ‖Q γ‖^8 := pow_le_pow_of_le_one (norm_nonneg _) (norm_Q_le γ) (by omega)
    _ = ‖Q γ‖^2 * (‖Q γ‖^2 * (‖Q γ‖^2 * ‖Q γ‖^2)) := by ring
    _ ≤ ((5:ℝ)^2 * weight (γ.val 0 0)) * (((5:ℝ)^2 * weight (γ.val 0 1)) *
          (((5:ℝ)^2 * weight (γ.val 1 0)) * ((5:ℝ)^2 * weight (γ.val 1 1)))) := by
      gcongr <;> (first | apply he | unfold weight; positivity)
    _ = _ := by ring
noncomputable def limF (γ : IntSL2) : ℂ := by
  classical
  exact if col γ 0 = 1 ∧ col γ 1 = 1 then -(3/5) else 0
lemma F_limit (γ : IntSL2) : Tendsto (fun k => F k γ) atTop (𝓝 (limF γ)) := by
  classical
  by_cases h : col γ 0 = 1 ∧ col γ 1 = 1
  · have hr := rot_pow (γ.val 0 0) (γ.val 1 0) h.1
    let r : ℂ := (e γ 0 0 : ℂ) - Complex.I * (e γ 1 0 : ℂ)
    have hr' : r^4 = 1 := by simpa [r, e] using hr
    have hne : r ≠ 0 := by intro he; simp [he] at hr'
    obtain ⟨hu,hv⟩ := rot_entries γ h
    change u (H γ) = r * (5/4) at hu
    change v (H γ) = r * (3/4) at hv
    have hq : Q γ = r⁻¹ := by unfold Q; rw [hu]; field_simp
    have he : -v (H γ) / u (H γ) = -(3/5) := by rw [hu,hv]; field_simp
    simp only [limF, if_pos h, F, hq, he, pow_mul, inv_pow, hr', inv_one, one_pow, one_mul]
    exact tendsto_const_nhds
  · have hq := norm_Q_lt γ h
    have hp : ‖Q γ ^ 4‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp
    have ht' := (ht.mul_const ((Q γ ^ 4)^2)).mul_const (-v (H γ) / u (H γ))
    simpa [limF, h, F, pow_mul, pow_add, mul_assoc] using ht'
lemma F_tsum_ne_zero : ∃ k : ℕ, (∑' γ, F k γ) ≠ 0 := by
  have ht := F_limit
  have hb := F_bound
  have hs := bound_summable
  have hc := tendsto_tsum_of_dominated_convergence hs ht (Eventually.of_forall hb)
  have hls : Summable limF := .of_norm_bounded hs (fun γ => le_of_tendsto (ht γ).norm (Eventually.of_forall fun k => hb k γ))
  have hsr := (hls.mapL Complex.reCLM).neg
  have hpos : 0 < ∑' γ : IntSL2, -Complex.reCLM (limF γ) := by
    refine hsr.tsum_pos (fun γ => ?_) (1 : IntSL2) ?_
    · change 0 ≤ -(limF γ).re
      unfold limF
      split <;> norm_num
    · change 0 < -(limF (1 : IntSL2)).re
      have h1 : col (1 : IntSL2) 0 = 1 ∧ col (1 : IntSL2) 1 = 1 := by norm_num [col, e, Matrix.one_apply]
      norm_num [limF, h1]
  rw [tsum_neg, ← Complex.reCLM.map_tsum hls] at hpos
  by_contra! h
  have hz : Tendsto (fun k => ∑' γ, F k γ) atTop (𝓝 0) := by simpa only [h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0))
  have heq := tendsto_nhds_unique hc hz
  rw [heq] at hpos
  simp at hpos
lemma F_eq (k : ℕ) (γ : IntSL2) : F k γ = (5/4:ℂ) ^ (4*(k+2)) * seed (4*((k+2:ℕ):ℤ)) 1 (H γ) := by
  have hm : (4:ℤ) * ((k+2:ℕ):ℤ) = ((4*(k+2):ℕ):ℤ) := by norm_num
  rw [F, Q, seed_one, hm, zpow_neg, zpow_natCast, div_pow, div_eq_mul_inv, mul_assoc]
end OMA.S_mo_278649

open OMA.S_mo_278649 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278649.main) := by
  intro h
  obtain ⟨k, hk⟩ := F_tsum_ne_zero
  have hp : 4 ≤ 4*((k+2:ℕ):ℤ) := by omega
  have hL : leftAverage intGroup (4*((k+2:ℕ):ℤ)) 1 g0 ≠ 0 := by
    intro hz
    apply hk
    simp_rw [F_eq]
    rw [tsum_mul_left]
    unfold leftAverage at hz
    rw [← intEquiv.tsum_eq (fun γ : intGroup => seed (4*((k+2:ℕ):ℤ)) 1 ((γ : RealSL2) * g0))] at hz
    change (∑' γ : IntSL2, seed (4*((k+2:ℕ):ℤ)) 1 (H γ)) = 0 at hz
    rw [hz, mul_zero]
  obtain ⟨g, hg⟩ := (h intGroup modular_lattice _ _ hp (by norm_num)).mp ⟨g0, hL⟩
  exact hg (right_vanish (k+2) g)
