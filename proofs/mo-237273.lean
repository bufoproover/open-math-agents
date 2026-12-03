import OMAStatements.S_mo_237273

open Bundle Manifold OMA.S_mo_237273 Function Filter Set Topology
open scoped ContDiff Topology BigOperators
universe u v w

namespace Counter

noncomputable abbrev J := modelWithCornersSelf ℝ ℂ
abbrev U := ULift.{u} ℂ
abbrev B (Y : Type v) (_ : Y) := U.{u}

section Lines
variable (Y : Type v) [TopologicalSpace Y]

noncomputable def ep : TotalSpace ℂ (B.{u} Y) ≃ Y × ℂ where
  toFun p := (p.proj, p.snd.down)
  invFun p := ⟨p.1, ⟨p.2⟩⟩
  left_inv := by rintro ⟨x,⟨z⟩⟩; rfl
  right_inv := by rintro ⟨x,z⟩; rfl

noncomputable instance totalTop : TopologicalSpace (TotalSpace ℂ (B.{u} Y)) := TopologicalSpace.induced (ep Y) inferInstance
noncomputable def totalHomeo : TotalSpace ℂ (B.{u} Y) ≃ₜ Y × ℂ where
  toEquiv := ep Y
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (show Continuous (ep.{u,v} Y ∘ (ep.{u,v} Y).symm) by rw [Equiv.self_comp_symm]; exact continuous_id)

noncomputable def triv : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ (B.{u} Y) → Y) where
  toOpenPartialHomeomorph := (totalHomeo Y).toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := by simp
  target_eq := by simp
  proj_toFun := by intros; rfl

noncomputable instance fib : FiberBundle ℂ (B.{u} Y) where
  totalSpaceMk_isInducing' x := by
    apply (totalHomeo Y).isInducing.of_comp_iff.mp
    exact (isInducing_prodMkRight x).comp Homeomorph.ulift.isInducing
  trivializationAtlas' := {triv Y}
  trivializationAt' _ := triv Y
  mem_baseSet_trivializationAt' _ := mem_univ _
  trivialization_mem_atlas' _ := mem_singleton _

instance trivLin (K : Type) [NontriviallyNormedField K] [NormedSpace K ℂ] : (triv.{u,v} Y).IsLinear K where
  linear _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma atlas_eq {e : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ (B.{u} Y) → Y)}
    (he : MemTrivializationAtlas e) : e = triv Y := he.out

lemma trivCoord (K : Type) [NontriviallyNormedField K] [NormedSpace K ℂ] (x : Y) :
    (triv.{u,v} Y).coordChangeL K (triv Y) x = ContinuousLinearEquiv.refl K ℂ := by
  ext z
  rw [Trivialization.coordChangeL_apply']
  · rfl
  · exact ⟨mem_univ _, mem_univ _⟩

instance vec (K : Type) [NontriviallyNormedField K] [NormedSpace K ℂ] : VectorBundle K ℂ (B.{u} Y) where
  trivialization_linear' e he := by cases atlas_eq Y he; infer_instance
  continuousOn_coordChange' e e' he he' := by
    cases atlas_eq Y he
    cases atlas_eq Y he'
    simp only [trivCoord]
    exact continuous_const.continuousOn

variable [ChartedSpace ℂ Y]

instance smVec : ContMDiffVectorBundle ∞ ℂ (B.{u} Y) J where
  contMDiffOn_coordChangeL e e' he he' := by
    cases atlas_eq Y he
    cases atlas_eq Y he'
    simp only [trivCoord]
    exact contMDiff_const.contMDiffOn

abbrev S := SmoothSections (B.{u} Y)

lemma smooth_triv (f : Y → ℂ) :
    ContMDiff J (J.prod J) ∞ (fun x => TotalSpace.mk' ℂ x (ULift.up (f x)) : Y → TotalSpace ℂ (B.{u} Y)) ↔
    ContMDiff J J ∞ f := by
  let : MemTrivializationAtlas (triv.{u,v} Y) := ⟨mem_singleton _⟩
  have h := Bundle.Trivialization.contMDiffOn_section_baseSet_iff (IB := J) (n := ∞)
    (s := fun x => ULift.up (f x)) (triv.{u,v} Y)
  change ContMDiffOn J (J.prod J) ∞ _ univ ↔ ContMDiffOn J J ∞ f univ at h
  simpa only [contMDiffOn_univ] using h

noncomputable def mkS (f : Y → ℂ) (hf : ContMDiff J J ∞ f) : S.{u,v} Y :=
  ⟨fun x => ULift.up (f x), (smooth_triv.{u,v} Y f).mpr hf⟩

end Lines

noncomputable abbrev period : ℝ := 2 * Real.pi
instance : Fact (0 < period) := ⟨by unfold period; positivity⟩
abbrev AC := Real.Angle
abbrev T := AC × AC
abbrev X := ULift.{v} T

noncomputable def hCircle : X.{v} ≃ₜ Circle × Circle :=
  Homeomorph.ulift.trans (AddCircle.homeomorphCircle'.prodCongr AddCircle.homeomorphCircle')

instance : CompactSpace X.{v} := hCircle.symm.compactSpace
instance : ConnectedSpace X.{v} := hCircle.connectedSpace_iff.mpr inferInstance
instance : SecondCountableTopology X.{v} := hCircle.isEmbedding.secondCountableTopology
instance : T2Space X.{v} := hCircle.isEmbedding.t2Space

noncomputable def q (z : ℂ) : X.{v} := ⟨((z.re : AC), (z.im : AC))⟩

lemma q_add (z w : ℂ) : q.{v} (z + w) = q z + q w := by
  apply ULift.ext
  simp [q, Complex.add_re, Complex.add_im]

noncomputable def circ (x : AC) : OpenPartialHomeomorph ℝ AC :=
  AddCircle.openPartialHomeomorphCoe period ((AddCircle.equivIco period 0 x : ℝ) - Real.pi)

lemma in_circ (x : AC) : x ∈ (circ x).target := by
  let t : ℝ := AddCircle.equivIco period 0 x
  have ht : t ∈ (circ x).source := by
    simp only [circ, AddCircle.openPartialHomeomorphCoe_source, Set.mem_Ioo]
    change t - Real.pi < t ∧ t < t - Real.pi + 2 * Real.pi
    constructor <;> linarith [Real.pi_pos]
  have h := (circ x).map_source ht
  change (t : AC) ∈ _ at h
  have he : (t : AC) = x := (AddCircle.equivIco period 0).symm_apply_apply x
  rwa [he] at h

noncomputable def liftChart (x : X.{v}) : OpenPartialHomeomorph ℂ X.{v} :=
  (Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph.trans ((circ x.down.1).prod (circ x.down.2))).trans
    Homeomorph.ulift.symm.toOpenPartialHomeomorph

@[simp] lemma lift_apply (x : X.{v}) (z : ℂ) : liftChart x z = q.{v} z := rfl

lemma in_chart (x : X.{v}) : x ∈ (liftChart x).target := by
  simp [liftChart]
  exact ⟨in_circ x.down.1, in_circ x.down.2⟩

noncomputable instance : ChartedSpace ℂ X.{v} where
  atlas := Set.range fun x => (liftChart x).symm
  chartAt x := (liftChart x).symm
  mem_chart_source := in_chart
  chart_mem_atlas x := ⟨x, rfl⟩

noncomputable def rep (x : X.{v}) : ℂ := (liftChart x).symm x

@[simp] lemma q_rep (x : X.{v}) : q.{v} (rep x) = x := (liftChart x).right_inv (in_chart x)

lemma same_q {z w : ℂ} (h : q.{v} z = q w) : ∃ d, w = z+d ∧ q.{v} d = 0 := by
  refine ⟨w-z, by abel, ?_⟩
  have hh := q_add.{v} z (w-z)
  rw [show z + (w-z) = w by abel, ← h] at hh
  exact add_left_cancel ((add_zero _).trans hh).symm

lemma trans_local (x y : X.{v}) (z : ℂ) (hz : z ∈ (liftChart x |>.trans (liftChart y).symm).source) :
    ∃ d : ℂ, (fun w => (liftChart y).symm (liftChart x w)) =ᶠ[𝓝 z] fun w => w + d := by
  rw [OpenPartialHomeomorph.trans_source] at hz
  have h := (liftChart y).right_inv hz.2
  simp only [lift_apply] at h
  obtain ⟨d, hd, hd'⟩ := same_q h.symm
  refine ⟨d, ?_⟩
  have hm : z + d ∈ (liftChart y).source := by
    rw [← hd]
    exact (liftChart y).map_target hz.2
  filter_upwards [((liftChart y).open_source.preimage (continuous_id.add continuous_const)).mem_nhds hm] with w hw
  have hh := (liftChart y).left_inv (show w + d ∈ (liftChart y).source from hw)
  simpa [q_add, hd'] using hh

lemma manifold (K : Type) [NontriviallyNormedField K] [NormedSpace K ℂ] (n : WithTop ℕ∞) :
    IsManifold (modelWithCornersSelf K ℂ) n X.{v} := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨x, rfl⟩ ⟨y, rfl⟩ z ⟨hz, _⟩
  change z ∈ ((liftChart x).trans (liftChart y).symm).source at hz
  obtain ⟨d, hd⟩ := trans_local x y z hz
  exact ((contDiff_id.add contDiff_const : ContDiff K n (fun w : ℂ => w + d)).contDiffAt.congr_of_eventuallyEq hd).contDiffWithinAt

instance : IsManifold J ∞ X.{v} := manifold ℝ ∞
instance : IsManifold (modelWithCornersSelf ℂ ℂ) ω X.{v} := manifold ℂ ω

lemma smooth_q_iff (f : X.{v} → ℂ) : ContMDiff J J ∞ f ↔ ContDiff ℝ ∞ (f ∘ q) := by
  constructor
  · intro hf
    rw [contDiff_iff_contDiffAt]
    intro z
    let x := q.{v} z
    have hs : rep x ∈ (liftChart x).source := (liftChart x).map_target (in_chart x)
    have hsf : ContDiffOn ℝ ∞ (f ∘ q) (liftChart x).source := by
      have hh := (contMDiff_iff.mp hf).2 x 0
      have e0 : chartAt ℂ (0 : ℂ) = OpenPartialHomeomorph.refl ℂ := rfl
      have ex : chartAt ℂ x = (liftChart x).symm := rfl
      simpa [extChartAt, e0, ex, Function.comp_def] using hh
    obtain ⟨d, hd, hqd⟩ := same_q ((q_rep x).symm : q z = q (rep x))
    have h := hsf.contDiffAt ((liftChart x).open_source.mem_nhds hs)
    have he : (f ∘ q) = (f ∘ q) ∘ (fun w => w+d) := by funext w; simp [q_add,hqd]
    rw [he]
    exact (hd ▸ h).comp z (contDiffAt_id.add contDiffAt_const)
  · intro hf
    rw [contMDiff_iff]
    constructor
    · rw [continuous_iff_continuousAt]
      intro x
      have h : ContinuousAt (f ∘ q ∘ (liftChart x).symm) x := hf.continuous.continuousAt.comp
        ((liftChart x).symm.continuousAt (in_chart x))
      apply h.congr
      filter_upwards [(liftChart x).open_target.mem_nhds (in_chart x)] with y hy
      change f (q ((liftChart x).symm y)) = f y
      rw [← lift_apply x, (liftChart x).right_inv hy]
    · intro x y
      exact hf.contDiffOn

noncomputable def vals (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹

def K : Set ℝ := insert 0 (range vals)

lemma vt : Tendsto vals atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  exact tendsto_inv_atTop_zero.comp (by simpa only [Nat.cast_add, Nat.cast_ofNat] using h)

lemma base_fun : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ r, g r = 0 ↔ r ∈ K := by
  have hK : IsClosed K := vt.isCompact_insert_range.isClosed
  obtain ⟨g, hg, hd, _⟩ := hK.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  exact ⟨g, hd, fun r => by simpa [Function.mem_support] using not_congr (Set.ext_iff.mp hg r)⟩

noncomputable def V (g : ℝ → ℝ) (p : T) : ℂ :=
  (g p.1.sin : ℂ) + ((p.1.sin + p.2.cos : ℝ) : ℂ) * Complex.I

lemma vals_pos (n : ℕ) : 0 < vals n := by unfold vals; positivity
lemma vals_le_one (n : ℕ) : vals n ≤ 1 := by
  rw [vals, inv_le_one₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]
lemma vals_anti : StrictAnti vals := by
  intro n m h
  have hc : (n : ℝ) < (m : ℝ) := by exact_mod_cast h
  unfold vals
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith)

lemma zeros_iff (g : ℝ → ℝ) (t : ℝ) (p : T) :
    V g p - (↑(1+t) * Complex.I) = 0 ↔ g p.1.sin = 0 ∧ p.2.cos = 1+t-p.1.sin := by
  rw [sub_eq_zero, Complex.ext_iff]
  simp [V, Complex.mul_re, Complex.mul_im, eq_sub_iff_add_eq, add_comm]

lemma finite_sin (r : ℝ) : ({p : AC | p.sin = r} : Set AC).Finite := by
  by_cases h : ∃ p : AC, p.sin = r
  · obtain ⟨p,hp⟩ := h
    apply ((Set.finite_singleton ((Real.pi : AC) - p)).insert p).subset
    intro x hx
    change x.sin = r at hx
    rcases Real.Angle.sin_eq_iff_eq_or_add_eq_pi.mp (hx.trans hp.symm) with h | h
    · exact Or.inl h
    · exact Or.inr (eq_sub_of_add_eq h)
  · have he : ({p : AC | p.sin = r} : Set AC) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => h ⟨x,hx⟩
    rw [he]; exact Set.finite_empty

lemma finite_cos (r : ℝ) : ({p : AC | p.cos = r} : Set AC).Finite := by
  by_cases h : ∃ p : AC, p.cos = r
  · obtain ⟨p,hp⟩ := h
    apply ((Set.finite_singleton (-p)).insert p).subset
    intro x hx
    change x.cos = r at hx
    exact Real.Angle.cos_eq_iff_eq_or_eq_neg.mp (hx.trans hp.symm)
  · have he : ({p : AC | p.cos = r} : Set AC) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => h ⟨x,hx⟩
    rw [he]; exact Set.finite_empty

lemma finite_zeros (g : ℝ → ℝ) (hg : ∀ r, g r = 0 ↔ r ∈ K) (C : ℕ) :
    ({p : T | V g p - (↑(1+vals C) * Complex.I) = 0} : Set T).Finite := by
  let s : Set AC := ⋃ n ∈ Iic C, {p | p.sin = vals n}
  have hs : s.Finite := (Set.finite_Iic C).biUnion fun n _ => finite_sin _
  let a : Set T := ⋃ x ∈ s, ({x} : Set AC) ×ˢ {p | p.cos = 1+vals C-x.sin}
  have ha : a.Finite := hs.biUnion fun x _ => (Set.finite_singleton x).prod (finite_cos _)
  apply ha.subset
  intro ⟨x,y⟩ h
  obtain ⟨h₀,h₁⟩ := (zeros_iff g (vals C) (x,y)).mp h
  have hy : y.cos ≤ 1 := by
    induction y using Real.Angle.induction_on with
    | h y => exact Real.cos_le_one y
  have hl : vals C ≤ x.sin := by linarith
  have hx : x ∈ s := by
    rcases (hg _).mp h₀ with h | ⟨n, hn⟩
    · change x.sin = 0 at h
      linarith [vals_pos C]
    have hnc : n ≤ C := by
      by_contra! h
      have ht := vals_anti h
      linarith
    exact Set.mem_iUnion₂.mpr ⟨n, hnc, hn.symm⟩
  exact Set.mem_iUnion₂.mpr ⟨x,hx,rfl,h₁⟩

noncomputable def points (C : ℕ) (n : Fin (C+1)) : T :=
  ((Real.arcsin (vals n) : AC), (Real.arccos (1+vals C-vals n) : AC))

lemma points_sin (C : ℕ) (n : Fin (C+1)) : (points C n).1.sin = vals n := by
  exact Real.sin_arcsin (by linarith [vals_pos (n:ℕ)]) (vals_le_one n)

lemma points_inj (C : ℕ) : Injective (points C) := by
  intro n m h
  apply Fin.ext
  apply vals_anti.injective
  simpa only [points_sin] using congrArg (fun p : T => p.1.sin) h

lemma points_zero (g : ℝ → ℝ) (hg : ∀ r, g r = 0 ↔ r ∈ K) (C : ℕ) (n : Fin (C+1)) :
    V g (points C n) - (↑(1+vals C) * Complex.I) = 0 := by
  rw [zeros_iff, points_sin, hg]
  refine ⟨Or.inr ⟨n,rfl⟩, ?_⟩
  change Real.cos (Real.arccos (1+vals C-vals n)) = _
  apply Real.cos_arccos
  · linarith [vals_pos C, vals_le_one n]
  · have h : (n : ℕ) ≤ C := Nat.le_of_lt_succ n.isLt
    linarith [vals_anti.antitone h]

lemma iter_add (f : ℂ → ℂ) (d z : ℂ) (n : ℕ) :
    iteratedFDeriv ℝ n (fun w => f (w + d)) z = iteratedFDeriv ℝ n f (z+d) := by
  induction n generalizing z with
  | zero => ext m; simp
  | succ n ih =>
      have he : iteratedFDeriv ℝ n (fun w => f (w+d)) =
          fun w => iteratedFDeriv ℝ n f (w+d) := funext ih
      simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, he, fderiv_comp_add_right]

lemma smooth_eval_iter {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (m : Fin n → ℂ) :
    ContDiff ℝ ∞ (fun z => iteratedFDeriv ℝ n f z m) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    let e := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℂ) ℂ (Fin.tail m)
    have h₁ : ContDiff ℝ ∞ (e ∘ iteratedFDeriv ℝ n f) := ih (Fin.tail m)
    have h₂ : ContDiff ℝ ∞ (fun z => fderiv ℝ (e ∘ iteratedFDeriv ℝ n f) z (m 0)) :=
      (contDiff_infty_iff_fderiv.mp h₁).2.clm_apply contDiff_const
    convert h₂ using 1
    funext z
    rw [iteratedFDeriv_succ_apply_left]
    have hd : Differentiable ℝ (iteratedFDeriv ℝ n f) := hf.differentiable_iteratedFDeriv (by exact_mod_cast lt_top_iff_ne_top.mpr (ENat.natCast_ne_top n))
    have he := (e.hasFDerivAt.comp z (hd z).hasFDerivAt).fderiv
    rw [he]
    rfl

lemma mp_smooth {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (p : ℕ × ℕ) :
    ContDiff ℝ ∞ (mixedPartial p f) := smooth_eval_iter hf _ _

lemma sub_const_mp {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (c : ℂ) (z : ℂ) (p : ℕ × ℕ)
    (hp : 0 < p.1 + p.2) : mixedPartial p (fun w => f w - c) z = mixedPartial p f z := by
  unfold mixedPartial
  rw [show (fun w => f w - c) = f - (fun _ => c) from rfl, iteratedFDeriv_sub]
  · rw [iteratedFDeriv_const_of_ne (Nat.ne_of_gt hp) c, sub_zero]
  · exact hf.of_le (by exact_mod_cast le_top)
  · exact contDiff_const

lemma dir_y {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    deriv (fun t : ℝ => f (z + t • Complex.I)) 0 = fderiv ℝ f z Complex.I := by
  have hh : HasDerivAt (fun t : ℝ => z + t • Complex.I) Complex.I 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add z)
  have h : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • Complex.I) := by simpa using hf.hasFDerivAt
  exact (h.comp_hasDerivAt 0 hh).deriv

lemma dy1 (f : ℂ → ℂ) (z : ℂ) : mixedPartial (0,1) f z = fderiv ℝ f z Complex.I := by
  simp [mixedPartial, iteratedFDeriv_one_apply]

lemma dy2 (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    mixedPartial (0,2) f z = fderiv ℝ (fun w => fderiv ℝ f w Complex.I) z Complex.I := by
  change iteratedFDeriv ℝ 2 f z (fun _ => Complex.I) = _
  rw [iteratedFDeriv_two_apply]
  have H : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by exact le_rfl)
  have h : DifferentiableAt ℝ (fderiv ℝ f) z := (ContDiff.differentiable H (by decide)) z
  rw [fderiv_clm_apply h (differentiableAt_const Complex.I)]
  simp

noncomputable def W (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  (g (Real.sin z.re) : ℂ) + ((Real.sin z.re + Real.cos z.im : ℝ) : ℂ) * Complex.I

lemma sm_cast {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun z => (f z : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf
lemma sinre : ContDiff ℝ ∞ (fun z : ℂ => Real.sin z.re) := Real.contDiff_sin.comp Complex.reCLM.contDiff
lemma sinim : ContDiff ℝ ∞ (fun z : ℂ => Real.sin z.im) := Real.contDiff_sin.comp Complex.imCLM.contDiff
lemma cosim : ContDiff ℝ ∞ (fun z : ℂ => Real.cos z.im) := Real.contDiff_cos.comp Complex.imCLM.contDiff

lemma smooth_W (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (W g) :=
  (sm_cast (hg.comp sinre)).add ((sm_cast (sinre.add cosim)).mul contDiff_const)

lemma im_shift (z : ℂ) (t : ℝ) : (z + t • Complex.I).im = z.im + t := by simp
lemma re_shift (z : ℂ) (t : ℝ) : (z + t • Complex.I).re = z.re := by simp

lemma W_y1 (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (z : ℂ) :
    mixedPartial (0,1) (W g) z = (↑(-Real.sin z.im) : ℂ) * Complex.I := by
  rw [dy1, ← dir_y ((ContDiff.differentiable (smooth_W g hg) (by decide)) z)]
  simp only [W,re_shift,im_shift]
  have hc := (Real.hasDerivAt_cos (z.im+0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_add z.im)
  have h := ((hc.const_add (Real.sin z.re)).ofReal_comp.mul_const Complex.I).const_add (↑(g (Real.sin z.re)) : ℂ)
  simpa [Function.comp_def] using h.deriv

lemma W_y2 (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (z : ℂ) :
    mixedPartial (0,2) (W g) z = (↑(-Real.cos z.im) : ℂ) * Complex.I := by
  rw [dy2 _ (smooth_W g hg)]
  simp_rw [← dy1, W_y1 g hg]
  have hs : ContDiff ℝ ∞ (fun w : ℂ => (↑(-Real.sin w.im) : ℂ) * Complex.I) :=
    (sm_cast sinim.neg).mul contDiff_const
  rw [dy1, ← dir_y ((ContDiff.differentiable hs (by decide)) z)]
  simp only [im_shift]
  have hc := (Real.hasDerivAt_sin (z.im+0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_add z.im)
  simpa [Function.comp_def] using (hc.neg.ofReal_comp.mul_const Complex.I).deriv

noncomputable def P (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  mixedPartial (3,0) f z + Complex.I * mixedPartial (0,3) f z

noncomputable def A (g : ℝ → ℝ) (p : ℕ × ℕ) (z : ℂ) : ℂ :=
  if p = (3,0) then 1 else if p = (0,3) then Complex.I else
  if p = (0,1) then -(Complex.I * P (W g) z) * ↑(Real.sin z.im) else
  if p = (0,2) then -(Complex.I * P (W g) z) * ↑(Real.cos z.im) else 0

noncomputable def L (g : ℝ → ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ p ∈ derivativeIndices 3, A g p z * mixedPartial p f z

lemma inds : derivativeIndices 3 =
    ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0)} : Finset (ℕ × ℕ)) := by decide

lemma L_explicit (g : ℝ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    L g f z = P f z - (Complex.I * P (W g) z) *
      (↑(Real.sin z.im) * mixedPartial (0,1) f z + ↑(Real.cos z.im) * mixedPartial (0,2) f z) := by
  norm_num [L,inds, A,P, Finset.sum_insert, Finset.sum_singleton]
  ring

lemma L_zero (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (c : ℂ) (z : ℂ) :
    L g (fun w => W g w - c) z = 0 := by
  rw [L_explicit]
  unfold P
  rw [sub_const_mp (smooth_W g hg) c z (3,0) (by decide), sub_const_mp (smooth_W g hg) c z (0,3) (by decide),
    sub_const_mp (smooth_W g hg) c z (0,1) (by decide), sub_const_mp (smooth_W g hg) c z (0,2) (by decide)]
  rw [W_y1 g hg, W_y2 g hg]
  have h : (↑(Real.sin z.im) : ℂ) ^ 2 + (↑(Real.cos z.im) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq z.im
  have e : (↑(Real.sin z.im) : ℂ) * (↑(-Real.sin z.im) * Complex.I) +
      ↑(Real.cos z.im) * (↑(-Real.cos z.im) * Complex.I) = -Complex.I := by
    rw [Complex.ofReal_neg, Complex.ofReal_neg]
    linear_combination -Complex.I * h
  rw [e]
  linear_combination (mixedPartial (3,0) (W g) z + Complex.I * mixedPartial (0,3) (W g) z) * Complex.I_sq

lemma A_smooth (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (p : ℕ × ℕ) : ContDiff ℝ ∞ (A g p) := by
  have hP : ContDiff ℝ ∞ (P (W g)) :=
    (mp_smooth (smooth_W g hg) _).add (contDiff_const.mul (mp_smooth (smooth_W g hg) _))
  unfold A
  split_ifs
  all_goals first | exact contDiff_const | exact (contDiff_const.mul hP).neg.mul (sm_cast sinim) | exact (contDiff_const.mul hP).neg.mul (sm_cast cosim)

lemma L_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (L g f) := by
  unfold L
  apply ContDiff.sum
  intro p hp
  exact (A_smooth g hg p).mul (mp_smooth hf p)

def Invar (f : ℂ → ℂ) : Prop := ∀ z w, q.{v} z = q w → f z = f w

lemma mp_inv {f : ℂ → ℂ} (hf : Invar.{v} f) (p : ℕ × ℕ) : Invar.{v} (mixedPartial p f) := by
  intro z w h
  obtain ⟨d,rfl,hd⟩ := same_q h
  have he : (fun x => f (x+d)) = f := funext fun x => hf _ _ (by rw [q_add, hd, add_zero])
  unfold mixedPartial
  rw [← iter_add, he]

lemma W_inv (g : ℝ → ℝ) : Invar.{v} (W g) := by
  intro z w h
  exact congrArg (fun x : X.{v} => V g x.down) h

lemma A_inv (g : ℝ → ℝ) (p : ℕ × ℕ) : Invar.{v} (A g p) := by
  intro z w h
  have hs : Real.sin z.im = Real.sin w.im := congrArg (fun x : X.{v} => x.down.2.sin) h
  have hc : Real.cos z.im = Real.cos w.im := congrArg (fun x : X.{v} => x.down.2.cos) h
  unfold A P
  rw [mp_inv (W_inv g) (3,0) _ _ h, mp_inv (W_inv g) (0,3) _ _ h, hs, hc]

lemma L_inv (g : ℝ → ℝ) {f : ℂ → ℂ} (hf : Invar.{v} f) : Invar.{v} (L g f) := by
  intro z w h
  unfold L
  apply Finset.sum_congr rfl
  intro p hp
  rw [A_inv g p _ _ h, mp_inv hf p _ _ h]

noncomputable def toCover (s : S.{u,v} X.{v}) (z : ℂ) : ℂ := (s (q z)).down

lemma cover_smooth (s : S.{u,v} X.{v}) : ContDiff ℝ ∞ (toCover s) := by
  exact (smooth_q_iff _).mp ((smooth_triv.{u,v} X (fun x => (s x).down)).mp s.contMDiff)

noncomputable def fromCover (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (hi : Invar.{v} f) : S.{u,v} X.{v} :=
  mkS X (f ∘ rep) ((smooth_q_iff _).mpr (by
    have he : ((f ∘ rep) ∘ q.{v}) = f := funext fun z => hi _ _ (q_rep _)
    rw [he]; exact hf))

lemma fromCover_q (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (hi : Invar.{v} f) (z : ℂ) :
    ((fromCover.{u,v} f hf hi) (q z)).down = f z := hi _ _ (q_rep _)

noncomputable def Phi (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (s : S.{u,v} X.{v}) : S.{w,v} X.{v} :=
  fromCover (L g (toCover s)) (L_smooth hg (cover_smooth s)) (L_inv g fun _ _ h => congrArg (fun x => (s x).down) h)

lemma phi_q (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (s : S.{u,v} X.{v}) (z : ℂ) :
    (Phi.{u,v,w} g hg s (q z)).down = L g (toCover s) z := fromCover_q _ _ _ _

lemma symbol_eq (g : ℝ → ℝ) (z : ℂ) (ξ η : ℝ) :
    (∑ i ∈ Finset.range (3+1), A g (i, 3-i) z * (ξ : ℂ)^i * (η : ℂ)^(3-i)) =
      (ξ : ℂ)^3 + Complex.I * (η : ℂ)^3 := by
  have a : A g (0,3) z = Complex.I := rfl
  have b : A g (1,2) z = 0 := rfl
  have c : A g (2,1) z = 0 := rfl
  have d : A g (3,0) z = 1 := rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  change 0 + A g (0,3) z * (ξ : ℂ)^0 * (η : ℂ)^3 + A g (1,2) z * (ξ : ℂ)^1 * (η : ℂ)^2 +
    A g (2,1) z * (ξ : ℂ)^2 * (η : ℂ)^1 + A g (3,0) z * (ξ : ℂ)^3 * (η : ℂ)^0 = _
  simp [a,b,c,d, add_comm]

lemma symbol_ne (ξ η : ℝ) (h : (ξ,η) ≠ (0,0)) : (ξ : ℂ)^3 + Complex.I * (η : ℂ)^3 ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow] at hr hi
  exact h (Prod.ext hr hi)

lemma ell (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    IsEllipticDifferentialOperator (B.{u} X.{v}) (B.{w} X.{v}) (Phi.{u,v,w} g hg) := by
  refine ⟨3, fun x => ⟨A g, ?_, ?_, ?_⟩⟩
  · intro p hp
    exact (A_smooth g hg p).contDiffOn
  · intro f z hz
    exact phi_q.{u,v,w} g hg f z
  · intro z hz ξ η hne
    exact (symbol_eq g z ξ η).symm ▸ symbol_ne ξ η hne

noncomputable def candidate (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (C : ℕ) : S.{u,v} X.{v} :=
  mkS X (fun x => V g x.down - ↑(1+vals C) * Complex.I)
    ((smooth_q_iff _).mpr ((smooth_W g hg).sub contDiff_const))

lemma candidate_killed (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (C : ℕ) (x : X.{v}) :
    Phi.{u,v,w} g hg (candidate.{u,v} g hg C) x = (0 : U.{w}) := by
  rw [← q_rep x]
  apply ULift.ext
  rw [phi_q]
  exact L_zero g hg _ _

lemma cand_zeros (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (C : ℕ) :
    {x : X.{v} | candidate.{u,v} g hg C x = 0} =
    ULift.up '' {p : T | V g p - (↑(1+vals C) * Complex.I) = 0} := by
  ext x
  constructor
  · intro h
    exact ⟨x.down, congrArg ULift.down h, rfl⟩
  · rintro ⟨p,h,rfl⟩
    apply ULift.ext
    exact h

end Counter

open Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237273.main) := by
  intro h
  obtain ⟨g,hg,hK⟩ := base_fun
  obtain ⟨C,hC⟩ := h (X := Counter.X) (Counter.B Counter.X) (Counter.B Counter.X) (Phi g hg) (ell g hg)
  let f := candidate g hg C
  let Z := {x | f x = 0}
  have hfin : Z.Finite := by
    dsimp [Z, f]
    rw [cand_zeros]
    exact (finite_zeros g hK C).image _
  have : Finite Z := hfin.to_subtype
  have hd : DiscreteTopology Z := Finite.instDiscreteTopology
  have hb : Z.encard ≤ ↑C := hC f (candidate_killed g hg C) hd
  let j : Fin (C+1) → Counter.X := fun n => ULift.up (points C n)
  have hj : Injective j := fun n m hn => points_inj C (congrArg ULift.down hn)
  have hs : range j ⊆ Z := by
    rintro _ ⟨i,rfl⟩
    apply ULift.ext
    exact points_zero g hK C i
  have he : ((C+1 : ℕ) : ℕ∞) ≤ Z.encard := by
    simpa using hj.encard_range.trans (Set.encard_le_encard hs)
  exact (not_le_of_gt (by exact_mod_cast Nat.lt_succ_self C : (C : ℕ∞) < ((C+1 : ℕ) : ℕ∞))) (he.trans hb)
