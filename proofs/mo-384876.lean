import OMAStatements.S_mo_384876

open OMA.S_mo_384876
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OMA

lemma martin_step_bound {X : Type*} (p : DiscreteKernel X) (a b c : X) (m n : ℕ) :
    stepProbability p m a b * stepProbability p n b c ≤ stepProbability p (m + n) a c := by
  let : MeasurableSpace X := ⊤
  let : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  unfold stepProbability
  rw [Kernel.pow_add_apply_eq_lintegral p m n a (measurableSet_singleton c)]
  calc
    _ = ∫⁻ z in {b}, (p ^ n) z {c} ∂((p ^ m) a) := by rw [lintegral_singleton, mul_comm]
    _ ≤ _ := setLIntegral_le_lintegral _ _

lemma martin_green_bound {X : Type*} (p : DiscreteKernel X) (a b c : X) (m : ℕ) :
    stepProbability p m a b * green p b c ≤ green p a c := by
  unfold green
  rw [← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' n : ℕ, stepProbability p (m + n) a c :=
      ENNReal.tsum_le_tsum (martin_step_bound p a b c m)
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h => Nat.add_left_cancel h) _

lemma martin_step_pos {X : Type*} (p : DiscreteKernel X)
    (hi : Kernel.IsIrreducible (@Measure.count X ⊤) p) (a b : X) :
    ∃ n, 0 < stepProbability p n a b := by
  let : MeasurableSpace X := ⊤
  let : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  exact hi.irreducible (measurableSet_singleton b) (by simp) a

lemma martin_compact {X : Type*} (p : DiscreteKernel X)
    (hi : Kernel.IsIrreducible (@Measure.count X ⊤) p)
    (ht : ∀ x y, green p x y < ⊤) (o : X) :
    CompactSpace (MartinCompactification p o) := by
  classical
  choose m hm using martin_step_pos p hi o
  let B (x : X) : ℝ := (stepProbability p (m x) o x).toReal⁻¹
  let K : Set (X → ℝ × ℝ) := {k | ∀ x, k x ∈ Icc 0 (B x) ×ˢ Icc 0 1}
  have hK : IsCompact K := isCompact_pi_infinite fun _ => isCompact_Icc.prod isCompact_Icc
  have hsub : range (martinPoint p o) ⊆ K := by
    rintro _ ⟨y, rfl⟩ x
    have hy : 0 < (green p o y).toReal := ENNReal.toReal_pos
      ((hm y).trans_le (ENNReal.le_tsum (m y))).ne' (ht o y).ne
    have hx : stepProbability p (m x) o x ≠ ⊤ :=
      ((ENNReal.le_tsum (m x)).trans_lt (ht o x)).ne
    have hpx : 0 < (stepProbability p (m x) o x).toReal := ENNReal.toReal_pos (hm x).ne' hx
    have hle := ENNReal.toReal_mono (ht o y).ne (martin_green_bound p o x y (m x))
    rw [ENNReal.toReal_mul] at hle
    change (green p x y).toReal / (green p o y).toReal ∈ Icc 0 (B x) ∧
      (if y = x then (1 : ℝ) else 0) ∈ Icc 0 1
    refine ⟨⟨div_nonneg ENNReal.toReal_nonneg hy.le, ?_⟩, ?_⟩
    · apply (div_le_iff₀ hy).2
      change _ ≤ (stepProbability p (m x) o x).toReal⁻¹ * _
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hpx).2 (by rwa [mul_comm])
    · by_cases h : y = x <;> simp [h]
  exact isCompact_iff_compactSpace.mp (hK.of_isClosed_subset isClosed_closure
    (closure_minimal hsub hK.isClosed))

lemma martin_dense {X : Type*} (p : DiscreteKernel X) (o : X) :
    DenseRange (martinEmbedding p o) := by
  intro k
  rw [(isUniformInducing_val (closure (range (martinPoint p o)))).isInducing.closure_eq_preimage_closure_image]
  have he : Subtype.val '' range (martinEmbedding p o) = range (martinPoint p o) := by
    rw [← range_comp]
    rfl
  rw [he]
  exact k.property

lemma martin_open_subset {A Y : Type*} [TopologicalSpace Y] {e : A → Y} (hd : DenseRange e)
    {U C : Set Y} (hU : IsOpen U) (hC : IsClosed C) (h : ∀ x, e x ∈ U → e x ∈ C) :
    U ⊆ C := by
  intro k hk
  by_contra hkc
  have hd' : Dense (range e) := hd
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hd'.exists_mem_open (hU.inter hC.isOpen_compl) ⟨k, hk, hkc⟩
  exact hx.2 (h x hx.1)

lemma martin_indicator {X : Type*} (p : DiscreteKernel X) (o x y : X) :
    (((martinEmbedding p o y).val x).2 ≠ 0) ↔ y = x := by
  classical
  change ((if y = x then (1 : ℝ) else 0) ≠ 0) ↔ y = x
  by_cases h : y = x <;> simp [h]

lemma martin_injective {X : Type*} (p : DiscreteKernel X) (o : X) :
    Function.Injective (martinEmbedding p o) := by
  intro x y he
  apply (martin_indicator p o y x).mp
  rw [he]
  exact (martin_indicator p o y y).mpr rfl

lemma martin_isolated {X : Type*} (p : DiscreteKernel X) (o x : X) :
    IsOpen ({martinEmbedding p o x} : Set (MartinCompactification p o)) := by
  let g (k : MartinCompactification p o) : ℝ := (k.val x).2
  let U : Set (MartinCompactification p o) := g ⁻¹' ({0} : Set ℝ)ᶜ
  have hg : Continuous g := continuous_snd.comp ((continuous_apply x).comp continuous_subtype_val)
  have ho : IsOpen U := isClosed_singleton.isOpen_compl.preimage hg
  have hu : U ⊆ {martinEmbedding p o x} := martin_open_subset (martin_dense p o) ho
    isClosed_singleton (fun y hy => by
      have h := (martin_indicator p o x y).mp hy
      simp [h])
  have hs : {martinEmbedding p o x} ⊆ U := by
    rw [singleton_subset_iff]
    exact (martin_indicator p o x x).mpr rfl
  rwa [Subset.antisymm hu hs] at ho

lemma martin_inducing {X : Type*} (p : DiscreteKernel X) (o : X) :
    letI : UniformSpace X := martinUniformSpace p o
    IsUniformInducing (martinEmbedding p o) := by
  let : UniformSpace X := martinUniformSpace p o
  apply (isUniformInducing_val (closure (range (martinPoint p o)))).of_comp_iff.mp
  exact isUniformInducing_iff_uniformSpace.mpr rfl

lemma martin_extension_criterion {A B K L : Type*}
    [UniformSpace A] [UniformSpace B] [UniformSpace K] [UniformSpace L]
    [CompactSpace K] [CompactSpace L] [T2Space K] [T2Space L]
    {e : A → K} {d : B → L} (he : IsUniformInducing e) (hd : IsUniformInducing d)
    (hei : Function.Injective e) (hdi : Function.Injective d) (hed : DenseRange e)
    (heo : ∀ x, IsOpen ({e x} : Set K)) (hdo : ∀ y, IsOpen ({d y} : Set L)) (f : A → B) :
    (∃ F : K → L, Continuous F ∧ (∀ x, F (e x) = d (f x)) ∧
      MapsTo F (range e)ᶜ (range d)ᶜ) ↔
    UniformContinuous f ∧ ∀ y : B, (f ⁻¹' {y}).Finite := by
  classical
  constructor
  · rintro ⟨F, hF, hFe, hFb⟩
    refine ⟨hd.uniformContinuous_iff.mpr ?_, ?_⟩
    · have hEq : d ∘ f = F ∘ e := funext fun x => (hFe x).symm
      rw [hEq]
      exact (CompactSpace.uniformContinuous_of_continuous hF).comp he.uniformContinuous
    · intro y
      let C : Set K := F ⁻¹' {d y}
      have hC : IsCompact C := (isClosed_singleton.preimage hF).isCompact
      have hCr : C ⊆ range e := by
        intro k hk
        by_contra hn
        exact hFb hn ⟨y, (mem_singleton_iff.mp hk).symm⟩
      let : DiscreteTopology A := discreteTopology_iff_isOpen_singleton.mpr (fun x => by
        have hh : e ⁻¹' ({e x} : Set K) = {x} := by
          ext z
          simp [hei.eq_iff]
        rw [← hh]
        exact (heo x).preimage he.uniformContinuous.continuous)
      have hc := he.isInducing.isCompact_preimage' hC hCr
      have ht : e ⁻¹' C = f ⁻¹' {y} := by
        ext x
        change F (e x) = d y ↔ f x = y
        rw [hFe, hdi.eq_iff]
      rw [ht] at hc
      exact hc.finite_of_discrete
  · rintro ⟨hf, hfin⟩
    have hdf := hd.uniformContinuous.comp hf
    let F := (he.isDenseInducing hed).extend (d ∘ f)
    have hF : Continuous F := (uniformContinuous_uniformly_extend he hed hdf).continuous
    have hFe (x : A) : F (e x) = d (f x) := uniformly_extend_of_ind he hed hdf x
    refine ⟨F, hF, hFe, ?_⟩
    intro k hk hmem
    obtain ⟨y, hy⟩ := hmem
    let U : Set K := F ⁻¹' {d y}
    let C : Set K := e '' (f ⁻¹' {y})
    have hC : IsClosed C := ((hfin y).image e).isClosed
    have hsub : U ⊆ C := martin_open_subset hed ((hdo y).preimage hF) hC (fun x hx => by
      refine ⟨x, ?_, rfl⟩
      change F (e x) = d y at hx
      rw [hFe] at hx
      exact hdi hx)
    obtain ⟨x, _, hx⟩ := hsub (mem_singleton_iff.mpr hy.symm)
    exact hk ⟨x, hx⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_384876.main := by
  intro X₁ X₂ _ _ _ _ _ _ p₁ p₂ hp₁ hp₂ hi₁ hi₂ ht₁ ht₂ o₁ o₂ f
  let : CompactSpace (MartinCompactification p₁ o₁) := OMA.martin_compact p₁ hi₁ ht₁ o₁
  let : CompactSpace (MartinCompactification p₂ o₂) := OMA.martin_compact p₂ hi₂ ht₂ o₂
  let : UniformSpace X₁ := martinUniformSpace p₁ o₁
  let : UniformSpace X₂ := martinUniformSpace p₂ o₂
  exact OMA.martin_extension_criterion (OMA.martin_inducing p₁ o₁) (OMA.martin_inducing p₂ o₂)
    (OMA.martin_injective p₁ o₁) (OMA.martin_injective p₂ o₂) (OMA.martin_dense p₁ o₁)
    (OMA.martin_isolated p₁ o₁) (OMA.martin_isolated p₂ o₂) f
