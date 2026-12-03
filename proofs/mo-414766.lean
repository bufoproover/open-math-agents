import OMAStatements.S_mo_414766

namespace OMA.S_mo_414766

open PrimeSpectrum Set Topology

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]

lemma pc_radical {m : ℕ} (c : R) (d : Fin m → R) :
    PowerCombination c d ↔ c ∈ (Ideal.span (Set.range d)).radical := by
  rw [Ideal.mem_radical_iff]
  constructor
  · rintro ⟨n, _, r, hr⟩
    exact ⟨n, Ideal.mem_span_range_iff_exists_fun.mpr ⟨r, hr.symm⟩⟩
  · rintro ⟨n, hn⟩
    have hp : c ^ (n + 1) ∈ Ideal.span (Set.range d) := by
      rw [pow_succ']
      exact Ideal.mul_mem_left _ _ hn
    obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
    exact ⟨n + 1, Nat.succ_pos n, r, hr.symm⟩

lemma pc_zero {m : ℕ} (c : R) (d : Fin m → R) :
    PowerCombination c d ↔ zeroLocus (Set.range d) ⊆ zeroLocus {c} := by
  rw [pc_radical, ← zeroLocus_span (Set.range d), ← zeroLocus_span ({c} : Set R),
    zeroLocus_subset_zeroLocus_iff, Ideal.span_le, Set.singleton_subset_iff]
  rfl

lemma zero_preimage (φ : A →+* B) (s : Set A) :
    comap φ ⁻¹' zeroLocus s = zeroLocus (φ '' s) := by
  ext x
  simp only [Set.mem_preimage, mem_zeroLocus, Set.image_subset_iff]
  rfl

lemma image_range_tuple (φ : A →+* B) {m : ℕ} (a : Fin m → A) :
    φ '' Set.range a = Set.range (fun i => φ (a i)) := by
  change φ '' Set.range a = Set.range ((φ : A → B) ∘ a)
  rw [Set.range_comp]

lemma tuple_enum {X : Type*} (s : Finset X) :
    ∃ (m : ℕ) (a : Fin m → X), Set.range a = (s : Set X) := by
  let e := s.equivFin
  refine ⟨s.card, fun i => (e.symm i : X), ?_⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact (e.symm i).property
  · intro hx
    exact ⟨e ⟨x, hx⟩, by simp⟩

lemma range_one_const {X : Type*} (c : X) : Set.range (fun _ : Fin 1 => c) = {c} := by
  ext x
  simp

lemma pc_surj (φ : A →+* B)
    (h : ∀ (m : ℕ) (c : A) (d : Fin m → A),
      PowerCombination (φ c) (fun i => φ (d i)) → PowerCombination c d) :
    Function.Surjective (comap φ) := by
  classical
  intro p
  let S := p.asIdeal.primeCompl.map φ.toMonoidHom
  have hd : Disjoint (↑(p.asIdeal.map φ) : Set B) (↑S : Set B) := by
    rw [Set.disjoint_left]
    intro y hy hyS
    change ∃ c ∈ p.asIdeal.primeCompl, φ c = y at hyS
    obtain ⟨c, hc, rfl⟩ := hyS
    change φ c ∈ Ideal.span (φ '' (p.asIdeal : Set A)) at hy
    obtain ⟨s, hs, hcs⟩ := Submodule.mem_span_finite_of_mem_span hy
    obtain ⟨m, d, hd⟩ := tuple_enum s
    have hpre (i : Fin m) : ∃ a ∈ p.asIdeal, φ a = d i :=
      hs (hd ▸ Set.mem_range_self i)
    choose a ha hφ using hpre
    have hp : PowerCombination (φ c) (fun i => φ (a i)) := by
      apply (pc_radical _ _).2
      apply Ideal.le_radical
      simpa only [hφ, hd] using hcs
    have hr := (pc_radical _ _).1 (h m c a hp)
    have hle : Ideal.span (Set.range a) ≤ p.asIdeal :=
      Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact ha i)
    exact (Ideal.mem_primeCompl_iff.mp hc) (p.isPrime.radical ▸ Ideal.radical_mono hle hr)
  obtain ⟨q, hq, hpq, hdq⟩ := Ideal.exists_le_prime_disjoint (p.asIdeal.map φ) S hd
  refine ⟨⟨q, hq⟩, PrimeSpectrum.ext (le_antisymm ?_ ?_)⟩
  · intro x hx
    by_contra hn
    exact Set.disjoint_left.mp hdq (show φ x ∈ q from hx)
      (show φ x ∈ S from ⟨x, Ideal.mem_primeCompl_iff.mpr hn, rfl⟩)
  · intro x hx
    exact hpq (Ideal.mem_map_of_mem φ hx)

lemma homeo_criterion (φ : A →+* B) :
    IsHomeomorph (comap φ) ↔
      (∀ (m : ℕ) (c : A) (d : Fin m → A),
        PowerCombination (φ c) (fun i => φ (d i)) → PowerCombination c d) ∧
      (∀ b : B, ∃ (m : ℕ) (a : Fin m → A),
        PowerCombination b (fun i => φ (a i)) ∧
        ∀ i : Fin m, PowerCombination (φ (a i)) (fun _ : Fin 1 => b)) := by
  constructor
  · intro h
    constructor
    · intro m c d hc
      rw [pc_zero] at hc ⊢
      rw [← image_range_tuple, ← zero_preimage, ← Set.image_singleton, ← zero_preimage] at hc
      intro x hx
      obtain ⟨y, rfl⟩ := h.surjective x
      exact hc hx
    · intro b
      obtain ⟨s, hs⟩ := isCompact_isOpen_iff.mp
        ⟨(isCompact_basicOpen b).image (continuous_comap φ), h.isOpenMap _ isOpen_basicOpen⟩
      obtain ⟨m, a, ha⟩ := tuple_enum s
      have he : comap φ ⁻¹' (zeroLocus (Set.range a))ᶜ = (basicOpen b : Set (PrimeSpectrum B)) := by
        rw [ha, hs, Set.preimage_image_eq _ h.injective]
      rw [Set.preimage_compl, zero_preimage, image_range_tuple, basicOpen_eq_zeroLocus_compl] at he
      have hz := compl_injective he
      refine ⟨m, a, (pc_zero _ _).2 hz.le, ?_⟩
      intro i
      rw [pc_zero, range_one_const, ← hz]
      exact zeroLocus_anti_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self i))
  · rintro ⟨h₁, h₂⟩
    have hsur := pc_surj φ h₁
    have hbase (b : B) : ∃ U : Set (PrimeSpectrum A), IsOpen U ∧
        comap φ ⁻¹' U = (basicOpen b : Set (PrimeSpectrum B)) := by
      obtain ⟨m, a, hb, ha⟩ := h₂ b
      refine ⟨(zeroLocus (Set.range a))ᶜ, (isClosed_zeroLocus _).isOpen_compl, ?_⟩
      rw [Set.preimage_compl, zero_preimage, image_range_tuple, basicOpen_eq_zeroLocus_compl]
      congr 1
      refine Set.Subset.antisymm ((pc_zero _ _).mp hb) ?_
      intro p hp
      rw [mem_zeroLocus]
      rintro _ ⟨i, rfl⟩
      have hi := (pc_zero _ _).mp (ha i)
      rw [range_one_const] at hi
      exact (Set.singleton_subset_iff.mp ((mem_zeroLocus _ _).mp (hi hp)))
    have hinj : Function.Injective (comap φ) := by
      intro p q hpq
      apply PrimeSpectrum.ext
      apply SetLike.ext
      intro b
      obtain ⟨U, _, hU⟩ := hbase b
      have hb : p ∈ basicOpen b ↔ q ∈ basicOpen b := by
        change p ∈ (basicOpen b : Set (PrimeSpectrum B)) ↔ q ∈ (basicOpen b : Set (PrimeSpectrum B))
        rw [← hU]
        change comap φ p ∈ U ↔ comap φ q ∈ U
        rw [hpq]
      simpa only [mem_basicOpen, not_iff_not] using hb
    have hopen : IsOpenMap (comap φ) := by
      have hbasic (b : B) : IsOpen (comap φ '' (basicOpen b : Set (PrimeSpectrum B))) := by
        obtain ⟨U, ho, he⟩ := hbase b
        rw [← he, Set.image_preimage_eq _ hsur]
        exact ho
      intro U hU
      rw [eq_biUnion_of_isOpen hU]
      simp only [Set.image_iUnion]
      exact isOpen_iUnion fun b => isOpen_iUnion fun _ => hbasic b
    exact isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨(IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_comap φ) hinj hopen).isEmbedding,
        hsur⟩

end OMA.S_mo_414766

theorem OMA.solution : type_of% @OMA.S_mo_414766.main := by
  intros
  apply OMA.S_mo_414766.homeo_criterion
