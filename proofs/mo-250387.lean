import OMAStatements.S_mo_250387

namespace OMA
open S_mo_250387

section
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

lemma mo250387_inM_iff (G : Subgroup Kˣ) (v : Valuation K Γ)
    (hv : ∀ u : Kˣ, u ∈ G ↔ v (u : K) = 1) (x : K) :
    InM G x ↔ v x < 1 := by
  have hOne (a : K) : (∃ u ∈ G, (u : K) = a) ↔ v a = 1 := by
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (hv u).mp hu
    · intro ha
      have hn : a ≠ 0 := by
        intro e
        simp [e] at ha
      exact ⟨Units.mk0 a hn, (hv _).mpr ha, rfl⟩
  constructor
  · intro hm
    by_contra! hn
    rcases hn.eq_or_lt with he | ht
    · have hx : x ≠ 0 := by
        intro e
        simp [e] at he
      let u := Units.mk0 x hx
      have hu : u ∈ G := (hv u).mpr he.symm
      have hneg : (-1 : Kˣ) ∈ G := (hv _).mpr (by simp)
      obtain ⟨a, _, ha⟩ := hm ((-1 : Kˣ) * u⁻¹) (G.mul_mem hneg (G.inv_mem hu))
      change (a : K) = 1 + x * (-1 * x⁻¹) at ha
      rw [← mul_left_comm (-1) x, mul_inv_cancel₀ hx, mul_one, add_neg_cancel] at ha
      exact a.ne_zero ha
    · have ha := (hOne (1 + x)).mp (by simpa only [Units.val_one, mul_one] using hm 1 G.one_mem)
      have hne : v (1 : K) ≠ v x := by simpa only [map_one] using ht.ne
      rw [v.map_add_of_distinct_val hne, map_one, max_eq_right ht.le] at ha
      exact ht.ne ha.symm
  · intro hx g hg
    apply (hOne _).mpr
    apply v.map_one_add_of_lt
    rwa [map_mul, (hv g).mp hg, mul_one]
end

section
variable {K : Type*} [Field K]

lemma mo250387_build (G : Subgroup Kˣ)
    (ht : ∀ x : Kˣ, x ∈ G ∨ InM G (x : K) ∨ InM G ((x : K)⁻¹))
    (ha : ∀ x y : K, InM G x → InM G y → InM G (x + y)) :
    ∃ R : ValuationSubring K, R.unitGroup = G := by
  classical
  let S : Set K := Units.val '' (G : Set Kˣ)
  let C : Set K := {x | x ∈ S ∨ InM G x}
  have hcoe (u : Kˣ) : (u : K) ∈ S ↔ u ∈ G := by
    constructor
    · rintro ⟨v, hv, e⟩
      exact (Units.ext e : v = u) ▸ hv
    · intro hu
      exact ⟨u, hu, rfl⟩
  have hzero : InM G 0 := by
    intro g hg
    exact ⟨1, G.one_mem, by simp⟩
  have hone : (1 : K) ∈ S := (hcoe 1).mpr G.one_mem
  have hmneg : ¬ InM G (-1) := by
    intro h
    obtain ⟨a, _, e⟩ := h 1 G.one_mem
    simp at e
  have hneg : (-1 : Kˣ) ∈ G := by
    rcases ht (-1) with h | h | h
    · exact h
    · exact (hmneg (by simpa using h)).elim
    · exact (hmneg (by simpa using h)).elim
  have hsneg : (-1 : K) ∈ S := (hcoe (-1)).mpr hneg
  have hsinv {a : K} (h : a ∈ S) : a⁻¹ ∈ S := by
    rcases h with ⟨u, hu, rfl⟩
    exact ⟨u⁻¹, G.inv_mem hu, by simp⟩
  have hsmul {a b : K} (h : a ∈ S) (i : b ∈ S) : a * b ∈ S := by
    rcases h with ⟨u, hu, rfl⟩
    rcases i with ⟨v, hv, rfl⟩
    exact ⟨u * v, G.mul_mem hu hv, rfl⟩
  have hmsmul {a b : K} (h : InM G a) (i : b ∈ S) : InM G (a * b) := by
    rcases i with ⟨u, hu, rfl⟩
    intro g hg
    simpa only [Units.val_mul, mul_assoc] using h (u * g) (G.mul_mem hu hg)
  have hdisjoint {a : K} (h : InM G a) (i : a ∈ S) : False := by
    rcases i with ⟨u, hu, rfl⟩
    have e : (u : K) * (-1 * (u : K)⁻¹) = -1 := by
      rw [← mul_left_comm (-1) (u : K), mul_inv_cancel₀ u.ne_zero, mul_one]
    have hi := hmsmul h (hsmul hsneg (hsinv ((hcoe u).mpr hu)))
    rw [e] at hi
    exact hmneg hi
  have hplus {a : K} (h : InM G a) : 1 + a ∈ S := by
    change ∃ u ∈ G, (u : K) = 1 + a
    simpa only [Units.val_one, mul_one] using h 1 G.one_mem
  have hmprod {a b : K} (h : InM G a) (i : InM G b) : InM G (a * b) := by
    have h₁ := hmsmul h (hplus i)
    have h₂ : InM G (-a) := by simpa only [mul_neg_one] using hmsmul h hsneg
    have h₃ := ha _ _ h₁ h₂
    rwa [mul_add, mul_one, add_comm a, add_neg_cancel_right] at h₃
  have htotal (a : K) : a ∈ C ∨ a⁻¹ ∈ C := by
    by_cases h : a = 0
    · exact Or.inl (Or.inr (h ▸ hzero))
    · rcases ht (Units.mk0 a h) with i | i | i
      · exact Or.inl (Or.inl ((hcoe _).mpr i))
      · exact Or.inl (Or.inr i)
      · exact Or.inr (Or.inr i)
  have hcmul {a b : K} (h : a ∈ C) (i : b ∈ C) : a * b ∈ C := by
    rcases h with h | h <;> rcases i with i | i
    · exact Or.inl (hsmul h i)
    · rw [mul_comm]
      exact Or.inr (hmsmul i h)
    · exact Or.inr (hmsmul h i)
    · exact Or.inr (hmprod h i)
  have hcplus {a : K} (h : a ∈ C) : 1 + a ∈ C := by
    rcases h with h | h
    · by_contra hn
      have hn0 : 1 + a ≠ 0 := by
        intro e
        apply hn
        exact Or.inr (e ▸ hzero)
      rcases (htotal (1 + a)).resolve_left hn with i | i
      · exact hn (Or.inl (by simpa using hsinv i))
      · have hs := hplus (hmsmul i hsneg)
        have e : 1 + (1 + a)⁻¹ * (-1) = (1 + a)⁻¹ * a := by
          field_simp [hn0]
          <;> ring
        rw [e] at hs
        exact hdisjoint (hmsmul i h) hs
    · exact Or.inl (hplus h)
  have hcadd {a b : K} (h : a ∈ C) (i : b ∈ C) : a + b ∈ C := by
    by_cases hna : a = 0
    · simpa [hna] using i
    by_cases hnb : b = 0
    · simpa [hnb] using h
    rcases htotal (a * b⁻¹) with j | j
    · have q := hcmul i (hcplus j)
      rwa [mul_add, mul_one, mul_left_comm b a, mul_inv_cancel₀ hnb, mul_one, add_comm] at q
    · have e : (a * b⁻¹)⁻¹ = b * a⁻¹ := by field_simp [hna, hnb]
      rw [e] at j
      have q := hcmul h (hcplus j)
      rwa [mul_add, mul_one, mul_left_comm a b, mul_inv_cancel₀ hna, mul_one] at q
  let R : ValuationSubring K := ValuationSubring.ofSubring
    { carrier := C
      zero_mem' := Or.inr hzero
      one_mem' := Or.inl hone
      add_mem' := hcadd
      mul_mem' := hcmul
      neg_mem' := fun {a} h => by
        simpa only [neg_one_mul] using hcmul (Or.inl hsneg) h } htotal
  refine ⟨R, Subgroup.ext fun u => ?_⟩
  rw [R.mem_unitGroup_iff, ← hcoe u]
  have he : R.valuation (u : K) = 1 ↔ (u : K) ∈ C ∧ (u : K)⁻¹ ∈ C := by
    rw [le_antisymm_iff, R.valuation.one_le_val_iff u.ne_zero,
      R.valuation_le_one_iff, R.valuation_le_one_iff]
    rfl
  rw [he]
  constructor
  · rintro ⟨h | h, i⟩
    · exact h
    · rcases i with i | i
      · exact (hdisjoint h (by simpa using hsinv i)).elim
      · have q := hmprod h i
        rw [mul_inv_cancel₀ u.ne_zero] at q
        exact (hdisjoint q hone).elim
  · intro h
    exact ⟨Or.inl h, Or.inl (hsinv h)⟩
end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_250387.main := by
  intro K _ G
  constructor
  · rintro ⟨Γ, _, v, hv⟩
    have h := OMA.mo250387_inM_iff G v hv
    constructor
    · intro x
      rcases lt_trichotomy (v (x : K)) 1 with hx | hx | hx
      · exact Or.inr (Or.inl ((h _).mpr hx))
      · exact Or.inl ((hv x).mpr hx)
      · exact Or.inr (Or.inr ((h _).mpr ((v.one_lt_val_iff x.ne_zero).mp hx)))
    · intro x y hx hy
      exact (h _).mpr ((v.map_add x y).trans_lt (max_lt ((h _).mp hx) ((h _).mp hy)))
  · rintro ⟨ht, ha⟩
    obtain ⟨R, hR⟩ := OMA.mo250387_build G ht ha
    refine ⟨R.ValueGroup, inferInstance, R.valuation, ?_⟩
    intro x
    rw [← hR, R.mem_unitGroup_iff]
