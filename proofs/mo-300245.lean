import OMAStatements.S_mo_300245

open OMA.S_mo_300245 FractionalIdeal
namespace OMA.MoAux

section Transport
variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]

noncomputable def se (e : R ≃+* S) :=
  IsFractionRing.semilinearEquivOfRingEquiv (FractionRing R) (FractionRing S) e

noncomputable def fe (e : R ≃+* S) : FractionRing R ≃+* FractionRing S :=
  IsFractionRing.ringEquivOfRingEquiv e

lemma fe_alg (e : R ≃+* S) (r : R) : fe e (algebraMap R (FractionRing R) r) =
    algebraMap S (FractionRing S) (e r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap e r

noncomputable def fmap (e : R ≃+* S) (I : FracIdeal R) : FracIdeal S := by
  letI := RingHomInvPair.of_ringEquiv e
  letI := RingHomInvPair.of_ringEquiv e.symm
  refine ⟨(I : Submodule R (FractionRing R)).map (se e).toLinearMap, ?_⟩
  obtain ⟨d, hd, h⟩ := I.isFractional
  refine ⟨e d, ?_, ?_⟩
  · simpa [mem_nonZeroDivisors_iff_ne_zero] using hd
  · rintro y ⟨x, hx, rfl⟩
    obtain ⟨r, hr⟩ := h x hx
    refine ⟨e r, ?_⟩
    change algebraMap S (FractionRing S) (e r) = e d • fe e x
    rw [Algebra.smul_def, ← fe_alg, ← fe_alg, ← map_mul, ← Algebra.smul_def, ← hr]

lemma fmap_mem (e : R ≃+* S) (I : FracIdeal R) (x : FractionRing S) :
    x ∈ fmap e I ↔ ∃ y ∈ I, fe e y = x := Iff.rfl

lemma fmap_image (e : R ≃+* S) (I : FracIdeal R) (x : FractionRing R) :
    fe e x ∈ fmap e I ↔ x ∈ I := by
  simp [fmap_mem]

lemma fmap_back (e : R ≃+* S) (I : FracIdeal R) : fmap e.symm (fmap e I) = I := by
  ext x
  have h : fe e.symm = (fe e).symm := IsFractionRing.ringEquivOfRingEquiv_symm e
  have hx : fe e.symm (fe e x) = x := by rw [h]; simp
  rw [← fmap_image e I x, ← fmap_image e.symm (fmap e I) (fe e x), hx]

lemma fmap_zero (e : R ≃+* S) : fmap e 0 = 0 := by
  ext x
  simp [fmap_mem, eq_comm]

lemma fmap_one (e : R ≃+* S) : fmap e 1 = 1 := by
  ext x
  simp only [fmap_mem, mem_one_iff]
  constructor
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨e r, (fe_alg e r).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, ⟨e.symm s, rfl⟩, by rw [fe_alg, e.apply_symm_apply]⟩

lemma fmap_le (e : R ≃+* S) {I J : FracIdeal R} : fmap e I ≤ fmap e J ↔ I ≤ J := by
  constructor
  · intro h x hx
    exact (fmap_image e J x).mp (h ((fmap_image e I x).mpr hx))
  · intro h x hx
    obtain ⟨y, hy, rfl⟩ := (fmap_mem e I x).mp hx
    exact (fmap_image e J y).mpr (h hy)

lemma fmap_mul_le (e : R ≃+* S) (I J : FracIdeal R) : fmap e I * fmap e J ≤ fmap e (I * J) := by
  change ((fmap e I * fmap e J : FracIdeal S) : Submodule S (FractionRing S)) ≤ _
  rw [coe_mul]
  apply Submodule.mul_le.mpr
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := (fmap_mem e I x).mp hx
  obtain ⟨b, hb, rfl⟩ := (fmap_mem e J y).mp hy
  exact (fmap_mem e (I * J) _).mpr ⟨a * b, mul_mem_mul ha hb, map_mul _ _ _⟩

lemma fmap_mul (e : R ≃+* S) (I J : FracIdeal R) : fmap e (I * J) = fmap e I * fmap e J := by
  apply le_antisymm _ (fmap_mul_le e I J)
  apply (fmap_le e.symm).mp
  rw [fmap_back]
  simpa only [fmap_back] using fmap_mul_le e.symm (fmap e I) (fmap e J)

lemma fmap_fg (e : R ≃+* S) (I : FracIdeal R) : ((fmap e I : FracIdeal S) : Submodule S (FractionRing S)).FG ↔
    (I : Submodule R (FractionRing R)).FG := by
  have aux : ∀ {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
      (e : A ≃+* B) (J : FracIdeal A), (J : Submodule A (FractionRing A)).FG →
      ((fmap e J : FracIdeal B) : Submodule B (FractionRing B)).FG := by
    intros
    apply Submodule.FG.map
    assumption
  exact ⟨fun h => by simpa only [fmap_back] using aux e.symm (fmap e I) h, aux e I⟩

lemma fmap_ne_zero (e : R ≃+* S) (I : FracIdeal R) : fmap e I ≠ 0 ↔ I ≠ 0 := by
  constructor
  · rintro h rfl
    exact h (fmap_zero e)
  · intro h he
    apply h
    rw [← fmap_back e I, he, fmap_zero]

lemma fmap_div (e : R ≃+* S) (I J : FracIdeal R) : fmap e (I / J) = fmap e I / fmap e J := by
  by_cases hJ : J = 0
  · simp [hJ, fmap_zero]
  ext x
  obtain ⟨x, rfl⟩ := (fe e).surjective x
  rw [fmap_image, mem_div_iff_of_ne_zero hJ, mem_div_iff_of_ne_zero ((fmap_ne_zero e J).mpr hJ)]
  constructor
  · intro h y hy
    obtain ⟨y, rfl⟩ := (fe e).surjective y
    rw [← map_mul, fmap_image]
    exact h y ((fmap_image e J y).mp hy)
  · intro h y hy
    have hh := h (fe e y) ((fmap_image e J y).mpr hy)
    rwa [← map_mul, fmap_image] at hh

lemma fmap_span (e : R ≃+* S) (x : FractionRing R) : fmap e (spanSingleton _ x) = spanSingleton _ (fe e x) := by
  ext y
  obtain ⟨y, rfl⟩ := (fe e).surjective y
  rw [fmap_image, mem_spanSingleton, mem_spanSingleton]
  simp only [Algebra.smul_def]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨e r, by rw [map_mul, fe_alg]⟩
  · rintro ⟨s, hs⟩
    refine ⟨e.symm s, (fe e).injective ?_⟩
    simpa only [map_mul, fe_alg, e.apply_symm_apply] using hs

lemma closure_image (e : R ≃+* S) (I : FracIdeal R) (x : FractionRing R) :
    fe e x ∈ tClosure S (fmap e I) ↔ x ∈ tClosure R I := by
  have eqv : ∀ J : FracIdeal R, fe e x ∈ (1 / (1 / fmap e J) : FracIdeal S) ↔
      x ∈ (1 / (1 / J) : FracIdeal R) := by
    intro J
    rw [← fmap_one e, ← fmap_div, ← fmap_div, fmap_image]
  constructor
  · rintro ⟨J, hn, hl, hf, hx⟩
    rw [← fmap_back e.symm J] at hn hl hf hx
    exact ⟨_, (fmap_ne_zero e _).mp hn, (fmap_le e).mp hl, (fmap_fg e _).mp hf, (eqv _).mp hx⟩
  · rintro ⟨J, hn, hl, hf, hx⟩
    exact ⟨_, (fmap_ne_zero e _).mpr hn, (fmap_le e).mpr hl, (fmap_fg e _).mpr hf, (eqv _).mpr hx⟩

lemma closure_eq (e : R ≃+* S) (I J : FracIdeal R) :
    tClosure S (fmap e I) = (fmap e J : Set (FractionRing S)) ↔
    tClosure R I = (J : Set (FractionRing R)) := by
  constructor
  · intro h
    ext x
    rw [← closure_image e I x, h]
    exact fmap_image e J x
  · intro h
    ext x
    obtain ⟨y, rfl⟩ := (fe e).surjective x
    rw [closure_image, h]
    exact (fmap_image e J y).symm

lemma ti_map (e : R ≃+* S) {I : FracIdeal R} (h : IsTInvertibleTIdeal R I) :
    IsTInvertibleTIdeal S (fmap e I) := by
  refine ⟨(fmap_ne_zero e I).mpr h.1, (closure_eq e I I).mpr h.2.1, ?_⟩
  rw [← fmap_one e, ← fmap_div, ← fmap_mul]
  exact (closure_eq e _ _).mpr h.2.2

noncomputable def tie (e : R ≃+* S) : TInvertibleTIdeal R ≃ TInvertibleTIdeal S where
  toFun I := ⟨fmap e I.val, ti_map e I.property⟩
  invFun I := ⟨fmap e.symm I.val, ti_map e.symm I.property⟩
  left_inv I := Subtype.ext (fmap_back e I.val)
  right_inv I := Subtype.ext (fmap_back e.symm I.val)

lemma trel (e : R ≃+* S) (I J : TInvertibleTIdeal R) : tClassRel R I J ↔ tClassRel S (tie e I) (tie e J) := by
  constructor
  · rintro ⟨u, h⟩
    refine ⟨Units.map (fe e).toMonoidHom u, ?_⟩
    change fmap e J.val = spanSingleton _ (fe e u) * fmap e I.val
    rw [h, fmap_mul, fmap_span]
  · rintro ⟨u, h⟩
    let w := Units.map (fe e).symm.toMonoidHom u
    refine ⟨w, le_antisymm ((fmap_le e).mp ?_) ((fmap_le e).mp ?_)⟩
    all_goals
      rw [fmap_mul, fmap_span]
      have hw : fe e (w : FractionRing R) = (u : FractionRing S) := (fe e).apply_symm_apply _
      rw [hw]
      first | exact le_of_eq h | exact le_of_eq h.symm

lemma isoClasses (e : R ≃+* S) : ∃ f : TClass R ≃ TClass S, ∀ a b c,
    tClassProduct R a b c ↔ tClassProduct S (f a) (f b) (f c) := by
  let f := Quot.congr (tie e) (trel e)
  have hf (I : TInvertibleTIdeal R) : f (tClassOf R I) = tClassOf S (tie e I) := rfl
  refine ⟨f, ?_⟩
  intro a b c
  constructor
  · rintro ⟨I,J,L, rfl,rfl,rfl, h⟩
    refine ⟨tie e I,tie e J,tie e L, rfl,rfl,rfl, ?_⟩
    change tClosure S (fmap e I.val * fmap e J.val) = (fmap e L.val : Set (FractionRing S))
    rw [← fmap_mul]
    exact (closure_eq e _ _).mpr h
  · rintro ⟨I,J,L, hI,hJ,hL, h⟩
    obtain ⟨I, rfl⟩ := (tie e).surjective I
    obtain ⟨J, rfl⟩ := (tie e).surjective J
    obtain ⟨L, rfl⟩ := (tie e).surjective L
    rw [← hf] at hI hJ hL
    refine ⟨I,J,L, f.injective hI,f.injective hJ,f.injective hL, ?_⟩
    change tClosure S (fmap e I.val * fmap e J.val) = (fmap e L.val : Set (FractionRing S)) at h
    rw [← fmap_mul] at h
    exact (closure_eq e _ _).mp h

end Transport

section Invertible
variable {R : Type} [CommRing R] [IsDomain R]

lemma inv_unique {I J : FracIdeal R} (h : I * J = 1) : 1 / I = J := by
  have hn : I ≠ 0 := by rintro rfl; simp at h
  have h₁ : J ≤ 1 / I := (le_div_iff_mul_le hn).mpr (by rw [mul_comm, h])
  have h₂ : (1 / I) * I ≤ 1 := by rw [mul_comm]; exact mul_one_div_le_one
  apply le_antisymm _ h₁
  calc
    1 / I = ((1 / I) * I) * J := by rw [mul_assoc, h, mul_one]
    _ ≤ 1 * J := by gcongr
    _ = J := one_mul _

lemma closure_of_inv {I J : FracIdeal R} (h : I * J = 1) : tClosure R I = (I : Set (FractionRing R)) := by
  have hn : I ≠ 0 := by rintro rfl; simp at h
  ext x
  constructor
  · rintro ⟨L, hL, hLI, _, hx⟩
    have hJL : J ≤ 1 / L := (le_div_iff_mul_le hL).mpr (by
      calc
        J * L ≤ J * I := by gcongr
        _ = 1 := by rw [mul_comm, h])
    have hJ : J ≠ 0 := by rintro rfl; simp at h
    have hL' : 1 / L ≠ 0 := by
      intro hh
      rw [hh] at hJL
      exact hJ (le_antisymm hJL (zero_le _))
    have he : J * I = 1 := (mul_comm J I).trans h
    rw [← inv_unique he]
    apply (mem_div_iff_of_ne_zero hJ).mpr
    intro y hy
    exact (mem_div_iff_of_ne_zero hL').mp hx y (hJL hy)
  · intro hx
    have aux : ∀ y : FractionRing R, y ∈ I → y ≠ 0 → y ∈ tClosure R I := by
      intro y hy hy0
      refine ⟨spanSingleton _ y, spanSingleton_ne_zero_iff.mpr hy0,
        spanSingleton_le_iff_mem.mpr hy, ?_, ?_⟩
      · rw [coe_spanSingleton]
        exact Submodule.fg_span_singleton y
      · rw [one_div_spanSingleton, one_div_spanSingleton, inv_inv]
        exact mem_spanSingleton_self _ _
    by_cases hx0 : x = 0
    · subst x
      obtain ⟨y, hy, hy0⟩ : ∃ y : FractionRing R, y ∈ I ∧ y ≠ 0 := by
        by_contra! hn'
        apply hn
        ext y
        simp only [mem_zero_iff]
        exact ⟨hn' y, fun hy => hy ▸ I.zero_mem⟩
      obtain ⟨L, hl, hli, hf, -⟩ := aux y hy hy0
      exact ⟨L, hl, hli, hf, zero_mem _⟩
    · exact aux x hx hx0

lemma t_of_inv {I J : FracIdeal R} (h : I * J = 1) : IsTInvertibleTIdeal R I := by
  refine ⟨?_, closure_of_inv h, ?_⟩
  · rintro rfl; simp at h
  · rw [inv_unique h, h]
    exact closure_of_inv (one_mul (1 : FracIdeal R))

lemma rel_refl (I : TInvertibleTIdeal R) : tClassRel R I I := by
  exact ⟨1, by simp⟩

lemma rel_symm {I J : TInvertibleTIdeal R} (h : tClassRel R I J) : tClassRel R J I := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a⁻¹, ?_⟩
  rw [ha, ← mul_assoc, spanSingleton_mul_spanSingleton]
  simp

lemma rel_trans {I J K : TInvertibleTIdeal R} (h : tClassRel R I J) (h' : tClassRel R J K) :
    tClassRel R I K := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  refine ⟨b * a, ?_⟩
  rw [hb, ha, ← mul_assoc, spanSingleton_mul_spanSingleton]
  rfl

lemma class_exact {I J : TInvertibleTIdeal R} (h : tClassOf R I = tClassOf R J) : tClassRel R I J := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact h
  | refl I => exact rel_refl I
  | symm _ _ _ ih => exact rel_symm ih
  | trans _ _ _ _ _ ih ih' => exact rel_trans ih ih'

end Invertible

open Polynomial
section ExplicitIdeal
variable {R : Type} [CommRing R] [IsDomain R]

abbrev K (R : Type) [CommRing R] := FractionRing (Polynomial R)
noncomputable abbrev pol (R : Type) [CommRing R] : Polynomial R →+* K R := algebraMap _ _
noncomputable abbrev ca (R : Type) [CommRing R] : R →+* K R := (pol R).comp C
noncomputable abbrev sp (x : K R) : FracIdeal (Polynomial R) := spanSingleton _ x
noncomputable def gen (x y z : K R) : FracIdeal (Polynomial R) := sp x ⊔ sp y ⊔ sp z

lemma gen_mem (x y z t : K R) : t ∈ gen x y z ↔ ∃ p q r : Polynomial R,
    pol R p * x + pol R q * y + pol R r * z = t := by
  change t ∈ (↑(gen x y z) : Submodule (Polynomial R) (K R)) ↔ _
  rw [gen, coe_sup, coe_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨s, hs, w, hw, rfl⟩
    obtain ⟨x', hx', y', hy', rfl⟩ := Submodule.mem_sup.mp hs
    obtain ⟨p, rfl⟩ := (mem_spanSingleton _).mp hx'
    obtain ⟨q, rfl⟩ := (mem_spanSingleton _).mp hy'
    obtain ⟨r, rfl⟩ := (mem_spanSingleton _).mp hw
    exact ⟨p, q, r, by simp [Algebra.smul_def]⟩
  · rintro ⟨p, q, r, rfl⟩
    refine ⟨_, Submodule.mem_sup.mpr ⟨_, ?_, _, ?_, rfl⟩, _, ?_, rfl⟩ <;>
      exact (mem_spanSingleton _).mpr ⟨_, Algebra.smul_def _ _⟩

lemma sp_sup_mul (I J L : FracIdeal (Polynomial R)) : (I ⊔ J) * L = I * L ⊔ J * L := by
  apply coeToSubmodule_injective
  simp only [coe_sup, FractionalIdeal.coe_mul, Submodule.sup_mul]

lemma sp_mul_sup (I J L : FracIdeal (Polynomial R)) : I * (J ⊔ L) = I * J ⊔ I * L := by
  simpa only [mul_comm] using sp_sup_mul J L I

lemma ca_ne {a : R} (ha : a ≠ 0) : ca R a ≠ 0 :=
  (map_ne_zero_iff (ca R) ((IsFractionRing.injective (Polynomial R) (K R)).comp C_injective)).mpr ha

noncomputable def v (a b : R) : K R := (ca R b / ca R a) * pol R X

lemma va {a b : R} (ha : a ≠ 0) : v a b * ca R a = pol R (C b * X) := by
  rw [v, mul_right_comm, div_mul_cancel₀ _ (ca_ne ha), map_mul]
  rfl

lemma unit_gen {a b : R} (ha : a ≠ 0) (hb : b^2 = a^3) :
    gen (1+v a b) (ca R a) (ca R b) * gen (1-v a b) (ca R a) (ca R b) = 1 := by
  let u := ca R b / ca R a
  let w := v a b
  change gen (1+w) (ca R a) (ca R b) * gen (1-w) (ca R a) (ca R b) = 1
  have hua : u * ca R a = ca R b := div_mul_cancel₀ _ (ca_ne ha)
  have hu2 : u^2 = ca R a := by
    change (ca R b / ca R a)^2 = ca R a
    rw [div_pow, ← map_pow (ca R), hb, map_pow (ca R)]
    field_simp [ca_ne ha]
  have hub : u * ca R b = ca R (a^2) := by
    rw [← hua, ← mul_assoc, ← pow_two, hu2, map_pow, pow_two]
  have hv2 : w^2 = pol R (C a * X^2) := by
    change (u * pol R X)^2 = _
    simp [mul_pow, hu2]
  have hvb : w * ca R b = pol R (C (a^2) * X) := by
    rw [map_mul]
    change (u * pol R X) * ca R b = ca R (a^2) * pol R X
    rw [mul_right_comm, hub]
  apply le_antisymm
  · simp only [gen, sp_sup_mul, sp_mul_sup, sup_le_iff, spanSingleton_mul_spanSingleton, spanSingleton_le_iff_mem]
    have h₁ : (1 + w) * (1 - w) = pol R (1 - C a * X^2) := by
      rw [map_sub, map_one, ← hv2]
      ring
    have h₂ : (1 + w) * ca R a = pol R (C a + C b * X) := by
      rw [add_mul, one_mul, va ha, map_add]; rfl
    have h₃ : (1 + w) * ca R b = pol R (C b + C (a^2) * X) := by
      rw [add_mul, one_mul, hvb, map_add]; rfl
    have h₄ : ca R a * (1 - w) = pol R (C a - C b * X) := by
      rw [mul_comm, sub_mul, one_mul, va ha, map_sub]; rfl
    have h₅ : ca R b * (1 - w) = pol R (C b - C (a^2) * X) := by
      rw [mul_comm, sub_mul, one_mul, hvb, map_sub]; rfl
    simp only [h₁, h₂, h₃, h₄, h₅, mem_one_iff]
    and_intros <;> first | exact ⟨_, rfl⟩ | exact ⟨_, map_mul (pol R) _ _⟩
  · apply one_le.mpr
    have hf : 1+w ∈ gen (1+w) (ca R a) (ca R b) := (gen_mem ..).mpr ⟨1, 0, 0, by simp⟩
    have hg : 1-w ∈ gen (1-w) (ca R a) (ca R b) := (gen_mem ..).mpr ⟨1, 0, 0, by simp⟩
    have ha₁ : ca R a ∈ gen (1+w) (ca R a) (ca R b) := (gen_mem ..).mpr ⟨0, 1, 0, by simp⟩
    have ha₂ : ca R a ∈ gen (1-w) (ca R a) (ca R b) := (gen_mem ..).mpr ⟨0, 1, 0, by simp⟩
    let L := gen (1+w) (ca R a) (ca R b) * gen (1-w) (ca R a) (ca R b)
    have h₁ := (L : Submodule (Polynomial R) (K R)).smul_mem
      (1 + C a * X^2) (mul_mem_mul hf hg)
    have h₂ := (L : Submodule (Polynomial R) (K R)).smul_mem
      (X^4) (mul_mem_mul ha₁ ha₂)
    have hs := (L : Submodule (Polynomial R) (K R)).add_mem h₁ h₂
    rw [Algebra.smul_def, Algebra.smul_def, map_add, map_one, ← hv2, map_pow] at hs
    have hh : (1 + w^2) * ((1+w)*(1-w)) + (pol R X)^4 * (ca R a * ca R a) = 1 := by
      have he : w^2 = ca R a * (pol R X)^2 := by rw [hv2, map_mul, map_pow]; rfl
      linear_combination -(w^2 + ca R a * (pol R X)^2) * he
    rwa [hh] at hs

lemma hF {a b : R} (ha : a ≠ 0) : pol R (C a + C b * X) = ca R a * (1 + v a b) := by
  rw [mul_add, mul_one, mul_comm (ca R a) (v a b), va ha, map_add]
  rfl

lemma scaled {a b : R} (ha : a ≠ 0) {x : K R} {p q r : Polynomial R}
    (hx : pol R p * (1+v a b) + pol R q * ca R a + pol R r * ca R b = x) :
    pol R ((C a + C b * X) * p + C (a*a) * q + C (a*b) * r) = ca R a * x := by
  rw [← hx]
  calc
    _ = pol R (C a + C b * X) * pol R p + ca R (a*a) * pol R q + ca R (a*b) * pol R r := by
      simp only [map_add, map_mul (pol R)]
      rfl
    _ = _ := by rw [hF ha, map_mul (ca R), map_mul (ca R)]; ring

lemma one_not_gen {a b : R} (ha : a ≠ 0) (hb : b^2 = a^3) (hn : ¬ ∃ r : R, a*r=b) :
    ¬ (1 : K R) ∈ gen (1+v a b) (ca R a) (ca R b) := by
  intro h
  obtain ⟨p,q,r,he⟩ := (gen_mem ..).mp h
  have H := scaled ha he
  rw [mul_one] at H
  have H' := IsFractionRing.injective (Polynomial R) (K R) H
  change (C a + C b * X) * p + C (a*a) * q + C (a*b) * r = C a at H'
  have h0 := congrArg (fun p : Polynomial R => p.coeff 0) H'
  have h1 := congrArg (fun p : Polynomial R => p.coeff 1) H'
  simp only [coeff_add, add_mul, mul_assoc, coeff_C_mul, coeff_X_mul_zero, coeff_C_zero, mul_zero, add_zero] at h0
  simp only [coeff_add, add_mul, mul_assoc, coeff_C_mul, coeff_C, Nat.one_ne_zero, if_false] at h1
  rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_X_mul] at h1
  have hzero : p.coeff 0 + a*q.coeff 0 + b*r.coeff 0 = 1 := by
    apply mul_left_cancel₀ ha
    linear_combination h0
  apply hn
  refine ⟨b*q.coeff 0 + a*a*r.coeff 0 - p.coeff 1 - a*q.coeff 1 - b*r.coeff 1, ?_⟩
  linear_combination b*hzero - h1 - r.coeff 0 * hb

lemma no_ext {a : R} (ha : a ≠ 0) {P : FracIdeal (Polynomial R)}
    (hbound : ∀ x ∈ P, ∃ p : Polynomial R, pol R p = ca R a * x)
    (haP : ca R a ∈ P) {f : K R} (hf : f ∈ P)
    {F : Polynomial R} (hF : pol R F = ca R a * f) (hF0 : F.coeff 0 = a)
    (hn : ¬ (1 : K R) ∈ P) (I : Ideal R) (s : K R) :
    P ≠ sp s * (Ideal.map C I : FracIdeal (Polynomial R)) := by
  intro hP
  have hmem : ∀ x : K R, x ∈ P ↔ ∃ q ∈ Ideal.map C I, x = s * pol R q := by
    intro x
    rw [hP, mem_singleton_mul]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨q, hq, rfl⟩ := (mem_coeIdeal _).mp hy
      exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, (mem_coeIdeal _).mpr ⟨q, hq, rfl⟩, rfl⟩
  obtain ⟨q, hq, hqs⟩ := (hmem _).mp haP
  have hac : ca R a ≠ 0 := ca_ne ha
  have hq0 : q ≠ 0 := by rintro rfl; simp at hqs; exact ha hqs
  obtain ⟨n, hi, hi0⟩ : ∃ n : ℕ, q.coeff n ∈ I ∧ q.coeff n ≠ 0 := by
    refine ⟨q.natDegree, Ideal.mem_map_C_iff.mp hq _, ?_⟩
    exact mt leadingCoeff_eq_zero.mp hq0
  obtain ⟨r, hr⟩ := hbound (s * ca R (q.coeff n)) ((hmem _).mpr
    ⟨C (q.coeff n), Ideal.mem_map_of_mem C hi, rfl⟩)
  have he : r * q = C (a*a*q.coeff n) := by
    apply IsFractionRing.injective (Polynomial R) (K R)
    change pol R (r * q) = ca R (a*a*q.coeff n)
    rw [map_mul, hr, map_mul, map_mul, hqs]
    ring
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at he
    exact he.elim ha hi0
  have hqn : q.natDegree = 0 := by
    have hd := congrArg natDegree he
    rw [natDegree_mul hr0 hq0, natDegree_C] at hd
    omega
  have qc : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hqn
  obtain ⟨p, hp, hps⟩ := (hmem _).mp hf
  have hh : q * F = C (a*a) * p := by
    apply IsFractionRing.injective (Polynomial R) (K R)
    change pol R (q * F) = pol R (C (a*a) * p)
    rw [map_mul, map_mul, hF, hps]
    change pol R q * (ca R a * (s * pol R p)) = ca R (a*a) * pol R p
    rw [map_mul (ca R)]
    linear_combination -(ca R a * pol R p) * hqs
  have hcoeff : q.coeff 0 * a = (a*a) * p.coeff 0 := by
    have hc := congrArg (constantCoeff : Polynomial R →+* R) hh
    rw [map_mul, map_mul] at hc
    change q.coeff 0 * F.coeff 0 = (C (a*a)).coeff 0 * p.coeff 0 at hc
    simpa only [coeff_C_zero, hF0] using hc
  have hqp : q.coeff 0 = a * p.coeff 0 := by
    apply mul_left_cancel₀ ha
    linear_combination hcoeff
  apply hn
  apply (hmem _).mpr
  refine ⟨C (p.coeff 0), Ideal.mem_map_of_mem C (Ideal.mem_map_C_iff.mp hp 0), ?_⟩
  apply mul_left_cancel₀ hac
  change ca R a * 1 = ca R a * (s * ca R (p.coeff 0))
  rw [mul_one, mul_left_comm (ca R a) s, ← map_mul (ca R), ← hqp]
  exact hqs.trans (congrArg (fun t : Polynomial R => s * pol R t) qc)

lemma not_in_range {a b : R} (ha : a ≠ 0) (hb : b^2 = a^3) (hn : ¬ ∃ r : R, a*r=b) :
    ∃ c : TClass (Polynomial R), ¬ inExtensionRange R c := by
  let P := gen (1+v a b) (ca R a) (ca R b)
  let J : TInvertibleTIdeal (Polynomial R) := ⟨P, t_of_inv (unit_gen ha hb)⟩
  refine ⟨tClassOf _ J, ?_⟩
  rintro ⟨I,L,_,hL,h⟩
  obtain ⟨s, hs⟩ := class_exact h
  change P = sp (s : K R) * L.val at hs
  rw [hL] at hs
  apply no_ext ha _ _ _ (hF (b := b) ha) _ (one_not_gen ha hb hn) I _ hs
  · intro x hx
    obtain ⟨p,q,r,he⟩ := (gen_mem ..).mp hx
    exact ⟨_, scaled ha he⟩
  · exact (gen_mem ..).mpr ⟨0,1,0,by simp⟩
  · exact (gen_mem ..).mpr ⟨1,0,0,by simp⟩
  · simp [coeff_add, coeff_X_zero]

end ExplicitIdeal

abbrev Cusp : Subring (Polynomial ℚ) where
  carrier := {p | p.coeff 1 = 0}
  zero_mem' := by change (0 : Polynomial ℚ).coeff 1 = 0; simp
  one_mem' := by change (1 : Polynomial ℚ).coeff 1 = 0; simp [coeff_one]
  add_mem' := by
    intro a b ha hb
    change a.coeff 1 = 0 at ha
    change b.coeff 1 = 0 at hb
    simp [coeff_add, ha, hb]
  neg_mem' := by
    intro a ha
    change a.coeff 1 = 0 at ha
    simp [coeff_neg, ha]
  mul_mem' := by
    intro a b ha hb
    change a.coeff 1 = 0 at ha
    change b.coeff 1 = 0 at hb
    simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ, ha, hb]

abbrev D := MvPolynomial ℕ ↥Cusp

noncomputable def self : D ≃+* Polynomial D := by
  let e : ℕ ≃ Option ℕ := {
    toFun := fun n => Nat.casesOn n none some
    invFun := fun o => o.elim 0 Nat.succ
    left_inv := by intro n; cases n <;> rfl
    right_inv := by intro o; cases o <;> rfl }
  exact ((MvPolynomial.renameEquiv ↥Cusp e).trans (MvPolynomial.optionEquivLeft ↥Cusp ℕ)).toRingEquiv

noncomputable def aa : D := MvPolynomial.C ⟨X ^ 2, by change ((X : Polynomial ℚ) ^ 2).coeff 1 = 0; simp [coeff_X_pow]⟩
noncomputable def bb : D := MvPolynomial.C ⟨X ^ 3, by change ((X : Polynomial ℚ) ^ 3).coeff 1 = 0; simp [coeff_X_pow]⟩

lemma aa_ne : aa ≠ 0 := by
  intro h
  have he := congrArg ((Cusp.subtype).comp (MvPolynomial.eval (fun _ : ℕ => (0 : ↥Cusp)))) h
  have hx : (X : Polynomial ℚ)^2 = 0 := by simpa [aa] using he
  exact (pow_ne_zero _ Polynomial.X_ne_zero) hx

lemma bb_sq : bb ^ 2 = aa ^ 3 := by
  unfold aa bb
  rw [← map_pow, ← map_pow]
  congr 1
  apply Subtype.ext
  change ((X : Polynomial ℚ)^3)^2 = (X^2)^3
  ring

lemma no_root : ¬ ∃ r : D, aa * r = bb := by
  rintro ⟨r, hr⟩
  let ev := MvPolynomial.eval (fun _ : ℕ => (0 : ↥Cusp))
  have he := congrArg (Cusp.subtype.comp ev) hr
  have hx : (X : Polynomial ℚ)^2 * (ev r : Polynomial ℚ) = X^3 := by
    simpa [ev, aa, bb] using he
  have hx' : (ev r : Polynomial ℚ) = X := by
    apply mul_left_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero)
    rw [hx]
    ring
  have hc := (ev r).property
  change (ev r : Polynomial ℚ).coeff 1 = 0 at hc
  rw [hx', coeff_X_one] at hc
  exact one_ne_zero hc

lemma nn : ¬ IsIntegrallyClosed D := by
  intro h
  let m := algebraMap D (FractionRing D)
  let u := m bb / m aa
  have ha : m aa ≠ 0 := (map_ne_zero_iff m (IsFractionRing.injective D (FractionRing D))).mpr aa_ne
  have hs : u ^ 2 = m aa := by
    change (m bb / m aa)^2 = m aa
    rw [div_pow, ← map_pow, bb_sq, map_pow]
    field_simp
  have hi : IsIntegral D u := by
    refine ⟨X ^ 2 - C aa, ?_, ?_⟩
    · exact monic_X_pow_sub_C aa (by decide)
    · simp [hs, m]
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff (FractionRing D)).mp h hi
  apply no_root
  refine ⟨r, (IsFractionRing.injective D (FractionRing D)) ?_⟩
  change m (aa * r) = m bb
  rw [map_mul, hr]
  dsimp [u]
  field_simp

end OMA.MoAux

theorem OMA.solution : type_of% @OMA.S_mo_300245.main := by
  open OMA.MoAux in
  exact ⟨D, inferInstance, inferInstance, nn, isoClasses self, not_in_range aa_ne bb_sq no_root⟩
