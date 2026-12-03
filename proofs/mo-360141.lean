import OMAStatements.S_mo_360141

namespace OMA.Mo360141
open Polynomial

noncomputable abbrev fracPol (R : Type*) [CommRing R] : Polynomial R →+* Polynomial (FractionRing R) :=
  Polynomial.mapRingHom (algebraMap R (FractionRing R))

lemma singleton_le {R : Type*} [CommRing R] {x : R} {I : Ideal R} (h : x ∈ I) :
    Ideal.span {x} ≤ I := by
  rw [Ideal.span_le]
  simpa using h

lemma fracPol_inj (R : Type*) [CommRing R] [IsDomain R] : Function.Injective (fracPol R) := by
  intro p q h
  ext n
  apply IsFractionRing.injective R (FractionRing R)
  simpa using congrArg (fun k : Polynomial (FractionRing R) => k.coeff n) h

lemma denominator {R : Type*} [CommRing R] [IsDomain R]
    (P : Ideal (Polynomial R)) (g : Polynomial R) (hg : fracPol R g ∈ P.map (fracPol R)) :
    ∃ a : R, a ≠ 0 ∧ C a * g ∈ P := by
  let M := (nonZeroDivisors R).map (C : R →+* Polynomial R)
  letI := Polynomial.algebra R (FractionRing R)
  haveI : IsLocalization M (Polynomial (FractionRing R)) :=
    Polynomial.isLocalization (nonZeroDivisors R) (FractionRing R)
  change algebraMap (Polynomial R) (Polynomial (FractionRing R)) g ∈
    P.map (algebraMap (Polynomial R) (Polynomial (FractionRing R))) at hg
  obtain ⟨⟨p, s⟩, hp⟩ := (IsLocalization.mem_map_algebraMap_iff M _).mp hg
  obtain ⟨a, ha, he⟩ := s.property
  change fracPol R g * fracPol R (s : Polynomial R) = fracPol R (p : Polynomial R) at hp
  have hh := fracPol_inj R (by simpa only [map_mul] using hp :
    fracPol R (g * (s : Polynomial R)) = fracPol R (p : Polynomial R))
  exact ⟨a, nonZeroDivisors.ne_zero ha, by rw [he, mul_comm, hh]; exact p.property⟩

lemma content_test {R : Type*} [CommRing R] (J : Ideal R) (f : Polynomial R) :
    f ∈ J.map C ↔ f.contentIdeal ≤ J := by
  rw [Ideal.mem_map_C_iff, Polynomial.contentIdeal_def, Ideal.span_le]
  constructor
  · intro h a ha
    obtain ⟨n, hn, rfl⟩ := Polynomial.mem_coeffs_iff.mp ha
    exact h n
  · intro h n
    by_cases hn : f.coeff n = 0
    · rw [hn]; exact J.zero_mem
    · exact h (Polynomial.mem_coeffs_iff.mpr ⟨n, Polynomial.mem_support_iff.mpr hn, rfl⟩)

lemma annihilated {R : Type*} [CommRing R] (f h : Polynomial R) (n : ℕ)
    (hh : f * h = 0) : ∃ k : ℕ, C (f.coeff n ^ k) * h = 0 := by
  let b := f.coeff n
  let A := Localization.Away b
  letI := Polynomial.algebra R A
  let M := (Submonoid.powers b).map (C : R →+* Polynomial R)
  haveI : IsLocalization M (Polynomial A) := Polynomial.isLocalization (Submonoid.powers b) A
  let ρ := algebraMap (Polynomial R) (Polynomial A)
  have hunit : IsUnit ((ρ f).coeff n) := by
    change IsUnit ((f.map (algebraMap R A)).coeff n)
    rw [coeff_map]
    exact IsLocalization.Away.algebraMap_isUnit b
  have hreg : ρ f ∈ nonZeroDivisors (Polynomial A) :=
    Polynomial.mem_nonzeroDivisors_of_coeff_mem n hunit.mem_nonZeroDivisors
  have hz : ρ f * ρ h = 0 := by simpa only [map_mul, map_zero] using congrArg ρ hh
  have hz' : ρ h = 0 := (mem_nonZeroDivisors_iff.mp hreg).1 _ hz
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff M (Polynomial A) h).mp hz'
  obtain ⟨a, ⟨k, hk⟩, ha⟩ := s.property
  change f.coeff n ^ k = a at hk
  exact ⟨k, by rw [hk, ha]; exact hs⟩

lemma cancel_coeff {R : Type*} [CommRing R] [IsDomain R] (f g : Polynomial R)
    (a : R) (ha : a ≠ 0) (n : ℕ) (hd : f ∣ C a * g) :
    ∃ k : ℕ, f ∣ C (f.coeff n ^ k) * g := by
  obtain ⟨h, hh⟩ := hd
  let J : Ideal R := Ideal.span {a}
  let ρ := Polynomial.mapRingHom (Ideal.Quotient.mk J)
  have ha0 : Ideal.Quotient.mk J a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a)
  have hh0 : ρ f * ρ h = 0 := by
    have he := congrArg ρ hh.symm
    simpa [ρ, ha0] using he
  obtain ⟨k, hk⟩ := annihilated (ρ f) (ρ h) n hh0
  have hker : ρ (C (f.coeff n ^ k) * h) = 0 := by simpa [ρ] using hk
  have hdiv : C a ∣ C (f.coeff n ^ k) * h := by
    apply Ideal.mem_span_singleton.mp
    rw [← Set.image_singleton, ← Ideal.map_span, Ideal.mem_map_C_iff]
    intro i
    apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
    have he := congrArg (fun z : Polynomial (R ⧸ J) => z.coeff i) hker
    change ((C (f.coeff n ^ k) * h).map (Ideal.Quotient.mk J)).coeff i = (0 : Polynomial (R ⧸ J)).coeff i at he
    simpa only [coeff_map, coeff_zero] using he
  obtain ⟨q, hq⟩ := hdiv
  refine ⟨k, q, mul_left_cancel₀ (show C a ≠ 0 by simpa using ha) ?_⟩
  calc
    C a * (C (f.coeff n ^ k) * g) = C (f.coeff n ^ k) * (C a * g) := by ring
    _ = f * (C (f.coeff n ^ k) * h) := by rw [hh]; ring
    _ = C a * (f * q) := by rw [hq]; ring

lemma radical_eq {R : Type*} [CommRing R] [IsDomain R] (f : Polynomial R) :
    (Ideal.span {f}).radical =
      (((Ideal.span {fracPol R f}).comap (fracPol R)) ⊓ f.contentIdeal.map C).radical := by
  let I : Ideal (Polynomial R) := Ideal.span {f}
  let F : Ideal (Polynomial (FractionRing R)) := Ideal.span {fracPol R f}
  let Q := F.comap (fracPol R)
  let B := f.contentIdeal.map C
  change I.radical = (Q ⊓ B).radical
  have hm : I.map (fracPol R) = F := by simp [I, F, Ideal.map_span]
  apply le_antisymm
  · apply Ideal.radical_mono
    apply singleton_le
    exact ⟨Ideal.mem_span_singleton_self _, (content_test _ _).mpr le_rfl⟩
  · conv_rhs => rw [Ideal.radical_eq_sInf]
    apply le_sInf
    intro p hp
    have hp' : I ≤ p ∧ p.IsPrime := hp
    apply hp'.2.radical_le_iff.mpr
    intro g hg
    have hg' : fracPol R g ∈ I.map (fracPol R) := by rw [hm]; exact hg.1
    obtain ⟨a, ha, hd⟩ := denominator I g hg'
    by_cases hB : B ≤ p
    · exact hB hg.2
    · have hex : ∃ n, C (f.coeff n) ∉ p := by
        by_contra! hn
        apply hB
        apply Ideal.map_le_iff_le_comap.mpr
        exact (content_test (p.comap C) f).mp (Ideal.mem_map_C_iff.mpr hn)
      obtain ⟨n, hn⟩ := hex
      obtain ⟨k, hk⟩ := cancel_coeff f g a ha n (Ideal.mem_span_singleton.mp hd)
      have hmem : (C (f.coeff n)) ^ k * g ∈ p := by
        rw [← map_pow]
        exact hp'.1 (Ideal.mem_span_singleton.mpr hk)
      exact (hp'.2.mem_or_mem hmem).resolve_left fun h => hn (hp'.2.isRadical ⟨k, h⟩)

lemma int_example :
    let f : Polynomial ℤ := X
    let I : Ideal (Polynomial ℤ) := Ideal.span {f}
    let P : Ideal (Polynomial ℤ) := I ⊓ Ideal.span {C 2, f - 1}
    ¬ P.IsPrime ∧ P.comap C = ⊥ ∧ P.map (fracPol ℤ) = Ideal.span {fracPol ℤ f} ∧
      ∀ J : Ideal ℤ, I.radical ≠ (P ⊓ J.map C).radical := by
  intro f I P
  let H : Ideal (Polynomial ℤ) := Ideal.span {C 2, f - 1}
  let e := eval₂RingHom (Int.castRingHom (ZMod 2)) 1
  have hH : H ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · change eval₂ (Int.castRingHom (ZMod 2)) 1 (C 2) = 0
      rw [eval₂_C]
      decide
    · change eval₂ (Int.castRingHom (ZMod 2)) 1 (f - 1) = 0
      simp [f]
  have hker := RingHom.ker_isPrime e
  have hf : f ∉ P.radical := by
    intro h
    have hm := Ideal.radical_mono (show P ≤ RingHom.ker e from inf_le_right.trans hH) h
    rw [hker.radical] at hm
    have : (1 : ZMod 2) = 0 := by simpa [e, f, RingHom.mem_ker] using hm
    exact one_ne_zero this
  have hz (g : Polynomial ℤ) (hg : g ∈ I) : g.coeff 0 = 0 := by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
    simp [f, mul_coeff_zero]
  have h2 : C (2 : ℤ) * f ∈ P := by
    constructor
    · exact I.mul_mem_left _ (Ideal.mem_span_singleton_self f)
    · rw [mul_comm]
      exact H.mul_mem_left _ (Ideal.subset_span (by simp))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp
    rcases hp.mem_or_mem h2 with hc | hc
    · have hh := hz _ hc.1
      norm_num at hh
    · exact hf (Ideal.le_radical hc)
  · apply le_antisymm _ bot_le
    intro x hx
    have hh := hz (C x) hx.1
    simpa using hh
  · apply le_antisymm
    · calc
        P.map (fracPol ℤ) ≤ I.map (fracPol ℤ) := Ideal.map_mono inf_le_left
        _ = Ideal.span {fracPol ℤ f} := by simp [I, Ideal.map_span]
    · have hu : IsUnit (fracPol ℤ (C 2)) := by
        change IsUnit (map (algebraMap ℤ (FractionRing ℤ)) (C 2))
        rw [map_C]
        exact (isUnit_iff_ne_zero.mpr (by norm_num)).map C
      rw [← Ideal.span_singleton_mul_left_unit hu]
      exact singleton_le (by rw [← map_mul]; exact Ideal.mem_map_of_mem _ h2)
  · intro J h
    apply hf
    apply Ideal.radical_mono (show P ⊓ J.map C ≤ P from inf_le_left)
    rw [← h]
    exact Ideal.le_radical (Ideal.mem_span_singleton_self f)

def Cusp : Subring (Polynomial ℚ) where
  carrier := {p | p.coeff 1 = 0}
  zero_mem' := by simp
  one_mem' := by change (1 : Polynomial ℚ).coeff 1 = 0; simp [coeff_one]
  add_mem' {p q} hp hq := by
    change p.coeff 1 = 0 at hp
    change q.coeff 1 = 0 at hq
    simp [hp, hq]
  mul_mem' {p q} hp hq := by
    change p.coeff 1 = 0 at hp
    change q.coeff 1 = 0 at hq
    simp [mul_coeff_one, hp, hq]
  neg_mem' {p} hp := by
    change p.coeff 1 = 0 at hp
    simp [hp]

lemma eval_linear {K : Type*} [Field K] (a b : K) (ha : a ≠ 0) :
    RingHom.ker (evalRingHom (b / a)) = Ideal.span {C a * X - C b} := by
  have hmul : a * (b / a) = b := by field_simp
  have h : C a * X - C b = C a * (X - C (b / a)) := by
    rw [mul_sub, ← map_mul, hmul]
  rw [h, Ideal.span_singleton_mul_left_unit ((isUnit_iff_ne_zero.mpr ha).map C)]
  ext q
  exact Polynomial.dvd_iff_isRoot.symm.trans Ideal.mem_span_singleton.symm

lemma cusp_example :
    ∃ (R : CommRingCat.{0}) (P : Ideal (Polynomial R)) (f : Polynomial R),
      IsDomain R ∧ P.IsPrime ∧ P.comap C = ⊥ ∧
      P.map (fracPol R) = Ideal.span {fracPol R f} ∧
      ∀ J : Ideal R, Ideal.span {f} ≠ P ⊓ J.map C := by
  let R := Cusp
  let a : R := ⟨X ^ 2, by change (X ^ 2 : Polynomial ℚ).coeff 1 = 0; simp [coeff_X_pow]⟩
  let b : R := ⟨X ^ 3, by change (X ^ 3 : Polynomial ℚ).coeff 1 = 0; simp [coeff_X_pow]⟩
  let f : Polynomial R := C a * X - C b
  let g : Polynomial R := C b * X - C (a * a)
  let i := algebraMap R (FractionRing R)
  have hi := IsFractionRing.injective R (FractionRing R)
  have ha : i a ≠ 0 := by
    intro hz
    have hh := congrArg (fun x : R => (x : Polynomial ℚ)) (hi (hz.trans i.map_zero.symm))
    exact pow_ne_zero 2 X_ne_zero hh
  let e := evalRingHom (i b / i a)
  let F := RingHom.ker e
  let P := F.comap (fracPol R)
  have heq : F = Ideal.span {fracPol R f} := by
    simpa [e, F, f] using eval_linear (i a) (i b) ha
  refine ⟨CommRingCat.of R, P, f, inferInstance, (RingHom.ker_isPrime e).comap _, ?_, ?_, ?_⟩
  · apply le_antisymm _ bot_le
    intro x hx
    change e (fracPol R (C x)) = 0 at hx
    apply Ideal.mem_bot.mpr
    apply hi
    simpa [e] using hx
  · apply le_antisymm
    · rw [← heq]
      exact Ideal.map_comap_le
    · exact singleton_le (Ideal.mem_map_of_mem _ (show f ∈ P by
        change fracPol R f ∈ F
        rw [heq]; exact Ideal.mem_span_singleton_self _))
  · intro J hj
    have hf : f ∈ J.map C := (hj ▸ Ideal.mem_span_singleton_self f : f ∈ P ⊓ J.map C).2
    have haj : a ∈ J := by simpa [f, coeff_sub, coeff_C_mul, coeff_X, coeff_C] using (Ideal.mem_map_C_iff.mp hf 1)
    have hbj : b ∈ J := by
      have hn : -b ∈ J := by simpa [f, coeff_sub, coeff_C_mul, coeff_X, coeff_C] using (Ideal.mem_map_C_iff.mp hf 0)
      simpa using J.neg_mem hn
    have hgJ : g ∈ J.map C := (J.map C).sub_mem
      ((J.map C).mul_mem_right _ (Ideal.mem_map_of_mem _ hbj))
      (Ideal.mem_map_of_mem _ (J.mul_mem_left _ haj))
    have hab : b * b = a * a * a := by
      apply Subtype.ext
      change (X : Polynomial ℚ)^3 * X^3 = X^2 * X^2 * X^2
      ring
    have hib : i b * i b = i a * i a * i a := by simpa only [map_mul] using congrArg i hab
    have ev : i b * (i b / i a) = i a * i a := by rw [← mul_div_assoc, div_eq_iff ha]; exact hib
    have hgP : g ∈ P := by
      change e (fracPol R g) = 0
      simp [g, e]
      exact sub_eq_zero.mpr ev
    have hg : g ∈ Ideal.span {f} := hj.symm ▸ (show g ∈ P ⊓ J.map C from ⟨hgP, hgJ⟩)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hg
    have hc : a * a = b * q.coeff 0 := by
      have hh := congrArg (fun p : Polynomial R => p.coeff 0) hq
      simpa [g, f, coeff_sub, coeff_C_mul, coeff_X, mul_coeff_zero, neg_mul] using hh
    have hh := congrArg (fun x : R => (x : Polynomial ℚ)) hc
    change (X : Polynomial ℚ)^2 * X^2 = X^3 * (q.coeff 0 : Polynomial ℚ) at hh
    have hx : (X : Polynomial ℚ) = (q.coeff 0 : Polynomial ℚ) := by
      apply mul_left_cancel₀ (pow_ne_zero 3 (X_ne_zero (R := ℚ)))
      calc (X : Polynomial ℚ)^3 * X = X^2 * X^2 := by ring
           _ = X^3 * (q.coeff 0 : Polynomial ℚ) := hh
    have hz : ((q.coeff 0 : R) : Polynomial ℚ).coeff 1 = 0 := (q.coeff 0).property
    rw [← hx] at hz
    simpa using hz

end OMA.Mo360141

open OMA.Mo360141 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_360141.main := by
  refine ⟨?_, int_example, cusp_example⟩
  intro R _ _ P f i F Q I B hP hF
  have hQ : Q = F.comap i := by ext g; exact Ideal.Quotient.eq_zero_iff_mem
  have hPQ : P ≤ Q := by rw [hQ, ← hF]; exact Ideal.le_comap_map
  have hIQ : I ≤ Q := by
    rw [hQ]
    apply singleton_le
    change i f ∈ F
    exact Ideal.mem_span_singleton_self _
  have hfB : f ∈ B := (content_test _ _).mpr le_rfl
  have hrad : I.radical = (Q ⊓ B).radical := by rw [hQ]; exact radical_eq f
  have iffRad : I.radical = (P ⊓ B).radical ↔ f ∈ P.radical := by
    constructor
    · intro e
      have h : f ∈ I.radical := Ideal.le_radical (Ideal.mem_span_singleton_self f)
      rw [e, Ideal.radical_inf] at h
      exact h.1
    · intro h
      apply le_antisymm
      · rw [Ideal.radical_inf]
        exact le_inf (Ideal.radical_le_radical_iff.mpr (singleton_le h))
          (Ideal.radical_mono (singleton_le hfB))
      · rw [hrad]
        exact Ideal.radical_mono (inf_le_inf_right B hPQ)
  refine ⟨hQ, hPQ, hIQ, ?_, hrad, ?_, iffRad, ?_⟩
  · intro hprime
    apply le_antisymm _ hPQ
    rw [hQ, ← hF]
    intro g hg
    obtain ⟨a, ha, hm⟩ := denominator P g hg
    apply (hprime.mem_or_mem hm).resolve_left
    intro h
    change a ∈ P.comap C at h
    rw [hP, Ideal.mem_bot] at h
    exact ha h
  · constructor
    · rintro ⟨J, e⟩
      apply iffRad.mpr
      have h : f ∈ I.radical := Ideal.le_radical (Ideal.mem_span_singleton_self f)
      rw [e, Ideal.radical_inf] at h
      exact h.1
    · exact fun h => ⟨f.contentIdeal, h⟩
  · constructor
    · rintro ⟨J, e⟩
      have h : f ∈ P ⊓ J.map C := e ▸ Ideal.mem_span_singleton_self f
      apply le_antisymm
      · exact singleton_le (show f ∈ P ⊓ B from ⟨h.1, hfB⟩)
      · change P ⊓ B ≤ I
        rw [e]
        exact inf_le_inf_left P (Ideal.map_mono ((content_test J f).mp h.2))
    · exact fun h => ⟨f.contentIdeal, h⟩