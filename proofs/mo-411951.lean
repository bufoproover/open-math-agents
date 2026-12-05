import OMAStatements.S_mo_411951
import Mathlib

open Polynomial

namespace OMA.MO411951

abbrev B := Polynomial ℚ

def ev : B →+* ℚ := Polynomial.evalRingHom 0

noncomputable def A : Subring B := (Int.castRingHom ℚ).range.comap ev

noncomputable abbrev inc : A →+* B := A.subtype

noncomputable def intEquiv : ℤ ≃+* (Int.castRingHom ℚ).range :=
  RingEquiv.ofBijective (Int.castRingHom ℚ).rangeRestrict
    ⟨fun _ _ h => Int.cast_injective (congrArg Subtype.val h), by
      rintro ⟨r, n, rfl⟩
      exact ⟨n, rfl⟩⟩

noncomputable def evInt : A →+* ℤ :=
  intEquiv.symm.toRingHom.comp ((ev.comp inc).codRestrict _ fun x => x.2)

lemma evInt_spec (a : A) : (evInt a : ℚ) = ev (inc a) := by
  exact congrArg Subtype.val (intEquiv.apply_symm_apply ⟨ev (inc a), a.2⟩)

lemma root_map {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (p : Polynomial R) (x : S)
    (h : p.eval₂ f x = 0) : p.eval₂ (g.comp f) (g x) = 0 := by
  rw [← Polynomial.hom_eval₂, h, map_zero]

set_option maxHeartbeats 2000000 in
instance closedA : IsIntegrallyClosed A := by
  let K := FractionRing A
  let L := FractionRing B
  let g : A →+* L := (algebraMap B L).comp inc
  have hg : Function.Injective g := (IsFractionRing.injective B L).comp Subtype.val_injective
  let e : K →+* L := IsFractionRing.lift hg
  have he : e.comp (algebraMap A K) = g := by
    apply RingHom.ext
    intro a
    change e (algebraMap A K a) = g a
    exact IsFractionRing.lift_algebraMap (K := K) (g := g) hg a
  apply (isIntegrallyClosed_iff K).mpr
  rintro x ⟨p, hp, hx⟩
  have hroot : p.eval₂ g (e x) = 0 := by
    rw [← he]
    exact root_map _ e p x hx
  have hx' : IsIntegral B (e x) := by
    refine ⟨p.map inc, hp.map _, ?_⟩
    simpa only [Polynomial.aeval_def, Polynomial.eval₂_map] using hroot
  obtain ⟨b, hb⟩ := (isIntegrallyClosed_iff L).mp (inferInstance : IsIntegrallyClosed B) hx'
  have hroot' : p.eval₂ inc b = 0 := by
    apply (IsFractionRing.injective B L)
    rw [map_zero, Polynomial.hom_eval₂, hb]
    exact hroot
  have hb' : IsIntegral ℤ (ev b) := by
    refine ⟨p.map evInt, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : (algebraMap ℤ ℚ).comp evInt = ev.comp inc := by
      apply RingHom.ext
      exact evInt_spec
    rw [hc]
    exact root_map inc ev p b hroot'
  obtain ⟨n, hn⟩ := (isIntegrallyClosed_iff ℚ).mp (inferInstance : IsIntegrallyClosed ℤ) hb'
  let c : A := ⟨b, n, hn⟩
  refine ⟨c, e.injective ?_⟩
  exact (DFunLike.congr_fun he c).trans hb

lemma two_nonunit : ¬ IsUnit (2 : A) := by
  intro h
  obtain ⟨c, hc⟩ := isUnit_iff_dvd_one.mp (h.map evInt)
  simp only [map_ofNat] at hc
  omega

noncomputable abbrev q : Ideal A := RingHom.ker (ev.comp inc)

instance q_prime : q.IsPrime := RingHom.ker_isPrime _

lemma q_ne_bot : q ≠ ⊥ := by
  let x : A := ⟨X, ⟨0, by simp [ev]⟩⟩
  have hx : x ∈ q := by change ev (X : B) = 0; simp [ev]
  intro h
  rw [h, Ideal.mem_bot] at hx
  exact X_ne_zero (congrArg Subtype.val hx)

lemma q_le_two : q ≤ Ideal.span ({2} : Set A) := by
  intro f hf
  change ev (inc f) = 0 at hf
  have hz : ev (C (2⁻¹ : ℚ) * inc f) = 0 := by rw [map_mul, hf, mul_zero]
  let g : A := ⟨C (2⁻¹ : ℚ) * inc f, ⟨0, by simpa using hz.symm⟩⟩
  rw [Ideal.mem_span_singleton]
  refine ⟨g, Subtype.ext ?_⟩
  change inc f = (2 : B) * (C (2⁻¹ : ℚ) * inc f)
  rw [← mul_assoc, ← map_ofNat (C : ℚ →+* B) 2, ← map_mul]
  norm_num

lemma two_height : 2 ≤ (Ideal.span ({2} : Set A)).height := by
  rw [Ideal.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun P hP => ?_
  have := hP.isPrime
  have hqP : q < P := by
    apply lt_of_le_not_ge (q_le_two.trans hP.le)
    intro h
    have hh : (2 : A) ∈ q := h (hP.le (Ideal.subset_span (Set.mem_singleton _)))
    change (ev.comp inc) 2 = 0 at hh
    rw [map_ofNat] at hh
    norm_num at hh
  have h1 : 1 ≤ q.height := by
    have h := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr q_ne_bot)
    have hz : 0 ≤ (⊥ : Ideal A).height := bot_le
    simpa only [zero_add] using (add_le_add_left hz 1).trans h
  have h2 := (add_le_add_left h1 (1 : ℕ∞)).trans (Ideal.height_add_one_le_of_lt_of_isPrime hqP)
  rwa [one_add_one_eq_two] at h2

end OMA.MO411951

open OMA.MO411951

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_411951.main) := by
  intro h
  let A₀ : Subalgebra ℤ A := ⊥
  let I₀ : Ideal A₀ := Ideal.span ({2} : Set A₀)
  have hmap : I₀.map A₀.val.toRingHom = Ideal.span ({2} : Set A) := by
    simp only [I₀, Ideal.map_span, Set.image_singleton, map_ofNat]
  have hp : I₀.map A₀.val.toRingHom ≠ ⊤ := by
    rw [hmap]
    exact fun he => two_nonunit (Ideal.span_singleton_eq_top.mp he)
  have hhA : 2 ≤ (I₀.map A₀.val.toRingHom).height := by rw [hmap]; exact two_height
  obtain ⟨S, hS, hs, hh⟩ := h A A₀ Subalgebra.fg_bot I₀ (Submodule.fg_span_singleton _) hp hhA
  have hno : ¬ IsUnit (2 : S) := by
    intro hu
    apply two_nonunit
    have hu' := hu.map S.val.toRingHom
    rw [map_ofNat] at hu'
    exact hu'
  have : Algebra.FiniteType ℤ S := (Subalgebra.fg_iff_finiteType S).mp hs
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  simp only [I₀, Ideal.map_span, Set.image_singleton, map_ofNat] at hh
  exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (hh.trans (Ideal.height_span_singleton_le_one hno))
