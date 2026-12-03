import OMAStatements.S_mo_296768

open scoped BigOperators Matrix
open Polynomial

namespace OMA.PruferProof

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

abbrev Adj (R : Type*) {K : Type*} [CommRing R] [Field K] [Algebra R K] (u : K) :=
  Algebra.adjoin R ({u} : Set K)

lemma flat_data (u : K) (h : Module.Flat R ↥(Adj R u)) :
    ∃ (n : ℕ) (d e : Fin n → R) (y : Fin n → ↥(Adj R u)),
      (∀ j, algebraMap R K (e j) = algebraMap R K (d j) * u) ∧
      (1 : K) = ∑ j, algebraMap R K (d j) * (y j : K) := by
  let _ := h
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective R u
  have hbK := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) hb
  have hab' := (div_eq_iff hbK).mp hab
  let v : ↥(Adj R u) := ⟨u, Algebra.subset_adjoin (Set.mem_singleton u)⟩
  let f : Fin 2 → R := ![-a, b]
  let x : Fin 2 → ↥(Adj R u) := ![1, v]
  have heq : ∑ i, f i • x i = 0 := by
    rw [Fin.sum_univ_two]
    apply Subtype.ext
    simp only [Subalgebra.coe_add, Subalgebra.coe_zero, Subalgebra.coe_smul]
    change (-a) • (1 : K) + b • u = 0
    rw [Algebra.smul_def, Algebra.smul_def, map_neg, mul_one,
      mul_comm (algebraMap R K b), ← hab']
    exact neg_add_cancel _
  obtain ⟨n, c, y, hxy, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero heq
  refine ⟨n, c 0, c 1, y, ?_, ?_⟩
  · intro j
    have he : b * c 1 j = a * c 0 j := by
      have hj := hc j
      rw [Fin.sum_univ_two] at hj
      change (-a) * c 0 j + b * c 1 j = 0 at hj
      rw [neg_mul, neg_add_eq_sub, sub_eq_zero] at hj
      exact hj
    have hm := congrArg (algebraMap R K) he
    rw [map_mul, map_mul, hab'] at hm
    apply mul_left_cancel₀ hbK
    calc
      algebraMap R K b * algebraMap R K (c 1 j) =
          (u * algebraMap R K b) * algebraMap R K (c 0 j) := hm
      _ = algebraMap R K b * (algebraMap R K (c 0 j) * u) := by ring
  · have hy : (1 : ↥(Adj R u)) = ∑ j, c 0 j • y j := hxy 0
    calc
      (1 : K) = (Adj R u).val (∑ j, c 0 j • y j) := by rw [← hy, map_one]
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul, Algebra.smul_def]
        rfl

lemma root_data (u : K) (h : Module.Flat R ↥(Adj R u)) (m : Ideal R)
    (hm : m ≠ ⊤)
    (hd : ∀ d e : R, algebraMap R K e = algebraMap R K d * u → d ∈ m) :
    ∃ p : R[X], aeval u p = 0 ∧ p.coeff 0 ∉ m := by
  classical
  obtain ⟨n, d, e, y, he, hy⟩ := flat_data u h
  choose q hq using fun j => Algebra.adjoin_eq_exists_aeval R u (y j)
  refine ⟨1 - ∑ j, C (d j) * q j, ?_, ?_⟩
  · simpa [map_sub, map_sum, map_mul, hq] using sub_eq_zero.mpr hy
  · have hsum : ∑ j, d j * (q j).coeff 0 ∈ m :=
      m.sum_mem (fun j _ => m.mul_mem_right _ (hd _ _ (he j)))
    simp only [coeff_sub, coeff_one_zero, finsetSum_coeff, coeff_C_mul]
    intro hmem
    exact hm (Ideal.eq_top_of_isUnit_mem m (by simpa using m.add_mem hmem hsum) isUnit_one)

set_option maxHeartbeats 800000 in
lemma exists_denom (h : ∀ u : K, Module.Flat R ↥(Adj R u)) (m : Ideal R) [m.IsPrime]
    (u : K) (hu : u ≠ 0) :
    (∃ d ∉ m, ∃ e : R, algebraMap R K e = algebraMap R K d * u) ∨
    (∃ d ∉ m, ∃ e : R, algebraMap R K e = algebraMap R K d * u⁻¹) := by
  classical
  by_contra! hn
  obtain ⟨hn₁, hn₂⟩ := hn
  obtain ⟨p, hp, hpm⟩ := root_data u (h u) m (Ideal.IsPrime.ne_top inferInstance)
    (fun d e he => not_not.mp (fun hd => hn₁ d hd e he))
  have hcompl : m.primeCompl ≤ nonZeroDivisors R := by
    intro a ha
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun ha0 => ha (ha0 ▸ m.zero_mem))
  let S := Localization.subalgebra K m.primeCompl hcompl
  have : IsLocalization.AtPrime ↥S m := by dsimp [S]; infer_instance
  have hp0 : p.coeff 0 ≠ 0 := fun he => hpm (he ▸ m.zero_mem)
  have hlc : p.reverse.leadingCoeff = p.coeff 0 := by
    rw [reverse_leadingCoeff, trailingCoeff_eq_coeff_zero hp0]
  have : Invertible u := invertibleOfNonzero hu
  have hrev : aeval u⁻¹ p.reverse = 0 := by
    rw [aeval_def] at hp ⊢
    rw [← invOf_eq_inv]
    exact (eval₂_reverse_eq_zero_iff _ _ _).2 hp
  let q := p.reverse.map (algebraMap R ↥S)
  have hunit : IsUnit (algebraMap R ↥S (p.reverse.leadingCoeff)) := by
    rw [hlc]
    exact IsLocalization.map_units ↥S (⟨p.coeff 0, hpm⟩ : m.primeCompl)
  have hq : aeval u⁻¹ q = 0 := by
    dsimp [q]
    rwa [aeval_map_algebraMap]
  have hqU : IsUnit q.leadingCoeff := by
    dsimp [q]
    rwa [leadingCoeff_map_of_leadingCoeff_ne_zero _ hunit.ne_zero]
  obtain ⟨c, hc⟩ := hqU
  have hi : IsIntegral ↥S u⁻¹ := by
    refine ⟨C (↑c⁻¹ : ↥S) * q, ?_, ?_⟩
    · rw [Monic, leadingCoeff_mul, leadingCoeff_C, ← hc, Units.inv_mul]
    · change aeval u⁻¹ (C (↑c⁻¹ : ↥S) * q) = 0
      rw [map_mul, hq, mul_zero]
  let T := Adj ↥S u⁻¹
  have : Module.Finite ↥S ↥T := Algebra.finite_adjoin_simple_of_isIntegral hi
  have hinj : Function.Injective (algebraMap ↥S ↥T) := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : ↥T => (z : K)) hxy
  have hproper : m.map (algebraMap R ↥S) ≠ ⊤ :=
    (Ideal.isPrime_map_of_isLocalizationAtPrime (S := ↥S) m le_rfl).ne_top
  let J := (m.map (algebraMap R ↥S)).map (algebraMap ↥S ↥T)
  have hJ : J ≠ ⊤ := fun hj => hproper ((Ideal.map_eq_top_iff _ hinj
    (Algebra.IsIntegral.isIntegral (R := ↥S) (A := ↥T))).mp hj)
  obtain ⟨n, d, e, y, he, hy⟩ := flat_data u⁻¹ (h u⁻¹)
  have hle : Adj R u⁻¹ ≤ T.restrictScalars R :=
    Algebra.adjoin_le (fun x hx => Algebra.subset_adjoin hx)
  let z : Fin n → ↥T := fun j => ⟨y j, hle (y j).property⟩
  have hs : (1 : ↥T) = ∑ j, algebraMap ↥S ↥T (algebraMap R ↥S (d j)) * z j := by
    apply Subtype.ext
    change T.val 1 = T.val _
    rw [map_one, map_sum, hy]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul]
    rfl
  apply hJ
  apply Ideal.eq_top_of_isUnit_mem J _ isUnit_one
  rw [hs]
  exact J.sum_mem (fun j _ => J.mul_mem_right _ (Ideal.mem_map_of_mem _
    (Ideal.mem_map_of_mem _ (not_not.mp (fun hd => hn₂ (d j) hd (e j) (he j))))))

lemma prime_one {A : Type*} [CommRing A] (m : Ideal A) [m.IsPrime] : (1 : A) ∉ m :=
  fun hm => (Ideal.IsPrime.ne_top (show m.IsPrime by infer_instance))
    (Ideal.eq_top_of_isUnit_mem m hm isUnit_one)

lemma compare_at (h : ∀ u : K, Module.Flat R ↥(Adj R u)) (m : Ideal R) [m.IsPrime]
    (a b : R) : (∃ s ∉ m, a ∣ s * b) ∨ (∃ s ∉ m, b ∣ s * a) := by
  by_cases ha : a = 0
  · exact Or.inr ⟨1, prime_one m, by simp [ha]⟩
  by_cases hb : b = 0
  · exact Or.inl ⟨1, prime_one m, by simp [hb]⟩
  have inj := IsFractionRing.injective R K
  have haK : algebraMap R K a ≠ 0 := fun ha0 => ha (inj (ha0.trans (map_zero _).symm))
  have hbK : algebraMap R K b ≠ 0 := fun hb0 => hb (inj (hb0.trans (map_zero _).symm))
  obtain ⟨s, hs, r, hr⟩ | ⟨s, hs, r, hr⟩ := exists_denom h m _ (div_ne_zero hbK haK)
  · left
    refine ⟨s, hs, r, inj ?_⟩
    rw [← mul_div_assoc, eq_div_iff haK] at hr
    simpa only [map_mul, mul_comm (algebraMap R K a) (algebraMap R K r)] using hr.symm
  · right
    refine ⟨s, hs, r, inj ?_⟩
    rw [inv_div, ← mul_div_assoc, eq_div_iff hbK] at hr
    simpa only [map_mul, mul_comm (algebraMap R K b) (algebraMap R K r)] using hr.symm

lemma pick_gen {A : Type*} [CommRing A] (I m : Ideal A) [m.IsPrime]
    (h : ∀ a b : A, (∃ s ∉ m, a ∣ s * b) ∨ (∃ s ∉ m, b ∣ s * a))
    (a₀ : A) (ha₀ : a₀ ∈ I) (h₀ : a₀ ≠ 0)
    (t : Finset A) (ht : ∀ b ∈ t, b ∈ I) :
    ∃ a ∈ I, a ≠ 0 ∧ ∃ s ∉ m, ∀ b ∈ t, a ∣ s * b := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨a₀, ha₀, h₀, 1, prime_one m, by simp⟩
  | insert b t hbt ih =>
    obtain ⟨a, ha, hane, s, hs, hdiv⟩ := ih (fun c hc => ht c (Finset.mem_insert_of_mem hc))
    by_cases hb0 : b = 0
    · refine ⟨a, ha, hane, s, hs, fun c hc => ?_⟩
      rcases Finset.mem_insert.mp hc with rfl | hc
      · simp [hb0]
      · exact hdiv c hc
    obtain ⟨r, hr, hrd⟩ | ⟨r, hr, hrd⟩ := h a b
    · refine ⟨a, ha, hane, r * s, m.primeCompl.mul_mem hr hs, fun c hc => ?_⟩
      rcases Finset.mem_insert.mp hc with rfl | hc
      · simpa [mul_left_comm, mul_assoc, mul_comm] using dvd_mul_of_dvd_left hrd s
      · simpa [mul_assoc, mul_comm, mul_left_comm] using dvd_mul_of_dvd_left (hdiv c hc) r
    · refine ⟨b, ht b (Finset.mem_insert_self _ _), hb0, r * s,
        m.primeCompl.mul_mem hr hs, fun c hc => ?_⟩
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact dvd_mul_left _ _
      · obtain ⟨v, hv⟩ := hdiv c hc
        rw [mul_assoc, hv, ← mul_assoc]
        exact dvd_mul_of_dvd_left hrd _

set_option maxHeartbeats 800000 in
lemma invertible_fg (I : Ideal R) (hI : I ≠ ⊥) (hf : I.FG)
    (h : ∀ (m : Ideal R) [m.IsPrime] (a b : R),
      (∃ s ∉ m, a ∣ s * b) ∨ (∃ s ∉ m, b ∣ s * a)) :
    IsUnit (I : FractionalIdeal (nonZeroDivisors R) K) := by
  classical
  let F : FractionalIdeal (nonZeroDivisors R) K := I
  have hF : F ≠ 0 := (FractionalIdeal.coeIdeal_ne_zero' le_rfl).2 hI
  apply (FractionalIdeal.mul_inv_cancel_iff_isUnit K).mp
  change F * F⁻¹ = 1
  apply le_antisymm
  · exact FractionalIdeal.mul_le.mpr fun a ha b hb => mul_comm b a ▸
      (FractionalIdeal.mem_inv_iff hF).mp hb a ha
  apply FractionalIdeal.one_le.mpr
  let J : Ideal R := Submodule.comap (Algebra.linearMap R K) (F * F⁻¹).1
  suffices hJ : J = ⊤ by
    have hj : (1 : R) ∈ J := by rw [hJ]; trivial
    change algebraMap R K 1 ∈ F * F⁻¹ at hj
    simpa only [map_one] using hj
  by_contra hn
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hn
  have : m.IsPrime := hm.isPrime
  have he : ∃ a₀ ∈ I, a₀ ≠ 0 := by
    by_contra! habs
    apply hI (le_antisymm ?_ bot_le)
    intro b hb
    rw [habs b hb]
    exact (⊥ : Ideal R).zero_mem
  obtain ⟨a₀, ha₀, h₀⟩ := he
  obtain ⟨t, ht⟩ := hf
  have htI : ∀ b ∈ t, b ∈ I := fun b hb => ht ▸ Submodule.subset_span hb
  obtain ⟨a, ha, hane, s, hs, hdiv⟩ := pick_gen I m (h m) a₀ ha₀ h₀ t htI
  have haK : algebraMap R K a ≠ 0 := fun ha0 =>
    hane (IsFractionRing.injective R K (ha0.trans (map_zero _).symm))
  have hd : ∀ b ∈ I, a ∣ s * b := by
    intro b hb
    have hle : I ≤ Submodule.comap (s • LinearMap.id : R →ₗ[R] R) (Ideal.span {a}) := by
      rw [← ht]
      apply Submodule.span_le.mpr
      intro c hc
      change s * c ∈ Ideal.span {a}
      exact Ideal.mem_span_singleton.mpr (hdiv c hc)
    exact Ideal.mem_span_singleton.mp (hle hb)
  let x := algebraMap R K s / algebraMap R K a
  have hx : x ∈ F⁻¹ := by
    apply (FractionalIdeal.mem_inv_iff hF).mpr
    intro y hy
    obtain ⟨b, hb, rfl⟩ := (FractionalIdeal.mem_coeIdeal (nonZeroDivisors R)).mp hy
    obtain ⟨r, hr⟩ := hd b hb
    apply (FractionalIdeal.mem_one_iff (nonZeroDivisors R)).mpr
    refine ⟨r, ?_⟩
    have hrK := congrArg (algebraMap R K) hr
    simp only [map_mul] at hrK
    dsimp [x]
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff haK).2 ((mul_comm _ _).trans hrK.symm)
  have has : algebraMap R K a * x = algebraMap R K s := by
    dsimp [x]
    field_simp
  apply hs (hJm ?_)
  change algebraMap R K s ∈ F * F⁻¹
  rw [← has]
  exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_coeIdeal_of_mem _ ha) hx

end OMA.PruferProof

theorem OMA.solution : type_of% @OMA.S_mo_296768.main := by
  intro R K _ _ _ _ _ h I hI hf
  exact OMA.PruferProof.invertible_fg I hI hf (fun m _ => OMA.PruferProof.compare_at h m)