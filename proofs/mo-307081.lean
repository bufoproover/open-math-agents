import OMAStatements.S_mo_307081

open scoped BigOperators Topology
open Filter Polynomial Complex Asymptotics

namespace OMA.S_mo_307081

noncomputable def scale (p : ℕ) : ℂ := (2 * (Real.pi : ℂ) * I) / (p : ℂ)

noncomputable def label (p : ℕ) (j : Fin p) : ℂ :=
  exp (scale p * ((j.val : ℂ) - ((p / 2 : ℕ) : ℂ)))

theorem label_log {p : ℕ} (hp : Odd p) (j : Fin p) :
    log (label p j) = scale p * ((j.val : ℂ) - ((p / 2 : ℕ) : ℂ)) := by
  obtain ⟨m, hm⟩ := hp
  have hpos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hhalf : (2 : ℝ) * (p / 2 : ℕ) + 1 = p := by
    exact_mod_cast (show 2 * (p / 2) + 1 = p by omega)
  have hj : (j.val : ℝ) + 1 ≤ p := by exact_mod_cast j.isLt
  have hj0 : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
  have hlo : -(p : ℝ) < 2 * ((j.val : ℝ) - (p / 2 : ℕ)) := by linarith
  have hhi : 2 * ((j.val : ℝ) - (p / 2 : ℕ)) ≤ p := by linarith
  have him : (scale p * ((j.val : ℂ) - ((p / 2 : ℕ) : ℂ))).im =
      (Real.pi * (2 * ((j.val : ℝ) - (p / 2 : ℕ)))) / p := by
    simp [scale, div_natCast_re, div_natCast_im, mul_re, mul_im, sub_re, sub_im]
    ring
  unfold label
  apply log_exp
  · rw [him, lt_div_iff₀ hpos]
    simpa only [mul_neg, neg_mul] using mul_lt_mul_of_pos_left hlo Real.pi_pos
  · rw [him, div_le_iff₀ hpos]
    simpa only [mul_comm (p : ℝ) Real.pi] using mul_le_mul_of_nonneg_left hhi Real.pi_pos.le

theorem scale_ne {p : ℕ} (hp : p ≠ 0) : scale p ≠ 0 :=
  div_ne_zero Complex.two_pi_I_ne_zero (by exact_mod_cast hp)

theorem label_inj {p : ℕ} (hp : Odd p) (hp0 : p ≠ 0) : Function.Injective (label p) := by
  intro i j h
  have e := congrArg log h
  rw [label_log hp, label_log hp] at e
  have e' := mul_left_cancel₀ (scale_ne hp0) e
  apply Fin.ext
  exact_mod_cast (sub_left_inj.mp e')

theorem label_mem {p : ℕ} (hp : p ≠ 0) (j : Fin p) :
    label p j ∈ nthRootsFinset p (1 : ℂ) := by
  rw [mem_nthRootsFinset (Nat.pos_of_ne_zero hp)]
  unfold label
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨(j.val : ℤ) - ((p / 2 : ℕ) : ℤ), ?_⟩
  simp only [Int.cast_sub, Int.cast_natCast]
  unfold scale
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  field_simp

theorem label_image {p : ℕ} (hp : Odd p) (hp0 : p ≠ 0) :
    Finset.univ.image (label p) = nthRootsFinset p (1 : ℂ) := by
  apply Finset.eq_of_subset_of_card_le
  · rintro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact label_mem hp0 j
  · rw [Finset.card_image_of_injective _ (label_inj hp hp0)]
    simpa [nthRootsFinset_def] using (Multiset.toFinset_card_le (nthRoots p (1 : ℂ))).trans (card_nthRoots p (1 : ℂ))

theorem label_preimage {p : ℕ} (ho : Odd p) (hp0 : p ≠ 0) {S : Finset ℂ}
    (hS : S ⊆ nthRootsFinset p 1) : ∃ A : Finset (Fin p), A.image (label p) = S := by
  classical
  refine ⟨Finset.univ.filter (fun j => label p j ∈ S), ?_⟩
  ext z
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hj).2
  · intro hz
    have h := hS hz
    rw [← label_image ho hp0] at h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hz⟩, rfl⟩

noncomputable def packet {p : ℕ} (A B : Finset (Fin p)) : Polynomial ℤ :=
  (∑ j ∈ A, X ^ j.val) - (∑ j ∈ B, X ^ j.val)

theorem packet_ne {p : ℕ} {A B : Finset (Fin p)} (h : A ≠ B) : packet A B ≠ 0 := by
  intro he
  apply h
  ext j
  unfold packet at he
  have e := congrArg (fun P : Polynomial ℤ => P.coeff j.val) (sub_eq_zero.mp he)
  change (∑ i ∈ A, X ^ i.val : Polynomial ℤ).coeff j.val = (∑ i ∈ B, X ^ i.val : Polynomial ℤ).coeff j.val at e
  simp only [finsetSum_coeff, coeff_X_pow, ← Fin.ext_iff, Finset.sum_ite_eq] at e
  by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;> simp_all

noncomputable abbrev ev (z : ℂ) := eval₂RingHom (Int.castRingHom ℂ) z

theorem label_cpow {p : ℕ} (ho : Odd p) (j : Fin p) (t : ℂ) :
    (label p j).cpow t = exp (-(scale p * ((p / 2 : ℕ) : ℂ)) * t) *
      exp (scale p * t) ^ j.val := by
  change label p j ^ t = _
  rw [cpow_def_of_ne_zero (show label p j ≠ 0 from exp_ne_zero _), label_log ho,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

theorem packet_eval {p : ℕ} (ho : Odd p) (hp0 : p ≠ 0) (A B : Finset (Fin p)) (t : ℂ) :
    (∑ x ∈ A.image (label p), x.cpow t) - (∑ y ∈ B.image (label p), y.cpow t) =
      exp (-(scale p * ((p / 2 : ℕ) : ℂ)) * t) * ev (exp (scale p * t)) (packet A B) := by
  rw [Finset.sum_image (label_inj ho hp0).injOn, Finset.sum_image (label_inj ho hp0).injOn]
  simp only [packet, label_cpow ho, map_sub, map_sum, map_pow, coe_eval₂RingHom, eval₂_X,
    ← Finset.mul_sum, mul_sub]

theorem spectrum_iff {p n k : ℕ} : k ∈ orderSpectrum p n ↔
    ∃ A B : Finset (Fin p), A.card = n ∧ B.card = n ∧ A ≠ B ∧ rootMultiplicity 1 (packet A B) = k := by
  unfold orderSpectrum
  simp only [Finset.mem_image, Prod.exists, Finset.mem_offDiag, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, packet]
  constructor
  · rintro ⟨A, B, ⟨ha, hb, hab⟩, hk⟩
    exact ⟨A, B, ha, hb, hab, hk⟩
  · rintro ⟨A, B, ha, hb, hab, hk⟩
    exact ⟨A, B, ⟨ha, hb, hab⟩, hk⟩

noncomputable abbrev punct := 𝓝[≠] (0 : ℂ)

theorem eventually_ne_zero : ∀ᶠ t : ℂ in punct, t ≠ 0 :=
  self_mem_nhdsWithin

theorem expansion_iff (f : ℂ → ℂ) (m : ℕ) (a : ℂ) :
    (fun t => f t - a * t ^ m) =o[punct] (fun t => t ^ m) ↔
      Tendsto (fun t => f t / t ^ m) punct (𝓝 a) := by
  rw [isLittleO_iff_tendsto' (eventually_ne_zero.mono fun t ht h => (pow_ne_zero m ht h).elim)]
  have he : (fun t => (f t - a * t ^ m) / t ^ m) =ᶠ[punct] (fun t => f t / t ^ m - a) := by
    filter_upwards [eventually_ne_zero] with t ht
    rw [sub_div, mul_div_cancel_right₀ _ (pow_ne_zero m ht)]
  rw [tendsto_congr' he]
  constructor
  · intro h
    simpa using h.add (tendsto_const_nhds (x := a))
  · intro h
    simpa using h.sub (tendsto_const_nhds (x := a))

theorem exp_ratio (c : ℂ) :
    Tendsto (fun t : ℂ => (exp (c * t) - 1) / t) punct (𝓝 c) := by
  have h : HasDerivAt (fun t : ℂ => exp (c * t)) c 0 := by
    simpa only [Function.comp_def, id, mul_zero, exp_zero, mul_one, one_mul] using
      (Complex.hasDerivAt_exp (c * 0)).comp 0 ((hasDerivAt_id (0 : ℂ)).const_mul c)
  simpa [pow_one] using (expansion_iff (fun t : ℂ => exp (c * t) - 1) 1 c).mp
    (by simpa [mul_comm c, pow_one] using h.isLittleO.mono nhdsWithin_le_nhds)

theorem order_not_lt {f : ℂ → ℂ} {i j : ℕ} {a b : ℂ}
    (hi : Tendsto (fun t => f t / t ^ i) punct (𝓝 a)) (ha : a ≠ 0)
    (hj : Tendsto (fun t => f t / t ^ j) punct (𝓝 b)) : ¬ i < j := by
  intro hij
  have h0 : Tendsto (fun t : ℂ => t ^ (j - i)) punct (𝓝 0) := by
    have h := (tendsto_id'.2 nhdsWithin_le_nhds : Tendsto (fun t : ℂ => t) punct (𝓝 0)).pow (j-i)
    simpa [zero_pow (Nat.sub_ne_zero_of_lt hij)] using h
  have he : (fun t => (f t / t ^ j) * t ^ (j - i)) =ᶠ[punct] (fun t => f t / t ^ i) := by
    filter_upwards [eventually_ne_zero] with t ht
    have e : j = i + (j - i) := by omega
    rw [show t ^ j = t ^ i * t ^ (j - i) by rw [← pow_add, ← e]]
    field_simp
  exact ha (tendsto_nhds_unique hi (by simpa using (hj.mul h0).congr' he))

theorem polynomial_order (P : Polynomial ℤ) (hP : P ≠ 0) {c : ℂ} (hc : c ≠ 0) (d : ℂ) :
    ∃ a : ℂ, a ≠ 0 ∧ Tendsto
      (fun t => (exp (d * t) * ev (exp (c * t)) P) / t ^ rootMultiplicity 1 P) punct (𝓝 a) := by
  obtain ⟨Q, he, hQ'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 1
  have hQ : eval 1 Q ≠ 0 := fun hz => hQ' (dvd_iff_isRoot.mpr hz)
  let m := rootMultiplicity 1 P
  have hq : ev 1 Q ≠ 0 := by
    change eval₂ (Int.castRingHom ℂ) 1 Q ≠ 0
    rw [← map_one (Int.castRingHom ℂ), eval₂_hom]
    change (↑(eval 1 Q) : ℂ) ≠ 0
    exact_mod_cast hQ
  refine ⟨c ^ m * ev 1 Q, mul_ne_zero (pow_ne_zero _ hc) hq, ?_⟩
  have h1 : Tendsto (fun t => exp (d * t)) punct (𝓝 1) := by
    have h : ContinuousAt (fun t : ℂ => exp (d * t)) 0 := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t => ev (exp (c * t)) Q) punct (𝓝 (ev 1 Q)) := by
    have h : ContinuousAt (fun t : ℂ => (Q.map (Int.castRingHom ℂ)).eval (exp (c * t))) 0 := by fun_prop
    simpa [eval_map, coe_eval₂RingHom] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hl := (h1.mul ((exp_ratio c).pow m)).mul h2
  simp only [one_mul] at hl
  refine hl.congr' (Eventually.of_forall fun t => ?_)
  change (exp (d * t) * ((exp (c * t) - 1) / t) ^ m) * ev (exp (c * t)) Q =
    (exp (d * t) * ev (exp (c * t)) P) / t ^ m
  have hh : ev (exp (c * t)) P = (exp (c * t) - 1) ^ m * ev (exp (c * t)) Q := by
    conv_lhs => rw [he]
    simp only [map_mul, map_pow, map_sub, coe_eval₂RingHom, eval₂_X, map_one, m]
  rw [hh, div_pow]
  simp only [div_eq_mul_inv]
  ring

theorem image_order {p : ℕ} (ho : Odd p) (hp0 : p ≠ 0) {A B : Finset (Fin p)} (h : A ≠ B) :
    ∃ a : ℂ, a ≠ 0 ∧ Tendsto (fun t =>
      ((∑ x ∈ A.image (label p), x.cpow t) - (∑ y ∈ B.image (label p), y.cpow t)) /
        t ^ rootMultiplicity 1 (packet A B)) punct (𝓝 a) := by
  simp_rw [packet_eval ho hp0]
  exact polynomial_order _ (packet_ne h) (scale_ne hp0) _

end OMA.S_mo_307081

open OMA.S_mo_307081

theorem OMA.solution : type_of% @OMA.S_mo_307081.main := by
  intro p n k hp ho
  have hp0 := hp.ne_zero
  have hinj := label_inj ho hp0
  rw [spectrum_iff]
  constructor
  · rintro ⟨A, B, ha, hb, hab, rfl⟩
    have hsub (D : Finset (Fin p)) : D.image (label p) ⊆ nthRootsFinset p 1 := by
      rw [← label_image ho hp0]
      exact Finset.image_subset_image (Finset.subset_univ _)
    refine ⟨A.image (label p), B.image (label p), hsub A, hsub B, ?_, ?_, ?_, ?_⟩
    · rwa [Finset.card_image_of_injective _ hinj]
    · rwa [Finset.card_image_of_injective _ hinj]
    · intro e
      exact hab ((Finset.image_inj hinj).mp e)
    · obtain ⟨a, hane, ht⟩ := image_order ho hp0 hab
      exact ⟨a, hane, (expansion_iff _ _ _).mpr ht⟩
  · rintro ⟨U, V, hu, hv, huc, hvc, huv, a, hane, ha⟩
    obtain ⟨A, rfl⟩ := label_preimage ho hp0 hu
    obtain ⟨B, rfl⟩ := label_preimage ho hp0 hv
    have hab : A ≠ B := fun e => huv (congrArg (Finset.image (label p)) e)
    rw [Finset.card_image_of_injective _ hinj] at huc hvc
    obtain ⟨b, hbne, hb⟩ := image_order ho hp0 hab
    have ht := (expansion_iff _ _ _).mp ha
    exact ⟨A, B, huc, hvc, hab, le_antisymm (Nat.le_of_not_gt (order_not_lt ht hane hb))
      (Nat.le_of_not_gt (order_not_lt hb hbne ht))⟩
