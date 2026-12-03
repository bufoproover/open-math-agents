import OMAStatements.S_mo_390160

open Filter Set OMA.S_mo_390160 MonoidWithZeroHom.ValueGroup₀
open scoped Topology BigOperators NNReal
namespace OMA.RobbaWork

noncomputable def polyPhi {K : Type*} [CommSemiring K] (p : ℕ) (σ : K →+* K) (P : Polynomial K) : Polynomial K :=
  Polynomial.expand K p (P.map σ)

section
variable (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
abbrev VF := WithVal (coeffValuation p k)
lemma pbig : (1 : ℝ≥0) < p := by exact_mod_cast hp.out.one_lt
lemma pne : (p : ℝ≥0) ≠ 0 := ne_of_gt ((pbig p).trans' zero_lt_one)
noncomputable instance valRank : (Valued.v (R := VF p k) (Γ₀ := WithZero (Multiplicative ℤ))).RankOne where
  hom' := (WithZeroMulInt.toNNReal (pne p)).comp embedding
  strictMono' := (WithZeroMulInt.toNNReal_strictMono (pbig p)).comp embedding_strictMono
  toIsNontrivial := by
    refine ⟨?_⟩
    obtain ⟨x, hx⟩ := (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation_exists_uniformizer (K := Coeff p k)
    refine ⟨WithVal.toVal _ x, ?_, ?_⟩ <;> change coeffValuation p k x ≠ _ <;> rw [show coeffValuation p k x = _ from hx] <;> simp
noncomputable instance normVF : NormedField (VF p k) := Valued.toNormedField _ (WithZero (Multiplicative ℤ))
lemma norm_val (x : VF p k) : ‖x‖ = (↑(WithZeroMulInt.toNNReal (pne p) (coeffValuation p k x.ofVal)) : ℝ) := by
  let v : Valuation (VF p k) (WithZero (Multiplicative ℤ)) := Valued.v
  change (↑(WithZeroMulInt.toNNReal (pne p) (embedding (restrict₀ v.toMonoidWithZeroHom x))) : ℝ) = _
  rw [embedding_restrict₀]
  rfl
noncomputable def toV : Coeff p k ≃+* VF p k := (WithVal.equiv (coeffValuation p k)).symm
lemma norm_toV (x : Coeff p k) : ‖toV p k x‖ = coeffAbs p k x := by
  rw [norm_val]
  change (↑(WithZeroMulInt.toNNReal (pne p) ((coeffValuation p k) x)) : ℝ) = _
  by_cases hx : coeffValuation p k x = 0
  · simp [coeffAbs, hx]
  · simp [coeffAbs, hx, WithZeroMulInt.toNNReal_neg_apply, WithZero.toAdd_unzero_eq_log]
lemma maximal_p : IsLocalRing.maximalIdeal (WittVector p k) = Ideal.span {(p : WittVector p k)} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (WittVector.irreducible p)
lemma val_p : coeffValuation p k (p : Coeff p k) = WithZero.exp (-1) := by
  let w := IsDiscreteValuationRing.maximalIdeal (WittVector p k)
  change w.valuation _ (p : Coeff p k) = _
  rw [← map_natCast (algebraMap (WittVector p k) (Coeff p k)), w.valuation_of_algebraMap]
  exact w.intValuation_singleton (WittVector.irreducible (k := k) p).ne_zero (maximal_p p k)
lemma norm_p : ‖(p : VF p k)‖ = (p : ℝ)⁻¹ := by
  change ‖toV p k (p : Coeff p k)‖ = _
  rw [norm_toV, coeffAbs, val_p]
  simp
noncomputable def emb : WittVector p k →+* VF p k := (toV p k).toRingHom.comp (algebraMap _ _)
lemma emb_inj : Function.Injective (emb p k) := (toV p k).injective.comp (IsFractionRing.injective _ _)
lemma norm_le_pow (x : WittVector p k) (n : ℕ) :
    ‖emb p k x‖ ≤ ((p : ℝ)⁻¹)^n ↔ x ∈ (Ideal.span {(p : WittVector p k)})^n := by
  let w := IsDiscreteValuationRing.maximalIdeal (WittVector p k)
  have h := w.intValuation_le_pow_iff_mem (r := x) (n := n)
  rw [show w.asIdeal = Ideal.span {(p : WittVector p k)} from maximal_p p k] at h
  rw [← h, norm_val]
  change (↑(WithZeroMulInt.toNNReal (pne p) (w.valuation _ (algebraMap (WittVector p k) (Coeff p k) x))) : ℝ) ≤ _ ↔ _
  rw [w.valuation_of_algebraMap]
  have he : (↑(WithZeroMulInt.toNNReal (pne p) (WithZero.exp (-(n : ℤ)))) : ℝ) = ((p : ℝ)⁻¹)^n := by
    simp [WithZeroMulInt.toNNReal_neg_apply, WithZero.toAdd_unzero_eq_log, inv_pow]
  rw [← he, NNReal.coe_le_coe, (WithZeroMulInt.toNNReal_strictMono (pbig p)).le_iff_le]
instance ultraVF : IsUltrametricDist (VF p k) := Valued.instIsUltrametricDist _ (WithZero (Multiplicative ℤ))
instance completeVF : CompleteSpace (VF p k) := by
  let g := emb p k
  letI : MetricSpace (WittVector p k) := MetricSpace.induced g (emb_inj p k) inferInstance
  have hi : Isometry g := fun _ _ => rfl
  have huni : IsUniformAddGroup (WittVector p k) := hi.isUniformEmbedding.isUniformAddGroup g
  have htop : IsTopologicalRing (WittVector p k) := by
    refine { continuous_mul := ?_, continuous_add := continuous_add, continuous_neg := continuous_neg }
    apply hi.isEmbedding.isInducing.continuous_iff.2
    change Continuous (fun z : WittVector p k × WittVector p k => g (z.1 * z.2))
    simp only [map_mul]
    exact (hi.continuous.comp continuous_fst).mul (hi.continuous.comp continuous_snd)
  let I : Ideal (WittVector p k) := Ideal.span {(p : WittVector p k)}
  have he (n : ℕ) : {x : WittVector p k | x ∈ I ^ n} = g ⁻¹' Metric.closedBall 0 (((p : ℝ)⁻¹)^n) := by
    ext x
    simpa [Metric.mem_closedBall, dist_zero_right, I, g] using (norm_le_pow p k x n).symm
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hI : IsAdic I := by
    rw [isAdic_iff]
    constructor
    · intro n
      change IsOpen {x : WittVector p k | x ∈ I ^ n}
      rw [he]
      exact (IsUltrametricDist.isOpen_closedBall (0 : VF p k) (by positivity : ((p : ℝ)⁻¹)^n ≠ 0)).preimage hi.continuous
    · intro s hs
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hs
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
      refine ⟨n, fun x hx => hsub ?_⟩
      have hxg : x ∈ g ⁻¹' Metric.closedBall 0 (((p : ℝ)⁻¹)^n) := he n ▸ hx
      have hx' : ‖g x‖ ≤ ((p : ℝ)⁻¹)^n := by simpa [Metric.mem_closedBall, dist_zero_right] using hxg
      have hd : dist x 0 = ‖g x‖ := by rw [← hi.dist_eq, map_zero, dist_zero_right]
      exact Metric.mem_ball.mpr (hd.symm ▸ hx'.trans_lt hn)
  have hc : CompleteSpace (WittVector p k) := (hI.isAdicComplete_iff.mp (inferInstanceAs (IsAdicComplete I _))).1
  have hr : Metric.closedBall (0 : VF p k) 1 = Set.range g := by
    ext x
    constructor
    · intro hx
      have hn : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hv : coeffValuation p k x.ofVal ≤ 1 := Valued.toNormedField.norm_le_one_iff.mp hn
      obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := WittVector p k) hv
      exact ⟨a, (toV p k).symm.injective ha⟩
    · rintro ⟨a, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right, g] using (norm_le_pow p k a 0).2 (by simp)
  have hK : CompleteSpace (VF p k) := NormedField.completeSpace_iff_isComplete_closedBall.mpr (hr.symm ▸ hi.isUniformEmbedding.isComplete_range)
  exact hK

noncomputable def sigma : VF p k →+* VF p k := (toV p k).toRingHom.comp ((WittVector.FractionRing.frobeniusRingHom p k).comp (toV p k).symm.toRingHom)
lemma emb_le_one (a : WittVector p k) : ‖emb p k a‖ ≤ 1 := by simpa using (norm_le_pow p k a 0).2 (by simp)
lemma emb_unit {a : WittVector p k} (ha : IsUnit a) : ‖emb p k a‖ = 1 := by
  rcases ha with ⟨u, rfl⟩
  have ho : ‖emb p k (↑u)‖ * ‖emb p k (↑(u⁻¹))‖ = 1 := by rw [← norm_mul, ← map_mul]; simp
  have hu := emb_le_one p k (↑u)
  have hv := emb_le_one p k (↑(u⁻¹))
  exact le_antisymm hu (by nlinarith [mul_le_mul_of_nonneg_left hv (norm_nonneg (emb p k (↑u)))])
lemma sigma_emb (a : WittVector p k) : sigma p k (emb p k a) = emb p k (WittVector.frobenius a) := by
  simp [sigma, emb, WittVector.FractionRing.frobeniusRingHom, WittVector.FractionRing.frobenius]
lemma sigma_isom (a : VF p k) : ‖sigma p k a‖ = ‖a‖ := by
  have aux (a : WittVector p k) : ‖sigma p k (emb p k a)‖ = ‖emb p k a‖ := by
    by_cases ha : a = 0
    · simp [ha]
    obtain ⟨n, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' a ha
    rw [map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast, norm_mul, norm_mul, sigma_emb]
    rw [emb_unit p k u.isUnit, emb_unit p k (u.isUnit.map WittVector.frobenius)]
  obtain ⟨x, y, _, hxy⟩ := IsFractionRing.div_surjective (WittVector p k) ((toV p k).symm a)
  have he := congrArg (toV p k) hxy
  rw [map_div₀ (toV p k), RingEquiv.apply_symm_apply] at he
  change emb p k x / emb p k y = a at he
  rw [← he, map_div₀ (sigma p k), norm_div, norm_div, aux, aux]
lemma int_inverse (i : ℤ) (hi : i < 0) : ‖(i : VF p k)⁻¹‖ ≤ (-i).toNat ∧ (i : VF p k) ≠ 0 := by
  let n := (-i).toNat
  have hni : (n : ℤ) = -i := Int.toNat_of_nonneg (by omega)
  have hn : n ≠ 0 := by omega
  obtain ⟨m, b, hb, hab⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  have hbU : IsUnit (b : WittVector p k) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    intro he
    have h : (b : k) = 0 := by
      simpa only [map_natCast] using (show WittVector.constantCoeff (b : WittVector p k) = 0 from he)
    exact hb ((CharP.cast_eq_zero_iff k p b).mp h)
  have hnorm : ‖(n : VF p k)‖ = ((p : ℝ)⁻¹)^m := by
    have hb1 := emb_unit p k hbU
    rw [map_natCast] at hb1
    rw [hab, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_p, hb1, mul_one]
  have hi' : (i : VF p k) = -(n : VF p k) := by
    rw [← Int.cast_natCast (R := VF p k), hni, Int.cast_neg, neg_neg]
  constructor
  · rw [norm_inv, hi', norm_neg, hnorm, ← inv_pow, inv_inv]
    exact_mod_cast (show p^m ≤ n by exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨b, hab⟩)
  · intro hzero
    rw [hi', neg_eq_zero] at hzero
    rw [hzero, norm_zero] at hnorm
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    exact (ne_of_gt (by positivity : 0 < ((p : ℝ)⁻¹)^m)) hnorm.symm
lemma normalized_bounds (E : Polynomial (WittVector p k)) (hd : 0 < E.natDegree)
    (hE : E.IsEisensteinAt (Ideal.span {(p : WittVector p k)})) :
    let Q := (normalizedE p k E).map (toV p k).toRingHom
    Q.coeff 0 = 1 ∧ ∀ j, ‖(p : VF p k) * Q.coeff j‖ ≤ 1 := by
  dsimp only
  have h0 : E.coeff 0 ≠ 0 := by
    intro hz; exact hE.notMem (hz ▸ Ideal.zero_mem _)
  obtain ⟨m, u, hu⟩ := WittVector.exists_eq_pow_p_mul' (E.coeff 0) h0
  have hn : ‖emb p k (E.coeff 0)‖ = ((p : ℝ)⁻¹)^m := by
    nth_rw 1 [hu]
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_p, emb_unit p k u.isUnit, mul_one]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp' : 0 < (p : ℝ)⁻¹ := by positivity
  have hp'' : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have ho : ‖emb p k (E.coeff 0)‖ ≤ ((p : ℝ)⁻¹)^1 := (norm_le_pow p k _ 1).2 (by simpa using hE.mem hd)
  have ht : ¬ ‖emb p k (E.coeff 0)‖ ≤ ((p : ℝ)⁻¹)^2 := fun h => hE.notMem ((norm_le_pow p k _ 2).1 h)
  have hm : m = 1 := by
    apply le_antisymm
    · by_contra! hh
      exact ht (hn ▸ pow_le_pow_of_le_one hp'.le hp''.le (by omega))
    · by_contra! hh
      have hh' : m = 0 := by omega
      rw [hn, hh', pow_zero, pow_one] at ho
      exact (not_le.mpr hp'') ho
  rw [hm, pow_one] at hn
  have he (j : ℕ) : ((normalizedE p k E).map (toV p k).toRingHom).coeff j =
      (emb p k (E.coeff 0))⁻¹ * emb p k (E.coeff j) := by
    simp [normalizedE, emb]
  constructor
  · rw [he, inv_mul_cancel₀ (fun hz => h0 (emb_inj p k (hz.trans (map_zero _).symm)))]
  · intro j
    rw [he, norm_mul, norm_mul, norm_inv, hn, norm_p, ← mul_assoc, inv_inv,
      inv_mul_cancel₀ hp0.ne', one_mul]
    exact emb_le_one p k _
end

section
variable {K : Type*} [NormedField K]
def WB (r : ℝ) (f : ℤ → K) (C : ℝ) : Prop := ∀ i, ‖f i‖ * r ^ i ≤ C
def WS (r : ℝ) (s : Set ℤ) (C : ℝ) (f : ℤ → K) : Prop := WB r f C ∧ ∀ i ∉ s, f i = 0
noncomputable def FOp (p D : ℕ) (σ : K →+* K) (c : ℕ → K) (g : ℤ → K) (i : ℤ) : K :=
  ∑ j ∈ Finset.range D, c j * (if (p : ℤ) ∣ i - (j : ℤ) then σ (g ((i-j)/(p : ℤ))) else 0)
lemma fop_sub (p D : ℕ) (σ : K →+* K) (c : ℕ → K) (g h : ℤ → K) :
    FOp p D σ c (g - h) = FOp p D σ c g - FOp p D σ c h := by
  funext i
  simp only [FOp, Pi.sub_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp [mul_sub]
lemma wbound_exists (r : ℝ) (f : ℤ → K)
    (ht : Tendsto (fun i => ‖f i‖ * r^i) atTop (𝓝 0)) (hb : Tendsto (fun i => ‖f i‖ * r^i) atBot (𝓝 0)) :
    ∃ C ≥ 0, WB r f C := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (ht.eventually_lt_const zero_lt_one)
  obtain ⟨m, hm⟩ := eventually_atBot.mp (hb.eventually_lt_const zero_lt_one)
  let w : ℤ → ℝ := fun i => ‖f i‖ * r^i
  let s := insert 0 (Finset.Icc m n)
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image s w (by simp [s])
  refine ⟨max 1 (w i), zero_le_one.trans (le_max_left _ _), fun j => ?_⟩
  by_cases hj : j ∈ s
  · exact (hmax j hj).trans (le_max_right _ _)
  have hj' : ¬ (m ≤ j ∧ j ≤ n) := fun h => hj (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr h))
  have hw : w j ≤ 1 := by
    by_cases hh : n ≤ j
    · exact (hn j hh).le
    · exact (hm j (by omega)).le
  exact hw.trans (le_max_left _ _)
lemma pull_grow {r s C : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hC : 0 ≤ C) {z : ℤ → K}
    (hz : WS r (Iio 0) C z) : WB s z C := by
  intro i
  by_cases hi : i < 0
  · refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (hz.1 i)
    rw [← Real.rpow_intCast, ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_nonpos hr hrs (by exact_mod_cast hi.le)
  · simp [hz.2 i hi, hC]
lemma toNat_tendsto : Tendsto Int.toNat atTop atTop := by
  refine tendsto_atTop.2 fun n => eventually_atTop.2 ⟨(n : ℤ), fun i hi => ?_⟩
  omega
lemma negNat_tendsto : Tendsto (fun i : ℤ => (-i).toNat) atBot atTop := by
  refine tendsto_atTop.2 fun n => eventually_atBot.2 ⟨-(n : ℤ), fun i hi => ?_⟩
  omega
lemma top_of_bound {r s C : ℝ} (hr : 0 < r) (hrs : r < s) {x : ℤ → K} (hx : WB s x C) :
    Tendsto (fun i : ℤ => ‖x i‖ * r^i) atTop (𝓝 0) := by
  have hs := hr.trans hrs
  have hgeom := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ r/s) ((div_lt_one hs).2 hrs)).const_mul C).comp toNat_tendsto
  apply squeeze_zero' (Eventually.of_forall fun i => by positivity) _ (by simpa using hgeom)
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with i hi
  have he : r^i = s^i * (r/s)^i.toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hi, ← mul_zpow]; congr 1; field_simp
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hx i) (by positivity)
lemma integrated_tail {r s C : ℝ} (hr : 0 < r) (hrs : r < s) (hC : 0 ≤ C) {z : ℤ → K}
    (hz : WS r (Iio 0) C z) (hcast : ∀ i : ℤ, i < 0 → ‖(i : K)⁻¹‖ ≤ (-i : ℤ).toNat)
    (y : ℤ → K) (hy : ∀ i, y i = -(z i / (i : K))) :
    Tendsto (fun i : ℤ => ‖y i‖ * s^i) atBot (𝓝 0) := by
  have hs := hr.trans hrs
  have hq : ‖r/s‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact (div_lt_one hs).2 hrs
  have hsum := (hasSum_coe_mul_geometric_of_norm_lt_one hq).summable.tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at hsum
  have h := (hsum.const_mul C).comp negNat_tendsto
  apply squeeze_zero' (Eventually.of_forall fun i => by positivity) _ (by simpa using h)
  filter_upwards [eventually_lt_atBot (0 : ℤ)] with i hi
  have he : s^i = r^i * (r/s)^(-i).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, ← inv_zpow, ← mul_zpow]; congr 1; field_simp
  rw [hy, norm_neg, div_eq_mul_inv, norm_mul, he, mul_mul_mul_comm]
  exact mul_le_mul (hz.1 i) (mul_le_mul_of_nonneg_right (hcast i hi) (by positivity)) (by positivity) hC
lemma regularRadius (a : ℕ → K) {r₀ : ℝ} (hr : r₀ < 1) :
    ∃ r ∈ Ioo (max r₀ 0) 1, ∀ j l : ℕ, j ≠ l → a j ≠ 0 → a l ≠ 0 → ‖a j‖ * r^j ≠ ‖a l‖ * r^l := by
  let bad (j l : ℕ) := {r : ℝ | 0 < r ∧ j < l ∧ a j ≠ 0 ∧ a l ≠ 0 ∧ ‖a j‖ * r^j = ‖a l‖ * r^l}
  have hb (j l : ℕ) : (bad j l).Subsingleton := by
    rintro x ⟨hx, hjl, hj, hl, hxe⟩ y ⟨hy, _, _, _, hye⟩
    have hE (r : ℝ) (hr : 0 < r) (he : ‖a j‖ * r^j = ‖a l‖ * r^l) : ‖a j‖ / ‖a l‖ = r^(l-j) := by
      rw [div_eq_iff (norm_ne_zero_iff.mpr hl), mul_comm _ ‖a l‖]
      apply mul_right_cancel₀ (pow_ne_zero j hr.ne')
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hjl.le]
      exact he
    have he := (hE x hx hxe).symm.trans (hE y hy hye)
    exact (pow_left_inj₀ hx.le hy.le (Nat.sub_ne_zero_of_lt hjl)).mp he
  have hc : (⋃ j, ⋃ l, bad j l).Countable := countable_iUnion fun j => countable_iUnion fun l => (hb j l).countable
  have hn : ¬ (Ioo (max r₀ 0) (1 : ℝ)).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff]
    exact not_le.mpr (max_lt hr zero_lt_one)
  obtain ⟨r, hri, hrb⟩ := not_subset.mp (fun h => hn (hc.mono h))
  have h0 : 0 < r := (le_max_right ..).trans_lt hri.1
  refine ⟨r, hri, fun j l hjl hj hl h => hrb ?_⟩
  rcases lt_or_gt_of_ne hjl with hlt | hlt
  · exact mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨l, h0, hlt, hj, hl, h⟩⟩
  · exact mem_iUnion.2 ⟨l, mem_iUnion.2 ⟨j, h0, hlt, hl, hj, h.symm⟩⟩
lemma dominantCoeff (a : ℕ → K) {r : ℝ} (ha0 : a 0 = 1)
    (ha : Tendsto (fun j : ℕ => ‖a j‖ * r^j) atTop (𝓝 0))
    (hneq : ∀ j l : ℕ, j ≠ l → a j ≠ 0 → a l ≠ 0 → ‖a j‖ * r^j ≠ ‖a l‖ * r^l) :
    ∃ d : ℕ, ∃ M : ℝ, a d ≠ 0 ∧ 0 ≤ M ∧ M < ‖a d‖ * r^d ∧
      ∀ j : ℕ, j ≠ d → ‖a j‖ * r^j ≤ M := by
  let w : ℕ → ℝ := fun j => ‖a j‖ * r^j
  have w0 : w 0 = 1 := by simp [w, ha0]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ha.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num))
  have hN₀ : 0 < N := by by_contra! h; have := hN 0 h; change w 0 < _ at this; rw [w0] at this; norm_num at this
  have hfin : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr hN₀⟩
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image _ w hfin
  have h1 : 1 ≤ w d := w0 ▸ hmax 0 (Finset.mem_range.mpr hN₀)
  have hd₀ : a d ≠ 0 := by intro he; norm_num [w, he] at h1
  let s := (Finset.range N).erase d ∪ {N}
  obtain ⟨e, he, hemax⟩ := Finset.exists_max_image s w (by simp [s])
  refine ⟨d, max (1/2) (w e), hd₀, le_trans (by norm_num : (0:ℝ) ≤ 1/2) (le_max_left _ _), ?_, ?_⟩
  · apply max_lt (lt_of_lt_of_le (by norm_num) h1)
    simp only [s, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at he
    rcases he with ⟨hed, he⟩ | rfl
    · by_cases he₀ : a e = 0
      · simp [w, he₀]; exact zero_lt_one.trans_le h1
      · exact lt_of_le_of_ne (hmax e he) (hneq e d hed he₀ hd₀)
    · exact (hN _ le_rfl).trans (lt_of_lt_of_le (by norm_num) h1)
  · intro j hj
    by_cases hjN : j < N
    · exact (hemax j (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_range.mpr hjN⟩))).trans (le_max_right _ _)
    · exact (hN j (by omega)).le.trans (le_max_left _ _)
lemma bound_nat (w : ℕ → ℝ) (h : Tendsto w atTop (𝓝 0)) : ∃ C, ∀ n, w n ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually_lt_const zero_lt_one)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.range (N+1)) w ⟨0, by simp⟩
  refine ⟨max 1 (w j), fun n => ?_⟩
  by_cases hn : n < N+1
  · exact (hj n (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
  · exact (hN n (by omega)).le.trans (le_max_left _ _)

variable [IsUltrametricDist K]
def PB (r : ℝ) (P : Polynomial K) (A : ℝ) : Prop := ∀ n : ℕ, ‖P.coeff n‖ * r ^ n ≤ A
lemma pb_mul {r A B : ℝ} (hr : 0 < r) (hAB : 0 ≤ A*B) {P Q : Polynomial K} (hP : PB r P A) (hQ : PB r Q B) :
    PB r (P*Q) (A*B) := by
  intro n
  rw [Polynomial.coeff_mul]
  apply (le_div_iff₀ (pow_pos hr n)).mp
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i hi
  have hh : i.1 + i.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
  rw [le_div_iff₀ (pow_pos hr n), ← hh, pow_add, norm_mul, mul_mul_mul_comm]
  have hA : 0 ≤ A := (by positivity : 0 ≤ ‖P.coeff 0‖ * r^0).trans (hP 0)
  exact mul_le_mul (hP _) (hQ _) (by positivity) hA
lemma lambda_analytic (p : ℕ) (hp : 1 < p) (σ : K →+* K) (hσ : ∀ x, ‖σ x‖ = ‖x‖)
    (Q : Polynomial K) (hQ : Q.coeff 0 = 1) (C : ℝ) (hC : 1 ≤ C) (hQc : ∀ n, ‖Q.coeff n‖ ≤ C) :
    let a := fun n : ℕ => (∏ j ∈ Finset.range (n+1), (polyPhi p σ)^[j] Q).coeff n
    a 0 = 1 ∧ ∀ r : ℝ, 0 < r → r < 1 → Tendsto (fun n : ℕ => ‖a n‖ * r^n) atTop (𝓝 0) := by
  dsimp only
  constructor
  · simpa using hQ
  intro r hr hr1
  obtain ⟨s, hrs, hs1⟩ := exists_between hr1
  have hs : 0 < s := hr.trans hrs
  let P := fun j => (polyPhi p σ)^[j] Q
  have hP (j : ℕ) : (P j).coeff 0 = 1 ∧
      (∀ n, ‖(P j).coeff n‖ ≤ C) ∧ (∀ n, 0 < n → n < p ^ j → (P j).coeff n = 0) := by
    induction j with
    | zero => exact ⟨hQ, hQc, fun n h1 h2 => by simp at h2; omega⟩
    | succ j ih =>
      have he (n : ℕ) : (P (j+1)).coeff n = if p ∣ n then σ ((P j).coeff (n/p)) else 0 := by
        simp [P, Function.iterate_succ_apply', polyPhi, Polynomial.coeff_expand (by omega : 0 < p)]
      refine ⟨by simp [he, ih.1], ?_, ?_⟩
      · intro n
        rw [he]; split
        · rw [hσ]; exact ih.2.1 _
        · simpa using (zero_le_one.trans hC)
      · intro n hn hn'
        rw [he]; split
        · rename_i hdiv
          obtain ⟨m, rfl⟩ := hdiv
          rw [Nat.mul_div_cancel_left _ (by omega : 0 < p), ih.2.2, map_zero]
          · by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hn
          · rw [pow_succ'] at hn'
            exact Nat.lt_of_mul_lt_mul_left hn'
        · rfl
  have hCs : Tendsto (fun n : ℕ => C * s^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs.le hs1).const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hCs.eventually_lt_const zero_lt_one)
  have hpj (j : ℕ) : j ≤ p ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ]; nlinarith [Nat.one_le_pow j p (by omega), hp]
  have hB (j : ℕ) : PB s (P j) (if j < N then C else 1) := by
    intro n
    split
    · exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hs.le hs1.le) (norm_nonneg _)).trans (by simpa using (hP j).2.1 n)
    · rename_i hj
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [(hP j).1]
      by_cases hnp : n < p ^ j
      · simp [(hP j).2.2 n hn hnp]
      · exact ((mul_le_mul_of_nonneg_right ((hP j).2.1 n) (pow_nonneg hs.le n)).trans_lt (hN n (by have := hpj j; omega))).le
  have hprod (m : ℕ) : PB s (∏ j ∈ Finset.range m, P j) (C ^ min m N) := by
    induction m with
    | zero => intro n; cases n <;> simp [Polynomial.coeff_one]
    | succ m ihm =>
      rw [Finset.prod_range_succ]
      by_cases hm : m < N
      · have he : min (m+1) N = m+1 := min_eq_left (by omega)
        rw [he, pow_succ]
        have hb := hB m
        rw [if_pos hm] at hb
        exact pb_mul hs (by positivity) (by simpa only [min_eq_left hm.le] using ihm) hb
      · have he : min (m+1) N = N := min_eq_right (by omega)
        rw [he, ← mul_one (C^N)]
        have hb := hB m
        rw [if_neg hm] at hb
        exact pb_mul hs (by positivity) (by simpa only [min_eq_right (le_of_not_gt hm)] using ihm) hb
  have hh (n : ℕ) : ‖(∏ j ∈ Finset.range (n+1), P j).coeff n‖ * r^n ≤ C^N * (r/s)^n := by
    rw [show r^n = s^n * (r/s)^n by rw [← mul_pow]; congr 1; field_simp]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hprod (n+1) n).trans (pow_le_pow_right₀ hC (min_le_right _ _))) (by positivity)
  apply squeeze_zero (fun n => by positivity) hh
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ r/s) ((div_lt_one hs).2 hrs)).const_mul (C^N)

lemma wsub {r C : ℝ} (hr : 0 < r) {f g : ℤ → K}
    (hf : WB r f C) (hg : WB r g C) : WB r (f - g) C := by
  intro i
  change ‖f i - g i‖ * r ^ i ≤ C
  calc
    _ ≤ max ‖f i‖ ‖g i‖ * r ^ i := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max (f i) (-g i)
    _ ≤ C := by rw [max_mul_of_nonneg _ _ (by positivity)]; exact max_le (hf i) (hg i)
lemma fop_contract (p D : ℕ) (hp : 1 < p) (σ : K →+* K) (hσ : ∀ x, ‖σ x‖ = ‖x‖) (c : ℕ → K)
    (hc : ∀ j, ‖c j‖ ≤ 1) {r C : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hC : 0 ≤ C)
    {g : ℤ → K} (hg : WS r (Ici 0) C g) :
    WS r (Ici 0) (max r ‖c 0‖ * C) (FOp p D σ c g) := by
  have hmax : 0 ≤ max r ‖c 0‖ * C := mul_nonneg ((le_max_left _ _).trans' hr.le) hC
  have aux (i : ℤ) (j : ℕ) (hd : (p : ℤ) ∣ i - (j : ℤ)) :
      (p : ℤ) * ((i-j) / (p : ℤ)) = i-j := Int.mul_ediv_cancel' hd
  constructor
  · intro i
    unfold FOp
    apply (le_div_iff₀ (zpow_pos hr i)).mp
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro j _
    split
    · rename_i hdiv
      let m : ℤ := (i-j)/(p : ℤ)
      have hmod : (p : ℤ) * m = i-j := aux i j hdiv
      have hp' : (1 : ℤ) < p := by exact_mod_cast hp
      by_cases hneg : m < 0
      · rw [hg.2 m (not_le.mpr hneg), map_zero, mul_zero, norm_zero]
        positivity
      have hm : 0 ≤ m := le_of_not_gt hneg
      have hhpow : r^i = r^(i-m) * r^m := by rw [← zpow_add₀ hr.ne', sub_add_cancel]
      rw [norm_mul, hσ, le_div_iff₀ (zpow_pos hr i), hhpow, mul_mul_mul_comm]
      have hhi : i = 0 ∨ 1 ≤ i-m := by
        have hmul : 2*m ≤ (p : ℤ)*m := mul_le_mul_of_nonneg_right (by omega) hm
        omega
      have hc' : ‖c j‖ * r^(i-m) ≤ max r ‖c 0‖ := by
        rcases hhi with h0 | h1
        · have hmul : 0 ≤ (p : ℤ)*m := by positivity
          have hj : j = 0 := by omega
          subst j
          have hm0 : m = 0 := by
            rw [h0, Int.natCast_zero, sub_zero, mul_eq_zero] at hmod
            exact hmod.resolve_left (by omega)
          simp [h0, hm0]
        · have hpow : r^(i-m) ≤ r := by
            have ht : r^(i-m) ≤ r^(1:ℤ) := (zpow_le_zpow_iff_right_of_lt_one₀ hr hr₁).2 h1
            simpa using ht
          exact (mul_le_mul (hc _) hpow (by positivity) zero_le_one).trans (by simp)
      exact mul_le_mul hc' (hg.1 m) (by positivity) (by positivity)
    · rw [mul_zero, norm_zero]
      positivity
  · intro i hi
    have hi' : i < 0 := lt_of_not_ge hi
    unfold FOp
    apply Finset.sum_eq_zero
    intro j _
    split
    · rename_i hdiv
      have h := aux i j hdiv
      have hm : (i - (j : ℤ))/(p : ℤ) < 0 := by
        by_contra! hm
        have : 0 ≤ (p : ℤ) * ((i-(j : ℤ))/(p : ℤ)) := by positivity
        omega
      rw [hg.2 _ (not_le.mpr hm), map_zero, mul_zero]
    · simp

variable [CompleteSpace K]
lemma fixedWeighted {r q C : ℝ} (hr : 0 < r) (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hC : 0 ≤ C)
    {s : Set ℤ} (T : (ℤ → K) → ℤ → K)
    (hT : ∀ f, WS r s C f → WS r s C (T f))
    (hLip : ∀ f g, WS r s C f → WS r s C g → ∀ D, 0 ≤ D → WB r (f - g) D → WB r (T f - T g) (q * D)) :
    ∃ z, WS r s C z ∧ T z = z ∧ ∀ i, Tendsto (fun n : ℕ => (T^[n] 0) i) atTop (𝓝 (z i)) := by
  let u : ℕ → ℤ → K := fun n => T^[n] 0
  have hu' (n : ℕ) : u (n+1) = T (u n) := Function.iterate_succ_apply' T n 0
  have hu (n : ℕ) : WS r s C (u n) := by
    induction n with
    | zero => exact ⟨by intro i; simpa [u] using hC, by simp [u]⟩
    | succ n ih => rw [hu']; exact hT _ ih
  have hd (n : ℕ) : WB r (u (n+1) - u n) (q^n * C) := by
    induction n with
    | zero => simpa using wsub hr (hu 1).1 (hu 0).1
    | succ n ih =>
      have hh := hLip _ _ (hu (n+1)) (hu n) _ (by positivity) ih
      rw [← hu' (n+1), ← hu' n] at hh
      rw [pow_succ', mul_assoc]
      exact hh
  have hx (i : ℤ) : ∃ z : K, Tendsto (fun n => u n i) atTop (𝓝 z) := by
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_le_geometric q (C / r ^ i) hq₁
    intro n
    rw [dist_comm, dist_eq_norm, show C / r^i * q^n = (q^n * C) / r^i by ring]
    exact (le_div_iff₀ (zpow_pos hr i)).2 (hd n i)
  choose z hz using hx
  have hzS : WS r s C z := by
    refine ⟨?_, ?_⟩
    · intro i
      exact le_of_tendsto ((hz i).norm.mul_const _) (Eventually.of_forall (fun n => (hu n).1 i))
    · intro i hi
      exact tendsto_nhds_unique (hz i) (by simp [(fun n => (hu n).2 i hi)])
  have hh (n m : ℕ) : WB r (u (n+m) - u n) (q^n*C) := by
    induction m with
    | zero => simpa [WB] using (show 0 ≤ q^n*C by positivity)
    | succ m ih =>
      intro i
      have hdm := hd (n+m) i
      have hq : q^(n+m)*C ≤ q^n*C := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hq₀ hq₁.le (by omega)) hC
      have hdiff := IsUltrametricDist.norm_add_le_max (u (n+(m+1)) i - u (n+m) i) (u (n+m) i - u n i)
      rw [sub_add_sub_cancel] at hdiff
      refine (mul_le_mul_of_nonneg_right hdiff (zpow_pos hr i).le).trans ?_
      rw [max_mul_of_nonneg _ _ (zpow_pos hr i).le]
      exact max_le (hdm.trans hq) (ih i)
  have hzu (n : ℕ) : WB r (z - u n) (q^n * C) := by
    intro i
    have ht : Tendsto (fun m : ℕ => n + m) atTop atTop := by simpa [add_comm] using (tendsto_add_atTop_nat n)
    exact le_of_tendsto ((((hz i).comp ht).sub_const _).norm.mul_const _) (Eventually.of_forall (fun m => hh n m i))
  refine ⟨z, hzS, funext fun i => ?_, hz⟩
  symm
  apply tendsto_nhds_unique (f := fun n => u (n+1) i) ((hz i).comp (tendsto_add_atTop_nat 1))
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) (g := fun n : ℕ => q * (q^n*C) / r ^ i)
  · intro n
    rw [dist_comm, dist_eq_norm, hu' n]
    exact (le_div_iff₀ (zpow_pos hr i)).2 (hLip _ _ hzS (hu n) _ (by positivity) (hzu n) i)
  · simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).mul_const C).const_mul q).div_const (r^i)
lemma summable_null (g : ℕ → K) (h : Tendsto (fun j => ‖g j‖) atTop (𝓝 0)) :
    Summable g := by
  apply (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero _).2
  rw [Nat.cofinite_eq_atTop]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr h
noncomputable def conv (a : ℕ → K) (f : ℤ → K) (i : ℤ) := ∑' j : ℕ, a j * f (i-j)
lemma conv_bound {r A C : ℝ} (hr : 0 < r) {a : ℕ → K} {f : ℤ → K}
    (hC : 0 ≤ C) (ha : ∀ j, ‖a j‖ * r ^ j ≤ A) (hf : WB r f C)
    (hlim : Tendsto (fun j : ℕ => ‖a j‖ * r ^ j) atTop (𝓝 0)) (i : ℤ) :
    Summable (fun j : ℕ => a j * f (i - j)) ∧ ‖conv a f i‖ * r ^ i ≤ A * C := by
  have w (j : ℕ) : ‖a j * f (i - j)‖ * r ^ i ≤ (‖a j‖ * r ^ j) * C := by
    have he : r ^ i = r ^ (j : ℤ) * r ^ (i - j : ℤ) := by
      rw [← zpow_add₀ hr.ne']; congr 1; omega
    rw [norm_mul, he, zpow_natCast, mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left (hf _) (by positivity)
  have hw (j : ℕ) : ‖a j * f (i - j)‖ ≤ (‖a j‖ * r ^ j) * C / r ^ i :=
    (le_div_iff₀ (zpow_pos hr _)).2 (w j)
  refine ⟨summable_null _ (squeeze_zero (fun _ => norm_nonneg _) hw ?_), ?_⟩
  · simpa using (hlim.mul_const C).div_const (r ^ i)
  · apply (le_div_iff₀ (zpow_pos hr _)).1
    apply IsUltrametricDist.norm_tsum_le_of_forall_le
    intro j
    exact (hw j).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (ha j) hC) (by positivity))
lemma negative_solve {r F M : ℝ} (hr : 0 < r) (hF : 0 ≤ F) (hM : 0 ≤ M)
    (a : ℕ → K) (f : ℤ → K) (hf : WB r f F) (d : ℕ) (hd : a d ≠ 0)
    (hMd : M < ‖a d‖ * r^d) (hM' : ∀ j, j ≠ d → ‖a j‖ * r^j ≤ M)
    (ha : Tendsto (fun j : ℕ => ‖a j‖ * r^j) atTop (𝓝 0)) :
    ∃ z : ℤ → K, WS r (Iio 0) (F / (‖a d‖ * r^d)) z ∧ ∀ i < 0, conv a z i = f i := by
  let B := ‖a d‖ * r^d
  have hB : 0 < B := mul_pos (norm_pos_iff.mpr hd) (pow_pos hr _)
  have hC : 0 ≤ F/B := div_nonneg hF hB.le
  let b (j : ℕ) := if j = d then 0 else a j
  have hb : ∀ j, ‖b j‖ * r^j ≤ M := by intro j; by_cases hj : j = d <;> simp [b, hj, hM, hM']
  have hblim : Tendsto (fun j : ℕ => ‖b j‖ * r^j) atTop (𝓝 0) := by
    apply ha.congr'
    filter_upwards [eventually_gt_atTop d] with j hj
    simp [b, hj.ne']
  let I (g : ℤ → K) (i : ℤ) := if i + (d : ℤ) < 0 then g (i+d) / a d else 0
  have hI (g : ℤ → K) (G : ℝ) (hG : 0 ≤ G) (hg : WB r g G) : WS r (Iio 0) (G/B) (I g) := by
    constructor
    · intro i
      dsimp [I]
      split
      · rw [norm_div, le_div_iff₀ hB]
        have hco : r ^ (i + (d : ℤ)) = r^i * r^d := by rw [zpow_add₀ hr.ne', zpow_natCast]
        calc
          ‖g (i+d)‖ / ‖a d‖ * r^i * B = ‖g (i+d)‖ * r ^ (i + (d : ℤ)) := by
            rw [hco]; dsimp [B]; field_simp
          _ ≤ G := hg _
      · simpa using div_nonneg hG hB.le
    · intro i hi
      change ¬i < 0 at hi
      simp [I, show ¬ i + (d : ℤ) < 0 by omega]
  let T (g : ℤ → K) := I (f - conv b g)
  have hmc : M * (F/B) ≤ F := by
    rw [← mul_div_assoc, div_le_iff₀ hB]
    exact mul_le_mul_of_nonneg_right hMd.le hF |>.trans_eq (mul_comm _ _)
  have hLip (g t : ℤ → K) (hg : WS r (Iio 0) (F/B) g) (ht : WS r (Iio 0) (F/B) t)
      (D : ℝ) (hD : 0 ≤ D) (hgt : WB r (g-t) D) : WB r (T g - T t) (M/B*D) := by
    have huv (i : ℤ) : conv b (t - g) i = conv b t i - conv b g i := by
      have hs := ((conv_bound hr hC hb ht.1 hblim i).1.hasSum.sub (conv_bound hr hC hb hg.1 hblim i).1.hasSum)
      have hsa : HasSum (fun j : ℕ => b j * (t-g) (i-j)) (conv b t i - conv b g i) :=
        hs.congr_fun (fun j => by simp [Pi.sub_apply, mul_sub])
      exact hsa.tsum_eq
    have htgb : WB r (t - g) D := by
      intro i
      simpa only [Pi.sub_apply, norm_sub_rev] using hgt i
    have hbnd := (hI (conv b (t-g)) (M*D) (mul_nonneg hM hD)
      (fun i => (conv_bound hr hD hb htgb hblim i).2)).1
    have he : T g - T t = I (conv b (t-g)) := by
      funext i
      simp only [T, I, Pi.sub_apply, huv]
      split <;> simp [sub_div]
    rw [he, show M/B*D = (M*D)/B by ring]
    exact hbnd
  obtain ⟨z, hz, hfix, _⟩ := fixedWeighted hr (div_nonneg hM hB.le) ((div_lt_one hB).2 hMd)
    hC T (s := Iio 0) (fun g hg => hI _ _ hF (wsub hr hf (fun i => ((conv_bound hr hC hb hg.1 hblim i).2).trans hmc))) hLip
  refine ⟨z, hz, ?_⟩
  intro i hi
  have h := congrFun hfix (i - (d : ℤ))
  simp only [T, I, sub_add_cancel, if_pos hi, Pi.sub_apply] at h
  have hh := (div_eq_iff hd).mp h
  have hs := (conv_bound hr hC hb hz.1 hblim i).1.hasSum
  have he : HasSum (fun j : ℕ => a j * z (i-j)) (conv b z i + a d * z (i-d)) :=
    (hs.add (hasSum_ite_eq d (a d * z (i-d)))).congr_fun (fun j => by by_cases hj : j = d <;> simp [b, hj])
  change (∑' j : ℕ, a j * z (i-j)) = _
  rw [he.tsum_eq, mul_comm (a d), ← hh]; abel
lemma positive_solve (base : ℝ) (hb : 0 < base) (hb1 : base < 1)
    (A : (ℤ → K) → (ℤ → K)) (q : ℝ → ℝ) (hA : ∀ g h, A (g-h) = A g - A h)
    (hq : ∀ r ∈ Ioo base 1, 0 ≤ q r ∧ q r < 1)
    (hcontract : ∀ r ∈ Ioo base 1, ∀ C ≥ 0, ∀ g, WS r (Ici 0) C g → WS r (Ici 0) (q r * C) (A g))
    (g : ℤ → K) (hg₀ : ∀ i < 0, g i = 0) (hg : ∀ r ∈ Ioo base 1, ∃ C ≥ 0, WB r g C) :
    ∃ x : ℤ → K, A x - x = g ∧ (∀ i < 0, x i = 0) ∧ ∀ r ∈ Ioo base 1, ∃ C ≥ 0, WB r x C := by
  let T (f : ℤ → K) := A f - g
  have solve (r : ℝ) (hr : r ∈ Ioo base 1) :
      ∃ C ≥ 0, ∃ x, WS r (Ici 0) C x ∧ T x = x ∧ ∀ i, Tendsto (fun n : ℕ => (T^[n] 0) i) atTop (𝓝 (x i)) := by
    obtain ⟨C, hC, hW⟩ := hg r hr
    have hs : 0 < r := hb.trans hr.1
    refine ⟨C, hC, fixedWeighted hs (hq r hr).1 (hq r hr).2 hC T ?_ ?_⟩
    · intro f hf
      have ha := hcontract r hr C hC f hf
      refine ⟨wsub hs (fun i => (ha.1 i).trans ?_) hW, ?_⟩
      · exact mul_le_of_le_one_left hC (hq r hr).2.le
      · intro i hi
        simp [T, ha.2 i hi, hg₀ _ (lt_of_not_ge hi)]
    · intro f f' hfs hfs' D hD hfd
      have ha := hcontract r hr D hD (f-f') ⟨hfd, fun i hi => by simp [hfs.2 i hi, hfs'.2 i hi]⟩
      have he : T f - T f' = A (f-f') := by rw [hA]; dsimp [T]; abel
      rw [he]; exact ha.1
  obtain ⟨r, hr⟩ := nonempty_Ioo.mpr hb1
  obtain ⟨C, hC, x, hx, hfix, hlim⟩ := solve r hr
  refine ⟨x, ?_, fun i hi => hx.2 _ (not_le.mpr hi), ?_⟩
  · have hfx : A x - g = x := hfix
    rw [sub_eq_iff_eq_add] at hfx
    rw [hfx, add_sub_cancel_left]
  · intro s hs
    obtain ⟨D, hD, y, hy, _, hyl⟩ := solve s hs
    have he : x = y := funext fun i => tendsto_nhds_unique (hlim i) (hyl i)
    exact ⟨D, hD, he ▸ hy.1⟩
end

section
variable (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
lemma sigma_apply (a : Coeff p k) : sigma p k (toV p k a) = toV p k (WittVector.FractionRing.frobeniusRingHom p k a) := by simp [sigma]
lemma transport_lambda (Q : Polynomial (Coeff p k)) (n : ℕ) :
    toV p k (lambdaCoeff p k Q n) = (∏ j ∈ Finset.range (n+1), (polyPhi p (sigma p k))^[j] (Q.map (toV p k).toRingHom)).coeff n := by
  let σ := WittVector.FractionRing.frobeniusRingHom p k
  have hs : (toV p k).toRingHom.comp σ = (sigma p k).comp (toV p k).toRingHom := by
    ext x
    exact (sigma_apply p k x).symm
  have h (j : ℕ) : ((polyPhi p σ)^[j] Q).map (toV p k).toRingHom =
      (polyPhi p (sigma p k))^[j] (Q.map (toV p k).toRingHom) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [Function.iterate_succ_apply', polyPhi, Polynomial.map_expand, Polynomial.map_map] at *
      rw [hs, ← Polynomial.map_map, ih]
  dsimp only [lambdaCoeff]
  rw [show (fun P : Polynomial (Coeff p k) => (P.map σ).comp (Polynomial.X^p)) = polyPhi p σ from
    funext fun P => (Polynomial.expand_eq_comp_X_pow p (f := P.map σ)).symm]
  simp only [← RingEquiv.coe_toRingHom, ← Polynomial.coeff_map, Polynomial.map_prod]
  congr 1
  exact Finset.prod_congr rfl (fun j _ => h j)
lemma transport_fop (Q : Polynomial (Coeff p k)) (x : ℤ → VF p k) (i : ℤ) :
    toV p k (cPhiSubCoeff p k Q (fun m => (toV p k).symm (x m)) i) =
      FOp p (Q.natDegree+1) (sigma p k) (fun n => (p : VF p k) * toV p k (Q.coeff n)) x i - x i := by
  unfold cPhiSubCoeff FOp
  simp only [map_sub, map_mul, map_natCast, RingEquiv.apply_symm_apply, map_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc]
  congr 1
  unfold phiCoeff
  split <;> simp [sigma]
lemma largerInner (s : ℝ) (hs : 0 < s) (hs1 : s < 1) : ∃ t > (0 : ℝ), s < (p : ℝ) ^ (-t) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  let r := (s+1)/2
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hrs : s < r := by dsimp [r]; linarith
  let t := -Real.log r / Real.log p
  refine ⟨t, div_pos (neg_pos.mpr (Real.log_neg hr0 hr1)) (Real.log_pos hp1), ?_⟩
  have he : (p:ℝ)^(-t) = r := by
    rw [Real.rpow_def_of_pos hp0]
    convert Real.exp_log hr0 using 1
    dsimp [t]
    field_simp [ne_of_gt (Real.log_pos hp1)]
  exact he ▸ hrs
end
end OMA.RobbaWork

open OMA.RobbaWork
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_390160.main := by
  intro p hp k hk hc hperf E hE hd hEi f
  classical
  let Q₀ := normalizedE p k E
  let e := toV p k
  let Q := Q₀.map e.toRingHom
  let a := fun n => e (lambdaCoeff p k Q₀ n)
  let c := fun n => (p : VF p k) * e (Q₀.coeff n)
  have hb := normalized_bounds p k E hd hEi
  have hQ0 : Q.coeff 0 = 1 := hb.1
  have hQc (j : ℕ) : ‖c j‖ ≤ 1 := by
    change ‖(p : VF p k) * e.toRingHom (Q₀.coeff j)‖ ≤ 1
    exact (Polynomial.coeff_map e.toRingHom j ▸ hb.2 j)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hQb (j : ℕ) : ‖Q.coeff j‖ ≤ p := by
    have hh := hb.2 j
    change ‖(p : VF p k) * Q.coeff j‖ ≤ 1 at hh
    rw [norm_mul, norm_p, inv_mul_eq_div, div_le_iff₀ hp0, one_mul] at hh
    exact hh
  have hq := lambda_analytic p hp.out.one_lt (sigma p k) (sigma_isom p k) Q hQ0 (p : ℝ) hp1.le hQb
  have ha (j : ℕ) : a j = (∏ l ∈ Finset.range (j+1), (polyPhi p (sigma p k))^[l] Q).coeff j := transport_lambda p k Q₀ j
  have ha0 : a 0 = 1 := (ha 0).trans hq.1
  have haLim (r : ℝ) (hr : 0 < r) (hr1 : r < 1) : Tendsto (fun j : ℕ => ‖a j‖ * r^j) atTop (𝓝 0) := by
    simpa only [ha] using hq.2 r hr hr1
  let b := fun i : ℤ => e (f.val i)
  obtain ⟨t, ht, hf⟩ := f.property
  let r₀ := (p : ℝ) ^ (-t)
  have hr₀ : r₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos ht)
  have hB (r : ℝ) (hr : r₀ ≤ r) (hr1 : r < 1) : ∃ F ≥ 0, WB r b F := by
    have h := hf r ⟨hr, hr1⟩
    exact wbound_exists r b (by simpa only [b, e, norm_toV] using h.1) (by simpa only [b, e, norm_toV] using h.2)
  obtain ⟨s, hs, hreg⟩ := regularRadius a hr₀
  have hs0 : 0 < s := (le_max_right r₀ 0).trans_lt hs.1
  have hrs : r₀ < s := (le_max_left r₀ 0).trans_lt hs.1
  obtain ⟨d, M, hd₀, hM, hMd, hdom⟩ := dominantCoeff a ha0 (haLim s hs0 hs.2) hreg
  obtain ⟨F, hF, hFb⟩ := hB s hrs.le hs.2
  obtain ⟨z, hz, hneg⟩ := negative_solve hs0 hF hM a b hFb d hd₀ hMd hdom (haLim s hs0 hs.2)
  let C := F / (‖a d‖ * s^d)
  have hC : 0 ≤ C := div_nonneg hF (by positivity)
  have hconv (r : ℝ) (hss : s ≤ r) (hr : r < 1) :
      ∃ D, ∀ i : ℤ, Summable (fun j : ℕ => a j * z (i-j)) ∧ ‖conv a z i‖ * r^i ≤ D*C := by
    have hr' := hs0.trans_le hss
    obtain ⟨D, hD⟩ := bound_nat _ (haLim r hr' hr)
    exact ⟨D, fun i => conv_bound hr' hC hD (pull_grow hs0 hss hC hz) (haLim r hr' hr) i⟩
  let g := b - conv a z
  have hg₀ (i : ℤ) (hi : i < 0) : g i = 0 := by simp [g, hneg _ hi]
  have hg (r : ℝ) (hr : r ∈ Ioo s 1) : ∃ B ≥ 0, WB r g B := by
    obtain ⟨F', hF', hf'⟩ := hB r (hrs.trans hr.1).le hr.2
    obtain ⟨D, hD⟩ := hconv r hr.1.le hr.2
    refine ⟨max F' (D*C), hF'.trans (le_max_left _ _), wsub (hs0.trans hr.1) ?_ ?_⟩
    · exact fun i => (hf' i).trans (le_max_left _ _)
    · exact fun i => (hD i).2.trans (le_max_right _ _)
  let A := FOp p (Q₀.natDegree+1) (sigma p k) c
  let q := fun r : ℝ => max r ‖c 0‖
  have hc0 : ‖c 0‖ < 1 := by
    have h : c 0 = (p : VF p k) * Q.coeff 0 := by simp [c, Q]
    rw [h, hQ0, mul_one, norm_p]
    exact inv_lt_one_of_one_lt₀ hp1
  obtain ⟨x, hx, hx₀, hxB⟩ := positive_solve s hs0 hs.2 A q (fop_sub p _ _ _) (fun r hr =>
    ⟨(norm_nonneg _).trans (le_max_right _ _), max_lt hr.2 hc0⟩) (fun r hr B hB w hw =>
    fop_contract p _ hp.out.one_lt _ (sigma_isom p k) _ hQc (hs0.trans hr.1) hr.2 hB hw) g hg₀ hg
  let y : ℤ → VF p k := fun i => -(z i / (i : VF p k))
  have hy₀ (i : ℤ) (hi : 0 ≤ i) : y i = 0 := by simp [y, hz.2 i (not_lt.mpr hi)]
  have hyz (i : ℤ) : -((i : VF p k) * y i) = z i := by
    by_cases hi : i < 0
    · have hnon := (int_inverse p k i hi).2
      dsimp [y]
      rw [mul_neg, neg_neg, ← mul_div_assoc, mul_comm (i : VF p k) (z i), mul_div_cancel_right₀ _ hnon]
    · rw [hy₀ i (le_of_not_gt hi), mul_zero, neg_zero, hz.2 i hi]
  obtain ⟨t', ht', ht's⟩ := largerInner p s hs0 hs.2
  have rob (w : ℤ → VF p k) (hw : ∀ r ∈ Ioo s 1,
      Tendsto (fun i : ℤ => ‖w i‖ * r^i) atTop (𝓝 0) ∧ Tendsto (fun i : ℤ => ‖w i‖ * r^i) atBot (𝓝 0)) :
      ∃ v : Robba p k, v.val = fun i => e.symm (w i) := by
    refine ⟨⟨fun i => e.symm (w i), t', ht', fun r hr => ?_⟩, rfl⟩
    have h := hw r ⟨ht's.trans_le hr.1, hr.2⟩
    simpa only [← norm_toV, e, RingEquiv.apply_symm_apply] using h
  obtain ⟨xx, hxx⟩ := rob x (fun r hr => by
    obtain ⟨R, hR, hR1⟩ := exists_between hr.2
    obtain ⟨D, _, hxd⟩ := hxB R ⟨hr.1.trans hR, hR1⟩
    refine ⟨top_of_bound (hs0.trans hr.1) hR hxd, ?_⟩
    apply (tendsto_const_nhds : Tendsto (fun _ : ℤ => (0 : ℝ)) atBot (𝓝 0)).congr'
    filter_upwards [eventually_lt_atBot (0 : ℤ)] with i hi
    simp [hx₀ i hi])
  obtain ⟨yy, hyy⟩ := rob y (fun r hr => by
    refine ⟨?_, integrated_tail hs0 hr.1 hC hz (fun i hi => (int_inverse p k i hi).1) y (fun _ => rfl)⟩
    apply (tendsto_const_nhds : Tendsto (fun _ : ℤ => (0 : ℝ)) atTop (𝓝 0)).congr'
    filter_upwards [eventually_ge_atTop (0 : ℤ)] with i hi
    simp [hy₀ i hi])
  refine ⟨xx, yy, fun i => ?_⟩
  dsimp only
  rw [hxx, hyy]
  obtain ⟨D, hD⟩ := hconv s le_rfl hs.2
  have he : conv a z i = toV p k (f.val i) - (A x i - x i) := by
    have h := congrFun hx i
    change A x i - x i = b i - conv a z i at h
    change conv a z i = b i - (A x i - x i)
    rw [h]; abel
  change HasSum (fun j : ℕ => toV p k (-(lambdaCoeff p k Q₀ j * (↑(i - (j : ℤ)) : Coeff p k) * e.symm (y (i-j)))))
    (toV p k (f.val i - cPhiSubCoeff p k Q₀ (fun m => e.symm (x m)) i))
  rw [map_sub (toV p k), transport_fop, ← he]
  apply (hD i).1.hasSum.congr_fun
  intro j
  simp only [map_neg, map_mul, map_intCast, e, RingEquiv.apply_symm_apply]
  have hh : -(a j * (↑(i - (j : ℤ)) : VF p k) * y (i-j)) = a j * z (i-j) := by
    rw [← hyz (i-j)]
    ring
  exact hh
