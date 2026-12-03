import OMAStatements.S_mo_208707

open Filter
open scoped Topology

namespace OMA.S_mo_208707

lemma firstSampleDensity {α : Type*} [Fintype α] [Nonempty α] (m : ℕ) (hm : 0 < m)
    (P : α → Prop) [DecidablePred P] :
    ((Finset.univ.filter fun f : Fin m → α => P (f ⟨0, hm⟩)).dens : ℝ) =
      ((Finset.univ.filter P).dens : ℝ) := by
  obtain _ | m := m
  · omega
  classical
  let e : {f : Fin (m + 1) → α // P (f 0)} ≃ {x : α // P x} × (Fin m → α) :=
    { toFun := fun f => (⟨f.val 0, f.property⟩, fun i => f.val i.succ)
      invFun := fun q => ⟨Fin.cons q.1.val q.2, by simpa using q.1.property⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      right_inv := by
        rintro ⟨x, f⟩
        apply Prod.ext
        · apply Subtype.ext
          simp
        · funext i
          simp }
  have h := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype] at h
  change ((Finset.univ.filter fun f : Fin (m + 1) → α => P (f 0)).dens : ℝ) = _
  simp only [Finset.nnratCast_dens, Fintype.card_fun, Fintype.card_fin, h, pow_succ', Nat.cast_mul]
  push_cast
  rw [mul_div_mul_right _ _ (pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card α : ℝ) ≠ 0))]

lemma missingDensity (N k : ℕ) (j : Fin N) (hk : k ≤ N) :
    ((Finset.univ.filter fun a : {a : Finset (Fin N) // a.card = k} => j ∉ a.val).dens : ℝ) =
      1 - (k : ℝ) / N := by
  classical
  let S : Finset (Fin N) := Finset.univ.erase j
  let e : {a : {a : Finset (Fin N) // a.card = k} // j ∉ a.val} ≃ ↑(S.powersetCard k) :=
    { toFun := fun a => ⟨a.val.val, Finset.mem_powersetCard.mpr
        ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => a.property (h ▸ hx), Finset.mem_univ _⟩,
          a.val.property⟩⟩
      invFun := fun a => ⟨⟨a.val, (Finset.mem_powersetCard.mp a.property).2⟩,
        fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp a.property).1 h)).1 rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_coe, Finset.card_powersetCard] at h
  dsimp only [S] at h
  rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at h
  rw [Finset.nnratCast_dens, h, Fintype.card_finset_len, Fintype.card_fin]
  have hN : 0 < N := (Nat.zero_le j.val).trans_lt j.isLt
  have hb := Nat.choose_mul_succ_eq (N - 1) k
  rw [show N - 1 + 1 = N by omega] at hb
  have hbR : ((N - 1).choose k : ℝ) * N = (N.choose k : ℝ) * ((N : ℝ) - k) := by
    exact_mod_cast (show (N - 1).choose k * N = N.choose k * (N - k) from hb)
  have hc : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  field_simp
  nlinarith only [hbR]

lemma thresholdWitness (x a c : ℝ) (hc : 0 < c) (h : x < (2 : ℝ) ^ (a / c)) :
    ∃ d : ℝ, 1 < d ∧ x < (2 : ℝ) ^ (a / (c * d)) := by
  let f : ℝ → ℝ := fun d => (2 : ℝ) ^ (a / (c * d))
  have hf : ContinuousAt f 1 := by
    dsimp [f]
    simp_rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.continuous_exp.continuousAt.comp
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.div continuousAt_const (continuousAt_const.mul continuousAt_id)
    simp [hc.ne']
  have h' : x < f 1 := by simpa [f] using h
  have he : ∀ᶠ d in 𝓝 (1 : ℝ), f d ∈ Set.Ioi x := hf.eventually (Ioi_mem_nhds h')
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨1 + ε / 2, by linarith, he ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, show 1 + ε / 2 - 1 = ε / 2 by ring, abs_of_pos (by positivity)]
  linarith

lemma projSmall (N p : ℕ) (j : Fin N) (a : Finset (Fin N))
    (hj : j.val < p) (ha : j ∉ a) : (a.filter fun i => i.val < p).card < p := by
  classical
  let S := a.filter fun i => i.val < p
  have hS : S.image Fin.val ⊂ Finset.range p := by
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro h
      have hm : j.val ∈ S.image Fin.val := h.symm ▸ Finset.mem_range.mpr hj
      obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp hm
      have hij' : i = j := Fin.ext hij
      exact ha (hij' ▸ (Finset.mem_filter.mp hi).1)
  simpa [Finset.card_image_of_injective _ Fin.val_injective, S] using Finset.card_lt_card hS

lemma probBounds (s t c : ℝ) (hc : 1 < c) (n : ℕ) :
    1 - (2 : ℝ) ^ (-(n : ℝ) ^ s) ≤ projectionProbability s t c n ∧
      projectionProbability s t c n ≤ 1 := by
  classical
  let N : ℕ := 2 ^ n
  let m := Nat.floor (Real.rpow 2 (Real.rpow (n : ℝ) t))
  let k := Nat.floor (Real.rpow 2 ((n : ℝ) - Real.rpow (n : ℝ) s))
  let p := Nat.floor (Real.rpow 2 ((n : ℝ) / c))
  have hc' : 0 < c := by linarith
  have hm : 1 ≤ m := Nat.le_floor (by simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (Real.rpow_nonneg (Nat.cast_nonneg n) t))
  have hp : 1 ≤ p := Nat.le_floor (by simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (div_nonneg (Nat.cast_nonneg n) hc'.le))
  have hN : 0 < N := by dsimp [N]; positivity
  have hNR : (N : ℝ) = (2 : ℝ) ^ (n : ℝ) := by simp [N, Real.rpow_natCast]
  have hkR : (k : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) ^ s) := Nat.floor_le (Real.rpow_nonneg (by norm_num) _)
  have hkp : (k : ℝ) ≤ (N : ℝ) * (2 : ℝ) ^ (-(n : ℝ) ^ s) := by
    rw [hNR, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← sub_eq_add_neg]
    exact hkR
  have hk : k ≤ N := by
    have hh : (k : ℝ) ≤ N := by
      rw [hNR]
      exact hkR.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Real.rpow_nonneg (Nat.cast_nonneg n) s]))
    exact_mod_cast hh
  let α := {a : Finset (Fin N) // a.card = k}
  have : Nonempty α := Fintype.card_pos_iff.mp (by simpa [α] using Nat.choose_pos hk)
  let j : Fin N := ⟨0, hN⟩
  let i : Fin m := ⟨0, hm⟩
  let good : Finset (Fin m → α) := Finset.univ.filter fun v => j ∉ (v i).val
  let success : Finset (Fin m → α) := Finset.univ.filter fun v =>
    ∃ i : Fin m, ∃ d : ℝ, 1 < d ∧
      (((v i).val.filter fun j => j.val < p).card : ℝ) < Real.rpow 2 ((n : ℝ) / (c * d))
  have hmatch : projectionProbability s t c n = (success.dens : ℝ) := by
    unfold projectionProbability
    rfl
  have hgood : good ⊆ success := by
    intro v hv
    have hmiss : j ∉ (v i).val := (Finset.mem_filter.mp hv).2
    have hj : j.val < p := hp
    have hl := projSmall N p j (v i).val hj hmiss
    have hlt := (Nat.cast_lt.mpr hl : (_ : ℝ) < p).trans_le (Nat.floor_le (Real.rpow_nonneg (by norm_num) _) : (p : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / c))
    obtain ⟨d, hd, hdt⟩ := thresholdWitness _ _ c hc' hlt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, d, hd, hdt⟩
  have hg : (good.dens : ℝ) = 1 - (k : ℝ) / N := by
    calc
      _ = ((Finset.univ.filter fun a : α => j ∉ a.val).dens : ℝ) := firstSampleDensity m hm _
      _ = _ := missingDensity N k j hk
  rw [hmatch]
  constructor
  · have hdiv : (k : ℝ) / N ≤ (2 : ℝ) ^ (-(n : ℝ) ^ s) :=
      (div_le_iff₀ (by exact_mod_cast hN)).mpr (by rwa [mul_comm])
    have hmono : (good.dens : ℝ) ≤ (success.dens : ℝ) := by exact_mod_cast Finset.dens_le_dens hgood
    linarith
  · exact_mod_cast Finset.dens_le_one (s := success)

end OMA.S_mo_208707

open OMA.S_mo_208707

theorem OMA.solution : type_of% @OMA.S_mo_208707.main := by
  intro s t c hs ht hc
  have hs' : Tendsto (fun n : ℕ => (n : ℝ) ^ s) atTop atTop :=
    (tendsto_rpow_atTop hs.1).comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ) ^ s)) atTop (𝓝 0) := by
    simp_rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact ((tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp hs').inv_tendsto_atTop
  have hl : Tendsto (fun n : ℕ => 1 - (2 : ℝ) ^ (-(n : ℝ) ^ s)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using h1.sub hzero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => (probBounds s t c hc n).1) (fun n => (probBounds s t c hc n).2)