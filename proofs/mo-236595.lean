import OMAStatements.S_mo_236595

open Filter
open scoped ENNReal Topology BigOperators

namespace OMA.S_mo_236595

lemma oma_mem_two {ι : Type*} {u : ι → ℝ} :
    Memℓp u (2 : ℝ≥0∞) ↔ Summable (fun n => (u n)^2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]

lemma oma_scalar {a : ℕ → ℝ}
    (h : ∀ k j : ℕ → ℕ, StrictMono k → StrictMono j →
      Memℓp (fun n => a (k n) - a (j n)) (2 : ℝ≥0∞)) :
    ∃ r : ℝ, Tendsto a atTop (𝓝 r) ∧ Summable (fun n => (a n - r)^2) := by
  classical
  have hc : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    by_contra! hn
    obtain ⟨ε, he, hn⟩ := hn
    have hex (N : ℕ) : ∃ v : ℕ × ℕ, N ≤ v.1 ∧ N ≤ v.2 ∧ ε ≤ dist (a v.1) (a v.2) := by
      obtain ⟨k, hk, j, hj, hd⟩ := hn N
      exact ⟨(k, j), hk, hj, hd⟩
    choose f hf using hex
    let v : ℕ → ℕ × ℕ := fun n => Nat.rec (f 0) (fun _ w => f (max w.1 w.2 + 1)) n
    have hk : StrictMono (fun n => (v n).1) := strictMono_nat_of_lt_succ fun n => by
      have hh := (hf (max (v n).1 (v n).2 + 1)).1
      change (v n).1 < (f (max (v n).1 (v n).2 + 1)).1
      omega
    have hj : StrictMono (fun n => (v n).2) := strictMono_nat_of_lt_succ fun n => by
      have hh := (hf (max (v n).1 (v n).2 + 1)).2.1
      change (v n).2 < (f (max (v n).1 (v n).2 + 1)).2
      omega
    have hb (n : ℕ) : ε ≤ |a (v n).1 - a (v n).2| := by
      cases n with
      | zero =>
        change ε ≤ |a (f 0).1 - a (f 0).2|
        simpa only [Real.dist_eq] using (hf 0).2.2
      | succ n => simpa only [Real.dist_eq] using (hf (max (v n).1 (v n).2 + 1)).2.2
    have ht := (oma_mem_two.mp (h _ _ hk hj)).tendsto_atTop_zero
    have hle : ε^2 ≤ (0 : ℝ) := le_of_tendsto_of_tendsto' tendsto_const_nhds ht (fun n => by
      rw [← sq_abs (a (v n).1 - a (v n).2)]
      exact pow_le_pow_left₀ he.le (hb n) 2)
    nlinarith
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete hc
  have hsmall (n : ℕ) : ∃ᶠ k in atTop, ‖a k - r‖ ≤ (1 / 2 : ℝ)^n := by
    have he : 0 < (1 / 2 : ℝ)^n := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr _ he
    have hh : ∀ᶠ k in atTop, ‖a k - r‖ ≤ (1 / 2 : ℝ)^n :=
      (eventually_ge_atTop N).mono (fun k hk => by simpa [dist_eq_norm] using (hN k hk).le)
    exact hh.frequently
  obtain ⟨j, hj, hbound⟩ := extraction_forall_of_frequently hsmall
  have hs : Summable (fun n => (a (j n) - r)^2) := by
    apply (summable_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)).of_nonneg_of_le
    · intro n
      positivity
    · intro n
      have hh : (1 / 2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hnj := hbound n
      have hnn : 0 ≤ ‖a (j n) - r‖ := norm_nonneg _
      rw [← sq_abs (a (j n) - r), ← Real.norm_eq_abs]
      nlinarith [mul_nonneg hnn (sub_nonneg.mpr (hnj.trans hh))]
  refine ⟨r, hr, ?_⟩
  have hd := oma_mem_two.mp (h id j strictMono_id hj)
  apply ((hd.mul_left (2 : ℝ)).add (hs.mul_left (2 : ℝ))).of_nonneg_of_le
  · intro n
    positivity
  · intro n
    change (a n - r)^2 ≤ 2 * (a n - a (j n))^2 + 2 * (a (j n) - r)^2
    nlinarith [sq_nonneg ((a n - a (j n)) - (a (j n) - r))]

abbrev OMA_Bidual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := StrongDual ℝ (StrongDual ℝ E)

lemma oma_bidual_complete {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    CompleteSpace (OMA_Bidual E) := by infer_instance

lemma oma_limit {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (g : ℕ → (B →L[ℝ] ℝ)) (r : B → ℝ)
    (hr : ∀ φ, Tendsto (fun n => g n φ) atTop (𝓝 (r φ)))
    (hs : ∀ φ, Summable (fun n => (g n φ - r φ)^2)) :
    ∃ L : B →L[ℝ] ℝ, ∀ φ, L φ = r φ := by
  obtain ⟨M, hM⟩ := banach_steinhaus (E := B) (F := ℝ) (σ₁₂ := RingHom.id ℝ) (g := g) (fun φ => by
    let A := ∑' n, (g n φ - r φ)^2
    refine ⟨Real.sqrt A + ‖r φ‖, fun n => ?_⟩
    have hn : (g n φ - r φ)^2 ≤ A := (hs φ).le_tsum n (fun i hi => sq_nonneg _)
    have hb : ‖g n φ - r φ‖ ≤ Real.sqrt A := by
      simpa only [Real.norm_eq_abs] using Real.abs_le_sqrt hn
    calc
      ‖g n φ‖ = ‖(g n φ - r φ) + r φ‖ := by rw [sub_add_cancel]
      _ ≤ ‖g n φ - r φ‖ + ‖r φ‖ := norm_add_le _ _
      _ ≤ Real.sqrt A + ‖r φ‖ := add_le_add hb le_rfl)
  let u : B →ₗ[ℝ] ℝ :=
    { toFun := r
      map_add' := fun a b => tendsto_nhds_unique (hr (a + b)) (by
        simpa only [map_add] using (hr a).add (hr b))
      map_smul' := fun c a => tendsto_nhds_unique (hr (c • a)) (by
        simpa only [map_smul, smul_eq_mul, RingHom.id_apply] using
          (tendsto_const_nhds (x := c)).mul (hr a)) }
  have hb (a : B) : ‖u a‖ ≤ M * ‖a‖ :=
    le_of_tendsto' (hr a).norm (fun n => ((g n).le_opNorm a).trans
      (mul_le_mul_of_nonneg_right (hM n) (norm_nonneg a)))
  exact ⟨u.mkContinuous M hb, fun _ => rfl⟩

lemma oma_bound {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (z : ℕ → (B →L[ℝ] ℝ)) (hs : ∀ φ, Summable (fun n => (z n φ)^2)) :
    ∃ C : ℝ, ∀ (s : Finset ℕ) (c : ℕ → ℝ), (∑ i ∈ s, (c i)^2) ≤ 1 →
      ‖∑ i ∈ s, c i • z i‖ ≤ C := by
  let I := {p : Finset ℕ × (ℕ → ℝ) // ∑ i ∈ p.1, (p.2 i)^2 ≤ 1}
  let F : I → (B →L[ℝ] ℝ) := fun p => ∑ i ∈ p.val.1, p.val.2 i • z i
  obtain ⟨C, hC⟩ := banach_steinhaus (E := B) (F := ℝ) (σ₁₂ := RingHom.id ℝ) (g := F) (fun φ => by
    let A := ∑' n, (z n φ)^2
    refine ⟨Real.sqrt A, fun p => ?_⟩
    simp only [F, sum_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    have hsum : ∑ i ∈ p.val.1, (z i φ)^2 ≤ A :=
      (hs φ).sum_le_tsum p.val.1 (fun i hi => sq_nonneg _)
    have hh : (∑ i ∈ p.val.1, (p.val.2 i)^2) * (∑ i ∈ p.val.1, (z i φ)^2) ≤ 1 * A :=
      mul_le_mul p.property hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
    exact (Finset.sum_mul_sq_le_sq_mul_sq p.val.1 p.val.2 (fun i => z i φ)).trans
      (by simpa only [one_mul] using hh))
  exact ⟨C, fun s c hc => hC ⟨(s, c), hc⟩⟩

lemma oma_summable (b : ℕ → ℝ) (D : ℝ)
    (h : ∀ (s : Finset ℕ) (c : ℕ → ℝ), (∑ i ∈ s, (c i)^2) ≤ 1 →
      ‖∑ i ∈ s, c i * b i‖ ≤ D) : Summable (fun n => (b n)^2) := by
  refine summable_of_sum_le (fun n => sq_nonneg _) (c := D^2) (fun s => ?_)
  let S := ∑ i ∈ s, (b i)^2
  change S ≤ D^2
  by_cases hS : 0 < S
  · let t := Real.sqrt S
    have ht : 0 < t := Real.sqrt_pos.2 hS
    have htt : t^2 = S := Real.sq_sqrt hS.le
    let c : ℕ → ℝ := fun i => b i / t
    have hc : ∑ i ∈ s, (c i)^2 ≤ 1 := by
      simp only [c, div_pow, ← Finset.sum_div, htt]
      change S / S ≤ 1
      rw [div_self (ne_of_gt hS)]
    have he : (∑ i ∈ s, c i * b i) = t := by
      change (∑ i ∈ s, b i / t * b i) = t
      calc
        (∑ i ∈ s, b i / t * b i) = ∑ i ∈ s, (b i)^2 / t := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = t := by rw [← Finset.sum_div]; change S / t = t; rw [← htt]; field_simp
    have hb := h s c hc
    rw [he, Real.norm_eq_abs, abs_of_pos ht] at hb
    rw [← htt]
    exact pow_le_pow_left₀ ht.le hb 2
  · exact (le_of_not_gt hS).trans (sq_nonneg _)

lemma oma_comp {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace B]
    (inc : E →L[ℝ] B) (z : ℕ → (B →L[ℝ] ℝ))
    (hz : ∀ a, Summable (fun n => (z n a)^2))
    (φ : (E →L[ℝ] ℝ) →L[ℝ] ℝ) :
    Summable (fun n => (φ ((z n).comp inc))^2) := by
  obtain ⟨C, hC⟩ := oma_bound z hz
  apply oma_summable _ (‖φ‖ * (C * ‖inc‖))
  intro s c hc
  have he : φ (∑ i ∈ s, c i • (z i).comp inc) = ∑ i ∈ s, c i * φ ((z i).comp inc) := by
    simp only [map_sum, map_smul, smul_eq_mul]
  have hg : (∑ i ∈ s, c i • (z i).comp inc) = (∑ i ∈ s, c i • z i).comp inc := by
    ext a
    simp only [sum_apply, ContinuousLinearMap.comp_apply, smul_apply]
  rw [← he, hg]
  have hN := (∑ i ∈ s, c i • z i).opNorm_comp_le inc
  exact (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (hN.trans (mul_le_mul_of_nonneg_right (hC s c hc) (norm_nonneg inc))) (norm_nonneg φ))

lemma oma_center {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (g : ℕ → (B →L[ℝ] ℝ)) (L : B →L[ℝ] ℝ) :
    ∃ z : ℕ → (B →L[ℝ] ℝ), ∀ n a, z n a = g n a - L a :=
  ⟨fun n => g n - L, fun _ _ => rfl⟩

set_option maxHeartbeats 1000000 in
lemma oma_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → StrongDual ℝ E)
    (h : ∀ φ : OMA_Bidual E, ∃ r : ℝ,
      Tendsto (fun n => φ (x n)) atTop (𝓝 r) ∧ Summable (fun n => (φ (x n) - r)^2)) :
    ∃ y : StrongDual ℝ E, ∀ φ : OMA_Bidual E,
      Summable (fun n => (φ (x n - y))^2) := by
  classical
  let inc : E →L[ℝ] OMA_Bidual E := NormedSpace.inclusionInDoubleDual ℝ E
  let g : ℕ → (OMA_Bidual E →L[ℝ] ℝ) := fun n => NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E) (x n)
  choose r hr hs using h
  have hr' (φ : OMA_Bidual E) : Tendsto (fun n => g n φ) atTop (𝓝 (r φ)) := hr φ
  have hs' (φ : OMA_Bidual E) : Summable (fun n => (g n φ - r φ)^2) := hs φ
  have hlim := @oma_limit (OMA_Bidual E) inferInstance inferInstance oma_bidual_complete g r hr' hs'
  obtain ⟨L, hL⟩ := hlim
  obtain ⟨z, hz⟩ := oma_center (B := OMA_Bidual E) g L
  have hzs (φ : OMA_Bidual E) : Summable (fun n => (z n φ)^2) := by
    apply (hs' φ).congr
    intro n
    rw [hz n φ, hL φ]
  let y : StrongDual ℝ E := L.comp inc
  refine ⟨y, fun φ => ?_⟩
  have he (n : ℕ) : (z n).comp inc = x n - y := by
    apply ContinuousLinearMap.ext
    intro v
    change z n (inc v) = x n v - L (inc v)
    exact hz n (inc v)
  have hzcomp := @oma_comp (OMA_Bidual E) E inferInstance inferInstance inferInstance inferInstance
    oma_bidual_complete inc z hzs
  exact (hzcomp φ).congr (fun n => congrArg (fun v => (φ v)^2) (he n))

end OMA.S_mo_236595

open OMA.S_mo_236595

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_236595.main := by
  intro x h
  let e := OrderIso.pnatIsoNat
  have H (φ : StrongDual ℝ JamesDual) (k j : ℕ → ℕ) (hk : StrictMono k) (hj : StrictMono j) :
      Memℓp (fun n => φ (x (e.symm (k n))) - φ (x (e.symm (j n)))) (2 : ℝ≥0∞) := by
    have hw := h (e.symm ∘ k ∘ e) (e.symm ∘ j ∘ e)
      (e.symm.strictMono.comp (hk.comp e.strictMono))
      (e.symm.strictMono.comp (hj.comp e.strictMono)) φ
    apply oma_mem_two.mpr
    have ht := e.symm.toEquiv.summable_iff.mpr (oma_mem_two.mp hw)
    change Summable (fun n : ℕ => (φ (x (e.symm (k (e (e.symm n)))) - x (e.symm (j (e (e.symm n))))))^2) at ht
    simpa only [e.apply_symm_apply, map_sub] using ht
  obtain ⟨y, hy⟩ := oma_dual (E := James) (fun n => x (e.symm n))
    (fun φ => oma_scalar (H φ))
  refine ⟨y, fun φ => oma_mem_two.mpr ?_⟩
  have ht := e.toEquiv.summable_iff.mpr (hy φ)
  change Summable (fun n : PNat => (φ (x (e.symm (e n)) - y))^2) at ht
  simpa only [e.symm_apply_apply] using ht