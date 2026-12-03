import OMAStatements.S_mo_271482

open Set MeasureTheory
open scoped NNReal ENNReal
namespace OMA.MO271482
abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable def graph (f : ℝ → ℝ) (x : ℝ) : Plane := WithLp.toLp 2 ![x, f x]

theorem coordLip (i : Fin 2) : LipschitzWith 1 (fun p : Plane => p.ofLp i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa using PiLp.dist_apply_le x y i

theorem graph_dim (f : ℝ → ℝ)
    (hf : ∀ α : ℝ≥0, 0 < α → α < 1 → ∃ C : ℝ≥0, HolderWith C α f) :
    dimH (range (graph f)) = 1 := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨q, hq, hqd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    have hq' : 1 < q := by exact_mod_cast hq
    let α : ℝ≥0 := q⁻¹
    have ha : 0 < α := inv_pos.mpr (by positivity)
    have ha' : α < 1 := inv_lt_one_of_one_lt₀ hq'
    have haR : (α : ℝ) ≤ 1 := by exact_mod_cast ha'.le
    obtain ⟨C, hC⟩ := hf α ha ha'
    have hloc : ∀ x : ℝ, ∃ K : ℝ≥0, ∃ s ∈ nhds x, HolderOnWith K α (graph f) s := by
      intro z
      let K : ℝ≥0 := (Fintype.card (Fin 2) : ℝ≥0) ^ ((1 : ℝ≥0∞) / 2).toReal
      refine ⟨K * max 1 C, Metric.ball z (1/2), Metric.ball_mem_nhds _ (by norm_num), ?_⟩
      have hL : LipschitzWith K (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) := PiLp.lipschitzWith_toLp 2 _
      intro x hx y hy
      have hd : dist x y ≤ 1 := by
        have h₁ := Metric.mem_ball.mp hx
        have h₂ := Metric.mem_ball.mp hy
        have h₃ := dist_triangle_right x y z
        linarith
      have H : edist (![x, f x] : Fin 2 → ℝ) ![y, f y] ≤ ↑(max 1 C) * edist x y ^ (α : ℝ) := by
        rw [edist_pi_le_iff]
        intro i
        fin_cases i
        · change edist x y ≤ _
          have hpow : dist x y ≤ dist x y ^ (α : ℝ) := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd α.coe_nonneg haR
          rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]
          refine le_trans (ENNReal.ofReal_le_ofReal hpow) ?_
          calc
            _ = 1 * ENNReal.ofReal (dist x y ^ (α : ℝ)) := (one_mul _).symm
            _ ≤ _ := by gcongr; exact_mod_cast le_max_left (1 : ℝ≥0) C
        · change edist (f x) (f y) ≤ _
          refine (hC x y).trans ?_
          gcongr
          exact_mod_cast le_max_right (1 : ℝ≥0) C
      have HH : (K : ℝ≥0∞) * edist (![x, f x] : Fin 2 → ℝ) ![y, f y] ≤
          (K : ℝ≥0∞) * (↑(max 1 C) * edist x y ^ (α : ℝ)) := by gcongr
      change edist (graph f x) (graph f y) ≤ (↑(K * max 1 C) : ℝ≥0∞) * edist x y ^ (α : ℝ)
      rw [ENNReal.coe_mul, mul_assoc]
      exact (hL ![x, f x] ![y, f y]).trans HH
    have hb := dimH_range_le_of_locally_holder_on ha hloc
    rw [Real.dimH_univ] at hb
    have he : (1 : ℝ≥0∞) / (α : ℝ≥0∞) = (q : ℝ≥0∞) := by
      dsimp [α]
      rw [ENNReal.coe_inv (ne_of_gt (by positivity : 0 < q)), one_div, inv_inv]
    exact (not_le_of_gt hqd) (he ▸ hb)
  · have h := (coordLip 0).dimH_image_le (range (graph f))
    have he : (fun p : Plane => p.ofLp 0) '' range (graph f) = univ := by
      apply eq_univ_of_forall
      intro x
      exact ⟨graph f x, ⟨x, rfl⟩, rfl⟩
    simpa only [he, Real.dimH_univ] using h

theorem graph_big {ι : Type} [Uncountable ι] (f : ℝ → ℝ) (A : ι → Set Plane)
    (hc : ∀ i, IsCompact (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (hs : ∀ i, A i ⊆ range (graph f))
    (hv : ∀ i, Icc (0 : ℝ) 1 ⊆ (fun p : Plane => p.ofLp 1) '' A i) :
    ¬ SigmaFinite ((Measure.hausdorffMeasure 1).restrict (range (graph f))) := by
  intro h
  let μ : Measure Plane := (Measure.hausdorffMeasure 1).restrict (range (graph f))
  have : SigmaFinite μ := h
  have hp (i : ι) : 0 < μ (A i) := by
    have H := (coordLip 1).hausdorffMeasure_image_le (d := 1) (by norm_num) (A i)
    rw [hausdorffMeasure_real] at H
    simp only [ENNReal.coe_one, ENNReal.rpow_one, one_mul] at H
    have H' := (measure_mono (μ := volume) (hv i)).trans H
    rw [Real.volume_Icc] at H'
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - 0)) ?_
    rwa [Measure.restrict_apply (hc i).isClosed.measurableSet, inter_eq_left.mpr (hs i)]
  have hcnt := μ.countable_meas_pos_of_disjoint_iUnion (fun i => (hc i).isClosed.measurableSet) hd
  have E : {i | 0 < μ (A i)} = univ := eq_univ_of_forall hp
  rw [E] at hcnt
  exact not_countable (countable_univ_iff.mp hcnt : Countable ι)

abbrev Bits := ℕ → Fin 2

def zeros : Set Bits := {s | ∀ k : ℕ, s (k^2) = 0}
def place (n : ℕ) : ℕ := n + 2 * n.sqrt + 2
def extra (k : ℕ) : ℕ := (k + 1)^2 - 1

theorem place_spec (n : ℕ) : (n.sqrt+1)^2 < place n ∧ place n < extra (n.sqrt+1) := by
  unfold place extra
  have h₁ := Nat.sqrt_le' n
  have h₂ := Nat.lt_succ_sqrt' n
  simp only [Nat.succ_eq_add_one] at h₂
  have h₃ : (n.sqrt+2)^2 = (n.sqrt+1)^2 + 2*n.sqrt + 3 := by ring
  have h₄ : (n.sqrt+1)^2 = n.sqrt^2 + 2*n.sqrt + 1 := by ring
  have h₅ : (n.sqrt+1+1)^2 = (n.sqrt+2)^2 := by ring
  omega

theorem place_inj : Function.Injective place := by
  apply StrictMono.injective
  intro n m h
  have := Nat.sqrt_le_sqrt h.le
  unfold place
  omega

theorem extra_inj : Function.Injective extra := by
  apply StrictMono.injective
  intro n m h
  have hh : (n+1)^2 < (m+1)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have : 0 < (n+1)^2 := by positivity
  unfold extra
  omega

theorem place_ne_sq (n k : ℕ) : place n ≠ k^2 := by
  obtain ⟨h₁,h₂⟩ := place_spec n
  unfold extra at h₂
  by_cases h : k ≤ n.sqrt+1
  · have := Nat.pow_le_pow_left h 2
    omega
  · have : (n.sqrt+1+1)^2 ≤ k^2 := Nat.pow_le_pow_left (by omega) 2
    omega

theorem extra_ne_sq (n k : ℕ) (h : 0 < n) : extra n ≠ k^2 := by
  have e : (n+1)^2 = n^2 + 2*n + 1 := by ring
  unfold extra
  by_cases hk : k ≤ n
  · have := Nat.pow_le_pow_left hk 2
    omega
  · have : (n+1)^2 ≤ k^2 := Nat.pow_le_pow_left (by omega) 2
    omega

theorem place_ne_extra (n k : ℕ) : place n ≠ extra k := by
  obtain ⟨h₁,h₂⟩ := place_spec n
  by_cases h : k ≤ n.sqrt
  · have := Nat.pow_le_pow_left (show k+1 ≤ n.sqrt+1 by omega) 2
    unfold extra
    omega
  · have hh : extra (n.sqrt+1) ≤ extra k := by
      unfold extra
      have := Nat.pow_le_pow_left (show n.sqrt+1+1 ≤ k+1 by omega) 2
      omega
    omega

theorem digit_val (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

theorem tail_bound (a : Bits) (k : ℕ) (hk : a k = 0) :
    Real.ofDigits a ≤ 1 - ((2 : ℝ) ^ (k+1))⁻¹ := by
  let b : Bits := fun _ => 1
  have hb : Real.ofDigits b = 1 := Real.ofDigits_const_last_eq_one 1
  have hterm (i : ℕ) : Real.ofDigitsTerm a i ≤ Real.ofDigitsTerm b i := by
    rcases digit_val (a i) with h | h <;> simp [Real.ofDigitsTerm, h, b]
  have h := (Real.summable_ofDigitsTerm (digits := b)).sub (Real.summable_ofDigitsTerm (digits := a))
  have h' := h.le_tsum k (fun i _ => sub_nonneg.mpr (hterm i))
  rw [Summable.tsum_sub Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm] at h'
  change Real.ofDigitsTerm b k - Real.ofDigitsTerm a k ≤ Real.ofDigits b - Real.ofDigits a at h'
  rw [hb] at h'
  simp [Real.ofDigitsTerm, b, hk] at h'
  linarith

theorem sep_ordered (a b : Bits) (m N : ℕ) (hm : m < N) (hd : ∀ i < m, a i = b i)
    (ha : a m = 0) (hb : b m = 1) (hz : a N = 0) :
    ((2 : ℝ) ^ (N+1))⁻¹ ≤ Real.ofDigits b - Real.ofDigits a := by
  have he : N - (m+1) + (m+1) = N := by omega
  have ht := tail_bound (fun i => a (i + (m+1))) (N - (m+1)) (by simpa only [he] using hz)
  have ht' := Real.ofDigits_nonneg (fun i => b (i + (m+1)))
  rw [Real.ofDigits_eq_sum_add_ofDigits a (m+1), Real.ofDigits_eq_sum_add_ofDigits b (m+1)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have H : (∑ i ∈ Finset.range m, Real.ofDigitsTerm a i) = ∑ i ∈ Finset.range m, Real.ofDigitsTerm b i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [Real.ofDigitsTerm, hd i (Finset.mem_range.mp hi)]
  rw [H]
  simp only [Real.ofDigitsTerm, ha, hb, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero, Nat.cast_ofNat]
  have hh : ((2 : ℝ) ^ (N+1))⁻¹ = ((2 : ℝ) ^ (m+1))⁻¹ * ((2 : ℝ) ^ (N-(m+1)+1))⁻¹ := by
    rw [← mul_inv, ← pow_add]
    congr 2
    omega
  rw [hh]
  have hpos : 0 ≤ ((2 : ℝ) ^ (m+1))⁻¹ := by positivity
  linarith [mul_le_mul_of_nonneg_left ht hpos, mul_nonneg hpos ht']

theorem sep (a b : Bits) (m N : ℕ) (hm : m < N) (hd : ∀ i < m, a i = b i)
    (h : a m ≠ b m) (ha : a N = 0) (hb : b N = 0) :
    ((2 : ℝ) ^ (N+1))⁻¹ ≤ dist (Real.ofDigits a) (Real.ofDigits b) := by
  rcases digit_val (a m) with h₁ | h₁ <;> rcases digit_val (b m) with h₂ | h₂
  · exact (h (h₁.trans h₂.symm)).elim
  · rw [dist_comm, Real.dist_eq]
    exact (sep_ordered a b m N hm hd h₁ h₂ ha).trans (le_abs_self _)
  · rw [Real.dist_eq]
    exact (sep_ordered b a m N hm (fun i hi => (hd i hi).symm) h₂ h₁ hb).trans (le_abs_self _)
  · exact (h (h₁.trans h₂.symm)).elim

noncomputable def u (s : zeros) : ℝ := Real.ofDigits s.val
noncomputable def v (s : zeros) : ℝ := Real.ofDigits (s.val ∘ place)

theorem firstDiff {a b : Bits} (hne : a ≠ b) : ∃ m, a m ≠ b m ∧ ∀ i < m, a i = b i := by
  classical
  have h : ∃ m, a m ≠ b m := by
    by_contra! H
    exact hne (funext H)
  exact ⟨Nat.find h, Nat.find_spec h, fun i hi => not_not.mp (Nat.find_min h hi)⟩

theorem u_inj : Function.Injective u := by
  intro s t h
  by_contra hne
  have hne' : s.val ≠ t.val := fun he => hne (Subtype.ext he)
  obtain ⟨m, hm, H⟩ := firstDiff hne'
  let k := m.sqrt + 1
  have hl : m < k^2 := Nat.lt_succ_sqrt' m
  have hp := sep s.val t.val m (k^2) hl H hm (s.property k) (t.property k)
  change _ ≤ dist (u s) (u t) at hp
  rw [h, dist_self] at hp
  exact (not_le_of_gt (by positivity)) hp

theorem growth {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ D : ℝ, ∀ n : ℕ, a * (((n.sqrt+2)^2+1 : ℕ) : ℝ) ≤ n + D := by
  let R : ℝ := 4 / (1 - a)
  have hδ : 0 < 1 - a := by linarith
  have hR : (1-a)*R = 4 := by dsimp [R]; field_simp
  have hp : 0 ≤ R := by dsimp [R]; positivity
  refine ⟨4*R+5, fun n => ?_⟩
  push_cast
  let t : ℝ := n.sqrt
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htn : t^2 ≤ (n : ℝ) := by dsimp [t]; exact_mod_cast Nat.sqrt_le' n
  change a * ((t+2)^2+1) ≤ _
  by_cases h : t ≤ R
  · have H := mul_le_mul_of_nonneg_right ha'.le (show 0 ≤ (t+2)^2+1 by positivity)
    nlinarith
  · have H := mul_le_mul_of_nonneg_left (le_of_not_ge h) hδ.le
    rw [hR] at H
    have HH := mul_le_mul_of_nonneg_right H ht
    have H₁ := mul_le_mul_of_nonneg_right ha'.le ht
    nlinarith

theorem v_bound (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : zeros, dist (v s) (v t) ≤ C * dist (u s) (u t) ^ a := by
  obtain ⟨D, hD⟩ := growth ha ha'
  refine ⟨(2 : ℝ)^D, by positivity, fun s t => ?_⟩
  by_cases h : s.val ∘ place = t.val ∘ place
  · have : v s = v t := congrArg Real.ofDigits h
    rw [this, dist_self]
    positivity
  obtain ⟨n, hn, hprev⟩ := firstDiff h
  have hh : s.val ≠ t.val := fun he => h (by rw [he])
  obtain ⟨m, hm, hprevm⟩ := firstDiff hh
  have hmp : m ≤ place n := by
    by_contra! H
    exact hn (hprevm _ H)
  let k := n.sqrt + 2
  have hpk : place n < k^2 := by
    have H := (place_spec n).2
    unfold extra at H
    simpa only [k, Nat.add_assoc] using (lt_of_lt_of_le H (Nat.sub_le _ _))
  have hlow := sep s.val t.val m (k^2) (hmp.trans_lt hpk) hprevm hm (s.property k) (t.property k)
  have hhigh := Real.abs_ofDigits_sub_ofDigits_le hprev
  change |v s - v t| ≤ ((2 : ℝ)^n)⁻¹ at hhigh
  change ((2 : ℝ)^(k^2+1))⁻¹ ≤ dist (u s) (u t) at hlow
  rw [Real.dist_eq]
  refine hhigh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hlow ha.le) (by positivity)))
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul h2, ← Real.rpow_neg h2,
      ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_neg h2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have H := hD n
  change a * (((k^2+1 : ℕ)) : ℝ) ≤ n + D at H
  linarith only [H, mul_comm a (((k^2+1 : ℕ)) : ℝ)]

noncomputable def modSet {ι : Type} (u v : ι → ℝ) (t : ℝ) : Set ℝ :=
  range (fun p : ι × ι => dist (v p.1) (v p.2) * min 1 (t / dist (u p.1) (u p.2)))
noncomputable def modulus {ι : Type} (u v : ι → ℝ) (t : ℝ) := sSup (modSet u v t)

theorem mod_bdd {ι : Type} (u v : ι → ℝ) (hv : ∀ i j, dist (v i) (v j) ≤ 1) (t : ℝ) :
    BddAbove (modSet u v t) := by
  refine ⟨1, ?_⟩
  rintro z ⟨⟨i,j⟩, rfl⟩
  exact (mul_le_of_le_one_right dist_nonneg (min_le_left ..)).trans (hv i j)

theorem mod_nn {ι : Type} [Nonempty ι] (u v : ι → ℝ) (hv : ∀ i j, dist (v i) (v j) ≤ 1) (t : ℝ) :
    0 ≤ modulus u v t := by
  let i : ι := Classical.choice inferInstance
  have h := le_csSup (mod_bdd u v hv t) (mem_range_self (f := fun p : ι × ι => dist (v p.1) (v p.2) * min 1 (t / dist (u p.1) (u p.2))) (i,i))
  simpa [modulus] using h

theorem mod_dom {ι : Type} (u v : ι → ℝ) (hv : ∀ i j, dist (v i) (v j) ≤ 1)
    (hu : Function.Injective u) (i j : ι) : dist (v i) (v j) ≤ modulus u v (dist (u i) (u j)) := by
  have h := le_csSup (mod_bdd u v hv (dist (u i) (u j)))
    (mem_range_self (f := fun p : ι × ι => dist (v p.1) (v p.2) * min 1 (dist (u i) (u j) / dist (u p.1) (u p.2))) (i,j))
  by_cases hd : dist (u i) (u j) = 0
  · have hi : i = j := hu (dist_eq_zero.mp hd)
    subst j
    simpa [modulus] using h
  · simpa [modulus, div_self hd] using h

theorem mod_mono {ι : Type} [Nonempty ι] (u v : ι → ℝ) (hv : ∀ i j, dist (v i) (v j) ≤ 1) :
    Monotone (modulus u v) := by
  intro t s hts
  apply csSup_le (range_nonempty _)
  rintro z ⟨⟨i,j⟩, rfl⟩
  refine le_trans ?_ (le_csSup (mod_bdd u v hv s) ⟨(i,j), rfl⟩)
  exact mul_le_mul_of_nonneg_left (min_le_min le_rfl (div_le_div_of_nonneg_right hts dist_nonneg)) dist_nonneg

theorem mod_add {ι : Type} [Nonempty ι] (u v : ι → ℝ) (hv : ∀ i j, dist (v i) (v j) ≤ 1)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) : modulus u v (t+s) ≤ modulus u v t + modulus u v s := by
  apply csSup_le (range_nonempty _)
  rintro z ⟨⟨i,j⟩, rfl⟩
  refine le_trans ?_ (add_le_add (le_csSup (mod_bdd u v hv t) ⟨(i,j), rfl⟩) (le_csSup (mod_bdd u v hv s) ⟨(i,j), rfl⟩))
  dsimp only
  rw [← mul_add, add_div]
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  have ht' := div_nonneg ht (dist_nonneg (x := u i) (y := u j))
  have hs' := div_nonneg hs (dist_nonneg (x := u i) (y := u j))
  rcases le_total (t / dist (u i) (u j)) 1 with h | h
  · rcases le_total (s / dist (u i) (u j)) 1 with k | k
    · rw [min_eq_right h, min_eq_right k]
      exact min_le_right ..
    · rw [min_eq_right h, min_eq_left k]
      linarith [min_le_left (1 : ℝ) (t / dist (u i) (u j) + s / dist (u i) (u j))]
  · rw [min_eq_left h]
    have H : 0 ≤ min 1 (s / dist (u i) (u j)) := le_min zero_le_one hs'
    linarith [min_le_left (1 : ℝ) (t / dist (u i) (u j) + s / dist (u i) (u j))]

theorem mod_pow {ι : Type} [Nonempty ι] (u v : ι → ℝ) {C a : ℝ} (hC : 0 ≤ C)
    (ha : 0 < a) (ha' : a ≤ 1) (h : ∀ i j, dist (v i) (v j) ≤ C * dist (u i) (u j) ^ a)
    {t : ℝ} (ht : 0 ≤ t) : modulus u v t ≤ C * t ^ a := by
  apply csSup_le (range_nonempty _)
  rintro z ⟨⟨i,j⟩, rfl⟩
  let d := dist (u i) (u j)
  change dist (v i) (v j) * min 1 (t / d) ≤ _
  have hd : 0 ≤ d := dist_nonneg
  have hij : dist (v i) (v j) ≤ C * d ^ a := h i j
  by_cases hd0 : d = 0
  · have hh : dist (v i) (v j) = 0 := by
      rw [hd0, Real.zero_rpow ha.ne', mul_zero] at hij
      exact le_antisymm hij dist_nonneg
    rw [hh, zero_mul]
    positivity
  · have hr : 0 ≤ t / d := div_nonneg ht hd
    have hmin : min 1 (t / d) ≤ (t / d) ^ a := by
      by_cases hh : t / d ≤ 1
      · rw [min_eq_right hh]
        simpa using Real.rpow_le_rpow_of_exponent_ge' hr hh ha.le ha'
      · rw [min_eq_left (le_of_not_ge hh)]
        exact Real.one_le_rpow (le_of_not_ge hh) ha.le
    calc
      _ ≤ (C * d ^ a) * min 1 (t / d) := mul_le_mul_of_nonneg_right hij (le_min zero_le_one hr)
      _ ≤ (C * d ^ a) * (t / d) ^ a := mul_le_mul_of_nonneg_left hmin (by positivity)
      _ = C * t ^ a := by
        rw [mul_assoc, ← Real.mul_rpow hd hr]
        congr 2
        field_simp

noncomputable def extend {ι : Type} (u v : ι → ℝ) (x : ℝ) : ℝ :=
  sInf (range fun i => v i + modulus u v (dist x (u i)))

theorem interval_dist {ι : Type} {v : ι → ℝ} (hv : ∀ i, v i ∈ Icc 0 1) (i j : ι) : dist (v i) (v j) ≤ 1 := by
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [(hv i).1, (hv j).2], by linarith [(hv i).2, (hv j).1]⟩

theorem ext_bdd {ι : Type} [Nonempty ι] (u v : ι → ℝ) (hv : ∀ i, v i ∈ Icc 0 1) (x : ℝ) :
    BddBelow (range fun i => v i + modulus u v (dist x (u i))) := by
  refine ⟨0, ?_⟩
  rintro z ⟨i,rfl⟩
  exact add_nonneg (hv i).1 (mod_nn u v (interval_dist hv) _)

theorem ext_fun {ι : Type} [Nonempty ι] (u v : ι → ℝ) (hv : ∀ i, v i ∈ Icc 0 1)
    (hu : Function.Injective u)
    (H : ∀ a : ℝ, 0 < a → a < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ i j, dist (v i) (v j) ≤ C * dist (u i) (u j)^a) :
    ∃ f : ℝ → ℝ, (∀ i, f (u i) = v i) ∧ ∀ α : ℝ≥0, 0 < α → α < 1 → ∃ C : ℝ≥0, HolderWith C α f := by
  have hh := interval_dist hv
  obtain ⟨C, hC, hC'⟩ := H (1/2) (by norm_num) (by norm_num)
  have hz : modulus u v 0 = 0 := by
    apply le_antisymm _ (mod_nn u v hh _)
    simpa using mod_pow u v hC (by norm_num : (0:ℝ) < 1/2) (by norm_num) hC' (le_refl 0)
  refine ⟨extend u v, ?_, ?_⟩
  · intro i
    apply le_antisymm
    · simpa [extend, hz] using csInf_le (ext_bdd u v hv (u i)) (mem_range_self (f := fun j => v j + modulus u v (dist (u i) (u j))) i)
    · apply le_csInf (range_nonempty _)
      rintro z ⟨j,rfl⟩
      have G := mod_dom u v hh hu i j
      rw [Real.dist_eq] at G
      have G' := (le_abs_self (v i - v j)).trans G
      linarith
  · have hb (x y : ℝ) : extend u v x ≤ extend u v y + modulus u v (dist x y) := by
      rw [← sub_le_iff_le_add]
      apply le_csInf (range_nonempty _)
      rintro z ⟨j,rfl⟩
      have H₁ := csInf_le (ext_bdd u v hv x) (mem_range_self (f := fun i => v i + modulus u v (dist x (u i))) j)
      have H₂ := (mod_mono u v hh (dist_triangle x y (u j))).trans (mod_add u v hh (dist_nonneg (x := x) (y := y)) (dist_nonneg (x := y) (y := u j)))
      change extend u v x ≤ _ at H₁
      linarith
    intro α ha ha'
    have haR : (0 : ℝ) < α := by exact_mod_cast ha
    have haR' : (α : ℝ) < 1 := by exact_mod_cast ha'
    obtain ⟨K,hK,hK'⟩ := H α haR haR'
    refine ⟨NNReal.mk K hK, fun x y => ?_⟩
    have hb' := hb y x
    rw [dist_comm y x] at hb'
    have HD : dist (extend u v x) (extend u v y) ≤ modulus u v (dist x y) := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hb x y]
    have HP := HD.trans (mod_pow u v hK haR haR'.le hK' dist_nonneg)
    have HE := ENNReal.ofReal_le_ofReal HP
    rw [ENNReal.ofReal_mul hK, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg] at HE
    simpa only [edist_dist, ENNReal.ofReal_eq_coe_nnreal hK] using HE

def fiber (a : Bits) : Set Bits := zeros ∩ {s | ∀ k, s (extra (k+1)) = a k}
noncomputable def trace (s : Bits) : Plane := WithLp.toLp 2 ![Real.ofDigits s, Real.ofDigits (s ∘ place)]

theorem trace_cont : Continuous trace := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact Real.continuous_ofDigits
  · exact Real.continuous_ofDigits.comp (continuous_pi fun j => continuous_apply (place j))

theorem fiber_compact (a : Bits) : IsCompact (fiber a) := by
  apply isCompact_univ.of_isClosed_subset _ (subset_univ _)
  have h₁ : IsClosed zeros := by
    have E : zeros = ⋂ k : ℕ, {s : Bits | s (k^2) = 0} := by ext s; simp [zeros]
    rw [E]
    exact isClosed_iInter fun k => isClosed_eq (continuous_apply _) continuous_const
  have E : fiber a = zeros ∩ ⋂ k : ℕ, {s : Bits | s (extra (k+1)) = a k} := by
    ext s
    simp [fiber]
  rw [E]
  exact h₁.inter (isClosed_iInter fun k => isClosed_eq (continuous_apply _) continuous_const)

theorem filled (a b : Bits) : ∃ s ∈ fiber a, s ∘ place = b := by
  classical
  let e := fun k => extra (k+1)
  let s : Bits := fun i => if hp : ∃ n, place n = i then b (Classical.choose hp)
    else if he : ∃ n, e n = i then a (Classical.choose he) else 0
  refine ⟨s, ⟨?_, ?_⟩, ?_⟩
  · intro k
    exact dif_neg (fun ⟨n,h⟩ => place_ne_sq n k h) |>.trans (dif_neg (fun ⟨n,h⟩ => extra_ne_sq (n+1) k (by omega) h))
  · intro k
    have hp : ¬∃ n, place n = e k := fun ⟨n,h⟩ => place_ne_extra n (k+1) h
    have he : ∃ n, e n = e k := ⟨k,rfl⟩
    change s (e k) = a k
    dsimp only [s]
    rw [dif_neg hp, dif_pos he]
    congr 1
    have H : extra ((Classical.choose he)+1) = extra (k+1) := Classical.choose_spec he
    exact Nat.add_right_cancel (extra_inj H)
  · funext k
    have hp : ∃ n, place n = place k := ⟨k,rfl⟩
    change s (place k) = b k
    dsimp only [s]
    rw [dif_pos hp, place_inj (Classical.choose_spec hp)]

theorem bits_uncountable : Uncountable Bits := by
  rw [uncountable_iff_forall_not_surjective]
  intro f hf
  let b : Bits := fun n => if f n n = 0 then 1 else 0
  obtain ⟨n, hn⟩ := hf b
  have h := congrFun hn n
  change f n n = (if f n n = 0 then 1 else 0) at h
  by_cases h' : f n n = 0
  · rw [if_pos h', h'] at h
    exact (by decide : (0 : Fin 2) ≠ 1) h
  · rw [if_neg h'] at h
    exact h' h

theorem family (f : ℝ → ℝ) (hf : ∀ s : zeros, f (u s) = v s) :
    ∃ A : Bits → Set Plane, (∀ a, IsCompact (A a)) ∧ Pairwise (Function.onFun Disjoint A) ∧
      (∀ a, A a ⊆ range (graph f)) ∧ (∀ a, Icc (0 : ℝ) 1 ⊆ (fun p : Plane => p.ofLp 1) '' A a) := by
  refine ⟨fun a => trace '' fiber a, fun a => (fiber_compact a).image trace_cont, ?_, ?_, ?_⟩
  · intro a b hab
    apply disjoint_left.mpr
    rintro p ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
    have hEq : u ⟨t, ht.1⟩ = u ⟨s, hs.1⟩ := congrArg (fun p : Plane => p.ofLp 0) he
    have hst : t = s := congrArg Subtype.val (u_inj hEq)
    apply hab
    funext i
    exact (hs.2 i).symm.trans (hst ▸ ht.2 i)
  · intro a p
    rintro ⟨s, hs, rfl⟩
    refine ⟨u ⟨s, hs.1⟩, ?_⟩
    unfold graph trace
    rw [hf ⟨s, hs.1⟩]
    rfl
  · intro a y hy
    obtain ⟨b, -, rfl⟩ := Real.ofDigits_SurjOn (b := 2) (by decide) hy
    obtain ⟨s, hs, hb⟩ := filled a b
    refine ⟨trace s, ⟨s, hs, rfl⟩, ?_⟩
    change Real.ofDigits (s ∘ place) = Real.ofDigits b
    rw [hb]

end OMA.MO271482

open OMA.MO271482

theorem OMA.solution : type_of% @OMA.S_mo_271482.main := by
  have : Nonempty (↑zeros) := ⟨⟨fun _ => 0, fun _ => rfl⟩⟩
  have : Uncountable Bits := bits_uncountable
  obtain ⟨f, hf, hH⟩ := ext_fun u v (fun _ => ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩) u_inj v_bound
  obtain ⟨A, hc, hd, hs, hv⟩ := family f hf
  exact ⟨f, hH, graph_dim f hH, graph_big f A hc hd hs hv⟩