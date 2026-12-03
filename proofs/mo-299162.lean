import OMAStatements.S_mo_299162

open Matrix
open scoped BigOperators

namespace OMA.S_mo_299162

abbrev omaDist (x y : ℤ) : ℝ := dist (x : ℝ) (y : ℝ)
noncomputable def omaWeight (c : ℝ) (k x : ℤ) : ℝ := Real.exp (c / 2 * omaDist x k)

variable (v : AddCircle (1 : ℝ) → ℝ) (θ ω : AddCircle (1 : ℝ)) (E : ℝ)

lemma omaAction (D : Finset ℤ) (f : ℤ → ℝ) (i : D) :
    (shiftedRestriction v θ ω E D *ᵥ (fun j => f j.val)) i =
      (v (θ + i.val • ω) - E) * f i.val +
      (if i.val - 1 ∈ D then f (i.val - 1) else 0) +
      (if i.val + 1 ∈ D then f (i.val + 1) else 0) := by
  classical
  have h₁ (j : D) : (i.val = j.val + 1) ↔ j.val = i.val - 1 := by omega
  have h₂ (j : D) : (i.val = j.val - 1) ↔ j.val = i.val + 1 := by omega
  have hentry (j : D) : shiftedRestriction v θ ω E D i j =
      (if j.val = i.val - 1 then 1 else 0) + (if j.val = i.val + 1 then 1 else 0) +
        (if j.val = i.val then v (θ + i.val • ω) - E else 0) := by
    simp only [shiftedRestriction, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, h₁, h₂, smul_eq_mul]
    by_cases h : i = j
    · subst j
      simp
      ring
    · have hh : j.val ≠ i.val := fun he => h (Subtype.ext he.symm)
      simp [h, hh]
  rw [Matrix.mulVec, dotProduct]
  simp only [hentry, add_mul, Finset.sum_add_distrib]
  rw [← Finset.sum_subtype D (fun _ => Iff.rfl) (fun j : ℤ => (if j = i.val - 1 then 1 else 0) * f j),
    ← Finset.sum_subtype D (fun _ => Iff.rfl) (fun j : ℤ => (if j = i.val + 1 then 1 else 0) * f j),
    ← Finset.sum_subtype D (fun _ => Iff.rfl) (fun j : ℤ => (if j = i.val then v (θ + i.val • ω) - E else 0) * f j)]
  simp only [ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', i.property, if_true]
  ring

lemma omaApplySingle {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (x y : ι) (t : ℝ) : (A *ᵥ Pi.single y t) x = A x y * t := by
  classical
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]

lemma omaLocal {D : Finset ℤ} (a b k : ℤ) (t c r : ℝ) (f : ℤ → ℝ)
    (wf : ∀ z ∉ D, f z = 0) (x : Finset.Icc a b)
    (incl : Finset.Icc a b ⊆ D)
    (heq : ∀ i : D, (shiftedRestriction v θ ω E D *ᵥ (fun j => f j.val)) i =
      if i.val = k then t else 0)
    (hG : ResolventBound (Finset.Icc a b) (shiftedRestriction v θ ω E (Finset.Icc a b)) c r) :
    |f x.val| ≤ Real.exp (-c * omaDist x.val k + r) * |t| +
      Real.exp (-c * omaDist x.val a + r) * |f (a - 1)| +
      Real.exp (-c * omaDist x.val b + r) * |f (b + 1)| := by
  classical
  let S := Finset.Icc a b
  let A := shiftedRestriction v θ ω E S
  have hab : a ≤ b := (Finset.mem_Icc.mp x.property).1.trans (Finset.mem_Icc.mp x.property).2
  let l : S := ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  let h : S := ⟨b, Finset.mem_Icc.mpr ⟨hab, le_rfl⟩⟩
  let src : S → ℝ := fun i => if i.val = k then t else 0
  have loc : A *ᵥ (fun j : S => f j.val) =
      src - Pi.single l (f (a - 1)) - Pi.single h (f (b + 1)) := by
    funext i
    have hi := Finset.mem_Icc.mp i.property
    have hfull := heq ⟨i.val, incl i.property⟩
    rw [omaAction] at hfull
    dsimp only at hfull
    rw [show A = shiftedRestriction v θ ω E S from rfl, omaAction]
    have ex (z : ℤ) : (if z ∈ D then f z else 0) = f z := by
      split_ifs with hz
      · rfl
      · exact (wf z hz).symm
    rw [ex, ex] at hfull
    have hl : (if i.val - 1 ∈ S then f (i.val - 1) else 0) =
        f (i.val - 1) - (if i.val = a then f (a - 1) else 0) := by
      by_cases ha : i.val = a
      · rw [ha]
        have hm : a - 1 ∉ S := fun hz => by
          have hh := (Finset.mem_Icc.mp hz).1
          omega
        simp [hm]
      · have hm : i.val - 1 ∈ S := Finset.mem_Icc.mpr (by omega)
        simp [hm, ha]
    have hh : (if i.val + 1 ∈ S then f (i.val + 1) else 0) =
        f (i.val + 1) - (if i.val = b then f (b + 1) else 0) := by
      by_cases hb : i.val = b
      · rw [hb]
        have hm : b + 1 ∉ S := fun hz => by
          have hh := (Finset.mem_Icc.mp hz).2
          omega
        simp [hm]
      · have hm : i.val + 1 ∈ S := Finset.mem_Icc.mpr (by omega)
        simp [hm, hb]
    rw [hl, hh]
    simp only [Pi.sub_apply, Pi.single_apply, Subtype.ext_iff]
    change _ = (if i.val = k then t else 0) - (if i.val = a then f (a - 1) else 0) -
      (if i.val = b then f (b + 1) else 0)
    rw [← hfull]
    ring
  have il : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hG.1)
  have solve := congrArg (fun u => (A⁻¹ *ᵥ u) x) loc
  simp only [Matrix.mulVec_sub, Pi.sub_apply, omaApplySingle] at solve
  rw [Matrix.mulVec_mulVec, il, Matrix.one_mulVec] at solve
  have hsrc : |(A⁻¹ *ᵥ src) x| ≤ Real.exp (-c * omaDist x.val k + r) * |t| := by
    by_cases hk : k ∈ S
    · let y : S := ⟨k, hk⟩
      have hs : src = Pi.single y t := by
        funext i
        simp [src, Pi.single_apply, Subtype.ext_iff, y]
      rw [hs, omaApplySingle, abs_mul]
      exact mul_le_mul_of_nonneg_right (hG.2 x y).le (abs_nonneg t)
    · have hs : src = 0 := by
        funext i
        have hi : i.val ≠ k := fun h => hk (h ▸ i.property)
        simp [src, hi]
      rw [hs, Matrix.mulVec_zero, Pi.zero_apply, abs_zero]
      positivity
  calc
    |f x.val| ≤ |(A⁻¹ *ᵥ src) x| + |A⁻¹ x l * f (a - 1)| + |A⁻¹ x h * f (b + 1)| := by
      rw [solve]
      exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (add_le_add hsrc (mul_le_mul_of_nonneg_right (hG.2 x l).le (abs_nonneg _)))
        (mul_le_mul_of_nonneg_right (hG.2 x h).le (abs_nonneg _))

lemma omaClose {c r L M : ℝ} {x p q k : ℤ} {u : ℝ}
    (hc : 0 < c) (hs : r + c - c * L / 2 ≤ -3)
    (hpq : omaDist p q ≤ 1) (hl : L ≤ omaDist x q)
    (hu : 0 ≤ u) (hm : u * omaWeight c k q ≤ M) :
    (Real.exp (-c * omaDist x p + r) * u) * omaWeight c k x ≤ (1 / 4) * M := by
  have h₁ : omaDist x q ≤ omaDist x p + 1 :=
    (dist_triangle (x : ℝ) (p : ℝ) (q : ℝ)).trans (add_le_add_right hpq _)
  have h₂ : omaDist x k ≤ omaDist x q + omaDist q k := dist_triangle _ _ _
  have hex : (-c * omaDist x p + r) + c / 2 * omaDist x k ≤ c / 2 * omaDist q k - 3 := by
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hc.le, mul_le_mul_of_nonneg_left h₂ hc.le,
      mul_le_mul_of_nonneg_left hl hc.le, hs]
  have hsmall : Real.exp (-3 : ℝ) ≤ 1 / 4 := by
    rw [Real.exp_neg, inv_eq_one_div]
    have hh : 4 ≤ Real.exp (3 : ℝ) := by linarith [Real.add_one_le_exp (3 : ℝ)]
    exact one_div_le_one_div_of_le (by norm_num) hh
  calc
    _ = Real.exp ((-c * omaDist x p + r) + c / 2 * omaDist x k) * u := by
      unfold omaWeight
      rw [Real.exp_add (-c * omaDist x p + r)]
      ring
    _ ≤ Real.exp (c / 2 * omaDist q k - 3) * u :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hex) hu
    _ = Real.exp (-3) * (u * omaWeight c k q) := by
      unfold omaWeight
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ (1 / 4) * M :=
      (mul_le_mul_of_nonneg_right hsmall (mul_nonneg hu (Real.exp_pos _).le)).trans
        (mul_le_mul_of_nonneg_left hm (by norm_num))

lemma omaSource {c r : ℝ} {x k : ℤ} {t : ℝ} (hc : 0 < c) :
    (Real.exp (-c * omaDist x k + r) * |t|) * omaWeight c k x ≤ Real.exp r * |t| := by
  unfold omaWeight
  calc
    _ = Real.exp ((-c * omaDist x k + r) + c / 2 * omaDist x k) * |t| := by
      rw [Real.exp_add (-c * omaDist x k + r)]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (abs_nonneg _)
      nlinarith only [mul_nonneg hc.le (show 0 ≤ omaDist x k from dist_nonneg)]

lemma omaEndDist (p : ℤ) : omaDist p (p - 1) = 1 ∧ omaDist p (p + 1) = 1 := by
  simp only [Real.dist_eq, Int.cast_sub, Int.cast_add, Int.cast_one]
  constructor
  · rw [show (p : ℝ) - ((p : ℝ) - 1) = 1 by ring, abs_one]
  · rw [show (p : ℝ) - ((p : ℝ) + 1) = -1 by ring, abs_neg, abs_one]

lemma omaSolve (D : Finset ℤ) (c r L : ℝ) (hc : 0 < c) (hL : 0 < L)
    (hs : r + c - c * L / 2 ≤ -3)
    (pave : ∀ x : D, ∃ a b : ℤ, Finset.Icc a b ⊆ D ∧
      (∀ y : D, omaDist x.val y.val < L → y.val ∈ Finset.Icc a b) ∧
      ResolventBound (Finset.Icc a b) (shiftedRestriction v θ ω E (Finset.Icc a b)) c r)
    (u : D → ℝ) (j : D) (t : ℝ) (heq : shiftedRestriction v θ ω E D *ᵥ u = Pi.single j t)
    (i : D) : |u i| * omaWeight c j.val i.val ≤ 2 * (Real.exp r * |t|) := by
  classical
  let f : ℤ → ℝ := fun z => if h : z ∈ D then u ⟨z, h⟩ else 0
  have hf (z : D) : f z.val = u z := by simp [f, z.property]
  have hz (z : ℤ) (h : z ∉ D) : f z = 0 := by simp [f, h]
  have hvec : (fun z : D => f z.val) = u := funext hf
  have hfull (z : D) : (shiftedRestriction v θ ω E D *ᵥ (fun y : D => f y.val)) z =
      if z.val = j.val then t else 0 := by
    rw [hvec, heq]
    simp only [Pi.single_apply, Subtype.ext_iff]
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image (Finset.univ : Finset D)
    (fun z : D => |u z| * omaWeight c j.val z.val) ⟨j, Finset.mem_univ _⟩
  let M := |u x| * omaWeight c j.val x.val
  have hM : 0 ≤ M := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  obtain ⟨a, b, incl, near, hG⟩ := pave x
  let x' : Finset.Icc a b := ⟨x.val, near x (by simpa only [dist_self] using hL)⟩
  have hend (p q : ℤ) (hpq : omaDist p q ≤ 1) (hqS : q ∉ Finset.Icc a b) :
      (Real.exp (-c * omaDist x.val p + r) * |f q|) * omaWeight c j.val x.val ≤ (1 / 4) * M := by
    by_cases hq : q ∈ D
    · have hdist : L ≤ omaDist x.val q := not_lt.mp fun hlt => hqS (near ⟨q, hq⟩ hlt)
      apply omaClose hc hs hpq hdist (abs_nonneg _)
      rw [show f q = u ⟨q, hq⟩ from hf ⟨q, hq⟩]
      exact hx ⟨q, hq⟩ (Finset.mem_univ _)
    · rw [hz q hq, abs_zero, mul_zero, zero_mul]
      positivity
  have hl := hend a (a - 1) (omaEndDist a).1.le (fun h => by
    have := (Finset.mem_Icc.mp h).1
    omega)
  have hh := hend b (b + 1) (omaEndDist b).2.le (fun h => by
    have := (Finset.mem_Icc.mp h).2
    omega)
  have hloc := omaLocal v θ ω E a b j.val t c r f hz x' incl hfull hG
  change |f x.val| ≤ _ at hloc
  rw [hf x] at hloc
  have hw := mul_le_mul_of_nonneg_right hloc (show 0 ≤ omaWeight c j.val x.val from (Real.exp_pos _).le)
  change M ≤ (Real.exp (-c * omaDist x.val j.val + r) * |t| +
    Real.exp (-c * omaDist x.val a + r) * |f (a - 1)| +
    Real.exp (-c * omaDist x.val b + r) * |f (b + 1)|) * omaWeight c j.val x.val at hw
  simp only [add_mul] at hw
  have hsrc := omaSource (r := r) (x := x.val) (k := j.val) (t := t) hc
  exact (hx i (Finset.mem_univ _)).trans (show M ≤ _ by linarith only [hw, hl, hh, hsrc])

lemma omaAsymptotic (c : ℝ) (hc : 0 < c) (r : ℕ → ℝ)
    (hr : Filter.Tendsto (fun n : ℕ => r n / (n : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ => (r n + 2) / (n : ℝ)) Filter.atTop (nhds 0) ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < (n : ℝ) / 10 ∧ r n + c - c * ((n : ℝ) / 10) / 2 ≤ -3 := by
  constructor
  · simpa [add_div] using hr.add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  · obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp hr (c / 40) (by positivity)
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (40 * (c + 3) / c)
    refine ⟨max n₁ (max 1 n₂), ?_⟩
    intro n hn
    have hpos : 0 < (n : ℝ) := by
      have ha : 1 ≤ n := le_trans (le_max_left _ _) ((le_max_right _ _).trans hn)
      exact_mod_cast (show 0 < n by omega)
    have ha := hn₁ n ((le_max_left _ _).trans hn)
    rw [Real.dist_eq, sub_zero] at ha
    have hb := (div_lt_iff₀ hpos).mp ((le_abs_self _).trans_lt ha)
    have hcast : (n₂ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast ((le_max_right 1 n₂).trans ((le_max_right n₁ (max 1 n₂)).trans hn))
    have hh := (div_lt_iff₀ hc).mp (hn₂.trans_le hcast)
    exact ⟨by positivity, by nlinarith only [hb, hh]⟩

end OMA.S_mo_299162

open OMA.S_mo_299162

theorem OMA.solution : type_of% @OMA.S_mo_299162.main := by
  classical
  intro v θ ω E c hc r hr
  obtain ⟨hr', n₀, hn₀⟩ := omaAsymptotic c hc r hr
  refine ⟨fun n => r n + 2, hr', n₀, ?_⟩
  intro n N D hn hnN hcard _ hl
  obtain ⟨hL, hs⟩ := hn₀ n hn
  let A := shiftedRestriction v θ ω E D
  have pave (x : D) : ∃ a b : ℤ, Finset.Icc a b ⊆ D ∧
      (∀ y : D, omaDist x.val y.val < (n : ℝ) / 10 → y.val ∈ Finset.Icc a b) ∧
      ResolventBound (Finset.Icc a b) (shiftedRestriction v θ ω E (Finset.Icc a b)) c (r n) := by
    obtain ⟨S, ⟨a, b, rfl⟩, _, hsub, hnear, hG⟩ := hl x
    exact ⟨a, b, hsub, hnear, hG⟩
  have solve := omaSolve v θ ω E D c (r n) ((n : ℝ) / 10) hc hL hs pave
  have hunit : IsUnit A := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro u w huw
    funext i
    have hz : A *ᵥ (u - w) = Pi.single i 0 := by simp [Matrix.mulVec_sub, huw]
    have hi := solve (u - w) i 0 hz i
    simp only [abs_zero, mul_zero] at hi
    have heq : |(u - w) i| * omaWeight c i.val i.val = 0 :=
      le_antisymm hi (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    have hsub := abs_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (Real.exp_pos _).ne')
    exact sub_eq_zero.mp hsub
  refine ⟨hunit, ?_⟩
  intro i j
  have hij : A *ᵥ (fun z : D => A⁻¹ z j) = Pi.single j 1 := by
    have hi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hunit)
    funext z
    change (A * A⁻¹) z j = (Pi.single j 1 : D → ℝ) z
    rw [hi]
    simp only [Matrix.one_apply, Pi.single_apply]
  have hb := solve (fun z : D => A⁻¹ z j) j 1 hij i
  simp only [abs_one, mul_one] at hb
  change |A⁻¹ i j| < Real.exp (-(c / 2) * omaDist i.val j.val + (r n + 2))
  refine lt_of_mul_lt_mul_right ?_ (show 0 ≤ omaWeight c j.val i.val from (Real.exp_pos _).le)
  unfold omaWeight
  rw [← Real.exp_add, show -(c / 2) * omaDist i.val j.val + (r n + 2) +
    c / 2 * omaDist i.val j.val = r n + 2 by ring, Real.exp_add]
  have htwo : (2 : ℝ) < Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  exact hb.trans_lt (by simpa only [mul_comm (2 : ℝ)] using mul_lt_mul_of_pos_left htwo (Real.exp_pos (r n)))