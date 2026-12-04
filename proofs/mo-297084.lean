import OMAStatements.S_mo_297084

open Set Matrix OMA.S_mo_297084

namespace OMAGrid

variable {ι : Type} {n m : ℕ}

def row (A : Matrix ι (Fin n) ℤ) (i : ι) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj i ∘ₗ (A.map Int.cast).mulVecLin

def poly (A : Matrix ι (Fin n) ℤ) (b : ι → ℤ) : Set (Fin n → ℝ) :=
  {x | ∀ i, row A i x ≤ (b i : ℝ)}

lemma row_sum (A : Matrix ι (Fin n) ℤ) (i : ι) (x : Fin n → ℝ) :
    row A i x = ∑ j, (A i j : ℝ) * x j := rfl

lemma closed_poly (A : Matrix ι (Fin n) ℤ) (b : ι → ℤ) : IsClosed (poly A b) := by
  have e : poly A b = ⋂ i, {x | row A i x ≤ (b i : ℝ)} := by ext x; simp [poly]
  rw [e]
  exact isClosed_iInter fun i => isClosed_le (row A i).continuous_of_finiteDimensional continuous_const

lemma convex_poly (A : Matrix ι (Fin n) ℤ) (b : ι → ℤ) : Convex ℝ (poly A b) := by
  intro x hx y hy a c ha hc hac i
  calc
    row A i (a • x + c • y) = a * row A i x + c * row A i y := by simp
    _ ≤ a * (b i : ℝ) + c * (b i : ℝ) := by gcongr; exacts [hx i, hy i]
    _ = (b i : ℝ) := by rw [← add_mul, hac, one_mul]

lemma active_kernel [Finite ι] (A : Matrix ι (Fin n) ℤ) (b : ι → ℤ) {x v : Fin n → ℝ}
    (hx : x ∈ extremePoints ℝ (poly A b))
    (hv : ∀ i, row A i x = (b i : ℝ) → row A i v = 0) : v = 0 := by
  classical
  let S := {i : ι // row A i x ≠ (b i : ℝ)}
  let U : Set ℝ := ⋂ i : S, {t | row A i.1 (x + t • v) < (b i.1 : ℝ)}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt ((row A i.1).continuous_of_finiteDimensional.comp
      (continuous_const.add (continuous_id.smul continuous_const))) continuous_const
  have h0 : (0 : ℝ) ∈ U := by
    apply mem_iInter.mpr
    intro i
    change row A i.1 (x + (0 : ℝ) • v) < (b i.1 : ℝ)
    simpa using lt_of_le_of_ne (hx.1 i.1) i.2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  have hh (t : ℝ) (ht : |t| < ε) : x + t • v ∈ poly A b := by
    have htU : t ∈ U := hball (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
    intro i
    by_cases hi : row A i x = (b i : ℝ)
    · simp [hi, hv i hi]
    · exact le_of_lt (mem_iInter.mp htU ⟨i, hi⟩)
  have hp : |ε / 2| < ε := by rw [abs_of_pos (by linarith)]; linarith
  have hm : |-(ε / 2)| < ε := by simpa using hp
  have hs : x ∈ openSegment ℝ (x + (ε / 2) • v) (x + -(ε / 2) • v) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have eq := (mem_extremePoints.mp hx).2 _ (hh _ hp) _ (hh _ hm) hs
  ext j
  have eqj := congrFun eq.1 j
  change x j + ε / 2 * v j = x j at eqj
  change v j = 0
  exact (mul_eq_zero.mp (add_left_cancel (eqj.trans (add_zero _).symm))).resolve_left (by positivity)

lemma square [Finite ι] (A : Matrix ι (Fin n) ℤ) (b : ι → ℤ) (x : Fin n → ℝ)
    (hk : ∀ v, (∀ i, row A i x = (b i : ℝ) → row A i v = 0) → v = 0) :
    ∃ f : Fin n → ι, (∀ j, row A (f j) x = (b (f j) : ℝ)) ∧
      (A.submatrix f id).det ≠ 0 := by
  classical
  let I := {i : ι // row A i x = (b i : ℝ)}
  let r : I → Fin n → ℝ := fun i j => A i.1 j
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ r
  let : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  let M : Matrix κ (Fin n) ℝ := Matrix.of (r ∘ a)
  have hker (v : Fin n → ℝ) (hv : M.mulVec v = 0) : v = 0 := by
    apply hk v
    intro i hi
    let l : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj () ∘ₗ (Matrix.of (fun _ : Unit => v)).mulVecLin
    have hsub : Submodule.span ℝ (range (r ∘ a)) ≤ LinearMap.ker l := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      change (∑ j, v j * r (a k) j) = 0
      have hh := congrFun hv k
      change (∑ j, r (a k) j * v j) = 0 at hh
      simpa only [mul_comm (v _)] using hh
    rw [hspan] at hsub
    have hzero : r ⟨i, hi⟩ ∈ LinearMap.ker l := hsub (Submodule.subset_span (mem_range_self _))
    change (∑ j, v j * (A i j : ℝ)) = 0 at hzero
    rw [row_sum]
    simpa only [mul_comm (v _)] using hzero
  have hinj : Function.Injective M.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    exact LinearMap.ker_eq_bot'.mpr hker
  have hc₁ := hli.fintype_card_le_finrank
  have hc₂ := LinearMap.finrank_le_finrank_of_injective hinj
  have hc : Fintype.card κ = n := by simp at hc₁ hc₂; omega
  let e : Fin n ≃ κ := (Fintype.equivFinOfCardEq hc).symm
  let f : Fin n → ι := fun j => (a (e j)).1
  let N := A.submatrix f id
  refine ⟨f, fun j => (a (e j)).2, ?_⟩
  intro hz
  have hz' : (N.map (Int.cast : ℤ → ℝ)).det = 0 := by
    change ((Int.castRingHom ℝ).mapMatrix N).det = 0
    rw [← RingHom.map_det, hz, map_zero]
  obtain ⟨v, hv, hvz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz'
  apply hv (hker v ?_)
  funext k
  obtain ⟨j, rfl⟩ := e.surjective k
  exact congrFun hvz j

lemma sumBound {B : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, (M i j).natAbs ≤ B) : M.det.natAbs ≤ n.factorial * B^n := by
  have hh : |M.det| ≤ (n.factorial * B^n : ℕ) := by
    rw [Matrix.det_apply']
    push_cast
    calc
      _ ≤ ∑ σ : Equiv.Perm (Fin n), |(Equiv.Perm.sign σ : ℤ) * ∏ i, M (σ i) i| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), (B : ℤ)^n := by
        gcongr with σ _
        have hs : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
          rw [← Int.natCast_natAbs, Int.units_natAbs]; norm_num
        rw [abs_mul, hs, one_mul, Finset.abs_prod]
        simpa using (Finset.prod_le_prod (fun i _ => abs_nonneg (M (σ i) i)) (fun i _ => by
          rw [← Int.natCast_natAbs]; exact_mod_cast h (σ i) i) :
          (∏ i : Fin n, |M (σ i) i|) ≤ ∏ _i : Fin n, (B : ℤ))
      _ = _ := by simp [Fintype.card_perm]
  rw [← Int.natCast_natAbs] at hh
  exact_mod_cast hh

lemma cramer_cert (A : Matrix ι (Fin n) ℤ) (b : ι → ℤ) (x : Fin n → ℝ)
    (f : Fin n → ι) (h : ∀ i, row A (f i) x = (b (f i) : ℝ)) :
    let M := A.submatrix f id
    ∀ j, (M.det : ℝ) * x j = ((M.updateCol j (b ∘ f)).det : ℝ) := by
  dsimp only
  intro j
  let M := A.submatrix f id
  let N := (Int.castRingHom ℝ).mapMatrix M
  have hx : N.mulVec x = fun i => (b (f i) : ℝ) := funext h
  have hh := congrFun (congrArg (fun K : Matrix (Fin n) (Fin n) ℝ => K.mulVec x) (Matrix.adjugate_mul N)) j
  rw [← Matrix.mulVec_mulVec, hx, Matrix.smul_mulVec, Matrix.one_mulVec] at hh
  change N.adjugate.mulVec (fun i => (b (f i) : ℝ)) j = N.det * x j at hh
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply] at hh
  change (M.det : ℝ) * x j = ((M.updateCol j (b ∘ f)).det : ℝ)
  have e : (M.det : ℝ) = N.det := RingHom.map_det (Int.castRingHom ℝ) M
  have e' : ((M.updateCol j (b ∘ f)).det : ℝ) = (N.updateCol j (fun i => (b (f i) : ℝ))).det := by
    change (Int.castRingHom ℝ) _ = _
    rw [RingHom.map_det]
    congr 1
    ext i k
    by_cases hk : k = j <;> simp [hk, N, Function.comp_def]
  rw [e, e']
  exact hh.symm

lemma abs_cast (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

lemma realBound {a t : ℤ} {x : ℝ} {D : ℕ} (h : (a : ℝ)*x = (t : ℝ))
    (ha : a ≠ 0) (ht : t.natAbs ≤ D) : |x| ≤ (D : ℝ) := by
  have h1 : (1 : ℝ) ≤ |(a : ℝ)| := by
    rw [← abs_cast]; exact_mod_cast (show 1 ≤ a.natAbs by omega)
  have ht' : |(t : ℝ)| ≤ (D : ℝ) := by rw [← abs_cast]; exact_mod_cast ht
  calc
    |x| = 1 * |x| := by ring
    _ ≤ |(a : ℝ)| * |x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |(t : ℝ)| := by rw [← abs_mul, h]
    _ ≤ _ := ht'

lemma vertex_bound [Finite ι] (A : Matrix ι (Fin n) ℤ) (b : ι → ℤ) (B : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ B) (hb : ∀ i, (b i).natAbs ≤ B)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (poly A b)) :
    x ∈ Metric.closedBall 0 (n.factorial * B^n : ℕ) := by
  obtain ⟨f, hf, hd⟩ := square A b x (fun _ hv => active_kernel A b hx hv)
  have he := cramer_cert A b x f hf
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  intro j
  rw [Real.norm_eq_abs]
  apply realBound (he j) hd
  apply sumBound
  intro i k
  by_cases hk : k = j <;> simp [hk, Function.comp_def, hA, hb]

lemma vertex_grid [Finite ι] (A : Matrix ι (Fin n) ℤ) (b : ι → ℤ) (B : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ B)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (poly A b)) :
    ∃ z : Fin n → ℤ, ∀ j, (z j : ℝ) = ((n.factorial * B^n).factorial : ℝ) * x j := by
  obtain ⟨f, hf, hd⟩ := square A b x (fun _ hv => active_kernel A b hx hv)
  have hD := sumBound (A.submatrix f id) (fun i j => hA (f i) j)
  obtain ⟨k, hk⟩ : (A.submatrix f id).det ∣ ((n.factorial * B^n).factorial : ℤ) :=
    Int.ofNat_dvd_right.mpr (Nat.dvd_factorial (by omega) hD)
  have hk' : ((n.factorial * B^n).factorial : ℝ) = ((A.submatrix f id).det : ℝ) * (k : ℝ) := by exact_mod_cast hk
  have he := cramer_cert A b x f hf
  refine ⟨fun j => k * ((A.submatrix f id).updateCol j (b ∘ f)).det, fun j => ?_⟩
  rw [hk', Int.cast_mul, ← he j]
  ring

lemma ext_subset {P T : Set (Fin n → ℝ)} (hP : IsCompact P) (hc : Convex ℝ P)
    (hT : IsClosed T) (ht : Convex ℝ T) (h : extremePoints ℝ P ⊆ T) : P ⊆ T := by
  rw [← closure_convexHull_extremePoints hP hc]
  exact closure_minimal (convexHull_min h ht) hT

def nz (A : Matrix ι (Fin n) ℤ) (i : ι) : Prop := ∃ j, A i j ≠ 0

lemma interior_strict (A : Matrix ι (Fin n) ℤ) (b : ι → ℤ) {x : Fin n → ℝ}
    (hx : x ∈ interior (poly A b)) (i : ι) (hi : nz A i) : row A i x < (b i : ℝ) := by
  obtain ⟨j, hj⟩ := hi
  apply lt_of_le_of_ne (interior_subset hx i)
  intro he
  let v : Fin n → ℝ := Pi.single j (A i j : ℝ)
  have hv : 0 < row A i v := by
    rw [row_sum]
    classical
    have e : (∑ k, (A i k : ℝ) * v k) = (A i j : ℝ) * (A i j : ℝ) := by
      rw [Finset.sum_eq_single j]
      · simp [v]
      · intro k _ hk; simp [v, Pi.single_eq_of_ne hk]
      · simp
    rw [e]
    exact mul_self_pos.mpr (by exact_mod_cast hj)
  let f : ℝ → Fin n → ℝ := fun t => x + t • v
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (0 : ℝ) ∈ f ⁻¹' interior (poly A b) := by simpa [f] using hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_interior.preimage hf).mem_nhds h0)
  have hpos : 0 < ε / 2 := by positivity
  have hhalf := hball (show ε / 2 ∈ Metric.ball (0 : ℝ) ε from by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]; linarith)
  have hle := interior_subset (show f (ε/2) ∈ interior (poly A b) from hhalf) i
  have hmul := mul_pos hpos hv
  simp [f, he, hmul.not_ge] at hle

lemma strict_interior [Finite ι] (A : Matrix ι (Fin n) ℤ) (b : ι → ℤ)
    (hne : (poly A b).Nonempty)
    (h : ∀ i, nz A i → ∃ x ∈ poly A b, row A i x < (b i : ℝ)) :
    (interior (poly A b)).Nonempty := by
  classical
  let := Fintype.ofFinite ι
  let I := {i : ι // nz A i}
  have many (s : Finset I) : ∃ x ∈ poly A b, ∀ i ∈ s, row A i.1 x < (b i.1 : ℝ) := by
    induction s using Finset.induction_on with
    | empty => obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, by simp⟩
    | insert i s _ ih =>
      obtain ⟨x, hx, hs⟩ := ih
      obtain ⟨y, hy, hi⟩ := h i.1 i.2
      refine ⟨(1/2 : ℝ) • x + (1/2 : ℝ) • y, ?_, ?_⟩
      · intro j
        simp only [map_add, map_smul, smul_eq_mul]
        have := hx j; have := hy j; linarith
      · intro j hj
        simp only [map_add, map_smul, smul_eq_mul]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · have := hx j.1; linarith
        · have := hy j.1; have := hs j hj; linarith
  obtain ⟨x, hx, hs⟩ := many Finset.univ
  let U : Set (Fin n → ℝ) := ⋂ i : I, {y | row A i.1 y < (b i.1 : ℝ)}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt (row A i.1).continuous_of_finiteDimensional continuous_const
  refine ⟨x, interior_maximal (fun y hy i => ?_) hU (mem_iInter.mpr fun i => hs i (Finset.mem_univ i))⟩
  by_cases hi : nz A i
  · exact (mem_iInter.mp hy ⟨i, hi⟩).le
  · have hz (j : Fin n) : A i j = 0 := by by_contra hj; exact hi ⟨j, hj⟩
    have hh := hx i
    simpa [row_sum, hz] using hh

lemma strict_vertex (A : Matrix ι (Fin n) ℤ) (b : ι → ℤ) (hP : IsCompact (poly A b))
    (i : ι) {x : Fin n → ℝ} (hx : x ∈ poly A b)
    (h : row A i x < (b i : ℝ)) : ∃ y ∈ extremePoints ℝ (poly A b), row A i y < (b i : ℝ) := by
  by_contra! hn
  let T : Set (Fin n → ℝ) := {y | (b i : ℝ) ≤ row A i y}
  have ht : Convex ℝ T := by
    intro y hy z hz a c ha hc hac
    change (b i : ℝ) ≤ row A i (a • y + c • z)
    simp only [map_add, map_smul, smul_eq_mul]
    calc
      (b i : ℝ) = a * (b i : ℝ) + c * (b i : ℝ) := by rw [← add_mul, hac, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hy ha) (mul_le_mul_of_nonneg_left hz hc)
  exact (not_le_of_gt h) (ext_subset hP (convex_poly A b) (isClosed_le continuous_const (row A i).continuous_of_finiteDimensional) ht hn hx)

def clipA (A : Matrix ι (Fin n) ℤ) : Matrix (ι ⊕ (Fin n ⊕ Fin n)) (Fin n) ℤ :=
  Matrix.of (Sum.elim A (Sum.elim (fun i j => if i = j then 1 else 0) (fun i j => if i = j then -1 else 0)))

def clipb (b : ι → ℤ) (R : ℕ) : ι ⊕ (Fin n ⊕ Fin n) → ℤ := Sum.elim b (fun _ => R)

lemma clip_eq (A : Matrix ι (Fin n) ℤ) (b : ι → ℤ) (R : ℕ) :
    poly (clipA A) (clipb b R) = poly A b ∩ Metric.closedBall 0 (R : ℝ) := by
  ext x
  have e₁ (i : Fin n) : row (clipA A) (.inr (.inl i)) x = x i := by
    have h (j : Fin n) : clipA A (.inr (.inl i)) j = if i = j then 1 else 0 := rfl
    simp [row_sum, h]
  have e₂ (i : Fin n) : row (clipA A) (.inr (.inr i)) x = -x i := by
    have h (j : Fin n) : clipA A (.inr (.inr i)) j = if i = j then -1 else 0 := rfl
    simp [row_sum, h]
  simp only [poly, mem_ofPred_eq, mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R), Real.norm_eq_abs, abs_le]
  constructor
  · intro h
    refine ⟨fun i => h (.inl i), fun j => ⟨?_, ?_⟩⟩
    · have hj := h (.inr (.inr j)); rw [e₂] at hj; change -x j ≤ ((R : ℤ) : ℝ) at hj
      push_cast at hj; linarith
    · have hj := h (.inr (.inl j)); rw [e₁] at hj; exact_mod_cast hj
  · rintro ⟨h, hx⟩ (i | i)
    · exact h i
    · cases i with
      | inl j => rw [e₁]; exact_mod_cast (hx j).2
      | inr j => rw [e₂]; change -x j ≤ ((R : ℤ) : ℝ); push_cast; linarith [(hx j).1]

lemma clip_coeff (A : Matrix ι (Fin n) ℤ) (B : ℕ) (h : ∀ i j, (A i j).natAbs ≤ B) :
    ∀ i j, (clipA A i j).natAbs ≤ max 1 B := by
  intro i j
  rcases i with i | (i | i)
  · exact (h i j).trans (le_max_right _ _)
  · change (if i = j then (1 : ℤ) else 0).natAbs ≤ _
    split <;> simp
  · change (if i = j then (-1 : ℤ) else 0).natAbs ≤ _
    split <;> simp

lemma below_box {P : Set (Fin n → ℝ)} (hP : Convex ℝ P) {R r : ℝ} (hr : r < R)
    (hn : (P ∩ Metric.closedBall 0 R).Nonempty)
    (h : P ∩ Metric.closedBall 0 R ⊆ Metric.closedBall 0 r) :
    P ⊆ Metric.closedBall 0 r := by
  obtain ⟨a, ha, haR⟩ := hn
  intro x hx
  by_cases hxR : ‖x‖ ≤ R
  · exact h ⟨hx, by simpa using hxR⟩
  have ha' : ‖a‖ ≤ r := by simpa using h ⟨ha, haR⟩
  let f : ℝ → Fin n → ℝ := fun t => (1-t) • a + t • x
  have hf : Continuous f := (continuous_const.sub continuous_id).smul continuous_const |>.add (continuous_id.smul continuous_const)
  have he : R ∈ Icc (‖f 0‖) (‖f 1‖) := by
    constructor
    · simpa [f] using ha'.trans hr.le
    · simpa [f] using le_of_lt (lt_of_not_ge hxR)
  obtain ⟨t, ht, htR⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf.norm.continuousOn he
  have hmem : f t ∈ P := hP ha hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hh := h ⟨hmem, by simpa using htR.le⟩
  have : ‖f t‖ ≤ r := by simpa using hh
  exact (not_le_of_gt hr (htR ▸ this)).elim

lemma row_scaled (A : Matrix ι (Fin n) ℤ) (i : ι) (x : Fin n → ℝ) (z : Fin n → ℤ)
    (L : ℕ) (h : ∀ j, (z j : ℝ) = (L : ℝ) * x j) :
    (A.mulVec z i : ℝ) = (L : ℝ) * row A i x := by
  have he : (fun j => (z j : ℝ)) = (L : ℝ) • x := funext h
  have hrow : (A.mulVec z i : ℝ) = row A i (fun j => (z j : ℝ)) := by
    simp [row, Matrix.mulVec, dotProduct]
  rw [hrow, he, map_smul, smul_eq_mul]

lemma ball_scaled {L : ℕ} {z : Fin n → ℤ} {x : Fin n → ℝ}
    (h : ∀ j, (z j : ℝ) = (L : ℝ) * x j) (j : Fin n) :
    ((z j).natAbs : ℝ) = (L : ℝ) * |x j| := by
  rw [abs_cast, h, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]

lemma intBox_iff {R : ℕ} {z : Fin n → ℤ} : z ∈ integerBox n R ↔ ∀ j, (z j).natAbs ≤ R := by
  rw [integerBox, Finset.mem_Icc]
  constructor
  · rintro ⟨hl, hu⟩ j
    have h := abs_le.mpr ⟨hl j, hu j⟩
    rw [← Int.natCast_natAbs] at h
    exact Int.ofNat_le.mp h
  · intro h
    have hh (j : Fin n) : |z j| ≤ (R : ℤ) := by rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr (h j)
    exact ⟨fun j => (abs_le.mp (hh j)).1, fun j => (abs_le.mp (hh j)).2⟩

noncomputable def grid (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (R L : ℕ) : Finset (Fin n → ℤ) := by
  classical
  exact (integerBox n (R * L)).filter (fun z => ∀ i, A.mulVec z i ≤ (L : ℤ) * b i)

lemma grid_iff (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (R L : ℕ) (hL : 0 < L)
    {z : Fin n → ℤ} {x : Fin n → ℝ} (h : ∀ j, (z j : ℝ) = (L : ℝ) * x j) :
    z ∈ grid A b R L ↔ x ∈ poly A b ∩ Metric.closedBall 0 (R : ℝ) := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  rw [grid, Finset.mem_filter, intBox_iff, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)]
  have h1 (j : Fin n) : (z j).natAbs ≤ R * L ↔ ‖x j‖ ≤ (R : ℝ) := by
    rw [← Nat.cast_le (α := ℝ), ball_scaled h j, Nat.cast_mul, mul_comm (R : ℝ),
      mul_le_mul_iff_right₀ hL', Real.norm_eq_abs]
  have h2 (i : Fin m) : A.mulVec z i ≤ (L : ℤ) * b i ↔ row A i x ≤ (b i : ℝ) := by
    rw [← Int.cast_le (R := ℝ), row_scaled A i x z L h, Int.cast_mul, Int.cast_natCast,
      mul_le_mul_iff_right₀ hL']
  simp only [h1, h2, poly, Set.mem_ofPred_eq, and_comm]

lemma grid_strict (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (L : ℕ) (hL : 0 < L)
    {z : Fin n → ℤ} {x : Fin n → ℝ} (h : ∀ j, (z j : ℝ) = (L : ℝ) * x j) (i : Fin m) :
    A.mulVec z i < (L : ℤ) * b i ↔ row A i x < (b i : ℝ) := by
  rw [← Int.cast_lt (R := ℝ), row_scaled A i x z L h, Int.cast_mul, Int.cast_natCast,
    mul_lt_mul_iff_right₀ (by exact_mod_cast hL : 0 < (L : ℝ))]

lemma count_box (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (R : ℕ)
    (hb : poly A b ⊆ Metric.closedBall 0 (R : ℝ)) :
    ((integerBox n R).filter (fun z => ∀ i, A.mulVec z i ≤ b i)).card = latticeCount A b := by
  classical
  let S := (integerBox n R).filter (fun z => ∀ i, A.mulVec z i ≤ b i)
  have he : (S : Set (Fin n → ℤ)) = {z | (fun j => (z j : ℝ)) ∈ feasible A b} := by
    ext z
    have hh (j : Fin n) : (z j : ℝ) = ((1 : ℕ) : ℝ) * (z j : ℝ) := by norm_num
    have h := grid_iff A b R 1 (by decide) (z := z) (x := fun j => (z j : ℝ)) hh
    rw [inter_eq_left.mpr hb] at h
    change z ∈ S ↔ (fun j => (z j : ℝ)) ∈ poly A b
    rw [← h]
    simp [S, grid]
  rw [latticeCount, ← he, Set.ncard_coe_finset]

set_option maxHeartbeats 1000000 in
lemma score_correct (B : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (hB : CoefficientsBounded B A b) (k : ℕ) :
    gridScore B A b = (k : WithBot ℕ) ↔ IsAdmissible (feasible A b) ∧ latticeCount A b = k := by
  classical
  let D := n.factorial * (max 1 B)^n
  let R := D+1
  let L := D.factorial
  let G := grid A b R L
  let P := poly A b
  let Q := poly (clipA A) (clipb b R)
  let Test := G.Nonempty ∧ (∀ z ∈ G, ∀ j, (z j).natAbs < R * L) ∧
    (∀ i, nz A i → ∃ z ∈ G, A.mulVec z i < (L : ℤ) * b i)
  have hq : Q = P ∩ Metric.closedBall 0 (R : ℝ) := clip_eq A b R
  have hL : 0 < L := Nat.factorial_pos _
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hR : 0 < R := by dsimp [R]; omega
  have hrD : (D : ℝ) < (R : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_self D)
  have hA i j : (A i j).natAbs ≤ max 1 B := (hB.1 i j).trans (le_max_right _ _)
  have hb i : (b i).natAbs ≤ max 1 B := (hB.2 i).trans (le_max_right _ _)
  have hcP : Convex ℝ P := convex_poly A b
  have geq {z : Fin n → ℤ} {x : Fin n → ℝ} (h : ∀ j, (z j : ℝ) = (L : ℝ) * x j) : z ∈ G ↔ x ∈ Q := by
    rw [hq]; exact grid_iff A b R L hL h
  let decode (z : Fin n → ℤ) (j : Fin n) := (z j : ℝ) / (L : ℝ)
  have hdecode (z : Fin n → ℤ) (j : Fin n) : (z j : ℝ) = (L : ℝ) * decode z j := by
    dsimp [decode]; field_simp
  have admiss_of : Test → IsAdmissible (feasible A b) ∧ P ⊆ Metric.closedBall 0 (R : ℝ) := by
    rintro ⟨⟨z, hz⟩, hbd, hst⟩
    have hne : Q.Nonempty := ⟨decode z, (geq (hdecode z)).mp hz⟩
    let r := ((R*L-1 : ℕ) : ℝ) / (L : ℝ)
    have hr : r < (R : ℝ) := by
      apply (div_lt_iff₀ hL').mpr
      exact_mod_cast (show R*L-1 < R*L from Nat.sub_lt (Nat.mul_pos hR hL) (by decide))
    have hqcomp : IsCompact Q := by
      rw [hq]
      exact (isCompact_closedBall 0 _).inter_left (closed_poly A b)
    have hqsmall : Q ⊆ Metric.closedBall 0 r := by
      apply ext_subset hqcomp (convex_poly _ _) Metric.isClosed_closedBall (convex_closedBall ..)
      intro x hx
      obtain ⟨w, hw⟩ := vertex_grid (clipA A) (clipb b R) (max 1 B) (clip_coeff A B hB.1) hx
      have hwG := (geq hw).mpr hx.1
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by dsimp [r]; positivity)]
      intro j
      rw [Real.norm_eq_abs, show r = _ / (L : ℝ) from rfl, le_div_iff₀ hL', mul_comm, ← ball_scaled hw j]
      exact_mod_cast (show (w j).natAbs ≤ R*L-1 by have := hbd w hwG j; omega)
    have hPs := below_box hcP hr (hq ▸ hne) (hq ▸ hqsmall)
    have hPR : P ⊆ Metric.closedBall 0 (R : ℝ) := fun x hx => (hPs hx).trans hr.le
    have hbounded : Bornology.IsBounded (Metric.closedBall (0 : Fin n → ℝ) (R : ℝ)) :=
      (isCompact_closedBall _ _).isBounded
    refine ⟨⟨closed_poly A b, hbounded.subset hPR, hcP, ?_⟩, hPR⟩
    apply strict_interior A b (hne.mono (hq.symm ▸ inter_subset_left))
    intro i hi
    obtain ⟨w, hw, hws⟩ := hst i hi
    exact ⟨decode w, (hq ▸ (geq (hdecode w)).mp hw).1, (grid_strict A b L hL (hdecode w) i).mp hws⟩
  have test_of (ha : IsAdmissible (feasible A b)) : Test := by
    have hc : IsCompact P := Metric.isCompact_of_isClosed_isBounded ha.1 ha.2.1
    obtain ⟨x, hx⟩ := ha.2.2.2
    have hPsmall : P ⊆ Metric.closedBall 0 (D : ℝ) :=
      ext_subset hc hcP Metric.isClosed_closedBall (convex_closedBall ..) (fun _ hy => vertex_bound A b (max 1 B) hA hb hy)
    have hPR : P ⊆ Metric.closedBall 0 (R : ℝ) := fun y hy => (hPsmall hy).trans hrD.le
    have hv {y : Fin n → ℝ} (hy : y ∈ extremePoints ℝ P) :
        ∃ z ∈ G, ∀ j, (z j : ℝ) = (L : ℝ) * y j := by
      obtain ⟨w, hw⟩ := vertex_grid A b (max 1 B) hA hy
      exact ⟨w, (geq hw).mpr (hq.symm ▸ ⟨hy.1, hPR hy.1⟩), hw⟩
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨y, hy⟩ := hc.extremePoints_nonempty ⟨x, interior_subset hx⟩
      obtain ⟨w, hw, _⟩ := hv hy
      exact ⟨w, hw⟩
    · intro w hw j
      have hm := hPsmall (hq ▸ (geq (hdecode w)).mp hw).1
      have hj := (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg D)).mp (show ‖decode w‖ ≤ (D : ℝ) by simpa using hm) j
      rw [Real.norm_eq_abs] at hj
      apply (Nat.cast_lt (α := ℝ)).mp
      rw [ball_scaled (hdecode w) j, Nat.cast_mul, mul_comm (R : ℝ), mul_lt_mul_iff_right₀ hL']
      exact hj.trans_lt hrD
    · intro i hi
      obtain ⟨y, hy, hys⟩ := strict_vertex A b hc i (interior_subset hx) (interior_strict A b hx i hi)
      obtain ⟨w, hw, hwy⟩ := hv hy
      exact ⟨w, hw, (grid_strict A b L hL hwy i).mpr hys⟩
  have hscore : gridScore B A b =
      (if Test then (((integerBox n R).filter (fun z => ∀ i, A.mulVec z i ≤ b i)).card : WithBot ℕ) else ⊥) := by
    unfold gridScore
    dsimp only
    split <;> rename_i h
    · have ht : Test := h
      rw [if_pos ht]
    · have ht : ¬ Test := h
      rw [if_neg ht]
  rw [hscore]
  by_cases ht : Test
  · obtain ⟨ha, hball⟩ := admiss_of ht
    rw [if_pos ht, count_box A b R hball]
    exact ⟨fun h => ⟨ha, WithBot.coe_eq_coe.mp h⟩, fun h => WithBot.coe_eq_coe.mpr h.2⟩
  · rw [if_neg ht]
    exact ⟨fun h => (WithBot.bot_ne_coe h).elim, fun h => (ht (test_of h.1)).elim⟩

lemma mem_product' {α β : Type} (s : Finset α) (t : Finset β) (p : α × β) :
    p ∈ s.product t ↔ p.1 ∈ s ∧ p.2 ∈ t := Finset.mem_product

lemma exact_part (n m B : ℕ) :
    (exactMaximum n m B = ⊥ ↔ attainableCounts n m B = ∅) ∧
      ∀ k : ℕ, exactMaximum n m B = (k : WithBot ℕ) ↔ IsGreatest (attainableCounts n m B) k := by
  classical
  let mats := Finset.Icc (fun (_ : Fin m) (_ : Fin n) => -(B : ℤ)) (fun (_ : Fin m) (_ : Fin n) => (B : ℤ))
  let s := mats.product (integerBox m B)
  let F : ((Fin m → Fin n → ℤ) × (Fin m → ℤ)) → WithBot ℕ := fun p => gridScore B (Matrix.of p.1) p.2
  have hmem (p : (Fin m → Fin n → ℤ) × (Fin m → ℤ)) : p ∈ s ↔ CoefficientsBounded B (Matrix.of p.1) p.2 := by
    change p ∈ mats.product (integerBox m B) ↔ _
    rw [mem_product']
    change (p.1 ∈ Finset.Icc _ _ ∧ p.2 ∈ Finset.Icc _ _) ↔ _
    rw [Finset.mem_Icc, Finset.mem_Icc]
    have h (a : ℤ) : (-(B : ℤ) ≤ a ∧ a ≤ (B : ℤ)) ↔ a.natAbs ≤ B := by
      rw [← abs_le, ← Int.natCast_natAbs, Int.ofNat_le]
    constructor
    · rintro ⟨⟨hl, hu⟩, ⟨gl, gu⟩⟩
      exact ⟨fun i j => (h _).mp ⟨hl i j, hu i j⟩, fun i => (h _).mp ⟨gl i, gu i⟩⟩
    · rintro ⟨ha, hb⟩
      exact ⟨⟨fun i j => ((h _).mpr (ha i j)).1, fun i j => ((h _).mpr (ha i j)).2⟩,
        ⟨fun i => ((h _).mpr (hb i)).1, fun i => ((h _).mpr (hb i)).2⟩⟩
  have hchar (k : ℕ) : k ∈ attainableCounts n m B ↔ ∃ p ∈ s, F p = (k : WithBot ℕ) := by
    constructor
    · rintro ⟨A, b, hB, ha, hk⟩
      exact ⟨⟨A, b⟩, (hmem _).mpr hB, (score_correct _ _ _ hB k).mpr ⟨ha, hk⟩⟩
    · rintro ⟨p, hp, he⟩
      have hb := (hmem p).mp hp
      exact ⟨Matrix.of p.1, p.2, hb, (score_correct _ _ _ hb k).mp he⟩
  change (s.sup F = ⊥ ↔ _) ∧ ∀ k, s.sup F = _ ↔ _
  have hs : s.Nonempty := ⟨⟨0, 0⟩, (hmem _).mpr (by simp [CoefficientsBounded])⟩
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup s hs F
  have upper {q} (hq : q ∈ s) : F q ≤ s.sup F := Finset.le_sup hq
  constructor
  · constructor
    · intro hb
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨q, hq, eq⟩ := (hchar k).mp hk
      simpa [eq, hb] using upper hq
    · intro hempty
      cases hv : F p with
      | bot => exact he.trans hv
      | coe k => exact (by simpa [hempty] using (hchar k).mpr ⟨p, hp, hv⟩ : False).elim
  · intro k
    constructor
    · intro hk
      refine ⟨(hchar _).mpr ⟨p, hp, he.symm.trans hk⟩, ?_⟩
      intro j hj
      obtain ⟨q, hq, eq⟩ := (hchar j).mp hj
      have hh := upper hq
      rw [eq, hk] at hh
      exact WithBot.coe_le_coe.mp hh
    · rintro ⟨hk, hmax⟩
      obtain ⟨q, hq, eq⟩ := (hchar k).mp hk
      apply le_antisymm _ (eq ▸ upper hq)
      rw [he]
      cases hv : F p with
      | bot => exact bot_le
      | coe j => exact WithBot.coe_le_coe.mpr (hmax ((hchar j).mpr ⟨p, hp, hv⟩))

def cubeA (n : ℕ) : Matrix (Fin (n+n)) (Fin n) ℤ := Matrix.of
  (Fin.addCases (fun i j => if i = j then 1 else 0) (fun i j => if i = j then -1 else 0))

def cubeb (n : ℕ) : Fin (n+n) → ℤ := Fin.addCases (fun _ => 1) (fun _ => 0)

@[local simp] lemma addCases_addNat {n : ℕ} {α : Type} (l r : Fin n → α) (i : Fin n) :
    Fin.addCases l r (i.addNat n) = r i := by rw [← Fin.natAdd_eq_addNat, Fin.addCases_right]

lemma cube_mem (x : Fin n → ℝ) : x ∈ feasible (cubeA n) (cubeb n) ↔
    ∀ j, 0 ≤ x j ∧ x j ≤ 1 := by
  have eu (j : Fin n) : row (cubeA n) (Fin.castAdd n j) x = x j := by simp [row_sum, cubeA]
  have el (j : Fin n) : row (cubeA n) (j.addNat n) x = -x j := by simp [row_sum, cubeA]
  change (∀ i, row (cubeA n) i x ≤ (cubeb n i : ℝ)) ↔ _
  constructor
  · intro h j
    have h₁ := h (Fin.castAdd n j)
    have h₂ := h (j.addNat n)
    simp [eu, el, cubeb] at h₁ h₂
    exact ⟨h₂, h₁⟩
  · intro h i
    refine Fin.addCases (motive := fun i => row (cubeA n) i x ≤ (cubeb n i : ℝ)) ?_ ?_ i
    · intro j; simpa [eu, cubeb] using (h j).2
    · intro j; simpa [el, cubeb] using (h j).1

lemma cube_adm (n : ℕ) : IsAdmissible (feasible (cubeA n) (cubeb n)) := by
  have e : feasible (cubeA n) (cubeb n) = Icc (0 : Fin n → ℝ) 1 := by
    ext x; rw [cube_mem]; exact forall_and
  rw [e]
  refine ⟨isClosed_Icc, isCompact_Icc.isBounded, convex_Icc _ _, ?_⟩
  let U : Set (Fin n → ℝ) := ⋂ j, {x | 0 < x j ∧ x j < 1}
  have hU : IsOpen U := isOpen_iInter_of_finite fun j =>
    (isOpen_lt continuous_const (continuous_apply j)).inter (isOpen_lt (continuous_apply j) continuous_const)
  refine ⟨fun _ => 1/2, interior_maximal (fun x hx => ?_) hU (mem_iInter.mpr fun j => by norm_num)⟩
  exact ⟨fun j => (mem_iInter.mp hx j).1.le, fun j => (mem_iInter.mp hx j).2.le⟩

lemma cube_coeff (n : ℕ) : CoefficientsBounded 1 (cubeA n) (cubeb n) := by
  constructor
  · intro i j
    refine Fin.addCases (motive := fun i => ((cubeA n) i j).natAbs ≤ 1) ?_ ?_ i <;>
      intro k <;> by_cases hj : k = j <;> simp [cubeA, hj]
  · intro i
    refine Fin.addCases (motive := fun i => (cubeb n i).natAbs ≤ 1) ?_ ?_ i <;> intro k <;> simp [cubeb]

lemma cube_count (n : ℕ) : latticeCount (cubeA n) (cubeb n) = 2^n := by
  classical
  let S := {z : Fin n → ℤ | (fun j => (z j : ℝ)) ∈ feasible (cubeA n) (cubeb n)}
  have hS (z : Fin n → ℤ) : z ∈ S ↔ ∀ j, 0 ≤ z j ∧ z j ≤ 1 := by
    change (fun j => (z j : ℝ)) ∈ feasible (cubeA n) (cubeb n) ↔ _
    rw [cube_mem]; norm_cast
  let e : S ≃ (Fin n → Fin 2) :=
    { toFun := fun z j => ⟨(z.1 j).toNat, by have := ((hS z.1).mp z.2) j; omega⟩
      invFun := fun f => ⟨fun j => (f j).val, (hS _).mpr fun j => by have := (f j).isLt; omega⟩
      left_inv := by intro z; ext j; have := ((hS z.1).mp z.2) j; simp; omega
      right_inv := by intro f; ext j; simp }
  change S.ncard = _
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card]
  simp

lemma growth : (∃ (n m : ℕ → ℕ)
        (A : (d : ℕ) → Matrix (Fin (m d)) (Fin (n d)) ℤ)
        (b : (d : ℕ) → Fin (m d) → ℤ)
        (C : ℕ) (g : ℕ → ℝ),
      (∀ c : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → c * (d : ℝ) ≤ g d) ∧
      (∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
        IsAdmissible (feasible (A d) (b d)) ∧
        CoefficientsBounded (2 ^ (C * d)) (A d) (b d) ∧
        (latticeCount (A d) (b d) : ℝ) = Real.rpow 2 (Real.rpow 2 (g d)))) := by
  let N : ℕ → ℕ := fun d => 2^(d^2)
  refine ⟨N, fun d => N d + N d, fun d => cubeA (N d), fun d => cubeb (N d), 0,
    fun d => ((d^2 : ℕ) : ℝ), ?_, ⟨0, fun d _ => ⟨cube_adm _, by simpa using cube_coeff (N d), ?_⟩⟩⟩
  · intro c
    obtain ⟨k, hk⟩ := exists_nat_ge c
    refine ⟨k, fun d hd => ?_⟩
    push_cast
    exact (mul_le_mul_of_nonneg_right (hk.trans (by exact_mod_cast hd)) (Nat.cast_nonneg d)).trans_eq (pow_two _).symm
  · rw [cube_count]
    change ((2 ^ (2 ^ d^2) : ℕ) : ℝ) = (2 : ℝ) ^ ((2 : ℝ) ^ ((d^2 : ℕ) : ℝ))
    rw [Real.rpow_natCast, ← show ((2 : ℕ) : ℝ) = 2 by norm_num, ← Nat.cast_pow, Real.rpow_natCast, Nat.cast_pow]

end OMAGrid

theorem OMA.solution : type_of% @OMA.S_mo_297084.main := by
  exact ⟨OMAGrid.exact_part, OMAGrid.growth⟩