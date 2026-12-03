import OMAStatements.S_mo_368982
open scoped BigOperators NNReal ENNReal
namespace OMA.S_mo_368982
variable {n m : ℕ}
abbrev P (n : ℕ) := Fin n → ℝ
noncomputable def cv (n : ℕ) : Vec n ≃L[ℝ] P n := PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)
noncomputable def bv (i : Fin n) : Vec n := WithLp.toLp 2 (Pi.single i 1)
noncomputable def coord (i : Fin n) : Vec n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i
lemma basisV_expand (x : Vec n) : ∑ i, coord i x • bv i = x := by
  let b := PiLp.basisFun 2 ℝ (Fin n)
  simpa [b, coord, bv] using b.sum_repr x
lemma basisV_norm (i : Fin n) : ‖bv i‖ = 1 := by simp [bv]
lemma coord_bound (i : Fin n) (x : Vec n) : ‖coord i x‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
lemma coord_basis (i j : Fin n) : coord i (bv j) = if j = i then 1 else 0 := by
  change (Pi.single j 1 : P n) i = _
  simp [Pi.single_apply, eq_comm]
lemma cubeNorm (q x : Vec n) {r : ℝ} (hr : 0 < r) : InCube q r x ↔ ‖cv n x - cv n q‖ < r := by
  rw [pi_norm_lt_iff hr]
  rfl
lemma denseRP : DenseRange (@realPoint n) := by
  have hd : DenseRange (fun q : RationalPoint n => cv n (realPoint q)) := by
    rw [Metric.denseRange_iff]
    intro x ε hε
    have hh (i : Fin n) := Metric.denseRange_iff.mp (Rat.denseRange_cast (𝕜 := ℝ)) (x i) ε hε
    choose q hq using hh
    refine ⟨q, ?_⟩
    rw [dist_eq_norm, pi_norm_lt_iff hε]
    intro i
    change ‖x i - (q i : ℝ)‖ < ε
    simpa only [dist_eq_norm] using hq i
  simpa [Function.comp_def] using (cv n).symm.surjective.denseRange.comp hd (cv n).symm.continuous
lemma sum_coord_norm (x : Vec n) : ‖x‖ ≤ ∑ i, ‖coord i x‖ := by
  calc
    ‖x‖ = ‖∑ i, coord i x • bv i‖ := by rw [basisV_expand]
    _ ≤ ∑ i, ‖coord i x • bv i‖ := norm_sum_le _ _
    _ = _ := by simp [norm_smul, basisV_norm]
lemma cube_small (q x : Vec n) {r : ℝ} (h : dist x q < r) : InCube q r x := by
  intro i
  exact (coord_bound i (x-q)).trans_lt (by simpa only [dist_eq_norm] using h)
lemma isOpen_cube (q : Vec n) {r : ℝ} (hr : 0 < r) : IsOpen {x | InCube q r x} := by
  have h : {x | InCube q r x} = (cv n) ⁻¹' (Metric.ball ((cv n) q) r) := by
    ext x
    exact (cubeNorm q x hr).trans (by simp [Metric.mem_ball, dist_eq_norm])
  rw [h]
  exact Metric.isOpen_ball.preimage (cv n).continuous
lemma hasSumV (f : MultiIndex n → Vec n) (v : Vec n) : HasSum f v ↔ ∀ i, HasSum (fun j => (f j).ofLp i) (v.ofLp i) := by
  have h : HasSum (fun j => cv n (f j)) (cv n v) ↔ HasSum f ((cv n).symm (cv n v)) := (cv n).hasSum
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  exact h.symm.trans Pi.hasSum
lemma norm_summableV (f : MultiIndex n → Vec n) (h : Summable f) : Summable (fun j => ‖f j‖) := by
  have hp := (hasSumV f _).mp h.hasSum
  have hh (i : Fin n) : Summable (fun j => ‖coord i (f j)‖) := (hp i).summable.abs
  exact (summable_sum (s := Finset.univ) (fun i _ => hh i)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => sum_coord_norm (f j))
lemma denseBound (f : Vec n → ℝ) (hf : Continuous f) (C : ℝ) (h : ∀ q : RationalPoint n, f (realPoint q) ≤ C) : ∀ x, f x ≤ C := by
  intro x
  have he : IsClosed {x | f x ≤ C} := isClosed_le hf continuous_const
  exact he.closure_subset_iff.mpr (Set.range_subset_iff.mpr h) (denseRP x)

def deg (j : MultiIndex n) := ∑ i, j i
noncomputable def fac (j : MultiIndex n) : ℝ := ∏ i, (j i).factorial
lemma fac_pos (j : MultiIndex n) : 0 < fac j := Finset.prod_pos (fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
lemma fac_add (j : MultiIndex n) (i : Fin n) : fac (j + Pi.single i 1) = (j i + 1 : ℝ) * fac j := by
  unfold fac
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ (fun k : Fin n => ((j k).factorial : ℝ)) (Finset.mem_univ i)]
  have hh : (∏ k ∈ Finset.univ.erase i, ((((j + Pi.single i 1 : MultiIndex n) k).factorial) : ℝ)) = ∏ k ∈ Finset.univ.erase i, ((j k).factorial : ℝ) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk), add_zero]
  rw [hh]
  simp [Pi.add_apply, Nat.factorial_succ, mul_assoc]

def wt (w : Fin m → Fin n) : MultiIndex n := fun i => Fintype.card {t // w t = i}
lemma deg_wt (w : Fin m → Fin n) : deg (wt w) = m := by
  simpa [deg, wt, Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv w)
lemma wt_snoc (w : Fin m → Fin n) (i : Fin n) : wt (Fin.snoc w i) = wt w + Pi.single i 1 := by
  classical
  funext k
  simp only [wt, Pi.add_apply, Pi.single_apply, Fintype.card_subtype]
  have he {a : ℕ} (f : Fin a → Fin n) : (∑ t, if f t = k then 1 else 0) = (Finset.univ.filter (fun t => f t = k)).card := by simp
  rw [← he, ← he, Fin.sum_univ_castSucc]
  simp [eq_comm, Nat.add_comm]
lemma wt_perm (w : Fin m → Fin n) (s : Equiv.Perm (Fin m)) : wt (w ∘ s) = wt w := by
  funext i
  exact Fintype.card_congr (Equiv.subtypeEquiv s (fun _ => Iff.rfl))
lemma prod_wt (w : Fin m → Fin n) (x : Fin n → ℝ) :
    (∏ t, x (w t)) = ∏ i, x i ^ wt w i := by
  simpa [wt] using (Fintype.prod_fiberwise' w x).symm
abbrev Level (n m : ℕ) := {j : MultiIndex n // deg j = m}
noncomputable instance : Fintype (Level n m) := by
  classical
  let emb : Level n m → Fin n → Fin (m+1) := fun j i => ⟨j.val i, by
    have h : j.val i ≤ deg j.val := Finset.single_le_sum (f := j.val) (fun k _ => Nat.zero_le (j.val k)) (Finset.mem_univ i)
    rw [j.property] at h
    omega⟩
  exact Fintype.ofInjective emb (fun a b h => Subtype.ext (funext (fun i => congrArg Fin.val (congrFun h i))))
noncomputable def patternEquiv (j : Level n m) : Fin m ≃ (Σ i, Fin (j.val i)) :=
  (Fintype.equivOfCardEq (by simpa [Fintype.card_sigma, deg] using j.property) : (Σ i, Fin (j.val i)) ≃ Fin m).symm
noncomputable def pat (j : Level n m) : Fin m → Fin n := fun t => (patternEquiv j t).1
lemma wt_pat (j : Level n m) : wt (pat j) = j.val := by
  funext i
  let e : {t : Σ k, Fin (j.val k) // t.1 = i} ≃ Fin (j.val i) :=
    { toFun := fun t => t.property ▸ t.val.2
      invFun := fun a => ⟨⟨i, a⟩, rfl⟩
      left_inv := by rintro ⟨⟨k, a⟩, h⟩; cases h; rfl
      right_inv := fun _ => rfl }
  let eqv : {t // pat j t = i} ≃ Fin (j.val i) :=
    (Equiv.subtypeEquiv (patternEquiv j) (fun _ => Iff.rfl)).trans e
  simpa [wt] using Fintype.card_congr eqv
lemma permFiber (v w : Fin m → Fin n) (h : wt v = wt w) :
    (Fintype.card {s : Equiv.Perm (Fin m) // v ∘ s = w} : ℝ) = fac (wt w) := by
  classical
  let e : {s : Equiv.Perm (Fin m) // v ∘ s = w} ≃ (∀ i : Fin n, {t // w t = i} ≃ {t // v t = i}) :=
    { toFun := fun s i => Equiv.subtypeEquiv s.val (fun t => by change w t = i ↔ v (s.val t) = i; rw [← congrFun s.property t]; rfl)
      invFun := fun g => ⟨Equiv.ofFiberEquiv g, funext (fun t => Equiv.ofFiberEquiv_map g t)⟩
      left_inv := fun s => by apply Subtype.ext; ext t; rfl
      right_inv := fun g => by funext i; ext t; obtain ⟨t, ht⟩ := t; subst i; rfl }
  rw [Fintype.card_congr e, Fintype.card_pi, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  have ei : {t // w t = i} ≃ {t // v t = i} := Fintype.equivOfCardEq (congrFun h.symm i)
  let ep : ({t // w t = i} ≃ {t // v t = i}) ≃ Equiv.Perm {t // w t = i} :=
    { toFun := fun s => s.trans ei.symm
      invFun := fun s => s.trans ei
      left_inv := fun s => by ext t; simp
      right_inv := fun s => by ext t; simp }
  rw [Fintype.card_congr ep, Fintype.card_perm]
  rfl

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
noncomputable def mono (l : Fin n → E →L[ℝ] ℝ) (w : Fin m → Fin n) (b : F) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight b).compContinuousMultilinearMap
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin m) ℝ).compContinuousLinearMap (fun t => l (w t)))
@[simp] lemma mono_apply (l : Fin n → E →L[ℝ] ℝ) (w : Fin m → Fin n) (b : F) (v : Fin m → E) :
    mono l w b v = (∏ t, l (w t) (v t)) • b := by simp [mono]
lemma norm_mono (l : Fin n → E →L[ℝ] ℝ) (hl : ∀ i x, ‖l i x‖ ≤ ‖x‖) (w : Fin m → Fin n) (b : F) :
    ‖mono l w b‖ ≤ ‖b‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro v
  rw [mono_apply, norm_smul, norm_prod, mul_comm ‖b‖]
  exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun t _ => hl _ _)) (norm_nonneg _)
noncomputable def canon (l : Fin n → E →L[ℝ] ℝ) (b : MultiIndex n → F) : FormalMultilinearSeries ℝ E F := fun m => ∑ j : Level n m, mono l (pat j) (b j.val)
noncomputable def mt (b : MultiIndex n → F) (y : Fin n → ℝ) (j : MultiIndex n) : F := (∏ i, y i ^ j i) • b j
lemma groupSum (b : MultiIndex n → F) (z : F) (h : HasSum b z) :
    HasSum (fun m => ∑ j : Level n m, b j.val) z := by
  have h' := ((Equiv.sigmaFiberEquiv (@deg n)).hasSum_iff).2 h
  exact h'.sigma (fun m => hasSum_fintype _)
lemma radius_canon (l : Fin n → E →L[ℝ] ℝ) (hl : ∀ i x, ‖l i x‖ ≤ ‖x‖)
    (b : MultiIndex n → F) (r : ℝ≥0)
    (h : ∀ s : ℝ≥0, s < r → Summable (fun j : MultiIndex n => ‖b j‖ * (s : ℝ)^deg j)) :
    (r : ℝ≥0∞) ≤ (canon l b).radius := by
  apply le_of_forall_lt
  intro t ht
  obtain ⟨u, htu, hu⟩ := exists_between ht
  refine htu.trans_le ?_
  have hu' : u.toNNReal < r := by exact_mod_cast (show (u.toNNReal : ℝ≥0∞) < r from (ENNReal.coe_toNNReal (ne_top_of_lt hu)).symm ▸ hu)
  rw [← ENNReal.coe_toNNReal (ne_top_of_lt hu)]
  apply (canon l b).le_radius_of_summable
  apply (groupSum _ _ (h _ hu').hasSum).summable.of_nonneg_of_le (fun m => by positivity)
  intro m
  calc
    _ ≤ (∑ j : Level n m, ‖b j.val‖) * (u.toNNReal : ℝ)^m :=
      mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => norm_mono l hl _ _))) (by positivity)
    _ = _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => by rw [j.property])
lemma toSeries (l : Fin n → E →L[ℝ] ℝ) (hl : ∀ i x, ‖l i x‖ ≤ ‖x‖)
    (b : MultiIndex n → F) (f : E → F) (q : E) (r : ℝ≥0) (hr : 0 < r)
    (h : ∀ s : ℝ≥0, s < r → Summable (fun j : MultiIndex n => ‖b j‖ * (s : ℝ)^deg j))
    (hs : ∀ y : E, ‖y‖ < r → HasSum (mt b (fun i => l i y)) (f (q + y))) :
    HasFPowerSeriesOnBall f (canon l b) q r := by
  refine ⟨radius_canon l hl b r h, by exact_mod_cast hr, ?_⟩
  intro y hy
  rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right] at hy
  convert groupSum _ _ (hs y hy) using 1
  funext m
  simp only [canon, sum_apply, mt, mono_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (∏ t, l (pat j t) y) = _ from (prod_wt (pat j) (fun i => l i y)).trans (by rw [wt_pat j])]
lemma canonJet [CompleteSpace F] (l : Fin n → E →L[ℝ] ℝ) (e : Fin n → E)
    (he : ∀ i j, l i (e j) = if j = i then 1 else 0)
    {b : MultiIndex n → F} {f : E → F} {q : E} {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f (canon l b) q r) (w : Fin m → Fin n) :
    iteratedFDeriv ℝ m f q (e ∘ w) = fac (wt w) • b (wt w) := by
  classical
  rw [h.iteratedFDeriv_eq_sum_of_completeSpace]
  simp only [canon, sum_apply, mono_apply, Function.comp_apply, he]
  rw [Finset.sum_comm]
  let j0 : Level n m := ⟨wt w, deg_wt w⟩
  have hterm (j : Level n m) (s : Equiv.Perm (Fin m)) :
      (∏ t, if w (s t) = pat j t then (1 : ℝ) else 0) • b j.val =
      if w ∘ s = pat j then b j.val else 0 := by
    by_cases hh : w ∘ s = pat j
    · simp [hh, show ∀ t, w (s t) = pat j t from congrFun hh]
    · obtain ⟨t, ht⟩ : ∃ t, w (s t) ≠ pat j t := by simpa [funext_iff, Function.comp_def] using hh
      rw [if_neg hh, Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht), zero_smul]
  simp only [hterm]
  rw [Finset.sum_eq_single j0]
  · rw [← Finset.sum_filter]
    simp only [Finset.sum_const, ← Fintype.card_subtype]
    rw [← Nat.cast_smul_eq_nsmul ℝ, permFiber w (pat j0) (by rw [wt_pat]), wt_pat]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro s _
    apply if_neg
    intro hh
    apply hj
    apply Subtype.ext
    exact (wt_pat j).symm.trans ((congrArg wt hh).symm.trans (wt_perm w s))
  · simp
lemma multilinear_expand (l : Fin n → E →L[ℝ] ℝ) (e : Fin n → E)
    (he : ∀ x : E, ∑ i, l i x • e i = x)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F) (v : Fin m → E) :
    f v = ∑ w : Fin m → Fin n, (∏ t, l (w t) (v t)) • f (e ∘ w) := by
  classical
  have h := f.map_sum_finset (fun (t : Fin m) i => l i (v t) • e i) (fun _ => Finset.univ)
  simpa [he, ContinuousMultilinearMap.map_smul_univ, Function.comp_def] using h
noncomputable def coef (e : Fin n → E) (p : FormalMultilinearSeries ℝ E F) (j : MultiIndex n) :=
    ∑ w : {w : Fin (deg j) → Fin n // wt w = j}, p (deg j) (e ∘ w.val)
lemma coef_level (e : Fin n → E) (p : FormalMultilinearSeries ℝ E F) (j : Level n m) :
    coef e p j.val = ∑ w : {w : Fin m → Fin n // wt w = j.val}, p m (e ∘ w.val) := by
  rcases j with ⟨j, rfl⟩
  rfl
lemma coef_expand (l : Fin n → E →L[ℝ] ℝ) (e : Fin n → E)
    (he : ∀ x : E, ∑ i, l i x • e i = x)
    (p : FormalMultilinearSeries ℝ E F) (x : E) (m : ℕ) :
    p m (fun _ => x) = ∑ j : Level n m, mt (coef e p) (fun i => l i x) j.val := by
  classical
  rw [multilinear_expand l e he]
  let wgt (w : Fin m → Fin n) : Level n m := ⟨wt w, deg_wt w⟩
  rw [← Fintype.sum_fiberwise wgt]
  apply Finset.sum_congr rfl
  intro j _
  rw [mt, coef_level, Finset.smul_sum]
  let ee : {w : Fin m → Fin n // wgt w = j} ≃ {w : Fin m → Fin n // wt w = j.val} :=
    Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff)
  apply Fintype.sum_equiv ee
  intro w
  have hw : wt w.val = j.val := (ee w).property
  have heq : (∏ t, l (w.val t) x) = ∏ i, l i x ^ j.val i := (prod_wt w.val (fun i => l i x)).trans (by rw [hw])
  exact congrArg (fun a => a • p m (e ∘ w.val)) heq
lemma coef_fiber_bound (e : Fin n → E) (p : FormalMultilinearSeries ℝ E F) (j : Level n m) :
    ‖coef e p j.val‖ ≤ ∑ w : {w : Fin m → Fin n // (⟨wt w, deg_wt w⟩ : Level n m) = j}, ‖p m (e ∘ w.val)‖ := by
  classical
  rw [coef_level]
  let ee : {w : Fin m → Fin n // (⟨wt w, deg_wt w⟩ : Level n m) = j} ≃ {w : Fin m → Fin n // wt w = j.val} :=
    Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff)
  have h := Fintype.sum_equiv ee (fun w => ‖p m (e ∘ w.val)‖) (fun w => ‖p m (e ∘ w.val)‖) (fun _ => rfl)
  rw [h]
  exact norm_sum_le _ _
lemma coef_norm_sum (e : Fin n → E) (he : ∀ i, ‖e i‖ = 1) (p : FormalMultilinearSeries ℝ E F) (m : ℕ) :
    ∑ j : Level n m, ‖coef e p j.val‖ ≤ ‖p m‖ * (n : ℝ)^m := by
  classical
  let wgt (w : Fin m → Fin n) : Level n m := ⟨wt w, deg_wt w⟩
  have hb (w : Fin m → Fin n) : ‖p m (e ∘ w)‖ ≤ ‖p m‖ := by
    simpa [Function.comp_def, he] using (p m).le_opNorm (e ∘ w)
  have h1 : (∑ j : Level n m, ‖coef e p j.val‖) ≤ ∑ j : Level n m, ∑ w : {w : Fin m → Fin n // wgt w = j}, ‖p m (e ∘ w.val)‖ :=
    Finset.sum_le_sum (fun j _ => coef_fiber_bound e p j)
  have h2 := Fintype.sum_fiberwise wgt (fun w => ‖p m (e ∘ w)‖)
  have h3 : (∑ w : Fin m → Fin n, ‖p m (e ∘ w)‖) ≤ ∑ _w : Fin m → Fin n, ‖p m‖ := Finset.sum_le_sum (fun w _ => hb w)
  have h4 : (∑ _w : Fin m → Fin n, ‖p m‖) = ‖p m‖ * (n : ℝ)^m := by
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, mul_comm]
  exact h1.trans (h2.le.trans (h3.trans h4.le))
lemma coef_summable (e : Fin n → E) (he : ∀ i, ‖e i‖ = 1) (p : FormalMultilinearSeries ℝ E F) (s : ℝ≥0)
    (hs : (↑((n : ℝ≥0)*s) : ℝ≥0∞) < p.radius) :
    Summable (fun j : MultiIndex n => ‖coef e p j‖ * (s : ℝ)^deg j) := by
  let ee := Equiv.sigmaFiberEquiv (@deg n)
  apply ee.summable_iff.mp
  let g (a : Σ k, Level n k) := ‖coef e p a.2.val‖ * (s : ℝ)^deg a.2.val
  change Summable g
  apply (summable_sigma_of_nonneg (fun (a : Σ k, Level n k) => show 0 ≤ g a by dsimp [g]; positivity)).2
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  refine (p.summable_norm_mul_pow hs).of_nonneg_of_le (fun k => ?_) (fun k => ?_)
  · change 0 ≤ ∑' j : Level n k, ‖coef e p j.val‖ * (s : ℝ)^deg j.val
    exact tsum_nonneg (fun _ => by positivity)
  · change (∑' j : Level n k, ‖coef e p j.val‖ * (s : ℝ)^deg j.val) ≤ ‖p k‖ * ((n : ℝ) * s)^k
    rw [tsum_fintype, mul_pow, ← mul_assoc]
    have h : (∑ j : Level n k, ‖coef e p j.val‖ * (s : ℝ)^deg j.val) =
        (∑ j : Level n k, ‖coef e p j.val‖) * (s : ℝ)^k := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => by rw [j.property])
    rw [h]
    exact mul_le_mul_of_nonneg_right (coef_norm_sum e he p k) (by positivity)
lemma coef_hasSum [CompleteSpace F] (l : Fin n → E →L[ℝ] ℝ) (e : Fin n → E)
    (he : ∀ x : E, ∑ i, l i x • e i = x) (he' : ∀ i, ‖e i‖ = 1)
    {p : FormalMultilinearSeries ℝ E F} {f : E → F} {q : E} {R : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall f p q R) {y : E} {s : ℝ≥0}
    (hy : y ∈ Metric.eball 0 R) (hs : (↑((n : ℝ≥0)*s) : ℝ≥0∞) < p.radius)
    (hy' : ∀ i, ‖l i y‖ ≤ (s : ℝ)) : HasSum (mt (coef e p) (fun i => l i y)) (f (q+y)) := by
  have habs : Summable (fun j => ‖mt (coef e p) (fun i => l i y) j‖) := by
    apply (coef_summable e he' p s hs).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro j
    rw [mt, norm_smul, norm_prod, mul_comm ‖coef e p j‖]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [norm_pow, deg, ← Finset.prod_pow_eq_pow_sum] using (Finset.prod_le_prod (fun i _ => pow_nonneg (norm_nonneg _) (j i)) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hy' i) (j i)))
  let ee := Equiv.sigmaFiberEquiv (@deg n)
  apply ee.hasSum_iff.mp
  apply (hp.hasSum hy).sigma_of_hasSum _ (ee.summable_iff.mpr habs.of_norm)
  intro k
  rw [coef_expand l e he p y k]
  exact hasSum_fintype _
end

noncomputable def coeffV (c : Coefficients n) (j : MultiIndex n) : Vec n := WithLp.toLp 2 (fun i => c i j)
noncomputable def arr (b : MultiIndex n → Vec n) : Coefficients n := fun i j => (b j).ofLp i
lemma mt_coord (c : Coefficients n) (q x : Vec n) (j : MultiIndex n) (i : Fin n) :
    (mt (coeffV c) (cv n (x-q)) j).ofLp i = seriesTerm c q x i j := by
  change (∏ k, (x.ofLp k - q.ofLp k) ^ j k) * c i j = _
  rw [seriesTerm, mul_comm]
def HasMon (f : Vec n → Vec n) (q : Vec n) (r : ℝ) (b : MultiIndex n → Vec n) : Prop :=
  ∀ x, InCube q r x → HasSum (mt b (cv n (x-q))) (f x)
lemma abs_mon {f : Vec n → Vec n} {q : Vec n} {r : ℝ} {b : MultiIndex n → Vec n}
    (h : HasMon f q r b) {s : ℝ≥0} (hs : (s : ℝ) < r) : Summable (fun j => ‖b j‖ * (s : ℝ)^deg j) := by
  let x := q + (cv n).symm (fun _ => (s : ℝ))
  have hx : cv n (x-q) = fun _ => (s : ℝ) := by simp [x]
  have hx' : InCube q r x := by
    intro i
    change |cv n (x-q) i| < r
    rw [hx]
    change |(s : ℝ)| < r
    have he : |(s : ℝ)| = (s : ℝ) := abs_of_nonneg (show (0 : ℝ) ≤ (s : ℝ) from s.property)
    exact he.le.trans_lt hs
  have hh := norm_summableV _ (h x hx').summable
  rw [hx] at hh
  convert hh using 1
  funext j
  simp [mt, norm_smul, ← Finset.prod_pow_eq_pow_sum, deg, mul_comm]
lemma monV {f : Vec n → Vec n} {q : Vec n} {r : ℝ≥0} (hr : 0 < r) {b : MultiIndex n → Vec n}
    (h : HasMon f q r b) : HasFPowerSeriesOnBall f (canon coord b) q r := by
  apply toSeries coord coord_bound b f q r hr (fun s hs => abs_mon h hs)
  intro y hy
  have hh := h (q+y) (cube_small _ _ (by simpa [dist_eq_norm] using hy))
  rw [show cv n (q + y - q) = (fun i => coord i y) by rw [add_sub_cancel_left]; rfl] at hh
  exact hh
lemma monJet {f : Vec n → Vec n} {q : Vec n} {r : ℝ} (hr : 0 < r) {b : MultiIndex n → Vec n}
    (h : HasMon f q r b) (w : Fin m → Fin n) :
    iteratedFDeriv ℝ m f q (bv ∘ w) = fac (wt w) • b (wt w) :=
  canonJet coord bv coord_basis (monV (r := ⟨r, hr.le⟩) hr h) w
lemma monAnalytic {f : Vec n → Vec n} {q x : Vec n} {r : ℝ} (hr : 0 < r) {b : MultiIndex n → Vec n}
    (h : HasMon f q r b) (hx : InCube q r x) : AnalyticAt ℝ f x := by
  let g : P n → Vec n := fun y => f ((cv n).symm y)
  let l : Fin n → P n →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  let ρ : ℝ≥0 := ⟨r, hr.le⟩
  have hv : HasFPowerSeriesOnBall g (canon l b) (cv n q) (ρ : ℝ≥0∞) := by
    apply toSeries l (fun i y => norm_le_pi_norm y i) b g (cv n q) ρ hr (fun s hs => abs_mon h hs)
    intro y hy
    let z := (cv n).symm (cv n q + y)
    have hz : cv n (z-q) = y := by simp [z]
    have hz' : InCube q r z := (cubeNorm _ _ hr).2 (by rw [← map_sub, hz]; exact hy)
    rw [show g (cv n q + y) = f z from rfl, show (fun i => l i y) = cv n (z-q) from hz.symm]
    exact h z hz'
  have hx' : cv n x ∈ Metric.eball (cv n q) (ρ : ℝ≥0∞) := by
    rw [Metric.eball_coe, Metric.mem_ball, dist_eq_norm]
    exact (cubeNorm _ _ hr).1 hx
  exact (hv.analyticAt_of_mem hx').comp ((cv n).toContinuousLinearMap.analyticAt x)
lemma mon_unique {f : Vec n → Vec n} {q : Vec n} {r s : ℝ} {b d : MultiIndex n → Vec n}
    (hr : 0 < r) (hs : 0 < s) (hb : HasMon f q r b) (hd : HasMon f q s d) : b = d := by
  funext j
  let w := pat (⟨j, rfl⟩ : Level n (deg j))
  have hh := (monJet hr hb w).symm.trans (monJet hs hd w)
  rw [show wt w = j from wt_pat _] at hh
  have he := congrArg (fun z : Vec n => (fac j)⁻¹ • z) hh
  simpa only [smul_smul, inv_mul_cancel₀ (fac_pos j).ne', one_smul] using he

noncomputable def divergence (f : Vec n → Vec n) (x : Vec n) : ℝ := ∑ i : Fin n, coord i (fderiv ℝ f x (bv i))
lemma divJet (f : Vec n → Vec n) (hf : ContDiff ℝ ⊤ f) (x : Vec n) (v : Fin m → Vec n) :
    iteratedFDeriv ℝ m (divergence f) x v = ∑ i : Fin n, coord i (iteratedFDeriv ℝ (m+1) f x (Fin.snoc v (bv i))) := by
  have hd := hf.fderiv_right (m := ⊤) le_rfl
  have ht (i : Fin n) : ContDiff ℝ ⊤ (fun y => fderiv ℝ f y (bv i)) := hd.clm_apply contDiff_const
  unfold divergence
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => ((ht i).continuousLinearMap_comp (coord i)).contDiffAt.of_le (by simp))]
  rw [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (fun y => coord i (fderiv ℝ f y (bv i))) = (coord i) ∘ (fun y => fderiv ℝ f y (bv i)) from rfl]
  rw [(coord i).iteratedFDeriv_comp_left (ht i).contDiffAt (show (m : WithTop ℕ∞) ≤ ⊤ from le_top)]
  change coord i (iteratedFDeriv ℝ m (fun y => fderiv ℝ f y (bv i)) x v) = _
  rw [iteratedFDeriv_clm_apply_const_apply hd (show (m : WithTop ℕ∞) ≤ ⊤ from le_top), iteratedFDeriv_succ_apply_right]
  simp
lemma divCoeff {f : Vec n → Vec n} (hf : ContDiff ℝ ⊤ f) {q : Vec n} {r : ℝ} {b : MultiIndex n → Vec n}
    (hr : 0 < r) (h : HasMon f q r b) (j : MultiIndex n) :
    iteratedFDeriv ℝ (deg j) (divergence f) q (bv ∘ pat (⟨j, rfl⟩ : Level n (deg j))) =
    fac j * ∑ i : Fin n, ((j i : ℝ) + 1) * arr b i (j + Pi.single i 1) := by
  let w := pat (⟨j, rfl⟩ : Level n (deg j))
  have hw : wt w = j := wt_pat _
  change iteratedFDeriv ℝ (deg j) (divergence f) q (bv ∘ w) = _
  rw [divJet f hf, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : Fin.snoc (bv ∘ w) (bv i) = bv ∘ Fin.snoc w i := by
    funext t
    refine Fin.lastCases ?_ (fun k => ?_) t <;> simp [Function.comp_def]
  rw [he, monJet hr h, wt_snoc, hw, fac_add, map_smul]
  change ((j i + 1 : ℝ) * fac j) * arr b i (j + Pi.single i 1) = _
  rw [mul_comm (j i + 1 : ℝ), mul_assoc]
lemma divContinuous {f : Vec n → Vec n} (hf : ContDiff ℝ ⊤ f) : Continuous (divergence f) := by
  have hd := hf.fderiv_right (m := ⊤) le_rfl
  apply continuous_finsetSum
  intro i _
  exact ((hd.clm_apply contDiff_const).continuousLinearMap_comp (coord i)).continuous
lemma smoothOfAnalytic {f : Vec n → Vec n} (hf : AnalyticOnNhd ℝ f Set.univ) : ContDiff ℝ ⊤ f :=
  contDiff_iff_contDiffAt.mpr (fun x => (hf x (Set.mem_univ _)).contDiffAt)
lemma weightedVec (b : MultiIndex n → Vec n) (j : MultiIndex n) :
    (WithLp.toLp 2 (fun i => (∏ k : Fin n, (Nat.factorial (j k) : ℝ)) * arr b i j) : Vec n) = fac j • b j := rfl

lemma uniformExpansion (f : Vec n → Vec n) (hf : AnalyticOnNhd ℝ f Set.univ) :
    ∀ x : Vec n, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ y : Vec n, dist y x < δ → ∃ b, HasMon f y δ b := by
  intro x
  obtain ⟨p, R, hp⟩ := hf x (Set.mem_univ x)
  obtain ⟨R', hR', hR⟩ := exists_between hp.r_pos
  let S : ℝ≥0 := R'.toNNReal
  have hS : (S : ℝ≥0∞) = R' := ENNReal.coe_toNNReal (ne_top_of_lt hR)
  have hSp : 0 < S := by exact_mod_cast (show (0 : ℝ≥0∞) < (S : ℝ≥0∞) by rw [hS]; exact hR')
  have hs' : 0 < (S : ℝ) := hSp
  have hp' := hp.mono (r' := (S : ℝ≥0∞)) (by rw [hS]; exact hR') (by rw [hS]; exact hR.le)
  let δ : ℝ := min 1 ((S : ℝ) / ((n : ℝ)+2))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδS : ((n : ℝ)+2)*δ ≤ S := by
    have h : δ * ((n : ℝ)+2) ≤ S := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    simpa [mul_comm] using h
  refine ⟨δ, hδ, min_le_left _ _, ?_⟩
  intro y hy
  rw [dist_eq_norm] at hy
  have hyS : ‖y-x‖ < (S : ℝ) := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ.le]
  have hyS' : ‖y-x‖₊ < S := hyS
  have hq := hp'.changeOrigin (y := y-x) (by exact_mod_cast hyS')
  rw [add_sub_cancel] at hq
  let p' := p.changeOrigin (y-x)
  let T := S - ‖y-x‖₊
  have hT : (T : ℝ) = (S : ℝ) - ‖y-x‖ := NNReal.coe_sub hyS'.le
  have ht : ((n : ℝ) * δ) < (T : ℝ) := by rw [hT]; nlinarith
  have hq' : HasFPowerSeriesOnBall f p' y (T : ℝ≥0∞) := by
    rw [ENNReal.coe_sub]
    exact hq
  refine ⟨coef bv p', fun z hz => ?_⟩
  have hm (i : Fin n) : ‖coord i (z-y)‖ ≤ δ := (hz i).le
  have hzT : ‖z-y‖ < (T : ℝ) := by
    apply lt_of_le_of_lt _ ht
    refine (sum_coord_norm _).trans ?_
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hm i)
  let s : ℝ≥0 := ⟨δ, hδ.le⟩
  have hsT : (↑((n : ℝ≥0) * s) : ℝ≥0∞) < (T : ℝ≥0∞) := by
    rw [ENNReal.coe_lt_coe]
    exact ht
  have hz' : z - y ∈ Metric.eball 0 (T : ℝ≥0∞) := by rwa [Metric.eball_coe, Metric.mem_ball, dist_zero_right]
  have hs := coef_hasSum coord bv basisV_expand basisV_norm hq' hz' (hsT.trans_le hq'.r_le) hm
  rw [add_sub_cancel] at hs
  exact hs

lemma coverCharts (f : Vec n → Vec n)
    (hu : ∀ x : Vec n, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ y : Vec n, dist y x < δ → ∃ b, HasMon f y δ b) :
    ∃ (r : RationalPoint n → ℝ) (b : RationalPoint n → MultiIndex n → Vec n),
      (∀ q, 0 < r q) ∧ (∀ x, ∃ q, InCube (realPoint q) (r q) x) ∧
      (∀ q, HasMon f (realPoint q) (r q) (b q)) := by
  let T (q : RationalPoint n) : Set ℝ := {r | 0 < r ∧ r ≤ 1 ∧ ∃ b, HasMon f (realPoint q) r b}
  have hB (q : RationalPoint n) : BddAbove (T q) := ⟨1, fun _ h => h.2.1⟩
  have hT (q : RationalPoint n) : (T q).Nonempty := by
    obtain ⟨δ, hδ, hδ', hb⟩ := hu (realPoint q)
    exact ⟨δ, hδ, hδ', hb _ (by simpa)⟩
  let r (q : RationalPoint n) := sSup (T q) / 2
  have hr (q : RationalPoint n) : 0 < r q := by
    obtain ⟨δ, hδ⟩ := hT q
    exact half_pos (hδ.1.trans_le (le_csSup (hB q) hδ))
  have hb (q : RationalPoint n) : ∃ b, HasMon f (realPoint q) (r q) b := by
    have hp := hr q
    change 0 < sSup (T q) / 2 at hp
    have h : r q < sSup (T q) := by change sSup (T q) / 2 < _; linarith
    obtain ⟨s, hs, hs'⟩ := exists_lt_of_lt_csSup (hT q) h
    obtain ⟨_, _, b, hb⟩ := hs
    exact ⟨b, fun x hx => hb x (fun i => (hx i).trans hs')⟩
  choose b hb using hb
  refine ⟨r, b, hr, ?_, hb⟩
  intro x
  obtain ⟨δ, hδ, hδ', hh⟩ := hu x
  obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp denseRP x (δ/2) (half_pos hδ)
  have hq' : dist (realPoint q) x < δ := by rw [dist_comm]; linarith
  have ht : δ ∈ T q := ⟨hδ,hδ',hh _ hq'⟩
  have hl : δ / 2 ≤ r q := div_le_div_of_nonneg_right (le_csSup (hB q) ht) (by norm_num)
  exact ⟨q, cube_small _ _ (hq.trans_le hl)⟩

lemma glueCharts (c : Coefficients n) (hc : CoefficientCriterion c) :
    ∃ (a : RationalPoint n → Coefficients n) (r : RationalPoint n → ℝ) (f : Vec n → Vec n),
    a 0 = c ∧ (∀ q, 0 < r q) ∧ AnalyticOnNhd ℝ f Set.univ ∧
    (∀ q, HasMon f (realPoint q) (r q) (coeffV (a q))) ∧
    (∀ (q : RationalPoint n) (j : MultiIndex n), (∑ i, ((j i : ℝ) + 1) * a q i (j + Pi.single i 1)) = 0) ∧
    (∀ (j : MultiIndex n) (K : ℕ), ∃ C : ℝ, ∀ (q : RationalPoint n), (1 + ‖realPoint q‖) ^ K * ‖fac j • coeffV (a q) j‖ ≤ C) := by
  classical
  rcases hc with ⟨a, r, h0, hr, hcov, hs, hglue, hd, hb⟩
  let g (q : RationalPoint n) (x : Vec n) : Vec n := WithLp.toLp 2 (fun i => ∑' j, seriesTerm (a q) (realPoint q) x i j)
  have hmon (q : RationalPoint n) : HasMon (g q) (realPoint q) (r q) (coeffV (a q)) := by
    intro x hx
    apply (hasSumV _ _).2
    intro i
    simpa only [mt_coord] using (hs q x hx i).hasSum
  have ha (q : RationalPoint n) (x : Vec n) (hx : InCube (realPoint q) (r q) x) : AnalyticAt ℝ (g q) x := monAnalytic (hr q) (hmon q) hx
  have he (p q : RationalPoint n) (x : Vec n) (hp : InCube (realPoint p) (r p) x) (hq : InCube (realPoint q) (r q) x) : g p x = g q x := by
    by_contra hne
    have hh := ((ha p x hp).continuousAt.sub (ha q x hq).continuousAt).eventually_ne (sub_ne_zero.mpr hne)
    have hh' : ∀ᶠ y in nhds x, InCube (realPoint p) (r p) y ∧ InCube (realPoint q) (r q) y ∧ g p y - g q y ≠ 0 := by
      filter_upwards [(isOpen_cube _ (hr p)).mem_nhds hp, (isOpen_cube _ (hr q)).mem_nhds hq, hh] with y hyp hyq hyn
      exact ⟨hyp, hyq, hyn⟩
    obtain ⟨z, hzp, hzq, hzn⟩ := denseRP.mem_nhds (s := {y | InCube (realPoint p) (r p) y ∧ InCube (realPoint q) (r q) y ∧ g p y - g q y ≠ 0}) hh'
    apply hzn
    apply sub_eq_zero.mpr
    apply (cv n).injective
    funext i
    exact hglue p q z hzp hzq i
  let f (x : Vec n) := g (Classical.choose (hcov x)) x
  have hf (q : RationalPoint n) (x : Vec n) (hx : InCube (realPoint q) (r q) x) : g q x = f x :=
    he q _ x hx (Classical.choose_spec (hcov x))
  refine ⟨a, r, f, h0, hr, ?_, ?_, hd, ?_⟩
  · intro x _
    obtain ⟨q, hq⟩ := hcov x
    apply (ha q x hq).congr
    filter_upwards [(isOpen_cube _ (hr q)).mem_nhds hq] with y hy
    exact hf q y hy
  · intro q x hx
    rw [← hf q x hx]
    exact hmon q x hx
  · intro j K
    exact hb j K

lemma schwartz_weighted (u : SchwartzMap (Vec n) (Vec n)) (K m : ℕ) :
    ∃ C : ℝ, ∀ x, (1 + ‖x‖)^K * ‖iteratedFDeriv ℝ m (fun y => u y) x‖ ≤ C := by
  obtain ⟨A, hA, ha⟩ := u.decay 0 m
  obtain ⟨B, hB, hb⟩ := u.decay K m
  refine ⟨2^K * (A+B), fun x => ?_⟩
  have hn := norm_nonneg x
  by_cases hh : ‖x‖ ≤ 1
  · have ss : (1 + ‖x‖)^K ≤ (2 : ℝ)^K := pow_le_pow_left₀ (by positivity) (by linarith) K
    calc
      _ ≤ 2^K * ‖iteratedFDeriv ℝ m (fun y => u y) x‖ := mul_le_mul_of_nonneg_right ss (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left ((by simpa using ha x : ‖iteratedFDeriv ℝ m (fun y => u y) x‖ ≤ A).trans (by linarith)) (by positivity)
  · have ss : (1 + ‖x‖)^K ≤ (2 * ‖x‖)^K := pow_le_pow_left₀ (by positivity) (by linarith [lt_of_not_ge hh]) K
    calc
      _ ≤ (2 * ‖x‖)^K * ‖iteratedFDeriv ℝ m (fun y => u y) x‖ := mul_le_mul_of_nonneg_right ss (norm_nonneg _)
      _ = 2^K * (‖x‖^K * ‖iteratedFDeriv ℝ m (fun y => u y) x‖) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((hb x).trans (by linarith)) (by positivity)
lemma jet_op_bound (A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Vec n) (Vec n))
    (B : (Fin m → Fin n) → ℝ) (hB : ∀ w, 0 ≤ B w) (h : ∀ w, ‖A (bv ∘ w)‖ ≤ B w) : ‖A‖ ≤ ∑ w, B w := by
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => hB _)
  intro v
  rw [multilinear_expand coord bv basisV_expand]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w _
  rw [norm_smul, norm_prod, mul_comm (B w)]
  apply mul_le_mul _ (h w) (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => coord_bound _ _)
lemma packSchwartz (f : Vec n → Vec n) (hf : ContDiff ℝ ⊤ f)
    (h : ∀ (K m : ℕ) (w : Fin m → Fin n), ∃ C : ℝ, ∀ x, ‖x‖ ^ K * ‖iteratedFDeriv ℝ m f x (bv ∘ w)‖ ≤ C) :
    ∃ u : SchwartzMap (Vec n) (Vec n), (u : Vec n → Vec n) = f := by
  classical
  refine ⟨⟨f, hf.of_le le_top, ?_⟩, rfl⟩
  intro K m
  choose C hC using h K m
  refine ⟨∑ w, max (C w) 0, fun x => ?_⟩
  let A := ‖x‖ ^ K • iteratedFDeriv ℝ m f x
  have hh : ∀ w, ‖A (bv ∘ w)‖ ≤ max (C w) 0 := by
    intro w
    simpa [A, norm_smul, abs_of_nonneg (pow_nonneg (norm_nonneg x) K)] using (hC w x).trans (le_max_left (C w) 0)
  simpa [A, norm_smul, abs_of_nonneg (pow_nonneg (norm_nonneg x) K)] using jet_op_bound A (fun w => max (C w) 0) (fun _ => le_max_right _ _) hh

lemma rp_zero : realPoint (0 : RationalPoint n) = 0 := by
  apply (cv n).injective
  funext i
  change (((0 : RationalPoint n) i : ℚ) : ℝ) = 0
  simp
lemma forwardDir (c : Coefficients n) (hc : Realizable c) : CoefficientCriterion c := by
  obtain ⟨u, ha, hd, s, hs, hcs⟩ := hc
  obtain ⟨r, b, hr, hcov, hb⟩ := coverCharts _ (uniformExpansion _ ha)
  have h0 : HasMon (fun x => u x) 0 s (coeffV c) := by
    intro x hx
    exact (hasSumV _ _).2 (fun i => by simpa only [mt_coord] using hcs x hx i)
  have he : b 0 = coeffV c := mon_unique (hr 0) hs (rp_zero ▸ hb 0) h0
  have hd' : divergence (fun x => u x) = 0 := funext hd
  have hh (q : RationalPoint n) (x : Vec n) (hx : InCube (realPoint q) (r q) x) (i : Fin n) :
      HasSum (seriesTerm (arr (b q)) (realPoint q) x i) ((u x).ofLp i) := by
    have hh' := (hasSumV _ _).1 (hb q x hx) i
    change HasSum (fun j => (mt (coeffV (arr (b q))) (cv n (x - realPoint q)) j).ofLp i) ((u x).ofLp i) at hh'
    simpa only [mt_coord] using hh'
  refine ⟨fun q => arr (b q), r, ?_, hr, hcov, ?_, ?_, ?_, ?_⟩
  · change arr (b 0) = c
    rw [he]; rfl
  · exact fun q x hx i => (hh q x hx i).summable
  · exact fun p q z hp hq i => (hh p _ hp i).tsum_eq.trans (hh q _ hq i).tsum_eq.symm
  · intro q j
    have h := divCoeff (smoothOfAnalytic ha) (hr q) (hb q) j
    rw [hd'] at h
    simp only [iteratedFDeriv_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (fac_pos j).ne'
  · intro j K
    obtain ⟨C, hC⟩ := schwartz_weighted u K (deg j)
    refine ⟨C, fun q => ?_⟩
    let w := pat (⟨j,rfl⟩ : Level n (deg j))
    have he := monJet (hr q) (hb q) w
    rw [show wt w = j from wt_pat _] at he
    rw [weightedVec, ← he]
    have hl : ‖iteratedFDeriv ℝ (deg j) (fun x => u x) (realPoint q) (bv ∘ w)‖ ≤ ‖iteratedFDeriv ℝ (deg j) (fun x => u x) (realPoint q)‖ := by
      simpa [Function.comp_def, basisV_norm] using (iteratedFDeriv ℝ (deg j) (fun x => u x) (realPoint q)).le_opNorm (bv ∘ w)
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans (hC (realPoint q))

lemma reverseDir (c : Coefficients n) (hc : CoefficientCriterion c) : Realizable c := by
  obtain ⟨a,r,f,h0,hr,ha,hm,hd,hb⟩ := glueCharts c hc
  have hf := smoothOfAnalytic ha
  have hdf (q : RationalPoint n) : divergence f (realPoint q) = 0 := by
    have he := divCoeff hf (hr q) (hm q) (0 : MultiIndex n)
    have hh (k : ℕ) (hk : k = 0) (v : Fin k → Vec n) :
        iteratedFDeriv ℝ k (divergence f) (realPoint q) v = divergence f (realPoint q) := by
      subst k
      simp
    rw [hh _ (by simp [deg]), show (∑ i : Fin n, ((((0 : MultiIndex n) i : ℕ) : ℝ) + 1) * arr (coeffV (a q)) i (0 + Pi.single i 1)) = 0 from hd q 0, mul_zero] at he
    exact he
  have hdiv (x : Vec n) : divergence f x = 0 :=
    le_antisymm (denseBound _ (divContinuous hf) 0 (fun q => (hdf q).le) x)
      (neg_nonpos.mp (denseBound (fun y => -divergence f y) (divContinuous hf).neg 0 (fun q => by rw [hdf]; simp) x))
  obtain ⟨u, hu⟩ := packSchwartz f hf (fun K m w => by
    obtain ⟨C, hC⟩ := hb (wt w) K
    refine ⟨C, denseBound _ ?_ C (fun q => ?_)⟩
    · exact (continuous_norm.pow K).mul (((hf.continuous_iteratedFDeriv (m := m) le_top).eval_const (bv ∘ w)).norm)
    · rw [monJet (hr q) (hm q) w]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (by linarith) K) (norm_nonneg _)).trans (hC q))
  have hu' : (fun x => u x) = f := hu
  refine ⟨u, ?_, ?_, r 0, hr 0, ?_⟩
  · rw [hu']; exact ha
  · change ∀ x, divergence (fun y => u y) x = 0
    rw [hu']; exact hdiv
  · intro x hx i
    have h := hm 0
    rw [rp_zero, h0] at h
    simpa only [mt_coord, hu'] using (hasSumV _ _).1 (h x hx) i

end OMA.S_mo_368982
open OMA.S_mo_368982
theorem OMA.solution : type_of% @OMA.S_mo_368982.main := by
  intro n _ c
  exact ⟨forwardDir c, reverseDir c⟩
