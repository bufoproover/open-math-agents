import OMAStatements.S_mo_272631

open scoped BigOperators NNReal ZeroAtInfty Matrix.Norms.Operator Topology
open Filter Set Matrix OMA.S_mo_272631
namespace OMA.ZeroRange

section
variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def rowEval (v : n → ℝ) (i : n) : Matrix n n ℝ →L[ℝ] ℝ :=
  ({ toFun := fun A => A.mulVec v i
     map_add' := by intros; simp [Matrix.add_mulVec]
     map_smul' := by intros; simp [Matrix.smul_mulVec] } : Matrix n n ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

noncomputable def entry (i j : n) : Matrix n n ℝ →L[ℝ] ℝ :=
  ({ toFun := fun A => A i j
     map_add' := by intros; rfl
     map_smul' := by intros; rfl } : Matrix n n ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

lemma exp_nonneg (A : Matrix n n ℝ) (h : ∀ i j, 0 ≤ A i j) (i j : n) :
    0 ≤ NormedSpace.exp A i j := by
  have pow_nonneg (k : ℕ) : ∀ i j, 0 ≤ (A ^ k) i j := by
    induction k with
    | zero => intro a b; simp [Matrix.one_apply]; split <;> norm_num
    | succ k ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun c _ => mul_nonneg (ih a c) (h c b)
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).mapL (entry i j)
  change HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (A ^ k) i j) (NormedSpace.exp A i j) at hs
  rw [← hs.tsum_eq]
  exact tsum_nonneg fun k => mul_nonneg (by positivity) (pow_nonneg k i j)

lemma exp_ones (A : Matrix n n ℝ) (h : A.mulVec 1 = 0) : (NormedSpace.exp A).mulVec 1 = 1 := by
  funext i
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).mapL (rowEval 1 i)
  change HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • A ^ k).mulVec 1 i) ((NormedSpace.exp A).mulVec 1 i) at hs
  rw [← hs.tsum_eq, tsum_eq_single 0]
  · simp
  · intro k hk
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [Matrix.smul_mulVec, pow_succ, ← Matrix.mulVec_mulVec, h]

lemma exp_stoch (A : Matrix n n ℝ) (h : ∀ i j, i ≠ j → 0 ≤ A i j)
    (ho : A.mulVec 1 = 0) (t : ℝ) (ht : 0 ≤ t) :
    NormedSpace.exp (t • A) ∈ Matrix.rowStochastic ℝ n := by
  refine ⟨?_, exp_ones _ (by simp [Matrix.smul_mulVec, ho])⟩
  let B := t • A
  let c : ℝ := ∑ i : n, |B i i|
  have hc (i : n) : |B i i| ≤ c :=
    Finset.single_le_sum (fun j _ => abs_nonneg (B j j)) (Finset.mem_univ i)
  have hn (i j : n) : 0 ≤ (B + c • (1 : Matrix n n ℝ)) i j := by
    by_cases hij : i = j
    · subst j
      simpa [Matrix.add_apply, Matrix.smul_apply] using (show 0 ≤ B i i + c by linarith [neg_abs_le (B i i), hc i])
    · simpa [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hij, B] using mul_nonneg ht (h i j hij)
  have he : NormedSpace.exp (B + c • (1 : Matrix n n ℝ)) = Real.exp c • NormedSpace.exp B := by
    have eqs (r : ℝ) : algebraMap ℝ (Matrix n n ℝ) r = r • (1 : Matrix n n ℝ) := by simp [Algebra.smul_def]
    rw [← eqs, add_comm, Matrix.exp_add_of_commute _ _ (Algebra.commutes c B)]
    have e : NormedSpace.exp (algebraMap ℝ (Matrix n n ℝ) c) = algebraMap ℝ (Matrix n n ℝ) (NormedSpace.exp c) :=
      (NormedSpace.algebraMap_exp_comm c).symm
    rw [e, ← Algebra.smul_def, ← Real.exp_eq_exp_ℝ]
  intro i j
  have he' := exp_nonneg _ hn i j
  rw [he, Matrix.smul_apply, smul_eq_mul] at he'
  exact nonneg_of_mul_nonneg_right he' (Real.exp_pos c)

lemma stoch_bound (P : Matrix n n ℝ) (hP : P ∈ Matrix.rowStochastic ℝ n)
    (v : n → ℝ) (M : ℝ) (hv : ∀ i, ‖v i‖ ≤ M) (i : n) : ‖P.mulVec v i‖ ≤ M := by
  have h : (∀ i j, 0 ≤ P i j) ∧ P.mulVec 1 = 1 := hP
  have hs : ∑ j, P i j = 1 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun h.2 i
  calc
    ‖P.mulVec v i‖ ≤ ∑ j, ‖P i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, P i j * M := Finset.sum_le_sum fun j _ => by
      rw [norm_mul, Real.norm_of_nonneg (h.1 i j)]
      exact mul_le_mul_of_nonneg_left (hv j) (h.1 i j)
    _ = M := by rw [← Finset.sum_mul, hs, one_mul]

lemma dexp (A : Matrix n n ℝ) (v : n → ℝ) (i : n) (t : ℝ) :
    HasDerivAt (fun u : ℝ => (NormedSpace.exp (u • A)).mulVec v i)
      ((NormedSpace.exp (t • A)).mulVec (A.mulVec v) i) t := by
  have e := (rowEval v i).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const A t)
  change HasDerivAt _ (((NormedSpace.exp (t • A)) * A).mulVec v i) _ at e
  rw [← Matrix.mulVec_mulVec] at e
  exact e
end

section
variable {X : Type*} [TopologicalSpace X]

lemma norm_bound (f : C₀(X, ℝ)) {B : ℝ} (hB : 0 ≤ B) (h : ∀ x, ‖f x‖ ≤ B) : ‖f‖ ≤ B :=
  (BoundedContinuousFunction.norm_le hB).2 h

lemma eval_bound (f : C₀(X, ℝ)) (x : X) : ‖f x‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_coe_le_norm f.toBCF x

noncomputable def evalC (x : X) : C₀(X, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => f x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl } 1 (fun f => by simpa using eval_bound f x)

lemma deriv_lift (u v : ℝ → C₀(X, ℝ)) (hc : Continuous v)
    (hd : ∀ x t, 0 ≤ t → HasDerivWithinAt (fun s => u s x) (v t x) (Ici 0) t) :
    HasDerivWithinAt u (v 0) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hh⟩ := (Metric.continuousAt_iff.mp (hc.continuousAt (x := 0))) ε hε
  have he : ∀ᶠ t : ℝ in 𝓝[Ici 0] 0, |t| < δ := by
    apply nhdsWithin_le_nhds
    have e : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Metric.ball (0 : ℝ) δ := Metric.ball_mem_nhds _ hδ
    exact e.mono (fun t ht => by simpa [Metric.mem_ball, Real.dist_eq] using ht)
  filter_upwards [he, self_mem_nhdsWithin] with t ht htn
  have htn' : 0 ≤ t := htn
  apply norm_bound _ (mul_nonneg hε.le (norm_nonneg _))
  intro x
  let w : ℝ → ℝ := fun s => u s x - s * v 0 x
  have hw (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivWithinAt w (v s x - v 0 x) (Icc 0 t) s := by
    apply ((hd x s hs.1).sub ?_).mono Icc_subset_Ici_self
    simpa using ((hasDerivAt_id s).mul_const (v 0 x)).hasDerivWithinAt
  have hb (s : ℝ) (hs : s ∈ Icc 0 t) : ‖v s x - v 0 x‖ ≤ ε := by
    change ‖(v s - v 0) x‖ ≤ ε
    have e := hh (x := s) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (by rwa [abs_of_nonneg htn'] at ht))
    rw [dist_eq_norm] at e
    exact (eval_bound _ _).trans e.le
  have hm := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hw hb
    (left_mem_Icc.mpr htn') (right_mem_Icc.mpr htn')
  change ‖u t x - u 0 x - (t - 0) * v 0 x‖ ≤ _
  have r : u t x - u 0 x - (t - 0) * v 0 x = w t - w 0 := by
    dsimp [w]
    ring
  rw [r]
  exact hm

lemma continuous_uniform {Y : Type*} [TopologicalSpace Y] (u : Y → C₀(X, ℝ))
    (hc : ∀ x, Continuous fun t => u t x)
    (ht : ∀ ε > 0, ∃ E : Set X, E.Finite ∧ ∀ x ∉ E, ∀ t, ‖u t x‖ ≤ ε) : Continuous u := by
  apply continuous_iff_continuousAt.2
  intro t
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨E, hE, htail⟩ := ht (ε / 4) (by positivity)
  have hE' : ∀ᶠ s in 𝓝 t, ∀ x ∈ E, ‖u s x - u t x‖ < ε / 2 := by
    apply (eventually_all_finite hE).2
    intro x _
    exact (Metric.tendsto_nhds.mp (hc x).continuousAt (ε / 2) (by positivity)).mono
      (fun y hy => by simpa only [dist_eq_norm] using hy)
  filter_upwards [hE'] with s hs
  rw [dist_eq_norm]
  have nb : ‖u s - u t‖ ≤ ε / 2 := norm_bound _ (by positivity) (fun x => by
    change ‖u s x - u t x‖ ≤ ε / 2
    by_cases hx : x ∈ E
    · exact (hs x hx).le
    · calc
        _ ≤ ‖u s x‖ + ‖u t x‖ := norm_sub_le _ _
        _ ≤ ε / 2 := by linarith [htail x hx s, htail x hx t])
  exact lt_of_le_of_lt nb (by linarith)

lemma tails [DiscreteTopology X] (f : C₀(X, ℝ)) (ε : ℝ) (hε : 0 < ε) : {x : X | ε ≤ ‖f x‖}.Finite := by
  have h := f.zero_at_infty' (Metric.ball_mem_nhds (0 : ℝ) hε)
  obtain ⟨s, hs, hsub⟩ := mem_cocompact.mp h
  apply (hs.finite (IsDiscrete.univ.mono (subset_univ s))).subset
  intro x hx
  by_contra hx'
  have e := hsub (show x ∈ sᶜ from hx')
  have : ‖f x‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using e
  exact (not_lt_of_ge hx) this

lemma vanishes (u : X → ℝ) (h : ∀ ε > 0, {x | ε ≤ ‖u x‖}.Finite) :
    Tendsto u (cocompact X) (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  apply mem_cocompact.mpr
  refine ⟨_, (h ε hε).isCompact, fun x hx => ?_⟩
  change ¬ ε ≤ ‖u x‖ at hx
  change dist (u x) 0 < ε
  simpa only [dist_zero_right] using (not_le.mp hx)
end

section
variable {S : Type*} [Fintype S] [DecidableEq S]

def mass (η : Config S) : ℕ := ∑ x, η x

lemma move_mass (η : Config S) (x y : S) : mass (move η x y) = mass η := by
  by_cases h : x = y ∨ η x = 0
  · simp [move, h]
  have hxy : x ≠ y := fun e => h (Or.inl e)
  have hx : η x ≠ 0 := fun e => h (Or.inr e)
  have he (z : S) : move η x y z + (if z = x then 1 else 0) =
      η z + (if z = y then 1 else 0) := by
    by_cases a : z = x
    · subst z
      simp [move, hxy, hx]
      omega
    · by_cases b : z = y
      · subst z
        simp [move, h, hxy.symm]
      · simp [move, h, a, b]
  have e := Finset.sum_congr (s₁ := (Finset.univ : Finset S)) rfl (fun z _ => he z)
  simpa [mass, Finset.sum_add_distrib] using e

def shift {K : ℕ} (η : Sector S K) (x y : S) : Sector S K :=
  ⟨move η.val x y, (move_mass η.val x y).trans η.property⟩

variable (p : Matrix S S ℝ) (g : ℕ → ℝ≥0) {K : ℕ}

lemma generator_entry (η ξ : Sector S K) :
    sectorGenerator p g K η ξ = ∑ x : S, ∑ y : S,
      p x y * (g (η.val x) : ℝ) *
        ((if shift η x y = ξ then 1 else 0) - (if η = ξ then 1 else 0)) := by
  classical
  simp only [sectorGenerator, Matrix.of_apply, jumpGenerator]
  congr 1
  funext x
  congr 1
  funext y
  have h₁ : (move η.val x y = ξ.val) = (shift η x y = ξ) := by
    change ((shift η x y).val = ξ.val) = _
    exact propext Subtype.ext_iff.symm
  have h₂ : (η.val = ξ.val) = (η = ξ) := propext Subtype.ext_iff.symm
  simp only [h₁, h₂]

lemma generator_mul [Fintype (Sector S K)] (f : Config S → ℝ) (η : Sector S K) :
    (sectorGenerator p g K).mulVec (fun ξ => f ξ.val) η = jumpGenerator p g f η.val := by
  classical
  simp only [Matrix.mulVec, dotProduct, generator_entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [mul_assoc, ← Finset.mul_sum]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

lemma generator_offdiag (hp : ∀ x y, 0 ≤ p x y) (η ξ : Sector S K) (h : η ≠ ξ) :
    0 ≤ sectorGenerator p g K η ξ := by
  classical
  rw [generator_entry]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hp x y) (NNReal.coe_nonneg _)) (by simp [h]; split <;> norm_num)

lemma generator_one [Fintype (Sector S K)] : (sectorGenerator p g K).mulVec 1 = 0 := by
  funext η
  have e := generator_mul p g (fun _ => 1) η
  rw [show jumpGenerator p g (fun _ => 1) η.val = 0 by simp [jumpGenerator]] at e
  exact e

lemma finite_mass {E : Set ℕ} (hE : E.Finite) : {x : Config S | mass x ∈ E}.Finite := by
  apply (hE.biUnion (t := fun k => Set.range (Subtype.val : Sector S k → Config S)) ?_).subset
  · intro x hx
    exact mem_iUnion₂.mpr ⟨mass x, hx, ⟨⟨x, rfl⟩, rfl⟩⟩
  · intro k _
    let := sectorFintype S k
    exact Set.finite_range _

noncomputable def kernelZ (K : ℕ) (t : ℝ) : Matrix (Sector S K) (Sector S K) ℝ := by
  letI := sectorFintype S K
  letI := Classical.decEq (Sector S K)
  exact NormedSpace.exp (t • sectorGenerator p g K)

noncomputable def act (t : ℝ) (f : Config S → ℝ) (x : Config S) : ℝ := by
  letI := sectorFintype S (mass x)
  exact (kernelZ p g (mass x) t).mulVec (fun ξ => f ξ.val) ⟨x, rfl⟩

lemma act_sector (t : ℝ) (f : Config S → ℝ) (η : Sector S K) :
    letI := sectorFintype S K
    act p g t f η.val = (kernelZ p g K t).mulVec (fun ξ => f ξ.val) η := by
  obtain ⟨x, hx⟩ := η
  change mass x = K at hx
  subst K
  rfl

lemma act_zero (f : Config S → ℝ) (x : Config S) : act p g 0 f x = f x := by
  let := sectorFintype S (mass x)
  let := Classical.decEq (Sector S (mass x))
  simp [act, kernelZ]

lemma ker_stoch (hp : ∀ x y, 0 ≤ p x y) (t : ℝ) (ht : 0 ≤ t) :
    letI := sectorFintype S K
    letI := Classical.decEq (Sector S K)
    kernelZ p g K t ∈ Matrix.rowStochastic ℝ (Sector S K) := by
  let := sectorFintype S K
  let := Classical.decEq (Sector S K)
  exact exp_stoch _ (generator_offdiag p g hp) (generator_one p g) t ht

lemma act_bound (hp : ∀ x y, 0 ≤ p x y) (t : ℝ) (ht : 0 ≤ t) (f : Config S → ℝ)
    (x : Config S) (B : ℝ) (h : ∀ y, mass y = mass x → ‖f y‖ ≤ B) : ‖act p g t f x‖ ≤ B := by
  let := sectorFintype S (mass x)
  let := Classical.decEq (Sector S (mass x))
  exact stoch_bound _ (ker_stoch p g hp t ht) _ B (fun y => h y.val y.property) ⟨x, rfl⟩

lemma act_deriv (f : Config S → ℝ) (x : Config S) (t : ℝ) :
    HasDerivAt (fun u => act p g u f x) (act p g t (jumpGenerator p g f) x) t := by
  let := sectorFintype S (mass x)
  let := Classical.decEq (Sector S (mass x))
  have h (η : Sector S (mass x)) := generator_mul p g f η
  have e := dexp (sectorGenerator p g (mass x)) (fun ξ => f ξ.val) ⟨x, rfl⟩ t
  rw [show (sectorGenerator p g (mass x)).mulVec (fun ξ => f ξ.val) =
      (fun ξ => jumpGenerator p g f ξ.val) from funext h] at e
  exact e

variable [TopologicalSpace (Config S)] [DiscreteTopology (Config S)]

lemma act_tail (hp : ∀ x y, 0 ≤ p x y) (f : C₀(Config S, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ E : Set (Config S), E.Finite ∧ ∀ x ∉ E, ∀ t : ℝ≥0, ‖act p g t f x‖ ≤ ε := by
  let A : Set (Config S) := {x | ε ≤ ‖f x‖}
  refine ⟨{x | mass x ∈ mass '' A}, finite_mass ((tails f ε hε).image mass), ?_⟩
  intro x hx t
  apply act_bound p g hp _ t.coe_nonneg _ _ _
  intro y hy
  have h : y ∉ A := fun h => hx ⟨y, h, hy⟩
  exact (not_le.mp (show ¬ ε ≤ ‖f y‖ from h)).le

noncomputable def actC (hp : ∀ x y, 0 ≤ p x y) (t : ℝ≥0) (f : C₀(Config S, ℝ)) : C₀(Config S, ℝ) where
  toFun := act p g t f
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    apply vanishes
    intro ε hε
    obtain ⟨E, hE, hb⟩ := act_tail p g hp f (ε / 2) (by positivity)
    apply hE.subset
    intro x hx
    by_contra hn
    have hh := hb x hn t
    change ε ≤ ‖act p g t f x‖ at hx
    linarith

lemma actC_bound (hp : ∀ x y, 0 ≤ p x y) (t : ℝ≥0) (f : C₀(Config S, ℝ)) :
    ‖actC p g hp t f‖ ≤ ‖f‖ :=
  norm_bound _ (norm_nonneg _) (fun x => act_bound p g hp _ t.coe_nonneg _ x _ (fun y _ => eval_bound f y))

noncomputable def timeOp (hp : ∀ x y, 0 ≤ p x y) (t : ℝ≥0) : C₀(Config S, ℝ) →L[ℝ] C₀(Config S, ℝ) :=
  LinearMap.mkContinuous
    { toFun := actC p g hp t
      map_add' := by
        intro f h
        apply ZeroAtInftyContinuousMap.ext
        intro x
        let := sectorFintype S (mass x)
        change (kernelZ p g (mass x) t).mulVec ((fun ξ => f ξ.val) + (fun ξ => h ξ.val)) ⟨x, rfl⟩ = _
        rw [Matrix.mulVec_add]
        rfl
      map_smul' := by
        intro r f
        apply ZeroAtInftyContinuousMap.ext
        intro x
        let := sectorFintype S (mass x)
        change (kernelZ p g (mass x) t).mulVec (r • (fun ξ => f ξ.val)) ⟨x, rfl⟩ = _
        rw [Matrix.mulVec_smul]
        rfl } 1 (fun f => by simpa using actC_bound p g hp t f)
end
end OMA.ZeroRange

open OMA.ZeroRange

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_272631.main := by
  intro S G iS dS iG site p g hp ht hm hz
  let : TopologicalSpace (Config S) := ⊥
  let : DiscreteTopology (Config S) := ⟨rfl⟩
  have hp' : ∀ x y, 0 ≤ p x y := (mem_doublyStochastic.mp hp).1
  let T := timeOp p g hp'
  have te (t : ℝ≥0) (f : C₀(Config S, ℝ)) (x : Config S) : T t f x = act p g t f x := rfl
  have at_zero (f : C₀(Config S, ℝ)) : T 0 f = f :=
    ZeroAtInftyContinuousMap.ext (fun x => act_zero p g f x)
  have cont (f : C₀(Config S, ℝ)) : Continuous (fun t => T t f) := by
    apply continuous_uniform
    · intro x
      exact (continuous_iff_continuousAt.mpr fun t => (act_deriv p g f x t).continuousAt).comp continuous_subtype_val
    · exact act_tail p g hp' f
  refine ⟨T, at_zero, ?_, cont, actC_bound p g hp', ?_, ?_, ?_⟩
  · intro s t f
    apply ZeroAtInftyContinuousMap.ext
    intro x
    let K := mass x
    let η : Sector S K := ⟨x, rfl⟩
    let := sectorFintype S K
    let := Classical.decEq (Sector S K)
    change T (s + t) f η.val = T s (T t f) η.val
    simp only [te, act_sector]
    have e : kernelZ p g K ((s + t : ℝ≥0) : ℝ) = kernelZ p g K s * kernelZ p g K t := by
      unfold kernelZ
      rw [NNReal.coe_add, add_smul]
      exact Matrix.exp_add_of_commute _ _ (((Commute.refl (sectorGenerator p g K)).smul_left (s : ℝ)).smul_right (t : ℝ))
    rw [e, ← Matrix.mulVec_mulVec]
  · intro t f hf x
    let := sectorFintype S (mass x)
    let := Classical.decEq (Sector S (mass x))
    have hP := ker_stoch p g hp' (K := mass x) (t : ℝ) t.coe_nonneg
    change 0 ≤ (kernelZ p g (mass x) (t : ℝ)).mulVec (fun ξ => f ξ.val) ⟨x, rfl⟩
    exact Finset.sum_nonneg (fun ξ _ => mul_nonneg (hP.1 _ _) (hf ξ.val))
  · intro K t
    refine ⟨ker_stoch p g hp' (K := K) _ t.coe_nonneg, ?_⟩
    intro f η
    exact act_sector p g (t : ℝ) f η
  · intro f h
    have coord (x : Config S) (t : ℝ) (ht : 0 ≤ t) :
        HasDerivWithinAt (fun s : ℝ => T (Real.toNNReal s) f x)
          (act p g t (jumpGenerator p g f) x) (Ici 0) t := by
      have eqs (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) :
          T (Real.toNNReal s) f x = act p g s f x := by
        rw [te, Real.coe_toNNReal _ hs]
      exact (act_deriv p g f x t).hasDerivWithinAt.congr eqs (eqs t ht)
    constructor
    · intro hd x
      have e : HasDerivWithinAt (fun t : ℝ => T (Real.toNNReal t) f x) (h x) (Ici 0) 0 :=
        (evalC x).hasFDerivAt.comp_hasDerivWithinAt 0 hd
      have ee : HasDerivWithinAt (fun t : ℝ => T (Real.toNNReal t) f x)
          (jumpGenerator p g f x) (Ici 0) 0 := by
        simpa only [act_zero] using coord x 0 le_rfl
      exact (e.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans (ee.derivWithin (uniqueDiffWithinAt_Ici _))
    · intro hh
      have hc : Continuous (fun t : ℝ => T (Real.toNNReal t) h) := (cont h).comp continuous_real_toNNReal
      have hd (x : Config S) (t : ℝ) (ht : 0 ≤ t) :
          HasDerivWithinAt (fun s : ℝ => T (Real.toNNReal s) f x)
            (T (Real.toNNReal t) h x) (Ici 0) t := by
        have e : T (Real.toNNReal t) h x = act p g t (jumpGenerator p g f) x := by
          rw [te, Real.coe_toNNReal _ ht, show (⇑h : Config S → ℝ) = jumpGenerator p g f from funext hh]
        rw [e]
        exact coord x t ht
      simpa only [Real.toNNReal_zero, at_zero] using deriv_lift _ _ hc hd
