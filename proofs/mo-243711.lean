import OMAStatements.S_mo_243711

namespace OMA.Q
open scoped InnerProductSpace Topology
open Filter
universe u
abbrev Op (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E
abbrev L (I E : Type*) [NormedAddCommGroup E] := ↥(lp (fun _ : I => E) 2)
section
variable {I E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
noncomputable def ins (i : I) : E →L[ℂ] L I E :=
  @lp.singleContinuousLinearMap ℂ I (fun _ => E) 2 _ _ _ _ (Classical.decEq I) _ i
noncomputable def out (i : I) : L I E →L[ℂ] E := lp.evalCLM ℂ (fun _ : I => E) 2 i
@[simp] lemma out_apply (i : I) (x : L I E) : out i x = x i := rfl
@[simp] lemma out_ins_self (i : I) (x : E) : out i (ins i x) = x := by
  letI := Classical.decEq I
  exact lp.single_apply_self (E := fun _ : I => E) 2 i x
lemma out_ins_ne {i j : I} (h : j ≠ i) (x : E) : out j (ins i x) = 0 := by
  letI := Classical.decEq I
  exact lp.single_apply_ne (E := fun _ : I => E) 2 i x h
@[simp] lemma norm_ins (i : I) (x : E) : ‖ins i x‖ = ‖x‖ := by
  letI := Classical.decEq I
  exact lp.norm_single (E := fun _ : I => E) (show (0:ENNReal) < 2 by norm_num) i x
lemma norm_out (i : I) (x : L I E) : ‖out i x‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num) x i
lemma ext_lp {f g : L I E →L[ℂ] F} (h : ∀ i x, f (ins i x) = g (ins i x)) : f = g := by
  letI := Classical.decEq I
  apply lp.ext_continuousLinearMap (by norm_num : (2:ENNReal) ≠ ⊤)
  intro i
  ext x
  exact h i x
end
lemma two_real : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
lemma two_pos : 0 < (2 : ENNReal).toReal := by rw [two_real]; norm_num
lemma lp_sq {I E : Type*} [NormedAddCommGroup E] (x : L I E) :
    ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  simpa only [two_real, Real.rpow_natCast] using lp.norm_rpow_eq_tsum two_pos x
lemma lp_sum {I E : Type*} [NormedAddCommGroup E] (x : L I E) :
    Summable (fun i => ‖x i‖ ^ 2) := by
  simpa only [two_real, Real.rpow_natCast] using (lp.memℓp x).summable two_pos
lemma point_norm {I E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {x : L I F} {y : L I E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖x i‖ ≤ C * ‖y i‖) : ‖x‖ ≤ C * ‖y‖ := by
  apply lp.norm_le_of_tsum_le two_pos (mul_nonneg hC (norm_nonneg _))
  simp only [two_real, Real.rpow_natCast]
  calc
    ∑' i, ‖x i‖ ^ 2 ≤ ∑' i, C^2 * ‖y i‖ ^ 2 := (lp_sum x).tsum_le_tsum
      (fun i => by nlinarith [h i, norm_nonneg (x i), mul_nonneg hC (norm_nonneg (y i))]) ((lp_sum y).mul_left _)
    _ = (C * ‖y‖)^2 := by rw [tsum_mul_left, mul_pow, lp_sq y]
lemma lp_limit {I E : Type*} [NormedAddCommGroup E] {x : L I E} {f : ℕ → L I E}
    (h : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (x i))) (hb : ∀ n i, ‖f n i - x i‖ ≤ ‖x i‖) :
    Tendsto f atTop (𝓝 x) := by
  have hp (i : I) : Tendsto (fun n => ‖f n i - x i‖ ^ 2) atTop (𝓝 0) := by
    simpa using (((h i).sub (tendsto_const_nhds (x:=x i))).norm.pow 2)
  have hlim := tendsto_tsum_of_dominated_convergence (lp_sum x) hp
    (Eventually.of_forall fun n i => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [hb n i, norm_nonneg (f n i - x i), norm_nonneg (x i)])
  simp only [tsum_zero] at hlim
  have he (n : ℕ) : ‖f n - x‖ ^ 2 = ∑' i, ‖f n i - x i‖ ^ 2 := lp_sq (f n-x)
  simp only [← he] at hlim
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hh := (Metric.tendsto_nhds.mp ht) ε hε
  filter_upwards [hh] with n hn
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), dist_eq_norm] using hn
section
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable def block (T : I → Op E) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ‖T i‖ ≤ C) : Op (L I E) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun i => T i (v i), ((lp.memℓp v).const_smul C).mono' (fun i => by
        simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using (T i).le_of_opNorm_le (h i) (v i))⟩
      map_add' := by intro x y; ext i; exact (T i).map_add ..
      map_smul' := by intro c x; ext i; exact (T i).map_smul .. } C
    (fun v => point_norm hC (fun i => (T i).le_of_opNorm_le (h i) (v i)))
lemma block_norm (T : I → Op E) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ‖T i‖ ≤ C) : ‖block T C hC h‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  exact fun v => point_norm hC (fun i => (T i).le_of_opNorm_le (h i) (v i))
@[simp] lemma block_apply (T : I → Op E) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ‖T i‖ ≤ C)
    (v : L I E) (i : I) : block T C hC h v i = T i (v i) := rfl
lemma inner_ins (i : I) (a : E) (x : L I E) : ⟪ins i a, x⟫_ℂ = ⟪a, out i x⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_eq_single i]
  · rw [← out_apply, out_ins_self]; rfl
  · intro j hj
    rw [← out_apply, out_ins_ne hj, inner_zero_left]
noncomputable def cut (i : I) : Op (L I E) := ins i ∘SL out i
@[simp] lemma cut_apply (i : I) (x : L I E) : cut i x = ins i (out i x) := rfl
noncomputable def compo (T : Op (L I E)) (j i : I) : Op E := out j ∘SL T ∘SL ins i
lemma compo_apply (T : Op (L I E)) (j i : I) (v : E) : compo T j i v = out j (T (ins i v)) := rfl
lemma compo_le (T : Op (L I E)) (j i : I) : ‖compo T j i‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖out j (T (ins i v))‖ ≤ _
  exact (norm_out j (T (ins i v))).trans (by simpa only [norm_ins] using T.le_opNorm (ins i v))
lemma compo_ext {T U : Op (L I E)} (h : ∀ i j, compo T i j = compo U i j) : T = U := by
  apply ext_lp
  intro j v
  apply lp.ext
  funext i
  exact DFunLike.congr_fun (h i j) v
lemma compo_sub (T U : Op (L I E)) (i j : I) : compo (T-U) i j = compo T i j - compo U i j := by
  ext1 v
  simp only [compo_apply, sub_apply, map_sub]
lemma block_ins (T : I → Op E) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ‖T i‖ ≤ C) (i : I) (v : E) :
    block T C hC h (ins i v) = ins i (T i v) := by
  apply lp.ext
  funext j
  change T j (out j (ins i v)) = out j (ins i (T i v))
  by_cases hj : j=i
  · subst j; simp only [out_ins_self]
  · simp only [out_ins_ne hj, map_zero]
lemma compo_block (T : I → Op E) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ‖T i‖ ≤ C) (i : I) :
    compo (block T C hC h) i i = T i := by
  ext1 v
  rw [compo_apply, block_ins, out_ins_self]
lemma compo_cut_same (i : I) : compo (cut (E:=E) i) i i = 1 := by
  ext1 v
  simp only [compo_apply, cut_apply, out_ins_self, one_apply_eq_self]
lemma compo_cut_other {i j : I} (h : j ≠ i) : compo (cut (E:=E) i) j j = 0 := by
  ext1 v
  simp only [compo_apply, cut_apply, out_ins_ne (Ne.symm h), map_zero, zero_apply]
lemma cuts_ortho {i j : I} (h : i ≠ j) : cut (E:=E) i * cut j = 0 := by
  ext1 v
  change ins i (out i (ins j (out j v))) = 0
  rw [out_ins_ne h, map_zero]
variable [CompleteSpace E]
lemma adj_ins (i : I) : (ins (E:=E) i).adjoint = out i := by
  ext x
  apply ext_inner_left ℂ
  intro a
  rw [ContinuousLinearMap.adjoint_inner_right, inner_ins]
lemma compo_star (T : Op (L I E)) (i : I) : star (compo T i i) = compo (star T) i i := by
  change (out i ∘SL T ∘SL ins i).adjoint = out i ∘SL T.adjoint ∘SL ins i
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, adj_ins, ← adj_ins (E:=E) i]
  simp only [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
lemma cut_proj (i : I) : IsStarProjection (cut (E:=E) i) := by
  constructor
  · change cut i * cut i = cut i
    ext1 x
    change cut i (cut i x) = cut i x
    simp only [cut_apply, out_ins_self]
  · change (ins i ∘SL out i : Op (L I E)).adjoint = ins i ∘SL out i
    rw [ContinuousLinearMap.adjoint_comp, ← adj_ins i, ContinuousLinearMap.adjoint_adjoint, adj_ins]
lemma block_star (T : I → Op E) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ‖T i‖ ≤ C) :
    star (block T C hC h) = block (fun i => star (T i)) C hC (fun i => by simpa using h i) := by
  ext1 x
  apply ext_inner_left ℂ
  intro y
  change ⟪y, (block T C hC h).adjoint x⟫_ℂ = ⟪y, _⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext i
  simp only [block_apply]
  exact (ContinuousLinearMap.adjoint_inner_right (T i) (y i) (x i)).symm
lemma block_proj (T : I → Op E) (h : ∀ i, IsStarProjection (T i)) :
    IsStarProjection (block T 1 zero_le_one (fun i => (h i).norm_le)) := by
  let b := block T 1 zero_le_one (fun i => (h i).norm_le)
  change IsStarProjection b
  constructor
  · change b * b = b
    ext1 v
    apply lp.ext
    funext i
    change (b (b v)) i = (b v) i
    simp only [b, block_apply]
    exact DFunLike.congr_fun (h i).isIdempotentElem.eq (v i)
  · change star b = b
    unfold b
    rw [block_star]
    ext1 v
    apply lp.ext
    funext i
    simp only [block_apply, (h i).isSelfAdjoint.star_eq]
noncomputable def ambient : VonNeumannAlgebra (L I E) := by
  let S := Set.range (cut (I:=I) (E:=E))
  have he : (↑(StarSubalgebra.centralizer ℂ S) : Set (Op (L I E))) = S.centralizer := by
    ext T
    rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff, Set.mem_centralizer_iff]
    constructor
    · intro h x hx
      exact (h x hx).1
    · intro h x hx
      obtain ⟨i,rfl⟩ := hx
      refine ⟨h _ (Set.mem_range_self i), ?_⟩
      rw [(cut_proj (E:=E) i).isSelfAdjoint.star_eq]
      exact h _ (Set.mem_range_self i)
  refine ⟨StarSubalgebra.centralizer ℂ S, ?_⟩
  change ((↑(StarSubalgebra.centralizer ℂ S) : Set (Op (L I E))).centralizer).centralizer = (↑(StarSubalgebra.centralizer ℂ S) : Set (Op (L I E)))
  rw [he, Set.centralizer_centralizer_centralizer]
lemma ambient_iff {T : Op (L I E)} : T ∈ (ambient (I:=I) (E:=E)).toStarSubalgebra ↔ ∀ i, Commute (cut i) T := by
  change T ∈ StarSubalgebra.centralizer ℂ (Set.range (cut (I:=I) (E:=E))) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h i
    exact (h _ (Set.mem_range_self i)).1
  · rintro h _ ⟨i,rfl⟩
    rw [(cut_proj (E:=E) i).isSelfAdjoint.star_eq]
    exact ⟨h i, h i⟩
lemma block_mem (T : I → Op E) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ‖T i‖ ≤ C) :
    block T C hC h ∈ (ambient (I:=I) (E:=E)).toStarSubalgebra := by
  apply ambient_iff.mpr
  intro i
  show cut i * block T C hC h = block T C hC h * cut i
  ext1 v
  change ins i (out i (block T C hC h v)) = block T C hC h (ins i (out i v))
  rw [block_ins, out_apply, block_apply]
  rfl
lemma diag_ins {T : Op (L I E)} (h : T ∈ (ambient (I:=I) (E:=E)).toStarSubalgebra) (i : I) (v : E) :
    T (ins i v) = ins i (compo T i i v) := by
  have he := DFunLike.congr_fun (ambient_iff.mp h i).eq (ins i v)
  change cut i (T (ins i v)) = T (cut i (ins i v)) at he
  simpa only [cut_apply, out_ins_self, compo_apply] using he.symm
lemma diag_out {T : Op (L I E)} (h : T ∈ (ambient (I:=I) (E:=E)).toStarSubalgebra) (i : I) (v : L I E) :
    out i (T v) = compo T i i (out i v) := by
  have he := DFunLike.congr_fun (ambient_iff.mp h i).eq v
  change ins i (out i (T v)) = T (ins i (out i v)) at he
  simpa only [out_ins_self, compo_apply] using congrArg (out i) he
lemma compo_right (T U : Op (L I E)) (h : U ∈ (ambient (I:=I) (E:=E)).toStarSubalgebra) (i j : I) :
    compo (T*U) i j = compo T i j * compo U j j := by
  ext1 v
  change out i (T (U (ins j v))) = out i (T (ins j (compo U j j v)))
  rw [diag_ins h]
lemma compo_left (T U : Op (L I E)) (h : T ∈ (ambient (I:=I) (E:=E)).toStarSubalgebra) (i j : I) :
    compo (T*U) i j = compo T i i * compo U i j := by
  ext1 v
  change out i (T (U (ins j v))) = compo T i i (out i (U (ins j v)))
  rw [diag_out h]
lemma cut_mem (i : I) : cut i ∈ (ambient (I:=I) (E:=E)).toStarSubalgebra := by
  apply ambient_iff.mpr
  intro j
  by_cases h : j=i
  · subst j; exact Commute.refl _
  · show cut j * cut i = cut i * cut j
    rw [cuts_ortho h, cuts_ortho (Ne.symm h)]
end

abbrev K := L ℕ ℂ
abbrev Bits := ULift.{u} (ℕ → Bool)
abbrev H := L Bits.{u} K
noncomputable def e (n : ℕ) : K := ins n (1:ℂ)
@[simp] lemma norm_e (n : ℕ) : ‖e n‖ = 1 := by simp [e]
lemma cut_line (n : ℕ) (v : K) : cut n v = out n v • e n := by
  rw [cut_apply, e, ← map_smul, smul_eq_mul, mul_one]
lemma cut_e (n : ℕ) : cut n (e n) = e n := by simp only [e,cut_apply,out_ins_self]
noncomputable def stepIso (n : ℕ) : ℂ →ₗᵢ[ℂ] K := LinearIsometry.toSpanSingleton ℂ K (norm_e (n+1))
lemma stepIso_eq (n : ℕ) (a : ℂ) : stepIso n a = ins (n+1) a := by
  rw [stepIso, LinearIsometry.toSpanSingleton_apply, e, ← map_smul, smul_eq_mul, mul_one]
lemma stepOrth : OrthogonalFamily ℂ (fun _ : ℕ => ℂ) stepIso := by
  intro i j hij a b
  rw [stepIso_eq, stepIso_eq, inner_ins, out_ins_ne (by omega), inner_zero_right]
noncomputable def S0 : Op K := stepOrth.linearIsometry.toContinuousLinearMap
lemma S0_ins (n : ℕ) (a : ℂ) : S0 (ins n a) = ins (n+1) a := by
  letI := Classical.decEq ℕ
  change stepOrth.linearIsometry (lp.single 2 n a) = _
  rw [OrthogonalFamily.linearIsometry_apply_single, stepIso_eq]
lemma S0_norm : ‖S0‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  change ‖stepOrth.linearIsometry v‖ ≤ 1 * ‖v‖
  simp
lemma S0_isom : star S0 * S0 = 1 := by
  ext1 v
  apply ext_inner_left ℂ
  intro w
  change ⟪w, S0.adjoint (S0 v)⟫_ℂ = ⟪w, v⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact stepOrth.linearIsometry.inner_map_map w v
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
lemma plus_norm (S : Op E) (hs : ‖S‖ ≤ 1) : ‖1+S‖ ≤ 2 := by
  linarith [norm_add_le (1 : Op E) S, (show ‖(1 : Op E)‖ ≤ 1 from ContinuousLinearMap.norm_id_le)]
lemma blend (v : E) : (3/4:ℝ) • v + (1/4:ℝ) • v = v := by
  rw [← add_smul, show (3/4:ℝ)+1/4=1 by norm_num, one_smul]
lemma scale_err (a b : Op E) (r δ : ℝ) (hr : 0 ≤ r) (h : ‖a-b‖ ≤ δ) : ‖r • a - r • b‖ ≤ r*δ := by
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left h hr
variable [CompleteSpace E]
lemma sqnorm (S : Op E) (hs : ‖S‖ ≤ 1) : ‖star (1+S)*(1+S)‖ ≤ 4 := by
  calc
    _ ≤ ‖star (1+S)‖ * ‖1+S‖ := norm_mul_le ..
    _ = ‖1+S‖ * ‖1+S‖ := congrArg (fun v => v * ‖1+S‖) (norm_star (1+S))
    _ ≤ 4 := by nlinarith [plus_norm S hs, norm_nonneg (1+S)]
lemma rnon {r : ℝ} (hr : 0 ≤ r) {A : Op E} (hA : 0 ≤ A) : 0 ≤ r • A := by
  obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  rw [hs]
  have he : r • (star s * s) = star (Real.sqrt r • s) * (Real.sqrt r • s) := by
    rw [star_smul, (star_trivial (Real.sqrt r)), smul_mul_assoc, mul_smul_comm, smul_smul, Real.mul_self_sqrt hr]
  rw [he]
  exact star_mul_self_nonneg _
lemma rmono' {r s : ℝ} (hr : r ≤ s) {A : Op E} (hA : 0 ≤ A) : r • A ≤ s • A := by
  rw [← sub_nonneg, ← sub_smul]
  exact rnon (sub_nonneg.mpr hr) hA
lemma rmem (N : VonNeumannAlgebra E) {t : Op E} (ht : t ∈ N.toStarSubalgebra) (r : ℝ) :
    r • t ∈ N.toStarSubalgebra := Submodule.smul_mem (N.toStarSubalgebra.toSubalgebra.toSubmodule.restrictScalars ℝ) r ht
lemma rsub_sa {a b : Op E} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (t : ℝ) : IsSelfAdjoint (t • (a-b)) := by
  change star (t • (a-b)) = t • (a-b)
  rw [star_smul, star_trivial t, star_sub, ha.star_eq, hb.star_eq]
end

noncomputable def A0 : Op K := star (1+S0) * (1+S0)
lemma A0_norm : ‖A0‖ ≤ 4 := sqnorm _ S0_norm
lemma inner_one (z : ℂ) : ⟪(1:ℂ),z⟫_ℂ = z := by simp
lemma A0_edge (n : ℕ) : cut (n+1) (A0 (e n)) = e (n+1) := by
  have he : A0 = 1 + S0 + star S0 + 1 := by
    simp only [A0, star_add, star_one, add_mul, mul_add, one_mul, mul_one, S0_isom]
    abel
  have hs : out (n+1) ((star S0) (e n)) = (0:ℂ) := by
    have h := inner_ins (n+1) (1:ℂ) ((star S0) (e n))
    rw [inner_one] at h
    rw [← h]
    change ⟪e (n+1), S0.adjoint (e n)⟫_ℂ = 0
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪S0 (ins (n+1) (1:ℂ)), ins n (1:ℂ)⟫_ℂ = 0
    rw [S0_ins, inner_ins, out_ins_ne (by omega), inner_zero_right]
  have hz : out (n+1) (e n) = 0 := out_ins_ne (by omega) (1:ℂ)
  have hf : out (n+1) (S0 (e n)) = 1 := by
    change out (n+1) (S0 (ins n (1:ℂ))) = 1
    rw [S0_ins, out_ins_self]
  rw [he]
  change ins (n+1) (out (n+1) ((1+S0+star S0+1) (e n))) = _
  simp only [add_apply, one_apply_eq_self, map_add, hz, hf, hs, add_zero, zero_add]
  rfl
noncomputable def mask (s : ℕ → Prop) : Op K := by
  classical
  exact block (fun n => if s n then (1 : Op ℂ) else 0) 1 zero_le_one (fun n => by split <;> simp)
lemma mask_apply (s : ℕ → Prop) [DecidablePred s] (v : K) (i : ℕ) : mask s v i = if s i then v i else 0 := by
  unfold mask
  rw [block_apply]
  by_cases h : s i <;> simp [h]
lemma mask_proj (s : ℕ → Prop) : IsStarProjection (mask s) := by
  classical
  unfold mask
  exact block_proj _ (fun i => by split <;> simp)
noncomputable def B0 (b : Bits.{u}) : Op K := mask (fun n => b.down n = true)
lemma bit_sandwich (b : Bits.{u}) (n : ℕ) : cut n * B0 b * cut n = if b.down n = true then cut n else 0 := by
  ext1 v
  change cut n (B0 b (cut n v)) = _
  unfold B0
  rw [cut_apply, out_apply, mask_apply]
  by_cases h : b.down n = true <;> simp [h, ← out_apply]
noncomputable def bigS : Op H.{u} := block (fun _ : Bits.{u} => S0) 1 zero_le_one (fun _ => S0_norm)
noncomputable def A : Op H.{u} := star (1+bigS) * (1+bigS)
noncomputable def B : Op H.{u} := block B0 1 zero_le_one (fun _ => (mask_proj _).norm_le)
noncomputable def P (n : ℕ) : Op H.{u} := block (fun _ : Bits.{u} => mask (· < n)) 1 zero_le_one (fun _ => (mask_proj _).norm_le)
noncomputable def p (n : ℕ) : Op H.{u} := block (fun _ : Bits.{u} => cut n) 1 zero_le_one (fun _ => (cut_proj n).norm_le)
lemma bigS_mem : bigS.{u} ∈ (ambient (I:=Bits.{u}) (E:=K)).toStarSubalgebra := block_mem _ _ _ _
lemma A_mem : A.{u} ∈ (ambient (I:=Bits.{u}) (E:=K)).toStarSubalgebra :=
  mul_mem (star_mem (add_mem (one_mem _) bigS_mem)) (add_mem (one_mem _) bigS_mem)
lemma B_mem : B.{u} ∈ (ambient (I:=Bits.{u}) (E:=K)).toStarSubalgebra := block_mem _ _ _ _
lemma P_mem (n : ℕ) : P.{u} n ∈ (ambient (I:=Bits.{u}) (E:=K)).toStarSubalgebra := block_mem _ _ _ _
lemma B_proj : IsStarProjection B.{u} := block_proj _ (fun _ => mask_proj _)
lemma p_proj (n : ℕ) : IsStarProjection (p.{u} n) := block_proj _ (fun _ => cut_proj _)
lemma compo_A (b : Bits.{u}) : compo A b b = A0 := by
  change compo (star (1+bigS) * (1+bigS)) b b = _
  rw [compo_right _ _ (add_mem (one_mem _) bigS_mem)]
  have h : (1+bigS : Op H.{u}) = block (fun _ : Bits.{u} => 1+S0) 2 (by norm_num) (fun _ => plus_norm _ S0_norm) := by
    ext1 v
    apply lp.ext
    funext i
    change v i + bigS v i = _
    simp [bigS, add_apply, one_apply_eq_self]
  rw [h, block_star, compo_block, compo_block]
  rfl
lemma A_nonneg : 0 ≤ A.{u} := star_mul_self_nonneg _
lemma A_norm : ‖A.{u}‖ ≤ 4 := sqnorm _ (block_norm _ _ _ _)
lemma P_diff (n : ℕ) : P.{u} (n+1) - P n = p n := by
  ext1 v
  apply lp.ext
  funext b
  change mask (· < n+1) (v b) - mask (· < n) (v b) = cut n (v b)
  apply lp.ext
  funext i
  change (mask (· < n+1) (v b)) i - (mask (· < n) (v b)) i = out i (ins n (out n (v b)))
  rw [mask_apply, mask_apply]
  by_cases h : i=n
  · subst i; rw [out_ins_self, out_apply]; simp
  · rw [out_ins_ne h]
    have he : (i<n+1) ↔ (i<n) := by omega
    simp [he]
lemma P_zero : P.{u} 0 = 0 := by
  ext1 v
  apply lp.ext
  funext b
  change mask (· < 0) (v b) = 0
  apply lp.ext
  funext i
  change mask (· < 0) (v b) i = 0
  simp [mask_apply]
lemma P_limit (v : H.{u}) : Tendsto (fun n => P n v) atTop (𝓝 v) := by
  apply lp_limit
  · intro b
    change Tendsto (fun n => mask (· < n) (v b)) atTop (𝓝 (v b))
    apply lp_limit
    · intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop i] with n h
      simp [mask_apply, h]
    · intro n i
      rw [mask_apply]
      split <;> simp
  · intro n b
    change ‖mask (· < n) (v b) - v b‖ ≤ ‖v b‖
    apply (point_norm (C:=1) zero_le_one (y:=v b) ?_).trans_eq (one_mul _)
    intro i
    change ‖mask (· < n) (v b) i - (v b) i‖ ≤ _
    rw [mask_apply]
    split <;> simp
noncomputable def X : ℕ → Op H.{u}
  | 0 => (1/8:ℝ) • B
  | 1 => (1/8:ℝ) • B + (1/8:ℝ) • A
  | n+2 => (3/4:ℝ) • (1 : Op H) + (1/4:ℝ) • P n
lemma X_mem (n : ℕ) : X.{u} n ∈ (ambient (I:=Bits.{u}) (E:=K)).toStarSubalgebra := by
  rcases n with _ | _ | n
  · exact rmem _ B_mem _
  · exact add_mem (rmem _ B_mem _) (rmem _ A_mem _)
  · exact add_mem (rmem _ (one_mem _) _) (rmem _ (P_mem n) _)
lemma X_diff (n : ℕ) : X.{u} (n+3) - X (n+2) = (1/4:ℝ) • p n := by
  change (_ + (1/4:ℝ) • P (n+1)) - (_ + (1/4:ℝ) • P n) = _
  rw [add_sub_add_left_eq_sub, ← smul_sub, P_diff]
lemma X_mono : Monotone X.{u} := by
  apply monotone_nat_of_le_succ
  rintro (_ | _ | n)
  · change (1/8:ℝ) • B ≤ _ + (1/8:ℝ) • A
    exact le_add_of_nonneg_right (rnon (by norm_num) A_nonneg)
  · change (1/8:ℝ) • B + (1/8:ℝ) • A ≤ (3/4:ℝ) • (1 : Op H) + (1/4:ℝ) • P 0
    rw [P_zero, smul_zero, add_zero]
    have ht : 0 ≤ (1/8:ℝ) • B.{u} + (1/8:ℝ) • A :=
      add_nonneg (rnon (by norm_num) B_proj.nonneg) (rnon (by norm_num) A_nonneg)
    have hsa := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp ht).isSelfAdjoint
    have hn := norm_add_le ((1/8:ℝ) • B.{u}) ((1/8:ℝ) • A.{u})
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/8)] at hn
    have hnn : ‖(1/8:ℝ) • B.{u} + (1/8:ℝ) • A‖ ≤ 3/4 := by linarith [B_proj.{u}.norm_le, A_norm.{u}]
    exact hsa.le_algebraMap_norm_self.trans (by rw [Algebra.algebraMap_eq_smul_one]; exact rmono' hnn zero_le_one)
  · rw [← sub_nonneg, X_diff]
    exact rnon (by norm_num) (p_proj n).nonneg
lemma X_nonneg (n : ℕ) : 0 ≤ X.{u} n := by
  have ht : 0 ≤ X.{u} 0 := rnon (by norm_num : (0:ℝ) ≤ 1/8) B_proj.nonneg
  exact ht.trans (X_mono (Nat.zero_le n))
lemma X_limit (v : H.{u}) : Tendsto (fun n => X n v) atTop (𝓝 v) := by
  apply (tendsto_add_atTop_iff_nat 2).mp
  have hh : Tendsto (fun n => (3/4:ℝ) • v + (1/4:ℝ) • P n v) atTop
      (𝓝 ((3/4:ℝ) • v + (1/4:ℝ) • v)) :=
    (tendsto_const_nhds (x := (3/4:ℝ) • v)).add ((P_limit v).const_smul (1/4:ℝ))
  have hv : (3/4:ℝ) • v + (1/4:ℝ) • v = v := blend v
  rw [hv] at hh
  simpa only [X, add_apply, smul_apply, one_apply_eq_self] using hh

section
variable {R : Type*} [CStarAlgebra R]
noncomputable def clip (t : ℝ) : ℝ := min 1 (max 0 (2*t-1/2))
lemma clip_cont : Continuous clip := by unfold clip; fun_prop
lemma round_proj {p a : R} (hp : IsStarProjection p) (ha : IsSelfAdjoint a)
    (h : ‖a-p‖ ≤ 1/1000) : IsStarProjection (cfc clip a) ∧ ‖cfc clip a - p‖ ≤ 1/50 := by
  have hn := hp.norm_le
  have han : ‖a‖ ≤ 1 + 1/1000 := by
    have hh := norm_add_le (a-p) p
    rw [sub_add_cancel] at hh
    linarith
  have h₁ := norm_mul_le (a-p) a
  have h₂ := norm_mul_le p (a-p)
  have h₃ := norm_add_le ((a-p)*a) (p*(a-p))
  have h₄ := norm_sub_le (((a-p)*a) + p*(a-p)) (a-p)
  have he : ((a-p)*a) + p*(a-p) - (a-p) = a*a-a := by
    rw [sub_mul, mul_sub, hp.isIdempotentElem.eq]
    abel
  rw [he] at h₄
  have hb : ‖a*a-a‖ ≤ 1/200 := by
    have h₅ := mul_le_mul h han (norm_nonneg _) (by norm_num : 0 ≤ (1:ℝ)/1000)
    have h₆ := mul_le_mul hn h (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    linarith
  have hc₀ : ContinuousOn (fun t : ℝ => id t*id t) (spectrum ℝ a) := (continuous_id.mul continuous_id).continuousOn
  have hi : ContinuousOn (id : ℝ → ℝ) (spectrum ℝ a) := continuous_id.continuousOn
  have hc : ‖cfc (fun t : ℝ => t*t-t) a‖ ≤ 1/200 := by
    change ‖cfc (fun t : ℝ => id t*id t-id t) a‖ ≤ _
    rwa [cfc_sub (fun t : ℝ => id t*id t) id a hc₀ hi, cfc_mul id id a hi hi, cfc_id ℝ a]
  have hs : ∀ t ∈ spectrum ℝ a, |t*t-t| ≤ 1/200 := fun t ht =>
    (norm_apply_le_norm_cfc (fun t : ℝ => t*t-t) a ht).trans hc
  have hv (t : ℝ) (ht : t ∈ spectrum ℝ a) : (clip t = 0 ∧ |t| ≤ 1/100) ∨ (clip t = 1 ∧ |t-1| ≤ 1/100) := by
    have heq : |t*t-t| = |t| * |t-1| := by rw [← abs_mul]; ring_nf
    have hb' := hs t ht
    rw [heq] at hb'
    by_cases hlt : t ≤ 1/2
    · left
      rw [abs_of_nonpos (by linarith : t-1 ≤ 0)] at hb'
      have h : |t| ≤ 1/100 := by nlinarith [mul_nonneg (abs_nonneg t) (show 0 ≤ 1/2-t by linarith)]
      refine ⟨?_,h⟩
      have := le_abs_self t
      unfold clip
      rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
    · right
      rw [abs_of_nonneg (by linarith : 0 ≤ t)] at hb'
      have h : |t-1| ≤ 1/100 := by nlinarith [mul_nonneg (abs_nonneg (t-1)) (show 0 ≤ t-1/2 by linarith)]
      refine ⟨?_,h⟩
      have := neg_le_abs (t-1)
      unfold clip
      rw [min_eq_left (le_trans (by linarith : (1:ℝ) ≤ 2*t-1/2) (le_max_right _ _))]
  have hcont : ContinuousOn clip (spectrum ℝ a) := clip_cont.continuousOn
  refine ⟨⟨?_, cfc_predicate clip a⟩, ?_⟩
  · change cfc clip a * cfc clip a = cfc clip a
    rw [← cfc_mul clip clip a hcont hcont]
    apply cfc_congr
    intro t ht
    rcases hv t ht with ⟨he,_⟩ | ⟨he,_⟩ <;> simp [he]
  · have hr : ‖cfc (fun t => clip t - id t) a‖ ≤ 1/100 := by
      apply norm_cfc_le (by norm_num)
      intro t ht
      rcases hv t ht with ⟨he,hh⟩ | ⟨he,hh⟩
      · simpa [he, Real.norm_eq_abs] using hh
      · simpa [he, Real.norm_eq_abs, abs_sub_comm] using hh
    rw [cfc_sub clip id a hcont hi, cfc_id ℝ a] at hr
    have ht := norm_add_le (cfc clip a - a) (a-p)
    rw [sub_add_sub_cancel] at ht
    linarith
noncomputable def symm (a : R) : R := (1/2:ℝ) • (a + star a)
lemma symm_sa (a : R) : IsSelfAdjoint (symm a) := by
  change star (symm a) = symm a
  simp only [symm, star_smul, star_trivial (1/2:ℝ), star_add, star_star]
  rw [add_comm]
lemma symm_err (x y : R) (hx : IsSelfAdjoint x) : ‖symm y-x‖ ≤ ‖y-x‖ := by
  have he : symm y-x = (1/2:ℝ) • ((y-x) + star (y-x)) := by
    simp only [symm, star_sub, hx.star_eq]
    module
  rw [he, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have ht := norm_add_le (y-x) (star (y-x))
  rw [norm_star] at ht
  linarith
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
noncomputable def roundOp (t : Op E) : Op E := cfc clip t
lemma roundOp_proj {p t : Op E} (hp : IsStarProjection p) (ht : IsSelfAdjoint t) (he : ‖t-p‖ ≤ 1/1000) :
    IsStarProjection (roundOp t) ∧ ‖roundOp t - p‖ ≤ 1/50 := round_proj hp ht he
lemma roundOp_mem (N : VonNeumannAlgebra E) {t : Op E} (ht : t ∈ N.toStarSubalgebra) :
    roundOp t ∈ N.toStarSubalgebra := by
  change cfc clip t ∈ N
  rw [← N.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro z hz
  exact ((show Commute t z from VonNeumannAlgebra.mem_commutant_iff.mp hz t ht).cfc_real clip).eq.symm
end
section
variable {R : Type*} [NormedRing R]
lemma sub_bound {a b c d : R} {r : ℝ} (h : ‖a-b‖ ≤ r) (h' : ‖c-d‖ ≤ r) :
    ‖(a-c)-(b-d)‖ ≤ r+r := by
  rw [show (a-c)-(b-d) = (a-b)-(c-d) by abel]
  exact (norm_sub_le _ _).trans (add_le_add h h')
lemma sandwich {q r p s a b : R} (hq : ‖q‖ ≤ 1) (hs : ‖s‖ ≤ 1)
    (hqp : ‖q-p‖ ≤ 1/50) (hrs : ‖r-s‖ ≤ 1/50) (ha : ‖a‖ ≤ 5)
    (hb : ‖b‖ ≤ 4) (hab : ‖a-b‖ ≤ 1/1000) : ‖r*a*q-s*b*p‖ ≤ 1/4 := by
  have tri (x y z : R) {a b c : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) (hz : ‖z‖ ≤ c) :
      ‖x*y*z‖ ≤ a*b*c := by
    have h₁ := mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
    exact (norm_mul_le ..).trans (mul_le_mul ((norm_mul_le ..).trans h₁) hz (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans hx) ((norm_nonneg _).trans hy)))
  have h1 := tri _ _ _ hrs ha hq
  have h2 := tri _ _ _ hs hab hq
  have h3 := tri _ _ _ hs hb hqp
  have h4 := norm_add_le ((r-s)*a*q) (s*(a-b)*q)
  have h5 := norm_add_le ((r-s)*a*q+s*(a-b)*q) (s*b*(q-p))
  have he : ((r-s)*a*q+s*(a-b)*q)+s*b*(q-p) = r*a*q-s*b*p := by noncomm_ring
  rw [he] at h5
  linarith
lemma kill {x q r v w : R} (hxq : x*q=x) (hrx : r*x=x) (h : x*v=w*x)
    (h₁ : ‖v-q‖ ≤ 1/3 ∧ ‖w‖ ≤ 1/3 ∨ ‖v‖ ≤ 1/3 ∧ ‖w-r‖ ≤ 1/3) : x = 0 := by
  have hn := norm_nonneg x
  rcases h₁ with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · have he : x = w*x-x*(v-q) := by rw [mul_sub, ← h, hxq]; abel
    have hh := norm_sub_le (w*x) (x*(v-q))
    rw [← he] at hh
    have h₂ := (norm_mul_le w x).trans (mul_le_mul_of_nonneg_right hv hn)
    have h₃ := (norm_mul_le x (v-q)).trans (mul_le_mul_of_nonneg_left hu hn)
    exact norm_eq_zero.mp (by linarith)
  · have he : x = x*v-(w-r)*x := by rw [sub_mul, h, hrx]; abel
    have hh := norm_sub_le (x*v) ((w-r)*x)
    rw [← he] at hh
    have h₂ := (norm_mul_le x v).trans (mul_le_mul_of_nonneg_left hu hn)
    have h₃ := (norm_mul_le (w-r) x).trans (mul_le_mul_of_nonneg_right hv hn)
    exact norm_eq_zero.mp (by linarith)
lemma inter_mul {U a b c d : R} (h₁ : U*a=b*U) (h₂ : U*c=d*U) : U*(a*c)=(b*d)*U := by
  calc
    _ = (U*a)*c := (mul_assoc _ _ _).symm
    _ = b*(U*c) := by rw [h₁, mul_assoc]
    _ = _ := by rw [h₂, mul_assoc]
end
lemma projection_line {n : ℕ} {q : Op K} (hq : IsIdempotentElem q) (h : ‖q-cut n‖ ≤ 1/50) :
    q (e n) ≠ 0 ∧ ∀ v, q v = v → ∃ c : ℂ, v = c • q (e n) := by
  have hfix v : q (q v) = q v := DFunLike.congr_fun hq.eq v
  have ht (v : K) (h₁ : q v = v) (h₂ : cut n v = 0) : v = 0 := by
    have hh := (q-cut n).le_opNorm v
    simp only [sub_apply, h₁, h₂, sub_zero] at hh
    have hu := mul_le_mul_of_nonneg_right h (norm_nonneg v)
    exact norm_eq_zero.mp (by linarith [norm_nonneg v])
  have hqf : out n (q (e n)) ≠ 0 := by
    intro hz
    have h0 := ht (q (e n)) (hfix _) (by rw [cut_line, hz, zero_smul])
    have hh := (q-cut n).le_opNorm (e n)
    change ‖q (e n) - cut n (e n)‖ ≤ _ at hh
    rw [h0, cut_e, zero_sub, norm_neg, norm_e, mul_one] at hh
    linarith
  refine ⟨fun h0 => hqf (by simp [h0]), fun v hv => ?_⟩
  let c := out n v / out n (q (e n))
  have hc : c * out n (q (e n)) = out n v := div_mul_cancel₀ _ hqf
  have h0 : v - c • q (e n) = 0 := ht _ (by simp [hv, hfix]) (by rw [cut_line]; simp only [map_sub, map_smul, smul_eq_mul, hc, sub_self, zero_smul])
  exact ⟨c, sub_eq_zero.mp h0⟩
lemma bit_dist {b : Bits.{u}} {n : ℕ} {Q D : Op K} (hq : IsStarProjection Q)
    (hQ : ‖Q-cut n‖ ≤ 1/50) (hD : ‖D-B0 b‖ ≤ 1/1000) :
    if b.down n = true then ‖Q*D*Q-Q‖ ≤ 1/3 else ‖Q*D*Q‖ ≤ 1/3 := by
  have hB := (mask_proj (fun n => b.down n = true)).norm_le
  change ‖B0 b‖ ≤ 1 at hB
  have hDn := norm_add_le (D-B0 b) (B0 b)
  rw [sub_add_cancel] at hDn
  have hh := sandwich hq.norm_le (cut_proj n).norm_le hQ hQ (show ‖D‖ ≤ 5 by linarith)
    (show ‖B0 b‖ ≤ 4 by linarith) hD
  rw [bit_sandwich] at hh
  by_cases hbit : b.down n = true
  · rw [if_pos hbit] at hh ⊢
    have ht := norm_add_le (Q*D*Q-cut n) (cut n-Q)
    rw [sub_add_sub_cancel, norm_sub_rev (cut n) Q] at ht
    linarith
  · rw [if_neg hbit, sub_zero] at hh
    rw [if_neg hbit]
    linarith
lemma separate {b c : Bits.{u}} (hbc : b ≠ c) (U V W D F : Op K) (Q R : ℕ → Op K)
    (hQ : ∀ n, IsStarProjection (Q n)) (hR : ∀ n, IsStarProjection (R n))
    (hnQ : ∀ n, ‖Q n-cut n‖ ≤ 1/50) (hnR : ∀ n, ‖R n-cut n‖ ≤ 1/50)
    (hW : ‖W-A0‖ ≤ 1/1000) (hD : ‖D-B0 b‖ ≤ 1/1000) (hF : ‖F-B0 c‖ ≤ 1/1000)
    (hU : ∀ n, U*Q n=R n*U) (hE : U*V=W*U) (hT : U*D=F*U) : U*Q 0=0 := by
  have hq (n : ℕ) : Q n*Q n=Q n := (hQ n).isIdempotentElem.eq
  have hr (n : ℕ) : R n*R n=R n := (hR n).isIdempotentElem.eq
  have hleft (n : ℕ) : (U*Q n)*Q n=U*Q n := by rw [mul_assoc,hq]
  have hright (n : ℕ) : R n*(U*Q n)=U*Q n := by rw [← mul_assoc, ← hU n, hleft]
  obtain ⟨k,hk⟩ : ∃ k, b.down k ≠ c.down k := by
    by_contra! h
    exact hbc (ULift.ext _ _ (funext h))
  have hzero : U*Q k=0 := by
    have hb := bit_dist (hQ k) (hnQ k) hD
    have hc := bit_dist (hR k) (hnR k) hF
    have hh := inter_mul (inter_mul (hU k) hT) (hU k)
    have he : (U*Q k)*(Q k*D*Q k) = (R k*F*R k)*(U*Q k) := by
      calc
        _ = U*(Q k*Q k)*D*Q k := by noncomm_ring
        _ = U*Q k*D*Q k := by rw [hq]
        _ = U*Q k*D*(Q k*Q k) := by rw [hq]
        _ = (U*(Q k*D*Q k))*Q k := by noncomm_ring
        _ = _ := by rw [hh, mul_assoc (R k*F*R k)]
    refine kill (hleft k) (hright k) he ?_
    cases hkb : b.down k <;> cases hkc : c.down k
    · exact False.elim (hk (hkb.trans hkc.symm))
    · exact Or.inr ⟨by simpa [hkb] using hb, by simpa [hkc] using hc⟩
    · exact Or.inl ⟨by simpa [hkb] using hb, by simpa [hkc] using hc⟩
    · exact False.elim (hk (hkb.trans hkc.symm))
  have hprev (n : ℕ) (ht : U*Q (n+1)=0) : U*Q n=0 := by
    let Z := R (n+1)*W*R n
    have hz : ‖Z - cut (n+1)*A0*cut n‖ ≤ 1/4 := by
      have hWn := norm_add_le (W-A0) A0
      rw [sub_add_cancel] at hWn
      exact sandwich (hR n).norm_le (cut_proj (n+1)).norm_le (hnR n) (hnR (n+1))
        (by linarith [A0_norm]) A0_norm hW
    have hzn : Z (e n) ≠ 0 := by
      intro he
      have hh := (Z-cut (n+1)*A0*cut n).le_opNorm (e n)
      change ‖Z (e n) - cut (n+1) (A0 (cut n (e n)))‖ ≤ _ at hh
      simp only [he, cut_e, A0_edge, zero_sub, norm_neg, norm_e, mul_one] at hh
      linarith
    have hZ : Z*(U*Q n)=0 := by
      have hZ' : U*(Q (n+1)*V*Q n) = Z*U := inter_mul (inter_mul (hU (n+1)) hE) (hU n)
      calc
        _ = (Z*U)*Q n := (mul_assoc _ _ _).symm
        _ = (U*(Q (n+1)*V*Q n))*Q n := congrArg (fun v => v*Q n) hZ'.symm
        _ = (U*Q (n+1))*V*(Q n*Q n) := by noncomm_ring
        _ = 0 := by simp only [ht, zero_mul]
    have heZ : Z*R n=Z := by unfold Z; rw [mul_assoc (R (n+1)*W), hr]
    ext1 v
    change U (Q n v)=0
    have huv : R n (U (Q n v)) = U (Q n v) := DFunLike.congr_fun (hright n) v
    obtain ⟨a,ha⟩ := (projection_line (hR n).isIdempotentElem (hnR n)).2 _ huv
    have hc : Z (U (Q n v)) = 0 := DFunLike.congr_fun hZ v
    rw [ha, map_smul, show Z (R n (e n)) = Z (e n) from DFunLike.congr_fun heZ _] at hc
    exact ha.trans (by rw [(smul_eq_zero.mp hc).resolve_right hzn, zero_smul])
  have hall : ∀ n, U*Q n = 0 → U*Q 0=0 := by
    intro n
    induction n with
    | zero => exact id
    | succ n ih => exact fun h => ih (hprev n h)
  exact hall k hzero
lemma not_count_bits : ¬ Countable Bits.{u} := by
  intro h
  letI := h
  obtain ⟨f,hf⟩ := exists_surjective_nat Bits.{u}
  obtain ⟨n,hn⟩ := hf (ULift.up (fun k => !(f k).down k))
  have hh := congrArg (fun b : Bits.{u} => b.down n) hn
  change (f n).down n = !(f n).down n at hh
  cases h' : (f n).down n <;> simp [h'] at hh

set_option maxHeartbeats 3000000 in
lemma no_approx (N : VonNeumannAlgebra H.{u})
    (hN : N.toStarSubalgebra ≤ (ambient (I:=Bits.{u}) (E:=K)).toStarSubalgebra)
    (hc : OMA.S_mo_243711.CountablyDecomposable N) (y : ℕ → Op H.{u})
    (hy : ∀ n, y n ∈ N.toStarSubalgebra ∧ ‖X n - y n‖ ≤ 1/100000) : False := by
  classical
  let Y n := symm (y n)
  have hY n : Y n ∈ N.toStarSubalgebra := rmem N (add_mem (hy n).1 (star_mem (hy n).1)) _
  have hnY n : ‖Y n-X n‖ ≤ 1/100000 := (symm_err _ _ ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (X_nonneg n)).isSelfAdjoint).trans
    (by rw [norm_sub_rev]; exact (hy n).2)
  let a : Op H.{u} := (8:ℝ) • (Y 1-Y 0)
  let b : Op H.{u} := (8:ℝ) • Y 0
  let r (n : ℕ) : Op H.{u} := (4:ℝ) • (Y (n+3)-Y (n+2))
  let q n := roundOp (r n)
  have ha : a ∈ N.toStarSubalgebra := rmem N (sub_mem (hY 1) (hY 0)) _
  have hb : b ∈ N.toStarSubalgebra := rmem N (hY 0) _
  have hq n : q n ∈ N.toStarSubalgebra := roundOp_mem N (rmem N (sub_mem (hY (n+3)) (hY (n+2))) 4)
  have han : ‖a-A‖ ≤ 1/1000 := by
    have h : (8:ℝ) • (X 1-X 0) = A.{u} := by
      change (8:ℝ) • ((1/8:ℝ) • B + (1/8:ℝ) • A - (1/8:ℝ) • B) = _
      rw [add_comm, add_sub_cancel_right, smul_smul, show (8:ℝ)*(1/8)=1 by norm_num, one_smul]
    have ht : ‖a-(8:ℝ) • (X 1-X 0)‖ ≤ 8*(1/100000+1/100000) :=
      scale_err _ _ 8 _ (by norm_num) (sub_bound (hnY 1) (hnY 0))
    rw [h] at ht
    exact ht.trans (by norm_num)
  have hbn : ‖b-B‖ ≤ 1/1000 := by
    have h : (8:ℝ) • X 0 = B.{u} := by
      change (8:ℝ) • ((1/8:ℝ) • B) = _
      rw [smul_smul, show (8:ℝ)*(1/8)=1 by norm_num, one_smul]
    have ht : ‖b-(8:ℝ) • X 0‖ ≤ 8*(1/100000) := scale_err _ _ 8 _ (by norm_num) (hnY 0)
    rw [h] at ht
    exact ht.trans (by norm_num)
  have hqr n : IsStarProjection (q n) ∧ ‖q n-p n‖ ≤ 1/50 := by
    apply roundOp_proj (p_proj n)
    · exact rsub_sa (symm_sa (y (n+3))) (symm_sa (y (n+2))) 4
    · have h : (4:ℝ) • (X (n+3)-X (n+2)) = p.{u} n := by
        rw [X_diff, smul_smul, show (4:ℝ)*(1/4)=1 by norm_num, one_smul]
      have ht : ‖r n - (4:ℝ) • (X (n+3)-X (n+2))‖ ≤ 4*(1/100000+1/100000) :=
        scale_err _ _ 4 _ (by norm_num) (sub_bound (hnY (n+3)) (hnY (n+2)))
      rw [h] at ht
      exact ht.trans (by norm_num)
  let Q (i : Bits.{u}) n := compo (q n) i i
  have hQp (i : Bits.{u}) (n : ℕ) : IsStarProjection (Q i n) := by
    refine ⟨?_,?_⟩
    · change compo (q n) i i * compo (q n) i i = compo (q n) i i
      rw [← compo_right _ _ (hN (hq n)) i i, (hqr n).1.isIdempotentElem.eq]
    · change star (compo (q n) i i) = compo (q n) i i
      rw [compo_star, (hqr n).1.isSelfAdjoint.star_eq]
  have hQn (i : Bits.{u}) (n : ℕ) : ‖Q i n-cut n‖ ≤ 1/50 := by
    have ht := (compo_le (q n-p n) i i).trans (hqr n).2
    rwa [compo_sub, show compo (p n) i i = cut n from compo_block _ _ _ _ _] at ht
  have hAn (i : Bits.{u}) : ‖compo a i i - A0‖ ≤ 1/1000 := by
    have ht := (compo_le (a-A) i i).trans han
    rwa [compo_sub, compo_A] at ht
  have hBn (i : Bits.{u}) : ‖compo b i i - B0 i‖ ≤ 1/1000 := by
    have ht := (compo_le (b-B) i i).trans hbn
    rwa [compo_sub, show compo B i i = B0 i from compo_block _ _ _ _ _] at ht
  have inter (z : Op H.{u}) (hz : z ∈ N.commutant) {t : Op H.{u}} (ht : t ∈ N.toStarSubalgebra) (i j : Bits.{u}) :
      compo z i j * compo t j j = compo t i i * compo z i j := by
    rw [← compo_right _ _ (hN ht), ← compo_left _ _ (hN ht), VonNeumannAlgebra.mem_commutant_iff.mp hz t ht]
  have off (z : Op H.{u}) (hz : z ∈ N.commutant) (i j : Bits.{u}) (hij : i ≠ j) : compo z i j * Q j 0 = 0 :=
    separate (Ne.symm hij) (compo z i j) _ _ _ _ _ _ (hQp j) (hQp i) (hQn j) (hQn i) (hAn i) (hBn j) (hBn i)
      (fun n => inter z hz (hq n) i j) (inter z hz ha i j) (inter z hz hb i j)
  let g (i : Bits.{u}) : Op H.{u} := cut i * q 0
  have hgmem (i : Bits.{u}) : g i ∈ N.toStarSubalgebra := by
    change g i ∈ N
    rw [← N.commutant_commutant]
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro z hz
    apply compo_ext
    intro k j
    have hm : cut i*q 0 ∈ (ambient (I:=Bits.{u}) (E:=K)).toStarSubalgebra := mul_mem (cut_mem i) (hN (hq 0))
    change compo (z*(cut i*q 0)) k j = compo ((cut i*q 0)*z) k j
    rw [compo_right _ _ hm, compo_left _ _ hm, compo_left _ _ (cut_mem i), compo_left _ _ (cut_mem i)]
    by_cases hk : k=i <;> by_cases hj : j=i
    · subst k; subst j
      simp only [compo_cut_same, one_mul]
      exact inter z hz (hq 0) _ _
    · subst k
      simp only [compo_cut_other hj, compo_cut_same, one_mul, zero_mul, mul_zero]
      rw [← inter z hz (hq 0), off z hz _ _ (Ne.symm hj)]
    · subst j
      simp only [compo_cut_other hk, compo_cut_same, one_mul, zero_mul]
      exact off z hz _ _ hk
    · simp only [compo_cut_other hk, compo_cut_other hj, zero_mul, mul_zero]
  have hgp (i : Bits.{u}) : IsStarProjection (g i) := (cut_proj i).mul (hqr 0).1 (ambient_iff.mp (hN (hq 0)) i)
  have hgn (i : Bits.{u}) : g i ≠ 0 := by
    intro hz
    have hh : compo (g i) i i = Q i 0 := by
      change compo (cut i*q 0) i i = _
      rw [compo_left _ _ (cut_mem i), compo_cut_same, one_mul]
    have he := DFunLike.congr_fun hh (e 0)
    change compo (g i) i i (e 0) = Q i 0 (e 0) at he
    rw [hz, compo_apply, zero_apply, map_zero] at he
    exact (projection_line (hQp i 0).isIdempotentElem (hQn i 0)).1 he.symm
  have hgo {i j : Bits.{u}} (hij : i ≠ j) : g i * g j = 0 := by
    change (cut i*q 0)*(cut j*q 0)=0
    calc
      _ = cut i*(q 0*cut j)*q 0 := by noncomm_ring
      _ = (cut i*cut j)*(q 0*q 0) := by rw [← (ambient_iff.mp (hN (hq 0)) j).eq]; noncomm_ring
      _ = _ := by rw [cuts_ortho hij, zero_mul]
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have ht := hgo hne
    rw [← hij, (hgp i).isIdempotentElem.eq] at ht
    exact hgn i ht
  have hcount := hc (Set.range g) (by rintro _ ⟨i,rfl⟩; exact ⟨hgmem i,hgp i,hgn i⟩)
    (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h; exact hgo (fun he => h (congrArg g he)))
  letI : Countable (Set.range g) := hcount
  exact not_count_bits (Function.Injective.countable (f := fun i => (⟨g i,Set.mem_range_self i⟩ : Set.range g))
    (fun i j h => hinj (congrArg Subtype.val h)))
end OMA.Q

open Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243711.main) := by
  intro h
  have hw (v w : OMA.Q.H.{0}) : Tendsto (fun n => inner ℂ (OMA.Q.X n v) w) atTop (𝓝 (inner ℂ v w)) :=
    (OMA.Q.X_limit v).inner (tendsto_const_nhds (x := w))
  obtain ⟨N, hN, hc, y, hm, hn⟩ := h OMA.Q.H.{0} OMA.Q.ambient OMA.Q.X OMA.Q.X_mem OMA.Q.X_nonneg OMA.Q.X_mono hw (1/100000) (by norm_num)
  exact OMA.Q.no_approx N hN hc y (fun n => ⟨hm n, hn n⟩)
