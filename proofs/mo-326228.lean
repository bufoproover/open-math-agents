import OMAStatements.S_mo_326228

namespace OMA.S_mo_326228
open scoped Matrix.Norms.Elementwise BigOperators ContDiff RealInnerProductSpace Topology
open Matrix InnerProductSpace Filter
variable {n : ℕ}

lemma gsOpen : IsOpen (glSet n) := by
  have h : Continuous (Matrix.det : Mat n → ℝ) := by fun_prop
  simpa only [glSet, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Set.preimage, Set.mem_compl_iff, Set.mem_singleton_iff] using
    (isClosed_singleton (x := (0 : ℝ))).isOpen_compl.preimage h

abbrev gsE (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def gsCols (A : Mat n) (j : Fin n) : gsE n := WithLp.toLp 2 (A.col j)

lemma gsLI {A : Mat n} (h : A ∈ glSet n) : LinearIndependent ℝ (gsCols A) := by
  exact (Matrix.linearIndependent_cols_of_isUnit h).map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap (LinearEquiv.ker _)

lemma gsColSmooth (j : Fin n) : ContDiff ℝ ∞ (fun A : Mat n => gsCols A j) := by
  change ContDiff ℝ ∞ ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm ∘ (fun A : Mat n => A.col j))
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ ∞ (fun A : Mat n => A i j)
  fun_prop

lemma gsRawSmooth (j : Fin n) : ContDiffOn ℝ ∞ (fun A : Mat n => gramSchmidt ℝ (gsCols A) j) (glSet n) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have he (A : Mat n) : gramSchmidt ℝ (gsCols A) j = gsCols A j - ∑ i ∈ Finset.Iio j,
        (⟪gramSchmidt ℝ (gsCols A) i, gsCols A j⟫_ℝ / ‖gramSchmidt ℝ (gsCols A) i‖ ^ 2) • gramSchmidt ℝ (gsCols A) i := by
      have h := gramSchmidt_def'' ℝ (gsCols A) j
      rw [← sub_eq_iff_eq_add] at h
      exact h.symm
    simp_rw [he]
    apply (gsColSmooth j).contDiffOn.sub
    apply ContDiffOn.sum
    intro i hi
    have h := ih i (Finset.mem_Iio.mp hi)
    have hs : ContDiffOn ℝ ∞ (fun A : Mat n => ‖gramSchmidt ℝ (gsCols A) i‖ ^ 2) (glSet n) := by
      simp_rw [← real_inner_self_eq_norm_sq]
      exact h.inner ℝ h
    exact ((h.inner ℝ (gsColSmooth j).contDiffOn).div hs fun A hA =>
      pow_ne_zero _ (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i (gsLI hA)))).smul h

lemma gsSmooth : ContDiffOn ℝ ∞ (gramSchmidtMatrix : Mat n → Mat n) (glSet n) := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  have h := gsRawSmooth (n := n) j
  have hn : ContDiffOn ℝ ∞ (fun A : Mat n => ‖gramSchmidt ℝ (gsCols A) j‖) (glSet n) :=
    h.norm ℝ (fun A hA => gramSchmidt_ne_zero j (gsLI hA))
  have hq : ContDiffOn ℝ ∞ (fun A : Mat n => gramSchmidtNormed ℝ (gsCols A) j) (glSet n) :=
    (hn.inv (fun A hA => norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j (gsLI hA)))).smul h
  have hh : ContDiff ℝ ∞ (fun x : gsE n => x.ofLp i) := by
    change ContDiff ℝ ∞ (fun x : gsE n => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ) x) i)
    fun_prop
  exact hh.comp_contDiffOn hq

lemma gsInner (A B : Mat n) (i j : Fin n) : (A.transpose * B) i j = ⟪gsCols A i, gsCols B j⟫_ℝ := by
  simp [Matrix.mul_apply, PiLp.inner_apply, gsCols, Matrix.col_apply, mul_comm]

lemma gsQCol (A : Mat n) (j : Fin n) : gsCols (gramSchmidtMatrix A) j = gramSchmidtNormed ℝ (gsCols A) j := by
  apply (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).injective
  rfl

lemma gsQtQ {A : Mat n} (ha : A ∈ glSet n) : (gramSchmidtMatrix A).transpose * gramSchmidtMatrix A = 1 := by
  have h := (orthonormal_iff_ite.mp (gramSchmidtNormed_orthonormal (gsLI ha)))
  ext i j
  rw [gsInner, gsQCol, gsQCol]
  simpa [Matrix.one_apply] using h i j

lemma gsMaps : Set.MapsTo (gramSchmidtMatrix : Mat n → Mat n) (glSet n) (oSet n) := by
  intro A hA
  exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr (gsQtQ hA)

lemma gsQQt {A : Mat n} (ha : A ∈ glSet n) : gramSchmidtMatrix A * (gramSchmidtMatrix A).transpose = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp (gsMaps ha)

noncomputable def gsR (A : Mat n) : Mat n := (gramSchmidtMatrix A).transpose * A

lemma gsRUpper (A : Mat n) : (gsR A).BlockTriangular id := by
  intro i j hij
  change j < i at hij
  rw [gsR, gsInner, gsQCol, gramSchmidtNormed, real_inner_smul_left,
    gramSchmidt_inv_triangular ℝ (gsCols A) hij, mul_zero]

lemma gsRSmooth : ContDiffOn ℝ ∞ (gsR : Mat n → Mat n) (glSet n) := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  simp only [gsR, Matrix.mul_apply, Matrix.transpose_apply]
  have h : ∀ k l, ContDiffOn ℝ ∞ (fun A : Mat n => gramSchmidtMatrix A k l) (glSet n) :=
    fun k l => contDiffOn_pi.mp (contDiffOn_pi.mp gsSmooth k) l
  fun_prop

lemma gsQR {A : Mat n} (hA : A ∈ glSet n) : gramSchmidtMatrix A * gsR A = A := by
  rw [gsR, ← Matrix.mul_assoc, gsQQt hA, one_mul]

lemma gsRUnit {A : Mat n} (hA : A ∈ glSet n) : IsUnit (gsR A) :=
  ((Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse (gsQtQ hA))).mul hA

lemma gsQOne : gramSchmidtMatrix (1 : Mat n) = 1 := by
  have h (i j : Fin n) : ⟪gsCols (1 : Mat n) i, gsCols 1 j⟫_ℝ = (1 : Mat n) i j := by
    rw [← gsInner, transpose_one, one_mul]
  have hO : Pairwise (fun i j => ⟪gsCols (1 : Mat n) i, gsCols 1 j⟫_ℝ = 0) := by
    intro i j hij
    simp [h, hij]
  have hN (j : Fin n) : ‖gsCols (1 : Mat n) j‖ = 1 := by
    have he := real_inner_self_eq_norm_sq (gsCols (1 : Mat n) j)
    rw [h, Matrix.one_apply_eq] at he
    nlinarith [norm_nonneg (gsCols (1 : Mat n) j)]
  ext i j
  change (gsCols (gramSchmidtMatrix (1 : Mat n)) j).ofLp i = (1 : Mat n) i j
  rw [gsQCol, gramSchmidtNormed, gramSchmidt_of_orthogonal ℝ hO, hN]
  change ((1 : ℝ)⁻¹ • gsCols (1 : Mat n) j).ofLp i = (1 : Mat n) i j
  rw [inv_one, one_smul]
  rfl

noncomputable def gsAt (i j : Fin n) : Mat n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → ℝ))

@[local simp] lemma gsAtApply (i j : Fin n) (U : Mat n) : gsAt i j U = U i j := rfl

lemma gsDEntry {f : Mat n → Mat n} {A : Mat n} {D : Mat n →L[ℝ] Mat n}
    (h : HasFDerivAt f D A) (i j : Fin n) :
    HasFDerivAt (fun P => f P i j) ((gsAt i j).comp D) A :=
  (gsAt i j).hasFDerivAt.comp A h

noncomputable def gsDMulCL (F G : Mat n) (D E : Mat n →L[ℝ] Mat n) (i j : Fin n) : Mat n →L[ℝ] ℝ :=
  ∑ l : Fin n, (G l j • (gsAt i l).comp D + F i l • (gsAt l j).comp E)

lemma gsDMul {f g : Mat n → Mat n} {A : Mat n} {D E : Mat n →L[ℝ] Mat n}
    (h : HasFDerivAt f D A) (k : HasFDerivAt g E A) (i j : Fin n) :
    HasFDerivAt (fun P => (f P * g P) i j) (gsDMulCL (f A) (g A) D E i j) A := by
  simp only [Matrix.mul_apply, gsDMulCL]
  apply HasFDerivAt.fun_sum
  intro l _
  first | exact (gsDEntry h i l).mul (gsDEntry k l j) | rw [add_comm]; exact (gsDEntry h i l).mul (gsDEntry k l j)

lemma gsDMulApply (F G U : Mat n) (D E : Mat n →L[ℝ] Mat n) (i j : Fin n) :
    gsDMulCL F G D E i j U = (D U * G + F * E U) i j := by
  simp [gsDMulCL, Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, mul_comm (G _ _)]

noncomputable def gsTr : Mat n →L[ℝ] Mat n := ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j => gsAt j i

lemma gsTransposeD {f : Mat n → Mat n} {A : Mat n} {D : Mat n →L[ℝ] Mat n}
    (h : HasFDerivAt f D A) : HasFDerivAt (fun P => (f P).transpose) (gsTr.comp D) A :=
  gsTr.hasFDerivAt.comp A h

lemma gsDiffer {f : Mat n → Mat n} {A : Mat n} (hA : A ∈ glSet n)
    (hf : ContDiffOn ℝ ∞ f (glSet n)) : HasFDerivAt f (fderiv ℝ f A) A :=
  ((hf.contDiffAt (gsOpen.mem_nhds hA)).differentiableAt (by simp)).hasFDerivAt

lemma gsDRZero {A U : Mat n} (hA : A ∈ glSet n) :
    (fderiv ℝ gsR A U).BlockTriangular id := by
  intro i j hij
  have hd := gsDEntry (gsDiffer hA gsRSmooth) i j
  have hz : (fun P => gsR P i j) =ᶠ[𝓝 A] fun _ => (0 : ℝ) :=
    Filter.Eventually.of_forall (fun P => gsRUpper P hij)
  have hh := hd.unique ((hasFDerivAt_const (0 : ℝ) A).congr_of_eventuallyEq hz)
  exact congrArg (fun e : Mat n →L[ℝ] ℝ => e U) hh

lemma gsDTangent {A U : Mat n} (hA : A ∈ glSet n) :
    orthogonalTangent (gramSchmidtMatrix A) (fderiv ℝ gramSchmidtMatrix A U) := by
  have hd := gsDiffer hA gsSmooth
  have he : (fderiv ℝ gramSchmidtMatrix A U).transpose * gramSchmidtMatrix A +
      (gramSchmidtMatrix A).transpose * fderiv ℝ gramSchmidtMatrix A U = 0 := by
    ext i j
    have hh := gsDMul (gsTransposeD hd) hd i j
    have hm : ∀ᶠ P in 𝓝 A, P ∈ glSet n := gsOpen.mem_nhds hA
    have hz : (fun P => ((gramSchmidtMatrix P).transpose * gramSchmidtMatrix P) i j) =ᶠ[𝓝 A]
        fun _ => (1 : Mat n) i j := hm.mono (fun P ht => congr_fun (congr_fun (gsQtQ ht) i) j)
    have hh' := hh.unique ((hasFDerivAt_const ((1 : Mat n) i j) A).congr_of_eventuallyEq hz)
    have hh'' := congrArg (fun e : Mat n →L[ℝ] ℝ => e U) hh'
    rw [gsDMulApply] at hh''
    exact hh''
  simpa only [orthogonalTangent, transpose_mul, transpose_transpose] using eq_neg_of_add_eq_zero_left he

lemma gsDQR {A U : Mat n} (hA : A ∈ glSet n) :
    U = fderiv ℝ gramSchmidtMatrix A U * gsR A + gramSchmidtMatrix A * fderiv ℝ gsR A U := by
  ext i j
  have hd := gsDMul (gsDiffer hA gsSmooth) (gsDiffer hA gsRSmooth) i j
  have hm : ∀ᶠ P in 𝓝 A, P ∈ glSet n := gsOpen.mem_nhds hA
  have hz : (fun P => (gramSchmidtMatrix P * gsR P) i j) =ᶠ[𝓝 A] fun P => P i j :=
    hm.mono (fun P ht => congr_fun (congr_fun (gsQR ht) i) j)
  have hh := (hd.congr_of_eventuallyEq hz.symm).unique (gsAt i j).hasFDerivAt
  have hh' := congrArg (fun e : Mat n →L[ℝ] ℝ => e U) hh
  rw [gsDMulApply] at hh'
  exact hh'.symm

lemma gsSkewUpper {S : Mat n} (hs : S.transpose = -S) (ht : S.BlockTriangular id) : S = 0 := by
  ext i j
  have he (i j : Fin n) : S j i = - S i j := congr_fun (congr_fun hs i) j
  rcases lt_trichotomy j i with hij | rfl | hij
  · exact ht hij
  · have hh := he j j
    change S j j = 0
    linarith
  · have hh := he j i
    rw [ht hij] at hh
    simpa using hh

lemma gsUnique {Q R U V W V' W' : Mat n}
    (hQ : Q.transpose * Q = 1) (hQ' : Q * Q.transpose = 1) (hR : IsUnit R)
    (hRu : R.BlockTriangular id) (hV : orthogonalTangent Q V) (hV' : orthogonalTangent Q V')
    (hW : W.BlockTriangular id) (hW' : W'.BlockTriangular id)
    (he : U = V * R + Q * W) (he' : U = V' * R + Q * W') : V = V' ∧ W = W' := by
  let X := Q.transpose * (V - V')
  have hX : X.transpose = -X := by
    simp only [X, Matrix.mul_sub, transpose_sub, orthogonalTangent] at hV hV' ⊢
    rw [hV, hV']
    abel
  have heq : X * R = W' - W := by
    have hh := congrArg (fun Z => Q.transpose * Z) (he.symm.trans he')
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, hQ, one_mul] at hh
    simp only [X, Matrix.mul_sub, Matrix.sub_mul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using hh)
  let := hR.invertible
  have hRi : R⁻¹.BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hRu
  have hXu : X.BlockTriangular id := by
    have hWu : (W' - W).BlockTriangular id := by
      intro i j hij
      simp [Matrix.sub_apply, hW hij, hW' hij]
    have hh := hWu.mul hRi
    rwa [← heq, Matrix.mul_inv_cancel_right_of_invertible] at hh
  have hz := gsSkewUpper hX hXu
  have hv : V = V' := by
    have hh := congrArg (fun Z => Q * Z) hz
    change Q * (Q.transpose * (V - V')) = Q * 0 at hh
    simpa only [← Matrix.mul_assoc, hQ', one_mul, mul_zero, sub_eq_zero] using hh
  have hw : W' - W = 0 := by simpa only [hz, zero_mul] using heq.symm
  exact ⟨hv, (sub_eq_zero.mp hw).symm⟩

lemma gsSplit {A U V W : Mat n} (hA : A ∈ glSet n)
    (hV : orthogonalTangent (gramSchmidtMatrix A) V) (hW : W.BlockTriangular id)
    (he : U = V * gsR A + gramSchmidtMatrix A * W) :
    fderiv ℝ gramSchmidtMatrix A U = V ∧ fderiv ℝ gsR A U = W :=
  gsUnique (gsQtQ hA) (gsQQt hA) (gsRUnit hA) (gsRUpper A) (gsDTangent hA) hV (gsDRZero hA) hW (gsDQR hA) he

lemma gsRange {A : Mat n} (hA : A ∈ glSet n) :
    Set.range (⇑(fderiv ℝ gramSchmidtMatrix A)) = {V | orthogonalTangent (gramSchmidtMatrix A) V} := by
  ext V
  constructor
  · rintro ⟨U, rfl⟩
    exact gsDTangent hA
  · intro hV
    refine ⟨V * gsR A, (gsSplit hA hV (W := 0) (fun _ _ _ => rfl) ?_).1⟩
    simp

noncomputable def gsF (U V : Mat n) : ℝ := ∑ p : Fin n × Fin n, U p.1 p.2 * V p.1 p.2

lemma gsFTrace (U V : Mat n) : gsF U V = Matrix.trace (U * V.transpose) := by
  rw [gsF, Fintype.sum_prod_type]
  rfl

lemma gsFPos {U : Mat n} (hu : U ≠ 0) : 0 < gsF U U := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, U i j ≠ 0 := by
    by_contra! h
    exact hu (Matrix.ext h)
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨(i,j), Finset.mem_univ _, mul_self_pos.mpr hij⟩

lemma gsFNonneg (U : Mat n) : 0 ≤ gsF U U := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma gsFComm (U V : Mat n) : gsF U V = gsF V U := by simp [gsF, mul_comm]

@[local simp] lemma gsFZero (U : Mat n) : gsF U 0 = 0 := by simp [gsF]

lemma gsFSub (U V W : Mat n) : gsF (U - V) W = gsF U W - gsF V W := by
  simp [gsF, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma gsFSingle (i j : Fin n) (V : Mat n) : gsF (Matrix.single i j 1) V = V i j := by
  classical
  unfold gsF
  rw [Finset.sum_eq_single (i,j)]
  · simp
  · intro p _ hp
    have h : ¬(i = p.1 ∧ j = p.2) := by
      rintro ⟨h1,h2⟩
      exact hp (Prod.ext h1.symm h2.symm)
    simp [Matrix.single_apply_of_ne _ _ _ _ _ h]
  · simp

noncomputable def gsBasis (p : Fin n × Fin n) : Mat n := Matrix.single p.1 p.2 1

lemma gsBasisExp (U : Mat n) : (∑ p : Fin n × Fin n, U p.1 p.2 • gsBasis p) = U := by
  rw [Fintype.sum_prod_type]
  simpa [gsBasis, Matrix.smul_single] using (Matrix.matrix_eq_sum_single U).symm

lemma gsFCoeff (L : Mat n →L[ℝ] Mat n) (U V : Mat n) :
    gsF (L U) (L V) = ∑ i : Fin n × Fin n, ∑ j : Fin n × Fin n,
      gsF (L (gsBasis i)) (L (gsBasis j)) * U i.1 i.2 * V j.1 j.2 := by
  classical
  have h (W : Mat n) (p : Fin n × Fin n) : L W p.1 p.2 = ∑ i : Fin n × Fin n,
      W i.1 i.2 * L (gsBasis i) p.1 p.2 := by
    conv_lhs => rw [← gsBasisExp W]
    simp [Matrix.sum_apply, Matrix.smul_apply]
  calc
    gsF (L U) (L V) = ∑ p : Fin n × Fin n,
        (∑ i : Fin n × Fin n, U i.1 i.2 * L (gsBasis i) p.1 p.2) *
        (∑ j : Fin n × Fin n, V j.1 j.2 * L (gsBasis j) p.1 p.2) := by
      unfold gsF
      apply Finset.sum_congr rfl
      intro p _
      rw [h U p, h V p]
    _ = _ := by
      simp only [gsF, Finset.sum_mul]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro p _
      ring

lemma gsFCont {s : Set (Mat n)} {f g : Mat n → Mat n}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun P => gsF (f P) (g P)) s := by
  apply ContDiffOn.sum
  intro p _
  exact (contDiffOn_pi.mp (contDiffOn_pi.mp hf p.1) p.2).mul
    (contDiffOn_pi.mp (contDiffOn_pi.mp hg p.1) p.2)

lemma gsDSmooth {f : Mat n → Mat n} (hf : ContDiffOn ℝ ∞ f (glSet n)) (U : Mat n) :
    ContDiffOn ℝ ∞ (fun P => fderiv ℝ f P U) (glSet n) := by
  have h := (contDiffOn_infty_iff_fderiv_of_isOpen gsOpen).mp hf |>.2
  fun_prop

lemma gsMetric (s : Set (Mat n)) (t : Mat n → Mat n → Prop) (L K : Mat n → Mat n →L[ℝ] Mat n)
    (hs : IsOpen s) (hL : ∀ U, ContDiffOn ℝ ∞ (fun P => L P U) s)
    (hK : ∀ U, ContDiffOn ℝ ∞ (fun P => K P U) s)
    (hN : ∀ A ∈ s, ∀ U, L A U = 0 → K A U = 0 → U = 0) :
    IsSmoothMetricOn s t (fun A U V => gsF (L A U) (L A V) + gsF (K A U) (K A V)) := by
  intro A hA
  refine ⟨?_, ?_, s, (fun P => Matrix.of fun i j => gsF (L P (gsBasis i)) (L P (gsBasis j)) +
    gsF (K P (gsBasis i)) (K P (gsBasis j))), hs, hA, ?_, ?_⟩
  · intro U _ hu
    by_cases he : L A U = 0
    · exact add_pos_of_nonneg_of_pos (gsFNonneg _) (gsFPos fun hk => hu (hN A hA U he hk))
    · exact add_pos_of_pos_of_nonneg (gsFPos he) (gsFNonneg _)
  · intro U V _ _
    exact congrArg₂ (· + ·) (gsFComm (L A U) (L A V)) (gsFComm (K A U) (K A V))
  · intro i j
    exact (gsFCont (hL _) (hL _)).add (gsFCont (hK _) (hK _))
  · intro P _ U V _ _
    dsimp only [Matrix.of_apply]
    rw [gsFCoeff, gsFCoeff, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

lemma gsTargetMetric : IsSmoothMetricOn (oSet n) orthogonalTangent (fun _ => gsF) := by
  have h := gsMetric Set.univ (orthogonalTangent (n := n)) (fun _ => ContinuousLinearMap.id ℝ (Mat n))
    (fun _ => 0) isOpen_univ (fun U => contDiffOn_const) (fun U => contDiffOn_const)
    (fun A _ U h _ => h)
  intro A hA
  obtain ⟨hp, hc, W, B, hw, ha, hb, he⟩ := h A (Set.mem_univ A)
  exact ⟨by simpa using hp, by simpa using hc, W, B, hw, ha, hb,
    fun P hP U V hU hV => by simpa using he P ⟨Set.mem_univ _, hP.2⟩ U V hU hV⟩

noncomputable def gsMetricG : MetricValues n := fun A U V =>
  gsF (fderiv ℝ gramSchmidtMatrix A U) (fderiv ℝ gramSchmidtMatrix A V) +
    gsF (fderiv ℝ gsR A U) (fderiv ℝ gsR A V)

lemma gsNewMetric : IsSmoothMetricOn (glSet n) (fun _ _ => True) gsMetricG := by
  apply gsMetric _ _ _ _ gsOpen (gsDSmooth gsSmooth) (gsDSmooth gsRSmooth)
  intro A hA U hU hV
  simpa only [hU, hV, zero_mul, mul_zero, add_zero] using (gsDQR (U := U) hA)

lemma gsHorizontal {A U : Mat n} (hA : A ∈ glSet n)
    (h : ∀ Z, fderiv ℝ gramSchmidtMatrix A Z = 0 → gsMetricG A U Z = 0) :
    fderiv ℝ gsR A U = 0 := by
  let W := fderiv ℝ gsR A U
  let Z := gramSchmidtMatrix A * W
  have hZ := gsSplit (U := Z) (V := 0) (W := W) hA (by simp [orthogonalTangent]) (gsDRZero (U := U) hA) (by simp [Z])
  have he := h Z hZ.1
  change gsF (fderiv ℝ gramSchmidtMatrix A U) (fderiv ℝ gramSchmidtMatrix A Z) + gsF W (fderiv ℝ gsR A Z) = 0 at he
  rw [hZ.1, hZ.2, gsFZero, zero_add] at he
  by_contra hw
  exact (ne_of_gt (gsFPos hw)) he

lemma gsNewSub : GramSchmidtSubmersion (gsMetricG (n := n)) (fun _ => gsF) := by
  refine ⟨gsMaps, gsSmooth, fun A hA => ⟨gsRange hA, ?_⟩⟩
  intro U V hU hV
  change gsMetricG A U V = gsF (fderiv ℝ gramSchmidtMatrix A U) (fderiv ℝ gramSchmidtMatrix A V)
  simp [gsMetricG, gsHorizontal hA hV]

lemma gsSmallTangent (hn : n ≤ 1) {Q V : Mat n} (hq : Q * Q.transpose = 1)
    (hv : orthogonalTangent Q V) : V = 0 := by
  have hh : Q.transpose * V = 0 := by
    ext i j
    have he : i = j := Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
    subst j
    have h := congr_fun (congr_fun hv i) i
    change (Q.transpose * V) i i = - (Q.transpose * V) i i at h
    change (Q.transpose * V) i i = 0
    linarith
  have h := congrArg (fun Z => Q * Z) hh
  simpa only [← Matrix.mul_assoc, hq, one_mul, mul_zero] using h

lemma gsSmall (hn : n ≤ 1) : GramSchmidtSubmersion (leftFrobenius (n := n)) leftFrobenius := by
  refine ⟨gsMaps, gsSmooth, fun A hA => ⟨gsRange hA, ?_⟩⟩
  intro U V hU hV
  have hzero (W : Mat n) : fderiv ℝ gramSchmidtMatrix A W = 0 :=
    gsSmallTangent hn (gsQQt hA) (gsDTangent hA)
  have hz (W : Mat n) (hW : leftFrobenius A W W = 0) : W = 0 := by
    have hi : A⁻¹ * W = 0 := by
      by_contra h
      exact (ne_of_gt (gsFPos h)) ((gsFTrace _ _).trans hW)
    have hh := congrArg (fun X : Mat n => A * X) hi
    simpa only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA),
      one_mul, mul_zero] using hh
  have hu := hz U (hU U (hzero U))
  have hv := hz V (hV V (hzero V))
  change leftFrobenius A U V = leftFrobenius (gramSchmidtMatrix A)
    (fderiv ℝ gramSchmidtMatrix A U) (fderiv ℝ gramSchmidtMatrix A V)
  simp [hu, hv, leftFrobenius]

lemma gsCounter (hn : 1 < n) : ¬ GramSchmidtSubmersion (leftFrobenius (n := n)) leftFrobenius := by
  classical
  have hA : (1 : Mat n) ∈ glSet n := isUnit_one
  have hR : gsR (1 : Mat n) = 1 := by rw [gsR, gsQOne, transpose_one, one_mul]
  have hZ (Z : Mat n) (h : fderiv ℝ gramSchmidtMatrix (1 : Mat n) Z = 0) : Z.BlockTriangular id := by
    have he := gsDQR (U := Z) hA
    simp only [h, gsQOne, hR, zero_mul, one_mul, zero_add] at he
    rw [he]
    exact gsDRZero hA
  let i : Fin n := ⟨1, hn⟩
  let j : Fin n := ⟨0, by omega⟩
  have hij : j < i := by change 0 < 1; exact Nat.zero_lt_one
  have hne := hij.ne
  let U : Mat n := Matrix.single i j 1
  let S := U - U.transpose
  have hs : S.transpose = -S := by simp only [S, transpose_sub, transpose_transpose, neg_sub]
  have hw : U.transpose.BlockTriangular id := by
    intro a b hab
    change b < a at hab
    change Matrix.single i j 1 b a = 0
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl, rfl⟩
    exact lt_asymm hij hab
  have hd := (gsSplit (U := U) (V := S) hA (by simpa [gsQOne, orthogonalTangent] using hs) hw
    (by simp [gsQOne, hR, S])).1
  have hLeft (X Y : Mat n) : leftFrobenius (1 : Mat n) X Y = gsF X Y := by
    simp [leftFrobenius, gsFTrace]
  have hu (Z : Mat n) (hz : fderiv ℝ gramSchmidtMatrix (1 : Mat n) Z = 0) : leftFrobenius (1 : Mat n) U Z = 0 := by
    rw [hLeft]
    change gsF (Matrix.single i j 1) Z = 0
    rw [gsFSingle]
    exact hZ Z hz hij
  intro h
  have he := (h.2.2 1 hA).2 U U hu hu
  change leftFrobenius (1 : Mat n) U U = leftFrobenius (gramSchmidtMatrix (1 : Mat n))
    (fderiv ℝ gramSchmidtMatrix (1 : Mat n) U) (fderiv ℝ gramSchmidtMatrix (1 : Mat n) U) at he
  rw [gsQOne, hd, hLeft, hLeft] at he
  have hU : gsF U U = 1 := by simp [U, gsFSingle]
  have hT : U.transpose = Matrix.single j i 1 := by simp [U]
  have hUT : gsF U U.transpose = 0 := by simp [hT, U, gsFSingle, hne, Ne.symm hne]
  have hTT : gsF U.transpose U.transpose = 1 := by simp [hT, gsFSingle]
  have hTU := (gsFComm U.transpose U).trans hUT
  have hS : gsF S S = 2 := by
    simp only [S, gsFSub, gsFComm U (U - U.transpose), gsFComm U.transpose (U - U.transpose),
      hU, hUT, hTU, hTT]
    norm_num
  linarith

end OMA.S_mo_326228

open OMA.S_mo_326228

theorem OMA.solution : type_of% @OMA.S_mo_326228.main := by
  intro n
  refine ⟨⟨fun h => ?_, gsSmall⟩, fun _ => ⟨gsMetricG, (fun _ => gsF), gsNewMetric, gsTargetMetric, gsNewSub⟩⟩
  by_contra! hn
  exact gsCounter hn h
