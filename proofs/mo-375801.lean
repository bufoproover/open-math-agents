import OMAStatements.S_mo_375801
open Matrix Filter Complex OMA.S_mo_375801
open scoped Matrix Matrix.Norms.Operator Topology
namespace OMA.Curv
variable {g : ℕ}
abbrev Mat (g : ℕ) := Matrix (Fin g) (Fin g) ℂ
abbrev Vec (g : ℕ) := Fin g → ℂ

def base (u : Coordinates g) : Mat g :=
  Matrix.of fun i j => u (Sum.inl ⟨(min i j, max i j), le_trans (min_le_left i j) (le_max_left i j)⟩)
def fib (u : Coordinates g) : Vec g := fun i => u (Sum.inr i)
def pack (A : Mat g) (v : Vec g) : Coordinates g := Sum.elim (fun ij => A ij.val.1 ij.val.2) v
lemma base_sym (u : Coordinates g) : (base u)ᵀ = base u := by
  ext i j
  simp only [base, transpose_apply, of_apply, min_comm j i, max_comm j i]
lemma base_pack (A : Mat g) (h : Aᵀ = A) (v : Vec g) : base (pack A v) = A := by
  ext i j
  change A (min i j) (max i j) = A i j
  by_cases hij : i ≤ j
  · rw [min_eq_left hij, max_eq_right hij]
  · rw [min_eq_right (le_of_not_ge hij), max_eq_left (le_of_not_ge hij)]
    exact congr_fun (congr_fun h i) j
lemma fib_pack (A : Mat g) (v : Vec g) : fib (pack A v) = v := rfl
lemma pack_base_fib (u : Coordinates g) : pack (base u) (fib u) = u := by
  funext i
  cases i with
  | inl j =>
    obtain ⟨⟨a,b⟩,h⟩ := j
    change u (Sum.inl ⟨(min a b, max a b), _⟩) = u (Sum.inl ⟨(a,b),h⟩)
    simp [min_eq_left h, max_eq_right h]
  | inr j => rfl
@[simp] lemma base_vert (v : Vec g) : base (vertical v) = 0 := rfl
@[simp] lemma fib_vert (v : Vec g) : fib (vertical v) = v := rfl
lemma star_vert (v : Vec g) : star (vertical v) = vertical (star v) := by
  funext i
  cases i <;> simp [vertical]
lemma star_coord (i : CoordIndex g) : star (coordVector i) = coordVector i := by
  funext j
  simp only [Pi.star_apply, coordVector, Pi.single_apply]
  split <;> simp
lemma dp_sym (A : Mat g) (h : Aᵀ = A) (u v : Vec g) :
    u ⬝ᵥ A *ᵥ v = (A *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, h]
lemma tr_rank (A : Mat g) (u v : Vec g) :
    trace (A * vecMulVec u v) = (A *ᵥ u) ⬝ᵥ v := by
  rw [mul_vecMulVec, trace_vecMulVec]
lemma sym_trace_sep (A : Mat g) (hA : Aᵀ = A) (h : ∀ B : Mat g, Bᵀ = B → trace (A * B) = 0) : A = 0 := by
  classical
  ext i j
  let e : Fin g → Vec g := fun i => Pi.single i 1
  let B := vecMulVec (e i) (e j) + vecMulVec (e j) (e i)
  have hB : Bᵀ = B := by
    ext k l
    simp only [B, transpose_apply, Matrix.add_apply, vecMulVec_apply]
    ring
  have h0 := h B hB
  have hij : A j i = A i j := congr_fun (congr_fun hA i) j
  simpa [B, mul_add, trace_add, tr_rank, e, Matrix.mulVec_single, hij] using h0
noncomputable def Q (t : ℂ) (K : Mat g) (z : Vec g) (u v : Coordinates g) : ℂ :=
    trace ((K * base u) * (K * base v)) / 4 +
    t ^ 2 * ((fib u - base u *ᵥ z) ⬝ᵥ K *ᵥ (fib v - base v *ᵥ z))
lemma Q_sym (t : ℂ) (K : Mat g) (z : Vec g) (hK : Kᵀ = K) (u v : Coordinates g) :
    Q t K z u v = Q t K z v u := by
  unfold Q
  rw [trace_mul_comm (K * base u) (K * base v), dp_sym _ hK, dotProduct_comm]
lemma smul_mv (c : ℂ) (A : Mat g) (v : Vec g) : (c • A) *ᵥ v = c • (A *ᵥ v) := by
  funext i
  change (c • Matrix.row A i) ⬝ᵥ v = c * (Matrix.row A i ⬝ᵥ v)
  exact smul_dotProduct c _ _
lemma rank_mv (a b c : Vec g) : vecMulVec a b *ᵥ c = (b ⬝ᵥ c) • a := by
  funext i
  change (a i • b) ⬝ᵥ c = (b ⬝ᵥ c) * a i
  rw [smul_dotProduct, smul_eq_mul, mul_comm]
noncomputable def QLin (t : ℂ) (K : Mat g) (z : Vec g) (u : Coordinates g) : Coordinates g →ₗ[ℂ] ℂ where
  toFun := Q t K z u
  map_add' v w := by
    have hb : base (v + w) = base v + base w := rfl
    have hf : fib (v + w) = fib v + fib w := rfl
    simp only [Q, hb, hf, mul_add, trace_add, add_mulVec, add_div]
    rw [show fib v + fib w - (base v *ᵥ z + base w *ᵥ z) = (fib v - base v *ᵥ z) + (fib w - base w *ᵥ z) by abel,
      mulVec_add, dotProduct_add, mul_add]
    ring
  map_smul' c v := by
    have hb : base (c • v) = c • base v := rfl
    have hf : fib (c • v) = c • fib v := rfl
    simp only [Q, hb, hf, mul_smul_comm, smul_mv, ← smul_sub, mulVec_smul, dotProduct_smul,
      trace_smul, smul_eq_mul, RingHom.id_apply]
    ring
lemma coord_repr (u : Coordinates g) : (∑ i : CoordIndex g, u i • coordVector i) = u := by
  ext j
  simp [coordVector, Finset.sum_apply, Pi.single_apply, smul_eq_mul]
noncomputable def QMat (t : ℂ) (K : Mat g) (z : Vec g) : Matrix (CoordIndex g) (CoordIndex g) ℂ :=
  Matrix.of fun i j => Q t K z (coordVector i) (coordVector j)
lemma QMat_act (t : ℂ) (K : Mat g) (z : Vec g) (u : Coordinates g) (i : CoordIndex g) :
    (QMat t K z *ᵥ u) i = Q t K z (coordVector i) u := by
  change (∑ j, QLin t K z (coordVector i) (coordVector j) * u j) = QLin t K z (coordVector i) u
  rw [← coord_repr u, map_sum]
  rw [coord_repr u]
  simp [mul_comm]
lemma QMat_unit (t : ℂ) (ht : t ≠ 0) (K : Mat g) (hK : Kᵀ = K) (J : Mat g) (hJK : J * K = 1)
    (hKJ : K * J = 1) (z : Vec g) : IsUnit (QMat t K z) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  intro hdet
  obtain ⟨u, hu, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hq (v : Coordinates g) : Q t K z u v = 0 := by
    change QLin t K z u v = 0
    rw [← coord_repr v, map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [map_smul]
    change v i • Q t K z u (coordVector i) = 0
    rw [Q_sym _ _ _ hK, ← QMat_act, h0]
    simp
  let w := fib u - base u *ᵥ z
  have hw : w = 0 := by
    have hwK : K *ᵥ w = 0 := by
      funext i
      have hh := hq (pack 0 (Pi.single i 1))
      rw [Q, base_pack _ (transpose_zero) _, fib_pack] at hh
      change trace ((K * base u) * (K * 0)) / 4 + t ^ 2 * (w ⬝ᵥ K *ᵥ (Pi.single i 1 - 0 *ᵥ z)) = 0 at hh
      simp only [mul_zero, trace_zero, zero_div, zero_add, zero_mulVec, sub_zero] at hh
      rw [dp_sym _ hK, dotProduct_single, mul_one] at hh
      exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ ht)
    have hh := congrArg (fun v => J *ᵥ v) hwK
    simpa [mulVec_mulVec, hJK] using hh
  have hA : K * base u * K = 0 := by
    apply sym_trace_sep
    · simp [transpose_mul, hK, base_sym, mul_assoc]
    · intro B hB
      have hh := hq (pack B 0)
      rw [Q, base_pack _ hB, fib_pack] at hh
      change trace ((K * base u) * (K * B)) / 4 + t ^ 2 * (w ⬝ᵥ K *ᵥ (0 - B *ᵥ z)) = 0 at hh
      simp only [hw, zero_dotProduct, mul_zero, add_zero] at hh
      have hh' := (div_eq_zero_iff.mp hh).resolve_right (by norm_num)
      simpa [mul_assoc] using hh'
  have hbase : base u = 0 := by
    have hh := congrArg (fun A => J * A * J) hA
    change J * (K * base u * K) * J = J * 0 * J at hh
    rw [show J * (K * base u * K) * J = (J * K) * base u * (K * J) by noncomm_ring, hJK, hKJ, one_mul, mul_one, mul_zero, zero_mul] at hh
    exact hh
  apply hu
  rw [← pack_base_fib u, hbase]
  have hf : fib u = 0 := by simpa [w, hbase] using hw
  rw [hf]
  funext j
  cases j <;> rfl
noncomputable def L (K : Mat g) (v : Vec g) : Coordinates g →ₗ[ℂ] ℂ where
  toFun u := (K *ᵥ v) ⬝ᵥ base u *ᵥ (K *ᵥ v)
  map_add' u w := by
    have hb : base (u+w) = base u + base w := rfl
    simp only [hb, add_mulVec, dotProduct_add]
  map_smul' c u := by
    have hb : base (c • u) = c • base u := rfl
    simp [hb, smul_mv, dotProduct_smul]
lemma contract (t : ℂ) (ht : t ≠ 0) (K J : Mat g) (hK : Kᵀ = K)
    (hJK : J * K = 1) (hKJ : K * J = 1) (z v w : Vec g) :
    (fun i => (I / 2 * t ^ 2) * L K v (coordVector i)) ⬝ᵥ (QMat t K z)⁻¹ *ᵥ
      (fun i => (-I / 2 * t ^ 2) * L K w (coordVector i)) = t ^ 4 * (v ⬝ᵥ K *ᵥ w) ^ 2 := by
  let B := (-2 * I * t ^ 2) • vecMulVec w w
  have hB : Bᵀ = B := by
    ext i j
    simp only [B, transpose_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    ring
  let x := pack B (B *ᵥ z)
  have hx : QMat t K z *ᵥ x = fun i => (-I / 2 * t ^ 2) * L K w (coordVector i) := by
    funext i
    rw [QMat_act, Q, base_pack _ hB, fib_pack, sub_self, mulVec_zero, dotProduct_zero, mul_zero, add_zero]
    change trace ((K * base (coordVector i)) * (K * B)) / 4 = _
    rw [← mul_assoc]
    unfold B
    rw [mul_smul_comm, trace_smul, tr_rank]
    change ((-2 * I * t ^ 2) * (((K * base (coordVector i) * K) *ᵥ w) ⬝ᵥ w)) / 4 = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← dp_sym _ hK]
    change _ = (-I / 2 * t ^ 2) * ((K *ᵥ w) ⬝ᵥ base (coordVector i) *ᵥ (K *ᵥ w))
    rw [dotProduct_comm (base (coordVector i) *ᵥ (K *ᵥ w))]
    ring
  rw [← hx, mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (QMat_unit t ht K hK J hJK hKJ z)), one_mulVec]
  have ha : (fun i => (I / 2 * t ^ 2) * L K v (coordVector i)) ⬝ᵥ x = (I / 2 * t ^ 2) * L K v x := by
    rw [← coord_repr x, map_sum, Finset.mul_sum, coord_repr x]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul, smul_eq_mul]
    ring
  rw [ha]
  change (I / 2 * t ^ 2) * ((K *ᵥ v) ⬝ᵥ base x *ᵥ (K *ᵥ v)) = _
  rw [base_pack _ hB]
  unfold B
  rw [smul_mv, rank_mv, dotProduct_smul, dotProduct_smul, dotProduct_comm w, ← dp_sym _ hK]
  simp only [smul_eq_mul]
  linear_combination -t^4 * (v ⬝ᵥ K *ᵥ w)^2 * Complex.I_mul_I

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ G]
noncomputable def dc (s : ℂ) (f : Coordinates g → E) (p u : Coordinates g) : E :=
  fderiv ℝ f p (I • u) + s • fderiv ℝ f p u
lemma dc_congr (s : ℂ) {f k : Coordinates g → E} {p : Coordinates g}
    (h : f =ᶠ[𝓝 p] k) (u : Coordinates g) : dc s f p u = dc s k p u := by
  rw [dc, dc, h.fderiv_eq]
lemma dc_linear (s : ℂ) (B : E →L[ℂ] F) {f : Coordinates g → E} {p : Coordinates g}
    (hf : DifferentiableAt ℝ f p) (u : Coordinates g) :
    dc s (fun q => B (f q)) p u = B (dc s f p u) := by
  have hd : HasFDerivAt (fun q => B (f q)) ((B.restrictScalars ℝ).comp (fderiv ℝ f p)) p :=
    (B.restrictScalars ℝ).hasFDerivAt.comp p hf.hasFDerivAt
  rw [dc, dc, hd.fderiv]
  simp
noncomputable def restB (B : E →L[ℂ] F →L[ℂ] G) : E →L[ℝ] F →L[ℝ] G :=
  (ContinuousLinearMap.restrictScalarsL ℂ F G ℝ ℝ).comp (B.restrictScalars ℝ)
lemma diff_bilinear (B : E →L[ℂ] F →L[ℂ] G)
    {f : Coordinates g → E} {k : Coordinates g → F} {p : Coordinates g}
    (hf : DifferentiableAt ℝ f p) (hk : DifferentiableAt ℝ k p) :
    DifferentiableAt ℝ (fun q => B (f q) (k q)) p :=
  ((restB B).hasFDerivAt_of_bilinear hf.hasFDerivAt hk.hasFDerivAt).differentiableAt
lemma dc_bilinear (s : ℂ) (B : E →L[ℂ] F →L[ℂ] G)
    {f : Coordinates g → E} {k : Coordinates g → F} {p : Coordinates g}
    (hf : DifferentiableAt ℝ f p) (hk : DifferentiableAt ℝ k p) (u : Coordinates g) :
    dc s (fun q => B (f q) (k q)) p u = B (dc s f p u) (k p) + B (f p) (dc s k p u) := by
  change dc s (fun q => restB B (f q) (k q)) p u = _
  rw [dc, dc, dc, ((restB B).hasFDerivAt_of_bilinear hf.hasFDerivAt hk.hasFDerivAt).fderiv]
  simp only [_root_.add_apply]
  change B (f p) (fderiv ℝ k p (I • u)) + B (fderiv ℝ f p (I • u)) (k p) +
    s • (B (f p) (fderiv ℝ k p u) + B (fderiv ℝ f p u) (k p)) = _
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_add]
  abel
lemma dc_sub (s : ℂ) {f k : Coordinates g → E} {p u : Coordinates g}
    (hf : DifferentiableAt ℝ f p) (hk : DifferentiableAt ℝ k p) :
    dc s (fun q => f q - k q) p u = dc s f p u - dc s k p u := by
  change dc s (f - k) p u = _
  rw [dc, dc, dc, (hf.hasFDerivAt.sub hk.hasFDerivAt).fderiv]
  simp only [_root_.sub_apply, smul_sub]; abel
lemma dc_const (s : ℂ) (e : E) (p u : Coordinates g) : dc s (fun _ => e) p u = 0 := by
  simp [dc]
end
lemma dcHol (f : Coordinates g → ℂ) (p u : Coordinates g) :
    dHol f p u = (-I / 2) * dc I f p u := by
  simp only [dHol, dc, smul_eq_mul]
  linear_combination (fderiv ℝ f p u / 2) * Complex.I_mul_I
lemma dcAnti (f : Coordinates g → ℂ) (p u : Coordinates g) :
    dAnti f p u = (I / 2) * dc (-I) f p u := by
  simp only [dAnti, dc, smul_eq_mul]
  linear_combination (fderiv ℝ f p u / 2) * Complex.I_mul_I
noncomputable def trL : Mat g →L[ℂ] ℂ := (traceLinearMap (Fin g) ℂ ℂ).toContinuousLinearMap
noncomputable def dotB : Vec g →L[ℂ] Vec g →L[ℂ] ℂ := (dotProductBilin ℂ ℂ).toContinuousBilinearMap
noncomputable def mvB : Mat g →L[ℂ] Vec g →L[ℂ] Vec g := (mulVecBilin ℂ ℂ).toContinuousBilinearMap
lemma diff_mv {f : Coordinates g → Mat g} {k : Coordinates g → Vec g} {p : Coordinates g}
    (hf : DifferentiableAt ℝ f p) (hk : DifferentiableAt ℝ k p) :
    DifferentiableAt ℝ (fun q => f q *ᵥ k q) p := diff_bilinear mvB hf hk
lemma diff_dot {f k : Coordinates g → Vec g} {p : Coordinates g}
    (hf : DifferentiableAt ℝ f p) (hk : DifferentiableAt ℝ k p) :
    DifferentiableAt ℝ (fun q => f q ⬝ᵥ k q) p := diff_bilinear dotB hf hk
lemma diff_trace {f : Coordinates g → Mat g} {p : Coordinates g} (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun q => trace (f q)) p := (trL.restrictScalars ℝ).differentiableAt.comp p hf
lemma dc_mv (s : ℂ) {f : Coordinates g → Mat g} {k : Coordinates g → Vec g} {p : Coordinates g}
    (hf : DifferentiableAt ℝ f p) (hk : DifferentiableAt ℝ k p) (u : Coordinates g) :
    dc s (fun q => f q *ᵥ k q) p u = dc s f p u *ᵥ k p + f p *ᵥ dc s k p u := dc_bilinear s mvB hf hk u
lemma dc_dot (s : ℂ) {f k : Coordinates g → Vec g} {p : Coordinates g}
    (hf : DifferentiableAt ℝ f p) (hk : DifferentiableAt ℝ k p) (u : Coordinates g) :
    dc s (fun q => f q ⬝ᵥ k q) p u = dc s f p u ⬝ᵥ k p + f p ⬝ᵥ dc s k p u := dc_bilinear s dotB hf hk u
lemma dc_trace (s : ℂ) {f : Coordinates g → Mat g} {p : Coordinates g}
    (hf : DifferentiableAt ℝ f p) (u : Coordinates g) :
    dc s (fun q => trace (f q)) p u = trace (dc s f p u) := dc_linear s trL hf u
lemma dc_mmul (s : ℂ) {f k : Coordinates g → Mat g} {p : Coordinates g}
    (hf : DifferentiableAt ℝ f p) (hk : DifferentiableAt ℝ k p) (u : Coordinates g) :
    dc s (fun q => f q * k q) p u = dc s f p u * k p + f p * dc s k p u :=
  dc_bilinear s (ContinuousLinearMap.mul ℂ (Mat g)) hf hk u
lemma dc_scale (s c : ℂ) {f : Coordinates g → ℂ} {p : Coordinates g}
    (hf : DifferentiableAt ℝ f p) (u : Coordinates g) :
    dc s (fun q => c * f q) p u = c * dc s f p u := dc_linear s (ContinuousLinearMap.mul ℂ ℂ c) hf u
lemma detDiff : Differentiable ℂ (det : Mat g → ℂ) := by
  change Differentiable ℂ (fun M : Mat g => M.det)
  simp only [Matrix.det_apply]
  fun_prop
lemma detD (M H : Mat g) (h : IsUnit M.det) :
    fderiv ℂ det M H = M.det * trace (M⁻¹ * H) := by
  let f : ℂ → Mat g := fun s => M + s • H
  have hf : HasDerivAt f H 0 := by
    convert ((hasDerivAt_id (0 : ℂ)).smul_const H).const_add M using 1 <;> first | rfl | exact (one_smul ℂ H).symm
  have df0 : f 0 = M := by simp [f]
  have hg : HasFDerivAt det (fderiv ℂ det M) (f 0) := by rw [df0]; exact (detDiff M).hasFDerivAt
  have hh := hg.comp_hasDerivAt 0 hf
  let Q : Matrix (Fin g) (Fin g) (Polynomial ℂ) := 1 + (Polynomial.X : Polynomial ℂ) • (M⁻¹ * H).map (Polynomial.C : ℂ →+* Polynomial ℂ)
  have heq : (det ∘ f) = (fun s : ℂ => M.det * Polynomial.eval s Q.det) := by
    funext s
    change (f s).det = M.det * (Polynomial.evalRingHom s) Q.det
    rw [RingHom.map_det]
    change (f s).det = M.det * (Q.map (Polynomial.evalRingHom s)).det
    have hmap : Q.map (Polynomial.evalRingHom s) = 1 + s • (M⁻¹ * H) := by
      ext i j
      have aux (c : ℂ) : (Polynomial.evalRingHom s) ((if i = j then 1 else 0) + Polynomial.X * Polynomial.C c) = (if i = j then 1 else 0) + s * c := by
        rw [map_add, map_mul]
        change Polynomial.eval s (if i = j then 1 else 0) + Polynomial.eval s Polynomial.X * Polynomial.eval s (Polynomial.C c) = _
        rw [Polynomial.eval_X, Polynomial.eval_C]
        split <;> simp
      exact aux ((M⁻¹ * H) i j)
    rw [hmap, ← det_mul]
    congr 1
    simp [f, mul_add, ← mul_assoc, Matrix.mul_nonsing_inv _ h]
  rw [heq] at hh
  have hd := (Q.det.hasDerivAt (0 : ℂ)).const_mul M.det
  change HasDerivAt _ (M.det * Polynomial.eval 0 (Polynomial.derivative Q.det)) 0 at hd
  have hQ : Polynomial.eval 0 (Polynomial.derivative Q.det) = trace (M⁻¹ * H) := Matrix.derivative_det_one_add_X_smul_aux _
  rw [hQ] at hd
  exact hh.unique hd
noncomputable def baseL : Coordinates g →L[ℂ] Mat g :=
  LinearMap.toContinuousLinearMap { toFun := base, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
noncomputable def fibL : Coordinates g →L[ℂ] Vec g := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inr i)
noncomputable def imL : Coordinates g →L[ℝ] Coordinates g :=
  ContinuousLinearMap.pi fun i => (Complex.ofRealCLM.comp Complex.imCLM).comp (ContinuousLinearMap.proj i)
noncomputable def Y (p : Coordinates g) : Mat g := baseL (imL p)
noncomputable def y (p : Coordinates g) : Vec g := fibL (imL p)
noncomputable def K (p : Coordinates g) : Mat g := (Y p)⁻¹
noncomputable def z (p : Coordinates g) : Vec g := K p *ᵥ y p
noncomputable def lg (p : Coordinates g) : ℂ := Complex.log (Y p).det
noncomputable def P (t : ℝ) (p : Coordinates g) := (2 * (t : ℂ)^2) * (y p ⬝ᵥ z p) - lg p
def Good (p : Coordinates g) := 0 < (imagZ p).det
lemma Y_cast (p : Coordinates g) : Y p = (imagZ p).map (Complex.ofRealHom : ℝ →+* ℂ) := rfl
lemma dY_cast (p : Coordinates g) : (Y p).det = ((imagZ p).det : ℂ) := by
  rw [Y_cast]
  exact (RingHom.map_det Complex.ofRealHom _).symm
lemma K_cast (p : Coordinates g) : K p = ((imagZ p)⁻¹).map (Complex.ofRealHom : ℝ →+* ℂ) := by
  let R := imagZ p
  have hm := RingHom.map_adjugate Complex.ofRealHom R
  change R.adjugate.map Complex.ofRealHom = (R.map Complex.ofRealHom).adjugate at hm
  rw [K, Matrix.inv_def, Matrix.inv_def, dY_cast, Ring.inverse_eq_inv, Ring.inverse_eq_inv, Y_cast, ← hm]
  ext i j
  change (↑R.det : ℂ)⁻¹ * ↑(R.adjugate i j) = ↑(R.det⁻¹ * R.adjugate i j)
  push_cast
  rfl
lemma P_eq (t : ℝ) (p : Coordinates g) (h : Good p) : kahlerPotential t p = P t p := by
  let yr : Fin g → ℝ := fun i => (p (Sum.inr i)).im
  change Complex.ofReal (2 * t ^ 2 * (yr ⬝ᵥ (imagZ p)⁻¹ *ᵥ yr) + Real.log ((imagZ p).det⁻¹)) = _
  rw [Real.log_inv, P, sub_eq_add_neg, ofReal_add, ofReal_neg, ofReal_mul, ofReal_mul, ofReal_pow, ofReal_ofNat]
  congr 2
  · change Complex.ofRealHom _ = _
    rw [RingHom.map_dotProduct]
    change (y p ⬝ᵥ _) = (y p ⬝ᵥ z p)
    congr 1
    funext i
    exact (RingHom.map_mulVec Complex.ofRealHom _ _ _).trans (by rw [z, K_cast]; rfl)
  · rw [lg, dY_cast, Complex.ofReal_log (le_of_lt h)]
lemma good_unit (p : Coordinates g) (h : Good p) : IsUnit (Y p).det := by
  rw [dY_cast, isUnit_iff_ne_zero, ofReal_ne_zero]
  exact ne_of_gt h
lemma K_sym (p : Coordinates g) : (K p)ᵀ = K p := by
  rw [K, Matrix.transpose_nonsing_inv]
  exact congrArg Inv.inv (base_sym (imL p))
lemma dc_im (s : ℂ) (p u : Coordinates g) : dc s imL p u =
    fun i => ((u i).re : ℂ) + s * ((u i).im : ℂ) := by
  rw [dc, imL.hasFDerivAt.fderiv]
  funext i
  change (↑((I * u i).im) : ℂ) + s * ↑((u i).im) = _
  simp [Complex.mul_im]
lemma dc_im_pos (p u : Coordinates g) : dc I imL p u = u := by
  rw [dc_im]
  funext i
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
lemma dc_im_neg (p u : Coordinates g) : dc (-I) imL p u = star u := by
  rw [dc_im]
  funext i
  change _ = star (u i)
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
lemma diffY (p : Coordinates g) : DifferentiableAt ℝ Y p :=
  (baseL.restrictScalars ℝ).differentiableAt.comp p imL.differentiableAt
lemma diffy (p : Coordinates g) : DifferentiableAt ℝ y p :=
  (fibL.restrictScalars ℝ).differentiableAt.comp p imL.differentiableAt
lemma dc_Y (s : ℂ) (p u : Coordinates g) : dc s Y p u = base (dc s imL p u) :=
  dc_linear s baseL imL.differentiableAt u
lemma dc_y (s : ℂ) (p u : Coordinates g) : dc s y p u = fib (dc s imL p u) :=
  dc_linear s fibL imL.differentiableAt u
lemma invF (M : Mat g) (h : IsUnit M.det) :
    HasFDerivAt (fun A : Mat g => A⁻¹)
    (-(ContinuousLinearMap.mulLeftRight ℂ (Mat g) M⁻¹ M⁻¹)) M := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr h
  subst M
  have hi : (↑u : Mat g)⁻¹ = ↑u⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]
  rw [hi]
  rw [show (fun A : Mat g => A⁻¹) = Ring.inverse from funext Matrix.nonsing_inv_eq_ringInverse]
  exact hasFDerivAt_ringInverse (𝕜 := ℂ) u
lemma invDer (p : Coordinates g) (h : Good p) : HasFDerivAt K
    (((-(ContinuousLinearMap.mulLeftRight ℂ (Mat g) (K p) (K p))).restrictScalars ℝ).comp (fderiv ℝ Y p)) p :=
  ((invF (Y p) (good_unit p h)).restrictScalars ℝ).comp p (diffY p).hasFDerivAt
lemma diffK (p : Coordinates g) (h : Good p) : DifferentiableAt ℝ K p := (invDer p h).differentiableAt
lemma dc_K (s : ℂ) (p u : Coordinates g) (h : Good p) :
    dc s K p u = -(K p * dc s Y p u * K p) := by
  let B := -(ContinuousLinearMap.mulLeftRight ℂ (Mat g) (K p) (K p))
  have hm : dc s K p u = B (dc s Y p u) := by
    rw [dc, dc, (invDer p h).fderiv]
    change B ((fderiv ℝ Y p) (I • u)) + s • B ((fderiv ℝ Y p) u) = B ((fderiv ℝ Y p) (I • u) + s • (fderiv ℝ Y p) u)
    rw [map_add B, map_smul B]
  exact hm
lemma good_nhds (p : Coordinates g) (h : Good p) : ∀ᶠ q in 𝓝 p, Good q := by
  have hc : ContinuousAt (fun q : Coordinates g => (det (Y q)).re) p :=
    Complex.continuous_re.continuousAt.comp ((detDiff.continuous.continuousAt).comp ((diffY p).continuousAt))
  have he (q : Coordinates g) : (det (Y q)).re = (imagZ q).det := by rw [dY_cast, ofReal_re]
  have hh : 0 < (det (Y p)).re := by rwa [he]
  filter_upwards [hc.eventually (eventually_gt_nhds hh)] with q hq
  show 0 < (imagZ q).det
  exact (he q) ▸ hq
lemma slit (p : Coordinates g) (h : Good p) : (Y p).det ∈ Complex.slitPlane := by
  rw [dY_cast]
  exact Or.inl (by simpa [Good] using h)
lemma lg_der (p : Coordinates g) (h : Good p) : HasFDerivAt lg
    ((((Y p).det⁻¹ • fderiv ℂ det (Y p)).restrictScalars ℝ).comp (fderiv ℝ Y p)) p :=
  (((detDiff (Y p)).hasFDerivAt.clog (slit p h)).restrictScalars ℝ).comp p (diffY p).hasFDerivAt
lemma dc_lg (s : ℂ) (p u : Coordinates g) (h : Good p) :
    dc s lg p u = trace (K p * dc s Y p u) := by
  let B := (Y p).det⁻¹ • fderiv ℂ det (Y p)
  have hm : dc s lg p u = B (dc s Y p u) := by
    rw [dc, dc, (lg_der p h).fderiv]
    change B ((fderiv ℝ Y p) (I • u)) + s • B ((fderiv ℝ Y p) u) = B ((fderiv ℝ Y p) (I • u) + s • (fderiv ℝ Y p) u)
    rw [map_add B, map_smul B]
  rw [hm]
  change (Y p).det⁻¹ * fderiv ℂ det (Y p) (dc s Y p u) = _
  rw [detD _ _ (good_unit p h), ← mul_assoc, inv_mul_cancel₀ (good_unit p h).ne_zero, one_mul, K]
lemma diffz (p : Coordinates g) (h : Good p) : DifferentiableAt ℝ z p := diff_mv (diffK p h) (diffy p)
lemma dc_z (s : ℂ) (p u U : Coordinates g) (h : Good p) (hU : dc s imL p u = U) :
    dc s z p u = K p *ᵥ (fib U - base U *ᵥ z p) := by
  have hf : dc s z p u = dc s K p u *ᵥ y p + K p *ᵥ dc s y p u := dc_mv s (diffK p h) (diffy p) u
  rw [hf, dc_K _ _ _ h, dc_Y, dc_y, hU, z, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_sub]
  abel
noncomputable def grad (t : ℝ) (U : Coordinates g) (p : Coordinates g) : ℂ :=
    (4 * (t : ℂ)^2) * (fib U ⬝ᵥ z p) - (2 * (t : ℂ)^2) * (z p ⬝ᵥ base U *ᵥ z p) - trace (K p * base U)
lemma dc_P (t : ℝ) (s : ℂ) (p u U : Coordinates g) (h : Good p) (hU : dc s imL p u = U) :
    dc s (kahlerPotential t) p u = grad t U p := by
  have he : kahlerPotential t =ᶠ[𝓝 p] P t := (good_nhds p h).mono fun q hq => P_eq t q hq
  rw [dc_congr s he]
  unfold P
  have hd := diff_dot (diffy p) (diffz p h)
  have hf : DifferentiableAt ℝ (fun q => (2 * (t : ℂ)^2) * (y q ⬝ᵥ z q)) p := hd.const_mul _
  rw [dc_sub s hf (lg_der p h).differentiableAt, dc_scale s _ hd,
    dc_dot s (diffy p) (diffz p h), dc_y, dc_z _ _ _ U h hU, dc_lg _ _ _ h, dc_Y, hU]
  rw [grad, dp_sym _ (K_sym p) (y p), ← z, dotProduct_sub, dotProduct_comm (z p) (fib U)]
  ring
lemma grad_diff (t : ℝ) (W : Coordinates g) (p : Coordinates g) (h : Good p) : DifferentiableAt ℝ (grad t W) p := by
  have hz := diffz p h
  have hK := diffK p h
  have hf : DifferentiableAt ℝ (fun q => fib W ⬝ᵥ z q) p := diff_dot (differentiableAt_const _) hz
  have hg : DifferentiableAt ℝ (fun q => z q ⬝ᵥ base W *ᵥ z q) p := diff_dot hz (diff_mv (differentiableAt_const _) hz)
  have hj : DifferentiableAt ℝ (fun q => trace (K q * base W)) p := diff_trace (hK.mul_const _)
  exact ((hf.const_mul _).sub (hg.const_mul _)).sub hj
lemma dc_grad (t : ℝ) (s : ℂ) (p u U W : Coordinates g) (h : Good p) (hU : dc s imL p u = U) :
    dc s (grad t W) p u = 4 * Q (t : ℂ) (K p) (z p) U W := by
  have hz := diffz p h
  have hK := diffK p h
  have hf : DifferentiableAt ℝ (fun q => fib W ⬝ᵥ z q) p := diff_dot (differentiableAt_const _) hz
  have hm : DifferentiableAt ℝ (fun q => base W *ᵥ z q) p := diff_mv (differentiableAt_const _) hz
  have hg : DifferentiableAt ℝ (fun q => z q ⬝ᵥ base W *ᵥ z q) p := diff_dot hz hm
  have hj : DifferentiableAt ℝ (fun q => trace (K q * base W)) p := diff_trace (hK.mul_const _)
  have hf' : DifferentiableAt ℝ (fun q => (4 * (t : ℂ)^2) * (fib W ⬝ᵥ z q)) p := hf.const_mul _
  have hg' : DifferentiableAt ℝ (fun q => (2 * (t : ℂ)^2) * (z q ⬝ᵥ base W *ᵥ z q)) p := hg.const_mul _
  have hk' : DifferentiableAt ℝ (fun q => (4 * (t : ℂ)^2) * (fib W ⬝ᵥ z q) - (2 * (t : ℂ)^2) * (z q ⬝ᵥ base W *ᵥ z q)) p := hf'.sub hg'
  unfold grad
  rw [dc_sub s hk' hj, dc_sub s hf' hg',
    dc_scale s _ hf, dc_scale s _ hg, dc_dot s (differentiableAt_const (fib W)) hz, dc_dot s hz hm,
    dc_mv s (differentiableAt_const (base W)) hz, dc_trace s (hK.mul_const _), dc_mmul s hK (differentiableAt_const (base W))]
  simp only [dc_const, zero_dotProduct, zero_add, zero_mulVec, mul_zero, add_zero]
  rw [dc_z _ _ _ U h hU, dc_K _ _ _ h, dc_Y, hU, Q, dp_sym _ (base_sym W) (z p),
    dotProduct_comm (K p *ᵥ (fib U - base U *ᵥ z p)), neg_mul, trace_neg, mul_assoc (K p * base U),
    dp_sym _ (K_sym p) (fib U - base U *ᵥ z p),
    dotProduct_comm (K p *ᵥ (fib U - base U *ᵥ z p)) (fib W - base W *ᵥ z p), sub_dotProduct]
  ring
lemma metricQ (t : ℝ) (p u v : Coordinates g) (h : Good p) :
    kahlerMetric t p u v = Q (t : ℂ) (K p) (z p) u (star v) := by
  have he : (fun q => dAnti (kahlerPotential t) q v) =ᶠ[𝓝 p] (fun q => (I / 2) * grad t (star v) q) := by
    filter_upwards [good_nhds p h] with q hq
    rw [dcAnti, dc_P _ _ _ _ _ hq (dc_im_neg q v)]
  rw [kahlerMetric, dcHol, dc_congr I he, dc_scale _ _ (grad_diff _ _ _ h),
    dc_grad _ _ _ _ _ _ h (dc_im_pos p u)]
  linear_combination -(Q (t : ℂ) (K p) (z p) u (star v)) * Complex.I_mul_I
noncomputable def vmetric (t : ℝ) (v : Vec g) (U p : Coordinates g) : ℂ :=
  (t : ℂ)^2 * (v ⬝ᵥ K p *ᵥ (fib U - base U *ᵥ z p))
lemma metric_l (t : ℝ) (p u : Coordinates g) (v : Vec g) (h : Good p) :
    kahlerMetric t p (vertical v) u = vmetric t v (star u) p := by
  simp [metricQ _ _ _ _ h, Q, vmetric]
lemma metric_r (t : ℝ) (p u : Coordinates g) (v : Vec g) (h : Good p) :
    kahlerMetric t p u (vertical v) = vmetric t (star v) u p := by
  rw [metricQ _ _ _ _ h, Q_sym _ _ _ (K_sym p), star_vert]
  simp [Q, vmetric]
lemma dc_vm (t : ℝ) (s : ℂ) (p U : Coordinates g) (h : Good p) (a v b : Vec g)
    (hb : dc s imL p (vertical v) = vertical b) :
    dc s (vmetric t a U) p (vertical v) = -((t : ℂ)^2 * ((K p *ᵥ a) ⬝ᵥ base U *ᵥ (K p *ᵥ b))) := by
  have hk := diffK p h
  have hz := diffz p h
  have hg : DifferentiableAt ℝ (fun q => base U *ᵥ z q) p := diff_mv (differentiableAt_const _) hz
  have hf : DifferentiableAt ℝ (fun q => fib U - base U *ᵥ z q) p := (differentiableAt_const _).sub hg
  unfold vmetric
  rw [dc_scale _ _ (diff_dot (differentiableAt_const a) (diff_mv hk hf)),
    dc_dot _ (differentiableAt_const a) (diff_mv hk hf), dc_mv _ hk hf,
    dc_sub _ (differentiableAt_const (fib U)) hg, dc_mv _ (differentiableAt_const (base U)) hz,
    dc_K _ _ _ h, dc_Y, dc_z _ _ _ _ h hb, hb]
  simp only [dc_const, zero_dotProduct, zero_add, zero_mulVec, base_vert, fib_vert, mul_zero,
    zero_mul, neg_zero, sub_zero, zero_sub, mulVec_neg, dotProduct_neg]
  rw [dp_sym _ (K_sym p) a, mul_neg]
lemma hol_a (t : ℝ) (p : Coordinates g) (v : Vec g) (h : Good p) (j : CoordIndex g) :
    dHol (fun q => kahlerMetric t q (vertical v) (coordVector j)) p (vertical v) =
      (I / 2 * (t : ℂ)^2) * L (K p) v (coordVector j) := by
  have he : (fun q => kahlerMetric t q (vertical v) (coordVector j)) =ᶠ[𝓝 p] vmetric t v (coordVector j) := by
    filter_upwards [good_nhds p h] with q hq
    rw [metric_l _ _ _ _ hq, star_coord]
  rw [dcHol, dc_congr I he, dc_vm _ _ _ _ h _ _ _ (dc_im_pos _ _)]
  change _ = (I / 2 * (t : ℂ)^2) * ((K p *ᵥ v) ⬝ᵥ base (coordVector j) *ᵥ (K p *ᵥ v))
  ring
lemma anti_b (t : ℝ) (p : Coordinates g) (v : Vec g) (h : Good p) (j : CoordIndex g) :
    dAnti (fun q => kahlerMetric t q (coordVector j) (vertical v)) p (vertical v) =
      (-I / 2 * (t : ℂ)^2) * L (K p) (star v) (coordVector j) := by
  have he : (fun q => kahlerMetric t q (coordVector j) (vertical v)) =ᶠ[𝓝 p] vmetric t (star v) (coordVector j) :=
    (good_nhds p h).mono fun q hq => metric_r _ _ _ _ hq
  rw [dcAnti, dc_congr (-I) he, dc_vm _ _ _ _ h _ _ _ ((dc_im_neg _ _).trans (star_vert v))]
  change _ = (-I / 2 * (t : ℂ)^2) * ((K p *ᵥ star v) ⬝ᵥ base (coordVector j) *ᵥ (K p *ᵥ star v))
  ring
lemma mixed_zero (t : ℝ) (p : Coordinates g) (v : Vec g) (h : Good p) :
    dHol (fun q => dAnti (fun r => kahlerMetric t r (vertical v) (vertical v)) q (vertical v)) p (vertical v) = 0 := by
  have he : (fun q => dAnti (fun r => kahlerMetric t r (vertical v) (vertical v)) q (vertical v)) =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [good_nhds p h] with q hq
    have hf : (fun r => kahlerMetric t r (vertical v) (vertical v)) =ᶠ[𝓝 q] vmetric t (star v) (vertical v) :=
      (good_nhds q hq).mono fun r hr => metric_r _ _ _ _ hr
    rw [dcAnti, dc_congr (-I) hf, dc_vm _ _ _ _ hq _ _ _ ((dc_im_neg _ _).trans (star_vert v))]
    simp
  rw [dcHol, dc_congr I he, dc_const, mul_zero]
lemma metricM (t : ℝ) (p : Coordinates g) (h : Good p) : metricMatrix t p = QMat (t : ℂ) (K p) (z p) := by
  ext i j
  change kahlerMetric t p (coordVector i) (coordVector j) = _
  rw [metricQ _ _ _ _ h, star_coord]
  rfl
lemma h_real (p : Coordinates g) (v : Vec g) : star (v ⬝ᵥ K p *ᵥ star v) = v ⬝ᵥ K p *ᵥ star v := by
  have hK : (K p).map (starRingEnd ℂ) = K p := by
    rw [K_cast]
    ext i j
    simp [Matrix.map_apply]
  change (starRingEnd ℂ) _ = _
  rw [RingHom.map_dotProduct]
  have hv : ((starRingEnd ℂ) ∘ (K p *ᵥ star v)) = K p *ᵥ v := by
    funext i
    rw [Function.comp_apply, RingHom.map_mulVec, hK]
    congr 1
    funext j
    simp
  rw [hv]
  change star v ⬝ᵥ K p *ᵥ v = _
  rw [dp_sym _ (K_sym p), dotProduct_comm]
end OMA.Curv

open OMA.Curv
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_375801.main := by
  intro g _ t ht p hp v
  have h : Good p := hp.det_pos
  have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
  unfold verticalCurvature
  dsimp only
  simp only [hol_a _ _ _ h, anti_b _ _ _ h, mixed_zero _ _ _ h, metricM _ _ h, sub_zero]
  rw [contract (t : ℂ) htC (K p) (Y p) (K_sym p) (Matrix.mul_nonsing_inv _ (good_unit p h))
    (Matrix.nonsing_inv_mul _ (good_unit p h))]
  have hn : normalizedVerticalMetric t p v v = v ⬝ᵥ K p *ᵥ star v := by
    rw [normalizedVerticalMetric, metric_l _ _ _ _ h, star_vert, vmetric, base_vert, fib_vert, zero_mulVec, sub_zero]
    field_simp
  rw [hn, Complex.sq_norm, ofReal_mul, ofReal_pow, ← Complex.mul_conj]
  change _ = (t : ℂ)^4 * ((v ⬝ᵥ K p *ᵥ star v) * star (v ⬝ᵥ K p *ᵥ star v))
  rw [h_real, pow_two]
