import OMAStatements.S_mo_453589

open Matrix Polynomial Filter
open scoped Matrix Topology
namespace OMA.S_mo_453589
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev RT {n : ℕ} (A : Mat n) (z : ℂ) := (A.map Complex.ofReal).charpoly.IsRoot z
abbrev Cuts {n : ℕ} (g : Mat n →ₗ[ℝ] Mat n) := ∀ (A : Mat n) (x : ℝ),
  (∀ z, RT A z → z.re < x) ↔ (∀ z, RT (g A) z → z.re < x)
abbrev GLM (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℝ
abbrev cg {n : ℕ} (U : GLM n) (A : Mat n) := (↑U : Mat n) * A * (↑(U⁻¹) : Mat n)
abbrev E {n : ℕ} (i j : Fin n) : Mat n := Matrix.single i j 1

lemma scalar_smul_id {K : Type*} [CommRing K] {n : ℕ} (z : K) :
    Matrix.scalar (Fin n) z = z • (1 : Matrix (Fin n) (Fin n) K) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.scalar, h]

lemma root_vec {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (z : K) :
    A.charpoly.IsRoot z ↔ ∃ v : Fin n → K, v ≠ 0 ∧ A *ᵥ v = z • v := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff, scalar_smul_id]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  constructor <;> rintro ⟨v, hv, h⟩ <;> exact ⟨v, hv, h.symm⟩

lemma real_root_complex {n : ℕ} (A : Mat n) (x : ℝ) : RT A (x : ℂ) ↔ A.charpoly.IsRoot x := by
  change (A.map Complex.ofRealHom).charpoly.IsRoot (Complex.ofRealHom x) ↔ _
  rw [Matrix.charpoly_map, Polynomial.IsRoot.def, Polynomial.eval_map_apply]
  simp [Polynomial.IsRoot.def]

lemma mp_add {n : ℕ} (A B : Mat n) : (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := by
  ext i j
  exact Complex.ofReal_add _ _

lemma mp_smul {n : ℕ} (a : ℝ) (A : Mat n) : (a • A).map Complex.ofReal = (a : ℂ) • A.map Complex.ofReal := by
  ext i j
  exact Complex.ofReal_mul _ _

lemma mp_one {n : ℕ} : (1 : Mat n).map Complex.ofReal = 1 :=
  (RingHom.mapMatrix (m := Fin n) Complex.ofRealHom).map_one

lemma root_shift {n : ℕ} (A : Mat n) (x : ℝ) (z : ℂ) :
    RT (A + x • (1 : Mat n)) z ↔ RT A (z - (x : ℂ)) := by
  unfold RT
  rw [mp_add, mp_smul, mp_one, root_vec, root_vec]
  simp only [add_mulVec, smul_mulVec, one_mulVec, sub_smul]
  constructor <;> rintro ⟨v, hv, h⟩ <;> refine ⟨v, hv, ?_⟩
  · exact eq_sub_of_add_eq h
  · exact (eq_sub_iff_add_eq).mp h

lemma shift_stable {n : ℕ} (A : Mat n) (x : ℝ) :
    Hurwitz (A + x • (1 : Mat n)) ↔ ∀ z, RT A z → z.re < -x := by
  change (∀ z : ℂ, _ → z.re < 0) ↔ _
  constructor
  · intro h z hz
    have h' := h (z + (x : ℂ)) ((root_shift A x _).2 (by simpa using hz))
    simp only [Complex.add_re, Complex.ofReal_re] at h'
    linarith
  · intro h z hz
    have h' := h (z - (x : ℂ)) ((root_shift A x z).1 hz)
    simp only [Complex.sub_re, Complex.ofReal_re] at h'
    linarith

lemma stable_scale {n : ℕ} (A : Mat n) {c : ℝ} (hc : 0 < c) :
    Hurwitz (c • A) ↔ Hurwitz A := by
  change (∀ z : ℂ, ((c • A).map Complex.ofReal).charpoly.IsRoot z → z.re < 0) ↔
    (∀ z : ℂ, (A.map Complex.ofReal).charpoly.IsRoot z → z.re < 0)
  rw [mp_smul]
  simp only [root_vec, Matrix.smul_mulVec]
  have hcn : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  constructor
  · intro h z hz
    have q := h ((c : ℂ) * z) (by obtain ⟨v,hv,hz⟩ := hz; exact ⟨v,hv,by rw [hz, smul_smul]⟩)
    have q' : c * z.re < 0 := by simpa [Complex.mul_re] using q
    exact neg_of_mul_neg_right q' hc.le
  · intro h z ⟨v,hv,hz⟩
    have q := h ((c : ℂ)⁻¹ * z) ⟨v,hv,by
      rw [← smul_smul, ← hz, smul_smul, inv_mul_cancel₀ hcn, one_smul]⟩
    have q' : c⁻¹ * z.re < 0 := by simpa [← Complex.ofReal_inv, Complex.mul_re] using q
    exact neg_of_mul_neg_right q' (inv_nonneg.mpr hc.le)

lemma root_sqzero {n : ℕ} {N : Mat n} (hN : N * N = 0) {z : ℂ} (hz : RT N z) : z = 0 := by
  have h := congrArg (RingHom.mapMatrix (m := Fin n) Complex.ofRealHom) hN
  simp only [map_mul, map_zero] at h
  change N.map Complex.ofReal * N.map Complex.ofReal = 0 at h
  obtain ⟨v,hv,he⟩ := (root_vec _ _).1 hz
  have he' : (z * z) • v = 0 := by
    calc
      (z * z) • v = (N.map Complex.ofReal) *ᵥ ((N.map Complex.ofReal) *ᵥ v) := by
        rw [he, mulVec_smul, he, smul_smul]
      _ = 0 := by rw [mulVec_mulVec, h, zero_mulVec]
  exact mul_self_eq_zero.mp ((smul_eq_zero.mp he').resolve_right hv)

lemma recession_scalar {n : ℕ} (k : Fin n) (D : Mat n)
    (h : ∀ B, Hurwitz B → Hurwitz (B + D)) : D = D k k • (1 : Mat n) := by
  have hx (x : Fin n → ℝ) (i : Fin n) (hi : x i = 1) : D *ᵥ x = (D *ᵥ x) i • x := by
    let w := x - D *ᵥ x
    have hw (j : Fin n) : w j = w i * x j := by
      by_contra hj
      let d := w j - w i * x j
      have hd : d ≠ 0 := sub_ne_zero.mpr hj
      let y := Pi.single i (1 : ℝ) - (w i / d) • (Pi.single j 1 - x j • Pi.single i 1)
      have hyx : y ⬝ᵥ x = 1 := by simp [y, sub_dotProduct, smul_dotProduct, hi]
      have hyw : y ⬝ᵥ w = 0 := by
        simp only [y, sub_dotProduct, smul_dotProduct, single_one_dotProduct, smul_eq_mul]
        rw [mul_comm (x j) (w i)]
        change w i - w i / d * d = 0
        rw [div_mul_cancel₀ _ hd, sub_self]
      let N := vecMulVec w y
      have hN : N * N = 0 := by
        change vecMulVec w y * vecMulVec w y = 0
        rw [vecMulVec_mul_vecMulVec, hyw, zero_smul]
        ext a b
        simp [vecMulVec]
      have hrs : Hurwitz (N + (-1 : ℝ) • (1 : Mat n)) := by
        rw [shift_stable]
        intro z hz
        simp [root_sqzero hN hz]
      have hh := h _ hrs
      have hxr : x ≠ 0 := by
        intro he
        have := congrFun he i
        simp [hi] at this
      have he : ((N + (-1 : ℝ) • (1 : Mat n)) + D) *ᵥ x = (0 : ℝ) • x := by
        rw [add_mulVec, add_mulVec, smul_mulVec, one_mulVec]
        simp only [N, vecMulVec_mulVec, hyx, MulOpposite.op_one, one_smul, w, neg_one_smul, zero_smul]
        abel
      have hr := (real_root_complex _ 0).2 ((root_vec _ _).2 ⟨x,hxr,he⟩)
      exact (lt_irrefl (0 : ℝ)) (by simpa using hh _ hr)
    ext j
    have q := hw j
    change x j - (D *ᵥ x) j = (x i - (D *ᵥ x) i) * x j at q
    rw [hi] at q
    change (D *ᵥ x) j = (D *ᵥ x) i * x j
    linarith
  have hoff (i j : Fin n) (hij : i ≠ j) : D i j = 0 := by
    have q := congrFun (hx (Pi.single j 1) j (by simp)) i
    simpa [mulVec_single_one, Matrix.col, Pi.single_eq_of_ne hij] using q
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    by_cases hik : i = k
    · simp [hik]
    · have hki := Ne.symm hik
      have q := congrFun (hx (Pi.single i 1 + Pi.single k 1) i (by simp [Pi.single_eq_of_ne hik])) k
      simpa [mulVec_add, mulVec_single_one, Matrix.col, Pi.single_eq_of_ne hik,
        Pi.single_eq_of_ne hki, hoff i k hik, hoff k i hki] using q.symm
  · simp [hij, hoff i j hij]

lemma normalize {n : ℕ} (k : Fin n) (f : Mat n ≃ₗ[ℝ] Mat n)
    (hf : ∀ B, Hurwitz (f B) ↔ Hurwitz B) :
    ∃ (a : ℝ) (g : Mat n →ₗ[ℝ] Mat n), 0 < a ∧ (∀ B, f B = a • g B) ∧
      g 1 = 1 ∧ Cuts g ∧ Function.Bijective g := by
  letI : Nonempty (Fin n) := ⟨k⟩
  have hr (B : Mat n) (hB : Hurwitz B) : Hurwitz (B + (-(1 : Mat n))) := by
    rw [← one_smul ℝ (1 : Mat n), ← neg_smul, shift_stable]
    intro z hz
    have := hB z hz
    linarith
  have hD : ∀ B, Hurwitz B → Hurwitz (B + f (-(1 : Mat n))) := by
    intro B hB
    obtain ⟨C,rfl⟩ := f.surjective B
    rw [← map_add, hf]
    exact hr C ((hf C).1 hB)
  have he := recession_scalar k _ hD
  let a := -(f (-(1 : Mat n)) k k)
  have ha : f 1 = a • (1 : Mat n) := by
    change f 1 = -(f (-(1 : Mat n)) k k) • _
    have q := congrArg Neg.neg he
    rw [← neg_smul] at q
    calc
      f 1 = -f (-(1 : Mat n)) := by simp
      _ = _ := q
  have hp : 0 < a := by
    have hs : Hurwitz ((0 : Mat n) + (-1 : ℝ) • (1 : Mat n)) := by
      rw [shift_stable]
      intro z hz
      simp [root_sqzero (show (0 : Mat n) * 0 = 0 by simp) hz]
    have hS := (hf (-(1 : Mat n))).2 (by simpa using hs)
    rw [map_neg, ha, ← neg_smul] at hS
    have hz : RT ((-a) • (1 : Mat n)) ((-a : ℝ) : ℂ) := (real_root_complex _ _).2 (by
      rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, scalar_smul_id, sub_self, Matrix.det_zero])
    have := hS _ hz
    simpa using this
  let g : Mat n →ₗ[ℝ] Mat n := a⁻¹ • f.toLinearMap
  have hgf (B : Mat n) : g B = a⁻¹ • f B := rfl
  have hg : g 1 = 1 := by rw [hgf, ha, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  refine ⟨a,g,hp,fun B => ?_,hg,?_,?_⟩
  · rw [hgf,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  · have hstab (B : Mat n) : Hurwitz (g B) ↔ Hurwitz B := by
      rw [hgf, stable_scale _ (inv_pos.mpr hp), hf]
    intro B x
    have q := hstab (B + (-x) • (1 : Mat n))
    rw [map_add, map_smul, hg, shift_stable, shift_stable, neg_neg] at q
    exact q.symm
  · constructor
    · intro A B h
      apply f.injective
      have q := congrArg (fun X : Mat n => a • X) h
      simpa only [hgf, smul_smul, mul_inv_cancel₀ hp.ne', one_smul] using q
    · intro B
      obtain ⟨C,hC⟩ := f.surjective (a • B)
      exact ⟨C, by rw [hgf,hC,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]⟩

lemma trace_re {n : ℕ} (A : Mat n) :
    A.trace = (((A.map Complex.ofReal).charpoly.roots).map Complex.re).sum := by
  have h := congrArg Complex.re (Matrix.trace_eq_sum_roots_charpoly (A.map Complex.ofReal))
  change A.trace = (Multiset.map Complex.reAddGroupHom _).sum
  rw [← map_multiset_sum Complex.reAddGroupHom]
  change A.trace = (A.map Complex.ofReal).charpoly.roots.sum.re
  rw [← h]
  change (∑ i, A i i) = Complex.reAddGroupHom (∑ i, (↑(A i i) : ℂ))
  rw [map_sum]
  rfl

lemma joint_roots {n : ℕ} {A B : Mat n}
    (h : ∀ x : ℝ, (∀ z, RT A z → z.re < x) ↔ (∀ z, RT B z → z.re < x)) :
    ∀ z, RT A z → ∃ w, RT B w ∧ z.re ≤ w.re := by
  intro z hz
  by_contra! q
  exact lt_irrefl _ ((h z.re).2 q z hz)

lemma neg_root {n : ℕ} {A : Mat n} {z : ℂ} : RT (-A) (-z) ↔ RT A z := by
  have he : (-A).map Complex.ofReal = -(A.map Complex.ofReal) := by
    ext i j
    exact Complex.ofReal_neg _
  simp only [RT, he, root_vec, neg_mulVec, neg_smul, neg_inj]

lemma cut_lower {n : ℕ} (g : Mat n →ₗ[ℝ] Mat n) (h : Cuts g)
    {M : Mat n} {a : ℝ} (hl : ∀ z, RT M z → a ≤ z.re) : ∀ z, RT (g M) z → a ≤ z.re := by
  intro z hz
  have hz' : RT (g (-M)) (-z) := by rw [map_neg]; exact neg_root.2 hz
  obtain ⟨u,hu,hle⟩ := joint_roots (fun x => (h (-M) x).symm) _ hz'
  have hu' : RT M (-u) := neg_root.1 (by simpa only [neg_neg] using hu)
  have q := hl (-u) hu'
  simp only [Complex.neg_re] at q hle
  linarith

lemma trace_image_sqzero {n : ℕ} (g : Mat n →ₗ[ℝ] Mat n) (h : Cuts g)
    {N : Mat n} (hN : N * N = 0) : (g N).trace = 0 := by
  have hlo := cut_lower g h (M := N) (a := 0) (fun z hz => by simp [root_sqzero hN hz])
  have hzero (z : ℂ) (hz : RT (g N) z) : z.re = 0 := by
    obtain ⟨w,hw,hle⟩ := joint_roots (fun x => (h N x).symm) z hz
    exact le_antisymm (by simpa [root_sqzero hN hw] using hle) (hlo z hz)
  rw [trace_re]
  apply Multiset.sum_eq_zero
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.1 hx
  exact hzero z (Polynomial.isRoot_of_mem_roots hz)

lemma mat_expand {n : ℕ} (A : Mat n) : A = ∑ i, ∑ j, A i j • E i j := by
  ext i j
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

lemma Emul {n : ℕ} (i j k l : Fin n) : E i j * E k l = if j = k then E i l else 0 := by
  by_cases h : j = k
  · subst k; simp
  · simp [h]

lemma linear_trace {n : ℕ} (k : Fin n) (g : Mat n →ₗ[ℝ] Mat n) (hg : g 1 = 1)
    (h : ∀ N : Mat n, N * N = 0 → (g N).trace = 0) :
    ∀ A, (g A).trace = A.trace := by
  have ho (i j : Fin n) (hij : i ≠ j) : (g (E i j)).trace = 0 := by
    apply h
    rw [Emul, if_neg hij.symm]
  have hd (i j : Fin n) (hij : i ≠ j) : (g (E i i)).trace = (g (E j j)).trace := by
    have hh : (E i i + E i j - E j i - E j j) * (E i i + E i j - E j i - E j j) = 0 := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, Emul, hij, Ne.symm hij, if_true, if_false]
      abel
    have q := h _ hh
    simp only [map_sub, map_add, Matrix.trace_add, Matrix.trace_sub, ho i j hij, ho j i hij.symm] at q
    linarith
  have ht : (g (E k k)).trace = 1 := by
    have q := congrArg Matrix.trace hg
    have h1 : (1 : Mat n) = ∑ i, E i i := by
      ext i j
      by_cases hij : i = j
      · subst j; simp [Matrix.sum_apply, Matrix.single_apply]
      · simp [Matrix.sum_apply, Matrix.single_apply, hij, ite_and]
    have hcon (i : Fin n) : (g (E i i)).trace = (g (E k k)).trace := by
      by_cases hik : i = k
      · simp [hik]
      · exact hd i k hik
    rw [h1] at q
    simp only [map_sum, Matrix.trace_sum, hcon, Matrix.trace_single_eq_same,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at q
    letI : Nonempty (Fin n) := ⟨k⟩
    have hn : (0 : ℝ) < (Fintype.card (Fin n) : ℝ) := by exact_mod_cast Fintype.card_pos
    nlinarith
  intro A
  rw [mat_expand A]
  simp only [map_sum, map_smul, Matrix.trace_sum, Matrix.trace_smul]
  congr 1
  ext i
  congr 1
  ext j
  congr 1
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · simpa [hik] using ht
    · rw [hd i k hik, ht]
      simp
  · rw [ho i j hij]
    simp [hij]

lemma conj_root {n : ℕ} (A : Mat n) {z : ℂ} (hz : RT A z) : RT A (star z) := by
  let p := (A.map Complex.ofReal).charpoly
  have hc : p.map (starRingEnd ℂ) = p := by
    change ((A.map Complex.ofRealHom).charpoly).map _ = _
    rw [← Matrix.charpoly_map]
    congr 1
    ext i j
    simp
  change p.eval (starRingEnd ℂ z) = 0
  rw [← hc, Polynomial.eval_map_apply]
  change starRingEnd ℂ (p.eval z) = 0
  rw [show p.eval z = 0 from hz, map_zero]

lemma trace_two {n : ℕ} (A : Mat n) (hpos : ∀ z, RT A z → 0 ≤ z.re)
    {z : ℂ} (hz : RT A z) (h : star z ≠ z) : 2 * z.re ≤ A.trace := by
  classical
  let p := (A.map Complex.ofReal).charpoly
  have hzp : z ∈ p.roots := (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).2 hz
  have hzo : star z ∈ p.roots := (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).2 (conj_root A hz)
  have hze : star z ∈ p.roots.erase z := (Multiset.mem_erase_of_ne h).2 hzo
  have hs : 0 ≤ (((p.roots.erase z).erase (star z)).map Complex.re).sum := by
    apply Multiset.sum_nonneg
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hx
    exact hpos w (Polynomial.isRoot_of_mem_roots (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hw)))
  rw [trace_re]
  change 2 * z.re ≤ (p.roots.map Complex.re).sum
  rw [← Multiset.sum_map_erase (f := Complex.re) hzp, ← Multiset.sum_map_erase (f := Complex.re) hze]
  have hsr : (star z).re = z.re := Complex.conj_re _
  rw [hsr]
  linarith

lemma affine_eval_mat {n : ℕ} (A B : Mat n) (t : ℝ) :
    (RingHom.mapMatrix (m := Fin n) (Polynomial.evalRingHom t)) (A.map C + (X : ℝ[X]) • B.map C) = A + t • B := by
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma det_affine {n : ℕ} (A B : Mat n) : ∃ p : ℝ[X], ∀ t : ℝ, p.eval t = (A + t • B).det := by
  refine ⟨(A.map C + (X : ℝ[X]) • B.map C).det, ?_⟩
  intro t
  change Polynomial.evalRingHom t _ = _
  rw [RingHom.map_det, affine_eval_mat]

lemma det_affine_zero {n : ℕ} (A B : Mat n) (s : ℝ)
    (h : ∀ t > s, (A + t • B).det = 0) : A.det = 0 := by
  obtain ⟨p,hp⟩ := det_affine A B
  have he : p = 0 := Polynomial.eq_of_infinite_eval_eq p 0 (Set.Ioi_infinite s |>.mono (by
    intro t ht
    change p.eval t = (0 : ℝ[X]).eval t
    simp [hp, h t ht]))
  simpa [he] using (hp 0).symm

lemma char_cg {n : ℕ} (U : GLM n) (A : Mat n) : (cg U A).charpoly = A.charpoly := by
  dsimp only [cg]
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

lemma diag_root {n : ℕ} (U : GLM n) (d : Fin n → ℝ) (z : ℂ) :
    RT (cg U (diagonal d)) z ↔ ∃ i, z = (d i : ℂ) := by
  change (Matrix.map _ Complex.ofRealHom).charpoly.IsRoot z ↔ _
  rw [Matrix.charpoly_map, char_cg, ← Matrix.charpoly_map]
  have h : (diagonal d).map Complex.ofRealHom = diagonal (fun i => (d i : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [h, Matrix.charpoly_diagonal, Polynomial.IsRoot.def, Polynomial.eval_prod]
  simp [Finset.prod_eq_zero_iff, sub_eq_zero]

lemma trace_cg {n : ℕ} (U : GLM n) (A : Mat n) : (cg U A).trace = A.trace := by
  dsimp only [cg]
  rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

lemma cg_add_smul {n : ℕ} (U : GLM n) (A B : Mat n) (t : ℝ) :
    cg U (A + t • B) = cg U A + t • cg U B := by
  simp only [cg, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma root_g_diag_pos {n : ℕ} (g : Mat n →ₗ[ℝ] Mat n) (h : Cuts g)
    (ht : ∀ A, (g A).trace = A.trace) (U : GLM n) (d : Fin n → ℝ)
    (hd : ∀ j, 0 ≤ d j) (i : Fin n) : (g (cg U (diagonal d))).charpoly.IsRoot (d i) := by
  classical
  let D := cg U (diagonal d)
  let P := cg U (diagonal (Pi.single i (1 : ℝ)))
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
  apply det_affine_zero _ (Matrix.scalar (Fin n) 1 - g P) (∑ j, d j)
  intro t htab
  have hsum : ∀ j, d j ≤ ∑ k, d k := fun j => Finset.single_le_sum (fun k _ => hd k) (Finset.mem_univ j)
  have hpos : 0 < t := (le_trans (hd i) (hsum i)).trans_lt htab
  let e : Fin n → ℝ := d + t • Pi.single i 1
  let M := cg U (diagonal e)
  have hM : M = D + t • P := by
    have h' : diagonal e = diagonal d + t • diagonal (Pi.single i (1 : ℝ)) := by
      ext j k
      by_cases he : j = k <;> simp [e, he]
    change cg U (diagonal e) = _
    rw [h', cg_add_smul]
  have hei : e i = d i + t := by simp [e]
  have hze : ∀ j, 0 ≤ e j ∧ e j ≤ e i := by
    intro j
    by_cases hj : j = i
    · subst j
      rw [hei]
      constructor <;> linarith [hd i]
    · have h' : e j = d j := by simp [e, Pi.single_eq_of_ne hj]
      rw [h', hei]
      exact ⟨hd j, by linarith [hsum j, hd i]⟩
  have hri : RT M (e i : ℂ) := (diag_root _ _ _).2 ⟨i,rfl⟩
  obtain ⟨w,hw,hwl⟩ := joint_roots (h M) _ hri
  have hwu : w.re = e i := by
    apply le_antisymm _ (by simpa using hwl)
    obtain ⟨u,hu,hle⟩ := joint_roots (fun x => (h M x).symm) _ hw
    obtain ⟨j,rfl⟩ := (diag_root _ _ _).1 hu
    exact hle.trans (by simpa using (hze j).2)
  have hrt : (g M).trace < 2 * w.re := by
    rw [ht, show M.trace = (∑ j, d j) + t by
      simp [M, trace_cg, e, Finset.sum_add_distrib, ← Finset.mul_sum]]
    rw [hwu, hei]
    linarith [hd i]
  have hnon : ∀ z, RT (g M) z → 0 ≤ z.re := cut_lower g h (fun z hz => by
    obtain ⟨j,rfl⟩ := (diag_root _ _ _).1 hz
    simpa using (hze j).1)
  have hwr : star w = w := by
    by_contra hh
    exact (not_le_of_gt hrt) (trace_two _ hnon hw hh)
  have heq : w = (e i : ℂ) := by
    apply Complex.ext
    · simpa using hwu
    · have h' := congrArg Complex.im hwr
      simp only [Complex.star_def, Complex.conj_im] at h'
      simp only [Complex.ofReal_im]
      linarith
  rw [heq] at hw
  have hh := (real_root_complex _ _).1 hw
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, hei, hM,
    map_add (Matrix.scalar (Fin n)), map_add g, map_smul g] at hh
  convert hh using 2
  change Matrix.scalar (Fin n) (d i) - g D + t • (Matrix.scalar (Fin n) 1 - g P) = _
  rw [scalar_smul_id t, scalar_smul_id (1 : ℝ), one_smul, smul_sub]
  abel

lemma root_g_diag {n : ℕ} (g : Mat n →ₗ[ℝ] Mat n) (h : Cuts g) (hg : g 1 = 1)
    (ht : ∀ A, (g A).trace = A.trace) (U : GLM n) (d : Fin n → ℝ) (i : Fin n) :
    (g (cg U (diagonal d))).charpoly.IsRoot (d i) := by
  let c := ∑ j, |d j|
  let e (j : Fin n) := d j + c
  have he (j : Fin n) : 0 ≤ e j := by
    have q : |d j| ≤ c := Finset.single_le_sum (fun k _ => abs_nonneg (d k)) (Finset.mem_univ j)
    dsimp [e]
    linarith [neg_abs_le (d j)]
  have hM : cg U (diagonal e) = cg U (diagonal d) + c • (1 : Mat n) := by
    have h' : diagonal e = diagonal d + c • (1 : Mat n) := by
      ext j k
      by_cases hjk : j = k <;> simp [e, hjk]
    rw [h', cg_add_smul]
    simp [cg]
  have q := root_g_diag_pos g h ht U e he i
  rw [hM, map_add, map_smul, hg] at q
  have p := (root_shift _ c ((e i : ℝ) : ℂ)).1 ((real_root_complex _ _).2 q)
  have hh : ((e i : ℝ) : ℂ) - (c : ℂ) = (d i : ℂ) := by simp [e]
  rw [hh] at p
  exact (real_root_complex _ _).1 p

lemma mul_col {n : ℕ} (A B : Mat n) (j : Fin n) : (A * B).col j = A *ᵥ B.col j := rfl

lemma eig_diag {n : ℕ} (A : Mat n) (d : Fin n → ℝ) (hd : Function.Injective d)
    (h : ∀ i, A.charpoly.IsRoot (d i)) : ∃ U : GLM n, A = cg U (diagonal d) := by
  classical
  choose v hv he using fun i => (root_vec A (d i)).1 (h i)
  have hli : LinearIndependent ℝ v := Module.End.eigenvectors_linearIndependent' (Matrix.mulVecLin A) d hd v (by
    intro i
    exact ⟨Module.End.mem_eigenspace_iff.mpr (he i), hv i⟩)
  let P : Mat n := Matrix.of fun i j => v j i
  have hP : IsUnit P := Matrix.linearIndependent_cols_iff_isUnit.mp hli
  obtain ⟨U,hU⟩ := hP
  have hu : A * (↑U : Mat n) = (↑U : Mat n) * diagonal d := by
    rw [hU]
    ext i j
    have hh := congrFun (he j) i
    change ((A * P).col j) i = _
    rw [mul_col, Matrix.mul_diagonal]
    change (A *ᵥ v j) i = v j i * d j
    simpa [mul_comm] using hh
  refine ⟨U, ?_⟩
  dsimp only [cg]
  rw [← hu, mul_assoc, Units.mul_inv, mul_one]

lemma trace_affine_pow {n : ℕ} (A B : Mat n) (k : ℕ) : ∃ p : ℝ[X], ∀ t : ℝ, p.eval t = ((A + t • B)^k).trace := by
  refine ⟨((A.map C + (X : ℝ[X]) • B.map C)^k).trace, ?_⟩
  intro t
  let e := Polynomial.evalRingHom t
  have h (M : Matrix (Fin n) (Fin n) ℝ[X]) : e M.trace = (e.mapMatrix M).trace := by
    simp [Matrix.trace, Matrix.diag, map_sum]
  change e _ = _
  rw [h, map_pow]
  rw [show (RingHom.mapMatrix (m := Fin n) e) _ = A + t • B from affine_eval_mat A B t]

lemma real_roots_around {n : ℕ} (A : Mat n) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ d : Fin n → ℝ, Function.Injective d ∧
      ∀ i, (diagonal (fun j : Fin n => (j.val : ℝ)) + t • A).charpoly.IsRoot (d i) := by
  classical
  let D : Mat n := diagonal (fun j : Fin n => (j.val : ℝ))
  let p (t x : ℝ) := (D + t • A).charpoly.eval x
  have hcont (x : ℝ) : Continuous fun t => p t x := by
    obtain ⟨q,hq⟩ := det_affine (Matrix.scalar (Fin n) x - D) (-A)
    have he : (fun t => p t x) = fun t => q.eval t := by
      funext t
      change (D + t • A).charpoly.eval x = _
      rw [hq, Matrix.eval_charpoly, smul_neg]
      congr 1
      abel
    rw [he]
    exact q.continuous
  have h0 (i : Fin n) (x : ℝ) : p 0 x = (x - (i.val : ℝ)) * ∏ j ∈ Finset.univ.erase i, (x - (j.val : ℝ)) := by
    simp only [p, zero_smul, add_zero, D, Matrix.charpoly_diagonal, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  let a (i : Fin n) : ℝ := (i.val : ℝ) - 1/4
  let b (i : Fin n) : ℝ := (i.val : ℝ) + 1/4
  have hneg (i : Fin n) : p 0 (a i) * p 0 (b i) < 0 := by
    rw [h0 i, h0 i]
    have he : (a i - (i.val : ℝ)) * (b i - (i.val : ℝ)) < 0 := by dsimp [a,b]; nlinarith
    have hprod : 0 < ∏ j ∈ Finset.univ.erase i, ((a i - (j.val : ℝ)) * (b i - (j.val : ℝ))) := by
      apply Finset.prod_pos
      intro j hj
      have hn := (Finset.mem_erase.1 hj).1
      rcases lt_or_gt_of_ne hn with h | h
      · have hh : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast (show j.val + 1 ≤ i.val from h)
        apply mul_pos <;> dsimp [a,b] <;> linarith
      · have hh : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
        apply mul_pos_of_neg_of_neg <;> dsimp [a,b] <;> linarith
    rw [Finset.prod_mul_distrib] at hprod
    rw [mul_mul_mul_comm]
    exact mul_neg_of_neg_of_pos he hprod
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, p t (a i) * p t (b i) < 0 := by
    rw [Filter.eventually_all]
    intro i
    exact ((hcont (a i)).mul (hcont (b i))).continuousAt.eventually_lt continuousAt_const (hneg i)
  filter_upwards [hnear] with t ht
  have hr (i : Fin n) : ∃ x ∈ Set.Icc (a i) (b i), p t x = 0 := by
    have hab : a i ≤ b i := by dsimp [a,b]; linarith
    have hc : ContinuousOn (p t) (Set.Icc (a i) (b i)) := (D + t • A).charpoly.continuous.continuousOn
    rcases (mul_neg_iff.mp (ht i)) with h | h
    · exact intermediate_value_Icc' hab hc ⟨h.2.le,h.1.le⟩
    · exact intermediate_value_Icc hab hc ⟨h.1.le,h.2.le⟩
  choose d hd hdz using hr
  refine ⟨d, ?_, hdz⟩
  intro i j hij
  by_contra! hn
  have hd' (i : Fin n) : a i ≤ d i ∧ d i ≤ b i := hd i
  rcases lt_or_gt_of_ne hn with h | h
  · have hh : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
    dsimp [a,b] at hd'
    linarith [(hd' i).2, (hd' j).1]
  · have hh : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast (show j.val + 1 ≤ i.val from h)
    dsimp [a,b] at hd'
    linarith [(hd' j).2, (hd' i).1]

lemma cg_mul {n : ℕ} (U : GLM n) (A B : Mat n) : cg U (A*B) = cg U A * cg U B := by
  dsimp only [cg]
  simp only [mul_assoc, ← mul_assoc (↑(U⁻¹) : Mat n) (↑U : Mat n), Units.inv_mul, one_mul]

lemma cg_pow {n : ℕ} (U : GLM n) (A : Mat n) (k : ℕ) : cg U (A^k) = (cg U A)^k := by
  induction k with
  | zero => simp [cg]
  | succ k ih => rw [pow_succ, pow_succ, cg_mul, ih]

lemma trace_power_pres {n : ℕ} (g : Mat n →ₗ[ℝ] Mat n)
    (h : ∀ (U : GLM n) (d : Fin n → ℝ) (i : Fin n), (g (cg U (diagonal d))).charpoly.IsRoot (d i))
    (A : Mat n) (k : ℕ) : ((g A)^k).trace = (A^k).trace := by
  let D : Mat n := diagonal (fun j : Fin n => (j.val : ℝ))
  obtain ⟨p,hp⟩ := trace_affine_pow (g D) (g A) k
  obtain ⟨q,hq⟩ := trace_affine_pow D A k
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, p.eval t = q.eval t := by
    filter_upwards [real_roots_around A] with t ht
    obtain ⟨d,hd,hda⟩ := ht
    obtain ⟨U,hU⟩ := eig_diag (D+t • A) d hd hda
    obtain ⟨V,hV⟩ := eig_diag (g (D+t • A)) d hd (by rw [hU]; exact h U d)
    rw [hp,hq, ← map_smul, ← map_add, hV, hU, ← cg_pow, ← cg_pow, trace_cg, trace_cg]
  obtain ⟨a,b,hab,hs⟩ := hnear.exists_Ioo_subset
  have he : p = q := Polynomial.eq_of_infinite_eval_eq p q ((Set.Ioo_infinite (hab.1.trans hab.2)).mono hs)
  have hall : ∀ t : ℝ, ((g D + t • g A)^k).trace = ((D+t • A)^k).trace := by
    intro t
    rw [← hp, ← hq, he]
  obtain ⟨p',hp'⟩ := trace_affine_pow (g A) (g D) k
  obtain ⟨q',hq'⟩ := trace_affine_pow A D k
  have hrest (t : ℝ) (ht : 0 < t) : p'.eval t = q'.eval t := by
    rw [hp',hq']
    have he (M N : Mat n) : M + t • N = t • (N + t⁻¹ • M) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_comm]
    rw [he (g A), he A, _root_.smul_pow, _root_.smul_pow, Matrix.trace_smul, Matrix.trace_smul, hall]
  have h' : p' = q' := Polynomial.eq_of_infinite_eval_eq p' q' ((Set.Ioi_infinite 0).mono fun t ht => hrest t ht)
  simpa using (hp' 0).symm.trans ((congrArg (Polynomial.eval 0) h').trans (hq' 0))

lemma trace_pair {n : ℕ} (g : Mat n →ₗ[ℝ] Mat n)
    (h : ∀ A, trace ((g A)^2) = trace (A^2)) (A B : Mat n) :
    trace (g A * g B) = trace (A * B) := by
  have q := h (A + B)
  simp only [map_add, pow_two, add_mul, mul_add, Matrix.trace_add, Matrix.trace_mul_comm (g B) (g A),
    Matrix.trace_mul_comm B A] at q
  have hA := h A
  have hB := h B
  simp only [pow_two] at hA hB
  linarith

lemma trace_cubic_pol {n : ℕ} (A B : Mat n) :
    trace ((A+B)^3) - trace ((A-B)^3) - 2 * trace (B^3) = 6 * trace (A*A*B) := by
  have q (C : Mat n) : trace ((A+C)^3) = trace (A^3) + trace (C^3) +
      3 * trace (A*A*C) + 3 * trace (C*C*A) := by
    have h1 : trace (A*C*A) = trace (A*A*C) := by
      rw [Matrix.trace_mul_comm (A*C) A, ← mul_assoc]
    have h2 : trace (C*A*A) = trace (A*A*C) := by
      rw [mul_assoc, Matrix.trace_mul_comm C (A*A)]
    have h3 : trace (C*A*C) = trace (C*C*A) := by
      rw [Matrix.trace_mul_comm (C*A) C, ← mul_assoc]
    have h4 : trace (A*C*C) = trace (C*C*A) := by
      rw [mul_assoc, Matrix.trace_mul_comm A (C*C)]
    rw [show (A+C)^3 = A^3 + C^3 + (A*A*C + A*C*A + C*A*A) + (C*C*A + C*A*C + A*C*C) by noncomm_ring]
    simp only [Matrix.trace_add, h1,h2,h3,h4]
    ring
  rw [q B, sub_eq_add_neg A B, q (-B)]
  rw [show (-B)^3 = -(B^3) by noncomm_ring, show (-B)*(-B) = B*B by noncomm_ring]
  simp only [Matrix.trace_neg, mul_neg]
  ring

lemma trace_cube_pair {n : ℕ} (g : Mat n →ₗ[ℝ] Mat n)
    (h : ∀ A, trace ((g A)^3) = trace (A^3)) (A B : Mat n) :
    trace (g A * g A * g B) = trace (A * A * B) := by
  have q := trace_cubic_pol (g A) (g B)
  rw [← map_add g, ← map_sub g, h,h,h] at q
  linarith [trace_cubic_pol A B]

lemma sq_pres {n : ℕ} (g : Mat n →ₗ[ℝ] Mat n) (hg : Function.Surjective g)
    (h : ∀ (A : Mat n) (k : ℕ), trace ((g A)^k) = trace (A^k)) :
    ∀ A, g (A * A) = g A * g A := by
  intro A
  have q (B : Mat n) : trace (g (A*A) * g B) = trace ((g A*g A)*g B) :=
    (trace_pair g (fun X => h X 2) (A*A) B).trans (trace_cube_pair g (fun X => h X 3) A B).symm
  ext i j
  obtain ⟨B,hB⟩ := hg (E j i)
  simpa [hB, Matrix.trace_mul_single] using q B

lemma sandwich {n : ℕ} {X Y : Mat n} (h : ∀ Z : Mat n, X * Z * Y + Y * Z * X = 0) : X = 0 ∨ Y = 0 := by
  have he (i j k l : Fin n) : X i j * Y k l + Y i j * X k l = 0 := by
    have q := congrArg (fun A : Mat n => A i l) (h (E j k))
    simpa [Matrix.mul_apply, Matrix.single_apply, mul_ite, ite_and] using q
  by_cases hx : X = 0
  · exact Or.inl hx
  right
  obtain ⟨i,j,hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra! hc
    exact hx (by ext i j; simpa using hc i j)
  have q := he i j i j
  have h0 : Y i j = 0 := by
    rcases mul_eq_zero.mp (show X i j * Y i j = 0 by linarith) with h | h
    · contradiction
    · exact h
  ext k l
  simpa [h0, hij] using he i j k l

lemma twice_cancel {n : ℕ} {A B : Mat n} (h : A + A = B + B) : A = B := by
  ext i j
  have q := congrArg (fun X : Mat n => X i j) h
  simp only [Matrix.add_apply] at q
  linarith

lemma jordan_mul {n : ℕ} (g : Mat n →ₗ[ℝ] Mat n) (hg : Function.Surjective g)
    (hs : ∀ A, g (A * A) = g A * g A) :
    (∀ A B, g (A * B) = g A * g B) ∨ (∀ A B, g (A * B) = g B * g A) := by
  have hadd (A B : Mat n) : g (A * B + B * A) = g A * g B + g B * g A := by
    have q := hs (A + B)
    rw [show (A+B)*(A+B) = A*A+B*B+(A*B+B*A) by noncomm_ring] at q
    simp only [map_add, hs A, hs B] at q
    apply add_left_cancel (a := g A * g A + g B * g B)
    rw [map_add, q]
    noncomm_ring
  have htri (A B : Mat n) : g (A * B * A) = g A * g B * g A := by
    have q := hadd A (A * B + B * A)
    rw [show A*(A*B+B*A)+(A*B+B*A)*A = (A*A*B+B*(A*A))+(A*B*A+A*B*A) by noncomm_ring,
        map_add, hadd (A*A) B, hs A, map_add, hadd] at q
    apply twice_cancel
    apply add_left_cancel (a := g A * g A * g B + g B * (g A * g A))
    rw [q]
    noncomm_ring
  have hlin (A B C : Mat n) : g (A * B * C + C * B * A) = g A * g B * g C + g C * g B * g A := by
    have q := htri (A+C) B
    rw [show (A+C)*B*(A+C) = A*B*A+C*B*C+(A*B*C+C*B*A) by noncomm_ring] at q
    simp only [map_add, htri A B, htri C B] at q
    apply add_left_cancel (a := g A * g B * g A + g C * g B * g C)
    rw [map_add, q]
    noncomm_ring
  let T := fun A B => g (A * B) - g A * g B
  let W := fun A B => g (A * B) - g B * g A
  have hpair (A B : Mat n) : T A B = 0 ∨ W A B = 0 := by
    apply sandwich
    intro Z
    obtain ⟨C,rfl⟩ := hg Z
    have q := hlin (A * B) C (B * A)
    rw [show A*B*C*(B*A)+B*A*C*(A*B)=A*(B*C*B)*A+B*(A*C*A)*B by noncomm_ring] at q
    simp only [map_add,htri] at q
    have he : g (B*A) = g A*g B+g B*g A-g (A*B) := by
      have r := hadd A B
      rw [map_add] at r
      exact eq_sub_of_add_eq' r
    rw [he] at q
    dsimp only [T,W]
    calc
      _ = (g A * (g B * g C * g B) * g A + g B * (g A * g C * g A) * g B) -
        (g (A * B) * g C * (g A * g B + g B * g A - g (A * B)) +
          (g A * g B + g B * g A - g (A * B)) * g C * g (A * B)) := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr q
  have hrow (A : Mat n) : (∀ B, T A B = 0) ∨ (∀ B, W A B = 0) := by
    by_contra! hc
    obtain ⟨⟨B,hB⟩,⟨C,hC⟩⟩ := hc
    have hB' := (hpair A B).resolve_left hB
    have hC' := (hpair A C).resolve_right hC
    have hT : T A (B+C) = T A B + T A C := by dsimp only [T]; simp only [mul_add, map_add]; abel
    have hW : W A (B+C) = W A B + W A C := by dsimp only [W]; simp only [mul_add, map_add, add_mul]; abel
    rcases hpair A (B+C) with h | h
    · exact hB (by simpa [hT,hC'] using h)
    · exact hC (by simpa [hW,hB'] using h)
  suffices (∀ A B, T A B = 0) ∨ (∀ A B, W A B = 0) by simpa [T,W,sub_eq_zero] using this
  by_contra! hc
  obtain ⟨⟨A,B,hB⟩,⟨C,D,hD⟩⟩ := hc
  have hA' := (hrow A).resolve_left (fun q => hB (q B))
  have hC' := (hrow C).resolve_right (fun q => hD (q D))
  have hT (F : Mat n) : T (A+C) F = T A F + T C F := by dsimp only [T]; simp only [map_add,add_mul]; abel
  have hW (F : Mat n) : W (A+C) F = W A F + W C F := by dsimp only [W]; simp only [mul_add,map_add,add_mul]; abel
  rcases hrow (A+C) with h | h
  · exact hB (by simpa [hT,hC'] using h B)
  · exact hD (by simpa [hW,hA'] using h D)

lemma inner_form {n : ℕ} (k : Fin n) (g : Mat n →ₗ[ℝ] Mat n) (hg : Function.Injective g)
    (hm : ∀ A B, g (A*B) = g A*g B) : ∃ U : GLM n, ∀ A, g A = cg U A := by
  have hk : g (E k k) ≠ 0 := by
    intro h
    have q := congrArg (fun X : Mat n => X k k) (hg (h.trans (map_zero g).symm))
    simp at q
  obtain ⟨j,hj⟩ : ∃ j, (g (E k k)).col j ≠ 0 := by
    by_contra! h
    apply hk
    ext i j
    exact congrFun (h j) i
  let v := (g (E k k)).col j
  have hv : g (E k k) *ᵥ v = v := by
    change g (E k k) *ᵥ (g (E k k)).col j = _
    rw [← mul_col, ← hm, Emul, if_pos rfl]
  let P : Mat n := Matrix.of fun a i => (g (E i k) *ᵥ v) a
  have hP (i : Fin n) : P.col i = g (E i k) *ᵥ v := rfl
  have hmul (i l : Fin n) : g (E l i) * P = P * E l i := by
    ext a b
    change ((g (E l i) * P).col b) a = _
    rw [mul_col, hP, Matrix.mulVec_mulVec, ← hm, Emul]
    by_cases h : b = i
    · subst b
      simp [Matrix.mul_apply, Matrix.single_apply, P]
    · simp [Ne.symm h, Matrix.mul_apply, P]
  have hdet : P.det ≠ 0 := by
    intro hz
    obtain ⟨x, hx, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    apply hx
    ext i
    have q : P *ᵥ (E k i *ᵥ x) = 0 := by rw [Matrix.mulVec_mulVec, ← hmul, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_zero]
    have hsingle : E k i *ᵥ x = x i • Pi.single k 1 := by
      ext a
      by_cases ha : a = k <;> simp [ha, Matrix.single_mulVec, Pi.single_eq_of_ne]
    rw [hsingle, Matrix.mulVec_smul, Matrix.mulVec_single_one, hP, hv] at q
    exact (smul_eq_zero.mp q).resolve_right hj
  obtain ⟨U,hU⟩ := (Matrix.isUnit_iff_isUnit_det P).2 (isUnit_iff_ne_zero.mpr hdet)
  have hcomp : ∀ A : Mat n, g A * P = P * A := by
    intro A
    rw [mat_expand A]
    simp only [map_sum, map_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hmul]
  refine ⟨U, fun A => ?_⟩
  calc
    g A = (g A * (↑U : Mat n)) * (↑(U⁻¹) : Mat n) := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = cg U A := by rw [cg, hU, hcomp]

lemma stable_conj {n : ℕ} (U : GLM n) (B : Mat n) : Hurwitz (cg U B) ↔ Hurwitz B := by
  change (∀ z : ℂ, ((cg U B).map Complex.ofRealHom).charpoly.IsRoot z → z.re < 0) ↔
    (∀ z : ℂ, (B.map Complex.ofRealHom).charpoly.IsRoot z → z.re < 0)
  simp only [Matrix.charpoly_map, char_cg]

lemma stable_trans {n : ℕ} (B : Mat n) : Hurwitz B.transpose ↔ Hurwitz B := by
  change (∀ z : ℂ, (B.transpose.map Complex.ofRealHom).charpoly.IsRoot z → z.re < 0) ↔
    (∀ z : ℂ, (B.map Complex.ofRealHom).charpoly.IsRoot z → z.re < 0)
  simp only [Matrix.charpoly_map, Matrix.charpoly_transpose]

lemma cg_inv_form {n : ℕ} (U : GLM n) (B : Mat n) :
    cg U B = (↑U⁻¹ : Mat n)⁻¹ * B * (↑U⁻¹ : Mat n) := by
  rw [← Matrix.coe_units_inv, inv_inv]

lemma unit_det_ne {n : ℕ} (U : GLM n) : (↑U : Mat n).det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp U.isUnit)

end OMA.S_mo_453589

open OMA.S_mo_453589 in
theorem OMA.solution : type_of% @OMA.S_mo_453589.main := by
  intro n hn f
  constructor
  · intro hf
    let k : Fin n := ⟨0, hn⟩
    obtain ⟨a,g,ha,hfg,hg,hcuts,hbij⟩ := normalize k f hf
    have ht := linear_trace k g hg (fun _ h => trace_image_sqzero g hcuts h)
    have hs := sq_pres g hbij.2 (trace_power_pres g (root_g_diag g hcuts hg ht))
    rcases jordan_mul g hbij.2 hs with hm | hm
    · obtain ⟨U,hU⟩ := inner_form k g hbij.1 hm
      exact ⟨a,↑U⁻¹,ha,unit_det_ne U⁻¹,Or.inl fun B => by rw [hfg,hU,cg_inv_form]⟩
    · let tr := Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ
      let g' := g.comp tr.toLinearMap
      have hm' (A B : Mat n) : g' (A*B) = g' A*g' B := by
        change g ((A*B).transpose) = g A.transpose * g B.transpose
        rw [Matrix.transpose_mul, hm]
      obtain ⟨U,hU⟩ := inner_form k g' (hbij.1.comp tr.injective) hm'
      refine ⟨a,↑U⁻¹,ha,unit_det_ne U⁻¹,Or.inr fun B => ?_⟩
      have q := hU B.transpose
      change g B.transpose.transpose = _ at q
      rw [Matrix.transpose_transpose] at q
      rw [hfg,q,cg_inv_form]
  · rintro ⟨c,A,hc,hA,h⟩ B
    obtain ⟨U,hU⟩ := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.mpr hA)
    have hconj (C : Mat n) : Hurwitz (A⁻¹ * C * A) ↔ Hurwitz C := by
      rw [← hU, ← Matrix.coe_units_inv]
      simpa only [cg, inv_inv] using stable_conj U⁻¹ C
    rcases h with h | h
    · rw [h, stable_scale _ hc, hconj]
    · rw [h, stable_scale _ hc, hconj, stable_trans]
