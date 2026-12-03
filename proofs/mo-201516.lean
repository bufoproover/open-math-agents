import OMAStatements.S_mo_201516

open Matrix
open scoped BigOperators
namespace OMA.MO201516
open Classical
variable {F : Type*} [Field F]
abbrev Mat (F : Type*) (n r : ℕ) := Matrix (Fin n) (Fin r) F

lemma toLin_matrix {n r : ℕ} (B : (Fin r → F) →ₗ[F] (Fin n → F)) : (LinearMap.toMatrix' B).mulVecLin = B :=
  Matrix.toLin'.apply_symm_apply B

lemma matrix_eq {n r : ℕ} {A B : Mat F n r} (h : A.mulVecLin = B.mulVecLin) : A = B :=
  Matrix.toLin'.injective h

lemma has_left {n r : ℕ} (A : Mat F n r) (h : A.rank = r) : ∃ B : Mat F r n, B * A = 1 := by
  have hr : Module.finrank F (LinearMap.range A.mulVecLin) = Module.finrank F (Fin r → F) := by
    simpa [Matrix.rank, Module.finrank_pi] using h
  have hi : LinearMap.ker A.mulVecLin = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have h := A.mulVecLin.finrank_range_add_finrank_ker
    omega
  obtain ⟨B, hB⟩ := LinearMap.exists_leftInverse_of_injective A.mulVecLin hi
  refine ⟨LinearMap.toMatrix' B, matrix_eq ?_⟩
  rwa [Matrix.mulVecLin_mul, toLin_matrix, Matrix.mulVecLin_one]

lemma has_rank_factor {n r : ℕ} (A : Mat F n r) : ∃ (E : Mat F n A.rank) (D : Mat F A.rank r), A = E * D ∧ E.rank = A.rank := by
  let e : LinearMap.range A.mulVecLin ≃ₗ[F] (Fin A.rank → F) := (Module.finBasis F (LinearMap.range A.mulVecLin)).equivFun
  let E := (LinearMap.range A.mulVecLin).subtype.comp e.symm.toLinearMap
  let D := e.toLinearMap.comp A.mulVecLin.rangeRestrict
  refine ⟨LinearMap.toMatrix' E, LinearMap.toMatrix' D, matrix_eq ?_, ?_⟩
  · rw [Matrix.mulVecLin_mul, toLin_matrix, toLin_matrix]
    apply LinearMap.ext
    intro x
    simp [E, D]
  · change Module.finrank F (LinearMap.range (Matrix.mulVecLin (LinearMap.toMatrix' E))) = _
    rw [toLin_matrix, LinearMap.finrank_range_of_inj]
    · simp
    · exact Subtype.val_injective.comp e.symm.injective

lemma factor_of_mul {n r k : ℕ} {A : Mat F n r} {P : Mat F r k} {E : Mat F n k} {L : Mat F k n}
    (h : A * P = E) (hE : E.rank = k) (hL : L * E = 1) (ha : A.rank ≤ k) : E * (L * A) = A := by
  have hh : LinearMap.range E.mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rw [← h, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have heq : LinearMap.range E.mulVecLin = LinearMap.range A.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le hh
    change A.rank ≤ E.rank
    simpa only [hE] using ha
  apply matrix_eq
  simp only [Matrix.mulVecLin_mul]
  apply LinearMap.ext
  intro x
  have hx : A.mulVecLin x ∈ LinearMap.range E.mulVecLin := by
    rw [heq]
    exact LinearMap.mem_range_self _ _
  obtain ⟨y, hy⟩ := hx
  have hl := congrArg (fun M : Mat F k k => M.mulVecLin y) hL
  simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply, Matrix.mulVecLin_one, LinearMap.id_apply] at hl
  simp only [LinearMap.comp_apply, ← hy, hl]

lemma rank_of_right {n k : ℕ} {B : Mat F k n} {A : Mat F n k} (h : B * A = 1) : A.rank = k := by
  apply le_antisymm A.rank_le_width
  have hh := Matrix.rank_mul_le_right B A
  simpa [h] using hh

lemma full_unit {r : ℕ} (A : Mat F r r) (h : A.rank = r) : IsUnit A.det := by
  obtain ⟨B, hB⟩ := has_left A h
  have hh : IsUnit (B.det * A.det) := by rw [← Matrix.det_mul, hB, Matrix.det_one]; exact isUnit_one
  exact isUnit_of_mul_isUnit_right hh

noncomputable def left {n r : ℕ} (A : Mat F n r) : Mat F r n :=
  if h : A.rank = r then Classical.choose (has_left A h) else 0

lemma left_spec {n r : ℕ} (A : Mat F n r) (h : A.rank = r) : left A * A = 1 := by
  simpa only [left, dif_pos h] using Classical.choose_spec (has_left A h)

lemma trace_pair {n r : ℕ} (C : Mat F n r) (h : C ≠ 0) (x : F) : ∃ D : Mat F r n, Matrix.trace (D * C) = x := by
  classical
  have hc : ∃ i j, C i j ≠ 0 := by
    by_contra! hh
    exact h (Matrix.ext hh)
  obtain ⟨i, j, hij⟩ := hc
  refine ⟨Matrix.single j i (x / C i j), ?_⟩
  rw [Matrix.trace_single_mul]
  exact div_mul_cancel₀ _ hij

lemma trace_cycle {n r : ℕ} (A : Mat F n r) (B : Mat F r n) : Matrix.trace (A * B) = Matrix.trace (B * A) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm]

lemma sum_along {α β : Type*} [Fintype α] [Fintype β] (e : α → β) (he : Function.Injective e)
    (f : β → ℂ) (hf : ∀ b, (¬ ∃ a, e a = b) → f b = 0) : (∑ a, f (e a)) = ∑ b, f b := by
  classical
  rw [← Finset.sum_image (fun a _ b _ h => he h)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro b _ hb
  apply hf b
  simpa using hb

open OMA.S_mo_201516
lemma independent_rows {n r : ℕ} (A : Mat F n r) (B : Mat F r n) (h : B * A = 1) : LinearIndependent F B := by
  have ht : A.transpose * B.transpose = 1 := by simpa using congrArg Matrix.transpose h
  change LinearIndependent F B.transpose.col
  apply Matrix.mulVec_injective_iff.mp
  intro x y hxy
  have h' : A.transpose *ᵥ (B.transpose *ᵥ x) = A.transpose *ᵥ (B.transpose *ᵥ y) := congrArg (fun z => A.transpose *ᵥ z) hxy
  simpa only [Matrix.mulVec_mulVec, ht, Matrix.one_mulVec] using h'

lemma trunc_coeff {n r : ℕ} (hrn : r ≤ n) (g : Matrix.GeneralLinearGroup (Fin n) F) (v : X F n r →₀ ℂ) :
    ((truncate hrn).comp (S_mo_201516.translate g)) v 1 =
      v.sum (fun A z => if (g : Mat F n n).submatrix (Fin.castLE hrn) id * A.val = 1 then z else 0) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.sum_add_index']
    · intro A; split_ifs <;> rfl
    · intro A a b; split_ifs <;> simp
  | single A z =>
    rw [Finsupp.sum_single_index (by split_ifs <;> rfl)]
    simp only [LinearMap.comp_apply, S_mo_201516.translate, Finsupp.linearCombination_single]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    simp only [truncate, Finsupp.linearCombination_single, one_smul]
    let B : Mat F r r := ((g : Mat F n n) * A.val).submatrix (Fin.castLE hrn) id
    have hB : B = (g : Mat F n n).submatrix (Fin.castLE hrn) id * A.val := by
      ext i j
      rfl
    rw [← hB]
    change z * (if h : B.det ≠ 0 then Finsupp.single (Matrix.GeneralLinearGroup.mkOfDetNeZero B h) (1 : ℂ) else 0) 1 = _
    split_ifs with h h' h'
    · have he : Matrix.GeneralLinearGroup.mkOfDetNeZero B h = 1 := Units.ext h'
      simp [he]
    · have he : Matrix.GeneralLinearGroup.mkOfDetNeZero B h ≠ 1 := fun hh => h' (congrArg Units.val hh)
      simp [Finsupp.single_eq_of_ne (Ne.symm he)]
    · exact (h (by simp [h'])).elim
    · simp

variable [Fintype F]
lemma extend_rows {n r : ℕ} (hrn : r ≤ n) (B : Mat F r n) (hB : LinearIndependent F B) :
    ∃ g : Matrix.GeneralLinearGroup (Fin n) F, (g : Mat F n n).submatrix (Fin.castLE hrn) id = B := by
  classical
  let b := Module.Basis.sumExtend hB
  let t := Module.Basis.sumExtendIndex hB
  let : Fintype t := Fintype.ofFinite _
  have hc : r + Fintype.card t = n := by
    have h := Module.finrank_eq_card_basis b
    simpa [Module.finrank_pi] using h.symm
  let e : Fin r ⊕ t ≃ Fin n := ((Equiv.refl _).sumCongr (Fintype.equivFin t)).trans (finSumFinEquiv.trans (finCongr hc))
  have he (i : Fin r) : e (Sum.inl i) = Fin.castLE hrn i := by
    apply Fin.ext
    rfl
  let b' := b.reindex e
  let G : Mat F n n := Matrix.of b'
  have hG : IsUnit G := by
    have hm : G.transpose = LinearMap.toMatrix' b'.equivFun.symm.toLinearMap := by
      ext i j
      simp only [G, transpose_apply, of_apply, LinearMap.toMatrix'_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_symm_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · simp
    rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose, hm, ← Matrix.isUnit_iff_isUnit_det]
    apply IsUnit.of_mul_eq_one (LinearMap.toMatrix' b'.equivFun.toLinearMap)
    apply matrix_eq
    rw [Matrix.mulVecLin_mul, toLin_matrix, toLin_matrix, Matrix.mulVecLin_one]
    apply LinearMap.ext
    intro x
    exact b'.equivFun.symm_apply_apply x
  refine ⟨hG.unit, ?_⟩
  rw [hG.unit_spec]
  ext i j
  change b' (Fin.castLE hrn i) j = B i j
  rw [← he, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  apply congrFun _ j
  simp only [b, Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.coe_extend]
  rfl

lemma char_exists : ∃ ψ : AddChar F ℂ, ∃ x, ψ x ≠ 1 := by
  let : NeZero (ringChar F) := ⟨(CharP.char_is_prime F _).ne_zero⟩
  let : Algebra (ZMod (ringChar F)) F := ZMod.algebra _ _
  obtain ⟨x, hx⟩ := FiniteField.trace_to_zmod_nondegenerate F (one_ne_zero : (1 : F) ≠ 0)
  let χ := ZMod.stdAddChar (N := ringChar F)
  refine ⟨χ.compAddMonoidHom (Algebra.trace (ZMod (ringChar F)) F).toAddMonoidHom, x, ?_⟩
  change χ (Algebra.trace (ZMod (ringChar F)) F x) ≠ 1
  intro h
  apply hx
  rw [one_mul]
  exact ZMod.injective_stdAddChar (N := ringChar F) (h.trans χ.map_zero_eq_one.symm)

lemma orth {n r : ℕ} (ψ : AddChar F ℂ) (hψ : ∃ x, ψ x ≠ 1) (C : Mat F n r) :
    (∑ B : Mat F r n, ψ (Matrix.trace (B * C))) =
      if C = 0 then (Fintype.card (Mat F r n) : ℂ) else 0 := by
  classical
  split_ifs with h
  · simp [h]
  obtain ⟨x, hx⟩ := hψ
  obtain ⟨D, hD⟩ := trace_pair C h x
  let s : ℂ := ∑ B : Mat F r n, ψ (Matrix.trace (B * C))
  have he : s = ψ x * s := calc
    s = ∑ B : Mat F r n, ψ (Matrix.trace ((D + B) * C)) :=
      (Equiv.sum_comp (Equiv.addLeft D) (fun B => ψ (Matrix.trace (B * C)))).symm
    _ = ψ x * s := by
      simp [s, Matrix.add_mul, Matrix.trace_add, ψ.map_add_eq_mul, hD, Finset.mul_sum]
  exact (mul_eq_zero.mp (show (ψ x - 1) * s = 0 by linear_combination -he)).resolve_left (sub_ne_zero.mpr hx)

noncomputable def ft {n r : ℕ} (ψ : AddChar F ℂ) (f : Mat F n r → ℂ) (B : Mat F r n) : ℂ :=
  ∑ A, f A * ψ (Matrix.trace (B * A))

lemma ft_inv {n r : ℕ} (ψ : AddChar F ℂ) (hψ : ∃ x, ψ x ≠ 1)
    (f : Mat F n r → ℂ) (C : Mat F n r) :
    ft ψ (ft ψ f) (-C) = (Fintype.card (Mat F r n) : ℂ) * f C := by
  classical
  unfold ft
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← ψ.map_add_eq_mul, trace_cycle (-C), ← Matrix.trace_add, ← Matrix.mul_add, orth ψ hψ, ← sub_eq_add_neg, sub_eq_zero]
  simp [mul_comm]

lemma ft_inj {n r : ℕ} (ψ : AddChar F ℂ) (hψ : ∃ x, ψ x ≠ 1)
    (f : Mat F n r → ℂ) (h : ∀ B, ft ψ f B = 0) : ∀ C, f C = 0 := by
  intro C
  have hh := ft_inv ψ hψ f C
  have hzero : ft ψ (ft ψ f) (-C) = 0 := by
    rw [show ft ψ f = 0 by funext B; exact h B]
    simp [ft]
  rw [hzero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

lemma marginal {n r k : ℕ} (ψ : AddChar F ℂ) (hψ : ∃ x, ψ x ≠ 1)
    (f : Mat F n r → ℂ) (P : Mat F r k) (h : ∀ Q : Mat F k n, ft ψ f (P * Q) = 0) (E : Mat F n k) :
    (∑ A, if A * P = E then f A else 0) = 0 := by
  classical
  apply ft_inj ψ hψ (fun E => ∑ A, if A * P = E then f A else 0) _ E
  intro Q
  unfold ft
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ A, f A * ψ (Matrix.trace (Q * (A * P))) := by
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.sum_eq_single (A * P)]
      · simp
      · intro E _ hE
        simp [Ne.symm hE]
      · simp
    _ = ft ψ f (P * Q) := by
      unfold ft
      apply Finset.sum_congr rfl
      intro A _
      rw [← Matrix.mul_assoc, trace_cycle (Q * A), ← Matrix.mul_assoc]
    _ = 0 := h Q

noncomputable def mass {n r : ℕ} (A : Mat F n r) : ℂ := ∑ B : Mat F r n, if B * A = 1 then 1 else 0

lemma mass_ne {n r : ℕ} (A : Mat F n r) (L : Mat F r n) (hL : L * A = 1) : mass A ≠ 0 := by
  classical
  have hh : (Finset.univ.filter (fun B : Mat F r n => B * A = 1)).Nonempty := ⟨L, by simp [hL]⟩
  unfold mass
  rw [← Finset.sum_filter]
  simp [Finset.Nonempty.card_ne_zero hh]

lemma fiber {n r : ℕ} (ψ : AddChar F ℂ) (hψ : ∃ x, ψ x ≠ 1)
    (A C : Mat F n r) (L : Mat F r n) (hL : L * A = 1) :
    (∑ B : Mat F r n, if B * A = 1 then ψ (Matrix.trace (B * C)) else 0) =
       if A * (L * C) = C then mass A * ψ (Matrix.trace (L * C)) else 0 := by
  classical
  split_ifs with h
  · unfold mass
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro B _
    split_ifs with hB
    · have he : B * C = L * C := calc
        B * C = B * (A * (L * C)) := congrArg (B * ·) h.symm
        _ = L * C := by rw [← Matrix.mul_assoc, hB, Matrix.one_mul]
      simp [he]
    · simp
  obtain ⟨x, hx⟩ := hψ
  have hc : (1 - A * L) * C ≠ 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, sub_ne_zero]
    exact Ne.symm h
  obtain ⟨D, hD⟩ := trace_pair _ hc x
  let H : Mat F r n := D * (1 - A * L)
  have ha : H * A = 0 := by simp [H, Matrix.mul_assoc, Matrix.sub_mul, hL]
  have ht : Matrix.trace (H * C) = x := by simpa only [H, Matrix.mul_assoc] using hD
  let s : ℂ := ∑ B : Mat F r n, if B * A = 1 then ψ (Matrix.trace (B * C)) else 0
  have he : s = ψ x * s := calc
    s = ∑ B : Mat F r n, if (H+B) * A = 1 then ψ (Matrix.trace ((H+B) * C)) else 0 :=
      (Equiv.sum_comp (Equiv.addLeft H) (fun B => if B * A = 1 then ψ (Matrix.trace (B * C)) else 0)).symm
    _ = ψ x * s := by
      simp only [s, Finset.mul_sum, Matrix.add_mul, ha, zero_add, Matrix.trace_add, ht, ψ.map_add_eq_mul]
      apply Finset.sum_congr rfl
      intro B _
      split_ifs <;> simp
  exact (mul_eq_zero.mp (show (ψ x - 1) * s = 0 by linear_combination -he)).resolve_left (sub_ne_zero.mpr hx)

abbrev Separates (F : Type*) [Field F] [Fintype F] (n r : ℕ) : Prop :=
  ∀ f : Mat F n r → ℂ, (∀ A, A.rank ≠ r → f A = 0) →
    (∀ B : Mat F r n, (∑ A : Mat F n r, if B * A = 1 then f A else 0) = 0) → ∀ A, f A = 0

-- For singular support, a maximal-rank image reduces the problem to lower rank.
lemma singular {r : ℕ} (ψ : AddChar F ℂ) (hψ : ∃ x, ψ x ≠ 1)
    (ih : ∀ k < r, Separates F r k)
    (f : Mat F r r → ℂ) (hf : ∀ A, A.rank = r → f A = 0) (hft : ∀ B, B.rank < r → ft ψ f B = 0) :
    ∀ A, f A = 0 := by
  classical
  by_contra! hh
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun A => f A ≠ 0)) Matrix.rank
    (by obtain ⟨A, hA⟩ := hh; exact ⟨A, by simp [hA]⟩)
  have hAz : f A ≠ 0 := (Finset.mem_filter.mp hA).2
  have hlt : A.rank < r := lt_of_le_of_ne A.rank_le_width (fun h => hAz (hf A h))
  obtain ⟨E, D, hd, hE⟩ := has_rank_factor A
  obtain ⟨L, hL⟩ := has_left E hE
  let g : Mat F r A.rank → ℂ := fun T => if T.rank = A.rank then f (E * T.transpose) else 0
  have hg : ∀ B : Mat F A.rank r, (∑ T : Mat F r A.rank, if B * T = 1 then g T else 0) = 0 := by
    intro B
    have hm := marginal ψ hψ f B.transpose (fun Q => hft _ ((Matrix.rank_mul_le_left _ _).trans_lt
      ((B.transpose.rank_le_width).trans_lt hlt))) E
    let e : Mat F r A.rank → Mat F r r := fun T => E * T.transpose
    have he : Function.Injective e := by
      intro X Y h
      have h' := congrArg (L * ·) h
      simpa [e, ← Matrix.mul_assoc, hL] using h'
    have hs := sum_along e he (fun C => if C * B.transpose = E then f C else 0) (by
      intro C hc
      by_cases h : C * B.transpose = E
      · rw [if_pos h]
        by_contra hn
        exact hc ⟨(L * C).transpose, by simpa [e] using factor_of_mul h hE hL (hmax C (by simp [hn]))⟩
      · simp [h])
    rw [← hs] at hm
    convert hm using 1
    apply Finset.sum_congr rfl
    intro T _
    have heq : e T * B.transpose = E ↔ B * T = 1 := by
      constructor
      · intro h
        have h' := congrArg (L * ·) h
        have ht : T.transpose * B.transpose = 1 := by simpa [e, ← Matrix.mul_assoc, hL] using h'
        simpa using congrArg Matrix.transpose ht
      · intro h
        have ht : T.transpose * B.transpose = 1 := by simpa using congrArg Matrix.transpose h
        simp [e, Matrix.mul_assoc, ht]
    by_cases ht : B * T = 1
    · simp [ht, heq.mpr ht, g, e, rank_of_right ht]
    · simp [ht, mt heq.mp ht]
  have hz := ih _ hlt g (by intro T hT; simp [g, hT]) hg D.transpose
  have hD : D.transpose.rank = A.rank := by
    apply le_antisymm D.transpose.rank_le_width
    rw [Matrix.rank_transpose]
    exact (congrArg Matrix.rank hd).le.trans (Matrix.rank_mul_le_right E D)
  exact hAz (by simpa [g, hD, ← hd] using hz)

-- Fourier inversion transfers the singular-support result to full-rank support.
lemma nonsingular {r : ℕ} (ψ : AddChar F ℂ) (hψ : ∃ x, ψ x ≠ 1)
    (ih : ∀ k < r, Separates F r k) (f : Mat F r r → ℂ)
    (hf : ∀ A, A.rank ≠ r → f A = 0) (hft : ∀ B, B.rank = r → ft ψ f B = 0) : ∀ A, f A = 0 := by
  have h : ∀ B : Mat F r r, B.rank < r → ft ψ (ft ψ f) B = 0 := by
    intro B hB
    have he := ft_inv ψ hψ f (-B)
    have hr : (-B).rank = B.rank := by
      rw [← neg_one_mul B, Matrix.rank_mul_eq_right_of_isUnit_det]
      exact (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one.neg)
    rw [neg_neg] at he
    rw [he, hf _ (by omega), mul_zero]
  exact ft_inj ψ hψ f (singular ψ hψ ih (ft ψ f) hft h)

lemma averaged {n r : ℕ} (ψ : AddChar F ℂ) (hψ : ∃ x, ψ x ≠ 1) (f : Mat F n r → ℂ)
    (hf : ∀ A, A.rank ≠ r → f A = 0)
    (h : ∀ B : Mat F r n, (∑ A : Mat F n r, if B * A = 1 then f A else 0) = 0)
    (C : Mat F n r) :
    (∑ A : Mat F n r, if A * (left A * C) = C then f A * mass A * ψ (Matrix.trace (left A * C)) else 0) = 0 := by
  classical
  have hh : (∑ B : Mat F r n, (∑ A : Mat F n r, if B * A = 1 then f A else 0) * ψ (Matrix.trace (B * C))) = 0 := by simp [h]
  simp_rw [Finset.sum_mul] at hh
  rw [Finset.sum_comm] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro A _
  simp_rw [ite_mul, zero_mul]
  by_cases ha : A.rank = r
  · calc
      _ = f A * (if A * (left A * C) = C then mass A * ψ (Matrix.trace (left A * C)) else 0) := by split_ifs <;> simp [mul_assoc]
      _ = _ := by rw [← fiber ψ hψ A C (left A) (left_spec A ha), Finset.mul_sum]; apply Finset.sum_congr rfl; intro B _; split_ifs <;> simp
  · simp [hf A ha]

set_option maxHeartbeats 800000 in
lemma separates (ψ : AddChar F ℂ) (hψ : ∃ x, ψ x ≠ 1) (r : ℕ) : ∀ n, Separates F n r := by
  classical
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro n f hf h E
    by_contra hnot
    by_cases hE : E.rank = r
    swap
    · exact hnot (hf E hE)
    let L := left E
    have hL : L * E = 1 := left_spec E hE
    let g : Mat F r r → ℂ := fun U => if U.rank = r then f (E * U⁻¹) * mass (E * U⁻¹) else 0
    have hg (D : Mat F r r) (hD : D.rank = r) : ft ψ g D = 0 := by
      let C := E * D
      have hdu := full_unit D hD
      have hC : C.rank = r := by simpa [C, hE] using Matrix.rank_mul_eq_left_of_isUnit_det D E hdu
      let S := {U : Mat F r r // U.rank = r}
      let : Fintype S := Fintype.ofFinite _
      let e : S → Mat F n r := fun U => E * U.val⁻¹
      have he : Function.Injective e := by
        intro U V hUV
        apply Subtype.ext
        have hh := congrArg (L * ·) hUV
        have heq : U.val⁻¹ = V.val⁻¹ := by simpa [e, ← Matrix.mul_assoc, hL] using hh
        exact Matrix.inv_inj heq (full_unit U.val U.property)
      let w : Mat F n r → ℂ := fun A => if A * (left A * C) = C then f A * mass A * ψ (Matrix.trace (left A * C)) else 0
      have hs := sum_along e he w (by
        intro A ha
        by_cases hh : A * (left A * C) = C
        · by_cases hr : A.rank = r
          · have hfac := factor_of_mul hh hC (left_spec C hC) (le_of_eq hr)
            let V := D * (left C * A)
            have hv : E * V = A := by simpa [C, V, Matrix.mul_assoc] using hfac
            have hvR : V.rank = r := by
              apply le_antisymm V.rank_le_width
              have hr' := Matrix.rank_mul_le_right E V
              rwa [hv, hr] at hr'
            have hvi := full_unit V hvR
            have hvI : V⁻¹.rank = r := (Matrix.rank_of_isUnit _ (Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hvi))).trans (Fintype.card_fin _)
            exact (ha ⟨⟨V⁻¹, hvI⟩, by simpa [e, Matrix.nonsing_inv_nonsing_inv _ hvi] using hv⟩).elim
          · simp [w, hf A hr, hh]
        · simp [w, hh])
      have hh : (∑ U : S, w (e U)) = 0 := hs.trans (averaged ψ hψ f hf h C)
      have hsub := sum_along (fun U : S => U.val) Subtype.val_injective
        (fun U => g U * ψ (Matrix.trace (D * U))) (by
          intro U hu
          by_cases hr : U.rank = r
          · exact (hu ⟨⟨U, hr⟩, rfl⟩).elim
          · simp [g, hr])
      unfold ft
      rw [← hsub, ← hh]
      apply Finset.sum_congr rfl
      intro U _
      have hu := full_unit U.val U.property
      have hru : (e U).rank = r := by
        simpa [e, hE] using Matrix.rank_mul_eq_left_of_isUnit_det U.val⁻¹ E (Matrix.isUnit_nonsing_inv_det _ hu)
      have hleft := left_spec (e U) hru
      have hEU : e U * U.val = E := by simp [e, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu]
      have hterm : left (e U) * C = U.val * D := by
        rw [show C = e U * U.val * D by rw [hEU], Matrix.mul_assoc, ← Matrix.mul_assoc (left (e U)), hleft, Matrix.one_mul]
      have hcond : e U * (left (e U) * C) = C := by rw [hterm, ← Matrix.mul_assoc, hEU]
      rw [show w (e U) = f (e U) * mass (e U) * ψ (Matrix.trace (left (e U) * C)) from if_pos hcond, hterm, trace_cycle U.val D]
      simp [g, e, U.property]
    have hz := nonsingular ψ hψ (fun k hk => ih k hk r) g (by intro U hu; simp [g, hu]) hg 1
    have hz' : f E * mass E = 0 := by simpa [g] using hz
    exact hnot ((mul_eq_zero.mp hz').resolve_right (mass_ne E L hL))

end OMA.MO201516

open OMA.S_mo_201516 OMA.MO201516

theorem OMA.solution : type_of% @OMA.S_mo_201516.main := by
  intro q n r F _ _ hq hr hrn
  classical
  apply le_antisymm _ bot_le
  intro v hv
  rw [Submodule.mem_bot]
  let f : Mat F n r → ℂ := fun A => if h : A.rank = r then v ⟨A, h⟩ else 0
  have hf : ∀ A, A.rank ≠ r → f A = 0 := by intro A h; simp [f, h]
  have hfa (A : X F n r) : f A.val = v A := by simp only [f, dif_pos A.property]
  have h : ∀ B : Mat F r n, (∑ A : Mat F n r, if B * A = 1 then f A else 0) = 0 := by
    intro B
    by_cases hB : ∃ A : Mat F n r, B * A = 1
    · obtain ⟨A, hA⟩ := hB
      obtain ⟨g, hg⟩ := extend_rows hrn B (independent_rows A B hA)
      have hle := iInf_le (fun g : Matrix.GeneralLinearGroup (Fin n) F => LinearMap.ker ((truncate (F := F) hrn).comp (S_mo_201516.translate g))) g
      have hv' := SetLike.le_def.mp hle hv
      rw [LinearMap.mem_ker] at hv'
      have he := trunc_coeff hrn g v
      rw [hv', Finsupp.zero_apply, hg] at he
      let : Fintype (X F n r) := Fintype.ofFinite _
      rw [Finsupp.sum_fintype _ _ (by intro A; split_ifs <;> rfl)] at he
      have hs := sum_along (fun A : X F n r => A.val) Subtype.val_injective
        (fun A => if B * A = 1 then f A else 0) (by
          intro A hA
          have hn : A.rank ≠ r := fun hr => hA ⟨⟨A, hr⟩, rfl⟩
          simp [hf A hn])
      rw [← hs]
      simpa only [hfa] using he.symm
    · exact Finset.sum_eq_zero (fun A _ => if_neg (fun he => hB ⟨A, he⟩))
  obtain ⟨ψ, hψ⟩ := char_exists (F := F)
  have hz := separates ψ hψ r n f hf h
  ext A
  simpa only [hfa, Finsupp.zero_apply] using hz A.val
