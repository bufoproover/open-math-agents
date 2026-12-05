import OMAStatements.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

def IsMaxSubdet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (Δ : ℕ) : Prop :=
  IsGreatest
    {d : ℕ | ∃ (k : ℕ) (r : Fin k ↪ Fin m) (s : Fin k ↪ Fin n),
      d = (A.submatrix (fun i => r i) (fun j => s j)).det.natAbs}
    Δ

def feasibleSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (I : Set (Fin n)) : Set (Fin n → ℝ) :=
  {x | (∀ i : Fin m, (A.map (fun a : ℤ => (a : ℝ))).mulVec x i ≤ (b i : ℝ)) ∧
    (∀ j ∈ I, ∃ a : ℤ, (a : ℝ) = x j)}

def IsOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℝ) (I : Set (Fin n)) (x : Fin n → ℝ) : Prop :=
  x ∈ feasibleSet A b I ∧ IsMaxOn (dotProduct c) (feasibleSet A b I) x

def Claim : Prop :=
    ∃ f : ℕ → ℝ,
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
        (c : Fin n → ℝ) (Δ : ℕ) (I J : Set (Fin n)),
        IsMaxSubdet A Δ →
        (∃ z : Fin n → ℝ, IsOptimal A b c J z) →
        ∀ w : Fin n → ℝ, IsOptimal A b c I w →
          ∃ z : Fin n → ℝ, IsOptimal A b c J z ∧ ‖w - z‖ ≤ f Δ

end Src.S_arxiv_1801_08751


open Matrix

namespace Src.S_arxiv_1801_08751

/-- A column is a signed interval: entries are a fixed sign `s = ±1` on `[l, r)` and zero elsewhere. -/
def IsSignedIntervalCol {n : ℕ} (c : Fin n → ℤ) : Prop :=
  ∃ l r : ℕ, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
    ∀ i : Fin n, c i = if l ≤ i.val ∧ i.val < r then s else 0

/-- A matrix whose every column is a signed interval. -/
def IsSignedIntervalMatrix {n : ℕ} {ι : Type*} (M : Matrix (Fin n) ι ℤ) : Prop :=
  ∀ j, IsSignedIntervalCol (fun i => M i j)

lemma det_eq_mul_det_schur {t : ℕ} (S : Matrix (Fin (t+1)) (Fin (t+1)) ℤ)
    (hp : S 0 0 = 1 ∨ S 0 0 = -1) :
    S.det = S 0 0 * (Matrix.of (fun i j : Fin t =>
      S i.succ j.succ - S i.succ 0 * S 0 j.succ * S 0 0)).det := by
  classical
  let e : Fin 1 ⊕ Fin t ≃ Fin (t+1) :=
    finSumFinEquiv.trans (finCongr (by omega : 1 + t = t + 1))
  let S' : Matrix (Fin 1 ⊕ Fin t) (Fin 1 ⊕ Fin t) ℤ := S.submatrix e e
  have hdet : S'.det = S.det := det_submatrix_equiv_self e S
  have e_inl : e (Sum.inl 0) = 0 := by
    apply Fin.ext
    simp [e, finSumFinEquiv_apply_left]
  have e_inr : ∀ i : Fin t, e (Sum.inr i) = i.succ := by
    intro i
    apply Fin.ext
    simp [e, finSumFinEquiv_apply_right]
  let A : Matrix (Fin 1) (Fin 1) ℤ := S'.toBlocks₁₁
  let B : Matrix (Fin 1) (Fin t) ℤ := S'.toBlocks₁₂
  let C : Matrix (Fin t) (Fin 1) ℤ := S'.toBlocks₂₁
  let D : Matrix (Fin t) (Fin t) ℤ := S'.toBlocks₂₂
  have hblocks : S' = fromBlocks A B C D := (fromBlocks_toBlocks S').symm
  have hA00 : A 0 0 = S 0 0 := by
    change S' (Sum.inl 0) (Sum.inl 0) = S 0 0
    simp [S', e_inl]
  have hB : ∀ j : Fin t, B 0 j = S 0 j.succ := by
    intro j
    change S' (Sum.inl 0) (Sum.inr j) = S 0 j.succ
    simp [S', e_inl, e_inr]
  have hC : ∀ i : Fin t, C i 0 = S i.succ 0 := by
    intro i
    change S' (Sum.inr i) (Sum.inl 0) = S i.succ 0
    simp [S', e_inl, e_inr]
  have hD : ∀ i j : Fin t, D i j = S i.succ j.succ := by
    intro i j
    change S' (Sum.inr i) (Sum.inr j) = S i.succ j.succ
    simp [S', e_inr]
  have hAA : A * A = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    change (A * A) 0 0 = 1
    rw [Matrix.mul_apply, Fin.sum_univ_one, hA00]
    rcases hp with h | h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
  letI : Invertible A := ⟨A, hAA, hAA⟩
  have hinv : ⅟A = A := invOf_eq_right_inv hAA
  have hpivot : S'.det = A.det * (D - C * ⅟A * B).det := by
    rw [hblocks]
    exact det_fromBlocks₁₁ A B C D
  have hdetA : A.det = S 0 0 := by
    rw [det_fin_one]
    exact hA00
  have hschur : D - C * ⅟A * B = Matrix.of (fun i j : Fin t =>
      S i.succ j.succ - S i.succ 0 * S 0 j.succ * S 0 0) := by
    ext i j
    change (D - C * ⅟A * B) i j = _
    rw [hinv]
    simp [Matrix.mul_apply, Fin.sum_univ_one, hD, hC, hB, hA00]
    ring
  rw [← hdet, hpivot, hdetA, hschur]

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

lemma IsSignedIntervalCol.succ {t : ℕ} {c : Fin (t+1) → ℤ} (h : IsSignedIntervalCol c) :
    IsSignedIntervalCol (fun i : Fin t => c i.succ) := by
  rcases h with ⟨l, r, s, hs, hc⟩
  refine ⟨l - 1, r - 1, s, hs, ?_⟩
  intro i
  dsimp
  rw [hc i.succ]
  have hval : (i.succ : Fin (t+1)).val = i.val + 1 := rfl
  congr 1
  exact propext (by rw [hval]; omega)

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

lemma IsSignedIntervalCol.schur {t : ℕ} {p c : Fin (t+1) → ℤ}
    (hp : IsSignedIntervalCol p) (hp0 : p 0 ≠ 0) (hc : IsSignedIntervalCol c) :
    IsSignedIntervalCol (fun i : Fin t => c i.succ - p i.succ * c 0 * p 0) := by
  rcases hp with ⟨lp, rp, sp, hsp, hpint⟩
  rcases hc with ⟨lc, rc, sc, hsc, hcint⟩
  have hp0eq := hpint 0
  by_cases hpcond : lp ≤ 0 ∧ 0 < rp
  · have hlp : lp = 0 := Nat.le_zero.mp hpcond.1
    have hrp : 0 < rp := hpcond.2
    have hp00 : p 0 = sp := by simpa [hpcond] using hp0eq
    subst lp
    by_cases hc0 : c 0 = 0
    · -- column absent at row 0: just shift
      have hshift := IsSignedIntervalCol.succ (⟨lc, rc, sc, hsc, hcint⟩ : IsSignedIntervalCol c)
      rcases hshift with ⟨l', r', s', hs', h'⟩
      refine ⟨l', r', s', hs', ?_⟩
      intro i
      dsimp
      have := h' i
      dsimp at this
      simpa [hc0] using this
    · -- both columns start at row 0: difference of intervals
      have hc0eq := hcint 0
      by_cases hccond : lc ≤ 0 ∧ 0 < rc
      · have hlc : lc = 0 := Nat.le_zero.mp hccond.1
        have hrc : 0 < rc := hccond.2
        have hc00 : c 0 = sc := by simpa [hccond] using hc0eq
        subst lc
        refine ⟨min rp rc - 1, max rp rc - 1, if rc ≥ rp then sc else -sc, ?_, ?_⟩
        · by_cases hrc' : rc ≥ rp
          · simpa [hrc'] using hsc
          · have : -sc = 1 ∨ -sc = -1 := by rcases hsc with rfl | rfl <;> simp
            simpa [hrc'] using this
        · intro i
          dsimp
          have hval : (i.succ : Fin (t+1)).val = i.val + 1 := rfl
          have hcs : c i.succ = if i.val + 1 < rc then sc else 0 := by
            have := hcint i.succ
            rw [hval] at this
            simpa using this
          have hps : p i.succ = if i.val + 1 < rp then sp else 0 := by
            have := hpint i.succ
            rw [hval] at this
            simpa using this
          rw [hcs, hps, hc00, hp00]
          -- simplify pivot product: sp * sc * sp = sc
          have hprod : sp * sc * sp = sc := by
            rcases hsp with rfl | rfl <;> ring
          by_cases hqrc : i.val + 1 < rc
          · by_cases hqrp : i.val + 1 < rp
            · -- both: zero difference, condition false
              have hthis : ¬ (min rp rc - 1 ≤ i.val ∧ i.val < max rp rc - 1) := by omega
              rw [if_pos hqrc, if_pos hqrp, if_neg hthis]
              simp [hprod]
            · -- rp ≤ q < rc
              have hmin : min rp rc = rp := min_eq_left (by omega)
              have hmax : max rp rc = rc := max_eq_right (by omega)
              have hge : rc ≥ rp := by omega
              have hthis : min rp rc - 1 ≤ i.val ∧ i.val < max rp rc - 1 := by omega
              rw [if_pos hqrc, if_neg hqrp, if_pos hthis, if_pos hge]
              simp
          · by_cases hqrp : i.val + 1 < rp
            · -- rc ≤ q < rp
              have hmin : min rp rc = rc := min_eq_right (by omega)
              have hmax : max rp rc = rp := max_eq_left (by omega)
              have hge : ¬ rc ≥ rp := by omega
              have hthis : min rp rc - 1 ≤ i.val ∧ i.val < max rp rc - 1 := by omega
              rw [if_neg hqrc, if_pos hqrp, if_pos hthis, if_neg hge]
              simp [hprod]
            · -- neither
              have hthis : ¬ (min rp rc - 1 ≤ i.val ∧ i.val < max rp rc - 1) := by omega
              rw [if_neg hqrc, if_neg hqrp, if_neg hthis]
              simp
      · have : c 0 = 0 := by rw [hc0eq]; exact if_neg hccond
        exact absurd this hc0
  · have : p 0 = 0 := by rw [hp0eq]; exact if_neg hpcond
    exact absurd this hp0

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

lemma det_mem_range_signType_iff_abs_le_one {d : ℤ} :
    d ∈ Set.range SignType.cast ↔ |d| ≤ 1 := by
  constructor
  · rintro ⟨s, rfl⟩
    cases s <;> simp
  · intro h
    have hd : d = 0 ∨ d = 1 ∨ d = -1 := by
      have := abs_le.mp h
      omega
    rcases hd with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩

lemma IsSignedIntervalCol.apply_zero_eq_sign {n : ℕ} {c : Fin (n+1) → ℤ}
    (h : IsSignedIntervalCol c) (h0 : c 0 ≠ 0) : c 0 = 1 ∨ c 0 = -1 := by
  rcases h with ⟨l, r, s, hs, hc⟩
  have hc0 := hc 0
  dsimp at hc0
  by_cases hcond : l ≤ 0 ∧ 0 < r
  · simp only [hcond, if_true] at hc0
    rw [hc0]
    exact hs
  · simp only [hcond, if_false] at hc0
    exact absurd hc0 h0

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

theorem IsSignedIntervalMatrix.isTotallyUnimodular {n : ℕ} {ι : Type*} (M : Matrix (Fin n) ι ℤ)
    (hM : IsSignedIntervalMatrix M) : M.IsTotallyUnimodular := by
  induction n with
  | zero =>
      intro k f g hf hg
      cases k with
      | zero => exact ⟨1, by simp⟩
      | succ k => exact Fin.elim0 (f 0)
  | succ t ih =>
      intro k f g hf hg
      classical
      cases k with
      | zero => exact ⟨1, by simp⟩
      | succ u =>
        by_cases h0 : ∃ a : Fin (u+1), f a = 0
        · rcases h0 with ⟨a, ha⟩
          by_cases hb : ∃ b : Fin (u+1), M 0 (g b) ≠ 0
          · rcases hb with ⟨b, hb⟩
            -- pivot on row a (sent to row 0) and column b (sent to column 0)
            have hbsign := (hM (g b)).apply_zero_eq_sign hb
            let σ : Equiv.Perm (Fin (u+1)) := Equiv.swap 0 a
            let τ : Equiv.Perm (Fin (u+1)) := Equiv.swap 0 b
            have hσ0 : σ 0 = a := Equiv.swap_apply_left 0 a
            have hτ0 : τ 0 = b := Equiv.swap_apply_left 0 b
            let S : Matrix (Fin (u+1)) (Fin (u+1)) ℤ := M.submatrix f g
            let S' : Matrix (Fin (u+1)) (Fin (u+1)) ℤ := S.submatrix σ τ
            have hS'00 : S' 0 0 = M 0 (g b) := by
              dsimp [S', S]
              simp [hσ0, hτ0, ha]
            have hpivot_sign : S' 0 0 = 1 ∨ S' 0 0 = -1 := by
              rw [hS'00]
              exact hbsign
            have hschur := det_eq_mul_det_schur S' hpivot_sign
            let pcol : ι := g b
            let M' : Matrix (Fin t) ι ℤ := fun i j =>
              if j = pcol then 0 else M i.succ j - M i.succ pcol * M 0 j * M 0 pcol
            have hM' : IsSignedIntervalMatrix M' := by
              intro j
              by_cases hj : j = pcol
              · refine ⟨0, 0, 1, Or.inl rfl, ?_⟩
                intro i
                simp [M', hj]
              · have hpcol : IsSignedIntervalCol (fun i => M i pcol) := hM pcol
                have hp0 : (fun i => M i pcol) 0 ≠ 0 := hb
                have hcj : IsSignedIntervalCol (fun i => M i j) := hM j
                have hsch := IsSignedIntervalCol.schur hpcol hp0 hcj
                rcases hsch with ⟨l, r, s, hs, h⟩
                refine ⟨l, r, s, hs, ?_⟩
                intro i
                dsimp [M']
                rw [if_neg hj]
                exact h i
            have hfnz' : ∀ i : Fin u, f (σ i.succ) ≠ 0 := by
              intro i hi
              have hsa : σ i.succ = a := hf (hi.trans ha.symm)
              have hs0 : i.succ = 0 := σ.injective (hsa.trans hσ0.symm)
              exact Fin.succ_ne_zero i hs0
            let f' : Fin u → Fin t := fun i => (f (σ i.succ)).pred (hfnz' i)
            let g' : Fin u → ι := fun j => g (τ j.succ)
            have hf'inj : Function.Injective f' := by
              intro i j hij
              have hi := Fin.succ_pred (f (σ i.succ)) (hfnz' i)
              have hj := Fin.succ_pred (f (σ j.succ)) (hfnz' j)
              have hfs : f (σ i.succ) = f (σ j.succ) :=
                hi.symm.trans ((congrArg Fin.succ hij).trans hj)
              have hσs : σ i.succ = σ j.succ := hf hfs
              have hs' : i.succ = j.succ := σ.injective hσs
              exact Fin.succ_injective u hs'
            have hg'inj : Function.Injective g' := by
              intro i j hij
              have hτs : τ i.succ = τ j.succ := hg hij
              have hs' : i.succ = j.succ := τ.injective hτs
              exact Fin.succ_injective u hs'
            have hg'ne : ∀ j : Fin u, g' j ≠ pcol := by
              intro j hj
              have hτb : τ j.succ = b := hg hj
              have hs0 : j.succ = 0 := τ.injective (hτb.trans hτ0.symm)
              exact Fin.succ_ne_zero j hs0
            have hminor : Matrix.of (fun i j : Fin u =>
                S' i.succ j.succ - S' i.succ 0 * S' 0 j.succ * S' 0 0)
                = M'.submatrix f' g' := by
              ext i j
              simp only [of_apply, submatrix_apply]
              dsimp [M', f', g', S', S, pcol]
              rw [if_neg (hg'ne j)]
              simp only [hτ0, hσ0, ha, Fin.succ_pred]
            have hminor_det := ih M' hM' u f' g' hf'inj hg'inj
            have hNdet : (Matrix.of (fun i j : Fin u =>
                S' i.succ j.succ - S' i.succ 0 * S' 0 j.succ * S' 0 0)).det ∈
                Set.range SignType.cast := by
              rw [hminor]
              exact hminor_det
            have habs : |S'.det| ≤ 1 := by
              rw [hschur, abs_mul]
              have h1 : |S' 0 0| = 1 := by
                rcases hpivot_sign with h | h <;> simp [h]
              rw [h1, one_mul]
              exact det_mem_range_signType_iff_abs_le_one.mp hNdet
            have habsS : |S.det| ≤ 1 := by
              have hper := abs_det_submatrix_equiv_equiv σ τ S
              rw [← hper]
              exact habs
            exact det_mem_range_signType_iff_abs_le_one.mpr habsS
          · have hb0 : ∀ j : Fin (u+1), M 0 (g j) = 0 := by
              intro j
              by_contra h
              exact hb ⟨j, h⟩
            have hrow : ∀ j : Fin (u+1), (M.submatrix f g) a j = 0 := by
              intro j
              simp only [submatrix_apply]
              rw [ha]
              exact hb0 j
            have hd : (M.submatrix f g).det = 0 := det_eq_zero_of_row_eq_zero a hrow
            exact det_mem_range_signType_iff_abs_le_one.mpr (by rw [hd]; simp)
        · have hfnz : ∀ i : Fin (u+1), f i ≠ 0 := fun i hi => h0 ⟨i, hi⟩
          let f' : Fin (u+1) → Fin t := fun i => (f i).pred (hfnz i)
          let Msh : Matrix (Fin t) ι ℤ := fun i j => M i.succ j
          have hMsh : IsSignedIntervalMatrix Msh := fun j => (hM j).succ
          have hf'inj : Function.Injective f' := by
            intro i j hij
            have hi := Fin.succ_pred (f i) (hfnz i)
            have hj := Fin.succ_pred (f j) (hfnz j)
            have hfs : f i = f j := hi.symm.trans ((congrArg Fin.succ hij).trans hj)
            exact hf hfs
          have hsub : M.submatrix f g = Msh.submatrix f' g := by
            ext i j
            simp only [submatrix_apply]
            dsimp [Msh, f']
            rw [Fin.succ_pred (f i) (hfnz i)]
          rw [hsub]
          exact ih Msh hMsh (u+1) f' g hf'inj hg

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

lemma isTotallyUnimodular_mul_signs {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {F : Matrix m n ℤ} (hF : F.IsTotallyUnimodular)
    {r : m → ℤ} {c : n → ℤ}
    (hr : ∀ i, r i = 1 ∨ r i = -1) (hc : ∀ j, c j = 1 ∨ c j = -1) :
    (Matrix.of (fun i j => r i * F i j * c j)).IsTotallyUnimodular := by
  intro k f g hf hg
  let E : Matrix m n ℤ := Matrix.of (fun i j => r i * F i j * c j)
  have hmat : E.submatrix f g =
      diagonal (fun i => r (f i)) * F.submatrix f g * diagonal (fun j => c (g j)) := by
    ext i j
    simp [E, diagonal_mul, mul_diagonal]
  have hdet : (E.submatrix f g).det =
      (∏ i, r (f i)) * (F.submatrix f g).det * (∏ j, c (g j)) := by
    rw [hmat, det_mul, det_mul, det_diagonal, det_diagonal]
  have hr_abs : |∏ i, r (f i)| = 1 := by
    rw [Finset.abs_prod]
    apply Finset.prod_eq_one
    intro i _
    rcases hr (f i) with h | h <;> simp [h]
  have hc_abs : |∏ j, c (g j)| = 1 := by
    rw [Finset.abs_prod]
    apply Finset.prod_eq_one
    intro j _
    rcases hc (g j) with h | h <;> simp [h]
  have habs : |(E.submatrix f g).det| = |(F.submatrix f g).det| := by
    rw [hdet, abs_mul, abs_mul, hr_abs, hc_abs, one_mul, mul_one]
  apply det_mem_range_signType_iff_abs_le_one.mpr
  rw [habs]
  exact det_mem_range_signType_iff_abs_le_one.mp (hF k f g hf hg)

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

/-- The consecutive-ones matrix underlying the chain gadget. Column `0` is the continuous
variable `x`; column `j > 0` is the integer variable `z_{j-1}` and is the interval of chain
rows containing `z_{j-1}`. -/
def chainF (k : ℕ) : Matrix (Fin k) (Fin (k+2)) ℤ :=
  Matrix.of fun i j =>
    if j.val = 0 then 1
    else if (j.val - 1) - 1 ≤ i.val ∧ i.val < min ((j.val - 1) + 1) k then 1 else 0

lemma chainF_isSignedIntervalMatrix (k : ℕ) : IsSignedIntervalMatrix (chainF k) := by
  intro j
  by_cases hj : j.val = 0
  · refine ⟨0, k, 1, Or.inl rfl, ?_⟩
    intro i
    have hi : i.val < k := i.isLt
    dsimp [chainF]
    rw [if_pos hj, if_pos ⟨Nat.zero_le _, hi⟩]
  · refine ⟨(j.val - 1) - 1, min ((j.val - 1) + 1) k, 1, Or.inl rfl, ?_⟩
    intro i
    dsimp [chainF]
    rw [if_neg hj]

/-- Row sign for the alternating chain. -/
def chainR (k : ℕ) (i : Fin k) : ℤ := if Even i.val then 1 else -1

/-- Column sign: `x` has sign `1`; `z_i` has the row sign of `i`. -/
def chainT (k : ℕ) (j : Fin (k+2)) : ℤ :=
  if j.val = 0 then 1 else if Even (j.val - 1) then 1 else -1

/-- The alternating chain matrix, a sign-flip of `chainF`. -/
def chainE (k : ℕ) : Matrix (Fin k) (Fin (k+2)) ℤ :=
  Matrix.of fun i j => chainR k i * chainF k i j * chainT k j

lemma chainR_eq (k : ℕ) (i : Fin k) : chainR k i = 1 ∨ chainR k i = -1 := by
  unfold chainR
  by_cases h : Even i.val <;> simp [h]

lemma chainT_eq (k : ℕ) (j : Fin (k+2)) : chainT k j = 1 ∨ chainT k j = -1 := by
  unfold chainT
  by_cases h0 : j.val = 0
  · simp [h0]
  · by_cases h : Even (j.val - 1) <;> simp [h0, h]

lemma chainE_isTotallyUnimodular (k : ℕ) : (chainE k).IsTotallyUnimodular := by
  exact isTotallyUnimodular_mul_signs (chainF_isSignedIntervalMatrix k).isTotallyUnimodular
    (chainR_eq k) (chainT_eq k)

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

/-- Natural-indexed row sign, used to define the full gadget without dependent indices. -/
def chainRNat (i : ℕ) : ℤ := if Even i then 1 else -1

/-- Natural-indexed consecutive-ones entry. -/
def chainFNat (k i : ℕ) (j : Fin (k+2)) : ℤ :=
  if j.val = 0 then 1
  else if (j.val - 1) - 1 ≤ i ∧ i < min ((j.val - 1) + 1) k then 1 else 0

/-- Natural-indexed chain entry. -/
def chainENat (k i : ℕ) (j : Fin (k+2)) : ℤ :=
  chainRNat i * chainFNat k i j * chainT k j

/-- Embed the `k` chain rows after the two pin rows. -/
def chainRow (k : ℕ) (i : Fin k) : Fin (k+2) :=
  ⟨i.val + 2, by have := i.isLt; omega⟩

/-- The full gadget matrix: two pin rows forcing `2 x = 1`, then the alternating chain. -/
def gadgetA (k : ℕ) : Matrix (Fin (k+2)) (Fin (k+2)) ℤ :=
  Matrix.of fun r c =>
    if r.val = 0 then (if c.val = 0 then 2 else 0)
    else if r.val = 1 then (if c.val = 0 then -2 else 0)
    else chainENat k (r.val - 2) c

/-- Right-hand side: pin rows `1, -1`; chain rows `0` on even steps and `-1` on odd steps. -/
def gadgetB (k : ℕ) : Fin (k+2) → ℤ := fun r =>
  if r.val = 0 then 1
  else if r.val = 1 then -1
  else if Even (r.val - 2) then 0 else -1

lemma gadgetA_submatrix_chain (k : ℕ) :
    (gadgetA k).submatrix (chainRow k) id = chainE k := by
  ext i c
  simp only [submatrix_apply, id_eq]
  have hne0 : (chainRow k i).val ≠ 0 := by
    dsimp [chainRow]
    omega
  have hne1 : (chainRow k i).val ≠ 1 := by
    dsimp [chainRow]
    omega
  have hidx : (chainRow k i).val - 2 = i.val := by
    dsimp [chainRow]
    omega
  dsimp [gadgetA]
  rw [if_neg hne0, if_neg hne1, hidx]
  dsimp [chainE, chainENat, chainRNat, chainFNat, chainR, chainF]

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

lemma gadgetA_apply_chainRow (k : ℕ) (i : Fin k) (j : Fin (k+2)) :
    gadgetA k (chainRow k i) j = chainE k i j := by
  have h := congr_fun (congr_fun (gadgetA_submatrix_chain k) i) j
  simpa using h

lemma chain_row_map {k d : ℕ} {r : Fin d → Fin (k+2)}
    (hr : ∀ i, 2 ≤ (r i).val) (hrinj : Function.Injective r) :
    ∃ f' : Fin d → Fin k, (∀ i, chainRow k (f' i) = r i) ∧ Function.Injective f' := by
  refine ⟨fun i => ⟨(r i).val - 2, by have h1 := (r i).isLt; have h2 := hr i; omega⟩, ?_, ?_⟩
  · intro i
    apply Fin.ext
    dsimp [chainRow]
    have h2 := hr i
    omega
  · intro i j hij
    apply hrinj
    have hi : chainRow k (⟨(r i).val - 2, by have h1 := (r i).isLt; have h2 := hr i; omega⟩ : Fin k) = r i := by
      apply Fin.ext
      dsimp [chainRow]
      have h2 := hr i
      omega
    have hj : chainRow k (⟨(r j).val - 2, by have h1 := (r j).isLt; have h2 := hr j; omega⟩ : Fin k) = r j := by
      apply Fin.ext
      dsimp [chainRow]
      have h2 := hr j
      omega
    rw [← hi, ← hj]
    exact congrArg (chainRow k) hij

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

lemma det_eq_sign_mul_single {d : ℕ} (S : Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (a b : Fin (d+1)) (h : ∀ j, j ≠ b → S a j = 0) :
    S.det = (-1 : ℤ) ^ (a.val + b.val) * S a b *
      (S.submatrix a.succAbove b.succAbove).det := by
  rw [det_succ_row S a]
  rw [Finset.sum_eq_single b]
  · intro j _ hj
    simp [h j hj]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

lemma det_natAbs_le_one_of_mem_range {d : ℤ} (h : d ∈ Set.range SignType.cast) :
    d.natAbs ≤ 1 := by
  rcases h with ⟨s, rfl⟩
  cases s <;> simp

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

lemma gadgetA_chain_submatrix_det_mem_range {k d : ℕ}
    {r : Fin d → Fin (k+2)} {s : Fin d → Fin (k+2)}
    (hr : ∀ i, 2 ≤ (r i).val) (hrinj : Function.Injective r) (hsinj : Function.Injective s) :
    ((gadgetA k).submatrix r s).det ∈ Set.range SignType.cast := by
  obtain ⟨f', hf, hinj⟩ := chain_row_map hr hrinj
  have hsub : (gadgetA k).submatrix r s = (chainE k).submatrix f' s := by
    ext i j
    simp only [submatrix_apply]
    rw [← hf i, gadgetA_apply_chainRow]
  rw [hsub]
  exact chainE_isTotallyUnimodular k d f' s hinj hsinj

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

lemma gadgetA_subdet_natAbs_le_two (k : ℕ) :
    ∀ d (r : Fin d ↪ Fin (k+2)) (s : Fin d ↪ Fin (k+2)),
      ((gadgetA k).submatrix r s).det.natAbs ≤ 2 := by
  intro d r s
  cases d with
  | zero =>
      have h : ((gadgetA k).submatrix r s).det = 1 := det_fin_zero
      simp [h]
  | succ u =>
      by_cases hpin : ∃ a : Fin (u+1), (r a).val = 0 ∨ (r a).val = 1
      · rcases hpin with ⟨a, ha⟩
        by_cases hx : ∃ b : Fin (u+1), (s b).val = 0
        · rcases hx with ⟨b, hb⟩
          -- expand along the pin row `a`; its only nonzero entry is the `x` entry at `b`
          have hsinj := s.injective
          have hsingle : ∀ j, j ≠ b → (gadgetA k).submatrix r s a j = 0 := by
            intro j hj
            simp only [submatrix_apply]
            have hsne : s j ≠ s b := fun h => hj (hsinj h)
            have hcval : (s j).val ≠ 0 := by
              intro h0
              apply hsne
              apply Fin.ext
              simpa [hb] using h0
            dsimp [gadgetA]
            rcases ha with ha0 | ha1
            · rw [if_pos ha0, if_neg hcval]
            · have hne0 : (r a).val ≠ 0 := by omega
              rw [if_neg hne0, if_pos ha1, if_neg hcval]
          have hdet := det_eq_sign_mul_single ((gadgetA k).submatrix r s) a b hsingle
          -- the pin entry is `±2`
          have hSab : ((gadgetA k).submatrix r s a b).natAbs = 2 := by
            simp only [submatrix_apply]
            dsimp [gadgetA]
            rcases ha with ha0 | ha1
            · rw [if_pos ha0, if_pos hb]
              norm_num
            · have hne0 : (r a).val ≠ 0 := by omega
              rw [if_neg hne0, if_pos ha1, if_pos hb]
              norm_num
          -- bound the minor by 1: either it has a zero pin row, or it is a chain submatrix
          have hminor : (((gadgetA k).submatrix r s).submatrix a.succAbove b.succAbove).det.natAbs ≤ 1 := by
            by_cases hpin2 : ∃ a' : Fin u,
                (r (a.succAbove a')).val = 0 ∨ (r (a.succAbove a')).val = 1
            · rcases hpin2 with ⟨a', ha'⟩
              have hzero : ∀ j : Fin u,
                  (((gadgetA k).submatrix r s).submatrix a.succAbove b.succAbove) a' j = 0 := by
                intro j
                simp only [submatrix_apply]
                have hcval : (s (b.succAbove j)).val ≠ 0 := by
                  intro h0
                  have hEq : s (b.succAbove j) = s b := by
                    apply Fin.ext
                    simpa [hb] using h0
                  have : b.succAbove j = b := s.injective hEq
                  exact Fin.succAbove_ne b j this
                dsimp [gadgetA]
                rcases ha' with ha0 | ha1
                · rw [if_pos ha0, if_neg hcval]
                · have hne0 : (r (a.succAbove a')).val ≠ 0 := by omega
                  rw [if_neg hne0, if_pos ha1, if_neg hcval]
              have hd0 : (((gadgetA k).submatrix r s).submatrix a.succAbove b.succAbove).det = 0 :=
                det_eq_zero_of_row_eq_zero a' hzero
              rw [hd0]
              simp
            · have hchain : ∀ i : Fin u, 2 ≤ (r (a.succAbove i)).val := by
                intro i
                by_contra hlt
                exact hpin2 ⟨i, by omega⟩
              have hrinj' : Function.Injective (fun i => r (a.succAbove i)) :=
                r.injective.comp Fin.succAbove_right_injective
              have hsinj' : Function.Injective (fun j => s (b.succAbove j)) :=
                s.injective.comp Fin.succAbove_right_injective
              have hsub : (((gadgetA k).submatrix r s).submatrix a.succAbove b.succAbove) =
                  (gadgetA k).submatrix (fun i => r (a.succAbove i)) (fun j => s (b.succAbove j)) := by
                ext i j
                simp [submatrix_apply]
              rw [hsub]
              exact det_natAbs_le_one_of_mem_range
                (gadgetA_chain_submatrix_det_mem_range hchain hrinj' hsinj')
          -- assemble: |det| = 2 * |minor| ≤ 2
          have hnat : ((gadgetA k).submatrix r s).det.natAbs =
              ((gadgetA k).submatrix r s a b).natAbs *
                (((gadgetA k).submatrix r s).submatrix a.succAbove b.succAbove).det.natAbs := by
            rw [hdet, Int.natAbs_mul, Int.natAbs_mul]
            have hsign : ((-1 : ℤ) ^ (a.val + b.val)).natAbs = 1 := by simp
            rw [hsign, one_mul]
          rw [hnat, hSab]
          exact Nat.mul_le_mul_left 2 hminor
        · -- a pin row is present but the x column is not: that row is zero
          have hx0 : ∀ j : Fin (u+1), (s j).val ≠ 0 := fun j hj => hx ⟨j, hj⟩
          have hzero : ∀ j : Fin (u+1), (gadgetA k).submatrix r s a j = 0 := by
            intro j
            simp only [submatrix_apply]
            dsimp [gadgetA]
            rcases ha with ha0 | ha1
            · rw [if_pos ha0, if_neg (hx0 j)]
            · have hne0 : (r a).val ≠ 0 := by omega
              rw [if_neg hne0, if_pos ha1, if_neg (hx0 j)]
          have hd0 : ((gadgetA k).submatrix r s).det = 0 := det_eq_zero_of_row_eq_zero a hzero
          rw [hd0]
          simp
      · -- no pin row: every selected row is a chain row
        have hchain : ∀ i : Fin (u+1), 2 ≤ (r i).val := by
          intro i
          by_contra hlt
          exact hpin ⟨i, by omega⟩
        have hle := det_natAbs_le_one_of_mem_range
          (gadgetA_chain_submatrix_det_mem_range hchain r.injective s.injective)
        exact le_trans hle (by norm_num)

end Src.S_arxiv_1801_08751


namespace Src.S_arxiv_1801_08751

lemma gadgetA_isMaxSubdet (k : ℕ) : IsMaxSubdet (gadgetA k) 2 := by
  refine ⟨?_, ?_⟩
  · refine ⟨1, ⟨fun _ => ⟨0, by omega⟩, ?_⟩, ⟨fun _ => ⟨0, by omega⟩, ?_⟩, ?_⟩
    · intro i j _
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      omega
    · intro i j _
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      omega
    · have hA00 : gadgetA k 0 0 = 2 := by
        simp [gadgetA]
      change 2 = ((gadgetA k).submatrix (fun _ : Fin 1 => ⟨0, by omega⟩)
        (fun _ : Fin 1 => ⟨0, by omega⟩)).det.natAbs
      rw [det_fin_one]
      simp [submatrix_apply, hA00]
  · intro d hd
    rcases hd with ⟨d', r, s, rfl⟩
    exact gadgetA_subdet_natAbs_le_two k d' r s

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

lemma chainRNat_eq (i : ℕ) : chainRNat i = 1 ∨ chainRNat i = -1 := by
  unfold chainRNat
  by_cases h : Even i <;> simp [h]

lemma chainRNat_sq (i : ℕ) : chainRNat i * chainRNat i = 1 := by
  rcases chainRNat_eq i with h | h <;> simp [h]

lemma chainRNat_succ (i : ℕ) : chainRNat (i + 1) = - chainRNat i := by
  unfold chainRNat
  by_cases h : Even i <;> simp [Nat.even_add_one, h]

lemma chainENat_apply {k i : ℕ} (hi : i < k) (j : Fin (k+2)) :
    chainENat k i j =
      if j.val = 0 then chainRNat i
      else if j.val = i + 1 then 1
      else if j.val = i + 2 then -1
      else 0 := by
  have hjlt := j.isLt
  by_cases h0 : j.val = 0
  · have hF : chainFNat k i j = 1 := by
      unfold chainFNat
      rw [if_pos h0]
    have hT : chainT k j = 1 := by
      unfold chainT
      rw [if_pos h0]
    unfold chainENat
    rw [hF, hT, mul_one, mul_one, if_pos h0]
  · by_cases h1 : j.val = i + 1
    · have hcond : (j.val - 1) - 1 ≤ i ∧ i < min ((j.val - 1) + 1) k := by omega
      have hF : chainFNat k i j = 1 := by
        unfold chainFNat
        rw [if_neg h0, if_pos hcond]
      have hT : chainT k j = chainRNat i := by
        unfold chainT chainRNat
        rw [if_neg h0]
        have : j.val - 1 = i := by omega
        rw [this]
      unfold chainENat
      rw [hF, hT, mul_one, chainRNat_sq, if_neg h0, if_pos h1]
    · by_cases h2 : j.val = i + 2
      · have hcond : (j.val - 1) - 1 ≤ i ∧ i < min ((j.val - 1) + 1) k := by omega
        have hF : chainFNat k i j = 1 := by
          unfold chainFNat
          rw [if_neg h0, if_pos hcond]
        have hT : chainT k j = - chainRNat i := by
          have : j.val - 1 = i + 1 := by omega
          have hT0 : chainT k j = chainRNat (i + 1) := by
            unfold chainT chainRNat
            rw [if_neg h0, this]
          rw [hT0, chainRNat_succ]
        unfold chainENat
        rw [hF, hT, mul_one, mul_neg, chainRNat_sq, if_neg h0, if_neg h1, if_pos h2]
      · have hcond : ¬ ((j.val - 1) - 1 ≤ i ∧ i < min ((j.val - 1) + 1) k) := by omega
        have hF : chainFNat k i j = 0 := by
          unfold chainFNat
          rw [if_neg h0, if_neg hcond]
        unfold chainENat
        rw [hF, mul_zero, zero_mul, if_neg h0, if_neg h1, if_neg h2]

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

lemma sum_eq_three {α : Type*} [Fintype α] [DecidableEq α] {f : α → ℝ} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ x, x ≠ a → x ≠ b → x ≠ c → f x = 0) :
    ∑ x, f x = f a + f b + f c := by
  classical
  have hsub : ({a, b, c} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · simp [Finset.sum_insert, hab, hac, hbc, add_assoc]
  · intro x _ hx
    apply h x
    · intro hax
      apply hx
      simp [hax]
    · intro hbx
      apply hx
      simp [hbx]
    · intro hcx
      apply hx
      simp [hcx]

lemma gadgetA_pin_mulVec_zero (k : ℕ) (x : Fin (k+2) → ℝ) (r : Fin (k+2)) (hr : r.val = 0) :
    ((gadgetA k).map (fun a : ℤ => (a : ℝ))).mulVec x r = 2 * x 0 := by
  rw [mulVec_apply_eq_sum]
  rw [Finset.sum_eq_single (0 : Fin (k+2))]
  · have hA : gadgetA k r 0 = 2 := by
      dsimp [gadgetA]
      rw [if_pos hr]
    simp [Matrix.map_apply, hA]
  · intro j _ hj
    have hcval : j.val ≠ 0 := by
      intro h0
      apply hj
      apply Fin.ext
      simpa using h0
    have hA : gadgetA k r j = 0 := by
      dsimp [gadgetA]
      rw [if_pos hr, if_neg hcval]
    simp [Matrix.map_apply, hA]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

lemma gadgetA_pin_mulVec_one (k : ℕ) (x : Fin (k+2) → ℝ) (r : Fin (k+2)) (hr : r.val = 1) :
    ((gadgetA k).map (fun a : ℤ => (a : ℝ))).mulVec x r = -2 * x 0 := by
  have hne0 : r.val ≠ 0 := by omega
  rw [mulVec_apply_eq_sum]
  rw [Finset.sum_eq_single (0 : Fin (k+2))]
  · have hA : gadgetA k r 0 = -2 := by
      dsimp [gadgetA]
      rw [if_neg hne0, if_pos hr]
    simp [Matrix.map_apply, hA]
  · intro j _ hj
    have hcval : j.val ≠ 0 := by
      intro h0
      apply hj
      apply Fin.ext
      simpa using h0
    have hA : gadgetA k r j = 0 := by
      dsimp [gadgetA]
      rw [if_neg hne0, if_pos hr, if_neg hcval]
    simp [Matrix.map_apply, hA]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

lemma gadgetA_chain_apply (k : ℕ) (r : Fin (k+2)) (hr0 : r.val ≠ 0) (hr1 : r.val ≠ 1)
    (j : Fin (k+2)) :
    gadgetA k r j =
      if j.val = 0 then chainRNat (r.val - 2)
      else if j.val = r.val - 1 then 1
      else if j.val = r.val then -1
      else 0 := by
  have hi : r.val - 2 < k := by
    have := r.isLt
    omega
  have hE := chainENat_apply hi j
  have hA : gadgetA k r j = chainENat k (r.val - 2) j := by
    dsimp [gadgetA]
    rw [if_neg hr0, if_neg hr1]
  rw [hA, hE]
  have h1 : r.val - 2 + 1 = r.val - 1 := by omega
  have h2 : r.val - 2 + 2 = r.val := by omega
  rw [h1, h2]

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

lemma gadgetA_chain_mulVec (k : ℕ) (x : Fin (k+2) → ℝ) (r : Fin (k+2))
    (hr0 : r.val ≠ 0) (hr1 : r.val ≠ 1) :
    ((gadgetA k).map (fun a : ℤ => (a : ℝ))).mulVec x r =
      (chainRNat (r.val - 2) : ℝ) * x 0 + x ⟨r.val - 1, by have := r.isLt; omega⟩ - x r := by
  let p : Fin (k+2) := ⟨r.val - 1, by have := r.isLt; omega⟩
  have hpval : p.val = r.val - 1 := rfl
  have h0p : (0 : Fin (k+2)) ≠ p := by
    intro h
    have := congrArg Fin.val h
    dsimp at this
    omega
  have h0r : (0 : Fin (k+2)) ≠ r := by
    intro h
    apply hr0
    have := congrArg Fin.val h
    simpa using this.symm
  have hpr : p ≠ r := by
    intro h
    have hval := congrArg Fin.val h
    rw [hpval] at hval
    omega
  have hzero : ∀ j : Fin (k+2), j ≠ 0 → j ≠ p → j ≠ r →
      ((gadgetA k).map (fun a : ℤ => (a : ℝ))) r j * x j = 0 := by
    intro j hj0 hjp hjr
    have hv0 : j.val ≠ 0 := by
      intro h
      apply hj0
      apply Fin.ext
      simpa using h
    have hvp : j.val ≠ r.val - 1 := by
      intro h
      apply hjp
      apply Fin.ext
      simpa [hpval] using h
    have hvr : j.val ≠ r.val := by
      intro h
      apply hjr
      apply Fin.ext
      simpa using h
    have hA : gadgetA k r j = 0 := by
      rw [gadgetA_chain_apply k r hr0 hr1 j, if_neg hv0, if_neg hvp, if_neg hvr]
    simp [Matrix.map_apply, hA]
  have hsum := sum_eq_three h0p h0r hpr hzero
  rw [mulVec_apply_eq_sum, hsum]
  -- f 0
  have hA : gadgetA k r 0 = chainRNat (r.val - 2) := by
    simp [gadgetA_chain_apply k r hr0 hr1 0]
  have hA' : ((gadgetA k).map (fun a : ℤ => (a : ℝ))) r 0 = (chainRNat (r.val - 2) : ℝ) := by
    simp [Matrix.map_apply, hA]
  -- f p
  have hp0 : p.val ≠ 0 := by
    rw [hpval]
    omega
  have hAp : gadgetA k r p = 1 := by
    rw [gadgetA_chain_apply k r hr0 hr1 p, if_neg hp0, if_pos hpval]
  have hAp' : ((gadgetA k).map (fun a : ℤ => (a : ℝ))) r p = (1 : ℝ) := by
    simp [Matrix.map_apply, hAp]
  -- f r
  have hrr : r.val ≠ r.val - 1 := by omega
  have hAr : gadgetA k r r = -1 := by
    simp [gadgetA_chain_apply k r hr0 hr1 r, hr0, hrr]
  have hAr' : ((gadgetA k).map (fun a : ℤ => (a : ℝ))) r r = (-1 : ℝ) := by
    simp [Matrix.map_apply, hAr]
  simp only [Matrix.map_apply, hA, hAp, hAr]
  ring

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

/-- The I-optimal (but not J-feasible) point: `x = 1/2`, `z_i = i/2`. -/
noncomputable def gadgetW (k : ℕ) : Fin (k+2) → ℝ := fun j =>
  if j.val = 0 then 1 / 2 else ((j.val - 1 : ℕ) : ℝ) / 2

lemma gadgetW_zero (k : ℕ) : gadgetW k 0 = 1 / 2 := by
  simp [gadgetW]

lemma gadgetW_p (k : ℕ) (r : Fin (k+2)) (hr0 : r.val ≠ 0) (hr1 : r.val ≠ 1) :
    gadgetW k ⟨r.val - 1, by have := r.isLt; omega⟩ = ((r.val - 2 : ℕ) : ℝ) / 2 := by
  have hp0 : (⟨r.val - 1, by have := r.isLt; omega⟩ : Fin (k+2)).val ≠ 0 := by
    dsimp
    omega
  have hsub : r.val - 1 - 1 = r.val - 2 := by omega
  simp [gadgetW, hp0, hsub]

lemma gadgetW_r (k : ℕ) (r : Fin (k+2)) (hr0 : r.val ≠ 0) :
    gadgetW k r = ((r.val - 1 : ℕ) : ℝ) / 2 := by
  simp [gadgetW, hr0]

lemma chainRNat_half_sub (i : ℕ) :
    (chainRNat i : ℝ) / 2 - 1 / 2 = if Even i then 0 else -1 := by
  unfold chainRNat
  split_ifs with h
  · ring_nf
  · ring_nf

lemma gadgetW_chain_mulVec (k : ℕ) (r : Fin (k+2)) (hr0 : r.val ≠ 0) (hr1 : r.val ≠ 1) :
    ((gadgetA k).map (fun a : ℤ => (a : ℝ))).mulVec (gadgetW k) r =
      (chainRNat (r.val - 2) : ℝ) / 2 - 1 / 2 := by
  rw [gadgetA_chain_mulVec k (gadgetW k) r hr0 hr1, gadgetW_zero, gadgetW_p k r hr0 hr1,
    gadgetW_r k r hr0]
  have h1 : r.val - 1 = (r.val - 2) + 1 := by omega
  have hcast : ((r.val - 1 : ℕ) : ℝ) = ((r.val - 2 : ℕ) : ℝ) + 1 := by
    rw [h1]
    norm_cast
  rw [hcast]
  ring

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

lemma gadgetW_feasible (k : ℕ) :
    gadgetW k ∈ feasibleSet (gadgetA k) (gadgetB k) ∅ := by
  refine ⟨?_, ?_⟩
  · intro r
    by_cases hr0 : r.val = 0
    · rw [gadgetA_pin_mulVec_zero k (gadgetW k) r hr0, gadgetW_zero]
      have hb : ((gadgetB k r : ℤ) : ℝ) = 1 := by
        simp [gadgetB, hr0]
      rw [hb]
      norm_num
    · by_cases hr1 : r.val = 1
      · rw [gadgetA_pin_mulVec_one k (gadgetW k) r hr1, gadgetW_zero]
        have hb : ((gadgetB k r : ℤ) : ℝ) = -1 := by
          simp [gadgetB, hr0, hr1]
        rw [hb]
        norm_num
      · rw [gadgetW_chain_mulVec k r hr0 hr1, chainRNat_half_sub]
        have hb : ((gadgetB k r : ℤ) : ℝ) = (if Even (r.val - 2) then (0 : ℝ) else -1) := by
          simp [gadgetB, hr0, hr1]
        rw [hb]
  · intro j hj
    simp at hj

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

lemma isOptimal_of_feasible_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} {I : Set (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ feasibleSet A b I) : IsOptimal A b (fun _ => 0) I x := by
  refine ⟨hx, isMaxOn_iff.mpr ?_⟩
  intro y _
  simp [dotProduct]

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

/-- A J-feasible point: `x = 1/2`, `z_i = i`. -/
noncomputable def gadgetZ (k : ℕ) : Fin (k+2) → ℝ := fun j =>
  if j.val = 0 then 1 / 2 else ((j.val - 1 : ℕ) : ℝ)

lemma gadgetZ_zero (k : ℕ) : gadgetZ k 0 = 1 / 2 := by
  simp [gadgetZ]

lemma gadgetZ_p (k : ℕ) (r : Fin (k+2)) (hr0 : r.val ≠ 0) (hr1 : r.val ≠ 1) :
    gadgetZ k ⟨r.val - 1, by have := r.isLt; omega⟩ = ((r.val - 2 : ℕ) : ℝ) := by
  have hp0 : (⟨r.val - 1, by have := r.isLt; omega⟩ : Fin (k+2)).val ≠ 0 := by
    dsimp
    omega
  have hsub : r.val - 1 - 1 = r.val - 2 := by omega
  simp [gadgetZ, hp0, hsub]

lemma gadgetZ_r (k : ℕ) (r : Fin (k+2)) (hr0 : r.val ≠ 0) :
    gadgetZ k r = ((r.val - 1 : ℕ) : ℝ) := by
  simp [gadgetZ, hr0]

lemma gadgetZ_chain_mulVec (k : ℕ) (r : Fin (k+2)) (hr0 : r.val ≠ 0) (hr1 : r.val ≠ 1) :
    ((gadgetA k).map (fun a : ℤ => (a : ℝ))).mulVec (gadgetZ k) r =
      (chainRNat (r.val - 2) : ℝ) / 2 - 1 := by
  rw [gadgetA_chain_mulVec k (gadgetZ k) r hr0 hr1, gadgetZ_zero, gadgetZ_p k r hr0 hr1,
    gadgetZ_r k r hr0]
  have h1 : r.val - 1 = (r.val - 2) + 1 := by omega
  have hcast : ((r.val - 1 : ℕ) : ℝ) = ((r.val - 2 : ℕ) : ℝ) + 1 := by
    rw [h1]
    norm_cast
  rw [hcast]
  ring

lemma gadgetZ_feasible (k : ℕ) :
    gadgetZ k ∈ feasibleSet (gadgetA k) (gadgetB k) {j : Fin (k+2) | j ≠ 0} := by
  refine ⟨?_, ?_⟩
  · intro r
    by_cases hr0 : r.val = 0
    · rw [gadgetA_pin_mulVec_zero k (gadgetZ k) r hr0, gadgetZ_zero]
      have hb : ((gadgetB k r : ℤ) : ℝ) = 1 := by
        simp [gadgetB, hr0]
      rw [hb]
      norm_num
    · by_cases hr1 : r.val = 1
      · rw [gadgetA_pin_mulVec_one k (gadgetZ k) r hr1, gadgetZ_zero]
        have hb : ((gadgetB k r : ℤ) : ℝ) = -1 := by
          simp [gadgetB, hr0, hr1]
        rw [hb]
        norm_num
      · rw [gadgetZ_chain_mulVec k r hr0 hr1]
        have hb : ((gadgetB k r : ℤ) : ℝ) = (if Even (r.val - 2) then (0 : ℝ) else -1) := by
          simp [gadgetB, hr0, hr1]
        rw [hb]
        unfold chainRNat
        split_ifs with h
        · norm_num
        · norm_num
  · intro j hj
    have hjn : j ≠ 0 := hj
    have hv : j.val ≠ 0 := by
      intro h
      apply hjn
      apply Fin.ext
      simpa using h
    refine ⟨((j.val - 1 : ℕ) : ℤ), ?_⟩
    simp [gadgetZ, hv]

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

lemma gadget_feasible_pin {k : ℕ} {z : Fin (k+2) → ℝ} {J : Set (Fin (k+2))}
    (hz : z ∈ feasibleSet (gadgetA k) (gadgetB k) J) : z 0 = 1 / 2 := by
  have hrow0 := hz.1 0
  have hr0 : ((gadgetA k).map (fun a : ℤ => (a : ℝ))).mulVec z 0 = 2 * z 0 :=
    gadgetA_pin_mulVec_zero k z 0 rfl
  have hb0 : ((gadgetB k 0 : ℤ) : ℝ) = 1 := by simp [gadgetB]
  rw [hr0, hb0] at hrow0
  have hrow1 := hz.1 ⟨1, by omega⟩
  have hr1 : ((gadgetA k).map (fun a : ℤ => (a : ℝ))).mulVec z ⟨1, by omega⟩ = -2 * z 0 :=
    gadgetA_pin_mulVec_one k z ⟨1, by omega⟩ rfl
  have hb1 : ((gadgetB k ⟨1, by omega⟩ : ℤ) : ℝ) = -1 := by simp [gadgetB]
  rw [hr1, hb1] at hrow1
  linarith

lemma gadget_feasible_chain_step {k : ℕ} {z : Fin (k+2) → ℝ} {J : Set (Fin (k+2))}
    (hz : z ∈ feasibleSet (gadgetA k) (gadgetB k) J) (r : Fin (k+2))
    (hr0 : r.val ≠ 0) (hr1 : r.val ≠ 1) :
    1 / 2 ≤ z r - z ⟨r.val - 1, by have := r.isLt; omega⟩ := by
  have hx := gadget_feasible_pin hz
  have hrow := hz.1 r
  rw [gadgetA_chain_mulVec k z r hr0 hr1, hx] at hrow
  have hb : ((gadgetB k r : ℤ) : ℝ) = (if Even (r.val - 2) then (0 : ℝ) else -1) := by
    simp [gadgetB, hr0, hr1]
  rw [hb] at hrow
  unfold chainRNat at hrow
  split_ifs at hrow with h
  · norm_num at hrow
    linarith
  · norm_num at hrow
    linarith

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

lemma gadget_feasible_chain_step_int {k : ℕ} {z : Fin (k+2) → ℝ}
    (hz : z ∈ feasibleSet (gadgetA k) (gadgetB k) {j : Fin (k+2) | j ≠ 0})
    (r : Fin (k+2)) (hr0 : r.val ≠ 0) (hr1 : r.val ≠ 1) :
    (1 : ℝ) ≤ z r - z ⟨r.val - 1, by have := r.isLt; omega⟩ := by
  have hstep := gadget_feasible_chain_step hz r hr0 hr1
  let p : Fin (k+2) := ⟨r.val - 1, by have := r.isLt; omega⟩
  have hpne : p ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [p] at hv
    omega
  have hrne : r ≠ 0 := by
    intro h
    apply hr0
    have hv := congrArg Fin.val h
    simpa using hv
  obtain ⟨ap, hap⟩ := hz.2 p hpne
  obtain ⟨ar, har⟩ := hz.2 r hrne
  have hreal : (1 / 2 : ℝ) ≤ ((ar - ap : ℤ) : ℝ) := by
    rw [Int.cast_sub, hap, har]
    exact hstep
  have hdpos : (0 : ℤ) < ar - ap := by
    have hpos : (0 : ℝ) < ((ar - ap : ℤ) : ℝ) := lt_of_lt_of_le (by norm_num) hreal
    exact_mod_cast hpos
  have hge : (1 : ℤ) ≤ ar - ap := by
    omega
  have hcast : ((1 : ℤ) : ℝ) ≤ ((ar - ap : ℤ) : ℝ) := by exact_mod_cast hge
  rw [Int.cast_sub, hap, har] at hcast
  simpa using hcast

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

lemma gadget_feasible_telescope {k : ℕ} {z : Fin (k+2) → ℝ}
    (hz : z ∈ feasibleSet (gadgetA k) (gadgetB k) {j : Fin (k+2) | j ≠ 0}) :
    (k : ℝ) ≤ z ⟨k + 1, by omega⟩ - z ⟨1, by omega⟩ := by
  let f : ℕ → ℝ := fun i =>
    z ⟨min (i + 1) (k + 1), by
      have h : min (i + 1) (k + 1) ≤ k + 1 := min_le_right _ _
      exact Nat.lt_succ_of_le h⟩
  have hstep : ∀ i ∈ Finset.range k, (1 : ℝ) ≤ f (i + 1) - f i := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    have hr0 : (⟨i + 2, by omega⟩ : Fin (k+2)).val ≠ 0 := by dsimp; omega
    have hr1 : (⟨i + 2, by omega⟩ : Fin (k+2)).val ≠ 1 := by dsimp; omega
    have h := gadget_feasible_chain_step_int hz ⟨i + 2, by omega⟩ hr0 hr1
    have hfi : f i = z ⟨i + 1, by omega⟩ := by
      dsimp [f]
      have hmin : min (i + 1) (k + 1) = i + 1 :=
        min_eq_left (Nat.add_le_add_right (Nat.le_of_lt hik) 1)
      apply congrArg z
      apply Fin.ext
      exact hmin
    have hfi1 : f (i + 1) = z ⟨i + 2, by omega⟩ := by
      dsimp [f]
      have hmin : min (i + 1 + 1) (k + 1) = i + 1 + 1 :=
        min_eq_left (Nat.add_le_add_right (Nat.succ_le_of_lt hik) 1)
      apply congrArg z
      apply Fin.ext
      exact hmin
    rw [hfi, hfi1]
    exact h
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  have htel := Finset.sum_range_sub f k
  rw [htel] at hsum
  have hfk : f k = z ⟨k + 1, by omega⟩ := by
    dsimp [f]
    apply congrArg z
    apply Fin.ext
    exact min_self _
  have hf0 : f 0 = z ⟨1, by omega⟩ := by
    dsimp [f]
    have hmin : min (0 + 1) (k + 1) = 0 + 1 := min_eq_left (Nat.succ_le_succ (Nat.zero_le k))
    apply congrArg z
    apply Fin.ext
    exact hmin
  rwa [hfk, hf0] at hsum

end Src.S_arxiv_1801_08751

namespace Src.S_arxiv_1801_08751

lemma norm_sub_apply_le {n : ℕ} (w z : Fin n → ℝ) (j : Fin n) :
    |w j - z j| ≤ ‖w - z‖ := by
  have h := norm_le_pi_norm (w - z) j
  simpa [Pi.sub_apply, Real.norm_eq_abs] using h

lemma gadget_distance_lower {k : ℕ} {z : Fin (k+2) → ℝ}
    (hz : z ∈ feasibleSet (gadgetA k) (gadgetB k) {j : Fin (k+2) | j ≠ 0}) :
    (k : ℝ) / 4 ≤ ‖gadgetW k - z‖ := by
  have htel := gadget_feasible_telescope hz
  let c0 : Fin (k+2) := ⟨1, by omega⟩
  let ck : Fin (k+2) := ⟨k + 1, by omega⟩
  have hw0 : gadgetW k c0 = 0 := by
    have hc0 : c0.val = 1 := rfl
    have hsub : c0.val - 1 = 0 := by omega
    simp [gadgetW, hc0, hsub]
  have hwk : gadgetW k ck = (k : ℝ) / 2 := by
    have hck : ck.val = k + 1 := rfl
    have hck0 : ck.val ≠ 0 := by omega
    have hsub : ck.val - 1 = k := by omega
    simp [gadgetW, hck0, hsub]
  have hδ : (k : ℝ) / 2 ≤ (gadgetW k c0 - z c0) - (gadgetW k ck - z ck) := by
    rw [hw0, hwk]
    have htel' : (k : ℝ) ≤ z ck - z c0 := htel
    linarith
  by_cases h0 : (k : ℝ) / 4 ≤ |gadgetW k c0 - z c0|
  · exact le_trans h0 (norm_sub_apply_le _ _ c0)
  · have h0' : |gadgetW k c0 - z c0| < k / 4 := not_le.mp h0
    have hlt : gadgetW k c0 - z c0 < k / 4 := lt_of_le_of_lt (le_abs_self _) h0'
    have hk : gadgetW k ck - z ck < -k / 4 := by linarith
    have habs : k / 4 ≤ |gadgetW k ck - z ck| := by
      have hneg : k / 4 < -(gadgetW k ck - z ck) := by linarith
      exact le_trans (le_of_lt hneg) (neg_le_abs _)
    exact le_trans habs (norm_sub_apply_le _ _ ck)

end Src.S_arxiv_1801_08751

theorem Task.claim_fails : ¬ Src.S_arxiv_1801_08751.Claim := by
  intro hclaim
  obtain ⟨f, hf⟩ := hclaim
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * max (f 2) 0)
  have hkgt : f 2 < (k : ℝ) / 4 := by
    have hmax : f 2 ≤ max (f 2) 0 := le_max_left _ _
    linarith
  have hΔ := Src.S_arxiv_1801_08751.gadgetA_isMaxSubdet k
  have hJopt : ∃ z, Src.S_arxiv_1801_08751.IsOptimal (Src.S_arxiv_1801_08751.gadgetA k)
      (Src.S_arxiv_1801_08751.gadgetB k) (fun _ => 0) {j : Fin (k+2) | j ≠ 0} z :=
    ⟨Src.S_arxiv_1801_08751.gadgetZ k,
      Src.S_arxiv_1801_08751.isOptimal_of_feasible_zero (Src.S_arxiv_1801_08751.gadgetZ_feasible k)⟩
  have hwopt : Src.S_arxiv_1801_08751.IsOptimal (Src.S_arxiv_1801_08751.gadgetA k)
      (Src.S_arxiv_1801_08751.gadgetB k) (fun _ => 0) ∅ (Src.S_arxiv_1801_08751.gadgetW k) :=
    Src.S_arxiv_1801_08751.isOptimal_of_feasible_zero (Src.S_arxiv_1801_08751.gadgetW_feasible k)
  obtain ⟨z, hzopt, hdist⟩ := hf (k+2) (k+2) (Src.S_arxiv_1801_08751.gadgetA k)
    (Src.S_arxiv_1801_08751.gadgetB k) (fun _ => 0) 2 ∅ {j : Fin (k+2) | j ≠ 0} hΔ hJopt
    (Src.S_arxiv_1801_08751.gadgetW k) hwopt
  have hlow := Src.S_arxiv_1801_08751.gadget_distance_lower hzopt.1
  linarith

namespace Src.S_arxiv_1801_08751

lemma delta_eq_of_isMaxSubdet {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {Δ : ℕ}
    (h : IsMaxSubdet A Δ) : OMA.S_arxiv_1801_08751.delta A = Δ := by
  have hset : {d | ∃ (k : ℕ) (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin n),
      (A.submatrix rows cols).det.natAbs = d} =
      {d : ℕ | ∃ (k : ℕ) (r : Fin k ↪ Fin m) (s : Fin k ↪ Fin n),
        d = (A.submatrix (fun i => r i) (fun j => s j)).det.natAbs} := by
    ext d
    constructor
    · rintro ⟨k, r, s, hd⟩
      exact ⟨k, r, s, hd.symm⟩
    · rintro ⟨k, r, s, hd⟩
      exact ⟨k, r, s, hd.symm⟩
  unfold OMA.S_arxiv_1801_08751.delta
  rw [hset]
  exact h.csSup_eq

lemma pos_of_isMaxSubdet {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {Δ : ℕ}
    (h : IsMaxSubdet A Δ) : 0 < Δ := by
  have h1 : (1 : ℕ) ≤ Δ := h.2 ⟨0, Function.Embedding.ofIsEmpty, Function.Embedding.ofIsEmpty,
    by rw [Matrix.det_isEmpty]; rfl⟩
  omega

lemma feasibleSet_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (I : Set (Fin n)) :
    feasibleSet A b I = OMA.S_arxiv_1801_08751.feasible A b I := by
  ext x
  simp only [feasibleSet, OMA.S_arxiv_1801_08751.feasible, Set.mem_setOf_eq, Matrix.mulVec,
    dotProduct, Matrix.map_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj => (h2 j hj).imp fun a ha => ha.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj => (h2 j hj).imp fun a ha => ha.symm⟩

lemma isOptimal_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : Fin n → ℝ)
    (I : Set (Fin n)) (x : Fin n → ℝ) :
    IsOptimal A b c I x ↔
      OMA.S_arxiv_1801_08751.IsOptimal c (OMA.S_arxiv_1801_08751.feasible A b I) x := by
  unfold IsOptimal OMA.S_arxiv_1801_08751.IsOptimal
  rw [← feasibleSet_eq, isMaxOn_iff]
  rfl

end Src.S_arxiv_1801_08751

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_08751.main) := by
  rintro ⟨f, hf⟩
  apply Task.claim_fails
  refine ⟨fun d => if h : 0 < d then f ⟨d, h⟩ else 0, ?_⟩
  intro m n A b c Δ I J hΔ hJ w hw
  have hd := Src.S_arxiv_1801_08751.delta_eq_of_isMaxSubdet hΔ
  have hΔpos := Src.S_arxiv_1801_08751.pos_of_isMaxSubdet hΔ
  have hpos : 0 < OMA.S_arxiv_1801_08751.delta A := hd ▸ hΔpos
  obtain ⟨z0, hz0⟩ := hJ
  obtain ⟨z, hz, hdist⟩ := hf m n A b c I J hpos
    ⟨z0, (Src.S_arxiv_1801_08751.isOptimal_iff A b c J z0).1 hz0⟩ w
    ((Src.S_arxiv_1801_08751.isOptimal_iff A b c I w).1 hw)
  refine ⟨z, (Src.S_arxiv_1801_08751.isOptimal_iff A b c J z).2 hz, ?_⟩
  have hf_eq : f ⟨OMA.S_arxiv_1801_08751.delta A, hpos⟩ = f ⟨Δ, hΔpos⟩ := congrArg f (Subtype.ext hd)
  simpa only [dif_pos hΔpos, ← hf_eq] using hdist
