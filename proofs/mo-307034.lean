import OMAStatements.S_mo_307034

namespace OMA.MO307034
open Polynomial
abbrev K := ZMod 11
instance : Fact (Nat.Prime 11) := ⟨by decide⟩

noncomputable def P (d : ℕ) (c : K) : K[X] := X^d - (X + C c)

lemma degP {d : ℕ} (hd : 1 < d) (c : K) : (P d c).natDegree = d := by
  unfold P
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  simpa using hd

lemma monP {d : ℕ} (hd : 1 < d) (c : K) : (P d c).Monic := by
  rw [Monic, leadingCoeff, degP hd]
  have h : (X + C c).natDegree < d := by simpa using hd
  simp [P, coeff_sub_eq_left_of_lt h]

lemma rootOfDegOne {p : K[X]} (h : p.natDegree = 1) : ∃ r : K, p.eval r = 0 := by
  obtain ⟨a, ha, b, rfl⟩ := natDegree_eq_one.mp h
  refine ⟨-b/a, ?_⟩
  simp only [eval_add, eval_mul, eval_C, eval_X]
  field_simp
  ring

lemma quadForm {p : K[X]} (hm : p.Monic) (hd : p.natDegree = 2) :
    p = X^2 + C (p.coeff 1) * X + C (p.coeff 0) := by
  ext i
  have ht : p.coeff 2 = 1 := by rw [← hd, coeff_natDegree]; exact hm
  by_cases hi : i ≤ 2
  · interval_cases i <;> simp [coeff_add, coeff_X_pow, ht]
  · have hz : p.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h1 : i ≠ 1 := by omega
    have h2 : i ≠ 2 := by omega
    have h0 : i ≠ 0 := by omega
    simp [hz, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, h2, h0, Ne.symm h1]

lemma noRoot3 : ∀ r : K, r^3 - (r + 7) ≠ 0 := by decide
lemma noRoot4 : ∀ r : K, r^4 - (r + 9) ≠ 0 := by decide
lemma noQuad : ∀ a b : K, ¬ (b * (a^2-b) = -9 ∧ a * (a^2-b) + b * (-a) = -1) := by decide

lemma irreducibleP {d : ℕ} {c : K} (hd : d = 3 ∨ d = 4)
    (hr : ∀ r : K, r^d - (r + c) ≠ 0) (hc : d = 4 → c = 9) : Irreducible (P d c) := by
  have hh : 1 < d := by omega
  have hD := degP hh c
  apply (monP hh c).irreducible_iff_natDegree.mpr
  refine ⟨?_, ?_⟩
  · intro h
    rw [h, natDegree_one] at hD
    omega
  · intro f g hf hg hfg
    have H : f.natDegree + g.natDegree = d := by
      rw [← natDegree_mul hf.ne_zero hg.ne_zero, hfg, hD]
    by_contra h
    push Not at h
    have H' : f.natDegree = 1 ∨ g.natDegree = 1 ∨ (d = 4 ∧ f.natDegree = 2 ∧ g.natDegree = 2) := by omega
    rcases H' with h1 | h1 | ⟨rfl, h2, h3⟩
    · obtain ⟨r, hrr⟩ := rootOfDegOne h1
      apply hr r
      simpa [P, eval_mul, hrr] using (congrArg (eval r) hfg).symm
    · obtain ⟨r, hrr⟩ := rootOfDegOne h1
      apply hr r
      simpa [P, eval_mul, hrr] using (congrArg (eval r) hfg).symm
    · obtain rfl := hc rfl
      let a := f.coeff 1
      let b := f.coeff 0
      let e := g.coeff 1
      let j := g.coeff 0
      have hprod : X^4 + C (a+e) * X^3 + C (b+j+a*e) * X^2 + C (a*j+b*e) * X + C (b*j) = P 4 9 := by
        rw [← hfg, quadForm hf h2, quadForm hg h3]
        change _ = (X^2 + C a * X + C b) * (X^2 + C e * X + C j)
        simp only [map_add, map_mul]
        ring
      have get3 := congrArg (fun p : K[X] => p.coeff 3) hprod
      have get2 := congrArg (fun p : K[X] => p.coeff 2) hprod
      have get1 := congrArg (fun p : K[X] => p.coeff 1) hprod
      have get0 := congrArg (fun p : K[X] => p.coeff 0) hprod
      simp only [P, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at get3 get2 get1 get0
      norm_num at get3 get2 get1 get0
      have he : e = -a := by linear_combination get3
      have hj : j = a^2-b := by rw [he] at get2; linear_combination get2
      exact noQuad a b ⟨by simpa [hj] using get0, by simpa [hj,he] using get1⟩

instance : Fact (Irreducible (P 3 7)) := ⟨irreducibleP (Or.inl rfl) noRoot3 (by omega)⟩
instance : Fact (Irreducible (P 4 9)) := ⟨irreducibleP (Or.inr rfl) noRoot4 (fun _ => rfl)⟩

abbrev E (d : ℕ) (c : K) := AdjoinRoot (P d c)
noncomputable def bas {d : ℕ} (hd : 1 < d) (c : K) : Module.Basis (Fin d) K (E d c) :=
  (AdjoinRoot.powerBasis' (monP hd c)).basis.reindex (finCongr (degP hd c))

lemma bas_eq {d : ℕ} (hd : 1 < d) (c : K) (i : Fin d) : bas hd c i = (AdjoinRoot.root (P d c))^(i : ℕ) := by
  rw [bas, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

lemma rankE {d : ℕ} (hd : 1 < d) (c : K) : Module.finrank K (E d c) = d := by
  simpa using Module.finrank_eq_card_basis (bas hd c)

lemma rootRel (d : ℕ) (c : K) : (AdjoinRoot.root (P d c))^d = AdjoinRoot.root (P d c) + AdjoinRoot.of (P d c) c := by
  apply sub_eq_zero.mp
  have h : AdjoinRoot.mk (P d c) (P d c) = 0 := AdjoinRoot.mk_self
  change AdjoinRoot.mk (P d c) (X^d - (X + C c)) = 0 at h
  simpa only [map_sub, map_add, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] using h

def A (a b c : K) : Matrix (Fin 3) (Fin 3) K :=
  !![c, 7*a, 7*b; b, c+a, b+7*a; a, b, c+a]

def B (a b c : K) : Matrix (Fin 4) (Fin 4) K :=
  !![c, 0, 9*a, 9*b; b, c, a, b+9*a; a, b, c, a; 0, a, b, c]

def D3 (T : Matrix (Fin 3) (Fin 3) K) : K :=
  T 0 0 * T 1 1 * T 2 2 - T 0 0 * T 1 2 * T 2 1 - T 0 1 * T 1 0 * T 2 2 +
    T 0 1 * T 1 2 * T 2 0 + T 0 2 * T 1 0 * T 2 1 - T 0 2 * T 1 1 * T 2 0

def D4 (T : Matrix (Fin 4) (Fin 4) K) : K :=
  T 0 0 * D3 (T.submatrix Fin.succ (0 : Fin 4).succAbove) -
  T 0 1 * D3 (T.submatrix Fin.succ (1 : Fin 4).succAbove) +
  T 0 2 * D3 (T.submatrix Fin.succ (2 : Fin 4).succAbove) -
  T 0 3 * D3 (T.submatrix Fin.succ (3 : Fin 4).succAbove)

lemma det3 (T : Matrix (Fin 3) (Fin 3) K) : T.det = D3 T := Matrix.det_fin_three T
lemma det4 (T : Matrix (Fin 4) (Fin 4) K) : T.det = D4 T := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [D4, det3]
  norm_num
  ring

lemma normOfCols {d : ℕ} {S : Type} [Ring S] [Algebra K S]
    (b : Module.Basis (Fin d) K S) (x : S) (T : Matrix (Fin d) (Fin d) K)
    (h : ∀ j, x * b j = b.equivFun.symm (fun i => T i j)) : Algebra.norm K x = T.det := by
  rw [Algebra.norm_eq_matrix_det b]
  congr 1
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, h, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

lemma normL (a b c : K) :
    Algebra.norm K ((bas (d := 3) (by decide) 7).equivFun.symm ![c,b,a]) = D3 (A a b c) := by
  rw [← det3]
  refine normOfCols (bas (by decide) 7) _ _ ?_
  intro j
  let t := AdjoinRoot.root (P 3 7)
  have h3 : t^3 = t + AdjoinRoot.of (P 3 7) 7 := rootRel 3 7
  have h4 : t^4 = t^2 + AdjoinRoot.of (P 3 7) 7*t := by rw [pow_succ, h3]; ring
  fin_cases j <;>
    simp [Module.Basis.equivFun_symm_apply, Fin.sum_univ_three, bas_eq, A, Algebra.smul_def]
  · linear_combination (AdjoinRoot.of (P 3 7) a) * h3
  · linear_combination (AdjoinRoot.of (P 3 7) b) * h3 + (AdjoinRoot.of (P 3 7) a) * h4

lemma normM (a b c : K) :
    Algebra.norm K ((bas (d := 4) (by decide) 9).equivFun.symm ![c,b,a,0]) = D4 (B a b c) := by
  rw [← det4]
  refine normOfCols (bas (by decide) 9) _ _ ?_
  intro j
  let t := AdjoinRoot.root (P 4 9)
  have h4 : t^4 = t + AdjoinRoot.of (P 4 9) 9 := rootRel 4 9
  have h5 : t^5 = t^2 + AdjoinRoot.of (P 4 9) 9*t := by rw [pow_succ, h4]; ring
  fin_cases j <;>
    simp [Module.Basis.equivFun_symm_apply, Fin.sum_univ_four, bas_eq, B, Algebra.smul_def]
  · ring
  · linear_combination (AdjoinRoot.of (P 4 9) a) * h4
  · linear_combination (AdjoinRoot.of (P 4 9) b) * h4 + (AdjoinRoot.of (P 4 9) a) * h5

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
lemma cert : ∀ a b c : K, D3 (A a b c) = 1 → 4 * D4 (B (a+7*b+3*c) (10*b+6*c) (9*b+8*c)) ≠ 1 := by
  decide

lemma sc : D4 (B 1 0 0) = 4 := by decide

def T : (Fin 3 → K) →ₗ[K] (Fin 4 → K) where
  toFun v := ![9*v 1+8*v 0,10*v 1+6*v 0,v 2+7*v 1+3*v 0,0]
  map_add' v w := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' r v := by
    funext i
    fin_cases i <;> simp <;> ring

lemma testKer : ∀ a b c : K,
    9*b+8*c = 0 → 10*b+6*c = 0 → a+7*b+3*c = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by decide

lemma injT : Function.Injective T := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v h
  have h0 := congrFun h (0 : Fin 4)
  have h1 := congrFun h (1 : Fin 4)
  have h2 := congrFun h (2 : Fin 4)
  change 9*v 1+8*v 0 = 0 at h0
  change 10*v 1+6*v 0 = 0 at h1
  change v 2+7*v 1+3*v 0 = 0 at h2
  obtain ⟨ha,hb,hc⟩ := testKer _ _ _ h0 h1 h2
  funext i
  fin_cases i <;> assumption

noncomputable def bL := bas (d := 3) (by decide) 7
noncomputable def bM := bas (d := 4) (by decide) 9
noncomputable def s : E 4 9 := bM.equivFun.symm ![0,0,1,0]

lemma ns : Algebra.norm K s = 4 := (normM 1 0 0).trans sc

noncomputable def F : E 3 7 →ₗ[K] E 4 9 :=
  (LinearMap.mulLeft K s).comp (bM.equivFun.symm.toLinearMap.comp (T.comp bL.equivFun.toLinearMap))

lemma injF : Function.Injective F := by
  have hs : s ≠ 0 := by
    intro hs
    have : Module.Finite K (E 4 9) := (monP (d := 4) (by decide) 9).finite_adjoinRoot
    have h := ns
    rw [hs, Algebra.norm_zero] at h
    exact (by decide : (0 : K) ≠ 4) h
  exact (mul_right_injective₀ hs).comp (bM.equivFun.symm.injective.comp (injT.comp bL.equivFun.injective))

lemma noF (x : E 3 7) (hx : Algebra.norm K x = 1) : Algebra.norm K (F x) ≠ 1 := by
  let v := bL.equivFun x
  have hv : ![v 0,v 1,v 2] = v := by
    funext i
    fin_cases i <;> rfl
  have hL := normL (v 2) (v 1) (v 0)
  change Algebra.norm K (bL.equivFun.symm ![v 0,v 1,v 2]) = _ at hL
  rw [hv, LinearEquiv.symm_apply_apply, hx] at hL
  change Algebra.norm K (s * bM.equivFun.symm (T v)) ≠ 1
  rw [map_mul, ns]
  change 4 * Algebra.norm K (bM.equivFun.symm ![9*v 1+8*v 0,10*v 1+6*v 0,v 2+7*v 1+3*v 0,0]) ≠ 1
  rw [bM, normM]
  exact cert _ _ _ hL.symm

end OMA.MO307034

open OMA.MO307034

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307034.main) := by
  intro h
  obtain ⟨x,hx,hy⟩ := h K (E 4 9) (E 3 7) 4 (by decide)
    (rankE (d := 4) (by decide) 9) (rankE (d := 3) (by decide) 7) F injF
  exact noF x hx hy
