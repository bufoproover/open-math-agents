import OMAStatements.S_mo_277257

open OMA.S_mo_277257
open scoped BigOperators

namespace OMA.Counter
universe u

def K := ULift.{u} (ZMod 2)
instance : Field K := inferInstanceAs (Field (ULift (ZMod 2)))
instance : DecidableEq K := inferInstanceAs (DecidableEq (ULift (ZMod 2)))
def aa : Fin 3 → ℕ := ![2, 3, 3]
def bb : Fin 3 → ℕ := ![1, 1, 2]
def cc : Fin 3 → K := ![0, 1, 1]
def qq (i j : Fin 3) (_ : j < i) : K := if i = 1 then 0 else 1
abbrev A0 := PresentedAlgebra aa qq
abbrev Mat := Matrix (Fin 18) (Fin 18) K

def L (i : Fin 3) : Mat := fun p j =>
  if (if i = 0 then j.val < 9 ∧ p.val = j.val + 9
      else if i = 1 then j.val < 9 ∧ j.val / 3 % 3 < 2 ∧ p.val = j.val + 3
      else j.val % 3 < 2 ∧ p.val = j.val + 1) then 1 else 0

def R (i : Fin 3) : Mat := fun p j =>
  if (if i = 0 then j.val < 3 ∧ p.val = j.val + 9
      else if i = 1 then j.val / 3 % 3 < 2 ∧ p.val = j.val + 3
      else j.val % 3 < 2 ∧ p.val = j.val + 1) then 1 else 0

def T0 : Mat := fun p j => L 1 p j + if j.val % 3 = 0 ∧ p.val = j.val + 2 then 1 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
lemma T0_eq : T0.{u} = L 1 + L 2 ^ 2 := by
  have h : ∀ t : Fin 18 × Fin 18, T0.{u} t.1 t.2 = (L 1 + L 2 * L 2) t.1 t.2 := by decide +kernel
  rw [pow_two]
  exact Matrix.ext (fun i j => h (i,j))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
lemma lp (i : Fin 3) : L.{u} i ^ aa i = 0 := by
  have h0 : ∀ t : Fin 18 × Fin 18, (L.{u} 0 * L 0) t.1 t.2 = 0 := by decide +kernel
  have h1 : ∀ t : Fin 18 × Fin 18, (L.{u} 1 * L 1 * L 1) t.1 t.2 = 0 := by decide +kernel
  have h2 : ∀ t : Fin 18 × Fin 18, (L.{u} 2 * L 2 * L 2) t.1 t.2 = 0 := by decide +kernel
  fin_cases i
  · change L 0 ^ 2 = 0
    rw [pow_two]
    exact Matrix.ext (fun i j => h0 (i,j))
  · change L 1 ^ 3 = 0
    rw [pow_succ, pow_two]
    exact Matrix.ext (fun i j => h1 (i,j))
  · change L 2 ^ 3 = 0
    rw [pow_succ, pow_two]
    exact Matrix.ext (fun i j => h2 (i,j))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
lemma lr (i j : Fin 3) (h : j < i) : L.{u} i * L j = qq i j h • (L j * L i) := by
  have h' : ∀ (i j : Fin 3) (p s : Fin 18), j < i →
      (L.{u} i * L j) p s = ((if i = 1 then (0 : K.{u}) else 1) • (L j * L i)) p s := by decide +kernel
  exact Matrix.ext (fun p s => h' i j p s h)

noncomputable def rho : A0 →ₐ[K] Mat := RingQuot.liftAlgHom K
  ⟨FreeAlgebra.lift K L, by
    rintro x y ⟨rfl, ⟨i, rfl⟩ | ⟨i,j,h,rfl⟩⟩
    · simpa using lp i
    · simp [lr i j h]⟩

abbrev mk := RingQuot.mkAlgHom K (relations aa qq)
noncomputable def xg (i : Fin 3) : A0 := mk (FreeAlgebra.ι K i)
noncomputable def f0 : A0 := generator aa qq bb cc

@[simp] lemma rho_xg (i : Fin 3) : rho (xg i) = L.{u} i := by simp [rho, xg]

lemma xg_pow (i : Fin 3) : xg.{u} i ^ aa i = 0 := by
  simpa only [xg, map_pow, map_zero] using
    (RingQuot.mkAlgHom_rel K (s := relations aa qq) (x := (FreeAlgebra.ι K i) ^ aa i)
      (y := 0) ⟨rfl, Or.inl ⟨i, rfl⟩⟩)

lemma xg_comm (i j : Fin 3) (h : j < i) : xg.{u} i * xg j = qq i j h • (xg j * xg i) := by
  apply sub_eq_zero.mp
  simpa only [xg, map_sub, map_mul, map_smul, map_zero] using
    (RingQuot.mkAlgHom_rel K (s := relations aa qq)
      (x := FreeAlgebra.ι K i * FreeAlgebra.ι K j - qq i j h • (FreeAlgebra.ι K j * FreeAlgebra.ι K i))
      (y := 0) ⟨rfl, Or.inr ⟨i,j,h,rfl⟩⟩)

lemma gen_val : f0.{u} = xg 1 + xg 2 ^ 2 := by
  simp [f0, generator, Fin.sum_univ_three, bb, cc, xg]

@[simp] lemma rho_f0 : rho f0 = T0.{u} := by simp [gen_val, T0_eq]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
lemma LR (i j : Fin 3) : Commute (L.{u} i) (R j) := by
  have h : ∀ (i j : Fin 3) (p s : Fin 18),
    (L.{u} i * R j) p s = (R j * L i) p s := by decide +kernel
  exact Matrix.ext (h i j)

set_option maxHeartbeats 2000000 in
lemma rho_comm (v : A0.{u}) (i : Fin 3) : Commute (rho v) (R i) := by
  obtain ⟨w,rfl⟩ := RingQuot.mkAlgHom_surjective K (relations aa qq) v
  induction w using FreeAlgebra.induction with
  | grade0 r =>
    change rho (mk (algebraMap K _ r)) * R i = R i * rho (mk (algebraMap K _ r))
    simpa only [AlgHom.commutes] using Algebra.commutes r (R.{u} i)
  | grade1 j =>
    change Commute (rho (xg j)) (R i)
    rw [rho_xg]
    exact LR j i
  | add a b ha hb => simpa only [map_add] using ha.add_left hb
  | mul a b ha hb => simpa only [map_mul] using ha.mul_left hb

def pair (W : Mat) : K × K := (W 6 0, W 10 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
lemma pair_R (W : Mat.{u}) (h : T0 * W = 0) (i : Fin 3) : pair (R i * W) = 0 := by
  have t4 : ∀ k : Fin 18, T0.{u} 4 k = if k = 1 then 1 else 0 := by decide
  have t6 : ∀ k : Fin 18, T0.{u} 6 k = if k = 3 then 1 else 0 := by decide
  have t11 : ∀ k : Fin 18, T0.{u} 11 k = if k = 9 then 1 else 0 := by decide
  have h1 : W 1 0 = 0 := by
    simpa [Matrix.mul_apply, t4, ite_mul] using congrArg (fun M : Mat => M 4 0) h
  have h3 : W 3 0 = 0 := by
    simpa [Matrix.mul_apply, t6, ite_mul] using congrArg (fun M : Mat => M 6 0) h
  have h9 : W 9 0 = 0 := by
    simpa [Matrix.mul_apply, t11, ite_mul] using congrArg (fun M : Mat => M 11 0) h
  have r0a : ∀ k : Fin 18, R.{u} 0 6 k = 0 := by decide
  have r0b : ∀ k : Fin 18, R.{u} 0 10 k = if k = 1 then 1 else 0 := by decide
  have r1a : ∀ k : Fin 18, R.{u} 1 6 k = if k = 3 then 1 else 0 := by decide
  have r1b : ∀ k : Fin 18, R.{u} 1 10 k = 0 := by decide
  have r2a : ∀ k : Fin 18, R.{u} 2 6 k = 0 := by decide
  have r2b : ∀ k : Fin 18, R.{u} 2 10 k = if k = 9 then 1 else 0 := by decide
  fin_cases i <;> change pair (R _ * W) = (0,0) <;>
    simp [pair, Matrix.mul_apply, r0a, r0b, r1a, r1b, r2a, r2b, ite_mul, h1, h3, h9]

lemma pair_L (U : A0.{u}) (h : f0 * U = 0) (i : Fin 3) : pair (rho U * L i) = 0 := by
  have h0 : ∀ (i : Fin 3) (p : Fin 18), L.{u} i p 0 = R i p 0 := by decide
  have hW : T0 * rho U = 0 := by simpa using congrArg rho h
  have hh : pair (rho U * L i) = pair (rho U * R i) := by
    simp [pair, Matrix.mul_apply, h0]
  rw [hh, (rho_comm U i).eq]
  exact pair_R (rho U) hW i

noncomputable def aug : FreeAlgebra K (Fin 3) →ₐ[K] K := FreeAlgebra.lift K (fun _ => 0)

set_option maxHeartbeats 2000000 in
lemma pair_mul (v : FreeAlgebra K.{u} (Fin 3)) (U : A0) (h : f0 * U = 0) :
    pair (rho (U * mk v)) = aug v • pair (rho U) := by
  induction v using FreeAlgebra.induction generalizing U with
  | grade0 r =>
    simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply]
    rw [← Algebra.commutes r (rho U), ← Algebra.smul_def]
    rfl
  | grade1 i =>
    change pair (rho (U * xg i)) = _
    simp [map_mul, aug, pair_L U h i]
  | mul a b ha hb =>
    have H : f0 * (U * mk a) = 0 := by rw [← mul_assoc, h, zero_mul]
    rw [map_mul mk, ← mul_assoc, hb (U * mk a) H, ha U h, map_mul aug, mul_smul]
    exact smul_comm _ _ _
  | add a b ha hb =>
    have H (P Q : Mat.{u}) : pair (P + Q) = pair P + pair Q := rfl
    rw [map_add, mul_add, map_add, H, ha U h, hb U h, map_add, add_smul]

noncomputable def w1 : A0 := xg 1 ^ 2 - xg 1 * xg 2 ^ 2
noncomputable def w2 : A0 := xg 0 * xg 2

lemma w1_ann : f0.{u} * w1 = 0 := by
  have hy : xg.{u} 1 ^ 3 = 0 := xg_pow 1
  have hz : xg.{u} 2 ^ 3 = 0 := xg_pow 2
  have c : Commute (xg.{u} 2) (xg 1) := by
    change xg 2 * xg 1 = xg 1 * xg 2
    simpa [qq] using xg_comm 2 1 (by decide)
  have c1 := c.pow_left 2
  have c2 := c1.pow_right 2
  have hyy : xg.{u} 1 * xg 1 ^ 2 = 0 := by rw [← pow_succ', hy]
  have hzz : xg.{u} 2 ^ 2 * xg 2 ^ 2 = 0 := by
    rw [← pow_add]
    change xg 2 ^ 4 = 0
    rw [pow_succ, hz, zero_mul]
  rw [gen_val, w1, add_mul, mul_sub, mul_sub, ← mul_assoc (xg 2 ^ 2), c1.eq, c2.eq,
    mul_assoc (xg 1) (xg 2 ^ 2) (xg 2 ^ 2), hzz, mul_zero, hyy,
    ← mul_assoc (xg 1) (xg 1), ← pow_two]
  simp

lemma w2_ann : f0.{u} * w2 = 0 := by
  have h1 : xg.{u} 1 * xg 0 = 0 := by simpa [qq] using xg_comm 1 0 (by decide)
  have c : Commute (xg.{u} 2) (xg 0) := by
    change xg 2 * xg 0 = xg 0 * xg 2
    simpa [qq] using xg_comm 2 0 (by decide)
  have hz : xg.{u} 2 ^ 3 = 0 := xg_pow 2
  rw [gen_val, w2, add_mul, ← mul_assoc (xg 1), h1, zero_mul, zero_add,
    ← mul_assoc, (c.pow_left 2).eq, mul_assoc, ← pow_succ, hz, mul_zero]

lemma pair_w1 : pair (rho w1) = ((1 : K.{u}), 0) := by
  simp only [w1, map_sub, map_pow, map_mul, rho_xg]
  apply Prod.ext <;> decide

lemma pair_w2 : pair (rho w2) = ((0 : K.{u}), 1) := by
  simp only [w2, map_mul, rho_xg]
  apply Prod.ext <;> decide

lemma not_principal (U : A0.{u}) (hU : f0 * U = 0)
    (h : ∀ w : A0, f0 * w = 0 → ∃ v, U * v = w) : False := by
  obtain ⟨v1,hv1⟩ := h w1 w1_ann
  obtain ⟨v2,hv2⟩ := h w2 w2_ann
  obtain ⟨t1,rfl⟩ := RingQuot.mkAlgHom_surjective K (relations aa qq) v1
  obtain ⟨t2,rfl⟩ := RingQuot.mkAlgHom_surjective K (relations aa qq) v2
  have hA := pair_mul t1 U hU
  have hB := pair_mul t2 U hU
  rw [hv1, pair_w1] at hA
  rw [hv2, pair_w2] at hB
  have a := congrArg Prod.fst hA
  have b := congrArg Prod.snd hA
  have c := congrArg Prod.snd hB
  change (1 : K) = aug t1 * (pair (rho U)).1 at a
  change (0 : K) = aug t1 * (pair (rho U)).2 at b
  change (1 : K) = aug t2 * (pair (rho U)).2 at c
  rcases mul_eq_zero.mp b.symm with e | e
  · rw [e, zero_mul] at a
    exact one_ne_zero a
  · rw [e, mul_zero] at c
    exact one_ne_zero c

def cols : Fin 9 → Fin 18 := ![0,1,2,3,4,5,9,12,15]
def rows : Fin 9 → Fin 18 := ![3,4,5,6,7,8,11,14,17]
def A1 : Matrix (Fin 18) (Fin 9) K := fun i j => T0 i (cols j)
def A2 : Matrix (Fin 9) (Fin 18) K := fun i j =>
  if cols i = j ∨ (i = 5 ∧ j = 6) then 1 else 0
def A3 : Matrix (Fin 9) (Fin 18) K := fun i j =>
  if rows i = j ∨ (i = 2 ∧ j = 6) then 1 else 0
def A4 : Matrix (Fin 18) (Fin 9) K := fun i j => if i = cols j then 1 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma rank_T0 : T0.{u}.rank = 9 := by
  have h1 : ∀ t : Fin 18 × Fin 18, (A1.{u} * A2) t.1 t.2 = T0 t.1 t.2 := by decide +kernel
  have h2 : ∀ t : Fin 9 × Fin 9, (A3.{u} * T0 * A4) t.1 t.2 = (1 : Matrix (Fin 9) (Fin 9) K) t.1 t.2 := by decide +kernel
  have H1 : A1.{u} * A2 = T0 := Matrix.ext (fun i j => h1 (i,j))
  have H2 : A3.{u} * T0 * A4 = 1 := Matrix.ext (fun i j => h2 (i,j))
  apply le_antisymm
  · rw [← H1]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · calc
      9 = (1 : Matrix (Fin 9) (Fin 9) K.{u}).rank := by simp [Matrix.rank_one]
      _ = (A3 * T0 * A4).rank := by rw [H2]
      _ ≤ (A3 * T0).rank := Matrix.rank_mul_le_left _ _
      _ ≤ T0.rank := Matrix.rank_mul_le_right _ _

def ix (i : Fin 18) : Exponents aa := fun j =>
  ⟨(![i.val / 9, i.val / 3 % 3, i.val % 3] : Fin 3 → ℕ) j, by
    fin_cases j <;> simp [aa] <;> omega⟩

def unIx (w : Exponents aa) : Fin 18 :=
  ⟨9 * (w 0).val + 3 * (w 1).val + (w 2).val, by
    have h0 : (w 0).val < 2 := (w 0).isLt
    have h1 : (w 1).val < 3 := (w 1).isLt
    have h2 : (w 2).val < 3 := (w 2).isLt
    omega⟩

def eqv : Fin 18 ≃ Exponents aa where
  toFun := ix
  invFun := unIx
  left_inv := by decide
  right_inv w := by
    funext j
    apply Fin.ext
    have h0 : (w 0).val < 2 := (w 0).isLt
    have h1 : (w 1).val < 3 := (w 1).isLt
    have h2 : (w 2).val < 3 := (w 2).isLt
    fin_cases j <;> simp [ix, unIx] <;> omega

def cf (x y z : Fin 3 → ℕ) : K :=
  if ∀ i, x i = y i + z i then
    ∏ i : Fin 3, ∏ j : Fin 3, if j < i then (if i = 1 then (0 : K) else 1) ^ (y i * z j) else 1
  else 0

lemma cf_ok (x y z : Fin 3 → ℕ) : productCoeff qq.{u} x y z = cf x y z := by
  by_cases h : ∀ i, x i = y i + z i
  · simp only [productCoeff, cf, h]
    refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => ?_))
    by_cases hij : j < i <;> simp [hij, qq]
  · simp [productCoeff, cf, h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma T_eq : Matrix.reindex eqv.symm eqv.symm (leftMatrix aa qq bb cc) = T0.{u} := by
  have h : ∀ t : Fin 18 × Fin 18,
      (∑ i : Fin 3, cc.{u} i * cf (fun j => (ix t.1 j).val) (singleExponent i (bb i))
        (fun j => (ix t.2 j).val)) = T0 t.1 t.2 := by decide +kernel
  apply Matrix.ext
  intro p s
  change (∑ i : Fin 3, cc i * productCoeff qq (fun j => (ix p j).val)
    (singleExponent i (bb i)) (fun j => (ix s j).val)) = T0 p s
  simpa only [cf_ok] using h (p,s)

lemma matrix_half : 2 * (leftMatrix aa qq bb cc.{u}).rank = ∏ i, aa i := by
  have h : (leftMatrix aa qq bb cc.{u}).rank = 9 := by
    rw [← rank_T0, ← T_eq, Matrix.rank_reindex]
  rw [h]
  decide

end OMA.Counter

open OMA.Counter

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277257.main) := by
  intro h
  have hh := (h K 3 aa (by intro i; fin_cases i <;> decide) qq).1 bb
    (by intro i; fin_cases i <;> decide) cc
  obtain ⟨hr, hgen, _⟩ := hh
  obtain ⟨U, hU⟩ := hgen (hr.mpr matrix_half)
  change (LinearMap.mulRight (MulOpposite A0) (MulOpposite.op f0)).ker =
    (LinearMap.mulRight (MulOpposite A0) (MulOpposite.op U)).range at hU
  apply not_principal U
  · have hu : MulOpposite.op U ∈ (LinearMap.mulRight (MulOpposite A0) (MulOpposite.op U)).range :=
      ⟨1, by simp⟩
    rw [← hU] at hu
    exact MulOpposite.op_injective (LinearMap.mem_ker.mp hu)
  · intro w hw
    have hw' : MulOpposite.op w ∈ (LinearMap.mulRight (MulOpposite A0) (MulOpposite.op f0)).ker :=
      LinearMap.mem_ker.mpr (congrArg MulOpposite.op hw)
    rw [hU] at hw'
    obtain ⟨v, hv⟩ := hw'
    exact ⟨MulOpposite.unop v, MulOpposite.op_injective hv⟩