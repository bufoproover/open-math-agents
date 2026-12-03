import OMAStatements.S_mo_230612

open OMA.S_mo_230612 Polynomial
open scoped BigOperators
namespace OMA_aux230612

abbrev Ix (m : ℕ) := Fin m × Fin m

noncomputable def evM {L : Type*} [Field L] {m : ℕ} (x y : Fin m → L) : Matrix (Ix m) (Ix m) L :=
  Matrix.of fun a c => x a.1 ^ c.1.val * y a.2 ^ c.2.val

noncomputable def imM {L : Type*} [Field L] {m : ℕ} (x y : Fin m → L) : Matrix (Ix m) (Ix m) L :=
  Matrix.of fun c a => ((evM x y) a c * (m : L)^2)⁻¹

noncomputable def mMat {L : Type*} [Field L] {m : ℕ} (Q : L) (d : Ix m → L) : Matrix (Ix m) (Ix m) L :=
  Matrix.of fun r c => d (r.1 - c.1, r.2 - c.2) * Q ^ ((((r.1 - c.1 : Fin m) : ℕ) + c.1.val) / m)

noncomputable def digitsV {L : Type*} [Field L] (p n k : ℕ) (c : Ix (p ^ n)) : L :=
  (digit p n k (c.1.val * p ^ n + c.2.val) : L) / (p : L) ^ (2 * n + 1)

lemma geo {L : Type*} [Field L] [DecidableEq L] {x y : L} {m : ℕ} (hy : y ≠ 0)
    (h : x ^ m = y ^ m) :
    ∑ i : Fin m, (x / y) ^ (i : ℕ) = if x = y then (m : L) else 0 := by
  by_cases e : x = y
  · subst x
    simp [div_self hy]
  · simp only [if_neg e, Fin.sum_univ_eq_sum_range]
    have hpow : (x / y) ^ m = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hy)]
    have hone : x / y - 1 ≠ 0 := by
      intro hn
      exact e (((div_eq_iff hy).mp (sub_eq_zero.mp hn)).trans (one_mul y))
    apply (mul_right_inj' hone).mp
    rw [mul_zero, mul_comm, geom_sum_mul, hpow, sub_self]

lemma matInv {L : Type*} [Field L] [CharZero L] {m : ℕ} (hm : m ≠ 0)
    {x y : Fin m → L} (hx : Function.Injective x) (hy : Function.Injective y)
    {u v : L} (hu : u ≠ 0) (hv : v ≠ 0) (hxu : ∀ i, x i ^ m = u)
    (hyv : ∀ i, y i ^ m = v) : evM x y * imM x y = 1 := by
  classical
  ext a b
  simp only [Matrix.mul_apply, imM, evM, Matrix.of_apply, Matrix.one_apply]
  have hxn (a : Fin m) : x a ≠ 0 := fun h => hu (by simpa [h, zero_pow hm] using (hxu a).symm)
  have hyn (a : Fin m) : y a ≠ 0 := fun h => hv (by simpa [h, zero_pow hm] using (hyv a).symm)
  calc
    _ = ((∑ i : Fin m, (x a.1 / x b.1)^i.val) *
         (∑ j : Fin m, (y a.2 / y b.2)^j.val)) * ((m : L)^2)⁻¹ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by
      rw [geo (hxn _) ((hxu _).trans (hxu _).symm), geo (hyn _) ((hyv _).trans (hyv _).symm)]
      simp only [hx.eq_iff, hy.eq_iff, Prod.ext_iff]
      split_ifs <;> simp_all [← pow_two]

lemma valShift {m : ℕ} (r c : Fin m) : ((r - c : Fin m) : ℕ) = (r.val + m - c.val) % m := by
  rw [Fin.val_sub, show m - c.val + r.val = r.val + m - c.val by omega]

lemma powRem {L : Type*} [CommMonoid L] {x q : L} {m : ℕ} (h : x ^ m = q) (k : ℕ) :
    x ^ (k % m) * q ^ (k / m) = x ^ k := by
  rw [← h, ← pow_mul, ← pow_add, Nat.mod_add_div]

lemma conj {L : Type*} [Field L] {m : ℕ} [NeZero m] (Q : L) (x y : Fin m → L)
    (hx : ∀ i, x i ^ m = Q) (hy : ∀ i, y i ^ m = 1) (d : Ix m → L) :
    Matrix.diagonal ((evM x y).mulVec d) * evM x y = evM x y * mMat Q d := by
  classical
  ext a c
  rw [Matrix.diagonal_mul, Matrix.mul_apply]
  change (∑ r : Ix m, evM x y a r * d r) * evM x y a c = _
  rw [Finset.sum_mul]
  let e : Ix m ≃ Ix m := Equiv.prodCongr (Equiv.addRight c.1) (Equiv.addRight c.2)
  rw [← e.sum_comp (fun r => evM x y a r * mMat Q d r c)]
  apply Finset.sum_congr rfl
  intro i hi
  have ht : (e i).1 - c.1 = i.1 ∧ (e i).2 - c.2 = i.2 := by simp [e]
  simp only [evM, mMat, Matrix.of_apply, ht.1, ht.2]
  have h₁ : (e i).1.val = (i.1.val + c.1.val) % m := rfl
  have h₂ : (e i).2.val = (i.2.val + c.2.val) % m := rfl
  rw [h₁, h₂]
  have py : y a.2 ^ ((i.2.val + c.2.val) % m) = y a.2 ^ i.2.val * y a.2 ^ c.2.val := by
    simpa only [one_pow, mul_one, pow_add] using powRem (hy a.2) (i.2.val + c.2.val)
  rw [py]
  calc
    _ = (x a.1 ^ (i.1.val + c.1.val) * (y a.2 ^ i.2.val * y a.2 ^ c.2.val)) * d i := by rw [pow_add]; ring
    _ = _ := by rw [← powRem (hx a.1) (i.1.val + c.1.val)]; ring

lemma origChar (p n k : ℕ) : candidateCharpoly p n k = (mMat (p : ℚ) (digitsV p n k)).charpoly := by
  unfold candidateCharpoly
  apply congrArg Matrix.charpoly
  ext r c
  simp only [Matrix.of_apply, mMat, digitsV, valShift]
  ring

lemma charConj {L I : Type*} [Field L] [Fintype I] [DecidableEq I]
    {M D E U : Matrix I I L} (h : E * U = 1) (hc : D * E = E * M) : M.charpoly = D.charpoly := by
  have hu : U * E = 1 := mul_eq_one_comm.mp h
  have h₁ : E * (M * U) = D := by rw [← mul_assoc, ← hc, mul_assoc, h, mul_one]
  have h₂ : (M * U) * E = M := by rw [mul_assoc, hu, mul_one]
  rw [← h₁, Matrix.charpoly_mul_comm, h₂]

lemma charSplit {p n : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Algebra (Padic p) L]
    (x y : Fin (p ^ n) → L) (hx : ∀ i, x i ^ (p ^ n) = p) (hy : ∀ i, y i ^ (p ^ n) = 1)
    (hinv : evM x y * imM x y = 1) (k : ℕ) :
    ((candidateCharpoly p n k).map (Rat.castHom (Padic p))).map (algebraMap (Padic p) L) =
      ∏ i : Ix (p ^ n), (X - C ((evM x y).mulVec (digitsV p n k) i)) := by
  letI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [map_map, origChar, ← Matrix.charpoly_map]
  have H : (mMat (p : ℚ) (digitsV p n k)).map ((algebraMap (Padic p) L).comp (Rat.castHom (Padic p))) =
      mMat (p : L) (digitsV p n k) := by
    ext r c
    simp [mMat, digitsV]
  rw [H, charConj hinv (conj (p : L) x y hx hy (digitsV p n k)), Matrix.charpoly_diagonal]

lemma degChar (p n k : ℕ) : (candidateCharpoly p n k).natDegree = p^n * p^n := by
  rw [origChar, Matrix.charpoly_natDegree_eq_dim]
  simp

lemma supStrict {I : Type*} [Nonempty I] {f : I → ℝ} (hf : (Set.range f).Finite) :
    iSup f < 1 ↔ ∀ i, f i < 1 := by
  constructor
  · intro h i
    exact (le_ciSup hf.bddAbove i).trans_lt h
  · intro h
    obtain ⟨a, ha, hmax⟩ := hf.exists_maximal (Set.range_nonempty _)
    obtain ⟨i, rfl⟩ := ha
    exact lt_of_le_of_lt (ciSup_le (fun j => le_of_not_gt (fun hlt =>
      hlt.not_ge (hmax (Set.mem_range_self j) hlt.le)))) (h i)

lemma smallSpectral {F : Type*} [NormedField F] (P : Polynomial F) :
    spectralValue P < 1 ↔ ∀ i < P.natDegree, ‖P.coeff i‖ < 1 := by
  have hh (i : ℕ) (hi : i < P.natDegree) :
      spectralValueTerms P i < 1 ↔ ‖P.coeff i‖ < 1 := by
    have he : 0 < 1 / ((P.natDegree : ℝ) - i) := one_div_pos.mpr (sub_pos.mpr (by exact_mod_cast hi))
    rw [spectralValueTerms_of_lt_natDegree P hi]
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow_iff (norm_nonneg (P.coeff i)) zero_le_one he
  rw [spectralValue, supStrict (spectralValueTerms_finite_range P)]
  refine ⟨fun h i hi => (hh i hi).mp (h i), fun h i => ?_⟩
  by_cases hi : i < P.natDegree
  · exact (hh i hi).2 (h i hi)
  · rw [spectralValueTerms_of_natDegree_le _ (not_lt.mp hi)]
    norm_num

lemma rootSmall {F L I : Type*} [NormedField F] [IsUltrametricDist F] [Field L] [Algebra F L]
    [Algebra.IsAlgebraic F L] [Fintype I] {P : Polynomial F} {z : I → L}
    (h : P.map (algebraMap F L) = ∏ i, (X - C (z i))) :
    spectralValue P < 1 ↔ ∀ i, spectralNorm F L (z i) < 1 := by
  classical
  let s : Multiset L := Finset.univ.val.map z
  have hs : (mapAlg F L) P = (s.map fun z => X - C z).prod := by
    change P.map _ = _
    dsimp only [s]
    rw [Multiset.map_map]
    exact h
  have he := max_norm_root_eq_spectralValue (spectralAlgNorm_isPowMul (K := F) (L := L))
    (isNonarchimedean_spectralNorm (K := F) (L := L)) (spectralAlgNorm_one (K := F) (L := L)) P s hs
  let f (x : L) := if x ∈ s then spectralNorm F L x else 0
  change iSup f = spectralValue P at he
  have hmem : ∀ x, x ∈ s ↔ ∃ i, z i = x := by simp [s]
  have hb : (Set.range f).Finite := by
    apply (Set.Finite.insert 0 (Set.finite_range (fun i => spectralNorm F L (z i)))).subset
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ s
    · obtain ⟨i, rfl⟩ := (hmem _).mp hx
      exact Set.mem_insert_of_mem _ ⟨i, (if_pos hx).symm⟩
    · exact Set.mem_insert_iff.mpr (Or.inl (if_neg hx))
  rw [← he, supStrict hb]
  refine ⟨fun h i => ?_, fun h x => ?_⟩
  · simpa only [f, if_pos ((hmem _).2 ⟨i, rfl⟩)] using h (z i)
  · by_cases hx : x ∈ s
    · obtain ⟨i, rfl⟩ := (hmem _).mp hx
      simpa [f, hx] using h i
    · simp [f, hx]

lemma charCriteria {p m : ℕ} [Fact p.Prime] {L I : Type*} [NormedField L] [NormedAlgebra (Padic p) L]
    [Algebra.IsAlgebraic (Padic p) L] [Fintype I]
    {P : Polynomial ℚ} (hdeg : P.natDegree = m) {z : I → L}
    (h : (P.map (Rat.castHom (Padic p))).map (algebraMap (Padic p) L) = ∏ i : I, (X - C (z i))) :
    ((∀ t : Fin m, padicNorm p (P.coeff t.val) < 1) ↔ ∀ i, ‖z i‖ < 1) ∧
      (padicNorm p (P.coeff 0) : ℝ) = ∏ i, ‖z i‖ := by
  let Q := P.map (Rat.castHom (Padic p))
  have hn (i : ℕ) : ‖Q.coeff i‖ = (padicNorm p (P.coeff i) : ℝ) := by
    dsimp only [Q]
    rw [coeff_map]
    exact Padic.eq_padicNorm _
  refine ⟨?_, ?_⟩
  · have hs := smallSpectral Q
    have he : Q.natDegree = m := by dsimp only [Q]; rwa [natDegree_map_eq_of_injective (Rat.castHom (Padic p)).injective]
    rw [he] at hs
    have hreal (i : ℕ) : padicNorm p (P.coeff i) < 1 ↔ ‖Q.coeff i‖ < 1 := by
      rw [hn]
      exact_mod_cast Iff.rfl
    have hFin : (∀ t : Fin m, padicNorm p (P.coeff t.val) < 1) ↔ ∀ i < m, ‖Q.coeff i‖ < 1 := by
      exact ⟨fun h i hi => (hreal i).1 (h ⟨i, hi⟩), fun h i => (hreal i).2 (h i i.isLt)⟩
    refine hFin.trans (hs.symm.trans ?_)
    simpa only [NormedAlgebra.norm_eq_spectralNorm (Padic p)] using rootSmall h
  · have hh := congrArg (fun P : Polynomial L => ‖P.coeff 0‖) h
    change ‖(Q.map (algebraMap (Padic p) L)).coeff 0‖ = ‖(∏ i, (X - C (z i))).coeff 0‖ at hh
    simpa only [coeff_map, norm_algebraMap', hn, coeff_zero_prod, coeff_sub, coeff_X_zero,
      coeff_C_zero, zero_sub, norm_prod, norm_neg] using hh

lemma foldGeneric {A : Type*} (f : A → ℚ) (ok : A → Prop) [DecidablePred ok] (s : List A) (j : A) :
    let b := s.foldl (fun j k => if f j < f k ∧ ok k then k else j) j
    f j ≤ f b ∧ (∀ k ∈ s, ok k → f k ≤ f b) ∧ (b = j ∨ ok b) := by
  induction s generalizing j with
  | nil => simp
  | cons k s ih =>
    simp only [List.foldl_cons, List.mem_cons]
    split <;> rename_i h
    · specialize ih k
      dsimp only at ih
      refine ⟨h.1.le.trans ih.1, ?_, ih.2.2.elim (fun e => Or.inr (by rw [e]; exact h.2)) Or.inr⟩
      intro a ha hg
      rcases ha with rfl | ha
      · exact ih.1
      exact ih.2.1 a ha hg
    · specialize ih j
      dsimp only at ih
      refine ⟨ih.1, ?_, ih.2.2⟩
      intro a ha hg
      rcases ha with rfl | ha
      · exact (le_of_not_gt (fun hlt => h ⟨hlt, hg⟩)).trans ih.1
      exact ih.2.1 a ha hg

lemma selectedBest (p n : ℕ) [Fact p.Prime] :
    let f (k : ℕ) := padicNorm p ((candidateCharpoly p n k).coeff 0)
    let ok (k : ℕ) := ∀ t : Fin (p ^ n * p ^ n), padicNorm p ((candidateCharpoly p n k).coeff t.val) < 1
    let b := selectedIndex p n
    (∀ k < radix p n ^ (p ^ n * p ^ n), ok k → f k ≤ f b) ∧ (b = 0 ∨ ok b) := by
  classical
  dsimp only
  have h := foldGeneric (fun k => padicNorm p ((candidateCharpoly p n k).coeff 0))
    (fun k => ∀ t : Fin (p ^ n * p ^ n), padicNorm p ((candidateCharpoly p n k).coeff t.val) < 1)
    (List.range (radix p n ^ (p ^ n * p ^ n))) 0
  exact ⟨fun k hk => h.2.1 k (List.mem_range.mpr hk), h.2.2⟩

lemma rootComplete {L : Type*} [Field L] {m : ℕ} (hm : 0 < m) {ζ a b : L}
    (hζ : IsPrimitiveRoot ζ m) (hb : b ^ m = a ^ m) : ∃ i : Fin m, ζ ^ i.val * a = b := by
  have hmem : b ∈ nthRoots m (a ^ m) := (mem_nthRoots hm).2 hb
  rw [hζ.nthRoots_eq (rfl : a ^ m = a ^ m)] at hmem
  obtain ⟨i, hi, h⟩ := Multiset.mem_map.mp hmem
  exact ⟨⟨i, Multiset.mem_range.mp hi⟩, h⟩

lemma extPair {p n : ℕ} [Fact p.Prime] {ζ α : K p n} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (hα : α ^ (p ^ n) = (p : K p n)) (σ τ : (K p n) ≃ₐ[Padic p] (K p n))
    (h₁ : σ α = τ α) (h₂ : σ ζ = τ ζ) : σ = τ := by
  have hm : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos _
  apply Polynomial.Gal.ext
  intro β hβ
  change σ β = τ β
  have H : β ^ (p ^ n) = (p : K p n) := by
    have h := (Polynomial.mem_rootSet.mp hβ).2
    simpa [sub_eq_zero] using h
  obtain ⟨i, rfl⟩ := rootComplete hm hζ (H.trans hα.symm)
  simp [h₁, h₂]

lemma perms {F L : Type*} [Field F] [Field L] [Algebra F L] {m : ℕ} (hm : 0 < m)
    {ζ α : L} (hζ : IsPrimitiveRoot ζ m) (hα : α ≠ 0)
    (hαF : α ^ m ∈ Set.range (algebraMap F L)) :
    let x (i : Fin m) := ζ ^ i.val * α
    let y (i : Fin m) := ζ ^ i.val
    ∀ σ : L ≃ₐ[F] L, ∃ e : Equiv.Perm (Ix m), ∀ a,
      x (e a).1 = σ (x a.1) ∧ y (e a).2 = σ (y a.2) := by
  classical
  dsimp only
  intro σ
  obtain ⟨u, hu⟩ := hαF
  let x (i : Fin m) := ζ ^ i.val * α
  let y (i : Fin m) := ζ ^ i.val
  have hx (i : Fin m) : x i ^ m = α ^ m := by
    rw [show x i = ζ ^ i.val * α from rfl, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hy (i : Fin m) : y i ^ m = 1 := by
    rw [show y i = ζ ^ i.val from rfl, ← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have H (a : Ix m) : ∃ b : Ix m, x b.1 = σ (x a.1) ∧ y b.2 = σ (y a.2) := by
    have e₁ : σ (x a.1) ^ m = α ^ m := by rw [← map_pow, hx, ← hu, AlgEquiv.commutes]
    have e₂ : σ (y a.2) ^ m = (1 : L) ^ m := by rw [← map_pow, hy, map_one, one_pow]
    obtain ⟨i, hi⟩ := rootComplete hm hζ e₁
    obtain ⟨j, hj⟩ := rootComplete hm hζ e₂
    exact ⟨(i,j), hi, by simpa [y] using hj⟩
  choose f hf using H
  have hi : Function.Injective f := by
    intro a b e
    apply Prod.ext
    · apply Fin.ext
      apply hζ.pow_inj a.1.isLt b.1.isLt
      apply mul_right_cancel₀ hα
      exact σ.injective ((hf a).1.symm.trans ((congrArg (fun j => x j.1) e).trans (hf b).1))
    · apply Fin.ext
      exact hζ.pow_inj a.2.isLt b.2.isLt (σ.injective ((hf a).2.symm.trans ((congrArg (fun j => y j.2) e).trans (hf b).2)))
  exact ⟨Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩, hf⟩

lemma sumBound {L I : Type*} [NormedField L] (hna : IsNonarchimedean (norm : L → ℝ))
    (s : Finset I) (f : I → L) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (hna _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))

lemma recover {p n : ℕ} [Fact p.Prime] {L : Type*} [NormedField L] [CharZero L]
    [NormedAlgebra (Padic p) L] [IsGalois (Padic p) L] [FiniteDimensional (Padic p) L]
    (hna : IsNonarchimedean (norm : L → ℝ)) (hp1 : ‖(p : L)‖ < 1)
    (x y : Fin (p ^ n) → L) (hx : ∀ i, x i ^ (p ^ n) = p) (hy : ∀ i, y i ^ (p ^ n) = 1)
    (hinv : evM x y * imM x y = 1)
    (e : (L ≃ₐ[Padic p] L) → Equiv.Perm (Ix (p ^ n)))
    (he : ∀ σ a, x (e σ a).1 = σ (x a.1) ∧ y (e σ a).2 = σ (y a.2))
    (w : Ix (p ^ n) → L) (hw : ∀ a, ‖w a‖ ≤ 1) (hwe : ∀ σ a, w (e σ a) = σ (w a)) :
    ∃ u : Ix (p ^ n) → PadicInt p,
      (evM x y).mulVec (fun c => algebraMap (Padic p) L (u c : Padic p) / (p : L)^(2*n+1)) = w := by
  classical
  let m := p ^ n
  have hp : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hm : m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  let b (c : Ix m) := ∑ a : Ix m, (p : L) / evM x y a c * w a
  have hEv (σ : L ≃ₐ[Padic p] L) (a c : Ix m) : evM x y (e σ a) c = σ (evM x y a c) := by
    simp [evM, (he σ a).1, (he σ a).2]
  have hfix (c : Ix m) : b c ∈ Set.range (algebraMap (Padic p) L) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed (b c)).2
    intro σ
    change σ (∑ a : Ix m, (p : L) / evM x y a c * w a) = ∑ a : Ix m, (p : L) / evM x y a c * w a
    rw [map_sum, ← Equiv.sum_comp (e σ) (fun a : Ix m => (p : L) / evM x y a c * w a)]
    simp only [map_mul, map_div₀, map_natCast, hEv, hwe] <;> rfl
  have hy1 (i : Fin m) : ‖y i‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hm).mp
    rw [← norm_pow, hy, norm_one, one_pow]
  have hx1 (i : Fin m) : ‖x i‖ ≤ 1 := by
    by_contra! h
    have h' := one_lt_pow₀ h hm
    rw [← norm_pow, hx] at h'
    exact (not_lt_of_ge h'.le) hp1
  have hb (c : Ix m) : ‖b c‖ ≤ 1 := by
    apply sumBound hna _ _ zero_le_one
    intro a ha
    rw [norm_mul, norm_div, evM, Matrix.of_apply, norm_mul, norm_pow, norm_pow, hy1, one_pow, mul_one]
    have hxpow : ‖(p : L)‖ ≤ ‖x a.1‖ ^ c.1.val := by
      rw [← hx a.1, norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg _) (hx1 _) c.1.isLt.le
    have hpos : 0 < ‖x a.1‖ ^ c.1.val := (norm_pos_iff.mpr hp).trans_le hxpow
    exact mul_le_one₀ ((div_le_one hpos).2 hxpow) (norm_nonneg _) (hw a)
  choose q hq using hfix
  let u (c : Ix m) : PadicInt p := ⟨q c, by rw [← norm_algebraMap' L, hq]; exact hb c⟩
  refine ⟨u, ?_⟩
  have hc : (fun c => algebraMap (Padic p) L (u c : Padic p) / (p : L)^(2*n+1)) = (imM x y).mulVec w := by
    funext c
    change algebraMap (Padic p) L (q c) / _ = _
    rw [hq]
    simp only [b, div_eq_mul_inv, Finset.sum_mul, Matrix.mulVec, dotProduct, imM, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro a ha
    have hcast : (m : L) ^ 2 = (p : L) ^ (2*n) := by simp only [m, Nat.cast_pow, ← pow_mul, Nat.mul_comm n]
    rw [hcast, pow_succ]
    field_simp
  rw [hc, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

lemma normP {p : ℕ} [Fact p.Prime] (L : Type*) [NormedField L] [NormedAlgebra (Padic p) L] :
    ‖(p : L)‖ = (p : ℝ)⁻¹ := by
  have he := norm_algebraMap' L (p : Padic p)
  rw [map_natCast, Padic.norm_p] at he
  exact he

lemma approx {p : ℕ} [Fact p.Prime] (L : Type*) [NormedField L] [NormedAlgebra (Padic p) L]
    (u : PadicInt p) (D : ℕ) :
    ∃ a < p ^ (D + 2),
      ‖(a : L) / (p : L)^D - algebraMap (Padic p) L (u : Padic p) / (p : L)^D‖ ≤ ‖(p : L)‖ ^ 2 := by
  refine ⟨u.appr (D + 2), u.appr_lt _, ?_⟩
  have he := (PadicInt.norm_le_pow_iff_mem_span_pow _ (D + 2)).2 (PadicInt.appr_spec (D + 2) u)
  let f := algebraMap (Padic p) L
  have hs : ‖(u.appr (D + 2) : L) - f (u : Padic p)‖ = ‖u - (u.appr (D + 2) : PadicInt p)‖ := by
    rw [norm_sub_rev]
    have hcast : ((u.appr (D + 2) : ℕ) : L) = f (u.appr (D + 2) : Padic p) := by simp [f]
    rw [hcast, ← map_sub, norm_algebraMap']
    rfl
  rw [← sub_div, norm_div, hs, norm_pow]
  have hpos : (0 : ℝ) < ‖(p : L)‖ := by rw [normP]; exact inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
  apply (div_le_iff₀ (pow_pos hpos _)).2
  rw [mul_comm, ← pow_add, normP, inv_pow, ← zpow_natCast, ← zpow_neg]
  exact he

lemma encode {B N : ℕ} (hB : 0 < B) (d : Fin N → ℕ) (hd : ∀ i, d i < B) :
    ∃ k < B ^ N, ∀ i : Fin N, (k / B ^ i.val) % B = d i := by
  induction N with
  | zero => exact ⟨0, by simp, fun i => Fin.elim0 i⟩
  | succ N ih =>
    obtain ⟨k,hk,h⟩ := ih (fun i => d i.succ) (fun i => hd i.succ)
    have hl : d 0 < B := hd 0
    let l := d 0 + B * k
    have hdiv : l / B = k := by
      dsimp [l]
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hl, zero_add]
    refine ⟨l, ?_, ?_⟩
    · rw [pow_succ, ← Nat.div_lt_iff_lt_mul hB, hdiv]
      exact hk
    · refine Fin.cases ?_ (fun i => ?_)
      · simp [l, Nat.add_mod, Nat.mod_eq_of_lt hl]
      · change (l / B ^ (i.val + 1)) % B = _
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
        exact h i

lemma exactNorms {p n : ℕ} [Fact p.Prime] {L : Type*} [NormedField L] [NormedAlgebra (Padic p) L]
    [IsUltrametricDist L] (hna : IsNonarchimedean (norm : L → ℝ))
    {x y : Fin (p^n) → L} (hn : ∀ a c, ‖evM x y a c‖ ≤ 1)
    {w : Ix (p^n) → L} (u : Ix (p^n) → PadicInt p)
    (hw : (evM x y).mulVec (fun c => algebraMap (Padic p) L (u c : Padic p) / (p : L)^(2*n+1)) = w)
    (hpos : 0 < ‖(p : L)‖) (hlt : ‖(p : L)‖ < 1) (hs : ∀ i, ‖(p : L)‖ ≤ ‖w i‖) :
    ∃ k < radix p n ^ (p ^ n * p ^ n), ∀ i, ‖(evM x y).mulVec (digitsV p n k) i‖ = ‖w i‖ := by
  classical
  let m := p^n
  let v (c : Ix m) : L := algebraMap (Padic p) L (u c : Padic p) / (p : L)^(2*n+1)
  choose d hd hb using fun c => approx L (u c) (2*n+1)
  obtain ⟨k,hk,hkdig⟩ := encode (B := radix p n) (N := m*m) (pow_pos (Fact.out : p.Prime).pos _)
    (fun i => d (finProdFinEquiv.symm i)) (fun i => hd (finProdFinEquiv.symm i))
  have hdigit (c : Ix m) : digit p n k (c.1.val * (p^n) + c.2.val) = d c := by
    simpa [digit, finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm] using hkdig (finProdFinEquiv c)
  refine ⟨k, hk, fun a => ?_⟩
  let z := (evM x y).mulVec (digitsV p n k) a
  have hn' : ‖z - w a‖ ≤ ‖(p : L)‖^2 := by
    rw [← hw]
    change ‖(∑ c : Ix m, evM x y a c * digitsV p n k c) - (∑ c : Ix m, evM x y a c * v c)‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    apply sumBound hna _ _ (by positivity)
    intro c hc
    rw [← mul_sub, norm_mul]
    have hbd : ‖digitsV p n k c - v c‖ ≤ ‖(p : L)‖^2 := by simpa only [digitsV, hdigit, v] using hb c
    exact (mul_le_mul (hn _ _) hbd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hsq : ‖(p : L)‖^2 < ‖(p : L)‖ := by rw [pow_two]; nlinarith
  have he : ‖z + -w a‖ < max ‖z‖ ‖-w a‖ := by
    rw [← sub_eq_add_neg, norm_neg]
    exact (hn'.trans_lt (hsq.trans_le (hs a))).trans_le (le_max_right _ _)
  exact (IsUltrametricDist.norm_eq_of_add_norm_lt_max he).trans (norm_neg _)

lemma modify {F L I : Type*} [Field F] [NormedField L] [Algebra F L]
    (e : (L ≃ₐ[F] L) → Equiv.Perm I) (i₀ : I)
    (hid : e (AlgEquiv.refl : L ≃ₐ[F] L) i₀ = i₀)
    (hmul : ∀ σ τ i, e (σ * τ) i = e σ (e τ i))
    (hfree : Function.Injective (fun σ => e σ i₀))
    (hn : ∀ (σ : L ≃ₐ[F] L) z, ‖σ z‖ = ‖z‖)
    (f : I → L) (hf : ∀ σ i, f (e σ i) = σ (f i))
    (hf1 : ∀ i, ‖f i‖ < 1) (b z : L) (hb : ∀ σ : L ≃ₐ[F] L, σ b = b)
    (hb1 : ‖b‖ < 1) (hz : ‖z‖ < 1) (hbz : ‖b‖ ≤ ‖z‖) (hgt : ‖f i₀‖ < ‖z‖) :
    ∃ g : I → L, (∀ σ i, g (e σ i) = σ (g i)) ∧
      (∀ i, ‖b‖ ≤ ‖g i‖ ∧ ‖f i‖ ≤ ‖g i‖ ∧ ‖g i‖ < 1) ∧ ‖f i₀‖ < ‖g i₀‖ := by
  classical
  let g (i : I) := if h : ∃ σ, e σ i₀ = i then h.choose z else if ‖f i‖ < ‖b‖ then b else f i
  have go (σ : L ≃ₐ[F] L) : g (e σ i₀) = σ z := by
    have h : ∃ τ, e τ i₀ = e σ i₀ := ⟨σ, rfl⟩
    simp only [g, dif_pos h, hfree h.choose_spec]
  have gn (i : I) (h : ¬ ∃ σ, e σ i₀ = i) : g i = if ‖f i‖ < ‖b‖ then b else f i := by simp [g, h]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro σ i
    by_cases h : ∃ τ, e τ i₀ = i
    · obtain ⟨τ, rfl⟩ := h
      rw [← hmul, go, go, AlgEquiv.mul_apply]
    · have h' : ¬ ∃ τ, e τ i₀ = e σ i := by
        rintro ⟨τ, hτ⟩
        apply h
        refine ⟨σ⁻¹ * τ, ?_⟩
        apply (e σ).injective
        rw [← hmul, mul_inv_cancel_left, hτ]
      rw [gn i h, gn _ h', hf, hn]
      split_ifs <;> simp [hb]
  · intro i
    by_cases h : ∃ τ, e τ i₀ = i
    · obtain ⟨τ, rfl⟩ := h
      rw [go, hf, hn, hn]
      exact ⟨hbz, hgt.le, hz⟩
    · rw [gn i h]
      split_ifs with h'
      · exact ⟨le_rfl, h'.le, hb1⟩
      · exact ⟨le_of_not_gt h', le_rfl, hf1 _⟩
  · rw [← hid, go, hf, hn, hn]
    exact hgt

lemma strictProd {I : Type*} [Fintype I] (f g : I → ℝ) (i : I) (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 < g i) (h : ∀ i, f i ≤ g i) (hi : f i < g i) : ∏ i, f i < ∏ i, g i := by
  classical
  have hmem : i ∈ (Finset.univ : Finset I) := Finset.mem_univ i
  rw [← Finset.mul_prod_erase _ f hmem, ← Finset.mul_prod_erase _ g hmem]
  exact (mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun j _ => hf j) (fun j _ => h j)) (hf i)).trans_lt
    (mul_lt_mul_of_pos_right hi (Finset.prod_pos (fun j _ => hg j)))

lemma opt {F L I : Type*} [Field F] [NormedField L] [Algebra F L] [Fintype I]
    (e : (L ≃ₐ[F] L) → Equiv.Perm I) (i₀ : I) (pval : L)
    (hp0 : 0 < ‖pval‖) (hp1 : ‖pval‖ < 1) (hpf : ∀ σ : L ≃ₐ[F] L, σ pval = pval)
    (Z : ℕ → I → L) (A : ℕ → ℝ) (ok : ℕ → Prop) (B j : ℕ)
    (hzero : Z 0 = 0)
    (hcrit : ∀ k, (ok k ↔ ∀ i, ‖Z k i‖ < 1) ∧ A k = ∏ i, ‖Z k i‖)
    (hbest : ∀ k < B, ok k → A k ≤ A j) (hgood : j = 0 ∨ ok j)
    (happrox : ∀ w : I → L, (∀ i, ‖pval‖ ≤ ‖w i‖ ∧ ‖w i‖ < 1) →
      (∀ σ i, w (e σ i) = σ (w i)) → ∃ k < B, ∀ i, ‖Z k i‖ = ‖w i‖)
    (himprove : ∀ z : L, ‖z‖ < 1 → ‖pval‖ ≤ ‖z‖ → ‖Z j i₀‖ < ‖z‖ → (∀ i, ‖Z j i‖ < 1) →
      ∃ w : I → L, (∀ σ i, w (e σ i) = σ (w i)) ∧
        (∀ i, ‖pval‖ ≤ ‖w i‖ ∧ ‖Z j i‖ ≤ ‖w i‖ ∧ ‖w i‖ < 1) ∧ ‖Z j i₀‖ < ‖w i₀‖) :
    (0 < ‖Z j i₀‖ ∧ ‖Z j i₀‖ < 1) ∧ ∀ z : L, ‖z‖ < 1 → ‖z‖ ≤ ‖Z j i₀‖ := by
  classical
  have hfeas (w : I → L) (hw : ∀ i, ‖pval‖ ≤ ‖w i‖ ∧ ‖w i‖ < 1)
      (hwe : ∀ σ i, w (e σ i) = σ (w i)) : ∏ i, ‖w i‖ ≤ A j := by
    obtain ⟨k,hk,hkn⟩ := happrox w hw hwe
    have hg := (hcrit k).1.mpr (fun i => (hkn i).trans_lt (hw i).2)
    simpa only [(hcrit k).2, hkn] using hbest k hk hg
  have hpos : 0 < A j := (Finset.prod_pos (f := fun _ : I => ‖pval‖) (fun _ _ => hp0)).trans_le
    (hfeas (fun _ => pval) (fun _ => ⟨le_rfl, hp1⟩) (fun σ _ => (hpf σ).symm))
  have hlt : ∀ i, ‖Z j i‖ < 1 := by
    apply (hcrit j).1.mp
    rcases hgood with rfl | h
    · have hz : A 0 = 0 := by
        rw [(hcrit 0).2, hzero]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (norm_zero : ‖(0 : L)‖ = 0)
      rw [hz] at hpos
      exact (lt_irrefl _ hpos).elim
    · exact h
  have hmax' (z : L) (hz : ‖z‖ < 1) (hb : ‖pval‖ ≤ ‖z‖) : ‖z‖ ≤ ‖Z j i₀‖ := by
    by_contra! hg
    obtain ⟨w,hwe,hw,hwgt⟩ := himprove z hz hb hg hlt
    have hle := hfeas w (fun i => ⟨(hw i).1, (hw i).2.2⟩) hwe
    rw [(hcrit j).2] at hle
    exact (not_lt_of_ge hle) (strictProd (fun i => ‖Z j i‖) (fun i => ‖w i‖) i₀
      (fun _ => norm_nonneg _) (fun i => hp0.trans_le (hw i).1) (fun i => (hw i).2.1) hwgt)
  have hge := hmax' pval hp1 le_rfl
  exact ⟨⟨hp0.trans_le hge, hlt i₀⟩, fun z hz =>
    if h : ‖pval‖ ≤ ‖z‖ then hmax' z hz h else (le_of_not_ge h).trans hge⟩

lemma integralNorm {p : ℕ} [Fact p.Prime] (L : Type*) [Field L] [Algebra (Padic p) L]
    [Algebra.IsAlgebraic (Padic p) L] (x : L) :
    letI : Algebra (PadicInt p) L :=
      ((algebraMap (Padic p) L).comp (PadicInt.subring p).subtype).toAlgebra
    IsIntegral (PadicInt p) x ↔ spectralNorm (Padic p) L x ≤ 1 := by
  letI : Algebra (PadicInt p) L := ((algebraMap (Padic p) L).comp (PadicInt.subring p).subtype).toAlgebra
  haveI : IsScalarTower (PadicInt p) (Padic p) L := IsScalarTower.of_algebraMap_eq' rfl
  constructor
  · rintro ⟨P, hm, hz⟩
    let Q := P.map (algebraMap (PadicInt p) (Padic p))
    have hQ : Q.Monic := hm.map _
    have hQr : aeval x Q = 0 := by
      rw [show Q = P.map (algebraMap (PadicInt p) (Padic p)) from rfl, aeval_map_algebraMap]
      exact hz
    have hk : spectralValue Q ≤ 1 := (spectralValue_le_one_iff hQ).2 (fun i => by
      rw [show Q.coeff i = algebraMap (PadicInt p) (Padic p) (P.coeff i) from coeff_map _ _]
      exact (P.coeff i).property)
    exact (norm_root_le_spectralValue (spectralAlgNorm_isPowMul (K := Padic p) (L := L))
      (isNonarchimedean_spectralNorm (K := Padic p) (L := L)) hQ hQr).trans hk
  · intro hx
    have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := Padic p) x)
    obtain ⟨Q, hQ, h_monic⟩ := Polynomial.lifts_and_degree_eq_and_monic
      (show minpoly (Padic p) x ∈ Polynomial.lifts (algebraMap (PadicInt p) (Padic p)) from by
        rw [Polynomial.lifts_iff_coeff_lifts]
        intro i
        exact ⟨⟨_, (spectralValue_le_one_iff hm).1 hx i⟩, rfl⟩) hm
    refine ⟨Q, h_monic.2, ?_⟩
    change aeval x Q = 0
    rw [← aeval_map_algebraMap (R := PadicInt p) (A := Padic p), hQ, minpoly.aeval]

lemma maximal {R L : Type*} [CommRing R] [NormedField L] [Algebra R L] {S : Subalgebra R L}
    (hS : ∀ x : L, x ∈ S ↔ ‖x‖ ≤ 1) (x : S) (h0 : 0 < ‖(x : L)‖)
    (h1 : ‖(x : L)‖ < 1) (hmax : ∀ z : L, ‖z‖ < 1 → ‖z‖ ≤ ‖(x : L)‖) :
    (Ideal.span ({x} : Set S)).IsMaximal := by
  have hu (y : S) (hy : 1 ≤ ‖(y : L)‖) : IsUnit y := by
    have hym : (y : L) ≠ 0 := by intro e; rw [e, norm_zero] at hy; linarith
    have hInv : (y : L)⁻¹ ∈ S := (hS _).2 (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hy)
    have e : y * (⟨_, hInv⟩ : S) = 1 := Subtype.ext (mul_inv_cancel₀ hym)
    exact ⟨⟨y, _, e, by rw [mul_comm]; exact e⟩, rfl⟩
  have hp : Ideal.span ({x} : Set S) ≠ ⊤ := by
    intro he
    have hx : IsUnit x := Ideal.span_singleton_eq_top.mp he
    obtain ⟨u, rfl⟩ := hx
    have h := (hS _).1 ((↑(u⁻¹) : S).property)
    have heq : ‖((↑u : S) : L)‖ * ‖((↑(u⁻¹) : S) : L)‖ = 1 := by
      rw [← norm_mul]; exact congrArg norm (congrArg Subtype.val u.mul_inv) |>.trans norm_one
    exact (not_lt_of_ge (show 1 ≤ ‖((↑u : S) : L)‖ from by nlinarith [norm_nonneg ((↑u : S) : L)])) h1
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hp
  suffices M ≤ Ideal.span ({x} : Set S) by rwa [le_antisymm hle this]
  intro y hy
  have hy1 : ‖(y : L)‖ < 1 := lt_of_not_ge (fun h => hM.ne_top (M.eq_top_of_isUnit_mem hy (hu y h)))
  have hmem : (y : L) / (x : L) ∈ S := (hS _).2 (by rw [norm_div]; exact (div_le_one h0).2 (hmax _ hy1))
  apply Ideal.mem_span_singleton.mpr
  refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  change (y : L) = (x : L) * ((y : L) / (x : L))
  rw [mul_comm, div_mul_cancel₀ _ (norm_pos_iff.mp h0)]

lemma eqCand {p n : ℕ} [Fact p.Prime] [NeZero (p ^ n)] (hm : 1 < p ^ n) (ζ α : K p n) :
    (evM (fun i => ζ ^ i.val * α) (fun i => ζ ^ i.val)).mulVec (digitsV p n (selectedIndex p n))
      ((0 : Fin (p^n)), (⟨1, hm⟩ : Fin (p^n))) = uniformizerCandidate p n ζ α := by
  unfold uniformizerCandidate
  simp only [Matrix.mulVec, dotProduct, evM, Matrix.of_apply, Fintype.sum_prod_type, digitsV, Fin.val_zero, pow_zero, one_mul, pow_one]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma galois (p n : ℕ) [Fact p.Prime] : IsGalois (Padic p) (K p n) := by
  constructor

lemma ratLeReal {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h

end OMA_aux230612

open OMA_aux230612

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_230612.main := by
  classical
  intro p hp n hn ζ α hζ hα
  let L := K p n
  let m := p ^ n
  have hpp : p.Prime := Fact.out
  have hm : 0 < m := pow_pos hpp.pos _
  have hm1 : 1 < m := one_lt_pow₀ hpp.one_lt hn.ne'
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NormedField L := spectralNorm.normedField (Padic p) (K p n)
  letI : NormedAlgebra (Padic p) L := spectralNorm.normedAlgebra (Padic p) (K p n)
  letI : IsGalois (Padic p) L := galois p n
  have hna : IsNonarchimedean (norm : L → ℝ) := isNonarchimedean_spectralNorm (K := Padic p) (L := K p n)
  haveI : IsUltrametricDist L := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm hna
  have hpn : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
  have hp0 : 0 < ‖(p : L)‖ := norm_pos_iff.mpr hpn
  have hp1 : ‖(p : L)‖ < 1 := by
    have he := norm_algebraMap' L (p : Padic p)
    rw [map_natCast] at he
    rw [he]
    exact Padic.norm_p_lt_one
  have ha : α ≠ 0 := by
    intro he
    rw [he, zero_pow (pow_ne_zero n hpp.ne_zero)] at hα
    exact hpn hα.symm
  let x (i : Fin m) : L := ζ ^ i.val * α
  let y (i : Fin m) : L := ζ ^ i.val
  have hyPow (i : Fin m) : y i ^ m = 1 := by
    dsimp only [y]
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hxPow (i : Fin m) : x i ^ m = (p : L) := by
    change (y i * α) ^ m = _
    rw [mul_pow, hyPow, one_mul]
    exact hα
  have hxi : Function.Injective x := fun a b h => Fin.ext (hζ.pow_inj a.isLt b.isLt (mul_right_cancel₀ ha h))
  have hyi : Function.Injective y := fun a b h => Fin.ext (hζ.pow_inj a.isLt b.isLt h)
  have hinv := matInv hm.ne' hxi hyi hpn one_ne_zero hxPow hyPow
  have hperm := perms (F := Padic p) hm hζ ha (show α ^ m ∈ Set.range (algebraMap (Padic p) L) from
    ⟨(p : Padic p), by rw [map_natCast]; exact hα.symm⟩)
  choose e he using hperm
  change ∀ σ a, x (e σ a).1 = σ (x a.1) ∧ y (e σ a).2 = σ (y a.2) at he
  let i₀ : Ix m := (0, ⟨1, hm1⟩)
  have hid : e (AlgEquiv.refl : L ≃ₐ[Padic p] L) i₀ = i₀ := by
    exact Prod.ext (hxi (he _ _).1) (hyi (he _ _).2)
  have hemul (σ τ : L ≃ₐ[Padic p] L) (i : Ix m) : e (σ * τ) i = e σ (e τ i) := by
    apply Prod.ext
    · apply hxi
      rw [(he _ _).1, (he _ _).1, (he _ _).1, AlgEquiv.mul_apply]
    · apply hyi
      rw [(he _ _).2, (he _ _).2, (he _ _).2, AlgEquiv.mul_apply]
  have hfree : Function.Injective (fun σ => e σ i₀) := by
    intro σ τ h
    change e σ i₀ = e τ i₀ at h
    have hx₀ : x i₀.1 = α := by simp [x, i₀]
    have hy₀ : y i₀.2 = ζ := pow_one _
    apply extPair hζ hα σ τ
    · rw [← hx₀, ← (he σ i₀).1, ← (he τ i₀).1, h]
    · rw [← hy₀, ← (he σ i₀).2, ← (he τ i₀).2, h]
  have hnorm (σ : L ≃ₐ[Padic p] L) (z : L) : ‖σ z‖ = ‖z‖ := (spectralNorm_eq_of_equiv σ z).symm
  have hentry (a c : Ix m) : ‖evM x y a c‖ ≤ 1 := by
    have hx1 (i : Fin m) : ‖x i‖ ≤ 1 := by
      by_contra! h
      have h' := one_lt_pow₀ h hm.ne'
      rw [← norm_pow, hxPow] at h'
      exact (not_lt_of_ge h'.le) hp1
    have hy1 (i : Fin m) : ‖y i‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp
      rw [← norm_pow, hyPow, norm_one, one_pow]
    simpa only [evM, Matrix.of_apply, norm_mul, norm_pow, hy1, one_pow, mul_one] using
      pow_le_one₀ (norm_nonneg _) (hx1 a.1) (n := c.1.val)
  let Z (k : ℕ) : Ix m → L := (evM x y).mulVec (digitsV p n k)
  have hZ (k : ℕ) (σ : L ≃ₐ[Padic p] L) (a : Ix m) : Z k (e σ a) = σ (Z k a) := by
    simp only [Z, Matrix.mulVec, dotProduct, evM, Matrix.of_apply, map_sum, map_mul, map_pow,
      (he σ a).1, (he σ a).2, digitsV, map_div₀, map_natCast]
  have hzero : Z 0 = 0 := by
    funext i
    simp [Z, digitsV, digit, Matrix.mulVec, dotProduct]
  let ok (k : ℕ) := ∀ t : Fin (m*m), padicNorm p ((candidateCharpoly p n k).coeff t.val) < 1
  let A (k : ℕ) : ℝ := padicNorm p ((candidateCharpoly p n k).coeff 0)
  let B := radix p n ^ (m*m)
  let j := selectedIndex p n
  have hcrit (k : ℕ) : (ok k ↔ ∀ i, ‖Z k i‖ < 1) ∧ A k = ∏ i, ‖Z k i‖ :=
    charCriteria (degChar p n k) (charSplit x y hxPow hyPow hinv k)
  obtain ⟨hbest, hgood⟩ := selectedBest p n
  have hbest' : ∀ k < B, ok k → A k ≤ A j := fun k hk hg => ratLeReal (hbest k hk hg)
  have hpfix (σ : L ≃ₐ[Padic p] L) : σ (p : L) = p := map_natCast σ p
  have H := opt e i₀ (p : L) hp0 hp1 hpfix Z A ok B j hzero hcrit hbest' hgood
    (fun w hw hwe => by
      obtain ⟨u, hu⟩ := recover hna hp1 x y hxPow hyPow hinv e he w (fun i => (hw i).2.le) hwe
      exact exactNorms hna hentry u hu hp0 hp1 (fun i => (hw i).1))
    (fun z hz hb hg hf => modify e i₀ hid hemul hfree hnorm (Z j) (hZ j) hf (p : L) z hpfix hp1 hz hb hg)
  have hc : Z j i₀ = uniformizerCandidate p n ζ α := eqCand hm1 ζ α
  letI : Algebra (PadicInt p) L := ((algebraMap (Padic p) L).comp (PadicInt.subring p).subtype).toAlgebra
  let S := integralClosure (PadicInt p) L
  have hS (x : L) : x ∈ S ↔ ‖x‖ ≤ 1 := integralNorm L x
  let t : S := ⟨Z j i₀, (hS _).2 H.1.2.le⟩
  exact ⟨t, hc, maximal hS t H.1.1 H.1.2 H.2⟩
