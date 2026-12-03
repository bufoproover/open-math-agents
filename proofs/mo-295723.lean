import OMAStatements.S_mo_295723

open MvPolynomial
open scoped BigOperators

namespace OMA.SegreAux

abbrev P (m n : ℕ) := MvPolynomial (Fin m ⊕ Fin n) ℂ
abbrev Q (m n : ℕ) := MvPolynomial (Fin m × Fin n) ℂ

noncomputable def coord {m n : ℕ} (i : Fin m) (j : Fin n) : P m n :=
  X (Sum.inl i) * X (Sum.inr j)

noncomputable abbrev B (m n : ℕ) : Subalgebra ℂ (P m n) :=
  Algebra.adjoin ℂ (Set.range (fun p : Fin m × Fin n => coord p.1 p.2))

noncomputable def z {m n : ℕ} (i : Fin m) (j : Fin n) : B m n :=
  ⟨coord i j, Algebra.subset_adjoin ⟨(i,j), rfl⟩⟩

noncomputable def parametrization (m n : ℕ) : Q m n →ₐ[ℂ] B m n :=
  aeval (fun p : Fin m × Fin n => z p.1 p.2)

lemma param_surj (m n : ℕ) : Function.Surjective (parametrization m n) := by
  have e : (B m n).val.comp (parametrization m n) =
      aeval (fun p : Fin m × Fin n => coord p.1 p.2) := by
    ext p
    simp [parametrization, z]
  intro p
  have hp := p.property
  change (p : P m n) ∈ Algebra.adjoin ℂ (Set.range (fun p : Fin m × Fin n => coord p.1 p.2)) at hp
  rw [Algebra.adjoin_range_eq_range_aeval, ← e] at hp
  obtain ⟨q, hq⟩ := hp
  exact ⟨q, Subtype.ext hq⟩

instance (m n : ℕ) : IsNoetherianRing (B m n) :=
  isNoetherianRing_of_fg (Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, rfl⟩)

def stage {m n : ℕ} : Fin m ⊕ Fin n → ℕ :=
  Sum.elim (fun i : Fin m => if i.val + 1 = m then m+n-1 else i.val)
    (fun j : Fin n => m-1+j.val)

noncomputable def cut {m n : ℕ} (t : ℕ) : P m n →ₐ[ℂ] P m n :=
  aeval (fun s => if t ≤ stage s then X s else 0)

lemma cut_X {m n t : ℕ} (s : Fin m ⊕ Fin n) :
    cut t (X s) = (if t ≤ stage s then X s else 0 : P m n) := by
  simp [cut]

noncomputable def primeAt (m n t : ℕ) : Ideal (B m n) :=
  RingHom.ker (((cut t).comp (B m n).val).toRingHom)

instance (m n t : ℕ) : (primeAt m n t).IsPrime := RingHom.ker_isPrime _

lemma cut_comp {m n t u : ℕ} (h : t ≤ u) :
    (cut (m := m) (n := n) u).comp (cut t) = cut u := by
  apply MvPolynomial.algHom_ext
  intro s
  simp only [AlgHom.comp_apply, cut_X]
  split_ifs with ht hu
  · rw [cut_X, if_pos hu]
  · rw [cut_X, if_neg hu]
  · exact (ht (h.trans (by assumption))).elim
  · exact map_zero _

lemma primeAt_mono {m n t u : ℕ} (h : t ≤ u) : primeAt m n t ≤ primeAt m n u := by
  intro p hp
  change cut t (p : P m n) = 0 at hp
  change cut u (p : P m n) = 0
  rw [← cut_comp h, AlgHom.comp_apply, hp, map_zero]

lemma primeAt_strict {m n t : ℕ} (hm : 0 < m) (hn : 0 < n) (ht : t < m+n-1) :
    primeAt m n t < primeAt m n (t+1) := by
  have hex : ∃ (i : Fin m) (j : Fin n),
      min (stage (n := n) (Sum.inl i)) (stage (m := m) (Sum.inr j)) = t := by
    by_cases h : t < m-1
    · refine ⟨⟨t, by omega⟩, ⟨0, hn⟩, ?_⟩
      have ht' : t+1 ≠ m := by omega
      simp [stage, ht', Nat.min_eq_left (Nat.le_of_lt h)]
    · refine ⟨⟨m-1, by omega⟩, ⟨t-(m-1), by omega⟩, ?_⟩
      have hm' : m-1+1 = m := by omega
      simp [stage, hm', show m-1+(t-(m-1)) = t by omega, show t ≤ m+n-1 by omega]
  obtain ⟨i,j,hij⟩ := hex
  have hmem (u : ℕ) : z i j ∈ primeAt m n u ↔ ¬ u ≤ t := by
    change cut u (coord i j) = 0 ↔ _
    rw [coord, map_mul, cut_X, cut_X, ← hij, le_min_iff]
    by_cases hi : u ≤ stage (Sum.inl i : Fin m ⊕ Fin n) <;>
      by_cases hj : u ≤ stage (Sum.inr j : Fin m ⊕ Fin n) <;>
      simp [hi, hj, X_ne_zero]
  apply lt_of_le_of_ne (primeAt_mono (Nat.le_succ t))
  intro eq
  have hmem' := (hmem (t+1)).2 (by omega)
  rw [← eq] at hmem'
  exact (hmem t).1 hmem' le_rfl

lemma height_bound {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : ℕ) (ht : t ≤ m+n-1) :
    (t : ℕ∞) ≤ (primeAt m n t).height := by
  induction t with
  | zero => simp
  | succ t ih =>
    push_cast
    have hs := primeAt_strict (t := t) hm hn (by omega)
    exact (add_le_add_left (ih (by omega)) 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime hs)

lemma cut_final {m n : ℕ} (hm : 0 < m) :
    (cut (m+n-1)).comp ((B m n).val.comp (parametrization m n)) =
      (Algebra.ofId ℂ (P m n)).comp (aeval (0 : Fin m × Fin n → ℂ)) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i,j⟩
  simp only [AlgHom.comp_apply, parametrization, aeval_X]
  change cut (m+n-1) (coord i j) = algebraMap ℂ (P m n) 0
  have hj : ¬ m+n-1 ≤ m-1+j.val := by have := j.isLt; omega
  simp [coord, cut_X, stage, hj]

lemma nonzero_point {m n K : ℕ} (hm : 0 < m) (hn : 0 < n) (hK : K ≤ m+n-2)
    (f : Fin K → B m n) (hf : ∀ k, f k ∈ primeAt m n (m+n-1)) :
    ∃ w ∈ zeroLocus ℂ ((Ideal.span (Set.range f)).comap (parametrization m n).toRingHom),
      w ≠ 0 := by
  let V := primeAt m n (m+n-1)
  let I := Ideal.span (Set.range f)
  let F := parametrization m n
  let J := I.comap F.toRingHom
  have hIV : I ≤ V := Ideal.span_le.mpr (by rintro _ ⟨k,rfl⟩; exact hf k)
  change ∃ w ∈ zeroLocus ℂ J, w ≠ 0
  by_contra! hno
  have hrad : I.radical = V := by
    refine le_antisymm ((Ideal.IsPrime.radical_le_iff (inferInstance : V.IsPrime)).2 hIV) ?_
    intro b hb
    obtain ⟨q, rfl⟩ := param_surj m n b
    change cut (m+n-1) (↑(F q) : P m n) = 0 at hb
    have h := AlgHom.congr_fun (cut_final (n := n) hm) q
    change cut (m+n-1) (↑(F q) : P m n) =
      algebraMap ℂ (P m n) (aeval (0 : Fin m × Fin n → ℂ) q) at h
    rw [hb, eq_comm, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective ℂ (P m n))] at h
    have hq : q ∈ J.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
      intro w hw
      rwa [hno w hw]
    obtain ⟨d, hd⟩ := Ideal.mem_radical_iff.mp hq
    refine Ideal.mem_radical_iff.mpr ⟨d, ?_⟩
    change F (q ^ d) ∈ I at hd
    simpa only [map_pow] using hd
  have hmin : V ∈ I.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, hrad, Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  have hh := Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range f) hmin
  have hcard : (Set.range f).ncard ≤ K := by
    change Nat.card (Set.range f) ≤ K
    simpa using Finite.card_range_le f
  have hle : m+n-1 ≤ K := by
    exact_mod_cast (height_bound hm hn (m+n-1) le_rfl).trans
      (hh.trans (by exact_mod_cast hcard : ((Set.range f).ncard : ℕ∞) ≤ (K : ℕ∞)))
  omega

end OMA.SegreAux

open OMA.SegreAux

theorem OMA.solution : type_of% @OMA.S_mo_295723.main := by
  classical
  intro m n K hm hn hK A _ _ _ _
  let F := parametrization m n
  let g (k : Fin K) : Q m n := ∑ i : Fin m, ∑ j : Fin n, C (A k i j) * X (i,j)
  let f (k : Fin K) := F (g k)
  have hf (k : Fin K) : f k ∈ primeAt m n (m+n-1) := by
    have h := AlgHom.congr_fun (cut_final (n := n) hm) (g k)
    change cut (m+n-1) (↑(f k) : P m n) = _ at h
    change cut (m+n-1) (↑(f k) : P m n) = 0
    rw [h]
    simp [g]
  obtain ⟨w, hw, hw0⟩ := nonzero_point hm hn hK f hf
  have hsome : ∃ p, w p ≠ 0 := by
    by_contra! hz
    exact hw0 (funext hz)
  obtain ⟨⟨i0,j0⟩, h0⟩ := hsome
  let x (j : Fin n) := w (i0,j) / w (i0,j0)
  let y (i : Fin m) := w (i,j0)
  have hfac (i : Fin m) (j : Fin n) : y i * x j = w (i,j) := by
    let p : Q m n := X (i,j) * X (i0,j0) - X (i,j0) * X (i0,j)
    have hp : p ∈ (Ideal.span (Set.range f)).comap F.toRingHom := by
      change F p ∈ Ideal.span (Set.range f)
      have hp0 : F p = 0 := by
        simp only [F, p, parametrization, map_sub, map_mul, aeval_X, sub_eq_zero]
        apply Subtype.ext
        change coord i j * coord i0 j0 = coord i j0 * coord i0 j
        simp only [coord]
        ring
      rw [hp0]
      exact Ideal.zero_mem _
    have he := (mem_zeroLocus_iff.mp hw) p hp
    have hrel : w (i,j) * w (i0,j0) = w (i,j0) * w (i0,j) := by
      simpa only [p, map_sub, map_mul, aeval_X, sub_eq_zero] using he
    change w (i,j0) * (w (i0,j) / w (i0,j0)) = w (i,j)
    rw [← mul_div_assoc]
    exact (div_eq_iff h0).2 hrel.symm
  refine ⟨x, y, ?_, ?_, ?_⟩
  · intro e
    have h := congrFun e j0
    change w (i0,j0) / w (i0,j0) = 0 at h
    simp [h0] at h
  · intro e
    exact h0 (congrFun e i0)
  · intro k
    have hp : g k ∈ (Ideal.span (Set.range f)).comap F.toRingHom :=
      Ideal.subset_span ⟨k, rfl⟩
    have he := (mem_zeroLocus_iff.mp hw) (g k) hp
    simp only [g, map_sum, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply] at he
    change (∑ i : Fin m, y i * ∑ j : Fin n, A k i j * x j) = 0
    simp only [Finset.mul_sum]
    convert he using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← hfac]
    ring