import OMAStatements.S_mo_200843
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Nat.Pairing

open OMA.S_mo_200843
open scoped BigOperators

namespace OMA.AxisProof

variable (k : Type*) [Field k]

abbrev A := ↥(completion k)

lemma exponent_pos (p : ℕ × ℕ) (i : ℕ) : 0 < truncExponent p i := by
  unfold truncExponent
  split <;> omega

lemma variable_mem (p : ℕ × ℕ) (i : ℕ) (h : p.2 < i ∨ p.1 = 0) :
    (MvPolynomial.X i : MvPolynomial ℕ k) ∈ truncIdeal k p := by
  have he : truncExponent p i = 1 := by
    rcases h with h | h
    · simp [truncExponent, Nat.not_le_of_gt h]
    · simp [truncExponent, h]
  have hm : (MvPolynomial.X i : MvPolynomial ℕ k) ^ truncExponent p i ∈
      truncIdeal k p := Ideal.subset_span ⟨i, rfl⟩
  simpa only [he, pow_one] using hm

noncomputable def sumPoly (n l : ℕ) : MvPolynomial ℕ k :=
  ∑ i ∈ Finset.range (l+1), if (Nat.unpair i).1 = n then MvPolynomial.X i else 0

noncomputable def total (n : ℕ) : A k :=
  ⟨fun p => Ideal.Quotient.mk (truncIdeal k p) (sumPoly k n p.2), by
    intro a b hr hl
    change transition k a b hr hl (Ideal.Quotient.mk (truncIdeal k b) (sumPoly k n b.2)) =
      Ideal.Quotient.mk (truncIdeal k a) (sumPoly k n a.2)
    rw [transition, Ideal.Quotient.factor_mk]
    unfold sumPoly
    rw [map_sum, map_sum]
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hl))
    intro i hi hn
    split
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (variable_mem k a i (Or.inl (by
        simp only [Finset.mem_range] at hn
        omega)))
    · exact map_zero _⟩

lemma total_mem (n : ℕ) : total k n ∈ mHat k := by
  change Ideal.Quotient.mk (truncIdeal k (0,0)) (sumPoly k n 0) = 0
  rw [sumPoly, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  split
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (variable_mem k (0,0) i (Or.inr rfl))
  · exact map_zero _

noncomputable def axisPoly (i : ℕ) : MvPolynomial ℕ k →+* DualNumber k :=
  MvPolynomial.eval₂Hom (algebraMap k (DualNumber k)) (fun j => if j = i then DualNumber.eps else 0)

@[simp] lemma axisPoly_X (i j : ℕ) : axisPoly k i (MvPolynomial.X j) =
    if j = i then DualNumber.eps else 0 := by simp [axisPoly]

lemma axis_vanish (i : ℕ) : ∀ p ∈ truncIdeal k (1,i), axisPoly k i p = 0 := by
  change truncIdeal k (1,i) ≤ RingHom.ker (axisPoly k i)
  apply Ideal.span_le.mpr
  rintro _ ⟨j, rfl⟩
  change axisPoly k i (MvPolynomial.X j ^ truncExponent (1,i) j) = 0
  rw [map_pow, axisPoly_X]
  by_cases h : j = i
  · subst j
    simp [truncExponent, DualNumber.eps_pow_two]
  · simp [h, (exponent_pos (1,i) j).ne']

noncomputable def axis (i : ℕ) : A k →+* DualNumber k :=
  (Ideal.Quotient.lift (truncIdeal k (1,i)) (axisPoly k i) (axis_vanish k i)).comp
    ((Pi.evalRingHom (fun p => MvPolynomial ℕ k ⧸ truncIdeal k p) (1,i)).comp (completion k).subtype)

lemma axis_apply (i : ℕ) (f : A k) (p : MvPolynomial ℕ k)
    (hp : f.val (1,i) = Ideal.Quotient.mk (truncIdeal k (1,i)) p) :
    axis k i f = axisPoly k i p := by
  change Ideal.Quotient.lift (truncIdeal k (1,i)) (axisPoly k i) (axis_vanish k i)
    (f.val (1,i)) = _
  rw [hp, Ideal.Quotient.lift_mk]

lemma axis_total (n i : ℕ) : axis k i (total k n) =
    if (Nat.unpair i).1 = n then DualNumber.eps else 0 := by
  rw [axis_apply k i _ (sumPoly k n i) rfl, sumPoly, map_sum]
  rw [Finset.sum_eq_single i]
  · by_cases h : (Nat.unpair i).1 = n <;> simp [h]
  · intro j hj hji
    by_cases h : (Nat.unpair j).1 = n <;> simp [h, hji]
  · simp

noncomputable def tail (n : ℕ) : Ideal (A k) where
  carrier := {f | ∃ N : ℕ, ∀ i, N ≤ i → (Nat.unpair i).1 < n → axis k i f = 0}
  zero_mem' := ⟨0, fun i _ _ => map_zero _⟩
  add_mem' := by
    rintro f g ⟨N, hf⟩ ⟨M, hg⟩
    refine ⟨max N M, fun i hi hn => ?_⟩
    rw [map_add, hf i (le_trans (le_max_left _ _) hi) hn,
      hg i (le_trans (le_max_right _ _) hi) hn, add_zero]
  smul_mem' := by
    rintro c f ⟨N, hf⟩
    refine ⟨N, fun i hi hn => ?_⟩
    change axis k i (c * f) = 0
    rw [map_mul, hf i hi hn, mul_zero]

lemma tail_anti : Antitone (tail k) := by
  intro n m h f hf
  obtain ⟨N, hN⟩ := hf
  exact ⟨N, fun i hi hn => hN i hi (lt_of_lt_of_le hn h)⟩

noncomputable abbrev extIdeal := Ideal.map (toCompletion k) (truncIdeal k (0,0))

lemma ext_le_tail (n : ℕ) : extIdeal k ≤ tail k n := by
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨j, rfl⟩
  change toCompletion k (MvPolynomial.X j ^ truncExponent (0,0) j) ∈ tail k n
  have he : truncExponent (0,0) j = 1 := by simp [truncExponent]
  rw [he, pow_one]
  refine ⟨j+1, fun i hi _ => ?_⟩
  rw [axis_apply k i _ (MvPolynomial.X j) rfl, axisPoly_X, if_neg (by omega)]

lemma total_tail (n : ℕ) : total k n ∈ tail k n := by
  refine ⟨0, fun i _ hi => ?_⟩
  rw [axis_total, if_neg (ne_of_lt hi)]

lemma total_not_tail (n : ℕ) : total k n ∉ tail k (n+1) := by
  rintro ⟨N, hN⟩
  have h := hN (Nat.pair n N) (Nat.right_le_pair n N) (by simp)
  rw [axis_total, Nat.unpair_pair, if_pos rfl] at h
  have hh := congrArg (TrivSqZeroExt.snd : DualNumber k → k) h
  simp at hh

lemma quot_not_artinian {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (K : Submodule R M) (D : ℕ → Submodule R M) (hKD : ∀ n, K ≤ D n)
    (hd : Antitone D) (hs : ∀ n, ∃ x ∈ D n, x ∉ D (n+1)) :
    ¬ IsArtinian R (M ⧸ K) := by
  intro hart
  let chain : ℕ →o (Submodule R (M ⧸ K))ᵒᵈ :=
    ⟨fun n => Submodule.map K.mkQ (D n), fun _ _ h => Submodule.map_mono (hd h)⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes chain
  have h := congrArg (fun S : Submodule R (M ⧸ K) => Submodule.comap K.mkQ S)
    (show Submodule.map K.mkQ (D n) = Submodule.map K.mkQ (D (n+1)) from
      hn (n+1) (Nat.le_succ n))
  simp only [Submodule.comap_map_mkQ, sup_of_le_right (hKD _)] at h
  obtain ⟨x, hx, hnx⟩ := hs n
  exact hnx (h ▸ hx)

lemma ideal_chain {R : Type*} [CommRing R] (P Q : Ideal R) (J : ℕ → Ideal R)
    (hQ : ∀ n, Q ≤ J n) (hJ : Antitone J)
    (h : ∀ n, ∃ x : R, x ∈ P ∧ x ∈ J n ∧ x ∉ J (n+1)) :
    ¬ isArtinianSubmoduleQuotient P Q := by
  refine quot_not_artinian (Submodule.comap P.subtype Q)
    (fun n => Submodule.comap P.subtype (J n))
    (fun n => Submodule.comap_mono (hQ n)) ?_ ?_
  · intro i j hij
    exact Submodule.comap_mono (hJ hij)
  · intro n
    obtain ⟨x, hx, hxn, hxnext⟩ := h n
    exact ⟨⟨x, hx⟩, hxn, hxnext⟩

end OMA.AxisProof

open OMA.AxisProof

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_200843.main := by
  intro k inst
  exact ideal_chain (R := A k) (mHat k) (extIdeal k) (tail k)
    (ext_le_tail k) (tail_anti k) (fun n =>
      ⟨total k n, total_mem k n, total_tail k n, total_not_tail k n⟩)
