import OMAStatements.S_mo_285750

namespace OMA.S_mo_285750

open Finset

variable {n : ℕ}

def codeWord (A : Finset (Fin n)) : BinaryWords n := fun i => if i ∈ A then 1 else 0

lemma binary_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

lemma binary_double (a : ZMod 2) : a + a = 0 := by
  rcases binary_cases a with h | h <;> rw [h] <;> decide

lemma word_support (x : BinaryWords n) : codeWord (univ.filter fun i => x i ≠ 0) = x := by
  funext i
  rcases binary_cases (x i) with h | h <;> simp [codeWord, h]

lemma d_apply (σ : Equiv.Perm (Fin n)) (x : BinaryWords n) (i : Fin n) :
    orbitDifference σ x i = x i + x (σ.symm i) := rfl

lemma weight_sum (x : BinaryWords n) : hammingNorm x = ∑ i, (x i).val := by
  unfold hammingNorm
  calc
    (univ.filter fun i => x i ≠ 0).card = ∑ _i ∈ univ.filter (fun i => x i ≠ 0), (1 : ℕ) := by simp
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i hi
      rcases binary_cases (x i) with h | h <;> simp [h] <;> rfl

lemma weight_comp (σ : Equiv.Perm (Fin n)) (x : BinaryWords n) :
    hammingNorm (x ∘ σ) = hammingNorm x := by
  rw [weight_sum, weight_sum]
  exact Equiv.sum_comp σ (fun i => (x i).val)

lemma weight_add (x y : BinaryWords n) :
    hammingNorm (x + y) + 2 * (∑ i, ((x i) * (y i)).val) = hammingNorm x + hammingNorm y := by
  simp only [weight_sum, Pi.add_apply, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rcases binary_cases (x i) with h | h <;> rcases binary_cases (y i) with k | k <;> rw [h, k] <;> decide

lemma cast_dot (x y : BinaryWords n) :
    ((∑ i, ((x i) * (y i)).val : ℕ) : ZMod 2) = dotProduct x y := by
  simp [dotProduct, Nat.cast_sum]

lemma d_weight (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    hammingNorm (orbitDifference σ (codeWord A)) =
      2 * ((A.map σ.toEmbedding) ∩ (univ \ A)).card := by
  let B := A.map σ.toEmbedding
  have hB (i : Fin n) : i ∈ B ↔ σ.symm i ∈ A := by
    simp [B, Finset.mem_map_equiv]
  have h : (univ.filter fun i => orbitDifference σ (codeWord A) i ≠ 0) =
      (B \ A) ∪ (A \ B) := by
    apply Finset.ext
    intro i
    rw [mem_filter]
    simp only [mem_univ, true_and, mem_union, mem_sdiff, hB, d_apply, codeWord]
    by_cases hi : i ∈ A <;> by_cases hj : σ.symm i ∈ A <;> simp [hi, hj] <;> decide
  unfold hammingNorm
  rw [h, card_union_of_disjoint]
  · have hBA : B ∩ (univ \ A) = B \ A := by ext i; simp
    change (B \ A).card + (A \ B).card = 2 * (B ∩ (univ \ A)).card
    rw [hBA]
    have hc : B.card = A.card := card_map _
    have h₁ := card_sdiff (s := A) (t := B)
    have h₂ := card_sdiff (s := B) (t := A)
    rw [inter_comm B A] at h₂
    omega
  · exact Finset.disjoint_left.mpr (by intro i hi hj; exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1)

lemma d_even (σ : Equiv.Perm (Fin n)) (x : BinaryWords n) : 2 ∣ hammingNorm (orbitDifference σ x) := by
  rw [← word_support x, d_weight]
  exact dvd_mul_right _ _

def wordHalf (x : BinaryWords n) : ZMod 2 := ((hammingNorm x / 2 : ℕ) : ZMod 2)

lemma wordHalf_d (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    wordHalf (orbitDifference σ (codeWord A)) =
      (((A.map σ.toEmbedding) ∩ (univ \ A)).card : ZMod 2) := by
  rw [wordHalf, d_weight, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

lemma wordHalf_add (x y : BinaryWords n) (hx : 2 ∣ hammingNorm x) (hy : 2 ∣ hammingNorm y) :
    wordHalf (x + y) + dotProduct x y = wordHalf x + wordHalf y := by
  have h := weight_add x y
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have h' : hammingNorm (x + y) / 2 + (∑ i, ((x i) * (y i)).val) =
      hammingNorm x / 2 + hammingNorm y / 2 := by omega
  have hh := congrArg (fun k : ℕ => (k : ZMod 2)) h'
  simpa only [Nat.cast_add, cast_dot, wordHalf] using hh

lemma d_pair (σ τ : Equiv.Perm (Fin n)) (x : BinaryWords n) :
    orbitDifference σ x + orbitDifference τ x = orbitDifference (σ⁻¹ * τ) x ∘ σ.symm := by
  funext i
  change orbitDifference σ x i + orbitDifference τ x i = orbitDifference (σ⁻¹ * τ) x (σ.symm i)
  simp only [d_apply]
  have h : (σ⁻¹ * τ).symm (σ.symm i) = τ.symm i := by
    change (σ⁻¹ * τ)⁻¹ (σ⁻¹ i) = τ⁻¹ i
    rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
    change τ.symm (σ (σ.symm i)) = τ.symm i
    rw [Equiv.apply_symm_apply]
  rw [h]
  calc
    (x i + x (σ.symm i)) + (x i + x (τ.symm i)) =
        (x i + x i) + (x (σ.symm i) + x (τ.symm i)) := by abel
    _ = _ := by rw [binary_double, zero_add]

def unitBit (u : ℤˣ) : ZMod 2 := if (u : ℤ) = -1 then 1 else 0

lemma unitBit_mul (u v : ℤˣ) : unitBit (u * v) = unitBit u + unitBit v := by
  rcases Int.units_eq_one_or u with h | h <;> rcases Int.units_eq_one_or v with k | k <;>
    rw [h, k] <;> decide

lemma unitBit_pow (m : ℕ) : unitBit ((-1 : ℤˣ) ^ m) = (m : ZMod 2) := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ, unitBit_mul, ih, Nat.cast_succ]; rfl

lemma unitBit_injective : Function.Injective unitBit := by
  intro u v huv
  rcases Int.units_eq_one_or u with h | h <;> rcases Int.units_eq_one_or v with k | k <;>
    subst u <;> subst v
  · rfl
  · exact (by decide : unitBit (1 : ℤˣ) ≠ unitBit (-1)).elim huv
  · exact (by decide : unitBit (-1 : ℤˣ) ≠ unitBit 1).elim huv
  · rfl

lemma sign_pow_iff (σ : Equiv.Perm (Fin n)) (m : ℕ) :
    (-1 : ℤ) ^ m = (Equiv.Perm.sign σ : ℤ) ↔ (m : ZMod 2) = unitBit (Equiv.Perm.sign σ) := by
  have h : (((-1 : ℤˣ) ^ m : ℤˣ) : ℤ) = (-1 : ℤ) ^ m := by simp
  rw [← h, Units.val_inj, ← unitBit_pow m, unitBit_injective.eq_iff]

lemma signBit_diff (σ τ : Equiv.Perm (Fin n)) :
    unitBit (Equiv.Perm.sign (σ⁻¹ * τ)) = unitBit (Equiv.Perm.sign σ) + unitBit (Equiv.Perm.sign τ) := by
  have h : unitBit (Equiv.Perm.sign τ) =
      unitBit (Equiv.Perm.sign σ) + unitBit (Equiv.Perm.sign (σ⁻¹ * τ)) := by
    rw [← unitBit_mul, ← map_mul, mul_inv_cancel_left]
  rw [h, ← add_assoc, binary_double, zero_add]

lemma span_orthogonal (S : Set (BinaryWords n))
    (h : ∀ x ∈ S, ∀ y ∈ S, dotProduct x y = 0) :
    ∀ x ∈ Submodule.span (ZMod 2) S, ∀ y ∈ Submodule.span (ZMod 2) S, dotProduct x y = 0 := by
  intro x hx y hy
  refine Submodule.span_induction (p := fun u _ => dotProduct u y = 0) ?_ ?_ ?_ ?_ hx
  · intro u hu
    refine Submodule.span_induction (p := fun v _ => dotProduct u v = 0) ?_ ?_ ?_ ?_ hy
    · exact h u hu
    · simp
    · intro a b ha hb ha' hb'
      simp [dotProduct_add, ha', hb']
    · intro a v hv hv'
      rcases binary_cases a with rfl | rfl <;> simp [hv']
  · simp
  · intro a b ha hb ha' hb'
    simp [add_dotProduct, ha', hb']
  · intro a u hu hu'
    rcases binary_cases a with rfl | rfl <;> simp [hu']

lemma mem_diff {G : Subgroup (Equiv.Perm (Fin n))} {C : Submodule (ZMod 2) (BinaryWords n)}
    {x : BinaryWords n} : x ∈ differenceSpace G C ↔ ∀ σ : G, orbitDifference (σ : Equiv.Perm (Fin n)) x ∈ C := by
  simp [differenceSpace]

noncomputable def columnMap (G : Subgroup (Equiv.Perm (Fin n)))
    (C : Submodule (ZMod 2) (BinaryWords n))
    (h : ∀ x ∈ C, ∀ y ∈ C, dotProduct x y = 0) :
    differenceSpace G C →ₗ[ZMod 2] (G → ZMod 2) where
  toFun x σ := wordHalf (orbitDifference (σ : Equiv.Perm (Fin n)) x.val)
  map_add' x y := by
    funext σ
    let d := orbitDifference (σ : Equiv.Perm (Fin n))
    change wordHalf (d (x.val + y.val)) = wordHalf (d x.val) + wordHalf (d y.val)
    rw [map_add]
    have he := wordHalf_add (d x.val) (d y.val) (d_even _ _) (d_even _ _)
    rw [h _ (mem_diff.mp x.property σ) _ (mem_diff.mp y.property σ), add_zero] at he
    exact he
  map_smul' a x := by
    rcases binary_cases a with h0 | h1
    · subst a
      funext σ
      simp [wordHalf]
    · subst a
      simp

lemma column_range (G : Subgroup (Equiv.Perm (Fin n)))
    (C : Submodule (ZMod 2) (BinaryWords n))
    (h : ∀ x ∈ C, ∀ y ∈ C, dotProduct x y = 0) :
    (columnMap G C h).range = Submodule.span (ZMod 2) (halfWeightColumns G C) := by
  let b := Module.Free.chooseBasis (ZMod 2) (↥(differenceSpace G C))
  rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
  rfl

lemma indicator_forward (G : Subgroup (Equiv.Perm (Fin n))) (A : Finset (Fin n))
    (hA : ∀ σ : G, wordHalf (orbitDifference (σ : Equiv.Perm (Fin n)) (codeWord A)) =
        unitBit (Equiv.Perm.sign (σ : Equiv.Perm (Fin n)))) :
    ∃ C : Submodule (ZMod 2) (BinaryWords n),
      (∀ x ∈ C, ∀ y ∈ C, dotProduct x y = 0) ∧
        (fun σ : G => unitBit (Equiv.Perm.sign (σ : Equiv.Perm (Fin n)))) ∈
          Submodule.span (ZMod 2) (halfWeightColumns G C) := by
  let x := codeWord A
  let d : G → BinaryWords n := fun σ => orbitDifference (σ : Equiv.Perm (Fin n)) x
  let C := Submodule.span (ZMod 2) (Set.range d)
  have ho : ∀ u ∈ C, ∀ v ∈ C, dotProduct u v = 0 := by
    apply span_orthogonal
    rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩
    have hq : wordHalf (d σ + d τ) = wordHalf (d σ) + wordHalf (d τ) := by
      change wordHalf (orbitDifference (σ : Equiv.Perm (Fin n)) x +
        orbitDifference (τ : Equiv.Perm (Fin n)) x) = _
      rw [d_pair]
      have he : wordHalf (d (σ⁻¹ * τ) ∘ (σ : Equiv.Perm (Fin n)).symm) = wordHalf (d (σ⁻¹ * τ)) := by
        unfold wordHalf
        rw [weight_comp]
      change wordHalf (d (σ⁻¹ * τ) ∘ (σ : Equiv.Perm (Fin n)).symm) = wordHalf (d σ) + wordHalf (d τ)
      rw [he, hA (σ⁻¹ * τ), hA σ, hA τ]
      exact signBit_diff _ _
    have he := wordHalf_add (d σ) (d τ) (d_even _ _) (d_even _ _)
    rw [← hq] at he
    exact add_left_cancel (he.trans (add_zero _).symm)
  refine ⟨C, ho, ?_⟩
  rw [← column_range G C ho, LinearMap.mem_range]
  refine ⟨⟨x, mem_diff.mpr (fun σ => Submodule.subset_span (Set.mem_range_self σ))⟩, ?_⟩
  funext σ
  exact hA σ

end OMA.S_mo_285750

open OMA.S_mo_285750 in
theorem OMA.solution : type_of% @OMA.S_mo_285750.main := by
  intro p _ _ G
  constructor
  · rintro ⟨A, hA⟩
    apply indicator_forward G A
    intro σ
    rw [wordHalf_d]
    exact (sign_pow_iff _ _).mp (hA σ σ.property)
  · rintro ⟨C, hC, hs⟩
    rw [← column_range G C hC, LinearMap.mem_range] at hs
    obtain ⟨x, hx⟩ := hs
    let A := Finset.univ.filter fun i => x.val i ≠ 0
    refine ⟨A, ?_⟩
    intro σ hσ
    apply (sign_pow_iff _ _).mpr
    rw [← wordHalf_d, word_support]
    exact congrFun hx (⟨σ, hσ⟩ : G)