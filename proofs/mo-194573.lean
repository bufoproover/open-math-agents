import OMAStatements.S_mo_194573

open Matrix

namespace Witness194573

instance : Fact (Nat.Prime 2) := ⟨by decide⟩
abbrev K := GaloisField 2 3
abbrev V := Fin 2 → K
abbrev G := Matrix.SpecialLinearGroup (Fin 2) K
abbrev M := Matrix (Fin 2) (Fin 2) K

lemma card_K : Nat.card K = 8 := by
  rw [GaloisField.card] <;> decide

lemma pow_seven (r : K) (hr : r ≠ 0) : r ^ 7 = 1 := by
  letI := Fintype.ofFinite K
  have h := FiniteField.pow_card_sub_one_eq_one r hr
  rwa [← Nat.card_eq_fintype_card, card_K] at h

lemma center_bot : Subgroup.center G = ⊥ := by
  apply le_antisymm _ bot_le
  intro A hA
  obtain ⟨r, hr, h⟩ := (Matrix.SpecialLinearGroup.mem_center_iff (A := A)).mp hA
  have hr2 : r ^ 2 = 1 := by simpa using hr
  have hr1 : r = 1 := by
    apply CharTwo.sq_injective
    simpa using hr2
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  change (A : M) = 1
  simpa [hr1] using h.symm

lemma simple_G : IsSimpleGroup G := by
  letI : IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin 2) K) :=
    ProjectiveSpecialLinearGroup.rank_two_simple (by rw [card_K]; decide)
  exact ((QuotientGroup.quotientMulEquivOfEq center_bot).trans QuotientGroup.quotientBot).symm.isSimpleGroup

def witness {F : Type} [Field F] : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨!![0, -1; 1, -1], by simp [Matrix.det_fin_two]⟩

lemma order_x : orderOf (witness : G) = 3 := by
  apply orderOf_eq_prime
  · apply Subtype.ext
    change ((witness : G) : M) ^ 3 = 1
    simp only [pow_succ, pow_zero, one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witness, Matrix.mul_apply, Fin.sum_univ_two]
  · intro e
    have h := congrArg (fun g : G => (g : M) 1 0) e
    simp [witness] at h

lemma nonsingular_pair (a b : K) (h : a ≠ 0 ∨ b ≠ 0) : a * (a - b) - (-b) * b ≠ 0 := by
  intro e
  by_cases hb : b = 0
  · have ha := h.resolve_right (not_not_intro hb)
    rw [hb] at e
    exact (mul_ne_zero ha ha) (by simpa using e)
  · let r : K := a / b
    have hr : r * b = a := div_mul_cancel₀ a hb
    have he : r ^ 2 + r + 1 = 0 := by
      rw [← hr, CharTwo.sub_eq_add, CharTwo.neg_eq, CharTwo.sub_eq_add] at e
      apply (mul_eq_zero.mp (show (r ^ 2 + r + 1) * b ^ 2 = 0 by linear_combination e)).resolve_right
      exact pow_ne_zero _ hb
    have hr0 : r ≠ 0 := by
      intro er
      simp [er] at he
    have hr3 : r ^ 3 = 1 := by linear_combination (r - 1) * he
    have hr1 : r = 1 := calc
      r = (r ^ 3) ^ 2 * r := by rw [hr3]; simp
      _ = r ^ 7 := by ring
      _ = 1 := pow_seven r hr0
    simp [hr1, CharTwo.add_self_eq_zero] at he

lemma fixed_nonzero (P : Subgroup G) (hP : IsPGroup 2 P) : ∃ v : V, v ≠ 0 ∧ ∀ p : P, (p : G) • v = v := by
  have hcard : 2 ∣ Nat.card V := by
    rw [Nat.card_fun, card_K, Nat.card_fin]
    decide
  have hzero : (0 : V) ∈ MulAction.fixedPoints P V := by
    intro p
    change (p : G) • (0 : V) = 0
    exact smul_zero _
  obtain ⟨v, hv, hv0⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hcard hzero
  exact ⟨v, Ne.symm hv0, hv⟩

lemma fixes_pair (x : G) (hx : x = witness) (p : G) (v : V) (hv : v ≠ 0)
    (hp : p • v = v) (hp' : p • (x • v) = x • v) : p = 1 := by
  let B : M := !![v 0, -v 1; v 1, v 0 - v 1]
  have hd : IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_fin_two]
    change v 0 * (v 0 - v 1) - (-v 1) * v 1 ≠ 0
    apply nonsingular_pair
    by_contra! h
    apply hv
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hx0 : (x • v) 0 = -v 1 := by
    change ((x : M) *ᵥ v) 0 = _
    simp [hx, witness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx1 : (x • v) 1 = v 0 - v 1 := by
    change ((x : M) *ᵥ v) 1 = _
    simp [hx, witness, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  have hPB : (p : M) * B = B := by
    ext i j
    fin_cases j
    · have hi := congrFun hp i
      change ((p : M) *ᵥ v) i = v i at hi
      fin_cases i <;> simpa [B, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
    · have hi := congrFun hp' i
      change ((p : M) *ᵥ (x • v)) i = (x • v) i at hi
      fin_cases i <;> simpa [B, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx0, hx1] using hi
  apply Subtype.ext
  change (p : M) = 1
  calc
    (p : M) = (p : M) * B * B⁻¹ := (Matrix.mul_nonsing_inv_cancel_right B _ hd).symm
    _ = B * B⁻¹ := by rw [hPB]
    _ = 1 := Matrix.mul_nonsing_inv B hd

lemma not_normalizes (P : Subgroup G) (hP : IsPGroup 2 P) (hne : P ≠ ⊥) : (witness : G) ∉ Subgroup.normalizer (P : Set G) := by
  intro hx
  let x : G := witness
  change x ∈ Subgroup.normalizer (P : Set G) at hx
  obtain ⟨v, hv, hvP⟩ := fixed_nonzero P hP
  apply hne
  apply le_antisymm _ bot_le
  intro p hp
  apply Subgroup.mem_bot.mpr
  apply fixes_pair x rfl p v hv (hvP ⟨p, hp⟩)
  have hconj : x⁻¹ * p * x ∈ P := by
    have hh := (Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer (P : Set G)).inv_mem hx)) p
    simpa using hh.mp hp
  calc
    p • (x • v) = x • ((x⁻¹ * p * x) • v) := by simp [← mul_smul, mul_assoc]
    _ = x • v := congrArg (fun w : V => x • w) (hvP ⟨_, hconj⟩)

lemma almost : OMA.S_mo_194573.IsAlmostSimple G := by
  letI := simple_G
  have eq_top (P : Subgroup G) (hn : P.Normal) (hP : P ≠ ⊥) : P = ⊤ :=
    (Subgroup.Normal.eq_bot_or_eq_top hn).resolve_left hP
  refine ⟨⊤, inferInstance, top_ne_bot, ?_, Subgroup.topEquiv.isSimpleGroup, ?_⟩
  · intro P hn hP
    exact (eq_top P hn hP).ge
  · intro hc
    have hcG (a b : G) : a * b = b * a := by
      exact congrArg Subtype.val (hc
        (⟨a, Subgroup.mem_top a⟩ : (⊤ : Subgroup G)) ⟨b, Subgroup.mem_top b⟩)
    have hx : (witness : G) ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr (fun a => hcG a witness)
    rw [center_bot, Subgroup.mem_bot] at hx
    have h := order_x
    rw [hx, orderOf_one] at h
    omega

end Witness194573

theorem OMA.solution : type_of% @OMA.S_mo_194573.main := by
  exact ⟨Witness194573.G, inferInstance, inferInstance, Witness194573.almost,
    Witness194573.witness, Witness194573.order_x, Witness194573.not_normalizes⟩
