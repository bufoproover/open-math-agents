import OMAStatements.S_mo_265770

open OMA.S_mo_265770
open scoped BigOperators

namespace OMA

variable {X : Type*} {s r : Set (FreeGroup X)}

def relationInclusion (h : s ⊆ r) : RelationModule s →+ RelationModule r :=
  (Abelianization.map (Subgroup.inclusion (Subgroup.normalClosure_mono h))).toAdditive

def conjugatedRelator (R : r) (w : FreeGroup X) : Subgroup.normalClosure r :=
  ⟨w * R.val * w⁻¹,
    (inferInstance : (Subgroup.normalClosure r).Normal).conj_mem _
      (Subgroup.subset_normalClosure R.property) w⟩

lemma conjugatedRelator_eq (R : r) (u v : FreeGroup X)
    (huv : PresentedGroup.mk r u = PresentedGroup.mk r v) :
    Abelianization.of (conjugatedRelator R u) = Abelianization.of (conjugatedRelator R v) := by
  let d : Subgroup.normalClosure r := ⟨u * v⁻¹, PresentedGroup.mk_eq_one_iff.mp (by
    rw [map_mul, map_inv, huv, mul_inv_cancel])⟩
  have he : conjugatedRelator R u = d * conjugatedRelator R v * d⁻¹ := by
    apply Subtype.ext
    change u * R.val * u⁻¹ = (u * v⁻¹) * (v * R.val * v⁻¹) * (u * v⁻¹)⁻¹
    group
  rw [he, map_mul, map_mul, map_inv, mul_comm (Abelianization.of d), mul_assoc, mul_inv_cancel, mul_one]

lemma ambientTerm (h : s ⊆ r) (R : s) (z : MonoidAlgebra ℤ (PresentedGroup s)) :
    relationInclusion h (relatorTerm s R z) =
      relatorTerm r ⟨R.val, h R.property⟩ (coefficientMap h z) := by
  classical
  let S : r := ⟨R.val, h R.property⟩
  let a (g : PresentedGroup s) : FreeGroup X := Classical.choose (PresentedGroup.mk_surjective s g)
  let b (g : PresentedGroup r) : FreeGroup X := Classical.choose (PresentedGroup.mk_surjective r g)
  change relationInclusion h (z.coeff.sum fun g k =>
    k • Additive.ofMul (Abelianization.of (conjugatedRelator R (a g)))) =
      (Finsupp.mapDomain (toAmbientGroup h) z.coeff).sum fun g k =>
        k • Additive.ofMul (Abelianization.of (conjugatedRelator S (b g)))
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; apply add_zsmul)]
  unfold Finsupp.sum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro g hg
  rw [map_zsmul]
  congr 1
  change Additive.ofMul ((Abelianization.map (Subgroup.inclusion (Subgroup.normalClosure_mono h)))
    (Abelianization.of (conjugatedRelator R (a g)))) = _
  rw [Abelianization.map_of]
  apply congrArg Additive.ofMul
  change Abelianization.of (conjugatedRelator S (a g)) = _
  apply conjugatedRelator_eq
  calc
    PresentedGroup.mk r (a g) = toAmbientGroup h (PresentedGroup.mk s (a g)) := rfl
    _ = toAmbientGroup h g := congrArg (toAmbientGroup h) (Classical.choose_spec (PresentedGroup.mk_surjective s g))
    _ = PresentedGroup.mk r (b (toAmbientGroup h g)) := (Classical.choose_spec (PresentedGroup.mk_surjective r (toAmbientGroup h g))).symm

lemma relatorTermZero (R : r) : relatorTerm r R 0 = 0 := by
  simp [relatorTerm]

lemma relatorTermAdd (R : r) (c d : MonoidAlgebra ℤ (PresentedGroup r)) :
    relatorTerm r R (c + d) = relatorTerm r R c + relatorTerm r R d := by
  classical
  unfold relatorTerm
  dsimp only
  rw [MonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index <;> simp [add_zsmul]

lemma ambientIndependent (hr : Function.Injective (relatorCombination r))
    {n : ℕ} (R : Fin n ↪ r) (c : Fin n → MonoidAlgebra ℤ (PresentedGroup r))
    (hc : (∑ i, relatorTerm r (R i) (c i)) = 0) : ∀ i, c i = 0 := by
  classical
  let L : (r →₀ MonoidAlgebra ℤ (PresentedGroup r)) →+ RelationModule r :=
    { toFun := relatorCombination r
      map_zero' := by simp [relatorCombination]
      map_add' := fun _ _ => Finsupp.sum_add_index (fun a _ => relatorTermZero a)
        (fun a _ => relatorTermAdd a) }
  let w : r →₀ MonoidAlgebra ℤ (PresentedGroup r) := ∑ i, Finsupp.single (R i) (c i)
  have he : relatorCombination r w = ∑ i, relatorTerm r (R i) (c i) := by
    change L (∑ i, Finsupp.single (R i) (c i)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact Finsupp.sum_single_index (relatorTermZero (R i))
  have hw : w = 0 := hr (by rw [he, hc]; simp [relatorCombination])
  intro i
  have hi : w (R i) = c i := by
    unfold w
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      exact Finsupp.single_eq_of_ne (fun e => hji (R.injective e.symm))
    · simp
  rw [← hi, hw, Finsupp.zero_apply]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_265770.main := by
  intro X r s h hr n hn R z hz hrel
  let S : Fin n ↪ r := ⟨fun i => ⟨(R i).val, h (R i).property⟩, by
    intro i j he
    apply R.injective
    apply Subtype.ext
    exact congrArg (fun t : r => t.val) he⟩
  have he : (∑ i, relatorTerm r (S i) (coefficientMap h (z i))) = 0 := by
    change (∑ i, relatorTerm r ⟨(R i).val, h (R i).property⟩ (coefficientMap h (z i))) = 0
    simpa only [map_sum, ambientTerm, map_zero] using congrArg (relationInclusion h) hrel
  exact ⟨he, ambientIndependent hr.1 S (fun i => coefficientMap h (z i)) he⟩
