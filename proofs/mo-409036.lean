import OMAStatements.S_mo_409036

open scoped BigOperators
open OMA.S_mo_409036

namespace OMA

abbrev mo409036K (G : Type) (k : ℕ) := {s : Finset G // s.card = k}

lemma mo409036_monomial {G : Type} [AddCommGroup G] (s : Finset G) :
    (∏ x ∈ s, Polynomial.monomial 1 (AddMonoidAlgebra.single x (1 : ℕ))) =
      Polynomial.monomial s.card (AddMonoidAlgebra.single (∑ x ∈ s, x) (1 : ℕ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Finset.sum_empty]
    rfl
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, ih, Polynomial.monomial_mul_monomial,
      AddMonoidAlgebra.single_mul_single, Finset.sum_insert hx, Finset.card_insert_of_notMem hx,
      one_mul, Nat.add_comm 1]

lemma mo409036_coeff (G : Type) [AddCommGroup G] [Fintype G] (k : ℕ) :
    (generating (G := G)).coeff k =
      ∑ s : mo409036K G k, AddMonoidAlgebra.single (∑ x ∈ s.val, x) (1 : ℕ) := by
  classical
  let w (s : Finset G) := AddMonoidAlgebra.single (∑ x ∈ s, x) (1 : ℕ)
  calc
    _ = ∑ s ∈ (Finset.univ : Finset G).powerset, (Polynomial.monomial s.card (w s)).coeff k := by
      unfold generating
      rw [Finset.prod_one_add (f := fun x : G => Polynomial.monomial 1 (AddMonoidAlgebra.single x (1 : ℕ)))]
      simp only [mo409036_monomial, Polynomial.finsetSum_coeff, w]
    _ = ∑ s ∈ (Finset.univ : Finset G).powersetCard k, w s := by
      rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s.card = k <;> simp [Polynomial.coeff_monomial, h]
    _ = _ := by
      apply Finset.sum_subtype
      simp

lemma mo409036_finite (G : Type) [AddCommGroup G] [Fintype G] (k : ℕ) :
    Nat.card (Triples G k) = (((generating (G := G)).coeff k) ^ 3).coeff 0 := by
  classical
  let P := mo409036K G k × mo409036K G k × mo409036K G k
  let pack (p : P) : Finset G × Finset G × Finset G := (p.1.val, p.2.1.val, p.2.2.val)
  let e : Triples G k ≃ {p : P // total (pack p) = 0} :=
    { toFun := fun p => ⟨(⟨p.val.1, p.property.1⟩, ⟨p.val.2.1, p.property.2.1⟩,
        ⟨p.val.2.2, p.property.2.2.1⟩), p.property.2.2.2⟩
      invFun := fun p => ⟨pack p.val, p.val.1.property, p.val.2.1.property,
        p.val.2.2.property, p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let w (s : mo409036K G k) := AddMonoidAlgebra.single (∑ x ∈ s.val, x) (1 : ℕ)
  have hc : (∑ p : P, AddMonoidAlgebra.single (total (pack p)) (1 : ℕ)) =
      ((generating (G := G)).coeff k) ^ 3 := by
    calc
      _ = ∑ p : P, w p.1 * w p.2.1 * w p.2.2 := by
        simp only [w, AddMonoidAlgebra.single_mul_single, mul_one, pack, total]
      _ = _ := by
        rw [mo409036_coeff, show (3 : ℕ) = 2 + 1 by rfl, pow_succ, pow_two]
        change (∑ p : P, w p.1 * w p.2.1 * w p.2.2) = (∑ s, w s) * (∑ s, w s) * (∑ s, w s)
        simp only [P, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  calc
    _ = ∑ p : P, if total (pack p) = 0 then (1 : ℕ) else 0 := by
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole,
        Nat.cast_id]
    _ = (∑ p : P, AddMonoidAlgebra.single (total (pack p)) (1 : ℕ)).coeff 0 := by
      simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    _ = _ := by rw [hc]

lemma mo409036_infinite (G : Type) [AddCommGroup G] [Infinite G] (k : ℕ) :
    Cardinal.mk (Triples G k) = (if k = 0 then 1 else Cardinal.mk G) := by
  classical
  cases k with
  | zero =>
    let t : Triples G 0 := ⟨(∅, ∅, ∅), by simp [total]⟩
    let : Unique (Triples G 0) := ⟨⟨t⟩, fun x => by
      rcases x with ⟨⟨a,b,c⟩, ha,hb,hc,_⟩
      change a.card = 0 at ha
      change b.card = 0 at hb
      change c.card = 0 at hc
      exact Subtype.ext (by simp [t, Finset.card_eq_zero.mp ha, Finset.card_eq_zero.mp hb,
        Finset.card_eq_zero.mp hc])⟩
    simp
  | succ k =>
    simp only [Nat.succ_ne_zero, if_false]
    have hG := Cardinal.aleph0_le_mk G
    apply le_antisymm
    · calc
        _ ≤ Cardinal.mk (Finset G × Finset G × Finset G) := Cardinal.mk_subtype_le _
        _ = _ := by simp only [Cardinal.mk_prod, Cardinal.mk_finset_of_infinite,
          Cardinal.lift_id, Cardinal.mul_eq_self hG]
    have hk : (k : Cardinal) < Cardinal.aleph0 := Cardinal.natCast_lt_aleph0
    have hk' : ((k+1 : ℕ) : Cardinal) < Cardinal.aleph0 := Cardinal.natCast_lt_aleph0
    obtain ⟨s, hs⟩ := Cardinal.exists_finset_eq_card (hk.le.trans hG)
    obtain ⟨c, hc⟩ := Cardinal.exists_finset_eq_card (hk'.le.trans hG)
    let a : G := -(s.sum id + s.sum id + c.sum id)
    let bad := s ∪ s.image (fun x => a - x)
    let D := (↑bad : Set G)ᶜ
    have hD : Cardinal.mk D = Cardinal.mk G := Cardinal.mk_compl_finset_of_infinite bad
    rw [← hD]
    let f (x : D) : Triples G (k+1) := by
      have hx : x.val ∉ bad := x.property
      have hx₁ : x.val ∉ s := fun h => hx (Finset.mem_union_left _ h)
      have hx₂ : a - x.val ∉ s := by
        intro h
        apply hx
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨_, h, by abel⟩
      refine ⟨(insert x.val s, insert (a - x.val) s, c), ?_⟩
      change (insert x.val s).card = k+1 ∧ (insert (a-x.val) s).card = k+1 ∧
        c.card = k+1 ∧ (insert x.val s).sum id + (insert (a-x.val) s).sum id + c.sum id = 0
      refine ⟨by simp [Finset.card_insert_of_notMem hx₁, ← hs],
        by simp [Finset.card_insert_of_notMem hx₂, ← hs], hc.symm, ?_⟩
      rw [Finset.sum_insert hx₁, Finset.sum_insert hx₂]
      change x.val + s.sum id + (a - x.val + s.sum id) + c.sum id = 0
      dsimp only [a]
      abel
    refine Cardinal.mk_le_of_injective (f := f) ?_
    intro x y h
    have he : insert x.val s = insert y.val s := congrArg (fun z => z.val.1) h
    apply Subtype.ext
    have hm : x.val ∈ insert y.val s := he ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp hm).resolve_right (fun h => x.property (Finset.mem_union_left _ h))

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_409036.main := by
  exact ⟨OMA.mo409036_finite, OMA.mo409036_infinite⟩
