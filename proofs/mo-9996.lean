import OMAStatements.S_mo_9996

namespace OMA.S_mo_9996

def basisVec {S : Type} [DecidableEq S] (x t : S) : ZMod 3 :=
  if t = x then 1 else 0

lemma basisVec_injective {S : Type} [DecidableEq S] :
    Function.Injective (basisVec : S → S → ZMod 3) := by
  intro a b hab
  by_contra hn
  have hh : (1 : ZMod 3) = 0 := by
    simpa [basisVec, hn] using congrFun hab a
  exact one_ne_zero hh

lemma basisVec_sum {S : Type} [DecidableEq S] {f : S → S → S}
    (hf : ∀ x y, f x y = f y x) (x y a b : S)
    (he : basisVec x + basisVec y = basisVec a + basisVec b) : f x y = f a b := by
  have hx : x = a ∨ x = b := by
    by_contra hn
    have ha : x ≠ a := fun h => hn (Or.inl h)
    have hb : x ≠ b := fun h => hn (Or.inr h)
    have hh : basisVec x x + basisVec y x = basisVec a x + basisVec b x :=
      congrFun he x
    by_cases hxy : x = y
    · subst y
      have hz : (1 : ZMod 3) + 1 ≠ 0 := by decide
      exact hz (by simpa [basisVec, ha, hb] using hh)
    · simp [basisVec, hxy, ha, hb] at hh
  rcases hx with rfl | rfl
  · have hy : y = b := basisVec_injective (add_left_cancel he)
    rw [hy]
  · rw [add_comm (basisVec a) (basisVec x)] at he
    have hy : y = a := basisVec_injective (add_left_cancel he)
    rw [hy]
    exact hf x a

end OMA.S_mo_9996

open OMA.S_mo_9996

theorem OMA.solution : type_of% @OMA.S_mo_9996.main := by
  intro S FS DS NS f
  constructor
  · rintro ⟨G, A, _, g, h, hh⟩ x y
    letI : AddCommGroup G := A
    rw [hh x y, hh y x, add_comm (g x) (g y)]
  · intro hf
    classical
    obtain ⟨s⟩ := NS
    refine ⟨S → ZMod 3, inferInstance, inferInstance, basisVec,
      fun t => if ht : ∃ p : S × S, basisVec p.1 + basisVec p.2 = t then
        f (Classical.choose ht).1 (Classical.choose ht).2 else s, ?_⟩
    intro x y
    have ht : ∃ p : S × S, basisVec p.1 + basisVec p.2 = basisVec x + basisVec y :=
      ⟨(x, y), rfl⟩
    simp only [dif_pos ht]
    exact basisVec_sum hf x y _ _ (Classical.choose_spec ht).symm
