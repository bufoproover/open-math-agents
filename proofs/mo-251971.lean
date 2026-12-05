import OMAStatements.S_mo_251971

open MvPolynomial
open scoped BigOperators

namespace OMA

def frobTable : Fin 4 → Fin 4 → Fin 4 :=
  ![![1, 0, 2, 3], ![0, 1, 3, 2], ![3, 2, 0, 1], ![2, 3, 1, 0]]

lemma frobRow (i : Fin 4) : Function.Bijective (frobTable i) := by
  apply Finite.injective_iff_bijective.mp
  have h : ∀ i j k : Fin 4, frobTable i j = frobTable i k → j = k := by decide
  exact h i

lemma frobCol (j : Fin 4) : Function.Bijective (fun i => frobTable i j) := by
  apply Finite.injective_iff_bijective.mp
  have h : ∀ j i k : Fin 4, frobTable i j = frobTable k j → i = k := by decide
  exact h j

lemma frobNoIdentity (i : Fin 4) : ¬ ∀ j, frobTable i j = j := by
  revert i
  decide

abbrev FrobPoly := MvPolynomial (Fin 4) ℂ

noncomputable def frobP : Fin 4 → FrobPoly :=
  ![-(X 0 + X 1 + X 2 + X 3), X 0 + X 1 - X 2 - X 3,
     X 0 - X 1 + X 2 - X 3, X 0 - X 1 - X 2 + X 3]

noncomputable def frobPoint : Fin 4 → Fin 4 → ℂ :=
  ![![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]

@[local simp] lemma frobVec2 {α : Type} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
@[local simp] lemma frobVec3 {α : Type} (a b c d : α) : ![a, b, c, d] 3 = d := rfl

set_option maxHeartbeats 2000000 in
lemma frobDetAux {R : Type} [CommRing R] (a b c d : R) :
    (Matrix.of fun i j => ![a, b, c, d] (frobTable i j)).det =
      -(a + b + c + d) * (a + b - c - d) * (a - b + c - d) * (a - b - c + d) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  change (-1)^0 * b * (!![b, d, c; c, a, b; d, b, a] : Matrix (Fin 3) (Fin 3) R).det +
    (-1)^1 * a * (!![a, d, c; d, a, b; c, b, a] : Matrix (Fin 3) (Fin 3) R).det +
    (-1)^2 * c * (!![a, b, c; d, c, b; c, d, a] : Matrix (Fin 3) (Fin 3) R).det +
    (-1)^3 * d * (!![a, b, d; d, c, a; c, d, b] : Matrix (Fin 3) (Fin 3) R).det = _
  simp [Matrix.det_fin_three]
  ring

lemma frobDet : Matrix.det (Matrix.of fun i j => (X (frobTable i j) : FrobPoly)) =
    ∏ k, frobP k := by
  have he : (fun k : Fin 4 => (X k : FrobPoly)) = ![X 0, X 1, X 2, X 3] := by
    funext k
    fin_cases k <;> rfl
  simp only [Fin.prod_univ_four]
  change (Matrix.of (fun i j => (fun k : Fin 4 => (X k : FrobPoly)) (frobTable i j))).det = _
  rw [he]
  exact frobDetAux _ _ _ _

lemma frobEval (i j : Fin 4) :
    eval (frobPoint i) (frobP j) = if i = j then (if i = 0 then -4 else 4) else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [frobPoint, frobP]

lemma frobEvalZero (k : Fin 4) : eval (fun _ => 0) (frobP k) = 0 := by
  fin_cases k <;> simp [frobP]

lemma frobEvalNeZero (k : Fin 4) : eval (frobPoint k) (frobP k) ≠ 0 := by
  rw [frobEval, if_pos rfl]
  split <;> norm_num

lemma frobDegreeAdd {p q : FrobPoly} (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) :
    (p + q).totalDegree ≤ 1 :=
  (totalDegree_add p q).trans (max_le hp hq)

lemma frobDegreeNeg {p : FrobPoly} (hp : p.totalDegree ≤ 1) : (-p).totalDegree ≤ 1 := by
  simpa using hp

lemma frobDegreeSub {p q : FrobPoly} (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) :
    (p - q).totalDegree ≤ 1 := by
  rw [sub_eq_add_neg]
  exact frobDegreeAdd hp (frobDegreeNeg hq)

lemma frobDegreeX (i : Fin 4) : (X i : FrobPoly).totalDegree ≤ 1 := by simp

set_option maxHeartbeats 2000000 in
lemma frobDegree (k : Fin 4) : (frobP k).totalDegree = 1 := by
  apply le_antisymm
  · have h0 := frobDegreeX 0
    have h1 := frobDegreeX 1
    have h2 := frobDegreeX 2
    have h3 := frobDegreeX 3
    fin_cases k
    · exact frobDegreeNeg (frobDegreeAdd (frobDegreeAdd (frobDegreeAdd h0 h1) h2) h3)
    · exact frobDegreeSub (frobDegreeSub (frobDegreeAdd h0 h1) h2) h3
    · exact frobDegreeSub (frobDegreeAdd (frobDegreeSub h0 h1) h2) h3
    · exact frobDegreeAdd (frobDegreeSub (frobDegreeSub h0 h1) h2) h3
  · by_contra! h
    have h0 : (frobP k).totalDegree = 0 := by omega
    have hc := totalDegree_eq_zero_iff_eq_C.mp h0
    have he := frobEvalZero k
    nth_rw 1 [hc] at he
    rw [eval_C] at he
    apply frobEvalNeZero k
    nth_rw 1 [hc]
    rw [eval_C, he]

lemma frobIrred (k : Fin 4) : Irreducible (frobP k) := by
  apply irreducible_of_totalDegree_eq_one (frobDegree k)
  intro c hc
  apply isUnit_iff_ne_zero.mpr
  intro hz
  subst c
  have hp : frobP k = 0 := by
    ext d
    simpa using (zero_dvd_iff.mp (hc d))
  apply frobEvalNeZero k
  rw [hp, map_zero]

lemma frobDistinct : Pairwise (fun k l => ¬ Associated (frobP k) (frobP l)) := by
  intro k l hkl h
  obtain ⟨u, hu⟩ := h.symm
  have hv := congrArg (eval (frobPoint k)) hu
  rw [map_mul, frobEval k l, if_neg hkl, zero_mul] at hv
  exact frobEvalNeZero k hv.symm

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251971.main) := by
  intro h
  have hp : OMA.S_mo_251971.FrobeniusPattern (OMA.S_mo_251971.tableDet frobTable) := by
    refine ⟨4, frobP, frobIrred, frobDistinct, ?_⟩
    change Matrix.det (Matrix.of fun i j => (X (frobTable i j) : FrobPoly)) = _
    simpa only [frobDegree, pow_one] using frobDet
  obtain ⟨σ, G, hG⟩ := h 4 frobTable ⟨frobRow, frobCol⟩ hp
  apply frobNoIdentity (σ G.one)
  intro j
  exact (hG G.one j).trans (G.one_mul j)
