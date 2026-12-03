import OMAStatements.S_mo_310129

open scoped BigOperators
open OMA.S_mo_310129

namespace OMA

lemma rankPermanentRows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    A.permanent = ∑ σ : Equiv.Perm (Fin n), ∏ j, A j (σ j) := by
  simpa only [Matrix.permanent_transpose] using
    (show A.transpose.permanent = ∑ σ : Equiv.Perm (Fin n), ∏ j, A j (σ j) from rfl)

lemma rankCount {n : ℕ} (allowed : Fin n → Finset (Fin n))
    (s : Finset (Equiv.Perm (Fin n))) :
    (∑ σ ∈ s, ∏ j, allowedMatrix allowed j (σ j)) =
      ((s ∩ feasible allowed).card : ℚ) := by
  classical
  have h (σ : Equiv.Perm (Fin n)) :
      (∏ j, allowedMatrix allowed j (σ j)) = if σ ∈ feasible allowed then 1 else 0 := by
    by_cases hs : ∀ j, σ j ∈ allowed j
    · simp [feasible, allowedMatrix, hs]
    · obtain ⟨j, hj⟩ := not_forall.mp hs
      rw [Finset.prod_eq_zero (Finset.mem_univ j)
        (show allowedMatrix allowed j (σ j) = 0 by simp [allowedMatrix, hj])]
      simp [feasible, hs]
  have he : s.filter (fun σ => σ ∈ feasible allowed) = s ∩ feasible allowed := by
    ext σ
    simp
  simp_rw [h]
  rw [← Finset.sum_filter]
  simp [he]

def rankExtend {n : ℕ} (i r : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' i).trans (τ.optionCongr.trans (finSuccEquiv' r).symm)

@[simp] lemma rankExtend_at {n : ℕ} (i r : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    rankExtend i r τ i = r := by simp [rankExtend, Equiv.optionCongr]

@[simp] lemma rankExtend_above {n : ℕ} (i r : Fin (n + 1)) (τ : Equiv.Perm (Fin n))
    (j : Fin n) : rankExtend i r τ (i.succAbove j) = r.succAbove (τ j) := by
  simp [rankExtend, Equiv.optionCongr]

lemma rankExtend_surj {n : ℕ} (i r : Fin (n + 1)) (σ : Equiv.Perm (Fin (n + 1)))
    (h : σ i = r) : ∃ τ, rankExtend i r τ = σ := by
  let e := (finSuccEquiv' i).symm.trans (σ.trans (finSuccEquiv' r))
  have hn : e none = none := by simp [e, h]
  refine ⟨e.removeNone, Equiv.ext (fun x => ?_)⟩
  refine Fin.succAboveCases i ?_ (fun j => ?_) x
  · simpa using h.symm
  · have hs : ∃ k, e (some j) = some k := by
      cases hk : e (some j) with
      | none => exact (Option.some_ne_none _ (e.injective (hk.trans hn.symm))).elim
      | some k => exact ⟨k, rfl⟩
    have hh := congrArg (finSuccEquiv' r).symm (e.removeNone_some hs)
    simpa [e] using hh

lemma rankCofactor {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (i r : Fin (n + 1)) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ i = r),
      ∏ j, A j (σ j)) = A i r * (A.submatrix i.succAbove r.succAbove).permanent := by
  classical
  rw [rankPermanentRows, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun τ _ => rankExtend i r τ) ?_ ?_ ?_ ?_
  · simp
  · intro τ _ υ _ he
    apply Equiv.ext
    intro j
    apply Fin.succAbove_right_injective (p := r)
    simpa only [rankExtend_above] using
      congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ (i.succAbove j)) he
  · intro σ hσ
    obtain ⟨τ, hτ⟩ := rankExtend_surj i r σ (Finset.mem_filter.mp hσ).2
    exact ⟨τ, Finset.mem_univ _, hτ⟩
  · intro τ _
    rw [Fin.prod_univ_succAbove (fun j => A j (rankExtend i r τ j)) i]
    simp [Matrix.submatrix]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_310129.main := by
  classical
  intro n allowed _ i r
  dsimp only
  have hfilter : Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ i = r) ∩
      feasible allowed = (feasible allowed).filter (fun σ => σ i = r) := by
    ext σ
    simp [and_comm]
  rw [rankProbability, rankPermanentRows (allowedMatrix allowed), OMA.rankCount,
    ← OMA.rankCofactor, OMA.rankCount, hfilter, Finset.univ_inter]
