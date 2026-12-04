import Mathlib

/-!
# Bounding the number of identical rows in a Boolean matrix using summary statistics

Source: https://mathoverflow.net/questions/264734
Credit: @bufoproover

Given an n × d Boolean matrix X, bound the number of rows whose entries are all
zero or all one. Thus Γ(X) consists of the row indices i for which X i j = X i k
for every pair of column indices j, k. Rows are counted by index, not by distinct
row pattern.

The available summaries are the number s j of ones in each column j and the
distance matrix D, where D j k is the number of rows in which columns j and k
differ. Find bounds Rmin and Rmax determined only by the dimensions and these
summaries, such that |Γ(X)| lies in the closed interval [Rmin, Rmax] and this
interval is a proper subset of [0, n].

The dimensions n and d are positive. The source's one-based indices are
represented by Fin n and Fin d, and false and true represent zero and one.
The intervals are intervals of natural numbers. The endpoints are computed
by taking the minimum and maximum constant-row counts over nonnegative integer
multiplicities of Boolean row patterns that sum to n and reproduce both
summaries.
-/

namespace OMA.S_mo_264734

open scoped BigOperators

def columnSums {n d : ℕ} (X : Matrix (Fin n) (Fin d) Bool) (j : Fin d) : ℕ :=
  ∑ i : Fin n, if X i j = true then 1 else 0

def columnDistances {n d : ℕ} (X : Matrix (Fin n) (Fin d) Bool) :
    Matrix (Fin d) (Fin d) ℕ :=
  Matrix.of fun j k =>
    hammingDist (fun i : Fin n => X i j) (fun i : Fin n => X i k)

noncomputable def constantRowCount {n d : ℕ} (X : Matrix (Fin n) (Fin d) Bool) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin n => ∀ j k : Fin d, X i j = X i k)).card

noncomputable def candidateCounts (n : ℕ) {d : ℕ} (s : Fin d → ℕ)
    (D : Matrix (Fin d) (Fin d) ℕ) : Finset ℕ := by
  classical
  let feasible := (Finset.univ : Finset ((Fin d → Bool) → Fin (n + 1))).filter
    (fun w =>
      (∑ r : (Fin d → Bool), (w r).val) = n ∧
      (∀ j : Fin d,
        (∑ r : (Fin d → Bool), if r j = true then (w r).val else 0) = s j) ∧
      (∀ j k : Fin d,
        (∑ r : (Fin d → Bool), if r j ≠ r k then (w r).val else 0) = D j k))
  exact feasible.image (fun w =>
    ∑ r : (Fin d → Bool), if ∀ j k : Fin d, r j = r k then (w r).val else 0)

theorem main :
    ∀ {n d : ℕ}, 0 < n → 0 < d → ∀ (X : Matrix (Fin n) (Fin d) Bool),
      let counts := candidateCounts n (columnSums X) (columnDistances X)
      ∃ h : counts.Nonempty,
        let Rmin := counts.min' h
        let Rmax := counts.max' h
        constantRowCount X ∈ Set.Icc Rmin Rmax ∧
          Set.Icc Rmin Rmax ⊆ Set.Icc 0 n ∧
          Set.Icc Rmin Rmax ≠ Set.Icc 0 n := by
  sorry

end OMA.S_mo_264734
