import Mathlib

/-!
# Lower bounds for the singular values of submatrices of othogonal matrices

Source: https://mathoverflow.net/questions/264074
Credit: @bufoproover

Let A be a real m × n matrix with m ≥ n, and let A = U Σ Vᵀ be a full
singular value decomposition. Thus U and V are orthogonal, and the diagonal
entries of the rectangular matrix Σ are nonnegative and in nonincreasing order.
Write A = (A₁ | A₂), where A₁ consists of the first k columns, with
1 ≤ k ≤ n. The columns of A₁ are linearly independent, and each column of A₂
belongs to their span, so A has rank k.

For each 1 ≤ i ≤ k, let Πᵢ,ₖ be the permutation matrix that exchanges columns
i and k of the identity. The choice i = k gives the identity. Split Πᵢ,ₖ and V
after the first k − 1 columns, and denote their trailing blocks by Π₂ and V₂.
For each allowed swap, form V'ᵢ,ₖ = Π₂ᵀ V₂, a square matrix of order n − k + 1.
Its smallest singular value is the infimum of ‖V'ᵢ,ₖ x‖₂ over Euclidean unit
vectors x. Choose an i that maximizes this value; any maximizer is allowed.

Can this maximum be bounded below? In the uniform sense suggested by the
comparison with Hong and Pan, the bound must be strictly positive, depend only
on m, n, and k, and hold for every admissible A and every ordered SVD. The
statement is that no such bound exists in general. The source motivates the
question by the trailing block of R in a QR factorization of the permuted A.

Lean uses zero-based Fin indices: the source index k is represented by k − 1,
and the trailing column range starts at that index.
-/

namespace OMA.S_mo_264074

def IsOrderedSVD {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) : Prop :=
  let D : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun r j => if r.val = j.val then s j else 0
  U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
    V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
    (∀ j, 0 ≤ s j) ∧ Antitone s ∧ A = U * D * V.transpose

def HasLeadingColumnBasis {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hkn : k ≤ n) : Prop :=
  let leading : Fin k → (Fin m → ℝ) :=
    fun j r => A r (Fin.castLE hkn j)
  LinearIndependent ℝ leading ∧
    ∀ j : Fin n, k ≤ j.val →
      (fun r : Fin m => A r j) ∈ Submodule.span ℝ (Set.range leading)

def swapBlock {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (V : Matrix (Fin n) (Fin n) ℝ) (i : Fin k) :
    Matrix (Fin (n - k + 1)) (Fin (n - k + 1)) ℝ :=
  let last : Fin n := ⟨k - 1, by omega⟩
  let trailing : Fin (n - k + 1) → Fin n := fun j =>
    ⟨k - 1 + j.val, by
      have hj : j.val < n - k + 1 := j.isLt
      omega⟩
  let P := Matrix.swap ℝ (Fin.castLE hkn i) last
  let P₂ := P.submatrix id trailing
  let V₂ := V.submatrix id trailing
  P₂.transpose * V₂

noncomputable def smallestSingularValue {d : ℕ}
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : ℝ :=
  sInf ((fun x : EuclideanSpace ℝ (Fin (d + 1)) =>
    ‖Matrix.toEuclideanLin M x‖) '' Metric.sphere 0 1)

theorem main :
    ¬ (∀ (m n k : ℕ) (_hmn : n ≤ m) (hk : 0 < k) (hkn : k ≤ n),
      ∃ b : ℝ, 0 < b ∧
        ∀ (A : Matrix (Fin m) (Fin n) ℝ)
          (U : Matrix (Fin m) (Fin m) ℝ)
          (V : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ),
          IsOrderedSVD A U V s →
          HasLeadingColumnBasis A hkn →
          let f : Fin k → ℝ := fun i => smallestSingularValue (swapBlock hk hkn V i)
          ∃ i : Fin k, (∀ j : Fin k, f j ≤ f i) ∧ b ≤ f i) := by
  sorry

end OMA.S_mo_264074
