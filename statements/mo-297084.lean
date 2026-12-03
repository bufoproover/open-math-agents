import Mathlib

/-!
# Maximum number of integer points in a polytope

Source: https://mathoverflow.net/questions/297084
Credit: @bufoproover

What is the largest number of integer points in an \(n\)-dimensional closed,
bounded convex polytope given by \(Ax\le b\), with \(m\) inequalities and
\(O(d)\) bits per entry of the integer matrix \(A\) and the integer vector \(b\)?
Can the number of lattice points be \(2^{2^{\omega(d)}}\)?

Rows and coordinates are indexed from zero by `Fin m` and `Fin n`.
The inequalities are componentwise and non-strict, and all \(m\) rows count,
including redundant rows. Dimension \(n\) means nonempty interior in the
ambient real coordinate space. Every integer vector whose real cast is
feasible counts once, including vectors on the boundary.

For the exact maximum, the bit budget is specified by a natural number \(B\):
every entry of \(A\) and \(b\) has absolute value at most \(B\). The value must
be attained and bound every admissible count; bottom means there is no
admissible system. The finite expression below uses
\(D=n!\max(1,B)^n\) and \(R=D+1\). For each coefficient system it tests the
feasible points of the grid of mesh \(1/D!\) in the box \([-R,R]^n\):
there must be a feasible grid point, none may lie on the box boundary, and
each nonzero row must be strict at some feasible grid point. For systems
passing the test it counts feasible integer vectors in the same box.

For the growth question, \(d\) tends to infinity through the natural numbers,
and \(n\) and \(m\) may both depend on \(d\), without a prescribed growth bound.
The uniform \(O(d)\) bit budget means a magnitude bound \(2^{Cd}\) for some
constant natural number \(C\) and all sufficiently large \(d\). The requested
count is exactly \(2^{2^{g(d)}}\) for all sufficiently large \(d\), with real
\(g\) satisfying \(g(d)/d\to+\infty\).
-/

namespace OMA.S_mo_297084

def feasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin m, (A.map (fun a : ℤ => (a : ℝ))).mulVec x i ≤ (b i : ℝ)}

def IsAdmissible {n : ℕ} (M : Set (Fin n → ℝ)) : Prop :=
  IsClosed M ∧ Bornology.IsBounded M ∧ Convex ℝ M ∧ (interior M).Nonempty

def CoefficientsBounded {m n : ℕ} (B : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : Prop :=
  (∀ i j, (A i j).natAbs ≤ B) ∧ (∀ i, (b i).natAbs ≤ B)

noncomputable def latticeCount {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) : ℕ :=
  ({z : Fin n → ℤ | (fun j => (z j : ℝ)) ∈ feasible A b}).ncard

def attainableCounts (n m B : ℕ) : Set ℕ :=
  {k | ∃ (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
    CoefficientsBounded B A b ∧ IsAdmissible (feasible A b) ∧ latticeCount A b = k}

noncomputable def integerBox (n R : ℕ) : Finset (Fin n → ℤ) :=
  Finset.Icc (fun _ => -(R : ℤ)) (fun _ => (R : ℤ))

noncomputable def gridScore {m n : ℕ} (B : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : WithBot ℕ := by
  classical
  let D := n.factorial * (max 1 B) ^ n
  let R := D + 1
  let L := D.factorial
  let grid := (integerBox n (R * L)).filter
    (fun z => ∀ i : Fin m, A.mulVec z i ≤ (L : ℤ) * b i)
  exact
    if grid.Nonempty ∧
        (∀ z ∈ grid, ∀ j : Fin n, (z j).natAbs < R * L) ∧
        (∀ i : Fin m, (∃ j : Fin n, A i j ≠ 0) →
          ∃ z ∈ grid, A.mulVec z i < (L : ℤ) * b i) then
      (↑((integerBox n R).filter (fun z => ∀ i : Fin m, A.mulVec z i ≤ b i)).card :
        WithBot ℕ)
    else ⊥

noncomputable def exactMaximum (n m B : ℕ) : WithBot ℕ :=
  let matrices := Finset.Icc
    (fun (_ : Fin m) (_ : Fin n) => -(B : ℤ))
    (fun (_ : Fin m) (_ : Fin n) => (B : ℤ))
  (matrices.product (integerBox m B)).sup
    (fun p => gridScore B (Matrix.of p.1) p.2)

theorem main :
    (∀ n m B : ℕ,
      (exactMaximum n m B = ⊥ ↔ attainableCounts n m B = ∅) ∧
      (∀ k : ℕ, exactMaximum n m B = (k : WithBot ℕ) ↔
        IsGreatest (attainableCounts n m B) k)) ∧
    (∃ (n m : ℕ → ℕ)
        (A : (d : ℕ) → Matrix (Fin (m d)) (Fin (n d)) ℤ)
        (b : (d : ℕ) → Fin (m d) → ℤ)
        (C : ℕ) (g : ℕ → ℝ),
      (∀ c : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → c * (d : ℝ) ≤ g d) ∧
      (∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
        IsAdmissible (feasible (A d) (b d)) ∧
        CoefficientsBounded (2 ^ (C * d)) (A d) (b d) ∧
        (latticeCount (A d) (b d) : ℝ) = Real.rpow 2 (Real.rpow 2 (g d)))) := by
  sorry

end OMA.S_mo_297084
