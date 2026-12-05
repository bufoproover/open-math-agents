import Mathlib

/-!
# Rational sections of tropical conics

Source: https://mathoverflow.net/questions/390331
Credit: @bufoproover

Consider the Fermat conics ax² + by² = 1, with a, b, x, and y nonzero
complex numbers, and let π be the projection onto (a,b). The generic
conic has index 2, so π has no rational section. Does Trop(π) admit a
tropical rational section over ℝ² minus some proper tropical subvariety W?
The source proposes neither answer, so the statement below asserts existence.

We use the minimum convention and give the nonzero complex constants
valuation zero. The coordinates of the tropicalized total space are
((A,B),(X,Y)), in that order. A tuple belongs to the total space if the
minimum of A + 2X, B + 2Y, and 0 is attained at least twice. The
projection keeps (A,B).

For W we use the algebraic convention for tropical subvarieties of the
real tropical torus: W is cut out by the tropicalizations of all nonzero
polynomials of an ideal over the complex Hahn series with real exponents.
The variables are indexed by 0 and 1, corresponding to A and B. Only
monomials with nonzero coefficient are included. The weight of a monomial
is the least Hahn exponent of its coefficient plus the dot product of
its exponent vector with (A,B). A polynomial cuts out the points where
this weight has at least two distinct minimizers. Ordinary polynomials
suffice because Laurent monomials can be cleared on the torus. Proper
means W is not all of ℝ².

A section must project to the original point at every point of the
complement of W. For tropical rationality we use the local
tropical-quotient convention: each of its X and Y coordinates is locally
on that complement the ordinary difference of two finite nonempty
minima of affine functions with integer slopes and real constants.
-/

namespace OMA.S_mo_390331

def InTropicalConic (p q : ℝ × ℝ) : Prop :=
  let u := p.1 + 2 * q.1
  let v := p.2 + 2 * q.2
  (u = v ∧ u ≤ 0) ∨ (u = 0 ∧ 0 ≤ v) ∨ (v = 0 ∧ 0 ≤ u)

abbrev TropicalConic :=
  {z : (ℝ × ℝ) × (ℝ × ℝ) // InTropicalConic z.1 z.2}

def tropProjection (z : TropicalConic) : ℝ × ℝ :=
  z.val.1

abbrev PlanePolynomial := MvPolynomial (Fin 2) (HahnSeries ℝ ℂ)

noncomputable def termWeight (f : PlanePolynomial) (m : Fin 2 →₀ ℕ)
    (p : ℝ × ℝ) : ℝ :=
  HahnSeries.order (MvPolynomial.coeff m f) + (m 0 : ℝ) * p.1 + (m 1 : ℝ) * p.2

def VanishesTropically (f : PlanePolynomial) (p : ℝ × ℝ) : Prop :=
  ∃ i ∈ f.support, ∃ j ∈ f.support,
    i ≠ j ∧ termWeight f i p = termWeight f j p ∧
      ∀ k ∈ f.support, termWeight f i p ≤ termWeight f k p

def IsTropicalSubvariety (W : Set (ℝ × ℝ)) : Prop :=
  ∃ I : Ideal PlanePolynomial,
    W = {p : ℝ × ℝ | ∀ f ∈ I, f ≠ 0 → VanishesTropically f p}

def IsTropicalLaurentPolynomial (f : (ℝ × ℝ) → ℝ) : Prop :=
  ∃ (S : Finset (ℤ × ℤ)) (hS : S.Nonempty) (c : (ℤ × ℤ) → ℝ),
    ∀ p : ℝ × ℝ,
      f p = S.inf' hS (fun m => c m + (m.1 : ℝ) * p.1 + (m.2 : ℝ) * p.2)

def IsTropicalRationalOn (D : Set (ℝ × ℝ)) (f : D → ℝ) : Prop :=
  ∀ p : D, ∃ (U : Set D) (g h : (ℝ × ℝ) → ℝ),
    IsOpen U ∧ p ∈ U ∧
      IsTropicalLaurentPolynomial g ∧ IsTropicalLaurentPolynomial h ∧
      ∀ q ∈ U, f q = g q.val - h q.val

theorem main :
    ∃ W : Set (ℝ × ℝ), IsTropicalSubvariety W ∧ W ≠ Set.univ ∧
      ∃ s : (Wᶜ : Set (ℝ × ℝ)) → TropicalConic,
        (∀ p, tropProjection (s p) = p.val) ∧
        IsTropicalRationalOn Wᶜ (fun p => (s p).val.2.1) ∧
        IsTropicalRationalOn Wᶜ (fun p => (s p).val.2.2) := by
  sorry

end OMA.S_mo_390331
