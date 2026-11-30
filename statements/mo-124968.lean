import Mathlib

/-!
# Put positive polynomial in finite intersection of half-spaces

Source: https://mathoverflow.net/questions/124968
Credit: @bufoproover

For natural numbers `n` and `d`, let `V` be the rational vector space of
polynomials in `n` variables of total degree at most `d`, including the zero
polynomial. The variables are indexed by `Fin n`, starting at zero.

For a subset `Φ` of the rational linear dual of `V`, let `N_Φ` consist of the
polynomials `q` in `V` satisfying `0 ≤ φ q` for every `φ ∈ Φ`. This intersection
of closed homogeneous half-spaces is called a nef, of finite type when `Φ` is
finite and of infinite type when `Φ` is infinite.

Let `W` consist of the polynomials in `V` whose values are nonnegative at every
tuple in `ℕⁿ`. The natural numbers include zero, and tuple coordinates are cast
to `ℚ` for evaluation.

The question is whether each `p ∈ W` belongs to a finite-type nef `W' = N_Φ`
with nonempty interior and `W' ⊆ W`. Interior is taken in `V` itself, with the
topology induced by the monomial coefficients in the product of copies of `ℚ`
with its usual topology. Coefficients above the degree bound are identically
zero and do not affect this topology.
-/

namespace OMA.S_mo_124968

abbrev V (n d : ℕ) : Type :=
  ↥(MvPolynomial.restrictTotalDegree (Fin n) ℚ d)

noncomputable def coefficientTopology (n d : ℕ) : TopologicalSpace (V n d) :=
  TopologicalSpace.induced
    (fun (q : V n d) (m : Finsupp (Fin n) ℕ) => MvPolynomial.coeff m q.1)
    inferInstance

def nef (n d : ℕ) (Φ : Set (Module.Dual ℚ (V n d))) : Set (V n d) :=
  {q | ∀ φ ∈ Φ, 0 ≤ φ q}

def W (n d : ℕ) : Set (V n d) :=
  {q | ∀ x : Fin n → ℕ, 0 ≤ MvPolynomial.eval (fun i => (x i : ℚ)) q.1}

def Claim : Prop :=
    ∀ (n d : ℕ) (p : V n d), p ∈ W n d →
      ∃ Φ : Set (Module.Dual ℚ (V n d)),
        Φ.Finite ∧
        (@interior (V n d) (coefficientTopology n d) (nef n d Φ)).Nonempty ∧
        p ∈ nef n d Φ ∧ nef n d Φ ⊆ W n d


theorem main : Claim := by
  sorry

end OMA.S_mo_124968
