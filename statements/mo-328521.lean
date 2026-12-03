import Mathlib

/-!
# Sub Banach spaces (Banach algebras) of the disc algebra which are invariant under the differentiation operator

Source: https://mathoverflow.net/questions/328521
Credit: @bufoproover

The disc algebra consists of complex-valued holomorphic functions on the open
unit disc D that extend continuously to its closure K. We represent each
function by its continuous extension to K and use the inherited supremum norm.
Banach subspaces are closed complex linear subspaces, and Banach subalgebras
are closed complex subalgebras, not necessarily containing the unit.
Differentiation invariance means that the complex derivative on D of every
member extends continuously to K as a member of the same space.

The source asks for complete classifications of the invariant Banach
subspaces, of the invariant Banach subspaces on which differentiation is
bounded, and of the invariant Banach subalgebras. Both subspace classifications
give exactly the complex spans of the functions z^j exp(a z), for a in a finite
set of complex numbers and natural-number exponents 0 ≤ j < m(a), with each
m(a) positive. The empty set gives the zero space. Bounded differentiation is
represented by a continuous complex linear endomorphism giving the derivative
on D. The subalgebra classification gives exactly the zero algebra and the
algebra of all constant functions.

The linked existence question, MathOverflow question 328289, asks whether
there is a holomorphic function on D whose derivative of every natural-number
order n, including order zero, extends continuously to K, but which has no
holomorphic extension to any open set containing K. An extension must agree
with the original function throughout D. Values used to represent a function
outside its domain do not enter these conditions.
-/

namespace OMA.S_mo_328521

abbrev openDisc : Set ℂ := Metric.ball (0 : ℂ) 1

abbrev closedDisc : Set ℂ := Metric.closedBall (0 : ℂ) 1

abbrev DiscMap := ContinuousMap (↥closedDisc) ℂ

noncomputable def extendByZero (f : DiscMap) : ℂ → ℂ := by
  classical
  exact fun z => if hz : z ∈ closedDisc then f ⟨z, hz⟩ else 0

def discAlgebra : Set DiscMap :=
  {f | DifferentiableOn ℂ (extendByZero f) openDisc}

def IsBanachInDiscAlgebra (S : Set DiscMap) : Prop :=
  IsClosed S ∧ S ⊆ discAlgebra

def IsDiscDerivative (f g : DiscMap) : Prop :=
  ∀ z : ↥closedDisc, (z : ℂ) ∈ openDisc →
    HasDerivAt (extendByZero f) (g z) (z : ℂ)

def DerivInvariant (S : Set DiscMap) : Prop :=
  ∀ f ∈ S, ∃ g ∈ S, IsDiscDerivative f g

noncomputable def expMonomial (a : ℂ) (j : ℕ) : DiscMap where
  toFun := fun z => (z : ℂ) ^ j * Complex.exp (a * (z : ℂ))
  continuous_toFun := by
    have h : Continuous (fun z : ↥closedDisc => (z : ℂ)) := continuous_subtype_val
    exact (h.pow j).mul (Complex.continuous_exp.comp (continuous_const.mul h))

def IsExponentialSpan (V : Submodule ℂ DiscMap) : Prop :=
  ∃ (s : Finset ℂ) (m : ℂ → ℕ), (∀ a ∈ s, 0 < m a) ∧
    V = Submodule.span ℂ
      {f : DiscMap | ∃ a ∈ s, ∃ j : ℕ, j < m a ∧ f = expMonomial a j}

theorem main :
    (∀ V : Submodule ℂ DiscMap,
      (IsBanachInDiscAlgebra (V : Set DiscMap) ∧ DerivInvariant (V : Set DiscMap)) ↔
        IsExponentialSpan V) ∧
    (∀ V : Submodule ℂ DiscMap,
      (IsBanachInDiscAlgebra (V : Set DiscMap) ∧
        (∃ T : ContinuousLinearMap (RingHom.id ℂ) ↥V ↥V,
          ∀ f : V, IsDiscDerivative (f : DiscMap) (T f : DiscMap))) ↔
        IsExponentialSpan V) ∧
    (∀ A : NonUnitalSubalgebra ℂ DiscMap,
      (IsBanachInDiscAlgebra (A : Set DiscMap) ∧ DerivInvariant (A : Set DiscMap)) ↔
        A = ⊥ ∨ (A : Set DiscMap) =
          Set.range (ContinuousMap.const (↥closedDisc) : ℂ → DiscMap)) ∧
    (∃ f : ℂ → ℂ, DifferentiableOn ℂ f openDisc ∧
      (∀ n : ℕ, ∃ g : DiscMap, ∀ z : ↥closedDisc, (z : ℂ) ∈ openDisc →
        g z = iteratedDeriv n f (z : ℂ)) ∧
      ¬ (∃ (U : Set ℂ) (F : ℂ → ℂ), IsOpen U ∧ closedDisc ⊆ U ∧
        DifferentiableOn ℂ F U ∧ Set.EqOn F f openDisc)) := by
  sorry

end OMA.S_mo_328521
