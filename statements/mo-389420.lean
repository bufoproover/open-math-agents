import Mathlib

/-!
# Reflection positivity on weighted $L^2$-spaces

Source: https://mathoverflow.net/questions/389420
Credit: @bufoproover

Let $d \ge 1$ be an integer. Give $\mathbb R^d$ its Euclidean norm and
Lebesgue measure, and index the coordinates by `Fin d`, with $t$ at index
zero. Let $\mathbb R^d_+$ be the open half-space $t>0$. The reflection
$\theta$ negates $t$ and fixes the other coordinates, and acts on
functions by $(\theta f)(x)=f(\theta x)$.

The resolvent $C=(1-\Delta)^{-1}$ of the Euclidean Laplacian is known
to be reflection positive on unweighted $L^2(\mathbb R^d)$. Fix an
arbitrary $s\in\mathbb R$ and set $\rho(x)=(1+\|x\|)^s$. Is $C$
reflection positive on the weighted space with weight $\rho$? In other
words, is $\langle Cf,\rho\,\theta f\rangle_{L^2}\ge 0$ for every
$f\in C_c^\infty(\mathbb R^d_+)$?

The test functions are complex-valued and are extended by zero to
$\mathbb R^d$, so their topological supports are compact subsets of
the open half-space. The resolvent is represented by convolution with
the Euclidean heat kernel at time $u$, integrated against $e^{-u}\,du$
over $u>0$. The pairing integrates the complex inner product, conjugate
linear in its first argument, against unweighted Lebesgue measure.
Nonnegativity requires zero imaginary part and nonnegative real part.
The statement records the affirmative form of the question.
-/

namespace OMA.S_mo_389420

open MeasureTheory
open scoped ComplexOrder Convolution

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def positiveHalfSpace {d : ℕ} (hd : 0 < d) :
    TopologicalSpace.Opens (Space d) :=
  ⟨{x | (0 : ℝ) < EuclideanSpace.proj (⟨0, hd⟩ : Fin d) x},
    isOpen_lt continuous_const (EuclideanSpace.proj (⟨0, hd⟩ : Fin d)).continuous⟩

noncomputable def timeReflection {d : ℕ} (hd : 0 < d) (x : Space d) : Space d :=
  let i : Fin d := ⟨0, hd⟩
  x - EuclideanSpace.single i (2 * EuclideanSpace.proj i x)

noncomputable def heatKernel (d : ℕ) (u : ℝ) (z : Space d) : ℝ :=
  Real.rpow (4 * Real.pi * u) (-(d : ℝ) / 2) *
    Real.exp (-(‖z‖ ^ (2 : ℕ)) / (4 * u))

noncomputable def resolvent {d : ℕ} (f : Space d → ℂ) (x : Space d) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ),
    Real.exp (-u) • ((heatKernel d u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)

noncomputable def reflectedPairing {d : ℕ} (hd : 0 < d) (s : ℝ)
    (f : Space d → ℂ) : ℂ :=
  ∫ x : Space d,
    inner ℂ (resolvent f x) (Real.rpow (1 + ‖x‖) s • f (timeReflection hd x))

theorem main :
    ∀ (d : ℕ) (hd : 0 < d) (s : ℝ) (f : TestFunction (positiveHalfSpace hd) ℂ ⊤),
      0 ≤ reflectedPairing hd s (fun x => f x) := by
  sorry

end OMA.S_mo_389420
