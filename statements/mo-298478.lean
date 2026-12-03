import Mathlib

/-!
# Is the Banach space C(K) a 1-Lipschitz comp-extensor?

Source: https://mathoverflow.net/questions/298478
Credit: @bufoproover

For a real number c ≥ 1, a metric space X is a c-Lipschitz comp-extensor if
every Lipschitz self-map f : A → A of a compact subset A of X extends to a
Lipschitz self-map F : X → X with Lip(F) ≤ c · Lip(f), where Lip denotes
the least nonnegative Lipschitz bound.

Let K be a compact metrizable space. Is the Banach space C(K) of real-valued
continuous functions on K, with the supremum metric, a 1-Lipschitz
comp-extensor, or at least a (1 + ε)-Lipschitz comp-extensor for some or
every ε with 0 < ε < 1?

The statement gives the affirmative answer for c = 1: for every nonnegative
Lipschitz bound L for f, the extension has the same bound L. The subset A
has the induced metric and may be empty. The extension agrees with f on A
after viewing both the inputs and the values of f as elements of C(K).
-/

namespace OMA.S_mo_298478

theorem main :
    ∀ (K : Type*) [TopologicalSpace K] [CompactSpace K]
      [TopologicalSpace.MetrizableSpace K] (A : Set (ContinuousMap K ℝ)),
      IsCompact A →
        ∀ (f : A → A) (L : NNReal), LipschitzWith L f →
          ∃ F : ContinuousMap K ℝ → ContinuousMap K ℝ,
            LipschitzWith L F ∧ ∀ a : A, F a.val = (f a).val := by
  sorry

end OMA.S_mo_298478
