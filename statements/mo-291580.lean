import Mathlib

/-!
# Equi-Hölder embeddings of compact metric spaces of finite packing dimension into ℓ₂

Source: https://mathoverflow.net/questions/291580
Credit: @bufoproover

Does every compact metric space of finite packing dimension admit an
equi-Hölder embedding into a Hilbert space?

For ε > 0, let N_ε(X) be the least cardinality of a cover of X by subsets
of diameter at most ε. The subsets need not be open or closed. Finite covers
suffice by compactness. Packing dimension here means the limsup of
ln N_ε(X) / ln(1/ε) as ε tends to zero through 0 < ε < 1, with natural
logarithms and with +∞ allowed. The empty space has covering number zero
and is assigned dimension zero.

A map f is an equi-Hölder embedding if there are positive real constants
c, C, and α such that c · d_X(x,y)^α ≤ d_Y(f(x),f(y)) ≤ C · d_X(x,y)^α
for every pair x, y in X. The same exponent occurs in both bounds, and
there is no upper restriction on α.

The statement gives the negative answer. The target is real ℓ₂ with
coordinates indexed by ℕ starting at zero. This suffices because an
equi-Hölder image of a compact space is compact, and its closed real linear
span in a Hilbert space is separable and embeds isometrically into real ℓ₂.
A complex Hilbert space may be regarded as real without changing distances.
-/

namespace OMA.S_mo_291580

noncomputable def diameterCoveringNumber (X : Type*) [MetricSpace X] (ε : ℝ) : ENNReal :=
  sInf {n : ENNReal | ∃ F : Finset (Set X),
    (F.card : ENNReal) = n ∧
      Set.sUnion (↑F : Set (Set X)) = Set.univ ∧
      ∀ s ∈ F, Metric.ediam s ≤ ENNReal.ofReal ε}

noncomputable def packingDimension (X : Type*) [MetricSpace X] : EReal :=
  Filter.limsup
    (fun ε : ℝ =>
      ENNReal.log (max 1 (diameterCoveringNumber X ε)) *
        ((1 / Real.log (1 / ε) : ℝ) : EReal))
    (nhdsWithin (0 : ℝ) (Set.Ioo 0 1))

theorem main :
    ∃ (X : Type) (m : MetricSpace X),
      letI : MetricSpace X := m
      CompactSpace X ∧ packingDimension X < ⊤ ∧
        ¬ ∃ (f : X → lp (fun _ : ℕ => ℝ) 2) (c C α : ℝ),
          0 < c ∧ 0 < C ∧ 0 < α ∧
            ∀ x y : X,
              c * Real.rpow (dist x y) α ≤ dist (f x) (f y) ∧
              dist (f x) (f y) ≤ C * Real.rpow (dist x y) α := by
  sorry

end OMA.S_mo_291580
