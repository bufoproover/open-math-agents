import Mathlib

/-!
# Integral basis of an extension of complete fields

Source: https://mathoverflow.net/questions/245086
Credit: @bufoproover

Let `A = 𝒪_K` be a discrete valuation ring complete for the topology defined
by the powers of its maximal ideal, and let `K` be its fraction field. Let `L`
be an arbitrary finite field extension of `K`, not necessarily separable.
The algebra map from `A` to `L` is the composite through `K`. Write `𝒪_L` for
the integral closure of `A` in `L`, which is again a complete discrete
valuation ring in this setting.

Does `𝒪_L` always have an integral basis over `𝒪_K` with exactly `[L : K]`
elements? An integral basis means an `A`-module basis of `𝒪_L`, so every
element of `𝒪_L` has a unique expression as an `A`-linear combination of
the basis elements. The basis is indexed by `Fin n`, with indices from
`0` through `n - 1`, where `n = [L : K]` is the dimension of `L` over `K`.

The source notes that the separable case is known and that the integral
closure is module-finite by the Nagata property. The motivating example
comes from completed stalks of normal connected one-dimensional schemes
proper over a field `k`, with the field inclusion induced by a surjective
morphism of the schemes. This geometric background is not an additional
hypothesis.
-/

namespace OMA.S_mo_245086

theorem main : ∀ (A : Type*) (K : Type*) (L : Type*)
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [FiniteDimensional K L],
    Nonempty (Module.Basis (Fin (Module.finrank K L)) A ↥(integralClosure A L)) := by
  sorry

end OMA.S_mo_245086
