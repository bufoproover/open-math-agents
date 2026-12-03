import Mathlib

/-!
# In how many ways can one extend the zero section of the affine line with a double origin

Source: https://mathoverflow.net/questions/214503
Credit: @bufoproover

Let X be the affine line with a double origin over Spec ℤ, obtained by gluing
two copies of Spec ℤ[t] by the identity on the principal open D(t). The
gluing is specified by a pushout cocone in schemes. Its structure map is
induced by the usual projection on each chart. Let X_η be its generic fibre,
the pullback along Spec ℚ → Spec ℤ induced by the inclusion ℤ → ℚ.

Choose either origin of X_η. The two choices are indexed by `false` for the
left chart and `true` for the right chart. In the chosen chart the origin
comes from evaluating t at zero and mapping the integer coefficients into ℚ.

The source asks whether this origin has infinitely many extensions to a
section of X, suggesting that the choice of origin might be changed at
individual primes. The statement below gives the answer: for either chosen
origin there is exactly one extension. A section is a scheme morphism
Spec ℤ → X whose composite with the structure map is the identity. It
extends the chosen origin if its base change agrees with that origin.
Both are sections over Spec ℚ, so their equality is tested after projection
to X; their projections to Spec ℚ are already the identity.
-/

namespace OMA.S_mo_214503

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable def integerBase : Scheme :=
  Spec (CommRingCat.of ℤ)

noncomputable def rationalBase : Scheme :=
  Spec (CommRingCat.of ℚ)

noncomputable def genericMap : rationalBase ⟶ integerBase :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))

noncomputable def affineChart : Scheme :=
  Spec (CommRingCat.of (Polynomial ℤ))

noncomputable def overlap : affineChart.Opens :=
  PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℤ)

noncomputable def chartProjection : affineChart ⟶ integerBase :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : ℤ →+* Polynomial ℤ))

noncomputable def chartOrigin : rationalBase ⟶ affineChart :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap ℤ ℚ) 0))

noncomputable def restrictToGeneric {X : Scheme} (p : X ⟶ integerBase)
    (s : integerBase ⟶ X) (hs : s ≫ p = 𝟙 integerBase) :
    rationalBase ⟶ pullback p genericMap :=
  pullback.lift (genericMap ≫ s) (𝟙 rationalBase) (by simp [Category.assoc, hs])

theorem main :
    ∀ (X : PushoutCocone overlap.ι overlap.ι) (hX : IsColimit X) (i : Bool),
      let p : X.pt ⟶ integerBase :=
        hX.desc (PushoutCocone.mk chartProjection chartProjection rfl)
      ∃! s : integerBase ⟶ X.pt,
        ∃ hs : s ≫ p = 𝟙 integerBase,
          restrictToGeneric p s hs ≫ pullback.fst p genericMap =
            chartOrigin ≫ (if i then X.inr else X.inl) := by
  sorry

end OMA.S_mo_214503
