import Mathlib

/-!
# Amalagamation of a sequence of closed immersions of schemes

Source: https://mathoverflow.net/questions/254708
Credit: @bufoproover

Let X₀ → X₁ → X₂ → ⋯ be a sequence of schemes and closed immersions,
indexed by all natural numbers starting at zero. Under what conditions is
there a scheme S and a closed immersion jₙ : Xₙ → S for every n, such that
the transition Xₙ → Xₙ₊₁ followed by jₙ₊₁ equals jₙ? The source notes
that such an S need not exist. The stages are arbitrary schemes in a
common universe, and S is a scheme in that universe. There is no
requirement that S be a colimit or that the images cover S.

The question is expressed as a necessary-and-sufficient affine gluing
criterion. Use one set of gluing data with affine charts Uᵢ. At every
stage, choose an open cover by schemes Yₙᵢ indexed by those same charts,
and closed immersions Yₙᵢ → Uᵢ that are compatible with the consecutive
transitions. For each pair i, j, the intersection of Yₙᵢ and Yₙⱼ in Xₙ
must map to the prescribed overlap of Uᵢ and Uⱼ, and the two resulting
squares over Uᵢ and Uⱼ must both be pullbacks.
-/

namespace OMA.S_mo_254708

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem main :
    ∀ (X : ℕ → Scheme) (f : ∀ n : ℕ, X n ⟶ X (n + 1)),
      (∀ n, IsClosedImmersion (f n)) →
      ((∃ (S : Scheme) (j : ∀ n, X n ⟶ S),
          (∀ n, IsClosedImmersion (j n)) ∧
          (∀ n, f n ≫ j (n + 1) = j n)) ↔
        (∃ (D : Scheme.GlueData)
            (Y : ℕ → D.J → Scheme)
            (a : ∀ n i, Y n i ⟶ X n)
            (b : ∀ n i, Y n i ⟶ D.U i)
            (g : ∀ n i, Y n i ⟶ Y (n + 1) i),
          (∀ i, IsAffine (D.U i)) ∧
          (∀ n i, IsOpenImmersion (a n i)) ∧
          (∀ (n : ℕ) (x : X n), ∃ (i : D.J) (y : Y n i), a n i y = x) ∧
          (∀ n i, IsClosedImmersion (b n i)) ∧
          (∀ n i, g n i ≫ a (n + 1) i = a n i ≫ f n ∧
                  g n i ≫ b (n + 1) i = b n i) ∧
          (∀ n i j,
            ∃ c : pullback (a n i) (a n j) ⟶ D.V (i, j),
              IsPullback (pullback.fst (a n i) (a n j)) c (b n i) (D.f i j) ∧
              IsPullback (pullback.snd (a n i) (a n j)) c (b n j)
                (D.t i j ≫ D.f j i)))) := by
  sorry

end OMA.S_mo_254708
