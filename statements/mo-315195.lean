import Mathlib

/-!
# Generalization of Bieberbach's second theorem

Source: https://mathoverflow.net/questions/315195
Credit: @bufoproover

Let F₀ and F₁ be compact flat manifolds of dimensions k and m, and let
f : π₁(F₀) → π₁(F₁) be a surjective homomorphism. The setup has k ≥ m;
the question asks specifically about m < k. The covers are
ℝᵏ → 𝕋ᵏ → F₀ and ℝᵐ → 𝕋ᵐ → F₁, with the first map in each
row given by quotienting by the standard integer lattice.

Use the images of the coordinate origins as basepoints. In the Bieberbach
presentation, F₀ and F₁ are orbit spaces of their affine deck groups, which
identify with the based fundamental groups. Each deck group acts freely and
has the standard integer translations as its full translation subgroup,
of finite index. The torus-to-manifold covers are induced by the inclusions
of these translation subgroups. A positive coordinate loop corresponds to
translation by the corresponding positive standard basis vector.

For each source generator [sᵢ], write f([sᵢ]) as the sum of cᵢⱼ [sʲ]
over all target generators, with cᵢⱼ integral. The source indices
1 through k and target indices 1 through m are represented by `Fin k`
and `Fin m`, respectively. Let T be the linear map sending eᵢ to the
sum of cᵢⱼ eʲ over those same target indices. It induces a map T̃ on the
tori. Does there exist a map T̂ : F₀ → F₁ making the two squares commute?
The upper horizontal map must be this particular T, with no added
translation. With the quotient topologies, the commuting squares force
the descended maps to be continuous.
-/

namespace OMA.S_mo_315195

abbrev Coords (n : ℕ) := Fin n → ℝ

abbrev AffineGroup (n : ℕ) := Coords n ≃ᵃ[ℝ] Coords n

noncomputable def integerTranslations (n : ℕ) :
    Multiplicative (Fin n → ℤ) →* AffineGroup n where
  toFun z := AffineEquiv.constVAdd ℝ (Coords n) (fun i => (Multiplicative.toAdd z i : ℝ))
  map_one' := by
    apply DFunLike.ext
    intro x
    funext i
    change ((0 : ℤ) : ℝ) + x i = x i
    simp
  map_mul' a b := by
    apply DFunLike.ext
    intro x
    funext i
    change ((Multiplicative.toAdd a i + Multiplicative.toAdd b i : ℤ) : ℝ) + x i =
      (Multiplicative.toAdd a i : ℝ) + ((Multiplicative.toAdd b i : ℝ) + x i)
    rw [Int.cast_add, add_assoc]

noncomputable def lattice (n : ℕ) : Subgroup (AffineGroup n) :=
  (integerTranslations n).range

def IsFlatDeckGroup {n : ℕ} (Γ : Subgroup (AffineGroup n)) : Prop :=
  lattice n ≤ Γ ∧
    ((lattice n).comap Γ.subtype).FiniteIndex ∧
    (∀ g : Γ, g.val.linear = LinearEquiv.refl ℝ (Coords n) → g.val ∈ lattice n) ∧
    (∀ (g : Γ) (x : Coords n), g.val x = x → g = 1)

noncomputable def latticeElement {n : ℕ} {Γ : Subgroup (AffineGroup n)}
    (h : lattice n ≤ Γ) (z : Fin n → ℤ) : Γ :=
  ⟨integerTranslations n (Multiplicative.ofAdd z), h ⟨Multiplicative.ofAdd z, rfl⟩⟩

noncomputable def deckOrbit {n : ℕ} (Γ : Subgroup (AffineGroup n)) : Setoid (Coords n) :=
  letI : MulAction Γ (Coords n) :=
    { smul := fun g x => g.val x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  MulAction.orbitRel Γ (Coords n)

abbrev OrbitSpace {n : ℕ} (Γ : Subgroup (AffineGroup n)) :=
  Quotient (deckOrbit Γ)

noncomputable def projection {n : ℕ} (Γ : Subgroup (AffineGroup n)) (x : Coords n) :
    OrbitSpace Γ :=
  Quotient.mk (deckOrbit Γ) x

noncomputable def cover {n : ℕ} {H Γ : Subgroup (AffineGroup n)} (h : H ≤ Γ) :
    OrbitSpace H → OrbitSpace Γ := by
  refine Quotient.lift (s := deckOrbit H) (projection Γ) ?_
  intro x y hxy
  first
  | change (∃ g : H, g.val x = y) at hxy
  | change (∃ g : H, g.val y = x) at hxy
  obtain ⟨g, hg⟩ := hxy
  apply Quotient.sound
  exact ⟨(⟨g.val, h g.property⟩ : Γ), hg⟩

noncomputable def linearT {k m : ℕ} (c : Fin k → Fin m → ℤ) :
    Coords k →ₗ[ℝ] Coords m :=
  Matrix.toLin' (fun j i => (c i j : ℝ) : Matrix (Fin m) (Fin k) ℝ)

theorem main :
    ∀ (k m : ℕ), m < k →
    ∀ (Γ₀ : Subgroup (AffineGroup k)) (Γ₁ : Subgroup (AffineGroup m))
      (h₀ : IsFlatDeckGroup Γ₀) (h₁ : IsFlatDeckGroup Γ₁)
      (f : Γ₀ →* Γ₁), Function.Surjective f →
    ∃ c : Fin k → Fin m → ℤ,
      (∀ i : Fin k,
        f (latticeElement h₀.1 (Pi.single i (1 : ℤ))) = latticeElement h₁.1 (c i)) ∧
      ∃ (Ttilde : OrbitSpace (lattice k) → OrbitSpace (lattice m))
        (That : OrbitSpace Γ₀ → OrbitSpace Γ₁),
        (∀ x : Coords k,
          Ttilde (projection (lattice k) x) = projection (lattice m) (linearT c x)) ∧
        (∀ t : OrbitSpace (lattice k),
          That (cover h₀.1 t) = cover h₁.1 (Ttilde t)) := by
  sorry

end OMA.S_mo_315195
