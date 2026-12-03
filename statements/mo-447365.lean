import Mathlib

/-!
# Admissible representations of an ℓ-group are a (neutral) Tannakian category?

Source: https://mathoverflow.net/questions/447365
Credit: @bufoproover

Let G be an ℓ-group in the sense of Bernstein and Zelevinsky: a Hausdorff,
locally compact, totally disconnected topological group. All representations
are over ℂ, with no finite-dimensionality restriction on their underlying
spaces. A representation is smooth if every vector has an open stabilizer,
or equivalently if every orbit map is locally constant. It is admissible if
it is smooth and its fixed subspace for each compact open subgroup is
finite-dimensional.

The contragredient V̂ is the smooth subrepresentation of the algebraic dual
V*, with dual action given by (gφ)(v) = φ(g⁻¹v). The categories are full
subcategories of the category of all representations: Hom means all
equivariant ℂ-linear maps. The tensor product is algebraic with diagonal
action, and its unit 1 is the trivial representation on ℂ.

The post asks whether Hom(W ⊗ V, 1) and Hom(W, V̂) fail to be isomorphic,
and whether the contragredient has a categorical interpretation. Following
the correction in the discussion, the answer stated here is that currying
gives the natural ℂ-linear isomorphism, specified on pure tensors by
f ↦ (w ↦ (v ↦ f(w ⊗ v))). Thus V̂ represents this Hom functor on smooth W;
for admissible V it is admissible and represents the same functor restricted
to admissible W, with W ⊗ V taken in the ambient category.

The title asks whether the full category of admissible representations is
neutral Tannakian with the usual tensor product and unit. The answer stated
here is negative in general. Neutral Tannakian means ℂ-linear, abelian,
rigid and symmetric monoidal, with scalars identifying ℂ with the
endomorphisms of the unit, and with a faithful exact ℂ-linear symmetric
strong monoidal functor to finite-dimensional complex vector spaces. The
monoidal categories use vector spaces in the same Lean universe as ℂ.
-/

namespace OMA.S_mo_447365

open CategoryTheory
open scoped MonoidalCategory TensorProduct

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def IsSmooth (π : Representation ℂ G V) : Prop :=
  ∀ v : V, IsLocallyConstant (fun g : G => π g v)

def IsAdmissible (π : Representation ℂ G V) : Prop :=
  IsSmooth π ∧
    ∀ K : OpenSubgroup G, IsCompact (K : Set G) →
      FiniteDimensional ℂ (Representation.invariants (π.comp K.toSubgroup.subtype))

def smoothPart [IsTopologicalGroup G] (π : Representation ℂ G V) :
    Subrepresentation π where
  toSubmodule :=
    { carrier := {v | IsLocallyConstant (fun g : G => π g v)}
      zero_mem' := by
        change IsLocallyConstant (fun g : G => π g (0 : V))
        have h : (fun g : G => π g (0 : V)) = (0 : G → V) := by
          funext g
          rw [Pi.zero_apply, map_zero]
        rw [h]
        exact IsLocallyConstant.zero
      add_mem' := by
        intro x y hx hy
        change IsLocallyConstant (fun g : G => π g x) at hx
        change IsLocallyConstant (fun g : G => π g y) at hy
        change IsLocallyConstant (fun g : G => π g (x + y))
        have h : (fun g : G => π g (x + y)) =
            (fun g : G => π g x) + (fun g : G => π g y) := by
          funext g
          rw [Pi.add_apply, map_add]
        rw [h]
        exact hx.add hy
      smul_mem' := by
        intro c x hx
        change IsLocallyConstant (fun g : G => π g x) at hx
        change IsLocallyConstant (fun g : G => π g (c • x))
        have h : IsLocallyConstant (fun g : G => c • π g x) := by
          intro s
          exact hx (Set.preimage (fun y : V => c • y) s)
        simpa only [map_smul] using h }
  apply_mem_toSubmodule := by
    intro a x hx
    change IsLocallyConstant (fun g : G => π g x) at hx
    change IsLocallyConstant (fun g : G => π g (π a x))
    have h : IsLocallyConstant (fun g : G => π (g * a) x) := by
      intro s
      exact (show Continuous (fun g : G => g * a) from
        continuous_id.mul continuous_const).isOpen_preimage _ (hx s)
    have he : (fun g : G => π g (π a x)) = (fun g : G => π (g * a) x) := by
      funext g
      rw [map_mul] <;> rfl
    rw [he]
    exact h

def HasCurrying [IsTopologicalGroup G]
    (π : Representation ℂ G V) (ρ : Representation ℂ G W) : Prop :=
  ∃ e : (ρ.tprod π).IntertwiningMap (Representation.trivial ℂ G ℂ) ≃ₗ[ℂ]
      ρ.IntertwiningMap (smoothPart π.dual).toRepresentation,
    ∀ f w v, (↑((e f) w) : Module.Dual ℂ V) v = f (TensorProduct.tmul ℂ w v)

abbrev actionRepresentation (A : Action (ModuleCat ℂ) G) :
    Representation ℂ G A.V where
  toFun g := ModuleCat.Hom.hom (A.ρ g)
  map_one' := by
    rw [map_one]
    rfl
  map_mul' := by
    intro g h
    rw [map_mul]
    rfl

def IsNeutralTannakian (C : Type*) [Category C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [SymmetricCategory C] : Prop :=
  Nonempty (Abelian C) ∧
  Nonempty (RigidCategory C) ∧
  (∀ f : End (𝟙_ C), ∃! z : ℂ, z • 𝟙 (𝟙_ C) = f) ∧
  ∃ (F : C ⥤ ModuleCat.{0} ℂ) (m : F.Monoidal),
    letI := m
    Nonempty F.Braided ∧ Nonempty F.Faithful ∧ Nonempty (F.Linear ℂ) ∧
    Limits.PreservesFiniteLimits F ∧ Limits.PreservesFiniteColimits F ∧
    ∀ X : C, FiniteDimensional ℂ (F.obj X)

def AdmissibleIsNeutralTannakian (G : Type*) [Group G]
    [TopologicalSpace G] : Prop :=
  let P : ObjectProperty (Action (ModuleCat.{0} ℂ) G) :=
    fun A => IsAdmissible (actionRepresentation A)
  ∃ h : P.IsMonoidal,
    letI : P.IsMonoidal := h
    IsNeutralTannakian P.FullSubcategory

def ProblemStatement.{u, v} : Prop :=
  (∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G],
    (∀ V : Rep.{v} ℂ G, IsSmooth V.ρ →
      IsSmooth (smoothPart V.ρ.dual).toRepresentation ∧
        ∀ W : Rep.{v} ℂ G, IsSmooth W.ρ → HasCurrying V.ρ W.ρ) ∧
    (∀ V : Rep.{v} ℂ G, IsAdmissible V.ρ →
      IsAdmissible (smoothPart V.ρ.dual).toRepresentation ∧
        ∀ W : Rep.{v} ℂ G, IsAdmissible W.ρ → HasCurrying V.ρ W.ρ)) ∧
  ¬ (∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G],
    AdmissibleIsNeutralTannakian G)

theorem main : ProblemStatement := by
  sorry

end OMA.S_mo_447365
