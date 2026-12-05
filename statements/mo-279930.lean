import Mathlib

/-!
# (Non-)Existence of certain invariant distributions on a p-adic space

Source: https://mathoverflow.net/questions/279930
Credit: @bufoproover

An ℓ-space is a Hausdorff, locally compact, totally disconnected space. Its
Bruhat–Schwartz space S(Y) consists of the locally constant, compactly
supported complex-valued functions on Y. A distribution is a complex-linear
functional on S(Y), with no continuity condition. The action on test
functions is (g · f)(y) = f(g⁻¹ · y), and the action on distributions is
(g · T)(f) = T(g⁻¹ · f). Invariance means that every group element fixes T.

Let p be any prime and F any finite extension of ℚₚ with its extended p-adic
norm. Put G = Fˣ × Fˣ, X = F³ minus the origin, and U = (Fˣ)³, identified
with the open subset of X where all three coordinates are nonzero. On both
spaces the action is (a,b) · (x,y,z) = (ax,by,abz). Restriction to U is
defined by evaluating on test functions extended by zero. A point is outside
the support of a distribution if it has an open neighborhood on whose
compactly supported test functions the distribution vanishes.

Question 1 asks whether a G-invariant distribution on X can have nonzero
restriction to U, and what supports can occur for such restrictions. The
statement gives the affirmative answer and asserts that these supports are
exactly the inverse images of nonempty closed subsets of Fˣ under
(x,y,z) ↦ z/(xy). Closedness is taken in Fˣ.

Question 1′ asks whether the distribution ψ(z/(xy)) d×x d×y d×z on U
extends to a G-invariant distribution on X. Here ψ is any continuous
additive character into the complex unit circle, including the trivial
character. The three factors of the product measure are copies of
multiplicative Haar measure on the Borel sets of Fˣ, with no prescribed
normalization. Agreement with this distribution means agreement with its
integral on every test function on U.

The follow-up asks whether restriction from G-invariant distributions on X
to G-invariant distributions on U is surjective. The statement asserts that
every prescribed G-invariant distribution on U has a G-invariant extension
to X.
-/

namespace OMA.S_mo_279930

open MeasureTheory

def testSpace (Y : Type*) [TopologicalSpace Y] :
    Submodule ℂ (LocallyConstant Y ℂ) where
  carrier := {f | HasCompactSupport (fun y => f y)}
  zero_mem' := by
    change HasCompactSupport (fun _ : Y => (0 : ℂ))
    simp [HasCompactSupport, tsupport, Function.support]
  add_mem' := by
    intro f g hf hg
    change IsCompact (tsupport (fun y => f y)) at hf
    change IsCompact (tsupport (fun y => g y)) at hg
    change IsCompact (closure (Function.support (fun y => f y + g y)))
    refine (hf.union hg).of_isClosed_subset isClosed_closure ?_
    refine closure_minimal ?_ (isClosed_closure.union isClosed_closure)
    intro y hy
    change f y + g y ≠ 0 at hy
    change y ∈ tsupport (fun z => f z) ∨ y ∈ tsupport (fun z => g z)
    by_cases hf0 : f y = 0
    · right
      apply subset_closure
      change g y ≠ 0
      intro hg0
      exact hy (by simp [hf0, hg0])
    · left
      apply subset_closure
      exact hf0
  smul_mem' := by
    intro c f hf
    change IsCompact (tsupport (fun y => f y)) at hf
    change IsCompact (closure (Function.support (fun y => c • f y)))
    refine hf.of_isClosed_subset isClosed_closure ?_
    refine closure_minimal ?_ isClosed_closure
    intro y hy
    change c • f y ≠ 0 at hy
    apply subset_closure
    change f y ≠ 0
    intro hf0
    exact hy (by simp [hf0])

abbrev Distribution (Y : Type*) [TopologicalSpace Y] :=
  Module.Dual ℂ (testSpace Y)

def testValue {Y : Type*} [TopologicalSpace Y] (f : testSpace Y) (y : Y) : ℂ :=
  (f : LocallyConstant Y ℂ) y

abbrev X (F : Type*) [Zero F] :=
  {x : F × F × F // x ≠ 0}

abbrev U (F : Type*) [Field F] :=
  Fˣ × Fˣ × Fˣ

def inclusion {F : Type*} [Field F] (u : U F) : X F :=
  ⟨((u.1 : F), (u.2.1 : F), (u.2.2 : F)), fun h =>
    Units.ne_zero u.1 (congrArg (fun v : F × F × F => v.1) h)⟩

def torusActX {F : Type*} [Field F] (g : Fˣ × Fˣ) (x : X F) : X F := by
  refine ⟨((g.1 : F) * x.val.1, (g.2 : F) * x.val.2.1,
    ((g.1 : F) * (g.2 : F)) * x.val.2.2), ?_⟩
  intro h
  have hx : (g.1 : F) * x.val.1 = 0 :=
    congrArg (fun v : F × F × F => v.1) h
  have hy : (g.2 : F) * x.val.2.1 = 0 :=
    congrArg (fun v : F × F × F => v.2.1) h
  have hz : ((g.1 : F) * (g.2 : F)) * x.val.2.2 = 0 :=
    congrArg (fun v : F × F × F => v.2.2) h
  apply x.property
  exact Prod.ext ((mul_eq_zero.mp hx).resolve_left (Units.ne_zero g.1))
    (Prod.ext ((mul_eq_zero.mp hy).resolve_left (Units.ne_zero g.2))
      ((mul_eq_zero.mp hz).resolve_left
        (mul_ne_zero (Units.ne_zero g.1) (Units.ne_zero g.2))))

def torusActU {F : Type*} [Field F] (g : Fˣ × Fˣ) (u : U F) : U F :=
  (g.1 * u.1, g.2 * u.2.1, (g.1 * g.2) * u.2.2)

def ratio {F : Type*} [Field F] (u : U F) : Fˣ :=
  u.2.2 / (u.1 * u.2.1)

def IsInvariant {G Y : Type*} [Group G] [TopologicalSpace Y]
    (act : G → Y → Y) (T : Distribution Y) : Prop :=
  ∀ (g : G) (f : testSpace Y), ∃ h : testSpace Y,
    (∀ y : Y, testValue h y = testValue f (act g⁻¹ y)) ∧ T h = T f

def IsZeroExtension {F : Type*} [NormedField F]
    (f : testSpace (U F)) (h : testSpace (X F)) : Prop :=
  (∀ u : U F, testValue h (inclusion u) = testValue f u) ∧
    ∀ x : X F, x ∉ Set.range (inclusion (F := F)) → testValue h x = 0

def RestrictsTo {F : Type*} [NormedField F]
    (T : Distribution (X F)) (D : Distribution (U F)) : Prop :=
  ∀ f : testSpace (U F), ∃ h : testSpace (X F),
    IsZeroExtension (F := F) f h ∧ T h = D f

def HasInvariantExtension {F : Type*} [NormedField F]
    (D : Distribution (U F)) : Prop :=
  ∃ T : Distribution (X F),
    IsInvariant (torusActX (F := F)) T ∧ RestrictsTo (F := F) T D

def distributionSupport {Y : Type*} [TopologicalSpace Y]
    (D : Distribution Y) : Set Y :=
  {y | ¬ ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
    ∀ f : testSpace Y, tsupport (testValue f) ⊆ V → D f = 0}

def CharacterExtension (F : Type*) [NormedField F] : Prop :=
  letI : MeasurableSpace (Fˣ) := borel (Fˣ)
  ∀ (ψ : AddChar F Circle), Continuous (fun x : F => ψ x) →
    ∀ (m : Measure (Fˣ)), m.IsHaarMeasure →
      ∃ D : Distribution (U F), HasInvariantExtension (F := F) D ∧
        ∀ f : testSpace (U F),
          D f = ∫ u : U F, (ψ (ratio u : F) : ℂ) * testValue f u
            ∂(m.prod (m.prod m))

theorem main : ∀ (p : ℕ) [Fact p.Prime] (F : Type*) [NormedField F]
    [NormedAlgebra (Padic p) F] [FiniteDimensional (Padic p) F],
    (∃ D : Distribution (U F), HasInvariantExtension (F := F) D ∧ D ≠ 0) ∧
    (∀ K : Set (U F),
      (∃ D : Distribution (U F),
        HasInvariantExtension (F := F) D ∧ D ≠ 0 ∧ distributionSupport D = K) ↔
      ∃ A : Set (Fˣ), IsClosed A ∧ A.Nonempty ∧
        K = Set.preimage (ratio (F := F)) A) ∧
    CharacterExtension F ∧
    (∀ D : Distribution (U F),
      IsInvariant (torusActU (F := F)) D → HasInvariantExtension (F := F) D) := by
  sorry

end OMA.S_mo_279930
