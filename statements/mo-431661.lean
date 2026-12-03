import Mathlib

/-!
# The embedding of a Banach lattice in an ultrapower

Source: https://mathoverflow.net/questions/431661
Credit: @bufoproover

For a Banach space \(X\) and a nontrivial ultrafilter \(U\) on a set \(I\),
the ultrapower \(X_U\) is the quotient of the space of bounded families
\((x_i)_{i\in I}\) by the closed subspace of families whose norms tend to zero
along \(U\). The diagonal embedding sends \(x\) to the class of the constant
family with value \(x\). By local reflexivity, one can choose \(I_0\) and \(U_0\)
so that this embedding extends to an embedding of the continuous bidual
\(X^{**}\); see S. Heinrich, Ultraproducts in Banach space theory,
J. reine angew. Math. 313 (1980), 72–104.

For a Banach lattice \(E\), the ultrapower is also a Banach lattice, and its
order induces the order on \(E\) through the diagonal. The question is whether
one can choose \(I_0\) and \(U_0\) so that the extended embedding also induces
the order on \(E^{**}\).

Here \(E\) is a real Banach lattice, \(I_0\) is an index type in the same
universe as \(E\), and nontrivial means nonprincipal. The ultrapower carries
the quotient norm, and two classes are ordered if they have representatives
that are ordered at every index. The bidual is ordered by testing on all
continuous linear functionals on \(E\) that are nonnegative on the positive
cone. A solution is a real linear isometry that agrees with the diagonal
under the canonical evaluation embedding of \(E\) into \(E^{**}\) and
preserves and reflects the order on every pair of bidual elements.
-/

namespace OMA.S_mo_431661

open Filter Topology
open scoped ENNReal

abbrev IndexType.{u} (_ : Type u) : Type (u + 1) := Type u

abbrev BoundedFamilies (I E : Type*) [NormedAddCommGroup E] : Type _ :=
  lp (fun _ : I => E) (⊤ : ℝ≥0∞)

noncomputable def ultraNull {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Ultrafilter I) : Submodule ℝ (BoundedFamilies I E) where
  carrier := {f | Tendsto (fun i : I => f i) (U : Filter I) (𝓝 (0 : E))}
  zero_mem' := by
    change Tendsto (fun _ : I => (0 : E)) (U : Filter I) (𝓝 (0 : E))
    exact tendsto_const_nhds
  add_mem' := by
    intro f g hf hg
    change Tendsto (fun i : I => f i) (U : Filter I) (𝓝 (0 : E)) at hf
    change Tendsto (fun i : I => g i) (U : Filter I) (𝓝 (0 : E)) at hg
    change Tendsto (fun i : I => f i + g i) (U : Filter I) (𝓝 (0 : E))
    simpa only [add_zero] using hf.add hg
  smul_mem' := by
    intro c f hf
    change Tendsto (fun i : I => f i) (U : Filter I) (𝓝 (0 : E)) at hf
    change Tendsto (fun i : I => c • f i) (U : Filter I) (𝓝 (0 : E))
    have hc : Continuous (fun x : E => c • x) := continuous_const_smul c
    simpa only [Function.comp_def, smul_zero] using (hc.tendsto (0 : E)).comp hf

abbrev Ultrapower {I : Type*} (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Ultrafilter I) : Type _ :=
  BoundedFamilies I E ⧸ ultraNull (E := E) U

noncomputable def diagonal {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Ultrafilter I) (x : E) : Ultrapower E U := by
  let f : I → E := fun _ => x
  have hf : Memℓp f (⊤ : ℝ≥0∞) := by
    apply memℓp_infty
    refine ⟨‖x‖, ?_⟩
    rintro y ⟨i, rfl⟩
    exact le_rfl
  exact (ultraNull (E := E) U).mkQ ⟨f, hf⟩

def ultrapowerLE {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LE E]
    (U : Ultrafilter I) (a b : Ultrapower E U) : Prop :=
  ∃ f g : BoundedFamilies I E,
    (ultraNull (E := E) U).mkQ f = a ∧
    (ultraNull (E := E) U).mkQ g = b ∧
    ∀ i : I, f i ≤ g i

def bidualLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LE E]
    (a b : StrongDual ℝ (StrongDual ℝ E)) : Prop :=
  ∀ φ : StrongDual ℝ E, (∀ x : E, 0 ≤ x → 0 ≤ φ x) → a φ ≤ b φ

theorem main :
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [Lattice E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E],
      letI : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
      ∃ (I₀ : IndexType E) (U₀ : Ultrafilter I₀)
        (T : StrongDual ℝ (StrongDual ℝ E) →ₗᵢ[ℝ] Ultrapower E U₀),
        (U₀ : Filter I₀) ≤ Filter.cofinite ∧
        (∀ x : E, T (NormedSpace.inclusionInDoubleDual ℝ E x) = diagonal U₀ x) ∧
        (∀ a b, ultrapowerLE U₀ (T a) (T b) ↔ bidualLE a b) := by
  sorry

end OMA.S_mo_431661
