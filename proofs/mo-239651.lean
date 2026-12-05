import OMAStatements.S_mo_239651

namespace OMA.Grid239651

abbrev Grid := Multiplicative ℤ × Multiplicative ℤ

def gridPoint : (ℤ × ℤ) ≃ Grid :=
  Multiplicative.ofAdd.prodCongr Multiplicative.ofAdd

def x : Grid := gridPoint (1, 0)
def y : Grid := gridPoint (0, 1)

lemma grid_generated : Subgroup.closure ({x, y} : Set Grid) = ⊤ := by
  let H := Subgroup.closure ({x, y} : Set Grid)
  have hx : x ∈ H := Subgroup.subset_closure (by simp)
  have hy : y ∈ H := Subgroup.subset_closure (by simp)
  apply top_unique
  intro g _
  have heq : x ^ g.1.toAdd * y ^ g.2.toAdd = g := by
    apply Prod.ext
    · apply Multiplicative.toAdd.injective
      simp [x, y, gridPoint]
    · apply Multiplicative.toAdd.injective
      simp [x, y, gridPoint]
  rw [← heq]
  exact H.mul_mem (H.zpow_mem hx _) (H.zpow_mem hy _)

lemma grid_noncyclic : ¬ IsCyclic Grid :=
  not_isCyclic_prod_of_infinite_nontrivial _ _

def inner : Finset (ℤ × ℤ) :=
  {(2, 0), (0, 2), (-2, 2), (-2, 0), (0, -2), (2, -2)}

def outer : Finset (ℤ × ℤ) :=
  let coordinates : Finset ℤ := {-3, -2, -1, 0, 1, 2, 3}
  (coordinates.product coordinates).filter fun p =>
    max (max p.1.natAbs p.2.natAbs) (p.1 + p.2).natAbs = 3

def vertices : Finset Grid := (outer ∪ inner).map gridPoint.toEmbedding

def directions : Finset Grid := {x, y, x⁻¹ * y}

def neighbors (a : Grid) : Finset Grid :=
  vertices.filter fun b => b ≠ a ∧ (a * b⁻¹ ∈ directions ∨ b * a⁻¹ ∈ directions)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma cubic : ∀ a : vertices, (neighbors a).card = 3 := by decide

end OMA.Grid239651

open OMA.Grid239651

theorem OMA.solution : type_of% @OMA.S_mo_239651.main := by
  refine ⟨Grid, inferInstance, x, y, ?_, grid_generated, vertices, ?_, ?_⟩
  · intro g hg
    exact orderOf_eq_zero_iff.mpr ((isOfFinOrder_iff_eq_one g).not.mpr hg)
  · exact ⟨gridPoint (3, 0), by decide⟩
  · intro a ha
    have hneighbors :
        ((neighbors a : Finset Grid) : Set Grid) =
          {b : Grid | b ∈ vertices ∧ b ≠ a ∧
            (a * b⁻¹ ∈ ({x, y, x⁻¹ * y} : Set Grid) ∨
             b * a⁻¹ ∈ ({x, y, x⁻¹ * y} : Set Grid))} := by
      ext b
      simp [neighbors, directions]
    rw [← hneighbors, Set.ncard_coe_finset]
    exact cubic ⟨a, ha⟩
