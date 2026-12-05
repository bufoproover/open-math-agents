import OMAStatements.S_mo_366523
import Mathlib

open Set Filter Topology TopologicalSpace

namespace OMA

lemma natCofiniteSecondCountable : SecondCountableTopology (CofiniteTopology ℕ) := by
  haveI : Countable (CofiniteTopology ℕ) := CofiniteTopology.of.symm.injective.countable
  let B : Set (Set (CofiniteTopology ℕ)) := range (fun s : Finset (CofiniteTopology ℕ) => (↑s : Set (CofiniteTopology ℕ))ᶜ)
  apply IsTopologicalBasis.secondCountableTopology (b := B) _ (countable_range _)
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro U ⟨s, rfl⟩
    exact CofiniteTopology.isOpen_iff.mpr fun _ => by simp
  · intro x U hx hU
    have hf := CofiniteTopology.isOpen_iff.mp hU ⟨x, hx⟩
    refine ⟨U, ⟨hf.toFinset, ?_⟩, hx, Subset.rfl⟩
    simp

lemma natCofiniteCompact : CompactSpace (CofiniteTopology ℕ) := by
  let x := CofiniteTopology.of (0 : ℕ)
  have h : Tendsto id cofinite (𝓝 x) := by
    rw [CofiniteTopology.nhds_eq]
    exact tendsto_id.mono_right le_sup_right
  apply isCompact_univ_iff.mp
  simpa using h.isCompact_insert_range_of_cofinite

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_366523.main := by
  let _ := OMA.natCofiniteSecondCountable
  let _ := OMA.natCofiniteCompact
  exact ⟨⟨inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance⟩⟩
