import OMAStatements.S_mo_413049

open Set

namespace OMA

lemma compactDomainFrontier {D : Set ℂ} (hne : D.Nonempty)
    (hc : IsCompact (closure D)) : (frontier D).Nonempty := by
  refine nonempty_frontier_iff.mpr ⟨hne, ?_⟩
  intro h
  subst D
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℂ))
    ⟨by simpa only [closure_univ] using hc⟩

lemma positiveBoundaryGap {D : Set ℂ} {d : ℂ → ℝ}
    (hne : D.Nonempty) (hc : IsCompact (closure D))
    (hd : ContinuousOn d (closure D)) (hp : ∀ z ∈ frontier D, 0 < d z) :
    0 < sInf (d '' frontier D) ∧ ∀ z ∈ frontier D, sInf (d '' frontier D) ≤ d z := by
  have hF := hc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hneF := compactDomainFrontier hne hc
  obtain ⟨a, ha⟩ := (hF.image_of_continuousOn (hd.mono frontier_subset_closure)).exists_isLeast
    (hneF.image d)
  rw [ha.isGLB.csInf_eq (hneF.image d)]
  obtain ⟨z, hz, rfl⟩ := ha.1
  exact ⟨hp z hz, fun w hw => ha.2 (mem_image_of_mem d hw)⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_413049.main := by
  intro G D f g _ _ hD hconn hc hDG hf hg hb
  let d : ℂ → ℝ := fun z => ‖f z‖ - ‖g z‖
  let δ : ℝ := sInf (d '' frontier D)
  let U : Set ℂ := {z ∈ D | d z < δ / 2}
  change IsOpen U ∧ IsCompact (closure U) ∧ closure U ⊆ D ∧
    (∀ z ∈ D, f z + g z = 0 → z ∈ U)
  have hd : ContinuousOn d (closure D) :=
    ((hf.continuousOn.mono hDG).norm).sub ((hg.continuousOn.mono hDG).norm)
  have hDcl : D ⊆ closure D := subset_closure
  obtain ⟨hδ, hbound⟩ := OMA.positiveBoundaryGap hconn.1 hc hd
    (fun z hz => sub_pos.mpr (hb z hz).2)
  have hUopen : IsOpen U := (hd.mono hDcl).isOpen_inter_preimage hD isOpen_Iio
  have hclose : closure U ⊆ closure D ∩ d ⁻¹' Iic (δ / 2) :=
    closure_minimal (fun _ hz => ⟨hDcl hz.1, le_of_lt hz.2⟩)
      (hd.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic)
  refine ⟨hUopen, hc.of_isClosed_subset isClosed_closure (fun z hz => (hclose hz).1), ?_, ?_⟩
  · intro z hz
    by_contra hnot
    have hzF : z ∈ frontier D := by
      change z ∈ closure D \ interior D
      rw [hD.interior_eq]
      exact ⟨(hclose hz).1, hnot⟩
    have hlow : δ ≤ d z := hbound z hzF
    have hhigh : d z ≤ δ / 2 := (hclose hz).2
    exact (not_le_of_gt (half_lt_self hδ)) (hlow.trans hhigh)
  · intro z hz hzero
    have hneg : f z = -g z := calc
      f z = (f z + g z) - g z := by abel
      _ = -g z := by rw [hzero, zero_sub]
    refine ⟨hz, ?_⟩
    change ‖f z‖ - ‖g z‖ < δ / 2
    rw [hneg, norm_neg, sub_self]
    exact half_pos hδ