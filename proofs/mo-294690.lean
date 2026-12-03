import OMAStatements.S_mo_294690

namespace OMA

lemma atom_of_ideal_maximal_avoiding {R : Type*} [CommRing R] {I J : Ideal R}
    (h : Maximal (fun K : Ideal R => ¬ I ≤ K) J) :
    IsAtom (I.map (Ideal.Quotient.mk J)) := by
  refine ⟨?_, fun B hB => ?_⟩
  · intro hb
    apply h.1
    simpa only [Ideal.mk_ker] using (Ideal.map_eq_bot_iff_le_ker _).mp hb
  · have hJB : J ≤ B.comap (Ideal.Quotient.mk J) := by
      simpa only [Ideal.mk_ker] using (Ideal.ker_le_comap (K := B) (Ideal.Quotient.mk J))
    have hIB : ¬ I ≤ B.comap (Ideal.Quotient.mk J) :=
      fun hle => hB.not_ge (Ideal.map_le_iff_le_comap.mpr hle)
    have he := le_antisymm (h.2 hIB hJB) hJB
    rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk J)
      Ideal.Quotient.mk_surjective B, he, Ideal.map_quotient_self]

lemma exists_ideal_maximal_avoiding_of_atom {R : Type*} [CommRing R]
    {I J K : Ideal R} (h : IsAtom (I.map (Ideal.Quotient.mk J)))
    (hJK : J ≤ K) (hK : ¬ I ≤ K) :
    ∃ M : Ideal R, K ≤ M ∧ Maximal (fun L : Ideal R => ¬ I ≤ L) M := by
  classical
  have hex : ∃ x, x ∈ I ∧ x ∉ K := by
    by_contra hn
    apply hK
    intro x hi
    by_contra hx
    exact hn ⟨x, hi, hx⟩
  obtain ⟨x, hxI, hxK⟩ := hex
  have hxJ : x ∉ J := fun hx => hxK (hJK hx)
  let P : Ideal R := Ideal.span {x}
  have hP (L : Ideal R) : P ≤ L ↔ x ∈ L := by
    simp [P, Ideal.span_le]
  have hq : P.map (Ideal.Quotient.mk J) = I.map (Ideal.Quotient.mk J) := by
    apply (h.le_iff_eq ?_).mp (Ideal.map_mono ((hP I).mpr hxI))
    intro hb
    apply hxJ
    apply (hP J).mp
    simpa only [Ideal.mk_ker] using (Ideal.map_eq_bot_iff_le_ker _).mp hb
  have hforce {L : Ideal R} (hJL : J ≤ L) (hxL : x ∈ L) : I ≤ L := by
    have hm : I.map (Ideal.Quotient.mk J) ≤ L.map (Ideal.Quotient.mk J) :=
      hq ▸ Ideal.map_mono ((hP L).mpr hxL)
    have hh := Ideal.map_le_iff_le_comap.mp hm
    rwa [Ideal.comap_map_mk hJL] at hh
  let T : Set (Ideal R) := {L | x ∉ L}
  obtain ⟨M, hKM, hM⟩ := zorn_le_nonempty₀ T (by
    intro c hc hd A hA
    refine ⟨sSup c, ?_, fun L hL => le_sSup hL⟩
    intro hx
    obtain ⟨L, hL, hxL⟩ := (Submodule.mem_sSup_of_directed ⟨A, hA⟩ hd.directedOn).mp hx
    exact (hc hL) hxL) K hxK
  refine ⟨M, hKM, ⟨fun hIM => hM.1 (hIM hxI), ?_⟩⟩
  intro L hL hML
  exact hM.2 (fun hxL => hL (hforce (hJK.trans (hKM.trans hML)) hxL)) hML

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_294690.main := by
  intro R _ I _
  let S : Set (Ideal R) := {J | IsAtom (I.map (Ideal.Quotient.mk J))}
  change (∃! J : Ideal R, Maximal (fun K : Ideal R => ¬ I ≤ K) J) ↔
    S.Nonempty ∧ ¬ I ≤ sSup S
  have havoid {J : Ideal R} (hJ : J ∈ S) : ¬ I ≤ J := by
    change IsAtom (I.map (Ideal.Quotient.mk J)) at hJ
    exact fun h => hJ.ne_bot (Ideal.map_mk_eq_bot_of_le h)
  constructor
  · rintro ⟨M, hM, hu⟩
    refine ⟨⟨M, OMA.atom_of_ideal_maximal_avoiding hM⟩, ?_⟩
    have hS : sSup S ≤ M := sSup_le fun J hJ => by
      obtain ⟨L, hJL, hL⟩ := OMA.exists_ideal_maximal_avoiding_of_atom hJ le_rfl (havoid hJ)
      simpa only [hu L hL] using hJL
    exact fun h => hM.1 (h.trans hS)
  · rintro ⟨⟨J, hJ⟩, hs⟩
    obtain ⟨M, hSM, hM⟩ := OMA.exists_ideal_maximal_avoiding_of_atom hJ (le_sSup hJ) hs
    refine ⟨M, hM, fun L hL => ?_⟩
    have hLS : L ≤ sSup S := le_sSup (OMA.atom_of_ideal_maximal_avoiding hL : L ∈ S)
    have hLM := hLS.trans hSM
    exact le_antisymm hLM (hL.2 hM.1 hLM)
