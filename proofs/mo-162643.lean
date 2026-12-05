import OMAStatements.S_mo_162643

namespace Src.S_mo_162643

def Claim : Prop :=
    ∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G), H < K → K < ⊤ →
    (∀ S : Subgroup G, H < S → S < ⊤ → S = K) →
    (∃ φ : (K ⧸ (H.subgroupOf K).normalCore) ≃* (G ⧸ K.normalCore),
      ((H.subgroupOf K).map (QuotientGroup.mk' (H.subgroupOf K).normalCore)).map φ.toMonoidHom =
        K.map (QuotientGroup.mk' K.normalCore)) →
    ¬ IsSimpleGroup G
end Src.S_mo_162643

theorem Task.claim_holds : Src.S_mo_162643.Claim := by
  intro G _ _ H K hHK hKlt htop huniq hex
  obtain ⟨φ, _⟩ := huniq
  have hnc_normal : K.normalCore.Normal := inferInstance
  rcases hex.eq_bot_or_eq_top_of_normal K.normalCore hnc_normal with hbot | htopcore
  · have hcod : Nat.card (G ⧸ K.normalCore) = Nat.card G := by
      rw [hbot]
      exact Nat.card_congr QuotientGroup.quotientBot.toEquiv
    have hdomle : Nat.card (K ⧸ (H.subgroupOf K).normalCore) ≤ Nat.card K :=
      Nat.card_le_card_of_surjective _
        (QuotientGroup.mk'_surjective (H.subgroupOf K).normalCore)
    have hcardiso : Nat.card (K ⧸ (H.subgroupOf K).normalCore) =
        Nat.card (G ⧸ K.normalCore) := Nat.card_congr φ.toEquiv
    have hKcardlt : Nat.card K < Nat.card G := by
      have hidx : 1 < K.index := K.one_lt_index_of_ne_top (ne_of_lt hKlt)
      have hpos : 0 < Nat.card K := Finite.card_pos
      have hlt : Nat.card K < Nat.card K * K.index :=
        lt_mul_of_one_lt_right hpos hidx
      rwa [K.card_mul_index] at hlt
    have hcontr : Nat.card G ≤ Nat.card K := by
      calc
        Nat.card G = Nat.card (G ⧸ K.normalCore) := hcod.symm
        _ = Nat.card (K ⧸ (H.subgroupOf K).normalCore) := hcardiso.symm
        _ ≤ Nat.card K := hdomle
    exact not_lt_of_ge hcontr hKcardlt
  · have hle := K.normalCore_le
    rw [htopcore] at hle
    exact hKlt.ne (top_le_iff.mp hle)

theorem OMA.solution : type_of% @OMA.S_mo_162643.main := Task.claim_holds
