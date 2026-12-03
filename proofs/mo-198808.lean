import OMAStatements.S_mo_198808

open scoped BigOperators
open MulAction

namespace OMA.S_mo_198808

theorem selectedOrbitCard (G X : Type*) [Group G] [MulAction G X] [Finite G] [Finite X]
    (P : X → Prop) (hP : ∀ (g : G) (x : X), P x → P (g • x)) :
    actionGroupoidCardinality G X P = (1 / (Nat.card G : ℚ)) * (Nat.card (Subtype P) : ℚ) := by
  classical
  let Q := {q : Quotient (orbitRel G X) // ∃ x ∈ orbit G (Quotient.out q), P x}
  letI : Fintype Q := Fintype.ofFinite Q
  have hrep (q : Q) : P (Quotient.out q.1) := by
    obtain ⟨_, ⟨g, rfl⟩, hx⟩ := q.2
    simpa only [inv_smul_smul] using hP g⁻¹ (g • Quotient.out q.1) hx
  have hmk (q : Quotient (orbitRel G X)) (x : orbit G (Quotient.out q)) :
      Quotient.mk (orbitRel G X) x.1 = q :=
    (Quotient.sound x.2).trans (Quotient.out_eq q)
  let f : (Σ q : Q, orbit G (Quotient.out q.1)) → Subtype P :=
    fun z => ⟨z.2.1, by
      rcases mem_orbit_iff.mp z.2.2 with ⟨g, hg⟩
      rw [← hg]
      exact hP g _ (hrep z.1)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨q, x⟩ ⟨r, y⟩ h
      have hv : x.1 = y.1 := congrArg Subtype.val h
      have hqr : q = r := Subtype.ext ((hmk q.1 x).symm.trans ((congrArg (Quotient.mk (orbitRel G X)) hv).trans (hmk r.1 y)))
      subst r
      cases (Subtype.ext hv : x = y)
      rfl
    · intro x
      let q := Quotient.mk (orbitRel G X) x.1
      have hx : x.1 ∈ orbit G (Quotient.out q) := Quotient.exact (Quotient.out_eq q).symm
      exact ⟨⟨⟨q, x.1, hx, x.2⟩, ⟨x.1, hx⟩⟩, Subtype.ext rfl⟩
  have hc : Nat.card (Subtype P) = ∑ q : Q, Nat.card (orbit G (Quotient.out q.1)) := by
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma]
  change (∑ q : Q, 1 / (Nat.card (stabilizer G (Quotient.out q.1)) : ℚ)) = _
  rw [hc, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  let x := Quotient.out q.1
  have he : Nat.card (orbit G x) * Nat.card (stabilizer G x) = Nat.card G := by
    rw [← Nat.card_prod, Nat.card_congr (orbitProdStabilizerEquivGroup G x)]
  have he' : (Nat.card (orbit G x) : ℚ) * (Nat.card (stabilizer G x) : ℚ) = (Nat.card G : ℚ) := by
    exact_mod_cast he
  have hk : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
  have hs : (Nat.card (stabilizer G x) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := stabilizer G x)).ne'
  change 1 / (Nat.card (stabilizer G x) : ℚ) = (1 / (Nat.card G : ℚ)) * (Nat.card (orbit G x) : ℚ)
  apply (div_eq_iff hs).2
  rw [mul_assoc, he', div_mul_cancel₀ _ hk]

theorem fixedGradeInvariant {n : ℕ} (X : Type*) [MulAction (Equiv.Perm (Fin n)) X]
    (a : ℕ →₀ ℕ) :
    let G := Equiv.Perm (Fin n)
    letI : MulAction G G := MulAction.compHom G (MulAut.conj : G →* MulAut G)
    letI : SMul G (G × X) := (inferInstance : MulAction G (G × X)).toSMul
    ∀ (g : G) (p : G × X),
      (p.2 ∈ fixedBy X p.1 ∧ cycleCounts p.1 = a) →
      ((g • p).2 ∈ fixedBy X (g • p).1 ∧ cycleCounts (g • p).1 = a) := by
  intro G g p hp
  rcases p with ⟨s, x⟩
  rcases hp with ⟨hx, hs⟩
  change s • x = x at hx
  change cycleCounts s = a at hs
  change ((g * s * g⁻¹) • (g • x) = g • x) ∧ cycleCounts (g * s * g⁻¹) = a
  refine ⟨?_, ?_⟩
  · rw [mul_smul, mul_smul, inv_smul_smul g x, hx]
  · have hc : IsConj s (g * s * g⁻¹) := isConj_iff.mpr ⟨g, rfl⟩
    have hpart := Equiv.Perm.partition_eq_of_isConj.mp hc
    simpa only [cycleCounts, ← hpart] using hs

end OMA.S_mo_198808

open OMA.S_mo_198808

theorem OMA.solution : type_of% @OMA.S_mo_198808.main := by
  intro F _ _
  apply MvPowerSeries.ext
  intro a
  let n := Finsupp.weight (fun j : ℕ => j + 1) a
  let G := Equiv.Perm (Fin n)
  letI : MulAction G G := MulAction.compHom G (MulAut.conj : G →* MulAut G)
  let P : G × F n → Prop := fun p => p.2 ∈ fixedBy (F n) p.1 ∧ cycleCounts p.1 = a
  let S := {s : G // cycleCounts s = a}
  letI : Fintype S := Fintype.ofFinite S
  change actionGroupoidCardinality G (G × F n) P = (1 / (Nat.factorial n : ℚ)) *
    ∑ s : S, (Nat.card (fixedBy (F n) s.1) : ℚ)
  rw [selectedOrbitCard G (G × F n) P (fixedGradeInvariant (n := n) (F n) a)]
  have hg : Nat.card G = Nat.factorial n := by
    change Nat.card (Equiv.Perm (Fin n)) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  let e : Subtype P ≃ (Σ s : S, fixedBy (F n) s.1) :=
    { toFun := fun ⟨⟨s, x⟩, hx, hs⟩ => ⟨⟨s, hs⟩, ⟨x, hx⟩⟩
      invFun := fun ⟨⟨s, hs⟩, ⟨x, hx⟩⟩ => ⟨(s, x), hx, hs⟩
      left_inv := by rintro ⟨⟨s, x⟩, hx, hs⟩; rfl
      right_inv := by rintro ⟨⟨s, hs⟩, ⟨x, hx⟩⟩; rfl }
  rw [hg, Nat.card_congr e, Nat.card_sigma, Nat.cast_sum]