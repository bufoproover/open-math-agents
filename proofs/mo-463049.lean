import OMAStatements.S_mo_463049

open OMA.S_mo_463049
open scoped BigOperators

lemma OMA.sameOrbitCard {K L Z : Type*} [Group K] [Group L]
    [MulAction K Z] [MulAction L Z] (q : K → L) (hq : Function.Surjective q)
    (h : ∀ (k : K) (z : Z), q k • z = k • z) :
    Nat.card (MulAction.orbitRel.Quotient K Z) = Nat.card (MulAction.orbitRel.Quotient L Z) := by
  have e : MulAction.orbitRel K Z = MulAction.orbitRel L Z := by
    apply Setoid.ext
    intro a b
    change (∃ k : K, k • b = a) ↔ (∃ l : L, l • b = a)
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨q k, (h k b).trans hk⟩
    · rintro ⟨l, hl⟩
      obtain ⟨k, rfl⟩ := hq l
      exact ⟨k, (h k b).symm.trans hl⟩
  exact congrArg (fun s : Setoid Z => Nat.card (Quotient s)) e

theorem OMA.solution : type_of% @OMA.S_mo_463049.main := by
  intro G H X Y _ _ _ _ _ _ P hP
  classical
  let A := PermImage G X
  let B := PermImage H Y
  let Z := {f : X → Y // P f}
  let q : G × H → A × B := fun k =>
    ((MulAction.toPermHom G X).rangeRestrict k.1, (MulAction.toPermHom H Y).rangeRestrict k.2)
  have hq : Function.Surjective q := by
    rintro ⟨⟨a, g, rfl⟩, ⟨b, h, rfl⟩⟩
    exact ⟨(g, h), rfl⟩
  letI : MulAction A X := MulAction.compHom X (MulAction.toPermHom G X).range.subtype
  letI : MulAction B Y := MulAction.compHom Y (MulAction.toPermHom H Y).range.subtype
  have hc (k : G × H) (f : X → Y) : relabel (q k).1 (q k).2 f = relabel k.1 k.2 f := rfl
  have hP' (a : A) (b : B) (f : X → Y) (hf : P f) : P (relabel a b f) := by
    obtain ⟨k, hk⟩ := hq (a, b)
    have he := congrArg (fun p : A × B => relabel p.1 p.2 f) hk
    exact he ▸ ((hc k f).symm ▸ hP k.1 k.2 f hf)
  letI : MulAction (G × H) Z := admissibleAction P hP
  letI : MulAction (A × B) Z := admissibleAction P hP'
  have ho := OMA.sameOrbitCard q hq (fun k (z : Z) => Subtype.ext (hc k z.val))
  letI : Fintype (A × B) := Fintype.ofFinite _
  let Q := MulAction.orbitRel.Quotient (A × B) Z
  letI : Fintype Q := Fintype.ofFinite _
  letI (k : A × B) : Fintype (MulAction.fixedBy Z k) := Fintype.ofFinite _
  have hfixed (k : A × B) : Fintype.card (MulAction.fixedBy Z k) =
      Nat.card {f : X → Y // P f ∧ ∀ x, f (k.1.val x) = k.2.val (f x)} := by
    rw [← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    refine ⟨fun f => ⟨f.val.val, f.val.2, ?_⟩, fun f => ⟨⟨f, f.2.1⟩, ?_⟩,
      fun _ => rfl, fun _ => rfl⟩
    · intro x
      have hh := congrFun (congrArg Subtype.val (show k • f.val = f.val from f.2)) (k.1.val x)
      change k.2.val (f.val.val (k.1.val.symm (k.1.val x))) = f.val.val (k.1.val x) at hh
      simpa only [Equiv.symm_apply_apply] using hh.symm
    · apply Subtype.ext
      funext x
      change k.2.val (f.val (k.1.val.symm x)) = f.val x
      simpa only [Equiv.apply_symm_apply] using (f.2.2 (k.1.val.symm x)).symm
  change Nat.card (MulAction.orbitRel.Quotient (G × H) Z) =
    (∑ k : A × B, Nat.card {f : X → Y // P f ∧ ∀ x, f (k.1.val x) = k.2.val (f x)}) / Nat.card (A × B)
  rw [ho, Nat.card_eq_fintype_card (α := Q), Nat.card_eq_fintype_card (α := A × B),
    ← Finset.sum_congr rfl (fun k _ => hfixed k),
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (A × B) Z,
    Nat.mul_div_cancel _ (Fintype.card_pos_iff.mpr ⟨1⟩)]
