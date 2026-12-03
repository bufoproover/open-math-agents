import OMAStatements.S_mo_432486

namespace OMA.S_mo_432486

open FirstOrder FirstOrder.Language
open scoped FirstOrder.Ring
universe u

abbrev J := jointLanguage.Term ℕ
abbrev vx : J := Term.var 0
abbrev vy : J := Term.var 1
abbrev jf : jointLanguage.Functions 2 := Sum.inl ⟨rfl⟩
def jt (x y : J) : J := Term.func jf ![x, y]
abbrev rIn : Language.ring.LHom jointLanguage := LHom.sumInr
abbrev xIn : expLanguage.LHom jointLanguage := LHom.sumInl
abbrev topT : J := jt vx vx
abbrev lawA : Equation jointLanguage := (jt vx (jt vy vy), vx)
abbrev lawB : Equation jointLanguage := (jt vx (jt vx vy), jt vy (jt vy vx))
def enc (e : Equation Language.ring) : Equation jointLanguage :=
  (topT, jt (rIn.onTerm e.1) (rIn.onTerm e.2))
def unpack : Set (Equation jointLanguage) :=
  {q | q = lawA ∨ q = lawB ∨ ∃ e ∈ commRingIdentities.{u}, q = enc e}

@[local simp] lemma onlyVar (n : ℕ) : expOnly (Term.var n) := by
  intro k f
  simp [Term.listEncode]

@[local simp] lemma onlyJt {x y : J} (hx : expOnly x) (hy : expOnly y) :
    expOnly (jt x y) := by
  intro k f h
  rw [jt, Term.listEncode, List.mem_cons] at h
  rcases h with h | h
  · have h' := congrArg (fun a : ℕ ⊕ (Sigma jointLanguage.Functions) =>
      a.elim (fun _ => false) (fun a => a.2.elim (fun _ => false) (fun _ => true))) h
    cases h'
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
    fin_cases i
    · exact hx k f (by simpa using hi)
    · exact hy k f (by simpa using hi)

lemma unpack_only (q : Equation jointLanguage) (hq : q ∈ unpack.{u}) : expOnly q.1 := by
  change q = lawA ∨ q = lawB ∨ ∃ e ∈ commRingIdentities.{u}, q = enc e at hq
  rcases hq with rfl | rfl | ⟨e, _, rfl⟩
  · change expOnly (jt vx (jt vy vy))
    simp
  · change expOnly (jt vx (jt vx vy))
    simp
  · change expOnly (jt vx vx)
    simp

abbrev jop {A : Type*} [jointLanguage.Structure A] (a b : A) : A :=
  Structure.funMap jf ![a, b]

@[local simp] lemma evJt {A : Type*} [jointLanguage.Structure A] (v : ℕ → A) (x y : J) :
    (jt x y).realize v = jop (x.realize v) (y.realize v) := by
  rw [jt, Term.realize]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma force_identities : commRingIdentities.{u} ⊆ ringConsequences.{u} unpack.{u} := by
  intro e he A _ S
  change (∀ q : Equation expLanguage, holdsEquation natExpStructure q →
      holdsEquation (@LHom.reduct _ _ xIn A S) q) →
    (∀ q ∈ unpack.{u}, holdsEquation S q) → holdsEquation (@LHom.reduct _ _ rIn A S) e
  intro _ hS v
  let : jointLanguage.Structure A := S
  let : Language.ring.Structure A := rIn.reduct A
  have hA (a b : A) : jop a (jop b b) = a := by
    simpa [lawA, Term.realize_var] using
      (hS lawA (Or.inl rfl) (fun n => if n = 0 then a else b))
  have hB (a b : A) : jop a (jop a b) = jop b (jop b a) := by
    simpa [lawB, Term.realize_var] using
      (hS lawB (Or.inr (Or.inl rfl)) (fun n => if n = 0 then a else b))
  have he' : (e.2, e.1) ∈ commRingIdentities.{u} := by
    intro R _ w
    exact (he R w).symm
  have h (q : Equation Language.ring) (hq : q ∈ commRingIdentities.{u}) :
      jop (v 0) (v 0) = jop (q.1.realize v) (q.2.realize v) := by
    simpa [enc, Term.realize_var, LHom.realize_onTerm] using
      (hS (enc q) (Or.inr (Or.inr ⟨q, hq, rfl⟩)) v)
  have hrev : jop (v 0) (v 0) = jop (e.2.realize v) (e.1.realize v) := h _ he'
  have hh := hB (e.1.realize v) (e.2.realize v)
  rw [← h e he, ← hrev] at hh
  simpa only [hA] using hh

abbrev FC (A : Type u) := {s : Set A // s.Finite ∨ sᶜ.Finite}

def fcOp {A : Type u} (a b : FC A) : FC A :=
  ⟨a.val ∪ b.valᶜ, by
    rcases a.property with ha | ha
    · rcases b.property with hb | hb
      · exact Or.inr (hb.subset (by intro i hi; by_contra hn; exact hi (Or.inr hn)))
      · exact Or.inl (ha.union hb)
    · exact Or.inr (ha.subset (by intro i hi h; exact hi (Or.inl h)))⟩

lemma cardFC (A : Type u) [Infinite A] : Nonempty (A ≃ FC A) := by
  classical
  let g : Finset A ⊕ Finset A → FC A := Sum.elim
    (fun s => ⟨↑s, Or.inl s.finite_toSet⟩) (fun s => ⟨(↑s : Set A)ᶜ, Or.inr (by simp)⟩)
  have hg : Function.Surjective g := by
    rintro ⟨s, hs | hs⟩
    · exact ⟨Sum.inl hs.toFinset, Subtype.ext hs.coe_toFinset⟩
    · exact ⟨Sum.inr hs.toFinset, Subtype.ext (by change (↑hs.toFinset : Set A)ᶜ = s; simp)⟩
  apply Cardinal.eq.mp
  apply le_antisymm
  · apply Cardinal.mk_le_of_injective (f := fun a : A => (⟨{a}, Or.inl (Set.finite_singleton a)⟩ : FC A))
    intro a b h
    exact Set.singleton_injective (congrArg Subtype.val h)
  · calc
      Cardinal.mk (FC A) ≤ Cardinal.mk (Finset A ⊕ Finset A) := Cardinal.mk_le_of_surjective hg
      _ = Cardinal.mk A := by
        rw [Cardinal.mk_sum, Cardinal.mk_finset_of_infinite, Cardinal.lift_id, Cardinal.add_mk_eq_self]

abbrev mkExp {A : Type u} (p : A → A → A) : expLanguage.Structure A where
  funMap := fun {n} f v =>
    let h : n = 2 := (show PLift (n = 2) from f).down
    p (v (Fin.cast h.symm 0)) (v (Fin.cast h.symm 1))
  RelMap := fun _ _ => False

lemma exp_models {A : Type u} (d : A ≃ FC A) (q : Equation expLanguage)
    (hq : holdsEquation natExpStructure q) :
    holdsEquation (mkExp (fun a b => d.symm (fcOp (d a) (d b)))) q := by
  classical
  let p (a b : A) := d.symm (fcOp (d a) (d b))
  let probe (i : A) (a : A) : ℕ := if i ∈ (d a).val then 1 else 0
  have hprobe (i a b : A) : probe i (p a b) = probe i a ^ probe i b := by
    by_cases ha : i ∈ (d a).val <;> by_cases hb : i ∈ (d b).val <;> simp [probe, p, fcOp, ha, hb]
  intro v
  have eval (i : A) (t : expLanguage.Term ℕ) :
      probe i (@Term.realize _ A (mkExp p) _ v t) =
        @Term.realize _ ℕ natExpStructure _ (fun n => probe i (v n)) t := by
    induction t with
    | var => rfl
    | @func n f ts ih =>
      have hf : n = 2 := (show PLift (n = 2) from f).down
      subst n
      change probe i (p (@Term.realize _ A (mkExp p) _ v (ts 0))
        (@Term.realize _ A (mkExp p) _ v (ts 1))) = _
      rw [hprobe, ih, ih] <;> rfl
  apply d.injective
  apply Subtype.ext
  ext i
  have hi := (eval i q.1).trans ((hq (fun n => probe i (v n))).trans (eval i q.2).symm)
  dsimp only [probe] at hi
  by_cases h₁ : i ∈ (d (@Term.realize _ A (mkExp p) _ v q.1)).val <;>
    by_cases h₂ : i ∈ (d (@Term.realize _ A (mkExp p) _ v q.2)).val <;>
    simp_all

lemma models_unpack (A : Type u) [CommRing A] (d : A ≃ FC A) :
    letI : expLanguage.Structure A := mkExp (fun a b => d.symm (fcOp (d a) (d b)))
    letI := FirstOrder.Ring.compatibleRingOfRing A
    ∀ q ∈ unpack.{u}, holdsEquation (inferInstance : jointLanguage.Structure A) q := by
  let p (a b : A) := d.symm (fcOp (d a) (d b))
  let : expLanguage.Structure A := mkExp p
  let := FirstOrder.Ring.compatibleRingOfRing A
  have hp (a b : A) : jop a b = p a b := rfl
  have ha (a b : A) : p a (p b b) = a := by
    apply d.injective
    apply Subtype.ext
    ext i
    simp only [p, Equiv.apply_symm_apply, fcOp, Set.mem_union, Set.mem_compl_iff]
    tauto
  have hb (a b : A) : p a (p a b) = p b (p b a) := by
    apply d.injective
    apply Subtype.ext
    ext i
    simp only [p, Equiv.apply_symm_apply, fcOp, Set.mem_union, Set.mem_compl_iff]
    tauto
  have hc (a b : A) : p a a = p b b := by
    apply d.injective
    apply Subtype.ext
    ext i
    simp [p, fcOp]
  intro q hq v
  change q = lawA ∨ q = lawB ∨ ∃ e ∈ commRingIdentities.{u}, q = enc e at hq
  rcases hq with rfl | rfl | ⟨e, he, rfl⟩
  · simpa [lawA, hp, Term.realize_var] using ha (v 0) (v 1)
  · simpa [lawB, hp, Term.realize_var] using hb (v 0) (v 1)
  · have hh := he A v
    change e.1.realize v = e.2.realize v at hh
    change topT.realize v = (jt (rIn.onTerm e.1) (rIn.onTerm e.2)).realize v
    simpa [hp, hh] using hc (v 0) (e.2.realize v)

lemma fst_realize {A B : Type u} [CommRing A] [CommRing B]
    (t : Language.ring.Term ℕ) (v : ℕ → A × B) :
    letI := FirstOrder.Ring.compatibleRingOfRing A
    letI := FirstOrder.Ring.compatibleRingOfRing (A × B)
    (t.realize v).1 = t.realize (fun n => (v n).1) := by
  let := FirstOrder.Ring.compatibleRingOfRing A
  let := FirstOrder.Ring.compatibleRingOfRing (A × B)
  change (t.realize v).1 = t.realize (fun n => (v n).1)
  induction t with
  | var => rfl
  | @func n f ts ih =>
    change ringFunc n at f
    cases f <;> simp [Term.realize, ih]

lemma no_extra : ringConsequences.{u} unpack.{u} ⊆ commRingIdentities.{u} := by
  intro e he R _ v
  let B := ULift.{u} ℤ
  let A := R × B
  have : Infinite A := Infinite.of_injective (fun b : B => (0, b)) (fun _ _ h => congrArg Prod.snd h)
  obtain ⟨d⟩ := cardFC A
  let : expLanguage.Structure A := mkExp (fun a b => d.symm (fcOp (d a) (d b)))
  let := FirstOrder.Ring.compatibleRingOfRing A
  have h : holdsEquation (inferInstance : Language.ring.Structure A) e := by
    exact he A ⟨0⟩ inferInstance (exp_models d) (models_unpack A d)
  let w : ℕ → A := fun n => (v n, 0)
  have h' := congrArg Prod.fst (h w)
  exact (fst_realize e.1 w).symm.trans (h'.trans (fst_realize e.2 w))

end OMA.S_mo_432486

open OMA.S_mo_432486

theorem OMA.solution : type_of% @OMA.S_mo_432486.main := by
  exact ⟨unpack, unpack_only, Set.Subset.antisymm no_extra force_identities⟩
