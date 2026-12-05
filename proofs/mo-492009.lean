import OMAStatements.S_mo_492009

namespace OMA.S_mo_492009
open FirstOrder.Language Filter

noncomputable def tower : ℕ → ZFSet.{0}
  | 0 => ∅
  | n+1 => (tower n).powerset

lemma tower_mono {i j : ℕ} (h : i ≤ j) : tower i ⊆ tower j := by
  have step : ∀ n, tower n ⊆ tower (n+1) := by
    intro n
    induction n with
    | zero => simp [tower]
    | succ n ih =>
      intro a ha
      exact ZFSet.mem_powerset.mpr ((ZFSet.mem_powerset.mp ha).trans ih)
  induction h with
  | refl => exact fun _ h => h
  | step h ih => exact ih.trans (step _)

abbrev Large (N : ℕ) := ↥(tower (N+1))

lemma tower_mem {i N : ℕ} (h : i ≤ N) : tower i ∈ tower (N+1) :=
  ZFSet.mem_powerset.mpr (tower_mono h)

lemma below {N : ℕ} (x : Large N) {y : ZFSet.{0}} (hy : y ∈ x.val) :
    y ∈ tower (N+1) :=
  tower_mono (Nat.le_succ N) ((ZFSet.mem_powerset.mp x.property) hy)

instance (N : ℕ) : Finite (Large N) := by
  have f (n : ℕ) : Finite ↥(tower n) := by
    induction n with
    | zero =>
      change Finite ↥((∅ : ZFSet.{0}).toSet)
      have e : (∅ : ZFSet.{0}).toSet = ∅ := by
        ext x
        change x ∈ (∅ : ZFSet.{0}) ↔ x ∈ (∅ : Set ZFSet.{0})
        simp
      rw [e]
      exact (Set.finite_empty (α := ZFSet.{0})).to_subtype
    | succ n ih =>
      exact @Finite.of_injective _ _ ((Set.finite_coe_iff.mp ih).powerset.to_subtype)
        (ZFSet.powersetEquiv (tower n)) (ZFSet.powersetEquiv (tower n)).injective
  exact f (N+1)

noncomputable def Stage (N : ℕ) : Type := Shrink (Large N)
noncomputable def enc (N : ℕ) : Large N ≃ Stage N := equivShrink _

def elem {N : ℕ} (x y : Stage N) : Prop := ((enc N).symm x).val ∈ ((enc N).symm y).val

noncomputable def stagePoint {i N : ℕ} (h : i ≤ N) : Stage N := enc N ⟨tower i, tower_mem h⟩

instance (N : ℕ) : Nonempty (Stage N) := ⟨stagePoint (Nat.zero_le N)⟩
instance (N : ℕ) : Finite (Stage N) := Finite.of_injective (enc N).symm (enc N).symm.injective
instance (N : ℕ) : lang.Structure (Stage N) := membershipStructure elem

lemma stage_ext (N : ℕ) (a b : Stage N) (h : ∀ z, elem z a ↔ elem z b) : a = b := by
  apply (enc N).symm.injective
  apply Subtype.ext
  ext y
  have h' (hy : y ∈ tower (N+1)) := h (enc N ⟨y, hy⟩)
  simp only [elem, Equiv.symm_apply_apply] at h'
  exact ⟨fun hy => (h' (below ((enc N).symm a) hy)).mp hy,
    fun hy => (h' (below ((enc N).symm b) hy)).mpr hy⟩

@[local simp] lemma val_point {i N : ℕ} (h : i ≤ N) : ((enc N).symm (stagePoint h)).val = tower i :=
  congrArg Subtype.val ((enc N).symm_apply_apply _)

lemma stage_level {N n : ℕ} (h : n ≤ N) : atLevel elem n (stagePoint h) := by
  induction n with
  | zero => simp [atLevel, elem, tower]
  | succ n ih =>
    have hn : n ≤ N := (Nat.le_succ n).trans h
    refine ⟨stagePoint hn, ih hn, fun y => ?_⟩
    simp only [elem, val_point, tower, ZFSet.mem_powerset]
    exact ⟨fun h _ ht => h ht, fun h t ht => by
      simpa only [Equiv.symm_apply_apply] using h (enc N ⟨t, below ((enc N).symm y) ht⟩)
        (by simpa only [Equiv.symm_apply_apply] using ht)⟩

lemma stage_sep {N n : ℕ} (h : n ≤ N) (P : Stage N → Stage N → Prop) :
    ∃ x s, atLevel elem n x ∧ ∀ y, elem y s ↔ elem y x ∧ P y x := by
  let x := stagePoint h
  let s := ZFSet.sep (fun y => ∃ hy : y ∈ tower (N+1), P (enc N ⟨y, hy⟩) x) (tower n)
  have hs : s ∈ tower (N+1) := ZFSet.mem_powerset.mpr (ZFSet.sep_subset.trans (tower_mono h))
  refine ⟨x, enc N ⟨s, hs⟩, stage_level h, fun y => ?_⟩
  rw [elem, elem, Equiv.symm_apply_apply, val_point, ZFSet.mem_sep]
  exact and_congr_right fun _ => by simp

lemma stage_inf {N : ℕ} (P : Stage N → Prop) (R : Stage N → Stage N → Prop)
    (hir : ∀ a, ¬ R a a) (ht : ∀ a b c, R a b → R b c → R a c)
    (hs : ∀ a, P a → ∃ b, P b ∧ R a b) :
    ∃ x, ∀ y, elem y x ↔ P y ∧ y ≠ x := by
  let S (a b : Stage N) := R b a
  letI : Std.Irrefl S := ⟨hir⟩
  letI : IsTrans (Stage N) S := ⟨fun a b c hab hbc => ht c b a hbc hab⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl S
  have hn (a : Stage N) : ¬ P a := by
    induction a using wf.induction with
    | h a ih =>
      intro ha
      obtain ⟨b, hb, hab⟩ := hs a ha
      exact ih b hab hb
  exact ⟨stagePoint (Nat.zero_le N), fun y => by simp [elem, tower, hn y]⟩

abbrev Seq := ∀ i, Stage i
abbrev Up (u : Ultrafilter ℕ) := (u : Filter ℕ).Product Stage
abbrev point (u : Ultrafilter ℕ) (x : Seq) : Up u :=
  Quotient.mk ((u : Filter ℕ).productSetoid Stage) x

def uElem (u : Ultrafilter ℕ) (x y : Up u) : Prop :=
  Structure.RelMap (L := lang) MemRel.mem ![x, y]

lemma recover_structure (u : Ultrafilter ℕ) :
    membershipStructure (uElem u) = (inferInstance : lang.Structure (Up u)) := by
  suffices ∀ s : lang.Structure (Up u),
    membershipStructure (fun x y => @Structure.RelMap lang (Up u) s 2 MemRel.mem ![x, y]) = s
    from this _
  rintro ⟨f, r⟩
  unfold membershipStructure
  congr 1
  · funext n b
    exact Empty.elim b
  · funext n b xs
    cases b
    change r MemRel.mem ![xs 0, xs 1] = r MemRel.mem xs
    congr 1
    funext i
    fin_cases i <;> rfl

def Tr (u : Ultrafilter ℕ) (p : Prop) (q : ℕ → Prop) : Prop :=
  p ↔ ∀ᶠ i in (u : Filter ℕ), q i

section
variable {u : Ultrafilter ℕ} {p r : Prop} {q s : ℕ → Prop}

lemma tr_mem (x y : Seq) : Tr u (uElem u (point u x) (point u y)) (fun i => elem (x i) (y i)) := by
  have h : ![point u x, point u y] = fun i => point u (![x,y] i) := by
    funext i
    fin_cases i <;> rfl
  unfold Tr uElem
  rw [h]
  exact relMap_quotient_mk' (L := lang) ((u : Filter ℕ).productSetoid Stage) MemRel.mem ![x,y]

lemma tr_eq (x y : Seq) : Tr u (point u x = point u y) (fun i => x i = y i) :=
  Quotient.eq''

lemma tr_not (h : Tr u p q) : Tr u (¬ p) (fun i => ¬ q i) :=
  h.not.trans Ultrafilter.eventually_not.symm

lemma tr_and (h : Tr u p q) (h' : Tr u r s) : Tr u (p ∧ r) (fun i => q i ∧ s i) :=
  (and_congr h h').trans Filter.eventually_and.symm

lemma tr_imp (h : Tr u p q) (h' : Tr u r s) : Tr u (p → r) (fun i => q i → s i) :=
  (imp_congr h h').trans Ultrafilter.eventually_imp.symm

lemma tr_iff (h : Tr u p q) (h' : Tr u r s) : Tr u (p ↔ r) (fun i => q i ↔ s i) := by
  simp only [iff_iff_implies_and_implies]
  exact tr_and (tr_imp h h') (tr_imp h' h)

lemma tr_all {P : Up u → Prop} {Q : ∀ i, Stage i → Prop}
    (h : ∀ a : Seq, Tr u (P (point u a)) (fun i => Q i (a i))) :
    Tr u (∀ a, P a) (fun i => ∀ a, Q i a) := by
  classical
  constructor
  · intro hp
    by_contra hn
    have hb := Ultrafilter.eventually_not.mpr hn
    let a (i : ℕ) : Stage i := Classical.epsilon fun a => ¬ Q i a
    have he : ∀ᶠ i in (u : Filter ℕ), ¬ Q i (a i) :=
      hb.mono fun i hi => Classical.epsilon_spec (not_forall.mp hi)
    exact (Ultrafilter.eventually_not.mp he) ((h a).mp (hp (point u a)))
  · intro hp a
    obtain ⟨a, rfl⟩ := Quotient.exists_rep a
    exact (h a).mpr (hp.mono fun i hi => hi (a i))

lemma tr_ex {P : Up u → Prop} {Q : ∀ i, Stage i → Prop}
    (h : ∀ a : Seq, Tr u (P (point u a)) (fun i => Q i (a i))) :
    Tr u (∃ a, P a) (fun i => ∃ a, Q i a) := by
  simp only [← not_forall_not]
  exact tr_not (tr_all fun a => tr_not (h a))

lemma tr_level (n : ℕ) (x : Seq) :
    Tr u (atLevel (uElem u) n (point u x)) (fun i => atLevel elem n (x i)) := by
  induction n generalizing x with
  | zero => exact tr_all fun y => tr_not (tr_mem y x)
  | succ n ih =>
    exact tr_ex fun z => tr_and (ih z) (tr_all fun y => tr_iff (tr_mem y x)
      (tr_all fun t => tr_imp (tr_mem t y) (tr_mem t z)))

lemma tr_formula {α : Type} (φ : lang.Formula α) (v : α → Seq) :
    Tr u (φ.Realize (fun j => point u (v j))) (fun i => φ.Realize (fun j => v j i)) :=
  Ultraproduct.realize_formula_cast (u := u) φ v

lemma tr_args (φ : lang.Formula ℕ) (v : ℕ → Seq) (a b : Seq) :
    Tr u (φ.Realize (args (point u a) (point u b) (fun j => point u (v j))))
      (fun i => φ.Realize (args (a i) (b i) (fun j => v j i))) := by
  have hl : (fun j => point u (args a b v j)) =
      args (point u a) (point u b) (fun j => point u (v j)) := by
    funext j
    match j with
    | 0 | 1 | _+2 => rfl
  have hr (i : ℕ) : (fun j => args a b v j i) = args (a i) (b i) (fun j => v j i) := by
    funext j
    match j with
    | 0 | 1 | _+2 => rfl
  simpa only [hl, hr] using (tr_formula (u := u) φ (args a b v))

end

lemma up_models (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) : ModelsConstruction (uElem u) := by
  unfold ModelsConstruction
  dsimp only
  rw [recover_structure]
  refine ⟨?_, ?_, ?_⟩
  · exact (tr_all fun a => tr_all fun b => tr_imp
      (tr_all fun z => tr_iff (tr_mem z a) (tr_mem z b)) (tr_eq a b)).mpr
      (Eventually.of_forall stage_ext)
  · intro n φ v
    classical
    have hv (j : ℕ) : ∃ a : Seq, point u a = v j := Quotient.exists_rep (v j)
    choose w hw using hv
    rw [← funext hw]
    have H : Tr u
        (∃ x s, atLevel (uElem u) n x ∧ ∀ y, uElem u y s ↔ uElem u y x ∧
          φ.Realize (args y x (fun j => point u (w j))))
        (fun i => ∃ x s, atLevel elem n x ∧ ∀ y, elem y s ↔ elem y x ∧
          φ.Realize (args y x (fun j => w j i))) := by
      exact tr_ex fun x => tr_ex fun s => tr_and (tr_level n x) (tr_all fun y =>
        tr_iff (tr_mem y s) (tr_and (tr_mem y x) (tr_args φ w y x)))
    have he : ∀ᶠ i in (u : Filter ℕ), n ≤ i := hu (eventually_ge_atTop n)
    exact H.mpr (he.mono fun i hi => stage_sep hi _)
  · intro φ ψ v
    classical
    have hv (j : ℕ) : ∃ a : Seq, point u a = v j := Quotient.exists_rep (v j)
    choose w hw using hv
    rw [← funext hw]
    let P (a : Up u) := φ.Realize (fun _ => a)
    let R (a b : Up u) := ψ.Realize (args a b (fun j => point u (w j)))
    let P' (i : ℕ) (a : Stage i) := φ.Realize (fun _ => a)
    let R' (i : ℕ) (a b : Stage i) := ψ.Realize (args a b (fun j => w j i))
    have hp (a : Seq) : Tr u (P (point u a)) (fun i => P' i (a i)) :=
      tr_formula φ (fun _ => a)
    have hr (a b : Seq) : Tr u (R (point u a) (point u b)) (fun i => R' i (a i) (b i)) :=
      tr_args ψ w a b
    have h₁ : Tr u (∀ a, ¬ R a a) (fun i => ∀ a, ¬ R' i a a) :=
      tr_all fun a => tr_not (hr a a)
    have h₂ : Tr u (∀ a b c, R a b → R b c → R a c)
        (fun i => ∀ a b c, R' i a b → R' i b c → R' i a c) :=
      tr_all fun a => tr_all fun b => tr_all fun c => tr_imp (hr a b) (tr_imp (hr b c) (hr a c))
    have h₃ : Tr u (∀ a, P a → ∃ b, P b ∧ R a b)
        (fun i => ∀ a, P' i a → ∃ b, P' i b ∧ R' i a b) :=
      tr_all fun a => tr_imp (hp a) (tr_ex fun b => tr_and (hp b) (hr a b))
    have h₄ : Tr u (∃ x, ∀ y, uElem u y x ↔ P y ∧ y ≠ x)
        (fun i => ∃ x, ∀ y, elem y x ↔ P' i y ∧ y ≠ x) :=
      tr_ex fun x => tr_all fun y => tr_iff (tr_mem y x) (tr_and (hp y) (tr_not (tr_eq y x)))
    exact (tr_imp h₁ (tr_imp h₂ (tr_imp h₃ h₄))).mpr (Eventually.of_forall fun i => stage_inf _ _)

end OMA.S_mo_492009

open OMA.S_mo_492009 Filter FirstOrder.Language

theorem OMA.solution : type_of% @OMA.S_mo_492009.main := by
  intro h
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  exact h ⟨Up u, uElem u, inferInstance, up_models u (Ultrafilter.of_le atTop)⟩