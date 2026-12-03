import OMAStatements.S_mo_241827

namespace OMA.S_mo_241827

universe u

structure Core (A : Type u) where
  M : ∀ t : SimpleType, Set (N A t)
  closed : ClosedUnderApplication M
  k : ∀ σ τ : SimpleType,
    (fun (x : N A σ) (_ : N A τ) => x) ∈ M (arr σ (arr τ σ))
  s : ∀ σ τ υ : SimpleType,
    (fun (f : N A σ → N A τ → N A υ) (g : N A σ → N A τ)
        (x : N A σ) => f x (g x)) ∈ M (arr (arr σ (arr τ υ)) (arr (arr σ τ) (arr σ υ)))
  bij : ∀ σ τ, Function.Bijective (restriction M closed σ τ)

namespace Core

variable {A : Type u} (C : Core A)

abbrev F (t : SimpleType) := ↥(C.M t)

lemma ap {σ τ : SimpleType} {f : N A σ → N A τ} (hf : f ∈ C.M (arr σ τ))
    {x : N A σ} (hx : x ∈ C.M σ) : f x ∈ C.M τ := C.closed σ τ f hf hx

lemma absConst (σ : SimpleType) {τ : SimpleType} {x : N A τ} (hx : x ∈ C.M τ) :
    (fun _ : N A σ => x) ∈ C.M (arr σ τ) := C.ap (C.k τ σ) hx

lemma absAp {σ τ υ : SimpleType} {f : N A σ → N A τ → N A υ} {g : N A σ → N A τ}
    (hf : f ∈ C.M (arr σ (arr τ υ))) (hg : g ∈ C.M (arr σ τ)) :
    (fun x => f x (g x)) ∈ C.M (arr σ υ) := C.ap (C.ap (C.s σ τ υ) hf) hg

lemma absId (σ : SimpleType) : (fun x : N A σ => x) ∈ C.M (arr σ σ) :=
  C.absAp (C.k σ (arr σ σ)) (C.k σ σ)

lemma absMap {σ τ υ : SimpleType} {f : N A τ → N A υ} (hf : f ∈ C.M (arr τ υ))
    {g : N A σ → N A τ} (hg : g ∈ C.M (arr σ τ)) :
    (fun x => f (g x)) ∈ C.M (arr σ υ) := C.absAp (C.absConst σ hf) hg

lemma absSel {ρ σ τ : SimpleType} {c : N A σ → N A τ → N A τ → N A τ}
    (hc : c ∈ C.M (arr σ (arr τ (arr τ τ))))
    {i : N A ρ → N A σ} (hi : i ∈ C.M (arr ρ σ))
    {f g : N A ρ → N A τ} (hf : f ∈ C.M (arr ρ τ)) (hg : g ∈ C.M (arr ρ τ)) :
    (fun p => c (i p) (f p) (g p)) ∈ C.M (arr ρ τ) :=
  C.absAp (C.absAp (C.absMap hc hi) hf) hg

lemma eqOn {σ τ : SimpleType} {f g : N A σ → N A τ}
    (hf : f ∈ C.M (arr σ τ)) (hg : g ∈ C.M (arr σ τ))
    (he : ∀ x : C.F σ, f x.val = g x.val) : f = g := by
  have h : restriction C.M C.closed σ τ ⟨f, hf⟩ = restriction C.M C.closed σ τ ⟨g, hg⟩ :=
    funext fun x => Subtype.ext (he x)
  exact congrArg Subtype.val ((C.bij σ τ).1 h)

lemma liftFun {σ τ : SimpleType} (f : C.F σ → C.F τ) :
    ∃ g : C.F (arr σ τ), ∀ x : C.F σ, g.val x.val = (f x).val := by
  obtain ⟨g, hg⟩ := (C.bij σ τ).2 f
  exact ⟨g, fun x => congrArg Subtype.val (congrFun hg x)⟩

lemma hasTwo [Nontrivial A] : ∃ t b : C.F base, t ≠ b := by
  by_contra! h
  have he : (fun x y : A => x) = (fun _ y : A => y) := by
    apply C.eqOn (C.k base base) (C.absConst base (C.absId base))
    intro x
    apply C.eqOn (C.absConst base x.property) (C.absId base)
    intro y
    exact congrArg Subtype.val (h x y)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  exact hxy (congrFun (congrFun he x) y)

end Core

lemma inductionPair (B : Type*) [Countable B] [Nonempty B] :
    ∃ (z : B) (s : B → B), ∀ P : B → Prop,
      P z → (∀ b, P b → P (s b)) → ∀ b, P b := by
  rcases finite_or_infinite B with h | h
  · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin B
    cases n with
    | zero => exact Fin.elim0 (e (Classical.choice ‹Nonempty B›))
    | succ n =>
      let s : Fin (n + 1) → Fin (n + 1) := fun i =>
        if h : i.val + 1 < n + 1 then ⟨i.val + 1, h⟩ else i
      refine ⟨e.symm 0, fun b => e.symm (s (e b)), ?_⟩
      intro P h0 hs x
      have hall (i : Fin (n + 1)) : P (e.symm i) := by
        refine Fin.induction h0 (fun j hj => ?_) i
        have hj' : s j.castSucc = j.succ := by
          have hjlt : j.castSucc.val + 1 < n + 1 := Nat.succ_lt_succ j.isLt
          simp only [s, dif_pos hjlt]
          rfl
        simpa only [Equiv.apply_symm_apply, hj'] using hs (e.symm j.castSucc) hj
      simpa only [Equiv.symm_apply_apply] using hall (e x)
  · obtain ⟨e⟩ : Nonempty (B ≃ ℕ) :=
      Function.Embedding.antisymm (Classical.choice (nonempty_embedding_nat B)) (Infinite.natEmbedding B)
    refine ⟨e.symm 0, fun b => e.symm (e b + 1), ?_⟩
    intro P h0 hs x
    have hall (n : ℕ) : P (e.symm n) := by
      induction n with
      | zero => exact h0
      | succ n ih => simpa only [Equiv.apply_symm_apply] using hs (e.symm n) ih
    simpa only [Equiv.symm_apply_apply] using hall (e x)

abbrev unary : SimpleType := arr base base

set_option maxHeartbeats 800000 in
lemma Core.baseAll {A : Type u} [Countable A] [Nontrivial A] (C : Core A) :
    ∀ x : A, x ∈ C.M base := by
  classical
  obtain ⟨t, b, htb⟩ := C.hasTwo
  have hbt : b.val ≠ t.val := fun h => htb (Subtype.ext h.symm)
  have : Nonempty (C.F base) := ⟨t⟩
  have : Countable (N A base) := ‹Countable A›
  have : Countable (C.F base) := inferInstance
  obtain ⟨z, s, hind⟩ := inductionPair (C.F base)
  obtain ⟨S, hS⟩ := C.liftFun (σ := base) (τ := base) s
  -- The witness selects a failure of closure under the successor, if one exists.
  let bad (p : C.F unary) (x : C.F base) :=
    p.val x.val = t.val ∧ p.val (s x).val ≠ t.val
  let w (p : C.F unary) : C.F base :=
    if h : ∃ x, bad p x then Classical.choose h else z
  have hw (p : C.F unary) (h : ∃ x, bad p x) : bad p (w p) := by
    simpa only [w, dif_pos h] using Classical.choose_spec h
  obtain ⟨W, hW⟩ := C.liftFun (σ := unary) (τ := base) w
  let T : A → A := fun _ => t.val
  have hT : T ∈ C.M unary := C.absConst base t.property
  let L : C.F (arr unary (arr unary unary)) := ⟨_, C.k unary unary⟩
  let R : C.F (arr unary (arr unary unary)) := ⟨_, C.absConst unary (C.absId unary)⟩
  obtain ⟨c, hc⟩ := C.liftFun (σ := base) (fun x : C.F base => if x = t then L else R)
  have hsel (x : N A base) (hx : x ∈ C.M base) (f g : A → A) :
      c.val x f g = if x = t.val then f else g := by
    have he := hc ⟨x, hx⟩
    by_cases h : x = t.val
    · have h' : (⟨x, hx⟩ : C.F base) = t := Subtype.ext h
      rw [if_pos h'] at he
      rw [if_pos h]
      exact congrFun (congrFun he f) g
    · have h' : (⟨x, hx⟩ : C.F base) ≠ t := fun heq => h (congrArg Subtype.val heq)
      rw [if_neg h'] at he
      rw [if_neg h]
      exact congrFun (congrFun he f) g
  have hzMem : (fun p : A → A => p z.val) ∈ C.M (arr unary base) :=
    C.absAp (C.absId unary) (C.absConst unary z.property)
  have hwMem : (fun p : A → A => p (W.val p)) ∈ C.M (arr unary base) :=
    C.absAp (C.absId unary) W.property
  have hsMem : (fun p : A → A => p (S.val (W.val p))) ∈ C.M (arr unary base) :=
    C.absAp (C.absId unary) (C.absMap S.property W.property)
  let D : (A → A) → (A → A) := fun p =>
    c.val (p z.val) (c.val (p (W.val p)) (c.val (p (S.val (W.val p))) p T) p) T
  have hD : D ∈ C.M (arr unary unary) :=
    C.absSel c.property hzMem
      (C.absSel c.property hwMem
        (C.absSel c.property hsMem (C.absId unary) (C.absConst unary hT)) (C.absId unary))
      (C.absConst unary hT)
  have hEval (p : A → A) (a d e : N A base)
      (ha : a ∈ C.M base) (hd : d ∈ C.M base) (he : e ∈ C.M base) :
      c.val a (c.val d (c.val e p T) p) T =
        (if a = t.val then (if d = t.val then (if e = t.val then p else T) else p) else T) := by
    erw [hsel e he, hsel d hd, hsel a ha]
  -- The internal induction principle gives an identity of ambient functions.
  have hEq : D = fun _ => T := by
    refine C.eqOn hD (C.absConst unary hT) ?_
    intro p
    refine (hEval p.val (p.val z.val) (p.val (W.val p.val)) (p.val (S.val (W.val p.val)))
      (C.ap p.property z.property) (C.ap p.property (C.ap W.property p.property))
      (C.ap p.property (C.ap S.property (C.ap W.property p.property)))).trans ?_
    by_cases hpz : p.val z.val = t.val
    · by_cases hbad : ∃ x, bad p x
      · have ⟨h1, h2⟩ := hw p hbad
        change p.val (w p).val = t.val at h1
        change p.val (s (w p)).val ≠ t.val at h2
        erw [if_pos hpz, hW p, hS (w p), if_pos h1, if_neg h2]
      · have hp : p.val = T := by
          apply C.eqOn p.property hT
          apply hind (fun x => p.val x.val = t.val) hpz
          intro x hx
          by_contra hn
          exact hbad ⟨x, hx, hn⟩
        rw [hp] <;> split <;> rfl
    · exact if_neg hpz
  -- Apply the identity to the characteristic function of the internal base sort.
  let q (x : N A base) : N A base := if x ∈ C.M base then t.val else b.val
  have hq (x : N A base) : q x ∈ C.M base := by
    by_cases h : x ∈ C.M base
    · unfold q
      rw [if_pos h]
      exact t.property
    · unfold q
      rw [if_neg h]
      exact b.property
  have hq_eq (x : N A base) : q x = t.val ↔ x ∈ C.M base := by
    by_cases h : x ∈ C.M base
    · exact ⟨fun _ => h, fun _ => if_pos h⟩
    · refine ⟨fun he => ?_, fun hx => (h hx).elim⟩
      exact (hbt ((if_neg h : q x = b.val).symm.trans he)).elim
  have he := (hEval q (q z.val) (q (W.val q)) (q (S.val (W.val q)))
    (hq z.val) (hq (W.val q)) (hq (S.val (W.val q)))).symm.trans (congrFun hEq q)
  have hz : q z.val = t.val := (hq_eq _).mpr z.property
  have hqt : q = T := by
    by_cases h : W.val q ∈ C.M base
    · have hw' := (hq_eq _).mpr h
      have hs' := (hq_eq _).mpr (C.ap S.property h)
      erw [if_pos hz, if_pos hw', if_pos hs'] at he
      exact he
    · have hw' : q (W.val q) ≠ t.val := fun e => h ((hq_eq _).mp e)
      erw [if_pos hz, if_neg hw'] at he
      exact he
  intro x
  exact (hq_eq x).mp (congrFun hqt x)

end OMA.S_mo_241827

open OMA.S_mo_241827

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_241827.main) := by
  intro h
  let A := ULift (ℕ ⊕ ℕ)
  let l (n : ℕ) : A := ⟨Sum.inl n⟩
  let r (n : ℕ) : A := ⟨Sum.inr n⟩
  let X : Set A := Set.range l
  have hl : Function.Injective l := by
    intro m n he
    exact Sum.inl.inj (congrArg ULift.down he)
  have hr : Function.Injective r := by
    intro m n he
    exact Sum.inr.inj (congrArg ULift.down he)
  have hX : X.Infinite := Set.infinite_range_of_injective hl
  have hXc : Xᶜ.Infinite := Set.infinite_of_injective_forall_mem hr (by
    rintro n ⟨m, hm⟩
    have hm' : (Sum.inl m : ℕ ⊕ ℕ) = Sum.inr n := congrArg (fun x : A => x.down) hm
    exact Sum.inl_ne_inr hm')
  obtain ⟨M, ⟨hc, hk, hs, hb⟩, hd⟩ := h A X hX hXc
  let C : Core A := ⟨M, hc, hk, hs, hb⟩
  exact Set.disjoint_left.mp hd (C.baseAll (l 0)) ⟨0, rfl⟩
