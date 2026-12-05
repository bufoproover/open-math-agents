import OMAStatements.S_mo_310893
import Mathlib.Data.Sum.Order

namespace OMA.SumProof
open FirstOrder OMA.S_mo_310893

universe u

abbrev Fam (α : Type*) := Language.order.Formula α
abbrev BF (α : Type*) (n : ℕ) := Language.order.BoundedFormula α n

def sat {A α : Type*} [LE A] (p : Fam α) (v : α → A) :=
  @Language.Formula.Realize _ A (Language.orderStructure A) _ p v

def ev {A α : Type*} [LE A] {n : ℕ} (p : BF α n) (v : α ⊕ Fin n → A) :=
  @Language.BoundedFormula.Realize _ A (Language.orderStructure A) _ _ p (v ∘ Sum.inl) (v ∘ Sum.inr)

def push {α A : Type*} {n : ℕ} (v : α ⊕ Fin n → A) (x : A) : α ⊕ Fin (n+1) → A :=
  Sum.elim (v ∘ Sum.inl) (Fin.snoc (v ∘ Sum.inr) x)

@[simp] theorem push_left {α A : Type*} {n : ℕ} (v : α ⊕ Fin n → A) (x : A) (i : α) :
    push v x (Sum.inl i) = v (Sum.inl i) := rfl

@[simp] theorem push_cast {α A : Type*} {n : ℕ} (v : α ⊕ Fin n → A) (x : A) (i : Fin n) :
    push v x (Sum.inr i.castSucc) = v (Sum.inr i) := by simp [push, Function.comp_def]

@[simp] theorem push_last {α A : Type*} {n : ℕ} (v : α ⊕ Fin n → A) (x : A) :
    push v x (Sum.inr (Fin.last n)) = x := by simp [push]

theorem push_comp {α A B : Type*} {n : ℕ} (f : A → B) (v : α ⊕ Fin n → A) (x : A) :
    f ∘ push v x = push (f ∘ v) (f x) := by
  funext i
  rcases i with i | i
  · rfl
  · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Function.comp_def]

@[simp] theorem sat_top {A α : Type*} [LE A] (v : α → A) : sat (⊤ : Fam α) v ↔ True := by
  letI := Language.orderStructure A
  exact Language.Formula.realize_top

@[simp] theorem sat_inf {A α : Type*} [LE A] (p q : Fam α) (v : α → A) :
    sat (p ⊓ q) v ↔ sat p v ∧ sat q v := by
  letI := Language.orderStructure A
  exact Language.Formula.realize_inf

@[simp] theorem sat_not {A α : Type*} [LE A] (p : Fam α) (v : α → A) :
    sat p.not v ↔ ¬ sat p v := by
  letI := Language.orderStructure A
  exact Language.Formula.realize_not

@[simp] theorem sat_ex {A α : Type*} [LE A] (p : Fam (α ⊕ Unit)) (v : α → A) :
    sat (Language.Formula.iExs Unit p) v ↔ ∃ a : A, sat p (Sum.elim v (fun _ => a)) := by
  letI := Language.orderStructure A
  refine Language.Formula.realize_iExs.trans ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    change sat p (Sum.elim v f) at hf
    refine ⟨f (), ?_⟩
    simpa only [show (fun _ : Unit => f ()) = f from funext (fun u => by cases u; rfl)] using hf
  · rintro ⟨a, ha⟩
    exact ⟨fun _ => a, ha⟩

theorem var_term {α : Type*} (t : Language.order.Term α) : ∃ i, t = .var i := by
  cases t with
  | var i => exact ⟨i, rfl⟩
  | func f _ => exact Empty.elim f

def eqF {α : Type*} (i j : α) : Fam α := (Language.Term.var i).equal (.var j)
def leF {α : Type*} (i j : α) : Fam α := Language.Relations.formula₂
  (Language.orderRel.le : Language.order.Relations 2) (.var i) (.var j)

@[simp] theorem sat_eq {A α : Type*} [LE A] (v : α → A) (i j : α) :
    sat (eqF i j) v ↔ v i = v j := Iff.rfl

@[simp] theorem sat_le {A α : Type*} [LE A] (v : α → A) (i j : α) :
    sat (leF i j) v ↔ v i ≤ v j := Iff.rfl

@[simp] theorem ev_eq {A α : Type*} [LE A] {n : ℕ} (v : α ⊕ Fin n → A) (i j : α ⊕ Fin n) :
    ev (.equal (.var i) (.var j)) v ↔ v i = v j := by
  change Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) i = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) j ↔ _
  cases i <;> cases j <;> rfl

@[simp] theorem ev_le {A α : Type*} [LE A] {n : ℕ} (v : α ⊕ Fin n → A) (i : Fin 2 → α ⊕ Fin n) :
    ev (.rel Language.orderRel.le (fun k => .var (i k))) v ↔ v (i 0) ≤ v (i 1) := by
  change Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) (i 0) ≤ Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) (i 1) ↔ _
  cases i 0 <;> cases i 1 <;> rfl

@[simp] theorem ev_all {A α : Type*} [LE A] {n : ℕ} (p : BF α (n+1)) (v : α ⊕ Fin n → A) :
    ev p.all v ↔ ∀ a : A, ev p (push v a) := by
  letI := Language.orderStructure A
  unfold ev
  rw [Language.BoundedFormula.realize_all]
  rfl

abbrev Rect (α β : Type*) := List (Fam α × Fam β)

def R {A B α β : Type*} [LE A] [LE B] (l : Rect α β) (v : α → A) (w : β → B) : Prop :=
  ∃ p ∈ l, sat p.1 v ∧ sat p.2 w

def meet {α β : Type*} (l m : Rect α β) : Rect α β :=
  l.flatMap (fun p => m.map (fun q => (p.1 ⊓ q.1, p.2 ⊓ q.2)))

@[simp] theorem r_meet {A B α β : Type*} [LE A] [LE B] (l m : Rect α β) (v : α → A) (w : β → B) :
    R (meet l m) v w ↔ R l v w ∧ R m v w := by
  simp only [R, meet, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, h₁, h₂⟩
    exact ⟨⟨p,hp,(sat_inf ..).1 h₁ |>.1,(sat_inf ..).1 h₂ |>.1⟩,
      ⟨q,hq,(sat_inf ..).1 h₁ |>.2,(sat_inf ..).1 h₂ |>.2⟩⟩
  · rintro ⟨⟨p,hp,h₁,h₂⟩,⟨q,hq,h₃,h₄⟩⟩
    exact ⟨_, ⟨p,hp,q,hq,rfl⟩, (sat_inf ..).2 ⟨h₁,h₃⟩, (sat_inf ..).2 ⟨h₂,h₄⟩⟩

def neg {α β : Type*} : Rect α β → Rect α β
  | [] => [(⊤, ⊤)]
  | p :: l => meet [(p.1.not, ⊤), (⊤, p.2.not)] (neg l)

@[simp] theorem r_neg {A B α β : Type*} [LE A] [LE B] (l : Rect α β) (v : α → A) (w : β → B) :
    R (neg l) v w ↔ ¬ R l v w := by
  classical
  induction l with
  | nil => simp [neg, R]
  | cons p l ih =>
    rw [neg, r_meet, ih]
    simp only [R, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      sat_not, sat_top, and_true, true_and, not_or, not_and_or]

@[simp] theorem r_append {A B α β : Type*} [LE A] [LE B] (l m : Rect α β) (v : α → A) (w : β → B) :
    R (l ++ m) v w ↔ R l v w ∨ R m v w := by
  simp only [R, List.mem_append, or_and_right, exists_or]

@[simp] theorem r_projL {A B α β : Type*} [LE A] [LE B] (l : Rect (α ⊕ Unit) β)
    (v : α → A) (w : β → B) :
    R (l.map fun p => (Language.Formula.iExs Unit p.1, p.2)) v w ↔
      ∃ x : A, R l (Sum.elim v (fun _ => x)) w := by
  simp only [R, List.mem_map, exists_exists_and_eq_and, sat_ex]
  tauto

@[simp] theorem r_projR {A B α β : Type*} [LE A] [LE B] (l : Rect α (β ⊕ Unit))
    (v : α → A) (w : β → B) :
    R (l.map fun p => (p.1, Language.Formula.iExs Unit p.2)) v w ↔
      ∃ x : B, R l v (Sum.elim w (fun _ => x)) := by
  simp only [R, List.mem_map, exists_exists_and_eq_and, sat_ex]
  tauto

set_option maxHeartbeats 600000 in
theorem separate {γ : Type} {n : ℕ} (p : BF γ n) :
    ∀ {α β : Type} (k : γ ⊕ Fin n → α ⊕ β), ∃ l : Rect α β,
      ∀ {A B : Type u} [LE A] [LE B] (v : α → A) (w : β → B),
      ev (A := Lex (A ⊕ B)) p (toLex ∘ Sum.elim (Sum.inl ∘ v) (Sum.inr ∘ w) ∘ k) ↔ R l v w := by
  classical
  induction p with
  | falsum =>
    intro α β k
    refine ⟨[], ?_⟩
    intro A B iA iB v w
    change False ↔ R [] v w
    simp [R]
  | equal t s =>
    obtain ⟨i, rfl⟩ := var_term t
    obtain ⟨j, rfl⟩ := var_term s
    intro α β k
    cases hi : k i <;> cases hj : k j
    · rename_i a b
      exact ⟨[(eqF a b, ⊤)], fun v w => by simp [R, Function.comp_def, hi, hj]⟩
    · exact ⟨[], fun v w => by simp [R, Function.comp_def, hi, hj]⟩
    · exact ⟨[], fun v w => by simp [R, Function.comp_def, hi, hj]⟩
    · rename_i a b
      exact ⟨[(⊤, eqF a b)], fun v w => by simp [R, Function.comp_def, hi, hj]⟩
  | rel r ts =>
    cases r
    choose i hi using fun k => var_term (ts k)
    have ht : ts = fun k => .var (i k) := funext hi
    subst ts
    intro α β k
    cases h0 : k (i 0) <;> cases h1 : k (i 1)
    · rename_i a b
      exact ⟨[(leF a b, ⊤)], fun v w => by simp [R, Function.comp_def, h0, h1]⟩
    · exact ⟨[(⊤, ⊤)], fun v w => by simp [R, Function.comp_def, h0, h1]⟩
    · exact ⟨[], fun v w => by simp [R, Function.comp_def, h0, h1]⟩
    · rename_i a b
      exact ⟨[(⊤, leF a b)], fun v w => by simp [R, Function.comp_def, h0, h1]⟩
  | imp p q hp hq =>
    intro α β k
    obtain ⟨l, hl⟩ := hp k
    obtain ⟨m, hm⟩ := hq k
    refine ⟨neg l ++ m, ?_⟩
    intro A B iA iB v w
    change (ev p _ → ev q _) ↔ _
    rw [hl v w, hm v w, r_append, r_neg, or_iff_not_imp_left, not_not]
  | all p ih =>
    intro α β k
    let kl := push (Sum.map (Sum.inl : α → α ⊕ Unit) (id : β → β) ∘ k) (.inl (.inr ()))
    let kr := push (Sum.map (id : α → α) (Sum.inl : β → β ⊕ Unit) ∘ k) (.inr (.inr ()))
    obtain ⟨l, hl⟩ := ih kl
    obtain ⟨m, hm⟩ := ih kr
    refine ⟨neg (((neg l).map fun p => (Language.Formula.iExs Unit p.1, p.2)) ++
      ((neg m).map fun p => (p.1, Language.Formula.iExs Unit p.2))), ?_⟩
    intro A B iA iB v w
    let u : γ ⊕ Fin _ → Lex (A ⊕ B) := toLex ∘ Sum.elim (Sum.inl ∘ v) (Sum.inr ∘ w) ∘ k
    have eL (x : A) : push u (toLex (.inl x)) =
        toLex ∘ Sum.elim (Sum.inl ∘ Sum.elim v (fun _ : Unit => x)) (Sum.inr ∘ w) ∘ kl := by
      funext i
      rcases i with i | i
      · cases he : k (.inl i) <;> simp [u, kl, Function.comp_def, he]
      · refine Fin.lastCases (by simp [kl, Function.comp_def]) (fun j => ?_) i
        cases he : k (.inr j) <;> simp [u, kl, Function.comp_def, he]
    have eR (x : B) : push u (toLex (.inr x)) =
        toLex ∘ Sum.elim (Sum.inl ∘ v) (Sum.inr ∘ Sum.elim w (fun _ : Unit => x)) ∘ kr := by
      funext i
      rcases i with i | i
      · cases he : k (.inl i) <;> simp [u, kr, Function.comp_def, he]
      · refine Fin.lastCases (by simp [kr, Function.comp_def]) (fun j => ?_) i
        cases he : k (.inr j) <;> simp [u, kr, Function.comp_def, he]
    change ev p.all u ↔ _
    simp only [ev_all, r_neg, r_append, r_projL, r_projR, not_or, not_exists, not_not]
    constructor
    · intro h
      exact ⟨fun a => (hl ..).1 (eL a ▸ h (toLex (.inl a))),
        fun b => (hm ..).1 (eR b ▸ h (toLex (.inr b)))⟩
    · rintro ⟨h₁, h₂⟩
      change ∀ x : A ⊕ B, ev p (push u (toLex x))
      rintro (a | b)
      · rw [eL]; exact (hl ..).2 (h₁ a)
      · rw [eR]; exact (hm ..).2 (h₂ b)

structure Elem {A B : Type*} [LE A] [LE B] (f : A → B) : Prop where
  map : ∀ {α : Type} {n : ℕ} (p : BF α n) (v : α ⊕ Fin n → A), ev p (f ∘ v) ↔ ev p v

theorem elem_of {A B : Type*} [PartialOrder A] [PartialOrder B] (f : A → B) (h : IsElementary f) : Elem f := by
  letI := Language.orderStructure A
  letI := Language.orderStructure B
  change ∃ e : Language.order.ElementaryEmbedding A B, ∀ a, e a = f a at h
  obtain ⟨e, he⟩ := h
  have hh : e.toFun = f := funext he
  rw [← hh]
  constructor
  intro α n p v
  exact e.map_boundedFormula p (v ∘ Sum.inl) (v ∘ Sum.inr)

theorem elem_sat {A B : Type*} [LE A] [LE B] {f : A → B} (h : Elem f) {α : Type}
    (p : Fam α) (v : α → A) : sat p (f ∘ v) ↔ sat p v := by
  letI := Language.orderStructure A
  letI := Language.orderStructure B
  have he := h.map p (Sum.elim v (Fin.elim0 : Fin 0 → A))
  exact (p.boundedFormula_realize_eq_realize (f ∘ v) _).symm.trans
    (he.trans (p.boundedFormula_realize_eq_realize v _))

theorem elem_id {A : Type*} [LE A] : Elem (id : A → A) := ⟨fun _ _ => Iff.rfl⟩

theorem elem_comp {A B C : Type*} [LE A] [LE B] [LE C] {f : A → B} {g : B → C}
    (hg : Elem g) (hf : Elem f) : Elem (g ∘ f) := ⟨fun p v => (hg.map p (f ∘ v)).trans (hf.map p v)⟩

theorem elem_cancel {A B C : Type*} [LE A] [LE B] [LE C] {f : A → B} {g : B → C}
    (hf : Elem f) (hs : Function.Surjective f) (hgf : Elem (g ∘ f)) : Elem g := by
  constructor
  intro α n p v
  choose w hw using fun i => hs (v i)
  have he : f ∘ w = v := funext hw
  subst v
  exact (hgf.map p w).trans (hf.map p w).symm

theorem elem_iso {A B : Type*} [LE A] [LE B] {f : A → B} (hf : Function.Bijective f)
    (hl : ∀ x y, f x ≤ f y ↔ x ≤ y) : Elem f := by
  constructor
  intro α n p
  induction p with
  | falsum => intro v; rfl
  | equal t s =>
    obtain ⟨i, rfl⟩ := var_term t
    obtain ⟨j, rfl⟩ := var_term s
    intro v
    simp only [ev_eq, Function.comp_apply, hf.1.eq_iff]
  | rel r ts =>
    cases r
    choose i hi using fun k => var_term (ts k)
    have ht : ts = fun k => .var (i k) := funext hi
    subst ts
    intro v
    simp only [ev_le, Function.comp_apply, hl]
  | imp p q hp hq =>
    intro v
    change (ev p _ → ev q _) ↔ (ev p _ → ev q _)
    rw [hp v, hq v]
  | all p ih =>
    intro v
    simp only [ev_all]
    constructor
    · intro h x
      apply (ih (push v x)).1
      rw [push_comp]
      exact h (f x)
    · intro h y
      obtain ⟨x,rfl⟩ := hf.2 y
      rw [← push_comp]
      exact (ih _).2 (h x)

def smap {A B C D : Type*} (f : A → C) (g : B → D) : Lex (A ⊕ B) → Lex (C ⊕ D) :=
  toLex ∘ Sum.map f g ∘ ofLex

theorem smap_bij_le {A B C D : Type*} [PartialOrder A] [PartialOrder B] [PartialOrder C] [PartialOrder D]
    {f : A → C} {g : B → D} (hf : Function.Surjective f) (hg : Function.Surjective g)
    (lf : ∀ x y, f x ≤ f y ↔ x ≤ y) (lg : ∀ x y, g x ≤ g y ↔ x ≤ y) :
    Function.Bijective (smap f g) ∧ ∀ x y, smap f g x ≤ smap f g y ↔ x ≤ y := by
  have hl : ∀ x y, smap f g x ≤ smap f g y ↔ x ≤ y := by
    rintro (x | x) (y | y)
    · change Sum.Lex (· ≤ ·) (· ≤ ·) (Sum.inl (f x) : C ⊕ D) (.inl (f y)) ↔
        Sum.Lex (· ≤ ·) (· ≤ ·) (Sum.inl x : A ⊕ B) (.inl y)
      simp [lf]
    · exact iff_of_true (Sum.Lex.sep _ _) (Sum.Lex.sep _ _)
    · exact iff_of_false Sum.lex_inr_inl Sum.lex_inr_inl
    · change Sum.Lex (· ≤ ·) (· ≤ ·) (Sum.inr (g x) : C ⊕ D) (.inr (g y)) ↔
        Sum.Lex (· ≤ ·) (· ≤ ·) (Sum.inr x : A ⊕ B) (.inr y)
      simp [lg]
  refine ⟨⟨fun x y h => antisymm ((hl x y).1 (le_of_eq h)) ((hl y x).1 (le_of_eq h.symm)), ?_⟩, hl⟩
  rintro (c | d)
  · obtain ⟨a, rfl⟩ := hf c
    exact ⟨toLex (.inl a), rfl⟩
  · obtain ⟨b, rfl⟩ := hg d
    exact ⟨toLex (.inr b), rfl⟩

set_option maxHeartbeats 500000 in
theorem elem_sum {A B C D : Type u} [LE A] [LE B] [LE C] [LE D]
    {f : A → C} {g : B → D} (hf : Elem f) (hg : Elem g) : Elem (smap f g) := by
  classical
  constructor
  intro α n p u
  let L := {i : α ⊕ Fin n // ∃ a : A, ofLex (u i) = Sum.inl a}
  let T := {i : α ⊕ Fin n // ∃ b : B, ofLex (u i) = Sum.inr b}
  have side (i : α ⊕ Fin n) : (∃ a : A, ofLex (u i) = Sum.inl a) ∨ (∃ b : B, ofLex (u i) = Sum.inr b) := by
    cases h : ofLex (u i) with
    | inl a => exact Or.inl ⟨a,rfl⟩
    | inr b => exact Or.inr ⟨b,rfl⟩
  let k : α ⊕ Fin n → L ⊕ T := fun i => if h : ∃ a : A, ofLex (u i) = Sum.inl a then
    .inl ⟨i,h⟩ else .inr ⟨i,(side i).resolve_left h⟩
  let v : L → A := fun i => Classical.choose i.property
  let w : T → B := fun i => Classical.choose i.property
  have h0 : toLex ∘ Sum.elim (Sum.inl ∘ v) (Sum.inr ∘ w) ∘ k = u := by
    funext i
    change toLex (Sum.elim (Sum.inl ∘ v) (Sum.inr ∘ w) (k i)) = u i
    dsimp only [k]
    split
    · rename_i h
      exact congrArg toLex (Classical.choose_spec h).symm
    · rename_i h
      exact congrArg toLex (Classical.choose_spec ((side i).resolve_left h)).symm
  have h1 : smap f g ∘ u = toLex ∘ Sum.elim (Sum.inl ∘ (f ∘ v)) (Sum.inr ∘ (g ∘ w)) ∘ k := by
    rw [← h0]
    funext i
    simp only [Function.comp_apply]
    cases k i <;> rfl
  obtain ⟨l, hl⟩ := separate p k
  rw [h1, ← h0, hl (f ∘ v) (g ∘ w), hl v w]
  simp only [R, elem_sat hf, elem_sat hg]

section Binary
variable {P : Type*}

def binary (z : Lex (Fin 2 × P)) : Lex (P ⊕ P) :=
  if (ofLex z).1 = 0 then toLex (.inl (ofLex z).2) else toLex (.inr (ofLex z).2)

@[simp] theorem binary_zero (p : P) : binary (toLex ((0 : Fin 2),p)) = toLex (.inl p) := rfl
@[simp] theorem binary_one (p : P) : binary (toLex ((1 : Fin 2),p)) = toLex (.inr p) := rfl

theorem fin_two (i : Fin 2) : i = 0 ∨ i = 1 := by omega

theorem binary_elem [LE P] : Elem (binary (P := P)) := by
  apply elem_iso
  · constructor
    · apply Function.LeftInverse.injective (g := Sum.elim (fun p => toLex (0,p)) (fun p => toLex (1,p)) ∘ ofLex)
      rintro ⟨i,p⟩
      rcases fin_two i with rfl | rfl <;> rfl
    · rintro (p | p)
      · exact ⟨toLex (0,p), rfl⟩
      · exact ⟨toLex (1,p), rfl⟩
  · rintro ⟨i,p⟩ ⟨j,q⟩
    change binary (toLex (i,p)) ≤ binary (toLex (j,q)) ↔ toLex (i,p) ≤ toLex (j,q)
    rcases fin_two i with rfl | rfl <;> rcases fin_two j with rfl | rfl <;>
      simp [Prod.Lex.le_iff, Sum.Lex.sep, show (0 : Fin 2) < 1 by decide, show ¬ (1 : Fin 2) < 0 by decide]

end Binary

section Subsets
variable {X P : Type*} [LinearOrder X] [PartialOrder P]

abbrev Over (P : Type*) {X : Type*} (S : Set X) := Lex (S × P)

def inc {S T : Set X} (h : S ⊆ T) (z : Over P S) : Over P T :=
  toLex (⟨(ofLex z).1.val, h (ofLex z).1.property⟩, (ofLex z).2)

@[simp] theorem inc_le {S T : Set X} (h : S ⊆ T) (x y : Over P S) :
    inc h x ≤ inc h y ↔ x ≤ y := by
  rcases x with ⟨⟨x,hx⟩,a⟩
  rcases y with ⟨⟨y,hy⟩,b⟩
  change (toLex ((⟨x,h hx⟩ : T), a) ≤ toLex ((⟨y,h hy⟩ : T), b)) ↔
    (toLex ((⟨x,hx⟩ : S), a) ≤ toLex ((⟨y,hy⟩ : S), b))
  simp [Prod.Lex.le_iff, Subtype.ext_iff]

theorem inc_inj {S T : Set X} (h : S ⊆ T) : Function.Injective (inc (P := P) h) := by
  rintro ⟨⟨x,hx⟩,a⟩ ⟨⟨y,hy⟩,b⟩ e
  change ((⟨x,h hx⟩ : T), a) = ((⟨y,h hy⟩ : T), b) at e
  have e₁ : x = y := congrArg (fun z : T × P => z.1.val) e
  have e₂ : a = b := congrArg Prod.snd e
  subst y
  subst b
  rfl

theorem inc_congr {S T U V : Set X} (hs : S = U) (ht : T = V)
    {h : S ⊆ T} {k : U ⊆ V} (e : Elem (inc (P := P) h)) : Elem (inc (P := P) k) := by
  subst U
  subst V
  exact e

def joinMap (S T : Set X) : Lex (Over P S ⊕ Over P T) → Over P (S ∪ T) :=
  Sum.elim (inc Set.subset_union_left) (inc Set.subset_union_right) ∘ ofLex

theorem join_surj (S T : Set X) : Function.Surjective (joinMap (P := P) S T) := by
  rintro ⟨⟨x,hx⟩,a⟩
  rcases hx with hx | hx
  · exact ⟨toLex (.inl (toLex (⟨x,hx⟩,a))), rfl⟩
  · exact ⟨toLex (.inr (toLex (⟨x,hx⟩,a))), rfl⟩

theorem join_le {S T : Set X} (hs : ∀ s ∈ S, ∀ t ∈ T, s < t)
    (x y : Lex (Over P S ⊕ Over P T)) : joinMap S T x ≤ joinMap S T y ↔ x ≤ y := by
  rcases x with x | x <;> rcases y with y | y
  · change inc Set.subset_union_left x ≤ inc Set.subset_union_left y ↔ Sum.Lex (· ≤ ·) (· ≤ ·) (.inl x) (.inl y)
    simp
  · have hxy := hs _ (ofLex x).1.property _ (ofLex y).1.property
    change Prod.Lex (· < ·) (· ≤ ·) (ofLex (inc Set.subset_union_left x)) (ofLex (inc Set.subset_union_right y)) ↔
      Sum.Lex (· ≤ ·) (· ≤ ·) (.inl x) (.inr y)
    exact iff_of_true (Prod.Lex.left _ _ hxy) (Sum.Lex.sep x y)
  · have hxy := hs _ (ofLex y).1.property _ (ofLex x).1.property
    have hlt : joinMap S T (toLex (Sum.inl y)) < joinMap S T (toLex (Sum.inr x)) := Prod.Lex.left _ _ hxy
    exact iff_of_false (not_le_of_gt hlt) Sum.lex_inr_inl
  · change inc Set.subset_union_right x ≤ inc Set.subset_union_right y ↔ Sum.Lex (· ≤ ·) (· ≤ ·) (.inr x) (.inr y)
    simp

theorem join_iso {S T : Set X} (hs : ∀ s ∈ S, ∀ t ∈ T, s < t) : Elem (joinMap (P := P) S T) := by
  apply elem_iso ⟨?_, join_surj S T⟩ (join_le hs)
  rintro (x | x) (y | y) e
  · exact congrArg Sum.inl (inc_inj Set.subset_union_left e)
  · exact (Sum.lex_inr_inl ((join_le hs (toLex (.inr y)) (toLex (.inl x))).1 (le_of_eq e.symm))).elim
  · exact (Sum.lex_inr_inl ((join_le hs (toLex (.inr x)) (toLex (.inl y))).1 (le_of_eq e))).elim
  · exact congrArg Sum.inr (inc_inj Set.subset_union_right e)

theorem join_elem {S T U V : Set X} (hS : S ⊆ U) (hT : T ⊆ V)
    (hst : ∀ s ∈ S, ∀ t ∈ T, s < t) (huv : ∀ u ∈ U, ∀ v ∈ V, u < v)
    (eS : Elem (inc (P := P) hS)) (eT : Elem (inc (P := P) hT)) :
    Elem (inc (P := P) (Set.union_subset_union hS hT)) := by
  apply elem_cancel (join_iso hst) (join_surj S T)
  have hc := elem_comp (join_iso (P := P) huv) (elem_sum eS eT)
  have h : inc (P := P) (Set.union_subset_union hS hT) ∘ joinMap S T =
      joinMap U V ∘ smap (inc hS) (inc hT) := by
    funext z
    rcases z with z | z <;> rfl
  rw [h]
  exact hc

def copy (b : X) (p : P) : Over P ({b} : Set X) := toLex (⟨b, rfl⟩, p)

theorem copy_surj (b : X) : Function.Surjective (copy (P := P) b) := by
  rintro ⟨⟨x,hx⟩,p⟩
  obtain rfl : x = b := hx
  exact ⟨p, rfl⟩

theorem copy_le (b : X) (p q : P) : copy b p ≤ copy b q ↔ p ≤ q := by
  simp [copy, Prod.Lex.le_iff]

theorem copy_elem (b : X) : Elem (copy (P := P) b) :=
  elem_iso ⟨fun _ _ h => congrArg (fun z => (ofLex z).2) h, copy_surj b⟩ (copy_le b)

theorem pair_left (hP : SelfAdditive P) {a b : X} (h : a < b) :
    Elem (inc (P := P) (Set.subset_union_left : ({a} : Set X) ⊆ {a} ∪ {b})) := by
  have hsep : ∀ x ∈ ({a} : Set X), ∀ y ∈ ({b} : Set X), x < y := by simpa
  apply elem_cancel (copy_elem a) (copy_surj a)
  have h₁ := elem_comp (binary_elem (P := P)) (elem_of _ (hP 0))
  have h₀ := smap_bij_le (copy_surj (P := P) a) (copy_surj (P := P) b) (copy_le a) (copy_le b)
  have h₂ := elem_iso h₀.1 h₀.2
  have he := elem_comp (join_iso (P := P) hsep) (elem_comp h₂ h₁)
  exact he

theorem pair_right (hP : SelfAdditive P) {a b : X} (h : a < b) :
    Elem (inc (P := P) (Set.subset_union_right : ({b} : Set X) ⊆ {a} ∪ {b})) := by
  have hsep : ∀ x ∈ ({a} : Set X), ∀ y ∈ ({b} : Set X), x < y := by simpa
  apply elem_cancel (copy_elem b) (copy_surj b)
  have h₁ := elem_comp (binary_elem (P := P)) (elem_of _ (hP 1))
  have h₀ := smap_bij_le (copy_surj (P := P) a) (copy_surj (P := P) b) (copy_le a) (copy_le b)
  have h₂ := elem_iso h₀.1 h₀.2
  have he := elem_comp (join_iso (P := P) hsep) (elem_comp h₂ h₁)
  exact he

theorem adjacent (S : Finset X) (hS : S.Nonempty) {a : X} (ha : a ∉ S) :
    ∃ b ∈ S, ∀ x ∈ S, ¬ (min a b < x ∧ x < max a b) := by
  classical
  by_cases hl : (S.filter (· < a)).Nonempty
  · let b := (S.filter (· < a)).max' hl
    have hb := Finset.mem_filter.mp (Finset.max'_mem _ hl)
    refine ⟨b, hb.1, fun x hx hgap => ?_⟩
    rw [min_eq_right (le_of_lt hb.2), max_eq_left (le_of_lt hb.2)] at hgap
    exact (not_lt_of_ge (Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hx,hgap.2⟩))) hgap.1
  · let b := S.min' hS
    have hb : b ∈ S := Finset.min'_mem _ hS
    have hab : a < b := lt_of_le_of_ne (le_of_not_gt (fun h => hl ⟨b,Finset.mem_filter.mpr ⟨hb,h⟩⟩)) (fun h => ha (h ▸ hb))
    refine ⟨b, hb, fun x hx hgap => ?_⟩
    rw [min_eq_left hab.le, max_eq_right hab.le] at hgap
    exact (not_lt_of_ge (Finset.min'_le _ x hx)) hgap.2

set_option maxHeartbeats 500000 in
theorem insert_elem (hP : SelfAdditive P) (S : Finset X) (hS : S.Nonempty) (a : X) :
    Elem (inc (P := P) (Set.subset_insert a (S : Set X))) := by
  classical
  by_cases ha : a ∈ S
  · have e : insert a (S : Set X) = (S : Set X) := Set.insert_eq_of_mem ha
    exact inc_congr rfl e.symm (h := Set.Subset.refl _) elem_id
  obtain ⟨b,hb,hgap⟩ := adjacent S hS ha
  let L : Set X := {x | x ∈ S ∧ x < min a b}
  let M : Set X := {b}
  let N : Set X := {a} ∪ {b}
  let R : Set X := {x | x ∈ S ∧ max a b < x}
  have hbN : M ⊆ N := Set.subset_union_right
  have eM : Elem (inc (P := P) hbN) := by
    rcases lt_or_gt_of_ne (fun h : a = b => ha (h ▸ hb)) with h | h
    · exact pair_right hP h
    · exact inc_congr rfl (Set.union_comm ({b} : Set X) {a}) (pair_left hP h)
  have hN (x : X) (hx : x ∈ N) : min a b ≤ x ∧ x ≤ max a b := by
    rcases hx with (rfl : x = a) | (rfl : x = b)
    · exact ⟨min_le_left .., le_max_left ..⟩
    · exact ⟨min_le_right .., le_max_right ..⟩
  have hLN : ∀ x ∈ L, ∀ y ∈ N, x < y := fun x hx y hy => lt_of_lt_of_le hx.2 (hN y hy).1
  have hNR : ∀ x ∈ N, ∀ y ∈ R, x < y := fun x hx y hy => lt_of_le_of_lt (hN x hx).2 hy.2
  have hLNR : ∀ x ∈ L ∪ N, ∀ y ∈ R, x < y := by
    intro x hx y hy
    rcases hx with hx | hx
    · exact lt_trans (hLN _ hx b (Or.inr rfl)) (hNR b (Or.inr rfl) _ hy)
    · exact hNR _ hx _ hy
  have hLM := Set.union_subset_union (Set.Subset.refl L) hbN
  have e := join_elem hLM (Set.Subset.refl R) (fun x hx y hy => hLNR x (hLM hx) y hy) hLNR
    (join_elem (Set.Subset.refl L) hbN (fun x hx y hy => hLN x hx y (hbN hy)) hLN elem_id eM) elem_id
  have eS : L ∪ M ∪ R = (S : Set X) := by
    ext x
    change ((x ∈ S ∧ x < min a b) ∨ x = b) ∨ (x ∈ S ∧ max a b < x) ↔ x ∈ S
    constructor
    · rintro ((h | rfl) | h)
      · exact h.1
      · exact hb
      · exact h.1
    · intro hx
      by_cases h : x = b
      · exact Or.inl (Or.inr h)
      have h' : x ≠ a := fun he => ha (he ▸ hx)
      have hm : x ≠ min a b := fun he => (min_choice a b).elim (fun hma => h' (he.trans hma)) (fun hmb => h (he.trans hmb))
      have hM : x ≠ max a b := fun he => (max_choice a b).elim (fun hma => h' (he.trans hma)) (fun hmb => h (he.trans hmb))
      rcases lt_or_gt_of_ne hm with h₁ | h₁
      · exact Or.inl (Or.inl ⟨hx,h₁⟩)
      rcases lt_or_gt_of_ne hM with h₂ | h₂
      · exact (hgap x hx ⟨h₁,h₂⟩).elim
      · exact Or.inr ⟨hx,h₂⟩
  have eT : L ∪ N ∪ R = insert a (S : Set X) := by
    have h' : L ∪ N ∪ R = insert a (L ∪ M ∪ R) := by
      ext x
      change ((x ∈ L ∨ (x = a ∨ x ∈ M)) ∨ x ∈ R) ↔ x = a ∨ ((x ∈ L ∨ x ∈ M) ∨ x ∈ R)
      tauto
    rwa [eS] at h'
  exact inc_congr eS eT e

theorem finite_elem (hP : SelfAdditive P) (S T : Finset X) (hn : S.Nonempty) (hST : S ⊆ T) :
    Elem (inc (P := P) (show (S : Set X) ⊆ (T : Set X) from hST)) := by
  classical
  have aux (D : Finset X) : Elem (inc (P := P) (show (S : Set X) ⊆ (S ∪ D : Finset X) from Finset.subset_union_left)) := by
    induction D using Finset.induction_on with
    | empty =>
      exact inc_congr rfl (congrArg (fun t : Finset X => (t : Set X)) (Finset.union_empty S).symm)
        (h := Set.Subset.refl _) elem_id
    | insert a D ha ih =>
      have he : S ∪ insert a D = insert a (S ∪ D) := by ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have h₀ := elem_comp (insert_elem hP (S ∪ D) (hn.mono Finset.subset_union_left) a) ih
      have h : Elem (inc (P := P) (show (S : Set X) ⊆ insert a ((S ∪ D : Finset X) : Set X) from
          fun _ hx => Or.inr (Finset.subset_union_left hx))) := h₀
      apply inc_congr rfl _ h
      rw [he, Finset.coe_insert]
  have he : S ∪ (T \ S) = T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have hh := @hST x
    tauto
  exact inc_congr rfl (congrArg (fun t : Finset X => (t : Set X)) he) (aux (T \ S))

set_option maxHeartbeats 500000 in
theorem finite_ev (hP : SelfAdditive P) {α : Type} {n : ℕ} (p : BF α n) :
    ∀ (S : Finset X) (U : Set X), S.Nonempty → ∀ (hS : (S : Set X) ⊆ U)
      (v : α ⊕ Fin n → Over P (S : Set X)), ev p (inc hS ∘ v) ↔ ev p v := by
  classical
  induction p with
  | falsum => intros; rfl
  | equal t s =>
    obtain ⟨i, rfl⟩ := var_term t
    obtain ⟨j, rfl⟩ := var_term s
    intro S U hn hS v
    simp only [ev_eq, Function.comp_apply, (inc_inj hS).eq_iff]
  | rel r ts =>
    cases r
    choose i hi using fun k => var_term (ts k)
    have ht : ts = fun k => .var (i k) := funext hi
    subst ts
    intros
    simp only [ev_le, Function.comp_apply, inc_le]
  | imp p q hp hq =>
    intro S U hn hS v
    change (ev p _ → ev q _) ↔ (ev p _ → ev q _)
    rw [hp S U hn hS v, hq S U hn hS v]
  | all p ih =>
    intro S U hn hS v
    constructor
    · intro h
      rw [ev_all] at h ⊢
      intro a
      apply (ih S U hn hS (push v a)).1
      rw [push_comp]
      exact h (inc hS a)
    · intro h
      rw [ev_all]
      rintro ⟨⟨x,hx⟩,a⟩
      let T : Finset X := insert x S
      have hST : S ⊆ T := Finset.subset_insert _ _
      have hTU : (T : Set X) ⊆ U := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hx
        · exact hS hy
      let w : Over P (T : Set X) := toLex (⟨x, Finset.mem_insert_self _ _⟩, a)
      have ht := (finite_elem hP S T hn hST).map p.all v
      have hh := (ev_all p (inc hST ∘ v)).1 (ht.2 h) w
      have he := (ih T U (hn.mono hST) hTU (push (inc hST ∘ v) w)).2 hh
      rw [push_comp] at he
      exact he

def forget (U : Set X) (z : Over P U) : Lex (X × P) :=
  toLex ((ofLex z).1.val, (ofLex z).2)

theorem forget_univ : Elem (forget (P := P) (Set.univ : Set X)) := by
  apply elem_iso
  · constructor
    · rintro ⟨⟨x,hx⟩,a⟩ ⟨⟨y,hy⟩,b⟩ e
      change (x,a) = (y,b) at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rfl
    · rintro ⟨x,a⟩
      exact ⟨toLex (⟨x, trivial⟩,a), rfl⟩
  · rintro ⟨⟨x,hx⟩,a⟩ ⟨⟨y,hy⟩,b⟩
    change toLex (x,a) ≤ toLex (y,b) ↔
      toLex ((⟨x,hx⟩ : (Set.univ : Set X)),a) ≤ toLex ((⟨y,hy⟩ : (Set.univ : Set X)),b)
    simp [Prod.Lex.le_iff, Subtype.ext_iff]

end Subsets
end OMA.SumProof

open FirstOrder OMA.SumProof OMA.S_mo_310893

theorem OMA.solution : type_of% @OMA.S_mo_310893.main := by
  classical
  intro P hP hadd X hX Y hY
  letI := Language.orderStructure (Over P Y)
  letI := Language.orderStructure (Lex (X × P))
  refine ⟨⟨forget Y, ?_⟩, fun _ => rfl⟩
  intro n p v
  obtain ⟨y,hy⟩ := hY
  let S : Finset X := insert y (Finset.univ.image (fun i : Fin n => (ofLex (v i)).1.val))
  have hS : (S : Set X) ⊆ Y := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hy
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (ofLex (v i)).1.property
  have hn : S.Nonempty := ⟨y, Finset.mem_insert_self ..⟩
  let w : Fin n → Over P (S : Set X) := fun i => toLex
    (⟨(ofLex (v i)).1.val, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩,
      (ofLex (v i)).2)
  let u := Sum.elim w (Fin.elim0 : Fin 0 → Over P (S : Set X))
  have ey := finite_ev hadd p S Y hn hS u
  have ex := finite_ev hadd p S Set.univ hn (Set.subset_univ _) u
  have hu := (forget_univ (X := X) (P := P)).map p (inc (Set.subset_univ _) ∘ u)
  have he := (hu.trans ex).trans ey.symm
  exact (p.boundedFormula_realize_eq_realize (forget Y ∘ v) _).symm.trans
    (he.trans (p.boundedFormula_realize_eq_realize v _))
