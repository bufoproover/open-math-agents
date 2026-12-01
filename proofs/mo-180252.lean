import OMAStatements.S_mo_180252


/-!
# Fixed points and universal maps for posets

Source: https://mathoverflow.net/questions/180252
Credit: @tbarton16

An order-preserving map `u : X → Y` between posets is universal if every
order-preserving map `k : X → Y` agrees with `u` at some element of `X`.
In particular, a poset has the fixed point property exactly when its
identity map is universal.

Q1. If `f : X → Y` and `g : Y → Z` are universal order-preserving maps,
must their composite `g ∘ f : X → Z` be universal?

Q2. If `f : X → Y` and `f' : X' → Y'` are universal order-preserving maps,
must their Cartesian product `f × f' : X × X' → Y × Y'` be universal?

The posets are unrestricted: no finiteness or nonemptiness assumptions are
imposed. Products have the componentwise order, and the product map sends
`(x, x')` to `(f x, f' x')`. Both questions are formalized with negative
answers: in each case, some pair of universal maps yields a map that has
no coincidence point with an order-preserving competitor.
-/

namespace Src.S_mo_180252

def IsUniversal {X Y : Type*} [PartialOrder X] [PartialOrder Y]
    (u : X →o Y) : Prop :=
  ∀ k : X →o Y, ∃ x : X, k x = u x

def Claim : Prop :=
    (¬ (∀ (X Y Z : Type*) [PartialOrder X] [PartialOrder Y] [PartialOrder Z]
        (f : X →o Y) (g : Y →o Z),
      IsUniversal f → IsUniversal g → IsUniversal (g.comp f))) ∧
    (¬ (∀ (X Y X' Y' : Type*) [PartialOrder X] [PartialOrder Y]
        [PartialOrder X'] [PartialOrder Y'] (f : X →o Y) (f' : X' →o Y'),
      IsUniversal f → IsUniversal f' → IsUniversal (OrderHom.prodMap f f'))) 

end Src.S_mo_180252


universe u v w z

namespace Task

inductive A : Type u where
  | A0
  | A1
  | A2
  | A3
  | A4
  deriving DecidableEq

inductive V : Type u where
  | V0
  | V1
  | V2
  deriving DecidableEq

inductive B : Type u where
  | B0
  | B1
  | B2
  | B3
  | B4
  deriving DecidableEq

inductive L : Type u where
  | L0
  | L1
  | L2
  | L3
  deriving DecidableEq

inductive S : Type u where
  | S0
  | S1
  | S2
  | S3
  deriving DecidableEq

inductive X : Type u where
  | X0
  | X1
  | X2
  | X3
  | X4
  | X5
  | X6
  deriving DecidableEq

open A V B L S X

instance : Fintype A.{u} where
  elems := {A0, A1, A2, A3, A4}
  complete := by intro x; cases x <;> decide

instance : Fintype V.{u} where
  elems := {V0, V1, V2}
  complete := by intro x; cases x <;> decide

instance : Fintype B.{u} where
  elems := {B0, B1, B2, B3, B4}
  complete := by intro x; cases x <;> decide

instance : Fintype L.{u} where
  elems := {L0, L1, L2, L3}
  complete := by intro x; cases x <;> decide

instance : Fintype S.{u} where
  elems := {S0, S1, S2, S3}
  complete := by intro x; cases x <;> decide

instance : Fintype X.{u} where
  elems := {X0, X1, X2, X3, X4, X5, X6}
  complete := by intro x; cases x <;> decide

def arel : A.{u} → A.{u} → Bool := fun a b =>
  match a, b with
  | A0, A0 => true
  | A0, A2 => true
  | A0, A4 => true
  | A1, A1 => true
  | A1, A2 => true
  | A1, A3 => true
  | A2, A2 => true
  | A3, A3 => true
  | A4, A4 => true
  | _, _ => false

def vrel : V.{u} → V.{u} → Bool := fun a b =>
  match a, b with
  | V0, V0 => true
  | V0, V1 => true
  | V0, V2 => true
  | V1, V1 => true
  | V2, V2 => true
  | _, _ => false

def brel : B.{u} → B.{u} → Bool := fun a b =>
  match a, b with
  | B0, B0 => true
  | B0, B3 => true
  | B0, B4 => true
  | B1, B1 => true
  | B1, B4 => true
  | B2, B2 => true
  | B2, B3 => true
  | B3, B3 => true
  | B4, B4 => true
  | _, _ => false

def lrel : L.{u} → L.{u} → Bool := fun a b =>
  match a, b with
  | L0, L0 => true
  | L0, L3 => true
  | L1, L1 => true
  | L1, L3 => true
  | L2, L2 => true
  | L2, L3 => true
  | L3, L3 => true
  | _, _ => false

def srel : S.{u} → S.{u} → Bool := fun a b =>
  match a, b with
  | S0, S0 => true
  | S0, S1 => true
  | S0, S2 => true
  | S0, S3 => true
  | S1, S1 => true
  | S2, S2 => true
  | S3, S3 => true
  | _, _ => false

def xrel : X.{u} → X.{u} → Bool := fun a b =>
  match a, b with
  | X0, X0 => true
  | X0, X3 => true
  | X0, X6 => true
  | X1, X1 => true
  | X1, X4 => true
  | X1, X5 => true
  | X2, X2 => true
  | X2, X3 => true
  | X2, X4 => true
  | X3, X3 => true
  | X4, X4 => true
  | X5, X5 => true
  | X6, X6 => true
  | _, _ => false

instance : PartialOrder A.{u} where
  le a b := arel.{u} a b = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
instance (x y : A.{u}) : Decidable (x ≤ y) := inferInstanceAs (Decidable (arel.{u} x y = true))

instance : PartialOrder V.{u} where
  le a b := vrel.{u} a b = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
instance (x y : V.{u}) : Decidable (x ≤ y) := inferInstanceAs (Decidable (vrel.{u} x y = true))

instance : PartialOrder B.{u} where
  le a b := brel.{u} a b = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
instance (x y : B.{u}) : Decidable (x ≤ y) := inferInstanceAs (Decidable (brel.{u} x y = true))

instance : PartialOrder L.{u} where
  le a b := lrel.{u} a b = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
instance (x y : L.{u}) : Decidable (x ≤ y) := inferInstanceAs (Decidable (lrel.{u} x y = true))

instance : PartialOrder S.{u} where
  le a b := srel.{u} a b = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
instance (x y : S.{u}) : Decidable (x ≤ y) := inferInstanceAs (Decidable (srel.{u} x y = true))

instance : PartialOrder X.{u} where
  le a b := xrel.{u} a b = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
instance (x y : X.{u}) : Decidable (x ≤ y) := inferInstanceAs (Decidable (xrel.{u} x y = true))

def f : X.{u} →o A.{v} where
  toFun x := match x with
    | X0 => A0
    | X1 => A1
    | X2 => A2
    | X3 => A2
    | X4 => A2
    | X5 => A3
    | X6 => A4
  monotone' := by
    change ∀ x y, x ≤ y → _ ≤ _
    decide

def g : A.{u} →o S.{v} where
  toFun x := match x with
    | A0 => S0
    | A1 => S0
    | A2 => S1
    | A3 => S2
    | A4 => S3
  monotone' := by
    change ∀ x y, x ≤ y → _ ≤ _
    decide

def k : X.{u} →o S.{v} where
  toFun x := match x with
    | X0 => S2
    | X1 => S3
    | X2 => S0
    | X3 => S2
    | X4 => S3
    | X5 => S3
    | X6 => S2
  monotone' := by
    change ∀ x y, x ≤ y → _ ≤ _
    decide

def f1 : A.{u} →o V.{v} where
  toFun x := match x with
    | A0 => V0
    | A1 => V0
    | A2 => V0
    | A3 => V1
    | A4 => V2
  monotone' := by
    change ∀ x y, x ≤ y → _ ≤ _
    decide

def f2 : B.{u} →o L.{v} where
  toFun x := match x with
    | B0 => L0
    | B1 => L1
    | B2 => L2
    | B3 => L3
    | B4 => L3
  monotone' := by
    change ∀ x y, x ≤ y → _ ≤ _
    decide

def kp : A.{u} × B.{w} →o V.{v} × L.{z} where
  toFun p := match p with
    | (A0, B0) => (V0, L1)
    | (A0, B1) => (V1, L1)
    | (A0, B2) => (V0, L1)
    | (A0, B3) => (V0, L1)
    | (A0, B4) => (V1, L1)
    | (A1, B0) => (V0, L2)
    | (A1, B1) => (V0, L2)
    | (A1, B2) => (V2, L2)
    | (A1, B3) => (V2, L2)
    | (A1, B4) => (V0, L2)
    | (A2, B0) => (V0, L3)
    | (A2, B1) => (V1, L3)
    | (A2, B2) => (V2, L3)
    | (A2, B3) => (V2, L3)
    | (A2, B4) => (V1, L3)
    | (A3, B0) => (V0, L2)
    | (A3, B1) => (V0, L2)
    | (A3, B2) => (V2, L2)
    | (A3, B3) => (V2, L2)
    | (A3, B4) => (V0, L2)
    | (A4, B0) => (V0, L1)
    | (A4, B1) => (V1, L1)
    | (A4, B2) => (V0, L1)
    | (A4, B3) => (V0, L1)
    | (A4, B4) => (V1, L1)
  monotone' := by
    change ∀ x y, x ≤ y → _ ≤ _
    decide

theorem f_univ : Src.S_mo_180252.IsUniversal (f : X.{u} →o A.{v}) := by
  intro q
  by_contra h
  push Not at h
  have mono : ∀ x y : X.{u}, x ≤ y → q x ≤ q y := q.monotone'
  generalize hq2 : q X2 = a2
  cases a2
  · have key : ∀ q0 q3 q6 : A.{v}, q0 ≠ A0 → q3 ≠ A2 → q6 ≠ A4 → q0 ≤ q3 → A0 ≤ q3 → q0 ≤ q6 → False := by decide
    exact key (q X0) (q X3) (q X6) (h X0) (h X3) (h X6)
      (mono X0 X3 (by decide)) (by rw [← hq2]; exact mono X2 X3 (by decide)) (mono X0 X6 (by decide))
  · have key : ∀ q1 q4 q5 : A.{v}, q1 ≠ A1 → q4 ≠ A2 → q5 ≠ A3 → q1 ≤ q4 → A1 ≤ q4 → q1 ≤ q5 → False := by decide
    exact key (q X1) (q X4) (q X5) (h X1) (h X4) (h X5)
      (mono X1 X4 (by decide)) (by rw [← hq2]; exact mono X2 X4 (by decide)) (mono X1 X5 (by decide))
  · exact h X2 hq2
  · have key : ∀ q1 q4 q5 : A.{v}, q1 ≠ A1 → q4 ≠ A2 → q5 ≠ A3 → q1 ≤ q4 → A3 ≤ q4 → q1 ≤ q5 → False := by decide
    exact key (q X1) (q X4) (q X5) (h X1) (h X4) (h X5)
      (mono X1 X4 (by decide)) (by rw [← hq2]; exact mono X2 X4 (by decide)) (mono X1 X5 (by decide))
  · have key : ∀ q0 q3 q6 : A.{v}, q0 ≠ A0 → q3 ≠ A2 → q6 ≠ A4 → q0 ≤ q3 → A4 ≤ q3 → q0 ≤ q6 → False := by decide
    exact key (q X0) (q X3) (q X6) (h X0) (h X3) (h X6)
      (mono X0 X3 (by decide)) (by rw [← hq2]; exact mono X2 X3 (by decide)) (mono X0 X6 (by decide))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem g_univ : Src.S_mo_180252.IsUniversal (g : A.{u} →o S.{v}) := by
  intro q
  have hfin : ∀ r : A.{u} → S.{v}, (∀ x y, x ≤ y → r x ≤ r y) → ∃ x, r x = g x := by decide
  exact hfin q.toFun q.monotone'

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem f1_univ : Src.S_mo_180252.IsUniversal (f1 : A.{u} →o V.{v}) := by
  intro q
  have hfin : ∀ r : A.{u} → V.{v}, (∀ x y, x ≤ y → r x ≤ r y) → ∃ x, r x = f1 x := by decide
  exact hfin q.toFun q.monotone'

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem f2_univ : Src.S_mo_180252.IsUniversal (f2 : B.{u} →o L.{v}) := by
  intro q
  have hfin : ∀ r : B.{u} → L.{v}, (∀ x y, x ≤ y → r x ≤ r y) → ∃ x, r x = f2 x := by decide
  exact hfin q.toFun q.monotone'

theorem k_avoid : ∀ x : X.{u}, (k : X.{u} →o S.{w}) x ≠ ((g : A.{v} →o S.{w}).comp (f : X.{u} →o A.{v})) x := by decide

theorem kp_avoid : ∀ p : A.{u} × B.{w}, (kp : A.{u} × B.{w} →o V.{v} × L.{z}) p ≠ OrderHom.prodMap (f1 : A.{u} →o V.{v}) (f2 : B.{w} →o L.{z}) p := by decide

theorem claim_holds : Src.S_mo_180252.Claim := by
  constructor
  · intro H
    have hn : ¬ Src.S_mo_180252.IsUniversal (g.comp f) := by
      intro hu
      obtain ⟨x, hx⟩ := hu k
      exact k_avoid x hx
    exact hn (H X A S f g f_univ g_univ)
  · intro H
    have hn : ¬ Src.S_mo_180252.IsUniversal (OrderHom.prodMap f1 f2) := by
      intro hu
      obtain ⟨p, hp⟩ := hu kp
      exact kp_avoid p hp
    exact hn (H A V B L f1 f2 f1_univ f2_univ)

end Task

namespace Src.S_mo_180252.Bridge

theorem universal_iff {X : Type u} {Y : Type v} [PartialOrder X] [PartialOrder Y] (f : X →o Y) :
    OMA.S_mo_180252.Universal f ↔ IsUniversal f := Iff.rfl

end Src.S_mo_180252.Bridge

theorem OMA.solution : type_of% @OMA.S_mo_180252.main := by
  intro H
  exact Task.claim_holds.{_, _, _, 0, 0, 0, 0}.1 fun X Y Z _ _ _ f g hf hg =>
    (Src.S_mo_180252.Bridge.universal_iff _).1
      (H X Y Z f g ((Src.S_mo_180252.Bridge.universal_iff f).2 hf)
        ((Src.S_mo_180252.Bridge.universal_iff g).2 hg))
