import OMAStatements.S_mo_162852

/-!
# coin reversal puzzle with one hand and two stacks

Source: https://mathoverflow.net/questions/162852
Credit: @tbarton16

Start with N distinct labeled coins in a single stack held palm down, with
two empty table stacks L and R. Coins leave the hand from the bottom in
order, but the destination L or R can be chosen separately for each coin.
A pickup reverses a drop: it takes any nonempty block from the top of one
table stack and puts it beneath the coins still in the hand, preserving
the order within the block. There are no direct transfers between L and R.

For general N, what is the minimum number of pickup events needed to end
with all the coins in the hand in reverse order? Each pickup counts once
regardless of its size; drops do not count. The source expects five pickups
to be optimal for N = 7. Its example starts at 1234567 and uses these rounds,
with all strings read from bottom to top:

1. Drop 247 onto L and 1356 onto R; lift 1356 from R.
2. Drop 16 onto L and 35 onto R; lift 24716 from L.
3. Drop 76 onto L and 241 onto R; lift 35241 from R.
4. Drop 54 onto L and 321 onto R; lift 321 from R.
5. Drop 321 onto L; lift 7654321 from L.

N ranges over the natural numbers, with N = 0 the empty-stack case. A label
i in Fin N denotes coin i.val + 1. Each stack is listed bottom to top.
A block drop can be split into single-coin drops without changing the
pickup count. Legal plays are finite and may have no moves.

The general answer is given by a finite recurrence. Row k lists the
configurations obtainable with at most k pickups: start by closing the
initial configuration under drops, then in each new row add all
one-pickup successors of the previous row and close under drops again.
Each drop closure needs only N iterations, since every drop shrinks the
hand. The answer is the number of rows indexed from 0 through N - 1
that omit the goal. This range suffices: for positive N, drop the bottom
N - 1 coins onto L and the last coin onto R, transfer the coins from L to
R one at a time through the hand, then lift R as one block. The empty
case needs no pickups.
-/

namespace Src.S_mo_162852

abbrev Stack (n : ℕ) := List (Fin n)

abbrev Configuration (n : ℕ) := Stack n × Stack n × Stack n

def coins (n : ℕ) : Stack n :=
  List.ofFn (fun i : Fin n => i)

def initial (n : ℕ) : Configuration n :=
  (coins n, [], [])

def goal (n : ℕ) : Configuration n :=
  ((coins n).reverse, [], [])

def dropOptions {n : ℕ} : Configuration n → Finset (Configuration n)
  | ([], _, _) => ∅
  | (c :: hand, left, right) =>
      {(hand, left ++ [c], right), (hand, left, right ++ [c])}

def pickupOptions {n : ℕ} (s : Configuration n) : Finset (Configuration n) :=
  let (hand, left, right) := s
  ((Finset.range left.length).image fun i =>
    (left.drop i ++ hand, left.take i, right)) ∪
  ((Finset.range right.length).image fun i =>
    (right.drop i ++ hand, left, right.take i))

def Step {n : ℕ} (a b : Configuration n × ℕ) : Prop :=
  (b.1 ∈ dropOptions a.1 ∧ b.2 = a.2) ∨
  (b.1 ∈ pickupOptions a.1 ∧ b.2 = a.2 + 1)

def pickupCounts (n : ℕ) : Set ℕ :=
  {k | Relation.ReflTransGen (Step (n := n)) (initial n, 0) (goal n, k)}

def dropClosure {n : ℕ} :
    ℕ → Finset (Configuration n) → Finset (Configuration n)
  | 0, states => states
  | d + 1, states =>
      let prev := dropClosure d states
      prev ∪ prev.biUnion dropOptions

def pickupRows (n : ℕ) : ℕ → Finset (Configuration n)
  | 0 => dropClosure n {initial n}
  | k + 1 =>
      let prev := pickupRows n k
      dropClosure n (prev ∪ prev.biUnion pickupOptions)

def reversalAnswer (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun k => goal n ∉ pickupRows n k)).card

def Claim : Prop :=
    (∀ n : ℕ, IsLeast (pickupCounts n) (reversalAnswer n)) ∧
      reversalAnswer 7 = 5 

end Src.S_mo_162852


namespace Src.S_mo_162852

open List
open scoped Classical

lemma sublist_append_split {α : Type} {d p q : List α} (h : d <+ p ++ q) :
    ∃ dp dq, d = dp ++ dq ∧ dp <+ p ∧ dq <+ q := by
  induction p generalizing d with
  | nil => exact ⟨[], d, by simp, List.nil_sublist _, h⟩
  | cons a p ih =>
      cases d with
      | nil => exact ⟨[], [], rfl, List.nil_sublist _, List.nil_sublist _⟩
      | cons b d =>
          rw [List.cons_append] at h
          by_cases hab : a = b
          · subst hab
            obtain ⟨dp, dq, hd, hdp, hdq⟩ := ih (List.cons_sublist_cons.1 h)
            exact ⟨a :: dp, dq, by simp [hd], List.Sublist.cons_cons a hdp, hdq⟩
          · have hb : b :: d <+ p ++ q := by
              cases List.sublist_cons_iff.1 h with
              | inl hs => exact hs
              | inr hr =>
                  obtain ⟨r, hr1, hr2⟩ := hr
                  injection hr1 with h1 h2
                  exact absurd h1.symm hab
            obtain ⟨dp, dq, hd, hdp, hdq⟩ := ih hb
            exact ⟨dp, dq, hd, hdp.cons a, hdq⟩

def LDSLe {α : Type} [LT α] (p : List α) (m : ℕ) : Prop :=
  ∀ d, d <+ p → d.Pairwise (fun a b => b < a) → d.length ≤ m

lemma LDSLe.mono {α : Type} [LT α] {p q : List α} {m : ℕ}
    (h : LDSLe q m) (hp : p <+ q) : LDSLe p m := by
  intro d hd hdq
  exact h d (hd.trans hp) hdq

lemma LDSLe.bound_mono {α : Type} [LT α] {p : List α} {m k : ℕ}
    (h : LDSLe p m) (hm : m ≤ k) : LDSLe p k := by
  intro d hd hdq
  exact le_trans (h d hd hdq) hm

lemma LDSLe.append {α : Type} [LT α] {p q : List α} {m k : ℕ}
    (hp : LDSLe p m) (hq : LDSLe q k) : LDSLe (p ++ q) (m + k) := by
  intro d hd hdec
  obtain ⟨dp, dq, rfl, hdp, hdq⟩ := sublist_append_split hd
  have h1 : dp.length ≤ m := hp dp hdp (hdec.sublist (List.sublist_append_left dp dq))
  have h2 : dq.length ≤ k := hq dq hdq (hdec.sublist (List.sublist_append_right dp dq))
  simpa [List.length_append] using Nat.add_le_add h1 h2

lemma LDSLe.of_pairwise_lt {α : Type} [LT α] [IsTrans α (· < ·)] [Std.Irrefl ((· < ·) : α → α → Prop)] {p : List α}
    (hp : p.Pairwise (· < ·)) : LDSLe p 1 := by
  intro d hd hdec
  cases d with
  | nil => simp
  | cons a d =>
      cases d with
      | nil => simp
      | cons b ds =>
          exfalso
          have hba : b < a := (List.pairwise_cons.1 hdec).1 b (List.mem_cons_self)
          have hab : a < b := (List.pairwise_cons.1 (hp.sublist hd)).1 b (List.mem_cons_self)
          exact absurd (IsTrans.trans _ _ _ hab hba) (Std.Irrefl.irrefl a)

inductive Redistribute {α : Type} : List α → List α → List α → Prop
  | nil : Redistribute [] [] []
  | left (c : α) {B Dl Dr : List α} : Redistribute B Dl Dr → Redistribute (c :: B) (c :: Dl) Dr
  | right (c : α) {B Dl Dr : List α} : Redistribute B Dl Dr → Redistribute (c :: B) Dl (c :: Dr)

lemma Redistribute.sublist_left {α : Type} {B Dl Dr : List α}
    (h : Redistribute B Dl Dr) : Dl <+ B := by
  induction h with
  | nil => exact List.Sublist.refl []
  | left c _ ih => exact List.Sublist.cons_cons c ih
  | right c _ ih => exact ih.cons c

lemma Redistribute.sublist_right {α : Type} {B Dl Dr : List α}
    (h : Redistribute B Dl Dr) : Dr <+ B := by
  induction h with
  | nil => exact List.Sublist.refl []
  | left c _ ih => exact ih.cons c
  | right c _ ih => exact List.Sublist.cons_cons c ih

abbrev PhaseState := Stack 7 × Stack 7

inductive PhaseStep : PhaseState → PhaseState → Prop
  | left {A B Dl Dr R : Stack 7} : B ≠ [] → Redistribute B Dl Dr →
      PhaseStep (A ++ B, R) (A ++ Dl, R ++ Dr)
  | right {A B Dl Dr L : Stack 7} : B ≠ [] → Redistribute B Dl Dr →
      PhaseStep (L, A ++ B) (L ++ Dl, A ++ Dr)

def HBound (σ : PhaseState) (h : ℕ) : Prop := LDSLe σ.1 h ∧ LDSLe σ.2 h
def CBound (σ : PhaseState) (c : ℕ) : Prop := LDSLe (σ.1 ++ σ.2) c ∧ LDSLe (σ.2 ++ σ.1) c

lemma PhaseStep.bounds {σ τ : PhaseState} (hst : PhaseStep σ τ) {h c : ℕ}
    (hhc : h ≤ c) (H : HBound σ h) (C : CBound σ c) : HBound τ c ∧ CBound τ (c + h) := by
  cases hst with
  | left hB r =>
      rename_i A B Dl Dr R
      have hDlB : Dl <+ B := r.sublist_left
      have hDrB : Dr <+ B := r.sublist_right
      have hLB : A ++ B <+ A ++ B := List.Sublist.refl _
      have hτL : A ++ Dl <+ A ++ B := List.Sublist.append (List.Sublist.refl A) hDlB
      have hBL : B <+ A ++ B := List.sublist_append_right A B
      have hDrL : Dr <+ A ++ B := hDrB.trans hBL
      have hτR : R ++ Dr <+ R ++ (A ++ B) := List.Sublist.append (List.Sublist.refl R) hDrL
      have hL : LDSLe (A ++ Dl) h := H.1.mono hτL
      have hR : LDSLe (R ++ Dr) c := C.2.mono hτR
      refine ⟨⟨hL.bound_mono hhc, hR⟩, ?_⟩
      exact ⟨hL.append hR |>.bound_mono (by omega), hR.append hL |>.bound_mono (by omega)⟩
  | right hB r =>
      rename_i A B Dl Dr L
      have hDlB : Dl <+ B := r.sublist_left
      have hDrB : Dr <+ B := r.sublist_right
      have hτR : A ++ Dr <+ A ++ B := List.Sublist.append (List.Sublist.refl A) hDrB
      have hBR : B <+ A ++ B := List.sublist_append_right A B
      have hDlR : Dl <+ A ++ B := hDlB.trans hBR
      have hτL : L ++ Dl <+ L ++ (A ++ B) := List.Sublist.append (List.Sublist.refl L) hDlR
      have hR : LDSLe (A ++ Dr) h := H.2.mono hτR
      have hL : LDSLe (L ++ Dl) c := C.1.mono hτL
      refine ⟨⟨hL, hR.bound_mono hhc⟩, ?_⟩
      exact ⟨hL.append hR |>.bound_mono (by omega), hR.append hL |>.bound_mono (by omega)⟩

inductive PhaseExact : PhaseState → PhaseState → ℕ → Prop
  | refl {σ : PhaseState} : PhaseExact σ σ 0
  | step {σ τ υ : PhaseState} {k : ℕ} : PhaseStep σ τ → PhaseExact τ υ k → PhaseExact σ υ (k + 1)

def PhaseDistLe (σ τ : PhaseState) (m : ℕ) : Prop := ∃ k ≤ m, PhaseExact σ τ k

def boundPair : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | k + 1, p => boundPair k (p.2, p.2 + p.1)

lemma boundPair_le {k : ℕ} {h c : ℕ} (hhc : h ≤ c) :
    (boundPair k (h, c)).1 ≤ (boundPair k (h, c)).2 := by
  induction k generalizing h c with
  | zero => exact hhc
  | succ k ih =>
      exact ih (Nat.le_add_right c h)

lemma boundPair_add {k m : ℕ} {h c : ℕ} :
    boundPair (k + m) (h, c) = boundPair m (boundPair k (h, c)) := by
  induction k generalizing h c with
  | zero => simp [boundPair]
  | succ k ih =>
      rw [Nat.succ_add]
      change boundPair (k + m) (c, c + h) = boundPair m (boundPair k (c, c + h))
      exact ih

lemma boundPair_le_self {k : ℕ} {h c : ℕ} (hhc : h ≤ c) :
    h ≤ (boundPair k (h, c)).1 ∧ c ≤ (boundPair k (h, c)).2 := by
  induction k generalizing h c with
  | zero => exact ⟨le_refl _, le_refl _⟩
  | succ k ih =>
      have hstep : c ≤ c + h := Nat.le_add_right c h
      have := ih hstep
      exact ⟨le_trans hhc (le_trans (Nat.le_refl c) this.1), le_trans hstep this.2⟩

lemma boundPair_mono {k m : ℕ} {h c : ℕ} (hhc : h ≤ c) (hkm : k ≤ m) :
    (boundPair k (h, c)).1 ≤ (boundPair m (h, c)).1 ∧ (boundPair k (h, c)).2 ≤ (boundPair m (h, c)).2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [boundPair_add]
  have hle : (boundPair k (h, c)).1 ≤ (boundPair k (h, c)).2 := boundPair_le (k := k) hhc
  exact boundPair_le_self hle

lemma PhaseExact.bounds {σ τ : PhaseState} {k : ℕ} (hd : PhaseExact σ τ k) :
    ∀ {h c : ℕ}, h ≤ c → HBound σ h → CBound σ c →
      HBound τ (boundPair k (h, c)).1 ∧ CBound τ (boundPair k (h, c)).2 := by
  induction hd with
  | refl => exact fun _ H C => ⟨H, C⟩
  | step hst _ ih =>
      intro h c hhc H C
      have hstep := PhaseStep.bounds hst hhc H C
      exact ih (boundPair_le (k := 1) hhc) hstep.1 hstep.2

lemma PhaseDistLe.bounds {σ τ : PhaseState} {m : ℕ} (hd : PhaseDistLe σ τ m) {h c : ℕ}
    (hhc : h ≤ c) (H : HBound σ h) (C : CBound σ c) :
    HBound τ (boundPair m (h, c)).1 ∧ CBound τ (boundPair m (h, c)).2 := by
  obtain ⟨k, hkm, hex⟩ := hd
  have hb := PhaseExact.bounds hex hhc H C
  have hm := boundPair_mono hhc hkm
  exact ⟨⟨hb.1.1.bound_mono hm.1, hb.1.2.bound_mono hm.1⟩,
    ⟨hb.2.1.bound_mono hm.2, hb.2.2.bound_mono hm.2⟩⟩

lemma boundPair_three : boundPair 3 (1, 2) = (5, 8) := rfl

lemma coins_pairwise_lt (n : ℕ) : (coins n).Pairwise (· < ·) := by
  apply List.pairwise_ofFn.2
  intro i j hij
  exact hij

lemma coins_reverse_pairwise_gt (n : ℕ) :
    (coins n).reverse.Pairwise (fun a b => b < a) := by
  exact List.pairwise_reverse.2 (coins_pairwise_lt n)

def IsT (τ : PhaseState) : Prop :=
  (τ.1 = (coins 7).reverse ∧ τ.2 = []) ∨ (τ.2 = (coins 7).reverse ∧ τ.1 = [])

lemma IsT.not_HBound {τ : PhaseState} (ht : IsT τ) : ¬ HBound τ 5 := by
  intro H
  have hlen : (coins 7).reverse.length = 7 := by simp [coins]
  cases ht with
  | inl h =>
      have hd := H.1 (coins 7).reverse (by rw [h.1]) (coins_reverse_pairwise_gt 7)
      rw [hlen] at hd
      omega
  | inr h =>
      have hd := H.2 (coins 7).reverse (by rw [h.1]) (coins_reverse_pairwise_gt 7)
      rw [hlen] at hd
      omega

lemma initial_split_bounds {Dl Dr : Stack 7} (r : Redistribute (coins 7) Dl Dr) :
    HBound (Dl, Dr) 1 ∧ CBound (Dl, Dr) 2 := by
  have hDl : Dl <+ coins 7 := r.sublist_left
  have hDr : Dr <+ coins 7 := r.sublist_right
  have hp := coins_pairwise_lt 7
  have h1 : LDSLe Dl 1 := LDSLe.of_pairwise_lt (hp.sublist hDl)
  have h2 : LDSLe Dr 1 := LDSLe.of_pairwise_lt (hp.sublist hDr)
  exact ⟨⟨h1, h2⟩, ⟨h1.append h2, h2.append h1⟩⟩

lemma no_phaseDistLe_three {Dl Dr : Stack 7} (r : Redistribute (coins 7) Dl Dr) {τ : PhaseState}
    (ht : IsT τ) : ¬ PhaseDistLe (Dl, Dr) τ 3 := by
  intro hd
  have hb := initial_split_bounds r
  have hbounds := PhaseDistLe.bounds hd (by norm_num) hb.1 hb.2
  rw [boundPair_three] at hbounds
  exact IsT.not_HBound ht hbounds.1

noncomputable def pd (σ : PhaseState) : ℕ :=
  if ∃ τ, IsT τ ∧ PhaseDistLe σ τ 0 then 0
  else if ∃ τ, IsT τ ∧ PhaseDistLe σ τ 1 then 1
  else if ∃ τ, IsT τ ∧ PhaseDistLe σ τ 2 then 2
  else if ∃ τ, IsT τ ∧ PhaseDistLe σ τ 3 then 3
  else 4

lemma pd_le_four (σ : PhaseState) : pd σ ≤ 4 := by
  unfold pd
  split_ifs <;> omega

lemma PhaseDistLe.mono {σ τ : PhaseState} {m k : ℕ} (hd : PhaseDistLe σ τ m) (hm : m ≤ k) :
    PhaseDistLe σ τ k := by
  obtain ⟨j, hjm, hex⟩ := hd
  exact ⟨j, le_trans hjm hm, hex⟩

lemma PhaseDistLe.step {σ τ υ : PhaseState} {m : ℕ} (hs : PhaseStep σ τ)
    (hd : PhaseDistLe τ υ m) : PhaseDistLe σ υ (m + 1) := by
  obtain ⟨j, hjm, hex⟩ := hd
  exact ⟨j + 1, Nat.add_le_add_right hjm 1, PhaseExact.step hs hex⟩

lemma pd_le_of_dist {σ τ : PhaseState} {m : ℕ} (hd : PhaseDistLe σ τ m) (ht : IsT τ)
    (hm : m ≤ 4) : pd σ ≤ m := by
  interval_cases m <;> unfold pd <;> split_ifs <;> simp_all

lemma pd_dist_of_lt {σ : PhaseState} (h : pd σ < 4) :
    ∃ τ, IsT τ ∧ PhaseDistLe σ τ (pd σ) := by
  unfold pd at h ⊢
  split_ifs at h ⊢
  · assumption
  · assumption
  · assumption
  · assumption
  · omega

lemma pd_ge_of_not_dist3 {σ : PhaseState}
    (h : ∀ τ, IsT τ → ¬ PhaseDistLe σ τ 3) : 4 ≤ pd σ := by
  by_contra hlt
  have hlt' : pd σ < 4 := Nat.lt_of_not_ge hlt
  obtain ⟨τ, ht, hd⟩ := pd_dist_of_lt hlt'
  have h3 : PhaseDistLe σ τ 3 := hd.mono (Nat.le_of_lt_succ hlt')
  exact h τ ht h3

lemma pd_phase_step {σ τ : PhaseState} (hs : PhaseStep σ τ) : pd σ ≤ pd τ + 1 := by
  by_cases hlt : pd τ < 4
  · obtain ⟨υ, hυ, hd⟩ := pd_dist_of_lt hlt
    have hstep : PhaseDistLe σ υ (pd τ + 1) := hd.step hs
    exact pd_le_of_dist hstep hυ (by omega)
  · have h4 : pd τ = 4 := le_antisymm (pd_le_four τ) (Nat.le_of_not_lt hlt)
    have := pd_le_four σ
    omega

noncomputable def fDrop : List (Fin 7) → Stack 7 → Stack 7 → ℕ
  | [], L, R => pd (L, R)
  | c :: H, L, R => min (fDrop H (L ++ [c]) R) (fDrop H L (R ++ [c]))

lemma fDrop_ge {H : List (Fin 7)} {L R : Stack 7} {m : ℕ}
    (h : ∀ Dl Dr, Redistribute H Dl Dr → m ≤ pd (L ++ Dl, R ++ Dr)) :
    m ≤ fDrop H L R := by
  induction H generalizing L R with
  | nil =>
      have := h [] [] Redistribute.nil
      simpa [fDrop] using this
  | cons c H ih =>
      change m ≤ min (fDrop H (L ++ [c]) R) (fDrop H L (R ++ [c]))
      apply le_min
      · apply ih
        intro Dl Dr r
        have := h (c :: Dl) Dr (Redistribute.left c r)
        simpa [List.append_assoc] using this
      · apply ih
        intro Dl Dr r
        have := h Dl (c :: Dr) (Redistribute.right c r)
        simpa [List.append_assoc] using this

lemma fDrop_le_of_split {H : List (Fin 7)} {L R Dl Dr : Stack 7}
    (r : Redistribute H Dl Dr) : fDrop H L R ≤ pd (L ++ Dl, R ++ Dr) := by
  induction r generalizing L R with
  | nil => simp [fDrop]
  | left c r ih =>
      rw [fDrop]
      apply le_trans (min_le_left _ _)
      have := ih (L := L ++ [c]) (R := R)
      simpa [List.append_assoc] using this
  | right c r ih =>
      rw [fDrop]
      apply le_trans (min_le_right _ _)
      have := ih (L := L) (R := R ++ [c])
      simpa [List.append_assoc] using this

lemma Redistribute.all_left {α : Type} (H : List α) : Redistribute H H [] := by
  induction H with
  | nil => exact Redistribute.nil
  | cons c H ih => exact Redistribute.left c ih

lemma Redistribute.all_right {α : Type} (H : List α) : Redistribute H [] H := by
  induction H with
  | nil => exact Redistribute.nil
  | cons c H ih => exact Redistribute.right c ih

lemma fDrop_pickup_left {H B A R : Stack 7} (hB : B ≠ []) :
    fDrop H (A ++ B) R ≤ fDrop (B ++ H) A R + 1 := by
  have key : fDrop H (A ++ B) R - 1 ≤ fDrop (B ++ H) A R := by
    apply fDrop_ge
    intro Dl Dr r
    have hBH : B ++ H ≠ [] := List.append_ne_nil_of_left_ne_nil hB H
    have hp : PhaseStep (A ++ (B ++ H), R) (A ++ Dl, R ++ Dr) := PhaseStep.left hBH r
    have hpd := pd_phase_step hp
    have hsplit := fDrop_le_of_split (L := A ++ B) (R := R) (Redistribute.all_left H)
    have hσ : ((A ++ B) ++ H, R ++ []) = (A ++ (B ++ H), R) := by simp [List.append_assoc]
    rw [hσ] at hsplit
    exact Nat.sub_le_of_le_add (le_trans hsplit hpd)
  exact Nat.sub_le_iff_le_add.1 key

lemma fDrop_pickup_right {H B A L : Stack 7} (hB : B ≠ []) :
    fDrop H L (A ++ B) ≤ fDrop (B ++ H) L A + 1 := by
  have key : fDrop H L (A ++ B) - 1 ≤ fDrop (B ++ H) L A := by
    apply fDrop_ge
    intro Dl Dr r
    have hBH : B ++ H ≠ [] := List.append_ne_nil_of_left_ne_nil hB H
    have hp : PhaseStep (L, A ++ (B ++ H)) (L ++ Dl, A ++ Dr) := PhaseStep.right hBH r
    have hpd := pd_phase_step hp
    have hsplit := fDrop_le_of_split (L := L) (R := A ++ B) (Redistribute.all_right H)
    have hσ : (L ++ [], (A ++ B) ++ H) = (L, A ++ (B ++ H)) := by simp [List.append_assoc]
    rw [hσ] at hsplit
    exact Nat.sub_le_of_le_add (le_trans hsplit hpd)
  exact Nat.sub_le_iff_le_add.1 key

lemma PhaseDistLe.refl (σ : PhaseState) : PhaseDistLe σ σ 0 :=
  ⟨0, le_refl 0, PhaseExact.refl⟩

lemma pd_eq_zero_of_IsT {σ : PhaseState} (h : IsT σ) : pd σ = 0 := by
  unfold pd
  split_ifs with h0
  · rfl
  · exact absurd ⟨σ, h, PhaseDistLe.refl σ⟩ h0
  · exact absurd ⟨σ, h, PhaseDistLe.refl σ⟩ h0
  · exact absurd ⟨σ, h, PhaseDistLe.refl σ⟩ h0
  · exact absurd ⟨σ, h, PhaseDistLe.refl σ⟩ h0

noncomputable def f (s : Configuration 7) : ℕ :=
  if s = goal 7 then 0 else fDrop s.1 s.2.1 s.2.2 + 1

lemma f_goal : f (goal 7) = 0 := by
  unfold f
  split_ifs with h
  · rfl
  · exact absurd rfl h

lemma f_eq_zero_of_eq {s : Configuration 7} (h : s = goal 7) : f s = 0 := by
  rw [h]
  exact f_goal

lemma f_of_ne {s : Configuration 7} (h : s ≠ goal 7) :
    f s = fDrop s.1 s.2.1 s.2.2 + 1 := by
  unfold f
  split_ifs with hs
  · exact absurd hs h
  · rfl

lemma f_drop_left {c : Fin 7} {H L R : Stack 7} :
    f (c :: H, L, R) ≤ f (H, L ++ [c], R) := by
  by_cases hs : (c :: H, L, R) = goal 7
  · rw [f_eq_zero_of_eq hs]
    exact Nat.zero_le _
  · have ht : (H, L ++ [c], R) ≠ goal 7 := by
      intro hg
      have hL : L ++ [c] = [] := congrArg (fun s : Configuration 7 => s.2.1) hg
      exact List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil c []) hL
    rw [f_of_ne hs, f_of_ne ht]
    exact Nat.add_le_add_right (by rw [fDrop]; exact min_le_left _ _) 1

lemma f_drop_right {c : Fin 7} {H L R : Stack 7} :
    f (c :: H, L, R) ≤ f (H, L, R ++ [c]) := by
  by_cases hs : (c :: H, L, R) = goal 7
  · rw [f_eq_zero_of_eq hs]
    exact Nat.zero_le _
  · have ht : (H, L, R ++ [c]) ≠ goal 7 := by
      intro hg
      have hR : R ++ [c] = [] := congrArg (fun s : Configuration 7 => s.2.2) hg
      exact List.append_ne_nil_of_right_ne_nil R (List.cons_ne_nil c []) hR
    rw [f_of_ne hs, f_of_ne ht]
    exact Nat.add_le_add_right (by rw [fDrop]; exact min_le_right _ _) 1

lemma f_pickup_left {H A B R : Stack 7} (hB : B ≠ []) :
    f (H, A ++ B, R) ≤ f (B ++ H, A, R) + 1 := by
  by_cases hs : (H, A ++ B, R) = goal 7
  · rw [f_eq_zero_of_eq hs]
    exact Nat.zero_le _
  · by_cases ht : (B ++ H, A, R) = goal 7
    · have hA : A = [] := congrArg (fun s : Configuration 7 => s.2.1) ht
      have hR : R = [] := congrArg (fun s : Configuration 7 => s.2.2) ht
      have hhand : B ++ H = (coins 7).reverse := congrArg (fun s : Configuration 7 => s.1) ht
      have hfdrop : fDrop H (A ++ B) R = 0 := by
        apply Nat.eq_zero_of_le_zero
        have hle := fDrop_le_of_split (L := A ++ B) (R := R) (Redistribute.all_left H)
        have hσ : ((A ++ B) ++ H, R ++ []) = ((coins 7).reverse, []) := by
          simp [hA, hR, hhand]
        rw [hσ] at hle
        exact le_trans hle (le_of_eq (pd_eq_zero_of_IsT (Or.inl ⟨rfl, rfl⟩)))
      rw [f_of_ne hs, hfdrop]
      rw [f_eq_zero_of_eq ht]
    · rw [f_of_ne hs, f_of_ne ht]
      have hle := fDrop_pickup_left (H := H) (B := B) (A := A) (R := R) hB
      dsimp at *
      omega

lemma f_pickup_right {H A B L : Stack 7} (hB : B ≠ []) :
    f (H, L, A ++ B) ≤ f (B ++ H, L, A) + 1 := by
  by_cases hs : (H, L, A ++ B) = goal 7
  · rw [f_eq_zero_of_eq hs]
    exact Nat.zero_le _
  · by_cases ht : (B ++ H, L, A) = goal 7
    · have hL : L = [] := congrArg (fun s : Configuration 7 => s.2.1) ht
      have hA : A = [] := congrArg (fun s : Configuration 7 => s.2.2) ht
      have hhand : B ++ H = (coins 7).reverse := congrArg (fun s : Configuration 7 => s.1) ht
      have hfdrop : fDrop H L (A ++ B) = 0 := by
        apply Nat.eq_zero_of_le_zero
        have hle := fDrop_le_of_split (L := L) (R := A ++ B) (Redistribute.all_right H)
        have hσ : (L ++ [], (A ++ B) ++ H) = ([], (coins 7).reverse) := by
          simp [hL, hA, hhand]
        rw [hσ] at hle
        exact le_trans hle (le_of_eq (pd_eq_zero_of_IsT (Or.inr ⟨rfl, rfl⟩)))
      rw [f_of_ne hs, hfdrop]
      rw [f_eq_zero_of_eq ht]
    · rw [f_of_ne hs, f_of_ne ht]
      have hle := fDrop_pickup_right (H := H) (B := B) (A := A) (L := L) hB
      dsimp at *
      omega

lemma f_step {s t : Configuration 7} {k k' : ℕ} (h : Step (s, k) (t, k')) :
    f s ≤ f t + (k' - k) := by
  obtain ⟨H, L, R⟩ := s
  rcases h with ⟨hd, hcount⟩ | ⟨hp, hcount⟩
  · cases H with
    | nil => simp [dropOptions] at hd
    | cons c H =>
        simp only [dropOptions, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · subst hcount
          simpa using f_drop_left (c := c) (H := H) (L := L) (R := R)
        · subst hcount
          simpa using f_drop_right (c := c) (H := H) (L := L) (R := R)
  · subst hcount
    have hle : f (H, L, R) ≤ f t + 1 := by
      simp only [pickupOptions] at hp
      rw [Finset.mem_union] at hp
      rcases hp with hleft | hright
      · rw [Finset.mem_image] at hleft
        obtain ⟨i, hi, rfl⟩ := hleft
        rw [Finset.mem_range] at hi
        have hne : L.drop i ≠ [] := by
          intro hnil
          rw [List.drop_eq_nil_iff] at hnil
          omega
        have := f_pickup_left (H := H) (A := L.take i) (B := L.drop i) (R := R) hne
        rw [List.take_append_drop i L] at this
        exact this
      · rw [Finset.mem_image] at hright
        obtain ⟨i, hi, rfl⟩ := hright
        rw [Finset.mem_range] at hi
        have hne : R.drop i ≠ [] := by
          intro hnil
          rw [List.drop_eq_nil_iff] at hnil
          omega
        have := f_pickup_right (H := H) (A := R.take i) (B := R.drop i) (L := L) hne
        rw [List.take_append_drop i R] at this
        exact this
    have hkk : k + 1 - k = 1 := Nat.add_sub_cancel_left k 1
    rw [hkk]
    exact hle

lemma step_count_le {a b : Configuration 7 × ℕ} (h : Step (n := 7) a b) : a.2 ≤ b.2 := by
  rcases h with ⟨_, hc⟩ | ⟨_, hc⟩ <;> omega

lemma path_bounds {a b : Configuration 7 × ℕ} (h : Relation.ReflTransGen (Step (n := 7)) a b) :
    a.2 ≤ b.2 ∧ f a.1 ≤ f b.1 + (b.2 - a.2) := by
  induction h with
  | refl => exact ⟨le_refl _, by simp⟩
  | tail hab hbc ih =>
      have hstep_le := step_count_le hbc
      have hfstep := f_step hbc
      refine ⟨le_trans ih.1 hstep_le, ?_⟩
      calc
        f _ ≤ f _ + (_ - _) := ih.2
        _ ≤ (f _ + (_ - _)) + (_ - _) := Nat.add_le_add_right hfstep _
        _ = f _ + ((_ - _) + (_ - _)) := by rw [Nat.add_assoc]
        _ = f _ + (_ - _) := by rw [Nat.sub_add_sub_cancel hstep_le ih.1]

lemma pd_initial_split {Dl Dr : Stack 7} (r : Redistribute (coins 7) Dl Dr) :
    4 ≤ pd (Dl, Dr) :=
  pd_ge_of_not_dist3 (fun τ ht => no_phaseDistLe_three r ht)

lemma fDrop_initial_ge : 4 ≤ fDrop (coins 7) [] [] := by
  apply fDrop_ge
  intro Dl Dr r
  simpa using pd_initial_split r

lemma initial_ne_goal : initial 7 ≠ goal 7 := by decide

lemma f_initial_ge : 5 ≤ f (initial 7) := by
  rw [f_of_ne initial_ne_goal]
  have := fDrop_initial_ge
  dsimp [initial] at *
  omega

lemma drop_left_step {n : ℕ} {c : Fin n} {H L R : Stack n} {k : ℕ} :
    Step (n := n) ((c :: H, L, R), k) ((H, L ++ [c], R), k) := by
  apply Or.inl
  constructor
  · simp [dropOptions]
  · rfl

lemma drop_right_step {n : ℕ} {c : Fin n} {H L R : Stack n} {k : ℕ} :
    Step (n := n) ((c :: H, L, R), k) ((H, L, R ++ [c]), k) := by
  apply Or.inl
  constructor
  · simp [dropOptions]
  · rfl

lemma pickup_left_step {n : ℕ} {H A B R : Stack n} {k : ℕ} (hB : B ≠ []) :
    Step (n := n) ((H, A ++ B, R), k) ((B ++ H, A, R), k + 1) := by
  apply Or.inr
  constructor
  · have hlen : A.length < (A ++ B).length := by
      rw [List.length_append]
      have : 0 < B.length := List.length_pos_iff.2 hB
      omega
    simp only [pickupOptions]
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    exact ⟨A.length, Finset.mem_range.mpr hlen, by simp [List.drop_left, List.take_left]⟩
  · rfl

lemma pickup_right_step {n : ℕ} {H A B L : Stack n} {k : ℕ} (hB : B ≠ []) :
    Step (n := n) ((H, L, A ++ B), k) ((B ++ H, L, A), k + 1) := by
  apply Or.inr
  constructor
  · have hlen : A.length < (A ++ B).length := by
      rw [List.length_append]
      have : 0 < B.length := List.length_pos_iff.2 hB
      omega
    simp only [pickupOptions]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    exact ⟨A.length, Finset.mem_range.mpr hlen, by simp [List.drop_left, List.take_left]⟩
  · rfl

lemma dropSeq_path {n : ℕ} {H Dl Dr L R : Stack n} (r : Redistribute H Dl Dr) (k : ℕ) :
    Relation.ReflTransGen (Step (n := n)) ((H, L, R), k) (([], L ++ Dl, R ++ Dr), k) := by
  induction r generalizing L R with
  | nil => simpa using Relation.ReflTransGen.refl
  | left c r ih =>
      have ih' := ih (L := L ++ [c]) (R := R)
      apply Relation.ReflTransGen.head (drop_left_step (c := c) (L := L) (R := R) (k := k))
      simpa [List.append_assoc] using ih'
  | right c r ih =>
      have ih' := ih (L := L) (R := R ++ [c])
      apply Relation.ReflTransGen.head (drop_right_step (c := c) (L := L) (R := R) (k := k))
      simpa [List.append_assoc] using ih'

lemma coins_seven : coins 7 = [0, 1, 2, 3, 4, 5, 6] := rfl

lemma play_five : Relation.ReflTransGen (Step (n := 7)) ((initial 7), 0) ((goal 7), 5) := by
  have r1 : Redistribute (coins 7) [1, 3, 6] [0, 2, 4, 5] := by
    rw [coins_seven]
    exact Redistribute.right 0 (Redistribute.left 1 (Redistribute.right 2
      (Redistribute.left 3 (Redistribute.right 4 (Redistribute.right 5
        (Redistribute.left 6 Redistribute.nil))))))
  have d1 : Relation.ReflTransGen (Step (n := 7)) ((coins 7, [], []), 0)
      (([], [1, 3, 6], [0, 2, 4, 5]), 0) := by
    exact dropSeq_path r1 0
  have p1 : Step (n := 7) (([], [1, 3, 6], [0, 2, 4, 5]), 0)
      (([0, 2, 4, 5], [1, 3, 6], []), 1) := by
    have h := pickup_right_step (n := 7) (H := []) (A := []) (B := [0, 2, 4, 5]) (L := [1, 3, 6]) (k := 0)
      (by simp)
    simpa using h
  have r2 : Redistribute ([0, 2, 4, 5] : Stack 7) [0, 5] [2, 4] :=
    Redistribute.left 0 (Redistribute.right 2 (Redistribute.right 4
      (Redistribute.left 5 Redistribute.nil)))
  have d2 : Relation.ReflTransGen (Step (n := 7)) (([0, 2, 4, 5], [1, 3, 6], []), 1)
      (([], [1, 3, 6, 0, 5], [2, 4]), 1) := by
    exact dropSeq_path r2 1
  have p2 : Step (n := 7) (([], [1, 3, 6, 0, 5], [2, 4]), 1)
      (([1, 3, 6, 0, 5], [], [2, 4]), 2) := by
    have h := pickup_left_step (n := 7) (H := []) (A := []) (B := [1, 3, 6, 0, 5]) (R := [2, 4]) (k := 1)
      (by simp)
    simpa using h
  have r3 : Redistribute ([1, 3, 6, 0, 5] : Stack 7) [6, 5] [1, 3, 0] :=
    Redistribute.right 1 (Redistribute.right 3 (Redistribute.left 6
      (Redistribute.right 0 (Redistribute.left 5 Redistribute.nil))))
  have d3 : Relation.ReflTransGen (Step (n := 7)) (([1, 3, 6, 0, 5], [], [2, 4]), 2)
      (([], [6, 5], [2, 4, 1, 3, 0]), 2) := by
    exact dropSeq_path r3 2
  have p3 : Step (n := 7) (([], [6, 5], [2, 4, 1, 3, 0]), 2)
      (([2, 4, 1, 3, 0], [6, 5], []), 3) := by
    have h := pickup_right_step (n := 7) (H := []) (A := []) (B := [2, 4, 1, 3, 0]) (L := [6, 5]) (k := 2)
      (by simp)
    simpa using h
  have r4 : Redistribute ([2, 4, 1, 3, 0] : Stack 7) [4, 3] [2, 1, 0] :=
    Redistribute.right 2 (Redistribute.left 4 (Redistribute.right 1
      (Redistribute.left 3 (Redistribute.right 0 Redistribute.nil))))
  have d4 : Relation.ReflTransGen (Step (n := 7)) (([2, 4, 1, 3, 0], [6, 5], []), 3)
      (([], [6, 5, 4, 3], [2, 1, 0]), 3) := by
    exact dropSeq_path r4 3
  have p4 : Step (n := 7) (([], [6, 5, 4, 3], [2, 1, 0]), 3)
      (([2, 1, 0], [6, 5, 4, 3], []), 4) := by
    have h := pickup_right_step (n := 7) (H := []) (A := []) (B := [2, 1, 0]) (L := [6, 5, 4, 3]) (k := 3)
      (by simp)
    simpa using h
  have r5 : Redistribute ([2, 1, 0] : Stack 7) [2, 1, 0] [] := Redistribute.all_left _
  have d5 : Relation.ReflTransGen (Step (n := 7)) (([2, 1, 0], [6, 5, 4, 3], []), 4)
      (([], [6, 5, 4, 3, 2, 1, 0], []), 4) := by
    exact dropSeq_path r5 4
  have p5 : Step (n := 7) (([], [6, 5, 4, 3, 2, 1, 0], []), 4)
      (([6, 5, 4, 3, 2, 1, 0], [], []), 5) := by
    have h := pickup_left_step (n := 7) (H := []) (A := []) (B := [6, 5, 4, 3, 2, 1, 0]) (R := []) (k := 4)
      (by simp)
    simpa using h
  have hgoal : ([6, 5, 4, 3, 2, 1, 0] : Stack 7) = (coins 7).reverse := by
    rw [coins_seven]
    rfl
  apply Relation.ReflTransGen.trans d1
  apply Relation.ReflTransGen.trans (Relation.ReflTransGen.single p1)
  apply Relation.ReflTransGen.trans d2
  apply Relation.ReflTransGen.trans (Relation.ReflTransGen.single p2)
  apply Relation.ReflTransGen.trans d3
  apply Relation.ReflTransGen.trans (Relation.ReflTransGen.single p3)
  apply Relation.ReflTransGen.trans d4
  apply Relation.ReflTransGen.trans (Relation.ReflTransGen.single p4)
  apply Relation.ReflTransGen.trans d5
  apply Relation.ReflTransGen.trans (Relation.ReflTransGen.single p5)
  apply Relation.ReflTransGen.refl

def DropStep {n : ℕ} (s t : Configuration n) : Prop := t ∈ dropOptions s

inductive DropExact {n : ℕ} : Configuration n → Configuration n → ℕ → Prop
  | refl {s : Configuration n} : DropExact s s 0
  | snoc {s t u : Configuration n} {e : ℕ} : DropExact s t e → DropStep t u → DropExact s u (e + 1)

lemma DropStep.total_length {n : ℕ} {s t : Configuration n} (h : DropStep s t) :
    s.1.length + s.2.1.length + s.2.2.length = t.1.length + t.2.1.length + t.2.2.length := by
  obtain ⟨hand, L, R⟩ := s
  cases hand with
  | nil => simp [DropStep, dropOptions] at h
  | cons c H =>
      simp only [DropStep, dropOptions, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega

lemma DropStep.hand_length {n : ℕ} {s t : Configuration n} (h : DropStep s t) :
    s.1.length = t.1.length + 1 := by
  obtain ⟨hand, L, R⟩ := s
  cases hand with
  | nil => simp [DropStep, dropOptions] at h
  | cons c H =>
      simp only [DropStep, dropOptions, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> simp

lemma DropExact.total_length {n : ℕ} {s t : Configuration n} {e : ℕ} (h : DropExact s t e) :
    s.1.length + s.2.1.length + s.2.2.length = t.1.length + t.2.1.length + t.2.2.length := by
  induction h with
  | refl => rfl
  | snoc _ hstep ih => exact ih.trans (DropStep.total_length hstep)

lemma DropExact.hand_length {n : ℕ} {s t : Configuration n} {e : ℕ} (h : DropExact s t e) :
    s.1.length = t.1.length + e := by
  induction h with
  | refl => simp
  | snoc _ hstep ih =>
      have := DropStep.hand_length hstep
      omega

lemma subset_dropClosure {n d : ℕ} {S : Finset (Configuration n)} : S ⊆ dropClosure d S := by
  induction d with
  | zero => exact Finset.Subset.refl S
  | succ d ih =>
      intro s hs
      have := ih hs
      exact Finset.mem_union_left _ this

lemma mem_dropClosure_iff {n d : ℕ} {S : Finset (Configuration n)} {s : Configuration n} :
    s ∈ dropClosure d S ↔ ∃ t ∈ S, ∃ e ≤ d, DropExact t s e := by
  induction d generalizing s with
  | zero =>
      constructor
      · intro hs
        exact ⟨s, hs, 0, le_refl 0, DropExact.refl⟩
      · rintro ⟨t, ht, e, he, hex⟩
        have : e = 0 := Nat.eq_zero_of_le_zero he
        subst this
        cases hex
        exact ht
  | succ d ih =>
      constructor
      · intro hs
        change s ∈ dropClosure d S ∪ (dropClosure d S).biUnion dropOptions at hs
        rw [Finset.mem_union] at hs
        rcases hs with hprev | hbi
        · obtain ⟨t, ht, e, he, hex⟩ := ih.1 hprev
          exact ⟨t, ht, e, le_trans he (Nat.le_succ d), hex⟩
        · rw [Finset.mem_biUnion] at hbi
          obtain ⟨t, ht, hst⟩ := hbi
          obtain ⟨u, hu, e, he, hex⟩ := ih.1 ht
          exact ⟨u, hu, e + 1, Nat.add_le_add_right he 1, DropExact.snoc hex hst⟩
      · rintro ⟨t, ht, e, he, hex⟩
        cases e with
        | zero =>
            cases hex
            exact subset_dropClosure (n := n) (d := d + 1) ht
        | succ e =>
            cases hex with
            | snoc hex hstep =>
                have hu : _ ∈ dropClosure d S := ih.2 ⟨t, ht, e, Nat.le_of_succ_le_succ he, hex⟩
                change s ∈ dropClosure d S ∪ (dropClosure d S).biUnion dropOptions
                apply Finset.mem_union_right
                rw [Finset.mem_biUnion]
                exact ⟨_, hu, hstep⟩

lemma dropClosure_closed {n : ℕ} {S : Finset (Configuration n)}
    (hS : ∀ u ∈ S, u.1.length ≤ n) {s t : Configuration n}
    (hs : s ∈ dropClosure n S) (ht : t ∈ dropOptions s) : t ∈ dropClosure n S := by
  obtain ⟨u, hu, e, he, hex⟩ := (mem_dropClosure_iff.1 hs)
  have hlen := DropExact.hand_length hex
  have hsne : s.1 ≠ [] := by
    intro hnil
    obtain ⟨hand, L, R⟩ := s
    simp only at hnil
    subst hnil
    simp [dropOptions] at ht
  have hspos : 0 < s.1.length := List.length_pos_iff.2 hsne
  have hulen := hS u hu
  have hstep : DropStep s t := ht
  apply mem_dropClosure_iff.2
  exact ⟨u, hu, e + 1, by omega, hex.snoc hstep⟩

lemma pickup_total_length {n : ℕ} {s t : Configuration n} (ht : t ∈ pickupOptions s) :
    s.1.length + s.2.1.length + s.2.2.length = t.1.length + t.2.1.length + t.2.2.length := by
  obtain ⟨H, L, R⟩ := s
  simp only [pickupOptions] at ht
  rw [Finset.mem_union] at ht
  rcases ht with hleft | hright
  · rw [Finset.mem_image] at hleft
    obtain ⟨i, hi, rfl⟩ := hleft
    rw [Finset.mem_range] at hi
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  · rw [Finset.mem_image] at hright
    obtain ⟨i, hi, rfl⟩ := hright
    rw [Finset.mem_range] at hi
    simp only [List.length_append, List.length_take, List.length_drop]
    omega

lemma rows_total_length {n k : ℕ} {s : Configuration n} (hs : s ∈ pickupRows n k) :
    s.1.length + s.2.1.length + s.2.2.length = n := by
  induction k generalizing s with
  | zero =>
      obtain ⟨t, ht, e, he, hex⟩ := (mem_dropClosure_iff.1 hs)
      rw [Finset.mem_singleton] at ht
      subst ht
      have := DropExact.total_length hex
      simpa [initial, coins] using this.symm
  | succ k ih =>
      obtain ⟨t, ht, e, he, hex⟩ := (mem_dropClosure_iff.1 hs)
      have hdt := DropExact.total_length hex
      change t ∈ pickupRows n k ∪ (pickupRows n k).biUnion pickupOptions at ht
      rw [Finset.mem_union] at ht
      rcases ht with hprev | hbi
      · have := ih hprev
        omega
      · rw [Finset.mem_biUnion] at hbi
        obtain ⟨u, hu, hut⟩ := hbi
        have h1 := ih hu
        have h2 := pickup_total_length hut
        omega

lemma rows_hand_length_le {n k : ℕ} {s : Configuration n} (hs : s ∈ pickupRows n k) :
    s.1.length ≤ n := by
  have := rows_total_length hs
  omega

lemma rows_drop_closed {n k : ℕ} {s t : Configuration n} (hs : s ∈ pickupRows n k)
    (ht : t ∈ dropOptions s) : t ∈ pickupRows n k := by
  cases k with
  | zero =>
      apply dropClosure_closed (S := {initial n}) (s := s) (t := t) ?_ hs ht
      intro u hu
      rw [Finset.mem_singleton] at hu
      subst hu
      simp [initial, coins]
  | succ k =>
      apply dropClosure_closed (S := pickupRows n k ∪ (pickupRows n k).biUnion pickupOptions)
        (s := s) (t := t) ?_ hs ht
      intro u hu
      change u ∈ pickupRows n k ∪ (pickupRows n k).biUnion pickupOptions at hu
      rw [Finset.mem_union] at hu
      rcases hu with hprev | hbi
      · exact rows_hand_length_le hprev
      · rw [Finset.mem_biUnion] at hbi
        obtain ⟨v, hv, huv⟩ := hbi
        have h1 := rows_total_length hv
        have h2 := pickup_total_length huv
        omega

lemma drop_step {n : ℕ} {s t : Configuration n} {k : ℕ} (ht : t ∈ dropOptions s) :
    Step (n := n) (s, k) (t, k) :=
  Or.inl ⟨ht, rfl⟩

lemma pickup_step {n : ℕ} {s t : Configuration n} {k : ℕ} (ht : t ∈ pickupOptions s) :
    Step (n := n) (s, k) (t, k + 1) :=
  Or.inr ⟨ht, rfl⟩

lemma DropExact.to_path {n : ℕ} {s t : Configuration n} {e k : ℕ} (h : DropExact s t e) :
    Relation.ReflTransGen (Step (n := n)) (s, k) (t, k) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | snoc _ hstep ih => exact ih.trans (Relation.ReflTransGen.single (drop_step hstep))

lemma rows_subset_succ {n k : ℕ} : pickupRows n k ⊆ pickupRows n (k + 1) := by
  intro s hs
  apply subset_dropClosure
  exact Finset.mem_union_left _ hs

lemma rows_mono {n k l : ℕ} (h : k ≤ l) : pickupRows n k ⊆ pickupRows n l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih =>
      apply Finset.Subset.trans ih
      exact rows_subset_succ (n := n) (k := k + d)

lemma rows_sound {n k : ℕ} {s : Configuration n} (hs : s ∈ pickupRows n k) :
    ∃ j ≤ k, Relation.ReflTransGen (Step (n := n)) (initial n, 0) (s, j) := by
  induction k generalizing s with
  | zero =>
      obtain ⟨t, ht, e, he, hex⟩ := (mem_dropClosure_iff.1 hs)
      rw [Finset.mem_singleton] at ht
      subst ht
      exact ⟨0, le_refl 0, hex.to_path⟩
  | succ k ih =>
      obtain ⟨t, ht, e, he, hex⟩ := (mem_dropClosure_iff.1 hs)
      change t ∈ pickupRows n k ∪ (pickupRows n k).biUnion pickupOptions at ht
      rw [Finset.mem_union] at ht
      rcases ht with hprev | hbi
      · obtain ⟨j, hj, hpath⟩ := ih hprev
        exact ⟨j, le_trans hj (Nat.le_succ k), hpath.trans hex.to_path⟩
      · rw [Finset.mem_biUnion] at hbi
        obtain ⟨u, hu, hut⟩ := hbi
        obtain ⟨j, hj, hpath⟩ := ih hu
        exact ⟨j + 1, Nat.add_le_add_right hj 1,
          (hpath.trans (Relation.ReflTransGen.single (pickup_step hut))).trans hex.to_path⟩

lemma rows_step {n k k' : ℕ} {s t : Configuration n} (hs : s ∈ pickupRows n k)
    (h : Step (n := n) (s, k) (t, k')) : t ∈ pickupRows n k' := by
  rcases h with ⟨hd, hc⟩ | ⟨hp, hc⟩
  · have := rows_drop_closed hs hd
    subst hc
    exact this
  · have hbase : t ∈ pickupRows n k ∪ (pickupRows n k).biUnion pickupOptions := by
      apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      exact ⟨s, hs, hp⟩
    have hmem : t ∈ pickupRows n (k + 1) := subset_dropClosure hbase
    subst hc
    exact hmem

lemma rows_complete_aux {n : ℕ} {a b : Configuration n × ℕ}
    (h : Relation.ReflTransGen (Step (n := n)) a b) :
    a = (initial n, 0) → b.1 ∈ pickupRows n b.2 := by
  induction h with
  | refl =>
      intro ha
      subst ha
      apply subset_dropClosure
      exact Finset.mem_singleton_self _
  | tail hab hbc ih =>
      intro ha
      exact rows_step (ih ha) hbc

lemma rows_complete {n k : ℕ} {s : Configuration n} {j : ℕ} (hj : j ≤ k)
    (h : Relation.ReflTransGen (Step (n := n)) (initial n, 0) (s, j)) :
    s ∈ pickupRows n k := by
  have := rows_complete_aux h rfl
  exact rows_mono hj this

lemma transfer_path {n : ℕ} {L R : Stack n} {k : ℕ} :
    Relation.ReflTransGen (Step (n := n)) (([], L, R), k)
      (([], [], R ++ L.reverse), k + L.length) := by
  induction L using List.reverseRecOn generalizing R k with
  | nil =>
      simpa using Relation.ReflTransGen.refl
  | append_singleton L c ih =>
      have pickup := pickup_left_step (n := n) (H := []) (A := L) (B := [c]) (R := R) (k := k)
        (by simp)
      have drop := drop_right_step (n := n) (c := c) (H := []) (L := L) (R := R) (k := k + 1)
      have ih' := ih (R := R ++ [c]) (k := k + 1)
      have hfinal : (([], [], R ++ (L ++ [c]).reverse) : Configuration n) = (([], [], (R ++ [c]) ++ L.reverse) : Configuration n) := by
        simp [List.reverse_append, List.append_assoc]
      have hcount : k + (L ++ [c]).length = (k + 1) + L.length := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      rw [hfinal, hcount]
      apply Relation.ReflTransGen.head pickup
      apply Relation.ReflTransGen.head drop
      -- pickup result hand [c] ++ [] needs reduction
      simpa using ih'

lemma Redistribute.prefix_left {α : Type} {H : List α} (c : α) :
    Redistribute (H ++ [c]) H [c] := by
  induction H with
  | nil => exact Redistribute.right c Redistribute.nil
  | cons a H ih => exact Redistribute.left a ih

lemma upper_path {n : ℕ} (hn : 0 < n) :
    Relation.ReflTransGen (Step (n := n)) (initial n, 0) (goal n, n) := by
  have hne : coins n ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp [coins] at hlen
    omega
  set H := (coins n).dropLast
  set c := (coins n).getLast hne
  have hsplit : H ++ [c] = coins n := List.dropLast_append_getLast hne
  have hr : Redistribute (coins n) H [c] := by
    rw [← hsplit]
    exact Redistribute.prefix_left c
  have dpath : Relation.ReflTransGen (Step (n := n)) ((coins n, [], []), 0) (([], H, [c]), 0) := by
    exact dropSeq_path hr 0
  have tpath := transfer_path (n := n) (L := H) (R := [c]) (k := 0)
  have hrev : [c] ++ H.reverse = (coins n).reverse := by
    have := congrArg List.reverse hsplit
    simpa [List.reverse_append] using this
  rw [hrev] at tpath
  have hlenH : H.length = n - 1 := by
    simp [H, List.length_dropLast, coins]
  have ppath := pickup_right_step (n := n) (H := []) (A := []) (B := (coins n).reverse) (L := [])
    (k := 0 + H.length) (by
      intro hnil
      have := congrArg List.length hnil
      simp [coins] at this
      omega)
  have hcount : (0 + H.length) + 1 = n := by omega
  rw [hcount] at ppath
  -- combine
  have h1 : Relation.ReflTransGen (Step (n := n)) (initial n, 0) (([], H, [c]), 0) := dpath
  have h2 : Relation.ReflTransGen (Step (n := n)) (([], H, [c]), 0)
      (([], [], (coins n).reverse), 0 + H.length) := tpath
  have h3 : Relation.ReflTransGen (Step (n := n)) (([], [], (coins n).reverse), 0 + H.length)
      (goal n, n) := by
    apply Relation.ReflTransGen.single
    -- ppath has hand reverse ++ [] and right table []
    simpa [goal] using ppath
  exact h1.trans (h2.trans h3)

lemma upper_path_all (n : ℕ) :
    ∃ k ≤ n, Relation.ReflTransGen (Step (n := n)) (initial n, 0) (goal n, k) := by
  cases n with
  | zero =>
      exact ⟨0, le_refl 0, by simpa [initial, goal, coins] using Relation.ReflTransGen.refl⟩
  | succ m =>
      exact ⟨m + 1, le_refl _, upper_path (Nat.succ_pos m)⟩

lemma goal_mem_rows_self (n : ℕ) : goal n ∈ pickupRows n n := by
  obtain ⟨k, hk, hpath⟩ := upper_path_all n
  exact rows_complete hk hpath

lemma mem_filter_initial_segment {n : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hdown : ∀ {j k : ℕ}, j ≤ k → P k → P j) {k : ℕ} :
    k ∈ (Finset.range n).filter P ↔ k < ((Finset.range n).filter P).card := by
  set F := (Finset.range n).filter P with hF
  set a := F.card with ha
  have ha_le : a ≤ n := by
    have := Finset.card_le_card (Finset.filter_subset P (Finset.range n))
    simpa [F, a, Finset.card_range] using this
  constructor
  · intro hk
    by_contra hlt
    have hak : a ≤ k := Nat.le_of_not_lt hlt
    have hsub : Finset.range a ⊆ F := by
      intro j hj
      rw [Finset.mem_range] at hj
      apply Finset.mem_filter.2
      constructor
      · exact Finset.mem_range.2 (lt_of_lt_of_le hj ha_le)
      · exact hdown (le_trans (le_of_lt hj) hak) (Finset.mem_filter.1 hk).2
    have heq : Finset.range a = F :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range a])
    have hk' : k ∈ Finset.range a := by rw [heq]; exact hk
    exact hlt (Finset.mem_range.1 hk')
  · intro hk
    by_contra hkF
    have hsub : F ⊆ Finset.range k := by
      intro j hj
      rw [Finset.mem_range]
      by_contra hjk
      have hkj : k ≤ j := Nat.le_of_not_lt hjk
      have hjP : P j := (Finset.mem_filter.1 hj).2
      have hkP : P k := hdown hkj hjP
      apply hkF
      apply Finset.mem_filter.2
      exact ⟨Finset.mem_range.2 (lt_of_lt_of_le hk ha_le), hkP⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    exact not_lt_of_ge hcard hk

lemma goal_not_mem_rows_of_le {n j k : ℕ} (hjk : j ≤ k) (hk : goal n ∉ pickupRows n k) :
    goal n ∉ pickupRows n j := by
  intro hg
  exact hk (rows_mono hjk hg)

lemma answer_mem_iff {n k : ℕ} :
    k ∈ (Finset.range n).filter (fun k => goal n ∉ pickupRows n k) ↔ k < reversalAnswer n := by
  unfold reversalAnswer
  apply mem_filter_initial_segment
  intro j k hjk hk
  exact goal_not_mem_rows_of_le hjk hk

lemma reversalAnswer_le (n : ℕ) : reversalAnswer n ≤ n := by
  unfold reversalAnswer
  have := Finset.card_le_card (Finset.filter_subset (fun k => goal n ∉ pickupRows n k) (Finset.range n))
  simpa [Finset.card_range] using this

lemma goal_mem_rows_answer (n : ℕ) : goal n ∈ pickupRows n (reversalAnswer n) := by
  by_cases h : reversalAnswer n < n
  · by_contra hg
    have hmem : reversalAnswer n ∈ (Finset.range n).filter (fun k => goal n ∉ pickupRows n k) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 h, hg⟩
    have := (answer_mem_iff.1 hmem)
    omega
  · have heq : reversalAnswer n = n := le_antisymm (reversalAnswer_le n) (Nat.le_of_not_lt h)
    rw [heq]
    exact goal_mem_rows_self n

lemma answer_le_of_count {n k : ℕ} (hk : k ∈ pickupCounts n) : reversalAnswer n ≤ k := by
  by_contra hlt
  have hkans : k < reversalAnswer n := Nat.lt_of_not_ge hlt
  have hmem := (answer_mem_iff.2 hkans)
  have hgoal := rows_complete (le_refl k) hk
  exact (Finset.mem_filter.1 hmem).2 hgoal

lemma answer_mem_counts (n : ℕ) : reversalAnswer n ∈ pickupCounts n := by
  obtain ⟨j, hj, hpath⟩ := rows_sound (goal_mem_rows_answer n)
  have hcount : j ∈ pickupCounts n := by
    simpa [pickupCounts] using hpath
  have hle := answer_le_of_count hcount
  have hjeq : j = reversalAnswer n := le_antisymm hj hle
  subst hjeq
  simpa [pickupCounts] using hpath

lemma isLeast_pickupCounts (n : ℕ) : IsLeast (pickupCounts n) (reversalAnswer n) := by
  refine ⟨answer_mem_counts n, ?_⟩
  intro k hk
  exact answer_le_of_count hk

lemma f_initial_le : f (initial 7) ≤ 5 := by
  have hb := (path_bounds play_five).2
  dsimp at hb
  rw [f_goal] at hb
  simpa using hb

lemma f_initial_eq : f (initial 7) = 5 :=
  le_antisymm f_initial_le f_initial_ge

lemma five_le_of_path {k : ℕ}
    (h : Relation.ReflTransGen (Step (n := 7)) (initial 7, 0) (goal 7, k)) : 5 ≤ k := by
  have hb := (path_bounds h).2
  dsimp at hb
  rw [f_initial_eq, f_goal] at hb
  simpa using hb

lemma play_five_count : 5 ∈ pickupCounts 7 := by
  simpa [pickupCounts] using play_five

lemma reversalAnswer_le_five : reversalAnswer 7 ≤ 5 :=
  answer_le_of_count play_five_count

lemma goal_not_mem_rows_of_lt_five {k : ℕ} (hk : k < 5) : goal 7 ∉ pickupRows 7 k := by
  intro hg
  obtain ⟨j, hj, hpath⟩ := rows_sound hg
  have := five_le_of_path hpath
  omega

lemma five_le_reversalAnswer : 5 ≤ reversalAnswer 7 := by
  unfold reversalAnswer
  have hsub : Finset.range 5 ⊆ (Finset.range 7).filter (fun k => goal 7 ∉ pickupRows 7 k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_range.2 (lt_trans hk (by norm_num)), goal_not_mem_rows_of_lt_five hk⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_range] at this

lemma reversalAnswer_seven : reversalAnswer 7 = 5 :=
  le_antisymm reversalAnswer_le_five five_le_reversalAnswer

end Src.S_mo_162852

theorem Task.claim_holds : Src.S_mo_162852.Claim := by
  exact ⟨Src.S_mo_162852.isLeast_pickupCounts, Src.S_mo_162852.reversalAnswer_seven⟩

namespace Src.S_mo_162852

/-! ## Bridge to the merged statement -/

/-- Our configurations as merged states: coin labels as natural numbers, table stacks read top to bottom. -/
def toState {n : ℕ} (c : Configuration n) : OMA.S_mo_162852.State :=
  (c.1.map Fin.val, (c.2.1.map Fin.val).reverse, (c.2.2.map Fin.val).reverse)

lemma toState_injective {n : ℕ} : Function.Injective (toState (n := n)) := by
  rintro ⟨h, l, r⟩ ⟨h', l', r'⟩ he
  simp only [toState, Prod.mk.injEq, List.reverse_inj] at he
  obtain ⟨h1, h2, h3⟩ := he
  have hi : Function.Injective (List.map (Fin.val : Fin n → ℕ)) :=
    List.map_injective_iff.2 Fin.val_injective
  rw [hi h1, hi h2, hi h3]

lemma coins_map_val (n : ℕ) : (coins n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp [coins]

lemma toState_initial (n : ℕ) : toState (initial n) = OMA.S_mo_162852.initial n := by
  simp only [toState, initial, OMA.S_mo_162852.initial, coins_map_val, List.map_nil, List.reverse_nil]

lemma toState_goal (n : ℕ) : toState (goal n) = OMA.S_mo_162852.flipped n := by
  simp only [toState, goal, OMA.S_mo_162852.flipped, List.map_reverse, coins_map_val, List.map_nil,
    List.reverse_nil]

lemma drop_toState {n : ℕ} {s t : Configuration n} (h : t ∈ dropOptions s) :
    OMA.S_mo_162852.Drop (toState s) (toState t) := by
  obtain ⟨H, L, R⟩ := s
  cases H with
  | nil => simp [dropOptions] at h
  | cons c H =>
      simp only [dropOptions, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · have key := OMA.S_mo_162852.Drop.left c.val (H.map Fin.val) (L.map Fin.val).reverse
          (R.map Fin.val).reverse
        simpa only [toState, List.map_cons, List.map_append, List.map_nil, List.reverse_append,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] using key
      · have key := OMA.S_mo_162852.Drop.right c.val (H.map Fin.val) (L.map Fin.val).reverse
          (R.map Fin.val).reverse
        simpa only [toState, List.map_cons, List.map_append, List.map_nil, List.reverse_append,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] using key

lemma pick_toState {n : ℕ} {s t : Configuration n} (h : t ∈ pickupOptions s) :
    OMA.S_mo_162852.Pick (toState s) (toState t) := by
  obtain ⟨H, L, R⟩ := s
  simp only [pickupOptions, Finset.mem_union, Finset.mem_image, Finset.mem_range] at h
  rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have hlen : 0 < ((L.drop i).map Fin.val).reverse.length := by
      simp only [List.length_reverse, List.length_map, List.length_drop]
      omega
    have hp : ((L.drop i).map Fin.val).reverse ≠ [] := List.ne_nil_of_length_pos hlen
    have key := OMA.S_mo_162852.Pick.left (H.map Fin.val) _ ((L.take i).map Fin.val).reverse
      (R.map Fin.val).reverse hp
    have e : (L.map Fin.val).reverse =
        ((L.drop i).map Fin.val).reverse ++ ((L.take i).map Fin.val).reverse := by
      rw [← List.reverse_append, ← List.map_append, List.take_append_drop]
    simp only [toState, List.map_append]
    rw [e]
    simpa only [List.reverse_reverse] using key
  · have hlen : 0 < ((R.drop i).map Fin.val).reverse.length := by
      simp only [List.length_reverse, List.length_map, List.length_drop]
      omega
    have hp : ((R.drop i).map Fin.val).reverse ≠ [] := List.ne_nil_of_length_pos hlen
    have key := OMA.S_mo_162852.Pick.right (H.map Fin.val) (L.map Fin.val).reverse _
      ((R.take i).map Fin.val).reverse hp
    have e : (R.map Fin.val).reverse =
        ((R.drop i).map Fin.val).reverse ++ ((R.take i).map Fin.val).reverse := by
      rw [← List.reverse_append, ← List.map_append, List.take_append_drop]
    simp only [toState, List.map_append]
    rw [e]
    simpa only [List.reverse_reverse] using key

lemma src_run {n : ℕ} {g : Configuration n} {K : ℕ} {a : Configuration n × ℕ}
    (h : Relation.ReflTransGen (Step (n := n)) a (g, K)) :
    a.2 ≤ K ∧ OMA.S_mo_162852.Run (toState a.1) (K - a.2) (toState g) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨le_refl _, by simpa using OMA.S_mo_162852.Run.done _⟩
  | @head a b hab _ ih =>
      obtain ⟨hle, hrun⟩ := ih
      rcases hab with ⟨hd, hc⟩ | ⟨hp, hc⟩
      · rw [hc] at hle hrun
        exact ⟨hle, OMA.S_mo_162852.Run.drop (drop_toState hd) hrun⟩
      · rw [hc] at hle hrun
        have e : K - a.2 = (K - (a.2 + 1)) + 1 := by omega
        rw [e]
        exact ⟨by omega, OMA.S_mo_162852.Run.pick (pick_toState hp) hrun⟩

lemma run_src {s u : OMA.S_mo_162852.State} {k : ℕ} (h : OMA.S_mo_162852.Run s k u) :
    ∀ {n : ℕ} (c g : Configuration n), toState c = s → toState g = u → ∀ j : ℕ,
      Relation.ReflTransGen (Step (n := n)) (c, j) (g, j + k) := by
  induction h with
  | done s =>
      intro n c g hc hg j
      rw [toState_injective (hc.trans hg.symm)]
      exact Relation.ReflTransGen.refl
  | drop hd _ ih =>
      intro n c g hc hg j
      cases hd with
      | left a h l r =>
          obtain ⟨H, L, R⟩ := c
          simp only [toState, Prod.mk.injEq] at hc
          obtain ⟨h1, h2, h3⟩ := hc
          obtain ⟨x, H', rfl, hx, hH⟩ := List.map_eq_cons_iff.1 h1
          refine Relation.ReflTransGen.head (drop_left_step (c := x) (H := H') (L := L) (R := R) (k := j))
            (ih (H', L ++ [x], R) g ?_ hg j)
          simp only [toState, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, hx, hH, h2, h3]
      | right a h l r =>
          obtain ⟨H, L, R⟩ := c
          simp only [toState, Prod.mk.injEq] at hc
          obtain ⟨h1, h2, h3⟩ := hc
          obtain ⟨x, H', rfl, hx, hH⟩ := List.map_eq_cons_iff.1 h1
          refine Relation.ReflTransGen.head (drop_right_step (c := x) (H := H') (L := L) (R := R) (k := j))
            (ih (H', L, R ++ [x]) g ?_ hg j)
          simp only [toState, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, hx, hH, h2, h3]
  | @pick _ _ _ k hp _ ih =>
      intro n c g hc hg j
      have hjk : j + (k + 1) = (j + 1) + k := by omega
      rw [hjk]
      cases hp with
      | left h p q r hp =>
          obtain ⟨H, L, R⟩ := c
          simp only [toState, Prod.mk.injEq] at hc
          obtain ⟨h1, h2, h3⟩ := hc
          have h2' : L.map Fin.val = q.reverse ++ p.reverse := by
            rw [← List.reverse_reverse (L.map Fin.val), h2, List.reverse_append]
          obtain ⟨A, B, rfl, hA, hB⟩ := List.map_eq_append_iff.1 h2'
          have hBne : B ≠ [] := by
            rintro rfl
            exact hp (List.reverse_eq_nil_iff.1 hB.symm)
          refine Relation.ReflTransGen.head
            (pickup_left_step (H := H) (A := A) (B := B) (R := R) (k := j) hBne)
            (ih (B ++ H, A, R) g ?_ hg (j + 1))
          simp only [toState, List.map_append, hA, hB, h1, h3, List.reverse_reverse]
      | right h l p q hp =>
          obtain ⟨H, L, R⟩ := c
          simp only [toState, Prod.mk.injEq] at hc
          obtain ⟨h1, h2, h3⟩ := hc
          have h3' : R.map Fin.val = q.reverse ++ p.reverse := by
            rw [← List.reverse_reverse (R.map Fin.val), h3, List.reverse_append]
          obtain ⟨A, B, rfl, hA, hB⟩ := List.map_eq_append_iff.1 h3'
          have hBne : B ≠ [] := by
            rintro rfl
            exact hp (List.reverse_eq_nil_iff.1 hB.symm)
          refine Relation.ReflTransGen.head
            (pickup_right_step (H := H) (A := A) (B := B) (L := L) (k := j) hBne)
            (ih (B ++ H, L, A) g ?_ hg (j + 1))
          simp only [toState, List.map_append, hA, hB, h1, h2, List.reverse_reverse]

lemma run_iff (n k : ℕ) :
    OMA.S_mo_162852.Run (OMA.S_mo_162852.initial n) k (OMA.S_mo_162852.flipped n) ↔
      k ∈ pickupCounts n := by
  constructor
  · intro h
    have key := run_src h (initial n) (goal n) (toState_initial n) (toState_goal n) 0
    rw [Nat.zero_add] at key
    exact key
  · intro h
    have key := (src_run (a := (initial n, 0)) h).2
    rw [toState_initial, toState_goal, Nat.sub_zero] at key
    exact key

lemma falls_iff {h l r : List ℕ} {t : OMA.S_mo_162852.State} :
    t ∈ OMA.S_mo_162852.falls h l r ↔ Relation.ReflTransGen OMA.S_mo_162852.Drop (h, l, r) t := by
  induction h generalizing l r with
  | nil =>
      simp only [OMA.S_mo_162852.falls, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact Relation.ReflTransGen.refl
      · intro ht
        rcases Relation.ReflTransGen.cases_head ht with he | ⟨c, hc, _⟩
        · exact he.symm
        · cases hc
  | cons a h ih =>
      simp only [OMA.S_mo_162852.falls, Finset.mem_insert, Finset.mem_union, ih]
      constructor
      · rintro (rfl | ht | ht)
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.head (OMA.S_mo_162852.Drop.left a h l r) ht
        · exact Relation.ReflTransGen.head (OMA.S_mo_162852.Drop.right a h l r) ht
      · intro ht
        rcases Relation.ReflTransGen.cases_head ht with he | ⟨c, hc, hct⟩
        · exact Or.inl he.symm
        · cases hc with
          | left => exact Or.inr (Or.inl hct)
          | right => exact Or.inr (Or.inr hct)

lemma lifts_iff {s u : OMA.S_mo_162852.State} :
    u ∈ OMA.S_mo_162852.lifts s ↔ OMA.S_mo_162852.Pick s u := by
  obtain ⟨h, l, r⟩ := s
  simp only [OMA.S_mo_162852.lifts, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · have hp : l.take (i + 1) ≠ [] :=
        List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
      have key := OMA.S_mo_162852.Pick.left h (l.take (i + 1)) (l.drop (i + 1)) r hp
      rwa [List.take_append_drop] at key
    · have hp : r.take (i + 1) ≠ [] :=
        List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
      have key := OMA.S_mo_162852.Pick.right h l (r.take (i + 1)) (r.drop (i + 1)) hp
      rwa [List.take_append_drop] at key
  · intro hp
    cases hp with
    | left _ p q _ hp =>
        have hpos : 0 < p.length := List.length_pos_iff.2 hp
        have e : p.length - 1 + 1 = p.length := by omega
        refine Or.inl ⟨p.length - 1, by rw [List.length_append]; omega, ?_⟩
        rw [e, List.take_left, List.drop_left]
    | right _ _ p q hp =>
        have hpos : 0 < p.length := List.length_pos_iff.2 hp
        have e : p.length - 1 + 1 = p.length := by omega
        refine Or.inr ⟨p.length - 1, by rw [List.length_append]; omega, ?_⟩
        rw [e, List.take_left, List.drop_left]

lemma run_cases {s u : OMA.S_mo_162852.State} {k : ℕ} (h : OMA.S_mo_162852.Run s k u) :
    (k = 0 ∧ Relation.ReflTransGen OMA.S_mo_162852.Drop s u) ∨
      ∃ t v j, k = j + 1 ∧ Relation.ReflTransGen OMA.S_mo_162852.Drop s t ∧
        OMA.S_mo_162852.Pick t v ∧ OMA.S_mo_162852.Run v j u := by
  induction h with
  | done s => exact Or.inl ⟨rfl, Relation.ReflTransGen.refl⟩
  | drop hd _ ih =>
      rcases ih with ⟨hk, hdr⟩ | ⟨t, v, j, hk, hdr, hp, hr⟩
      · exact Or.inl ⟨hk, Relation.ReflTransGen.head hd hdr⟩
      · exact Or.inr ⟨t, v, j, hk, Relation.ReflTransGen.head hd hdr, hp, hr⟩
  | pick hp hr _ =>
      exact Or.inr ⟨_, _, _, rfl, Relation.ReflTransGen.refl, hp, hr⟩

lemma run_of_drops {s t u : OMA.S_mo_162852.State} {k : ℕ}
    (h : Relation.ReflTransGen OMA.S_mo_162852.Drop s t) (hr : OMA.S_mo_162852.Run t k u) :
    OMA.S_mo_162852.Run s k u := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hr
  | head hd _ ih => exact OMA.S_mo_162852.Run.drop hd ih

lemma table_iff (k : ℕ) : ∀ {s t : OMA.S_mo_162852.State},
    t ∈ OMA.S_mo_162852.table s k ↔ ∃ j ≤ k, OMA.S_mo_162852.Run s j t := by
  induction k with
  | zero =>
      intro s t
      obtain ⟨h, l, r⟩ := s
      simp only [OMA.S_mo_162852.table, falls_iff]
      constructor
      · intro hd
        exact ⟨0, le_refl 0, run_of_drops hd (OMA.S_mo_162852.Run.done t)⟩
      · rintro ⟨j, hj, hr⟩
        rcases run_cases hr with ⟨_, hd⟩ | ⟨_, _, _, hk, _⟩
        · exact hd
        · omega
  | succ k ih =>
      intro s t
      obtain ⟨h, l, r⟩ := s
      simp only [OMA.S_mo_162852.table, Finset.mem_union, Finset.mem_biUnion, falls_iff, lifts_iff, ih]
      constructor
      · rintro (hd | ⟨t', hd, u, hp, j, hj, hr⟩)
        · exact ⟨0, Nat.zero_le _, run_of_drops hd (OMA.S_mo_162852.Run.done t)⟩
        · exact ⟨j + 1, by omega, run_of_drops hd (OMA.S_mo_162852.Run.pick hp hr)⟩
      · rintro ⟨j, hj, hr⟩
        rcases run_cases hr with ⟨_, hd⟩ | ⟨t', v, j', hk, hd, hp, hr'⟩
        · exact Or.inl hd
        · exact Or.inr ⟨t', hd, v, hp, j', by omega, hr'⟩

lemma table_iff_rows (n k : ℕ) :
    OMA.S_mo_162852.flipped n ∈ OMA.S_mo_162852.table (OMA.S_mo_162852.initial n) k ↔
      goal n ∈ pickupRows n k := by
  rw [table_iff]
  constructor
  · rintro ⟨j, hj, hr⟩
    exact rows_complete hj ((run_iff n j).1 hr)
  · intro hg
    obtain ⟨j, hj, hp⟩ := rows_sound hg
    exact ⟨j, hj, (run_iff n j).2 hp⟩

lemma answer_eq (n : ℕ) : OMA.S_mo_162852.answer n = reversalAnswer n := by
  unfold OMA.S_mo_162852.answer reversalAnswer
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hg : goal n ∈ pickupRows n k
  · rw [if_pos ((table_iff_rows n k).2 hg), if_neg (not_not.2 hg)]
  · rw [if_neg (fun h => hg ((table_iff_rows n k).1 h)), if_pos hg]

end Src.S_mo_162852

theorem OMA.solution : type_of% @OMA.S_mo_162852.main := by
  intro n
  have hset : {k | OMA.S_mo_162852.Run (OMA.S_mo_162852.initial n) k (OMA.S_mo_162852.flipped n)} =
      Src.S_mo_162852.pickupCounts n :=
    Set.ext fun k => Src.S_mo_162852.run_iff n k
  rw [hset, Src.S_mo_162852.answer_eq]
  exact Task.claim_holds.1 n
