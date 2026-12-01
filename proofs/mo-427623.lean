import OMAStatements.S_mo_427623

/-!
# Bounding chain lengths in a balls in boxes poset

Source: https://mathoverflow.net/questions/427623
Credit: @tbarton16

Distribute `n` indistinguishable balls among `k` distinguishable boxes, with
a positive real coefficient `c_i` for each box. The numbers `n` and `k` are
natural numbers. The source labels the boxes from `1` to `k`; here the box
with label `i + 1` is represented by index `i` in `Fin k`. A configuration
assigns a natural number of balls to each box, with total `n`.

A move transfers exactly one ball from a nonempty box `i` to a distinct
box `j`, leaving all other occupancies unchanged. It is legal precisely when
`c_j * n_j < c_i * (n_i - 1)`, evaluated over the reals using the occupancies
before the move. Equivalently, a legal transfer strictly decreases the
energy `∑ i, c_i * (n_i^2 - n_i)`.

The conjecture is that there is a single positive real constant `C`,
independent of `n`, `k`, the coefficients, and the starting configuration,
such that every sequence of legal moves has at most `C * n^2` moves.
A finite sequence of `m` moves has `m + 1` configurations, indexed from
`0` through `m`, with a legal move between each consecutive pair. The bound
counts moves, not configurations, and applies to every finite sequence,
whether or not its last configuration admits another move.
-/

namespace Src.S_mo_427623

def LegalMove {k : ℕ} (c : Fin k → ℝ) (x y : Fin k → ℕ) : Prop :=
  ∃ i j : Fin k,
    i ≠ j ∧
    0 < x i ∧
    c j * (x j : ℝ) < c i * ((x i : ℝ) - 1) ∧
    x i = y i + 1 ∧
    y j = x j + 1 ∧
    ∀ r : Fin k, r ≠ i → r ≠ j → y r = x r

def Claim : Prop :=
    ∃ C : ℝ, 0 < C ∧
      ∀ (n k : ℕ) (c : Fin k → ℝ),
        (∀ i : Fin k, 0 < c i) →
        ∀ (m : ℕ) (s : Fin (m + 1) → Fin k → ℕ),
          (∀ t : Fin (m + 1), Finset.sum Finset.univ (s t) = n) →
          (∀ t : Fin m, LegalMove c (s t.castSucc) (s t.succ)) →
          (m : ℝ) ≤ C * (n : ℝ) ^ 2 

end Src.S_mo_427623


open Src.S_mo_427623

namespace ChainProof

/-- A finite chain of legal moves, with its length. -/
inductive Chain {k : ℕ} (c : Fin k → ℝ) : (Fin k → ℕ) → (Fin k → ℕ) → ℕ → Prop
  | refl (x : Fin k → ℕ) : Chain c x x 0
  | cons {x y z : Fin k → ℕ} {m : ℕ} : LegalMove c x y → Chain c y z m → Chain c x z (m + 1)

/-- Concatenate two chains, adding their lengths. -/
theorem Chain.trans {k : ℕ} {c : Fin k → ℝ} {x y z : Fin k → ℕ} {m l : ℕ} :
    Chain c x y m → Chain c y z l → Chain c x z (m + l) := by
  intro h1 h2
  induction h1 with
  | refl x => simpa using h2
  | cons hxy _ ih =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Chain.cons hxy (ih h2)

/-- A single legal move is a chain of length one. -/
theorem Chain.single {k : ℕ} {c : Fin k → ℝ} {x y : Fin k → ℕ} (h : LegalMove c x y) :
    Chain c x y 1 := by
  simpa using Chain.cons h (Chain.refl y)

/-- Moves preserve the total number of balls. -/
theorem LegalMove.total {k : ℕ} {c : Fin k → ℝ} {x y : Fin k → ℕ} (h : LegalMove c x y) :
    Finset.sum Finset.univ y = Finset.sum Finset.univ x := by
  obtain ⟨i, j, hne, hpos, _, hxi, hyj, hother⟩ := h
  classical
  let t : Finset (Fin k) := (Finset.univ.erase i).erase j
  have hit : i ∉ insert j t := by simp [t, hne]
  have hjt : j ∉ t := by simp [t]
  have hunion : insert i (insert j t) = Finset.univ := by
    ext r
    simp only [Finset.mem_insert, Finset.mem_univ, iff_true]
    by_cases hi : r = i
    · exact Or.inl hi
    · right
      by_cases hj : r = j
      · exact Or.inl hj
      · exact Or.inr (by simp [t, hi, hj])
  have hsumx : Finset.sum (insert i (insert j t)) x = Finset.sum Finset.univ x := by rw [hunion]
  have hsumy : Finset.sum (insert i (insert j t)) y = Finset.sum Finset.univ y := by rw [hunion]
  rw [← hsumy, ← hsumx]
  rw [Finset.sum_insert hit, Finset.sum_insert hjt, Finset.sum_insert hit, Finset.sum_insert hjt]
  have ht : (∑ r ∈ t, y r) = ∑ r ∈ t, x r := by
    apply Finset.sum_congr rfl
    intro r hr
    have hr1 := Finset.mem_erase.mp hr
    have hr2 := Finset.mem_erase.mp hr1.2
    exact hother r hr2.1 hr1.1
  rw [ht, hyj]
  omega

/-- Chains preserve total balls. -/
theorem Chain.total {k : ℕ} {c : Fin k → ℝ} {x y : Fin k → ℕ} {m : ℕ} (h : Chain c x y m) :
    Finset.sum Finset.univ y = Finset.sum Finset.univ x := by
  induction h with
  | refl x => rfl
  | cons hxy _ ih => exact ih.trans (LegalMove.total hxy)

end ChainProof

namespace ChainProof

/-- Convert a chain into an explicitly indexed sequence of configurations. -/
theorem Chain.to_seq {k : ℕ} {c : Fin k → ℝ} {x y : Fin k → ℕ} {m : ℕ} (h : Chain c x y m) :
    ∃ s : Fin (m + 1) → Fin k → ℕ,
      s ⟨0, Nat.zero_lt_succ m⟩ = x ∧
      (∀ t : Fin (m + 1), Finset.sum Finset.univ (s t) = Finset.sum Finset.univ x) ∧
      (∀ t : Fin m, LegalMove c (s t.castSucc) (s t.succ)) := by
  induction h with
  | refl x =>
      exact ⟨fun _ => x, rfl, fun _ => rfl, fun t => Fin.elim0 t⟩
  | @cons x y z m hxy hch ih =>
      obtain ⟨s', hs'0, hs'tot, hs'leg⟩ := ih
      refine ⟨Fin.cons x s', by simp [Fin.cons_zero], ?_, ?_⟩
      · intro t
        refine Fin.cases ?_ ?_ t
        · rfl
        · intro t'
          simpa [Fin.cons_succ] using (hs'tot t').trans (LegalMove.total hxy)
      · intro t
        have hs0 : s' 0 = y := by simpa using hs'0
        refine Fin.cases ?_ ?_ t
        · simpa [Fin.cons_zero, Fin.cons_succ, hs0] using hxy
        · intro t'
          simpa [Fin.cons_succ] using hs'leg t'

end ChainProof

namespace ChainProof

/-- The configuration obtained by moving one ball from `i` to `j`. -/
noncomputable def moveConf {k : ℕ} (x : Fin k → ℕ) (i j : Fin k) : Fin k → ℕ :=
  Function.update (Function.update x i (x i - 1)) j (x j + 1)

theorem moveConf_self {k : ℕ} {x : Fin k → ℕ} {i j : Fin k} (h : i ≠ j) :
    moveConf x i j i = x i - 1 := by
  simp [moveConf, Function.update_of_ne h]

theorem moveConf_dest {k : ℕ} {x : Fin k → ℕ} {i j : Fin k} :
    moveConf x i j j = x j + 1 := by
  simp [moveConf]

theorem moveConf_other {k : ℕ} {x : Fin k → ℕ} {i j r : Fin k} (hi : r ≠ i) (hj : r ≠ j) :
    moveConf x i j r = x r := by
  simp [moveConf, Function.update_of_ne hj, Function.update_of_ne hi]

/-- Build a legal move from the decisive coefficient inequality. -/
theorem legalMove_of_cond {k : ℕ} {c : Fin k → ℝ} {x : Fin k → ℕ} {i j : Fin k}
    (hne : i ≠ j) (hpos : 0 < x i)
    (hcond : c j * (x j : ℝ) < c i * ((x i : ℝ) - 1)) :
    LegalMove c x (moveConf x i j) := by
  refine ⟨i, j, hne, hpos, hcond, ?_, moveConf_dest, ?_⟩
  · rw [moveConf_self hne]
    omega
  · intro r hri hrj
    exact moveConf_other hri hrj

/-- A legal move as a chain of length one, with the updated configuration. -/
theorem chain_move {k : ℕ} {c : Fin k → ℝ} {x : Fin k → ℕ} {i j : Fin k}
    (hne : i ≠ j) (hpos : 0 < x i)
    (hcond : c j * (x j : ℝ) < c i * ((x i : ℝ) - 1)) :
    Chain c x (moveConf x i j) 1 :=
  Chain.single (legalMove_of_cond hne hpos hcond)

end ChainProof

namespace ChainProof

/-- Data for one gadget phase. `f` is the common scale factor of the window. -/
structure Gadget (h k : ℕ) where
  c : Fin k → ℝ
  f : ℝ
  hf : 0 < f
  S : Fin k
  R : Fin k
  A : Fin h → Fin k
  hinj : Function.Injective A
  hSR : S ≠ R
  hSA : ∀ i, S ≠ A i
  hRA : ∀ i, R ≠ A i
  cR : c R = 2 ^ (h + 1) * f
  cA : ∀ i, c (A i) = 2 ^ (i.val + 1) * f
  cS : c S = (1 / 2) * f

namespace Gadget

variable {h k : ℕ} (g : Gadget h k)

/-- Final count of active box `i` (index `i.val`, local label `i.val+1`). -/
def F (_g : Gadget h k) (i : Fin h) : ℕ := 2 ^ (h - i.val) + 1

/-- Integer excess over the final count, extended by zero past the top. -/
noncomputable def z (x : Fin k → ℕ) (i : ℕ) : ℤ :=
  if hi : i < h then (x (g.A ⟨i, hi⟩) : ℤ) - (g.F ⟨i, hi⟩ : ℤ) else 0

/-- Gap between consecutive excess levels. -/
noncomputable def G (x : Fin k → ℕ) (i : ℕ) : ℤ :=
  g.z x i - 2 * g.z x (i + 1)

/-- Scaled excess; consecutive differences are powers of two times gaps. -/
noncomputable def E (x : Fin k → ℕ) (i : ℕ) : ℤ :=
  2 ^ (i + 1) * g.z x i

theorem E_sub_E_succ (x : Fin k → ℕ) (i : ℕ) :
    g.E x i - g.E x (i + 1) = 2 ^ (i + 1) * g.G x i := by
  unfold E G
  ring

/-- Nonnegative gaps make `E` nonincreasing. -/
theorem E_antitone (x : Fin k → ℕ) {i j : ℕ} (hij : i ≤ j)
    (hG : ∀ l, i ≤ l → l < j → 0 ≤ g.G x l) :
    g.E x j ≤ g.E x i := by
  obtain ⟨d, rfl⟩ := Nat.le.dest hij
  have key : ∀ d : ℕ, (∀ l, i ≤ l → l < i + d → 0 ≤ g.G x l) → g.E x (i + d) ≤ g.E x i := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
        intro hGd
        have h1 : g.E x (i + d + 1) ≤ g.E x (i + d) := by
          have hs := E_sub_E_succ g x (i + d)
          have hg : 0 ≤ g.G x (i + d) := hGd (i + d) (by omega) (by omega)
          have hp : (0 : ℤ) ≤ 2 ^ (i + d + 1) := by positivity
          nlinarith
        have h1' : g.E x (i + (d + 1)) ≤ g.E x (i + d) := by simpa [Nat.add_assoc] using h1
        exact h1'.trans (ih (fun l hl1 hl2 => hGd l hl1 (by omega)))
  exact key d hG

/-- A strictly positive gap at `i` makes `E` drop strictly from `i` to any later index. -/
theorem E_lt_of_gap {x : Fin k → ℕ} {i j : ℕ} (hij : i < j)
    (hGi : 0 < g.G x i)
    (hG : ∀ l, i < l → l < j → 0 ≤ g.G x l) :
    g.E x j < g.E x i := by
  have hstep : g.E x (i + 1) < g.E x i := by
    have := E_sub_E_succ g x i
    have hp : (0 : ℤ) < 2 ^ (i + 1) := by positivity
    nlinarith
  have hanti : g.E x j ≤ g.E x (i + 1) := by
    apply E_antitone g x (by omega : i + 1 ≤ j)
    intro l hl1 hl2
    exact hG l (by omega) hl2
  exact hanti.trans_lt hstep

end Gadget

end ChainProof

namespace ChainProof
namespace Gadget

variable {h k : ℕ} (g : Gadget h k)

/-- The real inequality for an active move follows from the strict excess inequality. -/
theorem active_cond {x : Fin k → ℕ} {i j : Fin h}
    (hji : g.E x j.val + 2 ^ (j.val + 1) < g.E x i.val) :
    g.c (g.A j) * (x (g.A j) : ℝ) < g.c (g.A i) * ((x (g.A i) : ℝ) - 1) := by
  have hxsrc : (x (g.A i) : ℝ) = (g.F i : ℝ) + (g.z x i.val : ℝ) := by
    have : (g.z x i.val : ℝ) = (x (g.A i) : ℝ) - (g.F i : ℝ) := by
      simp [z, i.isLt]
    linarith
  have hxdst : (x (g.A j) : ℝ) = (g.F j : ℝ) + (g.z x j.val : ℝ) := by
    have : (g.z x j.val : ℝ) = (x (g.A j) : ℝ) - (g.F j : ℝ) := by
      simp [z, j.isLt]
    linarith
  have hpowsrc : (2 : ℝ) ^ (i.val + 1) * 2 ^ (h - i.val) = 2 ^ (h + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hpowdst : (2 : ℝ) ^ (j.val + 1) * 2 ^ (h - j.val) = 2 ^ (h + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hFsrc : (g.F i : ℝ) = 2 ^ (h - i.val) + 1 := by simp [F]
  have hFdst : (g.F j : ℝ) = 2 ^ (h - j.val) + 1 := by simp [F]
  have hsrc : (2 : ℝ) ^ (i.val + 1) * ((x (g.A i) : ℝ) - 1) =
      2 ^ (h + 1) + (g.E x i.val : ℝ) := by
    rw [hxsrc, hFsrc]
    unfold E
    push_cast
    calc
      2 ^ (i.val + 1) * ((2 ^ (h - i.val) + 1 + (g.z x i.val : ℝ)) - 1) =
          2 ^ (i.val + 1) * 2 ^ (h - i.val) + 2 ^ (i.val + 1) * (g.z x i.val : ℝ) := by ring
      _ = 2 ^ (h + 1) + 2 ^ (i.val + 1) * (g.z x i.val : ℝ) := by rw [hpowsrc]
  have hdst : (2 : ℝ) ^ (j.val + 1) * (x (g.A j) : ℝ) =
      2 ^ (h + 1) + 2 ^ (j.val + 1) + (g.E x j.val : ℝ) := by
    rw [hxdst, hFdst]
    unfold E
    push_cast
    calc
      2 ^ (j.val + 1) * (2 ^ (h - j.val) + 1 + (g.z x j.val : ℝ)) =
          2 ^ (j.val + 1) * 2 ^ (h - j.val) + 2 ^ (j.val + 1) + 2 ^ (j.val + 1) * (g.z x j.val : ℝ) := by ring
      _ = 2 ^ (h + 1) + 2 ^ (j.val + 1) + 2 ^ (j.val + 1) * (g.z x j.val : ℝ) := by rw [hpowdst]
  have hreal : (2 : ℝ) ^ (j.val + 1) * (x (g.A j) : ℝ) <
      2 ^ (i.val + 1) * ((x (g.A i) : ℝ) - 1) := by
    rw [hdst, hsrc]
    have hc := (Int.cast_lt (R := ℝ)).2 hji
    push_cast at hc
    linarith
  have := mul_lt_mul_of_pos_left hreal g.hf
  rw [g.cA, g.cA]
  ring_nf at this ⊢
  exact this

end Gadget
end ChainProof

namespace ChainProof
namespace Gadget

variable {h k : ℕ} (g : Gadget h k)

/-- Source-side identity for an active box. -/
theorem active_rhs {x : Fin k → ℕ} {i : Fin h} :
    (2 : ℝ) ^ (i.val + 1) * ((x (g.A i) : ℝ) - 1) =
      2 ^ (h + 1) + (g.E x i.val : ℝ) := by
  have hxsrc : (x (g.A i) : ℝ) = (g.F i : ℝ) + (g.z x i.val : ℝ) := by
    have : (g.z x i.val : ℝ) = (x (g.A i) : ℝ) - (g.F i : ℝ) := by
      simp [z, i.isLt]
    linarith
  have hpowsrc : (2 : ℝ) ^ (i.val + 1) * 2 ^ (h - i.val) = 2 ^ (h + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hFsrc : (g.F i : ℝ) = 2 ^ (h - i.val) + 1 := by simp [F]
  rw [hxsrc, hFsrc]
  unfold E
  push_cast
  calc
    2 ^ (i.val + 1) * ((2 ^ (h - i.val) + 1 + (g.z x i.val : ℝ)) - 1) =
        2 ^ (i.val + 1) * 2 ^ (h - i.val) + 2 ^ (i.val + 1) * (g.z x i.val : ℝ) := by ring
    _ = 2 ^ (h + 1) + 2 ^ (i.val + 1) * (g.z x i.val : ℝ) := by rw [hpowsrc]

/-- Frontier-to-sink legality from the corresponding numerical bound. -/
theorem frontier_cond {x : Fin k → ℕ}
    (hs : (x g.S : ℝ) < 2 * 2 ^ (h + 1) * ((x g.R : ℝ) - 1)) :
    g.c g.S * (x g.S : ℝ) < g.c g.R * ((x g.R : ℝ) - 1) := by
  rw [g.cS, g.cR]
  have := mul_lt_mul_of_pos_left hs g.hf
  ring_nf at this ⊢
  linarith

/-- Primary active-to-frontier legality from positive scaled excess. -/
theorem primary_cond {x : Fin k → ℕ} {i : Fin h} (hR : x g.R = 1)
    (hE : 0 < g.E x i.val) :
    g.c g.R * (x g.R : ℝ) < g.c (g.A i) * ((x (g.A i) : ℝ) - 1) := by
  rw [g.cR, g.cA, hR]
  have hsrc := active_rhs g (x := x) (i := i)
  have hE' : (0 : ℝ) < (g.E x i.val : ℝ) := by exact_mod_cast hE
  have h : (2 : ℝ) ^ (h + 1) * 1 < 2 ^ (i.val + 1) * ((x (g.A i) : ℝ) - 1) := by
    rw [hsrc]
    linarith
  have := mul_lt_mul_of_pos_left h g.hf
  ring_nf at this ⊢
  exact this

end Gadget
end ChainProof

namespace ChainProof
namespace Gadget

variable {h k : ℕ} (g : Gadget h k)

/-- Chain of transfers along a decreasing list of active boxes. The current state is assumed
to agree with `x0` on all active boxes except that the head box has been decremented by one;
non-active boxes are unconstrained and left unchanged. -/
theorem active_chain {x0 x' : Fin k → ℕ} {i : Fin h} {rest : List (Fin h)}
    (hdec : (i :: rest).Pairwise (fun a b => b.val < a.val))
    (hE : ∀ a ∈ i :: rest, ∀ b ∈ i :: rest, b.val < a.val → g.E x0 a.val < g.E x0 b.val)
    (hpos : ∀ a ∈ i :: rest, 0 < x0 (g.A a))
    (hdiff1 : x' (g.A i) = x0 (g.A i) - 1)
    (hdiffo : ∀ a : Fin h, a ≠ i → x' (g.A a) = x0 (g.A a)) :
    ∃ y, Chain g.c x' y rest.length ∧
      (∀ r, (∀ a : Fin h, r ≠ g.A a) → y r = x' r) ∧
      (∀ a : Fin h, a ≠ (i :: rest).getLast (by simp) → y (g.A a) = x0 (g.A a)) ∧
      y (g.A ((i :: rest).getLast (by simp))) = x0 (g.A ((i :: rest).getLast (by simp))) - 1 := by
  induction rest generalizing i x' with
  | nil =>
      exact ⟨x', Chain.refl _, fun r _ => rfl, fun a ha => hdiffo a ha, hdiff1⟩
  | cons j rest ih =>
      have hdec' := List.pairwise_cons.mp hdec
      have hji : j.val < i.val := hdec'.1 j List.mem_cons_self
      have hne : g.A j ≠ g.A i := by
        intro he
        have := g.hinj he
        omega
      have hposhi : 0 < x0 (g.A i) := hpos i List.mem_cons_self
      have hEij : g.E x0 i.val < g.E x0 j.val :=
        hE i List.mem_cons_self j (List.mem_cons_of_mem i List.mem_cons_self) hji
      have hEi : g.E x' i.val = g.E x0 i.val - 2 ^ (i.val + 1) := by
        unfold E z
        simp [i.isLt, hdiff1]
        have hcast : ((x0 (g.A i) - 1 : ℕ) : ℤ) = (x0 (g.A i) : ℤ) - 1 := by omega
        rw [hcast]
        ring
      have hEj : g.E x' j.val = g.E x0 j.val := by
        unfold E z
        simp [j.isLt, hdiffo j (by intro he; subst he; omega)]
      have hcond := active_cond g (x := x') (i := j) (j := i) (by
        rw [hEi, hEj]
        linarith)
      have hsrcpos : 0 < x' (g.A j) := by
        rw [hdiffo j (by intro he; subst he; omega)]
        exact hpos j (List.mem_cons_of_mem i List.mem_cons_self)
      have hmove := legalMove_of_cond (c := g.c) (x := x') (i := g.A j) (j := g.A i)
        hne hsrcpos hcond
      have hd1 : moveConf x' (g.A j) (g.A i) (g.A j) = x0 (g.A j) - 1 := by
        rw [moveConf_self (i := g.A j) (j := g.A i) hne,
          hdiffo j (by intro he; subst he; omega)]
      have hdo : ∀ a : Fin h, a ≠ j → moveConf x' (g.A j) (g.A i) (g.A a) = x0 (g.A a) := by
        intro a haj
        by_cases hai : a = i
        · subst a
          rw [moveConf_dest, hdiff1]
          omega
        · have hrai : g.A a ≠ g.A i := by
            intro he
            exact hai (g.hinj he)
          have hraj : g.A a ≠ g.A j := by
            intro he
            exact haj (g.hinj he)
          rw [moveConf_other hraj hrai, hdiffo a hai]
      have hdectail : (j :: rest).Pairwise (fun a b => b.val < a.val) := hdec'.2
      have hEtail : ∀ a ∈ j :: rest, ∀ b ∈ j :: rest, b.val < a.val → g.E x0 a.val < g.E x0 b.val := by
        intro a ha b hb hlt
        exact hE a (List.mem_cons_of_mem i ha) b (List.mem_cons_of_mem i hb) hlt
      have hpostail : ∀ a ∈ j :: rest, 0 < x0 (g.A a) := by
        intro a ha
        exact hpos a (List.mem_cons_of_mem i ha)
      obtain ⟨y, hychain, hynon, hyact, hylast⟩ := ih hdectail hEtail hpostail hd1 hdo
      refine ⟨y, Chain.cons hmove hychain, ?_, ?_, ?_⟩
      · intro r hr
        rw [hynon r hr]
        apply moveConf_other
        · exact hr j
        · exact hr i
      · intro a ha
        exact hyact a (by simpa using ha)
      · simpa using hylast

end Gadget
end ChainProof

namespace ChainProof
namespace Gadget

variable {h k : ℕ} (g : Gadget h k)

/-- One segment: move the highest active excess into the frontier, transfer down the support
list, then move the frontier ball to the sink. -/
theorem segment {x : Fin k → ℕ} {l : List (Fin h)}
    (hl : l ≠ [])
    (hdec : l.Pairwise (fun a b => b.val < a.val))
    (hGnn : ∀ i, 0 ≤ g.G x i)
    (hGpos : ∀ a ∈ l, 0 < g.G x a.val)
    (hR : x g.R = 1)
    (hsink : (x g.S : ℝ) < 2 * 2 ^ (h + 1))
    (hpos : ∀ a ∈ l, 0 < x (g.A a)) :
    ∃ y, Chain g.c x y (l.length + 1) ∧
      y g.R = 1 ∧
      y g.S = x g.S + 1 ∧
      (∀ a : Fin h, a ≠ l.getLast hl → y (g.A a) = x (g.A a)) ∧
      y (g.A (l.getLast hl)) = x (g.A (l.getLast hl)) - 1 ∧
      (∀ r, r ≠ g.S → r ≠ g.R → (∀ a : Fin h, r ≠ g.A a) → y r = x r) := by
  obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil hl
  have hlast : (i :: rest).getLast hl = (i :: rest).getLast (by simp) := by rfl
  -- Positive scaled excess at the highest box.
  have hEh : g.E x h = 0 := by simp [E, z]
  have hanti : g.E x h ≤ g.E x (i.val + 1) := by
    apply E_antitone g x (Nat.succ_le_of_lt i.isLt)
    intro l' _ _
    exact hGnn l'
  have hGi : 0 < g.G x i.val := hGpos i List.mem_cons_self
  have hstep := E_sub_E_succ g x i.val
  have hpow : (0 : ℤ) < 2 ^ (i.val + 1) := by positivity
  have hEipos : 0 < g.E x i.val := by nlinarith
  -- Primary move i -> R.
  have hprimarycond := primary_cond g (x := x) (i := i) hR hEipos
  have hsrcposi : 0 < x (g.A i) := hpos i List.mem_cons_self
  have hprimary := legalMove_of_cond (c := g.c) (x := x) (i := g.A i) (j := g.R)
    (g.hRA i).symm hsrcposi hprimarycond
  let x1 := moveConf x (g.A i) g.R
  have hx1R : x1 g.R = 2 := by simp [x1, moveConf_dest, hR]
  have hx1S : x1 g.S = x g.S := by
    apply moveConf_other
    · exact g.hSA i
    · exact g.hSR
  have hd1 : x1 (g.A i) = x (g.A i) - 1 := by
    apply moveConf_self
    exact (g.hRA i).symm
  have hdo : ∀ a : Fin h, a ≠ i → x1 (g.A a) = x (g.A a) := by
    intro a hai
    apply moveConf_other
    · intro he
      exact hai (g.hinj he)
    · exact (g.hRA a).symm
  have hElist : ∀ a ∈ i :: rest, ∀ b ∈ i :: rest, b.val < a.val → g.E x a.val < g.E x b.val := by
    intro a ha b hb hlt
    apply E_lt_of_gap g hlt (hGpos b hb)
    intro l' _ _
    exact hGnn l'
  obtain ⟨y, hychain, hynon, hyact, hylast⟩ :=
    active_chain g (x0 := x) (x' := x1) (i := i) (rest := rest) hdec hElist hpos hd1 hdo
  have hyR : y g.R = 2 := by
    rw [hynon g.R (fun a => g.hRA a), hx1R]
  have hyS : y g.S = x g.S := by
    rw [hynon g.S (fun a => g.hSA a), hx1S]
  have hx1o : ∀ r, r ≠ g.R → (∀ a : Fin h, r ≠ g.A a) → x1 r = x r := by
    intro r hrR hact
    apply moveConf_other
    · exact hact i
    · exact hrR
  have hfinalcond := frontier_cond g (x := y) (by
    rw [hyR, hyS]
    norm_num
    exact hsink)
  have hfinal := legalMove_of_cond (c := g.c) (x := y) (i := g.R) (j := g.S)
    g.hSR.symm (by rw [hyR]; norm_num) hfinalcond
  refine ⟨moveConf y g.R g.S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [List.length_cons] using
      Chain.cons hprimary (Chain.trans hychain (Chain.single hfinal))
  · rw [moveConf_self g.hSR.symm, hyR]
  · rw [moveConf_dest, hyS]
  · intro a ha
    rw [moveConf_other (i := g.R) (j := g.S)]
    · exact hyact a (by simpa using ha)
    · exact (g.hRA a).symm
    · exact (g.hSA a).symm
  · rw [moveConf_other (i := g.R) (j := g.S)]
    · simpa using hylast
    · exact (g.hRA _).symm
    · exact (g.hSA _).symm
  · intro r hrS hrR hact
    rw [moveConf_other hrR hrS, hynon r hact, hx1o r hrR hact]

end Gadget
end ChainProof

namespace ChainProof
namespace Gadget

variable {h k : ℕ} (g : Gadget h k)

/-- Excess values after decrementing only box `d`. -/
theorem z_update {x y : Fin k → ℕ} {d : Fin h} (hpos : 0 < x (g.A d))
    (hd : y (g.A d) = x (g.A d) - 1)
    (ho : ∀ a : Fin h, a ≠ d → y (g.A a) = x (g.A a)) :
    ∀ i, g.z y i = if i = d.val then g.z x i - 1 else g.z x i := by
  intro i
  by_cases hi : i < h
  · by_cases hid : i = d.val
    · subst i
      simp only [z, hi, ↓reduceDIte, if_true]
      have hcast : ((x (g.A d) - 1 : ℕ) : ℤ) = (x (g.A d) : ℤ) - 1 := by omega
      have hd' : y (g.A ⟨d.val, hi⟩) = x (g.A ⟨d.val, hi⟩) - 1 := by simpa using hd
      rw [hd', hcast]
      ring
    · simp only [z, hi, ↓reduceDIte, if_false, hid]
      have hne : (⟨i, hi⟩ : Fin h) ≠ d := by
        intro he
        apply hid
        exact congrArg Fin.val he
      rw [ho ⟨i, hi⟩ hne]
  · have hne : i ≠ d.val := by omega
    simp [z, hi, hne]

/-- Gap update after decrementing only box `d`. -/
theorem G_update {x y : Fin k → ℕ} {d : Fin h} (hpos : 0 < x (g.A d))
    (hd : y (g.A d) = x (g.A d) - 1)
    (ho : ∀ a : Fin h, a ≠ d → y (g.A a) = x (g.A a)) :
    ∀ i, g.G y i =
      if i = d.val then g.G x i - 1
      else if i + 1 = d.val then g.G x i + 2
      else g.G x i := by
  intro i
  have hzi := z_update g hpos hd ho i
  have hzi1 := z_update g hpos hd ho (i + 1)
  unfold G
  by_cases hid : i = d.val <;> by_cases hid1 : i + 1 = d.val
  · omega
  · rw [hzi, hzi1]
    simp [hid, hid1]
    ring
  · rw [hzi, hzi1]
    simp [hid, hid1]
    ring
  · rw [hzi, hzi1]
    simp [hid, hid1]

end Gadget
end ChainProof

namespace ChainProof
namespace Gadget

variable {h k : ℕ} (g : Gadget h k)

/-- Number of segments used to clear `r` active boxes. -/
def Nops : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | r + 2 => 2 + 2 * Nops (r + 1)

/-- Total length of clearing `r` boxes with `q` higher positive gaps present. -/
def ClrLen : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, q => 4 + 2 * q
  | r + 2, q => (q + 2) + ClrLen (r + 1) (q + 1) + (q + 2) + ClrLen (r + 1) q

/-- A positive gap, with all gaps nonnegative, forces the corresponding count to be positive. -/
theorem count_pos_of_gap_pos {x : Fin k → ℕ} {i : Fin h}
    (hGnn : ∀ l, 0 ≤ g.G x l) (hGi : 0 < g.G x i.val) : 0 < x (g.A i) := by
  have hEh : g.E x h = 0 := by simp [E, z]
  have hanti : g.E x h ≤ g.E x (i.val + 1) := by
    apply E_antitone g x (Nat.succ_le_of_lt i.isLt)
    intro l' _ _
    exact hGnn l'
  have hstep := E_sub_E_succ g x i.val
  have hpow : (0 : ℤ) < 2 ^ (i.val + 1) := by positivity
  have hEipos : 0 < g.E x i.val := by nlinarith
  have hzpos : 0 < g.z x i.val := by
    unfold E at hEipos
    nlinarith
  have hz : g.z x i.val = (x (g.A i) : ℤ) - (g.F i : ℤ) := by simp [z, i.isLt]
  rw [hz] at hzpos
  omega

end Gadget
end ChainProof

namespace ChainProof
namespace Gadget

variable {h k : ℕ} (g : Gadget h k)

/-- Fire the lowest positive gap `t`, with higher positive gaps given by `H`. -/
theorem fire_top {x : Fin k → ℕ} {t : Fin h} {H : List (Fin h)}
    (hHdec : H.Pairwise (fun a b => b.val < a.val))
    (hHgt : ∀ a ∈ H, t.val < a.val)
    (hHpos : ∀ a ∈ H, 0 < g.G x a.val)
    (hGnn : ∀ i, 0 ≤ g.G x i)
    (htop : 0 < g.G x t.val)
    (hR : x g.R = 1)
    (hsink : (x g.S : ℝ) < 2 * 2 ^ (h + 1)) :
    ∃ y, Chain g.c x y (H.length + 2) ∧
      y g.R = 1 ∧
      y g.S = x g.S + 1 ∧
      (∀ a : Fin h, a ≠ t → y (g.A a) = x (g.A a)) ∧
      y (g.A t) = x (g.A t) - 1 ∧
      (∀ r, r ≠ g.S → r ≠ g.R → (∀ a : Fin h, r ≠ g.A a) → y r = x r) ∧
      (∀ i, g.G y i =
        if i = t.val then g.G x i - 1
        else if i + 1 = t.val then g.G x i + 2
        else g.G x i) := by
  let l := H ++ [t]
  have hl : l ≠ [] := by simp [l]
  have hdec : l.Pairwise (fun a b => b.val < a.val) := by
    rw [List.pairwise_append]
    refine ⟨hHdec, by simp, ?_⟩
    intro a ha b hb
    simp at hb
    subst b
    exact hHgt a ha
  have hGpos : ∀ a ∈ l, 0 < g.G x a.val := by
    intro a ha
    have ha' : a ∈ H ∨ a = t := by simpa [l] using ha
    rcases ha' with ha | rfl
    · exact hHpos a ha
    · exact htop
  have hpos : ∀ a ∈ l, 0 < x (g.A a) := by
    intro a ha
    exact count_pos_of_gap_pos g hGnn (hGpos a ha)
  have hlast : l.getLast hl = t := by simp [l]
  have hlen : l.length = H.length + 1 := by simp [l]
  obtain ⟨y, hychain, hyR, hyS, hyact, hyt, hynon⟩ :=
    segment g (x := x) (l := l) hl hdec hGnn hGpos hR hsink hpos
  refine ⟨y, by simpa [hlen] using hychain, hyR, hyS, ?_, ?_, hynon, ?_⟩
  · intro a hat
    exact hyact a (by simpa [hlast] using hat)
  · simpa [hlast] using hyt
  · exact G_update g (count_pos_of_gap_pos g hGnn htop) (by simpa [hlast] using hyt)
      (fun a hat => hyact a (by simpa [hlast] using hat))

end Gadget
end ChainProof

namespace ChainProof
namespace Gadget

/-- Adding one higher positive gap adds exactly `Nops r` to the clearing length. -/
theorem ClrLen_succ_q : ∀ r q, ClrLen r (q + 1) = ClrLen r q + Nops r := by
  intro r
  induction r with
  | zero => intro q; simp [ClrLen, Nops]
  | succ r ih =>
      intro q
      cases r with
      | zero =>
          change 4 + 2 * (q + 1) = (4 + 2 * q) + Nops 1
          rw [show Nops 1 = 2 from rfl]
          omega
      | succ s =>
          have h1 := ih (q + 1)
          have h0 := ih q
          change (q + 1 + 2) + ClrLen (s + 1) (q + 1 + 1) + (q + 1 + 2) + ClrLen (s + 1) (q + 1) =
            ((q + 2) + ClrLen (s + 1) (q + 1) + (q + 2) + ClrLen (s + 1) q) + Nops (s + 2)
          rw [h1, h0]
          change _ = _ + (2 + 2 * Nops (s + 1))
          omega

/-- General formula for the clearing length. -/
theorem ClrLen_eq : ∀ r q, ClrLen r q = ClrLen r 0 + q * Nops r := by
  intro r q
  induction q with
  | zero => simp
  | succ q ih =>
      rw [ClrLen_succ_q, ih]
      ring

end Gadget
end ChainProof

namespace ChainProof
namespace Gadget

/-- The sink budget implies the strict inequality needed for a frontier-to-sink move. -/
theorem sink_lt_of_bound {h : ℕ} {s r : ℕ} (hsbound : s + Nops r ≤ 2 ^ (h + 1) + 1) :
    (s : ℝ) < 2 * 2 ^ (h + 1) := by
  have hle : s ≤ 2 ^ (h + 1) + 1 := by omega
  have hcast : (s : ℝ) ≤ 2 ^ (h + 1) + 1 := by exact_mod_cast hle
  have hM : (1 : ℝ) < 2 ^ (h + 1) := by
    have : 1 < 2 ^ (h + 1) := Nat.one_lt_pow (by omega) (by omega)
    exact_mod_cast this
  linarith

end Gadget
end ChainProof

namespace ChainProof
namespace Gadget

variable {h k : ℕ} (g : Gadget h k)

/-- Clear the lowest `r` gaps, starting with top gap exactly `2` and lower gaps zero.
`H` is a decreasing list of higher positive gaps. -/
theorem clear : ∀ r : ℕ, 1 ≤ r → r ≤ h → ∀ {x : Fin k → ℕ} {H : List (Fin h)},
    H.Pairwise (fun a b => b.val < a.val) →
    (∀ a ∈ H, r - 1 < a.val) →
    (∀ a ∈ H, 0 < g.G x a.val) →
    (∀ i, 0 ≤ g.G x i) →
    g.G x (r - 1) = 2 →
    (∀ i, i < r - 1 → g.G x i = 0) →
    x g.R = 1 →
    x g.S + Nops r ≤ 2 ^ (h + 1) + 1 →
    ∃ y, Chain g.c x y (ClrLen r H.length) ∧
      y g.R = 1 ∧
      y g.S = x g.S + Nops r ∧
      (∀ i, 0 ≤ g.G y i) ∧
      (∀ i, i < r → g.G y i = 0) ∧
      (∀ i, r - 1 < i → g.G y i = g.G x i) ∧
      (∀ a : Fin h, r - 1 < a.val → y (g.A a) = x (g.A a)) ∧
      (∀ rr, rr ≠ g.S → rr ≠ g.R → (∀ a : Fin h, rr ≠ g.A a) → y rr = x rr) := by
  intro r
  induction r with
  | zero =>
      intro hr
      omega
  | succ r ih =>
      intro hr hrh x H hHdec hHgt hHpos hGnn htop hlow hR hsbound
      cases r with
      | zero =>
          -- One box: fire it twice.
          let t : Fin h := ⟨0, by omega⟩
          have ht : t.val = 0 := rfl
          have htop' : 0 < g.G x t.val := by rw [ht, htop]; norm_num
          have hsink1 : (x g.S : ℝ) < 2 * 2 ^ (h + 1) := sink_lt_of_bound hsbound
          obtain ⟨y, hychain, hyR, hyS, hyact, hyt, hynon, hyG⟩ :=
            fire_top g (x := x) (t := t) (H := H) hHdec
              (by simpa [ht] using hHgt) hHpos hGnn htop' hR hsink1
          have hyGtop : g.G y t.val = 1 := by
            rw [hyG t.val]
            simp [ht, htop]
          have hyGnn : ∀ i, 0 ≤ g.G y i := by
            intro i
            by_cases hi : i = t.val
            · have hgt : g.G y i = 1 := by rw [hi]; exact hyGtop
              omega
            · rw [hyG i]
              by_cases hi1 : i + 1 = t.val
              · have : i + 1 = 0 := by simpa [ht] using hi1
                omega
              · simp [hi, hi1, hGnn i]
          have hysink : (y g.S : ℝ) < 2 * 2 ^ (h + 1) := by
            apply sink_lt_of_bound (r := 0)
            have hb : x g.S + Nops 1 ≤ 2 ^ (h + 1) + 1 := hsbound
            change x g.S + Nops 1 ≤ _ at hb
            rw [show Nops 1 = 2 from rfl] at hb
            simp only [Nops, zero_add] at *
            omega
          have hyHpos : ∀ a ∈ H, 0 < g.G y a.val := by
            intro a ha
            rw [hyG a.val]
            have hgt : t.val < a.val := by simpa [ht] using hHgt a ha
            have hne : a.val ≠ t.val := by omega
            have hne1 : a.val + 1 ≠ t.val := by omega
            simp [hne, hne1, hHpos a ha]
          have hytop : 0 < g.G y t.val := by rw [hyGtop]; norm_num
          obtain ⟨z, hzchain, hzR, hzS, hzact, hzt, hznon, hzG⟩ :=
            fire_top g (x := y) (t := t) (H := H) hHdec
              (by simpa [ht] using hHgt) hyHpos hyGnn hytop hyR hysink
          have hzGtop : g.G z t.val = 0 := by
            rw [hzG t.val]
            simp [hyGtop]
          refine ⟨z, ?_, hzR, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · change Chain g.c x z (ClrLen 1 H.length)
            have hlen : ClrLen 1 H.length = (H.length + 2) + (H.length + 2) := by
              change 4 + 2 * H.length = _
              omega
            rw [hlen]
            exact Chain.trans hychain hzchain
          · change z g.S = x g.S + Nops 1
            rw [hzS, hyS]
            change _ = _ + 2
            omega
          · intro i
            by_cases hi : i = t.val
            · have hzt0 : g.G z i = 0 := by rw [hi]; exact hzGtop
              omega
            · rw [hzG i]
              by_cases hi1 : i + 1 = t.val
              · have : i + 1 = 0 := by simpa [ht] using hi1
                omega
              · simp [hi, hi1, hyGnn i]
          · intro i hi
            have hi0 : i = 0 := by omega
            have hit : i = t.val := by simpa [ht] using hi0
            rw [hzG i, if_pos hit, hit, hyGtop]
            norm_num
          · intro i hi
            have hgt : t.val < i := by simpa [ht] using hi
            have hne : i ≠ t.val := by omega
            have hne1 : i + 1 ≠ t.val := by omega
            rw [hzG i, if_neg hne, if_neg hne1, hyG i, if_neg hne, if_neg hne1]
          · intro a ha
            have hat : a ≠ t := by
              intro he
              subst he
              have := ha
              simp [ht] at this
            rw [hzact a hat, hyact a hat]
          · intro rr hrS hrR hact
            rw [hznon rr hrS hrR hact, hynon rr hrS hrR hact]
      | succ s =>
          -- Top box has index s+1; lower clearing problem has s+1 boxes.
          let t : Fin h := ⟨s + 1, by omega⟩
          have ht : t.val = s + 1 := rfl
          let t' : Fin h := ⟨s, by omega⟩
          have ht' : t'.val = s := rfl
          have htop_t : g.G x t.val = 2 := by simpa [ht] using htop
          have htop' : 0 < g.G x t.val := by
            rw [htop_t]
            norm_num
          have hsink1 : (x g.S : ℝ) < 2 * 2 ^ (h + 1) := sink_lt_of_bound hsbound
          obtain ⟨y, hychain, hyR, hyS, hyact, hyt, hynon, hyG⟩ :=
            fire_top g (x := x) (t := t) (H := H) hHdec
              (by simpa [ht] using hHgt) hHpos hGnn htop' hR hsink1
          have hyGtop : g.G y t.val = 1 := by
            rw [hyG t.val]
            simp [htop_t]
          have hyGnn : ∀ i, 0 ≤ g.G y i := by
            intro i
            by_cases hi : i = t.val
            · have : g.G y i = 1 := by rw [hi]; exact hyGtop
              omega
            · rw [hyG i]
              by_cases hi1 : i + 1 = t.val
              · have hnn := hGnn i
                simp [hi, hi1]
                omega
              · simp [hi, hi1, hGnn i]
          -- Higher list for the lower clearing problem, with top now present.
          let H' := H ++ [t]
          have hH'len : H'.length = H.length + 1 := by simp [H']
          have hH'dec : H'.Pairwise (fun a b => b.val < a.val) := by
            rw [List.pairwise_append]
            refine ⟨hHdec, by simp, ?_⟩
            intro a ha b hb
            simp at hb
            subst b
            have := hHgt a ha
            simp [ht] at this
            omega
          have hH'gt : ∀ a ∈ H', s < a.val := by
            intro a ha
            have ha' : a ∈ H ∨ a = t := by simpa [H'] using ha
            rcases ha' with ha | rfl
            · have := hHgt a ha
              simp [ht] at this
              omega
            · simp [ht]
          have hyHpos : ∀ a ∈ H', 0 < g.G y a.val := by
            intro a ha
            have ha' : a ∈ H ∨ a = t := by simpa [H'] using ha
            rcases ha' with ha | rfl
            · rw [hyG a.val]
              have hgt : t.val < a.val := by simpa [ht] using hHgt a ha
              have hne : a.val ≠ t.val := by omega
              have hne1 : a.val + 1 ≠ t.val := by omega
              simp [hne, hne1, hHpos a ha]
            · rw [hyGtop]
              norm_num
          have hyt' : g.G y t'.val = 2 := by
            rw [hyG t'.val]
            have hne : t'.val ≠ t.val := by simp [ht, ht']
            have hne1 : t'.val + 1 = t.val := by simp [ht, ht']
            rw [if_neg hne, if_pos hne1]
            have := hlow t'.val (by simp [ht'])
            rw [this]
            norm_num
          have hylow : ∀ i, i < s → g.G y i = 0 := by
            intro i hi
            rw [hyG i]
            have hne : i ≠ t.val := by simp [ht]; omega
            have hne1 : i + 1 ≠ t.val := by simp [ht]; omega
            rw [if_neg hne, if_neg hne1]
            exact hlow i (by omega)
          have hybound : y g.S + Nops (s + 1) ≤ 2 ^ (h + 1) + 1 := by
            rw [hyS]
            have hb : x g.S + Nops (s + 2) ≤ 2 ^ (h + 1) + 1 := hsbound
            change x g.S + (2 + 2 * Nops (s + 1)) ≤ _ at hb
            omega
          obtain ⟨z, hzchain, hzR, hzS, hzGnn, hzclear, hzhigh, hzact, hznon⟩ :=
            ih (by omega) (by omega) (x := y) (H := H') hH'dec
              (by simpa using hH'gt) hyHpos hyGnn hyt' (by simpa using hylow) hyR hybound
          rw [hH'len] at hzchain
          -- Fire the top again; lower gaps are now zero.
          have hzHpos : ∀ a ∈ H, 0 < g.G z a.val := by
            intro a ha
            have hgt : s < a.val := by
              have := hHgt a ha
              simp [ht] at this
              omega
            rw [hzhigh a.val (by simpa using hgt)]
            rw [hyG a.val]
            have hgt2 : t.val < a.val := by simpa [ht] using hHgt a ha
            have hne : a.val ≠ t.val := by omega
            have hne1 : a.val + 1 ≠ t.val := by omega
            simp [hne, hne1, hHpos a ha]
          have hztop : 0 < g.G z t.val := by
            have hgt : s < t.val := by simp [ht]
            rw [hzhigh t.val (by simpa using hgt), hyGtop]
            norm_num
          have hzsink : (z g.S : ℝ) < 2 * 2 ^ (h + 1) := by
            apply sink_lt_of_bound (r := 0)
            simp only [Nops, add_zero]
            have hb : x g.S + Nops (s + 2) ≤ 2 ^ (h + 1) + 1 := hsbound
            change x g.S + (2 + 2 * Nops (s + 1)) ≤ _ at hb
            rw [hzS, hyS]
            omega
          obtain ⟨w, hwchain, hwR, hwS, hwact, hwt, hwnon, hwG⟩ :=
            fire_top g (x := z) (t := t) (H := H) hHdec
              (by simpa [ht] using hHgt) hzHpos hzGnn hztop hzR hzsink
          have hwGtop : g.G w t.val = 0 := by
            rw [hwG t.val]
            simp [hzhigh t.val (by simp [ht]), hyGtop]
          have hwGnn : ∀ i, 0 ≤ g.G w i := by
            intro i
            by_cases hi : i = t.val
            · have : g.G w i = 0 := by rw [hi]; exact hwGtop
              omega
            · rw [hwG i]
              by_cases hi1 : i + 1 = t.val
              · have hnn := hzGnn i
                simp [hi, hi1]
                omega
              · simp [hi, hi1, hzGnn i]
          have hwHpos : ∀ a ∈ H, 0 < g.G w a.val := by
            intro a ha
            rw [hwG a.val]
            have hgt : t.val < a.val := by simpa [ht] using hHgt a ha
            have hne : a.val ≠ t.val := by omega
            have hne1 : a.val + 1 ≠ t.val := by omega
            simp [hne, hne1, hzHpos a ha]
          have hwt' : g.G w t'.val = 2 := by
            rw [hwG t'.val]
            have hne : t'.val ≠ t.val := by simp [ht, ht']
            have hne1 : t'.val + 1 = t.val := by simp [ht, ht']
            rw [if_neg hne, if_pos hne1]
            have := hzclear t'.val (by simp [ht'])
            rw [this]
            norm_num
          have hwlow : ∀ i, i < s → g.G w i = 0 := by
            intro i hi
            rw [hwG i]
            have hne : i ≠ t.val := by simp [ht]; omega
            have hne1 : i + 1 ≠ t.val := by simp [ht]; omega
            rw [if_neg hne, if_neg hne1]
            exact hzclear i (by omega)
          have hwbound : w g.S + Nops (s + 1) ≤ 2 ^ (h + 1) + 1 := by
            rw [hwS, hzS, hyS]
            have hb : x g.S + Nops (s + 2) ≤ 2 ^ (h + 1) + 1 := hsbound
            change x g.S + (2 + 2 * Nops (s + 1)) ≤ _ at hb
            omega
          obtain ⟨v, hvchain, hvR, hvS, hvGnn, hvclear, hvhigh, hvact, hvnon⟩ :=
            ih (by omega) (by omega) (x := w) (H := H) hHdec
              (by
                intro a ha
                have := hHgt a ha
                simp [ht] at this
                omega) hwHpos hwGnn hwt' (by simpa using hwlow) hwR hwbound
          refine ⟨v, ?_, hvR, ?_, hvGnn, ?_, ?_, ?_, ?_⟩
          · change Chain g.c x v (ClrLen (s + 2) H.length)
            have hlen : ClrLen (s + 2) H.length =
                ((H.length + 2) + ClrLen (s + 1) (H.length + 1) + (H.length + 2)) +
                  ClrLen (s + 1) H.length := by
              change _ = _
              rfl
            rw [hlen]
            exact Chain.trans (Chain.trans (Chain.trans hychain hzchain) hwchain) hvchain
          · change v g.S = x g.S + Nops (s + 2)
            rw [hvS, hwS, hzS, hyS]
            change _ = _ + (2 + 2 * Nops (s + 1))
            omega
          · intro i hi
            by_cases his : i < s + 1
            · exact hvclear i his
            · have hitop : i = t.val := by simp [ht]; omega
              have hgt : s < i := by simp [ht] at hitop; omega
              rw [hvhigh i (by simpa using hgt), hitop, hwGtop]
          · intro i hi
            have hgt : s < i := by simp [ht] at hi; omega
            have hgt2 : s + 1 < i := by simpa [ht] using hi
            rw [hvhigh i (by simpa using hgt), hwG i, hzhigh i (by simpa using hgt), hyG i]
            have hne : i ≠ t.val := by simp [ht]; omega
            have hne1 : i + 1 ≠ t.val := by simp [ht]; omega
            simp [hne, hne1]
          · intro a ha
            have hgt : s < a.val := by simp [ht] at ha; omega
            have hgt2 : s + 1 < a.val := by simpa [ht] using ha
            have hat : a ≠ t := by
              intro he
              subst he
              simp [ht] at ha
            rw [hvact a hgt, hwact a hat, hzact a hgt, hyact a hat]
          · intro rr hrS hrR hact
            rw [hvnon rr hrS hrR hact, hwnon rr hrS hrR hact, hznon rr hrS hrR hact,
              hynon rr hrS hrR hact]


end Gadget
end ChainProof

namespace ChainProof
namespace Gadget

theorem Nops_eq : ∀ r, Nops r = 2 ^ (r + 1) - 2 := by
  intro r
  induction r using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n _ ihn1 =>
      change 2 + 2 * Nops (n + 1) = 2 ^ (n + 3) - 2
      rw [ihn1]
      change 2 + 2 * (2 ^ (n + 2) - 2) = 2 ^ (n + 3) - 2
      have hpow : 2 ^ (n + 3) = 2 * 2 ^ (n + 2) := by
        have : n + 3 = (n + 2) + 1 := by omega
        rw [this, pow_succ]
        ring
      have hp : 2 ≤ 2 ^ (n + 2) := Nat.le_self_pow (by omega) _
      rw [hpow]
      omega

theorem ClrLen_zero : ∀ r, 1 ≤ r → ClrLen r 0 = (r + 2) * 2 ^ r - 2 := by
  intro r
  induction r using Nat.twoStepInduction with
  | zero => intro hr; omega
  | one => intro _; rfl
  | more n _ ihn1 =>
      intro _
      have ih' := ihn1 (by omega)
      change (0 + 2) + ClrLen (n + 1) (0 + 1) + (0 + 2) + ClrLen (n + 1) 0 =
        (n + 2 + 2) * 2 ^ (n + 2) - 2
      have hcl : ClrLen (n + 1) (0 + 1) = ClrLen (n + 1) 0 + Nops (n + 1) :=
        ClrLen_succ_q (n + 1) 0
      rw [hcl, ih', Nops_eq]
      set A := 2 ^ (n + 1)
      have hpow : 2 ^ (n + 1 + 1) = 2 * A := by
        rw [pow_succ]
        ring
      have hpow2 : 2 ^ (n + 2) = 2 * A := by
        have : n + 2 = n + 1 + 1 := by omega
        rw [this, pow_succ]
        ring
      rw [hpow]
      have hp : 2 ≤ A := by
        exact Nat.le_self_pow (by omega) _
      have hge : 2 ≤ (n + 1 + 2) * A := by
        have hn : 1 ≤ n + 1 + 2 := by omega
        have := Nat.mul_le_mul hn hp
        simpa using this
      have hR : 2 * ((n + 2 + 2) * A) = 2 * ((n + 1 + 2) * A) + 2 * A := by ring
      have hL : (n + 2 + 2) * (2 * A) = 2 * ((n + 2 + 2) * A) := by ring
      rw [hL, hR]
      omega

end Gadget
end ChainProof

namespace ChainProof
namespace Gadget

variable {h k : ℕ} (g : Gadget h k)

/-- If all gaps are zero, every active count equals its final count. -/
theorem counts_final_of_gaps_zero {x : Fin k → ℕ} (hG : ∀ i, i < h → g.G x i = 0) :
    ∀ i : Fin h, x (g.A i) = g.F i := by
  have hz : ∀ d i, i + d = h → g.z x i = 0 := by
    intro d
    induction d with
    | zero =>
        intro i hi
        have : i = h := by omega
        simp [z, this]
    | succ d ih =>
        intro i hi
        have hih : i < h := by omega
        have hnext : i + 1 + d = h := by omega
        have hznext := ih (i + 1) hnext
        have hgap := hG i hih
        unfold G at hgap
        rw [hznext] at hgap
        linarith
  intro i
  have hzi : g.z x i.val = 0 := hz (h - i.val) i.val (by omega)
  have hzdef : g.z x i.val = (x (g.A i) : ℤ) - (g.F i : ℤ) := by simp [z, i.isLt]
  rw [hzdef] at hzi
  omega

end Gadget
end ChainProof

namespace ChainProof
namespace Gadget

variable {h k : ℕ} (g : Gadget h k)

/-- Input counts have constant excess `2^(h-i)`, hence only a top gap of two. -/
theorem input_gaps (hh : 0 < h) {x : Fin k → ℕ}
    (hI : ∀ i : Fin h, x (g.A i) = 2 ^ (h - i.val + 1) + 1) :
    g.G x (h - 1) = 2 ∧ (∀ i, i < h - 1 → g.G x i = 0) ∧ (∀ i, 0 ≤ g.G x i) := by
  have hzI : ∀ i : Fin h, g.z x i.val = 2 ^ (h - i.val) := by
    intro i
    have hzdef : g.z x i.val = (x (g.A i) : ℤ) - (g.F i : ℤ) := by simp [z, i.isLt]
    rw [hzdef, hI i]
    have hF : g.F i = 2 ^ (h - i.val) + 1 := rfl
    rw [hF]
    have hpow : 2 ^ (h - i.val + 1) = 2 * 2 ^ (h - i.val) := by
      rw [pow_succ]
      ring
    have hcast : ((2 ^ (h - i.val + 1) + 1 : ℕ) : ℤ) = (2 ^ (h - i.val + 1) : ℤ) + 1 := by norm_cast
    have hcast2 : ((2 ^ (h - i.val) + 1 : ℕ) : ℤ) = (2 ^ (h - i.val) : ℤ) + 1 := by norm_cast
    rw [hcast, hcast2]
    have hpow' : (2 ^ (h - i.val + 1) : ℤ) = 2 * 2 ^ (h - i.val) := by exact_mod_cast hpow
    rw [hpow']
    ring
  have hztop : g.z x h = 0 := by simp [z]
  have hgap : ∀ i, i < h → g.G x i = g.z x i - 2 * g.z x (i + 1) := fun i _ => rfl
  have htopgap : g.G x (h - 1) = 2 := by
    have hi : h - 1 < h := by omega
    have hz1 : g.z x (h - 1) = 2 ^ (h - (h - 1)) := hzI ⟨h - 1, hi⟩
    have hsub : h - (h - 1) = 1 := by omega
    rw [hsub] at hz1
    norm_num at hz1
    have hnext : h - 1 + 1 = h := by omega
    unfold G
    rw [hnext, hztop, hz1]
    norm_num
  have hlowgap : ∀ i, i < h - 1 → g.G x i = 0 := by
    intro i hi
    have hih : i < h := by omega
    have hi1 : i + 1 < h := by omega
    have hz1 : g.z x i = 2 ^ (h - i) := hzI ⟨i, hih⟩
    have hz2 : g.z x (i + 1) = 2 ^ (h - (i + 1)) := hzI ⟨i + 1, hi1⟩
    have hsub : h - i = (h - (i + 1)) + 1 := by omega
    have hpow : 2 ^ (h - i) = 2 * 2 ^ (h - (i + 1)) := by
      rw [hsub, pow_succ]
      ring
    have hpow' : (2 : ℤ) ^ (h - i) = 2 * 2 ^ (h - (i + 1)) := by exact_mod_cast hpow
    unfold G
    rw [hz1, hz2, hpow']
    ring
  have hnn : ∀ i, 0 ≤ g.G x i := by
    intro i
    by_cases hi : i = h - 1
    · rw [hi, htopgap]
      norm_num
    · by_cases hil : i < h - 1
      · rw [hlowgap i hil]
      · have hih : h ≤ i := by omega
        have hz1 : g.z x i = 0 := by simp [z, show ¬i < h from by omega]
        have hz2 : g.z x (i + 1) = 0 := by simp [z, show ¬i + 1 < h from by omega]
        unfold G
        rw [hz1, hz2]
        norm_num
  exact ⟨htopgap, hlowgap, hnn⟩

end Gadget
end ChainProof

namespace ChainProof
namespace Gadget

variable {h k : ℕ} (g : Gadget h k)

/-- One complete phase of the gadget. -/
theorem phase (hh : 0 < h) {x : Fin k → ℕ}
    (hI : ∀ i : Fin h, x (g.A i) = 2 ^ (h - i.val + 1) + 1)
    (hR : x g.R = 3) (hS : x g.S = 1) :
    ∃ y, Chain g.c x y ((h + 2) * 2 ^ h) ∧
      y g.R = 1 ∧
      y g.S = 2 ^ (h + 1) + 1 ∧
      (∀ i : Fin h, y (g.A i) = g.F i) ∧
      (∀ r, r ≠ g.S → r ≠ g.R → (∀ a : Fin h, r ≠ g.A a) → y r = x r) := by
  have hM : (1 : ℝ) < 2 ^ (h + 1) := by
    exact_mod_cast Nat.one_lt_pow (by omega) (by omega)
  -- First frontier -> sink move.
  have hcond1 := frontier_cond g (x := x) (by
    rw [hS, hR]
    norm_num
    linarith)
  have hmove1 := legalMove_of_cond (c := g.c) (x := x) (i := g.R) (j := g.S)
    g.hSR.symm (by rw [hR]; norm_num) hcond1
  let x1 := moveConf x g.R g.S
  have hx1R : x1 g.R = 2 := by simp [x1, moveConf_self g.hSR.symm, hR]
  have hx1S : x1 g.S = 2 := by simp [x1, moveConf_dest, hS]
  have hcond2 := frontier_cond g (x := x1) (by
    rw [hx1S, hx1R]
    norm_num
    linarith)
  have hmove2 := legalMove_of_cond (c := g.c) (x := x1) (i := g.R) (j := g.S)
    g.hSR.symm (by rw [hx1R]; norm_num) hcond2
  let x2 := moveConf x1 g.R g.S
  have hx2R : x2 g.R = 1 := by simp [x2, moveConf_self g.hSR.symm, hx1R]
  have hx2S : x2 g.S = 3 := by simp [x2, moveConf_dest, hx1S]
  have hx2A : ∀ i : Fin h, x2 (g.A i) = x (g.A i) := by
    intro i
    have h1 : x1 (g.A i) = x (g.A i) := by
      apply moveConf_other
      · exact (g.hRA i).symm
      · exact (g.hSA i).symm
    have h2 : x2 (g.A i) = x1 (g.A i) := by
      apply moveConf_other
      · exact (g.hRA i).symm
      · exact (g.hSA i).symm
    exact h2.trans h1
  have hz2 : ∀ i, g.z x2 i = g.z x i := by
    intro i
    by_cases hi : i < h
    · simp [z, hi, hx2A ⟨i, hi⟩]
    · simp [z, hi]
  have hG2 : ∀ i, g.G x2 i = g.G x i := by
    intro i
    unfold G
    rw [hz2 i, hz2 (i + 1)]
  obtain ⟨htopgap, hlowgap, hnn⟩ := input_gaps g hh hI
  have hsbound : x2 g.S + Nops h ≤ 2 ^ (h + 1) + 1 := by
    rw [hx2S, Nops_eq]
    have hMnat : 2 ≤ 2 ^ (h + 1) := by
      exact Nat.le_self_pow (by omega) _
    omega
  obtain ⟨y, hychain, hyR, hyS, hyGnn, hyclear, _, _, hynon⟩ :=
    clear g h hh (le_refl h) (x := x2) (H := []) (by simp) (by simp) (by simp)
      (by intro i; rw [hG2 i]; exact hnn i)
      (by rw [hG2 (h - 1)]; exact htopgap)
      (by intro i hi; rw [hG2 i]; exact hlowgap i hi)
      hx2R hsbound
  refine ⟨y, ?_, hyR, ?_, ?_, ?_⟩
  · have hlen0 := ClrLen_zero h hh
    have hge : 2 ≤ (h + 2) * 2 ^ h := by
      have hp : 1 ≤ 2 ^ h := Nat.one_le_two_pow
      have hn : 2 ≤ h + 2 := by omega
      have := Nat.mul_le_mul hn hp
      simpa using this
    have hlen : 2 + ClrLen h 0 = (h + 2) * 2 ^ h := by
      rw [hlen0]
      omega
    have hinitial : Chain g.c x x2 2 := by
      simpa using Chain.trans (Chain.single hmove1) (Chain.single hmove2)
    have := Chain.trans hinitial hychain
    change Chain g.c x y (2 + ClrLen h [].length) at this
    simpa [hlen] using this
  · rw [hyS, hx2S, Nops_eq]
    have hMnat : 2 ≤ 2 ^ (h + 1) := by
      exact Nat.le_self_pow (by omega) _
    omega
  · exact counts_final_of_gaps_zero g hyclear
  · intro r hrS hrR hact
    rw [hynon r hrS hrR hact]
    have h1 : x1 r = x r := by
      apply moveConf_other
      · exact hrR
      · exact hrS
    have h2 : x2 r = x1 r := by
      apply moveConf_other
      · exact hrR
      · exact hrS
    exact h2.trans h1

end Gadget
end ChainProof

namespace ChainProof
namespace Global

/-- Global parameters for the construction. -/
def N (h : ℕ) : ℕ := 2 ^ (h + 1)
def K (h : ℕ) : ℕ := N h + h + 3
def c (h : ℕ) : Fin (K h) → ℝ := fun i => 2 ^ i.val
def L (h : ℕ) : ℕ := (h + 2) * 2 ^ h

/-- Bounds ensuring the whole window at frontier `J` lies inside the boxes. -/
def JBounds (h J : ℕ) : Prop := h + 2 ≤ J ∧ J < K h

def Sind {h J : ℕ} (hJ : JBounds h J) : Fin (K h) := ⟨J - h - 2, by
  have h1 := hJ.1
  have h2 := hJ.2
  unfold K N at h2
  unfold K N
  omega⟩

def Iind {h J : ℕ} (hJ : JBounds h J) : Fin (K h) := ⟨J - h - 1, by
  have h1 := hJ.1
  have h2 := hJ.2
  unfold K N at h2
  unfold K N
  omega⟩

def Aind {h J : ℕ} (hJ : JBounds h J) (i : Fin h) : Fin (K h) := ⟨J - h + i.val, by
  have h1 := hJ.1
  have h2 := hJ.2
  unfold K N at h2
  unfold K N
  have := i.isLt
  omega⟩

def Rind {h J : ℕ} (hJ : JBounds h J) : Fin (K h) := ⟨J, by
  have h1 := hJ.1
  have h2 := hJ.2
  unfold K N at h2
  unfold K N
  omega⟩

/-- Local state required at the start of the phase with frontier `J`. -/
def P {h J : ℕ} (hJ : JBounds h J) (x : Fin (K h) → ℕ) : Prop :=
  (∀ r : Fin (K h), r.val ≤ J - h - 2 → x r = 1) ∧
  x (Iind hJ) = N h + 1 ∧
  (∀ i : Fin h, x (Aind hJ i) = 2 ^ (h - i.val + 1) + 1) ∧
  x (Rind hJ) = 3

/-- The gadget with frontier `J`, obtained by scaling the global coefficients. -/
noncomputable def mkGadget {h J : ℕ} (hJ : JBounds h J) : Gadget h (K h) where
  c := c h
  f := 2 ^ (J - h - 1)
  hf := by positivity
  S := Sind hJ
  R := Rind hJ
  A := Aind hJ
  hinj := by
    intro i j he
    have hv : J - h + i.val = J - h + j.val := by
      simpa [Aind] using congrArg Fin.val he
    exact Fin.ext (by omega)
  hSR := by
    intro he
    have := congrArg Fin.val he
    simp [Sind, Rind] at this
    have := hJ.1
    omega
  hSA := by
    intro i he
    have := congrArg Fin.val he
    simp [Sind, Aind] at this
    have hi := i.isLt
    have := hJ.1
    omega
  hRA := by
    intro i he
    have := congrArg Fin.val he
    simp [Rind, Aind] at this
    have hi := i.isLt
    have hj := hJ.1
    omega
  cR := by
    change (2 : ℝ) ^ J = 2 ^ (h + 1) * 2 ^ (J - h - 1)
    rw [← pow_add]
    congr 1
    have := hJ.1
    omega
  cA := by
    intro i
    change (2 : ℝ) ^ (J - h + i.val) = 2 ^ (i.val + 1) * 2 ^ (J - h - 1)
    rw [← pow_add]
    congr 1
    have := hJ.1
    omega
  cS := by
    change (2 : ℝ) ^ (J - h - 2) = (1 / 2) * 2 ^ (J - h - 1)
    have he : J - h - 1 = (J - h - 2) + 1 := by
      have := hJ.1
      omega
    rw [he, pow_succ]
    ring

end Global
end ChainProof

namespace ChainProof
namespace Global

/-- Sliding-window phase: output of the phase at `J` is input for `J-1`. -/
theorem phase_at_J {h J : ℕ} (hh : 0 < h) (hJ : JBounds h J) (hJp : h + 3 ≤ J)
    {x : Fin (K h) → ℕ} (hP : P hJ x) :
    ∃ y, Chain (c h) x y (L h) ∧
      ∃ hJ' : JBounds h (J - 1), P hJ' y := by
  have hJ' : JBounds h (J - 1) := by
    constructor
    · omega
    · have h2 := hJ.2
      unfold K N at h2
      unfold K N
      omega
  let g := mkGadget hJ
  have hI : ∀ i : Fin h, x (g.A i) = 2 ^ (h - i.val + 1) + 1 := by
    intro i
    exact hP.2.2.1 i
  have hR : x g.R = 3 := hP.2.2.2
  have hS : x g.S = 1 := by
    apply hP.1 (Sind hJ)
    simp [Sind]
  obtain ⟨y, hychain, hyR, hyS, hyF, hynon⟩ := Gadget.phase g hh hI hR hS
  refine ⟨y, ?_, hJ', ?_⟩
  · simpa [L, g, mkGadget] using hychain
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Fresh low boxes are untouched.
    intro r hr
    have hynonr : y r = x r := by
      apply hynon r
      · intro he
        have hv := congrArg Fin.val he
        simp [g, mkGadget, Sind] at hv
        omega
      · intro he
        have hv := congrArg Fin.val he
        simp [g, mkGadget, Rind] at hv
        omega
      · intro i he
        have hv := congrArg Fin.val he
        simp [g, mkGadget, Aind] at hv
        have hi := i.isLt
        omega
    rw [hynonr]
    apply hP.1 r
    omega
  · -- Old sink becomes the new inert box.
    change y (Iind hJ') = N h + 1
    have he : Iind hJ' = Sind hJ := by
      apply Fin.ext
      simp [Iind, Sind]
      have := hJp
      omega
    rw [he]
    simpa [g, mkGadget, N] using hyS
  · -- Old active boxes become the next phase's input; old inert becomes lowest active.
    intro i
    change y (Aind hJ' i) = 2 ^ (h - i.val + 1) + 1
    by_cases hi0 : i.val = 0
    · have he : Aind hJ' i = Iind hJ := by
        apply Fin.ext
        simp [Aind, Iind]
        omega
      rw [he]
      have hinert : y (Iind hJ) = x (Iind hJ) := by
        apply hynon (Iind hJ)
        · intro he
          have hv := congrArg Fin.val he
          simp [g, mkGadget, Iind, Sind] at hv
          have := hJ.1
          omega
        · intro he
          have hv := congrArg Fin.val he
          simp [g, mkGadget, Iind, Rind] at hv
          have := hJ.1
          omega
        · intro a he
          have hv := congrArg Fin.val he
          simp [g, mkGadget, Iind, Aind] at hv
          have := hJ.1
          have ha := a.isLt
          omega
      rw [hinert, hP.2.1]
      have : h - i.val + 1 = h + 1 := by omega
      rw [this]
      exact (congrArg (· + 1) (by rfl : 2 ^ (h + 1) = N h)).symm
    · obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      let iv : Fin h := ⟨v, by omega⟩
      have he : Aind hJ' i = Aind hJ iv := by
        apply Fin.ext
        simp [Aind]
        have hiv : iv.val = v := rfl
        have := hJp
        omega
      rw [he]
      have hfin := hyF iv
      change y (Aind hJ iv) = g.F iv at hfin
      rw [hfin]
      change 2 ^ (h - v) + 1 = 2 ^ (h - i.val + 1) + 1
      congr 2
      omega
  · -- Highest old active box becomes the new frontier with three balls.
    change y (Rind hJ') = 3
    let iv : Fin h := ⟨h - 1, by omega⟩
    have he : Rind hJ' = Aind hJ iv := by
      apply Fin.ext
      simp [Rind, Aind]
      have := hJp
      have hiv : iv.val = h - 1 := rfl
      have := hh
      omega
    rw [he]
    have hfin := hyF iv
    change y (Aind hJ iv) = g.F iv at hfin
    rw [hfin]
    change 2 ^ (h - (h - 1)) + 1 = 3
    have : h - (h - 1) = 1 := by omega
    rw [this]
    norm_num

end Global
end ChainProof

namespace ChainProof
namespace Global

/-- Natural-index description of the initial configuration. -/
def X (h r : ℕ) : ℕ :=
  if r ≤ N h then 1
  else if r = N h + 1 then N h + 1
  else if r ≤ N h + h + 1 then 2 ^ (h - (r - (N h + 2)) + 1) + 1
  else 3

def x0 (h : ℕ) : Fin (K h) → ℕ := fun r => X h r.val

/-- Sum of the input counts over the active boxes. -/
theorem active_sum : ∀ h, ∑ j ∈ Finset.range h, 2 ^ (h - j + 1) = 2 ^ (h + 2) - 4 := by
  intro h
  induction h with
  | zero => norm_num
  | succ h ih =>
      rw [Finset.sum_range_succ]
      have hterm : ∀ j ∈ Finset.range h, 2 ^ (h + 1 - j + 1) = 2 * 2 ^ (h - j + 1) := by
        intro j hj
        have hjlt : j < h := Finset.mem_range.mp hj
        have hsub : h + 1 - j + 1 = (h - j + 1) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih]
      have hp : 4 ≤ 2 ^ (h + 2) := by
        have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega : 2 ≤ h + 2)
        simpa using h2
      have hlast : h + 1 - h + 1 = 2 := by omega
      rw [hlast]
      have hpow : 2 ^ (h + 1 + 2) = 2 * 2 ^ (h + 2) := by
        have : h + 1 + 2 = (h + 2) + 1 := by omega
        rw [this, pow_succ]
        ring
      rw [hpow]
      norm_num
      omega

end Global
end ChainProof

namespace ChainProof
namespace Global

/-- The initial configuration has exactly the advertised number of balls. -/
theorem sum_x0 (hh : 0 < h) :
    Finset.sum Finset.univ (x0 h) = 2 ^ (h + 3) + h + 1 := by
  have hK : K h = (N h + 1) + (h + 2) := by unfold K; omega
  unfold x0
  rw [Fin.sum_univ_eq_sum_range]
  rw [hK, Finset.sum_range_add]
  have hlow : ∑ i ∈ Finset.range (N h + 1), X h i = N h + 1 := by
    calc
      ∑ i ∈ Finset.range (N h + 1), X h i = ∑ i ∈ Finset.range (N h + 1), 1 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        simp [X, show i ≤ N h from by omega]
      _ = N h + 1 := by simp
  have hsplit : ∑ i ∈ Finset.range (h + 2), X h ((N h + 1) + i) =
      X h (N h + 1) + ∑ i ∈ Finset.range (h + 1), X h ((N h + 1) + (1 + i)) := by
    have hh2 : h + 2 = 1 + (h + 1) := by omega
    rw [hh2, Finset.sum_range_add]
    simp
  have hinert : X h (N h + 1) = N h + 1 := by
    simp [X]
  have hact : ∑ i ∈ Finset.range h, X h ((N h + 1) + (1 + i)) =
      ∑ i ∈ Finset.range h, (2 ^ (h - i + 1) + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hr : (N h + 1) + (1 + i) = N h + 2 + i := by omega
    rw [hr]
    have hle : ¬ N h + 2 + i ≤ N h := by omega
    have hne : N h + 2 + i ≠ N h + 1 := by omega
    have hle2 : N h + 2 + i ≤ N h + h + 1 := by omega
    have hsub : N h + 2 + i - (N h + 2) = i := by omega
    simp [X, hle, hne, hle2, hsub]
  have hfront : X h ((N h + 1) + (1 + h)) = 3 := by
    have hr : (N h + 1) + (1 + h) = N h + h + 2 := by omega
    rw [hr]
    have hle : ¬ N h + h + 2 ≤ N h := by omega
    have hne : N h + h + 2 ≠ N h + 1 := by omega
    have hle2 : ¬ N h + h + 2 ≤ N h + h + 1 := by omega
    simp [X, hle, hne, hle2]
  have hsumrange : ∑ i ∈ Finset.range (h + 1), X h ((N h + 1) + (1 + i)) =
      (∑ i ∈ Finset.range h, X h ((N h + 1) + (1 + i))) + X h ((N h + 1) + (1 + h)) := by
    rw [Finset.sum_range_succ]
  have hactsum : ∑ i ∈ Finset.range h, (2 ^ (h - i + 1) + 1) =
      (2 ^ (h + 2) - 4) + h := by
    rw [Finset.sum_add_distrib, active_sum]
    simp
  rw [hlow, hsplit, hinert, hsumrange, hact, hactsum, hfront]
  have hA : 2 ^ (h + 2) = 2 * N h := by
    unfold N
    rw [pow_succ]
    ring
  have h3 : 2 ^ (h + 3) = 2 * 2 ^ (h + 2) := by
    have : h + 3 = (h + 2) + 1 := by omega
    rw [this, pow_succ]
    ring
  have hge : 4 ≤ 2 ^ (h + 2) := by
    have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega : 2 ≤ h + 2)
    simpa using h2
  omega

end Global
end ChainProof

namespace ChainProof
namespace Global

def J0 (h : ℕ) : ℕ := N h + h + 2

theorem hJ0 (h : ℕ) : JBounds h (J0 h) := by
  constructor
  · unfold J0
    omega
  · unfold J0 K
    omega

/-- The initial configuration is exactly the first window's input state. -/
theorem P_initial (hh : 0 < h) : P (hJ0 h) (x0 h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    have hle : r.val ≤ N h := by
      unfold J0 at hr
      omega
    simp [x0, X, hle]
  · have he : (Iind (hJ0 h)).val = N h + 1 := by
      simp [Iind, J0]
      omega
    have hle : ¬ (Iind (hJ0 h)).val ≤ N h := by rw [he]; omega
    have hne : (Iind (hJ0 h)).val = N h + 1 := he
    simp [x0, X, hle, hne]
  · intro i
    have he : (Aind (hJ0 h) i).val = N h + 2 + i.val := by
      simp [Aind, J0]
      omega
    have hi := i.isLt
    have hle : ¬ (Aind (hJ0 h) i).val ≤ N h := by rw [he]; omega
    have hne : (Aind (hJ0 h) i).val ≠ N h + 1 := by rw [he]; omega
    have hle2 : (Aind (hJ0 h) i).val ≤ N h + h + 1 := by rw [he]; omega
    have hsub : (Aind (hJ0 h) i).val - (N h + 2) = i.val := by rw [he]; omega
    simp [x0, X, hle, hne, hle2, hsub]
  · have he : (Rind (hJ0 h)).val = N h + h + 2 := by
      simp [Rind, J0]
    have hle : ¬ (Rind (hJ0 h)).val ≤ N h := by rw [he]; omega
    have hne : (Rind (hJ0 h)).val ≠ N h + 1 := by rw [he]; omega
    have hle2 : ¬ (Rind (hJ0 h)).val ≤ N h + h + 1 := by rw [he]; omega
    simp [x0, X, hle, hne, hle2]

end Global
end ChainProof

namespace ChainProof
namespace Global

/-- Iterating phases along the sliding window. -/
theorem phases (hh : 0 < h) : ∀ p, p ≤ N h →
    ∃ x, Chain (c h) (x0 h) x (p * L h) ∧
      ∃ hpB : JBounds h (J0 h - p), P hpB x := by
  intro p
  induction p with
  | zero =>
      intro hp
      exact ⟨x0 h, by simpa using Chain.refl (c := c h) (x0 h), hJ0 h, P_initial hh⟩
  | succ p ih =>
      intro hp
      have hp' : p ≤ N h := by omega
      obtain ⟨x, hxchain, hpB, hP⟩ := ih hp'
      have hpN : p < N h := by omega
      have hJphase : h + 3 ≤ J0 h - p := by
        unfold J0
        omega
      obtain ⟨y, hychain, hJ', hP'⟩ := phase_at_J hh hpB hJphase hP
      have he : J0 h - (p + 1) = (J0 h - p) - 1 := by omega
      rw [he]
      refine ⟨y, ?_, hJ', hP'⟩
      have hchain := Chain.trans hxchain hychain
      have hlen : p * L h + L h = (p + 1) * L h := by ring
      simpa [hlen] using hchain

end Global
end ChainProof

namespace ChainProof
namespace Global

/-- For large enough `h`, the constructed chain length beats `C*n^2`. -/
theorem length_gt {C : ℝ} (hC : 0 < C) {h : ℕ} (hh : 0 < h)
    (hlarge : 128 * C < (h : ℝ) + 2) :
    C * ((2 ^ (h + 3) + h + 1 : ℕ) : ℝ) ^ 2 < (N h * L h : ℝ) := by
  have hnle : 2 ^ (h + 3) + h + 1 ≤ 2 ^ (h + 4) := by
    have h1 : h + 1 < 2 ^ (h + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (h + 1) ≤ 2 ^ (h + 3) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : h + 1 ≤ 2 ^ (h + 3) := by omega
    have h4 : 2 ^ (h + 4) = 2 * 2 ^ (h + 3) := by
      have : h + 4 = (h + 3) + 1 := by omega
      rw [this, pow_succ]
      ring
    omega
  have hnR : ((2 ^ (h + 3) + h + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (h + 4) := by
    exact_mod_cast hnle
  have hn0 : (0 : ℝ) ≤ ((2 ^ (h + 3) + h + 1 : ℕ) : ℝ) := by positivity
  have hn2 : ((2 ^ (h + 3) + h + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (h + 4)) ^ 2 :=
    pow_le_pow_left₀ hn0 hnR 2
  have hmul : C * ((2 ^ (h + 3) + h + 1 : ℕ) : ℝ) ^ 2 ≤ C * ((2 : ℝ) ^ (h + 4)) ^ 2 :=
    mul_le_mul_of_nonneg_left hn2 hC.le
  have hpow : ((2 : ℝ) ^ (h + 4)) ^ 2 = 2 ^ (2 * h + 8) := by
    rw [← pow_mul]
    congr 1
    omega
  rw [hpow] at hmul
  have hm : (N h * L h : ℝ) = (h + 2) * 2 ^ (2 * h + 1) := by
    unfold N L
    push_cast
    calc
      (2 : ℝ) ^ (h + 1) * ((h + 2) * 2 ^ h) = (h + 2) * (2 ^ (h + 1) * 2 ^ h) := by ring
      _ = (h + 2) * 2 ^ (2 * h + 1) := by
        rw [← pow_add]
        congr 2
        omega
  have hpowpos : (0 : ℝ) < 2 ^ (2 * h + 1) := by positivity
  have h128 : (2 : ℝ) ^ (2 * h + 8) = 128 * 2 ^ (2 * h + 1) := by
    have he : 2 * h + 8 = (2 * h + 1) + 7 := by omega
    rw [he, pow_add]
    have h7 : (2 : ℝ) ^ 7 = 128 := by norm_num
    rw [h7]
    ring
  have hmain : C * (2 : ℝ) ^ (2 * h + 8) < (h + 2) * 2 ^ (2 * h + 1) := by
    rw [h128]
    have := mul_lt_mul_of_pos_right hlarge hpowpos
    nlinarith
  rw [hm]
  exact hmul.trans_lt hmain

end Global
end ChainProof

theorem Task.claim_fails : ¬ Src.S_mo_427623.Claim := by
  intro hclaim
  obtain ⟨C, hC, hbound⟩ := hclaim
  obtain ⟨H, hH⟩ := exists_nat_gt (128 * C)
  let h := H + 1
  have hh : 0 < h := by simp [h]
  have hlarge : 128 * C < (h : ℝ) + 2 := by
    have hHc : 128 * C < (H : ℝ) := hH
    dsimp [h]
    push_cast
    linarith
  obtain ⟨x, hxchain, _, _⟩ := ChainProof.Global.phases hh (ChainProof.Global.N h) (le_refl _)
  let n := 2 ^ (h + 3) + h + 1
  let m := ChainProof.Global.N h * ChainProof.Global.L h
  obtain ⟨s, _, hstot, hsleg⟩ := ChainProof.Chain.to_seq hxchain
  have hpos : ∀ i : Fin (ChainProof.Global.K h), 0 < ChainProof.Global.c h i := by
    intro i
    unfold ChainProof.Global.c
    positivity
  have htot : ∀ t : Fin (m + 1), Finset.sum Finset.univ (s t) = n := by
    intro t
    exact (hstot t).trans (ChainProof.Global.sum_x0 hh)
  have hlt : C * (n : ℝ) ^ 2 < (m : ℝ) := by
    dsimp [n, m]
    exact_mod_cast ChainProof.Global.length_gt hC hh hlarge
  have hbound' := hbound n (ChainProof.Global.K h) (ChainProof.Global.c h) hpos m s htot hsleg
  exact not_le_of_gt hlt hbound'

namespace Src.S_mo_427623.Bridge

theorem move_of_legalMove {k : ℕ} {c : Fin k → ℝ} {x y : Fin k → ℕ} (h : LegalMove c x y) :
    OMA.S_mo_427623.Move c x y := by
  obtain ⟨i, j, hne, hpos, hcond, hxi, hyj, hother⟩ := h
  refine ⟨i, j, hpos, hcond, ?_⟩
  funext r
  by_cases hrj : r = j
  · subst hrj
    simp [hyj]
  · by_cases hri : r = i
    · subst hri
      rw [Function.update_of_ne hrj, Function.update_self]
      omega
    · rw [Function.update_of_ne hrj, Function.update_of_ne hri, hother r hri hrj]

end Src.S_mo_427623.Bridge

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427623.main) := by
  intro hmain
  apply Task.claim_fails
  obtain ⟨lam, hlam, hb⟩ := hmain
  refine ⟨lam, hlam, fun n k c hc m s hsum hleg => ?_⟩
  have h := hb k c hc m (fun t => s ⟨min t m, by omega⟩) (by
    intro t ht
    have e1 : (⟨min t m, by omega⟩ : Fin (m + 1)) = (⟨t, ht⟩ : Fin m).castSucc := by
      ext
      simp
      omega
    have e2 : (⟨min (t + 1) m, by omega⟩ : Fin (m + 1)) = (⟨t, ht⟩ : Fin m).succ := by
      ext
      simp
      omega
    show OMA.S_mo_427623.Move c (s ⟨min t m, _⟩) (s ⟨min (t + 1) m, _⟩)
    rw [e1, e2]
    exact Src.S_mo_427623.Bridge.move_of_legalMove (hleg ⟨t, ht⟩))
  have hs0 : (∑ i, s ⟨min 0 m, by omega⟩ i : ℕ) = n := hsum _
  rw [hs0] at h
  exact h
