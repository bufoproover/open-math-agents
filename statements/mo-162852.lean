import Mathlib

/-!
# coin reversal puzzle with one hand and two stacks

Source: https://mathoverflow.net/questions/162852
Credit: @bufoproover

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

namespace OMA.S_mo_162852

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


theorem main : Claim := by
  sorry

end OMA.S_mo_162852
