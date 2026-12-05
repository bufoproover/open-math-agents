import Mathlib

/-!
# A327330: Concave pentagon toothpick sequence (see Comments for precise definition).

Source: https://oeis.org/A327330
Credit: @bufoproover

Both constructions take place on an infinite triangular lattice and start
with no toothpicks at stage 0. A327330 uses vertical I-toothpicks at odd
stages and upward-pointing V-toothpicks at even stages. A327332 reverses
these parities. Stage 1 places a single piece of the prescribed kind.
Each piece consists of two unit edges and counts as one toothpick.
 ([oeis.org](https://oeis.org/A327330/internal))

Use integer coordinates in the basis (0, 1), (√3 / 2, 1 / 2) of the
plane. A placed piece is specified by its kind and the common vertex
of its two edges, taken to be the origin for the initial piece.
The two outer ends have offsets (1, 0) and (-1, 0) for an I-toothpick
and (0, -1) and (-1, 1) for a V-toothpick. Thus the V has its common
vertex above both ends and an angle of 120 degrees between its edges.
 ([oeis.org](https://oeis.org/A161206))

An outer end is free if it belongs to exactly one existing piece and
is not the common vertex of any existing piece. At each stage after
stage 1, place the common vertex of one new piece of the prescribed
kind at every free end of the previous configuration. All placements
are simultaneous, so contacts created in that stage affect only later
placements. Previously placed pieces are retained.
 ([oeis.org](https://oeis.org/A327330/internal))

The conjecture is that for every integer k ≥ 0, including k = 0,
the two constructions have the same total number of placed pieces
after stage 2^k: A327330(2^k) = A327332(2^k).
 ([oeis.org](https://oeis.org/A327330))
-/

namespace OMA.S_oeis_a327330

abbrev Point := ℤ × ℤ

abbrev Piece := Bool × Point

def ends (p : Piece) : Finset Point :=
  if p.1 then
    {p.2 + (0, -1), p.2 + (-1, 1)}
  else
    {p.2 + (1, 0), p.2 + (-1, 0)}

def freeEnd (s : Finset Piece) (x : Point) : Prop :=
  (s.filter (fun p => x ∈ ends p)).card = 1 ∧
    (s.filter (fun p => p.2 = x)).card = 0

def advance (useV : Bool) (s : Finset Piece) : Finset Piece :=
  letI : DecidablePred (freeEnd s) := fun x => by
    unfold freeEnd
    infer_instance
  s ∪ ((s.biUnion ends).filter (freeEnd s)).image (fun x => (useV, x))

def configuration (startsWithV : Bool) : ℕ → Finset Piece
  | 0 => ∅
  | 1 => {(startsWithV, (0, 0))}
  | n + 2 =>
      advance (if (n + 2) % 2 = 0 then !startsWithV else startsWithV)
        (configuration startsWithV (n + 1))

def Claim : Prop := ∀ k : ℕ,
    (configuration false (2 ^ k)).card = (configuration true (2 ^ k)).card


theorem main : Claim := by
  sorry

end OMA.S_oeis_a327330
