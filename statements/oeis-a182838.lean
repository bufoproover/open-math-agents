import Mathlib

/-!
# A182838: H-toothpick sequence in the first quadrant starting with a D-toothpick placed on the diagonal [(0,1), (1,2)]

Source: https://oeis.org/A182838
Credit: @bufoproover

The conjecture is that for every integer n ≥ 0,
a(n) = (A182840(n+1) + A267458(n+1) - 2)/4, with exact division.

Here a(n) counts all toothpicks present after stage n, including the vertical
unit toothpicks and the diagonal D-toothpicks of length √2. Stage 0 is empty
and stage 1 consists of the edge from (0,1) to (1,2). Both endpoints of
each edge must lie in the closed first quadrant, and vertical edges on
the y-axis are excluded.

In integer coordinates, the three net neighbors of (x,y) are (x,y+d) and
(x±1,y-d), where d is 1 on even rows and -1 on odd rows. At each subsequent
stage, use the edges present before that stage to find the exposed vertices,
namely those incident to exactly one edge. From each exposed vertex add all
permitted net edges not already present. Add them simultaneously, retaining
all previous edges and counting each undirected edge only once. A182840(n)
is the corresponding cumulative count on the full hexagonal net, represented
by the same neighbors without the quadrant restrictions. Its stage 0 is
empty and its stage 1 is one vertical edge, chosen here from (0,0) to (0,1).

A267458(n) counts ON cells at positions -n through n, inclusive, after n
simultaneous updates of Rule 133 on the integer line. At time 0 only position
0 is ON. The next state is ON exactly for the left-center-right triples
000, 010 and 111. The interval restricts the count, not the update.
-/

namespace OMA.S_oeis_a182838

abbrev Vertex := ℤ × ℤ
abbrev Edge := Finset Vertex

def netNeighbors (p : Vertex) : Finset Vertex :=
  let d : ℤ := if p.2 % 2 = 0 then 1 else -1
  {(p.1, p.2 + d), (p.1 - 1, p.2 - d), (p.1 + 1, p.2 - d)}

def grow (quadrant : Bool) (edges : Finset Edge) : Finset Edge :=
  let vertices := edges.biUnion (fun e => e)
  let exposed := vertices.filter (fun p => (edges.filter (fun e => p ∈ e)).card = 1)
  let additions := exposed.biUnion fun p =>
    let candidates := (netNeighbors p).filter fun q =>
      ({p, q} : Edge) ∉ edges ∧
        (quadrant = false ∨
          (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (p.1 ≠ 0 ∨ q.1 ≠ 0)))
    candidates.image (fun q => ({p, q} : Edge))
  edges ∪ additions

def stages (quadrant : Bool) : ℕ → Finset Edge
  | 0 => ∅
  | n + 1 =>
      if n = 0 then
        if quadrant then {({(0, 1), (1, 2)} : Edge)}
        else {({(0, 0), (0, 1)} : Edge)}
      else
        grow quadrant (stages quadrant n)

def a182838 (n : ℕ) : ℕ :=
  (stages true n).card

def a182840 (n : ℕ) : ℕ :=
  (stages false n).card

def rule133 : ℕ → ℤ → Bool
  | 0, x => decide (x = 0)
  | n + 1, x =>
      match rule133 n (x - 1), rule133 n x, rule133 n (x + 1) with
      | false, false, false => true
      | false, true, false => true
      | true, true, true => true
      | _, _, _ => false

noncomputable def a267458 (n : ℕ) : ℕ :=
  ((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun x => rule133 n x = true)).card

def Claim : Prop := ∀ n : ℕ,
    4 * a182838 n + 2 = a182840 (n + 1) + a267458 (n + 1)


theorem main : Claim := by
  sorry

end OMA.S_oeis_a182838
