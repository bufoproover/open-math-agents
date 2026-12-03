import Mathlib

/-!
# A Spatial-Orientation Counting Problem

Source: https://mathoverflow.net/questions/311875
Credit: @bufoproover

Start with 36 black blocks of dimensions 1 × 2 × 3. Stack them 2 across,
3 deep and 6 high to form a 6 × 6 × 6 cube, then paint its exterior red,
leaving the other block faces black. In how many ways can all 36 blocks be
reassembled into the cube with an entirely red exterior? The question asks
for a counting process rather than necessarily an evaluated number.

Use axes 0, 1 and 2 for across, depth and height. The initial block lengths
on these axes are 3, 2 and 1, and the initial block indices are respectively
0–1, 0–2 and 0–5. Unit cells are indexed by their lower corner, with each
coordinate in 0–5. A face is indexed by its local axis and a Boolean:
false is the lower face and true is the upper face. Initially a face is red
exactly when it lies on the corresponding exterior plane, at 0 or 6.

The grid model retains the possible reassemblies: every block has a red
face, and the total red area is exactly the exterior area, so every block
must have a face on the exterior. Each exterior square is tiled by
rectangles, which are axis-aligned: their edge directions agree across
shared edge segments and with the boundary of the square. The blocks
are therefore axis-aligned as well. A line parallel to a cube axis that
avoids the seams in the transverse coordinates crosses whole block
lengths, so their endpoints are at integer coordinates.

A pose gives a lower corner, a permutation from local to cube axes, and
the local axes whose directions are reversed. Only proper rotations are
allowed. Every exterior-facing block face must be red, and every unit
cell must belong to exactly one block. Count partitions into block
regions, not assignments of original block indices or rotations that
leave the partition unchanged. Keep the cube axes fixed: do not identify
different partitions under rotations of the whole cube.

The counting process takes the original blocks in lexicographic order
of their initial indices. For each block it tries each legal region
contained in the still-uncovered cells, removes that region and recurses.
A branch is complete exactly when no blocks and no uncovered cells
remain. Take the cardinality of the finite set of resulting partitions
so that multiple placement histories for the same partition count once.
-/

namespace OMA.S_mo_311875

abbrev Axis := Fin 3
abbrev Cell := Axis → Fin 6
abbrev Brick := Fin 2 × Fin 3 × Fin 6
abbrev Pose := Cell × Equiv.Perm Axis × (Axis → Bool)
abbrev Partition := Finset (Finset Cell)

def lengthAlong (i : Axis) : ℕ :=
  3 - i.val

def initialIndex (b : Brick) (i : Axis) : ℕ :=
  if i = 0 then b.1.val else if i = 1 then b.2.1.val else b.2.2.val

def InitiallyRed (b : Brick) (i : Axis) (upper : Bool) : Prop :=
  (initialIndex b i + (if upper = true then 1 else 0)) * lengthAlong i =
    (if upper = true then 6 else 0)

def lower (p : Pose) (i : Axis) : ℕ :=
  (p.1 (p.2.1 i)).val

def BoundaryFace (p : Pose) (i : Axis) (upper : Bool) : Prop :=
  lower p i + (if upper = true then lengthAlong i else 0) =
    (if upper = true then 6 else 0)

def Legal (b : Brick) (p : Pose) : Prop :=
  (Equiv.Perm.sign p.2.1 : ℤ) =
    (-1 : ℤ) ^ ((Finset.univ : Finset Axis).filter (fun i => p.2.2 i = true)).card ∧
  (∀ i : Axis, lower p i + lengthAlong i ≤ 6) ∧
  (∀ (i : Axis) (upper : Bool),
    BoundaryFace p i (if p.2.2 i = true then !upper else upper) →
      InitiallyRed b i upper)

def region (p : Pose) : Finset Cell :=
  Finset.univ.filter (fun x : Cell =>
    ∀ i : Axis,
      lower p i ≤ (x (p.2.1 i)).val ∧
        (x (p.2.1 i)).val < lower p i + lengthAlong i)

def IsReassembly (s : Partition) : Prop :=
  ∃ p : Brick → Pose,
    (∀ b : Brick, Legal b (p b)) ∧
    (∀ x : Cell, ∃! b : Brick, x ∈ region (p b)) ∧
    s = (Finset.univ : Finset Brick).image (fun b => region (p b))

def originalBricks : List Brick :=
  (List.finRange 2).flatMap (fun a =>
    (List.finRange 3).flatMap (fun d =>
      (List.finRange 6).map (fun h => (a, d, h))))

noncomputable def legalRegions (b : Brick) : Finset (Finset Cell) := by
  letI : DecidablePred (Legal b) := fun p => by
    unfold Legal BoundaryFace InitiallyRed
    infer_instance
  exact ((Finset.univ : Finset Pose).filter (Legal b)).image region

noncomputable def enumerate : List Brick → Finset Cell → Finset Partition
  | [], free => if free = ∅ then {∅} else ∅
  | b :: bs, free =>
    ((legalRegions b).filter (fun r => r ⊆ free)).biUnion (fun r =>
      (enumerate bs (free \ r)).image (fun s => insert r s))

theorem main :
    Set.ncard {s : Partition | IsReassembly s} =
      (enumerate originalBricks (Finset.univ : Finset Cell)).card := by
  sorry

end OMA.S_mo_311875
