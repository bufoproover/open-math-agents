import Mathlib

/-!
# How does Conway's proposed compromise for constructing the real numbers in ONAG actually work?

Source: https://mathoverflow.net/questions/360524
Credit: @bufoproover

Conway proposes constructing the rationals classically, then constructing the
reals as Dedekind sections of the rationals using his rules for addition and
multiplication. The question is how to make the multiplication rule work without
splitting into sign cases: its options already involve products of a rational
with a real, but the classical rationals have no left and right options.

Each finite real is represented by two nonempty sets of rationals. Every left
option is strictly less than every right option, and at most one rational is
in neither set. If the boundary is rational, these conditions allow it to
belong to either side or to neither. The real value of a cut is the supremum
of its left set, and the output cut uses strict rational sections.

For every rational multiplier q, including zero, and every bracket a, b from
the left and right sets, take min(qa,qb) and max(qa,qb) as bounds. The rationals
strictly below some lower bound and those strictly above some upper bound
form the two sections of the scaled cut. This defines mixed multiplication
using only rational arithmetic.

For cuts x and y and rational options a of x and b of y, form the option
a*y + b*x - a*b by adding the corresponding sections of the scaled cuts,
translating by -a*b, and taking strict sections. The left options use all
pairs from the same side; the right options use all pairs from opposite sides.
A rational belongs to the resulting left section if it is strictly below
some left option, and to the right section if it is strictly above some
right option.

The assertion is that this construction gives exactly the two strict rational
sections of the ordinary real product for every pair of input cuts. Conway's
remark about one-line proofs motivates the question but specifies no measure
of proof length.
-/

namespace OMA.S_mo_360524

abbrev Sections := Set ℚ × Set ℚ

abbrev RationalCut :=
  {C : Sections //
    C.1.Nonempty ∧ C.2.Nonempty ∧
    (∀ a ∈ C.1, ∀ b ∈ C.2, a < b) ∧
    (∀ a b : ℚ, a ∉ C.1 ∪ C.2 → b ∉ C.1 ∪ C.2 → a = b)}

noncomputable def cutValue (C : RationalCut) : ℝ :=
  sSup ((fun q : ℚ => (q : ℝ)) '' C.val.1)

noncomputable def realSections (x : ℝ) : Sections :=
  (LinearOrderedField.cutMap ℚ x, {q : ℚ | x < (q : ℝ)})

def scaleSections (q : ℚ) (C : Sections) : Sections :=
  ({r | ∃ a ∈ C.1, ∃ b ∈ C.2, r < min (q * a) (q * b)},
   {r | ∃ a ∈ C.1, ∃ b ∈ C.2, max (q * a) (q * b) < r})

def productOption (X Y : Sections) (a b : ℚ) : Sections :=
  let A := scaleSections a Y
  let B := scaleSections b X
  ({r | ∃ u ∈ A.1, ∃ v ∈ B.1, r < u + v - a * b},
   {r | ∃ u ∈ A.2, ∃ v ∈ B.2, u + v - a * b < r})

def conwayMul (X Y : Sections) : Sections :=
  ({r | (∃ a ∈ X.1, ∃ b ∈ Y.1, r ∈ (productOption X Y a b).1) ∨
        (∃ a ∈ X.2, ∃ b ∈ Y.2, r ∈ (productOption X Y a b).1)},
   {r | (∃ a ∈ X.1, ∃ b ∈ Y.2, r ∈ (productOption X Y a b).2) ∨
        (∃ a ∈ X.2, ∃ b ∈ Y.1, r ∈ (productOption X Y a b).2)})

theorem main : ∀ X Y : RationalCut,
    conwayMul X.val Y.val = realSections (cutValue X * cutValue Y) := by
  sorry

end OMA.S_mo_360524
