import Mathlib

/-!
# Number of Gauss chords (except not :-)

Source: https://mathoverflow.net/questions/264320
Credit: @bufoproover

For a positive integer n, place 2n distinct points on a circle and join
consecutive points in black. Pair all the points by straight chords in a
second color, so that each point belongs to exactly one chord. Chords may
cross, and crossings do not count as vertices. A chord may not join two
points that are direct neighbors or have a common neighbor on the black
circle, since the graph would then be reducible as a 3n-j symbol. Thus
the permitted chords are unordered pairs at cyclic distance at least 3,
where distance is measured in steps along the shorter arc. The vertices
are indexed by ZMod (2*n), starting at 0, with adjacency on the circle
given by steps of one modulo 2*n.

Count two diagrams as the same exactly when a rotation or reflection of
the cyclic order carries one chord set to the other, preserving the two
edge colors. On the indices, these symmetries are x ↦ x+a and x ↦ −x+a,
with a ranging over ZMod (2*n).

The source gives counts 0, 1, and 3 for 2n equal to 4, 6, and 8,
respectively, and asks for a general formula. It mentions subtracting the
forbidden diagrams from the unrestricted counts of Stoimenow as a possible
approach.

The formula stated here averages one coefficient over all 4n dihedral
elements g. For each g, partition the permitted chords into orbits under
its powers. Each orbit O contributes a factor of one plus the product,
over all chords in O, of the two endpoint variables of each chord. Take
the coefficient of the monomial containing each vertex variable exactly
once, then sum these coefficients and divide by 4n.
-/

namespace OMA.S_mo_264320

open scoped BigOperators

def chordGraph (m : ℕ) : SimpleGraph (ZMod m) :=
  SimpleGraph.circulantGraph {d | 3 ≤ min d.val (-d).val}

abbrev ChordMatching (m : ℕ) :=
  {M : (chordGraph m).Subgraph // M.IsPerfectMatching}

def vertexImage {m : ℕ} : DihedralGroup m → ZMod m → ZMod m
  | .r a, x => x + a
  | .sr a, x => -(x + a)

def Diagram (m : ℕ) : Type :=
  Quot (fun M N : ChordMatching m =>
    ∃ g : DihedralGroup m, ∀ x y : ZMod m,
      M.val.Adj x y ↔ N.val.Adj (vertexImage g x) (vertexImage g y))

noncomputable def chordOrbits {m : ℕ} [Fintype (ZMod m)] (g : DihedralGroup m) :
    Finset (Finset (Sym2 (ZMod m))) := by
  classical
  letI : Fintype ↥((chordGraph m).edgeSet) := Fintype.ofFinite _
  exact (chordGraph m).edgeFinset.image fun e =>
    (Finset.range (orderOf g)).image fun k => Sym2.map (vertexImage (g ^ k)) e

noncomputable def fixedMatchingCoeff {m : ℕ} [Fintype (ZMod m)]
    (g : DihedralGroup m) : ℕ := by
  classical
  exact MvPolynomial.coeff
    (∑ v : ZMod m, Finsupp.single v (1 : ℕ))
    ((chordOrbits g).prod fun O =>
      1 + O.prod (fun e =>
        (Finset.univ.filter fun v : ZMod m => v ∈ e).prod
          (fun v => (MvPolynomial.X v : MvPolynomial (ZMod m) ℕ))))

noncomputable def burnsideSum (n : ℕ) (hn : 0 < n) : ℕ := by
  letI : NeZero (2 * n) := ⟨by omega⟩
  letI : Fintype (ZMod (2 * n)) :=
    Fintype.ofEquiv (Fin (2 * n)) (ZMod.finEquiv (2 * n)).toEquiv
  letI : Fintype (DihedralGroup (2 * n)) :=
    Fintype.ofEquiv (ZMod (2 * n) ⊕ ZMod (2 * n)) DihedralGroup.equivSum.symm
  exact ∑ g : DihedralGroup (2 * n), fixedMatchingCoeff g

theorem main : ∀ (n : ℕ) (hn : 0 < n),
    (Nat.card (Diagram (2 * n)) : ℚ) =
      (burnsideSum n hn : ℚ) / (4 * (n : ℚ)) := by
  sorry

end OMA.S_mo_264320
