import Mathlib

/-!
# Homology supported in Lagrangian submanifolds in mirror quintic threefolds

Source: https://arxiv.org/abs/2005.07736
Credit: @bufoproover

The conjecture is that the integral monodromy orbit in the third homology
of the mirror quintic is determined by its orbits with coefficients in
ℤ/pℤ. ([arxiv.org](https://arxiv.org/abs/2005.07736))

Use column coordinates for the integral homology lattice, with rows,
columns, and vector coordinates indexed by 0 through 3. The starting
classes are the Lagrangian 3-torus δ₂, with coordinates (0, 1, 0, 0),
and the Lagrangian 3-sphere δ₄, with coordinates (0, 0, 0, 1).
The two monodromy generators are written below in column convention.
An integral orbit consists of the images under all finite products of
the generators and their inverses, including the empty product.
([github.com](https://github.com/danfelmath/mirrorquintic/blob/master/Orbit_in_Mirror_quintic.m))

For each of the two starting classes separately, an integral class
belongs to its orbit if and only if, for every prime p, its coordinatewise
reduction belongs to the orbit of the same starting class under the
reduced generators. This reduced orbit is the image of the integral
orbit under reduction. The monodromy element may depend on p. The test
uses primes, not prime powers, and needs no separate primitivity
hypothesis: a nonprimitive class vanishes at some prime, whereas neither
starting class does, and the reduced generators are invertible.
-/

namespace OMA.S_arxiv_2005_07736

def monodromyZero : (Matrix (Fin 4) (Fin 4) ℤ)ˣ where
  val := !![1, 0, 5, 0; 1, 1, 5, -5; 0, 0, 1, -1; 0, 0, 0, 1]
  inv := !![1, 0, -5, -5; -1, 1, 0, 5; 0, 0, 1, 1; 0, 0, 0, 1]
  val_inv := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> decide

def monodromyOne : (Matrix (Fin 4) (Fin 4) ℤ)ˣ where
  val := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 1, 0, 1]
  inv := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, -1, 0, 1]
  val_inv := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> decide

def monodromy : Subgroup ((Matrix (Fin 4) (Fin 4) ℤ)ˣ) :=
  Subgroup.closure {monodromyZero, monodromyOne}

def startingClasses : Set (Fin 4 → ℤ) :=
  {![0, 1, 0, 0], ![0, 0, 0, 1]}

def integralOrbit (s : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {v | ∃ g ∈ monodromy, Matrix.mulVec g.val s = v}

def reduceMod (p : ℕ) (v : Fin 4 → ℤ) : Fin 4 → ZMod p :=
  fun i => (v i : ZMod p)

def Claim : Prop :=
    ∀ s ∈ startingClasses, ∀ v : Fin 4 → ℤ,
      v ∈ integralOrbit s ↔
        ∀ p : ℕ, Nat.Prime p → reduceMod p v ∈ (reduceMod p '' integralOrbit s)


theorem main : Claim := by
  sorry

end OMA.S_arxiv_2005_07736
