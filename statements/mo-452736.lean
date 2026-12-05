import Mathlib

/-!
# A basis for the 0-Hecke ring

Source: https://mathoverflow.net/questions/452736
Credit: @bufoproover

Let `(W, S)` be the Coxeter system of type `Aₙ`, realized by permutations of
`1, …, n + 1` with simple reflections `sᵢ = (i, i + 1)` for `1 ≤ i ≤ n`.
Let `R = ℤ[x₁, …, xₙ₊₁]` and let `F` be its fraction field. The action on
`R` sends `xᵢ` to `x_{w(i)}` and extends to `F`. Write coefficients on the
left in the skew group ring, so `(a w)(b v) = a w(b) (wv)`.

For `1 ≤ i ≤ n`, put `∂ⁱ = (xᵢ - xᵢ₊₁)⁻¹ (1 - sᵢ)`. Let `N` be the
unital subring generated over `ℤ` by the `sᵢ` and `∂ⁱ`. The post reports
that mixed products which become reduced Coxeter words upon replacing
each `∂ⁱ` by `sᵢ` span `N`, but are not independent. It gives a basis in
rank two and asks for a description of a basis in general. Here a basis
means that every element of `N` has a unique finite integer linear
combination in the listed elements; those elements need not themselves
be reduced words. This is the ring defined using `∂ⁱ`, not the one defined
using `∂ⁱ xᵢ`.

Lean uses zero-based indices: `j : Fin (n + 1)` denotes variable `j.val + 1`
and `i : Fin n` denotes simple reflection `i.val + 1`. The rank-zero case
has no generators and uses the unital convention.

The explicit description below uses integer row elimination. Set
`L = n(n + 1)/2` and let `D` be the product of `xₐ - x_b` over all ordered
pairs of distinct variable indices. Use the rows obtained by clearing
denominators with `D^L` in every product of `k` pairwise divided-difference
operators followed on the right by a permutation, for `0 ≤ k ≤ L`.
Here the operator for the pair `(a,b)` is
`(xₐ - x_b)⁻¹ (1 - (a,b))`, with `(a,b)` in this expression denoting the
transposition. The empty product is included. The columns are the
monomial–permutation coordinates occurring in the input rows, in the
order of the finite enumerations used below; repeated columns are harmless.

At each column, take a Bézout combination of the current rows whose entry
is the nonnegative gcd of their entries in that column. If the gcd is
nonzero, retain the resulting pivot row and subtract integer multiples
of it to clear the column in the rows passed to the next step. The
listed basis elements are the retained rows with their coefficients
divided by `D^L`.
-/

namespace OMA.S_mo_452736

abbrev W (n : ℕ) := Equiv.Perm (Fin (n + 1))

abbrev R (n : ℕ) := MvPolynomial (Fin (n + 1)) ℤ

abbrev F (n : ℕ) := FractionRing (R n)

abbrev Skew (n : ℕ) := SkewMonoidAlgebra (F n) (W n)

abbrev PolynomialSkew (n : ℕ) := SkewMonoidAlgebra (R n) (W n)

abbrev RootPair (n : ℕ) := Fin (n + 1) × Fin (n + 1)

noncomputable def polynomialAction (n : ℕ) : MulSemiringAction (W n) (R n) where
  smul w p := MvPolynomial.rename (⇑w) p
  one_smul p := by
    change MvPolynomial.rename id p = p
    exact MvPolynomial.rename_id_apply p
  mul_smul u v p := by
    change MvPolynomial.rename (⇑u ∘ ⇑v) p =
      MvPolynomial.rename (⇑u) (MvPolynomial.rename (⇑v) p)
    exact (MvPolynomial.rename_rename (⇑v) (⇑u) p).symm
  smul_zero w := map_zero (MvPolynomial.rename (R := ℤ) (⇑w))
  smul_add w p q := map_add (MvPolynomial.rename (R := ℤ) (⇑w)) p q
  smul_one w := map_one (MvPolynomial.rename (R := ℤ) (⇑w))
  smul_mul w p q := map_mul (MvPolynomial.rename (R := ℤ) (⇑w)) p q

noncomputable def fractionAction (n : ℕ) : MulSemiringAction (W n) (F n) :=
  letI := polynomialAction n
  IsFractionRing.mulSemiringAction (W n) (R n) (F n)

noncomputable def root (n : ℕ) (ab : RootPair n) : R n :=
  MvPolynomial.X ab.1 - MvPolynomial.X ab.2

noncomputable def heckeRing (n : ℕ) :
    letI := fractionAction n
    Subring (Skew n) :=
  letI := fractionAction n
  let s : Fin n → Skew n := fun i =>
    SkewMonoidAlgebra.single (Equiv.swap i.castSucc i.succ) 1
  let d : Fin n → Skew n := fun i =>
    SkewMonoidAlgebra.single (1 : W n)
      (algebraMap (R n) (F n) (root n (i.castSucc, i.succ)))⁻¹ * (1 - s i)
  Subring.closure (Set.range s ∪ Set.range d)

def rootPairs (n : ℕ) : Finset (RootPair n) :=
  Finset.univ.filter fun ab : RootPair n => ab.1 ≠ ab.2

def lengthBound (n : ℕ) : ℕ := n * (n + 1) / 2

noncomputable def denominator (n : ℕ) : R n :=
  (rootPairs n).prod (root n)

noncomputable def scaledDifference (n : ℕ) (ab : ↥(rootPairs n)) :
    PolynomialSkew n :=
  letI := polynomialAction n
  let p := ((rootPairs n).erase ab.val).prod (root n)
  SkewMonoidAlgebra.single (1 : W n) p -
    SkewMonoidAlgebra.single (Equiv.swap ab.val.1 ab.val.2) p

noncomputable def clearedRows (n : ℕ) : List (PolynomialSkew n) := by
  classical
  letI := polynomialAction n
  exact (List.range (lengthBound n + 1)).flatMap fun k =>
    (Finset.univ : Finset (Fin k → ↥(rootPairs n))).toList.flatMap fun word =>
      (Finset.univ : Finset (W n)).toList.map fun w =>
        (SkewMonoidAlgebra.single (1 : W n)
          (denominator n ^ (lengthBound n - k)) : PolynomialSkew n) *
          (List.ofFn (fun j : Fin k => scaledDifference n (word j))).prod *
          SkewMonoidAlgebra.single w 1

noncomputable def columns (n : ℕ) (rows : List (PolynomialSkew n)) :
    List (PolynomialSkew n → ℤ) :=
  rows.flatMap fun r =>
    (Finset.univ : Finset (W n)).toList.flatMap fun w =>
      (r.toFinsupp w).support.toList.map fun m =>
        fun v => MvPolynomial.coeff m (v.toFinsupp w)

def echelonRows {M : Type*} [AddCommGroup M] :
    List (M → ℤ) → List M → List M
  | [], _ => []
  | c :: cs, rows =>
    let p := rows.foldl (fun a b =>
      Int.gcdA (c a) (c b) • a + Int.gcdB (c a) (c b) • b) (0 : M)
    let g := c p
    if g = 0 then echelonRows cs rows
    else p :: echelonRows cs (rows.map fun r => r - (c r / g) • p)

noncomputable def basisList (n : ℕ) : List (Skew n) :=
  letI := polynomialAction n
  letI := fractionAction n
  let rows := clearedRows n
  (echelonRows (columns n rows) rows).map fun r =>
    (Finset.univ : Finset (W n)).sum fun w =>
      SkewMonoidAlgebra.single w
        (algebraMap (R n) (F n) (r.toFinsupp w) /
          (algebraMap (R n) (F n) (denominator n)) ^ lengthBound n)

theorem main : ∀ n : ℕ,
    letI := fractionAction n
    let rows := basisList n
    ∃ b : Module.Basis (Fin rows.length) ℤ ↥(heckeRing n),
      ∀ i : Fin rows.length, (↑(b i) : Skew n) = rows.get i := by
  sorry

end OMA.S_mo_452736
