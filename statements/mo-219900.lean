import Mathlib

/-!
# Exotic 2-adic lifts of mod $2$ Steinberg idempotent

Source: https://mathoverflow.net/questions/219900
Credit: @bufoproover

For a natural number `n`, let `Gₙ = GLₙ(ℤ/2ℤ)`, with rows and columns indexed
by `Fin n` in increasing order. Let `Bₙ` be the subgroup of upper triangular
matrices and `Σₙ` the subgroup of permutation matrices. A permutation matrix
acts on column vectors by sending the `j`-th standard basis vector to the
`σ(j)`-th standard basis vector. At rank zero the matrix group is trivial
and the normalizing product is empty.

The conjugate Steinberg idempotent `eₙ'` is the signed sum over `Σₙ` times
the sum over `Bₙ`, in that order, divided by the odd normalizing integer
`qₙ = [Gₙ : Bₙ] = ∏_{i=1}^n (2^i - 1)`. The sign is the ordinary
permutation signature. Let `xₙ` be the unsigned sum over `Σₙ` times the sum
over `Bₙ`, without the normalizing factor. Both elements are defined over
the integers localized at 2 and are viewed here in the group ring over the
2-adic integers.

Since `xₙ` agrees with `eₙ'` modulo 2, iterating `a ↦ -2a³ + 3a²` from
`a₀ = xₙ` gives a coefficientwise 2-adic limit `ẽₙ'`, an idempotent with the
same reduction. The question is whether `eₙ' * ẽₙ' = eₙ'` for every `n`,
using this particular lift.
-/

namespace OMA.S_mo_219900

open scoped BigOperators
open Filter

abbrev G (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) (ZMod 2)

noncomputable def permGL {n : ℕ} (σ : Equiv.Perm (Fin n)) : G n :=
  (Matrix.permMatrixHom (n := Fin n) (R := ZMod 2)).toHomUnits σ

def q (n : ℕ) : ℕ :=
  ∏ i : Fin n, (2 ^ (i.val + 1) - 1)

variable [Fact (Nat.Prime 2)]

abbrev R (n : ℕ) := MonoidAlgebra (PadicInt 2) (G n)

noncomputable def borelSum (n : ℕ) : R n := by
  classical
  letI : Fintype (G n) := Fintype.ofFinite (G n)
  exact ∑ g ∈ Finset.univ.filter
    (fun g : G n => (g.val : Matrix (Fin n) (Fin n) (ZMod 2)).IsUpperTriangular),
    MonoidAlgebra.single g 1

noncomputable def permutationSum (n : ℕ)
    (weight : Equiv.Perm (Fin n) → PadicInt 2) : R n :=
  ∑ σ : Equiv.Perm (Fin n), MonoidAlgebra.single (permGL σ) (weight σ)

noncomputable def steinberg (n : ℕ) : R n :=
  Ring.inverse (↑(q n) : PadicInt 2) •
    (permutationSum n (fun σ => (↑(Equiv.Perm.sign σ) : ℤ)) * borelSum n)

noncomputable def x (n : ℕ) : R n :=
  permutationSum n (fun _ => 1) * borelSum n

noncomputable def lift (n : ℕ) : R n :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun g : G n =>
    limUnder atTop (fun k : ℕ =>
      (Nat.iterate (fun a : R n => -2 * a ^ 3 + 3 * a ^ 2) k (x n)).coeff g)))

theorem main :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∀ n : ℕ, steinberg n * lift n = steinberg n := by
  sorry

end OMA.S_mo_219900
