import Mathlib

/-!
# By replacing the Laver tables with nearly distributive fake Laver tables, can one produce algebras where the period of 1 grows fast?

Source: https://mathoverflow.net/questions/221409
Credit: @bufoproover

A Laver-table-like sequence consists of binary operations `*_n` on
`{1, ..., 2^n}` for every natural number `n`, including zero, with the
following properties:

1. `2^n *_n x = x` for every `x`.
2. `x *_n 1 = x + 1` whenever `1 ≤ x < 2^n`.
3. `x *_n 2^n = 2^n` for every `x`.
4. The map from level `n + 1` to level `n` that fixes `x` for
   `1 ≤ x ≤ 2^n` and sends `x` to `x - 2^n` for `x > 2^n`
   preserves the binary operation.
5. For every row `x` there is a natural number `m ≤ n` such that the
   first `2^m` entries of the row are strictly increasing and
   `x *_n y = x *_n (y + 2^m)` whenever `1 ≤ y < y + 2^m ≤ 2^n`.
   The exponent `m`, denoted `o(*_n, x)`, is uniquely determined by
   these conditions.

For every real `δ < 1` and every positive integer row index `v`, does there
exist a Laver-table-like sequence whose left self-distributivity density is
at least `δ` at every level, together with a primitive recursive function
`f : ℕ → ℕ` such that for every `n ∈ ℕ`, row `v` exists at level `f(n)` and
`o(*_{f(n)}, v) ≥ n`? The density at level `k` is the fraction of all ordered
triples `(x, y, z)` at that level for which
`x *_k (y *_k z) = (x *_k y) *_k (x *_k z)`.

The statement asserts the affirmative. A source label `x` is represented by
the value `x - 1` in `Fin (2^n)`, so the level map is reduction modulo `2^n`
on the shifted indices. The bound on `v` at level `f(n)` is inclusive.
-/

namespace OMA.S_mo_221409

abbrev Index (n : ℕ) := Fin (2 ^ n)

abbrev Table (n : ℕ) := Index n → Index n → Index n

def lastIndex (n : ℕ) : Index n :=
  ⟨2 ^ n - 1, by
    have h := Nat.two_pow_pos n
    omega⟩

def projectIndex (n : ℕ) (x : Index (n + 1)) : Index n :=
  ⟨x.val % (2 ^ n), Nat.mod_lt _ (Nat.two_pow_pos n)⟩

def IsRowPeriodExponent {n : ℕ} (op : Table n) (x : Index n) (m : ℕ) : Prop :=
  m ≤ n ∧
    StrictMonoOn (op x) {y : Index n | y.val < 2 ^ m} ∧
    ∀ y z : Index n, z.val = y.val + 2 ^ m → op x y = op x z

def IsLaverLike (op : (n : ℕ) → Table n) : Prop :=
  (∀ (n : ℕ) (x : Index n), op n (lastIndex n) x = x) ∧
  (∀ (n : ℕ) (x : Index n), x.val + 1 < 2 ^ n →
    (op n x ⟨0, Nat.two_pow_pos n⟩).val = x.val + 1) ∧
  (∀ (n : ℕ) (x : Index n), op n x (lastIndex n) = lastIndex n) ∧
  (∀ (n : ℕ) (x y : Index (n + 1)),
    projectIndex n (op (n + 1) x y) =
      op n (projectIndex n x) (projectIndex n y)) ∧
  (∀ (n : ℕ) (x : Index n), ∃ m, IsRowPeriodExponent (op n) x m)

noncomputable def rowPeriodExponent (op : (n : ℕ) → Table n)
    (h : IsLaverLike op) (n : ℕ) (x : Index n) : ℕ :=
  Classical.choose (h.2.2.2.2 n x)

noncomputable def distributivityDensity {n : ℕ} (op : Table n) : ℝ :=
  ((Finset.univ.filter (fun t : Index n × Index n × Index n =>
    op t.1 (op t.2.1 t.2.2) = op (op t.1 t.2.1) (op t.1 t.2.2))).card : ℝ) /
    (Fintype.card (Index n × Index n × Index n) : ℝ)

theorem main :
    ∀ (δ : ℝ), δ < 1 → ∀ (v : ℕ) (hv : 0 < v),
      ∃ (op : (k : ℕ) → Table k) (h : IsLaverLike op),
        (∀ k : ℕ, δ ≤ distributivityDensity (op k)) ∧
        ∃ f : ℕ → ℕ, Nat.Primrec f ∧
          ∀ n : ℕ, ∃ hr : v ≤ 2 ^ (f n),
            n ≤ rowPeriodExponent op h (f n) ⟨v - 1, by omega⟩ := by
  sorry

end OMA.S_mo_221409
