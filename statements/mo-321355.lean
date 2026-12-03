import Mathlib

/-!
# Darkness in the lamplighter group

Source: https://mathoverflow.net/questions/321355
Credit: @bufoproover

For each positive integer n, start at the origin in the lamplighter group
ℤₙ ≀ ℤ with all lamps off. The step L moves one unit left, R moves one
unit right, and T adds one modulo n to the lamp at the current position
without moving. A lamp is off exactly when its value is zero. Paths are
words in the three step labels, even when distinct words reach the same state.

Let D consist of the words whose final position has its lamp off. For a
word of length m, count the prefixes in D among all m + 1 prefixes, including
the empty prefix and the full word. In particular, time zero counts, and
a toggle counts if it leaves the current lamp off.

Obtain the bivariate generating function fₙ(x,y) whose coefficient of
x^m y^k is the number of length-m words with exactly k prefixes in D,
for all nonnegative integers m and k. The series is formal in x with
polynomial coefficients in y over ℕ. For example, f₂ begins with
y + x(y + 2y²) + x²(5y² + 4y³).

The formula below sums over the nearest-neighbor walks obtained by deleting
the toggles, with no restriction on revisits. For a walk of length r,
multiply one site series for each distinct position visited, including the
origin, and take the coefficient of x^(m-r). At a site visited q + 1 times,
the site series counts t toggles by x^t. The first visit and every nth
toggle give d = 1 + ⌊t/n⌋ dark prefixes. The q later arrivals have a weakly
increasing list of cumulative toggle counts in 0 through t. Of the possible
counts, d are multiples of n and b = t - ⌊t/n⌋ are not. If h of the later
arrivals are dark, the contribution is y^(d+h) times the product of the
multiset counts for choosing h from the d values and q-h from the b values.
-/

namespace OMA.S_mo_321355

open scoped BigOperators

abbrev Move := Option Bool

abbrev State (n : ℕ) := ℤ × (ℤ →₀ ZMod n)

noncomputable def step {n : ℕ} (s : State n) : Move → State n
  | some false => (s.1 - 1, s.2)
  | some true => (s.1 + 1, s.2)
  | none => (s.1, s.2 + Finsupp.single s.1 1)

noncomputable def darkCount (n : ℕ) (w : List Move) : ℕ := by
  classical
  exact List.countP (fun (s : State n) => decide (s.2 s.1 = 0))
    (List.scanl (step (n := n)) (0, 0) w)

def positions {r : ℕ} (dirs : Fin r → Bool) : List ℤ :=
  List.scanl (fun (p : ℤ) (right : Bool) => if right then p + 1 else p - 1)
    0 (List.ofFn dirs)

noncomputable def siteSeries (n q : ℕ) : PowerSeries (Polynomial ℕ) :=
  PowerSeries.mk fun t =>
    let d := 1 + t / n
    let b := t - t / n
    ∑ h ∈ Finset.range (q + 1),
      Polynomial.monomial (d + h)
        (Nat.multichoose d h * Nat.multichoose b (q - h))

noncomputable def darkSeries (n : ℕ) : PowerSeries (Polynomial ℕ) :=
  PowerSeries.mk fun m =>
    ∑ r ∈ Finset.range (m + 1),
      ∑ dirs : (Fin r → Bool),
        let ps := positions dirs
        PowerSeries.coeff (m - r)
          (∏ a ∈ ps.toFinset, siteSeries n (ps.count a - 1))

theorem main :
    ∀ n : ℕ, 0 < n → ∀ m k : ℕ,
      Polynomial.coeff (PowerSeries.coeff m (darkSeries n)) k =
        Nat.card {w : List Move // w.length = m ∧ darkCount n w = k} := by
  sorry

end OMA.S_mo_321355
