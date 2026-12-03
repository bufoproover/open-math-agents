import Mathlib

/-!
# Analytic continuation of α(s) = ∑_{n=a+1}^∞ 1/(n² − a²)^s. Possibly related to Riemann zeta?

Source: https://mathoverflow.net/questions/282319
Credit: @bufoproover

For each positive integer a, find the analytic continuation of
α(s) = ∑_{n=a+1}^∞ 1/(n² − a²)^s, with a numerically usable expression in
terms of the Riemann zeta function or a related zeta function. The question
concerns real s < 1, especially s = 1/2 − m for nonnegative integers m,
including m = 0.

The defining series is indexed by n = a + 1 + k with k = 0, 1, 2, …,
and uses principal complex powers of positive real bases. A continuation
is a meromorphic function on ℂ agreeing with the convergent defining
series on Re(s) > 1/2. Away from the poles it is given by the convergent
sum over j = 0, 1, 2, … of

  (s)_j a^(2j) / j! · (ζ(2s + 2j) − ∑_{n=1}^a 1/n^(2s + 2j)),

where (s)_j is the rising factorial, with (s)_0 = 1, and ζ is the Riemann
zeta function. The finite sum includes both endpoints. At each requested
point s = 1/2 − m the continuation has a simple pole, so no finite value
is prescribed there.
-/

namespace OMA.S_mo_282319

noncomputable def pole (m : ℕ) : ℂ := 1 / 2 - (m : ℂ)

theorem main :
    ∀ a : ℕ, 0 < a →
      ∃ F : ℂ → ℂ,
        Meromorphic F ∧
        (∀ s : ℂ, (1 : ℝ) / 2 < s.re →
          HasSum
            (fun k : ℕ =>
              1 / Complex.cpow
                ((((a + 1 + k : ℕ) : ℂ) ^ (2 : ℕ)) - (a : ℂ) ^ (2 : ℕ)) s)
            (F s)) ∧
        (∀ s : ℂ, s ∉ Set.range pole →
          HasSum
            (fun j : ℕ =>
              let w : ℂ := 2 * s + 2 * (j : ℂ)
              (ascPochhammer ℂ j).eval s * (a : ℂ) ^ (2 * j : ℕ) /
                (Nat.factorial j : ℂ) *
                (riemannZeta w -
                  (Finset.range a).sum
                    (fun k => 1 / Complex.cpow ((k + 1 : ℕ) : ℂ) w)))
            (F s)) ∧
        (∀ m : ℕ, meromorphicOrderAt F (pole m) = ((-1 : ℤ) : WithTop ℤ)) := by
  sorry

end OMA.S_mo_282319
