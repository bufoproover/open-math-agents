import Mathlib

/-!
# Brunnian words in solvable groups

Source: https://mathoverflow.net/questions/331567
Credit: @bufoproover

For a group `G`, a word in `n` variables is `G`-Brunnian if some assignment
of elements of `G` to its variables gives a value different from the
identity, but every assignment with at least one variable equal to the
identity gives the identity.

Is there a single solvable group `G` with a `G`-Brunnian word of polynomial
length for every positive integer `n`? The variables are indexed by `Fin n`,
so index `i` represents `x_(i+1)` in the source. A word is a list of signed
variable occurrences: `true` denotes the variable and `false` its inverse.
Evaluation multiplies the assigned values or their inverses in list order,
with the empty product equal to the identity. Length counts all occurrences
in the list. The polynomial bound means that one positive natural number
`C` and one natural number `d`, independent of `n`, bound the length by
`C * n^d` for every `n ≥ 1`.

The source also offers a weaker variant in which a word may contain fixed
elements of `G` as letters. The theorem states the affirmative answer to
the original question, without constants.
-/

namespace OMA.S_mo_331567

def IsBrunnian {G : Type*} [Group G] {n : ℕ} (w : List (Fin n × Bool)) : Prop :=
  let eval (a : Fin n → G) :=
    (w.map (fun s => if s.2 then a s.1 else (a s.1)⁻¹)).prod
  (∃ a : Fin n → G, eval a ≠ 1) ∧
    (∀ a : Fin n → G, (∃ i : Fin n, a i = 1) → eval a = 1)

theorem main :
    ∃ (G : Type) (grp : Group G), @IsSolvable G grp ∧
      ∃ C d : ℕ, 0 < C ∧
        ∀ n : ℕ, 0 < n →
          ∃ w : List (Fin n × Bool), w.length ≤ C * n ^ d ∧
            @IsBrunnian G grp n w := by
  sorry

end OMA.S_mo_331567
