import Mathlib

/-!
# Partitioning a set of consecutive nonnegative integers into distinct pairs

Source: https://mathoverflow.net/questions/390297
Credit: @bufoproover

Let `k` be an even natural number, and choose `m = k / 2` distinct differences
from `1, 2, …, k`. Can `2, 3, …, k + 1` always be partitioned into `m` pairs
so that each requested difference is realized by its own pair, modulo `k + 1`?
The conjectured answer is yes. The case `k = 0` is the empty partition.

Modulo `k + 1`, the vertices are exactly the residues other than `1`, with
`k + 1` represented by `0`. The requested differences form a finite set `D`
of nonzero residues. Each pair may be oriented independently: the endpoint
indexed by `false` minus the endpoint indexed by `true` must equal its
requested residue. If both `d` and `-d` are requested, they need separate
pairs. The endpoint equivalence ensures that every vertex occurs exactly once.

The source also asks for an easy algorithm to find the partition, without
specifying a complexity bound or another formal criterion for ease.
-/

namespace OMA.S_mo_390297

theorem main :
    ∀ (k : ℕ), Even k →
      ∀ (D : Finset (ZMod (k + 1))), 0 ∉ D → D.card = k / 2 →
        ∃ e : ({d : ZMod (k + 1) // d ∈ D} × Bool) ≃
            {x : ZMod (k + 1) // x ≠ 1},
          ∀ d : {d : ZMod (k + 1) // d ∈ D},
            (e (d, false)).val - (e (d, true)).val = d.val := by
  sorry

end OMA.S_mo_390297
