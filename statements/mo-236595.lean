import Mathlib

/-!
# On the weakly sequential completeness of the dual of the James space $J$

Source: https://mathoverflow.net/questions/236595
Credit: @bufoproover

For `1 ≤ p ≤ ∞`, a sequence in a Banach space `X` is weakly `p`-convergent
to `x` if its termwise differences from `x` are weakly `p`-summable. It is
weakly `p`-Cauchy if, for every pair of strictly increasing sequences `k`
and `j` of positive integers, the sequence `n ↦ x (k n) - x (j n)` is weakly
`p`-summable. There is no condition relating `k` to `j`. The space is weakly
sequentially complete of order `p` if every weakly `p`-Cauchy sequence is
weakly `p`-convergent to an element of the space. Order `∞` corresponds to
classical weak sequential completeness, which fails for `J` and its
iterated duals.

The question asks whether the continuous dual `J*` is weakly sequentially
complete of order `2`. The affirmative statement below uses `PNat` for
positive-integer sequence indices. Weak `2`-summability means that applying
any continuous real linear functional gives a scalar sequence in `ℓ²`.
For sequences in `J*`, these test functionals range over the full bidual
`J**`, and the required limit belongs to `J*`.

Use the classical real James space. For each `m ≥ 0` and each strictly
increasing tuple `p₀, ..., p₂ₘ` of positive integers, associate to a real
null sequence `a` the Euclidean block with entries
`a(p₂ᵢ) - a(p₂ᵢ₊₁)` for `0 ≤ i < m`, followed by `a(p₂ₘ)`. The case
`m = 0` gives the one-entry block `a(p₀)`. The James norm is the supremum
of the Euclidean norms of these blocks, and `J` consists of the null
sequences for which that supremum is finite. The code realizes `J` as
the subspace of the bounded block families arising from such sequences,
with the inherited supremum norm.
-/

namespace OMA.S_mo_236595

open Filter
open scoped ENNReal Topology

abbrev JamesBlock :=
  Σ m : ℕ, {p : Fin (2 * m + 1) → PNat // StrictMono p}

noncomputable def jamesEntry (a : PNat → ℝ) (s : JamesBlock)
    (i : Fin (s.1 + 1)) : ℝ :=
  if h : i.val < s.1 then
    a (s.2.val ⟨2 * i.val, by omega⟩) -
      a (s.2.val ⟨2 * i.val + 1, by omega⟩)
  else
    a (s.2.val ⟨2 * s.1, by omega⟩)

abbrev JamesAmbient : Type :=
  ↥(lp (fun s : JamesBlock => EuclideanSpace ℝ (Fin (s.1 + 1))) ⊤)

noncomputable def jamesSubmodule : Submodule ℝ JamesAmbient where
  carrier := {x | ∃ a : PNat → ℝ, Tendsto a atTop (𝓝 0) ∧
    ∀ s i, x s i = jamesEntry a s i}
  zero_mem' := by
    refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
    intro s i
    change (0 : ℝ) = jamesEntry (fun _ => 0) s i
    by_cases h : i.val < s.1 <;> simp [jamesEntry, h]
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨fun n => a n + b n, ?_, ?_⟩
    · simpa only [add_zero] using ha.add hb
    · intro s i
      change x s i + y s i = jamesEntry (fun n => a n + b n) s i
      rw [hx s i, hy s i]
      by_cases h : i.val < s.1
      · simp only [jamesEntry, dif_pos h]
        ring
      · simp [jamesEntry, h]
  smul_mem' := by
    rintro c x ⟨a, ha, hx⟩
    refine ⟨fun n => c * a n, ?_, ?_⟩
    · have hc : Tendsto (fun _ : PNat => c) atTop (𝓝 c) := tendsto_const_nhds
      simpa only [mul_zero] using hc.mul ha
    · intro s i
      change c * x s i = jamesEntry (fun n => c * a n) s i
      rw [hx s i]
      by_cases h : i.val < s.1 <;> simp [jamesEntry, h, mul_sub]

abbrev James : Type := ↥jamesSubmodule

abbrev JamesDual := StrongDual ℝ James

def WeaklyTwoSummable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : PNat → X) : Prop :=
  ∀ φ : StrongDual ℝ X, Memℓp (fun n => φ (x n)) (2 : ℝ≥0∞)

theorem main :
    ∀ x : PNat → JamesDual,
      (∀ k j : PNat → PNat, StrictMono k → StrictMono j →
        WeaklyTwoSummable (fun n => x (k n) - x (j n))) →
      ∃ y : JamesDual, WeaklyTwoSummable (fun n => x n - y) := by
  sorry

end OMA.S_mo_236595
