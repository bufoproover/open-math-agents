import OMAStatements.S_mo_108295

/-!
# System of Equations Upper Bound

Source: https://mathoverflow.net/questions/108295
Credit: @tbarton16

Let n be a positive integer. Let d₁ ≥ ⋯ ≥ dₙ be positive integers with
2 ≤ dᵢ ≤ n − 1, and let r₁, …, rₙ be positive real numbers. For each
i from 1 through n, require dᵢ to equal the sum of rᵢrⱼ / (1 + rᵢrⱼ)
over all j from 1 through n, including j = i. The degrees are cast to
real numbers in these equations.

Require the total degree to be even. For each integer k with 1 ≤ k ≤ n,
require the sum of the first k degrees to be strictly less than k(k − 1)
plus the sum of min(dᵢ, k) over i from k + 1 through n. This last sum is
zero when k = n. A Lean index i : Fin n represents position i.val + 1
in the source, so the two sums use i.val < k and k ≤ i.val, respectively.

Does there exist a single real constant c, independent of n, the degrees,
and the positive real solution, such that every coordinate of every such
solution is at most n^c? The theorem states the affirmative, with no
additional degree conditions.
-/

namespace Src.S_mo_108295

open scoped BigOperators

def Claim : Prop :=
    ∃ c : ℝ, ∀ (n : ℕ), 0 < n →
      ∀ (d : Fin n → ℕ) (r : Fin n → ℝ),
        Antitone d →
        (∀ i, 2 ≤ d i ∧ d i ≤ n - 1) →
        (∀ i, 0 < r i) →
        (∀ i, (d i : ℝ) =
          ∑ j : Fin n, (r i * r j) / (1 + r i * r j)) →
        Even (∑ i : Fin n, d i) →
        (∀ k : ℕ, 1 ≤ k → k ≤ n →
          (∑ i ∈ (Finset.univ.filter (fun i : Fin n => i.val < k)), d i) <
            k * (k - 1) +
              (∑ i ∈ (Finset.univ.filter (fun i : Fin n => k ≤ i.val)), min (d i) k)) →
        ∀ i, r i ≤ Real.rpow (n : ℝ) c 

end Src.S_mo_108295


open scoped BigOperators

namespace Src.S_mo_108295

/-- One-dimensional derivative of the convex potential. -/
lemma hasDerivAt_potential {n : ℕ} (d : Fin n → ℝ) (β : Fin n → ℝ) (i : Fin n) :
    HasDerivAt
      (fun t : ℝ =>
        (1 / 2 : ℝ) * (∑ a, ∑ b, Real.log (1 + Real.exp (Function.update β i t a + Function.update β i t b))) -
          ∑ a, d a * Function.update β i t a)
      ((∑ j, Real.exp (β i + β j) / (1 + Real.exp (β i + β j))) - d i) (β i) := by
  let f : Fin n → Fin n → ℝ := fun a b =>
    Real.exp (β a + β b) / (1 + Real.exp (β a + β b))
  let δ : Fin n → ℝ := fun a => if a = i then 1 else 0
  have hup : ∀ a : Fin n, HasDerivAt (fun t : ℝ => Function.update β i t a) (δ a) (β i) := by
    intro a
    by_cases ha : a = i
    · subst ha
      have hfun : (fun t : ℝ => Function.update β a t a) = id := by
        funext t
        exact Function.update_self a t β
      rw [hfun]
      simpa [δ] using hasDerivAt_id (β a)
    · have hfun : (fun t : ℝ => Function.update β i t a) = fun _ : ℝ => β a := by
        funext t
        exact Function.update_of_ne ha t β
      rw [hfun]
      simpa [δ, ha] using hasDerivAt_const (β i) (β a)
  have hterm : ∀ a b : Fin n, HasDerivAt
      (fun t : ℝ => Real.log (1 + Real.exp (Function.update β i t a + Function.update β i t b)))
      (f a b * (δ a + δ b)) (β i) := by
    intro a b
    have hadd := (hup a).add (hup b)
    have hexp := hadd.exp
    have hone := hexp.const_add 1
    have hval : ((fun t : ℝ => Function.update β i t a) + fun t : ℝ => Function.update β i t b) (β i) = β a + β b := by
      simp [Function.update_eq_self]
    have hpos : 0 < (1 : ℝ) + Real.exp (((fun t : ℝ => Function.update β i t a) + fun t : ℝ => Function.update β i t b) (β i)) := by
      rw [hval]
      positivity
    have hlog := hone.log (ne_of_gt hpos)
    apply hlog.congr_deriv
    rw [hval]
    dsimp [f]
    rw [div_eq_mul_inv]
    ring
  have hF : HasDerivAt
      (fun t : ℝ => (1 / 2 : ℝ) * ∑ a, ∑ b,
        Real.log (1 + Real.exp (Function.update β i t a + Function.update β i t b)))
      ((1 / 2 : ℝ) * ∑ a, ∑ b, f a b * (δ a + δ b)) (β i) := by
    have h := HasDerivAt.sum (u := Finset.univ)
      (A := fun a => ∑ b, fun t : ℝ => Real.log (1 + Real.exp (Function.update β i t a + Function.update β i t b)))
      (A' := fun a => ∑ b, f a b * (δ a + δ b))
      (fun a _ => HasDerivAt.sum (u := Finset.univ)
        (A := fun b (t : ℝ) => Real.log (1 + Real.exp (Function.update β i t a + Function.update β i t b)))
        (A' := fun b => f a b * (δ a + δ b))
        (fun b _ => hterm a b))
    have hfun : (∑ a, ∑ b, fun t : ℝ => Real.log (1 + Real.exp (Function.update β i t a + Function.update β i t b))) =
        fun t : ℝ => ∑ a, ∑ b, Real.log (1 + Real.exp (Function.update β i t a + Function.update β i t b)) := by
      funext t
      simp
    rw [hfun] at h
    have h2 := h.const_mul (1 / 2 : ℝ)
    exact h2
  have hlin : HasDerivAt
      (fun t : ℝ => ∑ a, d a * Function.update β i t a)
      (∑ a, d a * δ a) (β i) := by
    have h := HasDerivAt.sum (u := Finset.univ)
      (A := fun a => fun t : ℝ => d a * Function.update β i t a)
      (A' := fun a => d a * δ a)
      (fun a _ => (hup a).const_mul (d a))
    have hfun : (∑ a, fun t : ℝ => d a * Function.update β i t a) =
        fun t : ℝ => ∑ a, d a * Function.update β i t a := by
      funext t
      simp
    rw [hfun] at h
    exact h
  have hΦ := hF.sub hlin
  -- Split the double sum into its two parts.
  have hsplit : (∑ a, ∑ b, f a b * (δ a + δ b)) =
      (∑ a, ∑ b, f a b * δ a) + ∑ a, ∑ b, f a b * δ b := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hA : (∑ a, ∑ b, f a b * δ a) = ∑ b, f i b := by
    have houter : (∑ a, ∑ b, f a b * δ a) = ∑ b, f i b * δ i := by
      apply Finset.sum_eq_single i
      · intro a _ ha
        apply Finset.sum_eq_zero
        intro b _
        simp [δ, ha]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [houter]
    simp [δ]
  have hB : (∑ a, ∑ b, f a b * δ b) = ∑ a, f i a := by
    apply Finset.sum_congr rfl
    intro a _
    have hinner : (∑ b, f a b * δ b) = f a i * δ i := by
      apply Finset.sum_eq_single i
      · intro b _ hb
        simp [δ, hb]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hinner]
    simp [δ, f, add_comm]
  have hdl : (∑ a, d a * δ a) = d i := by
    have houter : (∑ a, d a * δ a) = d i * δ i := by
      apply Finset.sum_eq_single i
      · intro a _ ha
        simp [δ, ha]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [houter]
    simp [δ]
  apply hΦ.congr_deriv
  rw [hsplit, hA, hB, hdl]
  dsimp [f]
  ring

/-- Fractional-graph interior condition implies a positive solution of the nonlinear system. -/
lemma exists_r_of_fractional {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ)
    (X : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, X i j = X j i)
    (h01 : ∀ i j, 0 ≤ X i j ∧ X i j ≤ 1)
    (hdiag : ∀ i, 0 < X i i ∧ X i i < 1)
    (hrow : ∀ i, (d i : ℝ) = ∑ j, X i j) :
    ∃ r : Fin n → ℝ, (∀ i, 0 < r i) ∧
      ∀ i, (d i : ℝ) = ∑ j, (r i * r j) / (1 + r i * r j) := by
  -- Diagonal margin.
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _hi0, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin n => min (X i i) (1 - X i i)) hne
  set ε := min (X i0 i0) (1 - X i0 i0) with hεdef
  have hεpos : 0 < ε := by
    rw [hεdef]
    exact lt_min (hdiag i0).1 (sub_pos.mpr (hdiag i0).2)
  have hεle : ∀ i, ε ≤ X i i ∧ ε ≤ 1 - X i i := by
    intro i
    have := hmin i (Finset.mem_univ i)
    exact ⟨le_trans this (min_le_left _ _), le_trans this (min_le_right _ _)⟩
  -- Key pointwise inequalities.
  have hlog : ∀ t : ℝ, max 0 t < Real.log (1 + Real.exp t) := by
    intro t
    by_cases ht : 0 ≤ t
    · rw [max_eq_right ht]
      have h1 : Real.exp t < 1 + Real.exp t := by linarith [Real.exp_pos t]
      have := Real.log_lt_log (Real.exp_pos t) h1
      simpa using this
    · have ht' : t < 0 := lt_of_not_ge ht
      rw [max_eq_left (le_of_lt ht')]
      exact Real.log_pos (by linarith [Real.exp_pos t])
  have hX : ∀ {x t : ℝ}, 0 ≤ x → x ≤ 1 → x * t ≤ max 0 t := by
    intro x t hx0 hx1
    by_cases ht : 0 ≤ t
    · rw [max_eq_right ht]
      exact mul_le_of_le_one_left ht hx1
    · have ht' : t < 0 := lt_of_not_ge ht
      rw [max_eq_left (le_of_lt ht')]
      exact mul_nonpos_of_nonneg_of_nonpos hx0 (le_of_lt ht')
  have hdl : ∀ {ℓ β : ℝ}, ε ≤ ℓ → ε ≤ 1 - ℓ →
      ℓ * β + ε * |β| ≤ max 0 β := by
    intro ℓ β hℓ hℓ1
    by_cases hβ : 0 ≤ β
    · rw [max_eq_right hβ, abs_of_nonneg hβ]
      have : (ℓ + ε) * β ≤ 1 * β := mul_le_mul_of_nonneg_right (by linarith) hβ
      linarith
    · have hβ' : β < 0 := lt_of_not_ge hβ
      rw [max_eq_left (le_of_lt hβ'), abs_of_neg hβ']
      have : 0 ≤ (ℓ - ε) * (-β) := mul_nonneg (by linarith) (by linarith)
      nlinarith
  -- The convex potential.
  set F : (Fin n → ℝ) → ℝ := fun β =>
    (1 / 2 : ℝ) * ∑ i, ∑ j, Real.log (1 + Real.exp (β i + β j)) with hF
  -- Fundamental lower bound: F(β) > d·β + ε Σ |β_i|.
  have hbound : ∀ β : Fin n → ℝ,
      (∑ i, (d i : ℝ) * β i) + ε * ∑ i, |β i| < F β := by
    intro β
    have hsymsum : (∑ i, (d i : ℝ) * β i) =
        (1 / 2 : ℝ) * ∑ i, ∑ j, X i j * (β i + β j) := by
      have h1 : (∑ i, (d i : ℝ) * β i) = ∑ i, ∑ j, X i j * β i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hrow i, Finset.sum_mul]
      have hswap : (∑ i, ∑ j, X i j * β i) = ∑ i, ∑ j, X j i * β j := by
        rw [Finset.sum_comm]
      have hXsym : (∑ i, ∑ j, X j i * β j) = ∑ i, ∑ j, X i j * β j := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hsymm j i]
      have heq : (∑ i, ∑ j, X i j * β i) = ∑ i, ∑ j, X i j * β j := by
        calc
          (∑ i, ∑ j, X i j * β i) = ∑ i, ∑ j, X j i * β j := hswap
          _ = ∑ i, ∑ j, X i j * β j := hXsym
      have hadd : (∑ i, ∑ j, X i j * β i) + (∑ i, ∑ j, X i j * β j) =
          ∑ i, ∑ j, X i j * (β i + β j) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [h1]
      linarith [hadd, heq]
    have hterm : ∀ i j : Fin n,
        X i j * (β i + β j) + (if i = j then 2 * ε * |β i| else 0) <
          Real.log (1 + Real.exp (β i + β j)) := by
      intro i j
      by_cases hij : i = j
      · subst j
        have hlog' := hlog (β i + β i)
        have hd := hdl (hεle i).1 (hεle i).2 (β := β i)
        have hmax : (2 : ℝ) * max 0 (β i) = max 0 (β i + β i) := by
          by_cases hβ : 0 ≤ β i
          · rw [max_eq_right hβ, max_eq_right (by linarith : (0:ℝ) ≤ β i + β i)]
            ring
          · have hβ' : β i < 0 := lt_of_not_ge hβ
            rw [max_eq_left (le_of_lt hβ'), max_eq_left (by linarith : β i + β i ≤ 0)]
            ring
        have hle : X i i * (β i + β i) + 2 * ε * |β i| ≤ max 0 (β i + β i) := by
          have := mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)
          calc
            X i i * (β i + β i) + 2 * ε * |β i| = 2 * (X i i * β i + ε * |β i|) := by ring
            _ ≤ 2 * max 0 (β i) := this
            _ = max 0 (β i + β i) := hmax
        simp only [if_true]
        exact lt_of_le_of_lt hle hlog'
      · have hne' : i ≠ j := hij
        simp only [if_false, hne']
        have := hlog (β i + β j)
        have hx := hX (h01 i j).1 (h01 i j).2 (t := β i + β j)
        linarith
    have hsum := Finset.sum_lt_sum_of_nonempty hne (fun i _ =>
      Finset.sum_lt_sum_of_nonempty hne (fun j _ => hterm i j))
    -- Split the left-hand double sum.
    have hsplit : (∑ i, ∑ j, (X i j * (β i + β j) + (if i = j then 2 * ε * |β i| else 0))) =
        (∑ i, ∑ j, X i j * (β i + β j)) + 2 * ε * ∑ i, |β i| := by
      have h1 : ∀ i : Fin n, (∑ j, (X i j * (β i + β j) + (if i = j then 2 * ε * |β i| else 0))) =
          (∑ j, X i j * (β i + β j)) + 2 * ε * |β i| := by
        intro i
        rw [Finset.sum_add_distrib]
        congr 1
        simp [Finset.sum_ite_eq]
      calc
        (∑ i, ∑ j, (X i j * (β i + β j) + (if i = j then 2 * ε * |β i| else 0))) =
            ∑ i, ((∑ j, X i j * (β i + β j)) + 2 * ε * |β i|) := by
              apply Finset.sum_congr rfl
              intro i _
              exact h1 i
        _ = (∑ i, ∑ j, X i j * (β i + β j)) + ∑ i, 2 * ε * |β i| := Finset.sum_add_distrib
        _ = (∑ i, ∑ j, X i j * (β i + β j)) + 2 * ε * ∑ i, |β i| := by
              rw [Finset.mul_sum]
    -- Combine.
    dsimp [F]
    have h2 := hsum
    rw [hsplit] at h2
    have h3 : (∑ i, (d i : ℝ) * β i) + ε * ∑ i, |β i| =
        (1 / 2 : ℝ) * ((∑ i, ∑ j, X i j * (β i + β j)) + 2 * ε * ∑ i, |β i|) := by
      rw [hsymsum]
      ring
    rw [h3]
    exact mul_lt_mul_of_pos_left h2 (by norm_num)

  -- The coercive potential.
  set Φ : (Fin n → ℝ) → ℝ := fun β => F β - ∑ i, (d i : ℝ) * β i with hΦ
  have hcontF : Continuous F := by
    dsimp [F]
    apply Continuous.mul continuous_const
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    apply Continuous.log
    · exact continuous_const.add
        (Real.continuous_exp.comp ((continuous_apply i).add (continuous_apply j)))
    · intro β
      have := Real.exp_pos (β i + β j)
      linarith
  have hcontΦ : Continuous Φ := by
    dsimp [Φ]
    exact hcontF.sub (continuous_finsetSum _ (fun i _ =>
      continuous_const.mul (continuous_apply i)))
  have hΦ0 : 0 < Φ 0 := by
    have h := hbound 0
    dsimp [Φ]
    simpa using h
  set M := Φ 0 / ε with hM
  have hMpos : 0 < M := div_pos hΦ0 hεpos
  set K : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n => Set.Icc (-M) M) with hK
  have hKc : IsCompact K := by
    rw [hK]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have h0K : (0 : Fin n → ℝ) ∈ K := by
    rw [hK]
    simp only [Set.mem_univ_pi]
    intro i
    exact ⟨neg_nonpos.mpr (le_of_lt hMpos), le_of_lt hMpos⟩
  -- Sublevel sets are contained in the compact cube K.
  have hsub : ∀ γ : Fin n → ℝ, Φ γ ≤ Φ 0 → γ ∈ K := by
    intro γ hγ
    rw [hK]
    simp only [Set.mem_univ_pi]
    intro i
    have h1 : ε * ∑ j, |γ j| < Φ γ := by
      have := hbound γ
      dsimp [Φ]
      linarith
    have h2 : ε * ∑ j, |γ j| < Φ 0 := lt_of_lt_of_le h1 hγ
    have h3 : ∑ j, |γ j| < M := by
      rw [hM]
      exact (lt_div_iff₀' hεpos).mpr h2
    have h4 : |γ i| ≤ ∑ j, |γ j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (γ j)) (Finset.mem_univ i)
    have h5 : |γ i| < M := lt_of_le_of_lt h4 h3
    exact ⟨le_of_lt (abs_lt.mp h5).1, le_of_lt (abs_lt.mp h5).2⟩
  obtain ⟨β, hβK, hminK⟩ := hKc.exists_isMinOn ⟨0, h0K⟩ hcontΦ.continuousOn
  have hglobal : ∀ γ : Fin n → ℝ, Φ β ≤ Φ γ := by
    intro γ
    by_cases hγ : Φ γ ≤ Φ 0
    · exact hminK (hsub γ hγ)
    · have h0 : Φ β ≤ Φ 0 := hminK h0K
      linarith [not_le.mp hγ]
  -- Derivative of the one-dimensional restrictions.
  have hder : ∀ i : Fin n, HasDerivAt
      (fun t : ℝ => Φ (Function.update β i t))
      ((∑ j, Real.exp (β i + β j) / (1 + Real.exp (β i + β j))) - (d i : ℝ)) (β i) := by
    intro i
    have h := hasDerivAt_potential (fun j => (d j : ℝ)) β i
    dsimp [Φ, F]
    exact h
  have hrow' : ∀ i : Fin n, (d i : ℝ) =
      ∑ j, Real.exp (β i + β j) / (1 + Real.exp (β i + β j)) := by
    intro i
    have hloc : IsLocalMin (fun t : ℝ => Φ (Function.update β i t)) (β i) := by
      apply Filter.Eventually.of_forall
      intro t
      have := hglobal (Function.update β i t)
      simpa [Function.update_eq_self] using this
    have hz := hloc.hasDerivAt_eq_zero (hder i)
    linarith
  refine ⟨fun i => Real.exp (β i), fun i => Real.exp_pos _, ?_⟩
  intro i
  rw [hrow' i]
  apply Finset.sum_congr rfl
  intro j _
  have hprod : Real.exp (β i) * Real.exp (β j) = Real.exp (β i + β j) := by
    rw [← Real.exp_add]
  rw [hprod]

/-- Cardinality of the set of indices below `k`. -/
lemma card_filter_val_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  have h : (Finset.univ.filter (fun i : Fin n => i.val < k)) =
      (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, by ext; rfl⟩
    · rintro ⟨j, _hj, rfl⟩
      exact j.2
  rw [h]
  simp

/-- If the top `k ≥ 2` vertices contain a nonedge, the Erdős–Gallai inequality is strict. -/
lemma eg_strict_of_nonedge {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hsymm : ∀ i j, adj i j → adj j i)
    (hirr : ∀ i, ¬ adj i i)
    (d : Fin n → ℕ)
    (hd : ∀ i, d i = ∑ j, if adj i j then 1 else 0)
    (u v : Fin n) (hu : u.val < k) (hv : v.val < k) (huv : u ≠ v) (hnadj : ¬ adj u v) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), d i) <
      k * (k - 1) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), min (d i) k := by
  classical
  set A := Finset.univ.filter (fun i : Fin n => i.val < k) with hAdef
  set B := Finset.univ.filter (fun i : Fin n => k ≤ i.val) with hBdef
  have hA : A.card = k := card_filter_val_lt hkn
  have huA : u ∈ A := by simp [hAdef, hu]
  have hvA : v ∈ A := by simp [hAdef, hv]
  -- Split each degree sum into top and bottom parts.
  have hsplit : ∀ i : Fin n, d i =
      (∑ j ∈ A, if adj i j then 1 else 0) + (∑ j ∈ B, if adj i j then 1 else 0) := by
    intro i
    rw [hd i]
    have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.val < k)
      (fun j => if adj i j then 1 else 0)
    rw [← this]
    congr 1
    apply Finset.sum_congr
    · ext j
      simp [hBdef, not_lt]
    · intro j hj
      rfl
  -- Within-top sums are bounded by `k - 1`, and by `k - 2` at `u` and `v`.
  have hwithin1 : ∀ i ∈ A, (∑ j ∈ A, if adj i j then 1 else 0) ≤ k - 1 := by
    intro i hi
    have hsum : (∑ j ∈ A, if adj i j then 1 else 0) =
        ∑ j ∈ A.erase i, if adj i j then 1 else 0 := by
      symm
      exact Finset.sum_erase _ (by simp [hirr i])
    rw [hsum]
    calc
      (∑ j ∈ A.erase i, if adj i j then 1 else 0) ≤ ∑ j ∈ A.erase i, 1 := by
        apply Finset.sum_le_sum
        intro j hj
        by_cases h : adj i j <;> simp [h]
      _ = (A.erase i).card := by simp
      _ = k - 1 := by rw [Finset.card_erase_of_mem hi, hA]
  have hwithin2 : ∀ i ∈ ({u, v} : Finset (Fin n)),
      (∑ j ∈ A, if adj i j then 1 else 0) ≤ k - 2 := by
    have aux : ∀ i o : Fin n, i ∈ A → o ∈ A → i ≠ o → ¬ adj i o →
        (∑ j ∈ A, if adj i j then 1 else 0) ≤ k - 2 := by
      intro i o hi ho hio hn
      have ho' : o ∈ A.erase i := Finset.mem_erase.mpr ⟨Ne.symm hio, ho⟩
      have hsum1 : (∑ j ∈ A, if adj i j then 1 else 0) =
          ∑ j ∈ A.erase i, if adj i j then 1 else 0 := by
        symm
        exact Finset.sum_erase _ (by simp [hirr i])
      have hsum2 : (∑ j ∈ A.erase i, if adj i j then 1 else 0) =
          ∑ j ∈ (A.erase i).erase o, if adj i j then 1 else 0 := by
        symm
        exact Finset.sum_erase _ (by simp [hn])
      rw [hsum1, hsum2]
      calc
        (∑ j ∈ (A.erase i).erase o, if adj i j then 1 else 0) ≤
            ∑ j ∈ (A.erase i).erase o, 1 := by
          apply Finset.sum_le_sum
          intro j hj
          by_cases h : adj i j <;> simp [h]
        _ = ((A.erase i).erase o).card := by simp
        _ = k - 2 := by
          rw [Finset.card_erase_of_mem ho', Finset.card_erase_of_mem hi, hA]
          omega
    intro i hi
    rcases Finset.mem_insert.mp hi with hi1 | hi2
    · simpa [hi1] using aux u v huA hvA huv hnadj
    · have hiv : i = v := Finset.mem_singleton.mp hi2
      simpa [hiv] using aux v u hvA huA (Ne.symm huv) (fun h => hnadj (hsymm v u h))
  -- Hence the total within-top sum is at most `k(k-1) - 2`.
  have hW : (∑ i ∈ A, ∑ j ∈ A, if adj i j then 1 else 0) + 2 ≤ k * (k - 1) := by
    set W : Fin n → ℕ := fun i => ∑ j ∈ A, if adj i j then 1 else 0 with hWdef
    have hsum : (∑ i ∈ A, W i) + ∑ i ∈ A, ((k - 1) - W i) = ∑ i ∈ A, (k - 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      exact Nat.add_sub_of_le (hwithin1 i hi)
    have hsub : ({u, v} : Finset (Fin n)) ⊆ A := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxu | hxv
      · simpa [hxu] using huA
      · have : x = v := Finset.mem_singleton.mp hxv
        simpa [this] using hvA
    have hD : 2 ≤ ∑ i ∈ A, ((k - 1) - W i) := by
      have hle := Finset.sum_le_sum_of_subset (f := fun i => (k - 1) - W i) hsub
      have huvsum : (∑ i ∈ ({u, v} : Finset (Fin n)), ((k - 1) - W i)) =
          ((k - 1) - W u) + ((k - 1) - W v) := by
        rw [Finset.sum_insert (by simp [huv]), Finset.sum_singleton]
      have hDu : 1 ≤ (k - 1) - W u := by
        have := hwithin2 u (by simp)
        dsimp [W]
        omega
      have hDv : 1 ≤ (k - 1) - W v := by
        have := hwithin2 v (by simp)
        dsimp [W]
        omega
      rw [huvsum] at hle
      omega
    have hconst : (∑ i ∈ A, (k - 1)) = k * (k - 1) := by
      simp [hA]
    change (∑ i ∈ A, W i) + 2 ≤ k * (k - 1)
    omega
  -- Cross sum is bounded by the bottom `min` sum.
  have hX : (∑ i ∈ A, ∑ j ∈ B, if adj i j then 1 else 0) ≤
      ∑ i ∈ B, min (d i) k := by
    have hiff : ∀ i j : Fin n, (adj i j ↔ adj j i) := fun i j => ⟨hsymm i j, hsymm j i⟩
    have hXeq : (∑ i ∈ A, ∑ j ∈ B, if adj i j then 1 else 0) =
        ∑ j ∈ B, ∑ i ∈ A, if adj j i then 1 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      simp only [hiff i j]
    rw [hXeq]
    apply Finset.sum_le_sum
    intro j hj
    have hgd : (∑ i ∈ A, if adj j i then 1 else 0) ≤ d j := by
      rw [hd j]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        (fun i _ _ => Nat.zero_le _)
    have hgk : (∑ i ∈ A, if adj j i then 1 else 0) ≤ k := by
      calc
        (∑ i ∈ A, if adj j i then 1 else 0) ≤ ∑ i ∈ A, 1 := by
          apply Finset.sum_le_sum
          intro i hi
          by_cases h : adj j i <;> simp [h]
        _ = A.card := by simp
        _ = k := hA
    exact le_min hgd hgk
  -- Combine.
  have hsum : (∑ i ∈ A, d i) =
      (∑ i ∈ A, ∑ j ∈ A, if adj i j then 1 else 0) +
        ∑ i ∈ A, ∑ j ∈ B, if adj i j then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact hsplit i
  have hWlt : (∑ i ∈ A, ∑ j ∈ A, if adj i j then 1 else 0) < k * (k - 1) := by
    omega
  have := Nat.add_le_add_left hX (∑ i ∈ A, ∑ j ∈ A, if adj i j then 1 else 0)
  rw [← hsum] at this
  exact lt_of_le_of_lt this (Nat.add_lt_add_right hWlt _)

/-- Any graph without isolated vertices yields a loopy fractional graph with interior loops. -/
lemma exists_X_of_pos_degrees {n : ℕ} (hn : 0 < n)
    (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hsymm : ∀ i j, adj i j → adj j i)
    (hirr : ∀ i, ¬ adj i i)
    (d : Fin n → ℕ)
    (hd : ∀ i, d i = ∑ j, if adj i j then 1 else 0)
    (hpos : ∀ i, 0 < d i) :
    ∃ X : Fin n → Fin n → ℝ,
      (∀ i j, X i j = X j i) ∧
      (∀ i j, 0 ≤ X i j ∧ X i j ≤ 1) ∧
      (∀ i, 0 < X i i ∧ X i i < 1) ∧
      (∀ i, (d i : ℝ) = ∑ j, X i j) := by
  classical
  -- Choose one neighbor of each vertex.
  have hneighbor : ∀ i : Fin n, ∃ j, adj i j := by
    intro i
    by_contra h
    have hz : d i = 0 := by
      rw [hd i]
      apply Finset.sum_eq_zero
      intro j _
      have : ¬ adj i j := fun hij => h ⟨j, hij⟩
      simp [this]
    exact absurd hz (ne_of_gt (hpos i))
  set w : Fin n → Fin n := fun i => Classical.choose (hneighbor i) with hwdef
  have hw : ∀ i, adj i (w i) := fun i => Classical.choose_spec (hneighbor i)
  set ε : ℝ := 1 / (2 * (n : ℝ) + 2) with hεdef
  have hden : 0 < 2 * (n : ℝ) + 2 := by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hεpos : 0 < ε := by
    rw [hεdef]
    exact div_pos zero_lt_one hden
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one hden]
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hnε : (n : ℝ) * ε < 1 := by
    rw [hεdef, mul_one_div, div_lt_one hden]
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  -- Weight placed on the chosen edges.
  set y : Fin n → Fin n → ℝ := fun i j => if j = w i ∨ i = w j then ε else 0 with hydef
  set load : Fin n → ℝ := fun i => ∑ j, y i j with hloaddef
  have hy_nonneg : ∀ i j, 0 ≤ y i j := by
    intro i j
    by_cases h : j = w i ∨ i = w j
    · simp [hydef, h, le_of_lt hεpos]
    · simp [hydef, h]
  have hy_le_ε : ∀ i j, y i j ≤ ε := by
    intro i j
    by_cases h : j = w i ∨ i = w j
    · simp [hydef, h]
    · simp [hydef, h, le_of_lt hεpos]
  have hy_sym : ∀ i j, y i j = y j i := by
    intro i j
    simp [hydef, or_comm]
  have hwne : ∀ i, w i ≠ i := by
    intro i h
    have := hw i
    rw [h] at this
    exact hirr i this
  have hy_diag : ∀ i, y i i = 0 := by
    intro i
    have hiw : i ≠ w i := fun h => hwne i h.symm
    simp [hydef, hiw]
  have hy_nonadj : ∀ i j, ¬ adj i j → y i j = 0 := by
    intro i j h
    have hne : ¬ (j = w i ∨ i = w j) := by
      rintro (hji | hij)
      · apply h
        have := hw i
        rwa [← hji] at this
      · apply h
        have := hw j
        rw [← hij] at this
        exact hsymm j i this
    simp [hydef, hne]
  have hy_le_ind : ∀ i j, y i j ≤ (if adj i j then (1 : ℝ) else 0) := by
    intro i j
    by_cases h : adj i j
    · simp only [h, if_true]
      exact le_trans (hy_le_ε i j) hε1
    · have := hy_nonadj i j h
      simp [h, this]
  have hload_pos : ∀ i, 0 < load i := by
    intro i
    have hyw : y i (w i) = ε := by simp [hydef]
    have hsingle : y i (w i) ≤ load i := by
      rw [hloaddef]
      exact Finset.single_le_sum (fun j _ => hy_nonneg i j) (Finset.mem_univ (w i))
    rw [hyw] at hsingle
    exact lt_of_lt_of_le hεpos hsingle
  have hload_lt : ∀ i, load i < 1 := by
    intro i
    have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
    have hle : load i ≤ (n : ℝ) * ε := by
      rw [hloaddef]
      have := Finset.sum_le_card_nsmul Finset.univ (y i ·) ε (fun j _ => hy_le_ε i j)
      rw [hcard] at this
      simpa [nsmul_eq_mul] using this
    exact lt_of_le_of_lt hle hnε
  -- The fractional graph: graph edges, reduced on chosen edges, plus loops.
  set X : Fin n → Fin n → ℝ := fun i j =>
    (if adj i j then (1 : ℝ) else 0) - y i j + (if i = j then load i else 0) with hXdef
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · -- Symmetry.
    intro i j
    by_cases hij : i = j
    · subst hij
      rfl
    · have hji : j ≠ i := fun h => hij h.symm
      have hiff : adj i j ↔ adj j i := ⟨hsymm i j, hsymm j i⟩
      by_cases h : adj i j
      · have h' : adj j i := hsymm i j h
        simp [hXdef, hij, hji, h, h', hy_sym i j]
      · have h' : ¬ adj j i := fun hc => h (hsymm j i hc)
        simp [hXdef, hij, hji, h, h', hy_sym i j]
  · -- Bounds.
    intro i j
    by_cases hij : i = j
    · subst hij
      have hloop : X i i = load i := by
        simp [hXdef, hirr i, hy_diag i]
      rw [hloop]
      exact ⟨le_of_lt (hload_pos i), le_of_lt (hload_lt i)⟩
    · have hXoff : X i j = (if adj i j then (1 : ℝ) else 0) - y i j := by
        simp [hXdef, hij]
      rw [hXoff]
      constructor
      · exact sub_nonneg.mpr (hy_le_ind i j)
      · have hle : (if adj i j then (1 : ℝ) else 0) ≤ 1 := by
          by_cases h : adj i j <;> simp [h]
        have := hy_nonneg i j
        linarith
  · -- Loops are interior.
    intro i
    have hloop : X i i = load i := by
      simp [hXdef, hirr i, hy_diag i]
    rw [hloop]
    exact ⟨hload_pos i, hload_lt i⟩
  · -- Row sums.
    intro i
    have hdR : (d i : ℝ) = ∑ j, (if adj i j then (1 : ℝ) else 0) := by
      rw [hd i]
      simp
    have hdiagsum : (∑ j, (if i = j then load i else 0)) = load i := by
      simp [Finset.sum_ite_eq]
    have hsum : (∑ j, X i j) =
        (∑ j, (if adj i j then (1 : ℝ) else 0)) - (∑ j, y i j) +
          ∑ j, (if i = j then load i else 0) := by
      have hfun : (fun j => X i j) = fun j =>
          ((if adj i j then (1 : ℝ) else 0) - y i j) + (if i = j then load i else 0) := rfl
      rw [hfun, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hdR, hsum, hdiagsum]
    have : (∑ j, y i j) = load i := by rw [hloaddef]
    rw [this]
    ring

/-- Group index: `0` for the two central vertices, `i+1` for group `i`. -/
def rho (L q n : ℕ) (i : Fin n) : ℕ :=
  if i.val < 2 then 0 else 1 + (i.val - 2) / q

lemma rho_le {L q n : ℕ} (hq : 0 < q) (hn : n = 2 + L * q) (i : Fin n) :
    rho L q n i ≤ L := by
  unfold rho
  by_cases hi : i.val < 2
  · simp [hi]
  · have hi2 : 2 ≤ i.val := Nat.le_of_not_lt hi
    have hlt : i.val - 2 < L * q := by
      have := i.2
      omega
    have hdiv : (i.val - 2) / q < L := by
      rw [Nat.div_lt_iff_lt_mul hq]
      exact hlt
    simp [hi]
    omega


lemma rho_mono {L q n : ℕ} (i j : Fin n) (h : i ≤ j) :
    rho L q n i ≤ rho L q n j := by
  unfold rho
  by_cases hi : i.val < 2
  · simp [hi]
  · by_cases hj : j.val < 2
    · exact absurd (lt_of_le_of_lt (Fin.le_def.mp h) hj) hi
    · have hij2 : i.val - 2 ≤ j.val - 2 := Nat.sub_le_sub_right (Fin.le_def.mp h) 2
      have hdiv : (i.val - 2) / q ≤ (j.val - 2) / q := Nat.div_le_div_right hij2
      simp [hi, hj]
      omega

lemma fiber_zero {L q n : ℕ} (hq : 0 < q) (hn : n = 2 + L * q) :
    (Finset.univ.filter (fun i : Fin n => rho L q n i = 0)) =
      Finset.univ.filter (fun i : Fin n => i.val < 2) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold rho
  by_cases hi : i.val < 2
  · simp [hi]
  · simp [hi]

lemma card_fiber_zero {L q n : ℕ} (hq : 0 < q) (hn : n = 2 + L * q) :
    (Finset.univ.filter (fun i : Fin n => rho L q n i = 0)).card = 2 := by
  rw [fiber_zero hq hn]
  apply card_filter_val_lt
  omega

lemma rho_char {L q n : ℕ} (hq : 0 < q) (i : Fin n) (r : ℕ) :
    rho L q n i = r + 1 ↔ 2 + r * q ≤ i.val ∧ i.val < 2 + (r + 1) * q := by
  unfold rho
  by_cases hi : i.val < 2
  · have hnot : ¬ (2 + r * q ≤ i.val) := by
      have : 0 ≤ r * q := Nat.zero_le _
      omega
    simp [hi, hnot]
  · simp only [hi, if_false]
    constructor
    · intro h
      have hdiv : (i.val - 2) / q = r := by omega
      have hle : r * q ≤ i.val - 2 := by
        apply (Nat.le_div_iff_mul_le hq).mp
        omega
      have hlt : i.val - 2 < (r + 1) * q := by
        apply (Nat.div_lt_iff_lt_mul hq).mp
        omega
      omega
    · intro h
      have hle : r ≤ (i.val - 2) / q := by
        apply (Nat.le_div_iff_mul_le hq).mpr
        omega
      have hlt : (i.val - 2) / q < r + 1 := by
        apply (Nat.div_lt_iff_lt_mul hq).mpr
        omega
      omega

lemma card_fiber_succ {L q n : ℕ} (hq : 0 < q) (hn : n = 2 + L * q)
    (r : ℕ) (hr : r < L) :
    (Finset.univ.filter (fun i : Fin n => rho L q n i = r + 1)).card = q := by
  have hrL : r + 1 ≤ L := hr
  have hbound : ∀ j : Fin q, 2 + r * q + j.val < n := by
    intro j
    have hj := j.2
    have hle : (r + 1) * q ≤ L * q := Nat.mul_le_mul_right q hrL
    rw [Nat.succ_mul] at hle
    omega
  let e : Fin q ↪ Fin n :=
    ⟨fun j => ⟨2 + r * q + j.val, hbound j⟩, by
      intro a b h
      apply Fin.ext
      have := congrArg Fin.val h
      simp at this
      omega⟩
  have hfilter : (Finset.univ.filter (fun i : Fin n => rho L q n i = r + 1)) =
      Finset.univ.map e := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    rw [rho_char hq i r]
    have hsucc : (r + 1) * q = r * q + q := Nat.succ_mul r q
    constructor
    · intro h
      rw [hsucc] at h
      refine ⟨⟨i.val - (2 + r * q), by omega⟩, ?_⟩
      apply Fin.ext
      change 2 + r * q + (i.val - (2 + r * q)) = i.val
      omega
    · rintro ⟨j, _hj, rfl⟩
      have hj := j.2
      change 2 + r * q ≤ 2 + r * q + j.val ∧ 2 + r * q + j.val < 2 + (r + 1) * q
      rw [hsucc]
      omega
  rw [hfilter]
  simp

/-- The fiber of vertices with group index `r`. -/
def fiber (L q n r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => rho L q n i = r)

lemma card_fiber_zero' {L q n : ℕ} (hq : 0 < q) (hn : n = 2 + L * q) :
    (fiber L q n 0).card = 2 :=
  card_fiber_zero hq hn

lemma card_fiber_succ' {L q n : ℕ} (hq : 0 < q) (hn : n = 2 + L * q)
    (r : ℕ) (hr : r < L) :
    (fiber L q n (r + 1)).card = q :=
  card_fiber_succ hq hn r hr

lemma fiber_disjoint {L q n r s : ℕ} (h : r ≠ s) :
    Disjoint (fiber L q n r) (fiber L q n s) := by
  apply Finset.disjoint_left.mpr
  intro i hi hs
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hi hs
  exact h (hi.symm.trans hs)

/-- Adjacency in the threshold graph with the central edge removed. -/
def tadj (L q n : ℕ) (i j : Fin n) : Prop :=
  i ≠ j ∧ rho L q n i + rho L q n j ≤ L ∧ ¬ (rho L q n i = 0 ∧ rho L q n j = 0)

instance (L q n : ℕ) : DecidableRel (tadj L q n) := fun i j => by
  unfold tadj
  infer_instance

lemma card_neighbors_central {L q n : ℕ} (hq : 0 < q) (hn : n = 2 + L * q)
    (i : Fin n) (hi : rho L q n i = 0) :
    (Finset.univ.filter (tadj L q n i)).card = L * q := by
  have hset : (Finset.univ.filter (tadj L q n i)) =
      Finset.univ.filter (fun j : Fin n => rho L q n j ≠ 0) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold tadj
    constructor
    · intro h hj0
      exact h.2.2 ⟨hi, hj0⟩
    · intro hj0
      refine ⟨?_, ?_, ?_⟩
      · intro hij
        subst hij
        exact hj0 hi
      · simpa [hi] using rho_le hq hn j
      · intro hc
        exact hj0 hc.2
  rw [hset]
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun j : Fin n => rho L q n j = 0)
  have hf0 : (Finset.univ.filter (fun j : Fin n => rho L q n j = 0)).card = 2 :=
    card_fiber_zero hq hn
  have hncard : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [hf0, hncard] at hcard
  have : (Finset.univ.filter (fun j : Fin n => ¬ rho L q n j = 0)).card = L * q := by
    omega
  exact this

lemma card_neighbors_group {L q n m : ℕ} (hq : 0 < q) (hn : n = 2 + L * q)
    (hL : L = 2 * m) (i : Fin n) (hi : rho L q n i ≠ 0) :
    (Finset.univ.filter (tadj L q n i)).card =
      (L - (rho L q n i - 1) - 1) * q + (if rho L q n i - 1 < m then 1 else 2) := by
  have hrhole : rho L q n i ≤ L := rho_le hq hn i
  have hrhopos : 0 < rho L q n i := Nat.pos_of_ne_zero hi
  set g := rho L q n i - 1 with hgdef
  have hrho : rho L q n i = g + 1 := by
    rw [hgdef]
    omega
  have hgL : g < L := by omega
  set J := Finset.range (L - g - 1) with hJdef
  set U := J.biUnion (fun j => fiber L q n (j + 1)) with hUdef
  have hset : (Finset.univ.filter (tadj L q n i)) =
      fiber L q n 0 ∪ U.erase i := by
    ext w
    simp only [hUdef, hJdef, Finset.mem_union, Finset.mem_erase, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and, fiber]
    constructor
    · intro h
      rcases Nat.eq_zero_or_pos (rho L q n w) with hw0 | hwpos
      · left
        exact hw0
      · right
        refine ⟨h.1.symm, rho L q n w - 1, ?_, ?_⟩
        · have hsum := h.2.1
          rw [hrho] at hsum
          have hw : rho L q n w = (rho L q n w - 1) + 1 := by omega
          rw [hw] at hsum
          omega
        · omega
    · intro h
      rcases h with hw0 | ⟨hwi, j, hjJ, hwj⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro hwi
          subst hwi
          exact hi hw0
        · rw [hw0]
          simpa using hrhole
        · intro hc
          exact hi hc.1
      · refine ⟨hwi.symm, ?_, ?_⟩
        · rw [hrho, hwj]
          omega
        · intro hc
          exact hi hc.1
  -- Cardinalities.
  have hJcard : J.card = L - g - 1 := by simp [hJdef]
  have hUcard : U.card = (L - g - 1) * q := by
    rw [hUdef]
    rw [Finset.card_biUnion (s := J) (t := fun j => fiber L q n (j + 1)) (by
      intro j hj j' hj' hne
      exact fiber_disjoint (fun h => hne (Nat.succ.inj h)))]
    have hcardj : ∀ j ∈ J, (fiber L q n (j + 1)).card = q := by
      intro j hj
      apply card_fiber_succ' hq hn j
      have hj' : j < L - g - 1 := by simpa [hJdef] using hj
      omega
    rw [Finset.sum_congr rfl hcardj]
    simp [hJcard, nsmul_eq_mul]
  have hiU : i ∈ U ↔ g < L - g - 1 := by
    constructor
    · intro hiUmem
      rw [hUdef] at hiUmem
      simp only [Finset.mem_biUnion, Finset.mem_range] at hiUmem
      obtain ⟨j, hjJ, hjmem⟩ := hiUmem
      have hjr : rho L q n i = j + 1 := by
        simpa [fiber] using hjmem
      rw [hrho] at hjr
      have hjg : j = g := by omega
      subst hjg
      simpa [hJdef] using hjJ
    · intro hg
      rw [hUdef]
      simp only [Finset.mem_biUnion, Finset.mem_range]
      refine ⟨g, by simpa [hJdef] using hg, ?_⟩
      simp [fiber, hrho]
  have hdisj : Disjoint (fiber L q n 0) (U.erase i) := by
    apply Finset.disjoint_left.mpr
    intro w hw0 hwU
    simp only [Finset.mem_erase] at hwU
    have hwmem := hwU.2
    rw [hUdef] at hwmem
    simp only [Finset.mem_biUnion] at hwmem
    obtain ⟨j, hj, hjmem⟩ := hwmem
    have hwr : rho L q n w = j + 1 := by
      simpa [fiber] using hjmem
    have h0 : rho L q n w = 0 := by
      simpa [fiber] using hw0
    omega
  have hcard : (fiber L q n 0 ∪ U.erase i).card =
      2 + ((L - g - 1) * q - (if g < L - g - 1 then 1 else 0)) := by
    have hf0 := card_fiber_zero' hq hn
    have herase : (U.erase i).card = U.card - (if i ∈ U then 1 else 0) := by
      by_cases hiUmem : i ∈ U
      · simp [hiUmem, Finset.card_erase_of_mem hiUmem]
      · simp [hiUmem]
    rw [Finset.card_union_of_disjoint hdisj, hf0, herase, hUcard]
    by_cases hglt : g < L - g - 1
    · simp [hiU.mpr hglt, hglt]
    · have hni : i ∉ U := fun h => hglt (hiU.mp h)
      simp [hni, hglt]
  rw [hset, hcard]
  have hgm : (g < L - g - 1) ↔ g < m := by omega
  by_cases hglt : g < m
  · have hX : 0 < (L - g - 1) * q := by
      have : 0 < L - g - 1 := by omega
      exact Nat.mul_pos this hq
    simp [hglt, hgm.mpr hglt]
    omega
  · have hglt' : ¬ g < L - g - 1 := by
      intro h
      exact hglt (hgm.mp h)
    simp [hglt, hglt']
    omega

/-- Degree as a function of the group index. -/
def tF (L q m r : ℕ) : ℕ :=
  if r = 0 then L * q
  else (L - (r - 1) - 1) * q + (if r - 1 < m then 1 else 2)

/-- The degree sequence. -/
def tdeg (L q n m : ℕ) (i : Fin n) : ℕ :=
  tF L q m (rho L q n i)

lemma tF_succ_le {L q m : ℕ} (hq : 0 < q) (hL : L = 2 * m) (r : ℕ) (hr : r < L) :
    tF L q m (r + 1) ≤ tF L q m r := by
  by_cases hr0 : r = 0
  · subst hr0
    have hLpos : 0 < L := by omega
    have hdec : L = (L - 1) + 1 := by omega
    have hm : 0 < m := by omega
    have hF0 : tF L q m 0 = L * q := by simp [tF]
    have hF1 : tF L q m 1 = (L - 1) * q + 1 := by
      unfold tF
      simp [hm]
    rw [hF0, hF1]
    calc
      (L - 1) * q + 1 ≤ (L - 1) * q + q := Nat.add_le_add_left hq _
      _ = ((L - 1) + 1) * q := by rw [Nat.add_mul, one_mul]
      _ = L * q := by rw [← hdec]
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    have hdec : L - r = (L - r - 1) + 1 := by omega
    have hsub : L - (r - 1) - 1 = L - r := by omega
    have hsub2 : (r + 1) - 1 = r := by omega
    have hbase : ((L - r - 1) + 1) * q = (L - r - 1) * q + q := by
      rw [Nat.add_mul, one_mul]
    have hδ : 1 ≤ (if r - 1 < m then 1 else 2) := by
      by_cases h : r - 1 < m <;> simp [h]
    have hδ' : (if r < m then 1 else 2) ≤ 2 := by
      by_cases h : r < m <;> simp [h]
    have hr1 : ¬ r + 1 = 0 := by omega
    have hFr : tF L q m r = (L - r) * q + (if r - 1 < m then 1 else 2) := by
      unfold tF
      simp [hr0, hsub]
    have hFr1 : tF L q m (r + 1) = (L - r - 1) * q + (if r < m then 1 else 2) := by
      unfold tF
      simp [hr1, hsub2]
    calc
      tF L q m (r + 1) = (L - r - 1) * q + (if r < m then 1 else 2) := hFr1
      _ ≤ (L - r - 1) * q + q + (if r - 1 < m then 1 else 2) := by omega
      _ = (L - r) * q + (if r - 1 < m then 1 else 2) := by rw [← hbase, ← hdec]
      _ = tF L q m r := hFr.symm


lemma tF_antitone_range {L q m a b : ℕ} (hq : 0 < q) (hL : L = 2 * m)
    (hab : a ≤ b) (hb : b ≤ L) :
    tF L q m b ≤ tF L q m a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    exact le_trans (tF_succ_le hq hL n (by omega)) (ih (by omega))

lemma tdeg_eq_card {L q n m : ℕ} (hq : 0 < q) (hn : n = 2 + L * q)
    (hL : L = 2 * m) (i : Fin n) :
    tdeg L q n m i = (Finset.univ.filter (tadj L q n i)).card := by
  unfold tdeg tF
  by_cases hi : rho L q n i = 0
  · simp [hi, card_neighbors_central hq hn i hi]
  · simp [hi, card_neighbors_group hq hn hL i hi]

lemma tdeg_degree {L q n m : ℕ} (hq : 0 < q) (hn : n = 2 + L * q)
    (hL : L = 2 * m) (i : Fin n) :
    tdeg L q n m i = ∑ j, if tadj L q n i j then 1 else 0 := by
  rw [tdeg_eq_card hq hn hL i, Finset.card_filter]

lemma tdeg_antitone {L q n m : ℕ} (hq : 0 < q) (hn : n = 2 + L * q)
    (hL : L = 2 * m) {i j : Fin n} (hij : i ≤ j) :
    tdeg L q n m j ≤ tdeg L q n m i := by
  unfold tdeg
  exact tF_antitone_range hq hL (rho_mono i j hij) (rho_le hq hn j)

lemma tdeg_lower {L q n m : ℕ} (hq : 0 < q) (hn : n = 2 + L * q)
    (hL : L = 2 * m) (hm : 0 < m) (i : Fin n) :
    2 ≤ tdeg L q n m i := by
  unfold tdeg tF
  by_cases hi : rho L q n i = 0
  · simp only [hi, if_true]
    have h2 : 2 ≤ L := by omega
    have := Nat.mul_le_mul h2 hq
    simpa using this
  · simp only [hi, if_false]
    by_cases hg : rho L q n i - 1 < m
    · have hrle := rho_le hq hn i
      have hpos : 0 < L - (rho L q n i - 1) - 1 := by omega
      have hmul : 0 < (L - (rho L q n i - 1) - 1) * q := Nat.mul_pos hpos hq
      simp [hg]
      omega
    · simp [hg]


lemma tdeg_upper {L q n m : ℕ} (hq : 0 < q) (hn : n = 2 + L * q)
    (hL : L = 2 * m) (hm : 0 < m) (i : Fin n) :
    tdeg L q n m i ≤ n - 1 := by
  unfold tdeg tF
  by_cases hi : rho L q n i = 0
  · simp only [hi, if_true]
    omega
  · simp only [hi, if_false]
    have hrle := rho_le hq hn i
    have hsub : L - (rho L q n i - 1) - 1 ≤ L - 1 := by omega
    have hmul : (L - (rho L q n i - 1) - 1) * q ≤ (L - 1) * q :=
      Nat.mul_le_mul_right q hsub
    have hδ : (if rho L q n i - 1 < m then 1 else 2) ≤ 2 := by
      by_cases h : rho L q n i - 1 < m <;> simp [h]
    have hLpos : 0 < L := by omega
    have hdec : L = (L - 1) + 1 := by omega
    have hLq : (L - 1) * q + q = L * q := by
      calc
        (L - 1) * q + q = ((L - 1) + 1) * q := by rw [Nat.add_mul, one_mul]
        _ = L * q := by rw [← hdec]
    have h2 : (L - 1) * q + 2 ≤ L * q + 1 := by
      have hq1 : 1 ≤ q := hq
      calc
        (L - 1) * q + 2 ≤ (L - 1) * q + q + 1 := by omega
        _ = L * q + 1 := by rw [hLq]
    have hn1 : n - 1 = L * q + 1 := by omega
    rw [hn1]
    omega

lemma even_sum_of_forall_even {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (h : ∀ i ∈ s, Even (f i)) : Even (∑ i ∈ s, f i) := by
  classical
  refine Finset.induction_on s
    (motive := fun s => (∀ i ∈ s, Even (f i)) → Even (∑ i ∈ s, f i)) ?_ ?_ h
  · intro _
    exact Even.zero
  · intro a s has ih h
    rw [Finset.sum_insert has]
    exact Even.add (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma tdeg_even {L q n m : ℕ} (hq : 0 < q) (hn : n = 2 + L * q)
    (hL : L = 2 * m) (hqe : Even q) :
    Even (∑ i, tdeg L q n m i) := by
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), rho L q n i ∈ Finset.range (L + 1) := by
    intro i _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (rho_le hq hn i))
  have hfiber : ∀ r ∈ Finset.range (L + 1),
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => rho L q n i = r), tdeg L q n m i) =
        (fiber L q n r).card * tF L q m r := by
    intro r hr
    have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin n => rho L q n i = r),
        tdeg L q n m i = tF L q m r := by
      intro i hi
      have := (Finset.mem_filter.mp hi).2
      simp [tdeg, this]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun i => tdeg L q n m i)]
  apply even_sum_of_forall_even
  intro r hr
  rw [hfiber r hr]
  cases r with
  | zero =>
    rw [card_fiber_zero' hq hn]
    exact even_two.mul_right _
  | succ j =>
    have hj : j < L := by
      have := Finset.mem_range.mp hr
      omega
    rw [card_fiber_succ' hq hn j hj]
    exact hqe.mul_right _

lemma tadj_symm {L q n : ℕ} {i j : Fin n} (h : tadj L q n i j) : tadj L q n j i := by
  unfold tadj at h ⊢
  exact ⟨h.1.symm, by simpa [Nat.add_comm] using h.2.1,
    fun hc => h.2.2 ⟨hc.2, hc.1⟩⟩

lemma tadj_irrefl {L q n : ℕ} {i : Fin n} : ¬ tadj L q n i i := by
  intro h
  exact h.1 rfl

/-- The `k = 1` Erdős–Gallai inequality is strict when the first degree is at most `n-2`
and all degrees are at least `2`. -/
lemma eg_strict_one {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ)
    (hlower : ∀ i, 2 ≤ d i) (hd0 : d ⟨0, hn⟩ ≤ n - 2) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < 1), d i) <
      1 * (1 - 1) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ i.val), min (d i) 1 := by
  let u : Fin n := ⟨0, hn⟩
  have hf1 : (Finset.univ.filter (fun i : Fin n => i.val < 1)) = {u} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      apply Fin.ext
      simp [u]
      omega
    · intro hi
      simp [hi, u]
  have hf2 : (Finset.univ.filter (fun i : Fin n => 1 ≤ i.val)) = Finset.univ.erase u := by
    ext i
    by_cases hui : i = u
    · subst hui
      simp [u]
    · have hval : 1 ≤ i.val := by
        by_contra h
        apply hui
        apply Fin.ext
        simp [u]
        omega
      simp [hui, hval]
  rw [hf1, hf2, Finset.sum_singleton]
  have hmin : ∀ i ∈ Finset.univ.erase u, min (d i) 1 = 1 := by
    intro i hi
    exact min_eq_right (le_trans (by norm_num) (hlower i))
  rw [Finset.sum_congr rfl hmin, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.erase u).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u)]
    simp
  rw [hcard]
  have hu0 : d u = d ⟨0, hn⟩ := rfl
  have hn2 : 2 ≤ n := by
    by_contra h
    have hn1 : n = 1 := by omega
    subst hn1
    have := hlower u
    have hd0' := hd0
    simp [u] at hd0'
    omega
  change d u < 1 * (1 - 1) + (n - 1)
  rw [hu0]
  omega

/-- All Erdős–Gallai/degree hypotheses and a positive solution for the threshold family. -/
lemma family_solution {L q n m : ℕ} (hq : 0 < q) (hn : n = 2 + L * q)
    (hL : L = 2 * m) (hm : 0 < m) (hqe : Even q) :
    ∃ r : Fin n → ℝ,
      Antitone (tdeg L q n m) ∧
      (∀ i, 2 ≤ tdeg L q n m i ∧ tdeg L q n m i ≤ n - 1) ∧
      (∀ i, 0 < r i) ∧
      (∀ i, (tdeg L q n m i : ℝ) =
        ∑ j, (r i * r j) / (1 + r i * r j)) ∧
      Even (∑ i, tdeg L q n m i) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), tdeg L q n m i) <
          k * (k - 1) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), min (tdeg L q n m i) k) := by
  have hnpos : 0 < n := by omega
  have hlower : ∀ i, 2 ≤ tdeg L q n m i := tdeg_lower hq hn hL hm
  have hd : ∀ i, tdeg L q n m i = ∑ j, if tadj L q n i j then 1 else 0 :=
    tdeg_degree hq hn hL
  obtain ⟨X, hXsym, hX01, hXdiag, hXrow⟩ :=
    exists_X_of_pos_degrees hnpos (tadj L q n) (fun i j h => tadj_symm h)
      (fun i => tadj_irrefl)
      (tdeg L q n m) hd (fun i => lt_of_lt_of_le (by norm_num) (hlower i))
  obtain ⟨r, hrpos, hreq⟩ :=
    exists_r_of_fractional hnpos (tdeg L q n m) X hXsym hX01 hXdiag hXrow
  refine ⟨r, ?_, ?_, hrpos, hreq, tdeg_even hq hn hL hqe, ?_⟩
  · intro i j hij
    exact tdeg_antitone hq hn hL hij
  · intro i
    exact ⟨hlower i, tdeg_upper hq hn hL hm i⟩
  · intro k hk1 hkn
    by_cases hk : k = 1
    · subst hk
      apply eg_strict_one hnpos (tdeg L q n m) hlower
      have hrho0 : rho L q n ⟨0, hnpos⟩ = 0 := by
        simp [rho]
      have hd0 : tdeg L q n m ⟨0, hnpos⟩ = L * q := by
        unfold tdeg tF
        simp [hrho0]
      omega
    · have hk2 : 2 ≤ k := by omega
      let u : Fin n := ⟨0, hnpos⟩
      let v : Fin n := ⟨1, by omega⟩
      apply eg_strict_of_nonedge hk2 hkn (tadj L q n) (fun i j h => tadj_symm h)
        (fun i => tadj_irrefl)
        (tdeg L q n m) hd u v
      · simp [u]
        omega
      · simp [v]
        omega
      · intro huv
        have := congrArg Fin.val huv
        simp [u, v] at this
      · intro hadj
        have hu0 : rho L q n u = 0 := by simp [rho, u]
        have hv0 : rho L q n v = 0 := by simp [rho, v]
        exact hadj.2.2 ⟨hu0, hv0⟩

end Src.S_mo_108295

lemma degree_lt_of_r_lt {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ) (r : Fin n → ℝ)
    (hrpos : ∀ i, 0 < r i)
    (hd : ∀ i, (d i : ℝ) = ∑ j, (r i * r j) / (1 + r i * r j))
    {i j : Fin n} (hij : r i < r j) :
    (d i : ℝ) < d j := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [hd i, hd j]
  apply Finset.sum_lt_sum_of_nonempty hne
  intro k _
  have hk : 0 < r k := hrpos k
  have hprod : r i * r k < r j * r k := mul_lt_mul_of_pos_right hij hk
  have h1 : 0 < 1 + r i * r k := by
    have := mul_pos (hrpos i) hk
    linarith
  have h2 : 0 < 1 + r j * r k := by
    have := mul_pos (hrpos j) hk
    linarith
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

lemma r_antitone {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ) (r : Fin n → ℝ)
    (hrpos : ∀ i, 0 < r i)
    (hd : ∀ i, (d i : ℝ) = ∑ j, (r i * r j) / (1 + r i * r j))
    (hdeg : Antitone d) :
    Antitone r := by
  intro i j hij
  by_contra hlt
  have hlt' : r i < r j := not_le.mp hlt
  have hdlt := degree_lt_of_r_lt hn d r hrpos hd hlt'
  have hdegle : (d j : ℝ) ≤ d i := by exact_mod_cast hdeg hij
  linarith

lemma r_eq_of_degree_eq {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ) (r : Fin n → ℝ)
    (hrpos : ∀ i, 0 < r i)
    (hd : ∀ i, (d i : ℝ) = ∑ j, (r i * r j) / (1 + r i * r j))
    (hdeg : Antitone d) {i j : Fin n} (hij : i ≤ j) (hdeq : d i = d j) :
    r i = r j := by
  have hle : r j ≤ r i := r_antitone hn d r hrpos hd hdeg hij
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hdlt := degree_lt_of_r_lt hn d r hrpos hd hlt
    rw [hdeq] at hdlt
    exact absurd hdlt (lt_irrefl _)
  · exact heq.symm

namespace Src.S_mo_108295

/-- Reciprocal part of a fractional-graph term. -/
noncomputable def rinv (y : ℝ) : ℝ := 1 / (1 + y)

/-- Fractional part of a fractional-graph term. -/
noncomputable def rfrac (y : ℝ) : ℝ := y / (1 + y)

lemma rfrac_add_rinv {y : ℝ} (hy : 0 < 1 + y) :
    rfrac y + rinv y = 1 := by
  unfold rfrac rinv
  field_simp [ne_of_gt hy]
  ring

lemma rinv_pos {y : ℝ} (hy : 0 < 1 + y) : 0 < rinv y := by
  unfold rinv
  exact one_div_pos.mpr hy

lemma rfrac_pos {y : ℝ} (hy : 0 < y) : 0 < rfrac y := by
  unfold rfrac
  exact div_pos hy (by linarith)

lemma rfrac_lt_one {y : ℝ} (hy : 0 < y) : rfrac y < 1 := by
  unfold rfrac
  rw [div_lt_one (by linarith)]
  linarith

lemma le_of_rinv_le {y ε : ℝ} (hy : 0 < y) (hε : ε < 1) (h : rinv y ≤ ε) :
    (1 - ε) / ε ≤ y := by
  have hden : 0 < 1 + y := by linarith
  have hεpos : 0 < ε := lt_of_lt_of_le (rinv_pos hden) h
  unfold rinv at h
  have h1 : 1 ≤ ε * (1 + y) := by
    have := (div_le_iff₀ hden).mp h
    linarith
  rw [div_le_iff₀ hεpos]
  nlinarith

lemma rfrac_le_of_le {y ε : ℝ} (hy : 0 < y) (hε : ε < 1) (h : rfrac y ≤ ε) :
    y ≤ ε / (1 - ε) := by
  have hden : 0 < 1 + y := by linarith
  have hεpos : 0 < ε := lt_of_lt_of_le (rfrac_pos hy) h
  have h1 : y ≤ ε * (1 + y) := (div_le_iff₀ hden).mp h
  rw [le_div_iff₀ (by linarith : 0 < 1 - ε)]
  nlinarith

end Src.S_mo_108295

namespace Src.S_mo_108295

/-- A total representative function for the groups; only its values below `L` matter. -/
def grp (L q n : ℕ) (hn : 0 < n) (i : ℕ) : Fin n :=
  ⟨min (2 + i * q) (n - 1), by
    have hmin : min (2 + i * q) (n - 1) ≤ n - 1 := min_le_right _ _
    omega⟩

lemma grp_val {L q n : ℕ} (hq : 0 < q) (hn : n = 2 + L * q) (hnpos : 0 < n)
    {i : ℕ} (hi : i < L) :
    (grp L q n hnpos i).val = 2 + i * q := by
  unfold grp
  have hile : i * q ≤ (L - 1) * q := Nat.mul_le_mul_right q (Nat.le_pred_of_lt hi)
  have hL : (L - 1) * q = L * q - q := by
    rw [Nat.sub_mul, one_mul]
  have hsub : q ≤ L * q := Nat.le_mul_of_pos_left q (by omega)
  simp only []
  apply min_eq_left
  omega

lemma rho_grp {L q n : ℕ} (hq : 0 < q) (hn : n = 2 + L * q) (hnpos : 0 < n)
    {i : ℕ} (hi : i < L) :
    rho L q n (grp L q n hnpos i) = i + 1 := by
  rw [rho_char hq _ i]
  constructor
  · rw [grp_val hq hn hnpos hi]
  · rw [grp_val hq hn hnpos hi]
    have : i * q < (i + 1) * q := by
      apply Nat.mul_lt_mul_of_pos_right _ hq
      omega
    omega

lemma tdeg_grp {L q n m : ℕ} (hq : 0 < q) (hn : n = 2 + L * q) (hnpos : 0 < n)
    {i : ℕ} (hi : i < L) :
    tdeg L q n m (grp L q n hnpos i) =
      (L - i - 1) * q + (if i < m then 1 else 2) := by
  unfold tdeg
  rw [rho_grp hq hn hnpos hi]
  unfold tF
  simp

end Src.S_mo_108295

namespace Src.S_mo_108295

lemma r_const_of_rho {L q n m : ℕ} (hn : 0 < n)
    (r : Fin n → ℝ) (hrpos : ∀ i, 0 < r i)
    (hreq : ∀ i, (tdeg L q n m i : ℝ) =
      ∑ j, (r i * r j) / (1 + r i * r j))
    (hdeg : Antitone (tdeg L q n m)) {u v : Fin n}
    (huv : rho L q n u = rho L q n v) :
    r u = r v := by
  have hdeq : tdeg L q n m u = tdeg L q n m v := by
    unfold tdeg
    rw [huv]
  rcases le_total u v with hle | hle
  · exact r_eq_of_degree_eq hn (tdeg L q n m) r hrpos hreq hdeg hle hdeq
  · exact (r_eq_of_degree_eq hn (tdeg L q n m) r hrpos hreq hdeg hle hdeq.symm).symm

end Src.S_mo_108295

namespace Src.S_mo_108295

lemma sum_mul_div_eq_fibers {L q n m : ℕ} (hq : 0 < q) (hn : n = 2 + L * q)
    (hnpos : 0 < n) {r : Fin n → ℝ} (hrpos : ∀ i, 0 < r i)
    (hreq : ∀ i, (tdeg L q n m i : ℝ) =
      ∑ j, (r i * r j) / (1 + r i * r j))
    (hdeg : Antitone (tdeg L q n m))
    {c0 : Fin n} (hc0 : rho L q n c0 = 0) {C : ℝ} (hC : r c0 = C)
    {x : ℕ → ℝ} (hx : ∀ j, j < L → r (grp L q n hnpos j) = x j)
    (a : Fin n) :
    ∑ u, (r a * r u) / (1 + r a * r u) =
      2 * ((r a * C) / (1 + r a * C)) +
        ∑ j ∈ Finset.range L, (q : ℝ) * ((r a * x j) / (1 + r a * x j)) := by
  let F : Fin n → ℝ := fun u => (r a * r u) / (1 + r a * r u)
  have hmaps : ∀ u ∈ (Finset.univ : Finset (Fin n)),
      rho L q n u ∈ Finset.range (L + 1) := by
    intro u _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (rho_le hq hn u))
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps F
  have hsucc : ∀ j ∈ Finset.range L,
      (∑ u ∈ Finset.univ.filter (fun u => rho L q n u = j + 1), F u) =
        (q : ℝ) * ((r a * x j) / (1 + r a * x j)) := by
    intro j hj
    have hjL : j < L := Finset.mem_range.mp hj
    have hconst : ∀ u ∈ Finset.univ.filter (fun u => rho L q n u = j + 1),
        F u = (r a * x j) / (1 + r a * x j) := by
      intro u hu
      have hrho : rho L q n u = j + 1 := (Finset.mem_filter.mp hu).2
      have hrru : r u = x j := by
        have hcc := r_const_of_rho hnpos r hrpos hreq hdeg
          (u := u) (v := grp L q n hnpos j) (by
            rw [hrho, rho_grp hq hn hnpos hjL])
        rw [hcc, hx j hjL]
      dsimp [F]
      rw [hrru]
    have hsum := Finset.sum_eq_card_nsmul hconst
    have hcard : (Finset.univ.filter (fun u => rho L q n u = j + 1)).card = q :=
      card_fiber_succ' hq hn j hjL
    rw [hsum, hcard]
    simp [nsmul_eq_mul]
  have h0 : (∑ u ∈ Finset.univ.filter (fun u => rho L q n u = 0), F u) =
      2 * ((r a * C) / (1 + r a * C)) := by
    have hconst : ∀ u ∈ Finset.univ.filter (fun u => rho L q n u = 0),
        F u = (r a * C) / (1 + r a * C) := by
      intro u hu
      have hrho : rho L q n u = 0 := (Finset.mem_filter.mp hu).2
      have hrru : r u = C := by
        have hcc := r_const_of_rho hnpos r hrpos hreq hdeg
          (u := u) (v := c0) (by rw [hrho, hc0])
        rw [hcc, hC]
      dsimp [F]
      rw [hrru]
    have hsum := Finset.sum_eq_card_nsmul hconst
    have hcard : (Finset.univ.filter (fun u => rho L q n u = 0)).card = 2 :=
      card_fiber_zero' hq hn
    rw [hsum, hcard]
    norm_num [nsmul_eq_mul]
  have hsumrange : (∑ j ∈ Finset.range L,
      ∑ u ∈ Finset.univ.filter (fun u => rho L q n u = j + 1), F u) =
      ∑ j ∈ Finset.range L, (q : ℝ) * ((r a * x j) / (1 + r a * x j)) := by
    exact Finset.sum_congr rfl hsucc
  rw [← hfib]
  change (∑ j ∈ Finset.range (L + 1),
      ∑ u ∈ Finset.univ.filter (fun u => rho L q n u = j), F u) = _
  rw [Finset.sum_range_succ', hsumrange, h0]
  ring

end Src.S_mo_108295

namespace Src.S_mo_108295

lemma rfrac_eq_one_sub_rinv {y : ℝ} (hy : 0 < 1 + y) :
    rfrac y = 1 - rinv y := by
  have h := rfrac_add_rinv hy
  linarith

lemma rinv_equation_general {L q n m : ℕ} (hq : 0 < q) (hn : n = 2 + L * q)
    (hnpos : 0 < n) {r : Fin n → ℝ} (hrpos : ∀ i, 0 < r i)
    (hreq : ∀ i, (tdeg L q n m i : ℝ) =
      ∑ j, (r i * r j) / (1 + r i * r j))
    (hdeg : Antitone (tdeg L q n m))
    {c0 : Fin n} (hc0 : rho L q n c0 = 0) {C : ℝ} (hC : r c0 = C)
    {x : ℕ → ℝ} (hx : ∀ j, j < L → r (grp L q n hnpos j) = x j)
    (a : Fin n) :
    2 * rinv (r a * C) + (q : ℝ) * ∑ j ∈ Finset.range L, rinv (r a * x j) =
      2 + (L : ℝ) * (q : ℝ) - (tdeg L q n m a : ℝ) := by
  have hposC : 0 < C := hC ▸ hrpos c0
  have hpa : 0 < r a := hrpos a
  have hsum := sum_mul_div_eq_fibers hq hn hnpos hrpos hreq hdeg hc0 hC hx a
  have heq := hreq a
  rw [hsum] at heq
  have hrfracC : rfrac (r a * C) = 1 - rinv (r a * C) :=
    rfrac_eq_one_sub_rinv (by have := mul_pos hpa hposC; linarith)
  have hrfracJ : ∀ j ∈ Finset.range L,
      (q : ℝ) * ((r a * x j) / (1 + r a * x j)) =
        (q : ℝ) * (1 - rinv (r a * x j)) := by
    intro j hj
    have hjL : j < L := Finset.mem_range.mp hj
    have hposx : 0 < x j := by
      rw [← hx j hjL]
      exact hrpos _
    have hprod : 0 < 1 + r a * x j := by
      have := mul_pos hpa hposx
      linarith
    have hf : (r a * x j) / (1 + r a * x j) = rfrac (r a * x j) := rfl
    rw [hf, rfrac_eq_one_sub_rinv hprod]
  have hsum2 : (∑ j ∈ Finset.range L,
        (q : ℝ) * ((r a * x j) / (1 + r a * x j))) =
      ∑ j ∈ Finset.range L, (q : ℝ) * (1 - rinv (r a * x j)) :=
    Finset.sum_congr rfl hrfracJ
  have hsum3 : (∑ j ∈ Finset.range L, (q : ℝ) * (1 - rinv (r a * x j))) =
      (q : ℝ) * L - (q : ℝ) * ∑ j ∈ Finset.range L, rinv (r a * x j) := by
    calc
      (∑ j ∈ Finset.range L, (q : ℝ) * (1 - rinv (r a * x j))) =
          (q : ℝ) * ∑ j ∈ Finset.range L, (1 - rinv (r a * x j)) := by
            rw [Finset.mul_sum]
      _ = (q : ℝ) * ((∑ _j ∈ Finset.range L, (1 : ℝ)) -
            ∑ j ∈ Finset.range L, rinv (r a * x j)) := by
            rw [← Finset.sum_sub_distrib]
      _ = (q : ℝ) * ((L : ℝ) - ∑ j ∈ Finset.range L, rinv (r a * x j)) := by
            simp [Finset.card_range]
      _ = (q : ℝ) * L - (q : ℝ) * ∑ j ∈ Finset.range L, rinv (r a * x j) := by
            ring
  have hrfracC' : (r a * C) / (1 + r a * C) = rfrac (r a * C) := rfl
  rw [hrfracC', hrfracC, hsum2, hsum3] at heq
  linarith

end Src.S_mo_108295

namespace Src.S_mo_108295

lemma rinv_equation_group {L q n m : ℕ} (hq : 0 < q) (hn : n = 2 + L * q)
    (hnpos : 0 < n) {r : Fin n → ℝ} (hrpos : ∀ i, 0 < r i)
    (hreq : ∀ i, (tdeg L q n m i : ℝ) =
      ∑ j, (r i * r j) / (1 + r i * r j))
    (hdeg : Antitone (tdeg L q n m))
    {c0 : Fin n} (hc0 : rho L q n c0 = 0) {C : ℝ} (hC : r c0 = C)
    {x : ℕ → ℝ} (hx : ∀ j, j < L → r (grp L q n hnpos j) = x j)
    {i : ℕ} (hi : i < L) :
    2 * rinv (C * x i) + (q : ℝ) * ∑ j ∈ Finset.range L, rinv (x i * x j) =
      ((i + 1 : ℕ) : ℝ) * (q : ℝ) + (if i < m then (1 : ℝ) else 0) := by
  have hgen := rinv_equation_general hq hn hnpos hrpos hreq hdeg hc0 hC hx
    (grp L q n hnpos i)
  have hri : r (grp L q n hnpos i) = x i := hx i hi
  rw [hri] at hgen
  rw [mul_comm (x i) C] at hgen
  have hdi := tdeg_grp hq hn hnpos (m := m) hi
  have hcast : ((tdeg L q n m (grp L q n hnpos i) : ℕ) : ℝ) =
      ((L - i - 1 : ℕ) : ℝ) * (q : ℝ) + (if i < m then (1 : ℝ) else 2) := by
    rw [hdi]
    by_cases him : i < m <;> simp [him]
  have hsub : ((L - i - 1 : ℕ) : ℝ) = (L : ℝ) - (i : ℝ) - 1 := by
    have h2 : 1 ≤ L - i := by omega
    have h1 : i ≤ L := le_of_lt hi
    rw [Nat.cast_sub h2, Nat.cast_sub h1]
    norm_num
  rw [hcast, hsub] at hgen
  by_cases him : i < m
  · simp [him] at hgen ⊢
    ring_nf at hgen ⊢
    linarith
  · simp [him] at hgen ⊢
    ring_nf at hgen ⊢
    linarith

lemma rinv_equation_central {L q n m : ℕ} (hq : 0 < q) (hn : n = 2 + L * q)
    (hnpos : 0 < n) {r : Fin n → ℝ} (hrpos : ∀ i, 0 < r i)
    (hreq : ∀ i, (tdeg L q n m i : ℝ) =
      ∑ j, (r i * r j) / (1 + r i * r j))
    (hdeg : Antitone (tdeg L q n m))
    {c0 : Fin n} (hc0 : rho L q n c0 = 0) {C : ℝ} (hC : r c0 = C)
    {x : ℕ → ℝ} (hx : ∀ j, j < L → r (grp L q n hnpos j) = x j) :
    2 * rinv (C * C) + (q : ℝ) * ∑ j ∈ Finset.range L, rinv (C * x j) = 2 := by
  have hgen := rinv_equation_general hq hn hnpos hrpos hreq hdeg hc0 hC hx c0
  rw [hC] at hgen
  have hd0 : tdeg L q n m c0 = L * q := by
    unfold tdeg
    rw [hc0]
    unfold tF
    simp
  rw [hd0] at hgen
  push_cast at hgen
  linarith

end Src.S_mo_108295

namespace Src.S_mo_108295

/-- Approximate reciprocal equation for the interior groups of one peeling layer. -/
noncomputable def PeelP (L m : ℕ) (q : ℝ) (C : ℝ) (x : ℕ → ℝ)
    (t : ℕ) (E : ℝ) : Prop :=
  ∀ i, t ≤ i → i < L - t →
    |2 * rinv (C * x i) + q * ∑ j ∈ Finset.Ico t (L - t), rinv (x i * x j) -
        (((i - t + 1 : ℕ) : ℝ) * q + (if i < m then (1 : ℝ) else 0))| ≤ E

noncomputable def peelE (q : ℝ) (t : ℕ) : ℝ :=
  ((1 + 4 / q) / 2) * ((5 : ℝ) ^ t - 1)

noncomputable def peelε (q : ℝ) (t : ℕ) : ℝ :=
  (1 + 4 / q) * (5 : ℝ) ^ t / q

lemma peelE_succ {q : ℝ} (hq : 0 < q) (t : ℕ) :
    peelE q (t + 1) = peelE q t + 2 * q * peelε q t := by
  unfold peelE peelε
  rw [pow_succ]
  field_simp [ne_of_gt hq]
  ring

lemma peelE_zero (q : ℝ) : peelE q 0 = 0 := by
  unfold peelE
  simp

lemma peelε_eq {q : ℝ} (hq : 0 < q) (t : ℕ) :
    peelε q t = (1 + 2 * peelE q t + 4 / q) / q := by
  unfold peelε peelE
  field_simp [ne_of_gt hq]
  ring

end Src.S_mo_108295

namespace Src.S_mo_108295

lemma left_bound {L m : ℕ} (hm : 0 < m) (hL : L = 2 * m) {q : ℝ} (hq : 0 < q)
    {C : ℝ} (hCpos : 0 < C) {x : ℕ → ℝ} (hxpos : ∀ i, 0 < x i)
    (hcent : ∀ i, i < L → q * rinv (C * x i) < 2)
    {t : ℕ} (ht : t < m) {E : ℝ} (hP : PeelP L m q C x t E) :
    (∑ j ∈ Finset.Ico t (L - 1 - t), rinv (x t * x j)) +
      (∑ j ∈ Finset.Ico (t + 1) (L - t), rfrac (x (L - 1 - t) * x j)) ≤
        (1 + 2 * E + 4 / q) / q := by
  let a := t
  let b := L - 1 - t
  have htb : t ≤ b := by
    dsimp [b]
    omega
  have hblt : b < L - t := by
    dsimp [b]
    omega
  have hM : 2 ≤ L - 2 * t := by omega
  have hcard : (Finset.Ico t (L - t)).card = L - 2 * t := by
    rw [Nat.card_Ico]
    omega
  have hbrel : b - t + 1 = L - 2 * t := by
    dsimp [b]
    omega
  have hmemI : ∀ i, t ≤ i → i < L - t → i ∈ Finset.Ico t (L - t) := by
    intro i hi1 hi2
    exact Finset.mem_Ico.mpr ⟨hi1, hi2⟩
  have haI : a ∈ Finset.Ico t (L - t) := hmemI t le_rfl (by omega)
  have hbI : b ∈ Finset.Ico t (L - t) := hmemI b htb hblt
  have hPa := hP t le_rfl (by omega)
  have hPb := hP b htb hblt
  rw [abs_le] at hPa hPb
  -- Identify the two right-hand sides.
  have hRHSa : ((a - t + 1 : ℕ) : ℝ) * q + (if a < m then (1 : ℝ) else 0) = q + 1 := by
    dsimp [a]
    simp [ht]
  have hRHSb : ((b - t + 1 : ℕ) : ℝ) * q + (if b < m then (1 : ℝ) else 0) =
      ((L - 2 * t : ℕ) : ℝ) * q := by
    have hbm : ¬ b < m := by
      dsimp [b]
      omega
    rw [hbrel]
    simp [hbm]
  -- Split the total sums at the two extreme indices.
  have hsplitInv := Finset.sum_Ico_consecutive (fun j => rinv (x a * x j)) htb (le_of_lt hblt)
  have hbsum : (∑ j ∈ Finset.Ico b (L - t), rinv (x a * x j)) = rinv (x a * x b) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hsub : L - t - b = 1 := by
      dsimp [b]
      omega
    rw [hsub]
    simp
  have htotalInv : (∑ j ∈ Finset.Ico t (L - t), rinv (x a * x j)) =
      (∑ j ∈ Finset.Ico t b, rinv (x a * x j)) + rinv (x a * x b) := by
    rw [← hsplitInv, hbsum]
  have ht1 : t ≤ t + 1 := Nat.le_succ t
  have h1L : t + 1 ≤ L - t := by omega
  have hsplitF := Finset.sum_Ico_consecutive (fun j => rfrac (x b * x j)) ht1 h1L
  have htsum : (∑ j ∈ Finset.Ico t (t + 1), rfrac (x b * x j)) = rfrac (x b * x t) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp
  have htotalF : (∑ j ∈ Finset.Ico t (L - t), rfrac (x b * x j)) =
      rfrac (x b * x t) + (∑ j ∈ Finset.Ico (t + 1) (L - t), rfrac (x b * x j)) := by
    rw [← hsplitF, htsum]
  -- The two extreme fractional terms add to one.
  have hprodpos : 0 < 1 + x a * x b := by
    have := mul_pos (hxpos a) (hxpos b)
    linarith
  have hfracinv : rfrac (x a * x b) + rinv (x a * x b) = 1 :=
    rfrac_add_rinv hprodpos
  -- Rewrite each reciprocal sum through the approximate equation.
  have hcentb := hcent b (by
    dsimp [b]
    omega)
  have hposInvCa : 0 < rinv (C * x a) :=
    rinv_pos (by have := mul_pos hCpos (hxpos a); linarith)
  -- Convert reciprocal sums to fractional sums.
  have hsumfrac : (∑ j ∈ Finset.Ico t (L - t), rfrac (x b * x j)) =
      ((L - 2 * t : ℕ) : ℝ) - ∑ j ∈ Finset.Ico t (L - t), rinv (x b * x j) := by
    have hcongr : (∑ j ∈ Finset.Ico t (L - t), rfrac (x b * x j)) =
        ∑ j ∈ Finset.Ico t (L - t), (1 - rinv (x b * x j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hpos : 0 < 1 + x b * x j := by
        have := mul_pos (hxpos b) (hxpos j)
        linarith
      exact rfrac_eq_one_sub_rinv hpos
    rw [hcongr]
    rw [Finset.sum_sub_distrib]
    simp [hcard]
  -- Assemble the inequality.
  have hsumS : (∑ j ∈ Finset.Ico t (L - t), (rfrac (x b * x j) + rinv (x a * x j))) =
      (∑ j ∈ Finset.Ico t b, rinv (x a * x j)) +
        (∑ j ∈ Finset.Ico (t + 1) (L - t), rfrac (x b * x j)) + 1 := by
    rw [Finset.sum_add_distrib, htotalF, htotalInv]
    have hmul : x b * x t = x a * x b := by
      dsimp [a]
      ring
    rw [hmul]
    linarith [hfracinv]
  -- Multiply the reciprocal-sum identity by q and bound it using the two equations.
  have hqnonneg : 0 ≤ q := le_of_lt hq
  -- Name the left-hand sides.
  set La := 2 * rinv (C * x a) + q * ∑ j ∈ Finset.Ico t (L - t), rinv (x a * x j) with hLa
  set Lb := 2 * rinv (C * x b) + q * ∑ j ∈ Finset.Ico t (L - t), rinv (x b * x j) with hLb
  have hLaEq : q * ∑ j ∈ Finset.Ico t (L - t), rinv (x a * x j) = La - 2 * rinv (C * x a) := by
    rw [hLa]
    ring
  have hLbEq : q * ∑ j ∈ Finset.Ico t (L - t), rinv (x b * x j) = Lb - 2 * rinv (C * x b) := by
    rw [hLb]
    ring
  -- Express q times the combined sum.
  have hqS : q * (∑ j ∈ Finset.Ico t (L - t), (rfrac (x b * x j) + rinv (x a * x j))) =
      ((L - 2 * t : ℕ) : ℝ) * q - (Lb - 2 * rinv (C * x b)) + (La - 2 * rinv (C * x a)) := by
    have hsplit : (∑ j ∈ Finset.Ico t (L - t), (rfrac (x b * x j) + rinv (x a * x j))) =
        (∑ j ∈ Finset.Ico t (L - t), rfrac (x b * x j)) +
          ∑ j ∈ Finset.Ico t (L - t), rinv (x a * x j) := Finset.sum_add_distrib
    rw [hsplit, hsumfrac]
    have hmul : q * (((L - 2 * t : ℕ) : ℝ) - ∑ j ∈ Finset.Ico t (L - t), rinv (x b * x j) +
        ∑ j ∈ Finset.Ico t (L - t), rinv (x a * x j)) =
        ((L - 2 * t : ℕ) : ℝ) * q - q * ∑ j ∈ Finset.Ico t (L - t), rinv (x b * x j) +
          q * ∑ j ∈ Finset.Ico t (L - t), rinv (x a * x j) := by ring
    rw [hmul, hLaEq, hLbEq]
  have hqLeft : q * ((∑ j ∈ Finset.Ico t b, rinv (x a * x j)) +
        (∑ j ∈ Finset.Ico (t + 1) (L - t), rfrac (x b * x j))) =
      q * (∑ j ∈ Finset.Ico t (L - t), (rfrac (x b * x j) + rinv (x a * x j))) - q := by
    have h := congrArg (fun z => q * z) hsumS
    rw [mul_add, mul_one] at h
    linarith
  -- Bound using approximate equations.
  have hRHSa' : ((t - t + 1 : ℕ) : ℝ) * q + (if t < m then (1 : ℝ) else 0) = q + 1 := by
    simpa [a] using hRHSa
  have hRHSb' : ((b - t + 1 : ℕ) : ℝ) * q + (if b < m then (1 : ℝ) else 0) =
      ((L - 2 * t : ℕ) : ℝ) * q := hRHSb
  rw [hRHSa'] at hPa
  rw [hRHSb'] at hPb
  -- Final linear arithmetic.
  have hbound : q * ((∑ j ∈ Finset.Ico t b, rinv (x a * x j)) +
        (∑ j ∈ Finset.Ico (t + 1) (L - t), rfrac (x b * x j))) ≤
      1 + 2 * E + 2 * rinv (C * x b) := by
    rw [hqLeft, hqS]
    have h1 : La ≤ q + 1 + E := by linarith [hPa.2]
    have h2 : ((L - 2 * t : ℕ) : ℝ) * q - Lb ≤ E := by linarith [hPb.1]
    linarith [h1, h2, hposInvCa]
  have hcentb' : 2 * rinv (C * x b) < 4 / q := by
    rw [lt_div_iff₀ hq]
    have hmul : (2 * rinv (C * x b)) * q = 2 * (q * rinv (C * x b)) := by ring
    rw [hmul]
    linarith [hcentb]
  have hfinal : q * ((∑ j ∈ Finset.Ico t b, rinv (x a * x j)) +
        (∑ j ∈ Finset.Ico (t + 1) (L - t), rfrac (x b * x j))) <
      1 + 2 * E + 4 / q := by
    linarith [hbound, hcentb']
  have hdiv : (∑ j ∈ Finset.Ico t b, rinv (x a * x j)) +
        (∑ j ∈ Finset.Ico (t + 1) (L - t), rfrac (x b * x j)) <
      (1 + 2 * E + 4 / q) / q := by
    rw [lt_div_iff₀ hq]
    have hfinal2 : ((∑ j ∈ Finset.Ico t b, rinv (x a * x j)) +
        (∑ j ∈ Finset.Ico (t + 1) (L - t), rfrac (x b * x j))) * q <
        1 + 2 * E + 4 / q := by
      rw [mul_comm]
      exact hfinal
    exact hfinal2
  exact le_of_lt hdiv

end Src.S_mo_108295

namespace Src.S_mo_108295

lemma boundary_bounds {L m : ℕ} (hm : 0 < m) (hL : L = 2 * m) {q : ℝ} (hq : 0 < q)
    {C : ℝ} (hCpos : 0 < C) {x : ℕ → ℝ} (hxpos : ∀ i, 0 < x i)
    (hcent : ∀ i, i < L → q * rinv (C * x i) < 2)
    {t : ℕ} (ht : t < m) {E : ℝ} (hP : PeelP L m q C x t E) :
    rinv (x t * x (L - 2 - t)) ≤ (1 + 2 * E + 4 / q) / q ∧
      rfrac (x (L - 1 - t) * x (t + 1)) ≤ (1 + 2 * E + 4 / q) / q := by
  have hleft := left_bound hm hL hq hCpos hxpos hcent ht hP
  have hM : 2 ≤ L - 2 * t := by omega
  have hmemInv : L - 2 - t ∈ Finset.Ico t (L - 1 - t) := by
    rw [Finset.mem_Ico]
    omega
  have hmemF : t + 1 ∈ Finset.Ico (t + 1) (L - t) := by
    rw [Finset.mem_Ico]
    omega
  have hnonnegInv : ∀ j ∈ Finset.Ico t (L - 1 - t), 0 ≤ rinv (x t * x j) := by
    intro j hj
    apply le_of_lt
    apply rinv_pos
    have := mul_pos (hxpos t) (hxpos j)
    linarith
  have hnonnegF : ∀ j ∈ Finset.Ico (t + 1) (L - t),
      0 ≤ rfrac (x (L - 1 - t) * x j) := by
    intro j hj
    exact le_of_lt (rfrac_pos (mul_pos (hxpos _) (hxpos _)))
  have htermInv := Finset.single_le_sum hnonnegInv hmemInv
  have htermF := Finset.single_le_sum hnonnegF hmemF
  have hsumInv : 0 ≤ ∑ j ∈ Finset.Ico t (L - 1 - t), rinv (x t * x j) :=
    Finset.sum_nonneg hnonnegInv
  have hsumF : 0 ≤ ∑ j ∈ Finset.Ico (t + 1) (L - t), rfrac (x (L - 1 - t) * x j) :=
    Finset.sum_nonneg hnonnegF
  constructor
  · linarith [htermInv, hleft, hsumF]
  · linarith [htermF, hleft, hsumInv]

end Src.S_mo_108295

namespace Src.S_mo_108295

lemma peel_step {L m : ℕ} (hm : 0 < m) (hL : L = 2 * m) {q : ℝ} (hq : 0 < q)
    {C : ℝ} (hCpos : 0 < C) {x : ℕ → ℝ} (hxpos : ∀ i, 0 < x i)
    {t : ℕ} (ht : t < m) {E ε : ℝ} (hP : PeelP L m q C x t E)
    (hleft : (∑ j ∈ Finset.Ico t (L - 1 - t), rinv (x t * x j)) +
      (∑ j ∈ Finset.Ico (t + 1) (L - t), rfrac (x (L - 1 - t) * x j)) ≤ ε) :
    PeelP L m q C x (t + 1) (E + 2 * q * ε) := by
  intro i hi1 hi2
  let b := L - 1 - t
  have hblt : b < L - t := by
    dsimp [b]
    omega
  have hbi : i < b := by
    dsimp [b]
    omega
  have hiI : t ≤ i ∧ i < L - t := ⟨le_trans (Nat.le_succ t) hi1, by omega⟩
  have hPi := hP i hiI.1 hiI.2
  rw [abs_le] at hPi
  -- Split the interior sum into the two extreme terms and the next interior sum.
  have ht1 : t ≤ t + 1 := Nat.le_succ t
  have h1L : t + 1 ≤ L - t := by omega
  have hsplit1 := Finset.sum_Ico_consecutive (fun j => rinv (x i * x j)) ht1 h1L
  have htsum : (∑ j ∈ Finset.Ico t (t + 1), rinv (x i * x j)) = rinv (x i * x t) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp
  have htb : t + 1 ≤ b := by
    dsimp [b]
    omega
  have hsplit2 := Finset.sum_Ico_consecutive (fun j => rinv (x i * x j)) htb (le_of_lt hblt)
  have hbsum : (∑ j ∈ Finset.Ico b (L - t), rinv (x i * x j)) = rinv (x i * x b) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hsub : L - t - b = 1 := by
      dsimp [b]
      omega
    rw [hsub]
    simp
  have hI' : Finset.Ico (t + 1) b = Finset.Ico (t + 1) (L - (t + 1)) := by
    congr 1
    dsimp [b]
    omega
  have hsumsplit : (∑ j ∈ Finset.Ico t (L - t), rinv (x i * x j)) =
      rinv (x i * x t) + rinv (x i * x b) +
        ∑ j ∈ Finset.Ico (t + 1) (L - (t + 1)), rinv (x i * x j) := by
    rw [← hsplit1, htsum]
    rw [← hsplit2, hbsum]
    rw [hI']
    ring
  -- Bound the two extreme terms using the left bound.
  have hmemInv : i ∈ Finset.Ico t (L - 1 - t) := by
    rw [Finset.mem_Ico]
    exact ⟨hiI.1, hbi⟩
  have hmemF : i ∈ Finset.Ico (t + 1) (L - t) := by
    rw [Finset.mem_Ico]
    exact ⟨hi1, by omega⟩
  have hnonnegInv : ∀ j ∈ Finset.Ico t (L - 1 - t), 0 ≤ rinv (x t * x j) := by
    intro j hj
    exact le_of_lt (rinv_pos (by
      have := mul_pos (hxpos t) (hxpos j)
      linarith))
  have hnonnegF : ∀ j ∈ Finset.Ico (t + 1) (L - t),
      0 ≤ rfrac (x (L - 1 - t) * x j) := by
    intro j hj
    exact le_of_lt (rfrac_pos (mul_pos (hxpos _) (hxpos _)))
  have htermInv := Finset.single_le_sum hnonnegInv hmemInv
  have htermF := Finset.single_le_sum hnonnegF hmemF
  have hsumFnonneg : 0 ≤ ∑ j ∈ Finset.Ico (t + 1) (L - t),
      rfrac (x (L - 1 - t) * x j) := Finset.sum_nonneg hnonnegF
  have hsumInvnonneg : 0 ≤ ∑ j ∈ Finset.Ico t (L - 1 - t), rinv (x t * x j) :=
    Finset.sum_nonneg hnonnegInv
  have hInvBound : rinv (x i * x t) ≤ ε := by
    have hmul : x i * x t = x t * x i := mul_comm _ _
    rw [hmul]
    linarith [htermInv, hleft, hsumFnonneg]
  have hFBound : rfrac (x i * x b) ≤ ε := by
    have hmul : x i * x b = x (L - 1 - t) * x i := by
      dsimp [b]
      ring
    rw [hmul]
    linarith [htermF, hleft, hsumInvnonneg]
  have hInvPos : 0 < rinv (x i * x t) :=
    rinv_pos (by have := mul_pos (hxpos i) (hxpos t); linarith)
  have hFPos : 0 < rfrac (x i * x b) := rfrac_pos (mul_pos (hxpos i) (hxpos b))
  have hqInv : q * rinv (x i * x t) ≤ q * ε :=
    mul_le_mul_of_nonneg_left hInvBound (le_of_lt hq)
  have hqF : q * rfrac (x i * x b) ≤ q * ε :=
    mul_le_mul_of_nonneg_left hFBound (le_of_lt hq)
  have hqInvPos : 0 < q * rinv (x i * x t) := mul_pos hq hInvPos
  have hqFPos : 0 < q * rfrac (x i * x b) := mul_pos hq hFPos
  -- Relate the old and new right-hand sides.
  have hidx : i - t + 1 = (i - (t + 1) + 1) + 1 := by omega
  have hRHS : ((i - t + 1 : ℕ) : ℝ) * q + (if i < m then (1 : ℝ) else 0) =
      (((i - (t + 1) + 1 : ℕ) : ℝ) * q + (if i < m then (1 : ℝ) else 0)) + q := by
    rw [hidx]
    push_cast
    ring
  have hfrac : rfrac (x i * x b) = 1 - rinv (x i * x b) :=
    rfrac_eq_one_sub_rinv (by have := mul_pos (hxpos i) (hxpos b); linarith)
  -- The new error is the old error plus the two extreme terms.
  have hdist : q * (rinv (x i * x t) + rinv (x i * x b) +
        ∑ j ∈ Finset.Ico (t + 1) (L - (t + 1)), rinv (x i * x j)) =
      q * rinv (x i * x t) + q * rinv (x i * x b) +
        q * ∑ j ∈ Finset.Ico (t + 1) (L - (t + 1)), rinv (x i * x j) := by ring
  have hqfrac : q * rfrac (x i * x b) = q - q * rinv (x i * x b) := by
    rw [hfrac]
    ring
  rw [hsumsplit, hdist, hRHS] at hPi
  apply abs_le.mpr
  constructor
  · linarith [hPi.1, hPi.2, hqInv, hqF, hqInvPos, hqFPos, hqfrac]
  · linarith [hPi.1, hPi.2, hqInv, hqF, hqInvPos, hqFPos, hqfrac]

end Src.S_mo_108295

namespace Src.S_mo_108295

lemma peel_all {L m : ℕ} (hm : 0 < m) (hL : L = 2 * m) {q : ℝ} (hq : 0 < q)
    {C : ℝ} (hCpos : 0 < C) {x : ℕ → ℝ} (hxpos : ∀ i, 0 < x i)
    (hcent : ∀ i, i < L → q * rinv (C * x i) < 2)
    (hbase : ∀ i, i < L →
      2 * rinv (C * x i) + q * ∑ j ∈ Finset.range L, rinv (x i * x j) =
        ((i + 1 : ℕ) : ℝ) * q + (if i < m then (1 : ℝ) else 0)) :
    ∀ t, t < m →
      PeelP L m q C x t (peelE q t) ∧
        rinv (x t * x (L - 2 - t)) ≤ peelε q t ∧
          rfrac (x (L - 1 - t) * x (t + 1)) ≤ peelε q t := by
  intro t
  induction t with
  | zero =>
      intro ht
      have hP : PeelP L m q C x 0 (peelE q 0) := by
        intro i _ hiL
        have hbi := hbase i (by simpa using hiL)
        simp only [Nat.sub_zero] at hiL ⊢
        rw [Nat.Ico_zero_eq_range]
        rw [peelE_zero]
        have hsub : 2 * rinv (C * x i) + q * ∑ j ∈ Finset.range L, rinv (x i * x j) -
            (((i + 1 : ℕ) : ℝ) * q + (if i < m then (1 : ℝ) else 0)) = 0 := by
          rw [sub_eq_zero]
          exact hbi
        rw [hsub]
        simp
      refine ⟨hP, ?_, ?_⟩
      · have hb := (boundary_bounds hm hL hq hCpos hxpos hcent ht hP).1
        rw [← peelε_eq hq] at hb
        exact hb
      · have hb := (boundary_bounds hm hL hq hCpos hxpos hcent ht hP).2
        rw [← peelε_eq hq] at hb
        exact hb
  | succ t ih =>
      intro ht
      have hmt : t < m := by omega
      obtain ⟨hP, _, _⟩ := ih hmt
      have hleft := left_bound hm hL hq hCpos hxpos hcent hmt hP
      have hε : (1 + 2 * peelE q t + 4 / q) / q = peelε q t := (peelε_eq hq t).symm
      rw [hε] at hleft
      have hP' := peel_step hm hL hq hCpos hxpos hmt hP hleft
      have hPerr : peelE q t + 2 * q * peelε q t = peelE q (t + 1) := (peelE_succ hq t).symm
      rw [hPerr] at hP'
      refine ⟨hP', ?_, ?_⟩
      · have hb := (boundary_bounds hm hL hq hCpos hxpos hcent ht hP').1
        rw [← peelε_eq hq] at hb
        exact hb
      · have hb := (boundary_bounds hm hL hq hCpos hxpos hcent ht hP').2
        rw [← peelε_eq hq] at hb
        exact hb

end Src.S_mo_108295

namespace Src.S_mo_108295

lemma Z_step {L m : ℕ} (hm : 0 < m) (hL : L = 2 * m) {q : ℝ} (hq : 0 < q)
    {x : ℕ → ℝ} (hxpos : ∀ i, 0 < x i) {t : ℕ} (ht : t < m)
    (hε1 : peelε q t < 1)
    (hInv : rinv (x t * x (L - 2 - t)) ≤ peelε q t)
    (hF : rfrac (x (L - 1 - t) * x (t + 1)) ≤ peelε q t) :
    ((1 - peelε q t) / peelε q t) ^ 2 *
        (x (t + 1) / x (L - 2 - t)) ≤
      x t / x (L - 1 - t) := by
  let ε := peelε q t
  let P := x t * x (L - 2 - t)
  let Q := x (L - 1 - t) * x (t + 1)
  have hεpos : 0 < ε := by
    dsimp [ε, peelε]
    positivity
  have hεlt : ε < 1 := hε1
  have hPpos : 0 < P := mul_pos (hxpos t) (hxpos _)
  have hQpos : 0 < Q := mul_pos (hxpos _) (hxpos _)
  have ha : 0 < (1 - ε) / ε := div_pos (by linarith) hεpos
  have hb : 0 < ε / (1 - ε) := div_pos hεpos (by linarith)
  have hPge : (1 - ε) / ε ≤ P := le_of_rinv_le hPpos hεlt hInv
  have hQle : Q ≤ ε / (1 - ε) := rfrac_le_of_le hQpos hεlt hF
  have hPQ : ((1 - ε) / ε) ^ 2 ≤ P / Q := by
    have hmul : ((1 - ε) / ε) * Q ≤ P * (ε / (1 - ε)) :=
      mul_le_mul hPge hQle (le_of_lt hQpos) (le_of_lt (lt_of_lt_of_le ha hPge))
    have hdiv := (div_le_div_iff₀ hb hQpos).mpr hmul
    have hsquare : ((1 - ε) / ε) ^ 2 = ((1 - ε) / ε) / (ε / (1 - ε)) := by
      field_simp [ne_of_gt hεpos, ne_of_gt (by linarith : 0 < 1 - ε)]
    rw [hsquare]
    exact hdiv
  have hZpos : 0 < x (t + 1) / x (L - 2 - t) := div_pos (hxpos _) (hxpos _)
  have hZ : P / Q = (x t / x (L - 1 - t)) / (x (t + 1) / x (L - 2 - t)) := by
    dsimp [P, Q]
    field_simp [ne_of_gt (hxpos t), ne_of_gt (hxpos (L - 1 - t)),
      ne_of_gt (hxpos (t + 1)), ne_of_gt (hxpos (L - 2 - t))]
  rw [hZ] at hPQ
  have hmul := mul_le_mul_of_nonneg_right hPQ (le_of_lt hZpos)
  rw [div_mul_cancel₀ (x t / x (L - 1 - t)) (ne_of_gt hZpos)] at hmul
  exact hmul

end Src.S_mo_108295

namespace Src.S_mo_108295

lemma Z_range {L m : ℕ} (hm : 0 < m) (hL : L = 2 * m) {q : ℝ} (hq : 0 < q)
    {x : ℕ → ℝ} (hxpos : ∀ i, 0 < x i)
    (hε : ∀ s, s < m - 1 → peelε q s < 1)
    (hbounds : ∀ s, s < m →
      rinv (x s * x (L - 2 - s)) ≤ peelε q s ∧
        rfrac (x (L - 1 - s) * x (s + 1)) ≤ peelε q s)
    (hmiddle : x m ≤ x (m - 1)) :
    (∏ s ∈ Finset.range (m - 1), ((1 - peelε q s) / peelε q s) ^ 2) ≤
      x 0 / x (L - 1) := by
  have haux : ∀ k, k ≤ m - 1 →
      (∏ s ∈ Finset.range k, ((1 - peelε q s) / peelε q s) ^ 2) *
          (x k / x (L - 1 - k)) ≤
        x 0 / x (L - 1 - 0) := by
    intro k
    induction k with
    | zero =>
        intro hk
        simp
    | succ k ih =>
        intro hk
        have hkle : k ≤ m - 1 := by omega
        have hklt : k < m := by omega
        have hkε : k < m - 1 := by omega
        obtain ⟨hInv, hF⟩ := hbounds k hklt
        have hstep := Z_step hm hL hq hxpos hklt (hε k hkε) hInv hF
        have hih := ih hkle
        have hprodnonneg : 0 ≤ ∏ s ∈ Finset.range k,
            ((1 - peelε q s) / peelε q s) ^ 2 := by
          apply Finset.prod_nonneg
          intro s hs
          exact sq_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hstep hprodnonneg
        rw [Finset.prod_range_succ]
        rw [show L - 1 - (k + 1) = L - 2 - k by omega]
        calc
          ((∏ s ∈ Finset.range k, ((1 - peelε q s) / peelε q s) ^ 2) *
                ((1 - peelε q k) / peelε q k) ^ 2) *
              (x (k + 1) / x (L - 2 - k)) =
              (∏ s ∈ Finset.range k, ((1 - peelε q s) / peelε q s) ^ 2) *
                (((1 - peelε q k) / peelε q k) ^ 2 * (x (k + 1) / x (L - 2 - k))) := by ring
          _ ≤ (∏ s ∈ Finset.range k, ((1 - peelε q s) / peelε q s) ^ 2) *
                (x k / x (L - 1 - k)) := hmul
          _ ≤ x 0 / x (L - 1 - 0) := hih
  have hfinal := haux (m - 1) le_rfl
  have hLm : L - 1 - (m - 1) = m := by omega
  rw [hLm] at hfinal
  have hmiddlediv : (1 : ℝ) ≤ x (m - 1) / x m := by
    rw [le_div_iff₀ (hxpos m)]
    simpa using hmiddle
  have hprodnonneg : 0 ≤ ∏ s ∈ Finset.range (m - 1),
      ((1 - peelε q s) / peelε q s) ^ 2 := by
    apply Finset.prod_nonneg
    intro s hs
    exact sq_nonneg _
  have hmono := mul_le_mul_of_nonneg_left hmiddlediv hprodnonneg
  rw [mul_one] at hmono
  have hsub : L - 1 - 0 = L - 1 := by omega
  rw [hsub] at hfinal
  exact le_trans hmono hfinal

end Src.S_mo_108295

namespace Src.S_mo_108295

lemma central_product_lt {L q n m : ℕ} (hq : 0 < q) (hn : n = 2 + L * q)
    (hnpos : 0 < n) (hm : 0 < m) (hL : L = 2 * m) {r : Fin n → ℝ} (hrpos : ∀ i, 0 < r i)
    (hreq : ∀ i, (tdeg L q n m i : ℝ) =
      ∑ j, (r i * r j) / (1 + r i * r j))
    (hdeg : Antitone (tdeg L q n m))
    {c0 : Fin n} (hc0 : rho L q n c0 = 0) {C : ℝ} (hC : r c0 = C)
    {x : ℕ → ℝ} (hx : ∀ j, j < L → r (grp L q n hnpos j) = x j) :
    (q : ℝ) / 2 - 1 < C * x (L - 1) := by
  have hLpos : 0 < L := by omega
  have hmem : L - 1 ∈ Finset.range L := Finset.mem_range.mpr (Nat.sub_lt hLpos (by norm_num))
  have hsum := rinv_equation_central hq hn hnpos hrpos hreq hdeg hc0 hC hx
  have hposC : 0 < C := hC ▸ hrpos c0
  have hposx : 0 < x (L - 1) := by
    rw [← hx (L - 1) (Nat.sub_lt hLpos (by norm_num))]
    exact hrpos _
  have hnonneg : ∀ j ∈ Finset.range L, 0 ≤ rinv (C * x j) := by
    intro j hj
    have hjL : j < L := Finset.mem_range.mp hj
    have hpos : 0 < x j := by
      rw [← hx j hjL]
      exact hrpos _
    exact le_of_lt (rinv_pos (by have := mul_pos hposC hpos; linarith))
  have hterm := Finset.single_le_sum hnonneg hmem
  have hqnonneg : (0 : ℝ) ≤ q := le_of_lt (by exact_mod_cast hq)
  have hqterm := mul_le_mul_of_nonneg_left hterm hqnonneg
  have hposrinv : 0 < rinv (C * C) :=
    rinv_pos (by have := mul_pos hposC hposC; linarith)
  have hqrinv : (q : ℝ) * rinv (C * x (L - 1)) < 2 := by
    linarith [hsum, hqterm, hposrinv]
  have hdiv : rinv (C * x (L - 1)) < 2 / (q : ℝ) := by
    rw [lt_div_iff₀ (by exact_mod_cast hq)]
    rw [mul_comm]
    exact hqrinv
  unfold rinv at hdiv
  have hden : 0 < 1 + C * x (L - 1) := by
    have := mul_pos hposC hposx
    linarith
  rw [div_lt_div_iff₀ hden (by exact_mod_cast hq)] at hdiv
  linarith

lemma C_sq_bound {L m : ℕ} (hm : 0 < m) (hL : L = 2 * m) {q : ℝ} (hq : 2 ≤ q)
    {C : ℝ} (hCpos : 0 < C) {x : ℕ → ℝ} (hxpos : ∀ i, 0 < x i)
    (hZ : (∏ s ∈ Finset.range (m - 1), ((1 - peelε q s) / peelε q s) ^ 2) ≤
      x 0 / x (L - 1))
    (hCge : x 0 ≤ C)
    (hcentral : q / 2 - 1 < C * x (L - 1)) :
    (∏ s ∈ Finset.range (m - 1), ((1 - peelε q s) / peelε q s) ^ 2) * (q / 2 - 1) ≤ C ^ 2 := by
  have hxlast : 0 < x (L - 1) := hxpos _
  have hZC : x 0 / x (L - 1) ≤ C / x (L - 1) :=
    div_le_div_of_nonneg_right hCge (le_of_lt hxlast)
  have hprodZ : (∏ s ∈ Finset.range (m - 1), ((1 - peelε q s) / peelε q s) ^ 2) ≤
      C / x (L - 1) := le_trans hZ hZC
  have hprodnonneg : 0 ≤ ∏ s ∈ Finset.range (m - 1), ((1 - peelε q s) / peelε q s) ^ 2 := by
    apply Finset.prod_nonneg
    intro s hs
    exact sq_nonneg _
  have hCdivpos : 0 < C / x (L - 1) := div_pos hCpos hxlast
  have hqpos : (0 : ℝ) < q := by linarith
  have hhalf : 0 ≤ q / 2 - 1 := by linarith
  have hmul := mul_le_mul hprodZ (le_of_lt hcentral) hhalf (le_of_lt hCdivpos)
  have heq : (C / x (L - 1)) * (C * x (L - 1)) = C ^ 2 := by
    field_simp [ne_of_gt hxlast]
  rw [heq] at hmul
  exact hmul

end Src.S_mo_108295

namespace Src.S_mo_108295

lemma product_bound {m : ℕ} (hm : 0 < m) {q : ℕ} (hq4 : 4 ≤ q)
    (hqbig : (8 : ℝ) * (5 : ℝ) ^ (m - 1) ≤ (q : ℝ)) :
    ((q : ℝ) ^ 2 / (16 * (25 : ℝ) ^ (m - 1))) ^ (m - 1) ≤
      ∏ s ∈ Finset.range (m - 1), ((1 - peelε (q : ℝ) s) / peelε (q : ℝ) s) ^ 2 := by
  let B : ℝ := 16 * (25 : ℝ) ^ (m - 1)
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 4) hq4)
  have hq4r : (4 : ℝ) ≤ q := by exact_mod_cast hq4
  have hBpos : 0 < B := by
    dsimp [B]
    positivity
  have hterm : ∀ s ∈ Finset.range (m - 1),
      (q : ℝ) ^ 2 / B ≤ ((1 - peelε (q : ℝ) s) / peelε (q : ℝ) s) ^ 2 := by
    intro s hs
    have hsm : s ≤ m - 1 := by
      have := Finset.mem_range.mp hs
      omega
    let ε := peelε (q : ℝ) s
    have hεpos : 0 < ε := by
      dsimp [ε, peelε]
      positivity
    have hεnonneg : 0 ≤ ε := le_of_lt hεpos
    have h1 : 1 + 4 / (q : ℝ) ≤ 2 := by
      have hdiv : 4 / (q : ℝ) ≤ 1 := by
        rw [div_le_one hqpos]
        exact hq4r
      linarith
    have h5 : (5 : ℝ) ^ s ≤ (5 : ℝ) ^ (m - 1) :=
      pow_le_pow_right₀ (by norm_num) hsm
    have hnum : (1 + 4 / (q : ℝ)) * (5 : ℝ) ^ s ≤ 2 * (5 : ℝ) ^ (m - 1) :=
      mul_le_mul h1 h5 (by positivity) (by norm_num)
    have hεle : ε ≤ 2 * (5 : ℝ) ^ (m - 1) / (q : ℝ) := by
      dsimp [ε, peelε]
      exact div_le_div_of_nonneg_right hnum (le_of_lt hqpos)
    have hfrac : 2 * (5 : ℝ) ^ (m - 1) / (q : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hqpos]
      have hbig := hqbig
      nlinarith
    have hεquarter : ε ≤ 1 / 4 := le_trans hεle hfrac
    have h1minus : (1 : ℝ) / 2 ≤ 1 - ε := by linarith
    have hratio : ((1 : ℝ) / 2) / ε ≤ (1 - ε) / ε :=
      div_le_div_of_nonneg_right h1minus hεnonneg
    have hρ : (((1 : ℝ) / 2) / ε) ^ 2 ≤ ((1 - ε) / ε) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hratio 2
    have hεsq : ε ^ 2 ≤ (2 * (5 : ℝ) ^ (m - 1) / (q : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hεnonneg hεle 2
    have h4ε : 4 * ε ^ 2 ≤ B / (q : ℝ) ^ 2 := by
      have hsquare : (2 * (5 : ℝ) ^ (m - 1) / (q : ℝ)) ^ 2 =
          4 * (25 : ℝ) ^ (m - 1) / (q : ℝ) ^ 2 := by
        rw [div_pow, mul_pow]
        have h25 : ((5 : ℝ) ^ (m - 1)) ^ 2 = (25 : ℝ) ^ (m - 1) := by
          calc
            ((5 : ℝ) ^ (m - 1)) ^ 2 = (5 : ℝ) ^ ((m - 1) * 2) := (pow_mul _ _ _).symm
            _ = (5 : ℝ) ^ (2 * (m - 1)) := by congr 1; ring
            _ = ((5 : ℝ) ^ 2) ^ (m - 1) := by rw [pow_mul]
            _ = (25 : ℝ) ^ (m - 1) := by norm_num
        rw [h25]
        ring
      rw [hsquare] at hεsq
      have h4 := mul_le_mul_of_nonneg_left hεsq (by norm_num : (0 : ℝ) ≤ 4)
      have hmul : 4 * (4 * (25 : ℝ) ^ (m - 1) / (q : ℝ) ^ 2) =
          16 * (25 : ℝ) ^ (m - 1) / (q : ℝ) ^ 2 := by ring
      rw [hmul] at h4
      dsimp [B]
      exact h4
    have hposA : 0 < 4 * ε ^ 2 := by positivity
    have hrecip := one_div_le_one_div_of_le hposA h4ε
    have hrecip' : (q : ℝ) ^ 2 / B ≤ 1 / (4 * ε ^ 2) := by
      have hrewrite : 1 / (B / (q : ℝ) ^ 2) = (q : ℝ) ^ 2 / B := by
        field_simp [ne_of_gt hBpos, ne_of_gt hqpos]
      rwa [hrewrite] at hrecip
    have hhalf : (((1 : ℝ) / 2) / ε) ^ 2 = 1 / (4 * ε ^ 2) := by
      field_simp [ne_of_gt hεpos]
      ring
    rw [hhalf] at hρ
    exact le_trans hrecip' hρ
  have hprod := Finset.prod_le_prod (f := fun _ : ℕ => (q : ℝ) ^ 2 / B)
    (g := fun s => ((1 - peelε (q : ℝ) s) / peelε (q : ℝ) s) ^ 2)
    (by intro s hs; exact div_nonneg (sq_nonneg _) (le_of_lt hBpos))
    hterm
  rwa [Finset.prod_const, Finset.card_range] at hprod

end Src.S_mo_108295

namespace Src.S_mo_108295

lemma grp_mono {L q n : ℕ} (hnpos : 0 < n) {i j : ℕ} (hij : i ≤ j) :
    grp L q n hnpos i ≤ grp L q n hnpos j := by
  apply Fin.le_def.mpr
  unfold grp
  exact min_le_min (Nat.add_le_add_left (Nat.mul_le_mul_right q hij) 2) le_rfl

lemma central_rinv_lt {L q n m : ℕ} (hq : 0 < q) (hn : n = 2 + L * q)
    (hnpos : 0 < n) (hm : 0 < m) (hL : L = 2 * m) {r : Fin n → ℝ} (hrpos : ∀ i, 0 < r i)
    (hreq : ∀ i, (tdeg L q n m i : ℝ) =
      ∑ j, (r i * r j) / (1 + r i * r j))
    (hdeg : Antitone (tdeg L q n m))
    {c0 : Fin n} (hc0 : rho L q n c0 = 0) {C : ℝ} (hC : r c0 = C)
    {x : ℕ → ℝ} (hx : ∀ j, j < L → r (grp L q n hnpos j) = x j)
    {i : ℕ} (hi : i < L) :
    (q : ℝ) * rinv (C * x i) < 2 := by
  have hsum := rinv_equation_central hq hn hnpos hrpos hreq hdeg hc0 hC hx
  have hposC : 0 < C := hC ▸ hrpos c0
  have hnonneg : ∀ j ∈ Finset.range L, 0 ≤ rinv (C * x j) := by
    intro j hj
    have hjL : j < L := Finset.mem_range.mp hj
    have hpos : 0 < x j := by
      rw [← hx j hjL]
      exact hrpos _
    exact le_of_lt (rinv_pos (by have := mul_pos hposC hpos; linarith))
  have hmem : i ∈ Finset.range L := Finset.mem_range.mpr hi
  have hterm := Finset.single_le_sum hnonneg hmem
  have hqnonneg : (0 : ℝ) ≤ q := le_of_lt (by exact_mod_cast hq)
  have hqterm := mul_le_mul_of_nonneg_left hterm hqnonneg
  have hposrinv : 0 < rinv (C * C) :=
    rinv_pos (by have := mul_pos hposC hposC; linarith)
  linarith [hsum, hqterm, hposrinv]

lemma peelε_lt_one {m : ℕ} (hm : 0 < m) {q : ℕ} (hq4 : 4 ≤ q)
    (hqbig : (8 : ℝ) * (5 : ℝ) ^ (m - 1) ≤ (q : ℝ))
    {s : ℕ} (hs : s < m - 1) :
    peelε (q : ℝ) s < 1 := by
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 4) hq4)
  have hq4r : (4 : ℝ) ≤ q := by exact_mod_cast hq4
  have hsm : s ≤ m - 1 := le_of_lt hs
  have h1 : 1 + 4 / (q : ℝ) ≤ 2 := by
    have hdiv : 4 / (q : ℝ) ≤ 1 := by
      rw [div_le_one hqpos]
      exact hq4r
    linarith
  have h5 : (5 : ℝ) ^ s ≤ (5 : ℝ) ^ (m - 1) :=
    pow_le_pow_right₀ (by norm_num) hsm
  have hnum : (1 + 4 / (q : ℝ)) * (5 : ℝ) ^ s ≤ 2 * (5 : ℝ) ^ (m - 1) :=
    mul_le_mul h1 h5 (by positivity) (by norm_num)
  have hεle : peelε (q : ℝ) s ≤ 2 * (5 : ℝ) ^ (m - 1) / (q : ℝ) := by
    dsimp [peelε]
    exact div_le_div_of_nonneg_right hnum (le_of_lt hqpos)
  have hfrac : 2 * (5 : ℝ) ^ (m - 1) / (q : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hqpos]
    nlinarith [hqbig]
  linarith

end Src.S_mo_108295

namespace Src.S_mo_108295

lemma exists_large_solution (c : ℝ) :
    ∃ (n : ℕ), 0 < n ∧
      ∃ (d : Fin n → ℕ) (r : Fin n → ℝ),
        Antitone d ∧
        (∀ i, 2 ≤ d i ∧ d i ≤ n - 1) ∧
        (∀ i, 0 < r i) ∧
        (∀ i, (d i : ℝ) = ∑ j, (r i * r j) / (1 + r i * r j)) ∧
        Even (∑ i, d i) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ n →
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), d i) <
            k * (k - 1) +
              ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), min (d i) k) ∧
        ∃ i, Real.rpow (n : ℝ) c < r i := by
  obtain ⟨K, hK⟩ := exists_nat_gt c
  let m := 2 * K + 2
  let L := 2 * m
  let B : ℝ := 16 * (25 : ℝ) ^ (m - 1)
  let D : ℝ := 4 * B ^ (m - 1)
  let B0 : ℝ := max (max D (8 * (5 : ℝ) ^ (m - 1))) (max ((L : ℝ) + 1) 4)
  obtain ⟨Q, hQ⟩ := exists_nat_gt B0
  let q := 2 * Q
  have hmpos : 0 < m := by dsimp [m]; omega
  have hL : L = 2 * m := rfl
  have hB0D : D ≤ B0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hB0H : 8 * (5 : ℝ) ^ (m - 1) ≤ B0 :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hB0L : (L : ℝ) + 1 ≤ B0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB04 : (4 : ℝ) ≤ B0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hQpos : 0 < Q := by
    have h4 : (4 : ℝ) < Q := lt_of_le_of_lt hB04 hQ
    exact_mod_cast (lt_trans (by norm_num : (0 : ℝ) < 4) h4)
  have hQq : (Q : ℝ) < (q : ℝ) := by
    dsimp [q]
    push_cast
    exact lt_two_mul_self (by exact_mod_cast hQpos)
  have hqD : D < (q : ℝ) := lt_trans (lt_of_le_of_lt hB0D hQ) hQq
  have hqbig : (8 : ℝ) * (5 : ℝ) ^ (m - 1) ≤ (q : ℝ) :=
    le_of_lt (lt_trans (lt_of_le_of_lt hB0H hQ) hQq)
  have hqL : (L : ℝ) + 1 ≤ (q : ℝ) :=
    le_of_lt (lt_trans (lt_of_le_of_lt hB0L hQ) hQq)
  have hq4 : 4 ≤ q := by
    have h4 : (4 : ℝ) < q := lt_trans (lt_of_le_of_lt hB04 hQ) hQq
    exact_mod_cast le_of_lt h4
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num : 0 < 4) hq4
  have hq4r : (4 : ℝ) ≤ q := by exact_mod_cast hq4
  have hq2r : (2 : ℝ) ≤ q := by linarith
  have hqe : Even q := ⟨Q, by dsimp [q]; ring⟩
  let n := 2 + L * q
  have hn : n = 2 + L * q := rfl
  have hnpos : 0 < n := by dsimp [n]; omega
  obtain ⟨r, hdeg, hdb, hrpos, hreq, hev, hEG⟩ :=
    family_solution hq0 hn hL hmpos hqe
  let c0 : Fin n := ⟨0, hnpos⟩
  let C := r c0
  let x : ℕ → ℝ := fun j => r (grp L q n hnpos j)
  have hc0 : rho L q n c0 = 0 := by simp [c0, rho]
  have hC : r c0 = C := rfl
  have hCpos : 0 < C := hrpos c0
  have hx : ∀ j, j < L → r (grp L q n hnpos j) = x j := fun j hj => rfl
  have hxpos : ∀ j, 0 < x j := fun j => hrpos _
  have hranti : Antitone r := r_antitone hnpos (tdeg L q n m) r hrpos hreq hdeg
  have hCge : x 0 ≤ C := by
    have hle : c0 ≤ grp L q n hnpos 0 := by
      apply Fin.le_def.mpr
      dsimp [c0, grp]
      exact Nat.zero_le _
    exact hranti hle
  have hcent : ∀ i, i < L → (q : ℝ) * rinv (C * x i) < 2 := by
    intro i hi
    exact central_rinv_lt hq0 hn hnpos hmpos hL hrpos hreq hdeg hc0 hC hx hi
  have hbase : ∀ i, i < L →
      2 * rinv (C * x i) + (q : ℝ) * ∑ j ∈ Finset.range L, rinv (x i * x j) =
        ((i + 1 : ℕ) : ℝ) * (q : ℝ) + (if i < m then (1 : ℝ) else 0) := by
    intro i hi
    exact rinv_equation_group hq0 hn hnpos hrpos hreq hdeg hc0 hC hx hi
  have hpeel := peel_all hmpos hL (by exact_mod_cast hq0 : (0 : ℝ) < q)
    hCpos hxpos hcent hbase
  have hbounds : ∀ s, s < m →
      rinv (x s * x (L - 2 - s)) ≤ peelε (q : ℝ) s ∧
        rfrac (x (L - 1 - s) * x (s + 1)) ≤ peelε (q : ℝ) s := by
    intro s hs
    exact (hpeel s hs).2
  have hε : ∀ s, s < m - 1 → peelε (q : ℝ) s < 1 :=
    fun s hs => peelε_lt_one hmpos hq4 hqbig hs
  have hmiddle : x m ≤ x (m - 1) := by
    have hle : grp L q n hnpos (m - 1) ≤ grp L q n hnpos m :=
      grp_mono hnpos (Nat.sub_le m 1)
    exact hranti hle
  have hZ := Z_range hmpos hL (by exact_mod_cast hq0 : (0 : ℝ) < q)
    hxpos hε hbounds hmiddle
  have hcentral := central_product_lt hq0 hn hnpos hmpos hL hrpos hreq hdeg hc0 hC hx
  have hCsq := C_sq_bound hmpos hL hq2r hCpos hxpos hZ hCge hcentral
  have hprod := product_bound hmpos hq4 hqbig
  have hqnonneg : (0 : ℝ) ≤ q := le_of_lt (by exact_mod_cast hq0)
  have hqhalf : 0 ≤ (q : ℝ) / 2 - 1 := by linarith
  have hA : ((q : ℝ) ^ 2 / B) ^ (m - 1) * ((q : ℝ) / 2 - 1) ≤ C ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hprod hqhalf
    exact le_trans hmul hCsq
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hDpos : 0 < D := by dsimp [D]; positivity
  -- Lower-bound the left side by a single power of q.
  have hexp : 2 * (m - 1) = 2 * m - 2 := by omega
  have hdiv : ((q : ℝ) ^ 2 / B) ^ (m - 1) = (q : ℝ) ^ (2 * m - 2) / B ^ (m - 1) := by
    rw [div_pow, ← pow_mul, hexp]
  have hhalf : (q : ℝ) / 4 ≤ (q : ℝ) / 2 - 1 := by linarith
  have hdivnonneg : 0 ≤ (q : ℝ) ^ (2 * m - 2) / B ^ (m - 1) :=
    div_nonneg (pow_nonneg hqnonneg _) (pow_nonneg (le_of_lt hBpos) _)
  have hmulhalf : (q : ℝ) ^ (2 * m - 2) / B ^ (m - 1) * ((q : ℝ) / 4) ≤
      (q : ℝ) ^ (2 * m - 2) / B ^ (m - 1) * ((q : ℝ) / 2 - 1) :=
    mul_le_mul_of_nonneg_left hhalf hdivnonneg
  have hexp2 : 2 * m - 1 = (2 * m - 2) + 1 := by omega
  have hsimp : (q : ℝ) ^ (2 * m - 2) / B ^ (m - 1) * ((q : ℝ) / 4) =
      (q : ℝ) ^ (2 * m - 1) / D := by
    rw [hexp2, pow_succ]
    dsimp [D]
    field_simp [ne_of_gt hBpos, ne_of_gt (by exact_mod_cast hq0 : (0 : ℝ) < q)]
  have hAlower : (q : ℝ) ^ (2 * m - 1) / D ≤
      ((q : ℝ) ^ 2 / B) ^ (m - 1) * ((q : ℝ) / 2 - 1) := by
    rw [hdiv]
    exact le_trans (le_of_eq hsimp.symm) hmulhalf
  have hfinalLower : (q : ℝ) ^ (2 * m - 1) / D ≤ C ^ 2 := le_trans hAlower hA
  have hexpK : 2 * m - 1 = 4 * K + 3 := by dsimp [m]; omega
  rw [hexpK] at hfinalLower
  -- Upper-bound the right side of the desired inequality.
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  have hcK : c ≤ (K : ℝ) := le_of_lt hK
  have hnpow : (n : ℝ) ^ c ≤ (n : ℝ) ^ (K : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hcK
  have hKcast : (n : ℝ) ^ (K : ℝ) = (n : ℝ) ^ K := Real.rpow_natCast n K
  have hnle : (n : ℝ) ≤ (q : ℝ) ^ 2 := by
    dsimp [n]
    push_cast
    have hL' : (L : ℝ) ≤ (q : ℝ) - 1 := by linarith [hqL]
    have hmul := mul_le_mul_of_nonneg_right hL' hqnonneg
    nlinarith [hmul, hq4r]
  have hnK : (n : ℝ) ^ K ≤ ((q : ℝ) ^ 2) ^ K :=
    pow_le_pow_left₀ (by positivity) hnle K
  have hq2K : ((q : ℝ) ^ 2) ^ K = (q : ℝ) ^ (2 * K) := by
    rw [← pow_mul]
  have hnc : (n : ℝ) ^ c ≤ (q : ℝ) ^ (2 * K) :=
    le_trans hnpow (le_trans (le_of_eq hKcast) (le_trans hnK (le_of_eq hq2K)))
  have hnc_nonneg : 0 ≤ (n : ℝ) ^ c :=
    le_of_lt (Real.rpow_pos_of_pos (by exact_mod_cast hnpos) c)
  have hnc_sq : ((n : ℝ) ^ c) ^ 2 ≤ ((q : ℝ) ^ (2 * K)) ^ 2 :=
    pow_le_pow_left₀ hnc_nonneg hnc 2
  have hq4K : ((q : ℝ) ^ (2 * K)) ^ 2 = (q : ℝ) ^ (4 * K) := by
    rw [← pow_mul]
    congr 1
    ring
  rw [hq4K] at hnc_sq
  have hq3 : (q : ℝ) ≤ (q : ℝ) ^ 3 := by
    have h2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ q)
    calc
      (q : ℝ) = (q : ℝ) * 1 := (mul_one (q : ℝ)).symm
      _ ≤ (q : ℝ) * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h2 hqnonneg
      _ = (q : ℝ) ^ 3 := by ring
  have hDq3 : D < (q : ℝ) ^ 3 := lt_of_lt_of_le hqD hq3
  have hq4Kpos : 0 < (q : ℝ) ^ (4 * K) := pow_pos (by exact_mod_cast hq0) _
  have hlt : (q : ℝ) ^ (4 * K) < (q : ℝ) ^ (4 * K + 3) / D := by
    rw [lt_div_iff₀ hDpos]
    have := mul_lt_mul_of_pos_left hDq3 hq4Kpos
    rwa [← pow_add] at this
  have h12 : ((n : ℝ) ^ c) ^ 2 < (q : ℝ) ^ (4 * K + 3) / D :=
    lt_of_le_of_lt hnc_sq hlt
  have hCgt_sq : ((n : ℝ) ^ c) ^ 2 < C ^ 2 := lt_of_lt_of_le h12 hfinalLower
  have habs := sq_lt_sq.mp hCgt_sq
  rw [abs_of_pos (Real.rpow_pos_of_pos (by exact_mod_cast hnpos) c), abs_of_pos hCpos] at habs
  refine ⟨n, hnpos, tdeg L q n m, r, hdeg, hdb, hrpos, hreq, hev, hEG, c0, ?_⟩
  exact habs

end Src.S_mo_108295

theorem Task.claim_fails : ¬ Src.S_mo_108295.Claim := by
  intro hclaim
  obtain ⟨c, hc⟩ := hclaim
  obtain ⟨n, hn, d, r, hant, hdb, hrp, hdeq, hev, hEG, i, hlarge⟩ :=
    Src.S_mo_108295.exists_large_solution c
  exact not_le_of_gt hlarge (hc n hn d r hant hdb hrp hdeq hev hEG i)

namespace Src.S_mo_108295

lemma admissible_of {n : ℕ} (d : Fin n → ℕ) (hant : Antitone d)
    (hdb : ∀ i, 2 ≤ d i ∧ d i ≤ n - 1) (hev : Even (∑ i : Fin n, d i))
    (hEG : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (∑ i ∈ (Finset.univ.filter (fun i : Fin n => i.val < k)), d i) <
        k * (k - 1) +
          (∑ i ∈ (Finset.univ.filter (fun i : Fin n => k ≤ i.val)), min (d i) k)) :
    OMA.S_mo_108295.Admissible d := by
  refine ⟨hdb, fun i j hij => hant hij, hev, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  exact hEG k h1 h2

lemma isSolution_of {n : ℕ} (d : Fin n → ℕ) (r : Fin n → ℝ) (hrp : ∀ i, 0 < r i)
    (hdeq : ∀ i, (d i : ℝ) = ∑ j : Fin n, (r i * r j) / (1 + r i * r j)) :
    OMA.S_mo_108295.IsSolution d r :=
  ⟨hrp, hdeq⟩

end Src.S_mo_108295

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_108295.main) := by
  rintro ⟨c, hc⟩
  apply Task.claim_fails
  refine ⟨c, fun n _ d r hant hdb hrp hdeq hev hEG i => ?_⟩
  exact hc n d r (Src.S_mo_108295.admissible_of d hant hdb hev hEG)
    (Src.S_mo_108295.isSolution_of d r hrp hdeq) i
