import OMAStatements.S_mo_204138

namespace OMA.S_mo_204138
open Polynomial Polynomial.Chebyshev Set
open scoped BigOperators

lemma finiteTest {I J : Set ℝ} {P : Set ℝ → Prop} {d m : ℕ}
    (H : UniformDegree I J P d) (v : Fin m → ℝ)
    (hv : ∀ i, v i ∈ I) (hp : P (Set.range v)) :
    ∃ h : Polynomial ℝ, h.natDegree ≤ d ∧ h.eval 0 = 0 ∧ ∀ i, h.eval (v i) ∈ J := by
  classical
  let b (i : Fin m) (j : Fin m) : ℝ := if j = i then 1 else 0
  let Q : Set (Fin m → ℝ) := {x | ∀ j, x j = 0 ∨ x j = 1}
  let S₁ := Set.range b
  let S₀ := Q \ S₁
  have hsub : S₁ ⊆ Q := by
    rintro _ ⟨i, rfl⟩
    intro j
    by_cases hj : j = i <;> simp [b, hj]
  have hu : S₀ ∪ S₁ = Q := Set.sdiff_union_of_subset hsub
  have hd : Disjoint S₀ S₁ := Set.disjoint_sdiff_left
  let f : MvPolynomial (Fin m) ℝ := ∑ i, MvPolynomial.C (v i) * MvPolynomial.X i *
    ∏ j ∈ Finset.univ.erase i, (1 - MvPolynomial.X j)
  have ev (x : Fin m → ℝ) : MvPolynomial.eval x f =
      ∑ i, v i * x i * ∏ j ∈ Finset.univ.erase i, (1 - x j) := by simp [f]
  have hb (i : Fin m) : MvPolynomial.eval (b i) f = v i := by
    rw [ev, Finset.sum_eq_single i]
    · have hprod : (∏ j ∈ Finset.univ.erase i, (1 - b i j)) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        simp [b, (Finset.mem_erase.mp hj).1]
      simp [hprod, b]
    · intro j _ hj
      simp [b, hj]
    · simp
  have hz (x : Fin m → ℝ) (hx : x ∈ S₀) : MvPolynomial.eval x f = 0 := by
    rw [ev]
    apply Finset.sum_eq_zero
    intro i _
    rcases hx.1 i with hi | hi
    · simp [hi]
    · have hne : x ≠ b i := fun h => hx.2 ⟨i, h.symm⟩
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have hji : j ≠ i := by rintro rfl; exact hj (by simp [b, hi])
      have hxj : x j = 1 := (hx.1 j).resolve_left (by simpa [b, hji] using hj)
      have hprod : (∏ j ∈ Finset.univ.erase i, (1 - x j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩) (by simp [hxj])
      simp [hprod]
  have hr : (fun x => MvPolynomial.eval x f) '' S₁ = Set.range v := by
    ext y
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (hb i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨b i, ⟨i, rfl⟩, hb i⟩
  obtain ⟨h, hdeg, hzero, hout⟩ := H m S₀ S₁ hu hd f hz (by
    rintro _ ⟨i, rfl⟩; simpa only [hb] using hv i) (hr.symm ▸ hp)
  have hm : (fun _ : Fin m => (0 : ℝ)) ∈ S₀ := by
    refine ⟨fun _ => Or.inl rfl, ?_⟩
    rintro ⟨i, hi⟩
    have := congrFun hi i
    simp [b] at this
  refine ⟨h, hdeg, ?_, fun i => ?_⟩
  · simpa only [hz _ hm] using hzero _ hm
  · simpa only [hb i] using hout (show b i ∈ S₁ from ⟨i, rfl⟩)

lemma uniformOfMaps {I J : Set ℝ} {P : Set ℝ → Prop} {d : ℕ}
    (p : Polynomial ℝ) (hp : p.natDegree ≤ d) (hz : p.eval 0 = 0)
    (hm : Set.MapsTo p.eval I J) : UniformDegree I J P d := by
  intro n S₀ S₁ _ _ f F hf hF _
  exact ⟨p, hp, fun x hx => (congrArg p.eval (hf x hx)).trans hz, fun x hx => hm (hF hx)⟩

lemma nodeBound {d : ℕ} {p : Polynomial ℝ} (hp : p.natDegree ≤ d)
    (hn : ∀ i ≤ d, |p.eval (node d i)| ≤ 1)
    {x : ℝ} (hx : 1 ≤ x) : p.eval x ≤ (T ℝ (d : ℤ)).eval x := by
  let s := Finset.range (d + 1)
  let D (i : ℕ) := ∏ j ∈ s.erase i, (node d i - node d j)
  let A (i : ℕ) := ∏ j ∈ s.erase i, (x - node d j)
  have aux (q : Polynomial ℝ) (hq : q.natDegree ≤ d) :
      q.eval x = ∑ i ∈ s, q.eval (node d i) / D i * A i := by
    have hlt : q.degree < (s.card : WithBot ℕ) := by
      rw [show s.card = d + 1 by simp [s]]
      exact q.degree_le_natDegree.trans_lt (by exact_mod_cast (show q.natDegree < d + 1 by omega))
    nth_rewrite 1 [Lagrange.eq_interpolate (strictAntiOn_node d).injOn hlt]
    rw [Lagrange.interpolate_eq_sum]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X, D, A, s]
  rw [aux p hp, aux (T ℝ d) (by simp)]
  apply Finset.sum_le_sum
  intro i hi
  have hid : i ≤ d := Finset.mem_range_succ_iff.mp hi
  rw [eval_T_real_node (Finset.mem_Iic.mpr hid)]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun j _ => sub_nonneg.mpr
    ((node_mem_Icc (n := d) (i := j)).2.trans hx))
  have hs : 0 ≤ (-1 : ℝ) ^ i * (D i)⁻¹ := by
    have he := inv_pos.mpr (zero_lt_prod_node_sub_node hid)
    simpa only [mul_inv, ← inv_pow, inv_neg_one, s, D] using he.le
  have ha : (-1 : ℝ) ^ i * p.eval (node d i) ≤ 1 := by
    apply le_of_abs_le
    simpa only [abs_mul, abs_neg_one_pow, one_mul] using hn i hid
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc
    p.eval (node d i) * (D i)⁻¹ =
        ((-1 : ℝ) ^ i * p.eval (node d i)) * ((-1 : ℝ) ^ i * (D i)⁻¹) := by
      rw [mul_mul_mul_comm, ← mul_pow]
      simp
    _ ≤ 1 * ((-1 : ℝ) ^ i * (D i)⁻¹) := mul_le_mul_of_nonneg_right ha hs
    _ = _ := one_mul _

lemma affineCompDegree (p : Polynomial ℝ) (a b c k : ℝ) :
    (C a - C b * p.comp (C c - C k * X)).natDegree ≤ p.natDegree := by
  have ha : (C c - C k * X).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le k X).trans (by simp))
  apply (natDegree_sub_le _ _).trans
  refine max_le (by simp) ((natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_))
  simpa using Nat.mul_le_mul_left p.natDegree ha

lemma forwardExact {e B : ℝ} (he : 0 < e) (he₁ : e < 1) (hB : 1 < B) (d : ℕ) :
    UniformDegree (Icc (1 - e) (1 + e)) (Icc 1 B) Set.Nontrivial d ↔
      (B + 1) / (B - 1) ≤ (T ℝ (d : ℤ)).eval (1 / e) := by
  have hden : 0 < B - 1 := by linarith
  constructor
  · intro H
    let u (i : Fin (d + 2)) : ℝ := if i.val = d + 1 then -1 else node d i.val
    let v (i : Fin (d + 2)) : ℝ := 1 - e * u i
    let last : Fin (d + 2) := ⟨d + 1, by omega⟩
    have hv₀ : v 0 = 1 - e := by simp [v, u, node_eq_one]
    have hvl : v last = 1 + e := by simp [v, u, last, sub_eq_add_neg]
    have hv (i : Fin (d + 2)) : v i ∈ Icc (1 - e) (1 + e) := by
      have hu : u i ∈ Icc (-1 : ℝ) 1 := by
        by_cases h : i.val = d + 1
        · simp [u, h]
        · simpa only [u, if_neg h] using (node_mem_Icc (n := d) (i := i.val))
      exact ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
    have hnt : (Set.range v).Nontrivial := by
      refine ⟨v 0, ⟨0, rfl⟩, v last, ⟨last, rfl⟩, ?_⟩
      rw [hv₀, hvl]
      exact ne_of_lt (by linarith)
    obtain ⟨h, hd, hzero, hh⟩ := finiteTest H v hv hnt
    let p : Polynomial ℝ := C ((B + 1) / (B - 1)) - C (2 / (B - 1)) * h.comp (C 1 - C e * X)
    have hp : p.natDegree ≤ d := (affineCompDegree ..).trans hd
    have ev (x : ℝ) : p.eval x = (B + 1 - 2 * h.eval (1 - e * x)) / (B - 1) := by
      simp [p, eval_comp]
      ring
    have hz : p.eval (1 / e) = (B + 1) / (B - 1) := by
      rw [ev, show 1 - e * (1 / e) = 0 by field_simp; ring, hzero]
      ring
    rw [← hz]
    apply nodeBound hp _ ((le_div_iff₀ he).mpr (by linarith))
    intro i hi
    have hh' := hh ⟨i, by omega⟩
    have hnode : v ⟨i, by omega⟩ = 1 - e * node d i := by
      simp [v, u, show i ≠ d + 1 by omega]
    rw [hnode] at hh'
    rw [ev, abs_le]
    exact ⟨(le_div_iff₀ hden).mpr (by linarith [hh'.2]),
      (div_le_iff₀ hden).mpr (by linarith [hh'.1])⟩
  · intro H
    let q := T ℝ (d : ℤ)
    let t := q.eval (1 / e)
    have ht : 0 < t := lt_of_lt_of_le (by positivity) H
    let k := ((B + 1) / 2) / t
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have hk' : k ≤ (B - 1) / 2 := by
      change (B + 1) / (B - 1) ≤ t at H
      have hc := (div_le_iff₀ hden).mp H
      apply (div_le_iff₀ ht).mpr
      nlinarith
    let p : Polynomial ℝ := C ((B + 1) / 2) - C k * q.comp (C (1 / e) - C (1 / e) * X)
    have hp : p.natDegree ≤ d := (affineCompDegree ..).trans (by simp [q])
    have ev (x : ℝ) : p.eval x = (B + 1) / 2 - k * q.eval ((1 - x) / e) := by
      simp only [p, eval_sub, eval_mul, eval_C, eval_comp, eval_X]
      rw [show 1 / e - 1 / e * x = (1 - x) / e by ring]
    refine uniformOfMaps p hp ?_ ?_
    · rw [ev, sub_zero]
      change (B + 1) / 2 - k * t = 0
      dsimp [k]
      field_simp
      ring
    · intro x hx
      have hx' : |(1 - x) / e| ≤ 1 := by
        rw [abs_le]
        exact ⟨(le_div_iff₀ he).mpr (by linarith [hx.2]),
          (div_le_iff₀ he).mpr (by linarith [hx.1])⟩
      have hq : |q.eval ((1 - x) / e)| ≤ 1 := abs_eval_T_real_le_one (d : ℤ) hx'
      obtain ⟨hl, hr⟩ := abs_le.mp hq
      have hl' := mul_le_mul_of_nonneg_left hl hk
      have hr' := mul_le_mul_of_nonneg_left hr hk
      change p.eval x ∈ Icc 1 B
      rw [ev]
      exact ⟨by linarith, by linarith⟩

lemma reverseExact {e B : ℝ} (he : 1 / 2 ≤ e) (he₁ : e < 1)
    (hB : 1 < B) (hB₉ : B ≤ 9) (d : ℕ) :
    UniformDegree (Icc 1 B) (Icc (1 - e) (1 + e)) (fun _ => True) d ↔
      1 ≤ d ∧ ((B - 1) / (B + 1) ≤ e ∨ 2 ≤ d) := by
  have hsum : 0 < B + 1 := by linarith
  constructor
  · intro H
    by_cases h₂ : 2 ≤ d
    · exact ⟨by omega, Or.inr h₂⟩
    let v : Fin 2 → ℝ := ![1, B]
    have hv (i : Fin 2) : v i ∈ Icc 1 B := by fin_cases i <;> simp [v, hB.le]
    obtain ⟨p, hd, hp₀, hp⟩ := finiteTest H v hv trivial
    have ha : p.coeff 0 = 0 := by simpa only [coeff_zero_eq_eval_zero] using hp₀
    have hlin : p = C (p.coeff 1) * X := by
      simpa [Finset.sum_range_succ, ha] using p.as_sum_range_C_mul_X_pow' (n := 2) (by omega)
    have hleft : 1 - e ≤ p.coeff 1 := by
      have h := (hp 0).1
      rw [show v 0 = 1 by rfl, hlin] at h
      simpa using h
    have hright : p.coeff 1 * B ≤ 1 + e := by
      have h := (hp 1).2
      rw [show v 1 = B by rfl, hlin] at h
      simpa using h
    have hne : p.coeff 1 ≠ 0 := by linarith
    have hdeg : p.natDegree = 1 := by
      calc
        p.natDegree = (C (p.coeff 1) * X).natDegree := congrArg natDegree hlin
        _ = 1 := natDegree_C_mul_X _ hne
    refine ⟨by omega, Or.inl ((div_le_iff₀ hsum).mpr ?_)⟩
    have hc := mul_le_mul_of_nonneg_right hleft (show 0 ≤ B by linarith)
    linarith
  · rintro ⟨hd, h | h⟩
    · let c := 2 / (B + 1)
      have hc : 0 ≤ c := by dsimp [c]; positivity
      have hid : c * B = 2 - c := by
        dsimp [c]
        field_simp
        ring
      have hlo : 1 - e ≤ c := by
        have hh := (div_le_iff₀ hsum).mp h
        apply (le_div_iff₀ hsum).mpr
        linarith
      refine uniformOfMaps (C c * X) ((natDegree_C_mul_le c X).trans (by simpa using hd)) (by simp) ?_
      intro x hx
      simp only [eval_mul, eval_C, eval_X]
      have h₁ := mul_le_mul_of_nonneg_left hx.1 hc
      have h₂ := mul_le_mul_of_nonneg_left hx.2 hc
      exact ⟨by linarith, by linarith⟩
    · let p : Polynomial ℝ := C (1 / 17) * (X * (C 10 - X))
      have hdeg : p.natDegree ≤ 2 := by dsimp [p]; compute_degree
      refine uniformOfMaps p (hdeg.trans h) (by simp [p]) ?_
      intro x hx
      have hlo := mul_nonneg (show 0 ≤ x - 1 by linarith [hx.1]) (show 0 ≤ 9 - x by linarith [hx.2])
      have hhi := sq_nonneg (x - 5)
      simp only [p, eval_mul, eval_C, eval_X, eval_sub]
      exact ⟨by nlinarith, by nlinarith⟩

end OMA.S_mo_204138

theorem OMA.solution : type_of% @OMA.S_mo_204138.main := by
  intro e he d
  dsimp only
  have hlow := he.1
  have hupp := he.2
  change 1 / 2 ≤ e at hlow
  change e < 1 at hupp
  let B : ℝ := ((1 + e) / (3 * e - 1)) ^ 2
  have hpos : 0 < 3 * e - 1 := by linarith
  have hr : 1 < (1 + e) / (3 * e - 1) := (lt_div_iff₀ hpos).mpr (by linarith)
  have hs : (1 + e) / (3 * e - 1) ≤ 3 := (div_le_iff₀ hpos).mpr (by linarith)
  have hB : 1 < B := by dsimp [B]; nlinarith [sq_nonneg ((1 + e) / (3 * e - 1) - 1)]
  have hB₉ : B ≤ 9 := by
    dsimp [B]
    nlinarith [mul_nonneg (show 0 ≤ 3 - (1 + e) / (3 * e - 1) by linarith)
      (show 0 ≤ 3 + (1 + e) / (3 * e - 1) by linarith)]
  exact ⟨OMA.S_mo_204138.forwardExact (by linarith) hupp hB d,
    OMA.S_mo_204138.reverseExact hlow hupp hB hB₉ d⟩