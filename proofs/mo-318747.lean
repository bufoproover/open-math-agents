import OMAStatements.S_mo_318747

namespace OMA.S_mo_318747

open scoped RealInnerProductSpace

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem card_bound_fibers {α β : Type*} (S : Set α) (T : Set β) (hS : S.Finite) (hT : T.Finite)
    (f : α → β) (hf : Set.MapsTo f S T) (B : ℝ)
    (hb : ∀ b ∈ T, (({x ∈ S | f x = b} : Set α).ncard : ℝ) ≤ B) :
    (S.ncard : ℝ) ≤ T.ncard * B := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := hS.toFinset) (t := hT.toFinset) (f := f)
    (by simpa using hf)
  rw [Set.ncard_eq_toFinset_card S hS, Set.ncard_eq_toFinset_card T hT, h, Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro b hb'
  have hEq : ↑(hS.toFinset.filter (fun x => f x = b)) = ({x ∈ S | f x = b} : Set α) := by ext x; simp
  rw [← Set.ncard_coe_finset, hEq]
  exact hb b (by simpa using hb')

theorem int_card_interval (a b : ℤ) : (Set.Icc a b).ncard = (b+1-a).toNat := by
  classical
  rw [Set.ncard_eq_toFinset_card _ (Set.finite_Icc _ _)]
  have h : (Set.finite_Icc a b).toFinset = Finset.Icc a b := by ext z; simp
  rw [h, Int.card_Icc]

theorem succ_exp (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ]; omega

theorem div_pow_bnd (m n : ℕ) (hm : 0 < m) (hn : n ≠ 0) :
    n.divisors.card ^ m ≤ ((m ^ m) ^ (2 ^ m)) * n := by
  classical
  let W (p : ℕ) := if p < 2 ^ m then m ^ m else 1
  have hf (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p + 1) ^ m ≤ W p * p ^ n.factorization p := by
    let e := n.factorization p
    change (e + 1) ^ m ≤ W p * p ^ e
    by_cases h : p < 2 ^ m
    · rw [show W p = m ^ m by simp [W, h]]
      have he : e + 1 ≤ (e / m + 1) * m := by
        have ha := Nat.mod_add_div e m
        have hb := Nat.mod_lt e hm
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (e / m) m]
        omega
      have ha := Nat.pow_le_pow_left (show e + 1 ≤ m * 2 ^ (e / m) by
        calc
          _ ≤ (e / m + 1) * m := he
          _ ≤ 2 ^ (e / m) * m := Nat.mul_le_mul_right _ (succ_exp _)
          _ = _ := Nat.mul_comm _ _) m
      rw [mul_pow, ← pow_mul] at ha
      refine ha.trans (Nat.mul_le_mul_left _ ?_)
      calc
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)
        _ ≤ p ^ e := Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _
    · rw [show W p = 1 by simp [W, h], one_mul]
      calc
        _ ≤ (2 ^ e) ^ m := Nat.pow_le_pow_left (succ_exp _) _
        _ = (2 ^ m) ^ e := by simp only [← pow_mul, Nat.mul_comm e m]
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have hw : ∏ p ∈ n.primeFactors, W p ≤ (m ^ m) ^ (2 ^ m) := by
    rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p < 2 ^ m) W]
    have h1 : ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < 2 ^ m), W p = 1 :=
      Finset.prod_eq_one (fun p hp => by simp [W, (Finset.mem_filter.mp hp).2])
    have h2 : ∏ p ∈ n.primeFactors.filter (fun p => p < 2 ^ m), W p =
        (m ^ m) ^ (n.primeFactors.filter (fun p => p < 2 ^ m)).card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl (fun p hp => by simp [W, (Finset.mem_filter.mp hp).2])
    rw [h1, h2, mul_one]
    apply Nat.pow_le_pow_right (by positivity)
    calc
      _ ≤ (Finset.range (2 ^ m)).card := Finset.card_le_card (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      _ = _ := Finset.card_range _
  rw [Nat.card_divisors hn, ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, W p * p ^ n.factorization p := Finset.prod_le_prod' hf
    _ ≤ _ := by rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]; exact Nat.mul_le_mul_right _ hw

theorem div_bound (δ : ℝ) (hδ : 0 < δ) : ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ A * (n:ℝ)^δ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/δ)
  have hm0 : (0:ℝ) < m := (by positivity : 0 < 1/δ).trans hm
  have hmN : 0 < m := by exact_mod_cast hm0
  let B : ℕ := (m ^ m) ^ (2 ^ m)
  have hBN : 0 < B := by dsimp [B]; positivity
  have hB : (0:ℝ) < B := by exact_mod_cast hBN
  refine ⟨(B:ℝ)^(1/(m:ℝ)), by positivity, ?_⟩
  intro n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h : (n.divisors.card : ℝ)^m ≤ (B:ℝ)*(n:ℝ) := by
    exact_mod_cast div_pow_bnd m n hmN hn
  have h' := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) m) h (show 0 ≤ 1/(m:ℝ) by positivity)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _), mul_one_div_cancel hm0.ne', Real.rpow_one,
    Real.mul_rpow hB.le (by positivity)] at h'
  have hmd : 1/(m:ℝ) ≤ δ := (div_le_iff₀ hm0).mpr (by
    have := (div_lt_iff₀ hδ).mp hm
    linarith)
  exact h'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hmd) (by positivity))

def norm_sols (d n : ℕ) : Set (ℤ × ℤ) := {z | z.1^2+(d:ℤ)*z.2^2 = n}

theorem norm_sols_finite {d n : ℕ} (hd : 0 < d) : (norm_sols d n).Finite := by
  refine ((Set.finite_Icc (a := -(n : ℤ)) (b := n)).prod
    (Set.finite_Icc (a := -(n : ℤ)) (b := n))).subset ?_
  rintro ⟨x,y⟩ (h : x^2+(d:ℤ)*y^2 = n)
  have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have ha := mul_le_mul_of_nonneg_right hd' (sq_nonneg y)
  simp only [Set.mem_prod, Set.mem_Icc, one_mul] at ha ⊢
  have hx : x^2 ≤ n := by nlinarith
  have hy : y^2 ≤ n := by nlinarith
  have (z : ℤ) (hz : z^2 ≤ (n:ℤ)) : -(n : ℤ) ≤ z ∧ z ≤ n := by
    have hzz (z : ℤ) (hz' : 1 ≤ z) : z ≤ z^2 := by nlinarith [mul_nonneg (show 0 ≤ z - 1 by omega) (show 0 ≤ z by omega)]
    constructor
    · by_contra! H
      have h1 := hzz (-z) (by omega)
      rw [neg_sq] at h1
      omega
    · by_contra! H
      have h1 := hzz z (by omega)
      omega
  exact ⟨this x hx, this y hy⟩

theorem gcd_test (a b : ℤ) (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → ¬ (p : ℤ) ∣ b) : a.gcd b = 1 := by
  by_contra H
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd H
  have hg := Int.natCast_dvd_natCast.mpr hd
  exact h p hp (hg.trans (Int.gcd_dvd_left a b)) (hg.trans (Int.gcd_dvd_right a b))

theorem prim_root {x y : ℤ} {n d : ℕ} (h : x^2 + (d:ℤ)*y^2 = n) (hp : x.gcd y = 1) :
    ∃ r : ℤ, (n : ℤ) ∣ r*y-x ∧ (n : ℤ) ∣ r^2+(d:ℤ) := by
  have hc : (n : ℤ).gcd y = 1 := gcd_test _ _ (by
    intro p pp pn py
    have hpp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
    have px2 : (p:ℤ) ∣ x ^ 2 := by
      have H := Int.dvd_sub pn (show (p : ℤ) ∣ (d:ℤ)*y^2 from dvd_mul_of_dvd_right (py.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _)
      rwa [← h, add_sub_cancel_right] at H
    have px : (p : ℤ) ∣ x := hpp.dvd_of_dvd_pow px2
    have H := Int.dvd_gcd px py
    rw [hp] at H
    exact pp.not_dvd_one (by exact_mod_cast H))
  let w := (n:ℤ).gcdB y
  let v := (n:ℤ).gcdA y
  have hb : (n:ℤ)*v+y*w = 1 := by simpa [v, w, hc] using (Int.gcd_eq_gcd_ab (n:ℤ) y).symm
  let r := w*x
  have hr : (n:ℤ) ∣ r*y-x := ⟨-v*x, by dsimp [r]; linear_combination x * hb⟩
  refine ⟨r, hr, ?_⟩
  have hy : (n:ℤ) ∣ y*(y*(r^2+(d:ℤ))) := by
    have hh := dvd_mul_of_dvd_left hr (r*y+x)
    have hh' : (n:ℤ) ∣ x^2+(d:ℤ)*y^2 := h ▸ dvd_refl _
    exact (show (r*y-x)*(r*y+x)+(x^2+(d:ℤ)*y^2) = y*(y*(r^2+(d:ℤ))) by ring) ▸ dvd_add hh hh'
  exact Int.dvd_of_dvd_mul_right_of_gcd_one (Int.dvd_of_dvd_mul_right_of_gcd_one hy hc) hc

theorem split_dvd {n : ℕ} {x y : ℤ} (hn : n ≠ 0) (h : (n:ℤ) ∣ x*y) :
    ((n / (n:ℤ).gcd x : ℕ) : ℤ) ∣ y := by
  have hd : (n:ℤ).gcd x ∣ n := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _)
  have hprod : ((n / (n:ℤ).gcd x : ℕ) : ℤ) * ((n:ℤ).gcd x : ℤ) = (n:ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  obtain ⟨t, ht⟩ := h
  have hz := Int.gcd_eq_gcd_ab (n:ℤ) x
  let q := (n:ℤ).gcdA x * y + (n:ℤ).gcdB x * t
  refine ⟨q, ?_⟩
  have hh : ((n:ℤ).gcd x : ℤ) * y = (n:ℤ) * q := by
    dsimp [q]
    linear_combination y * hz + (n:ℤ).gcdB x * ht
  have h0 : (n:ℤ).gcd x ≠ 0 := (Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast hn)).ne'
  apply mul_left_cancel₀ (show ((n:ℤ).gcd x : ℤ) ≠ 0 by exact_mod_cast h0)
  calc
    _ = (n:ℤ) * q := hh
    _ = _ := by linear_combination -q * hprod

theorem same_class {n d : ℕ} (hn : n ≠ 0) (hd : ∀ p : ℕ, p.Prime → ¬ p^2 ∣ d)
    {r₀ r s : ℤ} (h₀ : (n:ℤ) ∣ r₀^2 + (d:ℤ)) (hr : (n:ℤ) ∣ r^2 + (d:ℤ))
    (hs : (n:ℤ) ∣ s^2 + (d:ℤ)) (he : (n:ℤ).gcd (r-r₀) = (n:ℤ).gcd (s-r₀)) :
    (n:ℤ) ∣ 2*(r-s) := by
  let a := (n:ℤ).gcd (r-r₀)
  let b := n / a
  have ha : a ∣ n := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _)
  have hab : b * a = n := Nat.div_mul_cancel ha
  have har : (a:ℤ) ∣ r-r₀ := Int.gcd_dvd_right _ _
  have has : (a:ℤ) ∣ s-r₀ := by
    dsimp [a]
    rw [he]
    exact Int.gcd_dvd_right _ _
  have hbr : (b:ℤ) ∣ r+r₀ := by
    apply split_dvd hn (x := r-r₀)
    convert Int.dvd_sub hr h₀ using 1
    ring
  have hbs : (b:ℤ) ∣ s+r₀ := by
    dsimp [b, a]
    rw [he]
    apply split_dvd hn (x := s-r₀)
    convert Int.dvd_sub hs h₀ using 1
    ring
  let g := a.gcd b
  have ga : (g:ℤ) ∣ (a:ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have gb : (g:ℤ) ∣ (b:ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have g2r : (g:ℤ) ∣ 2*r₀ := by
    convert Int.dvd_sub (gb.trans hbr) (ga.trans har) using 1
    ring
  have gc : (g:ℤ).gcd r₀ = 1 := gcd_test _ _ (by
    intro p pp pg pr
    have pn : (p:ℤ)^2 ∣ (n:ℤ) := by
      rw [← hab, Nat.cast_mul, pow_two]
      exact mul_dvd_mul (pg.trans gb) (pg.trans ga)
    have pd := Int.dvd_sub (pn.trans h₀) (pow_dvd_pow_of_dvd pr 2)
    have pd' : (p:ℤ)^2 ∣ (d:ℤ) := by rwa [add_sub_cancel_left] at pd
    exact hd p pp (by exact_mod_cast pd'))
  have g2 : (g:ℤ) ∣ 2 := Int.dvd_of_dvd_mul_left_of_gcd_one g2r gc
  have hal : a ∣ (r-s).natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (by
    convert Int.dvd_sub har has using 1
    ring))
  have hbl : b ∣ (r-s).natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (by
    convert Int.dvd_sub hbr hbs using 1
    ring))
  have hg : g ∣ 2 := by exact_mod_cast g2
  have h : n ∣ 2 * (r-s).natAbs := by
    rw [← hab, Nat.mul_comm b a, ← Nat.gcd_mul_lcm]
    exact mul_dvd_mul hg (Nat.lcm_dvd hal hbl)
  apply Int.dvd_natAbs.mp
  apply Int.natCast_dvd_natCast.mpr
  rw [Int.natAbs_mul]
  exact h

theorem norm_fiber {d n : ℕ} (hd : 0 < d) (hn : n ≠ 0) (S : Set (ℤ × ℤ))
    (hS : S ⊆ norm_sols d n)
    (H : ∀ u ∈ S, ∀ v ∈ S, (n:ℤ) ∣ 2*(u.1*v.2-u.2*v.1)) : S.ncard ≤ 10 := by
  classical
  by_cases h : S.Nonempty
  · obtain ⟨v,hv⟩ := h
    let det (u : ℤ × ℤ) := u.1*v.2-u.2*v.1
    let dot (u : ℤ × ℤ) := u.1*v.1+(d:ℤ)*u.2*v.2
    let f (u : ℤ × ℤ) : ℤ × Bool := (2 * det u / n, decide (0 ≤ dot u))
    have ident (u) (hu : u ∈ S) : (dot u)^2 + (d:ℤ)*(det u)^2 = (n:ℤ)^2 := by
      calc
        _ = (u.1^2+(d:ℤ)*u.2^2)*(v.1^2+(d:ℤ)*v.2^2) := by dsimp [det,dot]; ring
        _ = _ := by rw [show _ = (n:ℤ) from hS hu, show _ = (n:ℤ) from hS hv, pow_two]
    have hquot (u) (hu : u ∈ S) : (f u).1 * (n:ℤ) = 2 * det u := Int.ediv_mul_cancel (H u hu v hv)
    have hf (u) (hu : u ∈ S) : f u ∈ (Set.Icc (-2 : ℤ) 2) ×ˢ (Set.univ : Set Bool) := by
      have hdn : (1:ℤ) ≤ d := by exact_mod_cast hd
      have hn' : (0:ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hdet : (det u)^2 ≤ (n:ℤ)^2 := by
        have := mul_le_mul_of_nonneg_right hdn (sq_nonneg (det u))
        nlinarith [ident u hu, sq_nonneg (dot u)]
      have ha : |det u| ≤ (n:ℤ) := by
        by_contra! Ha
        have hx := mul_pos (show 0 < |det u| - (n:ℤ) by omega) (show 0 < |det u| + (n:ℤ) by omega)
        have hs : |det u|^2 = (det u)^2 := sq_abs _
        nlinarith
      have h := abs_le.mp ha
      simp only [Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true]
      constructor
      · by_contra! hc
        have hh := mul_lt_mul_of_pos_right hc hn'
        rw [hquot u hu] at hh
        linarith [h.1]
      · by_contra! hc
        have hh := mul_lt_mul_of_pos_right hc hn'
        rw [hquot u hu] at hh
        linarith [h.2]
    have hinj : Set.InjOn f S := by
      intro u hu w hw hfw
      have Hdet : det u = det w := by
        have h := congrArg Prod.fst hfw
        have hx := congrArg (fun x : ℤ => x * (n:ℤ)) h
        rw [hquot u hu, hquot w hw] at hx
        omega
      have Hsign : 0 ≤ dot u ↔ 0 ≤ dot w := by simpa [f] using congrArg Prod.snd hfw
      have Hdot : dot u = dot w := by
        have he : (dot u)^2 = (dot w)^2 := by have hh := ident u hu; rw [Hdet] at hh; linarith [ident w hw]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with heq | heq
        · exact heq
        · by_cases hh : 0 ≤ dot u
          · linarith [Hsign.mp hh]
          · linarith [show ¬ 0 ≤ dot w from fun h => hh (Hsign.mpr h)]
      have Hv : v.1^2+(d:ℤ)*v.2^2 = n := hS hv
      have h₁ : (n:ℤ)*(u.1-w.1) = 0 := by
        dsimp [det,dot] at Hdet Hdot
        linear_combination v.1 * Hdot + (d:ℤ)*v.2 * Hdet - (u.1-w.1) * Hv
      have h₂ : (n:ℤ)*(u.2-w.2) = 0 := by
        dsimp [det,dot] at Hdet Hdot
        linear_combination v.2 * Hdot - v.1 * Hdet - (u.2-w.2) * Hv
      have hne : (n:ℤ) ≠ 0 := by exact_mod_cast hn
      exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hne)) (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hne))
    refine (Set.ncard_le_ncard_of_injOn f hf hinj ((Set.finite_Icc _ _).prod Set.finite_univ)).trans ?_
    rw [Set.ncard_prod, Set.ncard_univ, int_card_interval, Nat.card_eq_fintype_card]
    decide
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Set.ncard_empty]
    decide

def prim_sols (d n : ℕ) : Set (ℤ × ℤ) := {z ∈ norm_sols d n | z.1.gcd z.2 = 1}

theorem prim_bound {d n : ℕ} (hD : 0 < d) (hn : n ≠ 0) (hd : ∀ p : ℕ, p.Prime → ¬ p^2 ∣ d) :
    ((prim_sols d n).ncard : ℝ) ≤ n.divisors.card * 10 := by
  classical
  by_cases hne : (prim_sols d n).Nonempty
  · obtain ⟨v,hv⟩ := hne
    have H (z) (hz : z ∈ prim_sols d n) : ∃ r : ℤ, (n : ℤ) ∣ r*z.2-z.1 ∧ (n : ℤ) ∣ r^2+(d:ℤ) :=
      prim_root hz.1 hz.2
    let r (z : ℤ × ℤ) := if hz : z ∈ prim_sols d n then (H z hz).choose else 0
    have hr (z) (hz : z ∈ prim_sols d n) :
        ((n : ℤ) ∣ r z*z.2-z.1) ∧ ((n : ℤ) ∣ (r z)^2+(d:ℤ)) := by
      simpa [r, hz] using (H z hz).choose_spec
    let f (z : ℤ × ℤ) := (n:ℤ).gcd (r z - r v)
    have ht : Set.MapsTo f (prim_sols d n) (↑n.divisors : Set ℕ) := by
      intro z hz
      exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _), hn⟩
    rw [← Set.ncard_coe_finset]
    apply card_bound_fibers _ _ ((norm_sols_finite hD).subset fun _ hz => hz.1) (Finset.finite_toSet _) f ht
    intro b hb
    have hbound := norm_fiber hD hn {z ∈ prim_sols d n | f z = b} (fun _ hz => hz.1.1) (by
      intro u hu w hw
      have hh := same_class hn hd (hr v hv).2 (hr u hu.1).2 (hr w hw.1).2 (hu.2.trans hw.2.symm)
      have h₁ := dvd_mul_of_dvd_left hh (u.2*w.2)
      have h₂ := dvd_mul_of_dvd_left (hr u hu.1).1 (2*w.2)
      have h₃ := dvd_mul_of_dvd_left (hr w hw.1).1 (2*u.2)
      convert Int.dvd_add (Int.dvd_sub h₁ h₂) h₃ using 1
      ring)
    exact_mod_cast hbound
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty, Nat.cast_zero]
    positivity

theorem norm_bound {d n : ℕ} (hd : 0 < d) (hn : n ≠ 0) :
    ((norm_sols d n).ncard : ℝ) ≤ (n.divisors.card : ℝ)^2 * 10 := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hf : ∀ p : ℕ, p.Prime → ¬ p^2 ∣ d
    · have factor (z : ℤ × ℤ) (hz : z ∈ norm_sols d n) :
          ∃ m : ℕ, (z.1.gcd z.2)^2*m = n ∧
            (z.1 / (z.1.gcd z.2 : ℤ), z.2 / (z.1.gcd z.2 : ℤ)) ∈ prim_sols d m := by
        let g := z.1.gcd z.2
        let x := z.1 / (g:ℤ)
        let y := z.2 / (g:ℤ)
        have hx : x*(g:ℤ) = z.1 := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
        have hy : y*(g:ℤ) = z.2 := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
        have hval : (g:ℤ)^2 * (x^2+(d:ℤ)*y^2) = n := by
          rw [← show z.1^2+(d:ℤ)*z.2^2 = n from hz, ← hx, ← hy]
          ring
        have hg : 0 < g := by
          by_contra! h0
          have H : g = 0 := by omega
          have : (n:ℤ) = 0 := by simpa [H] using hval.symm
          exact hn (by exact_mod_cast this)
        have hnon : 0 ≤ x^2+(d:ℤ)*y^2 := by positivity
        let m := (x^2+(d:ℤ)*y^2).toNat
        have hcast : (m:ℤ) = x^2+(d:ℤ)*y^2 := Int.toNat_of_nonneg hnon
        refine ⟨m, ?_, ?_, Int.gcd_div_gcd_div_gcd hg⟩
        · exact_mod_cast (show (g:ℤ)^2 * (m:ℤ) = n by rw [hcast]; exact hval)
        · exact hcast.symm
      let f (z : ℤ × ℤ) := z.1.gcd z.2
      have hmaps : Set.MapsTo f (norm_sols d n) (↑n.divisors : Set ℕ) := by
        intro z hz
        obtain ⟨m,hm,_⟩ := factor z hz
        exact Nat.mem_divisors.mpr ⟨⟨f z * m, by rw [← hm, pow_two, mul_assoc]⟩, hn⟩
      rw [pow_two, mul_assoc, ← Set.ncard_coe_finset (s := n.divisors)]
      apply card_bound_fibers _ _ (norm_sols_finite hd) (Finset.finite_toSet _) f hmaps
      intro b hb
      let S := {z ∈ norm_sols d n | f z = b}
      by_cases hS : S.Nonempty
      · obtain ⟨v,hv⟩ := hS
        obtain ⟨m,hm,_⟩ := factor v hv.1
        have hm' : b^2*m = n := by rw [← hv.2]; exact hm
        have hb0 : b ≠ 0 := by intro hh; simp [hh] at hm'; exact hn hm'.symm
        have hm0 : m ≠ 0 := by intro hh; simp [hh] at hm'; exact hn hm'.symm
        let F (z : ℤ × ℤ) := (z.1 / (b:ℤ), z.2 / (b:ℤ))
        have hF (z) (hz : z ∈ S) : F z ∈ prim_sols d m := by
          obtain ⟨m',hmm,hz'⟩ := factor z hz.1
          have he : f z = b := hz.2
          change (f z)^2*m' = n at hmm
          rw [he, ← hm'] at hmm
          have e : m' = m := mul_left_cancel₀ (pow_ne_zero _ hb0) hmm
          change (z.1 / (f z : ℤ), z.2 / (f z : ℤ)) ∈ prim_sols d m' at hz'
          rwa [he, e] at hz'
        have hinj : Set.InjOn F S := by
          intro z hz w hw hh
          have recov (z : ℤ × ℤ) (hz : z ∈ S) : ((F z).1*(b:ℤ), (F z).2*(b:ℤ)) = z := by
            have h : f z = b := hz.2
            dsimp [F]
            rw [← h]
            exact Prod.ext (Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)) (Int.ediv_mul_cancel (Int.gcd_dvd_right _ _))
          calc
            z = ((F z).1*(b:ℤ), (F z).2*(b:ℤ)) := (recov z hz).symm
            _ = ((F w).1*(b:ℤ), (F w).2*(b:ℤ)) := by rw [hh]
            _ = w := recov w hw
        have hcard := Set.ncard_le_ncard_of_injOn F hF hinj ((norm_sols_finite hd).subset fun _ hz => hz.1)
        have hdiv : m.divisors.card ≤ n.divisors.card := by
          apply Finset.card_le_card
          intro a ha
          exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp ha).1.trans ⟨b^2, by rw [← hm', mul_comm]⟩, hn⟩
        rw [Set.ncard_coe_finset]
        exact (show (S.ncard : ℝ) ≤ _ by exact_mod_cast hcard).trans
          ((prim_bound hd hm0 hf).trans (by gcongr))
      · change (S.ncard : ℝ) ≤ _
        rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty, Nat.cast_zero]
        positivity
    · push Not at hf
      obtain ⟨p,hp,hp'⟩ := hf
      let d' := d / p^2
      have he : d' * p^2 = d := Nat.div_mul_cancel hp'
      have hd' : 0 < d' := Nat.pos_of_ne_zero (by intro hh; rw [hh, zero_mul] at he; exact hd.ne' he.symm)
      have hlt : d' < d := by
        have h : 1 < p^2 := by nlinarith [hp.two_le]
        nlinarith
      let F (z : ℤ × ℤ) := (z.1, (p:ℤ)*z.2)
      have hF (z) (hz : z ∈ norm_sols d n) : F z ∈ norm_sols d' n := by
        have hcast : (d':ℤ)*(p:ℤ)^2 = (d:ℤ) := by exact_mod_cast he
        change z.1^2+(d':ℤ)*((p:ℤ)*z.2)^2 = n
        have hh : z.1^2+(d:ℤ)*z.2^2 = n := hz
        rw [mul_pow, ← mul_assoc, hcast]
        exact hh
      have hf : Set.InjOn F (norm_sols d n) := by
        intro z hz w hw hh
        have h1 := congrArg Prod.fst hh
        have h2 := congrArg Prod.snd hh
        change (p:ℤ)*z.2 = (p:ℤ)*w.2 at h2
        exact Prod.ext h1 (mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) h2)
      have hc := Set.ncard_le_ncard_of_injOn F hF hf (norm_sols_finite hd')
      exact (show ((norm_sols d n).ncard : ℝ) ≤ _ by exact_mod_cast hc).trans (ih d' hlt hd')

theorem floor_eq_int {d : ℕ} {x : E d} (hx : x ∈ integerLattice d) (i : Fin d) : (⌊x i⌋ : ℝ) = x i := by
  obtain ⟨z, rfl⟩ := hx
  change (⌊(z i : ℝ)⌋ : ℝ) = _
  rw [Int.floor_intCast]

theorem coord_mem {d : ℕ} {x a : E d} {R : ℝ} (hx : x ∈ Metric.sphere a R)
    (hx' : x ∈ integerLattice d) (i : Fin d) : ⌊x i⌋ ∈ Set.Icc ⌈a i-R⌉ ⌊a i+R⌋ := by
  have h : |x i - a i| ≤ R := (PiLp.dist_apply_le x a i).trans (Metric.mem_sphere.mp hx).le
  have h' := abs_le.mp h
  change ⌈a i-R⌉ ≤ ⌊x i⌋ ∧ ⌊x i⌋ ≤ ⌊a i+R⌋
  rw [Int.ceil_le, Int.le_floor, floor_eq_int hx' i]
  constructor <;> linarith

theorem lattice_on_sphere_finite {d : ℕ} {a : E d} {R : ℝ} : (Metric.sphere a R ∩ integerLattice d).Finite := by
  let T := Set.univ.pi (fun i : Fin d => Set.Icc (⌈a i-R⌉ : ℤ) ⌊a i+R⌋)
  have ht : T.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  apply Set.Finite.of_injOn (f := fun x : E d => fun i => ⌊x i⌋) (t := T) _ _ ht
  · intro x hx
    exact fun i _ => coord_mem hx.1 hx.2 i
  · intro x hx y hy e
    ext i
    have he : ⌊x i⌋ = ⌊y i⌋ := congrFun e i
    rw [← floor_eq_int hx.2 i, ← floor_eq_int hy.2 i, he]

theorem coord_card (x R : ℝ) (hR : 1 ≤ R) : ((Set.Icc (⌈x-R⌉ : ℤ) ⌊x+R⌋).ncard : ℝ) ≤ 3*R := by
  rw [int_card_interval]
  by_cases h : 0 ≤ ⌊x+R⌋ + 1 - ⌈x-R⌉
  · have he := Int.toNat_of_nonneg h
    have he' := congrArg (fun z : ℤ => (z:ℝ)) he
    push_cast at he'
    rw [he']
    linarith [Int.floor_le (x+R), Int.le_ceil (x-R)]
  · rw [Int.toNat_of_nonpos (by omega), Nat.cast_zero]
    linarith

def lift_z {d : ℕ} (x : Fin d → ℤ) : E d := WithLp.toLp 2 (fun i => (x i : ℝ))
def idot {d : ℕ} (x y : Fin d → ℤ) : ℤ := ∑ i, x i * y i

theorem lift_z_sub {d : ℕ} (x y : Fin d → ℤ) : lift_z (x-y) = lift_z x - lift_z y := by
  ext i
  exact Int.cast_sub (x i) (y i)

theorem idot_eq {d : ℕ} (x y : Fin d → ℤ) : (idot x y : ℝ) = ⟪lift_z x, lift_z y⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [idot, lift_z, Int.cast_sum, Int.cast_mul, dotProduct, WithLp.ofLp_toLp, Pi.star_apply, star_trivial, mul_comm]

theorem integral_inner {d : ℕ} {p q r : E d} (hp : p ∈ integerLattice d) (hq : q ∈ integerLattice d) (hr : r ∈ integerLattice d) :
    (⌊⟪q-p,r-p⟫⌋ : ℝ) = ⟪q-p,r-p⟫ := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  obtain ⟨l,hl⟩ := hr
  change lift_z i = p at hi
  change lift_z j = q at hj
  change lift_z l = r at hl
  rw [← hi, ← hj, ← hl, ← lift_z_sub, ← lift_z_sub, ← idot_eq, Int.floor_intCast]

theorem eq_circ {d : ℕ} {a p x : E d} {R : ℝ}
    (hp : p ∈ Metric.sphere a R) (hx : x ∈ Metric.sphere a R) :
    ⟪x-p, x-p⟫ = 2 * ⟪a-p, x-p⟫ := by
  have h1 : ‖x-a‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hx
  have h2 : ‖p-a‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hp
  have h := congrArg (fun r : ℝ => r^2) (h1.trans h2.symm)
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at h
  simp only [inner_sub_left, inner_sub_right] at h ⊢
  rw [real_inner_comm p x]
  rw [real_inner_comm a x, real_inner_comm a p] at h
  linarith

theorem two_line {d : ℕ} {S : Set (E d)} {a p u : E d} {R : ℝ}
    (hs : S ⊆ Metric.sphere a R) (hp : p ∈ S) (hu : u ≠ 0)
    (hspan : ∀ x ∈ S, x-p ∈ Submodule.span ℝ {u}) : S.ncard ≤ 2 := by
  classical
  let t (x : S) := Classical.choose (Submodule.mem_span_singleton.mp (hspan x.1 x.2))
  have ht (x : S) : t x • u = (x : E d)-p := Classical.choose_spec (Submodule.mem_span_singleton.mp (hspan x.1 x.2))
  have hquad (x : S) : t x = 0 ∨ t x = 2 * ⟪a-p,u⟫ / ⟪u,u⟫ := by
    have h := eq_circ (hs hp) (hs x.2)
    rw [← ht x, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right] at h
    have hh : t x * (t x * ⟪u,u⟫ - 2 * ⟪a-p,u⟫) = 0 := by linarith
    rcases mul_eq_zero.mp hh with e | e
    · exact Or.inl e
    · right
      apply (eq_div_iff (show ⟪u,u⟫ ≠ 0 by simpa using hu)).mpr
      linarith
  let f : S → Bool := fun x => decide (t x = 0)
  have hf : Function.Injective f := by
    intro x y h
    have heq : (t x = 0) ↔ (t y = 0) := by simpa [f] using h
    have e : t x = t y := by
      rcases hquad x with e | e
      · exact e.trans (heq.mp e).symm
      · rcases hquad y with e' | e'
        · exact (heq.mpr e').trans e'.symm
        · exact e.trans e'.symm
    apply Subtype.ext
    have eq := (ht x).symm.trans ((congrArg (fun t : ℝ => t • u) e).trans (ht y))
    exact sub_left_inj.mp eq
  change Nat.card S ≤ _
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f hf

theorem gram_pos {d : ℕ} {u v : E d} (hu : u ≠ 0) (hv : v ∉ Submodule.span ℝ {u}) :
    0 < ⟪u,u⟫ * ⟪v,v⟫ - ⟪u,v⟫^2 := by
  let U := ⟪u,u⟫
  let W := ⟪u,v⟫
  have hU : 0 < U := real_inner_self_pos.mpr hu
  let w := U • v - W • u
  have hw : w ≠ 0 := by
    intro h
    apply hv
    refine Submodule.mem_span_singleton.mpr ⟨U⁻¹ * W, ?_⟩
    rw [← smul_smul, ← sub_eq_zero.mp h, smul_smul, inv_mul_cancel₀ hU.ne', one_smul]
  have H : ⟪w,w⟫ = U * (U * ⟪v,v⟫ - W^2) := by
    dsimp [w]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm u v]
    change U*(U*⟪v,v⟫) - U*(W*W) - (W*(U*W) - W*(W*U)) = _
    ring
  have h := real_inner_self_pos.mpr hw
  rw [H] at h
  exact pos_of_mul_pos_right h hU.le

theorem binary_alg (U V W s t : ℝ) :
    (U*(2*(s*W+t*V)-V)-W*(2*(s*U+t*W)-U))^2 + (U*V-W^2)*(2*(s*U+t*W)-U)^2 -
      ((U*(W-V))^2 + (U*V-W^2)*U^2) =
    (4*U*(U*V-W^2))*(s^2*U + 2*s*t*W + t^2*V - (s*U+t*V)) := by ring

theorem geom_level {d : ℕ} {p q r x a : E d} {R : ℝ}
    (hp : p ∈ Metric.sphere a R) (hq : q ∈ Metric.sphere a R)
    (hr : r ∈ Metric.sphere a R) (hx : x ∈ Metric.sphere a R)
    (hspan : x-p ∈ Submodule.span ℝ {q-p,r-p}) :
    let u := q-p; let v := r-p; let U := ⟪u,u⟫; let V := ⟪v,v⟫; let W := ⟪u,v⟫
    let l := ⟪u,x-p⟫; let m := ⟪v,x-p⟫
    (U*(2*m-V)-W*(2*l-U))^2 + (U*V-W^2)*(2*l-U)^2 = (U*(W-V))^2 + (U*V-W^2)*U^2 := by
  dsimp only
  set u := q-p
  set v := r-p
  let U := ⟪u,u⟫
  let V := ⟪v,v⟫
  let W := ⟪u,v⟫
  obtain ⟨s,t,hst⟩ := Submodule.mem_span_pair.mp hspan
  have H1 : U = 2*⟪a-p,u⟫ := eq_circ hp hq
  have H2 : V = 2*⟪a-p,v⟫ := eq_circ hp hr
  have H := eq_circ hp hx
  rw [← hst] at H ⊢
  simp only [inner_add_right, inner_add_left, real_inner_smul_left, real_inner_smul_right, real_inner_comm u v] at H ⊢
  have hst' : s^2*U+2*s*t*W+t^2*V = s*U+t*V := by
    dsimp [U,V,W] at H1 H2 ⊢
    linear_combination H - s*H1 - t*H2
  have hab := binary_alg U V W s t
  rw [hst', sub_self, mul_zero, sub_eq_zero] at hab
  dsimp [U,V,W] at hab
  convert hab using 1

theorem geom_level_bound {d : ℕ} {p q r a : E d} {R : ℝ}
    (hp : p ∈ Metric.sphere a R) (hq : q ∈ Metric.sphere a R) (hr : r ∈ Metric.sphere a R) (hR : 1 ≤ R) :
    let u := q-p; let v := r-p; let U := ⟪u,u⟫; let V := ⟪v,v⟫; let W := ⟪u,v⟫
    (U*(W-V))^2 + (U*V-W^2)*U^2 ≤ 1280 * R^8 := by
  dsimp only
  let u := q-p
  let v := r-p
  have bound (z : E d) (hz : z ∈ Metric.sphere a R) : ‖z-p‖ ≤ 2*R := by
    rw [← dist_eq_norm]
    have h := dist_triangle_right z p a
    rw [Metric.mem_sphere.mp hz, Metric.mem_sphere.mp hp] at h
    linarith
  have hu : ‖u‖ ≤ 2*R := bound _ hq
  have hv : ‖v‖ ≤ 2*R := bound _ hr
  let U := ⟪u,u⟫
  let V := ⟪v,v⟫
  let W := ⟪u,v⟫
  have hU : 0 ≤ U := real_inner_self_nonneg
  have hV : 0 ≤ V := real_inner_self_nonneg
  have hU' : U ≤ 4*R^2 := by dsimp [U]; rw [real_inner_self_eq_norm_sq]; nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 2*R+‖u‖ by positivity)]
  have hV' : V ≤ 4*R^2 := by dsimp [V]; rw [real_inner_self_eq_norm_sq]; nlinarith [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 2*R+‖v‖ by positivity)]
  have hW : |W| ≤ 4*R^2 := (abs_real_inner_le_norm u v).trans (by nlinarith [mul_le_mul hu hv (norm_nonneg _) (show 0 ≤ 2*R by positivity)])
  have hX : |U*(W-V)| ≤ (4*R^2)*(8*R^2) := by
    rw [abs_mul, abs_of_nonneg hU]
    gcongr
    have hh := abs_sub W V
    rw [abs_of_nonneg hV] at hh
    linarith
  change (U*(W-V))^2 + (U*V-W^2)*U^2 ≤ _
  rw [← sq_abs (U*(W-V))]
  calc
    _ ≤ ((4*R^2)*(8*R^2))^2 + ((4*R^2)*(4*R^2))*(4*R^2)^2 := by
      apply add_le_add (pow_le_pow_left₀ (abs_nonneg _) hX _)
      apply mul_le_mul _ (pow_le_pow_left₀ hU hU' _) (sq_nonneg _) (by positivity)
      exact (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul hU' hV' hV (by positivity))
    _ = _ := by ring

theorem circle_embedding {d : ℕ} {S : Set (E d)} {a p q r : E d} {R : ℝ} (hR : 1 ≤ R)
    (hS : S ⊆ Metric.sphere a R ∩ integerLattice d) (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (hu : q-p ≠ 0) (hv : r-p ∉ Submodule.span ℝ {q-p})
    (hspan : ∀ x ∈ S, x-p ∈ Submodule.span ℝ {q-p,r-p}) :
    ∃ D N : ℕ, 0 < D ∧ N ≠ 0 ∧ (N:ℝ) ≤ 1280 * R^8 ∧ S.ncard ≤ (norm_sols D N).ncard := by
  let u := q-p
  let v := r-p
  let U : ℤ := ⌊⟪u,u⟫⌋
  let V : ℤ := ⌊⟪v,v⟫⌋
  let W : ℤ := ⌊⟪u,v⟫⌋
  let L (x : E d) : ℤ := ⌊⟪u,x-p⟫⌋
  let M (x : E d) : ℤ := ⌊⟪v,x-p⟫⌋
  have hU : (U:ℝ) = ⟪u,u⟫ := integral_inner (hS hp).2 (hS hq).2 (hS hq).2
  have hV : (V:ℝ) = ⟪v,v⟫ := integral_inner (hS hp).2 (hS hr).2 (hS hr).2
  have hW : (W:ℝ) = ⟪u,v⟫ := integral_inner (hS hp).2 (hS hq).2 (hS hr).2
  have hL (x) (hx : x ∈ S) : (L x:ℝ) = ⟪u,x-p⟫ := integral_inner (hS hp).2 (hS hq).2 (hS hx).2
  have hM (x) (hx : x ∈ S) : (M x:ℝ) = ⟪v,x-p⟫ := integral_inner (hS hp).2 (hS hr).2 (hS hx).2
  let D' := U*V-W^2
  have hdR : (0:ℝ) < (D':ℝ) := by dsimp [D']; push_cast; rw [hU,hV,hW]; exact gram_pos hu hv
  have hdZ : 0 < D' := by exact_mod_cast hdR
  let N' := (U*(W-V))^2+D'*U^2
  have huZ : 0 < U := by
    have hh : (0:ℝ) < U := hU ▸ real_inner_self_pos.mpr hu
    exact_mod_cast hh
  have hnZ : 0 < N' := by dsimp [N']; positivity
  let D := D'.toNat
  let N := N'.toNat
  have hdC : (D:ℤ) = D' := Int.toNat_of_nonneg hdZ.le
  have hnC : (N:ℤ) = N' := Int.toNat_of_nonneg hnZ.le
  have hD : 0 < D := by omega
  have hN : N ≠ 0 := by omega
  refine ⟨D,N,hD,hN,?_,?_⟩
  · have h : (N:ℝ) = (N':ℝ) := by exact_mod_cast hnC
    rw [h]
    dsimp [N',D']
    push_cast
    rw [hU,hV,hW]
    exact geom_level_bound (hS hp).1 (hS hq).1 (hS hr).1 hR
  · let f (x : E d) := (U*(2*M x-V)-W*(2*L x-U), 2*L x-U)
    refine Set.ncard_le_ncard_of_injOn f ?_ ?_ (norm_sols_finite hD)
    · intro x hx
      change (U*(2*M x-V)-W*(2*L x-U))^2 + (D:ℤ)*(2*L x-U)^2 = (N:ℤ)
      rw [hdC, hnC]
      have h := geom_level (hS hp).1 (hS hq).1 (hS hr).1 (hS hx).1 (hspan x hx)
      have hh : (((U*(2*M x-V)-W*(2*L x-U))^2 + D'*(2*L x-U)^2 : ℤ) : ℝ) = (N':ℝ) := by
        dsimp [N',D']
        push_cast
        rw [hU,hV,hW,hL x hx,hM x hx]
        exact h
      exact_mod_cast hh
    · intro x hx y hy e
      have h2 := congrArg Prod.snd e
      change 2*L x-U = 2*L y-U at h2
      have hL' : L x = L y := by omega
      have h1 := congrArg Prod.fst e
      change U*(2*M x-V)-W*(2*L x-U) = U*(2*M y-V)-W*(2*L y-U) at h1
      rw [h2, sub_left_inj] at h1
      have hM' : M x = M y := by
        have hh := mul_left_cancel₀ huZ.ne' h1
        omega
      have hu' : ⟪u,x-y⟫ = 0 := by
        have h : ⟪u,x-p⟫ = ⟪u,y-p⟫ := by rw [← hL x hx, ← hL y hy, hL']
        simp only [inner_sub_right] at h ⊢
        linarith
      have hv' : ⟪v,x-y⟫ = 0 := by
        have h : ⟪v,x-p⟫ = ⟪v,y-p⟫ := by rw [← hM x hx, ← hM y hy, hM']
        simp only [inner_sub_right] at h ⊢
        linarith
      have he : x-y = (x-p)-(y-p) := by abel
      obtain ⟨b,c,hbc⟩ := Submodule.mem_span_pair.mp (he ▸ (Submodule.span ℝ {u,v}).sub_mem (hspan x hx) (hspan y hy))
      have hn : ⟪x-y,x-y⟫ = 0 := by
        calc
          _ = ⟪b • u + c • v,x-y⟫ := congrArg (fun z => ⟪z,x-y⟫) hbc.symm
          _ = _ := by simp [inner_add_left,real_inner_smul_left,hu',hv']
      by_contra hc
      have hpos := real_inner_self_pos.mpr (sub_ne_zero.mpr hc)
      linarith

theorem span_two {d : ℕ} {u v : E d} {V : Submodule ℝ (E d)} (hV : Module.finrank ℝ V ≤ 2)
    (hu : u ≠ 0) (hv : v ∉ Submodule.span ℝ {u}) (hu' : u ∈ V) (hv' : v ∈ V) :
    Submodule.span ℝ {u,v} = V := by
  let f : Fin 2 → E d := ![v,u]
  have hf : LinearIndependent ℝ f := linearIndependent_fin2.mpr ⟨hu, fun a h => hv (Submodule.mem_span_singleton.mpr ⟨a,h⟩)⟩
  have H : Set.range f = {u,v} := by
    ext x
    simp only [f, Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have rank := finrank_span_eq_card hf
  rw [H, Fintype.card_fin] at rank
  apply Submodule.eq_of_le_of_finrank_le _ (hV.trans_eq rank.symm)
  apply Submodule.span_le.mpr
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> assumption

theorem base_bound (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
      ∀ {d : ℕ} (S : Set (E d)) (V : Submodule ℝ (E d)) (a : E d) (R : ℝ),
        1 ≤ R → Module.finrank ℝ V ≤ 2 → S ⊆ Metric.sphere a R ∩ integerLattice d →
        (∀ x ∈ S, ∀ y ∈ S, x-y ∈ V) → (S.ncard : ℝ) ≤ C * R^ε := by
  let δ := ε/16
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨B,hB,hBb⟩ := div_bound δ hδ
  let K := B^2 * (1280:ℝ)^(2*δ) * 10
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨2+K, by linarith, ?_⟩
  intro d S V a R hR hdim hS hdiff
  have hpos : 0 < R := by linarith
  have hr1 : 1 ≤ R^ε := Real.one_le_rpow hR hε.le
  have small : (S.ncard : ℝ) ≤ 2 → (S.ncard : ℝ) ≤ (2+K)*R^ε := by
    intro H
    calc
      _ ≤ 2 := H
      _ ≤ 2+K := by linarith
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hr1 (show 0 ≤ 2+K by linarith)
  by_cases hp : S.Nonempty
  · obtain ⟨p,hp⟩ := hp
    by_cases hq : ∃ q ∈ S, q ≠ p
    · obtain ⟨q,hq,hqp⟩ := hq
      have hu : q-p ≠ 0 := sub_ne_zero.mpr hqp
      by_cases hr : ∃ r ∈ S, r-p ∉ Submodule.span ℝ {q-p}
      · obtain ⟨r,hr,hrp⟩ := hr
        have heq := span_two hdim hu hrp (hdiff q hq p hp) (hdiff r hr p hp)
        obtain ⟨D,N,hD,hN,hNR,hcnt⟩ := circle_embedding hR hS hp hq hr hu hrp (fun x hx => heq.symm ▸ hdiff x hx p hp)
        have hx := hBb N hN
        have hn1 : (0:ℝ) ≤ N := by positivity
        have hpow : ((N:ℝ)^δ)^2 ≤ ((1280:ℝ)^(2*δ)) * R^ε := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn1, mul_comm δ]
          calc
            _ ≤ (1280 * R^8)^(2*δ) := Real.rpow_le_rpow hn1 hNR (by positivity)
            _ = _ := by
              rw [Real.mul_rpow (by norm_num : 0 ≤ (1280:ℝ)) (by positivity : 0 ≤ R^8), ← Real.rpow_natCast_mul hpos.le]
              congr 2
              dsimp [δ]
              ring
        calc
          _ ≤ ((norm_sols D N).ncard : ℝ) := by exact_mod_cast hcnt
          _ ≤ (N.divisors.card : ℝ)^2 * 10 := norm_bound hD hN
          _ ≤ (B * (N:ℝ)^δ)^2 * 10 := by gcongr
          _ = B^2 * ((N:ℝ)^δ)^2 * 10 := by ring
          _ ≤ B^2 * ((1280:ℝ)^(2*δ) * R^ε) * 10 := by gcongr
          _ = K * R^ε := by dsimp [K]; ring
          _ ≤ _ := by gcongr; linarith
      · push Not at hr
        apply small
        exact_mod_cast two_line (fun x hx => (hS hx).1) hp hu hr
    · push Not at hq
      apply small
      have hh := Set.ncard_le_ncard (show S ⊆ {p} from fun x hx => Set.mem_singleton_iff.mpr (hq x hx)) (Set.finite_singleton p)
      have h : S.ncard ≤ 1 := by simpa using hh
      exact_mod_cast (show S.ncard ≤ 2 by omega)
  · apply small
    rw [Set.not_nonempty_iff_eq_empty.mp hp, Set.ncard_empty]
    norm_num

theorem slicing (ε C : ℝ) (hC : 0 < C)
    (base : ∀ {d : ℕ} (S : Set (E d)) (V : Submodule ℝ (E d)) (a : E d) (R : ℝ),
      1 ≤ R → Module.finrank ℝ V ≤ 2 → S ⊆ Metric.sphere a R ∩ integerLattice d →
      (∀ x ∈ S, ∀ y ∈ S, x-y ∈ V) → (S.ncard : ℝ) ≤ C * R^ε)
    (m : ℕ) {d : ℕ} (S : Set (E d)) (V : Submodule ℝ (E d)) (a : E d) (R : ℝ)
    (hR : 1 ≤ R) (hDim : Module.finrank ℝ V ≤ m+2) (hS : S ⊆ Metric.sphere a R ∩ integerLattice d)
    (hV : ∀ x ∈ S, ∀ y ∈ S, x-y ∈ V) : (S.ncard : ℝ) ≤ (3*R)^m * (C * R^ε) := by
  induction m generalizing S V with
  | zero => simpa using base S V a R hR hDim hS hV
  | succ m ih =>
    by_cases hd : Module.finrank ℝ V ≤ m+2
    · have h := ih S V hd hS hV
      rw [pow_succ]
      calc
        _ ≤ (3*R)^m * (C * R^ε) := h
        _ ≤ (3*R)^m * (3*R) * (C * R^ε) := by
          have hpow : 0 ≤ (3*R)^m := by positivity
          have hR' : 1 ≤ 3*R := by linarith
          have H := mul_le_mul_of_nonneg_left hR' hpow
          rw [mul_one] at H
          exact mul_le_mul_of_nonneg_right H (by positivity)
    · have hv : ∃ v ∈ V, v ≠ 0 := by
        by_contra! H
        have he : V = ⊥ := by
          apply le_antisymm _ bot_le
          intro x hx
          rw [H x hx]
          exact Submodule.zero_mem _
        subst V
        simp at hd
      obtain ⟨v,hv,hv0⟩ := hv
      have hi : ∃ i : Fin d, v i ≠ 0 := by
        by_contra! H
        apply hv0
        ext i
        exact H i
      obtain ⟨i,hi⟩ := hi
      let f := PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin d => ℝ) i
      let W := V ⊓ LinearMap.ker f
      have hlt : W < V := by
        refine lt_of_le_of_ne inf_le_left ?_
        intro h
        have hx : v ∈ W := h.symm ▸ hv
        exact hi (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hx).2)
      have hdim' := Submodule.finrank_lt_finrank_of_lt hlt
      have hw : Module.finrank ℝ W ≤ m+2 := by omega
      let T : Set ℤ := Set.Icc ⌈a i-R⌉ ⌊a i+R⌋
      have hb := card_bound_fibers S T (lattice_on_sphere_finite.subset hS) (Set.finite_Icc _ _)
        (fun x => ⌊x i⌋) (fun x hx => coord_mem (hS hx).1 (hS hx).2 i) ((3*R)^m * (C * R^ε)) (by
          intro b hb
          apply ih _ W hw (fun x hx => hS hx.1)
          intro x hx y hy
          refine Submodule.mem_inf.mpr ⟨hV x hx.1 y hy.1, LinearMap.mem_ker.mpr ?_⟩
          change x i - y i = 0
          have ex : ⌊x i⌋ = b := hx.2
          have ey : ⌊y i⌋ = b := hy.2
          rw [← floor_eq_int (hS hx.1).2 i, ← floor_eq_int (hS hy.1).2 i, ex, ey, sub_self])
      calc
        _ ≤ (T.ncard : ℝ) * ((3*R)^m * (C * R^ε)) := hb
        _ ≤ (3*R) * ((3*R)^m * (C * R^ε)) := mul_le_mul_of_nonneg_right (coord_card (a i) R hR) (by positivity)
        _ = _ := by rw [pow_succ]; ring

end OMA.S_mo_318747

open OMA.S_mo_318747

theorem OMA.solution : type_of% @OMA.S_mo_318747.main := by
  intro k hk ε hε
  obtain ⟨C,hC,hbase⟩ := base_bound ε hε
  let m := k-1
  refine ⟨(3:ℝ)^m*C, by positivity, ?_⟩
  intro d hd A hA a ha R hR
  let S := (A : Set (E d)) ∩ Metric.sphere a R ∩ integerLattice d
  have H := slicing ε C hC hbase m S A.direction a R hR (by rw [hA]; dsimp [m]; omega)
    (fun x hx => ⟨hx.1.2, hx.2⟩) (fun x hx y hy => A.vsub_mem_direction hx.1.1 hy.1.1)
  change (S.ncard : ℝ) ≤ (3:ℝ)^m*C*R^((k:ℝ)-1+ε)
  have hR' : 0 < R := by linarith
  have hm : (m:ℝ) = (k:ℝ)-1 := by simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) hk)
  rw [show (k:ℝ)-1+ε = (m:ℝ)+ε by rw [hm], Real.rpow_add hR', Real.rpow_natCast]
  rw [mul_pow] at H
  convert H using 1 <;> ring