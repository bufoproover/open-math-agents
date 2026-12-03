import OMAStatements.S_mo_239529

open scoped BigOperators
open Finset
namespace OMA.Trunc239529
variable {ι : Type*} [DecidableEq ι]

noncomputable def ex (s : Finset ι) (p : ι → ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ u ∈ s.powerset, g u.card * (∏ i ∈ u, p i) * (∏ i ∈ s \ u, (1-p i))

lemma ex_congr (s : Finset ι) {p q : ι → ℝ} (h : ∀ i ∈ s, p i = q i) (g : ℕ → ℝ) :
    ex s p g = ex s q g := by
  apply sum_congr rfl
  intro u hu
  congr 1
  · rw [prod_congr rfl (fun i hi => h i ((mem_powerset.mp hu) hi))]
  · exact prod_congr rfl (fun i hi => by rw [h i (mem_sdiff.mp hi).1])

lemma ex_ins {s : Finset ι} {i : ι} (hi : i ∉ s)
    (p : ι → ℝ) (g : ℕ → ℝ) :
    ex (insert i s) p g = (1-p i) * ex s p g + p i * ex s p (fun m => g (m+1)) := by
  unfold ex
  rw [sum_powerset_insert hi, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro u hu
    have h : i ∉ u := fun hx => hi (mem_powerset.mp hu hx)
    have h' : i ∉ s \ u := fun hx => hi (mem_sdiff.mp hx).1
    have he : insert i s \ u = insert i (s \ u) := by
      ext j
      by_cases hj : j = i <;> simp_all
    rw [he, prod_insert h']
    ring
  · apply sum_congr rfl
    intro u hu
    have h : i ∉ u := fun hx => hi (mem_powerset.mp hu hx)
    have he : insert i s \ insert i u = s \ u := by
      ext j
      by_cases hj : j = i <;> simp_all
    rw [he, prod_insert h, card_insert_of_notMem h]
    ring

lemma ex_erase {s : Finset ι} {i : ι} (hi : i ∈ s)
    (p : ι → ℝ) (g : ℕ → ℝ) :
    ex s p g = (1-p i) * ex (s.erase i) p g + p i * ex (s.erase i) p (fun m => g (m+1)) := by
  rw [← ex_ins (notMem_erase i s), insert_erase hi]

def dif (g : ℕ → ℝ) (m : ℕ) : ℝ := g (m+1) - g m

lemma ex_dif (s : Finset ι) (p : ι → ℝ) (g : ℕ → ℝ) :
    ex s p (dif g) = ex s p (fun m => g (m+1)) - ex s p g := by
  simp [ex, dif, sub_mul, sum_sub_distrib]

lemma ex_neg (s : Finset ι) (p : ι → ℝ) (g : ℕ → ℝ) :
    ex s p (fun m => -g m) = -ex s p g := by
  simp [ex, sum_neg_distrib]

lemma erase_ins {s : Finset ι} {i j : ι} (hi : i ∉ s) (hj : j ∈ s) :
    (insert i s).erase j = insert i (s.erase j) := by
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  ext l
  by_cases hl : l = i <;> simp_all

lemma ex_deriv (s : Finset ι) (p : ℝ → ι → ℝ) (v : ι → ℝ) (t : ℝ)
    (hp : ∀ i ∈ s, HasDerivAt (fun z => p z i) (v i) t) (g : ℕ → ℝ) :
    HasDerivAt (fun z => ex s (p z) g) (∑ i ∈ s, v i * ex (s.erase i) (p t) (dif g)) t := by
  induction s using Finset.induction_on generalizing g with
  | empty => simpa [ex] using (hasDerivAt_const t (g 0))
  | @insert i s hi ih =>
    have hp₀ := hp i (mem_insert_self i s)
    have hp₁ : ∀ j ∈ s, HasDerivAt (fun z => p z j) (v j) t := fun j hj => hp j (mem_insert_of_mem hj)
    have H := (((hasDerivAt_const t (1 : ℝ)).sub hp₀).mul (ih hp₁ g)).add
      (hp₀.mul (ih hp₁ (fun m => g (m+1))))
    change HasDerivAt (fun z => (1-p z i) * ex s (p z) g + p z i * ex s (p z) (fun m => g (m+1))) _ t at H
    simp_rw [← ex_ins hi] at H
    convert H using 1
    simp only [Pi.sub_apply]
    rw [sum_insert hi, erase_insert hi]
    have hs : (∑ j ∈ s, v j * ex ((insert i s).erase j) (p t) (dif g)) =
      (1-p t i) * (∑ j ∈ s, v j * ex (s.erase j) (p t) (dif g)) +
        p t i * (∑ j ∈ s, v j * ex (s.erase j) (p t) (dif (fun m => g (m+1)))) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      rw [erase_ins hi hj, ex_ins (fun h => hi (mem_of_mem_erase h))]
      rw [show (fun m : ℕ => dif g (m+1)) = dif (fun m => g (m+1)) from rfl]
      ring
    rw [hs, ex_dif]
    ring

noncomputable def line (p v : ι → ℝ) (t : ℝ) : ι → ℝ := fun i => p i + t * v i

lemma line_deriv (s : Finset ι) (p v : ι → ℝ) (t : ℝ) (g : ℕ → ℝ) :
    HasDerivAt (fun z => ex s (line p v z) g) (∑ i ∈ s, v i * ex (s.erase i) (line p v t) (dif g)) t := by
  apply ex_deriv s (line p v)
  intro i hi
  have H := (hasDerivAt_const t (p i)).add ((hasDerivAt_id t).mul_const (v i))
  change HasDerivAt (fun z => p i + z * v i) (0 + 1 * v i) t at H
  simpa only [zero_add, one_mul, line] using H

lemma deriv_finset {κ : Type*} (s : Finset κ) (f : κ → ℝ → ℝ) (v : κ → ℝ) (t : ℝ)
    (h : ∀ i ∈ s, HasDerivAt (f i) (v i) t) :
    HasDerivAt (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, v i) t := by
  have H := HasDerivAt.sum (u := s) h
  have he : (∑ i ∈ s, f i) = (fun z => ∑ i ∈ s, f i z) := by
    funext z
    simp [Finset.sum_apply]
  rw [he] at H
  exact H

lemma line_deriv₂ (s : Finset ι) (p v : ι → ℝ) (t : ℝ) (g : ℕ → ℝ) :
    HasDerivAt (deriv (fun z => ex s (line p v z) g))
      (∑ i ∈ s, v i * ∑ j ∈ s.erase i, v j * ex ((s.erase i).erase j) (line p v t) (dif (dif g))) t := by
  rw [show deriv (fun z => ex s (line p v z) g) = fun z => _ from
    funext fun z => (line_deriv s p v z g).deriv]
  exact deriv_finset s _ _ t (fun i _ => (line_deriv (s.erase i) p v t (dif g)).const_mul (v i))

noncomputable def cap (k : ℕ) (m : ℕ) : ℝ := (min m k : ℕ)

noncomputable def mass (s : Finset ι) (p : ι → ℝ) (m : ℤ) : ℝ :=
  ex s p (fun l => if (l : ℤ) = m then 1 else 0)

lemma dif_cap (k : ℕ) :
    dif (dif (cap k)) = fun (m : ℕ) => -(if (m : ℤ) = (k : ℤ) - 1 then (1 : ℝ) else 0) := by
  funext m
  unfold dif cap
  by_cases h₀ : m+1 < k
  · rw [min_eq_left (by omega : m+1+1 ≤ k), min_eq_left (by omega : m+1 ≤ k),
      min_eq_left (by omega : m ≤ k)]
    rw [if_neg (by omega)]
    push_cast
    ring
  · by_cases h₁ : m < k
    · have hh : m+1 = k := by omega
      rw [min_eq_right (by omega : k ≤ m+1+1), min_eq_right (by omega : k ≤ m+1),
        min_eq_left (by omega : m ≤ k), if_pos (by omega)]
      rw [← hh]
      push_cast
      ring
    · rw [min_eq_right (by omega : k ≤ m+1+1), min_eq_right (by omega : k ≤ m+1),
        min_eq_right (by omega : k ≤ m), if_neg (by omega)]
      ring

noncomputable def bil (s : Finset ι) (v : ι → ℝ) (w : ι → ι → ℝ) : ℝ :=
  ∑ i ∈ s, v i * ∑ j ∈ s.erase i, v j * w i j

noncomputable def quad (s : Finset ι) (k : ℕ) (p v : ι → ℝ) : ℝ :=
  bil s v (fun i j => mass ((s.erase i).erase j) p ((k : ℤ)-1))

lemma line_cap₂ (s : Finset ι) (p v : ι → ℝ) (t : ℝ) (k : ℕ) :
    HasDerivAt (deriv (fun z => ex s (line p v z) (cap k))) (-quad s k (line p v t) v) t := by
  convert line_deriv₂ s p v t (cap k) using 1
  simp [quad, bil, mass, dif_cap k, ex_neg, mul_neg, sum_neg_distrib]

lemma continuous_quad (s : Finset ι) (k : ℕ) : Continuous (fun w : (ι → ℝ) × (ι → ℝ) => quad s k w.1 w.2) := by
  unfold quad bil mass ex
  fun_prop

noncomputable def zeroes (s : Finset ι) (p : ι → ℝ) : Finset ι := by classical exact s.filter (fun i => p i = 0)
noncomputable def ones (s : Finset ι) (p : ι → ℝ) : Finset ι := by classical exact s.filter (fun i => p i = 1)
noncomputable def fracs (s : Finset ι) (p : ι → ℝ) : Finset ι := by classical exact s.filter (fun i => p i ≠ 0 ∧ p i ≠ 1)

lemma mass_ins {s : Finset ι} {i : ι} (hi : i ∉ s) (p : ι → ℝ) (m : ℤ) :
    mass (insert i s) p m = (1-p i) * mass s p m + p i * mass s p (m-1) := by
  have harg : (fun l : ℕ => if ((l+1 : ℕ) : ℤ) = m then (1 : ℝ) else 0) =
      (fun l : ℕ => if (l : ℤ) = m-1 then (1 : ℝ) else 0) := by
    funext l
    have he : ((l+1 : ℕ) : ℤ) = m ↔ (l : ℤ) = m-1 := by omega
    simp only [he]
  unfold mass
  rw [ex_ins hi]
  exact congrArg (fun g => (1-p i)*ex s p (fun l => if (l:ℤ)=m then 1 else 0) + p i*ex s p g) harg

lemma mass_fracs (p : ι → ℝ) (s : Finset ι) (m : ℤ) :
    mass s p m = mass (fracs s p) p (m - (ones s p).card) := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => simp [fracs, ones]
  | @insert i s hi ih =>
    rw [mass_ins hi, ih m, ih (m-1)]
    by_cases h0 : p i = 0
    · simp [fracs, ones, filter_insert, h0]
    by_cases h1 : p i = 1
    · have hnot : i ∉ ones s p := by simp [ones, hi]
      simp only [h1, sub_self, zero_mul, one_mul, zero_add, ones, fracs, filter_insert,
        ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, and_false, if_false, if_true]
      rw [card_insert_of_notMem (show i ∉ s.filter (fun j => p j = 1) from hnot)]
      congr 1
      push_cast
      ring
    · have hnot : i ∉ fracs s p := by simp [fracs, hi]
      have hf : fracs (insert i s) p = insert i (fracs s p) := by simp [fracs, filter_insert, h0, h1]
      have ho : ones (insert i s) p = ones s p := by simp [ones, filter_insert, h1]
      rw [hf, ho, mass_ins hnot]
      rw [show m-1-(ones s p).card = m-(ones s p).card-1 by ring]

noncomputable def bin (r : ℕ) (a : ℝ) (m : ℤ) : ℝ :=
  if 0 ≤ m then (r.choose m.toNat : ℝ) * a^m.toNat * (1-a)^(r-m.toNat) else 0

lemma mass_bin (s : Finset ι) (p : ι → ℝ) (a : ℝ) (m : ℤ) (hp : ∀ i ∈ s, p i = a) :
    mass s p m = bin s.card a m := by
  classical
  by_cases hm : 0 ≤ m
  · have hcast : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm
    rw [← hcast]
    simp only [mass, ex, bin, Int.natCast_nonneg, if_true, Int.toNat_natCast, Int.natCast_inj,
      ite_mul, zero_mul, ← sum_filter, ← powersetCard_eq_filter]
    trans ∑ u ∈ s.powersetCard m.toNat, a^m.toNat * (1-a)^(s.card-m.toNat)
    · apply sum_congr rfl
      intro u hu
      rcases mem_powersetCard.mp hu with ⟨hs, hc⟩
      have hp₁ : (∏ i ∈ u, p i) = ∏ _ ∈ u, a := prod_congr rfl (fun i hi => hp i (hs hi))
      have hp₂ : (∏ i ∈ s \ u, (1-p i)) = ∏ _ ∈ s \ u, (1-a) :=
        prod_congr rfl (fun i hi => by rw [hp i (mem_sdiff.mp hi).1])
      rw [hp₁, hp₂]
      simp [hc, card_sdiff_of_subset hs]
    · simp [card_powersetCard, mul_assoc]
  · rw [bin, if_neg hm]
    apply sum_eq_zero
    intro u hu
    simp [show (u.card : ℤ) ≠ m by omega]

lemma bin_pos {r : ℕ} {a : ℝ} {m : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 1) : 0 ≤ bin r a m := by
  unfold bin
  split <;> positivity

lemma bin_nat (r m : ℕ) (a : ℝ) : bin r a m = (r.choose m : ℝ)*a^m*(1-a)^(r-m) := by
  simp [bin]

lemma bin_fact (m l : ℕ) (a : ℝ) :
    bin (m+l) a m = ((m+l).factorial : ℝ) / ((m.factorial : ℝ)*l.factorial) * a^m * (1-a)^l := by
  rw [bin_nat, Nat.add_sub_cancel_left]
  have h := Nat.choose_mul_factorial_mul_factorial (n := m+l) (k := m) (by omega)
  rw [Nat.add_sub_cancel_left] at h
  have hh : ((m+l).choose m : ℝ) * (m.factorial : ℝ) * (l.factorial : ℝ) = ((m+l).factorial : ℝ) := by exact_mod_cast h
  rw [show ((m+l).choose m : ℝ) = ((m+l).factorial : ℝ)/((m.factorial : ℝ)*l.factorial) from
    (eq_div_iff (by positivity)).2 (by simpa [mul_assoc] using hh)]

lemma bin_inc_left (m l : ℕ) (a : ℝ) :
    ((m+1 : ℕ) : ℝ) * bin (m+1+l) a (↑(m+1 : ℕ)) = ((m+1+l : ℕ) : ℝ) * a * bin (m+l) a m := by
  rw [bin_fact (m+1) l, bin_fact m l, show m+1+l = (m+l)+1 by omega,
    Nat.factorial_succ (m+l), Nat.factorial_succ m, pow_succ]
  push_cast
  field_simp

lemma bin_inc_right (m l : ℕ) (a : ℝ) :
    ((l+1 : ℕ) : ℝ) * bin (m+(l+1)) a m = ((m+(l+1) : ℕ) : ℝ) * (1-a) * bin (m+l) a m := by
  rw [bin_fact m (l+1), bin_fact m l, show m+(l+1) = (m+l)+1 by omega,
    Nat.factorial_succ (m+l), Nat.factorial_succ l, pow_succ]
  push_cast
  field_simp

lemma bin_drop_left (r m : ℕ) (a : ℝ) (hm : 0 < m) (hr : m ≤ r) :
    (m : ℝ) * bin r a m = (r : ℝ) * a * bin (r-1) a (↑(m-1 : ℕ)) := by
  have h := bin_inc_left (m-1) (r-m) a
  rwa [show m-1+1=m by omega, show m+(r-m)=r by omega, show m-1+(r-m)=r-1 by omega] at h

lemma bin_drop_right (r m : ℕ) (a : ℝ) (hm : m < r) :
    ((r-m : ℕ) : ℝ) * bin r a m = (r : ℝ) * (1-a) * bin (r-1) a m := by
  have h := bin_inc_right m (r-m-1) a
  rwa [show r-m-1+1=r-m by omega, show m+(r-m)=r by omega, show m+(r-m-1)=r-1 by omega] at h

lemma bin_table (r m : ℕ) (a : ℝ) (hm : 0 < m) (hr : m < r) (ha : 0 < a) (ha' : a < 1)
    (havg : (r : ℝ) * a = m) :
    bin (r-1) a ((m : ℤ)-1) = bin r a m ∧
    bin (r-1) a m = bin r a m ∧
    bin r a ((m : ℤ)-1) ≤ bin r a m ∧
    bin r a ((m : ℤ)+1) ≤ bin r a m ∧
    (r : ℝ) * (bin (r-2) a ((m : ℤ)-1) - bin r a m) = bin (r-2) a ((m : ℤ)-1) ∧
    bin r a m ≤ bin (r-2) a ((m : ℤ)-1) := by
  have hcast : (↑(m-1 : ℕ) : ℤ) = m-1 := by omega
  have hq : (r : ℝ)*(1-a) = (r : ℝ)-m := by linarith
  have h₁ := bin_drop_left r m a hm hr.le
  rw [havg, hcast] at h₁
  have h₁' : bin (r-1) a ((m : ℤ)-1) = bin r a m := by
    exact (mul_left_cancel₀ (by exact_mod_cast hm.ne') h₁).symm
  have h₂ := bin_drop_right r m a hr
  rw [Nat.cast_sub hr.le, hq] at h₂
  have h₂' : bin (r-1) a m = bin r a m := by
    exact (mul_left_cancel₀ (sub_ne_zero.mpr (by exact_mod_cast hr.ne')) h₂).symm
  have h₃ := bin_drop_right r (m-1) a (by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hcast, hq, h₁'] at h₃
  simp only [Nat.cast_one] at h₃
  have h₄ := bin_drop_left r (m+1) a (by omega) (by omega)
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one, havg, h₂'] at h₄
  have h₅ := bin_drop_left (r-1) m a hm (by omega)
  rw [h₂', Nat.cast_sub (by omega), Nat.cast_one, hcast, show r-1-1 = r-2 by omega, ← havg] at h₅
  have h₅' : (r : ℝ)*bin r a m = ((r : ℝ)-1)*bin (r-2) a ((m : ℤ)-1) := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination h₅
  have hd : 0 ≤ bin r a m := bin_pos ha.le ha'.le
  have hc : 0 ≤ bin (r-2) a ((m : ℤ)-1) := bin_pos ha.le ha'.le
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hq' : 0 ≤ (r : ℝ)-m := by exact sub_nonneg.mpr (by exact_mod_cast hr.le)
  have ha₃ : bin r a ((m : ℤ)-1) ≤ bin r a m := by
    by_contra! hh
    have h := mul_pos (show 0 < (r : ℝ)-((m : ℝ)-1) by linarith) (sub_pos.mpr hh)
    nlinarith
  have ha₄ : bin r a ((m : ℤ)+1) ≤ bin r a m := by
    by_contra! hh
    have h := mul_pos (show 0 < (m : ℝ)+1 by positivity) (sub_pos.mpr hh)
    nlinarith
  refine ⟨h₁', h₂', ha₃, ha₄, by linarith, ?_⟩
  by_contra! HH
  nlinarith [mul_pos hr' (sub_pos.mpr HH)]

noncomputable def mask (u : Finset ι) (i j : ι) : ℝ := if i ∈ u ∧ j ∈ u then 1 else 0

lemma bil_add (s : Finset ι) (v : ι → ℝ) (a b : ι → ι → ℝ) :
    bil s v (fun i j => a i j + b i j) = bil s v a + bil s v b := by
  simp [bil, mul_add, sum_add_distrib]

lemma bil_scale (s : Finset ι) (v : ι → ℝ) (a : ι → ι → ℝ) (c : ℝ) :
    bil s v (fun i j => c * a i j) = c * bil s v a := by
  simp [bil, mul_sum, mul_left_comm]

lemma bil_congr (s : Finset ι) (v : ι → ℝ) {a b : ι → ι → ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ s.erase i, a i j = b i j) : bil s v a = bil s v b := by
  unfold bil
  apply sum_congr rfl
  intro i hi
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [h i hi j hj]

lemma bil_mask (s u : Finset ι) (hu : u ⊆ s) (v : ι → ℝ) :
    bil s v (mask u) = (∑ i ∈ u, v i)^2 - ∑ i ∈ u, (v i)^2 := by
  unfold bil
  calc
    _ = ∑ i ∈ u, v i * ∑ j ∈ s.erase i, v j * mask u i j := by
      symm
      apply sum_subset hu
      intro i _ hi
      simp [mask, hi]
    _ = ∑ i ∈ u, v i * (∑ j ∈ u.erase i, v j) := by
      apply sum_congr rfl
      intro i hi
      congr 1
      have hfilter : (s.erase i).filter (· ∈ u) = u.erase i := by
        ext j
        exact ⟨fun h => mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩,
          fun h => mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp h).1, hu (mem_erase.mp h).2⟩, (mem_erase.mp h).2⟩⟩
      simp only [mask, hi, true_and, mul_ite, mul_one, mul_zero, ← sum_filter, hfilter]
    _ = ∑ i ∈ u, v i * ((∑ j ∈ u, v j) - v i) := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_erase_add u v hi]
      ring
    _ = _ := by simp [mul_sub, sum_sub_distrib, ← sum_mul, pow_two]

lemma group_bound (s z o f : Finset ι) (hz : z ⊆ s) (ho : o ⊆ s) (hf : f ⊆ s)
    (hcover : ∀ i ∈ s, (if i∈z then 1 else (0:ℝ)) + (if i∈o then 1 else 0) + (if i∈f then 1 else 0) = 1)
    (v : ι → ℝ) (hv : ∑ i ∈ s, v i = 0) (d a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : d ≤ c) (had : a ≤ d) (hbd : b ≤ d)
    (hr : (f.card : ℝ) * (c-d) ≤ c) (w : ι → ι → ℝ)
    (hw : ∀ i ∈ s, ∀ j ∈ s.erase i, w i j = d + (a-d)*mask z i j + (b-d)*mask o i j + (c-d)*mask f i j) :
    bil s v w ≤ 0 := by
  classical
  have hquad : (∑ i ∈ s, (v i)^2) = (∑ i ∈ z, (v i)^2) + (∑ i ∈ o, (v i)^2) + (∑ i ∈ f, (v i)^2) := by
    have filt (u : Finset ι) (hu : u ⊆ s) : s.filter (· ∈ u) = u := by
      ext i
      exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hu h,h⟩⟩
    rw [← filt z hz, ← filt o ho, ← filt f hf, sum_filter, sum_filter, sum_filter,
      ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have h := hcover i hi
    by_cases h₁ : i ∈ z <;> by_cases h₂ : i ∈ o <;> by_cases h₃ : i ∈ f <;> simp_all
  rw [bil_congr s v (fun i hi j hj => by rw [hw i hi j hj]; simp [mask, hi, mem_of_mem_erase hj] :
    ∀ i ∈ s, ∀ j ∈ s.erase i, w i j = d*mask s i j + (a-d)*mask z i j + (b-d)*mask o i j + (c-d)*mask f i j)]
  rw [bil_add, bil_add, bil_add, bil_scale, bil_scale, bil_scale, bil_scale,
    bil_mask s s Subset.rfl, bil_mask s z hz, bil_mask s o ho, bil_mask s f hf, hv, hquad]
  have Hz : 0 ≤ ∑ i ∈ z, v i^2 := sum_nonneg fun _ _ => sq_nonneg _
  have Ho : 0 ≤ ∑ i ∈ o, v i^2 := sum_nonneg fun _ _ => sq_nonneg _
  have Hf : 0 ≤ ∑ i ∈ f, v i^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ i ∈ f, v i)^2 ≤ (f.card : ℝ) * ∑ i ∈ f, v i^2 := sq_sum_le_card_mul_sum_sq
  have hprod := mul_le_mul_of_nonneg_left hcs (sub_nonneg.mpr hc)
  have hprod' := mul_le_mul_of_nonneg_right hr Hf
  have H := hprod.trans (by convert hprod' using 1; ring)
  nlinarith [mul_nonneg ha Hz, mul_nonneg hb Ho,
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr had) (sq_nonneg (∑ i ∈ z, v i)),
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbd) (sq_nonneg (∑ i ∈ o, v i))]

lemma card_filter_del {s : Finset ι} {i : ι} (hi : i ∈ s) (P : ι → Prop) [DecidablePred P] :
    ((s.erase i).filter P).card + (if P i then 1 else 0) = (s.filter P).card := by
  have he : (s.erase i).filter P = (s.filter P).erase i := by
    ext j
    simp only [mem_filter, mem_erase]
    tauto
  rw [he]
  by_cases h : P i
  · have hh : i ∈ s.filter P := mem_filter.mpr ⟨hi,h⟩
    simp only [h, if_true]
    exact card_erase_add_one hh
  · rw [if_neg h, add_zero, erase_eq_of_notMem (by simpa [hi] using h)]

lemma classify (x : ℝ) : (x=0 ∧ x≠1) ∨ (x≠0 ∧ x=1) ∨ (x≠0 ∧ x≠1) := by
  by_cases h0 : x=0
  · simp [h0]
  by_cases h1 : x=1 <;> simp [h0,h1]

lemma sum_groups {κ : Type*} (s : Finset κ) (p : κ → ℝ) (a : ℝ) (hp : ∀ i ∈ fracs s p, p i = a) :
    (∑ i ∈ s, p i) = ((ones s p).card : ℝ) + ((fracs s p).card : ℝ)*a := by
  classical
  have h : ∀ i ∈ s, p i = (if p i = 1 then (1:ℝ) else 0) + (if p i ≠ 0 ∧ p i ≠ 1 then a else 0) := by
    intro i hi
    by_cases h0 : p i = 0
    · simp [h0]
    by_cases h1 : p i = 1
    · simp [h1]
    · simpa [h0,h1] using hp i (by simp [fracs, hi, h0,h1])
  rw [sum_congr rfl h, sum_add_distrib, ← sum_filter, ← sum_filter]
  simp [ones, fracs]

set_option maxHeartbeats 600000 in
lemma tables {s : Finset ι} {p : ι → ℝ} (k m : ℕ) (hm : k = (ones s p).card + m)
    (bval : ℕ → ℤ → ℝ) (d A B C : ℝ)
    (hD : bval (fracs s p).card m = d)
    (hA : bval (fracs s p).card ((m : ℤ)-1) = A)
    (hB : bval (fracs s p).card ((m : ℤ)+1) = B)
    (hC : (fracs s p).Nonempty → bval ((fracs s p).card-2) ((m : ℤ)-1) = C)
    (hE : (fracs s p).Nonempty → bval ((fracs s p).card-1) ((m : ℤ)-1) = d)
    (hF : (fracs s p).Nonempty → bval ((fracs s p).card-1) m = d)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s.erase i) :
    let t := (s.erase i).erase j
    bval (fracs t p).card ((k : ℤ)-1-(ones t p).card) =
      d + (A-d)*mask (zeroes s p) i j + (B-d)*mask (ones s p) i j + (C-d)*mask (fracs s p) i j := by
  classical
  let r := (fracs s p).card
  change bval r (m : ℤ) = d at hD
  change bval r ((m : ℤ)-1) = A at hA
  change bval r ((m : ℤ)+1) = B at hB
  change (fracs s p).Nonempty → bval (r-2) ((m : ℤ)-1) = C at hC
  change (fracs s p).Nonempty → bval (r-1) ((m : ℤ)-1) = d at hE
  change (fracs s p).Nonempty → bval (r-1) (m : ℤ) = d at hF
  let t := (s.erase i).erase j
  change bval (fracs t p).card ((k : ℤ)-1-(ones t p).card) = _
  have cf₁ := card_filter_del hi (fun i => p i ≠ 0 ∧ p i ≠ 1)
  have cf₂ := card_filter_del hj (fun i => p i ≠ 0 ∧ p i ≠ 1)
  have co₁ := card_filter_del hi (fun i => p i = 1)
  have co₂ := card_filter_del hj (fun i => p i = 1)
  change (fracs (s.erase i) p).card + _ = r at cf₁
  change (fracs t p).card + _ = (fracs (s.erase i) p).card at cf₂
  change (ones (s.erase i) p).card + _ = (ones s p).card at co₁
  change (ones t p).card + _ = (ones (s.erase i) p).card at co₂
  rw [show (fracs t p).card = r - (if p i ≠ 0 ∧ p i ≠ 1 then 1 else 0) -
    (if p j ≠ 0 ∧ p j ≠ 1 then 1 else 0) by split_ifs at cf₁ cf₂ ⊢ <;> omega]
  rw [show (k : ℤ)-1-(ones t p).card = (m : ℤ)-1 + (if p i = 1 then 1 else 0) + (if p j = 1 then 1 else 0) by
    split_ifs at co₁ co₂ ⊢ <;> omega]
  have hj' := mem_of_mem_erase hj
  have hn₁ (h0 : p i ≠ 0) (h1 : p i ≠ 1) : (fracs s p).Nonempty := ⟨i, by simp [fracs,hi,h0,h1]⟩
  have hn₂ (h0 : p j ≠ 0) (h1 : p j ≠ 1) : (fracs s p).Nonempty := ⟨j, by simp [fracs,hj',h0,h1]⟩
  rcases classify (p i) with ⟨i0,i1⟩ | ⟨i0,i1⟩ | ⟨i0,i1⟩ <;>
    rcases classify (p j) with ⟨j0,j1⟩ | ⟨j0,j1⟩ | ⟨j0,j1⟩ <;>
    simp [mask, zeroes, ones, fracs, hi, hj', i0,i1,j0,j1, Nat.sub_sub, sub_add_cancel] <;>
    first | exact hA | exact hB | exact hD | exact hC (hn₁ i0 i1) |
      exact hE (hn₁ i0 i1) | exact hE (hn₂ j0 j1) | exact hF (hn₁ i0 i1) | exact hF (hn₂ j0 j1)

set_option maxHeartbeats 600000 in
lemma uniform_quad (s : Finset ι) (k : ℕ) (p v : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (hs : ∑ i ∈ s, p i = (k : ℝ)) (hv : ∑ i ∈ s, v i = 0)
    (huni : ∀ i ∈ fracs s p, ∀ j ∈ fracs s p, p i = p j) : quad s k p v ≤ 0 := by
  classical
  obtain ⟨a,ha,hu⟩ : ∃ a ∈ Set.Icc (0:ℝ) 1, ∀ i ∈ fracs s p, p i = a := by
    by_cases h : (fracs s p).Nonempty
    · obtain ⟨i,hi⟩ := h
      exact ⟨p i,hp i, fun j hj => huni j hj i hi⟩
    · refine ⟨0,by simp,?_⟩
      exact fun i hi => (h ⟨i,hi⟩).elim
  let r := (fracs s p).card
  let o := (ones s p).card
  have hsum : (k : ℝ) = (o : ℝ) + (r : ℝ)*a := hs.symm.trans (sum_groups s p a hu)
  have hok : o ≤ k := by
    have h : (o : ℝ) ≤ k := by linarith [mul_nonneg (Nat.cast_nonneg r) ha.1]
    exact_mod_cast h
  let m := k - o
  have hm : k = (ones s p).card + m := by dsimp [o,m]; omega
  have havg : (r : ℝ)*a = m := by
    dsimp only [m]
    rw [Nat.cast_sub hok]
    linarith
  let D := bin r a m
  let A := bin r a ((m : ℤ)-1)
  let B := bin r a ((m : ℤ)+1)
  let C := if r = 0 then D else bin (r-2) a ((m : ℤ)-1)
  have hn (h : (fracs s p).Nonempty) : r ≠ 0 := (card_pos.mpr h).ne'
  have hprops : A ≤ D ∧ B ≤ D ∧ D ≤ C ∧ (r : ℝ)*(C-D) ≤ C ∧
      ((fracs s p).Nonempty → bin (r-1) a ((m : ℤ)-1) = D) ∧
      ((fracs s p).Nonempty → bin (r-1) a m = D) := by
    by_cases h : (fracs s p).Nonempty
    · obtain ⟨i,hi⟩ := h
      have hi' := (mem_filter.mp (show i ∈ s.filter (fun j => p j ≠ 0 ∧ p j ≠ 1) from hi)).2
      rw [hu i hi] at hi'
      have ha₀ := lt_of_le_of_ne ha.1 hi'.1.symm
      have ha₁ := lt_of_le_of_ne ha.2 hi'.2
      have hr : 0 < (r : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)
      have hm₀ : 0 < m := by
        have h' : 0 < (m : ℝ) := havg ▸ mul_pos hr ha₀
        exact_mod_cast h'
      have hm₁ : m < r := by
        have h' : (m : ℝ) < r := by rw [← havg]; nlinarith [mul_pos hr (sub_pos.mpr ha₁)]
        exact_mod_cast h'
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := bin_table r m a hm₀ hm₁ ha₀ ha₁ havg
      have hc : C = bin (r-2) a ((m : ℤ)-1) := if_neg (hn ⟨i,hi⟩)
      exact ⟨h₃,h₄,hc ▸ h₆,by rw [hc]; exact h₅.le,fun _ => h₁,fun _ => h₂⟩
    · have hr : r = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
      have hm₀ : m = 0 := by
        have hh := havg
        rw [hr,Nat.cast_zero,zero_mul] at hh
        exact_mod_cast hh.symm
      have hD : D = 1 := by simp [D,hr,hm₀,bin]
      have hA : A = 0 := by norm_num [A,hr,hm₀,bin]
      have hB : B = 0 := by norm_num [B,hr,hm₀,bin]
      refine ⟨by simp [hA,hD],by simp [hB,hD],by simp [C,hr],by simp [C,hr,hD],fun h' => (h h').elim,fun h' => (h h').elim⟩
  rcases hprops with ⟨hAD,hBD,hDC,hC,hE,hF⟩
  have hcov (i : ι) (hi : i ∈ s) :
      (if i ∈ zeroes s p then 1 else (0:ℝ)) + (if i ∈ ones s p then 1 else 0) +
      (if i ∈ fracs s p then 1 else 0) = 1 := by
    rcases classify (p i) with ⟨h0,h1⟩ | ⟨h0,h1⟩ | ⟨h0,h1⟩ <;>
      norm_num [zeroes,ones,fracs,hi,h0,h1]
  unfold quad
  refine group_bound s (zeroes s p) (ones s p) (fracs s p)
    (filter_subset _ _) (filter_subset _ _) (filter_subset _ _) hcov v hv D A B C
    (bin_pos ha.1 ha.2) (bin_pos ha.1 ha.2) hDC hAD hBD hC _ ?_
  intro i hi j hj
  let t := (s.erase i).erase j
  change mass t p ((k : ℤ)-1) = _
  have hsub : t ⊆ s := fun e he => mem_of_mem_erase (mem_of_mem_erase he)
  rw [mass_fracs, mass_bin _ p a _ (fun e he => by
    have hh := mem_filter.mp (show e ∈ t.filter (fun j => p j ≠ 0 ∧ p j ≠ 1) from he)
    exact hu e (mem_filter.mpr ⟨hsub hh.1,hh.2⟩))]
  exact tables k m hm (fun n => bin n a) D A B C rfl rfl rfl
    (fun h => (if_neg (hn h)).symm) hE hF hi hj

noncomputable def mix (i j : ι) (l : ℝ) (p : ι → ℝ) (e : ι) : ℝ :=
  if e = i then (p i + p j)/2 + l * ((p i - p j)/2)
  else if e = j then (p i + p j)/2 - l * ((p i - p j)/2) else p e

lemma mix_at_i {i j : ι} (l : ℝ) (p : ι → ℝ) :
  mix i j l p i = (p i+p j)/2 + l*((p i-p j)/2) := by simp [mix]

lemma mix_at_j {i j : ι} (hij : i ≠ j) (l : ℝ) (p : ι → ℝ) :
  mix i j l p j = (p i+p j)/2 - l*((p i-p j)/2) := by simp [mix, Ne.symm hij]

lemma pair_sum {s : Finset ι} {i j : ι} (hi : i ∈ s) (hj : j ∈ s.erase i) (f : ι → ℝ) :
    (∑ e ∈ s, f e) = f i + f j + ∑ e ∈ (s.erase i).erase j, f e := by
  have h₁ := sum_erase_add s f hi
  have h₂ := sum_erase_add (s.erase i) f hj
  linarith

lemma mix_sum {s : Finset ι} {i j : ι} (hi : i ∈ s) (hj : j ∈ s.erase i) (l : ℝ) (p : ι → ℝ) :
    (∑ e ∈ s, mix i j l p e) = ∑ e ∈ s, p e := by
  have hij : i ≠ j := (mem_erase.mp hj).1.symm
  have hrest : (∑ e ∈ (s.erase i).erase j, mix i j l p e) = ∑ e ∈ (s.erase i).erase j, p e := by
    apply sum_congr rfl
    intro e he
    simp [mix, (mem_erase.mp he).1, (mem_erase.mp (mem_erase.mp he).2).1]
  rw [pair_sum hi hj, pair_sum hi hj p, mix_at_i, mix_at_j hij, hrest]
  ring

lemma mix_sq {s : Finset ι} {i j : ι} (hi : i ∈ s) (hj : j ∈ s.erase i) (p : ι → ℝ) (hp : p i ≠ p j) :
    (∑ e ∈ s, (mix i j 0 p e)^2) < ∑ e ∈ s, (p e)^2 := by
  have hij : i ≠ j := (mem_erase.mp hj).1.symm
  have hrest : (∑ e ∈ (s.erase i).erase j, (mix i j 0 p e)^2) = ∑ e ∈ (s.erase i).erase j, (p e)^2 := by
    apply sum_congr rfl
    intro e he
    simp [mix, (mem_erase.mp he).1, (mem_erase.mp (mem_erase.mp he).2).1]
  rw [pair_sum hi hj, pair_sum hi hj (fun e => (p e)^2)]
  simp only [mix_at_i, mix_at_j hij, zero_mul, add_zero, sub_zero, hrest]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hp)]

lemma ex_mix {s : Finset ι} {i j : ι} (hi : i ∈ s) (hj : j ∈ s.erase i) (l : ℝ) (p : ι → ℝ) (g : ℕ → ℝ) :
    ex s (mix i j l p) g = (1-l^2) * ex s (mix i j 0 p) g + l^2 * ex s p g := by
  have hij : i ≠ j := (mem_erase.mp hj).1.symm
  let r := (s.erase i).erase j
  have hx (u : ι → ℝ) : ex s u g =
      (1-u i)*((1-u j)*ex r u g + u j * ex r u (fun m => g (m+1))) +
      u i*((1-u j)*ex r u (fun m => g (m+1)) + u j * ex r u (fun m => g (m+1+1))) := by
    rw [ex_erase hi, ex_erase hj, ex_erase hj]
  have hm (L : ℝ) (g₀ : ℕ → ℝ) : ex r (mix i j L p) g₀ = ex r p g₀ := by
    apply ex_congr
    intro e he
    simp [mix, (mem_erase.mp he).1, (mem_erase.mp (mem_erase.mp he).2).1]
  rw [hx (mix i j l p), hx (mix i j 0 p), hx p]
  simp only [hm, mix_at_i, mix_at_j hij]
  ring

lemma mix_line (i j : ι) (l : ℝ) (p v : ι → ℝ) (t : ℝ) :
    mix i j l (line p v t) = line (mix i j l p) (mix i j l v) t := by
  funext e
  by_cases h : e = i
  · simp only [mix,line,if_pos h]
    ring
  · by_cases h' : e = j
    · simp only [mix,line,if_neg h,if_pos h']
      ring
    · simp only [mix,line,if_neg h,if_neg h']

lemma quad_mix {s : Finset ι} {i j : ι} (hi : i ∈ s) (hj : j ∈ s.erase i) (l : ℝ) (k : ℕ) (p v : ι → ℝ) :
    quad s k (mix i j l p) (mix i j l v) = (1-l^2)*quad s k (mix i j 0 p) (mix i j 0 v) + l^2*quad s k p v := by
  let F := fun L t => ex s (line (mix i j L p) (mix i j L v) t) (cap k)
  let G := fun t => ex s (line p v t) (cap k)
  have hF : F l = fun t => (1-l^2)*F 0 t + l^2*G t := by
    funext t
    simpa only [F,G,mix_line] using ex_mix hi hj l (line p v t) (cap k)
  have hD : deriv (F l) = fun t => (1-l^2)*deriv (F 0) t + l^2*deriv G t := by
    funext t
    rw [hF]
    have h₁ := (line_deriv s (mix i j 0 p) (mix i j 0 v) t (cap k)).differentiableAt.hasDerivAt
    have h₂ := (line_deriv s p v t (cap k)).differentiableAt.hasDerivAt
    exact ((h₁.const_mul _).add (h₂.const_mul _)).deriv
  have hd := ((line_cap₂ s (mix i j 0 p) (mix i j 0 v) 0 k).const_mul (1-l^2)).add
    ((line_cap₂ s p v 0 k).const_mul (l^2))
  change HasDerivAt (fun t => (1-l^2)*deriv (F 0) t + l^2*deriv G t) _ 0 at hd
  rw [← hD] at hd
  have hh := (line_cap₂ s (mix i j l p) (mix i j l v) 0 k).unique hd
  have hzero (p v : ι → ℝ) : line p v 0 = p := by funext e; simp [line]
  simp only [hzero] at hh
  linarith

lemma mix_zero_box {p : ι → ℝ} (i j : ι) (a b : ℝ) (hp : ∀ e, p e ∈ Set.Icc a b) :
    ∀ e, mix i j 0 p e ∈ Set.Icc a b := by
  intro e
  unfold mix
  have ha := hp i
  have hb := hp j
  have h : (p i+p j)/2 ∈ Set.Icc a b := ⟨by linarith [ha.1,hb.1], by linarith [ha.2,hb.2]⟩
  split_ifs
  · simpa only [zero_mul, add_zero] using h
  · simpa only [zero_mul, sub_zero] using h
  · exact hp e

lemma mix_end {p : ι → ℝ} {i j : ι} (hp : ∀ e, p e ∈ Set.Icc 0 1)
    (hpj : 0 < p j) (hpi : p i < 1) (hij : p j < p i) :
    ∃ l > 1, (∀ e, mix i j l p e ∈ Set.Icc 0 1) ∧ (mix i j l p i = 1 ∨ mix i j l p j = 0) := by
  let a := (p i+p j)/2
  let d := (p i-p j)/2
  let b := min a (1-a)
  have hd : 0 < d := by dsimp [d]; linarith
  have ha : d < a := by dsimp [d,a]; linarith
  have hb : d < 1-a := by dsimp [d,a]; linarith
  have he : i ≠ j := fun h => hij.ne (by rw [h])
  refine ⟨b/d, (lt_div_iff₀ hd).2 (by simpa [b] using lt_min ha hb), ?_, ?_⟩
  · intro e
    unfold mix
    change (if e = i then a + b/d*d else if e = j then a-b/d*d else p e) ∈ Set.Icc 0 1
    have hba : b ≤ a := min_le_left _ _
    have hbb : b ≤ 1-a := min_le_right _ _
    have hpos : 0 ≤ b := (lt_min ha hb).le.trans' hd.le
    rw [div_mul_cancel₀ _ hd.ne']
    split_ifs
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact hp e
  · rw [mix_at_i, mix_at_j he]
    change a+b/d*d=1 ∨ a-b/d*d=0
    rw [div_mul_cancel₀ _ hd.ne']
    rcases le_total a (1-a) with h|h
    · right; simp [b,min_eq_left h]
    · left; rw [show b=1-a from min_eq_right h]; ring

set_option maxHeartbeats 600000 in
lemma reduce_uniform [Fintype ι] (s : Finset ι) (k : ℝ)
    (H : (ι → ℝ) → (ι → ℝ) → ℝ)
    (hc : Continuous (fun w : (ι → ℝ) × (ι → ℝ) => H w.1 w.2))
    (hmix : ∀ i ∈ s, ∀ j ∈ s.erase i, ∀ l p v,
      H (mix i j l p) (mix i j l v) = (1-l^2)*H (mix i j 0 p) (mix i j 0 v) + l^2*H p v)
    (huniform : ∀ p v : ι → ℝ, (∀ i, p i ∈ Set.Icc 0 1) → (∑ i ∈ s, p i) = k → (∑ i ∈ s, v i) = 0 →
      (∀ i ∈ fracs s p, ∀ j ∈ fracs s p, p i = p j) → H p v ≤ 0)
    (p v : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) (hs : ∑ i ∈ s, p i = k) (hv : ∑ i ∈ s, v i = 0) : H p v ≤ 0 := by
  classical
  generalize hn : (fracs s p).card = n
  induction n using Nat.strong_induction_on generalizing p v with
  | h n ih =>
    by_contra! hpos
    let F := fracs s p
    let B := ∑ i : ι, |v i|
    let c := H p v
    let K : Set ((ι → ℝ) × (ι → ℝ)) :=
      (Set.Icc (0 : ι → ℝ) 1).prod (Set.Icc (fun _ : ι => -B) (fun _ => B)) ∩
      {w | (∑ i ∈ s, w.1 i) = k ∧ (∑ i ∈ s, w.2 i) = 0 ∧ c ≤ H w.1 w.2 ∧
        ∀ i ∈ s \ F, w.1 i = p i}
    have hK : IsCompact K := by
      apply (isCompact_Icc.prod isCompact_Icc).inter_right
      refine (isClosed_eq (by fun_prop) continuous_const).inter ((isClosed_eq (by fun_prop) continuous_const).inter
        ((isClosed_le continuous_const hc).inter ?_))
      change IsClosed {w : (ι → ℝ) × (ι → ℝ) | ∀ i ∈ s \ F, w.1 i = p i}
      have Hpin : {w : (ι → ℝ) × (ι → ℝ) | ∀ i ∈ s \ F, w.1 i = p i} =
        ⋂ i : ι, ⋂ (_ : i ∈ s \ F), {w : (ι → ℝ) × (ι → ℝ) | w.1 i = p i} := by ext w; simp
      rw [Hpin]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
    have hinit : (p,v) ∈ K := by
      refine ⟨⟨⟨fun i => (hp i).1, fun i => (hp i).2⟩, ?_⟩, hs, hv, le_rfl, fun _ _ => rfl⟩
      have hb (i : ι) : |v i| ≤ B := single_le_sum (fun j _ => abs_nonneg (v j)) (mem_univ i)
      exact ⟨fun i => (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩
    obtain ⟨⟨q,w⟩,hqK,hmin⟩ := hK.exists_isMinOn ⟨_,hinit⟩
      (f := fun x : (ι → ℝ) × (ι → ℝ) => ∑ i ∈ s, (x.1 i)^2) (by fun_prop)
    rcases hqK with ⟨⟨hq,hw⟩,hqs,hws,hH,hpin⟩
    have hqb (i : ι) : q i ∈ Set.Icc 0 1 := ⟨hq.1 i,hq.2 i⟩
    have hwb (i : ι) : w i ∈ Set.Icc (-B) B := ⟨hw.1 i,hw.2 i⟩
    have hpos' : 0 < H q w := hpos.trans_le hH
    have hnot : ¬ ∀ i ∈ fracs s q, ∀ j ∈ fracs s q, q i = q j :=
      fun h => (not_le_of_gt hpos') (huniform q w hqb hqs hws h)
    push Not at hnot
    obtain ⟨i,hi,j,hj,hij⟩ : ∃ i ∈ fracs s q, ∃ j ∈ fracs s q, q j < q i := by
      rcases hnot with ⟨i,hi,j,hj,hij⟩
      exact (lt_or_gt_of_ne hij).elim (fun h => ⟨j,hj,i,hi,h⟩) (fun h => ⟨i,hi,j,hj,h⟩)
    have hsub (u : ι → ℝ) (hpu : ∀ e ∈ s \ F, u e = p e) : fracs s u ⊆ F := by
      intro e he
      rw [fracs,mem_filter] at he
      by_contra hh
      have h := hpu e (mem_sdiff.mpr ⟨he.1,hh⟩)
      apply hh
      change e ∈ fracs s p
      exact mem_filter.mpr ⟨he.1,h ▸ he.2⟩
    have hiF := hsub q hpin hi
    have hjF := hsub q hpin hj
    have hip := mem_filter.mp (show i ∈ s.filter (fun e => q e ≠ 0 ∧ q e ≠ 1) from hi)
    have hjp := mem_filter.mp (show j ∈ s.filter (fun e => q e ≠ 0 ∧ q e ≠ 1) from hj)
    have hji : j ∈ s.erase i := mem_erase.mpr ⟨fun h => hij.ne (by rw [h]),hjp.1⟩
    have hpinned (l : ℝ) (e : ι) (he : e ∈ s \ F) : mix i j l q e = p e := by
      have heF := (mem_sdiff.mp he).2
      simpa only [mix, if_neg (show e ≠ i from fun h => heF (h ▸ hiF)),
        if_neg (show e ≠ j from fun h => heF (h ▸ hjF))] using hpin e he
    obtain ⟨l,hl,hlbox,hend⟩ := mix_end hqb
      (lt_of_le_of_ne (hqb j).1 hjp.2.1.symm) (lt_of_le_of_ne (hqb i).2 hip.2.2) hij
    have hlsub := hsub (mix i j l q) (hpinned l)
    have hnlt : (fracs s (mix i j l q)).card < n := by
      rw [← hn]
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.2 ⟨hlsub, ?_⟩
      intro h
      rcases hend with ha|ha
      · have hmem : i ∈ fracs s (mix i j l q) := h.symm ▸ hiF
        simp [fracs,ha] at hmem
      · have hmem : j ∈ fracs s (mix i j l q) := h.symm ▸ hjF
        simp [fracs,ha] at hmem
    have hlH : H (mix i j l q) (mix i j l w) ≤ 0 := ih _ hnlt _ _ hlbox
      ((mix_sum hip.1 hji l q).trans hqs) ((mix_sum hip.1 hji l w).trans hws) rfl
    have hL : 0 < l^2-1 := by nlinarith
    have hG : H q w ≤ H (mix i j 0 q) (mix i j 0 w) := by
      rw [hmix i hip.1 j hji] at hlH
      by_contra! hh
      nlinarith [mul_pos hL (sub_pos.mpr hh)]
    have hmem : (mix i j 0 q, mix i j 0 w) ∈ K := by
      refine ⟨⟨?_,?_⟩, (mix_sum hip.1 hji 0 q).trans hqs, (mix_sum hip.1 hji 0 w).trans hws, hH.trans hG, hpinned 0⟩
      · have h := mix_zero_box i j 0 1 hqb
        exact ⟨fun i => (h i).1,fun i => (h i).2⟩
      · have h := mix_zero_box i j (-B) B hwb
        exact ⟨fun i => (h i).1,fun i => (h i).2⟩
    exact (not_le_of_gt (mix_sq hip.1 hji q hij.ne.symm)) (hmin hmem)

lemma quad_nonpos [Fintype ι] (s : Finset ι) (k : ℕ) (p v : ι → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hs : ∑ i ∈ s, p i = (k : ℝ)) (hv : ∑ i ∈ s, v i = 0) : quad s k p v ≤ 0 :=
  reduce_uniform s k (quad s k) (continuous_quad s k)
    (fun _ hi _ hj l p v => quad_mix hi hj l k p v) (uniform_quad s k) p v hp hs hv

lemma convex_parameters (n k : ℕ) : Convex ℝ (OMA.S_mo_239529.parameterSet n k) := by
  intro x hx y hy a b ha hb hab
  change (∀ i, x i ∈ Set.Icc (0:ℝ) 1) ∧ ∑ i, x i = (k : ℝ) at hx
  change (∀ i, y i ∈ Set.Icc (0:ℝ) 1) ∧ ∑ i, y i = (k : ℝ) at hy
  refine ⟨fun i => ?_,?_⟩
  · change a*x i+b*y i ∈ Set.Icc (0:ℝ) 1
    refine ⟨add_nonneg (mul_nonneg ha (hx.1 i).1) (mul_nonneg hb (hy.1 i).1),?_⟩
    calc
      a*x i+b*y i ≤ a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left (hx.1 i).2 ha)
        (mul_le_mul_of_nonneg_left (hy.1 i).2 hb)
      _ = 1 := by simpa using hab
  · change ∑ i, (a*x i+b*y i) = (k : ℝ)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx.2, hy.2, ← add_mul, hab, one_mul]

lemma convex_expectation (n k : ℕ) : ConvexOn ℝ (OMA.S_mo_239529.parameterSet n k) (OMA.S_mo_239529.truncatedExpectation k) := by
  refine ⟨convex_parameters n k,?_⟩
  intro x hx y hy a b ha hb hab
  let v : Fin n → ℝ := fun i => y i-x i
  let s : Finset (Fin n) := univ
  let F := fun t => ex s (line x v t) (cap k)
  have hline (t : ℝ) : line x v t = (1-t) • x + t • y := by
    funext i
    change x i+t*(y i-x i) = (1-t)*x i+t*y i
    ring
  have hv : ∑ i ∈ s, v i = 0 := by
    change ∑ i, (y i-x i) = 0
    rw [sum_sub_distrib, hy.2, hx.2, sub_self]
  have hf : Differentiable ℝ F := fun t => (line_deriv s x v t (cap k)).differentiableAt
  have hf₂ : Differentiable ℝ (deriv F) := fun t => (line_cap₂ s x v t k).differentiableAt
  have hc : ConvexOn ℝ (Set.Icc (0:ℝ) 1) F := by
    apply convexOn_of_deriv2_nonneg (convex_Icc 0 1) hf.continuous.continuousOn hf.differentiableOn hf₂.differentiableOn
    intro t ht
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := interior_subset ht
    have hz : line x v t ∈ OMA.S_mo_239529.parameterSet n k := by
      rw [hline]
      exact convex_parameters n k hx hy (sub_nonneg.mpr ht'.2) ht'.1 (by ring)
    change 0 ≤ deriv (deriv F) t
    rw [(line_cap₂ s x v t k).deriv]
    exact neg_nonneg.mpr (quad_nonpos s k (line x v t) v hz.1 hz.2 hv)
  have H := hc.2 (x := 0) (y := 1) (by norm_num) (by norm_num) ha hb hab
  have hx₀ : line x v 0 = x := by funext i; simp [line]
  have hy₁ : line x v 1 = y := by funext i; simp [line,v]
  have hab' : 1-b = a := by linarith
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,F,hx₀,hy₁] at H
  rw [hline, hab'] at H
  exact H

end OMA.Trunc239529

theorem OMA.solution : type_of% @OMA.S_mo_239529.main := by
  intro k n _ _ _
  exact OMA.Trunc239529.convex_expectation n k
