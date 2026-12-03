import OMAStatements.S_mo_233210

namespace OMA.Walk233210
open Finset Function S_mo_233210

noncomputable def prim (g : ℤ → ℝ) (x : ℤ) : ℝ :=
  if 0 ≤ x then ∑ i ∈ range x.toNat, g i
  else -(∑ i ∈ range (-x).toNat, g (-(i : ℤ)-1))

lemma prim_zero (g : ℤ → ℝ) : prim g 0 = 0 := by simp [prim]

lemma prim_succ (g : ℤ → ℝ) (x : ℤ) : prim g (x+1) = prim g x + g x := by
  by_cases h : 0 ≤ x
  · have h1 : 0 ≤ x + 1 := by omega
    have he : (x+1).toNat = x.toNat+1 := by omega
    rw [prim, if_pos h1, prim, if_pos h, he, sum_range_succ, Int.toNat_of_nonneg h]
  · by_cases he : x = -1
    · subst x
      simp [prim]
    · have h1 : ¬ 0 ≤ x+1 := by omega
      have ht : (-x).toNat = (-(x+1)).toNat+1 := by omega
      have hg : -(((-(x+1)).toNat : ℕ) : ℤ)-1 = x := by omega
      rw [prim, if_neg h1, prim, if_neg h, ht, sum_range_succ, hg]
      ring

structure Env where
  w : ℤ → ℝ
  hw : ∀ x, 1 ≤ w x

namespace Env
variable (E : Env)

noncomputable def mass (x : ℤ) : ℝ := E.w x + E.w (x-1)
lemma mass_ge (x : ℤ) : 2 ≤ E.mass x := by unfold mass; linarith [E.hw x, E.hw (x-1)]
lemma mass_pos (x : ℤ) : 0 < E.mass x := by linarith [E.mass_ge x]
noncomputable def R (x : ℤ) : ℝ := E.w x / E.mass x
noncomputable def D (x : ℤ) : ℝ := E.w (x-1) / E.mass x
lemma R_nn (x : ℤ) : 0 ≤ E.R x := div_nonneg (by linarith [E.hw x]) (E.mass_pos x).le
lemma D_nn (x : ℤ) : 0 ≤ E.D x := div_nonneg (by linarith [E.hw (x-1)]) (E.mass_pos x).le
lemma RD (x : ℤ) : E.R x + E.D x = 1 := by
  rw [R, D, ← add_div]
  exact div_self (E.mass_pos x).ne'
lemma mR (x : ℤ) : E.mass x * E.R x = E.w x := by rw [R, mul_comm, div_mul_cancel₀ _ (E.mass_pos x).ne']
lemma mD (x : ℤ) : E.mass x * E.D x = E.w (x-1) := by rw [D, mul_comm, div_mul_cancel₀ _ (E.mass_pos x).ne']

noncomputable def P (f : ℤ → ℝ) (x : ℤ) : ℝ := E.R x * f (x+1) + E.D x * f (x-1)
lemma P_one : E.P (fun _ => 1) = fun _ => 1 := by funext x; simpa [P] using E.RD x

lemma fsMul {f : ℤ → ℝ} (hf : HasFiniteSupport f) (g : ℤ → ℝ) :
    HasFiniteSupport (fun x => f x * g x) := by
  apply hf.subset
  intro x hx h
  exact hx (by simp [h])

lemma fsShift {f : ℤ → ℝ} (hf : HasFiniteSupport f) (a : ℤ) :
    HasFiniteSupport (fun x => f (x+a)) := by
  exact hf.preimage (show Injective (fun x : ℤ => x+a) from fun x y h => by change x+a=y+a at h; omega).injOn

lemma P_fs {f : ℤ → ℝ} (hf : HasFiniteSupport f) : HasFiniteSupport (E.P f) := by
  have h₁ := fsMul (fsShift hf 1) E.R
  have h₂ := fsMul (fsShift hf (-1)) E.D
  rw [show E.P f = (fun x => f (x+1)*E.R x) + (fun x => f (x+ -1)*E.D x) by
    funext x; simp [P, sub_eq_add_neg, mul_comm]]
  exact h₁.add h₂

noncomputable def B (f g : ℤ → ℝ) : ℝ := ∑ᶠ x : ℤ, f x * (E.mass x * g x)

lemma B_mono {f g h : ℤ → ℝ} (hf : HasFiniteSupport f) (hn : ∀ x, 0 ≤ f x)
    (hgh : ∀ x, g x ≤ h x) : E.B f g ≤ E.B f h := by
  unfold B
  exact finsum_le_finsum' (fsMul hf _) (fsMul hf _) (fun x =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hgh x) (E.mass_pos x).le) (hn x))

lemma B_add {f : ℤ → ℝ} (hf : HasFiniteSupport f) (g h : ℤ → ℝ) :
    E.B f (fun x => g x + h x) = E.B f g + E.B f h := by
  simp only [B, mul_add]
  exact finsum_add_distrib (fsMul hf _) (fsMul hf _)

lemma B_sub {f : ℤ → ℝ} (hf : HasFiniteSupport f) (g h : ℤ → ℝ) :
    E.B f (fun x => g x - h x) = E.B f g - E.B f h := by
  simp only [B, mul_sub]
  exact finsum_sub_distrib (fsMul hf _) (fsMul hf _)

lemma B_smul {f : ℤ → ℝ} (hf : HasFiniteSupport f) (a : ℝ) (g : ℤ → ℝ) :
    E.B f (fun x => a * g x) = a * E.B f g := by
  simp only [B]
  simp_rw [show ∀ x : ℤ, f x * (E.mass x * (a * g x)) = a * (f x * (E.mass x * g x)) by intro; ring]
  exact (mul_finsum' _ a (fsMul hf _)).symm

lemma B_const {f : ℤ → ℝ} (hf : HasFiniteSupport f) (a : ℝ) :
    E.B f (fun _ => a) = a * E.B f (fun _ => 1) := by
  simpa only [mul_one] using E.B_smul hf a (fun _ => 1)

lemma sum_shift (f : ℤ → ℝ) (a : ℤ) : (∑ᶠ x : ℤ, f (x+a)) = ∑ᶠ x : ℤ, f x :=
  finsum_comp_equiv (Equiv.addRight a)

lemma B_adj {f : ℤ → ℝ} (hf : HasFiniteSupport f) (g : ℤ → ℝ) :
    E.B (E.P f) g = E.B f (E.P g) := by
  have h₁ : HasFiniteSupport (fun x => f (x+1) * (E.w x * g x)) := fsMul (fsShift hf 1) _
  have h₂ : HasFiniteSupport (fun x => f (x-1) * (E.w (x-1) * g x)) := fsMul (fsShift hf (-1)) _
  have leq : ∀ x : ℤ, E.P f x * (E.mass x * g x) =
      f (x+1) * (E.w x * g x) + f (x-1) * (E.w (x-1) * g x) := by
    intro x
    rw [P]
    linear_combination f (x+1) * g x * E.mR x + f (x-1) * g x * E.mD x
  have req : ∀ x : ℤ, f x * (E.mass x * E.P g x) =
      f x * (E.w (x-1) * g (x-1)) + f x * (E.w x * g (x+1)) := by
    intro x
    rw [P]
    linear_combination f x * g (x+1) * E.mR x + f x * g (x-1) * E.mD x
  unfold B
  simp_rw [leq, req]
  rw [finsum_add_distrib h₁ h₂, finsum_add_distrib (fsMul hf _) (fsMul hf _)]
  congr 1
  · have he := sum_shift (fun x => f x * (E.w (x-1) * g (x-1))) 1
    simpa using he
  · have he := sum_shift (fun x => f x * (E.w x * g (x+1))) (-1)
    simpa [sub_eq_add_neg, add_assoc] using he

lemma sum_spike (z : ℤ) (a : ℝ) : (∑ᶠ x : ℤ, if x = z then a else 0) = a := by
  rw [finsum_eq_sum_of_support_subset (s := {z})]
  · simp
  · intro x hx
    by_cases h : x = z
    · simp [h]
    · exact False.elim (hx (by simp [h]))

noncomputable def F (E : Env) (z : ℤ) : ℕ → ℤ → ℝ
  | 0 => fun x => if x = z then (E.mass z)⁻¹ else 0
  | n+1 => E.P (F E z n)

lemma F_fs (z : ℤ) (n : ℕ) : HasFiniteSupport (E.F z n) := by
  induction n with
  | zero =>
    apply (Set.finite_singleton z).subset
    intro x hx
    by_contra h
    exact hx (by simp [F, show x ≠ z from h])
  | succ n ih => exact E.P_fs ih

lemma F_nn (z : ℤ) (n : ℕ) (x : ℤ) : 0 ≤ E.F z n x := by
  induction n generalizing x with
  | zero =>
    simp only [F]
    split
    · exact inv_nonneg.mpr (E.mass_pos z).le
    · exact le_rfl
  | succ n ih => exact add_nonneg (mul_nonneg (E.R_nn x) (ih _)) (mul_nonneg (E.D_nn x) (ih _))

lemma B_zero (z : ℤ) (g : ℤ → ℝ) : E.B (E.F z 0) g = g z := by
  unfold B
  have he : ∀ x : ℤ, E.F z 0 x * (E.mass x * g x) = if x = z then g z else 0 := by
    intro x; by_cases h : x = z
    · subst x
      simp [F, ← mul_assoc, inv_mul_cancel₀ (E.mass_pos z).ne']
    · simp [F,h]
  simp_rw [he]
  exact sum_spike z (g z)

lemma B_mass (z : ℤ) (n : ℕ) : E.B (E.F z n) (fun _ => 1) = 1 := by
  induction n with
  | zero => exact E.B_zero z _
  | succ n ih => rw [F, E.B_adj (E.F_fs z n), E.P_one, ih]

lemma B_F (z : ℤ) (n k : ℕ) : E.B (E.F z n) (E.F z k) = E.F z (n+k) z := by
  induction n generalizing k with
  | zero => simpa only [Nat.zero_add] using E.B_zero z (E.F z k)
  | succ n ih =>
    change E.B (E.P (E.F z n)) (E.F z k) = _
    rw [E.B_adj (E.F_fs z n)]
    change E.B (E.F z n) (E.F z (k+1)) = _
    rw [ih, Nat.succ_add, Nat.add_succ]

lemma P_sq (f : ℤ → ℝ) (x : ℤ) : E.P f x ^ 2 ≤ E.P (fun y => f y ^ 2) x := by
  rw [P, P]
  have he := E.RD x
  have heq : E.R x * f (x+1)^2 + E.D x * f (x-1)^2 -
      (E.R x * f (x+1) + E.D x * f (x-1))^2 =
      E.R x * E.D x * (f (x+1)-f (x-1))^2 := by
    linear_combination -(E.R x * f (x+1)^2 + E.D x * f (x-1)^2) * he
  have hp := mul_nonneg (mul_nonneg (E.R_nn x) (E.D_nn x)) (sq_nonneg (f (x+1)-f (x-1)))
  linarith

lemma B_sq (g : ℤ → ℝ) : E.B g g = E.B (fun x => g x ^ 2) (fun _ => 1) := by
  simp only [B, mul_one]
  congr 1
  funext x
  ring

lemma diag_anti (z : ℤ) : Antitone (fun n : ℕ => E.F z (n+n) z) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [← E.B_F, ← E.B_F]
  let f := E.F z n
  have h1 : HasFiniteSupport f := E.F_fs z n
  have h2 : HasFiniteSupport (fun x => f x ^ 2) := by simpa only [pow_two] using fsMul h1 f
  change E.B (E.P f) (E.P f) ≤ E.B f f
  rw [E.B_sq, E.B_sq]
  calc
    _ ≤ E.B (E.P (fun x => f x ^ 2)) (fun _ => 1) := by
      simp only [B, mul_one]
      apply finsum_le_finsum'
      · exact fsMul (by simpa only [pow_two] using fsMul (E.P_fs h1) (E.P f)) _
      · exact fsMul (E.P_fs h2) _
      · intro x; exact mul_le_mul_of_nonneg_right (E.P_sq f x) (E.mass_pos x).le
    _ = _ := by rw [E.B_adj h2, E.P_one]

noncomputable def cut (s : Finset ℤ) (x : ℤ) : ℝ := if x ∈ s then 1 else 0

lemma B_cut (f : ℤ → ℝ) (s : Finset ℤ) : E.B f (cut s) = ∑ x ∈ s, f x * E.mass x := by
  unfold B cut
  rw [finsum_eq_sum_of_support_subset (s := s)]
  · apply sum_congr rfl
    intro x hx
    simp [hx]
  · intro x hx
    by_contra h
    exact hx (by simp [show x ∉ s from h])

lemma cut_le (s : Finset ℤ) (x : ℤ) : cut s x ≤ 1 := by unfold cut; split <;> norm_num

noncomputable def G (z : ℤ) (N : ℕ) (x : ℤ) : ℝ := ∑ i ∈ range N, E.F z i x

lemma G_succ (z : ℤ) (N : ℕ) (x : ℤ) : E.G z (N+1) x = E.G z N x + E.F z N x := by
  unfold G
  rw [sum_range_succ]

noncomputable def leftCut (a x : ℤ) : ℝ := if x ≤ a then 1 else 0

lemma flux_step {f : ℤ → ℝ} (hf : HasFiniteSupport f) (a : ℤ) :
    E.B (E.P f) (leftCut a) - E.B f (leftCut a) = E.w a * (f (a+1) - f a) := by
  rw [E.B_adj hf, ← E.B_sub hf]
  unfold B
  have he (x : ℤ) : f x * (E.mass x * (E.P (leftCut a) x - leftCut a x)) =
      (if x = a+1 then f (a+1)*E.w a else 0) - (if x = a then f a * E.w a else 0) := by
    rcases (show x < a ∨ x = a ∨ x = a+1 ∨ a+1 < x by omega) with h | h | h | h
    · simp only [P, leftCut, if_pos (show x+1 ≤ a by omega), if_pos (show x-1 ≤ a by omega),
        if_pos h.le, if_neg (show x ≠ a by omega), if_neg (show x ≠ a+1 by omega), mul_one,
        E.RD, sub_self, mul_zero]
    · subst x
      simp only [P, leftCut, if_neg (show ¬ a+1 ≤ a by omega), if_pos (show a-1 ≤ a by omega),
        if_neg (show a ≠ a+1 by omega), if_pos (le_refl a), mul_zero, zero_add, mul_one, zero_sub]
      simp only [if_true]
      have hm : E.mass a = E.w a + E.w (a-1) := rfl
      linear_combination f a * (E.mD a - hm)
    · subst x
      have hm := E.mD (a+1)
      rw [show a+1-1=a by omega] at hm
      simp only [P, leftCut, if_neg (show ¬ a+1+1 ≤ a by omega), if_neg (show ¬ a+1 ≤ a by omega),
        if_pos (show a+1-1 ≤ a by omega), if_neg (show a+1 ≠ a by omega),
        mul_zero, zero_add, mul_one, sub_zero, hm]
      simp only [if_true]
    · simp only [P, leftCut, if_neg (show ¬ x+1 ≤ a by omega), if_neg (show ¬ x-1 ≤ a by omega),
        if_neg (show ¬ x ≤ a by omega), if_neg (show x ≠ a by omega), if_neg (show x ≠ a+1 by omega),
        mul_zero, add_zero, sub_zero]
  simp_rw [he]
  have hs (b : ℤ) (c : ℝ) : HasFiniteSupport (fun x : ℤ => if x = b then c else 0) := by
    apply (Set.finite_singleton b).subset
    intro x hx
    by_contra h
    exact hx (by simp [show x ≠ b from h])
  rw [finsum_sub_distrib (hs _ _) (hs _ _), sum_spike, sum_spike]
  ring

lemma flux_G (z : ℤ) (N : ℕ) (a : ℤ) :
    E.w a * (E.G z N (a+1) - E.G z N a) =
      E.B (E.F z N) (leftCut a) - E.B (E.F z 0) (leftCut a) := by
  induction N with
  | zero => simp [G]
  | succ N ih =>
    rw [G_succ, G_succ]
    have h := E.flux_step (E.F_fs z N) a
    change E.B (E.F z (N+1)) (leftCut a) - E.B (E.F z N) (leftCut a) = _ at h
    linear_combination ih - h

lemma G_mon (z : ℤ) (N : ℕ) : Monotone (fun a : ℤ => E.G z N a + (a:ℝ)) := by
  apply monotone_int_of_le_succ
  intro a
  have h1 : 0 ≤ E.B (E.F z N) (leftCut a) := by
    have h := E.B_mono (E.F_fs z N) (E.F_nn z N) (g := fun _ => 0) (h := leftCut a)
    simpa [B] using h (fun x => by unfold leftCut; split <;> norm_num)
  have h0 : E.B (E.F z 0) (leftCut a) ≤ 1 := by
    rw [E.B_zero]
    unfold leftCut
    split <;> norm_num
  have hf := E.flux_G z N a
  have h : -(E.w a) ≤ E.w a * (E.G z N (a+1) - E.G z N a) := by linarith [E.hw a]
  have he : (-1:ℝ) ≤ E.G z N (a+1) - E.G z N a := by
    apply le_of_mul_le_mul_left _ (show 0 < E.w a by linarith [E.hw a])
    simpa using h
  push_cast
  linarith

lemma G_sum (z : ℤ) (N : ℕ) (s : Finset ℤ) : (∑ x ∈ s, E.G z N x) ≤ N := by
  unfold G
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ range N, (1:ℝ) := by
      apply sum_le_sum
      intro i hi
      calc
        (∑ x ∈ s, E.F z i x) ≤ ∑ x ∈ s, E.F z i x * E.mass x := by
          apply sum_le_sum
          intro x hx
          have h := E.mass_ge x
          exact le_mul_of_one_le_right (E.F_nn z i x) (by linarith)
        _ = E.B (E.F z i) (cut s) := (E.B_cut _ _).symm
        _ ≤ E.B (E.F z i) (fun _ => 1) := E.B_mono (E.F_fs z i) (E.F_nn z i) (cut_le s)
        _ = 1 := E.B_mass z i
    _ = N := by simp

lemma G_upper (z : ℤ) (N r : ℕ) (hr : 0 < r) (hN : (N:ℝ) ≤ 2*(r:ℝ)^2) :
    E.G z N z ≤ 3 * (r:ℝ) := by
  let e : ℕ ↪ ℤ := ⟨fun i => z+(i:ℤ), by intro i j h; change z+(i:ℤ) = z+(j:ℤ) at h; omega⟩
  have hsum := E.G_sum z N ((range r).map e)
  rw [sum_map] at hsum
  have hle : (∑ _i ∈ range r, (E.G z N z - (r:ℝ))) ≤ ∑ i ∈ range r, E.G z N (e i) := by
    apply sum_le_sum
    intro i hi
    have h := E.G_mon z N (show z ≤ z+(i:ℤ) by omega)
    have hri : (i:ℝ) ≤ r := by exact_mod_cast (mem_range.mp hi).le
    change E.G z N z + (z:ℝ) ≤ E.G z N (z+(i:ℤ)) + ((z+(i:ℤ):ℤ):ℝ) at h
    change E.G z N z - (r:ℝ) ≤ E.G z N (z+(i:ℤ))
    push_cast at h
    linarith
  simp only [sum_const, card_range, nsmul_eq_mul] at hle
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  apply le_of_mul_le_mul_left _ hr0
  nlinarith only [hle, hsum, hN]

lemma diag_accum (z : ℤ) (n k : ℕ) (hk : k ≤ n+1) :
    (k:ℝ) * E.F z (n+n) z ≤ E.G z (k+k) z := by
  induction k with
  | zero => simp [G]
  | succ k ih =>
    have h := E.diag_anti z (show k ≤ n by omega)
    have hi := ih (by omega)
    rw [show k+1+(k+1) = (k+k+1)+1 by omega, G_succ, G_succ]
    push_cast
    change E.F z (n+n) z ≤ E.F z (k+k) z at h
    nlinarith only [h, hi, E.F_nn z (k+k+1) z]

lemma radius (n : ℕ) : (n+1:ℝ) ≤ ((n.sqrt+1:ℕ):ℝ)^2 ∧
    ((n.sqrt+1:ℕ):ℝ)^2 ≤ 2*(n+1:ℝ) := by
  have h1 : ((n+1:ℕ):ℝ) ≤ ((n.sqrt+1:ℕ):ℝ)^2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' n)
  have h2 : (n.sqrt:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast Nat.sqrt_le' n
  push_cast at h1 ⊢
  exact ⟨h1, by nlinarith only [h2, sq_nonneg ((n.sqrt:ℝ)-1)]⟩

lemma diag_upper (z : ℤ) (n : ℕ) : ((n.sqrt+1:ℕ):ℝ) * E.F z (n+n) z ≤ 6 := by
  let r := n.sqrt+1
  have hr : (0:ℝ) < r := by exact_mod_cast (show 0 < r by simp [r])
  have hN : (((n+1)+(n+1):ℕ):ℝ) ≤ 2*(r:ℝ)^2 := by push_cast; linarith [(radius n).1]
  have hg := E.G_upper z _ r (by exact_mod_cast hr) hN
  have ha := E.diag_accum z n (n+1) le_rfl
  push_cast at ha
  have hb := mul_le_mul_of_nonneg_right (radius n).2 (E.F_nn z (n+n) z)
  change (r:ℝ)^2 * E.F z (n+n) z ≤ _ at hb
  change (r:ℝ) * E.F z (n+n) z ≤ 6
  apply le_of_mul_le_mul_left _ hr
  nlinarith only [hg, ha, hb]

noncomputable def coord : ℤ → ℝ := prim (fun x => (E.w x)⁻¹)
lemma coord_succ (x : ℤ) : E.coord (x+1) = E.coord x + (E.w x)⁻¹ := prim_succ _ _
lemma coord_pred (x : ℤ) : E.coord (x-1) = E.coord x - (E.w (x-1))⁻¹ := by
  have he := E.coord_succ (x-1)
  rw [show x-1+1=x by omega] at he
  linarith

lemma coord_control {K : ℝ} (hK : ∀ x, E.w x ≤ K) (x z : ℤ) :
    |(x:ℝ)-(z:ℝ)| ≤ K * |E.coord x - E.coord z| := by
  have hk : 0 ≤ K := by linarith [E.hw 0, hK 0]
  have hm : Monotone (fun i : ℤ => K * E.coord i - (i:ℝ)) := by
    apply monotone_int_of_le_succ
    intro i
    change K * E.coord i - (i:ℝ) ≤ K * E.coord (i+1) - ((i+1:ℤ):ℝ)
    rw [E.coord_succ]
    push_cast
    have h : 1 ≤ K * (E.w i)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ (by linarith [E.hw i] : 0 < E.w i)).2 (by simpa using hK i)
    nlinarith only [h]
  rw [abs_le]
  constructor
  · by_cases h : x ≤ z
    · have he : K * E.coord x - (x:ℝ) ≤ K * E.coord z - (z:ℝ) := hm h
      have hh := mul_le_mul_of_nonneg_left (neg_le_abs (E.coord x - E.coord z)) hk
      nlinarith only [he, hh]
    · have he : (z:ℝ) ≤ x := by exact_mod_cast (show z ≤ x by omega)
      have hh := mul_nonneg hk (abs_nonneg (E.coord x - E.coord z))
      linarith
  · by_cases h : z ≤ x
    · have he : K * E.coord z - (z:ℝ) ≤ K * E.coord x - (x:ℝ) := hm h
      have hh := mul_le_mul_of_nonneg_left (le_abs_self (E.coord x - E.coord z)) hk
      nlinarith only [he, hh]
    · have he : (x:ℝ) ≤ z := by exact_mod_cast (show x ≤ z by omega)
      have hh := mul_nonneg hk (abs_nonneg (E.coord x - E.coord z))
      linarith

noncomputable def sqdist (z x : ℤ) : ℝ := (E.coord x - E.coord z)^2

lemma P_sqdist (z x : ℤ) : E.P (E.sqdist z) x ≤ E.sqdist z x + 1 := by
  have hw (i : ℤ) : 0 < E.w i := by linarith [E.hw i]
  have he : E.R x * (E.w x)⁻¹ = E.D x * (E.w (x-1))⁻¹ := by
    unfold R D
    field_simp [(hw x).ne', (hw (x-1)).ne', (E.mass_pos x).ne']
  have hsq (i : ℤ) : ((E.w i)⁻¹)^2 ≤ 1 := by
    have h : (E.w i)⁻¹ ≤ 1 := by
      rw [← one_div]
      exact (div_le_iff₀ (hw i)).2 (by simpa using E.hw i)
    have hn := inv_nonneg.mpr (hw i).le
    nlinarith only [mul_le_mul_of_nonneg_right h hn, h]
  have heq : E.P (E.sqdist z) x = E.sqdist z x +
      E.R x * ((E.w x)⁻¹)^2 + E.D x * ((E.w (x-1))⁻¹)^2 := by
    simp only [P, sqdist, E.coord_succ, E.coord_pred]
    linear_combination (E.coord x - E.coord z)^2 * E.RD x + (2*(E.coord x-E.coord z)) * he
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_left (hsq x) (E.R_nn x),
    mul_le_mul_of_nonneg_left (hsq (x-1)) (E.D_nn x), E.RD x]

lemma variance (z : ℤ) (n : ℕ) : E.B (E.F z n) (E.sqdist z) ≤ (n:ℝ) := by
  induction n with
  | zero => rw [E.B_zero]; simp [sqdist]
  | succ n ih =>
    rw [F, E.B_adj (E.F_fs z n)]
    calc
      _ ≤ E.B (E.F z n) (fun x => E.sqdist z x + 1) :=
        E.B_mono (E.F_fs z n) (E.F_nn z n) (E.P_sqdist z)
      _ ≤ _ := by
        rw [E.B_add (E.F_fs z n), E.B_mass, Nat.cast_succ]
        linarith only [ih]

lemma diag_lower (K : ℕ) (hK : ∀ x, E.w x ≤ (K:ℝ)) (z : ℤ) (n : ℕ) :
    1 / (40*(K:ℝ)^2) ≤ ((n.sqrt+1:ℕ):ℝ) * E.F z (n+n) z := by
  let r := n.sqrt+1
  let d := 2*K*r
  let s : Finset ℤ := Icc (z-(d:ℤ)) (z+(d:ℤ))
  let f := E.F z n
  have hk1 : (1:ℝ) ≤ K := le_trans (E.hw 0) (hK 0)
  have hk0 : (0:ℝ) < K := by linarith
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by simp [r])
  have hr0 : (0:ℝ) < r := by linarith
  have hn : (n:ℝ) ≤ (r:ℝ)^2 := by have h := (radius n).1; change (n:ℝ)+1 ≤ (r:ℝ)^2 at h; linarith
  have hd : (d:ℝ) = 2*(K:ℝ)*(r:ℝ) := by simp [d]
  have hf : HasFiniteSupport f := E.F_fs z n
  have hp : ∀ x, 0 ≤ f x := E.F_nn z n
  have he (x : ℤ) : 4*(r:ℝ)^2 ≤ 4*(r:ℝ)^2 * cut s x + E.sqdist z x := by
    by_cases hx : x ∈ s
    · simpa [cut, hx, sqdist] using sq_nonneg (E.coord x - E.coord z)
    · have hb : (d:ℝ) ≤ |(x:ℝ)-(z:ℝ)| := by
        have hh : x < z-(d:ℤ) ∨ z+(d:ℤ) < x := by
          simp only [s, mem_Icc] at hx
          omega
        rcases hh with hh | hh
        · have hi : (x:ℝ) ≤ (z:ℝ)-(d:ℝ) := by exact_mod_cast hh.le
          linarith [neg_le_abs ((x:ℝ)-(z:ℝ))]
        · have hi : (z:ℝ)+(d:ℝ) ≤ (x:ℝ) := by exact_mod_cast hh.le
          linarith [le_abs_self ((x:ℝ)-(z:ℝ))]
      have hc := hb.trans (E.coord_control hK x z)
      rw [hd] at hc
      have hv : 2*(r:ℝ) ≤ |E.coord x - E.coord z| := by
        apply le_of_mul_le_mul_left _ hk0
        simpa only [mul_left_comm, mul_assoc] using hc
      have hsq := mul_self_le_mul_self (show 0 ≤ 2*(r:ℝ) by positivity) hv
      rw [← pow_two, ← pow_two, sq_abs] at hsq
      simp only [cut, if_neg hx, mul_zero, zero_add, sqdist]
      nlinarith only [hsq]
  have ha := E.B_mono hf hp he
  rw [E.B_const hf, E.B_add hf, E.B_smul hf, show E.B f (fun _ => 1) = 1 from E.B_mass z n, mul_one] at ha
  have hm : (1/2:ℝ) ≤ E.B f (cut s) := by
    apply le_of_mul_le_mul_left _ (show 0 < (4:ℝ)*(r:ℝ)^2 by positivity)
    nlinarith only [ha, E.variance z n, hn, sq_nonneg (r:ℝ)]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun x => f x * E.mass x) (f := fun x => f x ^ 2 * E.mass x) (g := E.mass)
    (fun x _ => mul_nonneg (sq_nonneg _) (E.mass_pos x).le)
    (fun x _ => (E.mass_pos x).le) (fun x _ => by ring_nf; exact le_rfl)
  rw [← E.B_cut] at hcs
  have henergy : (∑ x ∈ s, f x ^ 2 * E.mass x) ≤ E.F z (n+n) z := by
    rw [← E.B_cut, ← E.B_F, E.B_sq]
    exact E.B_mono (by simpa only [pow_two] using fsMul hf f) (fun x => sq_nonneg _) (cut_le s)
  have hcard : s.card = d+d+1 := by simp only [s, Int.card_Icc]; omega
  have hmass : (∑ x ∈ s, E.mass x) ≤ 10*(K:ℝ)^2*(r:ℝ) := by
    calc
      _ ≤ ∑ _x ∈ s, (2*(K:ℝ)) := sum_le_sum fun x _ => by unfold mass; linarith [hK x, hK (x-1)]
      _ = (4*(K:ℝ)*(r:ℝ)+1)*(2*(K:ℝ)) := by
        simp only [sum_const, nsmul_eq_mul, hcard]
        push_cast
        rw [hd]
        ring
      _ ≤ _ := by
        have hh : (1:ℝ) ≤ (K:ℝ)*(r:ℝ) := by
          calc (1:ℝ) = 1*1 := by ring
               _ ≤ _ := mul_le_mul hk1 hr1 (by norm_num) hk0.le
        nlinarith only [mul_le_mul_of_nonneg_right hh hk0.le]
  have hprod := mul_le_mul henergy hmass (sum_nonneg (fun x _ => (E.mass_pos x).le)) (E.F_nn z (n+n) z)
  have hsquare := mul_self_le_mul_self (show (0:ℝ) ≤ 1/2 by norm_num) hm
  apply (div_le_iff₀ (show (0:ℝ) < 40*(K:ℝ)^2 by positivity)).2
  change (1:ℝ) ≤ ((r:ℝ) * E.F z (n+n) z) * (40*(K:ℝ)^2)
  nlinarith only [hprod, hcs, hsquare]

lemma F_parity (z : ℤ) (n : ℕ) (x : ℤ) (hx : (x-z+(n:ℤ)) % 2 = 1) : E.F z n x = 0 := by
  induction n generalizing x with
  | zero =>
    have hn : x ≠ z := by intro h; subst x; omega
    simp [F, hn]
  | succ n ih =>
    rw [F, P, ih (x+1) (by omega), ih (x-1) (by omega)]
    simp

end Env

noncomputable def drift (x : ℤ) : ℝ := if x = 0 then 0 else Real.exp (-|(x : ℝ)|)
noncomputable def p (x : ℤ) : ℝ := 1/2 + drift x
noncomputable def q (x : ℤ) : ℝ := 1/2 - drift x

lemma exp_neg_one_bound : Real.exp (-1) ≤ 2/5 := by
  have h := Real.exp_neg_one_lt_d9
  linarith

lemma drift_bounds (x : ℤ) : 0 ≤ drift x ∧ drift x ≤ 2/5 := by
  by_cases hx : x = 0
  · norm_num [drift, hx]
  · rw [drift, if_neg hx]
    refine ⟨(Real.exp_pos _).le, le_trans (Real.exp_le_exp.mpr ?_) exp_neg_one_bound⟩
    by_cases h : 0 ≤ x
    · have h1 : (1 : ℝ) ≤ x := by exact_mod_cast (show (1:ℤ) ≤ x by omega)
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x)]
      linarith
    · have h1 : (x : ℝ) ≤ -1 := by exact_mod_cast (show x ≤ -1 by omega)
      rw [abs_of_nonpos (by linarith : (x:ℝ) ≤ 0)]
      linarith

lemma pq_sum (x : ℤ) : p x + q x = 1 := by unfold p q; ring
lemma p_pos (x : ℤ) : 0 < p x := by have := (drift_bounds x).1; unfold p; linarith
lemma q_pos (x : ℤ) : 0 < q x := by have := (drift_bounds x).2; unfold q; linarith

noncomputable def pot (x : ℤ) : ℝ :=
  if 0 ≤ x then 2 - Real.exp (-(x : ℝ)) else Real.exp (x : ℝ)

lemma pot_range (x : ℤ) : 0 ≤ pot x ∧ pot x ≤ 2 := by
  unfold pot
  split
  · rename_i h
    have he := Real.exp_le_one_iff.mpr (show -(x:ℝ) ≤ 0 by exact neg_nonpos.mpr (by exact_mod_cast h))
    constructor <;> linarith [Real.exp_pos (-(x:ℝ))]
  · rename_i h
    have he := Real.exp_le_one_iff.mpr (show (x:ℝ) ≤ 0 by exact_mod_cast (show x ≤ 0 by omega))
    constructor <;> linarith [Real.exp_pos (x:ℝ)]

lemma pot_step (x : ℤ) : drift (x+1) ≤ 2 * (pot (x+1) - pot x) := by
  have hh := exp_neg_one_bound
  by_cases h : 0 ≤ x
  · have h1 : 0 ≤ x+1 := by omega
    have hr : (0:ℝ) ≤ ((x+1 : ℤ):ℝ) := by exact_mod_cast h1
    have he : Real.exp (-(x:ℝ) - 1) = Real.exp (-(x:ℝ)) * Real.exp (-1) := by rw [sub_eq_add_neg, Real.exp_add]
    rw [pot, if_pos h1, pot, if_pos h, drift, if_neg (by omega), abs_of_nonneg hr]
    push_cast
    rw [show -((x:ℝ)+1) = -(x:ℝ)-1 by ring, he]
    have ha := Real.exp_pos (-(x:ℝ))
    nlinarith only [ha, mul_le_mul_of_nonneg_left hh ha.le]
  · by_cases hz : x+1=0
    · rw [hz, drift, if_pos rfl, pot, if_pos (by omega), pot, if_neg h]
      simp only [Int.cast_zero, neg_zero, Real.exp_zero]
      have he : Real.exp (x:ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by exact_mod_cast (show x ≤ 0 by omega))
      linarith
    · have h1 : ¬ 0 ≤ x+1 := by omega
      have hr : (((x+1 : ℤ):ℝ)) ≤ 0 := by exact_mod_cast (show x+1 ≤ 0 by omega)
      have he : Real.exp (x:ℝ) = Real.exp ((x:ℝ)+1) * Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
      rw [pot, if_neg h1, pot, if_neg h, drift, if_neg hz, abs_of_nonpos hr, neg_neg]
      push_cast
      rw [he]
      have ha := Real.exp_pos ((x:ℝ)+1)
      nlinarith only [ha, mul_le_mul_of_nonneg_left hh ha.le]

noncomputable def lg (x : ℤ) : ℝ := Real.log (p x / q x)

lemma lg_bounds (x : ℤ) : 0 ≤ lg (x+1) ∧ lg (x+1) ≤ 40 * (pot (x+1) - pot x) := by
  let y := x+1
  have hq := q_pos y
  have hp := p_pos y
  have hd := drift_bounds y
  have h1 : 1 ≤ p y / q y := (le_div_iff₀ hq).2 (by unfold p q; linarith [hd.1])
  have h2 : p y / q y - 1 ≤ 20 * drift y := by
    have h3 : (1:ℝ)/10 ≤ q y := by unfold q; linarith [hd.2]
    have he : p y - q y = 2 * drift y := by unfold p q; ring
    rw [← div_self hq.ne' , ← sub_div]
    apply (div_le_iff₀ hq).2
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_right h3 hd.1]
  exact ⟨Real.log_nonneg h1, by
    have h3 := Real.log_le_sub_one_of_pos (div_pos hp hq)
    have h4 := pot_step x
    change Real.log (p y / q y) ≤ _
    linarith⟩

noncomputable def L : ℤ → ℝ := prim (fun x => lg (x+1))
noncomputable def w (x : ℤ) : ℝ := Real.exp (L x + 80)

lemma L_bound (x : ℤ) : -80 ≤ L x ∧ L x ≤ 80 := by
  have hm : Monotone L := monotone_int_of_le_succ fun i => by
    change prim _ i ≤ prim _ (i+1)
    rw [prim_succ]
    exact le_add_of_nonneg_right (lg_bounds i).1
  have ha : Monotone (fun i => 40 * pot i - L i) := monotone_int_of_le_succ fun i => by
    have he : L (i+1) = L i + lg (i+1) := prim_succ _ _
    linarith [(lg_bounds i).2]
  have h0 : L 0 = 0 := prim_zero _
  rcases le_total x 0 with h | h
  · have h1 := hm h
    have h2 := ha h
    change 40 * pot x - L x ≤ 40 * pot 0 - L 0 at h2
    rw [h0] at h1 h2
    constructor <;> linarith [(pot_range x).1, (pot_range (0:ℤ)).2]
  · have h1 := hm h
    have h2 := ha h
    change 40 * pot 0 - L 0 ≤ 40 * pot x - L x at h2
    rw [h0] at h1 h2
    constructor <;> linarith [(pot_range x).2, (pot_range (0:ℤ)).1]

lemma w_bounds (x : ℤ) : 1 ≤ w x ∧ w x ≤ Real.exp 160 := by
  unfold w
  constructor
  · rw [← Real.exp_zero, Real.exp_le_exp]
    linarith [(L_bound x).1]
  · rw [Real.exp_le_exp]
    linarith [(L_bound x).2]

noncomputable def actual : Env := ⟨w, fun x => (w_bounds x).1⟩

lemma wpq (x : ℤ) : w x * q x = w (x-1) * p x := by
  have he : L x = L (x-1) + lg x := by simpa [L] using prim_succ (fun i => lg (i+1)) (x-1)
  rw [w, w, he, show L (x-1) + lg x + 80 = (L (x-1) + 80) + lg x by ring, Real.exp_add,
    lg, Real.exp_log (div_pos (p_pos x) (q_pos x)), mul_assoc,
    div_mul_cancel₀ _ (q_pos x).ne']

lemma actual_R (x : ℤ) : actual.R x = p x := by
  apply (div_eq_iff (actual.mass_pos x).ne').2
  change w x = p x * (w x + w (x-1))
  linear_combination wpq x - w x * pq_sum x

lemma actual_D (x : ℤ) : actual.D x = q x := by
  linarith [actual.RD x, actual_R x, pq_sum x]

lemma transition_right (x : ℤ) : transition x (x+1) = p x := by
  by_cases h : x = 0 <;> simp [transition, p, drift, h]
lemma transition_left (x : ℤ) : transition x (x-1) = q x := by
  have he : x-1 ≠ x+1 := by omega
  by_cases h : x = 0 <;> simp [transition, q, drift, h, he] <;> ring

lemma transition_F (z : ℤ) (n : ℕ) (x : ℤ) :
    transitionPow n x z = actual.mass z * actual.F z n x := by
  induction n generalizing x with
  | zero => by_cases h : x = z <;> simp [transitionPow, Env.F, h, (actual.mass_pos z).ne']
  | succ n ih =>
    rw [transitionPow, transition_right, transition_left, ih, ih, Env.F, Env.P, actual_R, actual_D]
    ring

end OMA.Walk233210

open OMA.Walk233210 OMA.S_mo_233210

theorem OMA.solution : type_of% @OMA.S_mo_233210.main := by
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.exp 160)
  have hK' (x : ℤ) : actual.w x ≤ (K:ℝ) := (w_bounds x).2.trans hK.le
  have hk : (0:ℝ) < K := (Real.exp_pos _).trans hK
  let a : ℝ := 1 / (40*(K:ℝ)^2)
  let b : ℝ := 12*(K:ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨a/b, b/a, div_pos ha hb, div_pos hb ha, ?_⟩
  intro z t
  let n := t/2
  have ht : t = n+n ∨ t = n+n+1 := by dsimp [n]; omega
  rcases ht with ht | ht
  · rw [ht]
    let r : ℝ := ((n.sqrt+1:ℕ):ℝ)
    have hr : 0 < r := by dsimp [r]; positivity
    have he (x : ℤ) : a ≤ r * transitionPow (n+n) x x ∧ r * transitionPow (n+n) x x ≤ b := by
      rw [transition_F, mul_left_comm r]
      have hl : 1 ≤ actual.mass x := by linarith [actual.mass_ge x]
      have hu : actual.mass x ≤ 2*(K:ℝ) := by unfold Env.mass; linarith [hK' x, hK' (x-1)]
      have hn : 0 ≤ r * actual.F x (n+n) x := mul_nonneg hr.le (actual.F_nn x (n+n) x)
      constructor
      · exact (actual.diag_lower K hK' x n).trans (le_mul_of_one_le_left hn hl)
      · calc
          _ ≤ (2*(K:ℝ)) * 6 := mul_le_mul hu (actual.diag_upper x n) hn (by positivity)
          _ = b := by dsimp [b]; ring
    constructor
    · apply le_of_mul_le_mul_left _ hr
      calc
        r * (a / b * transitionPow (n+n) z z) = a / b * (r * transitionPow (n+n) z z) := by ring
        _ ≤ a / b * b := mul_le_mul_of_nonneg_left (he z).2 (div_pos ha hb).le
        _ = a := div_mul_cancel₀ _ hb.ne'
        _ ≤ _ := (he 0).1
    · apply le_of_mul_le_mul_left _ hr
      calc
        r * transitionPow (n+n) 0 0 ≤ b := (he 0).2
        _ = b / a * a := (div_mul_cancel₀ _ ha.ne').symm
        _ ≤ b / a * (r * transitionPow (n+n) z z) := mul_le_mul_of_nonneg_left (he z).1 (div_pos hb ha).le
        _ = _ := by ring
  · have he (x : ℤ) : transitionPow t x x = 0 := by
      rw [transition_F, actual.F_parity x t x (by omega), mul_zero]
    rw [he z, he 0]
    simp
