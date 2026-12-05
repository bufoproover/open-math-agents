import OMAStatements.S_oeis_a276036

open OMA.S_oeis_a276036 Finset

namespace OMA.A276036Proof

lemma moves_succ (r : ℕ) : moves (r+1) = moves r ++ List.replicate (r/2+1) (dir r) := by
  simp [moves, List.range_succ, List.flatMap_append]

lemma moves_ext {r s : ℕ} (h : r ≤ s) : ∃ l, moves s = moves r ++ l := by
  induction s, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ s _ ih =>
    obtain ⟨l, hl⟩ := ih
    rw [moves_succ, hl, List.append_assoc]
    exact ⟨_, rfl⟩

lemma len_ge (r : ℕ) : r ≤ (moves r).length := by
  induction r with
  | zero => simp
  | succ r ih => rw [moves_succ]; simp only [List.length_append, List.length_replicate]; omega

lemma pos_take {n r : ℕ} (h : n ≤ (moves r).length) : pos n = ((moves r).take n).sum := by
  unfold pos
  by_cases hr : r ≤ 2*n+2
  · obtain ⟨l, hl⟩ := moves_ext hr
    rw [hl, List.take_append_of_le_length h]
  · obtain ⟨l, hl⟩ := moves_ext (show 2*n+2 ≤ r by omega)
    rw [hl, List.take_append_of_le_length (show n ≤ (moves (2*n+2)).length from (by omega : n ≤ 2*n+2).trans (len_ge _))]

lemma block (k : ℕ) :
    moves (4*k+5) = moves (4*k+1) ++ List.replicate (2*k+1) (0,1) ++
      List.replicate (2*k+2) (-1,0) ++ List.replicate (2*k+2) (0,-1) ++
      List.replicate (2*k+3) (1,0) := by
  have d1 : dir (4*k+1) = (0,1) := by unfold dir; split_ifs <;> first | rfl | omega
  have d2 : dir (4*k+2) = (-1,0) := by unfold dir; split_ifs <;> first | rfl | omega
  have d3 : dir (4*k+3) = (0,-1) := by unfold dir; split_ifs <;> first | rfl | omega
  have d4 : dir (4*k+4) = (1,0) := by unfold dir; split_ifs <;> first | rfl | omega
  rw [show 4*k+5 = (4*k+4)+1 by omega, moves_succ, moves_succ, moves_succ, moves_succ, d1, d2, d3, d4]
  simp only [show (4*k+1)/2 = 2*k by omega, show (4*k+2)/2 = 2*k+1 by omega,
    show (4*k+3)/2 = 2*k+1 by omega, show (4*k+4)/2 = 2*k+2 by omega]

lemma block_init (k : ℕ) :
    (moves (4*k+1)).length = (2*k+1)^2 ∧ (moves (4*k+1)).sum = ((k:ℤ)+1,-(k:ℤ)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4*(k+1)+1 = 4*k+5 by omega, block]
    constructor
    · simp only [List.length_append, List.length_replicate, ih.1]
      ring
    · simp only [List.sum_append, List.sum_replicate, ih.2]
      apply Prod.ext <;> simp <;> omega

set_option maxHeartbeats 1000000 in
lemma shell (k n : ℕ) (h₁ : (2*k+1)^2 ≤ n) (h₂ : n ≤ (2*(k+1)+1)^2) :
    pos n =
      (let R : ℤ := (k:ℤ)+1
       let t : ℤ := ((n - (2*k+1)^2 : ℕ) : ℤ)
       if t < 2*R then (R, 1-R+t) else if t < 4*R then (3*R-1-t,R)
       else if t < 6*R then (-R,5*R-1-t) else (t-7*R+1,-R)) := by
  have hlen := (block_init (k+1)).1
  rw [show 4*(k+1)+1 = 4*k+5 by omega] at hlen
  have hd : (2*(k+1)+1)^2 = (2*k+1)^2 + 8*(k+1) := by ring
  have ht : n - (2*k+1)^2 ≤ 8*(k+1) := by omega
  rw [pos_take (h₂.trans_eq hlen.symm), block]
  simp only [List.append_assoc, List.take_append, List.length_replicate, List.take_replicate,
    (block_init k).1, List.sum_append, List.sum_replicate]
  rw [List.take_of_length_le ((block_init k).1.trans_le h₁), (block_init k).2]
  generalize n - (2*k+1)^2 = t at ht ⊢
  split_ifs <;> apply Prod.ext <;>
    simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add,
      nsmul_eq_mul, mul_zero, mul_one, mul_neg, add_zero, zero_add] <;>
    simp only [min_def] <;> split_ifs <;> omega

def radius (n : ℕ) : ℕ := (Nat.sqrt n + 1) / 2

def ringStart (r : ℕ) : ℕ := (2*r-1)^2

lemma square_mono {a b : ℕ} (h : a ≤ b) : a^2 ≤ b^2 := by gcongr

lemma radius_bounds {n : ℕ} (hn : n ≠ 0) :
    0 < radius n ∧ ringStart (radius n) ≤ n ∧ n < (2 * radius n + 1)^2 := by
  have hp : 0 < Nat.sqrt n := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hn)
  have h₁ : 2 * radius n - 1 ≤ Nat.sqrt n := by unfold radius; omega
  have h₂ : Nat.sqrt n + 1 ≤ 2 * radius n + 1 := by unfold radius; omega
  exact ⟨by unfold radius; omega, (square_mono h₁).trans (Nat.sqrt_le' n),
    (Nat.lt_succ_sqrt' n).trans_le (square_mono h₂)⟩

lemma radius_of {n r : ℕ} (hr : 0 < r) (h₁ : ringStart r ≤ n)
    (h₂ : n < (2 * r + 1)^2) : radius n = r := by
  have h₁' := Nat.le_sqrt'.mpr h₁
  have h₂' := Nat.sqrt_lt'.mpr h₂
  unfold radius
  omega

lemma radius_mono {i j : ℕ} (h : i ≤ j) : radius i ≤ radius j := by
  have := Nat.sqrt_le_sqrt h
  unfold radius
  omega

lemma ring_diff {r : ℕ} (hr : 0 < r) : (2*r+1)^2 = ringStart r + 8*r := by
  unfold ringStart
  have hsc : ((2*r-1 : ℕ) : ℤ) = 2*(r : ℤ)-1 := by omega
  zify
  rw [hsc]
  ring

def axIndex (r : ℕ) (south : Bool) : ℕ :=
  if r = 0 then 0 else ringStart r + (if south then 7 * r - 1 else 3 * r - 1)

lemma axis_radius (r : ℕ) (s : Bool) : radius (axIndex r s) = r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [axIndex, radius]
  · have he := ring_diff (Nat.pos_of_ne_zero hr)
    cases s <;> simp [axIndex, hr] <;> apply radius_of (Nat.pos_of_ne_zero hr) <;> omega

lemma pos_formula (n : ℕ) (hn : n ≠ 0) : pos n =
    (let R : ℤ := (radius n : ℤ)
     let t : ℤ := ((n - ringStart (radius n) : ℕ) : ℤ)
     if t < 2*R then (R, 1-R+t) else if t < 4*R then (3*R-1-t,R)
     else if t < 6*R then (-R,5*R-1-t) else (t-7*R+1,-R)) := by
  obtain ⟨hp,h₁,h₂⟩ := radius_bounds hn
  obtain ⟨k,hk⟩ : ∃ k, radius n = k+1 := ⟨radius n - 1, by omega⟩
  rw [hk] at h₁ h₂ ⊢
  simp only [ringStart, show 2*(k+1)-1 = 2*k+1 by omega, Nat.cast_add, Nat.cast_one] at h₁ ⊢
  exact shell k n h₁ h₂.le

lemma axis_value (r : ℕ) (s : Bool) :
    pos (axIndex r s) = (0, if s then -(r : ℤ) else (r : ℤ)) := by
  rcases eq_or_ne r 0 with rfl | hr
  · cases s <;> rfl
  · have hi : axIndex r s ≠ 0 := by cases s <;> simp [axIndex, hr] <;> omega
    rw [pos_formula _ hi, axis_radius]
    cases s <;> simp [axIndex, hr] <;> split_ifs <;> apply Prod.ext <;> dsimp <;> omega

def ax (y : ℤ) : ℕ := axIndex y.natAbs (decide (y < 0))

lemma ax_value (y : ℤ) : pos (ax y) = (0,y) := by
  rw [ax, axis_value, Int.natCast_natAbs]
  by_cases hy : y < 0
  · simp [hy, abs_of_neg hy]
  · simp [hy, abs_of_nonneg (by omega : 0 ≤ y)]

lemma ax_rad (y : ℤ) : radius (ax y) = y.natAbs := axis_radius ..

lemma pos_box (n : ℕ) : |(pos n).1| ≤ (radius n : ℤ) ∧ |(pos n).2| ≤ (radius n : ℤ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [pos, radius]
  · obtain ⟨hp, h₁,h₂⟩ := radius_bounds hn
    rw [ring_diff hp] at h₂
    have ht : n - ringStart (radius n) < 8 * radius n := by omega
    rw [pos_formula _ hn]
    dsimp only
    split_ifs <;> dsimp only <;> rw [abs_le, abs_le] <;> omega

lemma prior_box {i : ℕ} {y : ℤ} (hi : i < ax y) :
    |(pos i).1| ≤ |y| ∧ |(pos i).2| ≤ |y| := by
  have hb := pos_box i
  have hr := radius_mono hi.le
  rw [ax_rad] at hr
  have hc : (radius i : ℤ) ≤ |y| := by rw [← Int.natCast_natAbs]; exact_mod_cast hr
  exact ⟨hb.1.trans hc, hb.2.trans hc⟩

lemma prior_row {i : ℕ} {y : ℤ} (hi : i < ax y) (hy : y ≠ 0)
    (he : (pos i).2 = y) :
    (0 < (pos i).1 ∧ 0 < y) ∨ ((pos i).1 < 0 ∧ y < 0) := by
  have hi₀ : i ≠ 0 := by
    rintro rfl
    simp [pos] at he
    exact hy he.symm
  obtain ⟨hp,h₁,h₂⟩ := radius_bounds hi₀
  have hr := radius_mono hi.le
  rw [ax_rad] at hr
  have hs := (pos_box i).2
  rw [he, ← Int.natCast_natAbs] at hs
  have hra : radius i = y.natAbs := by omega
  have hr' : (radius i : ℤ) = |y| := by rw [hra, Int.natCast_natAbs]
  rw [ring_diff hp] at h₂
  have ht : i - ringStart (radius i) < 8 * radius i := by omega
  rw [pos_formula _ hi₀] at he ⊢
  dsimp only at he ⊢
  by_cases h : y < 0
  · simp [ax, axIndex, h, ← hra, Nat.ne_of_gt hp] at hi
    rw [abs_of_neg h] at hr'
    split_ifs at he ⊢ <;> dsimp only at he ⊢ <;> omega
  · simp [ax, axIndex, h, ← hra, Nat.ne_of_gt hp] at hi
    rw [abs_of_nonneg (by omega : 0 ≤ y)] at hr'
    split_ifs at he ⊢ <;> dsimp only at he ⊢ <;> omega

lemma tab_len (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

lemma tab_old {j n : ℕ} (h : j < n) : (tab n).getD j 0 = a j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | hj
    · rfl
    · rw [tab, List.getD_append _ _ _ _ (by rwa [tab_len]), ih hj]

def allowed (n : ℕ) : Set ℕ := {m | 0 < m ∧ ∀ j < n, SameLine (pos j) (pos n) → a j ≠ m}

lemma a_eq (n : ℕ) : a n = sInf (allowed n) := by
  unfold a
  rw [tab]
  simp only [List.getD, List.getElem?_append, tab_len, lt_irrefl, if_false, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]
  congr 1
  ext m
  exact and_congr_right (fun _ => forall_congr' (fun j => forall_congr' (fun hj => by rw [← List.getD, tab_old hj])))

lemma allowed_nonempty (n : ℕ) : (allowed n).Nonempty := by
  let s := (Finset.range n).image a
  refine ⟨s.sup id + 1, by omega, ?_⟩
  intro j hj _ he
  have hmem : a j ∈ s := mem_image_of_mem a (mem_range.mpr hj)
  have hh : a j ≤ s.sup id := le_sup (f := id) hmem
  omega

lemma noAttack {i j : ℕ} (hij : i < j) (h : SameLine (pos i) (pos j)) : a i ≠ a j := by
  rw [a_eq j]
  exact (Nat.sInf_mem (allowed_nonempty j)).2 i hij h

lemma label_line {i j : ℕ} (e : a i = a j) (h : SameLine (pos i) (pos j)) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (noAttack hij h e).elim
  · exact hij
  · exact (noAttack hij (by simpa only [SameLine, eq_comm] using h) e.symm).elim

lemma blocker {j m : ℕ} (hm : 0 < m) (h : m < a j) :
    ∃ i < j, SameLine (pos i) (pos j) ∧ a i = m := by
  rw [a_eq] at h
  have hn := Nat.notMem_of_lt_sInf h
  simpa [allowed, hm] using hn

lemma ax_label_inj : Function.Injective (fun y : ℤ => a (ax y)) := by
  intro y z h
  have he : ax y = ax z := label_line h (by simp [SameLine, ax_value])
  have h' := congrArg (fun n => (pos n).2) he
  simpa only [ax_value, Prod.snd] using h'

lemma eventually_gt (m : ℕ) : ∃ b : ℕ, ∀ y : ℤ, (b:ℤ) < |y| → m < a (ax y) := by
  classical
  let L := fun y : ℤ => a (ax y)
  let s := (Finset.range (m+1)).preimage L ax_label_inj.injOn
  refine ⟨s.sup Int.natAbs, fun y hy => ?_⟩
  by_contra hn
  change ¬ m < L y at hn
  have hy' : y ∈ s := Finset.mem_preimage.mpr (Finset.mem_range.mpr (by omega))
  have hh : y.natAbs ≤ s.sup Int.natAbs := Finset.le_sup hy'
  rw [← Int.natCast_natAbs] at hy
  omega

-- Columns, rows, and diagonals are separate resources for a fixed label.
def tent (r c x : ℤ) : ℤ := max 0 (r - |x-c|)
def W (N y : ℤ) : ℤ := 8 * tent (40*N) 0 y
def A (N x : ℤ) : ℤ := 18 * tent (20*N) 0 x + 8 * tent (5*N) (20*N) x + 8 * tent (5*N) (-20*N) x
def B (N y : ℤ) : ℤ := 6 * tent (20*N) 0 y
def C (N d : ℤ) : ℤ := 10 * tent (16*N) 0 d
def Z (N y : ℤ) : ℤ := if y = 0 then 640*N else 0

lemma tent_nn (r c x : ℤ) : 0 ≤ tent r c x := le_max_left ..
lemma W_nn (N y : ℤ) : 0 ≤ W N y := mul_nonneg (by decide) (tent_nn ..)
lemma A_nn (N x : ℤ) : 0 ≤ A N x := by
  unfold A
  have h₁ := tent_nn (20*N) 0 x
  have h₂ := tent_nn (5*N) (20*N) x
  have h₃ := tent_nn (5*N) (-20*N) x
  omega
lemma B_nn (N y : ℤ) : 0 ≤ B N y := mul_nonneg (by decide) (tent_nn ..)
lemma C_nn (N d : ℤ) : 0 ≤ C N d := mul_nonneg (by decide) (tent_nn ..)

lemma W_def (N y : ℤ) : W N y = max 0 (320*N-8*|y|) := by
  simp only [W, tent, sub_zero, max_def]
  split_ifs <;> omega

lemma W_le {N : ℤ} (hN : 0 ≤ N) (y : ℤ) : W N y ≤ 320*N := by
  rw [W_def]
  have := abs_nonneg y
  exact max_le (by omega) (by omega)

lemma A_def {N : ℤ} (hN : 0 ≤ N) (x : ℤ) :
    A N x = 9 * max 0 (40*N - 2*abs x) + max 0 (40*N - 4 * abs (40*N - 2 * abs x)) := by
  by_cases hx : 0 ≤ x
  · have hfar : 5*N - abs (x - (-20*N)) ≤ 0 := by rw [abs_of_nonneg (by omega)]; omega
    simp only [A, tent, sub_zero, max_eq_left hfar, abs_of_nonneg hx, mul_zero, add_zero]
    by_cases h : x ≤ 20*N
    · rw [abs_of_nonpos (by omega : x - 20*N ≤ 0), abs_of_nonneg (by omega : 0 ≤ 40*N - 2*x)]
      simp only [max_def]; split_ifs <;> omega
    · rw [abs_of_nonneg (by omega : 0 ≤ x - 20*N), abs_of_nonpos (by omega : 40*N - 2*x ≤ 0)]
      simp only [max_def]; split_ifs <;> omega
  · have hfar : 5*N - abs (x - 20*N) ≤ 0 := by rw [abs_of_nonpos (by omega)]; omega
    simp only [A, tent, sub_zero, max_eq_left hfar, abs_of_nonpos (by omega : x ≤ 0), mul_zero]
    by_cases h : -20*N ≤ x
    · rw [abs_of_nonneg (by omega : 0 ≤ x - (-20*N)), abs_of_nonneg (by omega : 0 ≤ 40*N - 2*(-x))]
      simp only [max_def]; split_ifs <;> omega
    · rw [abs_of_nonpos (by omega : x - (-20*N) ≤ 0), abs_of_nonpos (by omega : 40*N - 2*(-x) ≤ 0)]
      simp only [max_def]; split_ifs <;> omega

lemma B_def (N y : ℤ) : B N y = 3 * max 0 (40*N-2*|y|) := by
  simp only [B, tent, sub_zero, max_def]; split_ifs <;> omega

lemma C_def (N d : ℤ) : C N d = max 0 (160*N-10*|d|) := by
  simp only [C, tent, sub_zero, max_def]; split_ifs <;> omega

lemma diag_cost {N x z a : ℤ} (hN : 0 ≤ N) (ha : |a| = |x|+|z|) :
    W N a ≤ A N x + B N z := by
  rw [W_def, A_def hN, B_def, ha]
  have hu := abs_nonneg x
  have hv := abs_nonneg z
  generalize |x| = u at *
  generalize |z| = v at *
  by_cases h : 0 ≤ 40*N-2*u
  · rw [abs_of_nonneg h, max_eq_right h]
    simp only [max_def]; split_ifs <;> omega
  · rw [abs_of_nonpos (by omega : 40*N-2*u ≤ 0), max_eq_left (by omega : 40*N-2*u ≤ 0)]
    simp only [max_def]; split_ifs <;> omega

lemma row_cost {N x z a : ℤ} (hN : 0 ≤ N) (huv : |x| ≤ |z|)
    (hd : |x-z| = |z| - |x|) (ha : |a| = |x|+|z|) :
    W N z + W N a ≤ A N x + B N z + C N (x-z) := by
  rw [W_def, W_def, A_def hN, B_def, C_def, hd, ha]
  have hun := abs_nonneg x
  generalize |x| = u at *
  generalize |z| = v at *
  by_cases h : 0 ≤ 40*N-2*u
  · rw [abs_of_nonneg h, max_eq_right h]
    simp only [max_def]; split_ifs <;> omega
  · rw [abs_of_nonpos (by omega : 40*N-2*u ≤ 0), max_eq_left (by omega : 40*N-2*u ≤ 0)]
    simp only [max_def]; split_ifs <;> omega

def outer (x z : ℤ) : ℤ := if 0 < z then |x|+|z| else -(|x|+|z|)

lemma outer_abs (x z : ℤ) : |outer x z| = |x|+|z| := by
  unfold outer
  have h := add_nonneg (abs_nonneg x) (abs_nonneg z)
  split_ifs <;> simp only [abs_neg, abs_of_nonneg h]

lemma diag_outer {x z y : ℤ} (hz : z ≠ 0) (hx' : |x| ≤ |y|) (hz' : |z| ≤ |y|)
    (h : y = z-x ∨ y = z+x) : y = outer x z := by
  simp only [outer, abs_eq_max_neg, max_def] at *
  split_ifs at * <;> omega

lemma inner_abs {x z : ℤ} (h : (0<x ∧ 0<z) ∨ (x<0 ∧ z<0)) (h' : |x| ≤ |z|) :
    |x-z| = |z| - |x| := by
  simp only [abs_eq_max_neg, max_def] at *
  split_ifs at * <;> omega

lemma sum_pair_le (N a b : ℤ) :
    (∑ y ∈ ({a,b} : Finset ℤ), W N y) ≤ W N a + W N b := by
  by_cases h : a = b
  · subst b
    simp [W_nn]
  · simp [Finset.sum_insert (by simpa using h : a ∉ ({b} : Finset ℤ))]

lemma hits_cost {N x z : ℤ} (hN : 0 ≤ N) (s : Finset ℤ)
    (h : ∀ y ∈ s, y ≠ 0 ∧ (|x| ≤ |y| ∧ |z| ≤ |y|) ∧
      (z = y → (0<x ∧ 0<z) ∨ (x<0 ∧ z<0)) ∧ (y = z ∨ y = z-x ∨ y = z+x)) :
    (∑ y ∈ s, W N y) ≤ A N x + B N z + C N (x-z) + Z N z := by
  have sub {t : Finset ℤ} (hs : s ⊆ t) : (∑ y ∈ s, W N y) ≤ ∑ y ∈ t, W N y :=
    sum_le_sum_of_subset_of_nonneg hs (fun y _ _ => W_nn N y)
  have hn₁ := A_nn N x
  have hn₂ := B_nn N z
  have hn₃ := C_nn N (x-z)
  by_cases hz : z = 0
  · have hs : s ⊆ ({-x,x} : Finset ℤ) := by
      intro y hy
      have hh := h y hy
      simp only [mem_insert, mem_singleton]
      omega
    have hh := (sub hs).trans (sum_pair_le N (-x) x)
    rw [Z, if_pos hz]
    have h₁ := W_le hN (-x)
    have h₂ := W_le hN x
    omega
  · let a := outer x z
    have ha : |a| = |x|+|z| := outer_abs x z
    have hc : ∀ y ∈ s, y = z ∨ y = a := by
      intro y hy
      obtain ⟨_, ⟨hx',hz'⟩, _, he⟩ := h y hy
      rcases he with he | he
      · exact Or.inl he
      · exact Or.inr (diag_outer hz hx' hz' he)
    rw [Z, if_neg hz, add_zero]
    by_cases hr : z ∈ s
    · have hs : s ⊆ ({z,a} : Finset ℤ) := by
        intro y hy
        simpa using hc y hy
      have hh := h z hr
      exact ((sub hs).trans (sum_pair_le N z a)).trans
        (row_cost hN hh.2.1.1 (inner_abs (hh.2.2.1 rfl) hh.2.1.1) ha)
    · have hs : s ⊆ ({a} : Finset ℤ) := by
        intro y hy
        rcases hc y hy with rfl | he
        · exact (hr hy).elim
        · simpa using he
      have hh := sub hs
      rw [sum_singleton] at hh
      have hd := diag_cost hN ha
      omega

lemma tent_sum_nat (n : ℕ) (c : ℤ) :
    (∑ j ∈ Icc (c-(n:ℤ)) (c+(n:ℤ)), tent n c j) = (n:ℤ)^2 := by
  induction n with
  | zero => simp [tent]
  | succ n ih =>
    push_cast
    let s := Icc (c-(n:ℤ)) (c+(n:ℤ))
    let a := c-((n:ℤ)+1)
    let b := c+((n:ℤ)+1)
    change (∑ j ∈ Icc a b, tent ((n:ℤ)+1) c j) = _
    have he : Icc a b = insert a (insert b s) := by
      ext j
      simp only [a, b, s, mem_Icc, mem_insert]
      omega
    have hab : a ≠ b := by dsimp [a,b]; omega
    have ha : a ∉ s := by simp [a,s]; omega
    have hb : b ∉ s := by simp [b,s]
    have hta : tent ((n:ℤ)+1) c a = 0 := by
      unfold tent a
      rw [abs_of_nonpos (by omega)]
      omega
    have htb : tent ((n:ℤ)+1) c b = 0 := by
      unfold tent b
      rw [abs_of_nonneg (by omega)]
      omega
    rw [he, sum_insert (by simpa using And.intro hab ha), sum_insert hb, hta, htb, zero_add, zero_add]
    have hstep : ∀ j ∈ s, tent ((n:ℤ)+1) c j = tent n c j + 1 := by
      intro j hj
      have hj' : |j-c| ≤ (n:ℤ) := by
        have := mem_Icc.mp hj
        apply abs_le.mpr
        exact ⟨by omega, by omega⟩
      unfold tent
      rw [max_eq_right (by omega : 0 ≤ (n:ℤ)+1-|j-c|), max_eq_right (by omega : 0 ≤ (n:ℤ)-|j-c|)]
      omega
    rw [sum_congr rfl hstep, sum_add_distrib, ih, sum_const, nsmul_eq_mul, mul_one]
    change (n:ℤ)^2 + ((Icc (c-(n:ℤ)) (c+(n:ℤ))).card : ℤ) = _
    rw [Int.card_Icc_of_le _ _ (by omega)]
    ring

lemma tent_sum {r : ℤ} (hr : 0 ≤ r) (c : ℤ) :
    (∑ j ∈ Icc (c-r) (c+r), tent r c j) = r^2 := by
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hr
  exact tent_sum_nat n c

lemma tent_budget {r : ℤ} (hr : 0 ≤ r) (c : ℤ) (s : Finset ℤ) :
    (∑ j ∈ s, tent r c j) ≤ r^2 := by
  let t := Icc (c-r) (c+r)
  rw [← tent_sum hr c]
  calc
    _ = ∑ j ∈ s ∩ t, tent r c j := by
      symm
      apply sum_subset inter_subset_left
      intro j hj hn
      have hn' : j ∉ t := fun hm => hn (mem_inter.mpr ⟨hj,hm⟩)
      have hn'' : ¬ |j-c| ≤ r := by
        rw [abs_le]
        simp only [t, mem_Icc] at hn'
        omega
      exact max_eq_left (by omega)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun j _ _ => tent_nn r c j)

lemma resource_budget {N : ℤ} (hN : 0 ≤ N) (s₁ s₂ s₃ : Finset ℤ) :
    (∑ x ∈ s₁, A N x) + (∑ z ∈ s₂, B N z) + (∑ d ∈ s₃, C N d) + (∑ z ∈ s₂, Z N z)
      ≤ 12560*N^2 + 640*N := by
  have h₁ := tent_budget (by omega : 0 ≤ 20*N) 0 s₁
  have h₂ := tent_budget (by omega : 0 ≤ 5*N) (20*N) s₁
  have h₃ := tent_budget (by omega : 0 ≤ 5*N) (-20*N) s₁
  have h₄ := tent_budget (by omega : 0 ≤ 20*N) 0 s₂
  have h₅ := tent_budget (by omega : 0 ≤ 16*N) 0 s₃
  have h₆ : (∑ z ∈ s₂, Z N z) ≤ 640*N := by
    unfold Z
    rw [Finset.sum_ite_eq']
    split_ifs <;> omega
  simp only [A, B, C, sum_add_distrib, ← Finset.mul_sum]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

lemma demand {N b : ℤ} (hN : 0 ≤ N) (hb : 0 ≤ b) :
    12800*N^2 - (2*b+1)*(320*N) ≤
      ∑ y ∈ (Icc (-40*N) (40*N) \ Icc (-b) b), W N y := by
  let s := Icc (-40*N) (40*N)
  let t := Icc (-b) b
  have hs : (∑ y ∈ s, W N y) = 12800*N^2 := by
    have hh := tent_sum (by omega : 0 ≤ 40*N) 0
    simp only [zero_sub, zero_add] at hh
    simp only [W, ← Finset.mul_sum, s, neg_mul, hh]
    ring
  have hst : (∑ y ∈ s \ t, W N y) + (∑ y ∈ s ∩ t, W N y) = ∑ y ∈ s, W N y := by
    have hd : s \ t = s \ (s ∩ t) := by ext y; simp
    rw [hd, sum_sdiff inter_subset_left]
  have ht : (∑ y ∈ s ∩ t, W N y) ≤ (2*b+1)*(320*N) := by
    calc
      _ ≤ ∑ y ∈ t, W N y := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun y _ _ => W_nn N y)
      _ ≤ ∑ _y ∈ t, 320*N := sum_le_sum (fun y _ => W_le hN y)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul]
        dsimp [t]
        rw [Int.card_Icc_of_le _ _ (by omega)]
        ring
  change _ ≤ ∑ y ∈ s \ t, W N y
  linarith only [ht, hst, hs]

lemma onto_axis (m : ℕ) (hm : 0 < m) : ∃ i : ℕ, (pos i).1 = 0 ∧ a i = m := by
  classical
  by_contra hn
  obtain ⟨b,hb⟩ := eventually_gt m
  let N : ℤ := 5*((b:ℤ)+1)
  have hN : 0 ≤ N := by dsimp [N]; omega
  let t := Icc (-40*N) (40*N) \ Icc (-(b:ℤ)) (b:ℤ)
  have ht : ∀ y ∈ t, (b:ℤ) < |y| := by
    intro y hy
    have hh := (mem_sdiff.mp hy).2
    rw [mem_Icc] at hh
    by_contra h
    exact hh (abs_le.mp (le_of_not_gt h))
  have hex : ∀ y : ℤ, ∃ i : ℕ, y ∈ t →
      i < ax y ∧ SameLine (pos i) (pos (ax y)) ∧ a i = m := by
    intro y
    by_cases hy : y ∈ t
    · obtain ⟨i,hi,hS,hL⟩ := blocker hm (hb y (ht y hy))
      exact ⟨i, fun _ => ⟨hi,hS,hL⟩⟩
    · exact ⟨0, fun h => (hy h).elim⟩
  choose f hf using hex
  let q := t.image f
  let X := fun i : ℕ => (pos i).1
  let Y := fun i : ℕ => (pos i).2
  let D := fun i => X i - Y i
  have hq : ∀ i ∈ q, a i = m := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact (hf y hy).2.2
  have hx0 : ∀ i ∈ q, X i ≠ 0 := fun i hi h => hn ⟨i,h,hq i hi⟩
  have hX : Set.InjOn X ↑q := fun _ hi _ hj h => label_line ((hq _ hi).trans (hq _ hj).symm) (Or.inl h)
  have hY : Set.InjOn Y ↑q := fun _ hi _ hj h => label_line ((hq _ hi).trans (hq _ hj).symm) (Or.inr (Or.inl h))
  have hD : Set.InjOn D ↑q := fun _ hi _ hj h => label_line ((hq _ hi).trans (hq _ hj).symm) (Or.inr (Or.inr (Or.inl h)))
  have hc : (∑ y ∈ t, W N y) ≤ ∑ i ∈ q, (A N (X i) + B N (Y i) + C N (D i) + Z N (Y i)) := by
    rw [← sum_fiberwise_of_maps_to (t := q) (fun y hy => mem_image_of_mem f hy) (W N)]
    apply sum_le_sum
    intro i hi
    apply hits_cost hN
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    have hy₀ : y ≠ 0 := by
      intro hh
      have hh' := ht y hy
      rw [hh, abs_zero] at hh'
      omega
    obtain ⟨hI,hS,_⟩ := hf y hy
    rw [he, ax_value] at hS
    rw [he] at hI
    refine ⟨hy₀, prior_box hI, ?_, ?_⟩
    · intro h
      have hh := prior_row hI hy₀ h
      rwa [← h] at hh
    · have hh := hx0 i hi
      unfold SameLine at hS
      dsimp [X,Y] at hh ⊢
      omega
  have hbudget := resource_budget hN (q.image X) (q.image Y) (q.image D)
  rw [sum_image hX, sum_image hY, sum_image hD, sum_image hY] at hbudget
  simp only [sum_add_distrib] at hc
  have hlower := demand hN (b := (b:ℤ)) (by omega)
  change 12800*N^2 - (2*(b:ℤ)+1)*(320*N) ≤ ∑ y ∈ t, W N y at hlower
  have hgap : 12560*N^2 + 640*N < 12800*N^2 - (2*(b:ℤ)+1)*(320*N) := by
    dsimp [N]
    nlinarith [sq_nonneg (b:ℤ), show (0:ℤ) ≤ b by omega]
  exact (not_lt_of_ge (hlower.trans (hc.trans hbudget))) hgap

end OMA.A276036Proof

open OMA.A276036Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a276036.main := by
  intro m hm
  obtain ⟨i,hi,he⟩ := onto_axis m hm
  exact ⟨i, ⟨hi,he⟩, fun j hj => label_line (hj.2.trans he.symm) (Or.inl (hj.1.trans hi.symm))⟩
