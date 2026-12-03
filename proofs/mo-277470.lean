import OMAStatements.S_mo_277470

open Filter Finset
open scoped BigOperators Topology
namespace OMA.L277
open OMA.S_mo_277470

noncomputable def a (k : ℕ) : ℝ := (k : ℝ) * Real.log ((k : ℝ) + 1)
noncomputable def w (k : ℕ) : ℝ := (a k)⁻¹
noncomputable def r (i : ℕ) : ℝ := ((i : ℝ) + 1)⁻¹
noncomputable def cut (i : ℕ) : ℕ := ⌈Real.exp i⌉₊
noncomputable def bin (i : ℕ) : Finset ℕ := Ico (cut i) (cut (i+1))
noncomputable def b (i : ℕ) : ℝ := ∑ k ∈ bin i, w k

lemma log_bound {k : ℕ} (hk : 0 < k) : (1:ℝ)/2 ≤ Real.log ((k:ℝ)+1) := by
  have h : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hh := Real.le_log_one_add_of_nonneg (x := (k:ℝ)) (by positivity)
  rw [add_comm 1] at hh
  refine le_trans ?_ hh
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma a_half {k : ℕ} (hk : 0 < k) : (k:ℝ)/2 ≤ a k := by
  unfold a
  have := mul_le_mul_of_nonneg_left (log_bound hk) (show (0:ℝ) ≤ k by positivity)
  linarith

lemma a_pos {k : ℕ} (hk : 0 < k) : 0 < a k := lt_of_lt_of_le (by positivity) (a_half hk)

lemma a_strict : StrictMono a := by
  intro k l h
  have hl := a_pos (show 0 < l by omega)
  by_cases hk : k = 0
  · simpa [hk, a] using hl
  have hkl : (k:ℝ) < l := by exact_mod_cast h
  rw [a, a, mul_comm (k:ℝ), mul_comm (l:ℝ)]
  exact mul_lt_mul' (Real.log_le_log (by positivity) (by linarith)) hkl (by positivity)
    (lt_of_lt_of_le (by norm_num) (log_bound (show 0 < l by omega)))

lemma harmonic_Ico {m n : ℕ} (hm : 0 < m) (h : m ≤ n) :
    (∑ k ∈ Ico m n, (k:ℝ)⁻¹) = (harmonic (n-1):ℝ) - (harmonic (m-1):ℝ) := by
  have hI (j : ℕ) (hj : 0 < j) : Icc 1 (j-1) = Ico 1 j := by
    apply Finset.ext
    intro k
    simp only [mem_Icc, mem_Ico]
    omega
  rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc]
  push_cast
  rw [hI m hm, hI n (by omega), eq_sub_iff_add_eq, add_comm]
  exact sum_Ico_consecutive _ (by omega) h

lemma cut_zero : cut 0 = 1 := by simp [cut]
lemma cut_mono : Monotone cut := fun _ _ h => Nat.ceil_mono (Real.exp_le_exp.mpr (by exact_mod_cast h))
lemma cut_pos (i : ℕ) : 0 < cut i := by have := cut_mono (Nat.zero_le i); rw [cut_zero] at this; omega

lemma mem_bin {i k : ℕ} : k ∈ bin i ↔ (i:ℝ) ≤ Real.log k ∧ Real.log k < (i:ℝ)+1 ∧ 0 < k := by
  simp only [bin, mem_Ico, cut, Nat.ceil_le, Nat.lt_ceil, Nat.cast_add, Nat.cast_one]
  constructor
  · intro ⟨h, h'⟩
    have hk : (0:ℝ) < k := (Real.exp_pos _).trans_le h
    exact ⟨(Real.le_log_iff_exp_le hk).mpr h, (Real.log_lt_iff_lt_exp hk).mpr h', by exact_mod_cast hk⟩
  · intro ⟨h,h',hk⟩
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    exact ⟨(Real.le_log_iff_exp_le hk').mp h, (Real.log_lt_iff_lt_exp hk').mp h'⟩

lemma cut_sub_tend : Tendsto (fun i => cut i - 1) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (m+1)] with i hi
  have hh := Real.add_one_le_exp (i:ℝ)
  have h : (i:ℝ) ≤ cut i := (show (i:ℝ) ≤ Real.exp i by linarith).trans (Nat.le_ceil _)
  have : i ≤ cut i := by exact_mod_cast h
  omega

lemma log_cut_sub : Tendsto (fun i => Real.log ((cut i - 1 : ℕ):ℝ) - (i:ℝ)) atTop (𝓝 0) := by
  have he : Tendsto (fun i : ℕ => (Real.exp (i:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
  have he' : Tendsto (fun i : ℕ => 1 - (Real.exp (i:ℝ))⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub he
  have hr : Tendsto (fun i => ((cut i - 1 : ℕ):ℝ) / Real.exp i) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le he' tendsto_const_nhds
    · intro i
      have hc := Nat.le_ceil (Real.exp i)
      change Real.exp i ≤ (cut i:ℝ) at hc
      change 1 - (Real.exp (i:ℝ))⁻¹ ≤ (↑(cut i - 1):ℝ) / Real.exp i
      rw [Nat.cast_sub (cut_pos i), Nat.cast_one, le_div_iff₀ (Real.exp_pos _), sub_mul, one_mul, inv_mul_cancel₀ (Real.exp_pos _).ne']
      linarith
    · intro i
      change (↑(cut i - 1):ℝ) / Real.exp i ≤ 1
      rw [Nat.cast_sub (cut_pos i), Nat.cast_one, div_le_iff₀ (Real.exp_pos _), one_mul]
      exact le_of_lt (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (Real.exp_pos _).le))
  have hh := (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp hr
  rw [Real.log_one] at hh
  apply hh.congr'
  filter_upwards [cut_sub_tend.eventually_ge_atTop 1] with i hi
  have hx : (0:ℝ) < ((cut i - 1 : ℕ):ℝ) := by exact_mod_cast hi
  simp [Real.log_div hx.ne' (Real.exp_pos _).ne']

lemma harmonic_bin_limit : Tendsto (fun i => ∑ k ∈ bin i, (k:ℝ)⁻¹) atTop (𝓝 1) := by
  have h := (Real.tendsto_harmonic_sub_log.comp cut_sub_tend).add log_cut_sub
  rw [add_zero] at h
  have h' : Tendsto (fun i => (harmonic (cut i-1):ℝ) - (i:ℝ)) atTop (𝓝 Real.eulerMascheroniConstant) := by
    apply h.congr
    intro i
    dsimp
    ring
  have hd := (h'.comp (tendsto_add_atTop_nat 1)).sub h'
  rw [sub_self] at hd
  have he := hd.add (tendsto_const_nhds (x := (1:ℝ)))
  rw [zero_add] at he
  apply he.congr
  intro i
  rw [bin, harmonic_Ico (cut_pos _) (cut_mono (Nat.le_succ _))]
  dsimp
  push_cast
  ring

lemma bin_log_bounds {i k : ℕ} (hk : k ∈ bin i) : (i:ℝ) ≤ Real.log ((k:ℝ)+1) ∧ Real.log ((k:ℝ)+1) ≤ (i:ℝ)+2 := by
  obtain ⟨hl,hu,hk⟩ := mem_bin.mp hk
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs := Real.log_le_log (show (0:ℝ) < (k:ℝ)+1 by positivity) (show (k:ℝ)+1 ≤ 2*(k:ℝ) by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at hs
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  exact ⟨hl.trans (Real.log_le_log (by positivity : (0:ℝ)<k) (by linarith)), by linarith⟩

lemma b_nonneg (i : ℕ) : 0 ≤ b i := sum_nonneg fun _ hk => inv_nonneg.mpr (a_pos (mem_bin.mp hk).2.2).le

lemma bin_ratio (c : ℝ) : Tendsto (fun i : ℕ => ((i:ℝ)+1)/((i:ℝ)+c)) atTop (𝓝 1) := by
  simpa [add_comm] using (tendsto_add_mul_div_add_mul_atTop_nhds (𝕜 := ℝ) 1 c 1 (d := 1) one_ne_zero)

lemma b_limit : Tendsto (fun i : ℕ => ((i:ℝ)+1) * b i) atTop (𝓝 1) := by
  have hl := (bin_ratio 2).mul harmonic_bin_limit
  have hu := (bin_ratio 0).mul harmonic_bin_limit
  rw [mul_one] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards with i
    dsimp [b]
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro k hk
    have hp : 0 < Real.log ((k:ℝ)+1) := lt_of_lt_of_le (by norm_num) (log_bound (mem_bin.mp hk).2.2)
    rw [w, a, mul_inv_rev, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hp (bin_log_bounds hk).2) (by positivity)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with i hi
    have hip : (0:ℝ) < i := by exact_mod_cast hi
    dsimp [b]
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro k hk
    rw [w, a, mul_inv_rev, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_eq_mul_inv, add_zero]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hip (bin_log_bounds hk).1) (by positivity)

noncomputable def H (N : ℕ) : ℝ := ∑ i ∈ range N, r i
lemma r_nonneg (i : ℕ) : 0 ≤ r i := by unfold r; positivity
lemma H_eq (N : ℕ) : H N = (harmonic N : ℝ) := by simp [H, r, harmonic, Nat.cast_add]
lemma H_nonneg (N : ℕ) : 0 ≤ H N := Finset.sum_nonneg fun i _ => r_nonneg i
lemma H_succ (N : ℕ) : H (N+1) = H N + r N := sum_range_succ ..

noncomputable def grid (M : ℕ) (F : ℕ → ℕ → ℝ) : ℝ := ∑ i ∈ range M, ∑ j ∈ range M, F i j
lemma grid_le {M : ℕ} {F G : ℕ → ℕ → ℝ} (h : ∀ i < M, ∀ j < M, F i j ≤ G i j) : grid M F ≤ grid M G :=
  sum_le_sum fun i hi => sum_le_sum fun j hj => h i (mem_range.mp hi) j (mem_range.mp hj)
lemma grid_congr {M : ℕ} {F G : ℕ → ℕ → ℝ} (h : ∀ i < M, ∀ j < M, F i j = G i j) : grid M F = grid M G :=
  sum_congr rfl fun i hi => sum_congr rfl fun j hj => h i (mem_range.mp hi) j (mem_range.mp hj)
lemma grid_add (M : ℕ) (F G : ℕ → ℕ → ℝ) : grid M (fun i j => F i j + G i j) = grid M F + grid M G := by simp only [grid, sum_add_distrib]
lemma grid_sub (M : ℕ) (F G : ℕ → ℕ → ℝ) : grid M (fun i j => F i j - G i j) = grid M F - grid M G := by simp only [grid, sum_sub_distrib]
lemma grid_mul (M : ℕ) (c : ℝ) (F : ℕ → ℕ → ℝ) : grid M (fun i j => c * F i j) = c * grid M F := by simp only [grid, mul_sum]
lemma grid_flip (M : ℕ) (F : ℕ → ℕ → ℝ) : grid M (fun i j => F j i) = grid M F := sum_comm
lemma abs_grid (M : ℕ) (F : ℕ → ℕ → ℝ) : |grid M F| ≤ grid M (fun i j => |F i j|) :=
  (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs ..)
lemma grid_prod (M : ℕ) (f g : ℕ → ℝ) : grid M (fun i j => f i * g j) = (∑ i ∈ range M, f i) * ∑ j ∈ range M, g j := by
  simp only [grid, ← mul_sum, ← sum_mul]

lemma r_le {N j : ℕ} (h : N+1 ≤ 4*(j+1)) : r j ≤ 4 / ((N:ℝ)+1) := by
  have h' : (N:ℝ)+1 ≤ 4*((j:ℝ)+1) := by exact_mod_cast h
  rw [r, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma strip_sum {N M L U B : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h : ∀ j < M, P j → L ≤ j ∧ j ≤ U ∧ N+1 ≤ 4*(j+1)) (hc : U + 1 - L ≤ B) :
    (∑ j ∈ range M, if P j then r j else 0) ≤ 4 * (B:ℝ) / ((N:ℝ)+1) := by
  rw [← sum_filter]
  have hsub : (range M).filter P ⊆ Icc L U := by
    intro j hj
    obtain ⟨hj, hp⟩ := mem_filter.mp hj
    exact mem_Icc.mpr ⟨(h j (mem_range.mp hj) hp).1, (h j (mem_range.mp hj) hp).2.1⟩
  have hcard := (card_le_card hsub).trans (show (Icc L U).card ≤ B by simpa using hc)
  calc
    _ ≤ ∑ _j ∈ (range M).filter P, (4:ℝ) / ((N:ℝ)+1) := sum_le_sum fun j hj =>
      r_le (h j (mem_range.mp (mem_filter.mp hj).1) (mem_filter.mp hj).2).2.2
    _ = (((range M).filter P).card : ℝ) * (4 / ((N:ℝ)+1)) := by simp
    _ ≤ _ := by rw [← mul_div_assoc, mul_comm _ (4:ℝ)]; gcongr

noncomputable def err (N D : ℕ) : ℝ := (8 * ((D:ℝ)+4) / ((N:ℝ)+1)) * H (N+4)

lemma row_edge {N D : ℕ} (hD : 2*D ≤ N) :
    grid (N+4) (fun i j => if N ≤ j+D then r i * r j else 0) ≤ err N D := by
  have hrow : (∑ j ∈ range (N+4), if N ≤ j+D then r j else 0) ≤ 4 * ((D+4:ℕ):ℝ) / ((N:ℝ)+1) := by
    apply strip_sum (L := N-D) (U := N+3)
    · intro j hj hp
      omega
    · omega
  unfold grid err
  calc
    _ = H (N+4) * ∑ j ∈ range (N+4), if N ≤ j+D then r j else 0 := by
      rw [H, sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      by_cases h : N ≤ j+D <;> simp [h]
    _ ≤ _ := by
      push_cast at hrow
      rw [mul_comm (H (N+4))]
      apply mul_le_mul_of_nonneg_right _ (H_nonneg _)
      exact hrow.trans (by gcongr; norm_num)

lemma diag_edge {N D : ℕ} (hD : 2*D ≤ N) :
    grid (N+4) (fun i j => if N ≤ i+j+D ∧ i+j ≤ N+D then r i * r j else 0) ≤ 2 * err N (2*D) := by
  let F : ℕ → ℕ → ℝ := fun i j => if (N ≤ i+j+D ∧ i+j ≤ N+D) ∧ N+1 ≤ 4*(j+1) then r i * r j else 0
  have hf : grid (N+4) F ≤ err N (2*D) := by
    unfold grid err
    calc
      _ ≤ ∑ i ∈ range (N+4), r i * (4 * ((2*D+1:ℕ):ℝ) / ((N:ℝ)+1)) := by
        apply sum_le_sum
        intro i hi
        let P : ℕ → Prop := fun j => (N ≤ i+j+D ∧ i+j ≤ N+D) ∧ N+1 ≤ 4*(j+1)
        have hrow : (∑ j ∈ range (N+4), if P j then r j else 0) ≤ 4 * ((2*D+1:ℕ):ℝ) / ((N:ℝ)+1) := by
          apply strip_sum (L := N-(i+D)) (U := N+D-i)
          · intro j hj hp
            dsimp [P] at hp
            omega
          · omega
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hrow (r_nonneg i))
        rw [mul_sum]
        exact le_of_eq (sum_congr rfl (fun j hj => by simp only [F, P]; split_ifs <;> simp))
      _ ≤ _ := by
        rw [← sum_mul, ← H, mul_comm (H (N+4))]
        push_cast
        have := H_nonneg (N+4)
        gcongr <;> linarith
  refine le_trans (grid_le (G := fun i j => F i j + F j i) ?_) ?_
  · intro i hi j hj
    dsimp [F]
    have hn := mul_nonneg (r_nonneg i) (r_nonneg j)
    rw [mul_comm (r j) (r i)]
    split_ifs <;> first | omega | linarith
  · rw [grid_add, grid_flip (N+4) F]
    linarith

noncomputable def E (N : ℕ) : ℝ := Real.sqrt ((N:ℝ)+1)
noncomputable def D (N : ℕ) : ℕ := 10 * ⌈E N⌉₊
lemma E_pos (N : ℕ) : 0 < E N := by unfold E; positivity
lemma E_sq (N : ℕ) : E N ^ 2 = (N:ℝ)+1 := Real.sq_sqrt (by positivity)
lemma E_ge (N : ℕ) : 1 ≤ E N := by nlinarith [E_sq N, E_pos N, Nat.cast_nonneg (α := ℝ) N]
lemma Etend : Tendsto E atTop atTop := by
  apply Real.tendsto_sqrt_atTop.comp
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
lemma D_bounds (N : ℕ) : 10*E N ≤ (D N:ℝ) ∧ (D N:ℝ) ≤ 20*E N := by
  have hl := Nat.le_ceil (E N)
  have hu := Nat.ceil_lt_add_one (E_pos N).le
  unfold D
  push_cast
  constructor <;> linarith [E_ge N]
lemma D_small : ∀ᶠ N : ℕ in atTop, 2*D N ≤ N := by
  filter_upwards [Etend.eventually_ge_atTop 42] with N h
  have hs := E_sq N
  have hD := (D_bounds N).2
  have hh : 2 * (D N:ℝ) ≤ (N:ℝ) := by nlinarith [mul_nonneg (show 0 ≤ E N - 42 by linarith) (E_pos N).le]
  exact_mod_cast hh
lemma D_large (K : ℕ) : ∀ᶠ N : ℕ in atTop, K ≤ D N := by
  filter_upwards [Etend.eventually_ge_atTop (K:ℝ)] with N h
  have hh : (K:ℝ) ≤ (D N:ℝ) := by linarith [(D_bounds N).1, E_pos N]
  exact_mod_cast hh
lemma log_over_E : Tendsto (fun N : ℕ => Real.log ((N:ℝ)+1) / E N) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero
  have h' := h.comp (tendsto_atTop_add_const_right _ (1:ℝ) (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop))
  simpa [E, Real.sqrt_eq_rpow, Function.comp_def] using h'
lemma plus_log_over_E (c : ℝ) : Tendsto (fun N : ℕ => (c + Real.log ((N:ℝ)+1)) / E N) atTop (𝓝 0) := by
  have h := ((tendsto_inv_atTop_zero.comp Etend).const_mul c).add log_over_E
  simpa [div_eq_mul_inv, add_mul] using h
lemma H_over_E : Tendsto (fun N : ℕ => H (N+4) / E N) atTop (𝓝 0) := by
  have h0 : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h0 (plus_log_over_E (1 + Real.log 4))
  · intro N
    exact div_nonneg (H_nonneg _) (E_pos _).le
  · intro N
    have hh := harmonic_le_one_add_log (N+4)
    rw [← H_eq] at hh
    push_cast at hh
    have hl := Real.log_le_log (show 0 < (N:ℝ)+4 by positivity) (show (N:ℝ)+4 ≤ 4*((N:ℝ)+1) by linarith [Nat.cast_nonneg (α := ℝ) N])
    rw [Real.log_mul (by norm_num) (by positivity)] at hl
    exact div_le_div_of_nonneg_right (by dsimp; linarith) (E_pos _).le
lemma log_le_E : ∀ᶠ N : ℕ in atTop, Real.log ((N:ℝ)+5) ≤ E N := by
  have h := (plus_log_over_E (Real.log 5)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [h] with N hN
  have hh : (Real.log 5 + Real.log ((N:ℝ)+1)) / E N < 1 := hN
  rw [div_lt_iff₀ (E_pos N), one_mul] at hh
  have hl := Real.log_le_log (show 0 < (N:ℝ)+5 by positivity) (show (N:ℝ)+5 ≤ 5*((N:ℝ)+1) by linarith [Nat.cast_nonneg (α := ℝ) N])
  rw [Real.log_mul (by norm_num) (by positivity)] at hl
  linarith
lemma err_limit (k : ℕ) : Tendsto (fun N : ℕ => err N (k * D N)) atTop (𝓝 0) := by
  have hu := H_over_E.const_mul (8 * (20*(k:ℝ)+4))
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun N => ?_) (fun N => ?_)
  · unfold err
    have := H_nonneg (N+4)
    positivity
  · unfold err
    have hE := E_pos N
    have hh : ((k * D N : ℕ):ℝ)+4 ≤ (20*(k:ℝ)+4)*E N := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (D_bounds N).2 (Nat.cast_nonneg (α := ℝ) k), E_ge N]
    calc
      _ ≤ (8 * ((20*(k:ℝ)+4)*E N) / ((N:ℝ)+1)) * H (N+4) := by
        have := H_nonneg (N+4)
        gcongr
      _ = _ := by rw [← E_sq]; field_simp
lemma exp_error_lim : Tendsto (fun N : ℕ => Real.exp (-E N) * H (N+4)^2) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 1 (by norm_num)).comp Etend
  have hh := h.mul (H_over_E.pow 2)
  rw [zero_mul] at hh
  apply hh.congr
  intro N
  simp only [Function.comp_apply, Real.rpow_two, neg_mul, one_mul]
  have := (E_pos N).ne'
  field_simp

noncomputable def tail (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, ∑ j ∈ range N, if N ≤ i+j+1 then f i * f j else 0

lemma antidiag (N : ℕ) : (∑ i ∈ range N, r i * r (N-1-i)) = 2 * H N * r N := by
  have heq : ∀ i ∈ range N, r i * r (N-1-i) = (r i + r (N-1-i)) * r N := by
    intro i hi
    simp only [mem_range] at hi
    have hc : ((N-1-i : ℕ) : ℝ) + (i:ℝ) + 1 = N := by exact_mod_cast (show N-1-i+i+1 = N by omega)
    unfold r
    have h₁ : (0:ℝ) < (i:ℝ)+1 := by positivity
    have h₂ : (0:ℝ) < ((N-1-i : ℕ):ℝ)+1 := by positivity
    have h₃ : (0:ℝ) < (N:ℝ)+1 := by positivity
    field_simp
    linarith
  rw [sum_congr rfl heq, ← sum_mul, sum_add_distrib]
  have hh : (∑ i ∈ range N, r (N-1-i)) = H N := Finset.sum_range_reflect r N
  rw [hh]
  unfold H
  ring

lemma tail_succ (N : ℕ) : tail r (N+1) = tail r N + r N ^ 2 := by
  unfold tail
  rw [sum_range_succ]
  have hrow : (∑ j ∈ range (N+1), if N+1 ≤ N+j+1 then r N * r j else 0) = r N * H (N+1) := by
    rw [H, mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [if_pos (by omega)]
  rw [hrow]
  have hsplit : ∀ i ∈ range N,
      (∑ j ∈ range (N+1), if N+1 ≤ i+j+1 then r i * r j else 0) =
      (∑ j ∈ range N, if N ≤ i+j+1 then r i * r j else 0) - r i * r (N-1-i) + r i * r N := by
    intro i hi
    simp only [mem_range] at hi
    rw [sum_range_succ, if_pos (by omega)]
    congr 1
    have heq : ∀ j ∈ range N, (if N ≤ i+j+1 then r i * r j else 0) -
        (if N+1 ≤ i+j+1 then r i * r j else 0) = if j = N-1-i then r i * r j else 0 := by
      intro j hj
      simp only [mem_range] at hj
      split_ifs <;> first | omega | ring
    have hterm : (∑ j ∈ range N, if j = N-1-i then r i * r j else 0) = r i * r (N-1-i) := by
      simp [show N-1-i < N by omega]
    have h := (sum_congr rfl heq).trans hterm
    rw [sum_sub_distrib] at h
    linarith
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_sub_distrib, antidiag, ← sum_mul, H_succ]
  change _ - 2 * H N * r N + H N * r N + r N * (H N + r N) = _
  ring

lemma tail_id (N : ℕ) : tail r N = ∑ i ∈ range N, 1 / ((i:ℝ)+1)^2 := by
  induction N with
  | zero => simp [tail]
  | succ n ih => rw [tail_succ, ih, sum_range_succ, r, inv_pow, one_div]

lemma tail_lim : Tendsto (tail r) atTop (𝓝 (Real.pi^2/6)) := by
  rw [show tail r = fun N => ∑ i ∈ range N, 1 / ((i:ℝ)+1)^2 from funext tail_id]
  have h := (hasSum_nat_add_iff (f := fun n : ℕ => 1 / (n:ℝ)^2) 1).2 (by simpa using hasSum_zeta_two)
  simpa only [Nat.cast_add, Nat.cast_one] using h.tendsto_sum_nat

noncomputable def tri (m i j : ℕ) (z : ℝ) : ℝ := if i+j+2 ≤ m then z else 0
noncomputable def sq (m i j : ℕ) (z : ℝ) : ℝ := if i < m ∧ j < m then z else 0
noncomputable def sb (m i j : ℕ) (z : ℝ) : ℝ := if m ≤ i+j+D m ∧ i+j ≤ m+D m then z else 0
noncomputable def rb (m j : ℕ) (z : ℝ) : ℝ := if m ≤ j+D m then z else 0

lemma tail_extend (f : ℕ → ℝ) (N : ℕ) : tail f N =
    grid (N+4) (fun i j => if i < N ∧ j < N ∧ N ≤ i+j+1 then f i*f j else 0) := by
  unfold grid tail
  rw [← sum_subset (range_mono (show N ≤ N+4 by omega))]
  · apply sum_congr rfl
    intro i hi
    rw [← sum_subset (range_mono (show N ≤ N+4 by omega))]
    · apply sum_congr rfl
      intro j hj
      simp [mem_range.mp hi, mem_range.mp hj]
    · intro j _ hj
      have h : ¬j < N := by simpa using hj
      simp [h]
  · intro i _ hi
    have h : ¬i < N := by simpa using hi
    simp [h]

lemma model_eq (f : ℕ → ℝ) (N : ℕ) :
    grid (N+4) (fun i j => tri N i j (f i*f j) - sq N i j (f i*f j)) = -tail f N := by
  rw [tail_extend, ← neg_one_mul, ← grid_mul]
  apply grid_congr
  intro i hi j hj
  unfold tri sq
  split_ifs <;> first | omega | ring

lemma majorant {f : ℕ → ℝ} (hp : ∀ i, 0 ≤ f i) (hf : Tendsto (fun i : ℕ => ((i:ℝ)+1)*f i) atTop (𝓝 1)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, f i ≤ C * r i := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hf.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)))
  let C : ℝ := 2 + ∑ i ∈ range K, ((i:ℝ)+1)*f i
  have hn : ∀ i : ℕ, 0 ≤ ((i:ℝ)+1)*f i := fun i => mul_nonneg (by positivity) (hp i)
  have hsum : 0 ≤ ∑ i ∈ range K, ((i:ℝ)+1)*f i := sum_nonneg fun i _ => hn i
  refine ⟨C, by dsimp [C]; linarith, fun i => ?_⟩
  rw [r, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm (f i)]
  rcases lt_or_ge i K with h|h
  · have hh := single_le_sum (f := fun i : ℕ => ((i:ℝ)+1)*f i) (fun j _ => hn j) (mem_range.mpr h)
    dsimp [C]
    linarith
  · have hh : ((i:ℝ)+1)*f i < 2 := hK i h
    dsimp [C]
    linarith

lemma relative {f : ℕ → ℝ} (hf : Tendsto (fun i : ℕ => ((i:ℝ)+1)*f i) atTop (𝓝 1))
    {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℕ, ∀ i ≥ K, |f i - r i| ≤ δ*r i := by
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp hf δ hδ
  refine ⟨K, fun i hi => ?_⟩
  have hh := hK i hi
  rw [Real.dist_eq] at hh
  have hquot : f i - r i = (((i:ℝ)+1)*f i-1) * r i := by
    unfold r
    field_simp
  rw [hquot, abs_mul, abs_of_nonneg (r_nonneg _)]
  exact mul_le_mul_of_nonneg_right hh.le (r_nonneg _)

lemma rb_grid_bound (N : ℕ) (hD : 2*D N ≤ N) :
    grid (N+4) (fun i j => rb N j (r i*r j)) ≤ err N (D N) := row_edge hD
lemma rb_grid_bound' (N : ℕ) (hD : 2*D N ≤ N) :
    grid (N+4) (fun i j => rb N i (r i*r j)) ≤ err N (D N) := by
  rw [← grid_flip]
  refine (le_of_eq (grid_congr ?_)).trans (rb_grid_bound N hD)
  intro i hi j hj
  rw [mul_comm]

set_option maxHeartbeats 800000 in
lemma tail_close {f : ℕ → ℝ} (hp : ∀ i, 0 ≤ f i) (hf : Tendsto (fun i : ℕ => ((i:ℝ)+1)*f i) atTop (𝓝 1)) :
    Tendsto (fun N => tail f N - tail r N) atTop (𝓝 0) := by
  obtain ⟨C,hC,hmajor⟩ := majorant hp hf
  have hC' : 0 ≤ C := by linarith
  apply Metric.tendsto_nhds.2
  intro ε hε
  let L := Real.pi^2/6 + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let δ := ε / (2*((C+1)*L))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K,hK⟩ := relative hf hδ
  have hL' := tail_lim.eventually (gt_mem_nhds (show Real.pi^2/6 < L by dsimp [L]; linarith))
  have herr : Tendsto (fun N => 2*(C^2+1)*err N (D N)) atTop (𝓝 0) := by
    simpa only [one_mul, mul_zero] using (err_limit 1).const_mul (2*(C^2+1))
  filter_upwards [D_small,D_large K,hL',herr.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by linarith))] with N hD hKD htail herr'
  rw [Real.dist_eq, sub_zero]
  have hpt (i j : ℕ) :
      |(if i < N ∧ j < N ∧ N ≤ i+j+1 then f i*f j else 0) - (if i < N ∧ j < N ∧ N ≤ i+j+1 then r i*r j else 0)| ≤
        ((C+1)*δ) * (if i < N ∧ j < N ∧ N ≤ i+j+1 then r i*r j else 0) +
        (C^2+1) * rb N i (r i*r j) + (C^2+1) * rb N j (r i*r j) := by
    have hn := mul_nonneg (r_nonneg i) (r_nonneg j)
    have hr : 0 ≤ rb N j (r i*r j) := by unfold rb; split_ifs <;> first | exact hn | exact le_rfl
    have hr' : 0 ≤ rb N i (r i*r j) := by unfold rb; split_ifs <;> first | exact hn | exact le_rfl
    have hC2 : 0 ≤ C^2+1 := by positivity
    by_cases hij : i < N ∧ j < N ∧ N ≤ i+j+1
    · simp only [if_pos hij]
      by_cases hk : K ≤ i ∧ K ≤ j
      · have hh := abs_add_le ((f i-r i)*f j) (r i*(f j-r j))
        rw [show (f i-r i)*f j + r i*(f j-r j) = f i*f j - r i*r j by ring, abs_mul, abs_mul,
          abs_of_nonneg (hp j), abs_of_nonneg (r_nonneg i)] at hh
        have h₁ := mul_le_mul (hK i hk.1) (hmajor j) (hp j) (mul_nonneg hδ.le (r_nonneg i))
        have h₂ := mul_le_mul_of_nonneg_left (hK j hk.2) (r_nonneg i)
        nlinarith only [hh,h₁,h₂,mul_nonneg hC2 hr',mul_nonneg hC2 hr]
      · have hh := abs_sub (f i*f j) (r i*r j)
        rw [abs_of_nonneg (mul_nonneg (hp i) (hp j)), abs_of_nonneg hn] at hh
        have h₁ := mul_le_mul (hmajor i) (hmajor j) (hp j) (mul_nonneg hC' (r_nonneg i))
        have hd : N ≤ i+D N ∨ N ≤ j+D N := by omega
        have hn' := mul_nonneg (mul_nonneg (show 0≤C+1 by linarith) hδ.le) hn
        obtain h|h := hd
        · rw [show rb N i (r i*r j) = r i*r j by simp [rb,h]]
          nlinarith only [hh,h₁,hn',mul_nonneg hC2 hr]
        · rw [show rb N j (r i*r j) = r i*r j by simp [rb,h]]
          nlinarith only [hh,h₁,hn',mul_nonneg hC2 hr']
    · simp only [if_neg hij, sub_self, abs_zero, mul_zero, zero_add]
      exact add_nonneg (mul_nonneg hC2 hr') (mul_nonneg hC2 hr)
  have hsum := (abs_grid (N+4) _).trans (grid_le (fun i _ j _ => hpt i j))
  rw [grid_sub, ← tail_extend, ← tail_extend, grid_add, grid_add, grid_mul, grid_mul, grid_mul, ← tail_extend] at hsum
  have h1 := mul_le_mul_of_nonneg_left (rb_grid_bound N hD) (show 0 ≤ C^2+1 by positivity)
  have h2 := mul_le_mul_of_nonneg_left (rb_grid_bound' N hD) (show 0 ≤ C^2+1 by positivity)
  have h3 := mul_le_mul_of_nonneg_left (le_of_lt (show tail r N < L from htail)) (show 0 ≤ (C+1)*δ by positivity)
  have h4 : (C+1)*δ*L = ε/2 := by
    dsimp [δ]
    field_simp
  have h5 : 2*(C^2+1)*err N (D N) < ε/2 := herr'
  linarith

noncomputable def G (t x : ℝ) : ℝ := (⌊t/x⌋ : ℤ) / t
noncomputable def Di (t : ℝ) (k : ℕ) : ℝ := G t (a k*a k) - G t (a k)*G t (a k)
noncomputable def raw (t : ℝ) (k l : ℕ) : ℝ := G t (a k*a l) - G t (a k)*G t (a l)
noncomputable def N (t : ℝ) : ℕ := ⌊Real.log t⌋₊

lemma G_nonneg {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) : 0 ≤ G t x := by
  exact div_nonneg (by exact_mod_cast Int.floor_nonneg.mpr (div_nonneg ht.le hx)) ht.le
lemma G_le {t x : ℝ} (ht : 0 < t) : G t x ≤ x⁻¹ := by
  unfold G
  rw [div_le_iff₀ ht, div_eq_mul_inv, mul_comm x⁻¹]
  exact Int.floor_le _
lemma G_zero_left (t : ℝ) : G t 0 = 0 := by simp [G]
lemma G_zero {t x : ℝ} (ht : 0 ≤ t) (h : t < x) : G t x = 0 := by
  have hr := (div_lt_one (ht.trans_lt h)).mpr h
  have hfloor : ⌊t/x⌋ = 0 := Int.floor_eq_iff.mpr (by simpa using And.intro (div_nonneg ht (ht.trans h.le)) hr)
  simp [G, hfloor]
lemma G_err {t x : ℝ} (ht : 0 < t) : x⁻¹ - G t x ≤ t⁻¹ := by
  have hh : x⁻¹ < G t x + 1 / t := by
    rw [G, ← add_div, lt_div_iff₀ ht, mul_comm, ← div_eq_mul_inv]
    exact Int.lt_floor_add_one _
  rw [one_div] at hh
  linarith
lemma G_exp_err {t x e : ℝ} (ht : 0 < t) (hx : 0 < x) (h : Real.log x ≤ Real.log t - e) :
    x⁻¹ - G t x ≤ Real.exp (-e) * x⁻¹ := by
  apply (G_err ht).trans
  rw [← div_eq_mul_inv, le_div_iff₀ hx, mul_comm t⁻¹, ← div_eq_mul_inv, ← Real.exp_log hx, ← Real.exp_log ht,
    ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  linarith
lemma G_tend {x : ℝ} : Tendsto (fun t => G t x) atTop (𝓝 x⁻¹) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun t => x⁻¹ - t⁻¹) (h := fun _ => x⁻¹)
  · simpa using (tendsto_const_nhds (x := x⁻¹)).sub tendsto_inv_atTop_zero
  · exact tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    linarith [G_err (x := x) ht]
  · exact (eventually_gt_atTop (0:ℝ)).mono fun t ht => G_le ht

lemma Ntend : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp Real.tendsto_log_atTop
lemma Nbounds {t : ℝ} (ht : 1 ≤ t) : (N t:ℝ) ≤ Real.log t ∧ Real.log t < (N t:ℝ)+1 :=
  ⟨Nat.floor_le (Real.log_nonneg ht), Nat.lt_floor_add_one _⟩

lemma out_support {t : ℝ} (ht : 1 ≤ t) {k l : ℕ} (hk : cut (N t+4) ≤ k) (hl : 0 < l) :
    G t (a k*a l) = 0 ∧ G t (a k) = 0 := by
  have hk' : Real.exp ((N t:ℝ)+4) ≤ (k:ℝ) := by
    have z := Nat.ceil_le.mp hk
    push_cast at z
    exact z
  have hau : (0:ℝ) < k := (Real.exp_pos _).trans_le hk'
  have ha := a_half (show 0 < k by exact_mod_cast hau)
  have hb := a_half hl
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hb' : (1:ℝ)/2 ≤ a l := by linarith
  have hk₂ : 4*t < (k:ℝ) := by
    have h₁ := Real.exp_lt_exp.mpr (Nbounds ht).2
    rw [Real.exp_log (by linarith : 0 < t)] at h₁
    have h₂ : 4 ≤ Real.exp 3 := by linarith only [Real.add_one_le_exp (3:ℝ)]
    rw [show (N t:ℝ)+4 = ((N t:ℝ)+1)+3 by ring, Real.exp_add] at hk'
    exact (mul_lt_mul' h₂ h₁ (by linarith : 0 ≤ t) (by positivity)).trans_le (by rwa [mul_comm])
  have hka : 2*t < a k := by linarith
  have hp : t < a k * a l := by nlinarith [mul_le_mul_of_nonneg_left hb' (show 0 ≤ a k by linarith)]
  exact ⟨G_zero (by linarith) hp, G_zero (by linarith) (by linarith)⟩

noncomputable def e : ℕ+ ≃ ↥logSet :=
  Equiv.ofBijective (fun k => ⟨a k, ⟨k,rfl⟩⟩) (by
    constructor
    · intro k l hk
      apply Subtype.ext
      exact a_strict.injective (congrArg Subtype.val hk)
    · rintro ⟨x,k,rfl⟩
      exact ⟨k,rfl⟩)

lemma represent (n : ℕ+) : unrestrictedSum n =
    (∑ k ∈ Ico 1 (cut (N (n:ℕ)+4)), ∑ l ∈ Ico 1 (cut (N (n:ℕ)+4)), raw (n:ℕ) k l) - (∑' k : ℕ, Di (n:ℕ) k) := by
  classical
  let t : ℝ := (n:ℕ)
  have ht : 1 ≤ t := by
    change (1:ℝ) ≤ ((n:ℕ):ℝ)
    exact_mod_cast (show (1:ℕ) ≤ (n:ℕ) from n.pos)
  let s := Ico 1 (cut (N t+4))
  let f : ℕ × ℕ → ℝ := fun p => if p.1 = p.2 then 0 else raw t p.1 p.2
  have hf : unrestrictedSum n = ∑' p, f p := by
    unfold unrestrictedSum
    rw [← (e.prodCongr e).tsum_eq]
    have hmap : Function.Injective (fun p : ℕ+ × ℕ+ => ((p.1:ℕ),(p.2:ℕ))) := by
      intro p q h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    have hs : Function.support f ⊆ Set.range (fun p : ℕ+ × ℕ+ => ((p.1:ℕ),(p.2:ℕ))) := by
      rintro ⟨k,l⟩ hn
      have hn' : f (k,l) ≠ 0 := hn
      have hk : 0 < k := by
        by_contra! hh
        have : k = 0 := by omega
        subst k
        simp [f, raw, a, G_zero_left] at hn'
      have hl : 0 < l := by
        by_contra! hh
        have : l = 0 := by omega
        subst l
        simp [f, raw, a, G_zero_left] at hn'
      exact ⟨(⟨k,hk⟩,⟨l,hl⟩),rfl⟩
    rw [← hmap.tsum_eq hs]
    apply tsum_congr
    rintro ⟨k,l⟩
    change phi n (a k) (a l) = _
    simp only [phi, f, raw, G, t, a_strict.injective.eq_iff]
  have hzero (k l : ℕ) (h : k ∉ s ∨ l ∉ s) : raw t k l = 0 := by
    by_cases hk : k = 0
    · simp [hk, raw, a, G_zero_left]
    by_cases hl : l = 0
    · simp [hl, raw, a, G_zero_left]
    have hs' {j : ℕ} (hj : j ≠ 0) (hjs : j ∉ s) : cut (N t+4) ≤ j := by
      simp only [s, mem_Ico] at hjs
      omega
    rcases h with h|h
    · obtain ⟨h₁,h₂⟩ := out_support ht (hs' hk h) (Nat.pos_of_ne_zero hl)
      simp [raw, h₁,h₂]
    · obtain ⟨h₁,h₂⟩ := out_support ht (hs' hl h) (Nat.pos_of_ne_zero hk)
      simp [raw, mul_comm (a k), h₁,h₂]
  have hsum : (∑' p, f p) = ∑ k ∈ s, ∑ l ∈ s, f (k,l) := by
    rw [tsum_eq_sum (s := s ×ˢ s), sum_product]
    intro p hp
    have hh : p.1 ∉ s ∨ p.2 ∉ s := not_and_or.mp (fun hh => hp (mem_product.mpr hh))
    simp [f, hzero _ _ hh]
  have hd : (∑' k : ℕ, Di t k) = ∑ k ∈ s, Di t k := by
    apply tsum_eq_sum
    intro k hk
    exact hzero k k (Or.inl hk)
  change _ = (∑ k ∈ s, ∑ l ∈ s, raw t k l) - (∑' k : ℕ, Di t k)
  rw [hf, hsum, hd, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  have heq : ∀ l, f (k,l) = raw t k l - if l = k then Di t k else 0 := by
    intro l
    by_cases h : l = k
    · subst l; simp [f, Di, raw]
    · simp [f, h, Ne.symm h]
  simp [heq, sum_sub_distrib, hk]

lemma Di_limit : Tendsto (fun t => ∑' k, Di t k) atTop (𝓝 0) := by
  have hsum : Summable (fun k : ℕ => 8 * (1 / (k:ℝ)^2)) := hasSum_zeta_two.summable.mul_left 8
  have hh : Tendsto (fun t => ∑' k, Di t k) atTop (𝓝 (∑' k : ℕ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence hsum
    · intro k
      simpa [Di, mul_inv_rev] using (G_tend (x := a k*a k)).sub ((G_tend (x := a k)).mul (G_tend (x := a k)))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht k
      by_cases hk : k = 0
      · simp [Di, hk, a, G_zero_left]
      have hk' : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have h := a_half (Nat.pos_of_ne_zero hk)
      have ha : 0 < a k := by linarith
      have hG := G_le (x := a k) ht
      have hGG := G_le (x := a k*a k) ht
      rw [mul_inv_rev] at hGG
      have hp := G_nonneg ht ha.le
      have hpp := G_nonneg ht (mul_pos ha ha).le
      have hs := mul_le_mul hG hG hp (inv_nonneg.mpr ha.le)
      have hw : (a k)⁻¹ ≤ 2 / (k:ℝ) := by
        rw [show (2:ℝ)/(k:ℝ) = ((k:ℝ)/2)⁻¹ by field_simp]
        exact inv_anti₀ (by positivity) h
      have hs' := mul_le_mul hw hw (inv_nonneg.mpr ha.le) (by positivity : 0 ≤ 2/(k:ℝ))
      have he : (2/(k:ℝ))*(2/(k:ℝ)) ≤ 8*(1/(k:ℝ)^2) := by
        field_simp
        norm_num
      rw [Real.norm_eq_abs]
      apply abs_le.mpr
      constructor <;> dsimp [Di] <;> linarith [mul_nonneg hp hp]
  simpa using hh

lemma a_log_lower {i k : ℕ} (h : k ∈ bin i) : (i:ℝ) - 1 ≤ Real.log (a k) := by
  obtain ⟨hl,hu,hk⟩ := mem_bin.mp h
  have hlog := log_bound hk
  have hp : 0 < Real.log ((k:ℝ)+1) := by linarith
  have hv := Real.log_le_log (by norm_num : (0:ℝ)<1/2) hlog
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  rw [one_div, Real.log_inv] at hv
  rw [a, Real.log_mul (by positivity) hp.ne']
  linarith
lemma a_log_upper {m i k : ℕ} (hi : i < m+4) (h : k ∈ bin i) (hm : Real.log ((m:ℝ)+5) ≤ E m) :
    Real.log (a k) ≤ (i:ℝ) + 1 + E m := by
  obtain ⟨hl,hu,hk⟩ := mem_bin.mp h
  have hlog := log_bound hk
  have hp : 0 < Real.log ((k:ℝ)+1) := by linarith
  have hi' : (i:ℝ)+2 ≤ (m:ℝ)+5 := by exact_mod_cast (show i+2 ≤ m+5 by omega)
  have hv := Real.log_le_log hp ((bin_log_bounds h).2.trans hi')
  rw [a, Real.log_mul (by positivity) hp.ne']
  linarith

lemma indicator_err {P C : Prop} [Decidable P] [Decidable C] {F W δ : ℝ}
    (hF : 0 ≤ F) (hW : F ≤ W) (hδ : 0 ≤ δ)
    (hyes : ¬C → P → W-F ≤ δ*W) (hno : ¬C → ¬P → F=0) :
    |F - (if P then W else 0)| ≤ δ*W + (if C then W else 0) := by
  have hpos := mul_nonneg hδ (hF.trans hW)
  by_cases hc : C <;> by_cases hp : P
  · rw [if_pos hc, if_pos hp, abs_of_nonpos (sub_nonpos.mpr hW)]; linarith
  · rw [if_pos hc, if_neg hp, sub_zero, abs_of_nonneg hF]; linarith
  · rw [if_neg hc, if_pos hp, abs_of_nonpos (sub_nonpos.mpr hW), add_zero]; linarith [hyes hc hp]
  · rw [if_neg hc, if_neg hp, hno hc hp, sub_zero, abs_zero, add_zero]; exact hpos

set_option maxHeartbeats 800000 in
lemma raw_err {t : ℝ} (ht : 1 ≤ t) {m i j k l : ℕ} (hm : m = N t)
    (hi : i < m+4) (hj : j < m+4) (hk : k ∈ bin i) (hl : l ∈ bin j)
    (hlog : Real.log ((m:ℝ)+5) ≤ E m) :
    |raw t k l - (tri m i j (w k*w l) - sq m i j (w k*w l))| ≤
      (3 * Real.exp (-E m)) * (w k*w l) + sb m i j (w k*w l) + rb m i (w k*w l) + rb m j (w k*w l) := by
  have ht' : 0 < t := by linarith
  have hka := a_pos (mem_bin.mp hk).2.2
  have hla := a_pos (mem_bin.mp hl).2.2
  have hWk : 0 ≤ w k := inv_nonneg.mpr hka.le
  have hWl : 0 ≤ w l := inv_nonneg.mpr hla.le
  have hGk := G_nonneg ht' hka.le
  have hGl := G_nonneg ht' hla.le
  have hGkle : G t (a k) ≤ w k := G_le ht'
  have hGlle : G t (a l) ≤ w l := G_le ht'
  have hD := (D_bounds m).1
  have hE := E_ge m
  have hDn : 2 ≤ D m := by exact_mod_cast (show (2:ℝ) ≤ (D m:ℝ) by linarith)
  have hT := Nbounds ht
  rw [← hm] at hT
  have htri : |G t (a k*a l) - tri m i j (w k*w l)| ≤ Real.exp (-E m) * (w k*w l) + sb m i j (w k*w l) := by
    unfold tri sb
    apply indicator_err (G_nonneg ht' (mul_pos hka hla).le) (by simpa [w, mul_inv_rev, mul_comm] using G_le (x := a k*a l) ht') (Real.exp_pos _).le
    · intro hc hp
      have hh : i+j+D m < m := by omega
      have hh' : (i:ℝ)+(j:ℝ)+(D m:ℝ) < m := by exact_mod_cast hh
      have hval : Real.log (a k*a l) ≤ Real.log t - E m := by
        rw [Real.log_mul hka.ne' hla.ne']
        linarith [a_log_upper hi hk hlog, a_log_upper hj hl hlog, hT.1]
      simpa [w, mul_inv_rev, mul_comm] using G_exp_err ht' (mul_pos hka hla) hval
    · intro hc hp
      have hh : m+D m < i+j := by omega
      have hh' : (m:ℝ)+(D m:ℝ) < (i:ℝ)+(j:ℝ) := by exact_mod_cast hh
      apply G_zero ht'.le
      apply (Real.log_lt_log_iff ht' (mul_pos hka hla)).mp
      rw [Real.log_mul hka.ne' hla.ne']
      linarith [a_log_lower hk, a_log_lower hl, hT.2]
  have hsq : |G t (a k)*G t (a l) - sq m i j (w k*w l)| ≤
      (2*Real.exp (-E m)) * (w k*w l) + (if m ≤ i+D m ∨ m ≤ j+D m then w k*w l else 0) := by
    unfold sq
    apply indicator_err (mul_nonneg hGk hGl) (mul_le_mul hGkle hGlle hGl hWk) (by positivity)
    · intro hc hp
      have h₁ : i+D m < m := by omega
      have h₂ : j+D m < m := by omega
      have h₁' : (i:ℝ)+(D m:ℝ) < m := by exact_mod_cast h₁
      have h₂' : (j:ℝ)+(D m:ℝ) < m := by exact_mod_cast h₂
      have hk' := G_exp_err ht' hka (e := E m) (by linarith [a_log_upper hi hk hlog, hT.1])
      have hl' := G_exp_err ht' hla (e := E m) (by linarith [a_log_upper hj hl hlog, hT.1])
      change w k - G t (a k) ≤ Real.exp (-E m) * w k at hk'
      change w l - G t (a l) ≤ Real.exp (-E m) * w l at hl'
      have ha := mul_le_mul_of_nonneg_right hk' hWl
      have hb := mul_le_mul_of_nonneg_left hl' hGk
      have hc' := mul_le_mul_of_nonneg_right hGkle (show 0 ≤ Real.exp (-E m) * w l by positivity)
      nlinarith only [ha, hb, hc']
    · intro hc hp
      omega
  have hrow : (if m ≤ i+D m ∨ m ≤ j+D m then w k*w l else 0) ≤ rb m i (w k*w l) + rb m j (w k*w l) := by
    have hw := mul_nonneg hWk hWl
    unfold rb
    split_ifs <;> first | omega | linarith
  unfold raw
  rw [show G t (a k*a l) - G t (a k)*G t (a l) - (tri m i j (w k*w l) - sq m i j (w k*w l)) =
    (G t (a k*a l) - tri m i j (w k*w l)) - (G t (a k)*G t (a l) - sq m i j (w k*w l)) by ring]
  have hh := abs_sub (G t (a k*a l) - tri m i j (w k*w l)) (G t (a k)*G t (a l) - sq m i j (w k*w l))
  nlinarith only [hh, htri, hsq, hrow]

lemma partition (M : ℕ) (f : ℕ → ℝ) : (∑ i ∈ range M, ∑ k ∈ bin i, f k) = ∑ k ∈ Ico 1 (cut M), f k := by
  induction M with
  | zero => simp [cut_zero]
  | succ m ih =>
    rw [sum_range_succ, ih, bin, sum_Ico_consecutive f (by rw [← cut_zero]; exact cut_mono (Nat.zero_le m)) (cut_mono (Nat.le_succ m))]

noncomputable def cell (i j : ℕ) (F : ℕ → ℕ → ℝ) : ℝ := ∑ k ∈ bin i, ∑ l ∈ bin j, F k l
lemma cell_le {i j : ℕ} {F G : ℕ → ℕ → ℝ} (h : ∀ k ∈ bin i, ∀ l ∈ bin j, F k l ≤ G k l) : cell i j F ≤ cell i j G :=
  sum_le_sum fun k hk => sum_le_sum fun l hl => h k hk l hl
lemma cell_sub (i j : ℕ) (F G : ℕ → ℕ → ℝ) : cell i j (fun k l => F k l - G k l) = cell i j F - cell i j G := by simp only [cell, sum_sub_distrib]
lemma cell_abs (i j : ℕ) (F : ℕ → ℕ → ℝ) : |cell i j F| ≤ cell i j (fun k l => |F k l|) :=
  (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs ..)
lemma cell_add (i j : ℕ) (F G : ℕ → ℕ → ℝ) : cell i j (fun k l => F k l + G k l) = cell i j F + cell i j G := by simp only [cell, sum_add_distrib]
lemma cell_scale (i j : ℕ) (c : ℝ) : cell i j (fun k l => c * (w k*w l)) = c * (b i*b j) := by
  simp only [cell, b, ← mul_sum, ← sum_mul]
lemma cell_select (i j : ℕ) (P : Prop) [Decidable P] :
    cell i j (fun k l => if P then w k*w l else 0) = if P then b i*b j else 0 := by
  by_cases h : P
  · simp only [if_pos h, cell, b, ← mul_sum, ← sum_mul]
  · simp [if_neg h, cell]
lemma grid_partition (M : ℕ) (F : ℕ → ℕ → ℝ) : grid M (fun i j => cell i j F) =
    ∑ k ∈ Ico 1 (cut M), ∑ l ∈ Ico 1 (cut M), F k l := by
  simp only [grid, cell]
  rw [← partition M]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  exact partition M (F k)

set_option maxHeartbeats 1000000 in
lemma approximation {t : ℝ} (ht : 1 ≤ t) (m : ℕ) (hm : m = N t) (hD : 2*D m ≤ m)
    (hlog : Real.log ((m:ℝ)+5) ≤ E m) {C : ℝ} (hC : 1 ≤ C) (hmajor : ∀ i, b i ≤ C * r i) :
    |(∑ k ∈ Ico 1 (cut (m+4)), ∑ l ∈ Ico 1 (cut (m+4)), raw t k l) + tail b m| ≤
    C^2*(3*(Real.exp (-E m)*H (m+4)^2) + 2*err m (2*D m) + 2*err m (D m)) := by
  rw [← grid_partition, ← sub_neg_eq_add, ← model_eq, ← grid_sub]
  refine (abs_grid _ _).trans (le_trans (grid_le (G := fun i j => C^2 * ((3*Real.exp (-E m))*(r i*r j)) +
    C^2 * sb m i j (r i*r j) + C^2 * rb m i (r i*r j) + C^2 * rb m j (r i*r j)) ?_) ?_)
  · intro i hi j hj
    have hcell : cell i j (fun k l => tri m i j (w k*w l) - sq m i j (w k*w l)) =
        tri m i j (b i*b j) - sq m i j (b i*b j) := by
      simp only [cell_sub, tri, sq, cell_select]
    rw [← hcell, ← cell_sub]
    refine (cell_abs _ _ _).trans (le_trans (cell_le (fun k hk l hl => raw_err ht hm hi hj hk hl hlog)) ?_)
    simp only [cell_add, cell_scale, sb, rb, cell_select]
    have hc : 0 ≤ C := by linarith
    have h := mul_le_mul (hmajor i) (hmajor j) (b_nonneg _) (mul_nonneg hc (r_nonneg _))
    have h' : b i*b j ≤ C^2*(r i*r j) := by nlinarith only [h]
    have hε := mul_le_mul_of_nonneg_left h' (show 0 ≤ 3*Real.exp (-E m) by positivity)
    split_ifs <;> nlinarith only [hε,h']
  · simp only [grid_add, grid_mul, grid_prod, ← pow_two]
    rw [← H]
    have h₁ := mul_le_mul_of_nonneg_left (diag_edge hD) (sq_nonneg C)
    have h₂ := mul_le_mul_of_nonneg_left (rb_grid_bound m hD) (sq_nonneg C)
    have h₃ := mul_le_mul_of_nonneg_left (rb_grid_bound' m hD) (sq_nonneg C)
    change C^2 * grid (m+4) (fun i j => sb m i j (r i*r j)) ≤ _ at h₁
    nlinarith only [h₁,h₂,h₃]

end OMA.L277

open OMA.L277 in
theorem OMA.solution : type_of% @OMA.S_mo_277470.main := by
  obtain ⟨C,hC,hmajor⟩ := majorant b_nonneg b_limit
  let F : ℝ → ℝ := fun t => ∑ k ∈ Ico 1 (cut (N t+4)), ∑ l ∈ Ico 1 (cut (N t+4)), raw t k l
  have he : Tendsto (fun m => C^2*(3*(Real.exp (-E m)*H (m+4)^2) + 2*err m (2*D m) + 2*err m (D m))) atTop (𝓝 0) := by
    simpa only [one_mul,mul_zero,add_zero] using
      (((exp_error_lim.const_mul 3).add ((err_limit 2).const_mul 2)).add ((err_limit 1).const_mul 2)).const_mul (C^2)
  have hx : Tendsto (fun t : ℝ => F t + tail b (N t)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [eventually_ge_atTop (1:ℝ), Ntend.eventually D_small, Ntend.eventually log_le_E,
      (he.comp Ntend).eventually (gt_mem_nhds hε)] with t ht hd hl he'
    rw [Real.dist_eq, sub_zero]
    exact (approximation ht _ rfl hd hl hC hmajor).trans_lt he'
  have hb : Tendsto (tail b) atTop (𝓝 (Real.pi^2/6)) := by
    simpa only [sub_add_cancel,zero_add] using (tail_close b_nonneg b_limit).add tail_lim
  have hF := hx.sub (hb.comp Ntend)
  simp only [add_sub_cancel_right,zero_sub, Function.comp_apply] at hF
  have ht : Tendsto (fun n : ℕ+ => ((n:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hf := (hF.sub Di_limit).comp ht
  rw [sub_zero] at hf
  exact hf.congr (fun n => (represent n).symm)
