import OMAStatements.S_mo_297608

open scoped BigOperators Topology
open Finset Filter PowerSeries
namespace OMA.Alt297608

noncomputable abbrev Xr : ℝ⟦X⟧ := X
noncomputable abbrev U : ℝ⟦X⟧ := 1-Xr
noncomputable abbrev V : ℝ⟦X⟧ := 1+Xr
noncomputable def S (d : ℕ) : ℝ⟦X⟧ := PowerSeries.mk (fun l => (l : ℝ)^d)
noncomputable def A (d : ℕ) : ℝ⟦X⟧ := U^(d+1) * S d
noncomputable def L (N : ℕ) (F : ℝ⟦X⟧) := ∑ n ∈ range N, |coeff n F|

lemma cx (F : ℝ⟦X⟧) (n : ℕ) : coeff (n+1) (Xr * F) = coeff n F := by
  rw [mul_comm, ← pow_one Xr, PowerSeries.coeff_mul_X_pow']; simp
lemma cx0 (F : ℝ⟦X⟧) : coeff 0 (Xr * F) = 0 := by simp
lemma Lpos (N : ℕ) (F : ℝ⟦X⟧) : 0 ≤ L N F := sum_nonneg fun _ _ => abs_nonneg _
lemma Lmono {N M : ℕ} (h : N ≤ M) (F : ℝ⟦X⟧) : L N F ≤ L M F :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => abs_nonneg _)
lemma Ladd (N : ℕ) (F G : ℝ⟦X⟧) : L N (F+G) ≤ L N F+L N G := by
  unfold L
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => by rw [map_add]; exact abs_add_le _ _
lemma Lsmul (N : ℕ) (c : ℝ) (F : ℝ⟦X⟧) : L N (c • F) = |c| * L N F := by
  simp [L, abs_mul, mul_sum]
lemma Lsum (N : ℕ) (s : Finset ℕ) (F : ℕ → ℝ⟦X⟧) : L N (∑ j ∈ s, F j) ≤ ∑ j ∈ s, L N (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [L]
  | insert j s h ih =>
    simp only [sum_insert h]
    exact (Ladd _ _ _).trans (add_le_add le_rfl ih)
lemma conv (F G : ℝ⟦X⟧) (n : ℕ) : coeff n (F*G) =
    ∑ k ∈ range (n+1), coeff k F * coeff (n-k) G := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a F * coeff b G)]
lemma Lmul (N : ℕ) (F G : ℝ⟦X⟧) : L N (F*G) ≤ L N F * L N G := by
  classical
  unfold L
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [← sum_product (range N) (range N) (fun p => |coeff p.1 F| * |coeff p.2 G|)]
  calc
    _ ≤ ∑ n ∈ range N, ∑ k ∈ range (n+1), |coeff k F| * |coeff (n-k) G| := by
      apply sum_le_sum
      intro n hn
      rw [conv]
      simpa only [abs_mul] using (Finset.abs_sum_le_sum_abs (fun k => coeff k F * coeff (n-k) G) (range (n+1)))
    _ = ∑ p ∈ (range N ×ˢ range N).filter (fun p => p.1+p.2 < N), |coeff p.1 F| * |coeff p.2 G| := by
      rw [sum_sigma' (range N) (fun n => range (n+1)) (fun n k => |coeff k F| * |coeff (n-k) G|)]
      apply sum_bij (fun p _ => (p.2, p.1-p.2))
      · intro p hp
        simp only [mem_sigma, mem_range] at hp
        simp only [mem_filter, mem_product, mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro a ha b hb he
        simp only [mem_sigma, mem_range] at ha hb
        have h1 := congrArg Prod.fst he
        have h2 := congrArg Prod.snd he
        obtain ⟨a1, a2⟩ := a
        obtain ⟨b1, b2⟩ := b
        dsimp at *
        congr 1 <;> omega
      · intro b hb
        simp only [mem_filter, mem_product, mem_range] at hb
        refine ⟨⟨b.1+b.2,b.1⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_range]; exact ⟨hb.2, by omega⟩
        · simp
      · intros; rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
lemma Lsubseq (N M : ℕ) (f : ℕ → ℕ) (hf : Function.Injective f)
    (hb : ∀ n < N, f n < M) (F : ℝ⟦X⟧) : ∑ n ∈ range N, |coeff (f n) F| ≤ L M F := by
  rw [← sum_image (s := range N) (g := f) (f := fun j => |coeff j F|) (fun _ _ _ _ h => hf h)]
  exact sum_le_sum_of_subset_of_nonneg (by
    intro j hj
    rcases mem_image.mp hj with ⟨i, hi, rfl⟩
    exact mem_range.mpr (hb i (mem_range.mp hi))) (fun _ _ _ => abs_nonneg _)
lemma Lshift (N s : ℕ) (F : ℝ⟦X⟧) : L N F ≤ L (N+s) (Xr^s * F) := by
  have h := Lsubseq N (N+s) (fun n => n+s) (by intro a b h; change a+s=b+s at h; omega)
    (by intro n hn; exact Nat.add_lt_add_right hn s) (Xr^s * F)
  simpa [L, PowerSeries.coeff_X_pow_mul'] using h
lemma L1 (N : ℕ) : L N (1 : ℝ⟦X⟧) ≤ 1 := by
  cases N with
  | zero => simp [L]
  | succ n => rw [L, sum_range_succ']; simp [coeff_one]
lemma LX (N : ℕ) : L N Xr ≤ 1 := by
  cases N with
  | zero => simp [L]
  | succ n =>
    have hc (k : ℕ) : coeff (k+1) Xr = coeff k (1 : ℝ⟦X⟧) := by simpa only [mul_one] using cx 1 k
    have h0 : coeff 0 Xr = 0 := by simp [Xr]
    rw [L, sum_range_succ', h0, abs_zero, add_zero]
    simp_rw [hc]
    exact L1 n
lemma LUV (N : ℕ) : L N U ≤ 2 ∧ L N V ≤ 2 := by
  have hp : L N (-Xr) = L N Xr := by simp [L]
  constructor
  · change L N (1-Xr) ≤ 2
    rw [sub_eq_add_neg]; linarith [Ladd N 1 (-Xr), L1 N, LX N]
  · change L N (1+Xr) ≤ 2
    linarith [Ladd N 1 Xr, L1 N, LX N]
lemma Lpow (N d : ℕ) (F : ℝ⟦X⟧) (h : L N F ≤ 2) : L N (F^d) ≤ 2^d := by
  induction d with
  | zero => simpa using L1 N
  | succ d ih =>
    rw [pow_succ, pow_succ]
    exact (Lmul N _ _).trans (mul_le_mul ih h (Lpos _ _) (by positivity))
lemma LpowU (N d : ℕ) : L N (U^d) ≤ 2^d := Lpow N d U (LUV N).1
lemma LpowV (N d : ℕ) : L N (V^d) ≤ 2^d := Lpow N d V (LUV N).2

lemma A0 : A 0 = 1 := by
  have h := PowerSeries.mk_one_mul_one_sub_eq_one (S := ℝ)
  change PowerSeries.mk (fun _ : ℕ => (1 : ℝ)) * U = 1 at h
  simpa [A, S, mul_comm] using h
lemma Ar (d : ℕ) : A (d+1) = Xr * (U * (PowerSeries.derivative ℝ) (A d) + (d+1 : ℝ) • A d) := by
  have h : Xr * (PowerSeries.derivative ℝ) (S d) = S (d+1) := by
    unfold S
    ext n
    cases n with
    | zero => simp [cx0, zero_pow (Nat.succ_ne_zero d)]
    | succ n => rw [cx, PowerSeries.coeff_derivative, coeff_mk, coeff_mk, pow_succ, Nat.cast_succ]
  have hs (F : ℝ⟦X⟧) : (d+1 : ℝ) • F = (↑(d+1 : ℕ) : ℝ⟦X⟧) * F := by
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one]
  rw [hs, A, ← h, A, Derivation.leibniz, PowerSeries.derivative_pow]
  simp only [map_sub, Derivation.map_one_eq_zero, PowerSeries.derivative_X, zero_sub,
    Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, smul_eq_mul, pow_succ]
  ring
lemma Ac0 (d : ℕ) : coeff 0 (A (d+1)) = 0 := by rw [Ar, cx0]
lemma Acr (d n : ℕ) : coeff (n+1) (A (d+1)) = (n+1 : ℝ) * coeff (n+1) (A d) +
    ((d+1 : ℝ) - n) * coeff n (A d) := by
  rw [Ar, cx, sub_mul, one_mul]
  simp only [map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_derivative]
  cases n with
  | zero => simp [cx0]
  | succ n => rw [cx, PowerSeries.coeff_derivative]; simp only [Nat.cast_succ]; ring
lemma Az (d n : ℕ) (h : d < n) : coeff n (A d) = 0 := by
  induction d generalizing n with
  | zero => rw [A0, coeff_one]; simp [Nat.ne_of_gt h]
  | succ d ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    rw [Acr, ih _ (by omega), ih _ (by omega)]; ring
lemma Ap (d n : ℕ) : 0 ≤ coeff n (A d) := by
  induction d generalizing n with
  | zero => simp [A0, coeff_one]; split <;> positivity
  | succ d ih =>
    cases n with
    | zero => simp [Ac0]
    | succ n =>
      by_cases hn : d < n
      · rw [Az _ _ (by omega)]
      · have hh : (n : ℝ) ≤ d := by exact_mod_cast (show n ≤ d by omega)
        rw [Acr]
        exact add_nonneg (mul_nonneg (by positivity) (ih _)) (mul_nonneg (by linarith) (ih _))
lemma Asum (d : ℕ) : ∑ n ∈ range (d+1), coeff n (A d) = d.factorial := by
  induction d with
  | zero => simp [A0]
  | succ d ih =>
    rw [sum_range_succ', Ac0, add_zero]
    simp_rw [Acr, sum_add_distrib]
    have h : ∑ n ∈ range (d+1), (n+1 : ℝ) * coeff (n+1) (A d) =
        ∑ n ∈ range (d+1), (n : ℝ) * coeff n (A d) := by
      have h₁ := sum_range_succ' (fun n => (n : ℝ) * coeff n (A d)) (d+1)
      rw [sum_range_succ, Az d (d+1) (by omega)] at h₁
      simpa using h₁.symm
    rw [h, ← sum_add_distrib, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ← ih, mul_sum]
    apply sum_congr rfl
    intro n hn
    ring
lemma L_A (N d : ℕ) : L N (A d) ≤ d.factorial := by
  have h (m : ℕ) : L m (A d) = ∑ n ∈ range m, coeff n (A d) := by
    simp only [L, abs_of_nonneg (Ap _ _)]
  by_cases hn : N ≤ d+1
  · exact (Lmono hn _).trans_eq ((h _).trans (Asum d))
  · rw [h, ← Asum d]
    apply le_of_eq
    symm
    apply sum_subset (range_mono (by omega))
    intro n _ hn
    apply Az
    simpa only [mem_range, not_lt, Nat.succ_le_iff] using hn

lemma cv (m n : ℕ) : coeff n (V^m) = (m.choose n : ℝ) := by
  have h := Polynomial.coeff_one_add_X_pow ℝ m n
  rw [← Polynomial.coeff_coe] at h
  simpa [V, Xr] using h
lemma cu (m n : ℕ) : coeff n (U^m) = (-1 : ℝ)^n * m.choose n := by
  have h := PowerSeries.coeff_rescale (V^m) (-1) n
  rw [map_pow, cv] at h
  have h₁ : PowerSeries.rescale (-1 : ℝ) V = U := by
    change PowerSeries.rescale (-1 : ℝ) (1+X) = 1-X
    rw [map_add, map_one, PowerSeries.rescale_neg_one_X, sub_eq_add_neg]
  rw [h₁] at h
  exact h
lemma cd0 (m : ℕ) : coeff 0 (U*V^m) = 1 := by
  rw [show U*V^m = V^m-Xr*V^m by ring, map_sub, cx0, cv]; simp
lemma cd (m n : ℕ) : coeff (n+1) (U*V^m) = (m.choose (n+1) : ℝ) - m.choose n := by
  rw [show U*V^m = V^m-Xr*V^m by ring, map_sub, cx, cv, cv]
lemma choose_down (m n : ℕ) (h : m ≤ n) : (2*m).choose (n+1) ≤ (2*m).choose n := by
  by_cases hn : n+1 ≤ 2*m
  · have h₁ := Nat.choose_le_succ_of_lt_half_left (n := 2*m) (r := 2*m-(n+1)) (by omega)
    rw [← Nat.choose_symm hn, ← Nat.choose_symm (show n ≤ 2*m by omega)]
    rwa [show 2*m-n = 2*m-(n+1)+1 by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
lemma bin_even (N m : ℕ) : L N (U*V^(2*m)) ≤ 2*(m.centralBinom : ℝ) := by
  cases N with
  | zero => simp [L]
  | succ N =>
    suffices H : (N ≤ m → L (N+1) (U*V^(2*m)) = ((2*m).choose N : ℝ)) ∧
        L (N+1) (U*V^(2*m)) + ((2*m).choose N : ℝ) ≤ 2*(m.centralBinom : ℝ) from
      le_trans (le_add_of_nonneg_right (by positivity)) H.2
    induction N with
    | zero =>
      have hc : (1 : ℝ) ≤ m.centralBinom := by exact_mod_cast Nat.centralBinom_pos m
      simp [L, cd0]; linarith
    | succ n ih =>
      have hc : (((2*m).choose (n+1) : ℕ) : ℝ) ≤ m.centralBinom := by
        exact_mod_cast Nat.choose_le_centralBinom (n+1) m
      rw [L, sum_range_succ, cd, ← L]
      by_cases hn : n < m
      · have hp : (((2*m).choose n : ℕ) : ℝ) ≤ (2*m).choose (n+1) := by
          exact_mod_cast Nat.choose_le_succ_of_lt_half_left (n := 2*m) (r := n) (by omega)
        rw [ih.1 (by omega), abs_of_nonneg (sub_nonneg.mpr hp)]
        constructor <;> intros <;> linarith
      · have hp : (((2*m).choose (n+1) : ℕ) : ℝ) ≤ (2*m).choose n := by
          exact_mod_cast choose_down m n (by omega)
        rw [abs_of_nonpos (sub_nonpos.mpr hp)]
        constructor
        · omega
        · linarith [ih.2]
noncomputable def central (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4^n
lemma central_pos (n : ℕ) : 0 ≤ central n := by unfold central; positivity
lemma central_rec (n : ℕ) : central (n+1) = ((2*(n : ℝ)+1)/(2*n+2))*central n := by
  have h₀ := Nat.succ_mul_centralBinom_succ n
  have h : ((n : ℝ)+1)*((n+1).centralBinom : ℝ) = 2*(2*(n : ℝ)+1)*(n.centralBinom : ℝ) := by exact_mod_cast h₀
  unfold central
  rw [pow_succ]
  have hn : (0 : ℝ) < (n : ℝ)+1 := by positivity
  field_simp
  linear_combination 2 * h
lemma central_sq (n : ℕ) : ((n : ℝ)+1) * central n ^ 2 ≤ 1 := by
  induction n with
  | zero => norm_num [central]
  | succ n ih =>
    rw [central_rec, Nat.cast_succ, mul_pow, ← mul_assoc]
    have h : ((n : ℝ)+1+1)*((2*(n : ℝ)+1)/(2*n+2))^2 ≤ n+1 := by
      rw [div_pow, ← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans ih
lemma central_lim : Tendsto central atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ)+1))) atTop (𝓝 0) := by
    have h₀ := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using h₀.sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h central_pos fun n => ?_
  apply (Real.le_sqrt (central_pos n) (by positivity)).2
  apply (le_div_iff₀ (by positivity)).2
  simpa [mul_comm] using central_sq n
lemma bin_all (N d : ℕ) : L N (U*V^d) ≤ 2*2^d*central (d/2) := by
  let m := d/2
  let k := d-2*m
  have he : d = 2*m+k := by dsimp [m,k]; omega
  have hx : U*V^d = (U*V^(2*m))*V^k := by rw [he, pow_add, mul_assoc]
  have h4 : (2:ℝ)^(2*m) = 4^m := by rw [pow_mul]; norm_num
  calc
    _ ≤ L N (U*V^(2*m)) * L N (V^k) := hx ▸ Lmul N _ _
    _ ≤ (2*(m.centralBinom : ℝ)) * 2^k := mul_le_mul (bin_even N m) (LpowV N k) (Lpos _ _) (by positivity)
    _ = _ := by
      change _ = 2*2^d*central m
      unfold central
      conv_rhs => rw [he, pow_add, h4]
      have hn : (4:ℝ)^m ≠ 0 := by positivity
      field_simp

noncomputable abbrev E : ℝ⟦X⟧ →ₐ[ℝ] ℝ⟦X⟧ := PowerSeries.expand 2 (by norm_num)
lemma ce (F : ℝ⟦X⟧) (n : ℕ) : coeff (2*n) (E F) = coeff n F := by
  rw [PowerSeries.expand_apply, PowerSeries.coeff_subst_X_pow (by norm_num)]
  simp
lemma co (F : ℝ⟦X⟧) (n : ℕ) : coeff (2*n+1) (E F) = 0 := by
  rw [PowerSeries.expand_apply, PowerSeries.coeff_subst_X_pow (by norm_num), if_neg (by omega)]
lemma eo (F : ℝ⟦X⟧) (n : ℕ) : coeff (2*n) (Xr * E F) = 0 := by
  cases n with
  | zero => exact cx0 _
  | succ n => rw [show 2*(n+1) = (2*n+1)+1 by omega, cx, co]
lemma es (d : ℕ) : S d = E ((2:ℝ)^d • S d) + Xr * E (PowerSeries.mk (fun n => (2*(n : ℝ)+1)^d)) := by
  ext n
  by_cases h : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [map_add, ce, eo, add_zero, PowerSeries.coeff_smul]
    simp [S, mul_pow]
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by omega⟩
    rw [map_add, co, cx, ce, zero_add]
    simp [S]
lemma dyad (d n : ℕ) : coeff (2*n) (V^(d+2) * (U * A d)) = (2:ℝ)^d * coeff n (U * A d) := by
  have hU : E U = U*V := by
    change E (1-Xr) = U*V
    rw [map_sub, map_one, PowerSeries.expand_X]
    ring
  have heq : V^(d+2) * (U * A d) = E (U^(d+2)) * S d := by
    rw [map_pow, hU, mul_pow, A]
    simp only [pow_succ]
    ring
  rw [heq, es, mul_add, ← map_mul, show ∀ (F G : ℝ⟦X⟧), F*(Xr*G) = Xr*(F*G) by intros; ring,
    ← map_mul, map_add, ce, eo, add_zero, mul_smul_comm, PowerSeries.coeff_smul, smul_eq_mul]
  congr 1
  rw [A, pow_succ]
  ring
noncomputable def delta (d : ℕ) : ℝ := 8*central ((d+2)/2)
lemma delta_pos (d : ℕ) : 0 ≤ delta d := by unfold delta central; positivity
lemma delta_lim : Tendsto delta atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ => (d+2)/2) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨2*b, fun d hd => ?_⟩
    change b ≤ (d+2)/2
    omega
  change Tendsto (fun d : ℕ => 8 * central ((d+2)/2)) atTop (𝓝 0)
  simpa [Function.comp_def] using (tendsto_const_nhds (x := (8:ℝ))).mul (central_lim.comp h)
lemma variation (N d : ℕ) : L N (U * A d) ≤ delta d * d.factorial := by
  have h := Lsubseq N (2*N) (fun n => 2*n) (by intro a b h; change 2*a=2*b at h; omega)
    (by intro n hn; change 2*n<2*N; omega) (V^(d+2)*(U*A d))
  have he : (∑ n ∈ range N, |coeff (2*n) (V^(d+2)*(U*A d))|) = (2:ℝ)^d * L N (U*A d) := by
    simp [dyad, abs_mul, mul_sum, L, abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)]
  rw [he, show V^(d+2)*(U*A d) = (U*V^(d+2))*A d by ring] at h
  have h₁ := (Lmul (2*N) (U*V^(d+2)) (A d)).trans (mul_le_mul (bin_all (2*N) (d+2)) (L_A (2*N) d)
    (Lpos _ _) (mul_nonneg (by positivity) (central_pos _)))
  have h₂ : (2:ℝ)^d * L N (U*A d) ≤ 2 * 2^(d+2) * central ((d+2)/2) * d.factorial := h.trans h₁
  have hd : 2 * (2:ℝ)^(d+2) * central ((d+2)/2) * d.factorial = (2:ℝ)^d * (delta d * d.factorial) := by
    unfold delta
    rw [pow_add]
    ring
  exact le_of_mul_le_mul_left (h₂.trans_eq hd) (by positivity)
lemma mon_bound (N r i j : ℕ) (hj : j ≤ r) :
    L N (U^(r+i+2)*S (i+j)) ≤ ((r+i+1).factorial : ℝ) * (2^r * delta (i+j)) := by
  have hpow : U^(r+i+2) = U^(r-j)*U*U^(i+j+1) := by
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  have he : U^(r+i+2)*S (i+j) = U^(r-j)*(U*A (i+j)) := by rw [A, hpow]; ring
  have hd : ((i+j).factorial : ℝ) ≤ (r+i+1).factorial := by
    exact_mod_cast Nat.factorial_le (show i+j ≤ r+i+1 by omega)
  rw [he]
  calc
    _ ≤ L N (U^(r-j))*L N (U*A (i+j)) := Lmul _ _ _
    _ ≤ 2^(r-j)*(delta (i+j)*(i+j).factorial) := mul_le_mul (LpowU _ _)
      (variation _ _) (Lpos _ _) (by positivity)
    _ ≤ 2^r*(delta (i+j)*(r+i+1).factorial) := by
      apply mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
        (mul_le_mul_of_nonneg_left hd (delta_pos _))
      · exact mul_nonneg (delta_pos _) (by positivity)
      · positivity
    _ = _ := by ring

noncomputable def Q (r p : ℕ) : Polynomial ℝ :=
  ((r.factorial : ℝ)⁻¹) • ∏ j ∈ range r, (Polynomial.X + Polynomial.C ((j : ℝ) + 1 - p))
noncomputable def orig (r p i : ℕ) : ℝ⟦X⟧ := PowerSeries.mk (fun l => ((r+l+1).choose r : ℝ) * ((p+1+l : ℕ) : ℝ)^i)
noncomputable def pol (r p i : ℕ) : ℝ⟦X⟧ := PowerSeries.mk (fun n => (Q r p).eval (n : ℝ) * (n : ℝ)^i)
lemma Q_degree (r p : ℕ) : (Q r p).natDegree ≤ r := by
  unfold Q
  apply (Polynomial.natDegree_smul_le _ _).trans
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range r, (1:ℕ) := sum_le_sum fun j _ => by rw [Polynomial.natDegree_X_add_C]
    _ = r := by simp
lemma Q_eval (r p l : ℕ) : (Q r p).eval (l+p+1 : ℝ) = ((r+l+1).choose r : ℝ) := by
  have h := Nat.ascFactorial_eq_factorial_mul_choose (l+1) r
  rw [Nat.ascFactorial_eq_prod_range, show l+1+r = r+l+1 by omega] at h
  have hh := congrArg (fun n : ℕ => (n : ℝ)) h
  push_cast at hh
  have hprod : ∀ j : ℕ, (l : ℝ)+p+1 + ((j : ℝ)+1-p) = (l : ℝ)+1+1+j := by intro; ring
  have hn : (r.factorial : ℝ) ≠ 0 := by positivity
  simp [Q, Polynomial.eval_prod, Polynomial.eval_smul, hprod, hh, hn]
lemma Q_split (r p i : ℕ) : pol r p i = ∑ j ∈ range (r+1), (Q r p).coeff j • S (i+j) := by
  have hd := Q_degree r p
  ext n
  rw [pol, coeff_mk, map_sum, Polynomial.eval_eq_sum_range' (by omega : (Q r p).natDegree < r+1), sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [PowerSeries.coeff_smul, smul_eq_mul, S, coeff_mk, pow_add]
  ring
lemma factlim (a : ℝ) (ha : 0 ≤ a) : Tendsto (fun n : ℕ => a^n / (n.factorial : ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (a * Real.exp a))
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  obtain ⟨n,rfl⟩ : ∃ k, n=k+1 := ⟨n-1, by omega⟩
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  calc
    _ = (a^n / (n.factorial : ℝ)) * a / ((n+1 : ℕ) : ℝ) := by ring
    _ ≤ a * Real.exp a / ((n+1 : ℕ) : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [mul_comm a]
      exact mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp a ha n) ha
noncomputable def initial (s : ℕ) (f : ℕ → ℝ) : ℝ⟦X⟧ := PowerSeries.mk (fun n => if n<s then f n else 0)
lemma initial_trunc (s : ℕ) (f : ℕ → ℝ) : Xr^s * PowerSeries.mk (fun n => f (n+s)) =
    PowerSeries.mk f - initial s f := by
  ext n
  simp only [PowerSeries.coeff_X_pow_mul', map_sub, initial, coeff_mk]
  by_cases h : n<s
  · rw [if_pos h, if_neg (by omega), sub_self]
  · rw [if_neg h, if_pos (by omega), Nat.sub_add_cancel (by omega), sub_zero]
lemma initial_bound (N s i : ℕ) (g : ℕ → ℝ) :
    L N (initial s (fun n => g n * (n : ℝ)^i)) ≤ (∑ n ∈ range s, |g n|) * (s : ℝ)^i := by
  classical
  unfold L
  simp only [initial, coeff_mk]
  have he : (∑ n ∈ range N, |if n < s then g n * (n : ℝ)^i else 0|) =
      ∑ n ∈ (range N).filter (fun n => n < s), |g n * (n : ℝ)^i| := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n hn; split <;> simp_all
  rw [he, sum_mul]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (t := range s) ?_ (fun _ _ _ => abs_nonneg _))
  · apply sum_le_sum
    intro n hn
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)^i)]
    gcongr
    exact Nat.le_of_lt (mem_range.mp hn)
  · intro n hn; simpa only [mem_range] using (mem_filter.mp hn).2

noncomputable def Mbound (r p i : ℕ) : ℝ := ∑ j ∈ range (r+1), |(Q r p).coeff j| * (2^r * delta (i+j))
noncomputable def Ebound (r p i : ℕ) : ℝ :=
  2^(r+i+2) * ((∑ n ∈ range (p+1), |(Q r p).eval (n : ℝ)|) * (((p+1 : ℕ) : ℝ)^i))
lemma poly_bnd (N r p i : ℕ) : L N (U^(r+i+2)*pol r p i) ≤ ((r+i+1).factorial : ℝ)*Mbound r p i := by
  rw [Q_split, mul_sum, Mbound, mul_sum]
  simp_rw [mul_smul_comm]
  refine (Lsum _ _ _).trans (sum_le_sum fun j hj => ?_)
  rw [Lsmul]
  have h := mon_bound N r i j (by have := mem_range.mp hj; omega)
  calc
    _ ≤ |(Q r p).coeff j| * (((r+i+1).factorial : ℝ) * (2^r * delta (i+j))) :=
      mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring
lemma Mbound_lim (r p : ℕ) : Tendsto (Mbound r p) atTop (𝓝 0) := by
  have h (j : ℕ) : Tendsto (fun i : ℕ => |(Q r p).coeff j| * (2^r * delta (i+j))) atTop (𝓝 0) := by
    have h₀ := delta_lim.comp (tendsto_add_atTop_nat j)
    have h₁ := (tendsto_const_nhds (x := (2:ℝ)^r)).mul h₀
    simpa [Function.comp_def] using (tendsto_const_nhds (x := |(Q r p).coeff j|)).mul h₁
  change Tendsto (fun i : ℕ => ∑ j ∈ range (r+1), |(Q r p).coeff j| * (2^r * delta (i+j))) atTop (𝓝 0)
  simpa using (tendsto_finsetSum (range (r+1)) fun j _ => h j)
lemma Ebound_lim (r p : ℕ) : Tendsto (fun i : ℕ => Ebound r p i / ((r+i+1).factorial : ℝ)) atTop (𝓝 0) := by
  let s := ((p+1 : ℕ) : ℝ)
  let C := (2:ℝ)^(r+2) * ∑ n ∈ range (p+1), |(Q r p).eval (n : ℝ)|
  have h : Tendsto (fun i : ℕ => C*((2*s)^i/(i.factorial : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (factlim (2*s) (by dsimp [s]; positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun i => ?_) (fun i => ?_)
  · unfold Ebound; positivity
  · have he : Ebound r p i = C * (2*s)^i := by
      unfold Ebound C s
      rw [show r+i+2 = r+2+i by omega, pow_add, mul_pow]
      ring
    rw [he, mul_div_assoc]
    have hc : 0 ≤ C := by unfold C; positivity
    apply mul_le_mul_of_nonneg_left _ hc
    exact div_le_div_of_nonneg_left (by dsimp [s]; positivity) (by positivity)
      (by exact_mod_cast Nat.factorial_le (show i ≤ r+i+1 by omega))
lemma shift_bnd (r p i : ℕ) : L i (U^(r+i+2)*orig r p i) ≤
        L (i+(p+1)) (U^(r+i+2)*pol r p i) + Ebound r p i := by
  let s := p+1
  let f : ℕ → ℝ := fun n => (Q r p).eval (n : ℝ) * (n : ℝ)^i
  let K := U^(r+i+2)
  have hf : orig r p i = PowerSeries.mk (fun n => f (n+s)) := by
    ext n
    have hcast : ((n+s : ℕ) : ℝ) = (n+p+1 : ℝ) := by simp [s, Nat.cast_add, add_assoc]
    simp only [orig, coeff_mk, f, hcast, Q_eval]
    rw [show p+1+n = n+s by dsimp [s]; omega, hcast]
  have he : Xr^s * (K*orig r p i) = K*pol r p i + -(K*initial s f) := by
    rw [mul_left_comm, hf, initial_trunc, mul_sub, sub_eq_add_neg]
    rfl
  have hn : L (i+s) (-(K*initial s f)) = L (i+s) (K*initial s f) := by simp [L]
  calc
    _ ≤ L (i+s) (Xr^s*(K*orig r p i)) := Lshift _ _ _
    _ ≤ L (i+s) (K*pol r p i) + L (i+s) (K*initial s f) := by rw [he]; exact (Ladd _ _ _).trans_eq (by rw [hn])
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply (Lmul _ _ _).trans
      exact mul_le_mul (LpowU _ _) (initial_bound _ _ _ _) (Lpos _ _) (by positivity)
lemma expr (r p i : ℕ) :
      (∑ l ∈ range i, |∑ k ∈ range (l+1), (-1:ℝ)^(k+1) * ((r+i+2).choose k : ℝ) *
        ((r+(l-k)+1).choose r : ℝ) * ((p+1+(l-k) : ℕ) : ℝ)^i / ((r+i+1).factorial : ℝ)|) =
      L i (U^(r+i+2)*orig r p i) / ((r+i+1).factorial : ℝ) := by
  unfold L
  rw [sum_div]
  apply sum_congr rfl
  intro l hl
  have h : (∑ k ∈ range (l+1), (-1:ℝ)^(k+1) * ((r+i+2).choose k : ℝ) *
        ((r+(l-k)+1).choose r : ℝ) * ((p+1+(l-k) : ℕ) : ℝ)^i / ((r+i+1).factorial : ℝ)) =
        -(coeff l (U^(r+i+2)*orig r p i)) / ((r+i+1).factorial : ℝ) := by
    rw [conv, ← sum_neg_distrib, sum_div]
    apply sum_congr rfl
    intro k hk
    rw [cu, orig, coeff_mk, pow_succ]
    ring
  rw [h, abs_div, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ ↑(r+i+1).factorial)]
end OMA.Alt297608

open OMA.Alt297608

theorem OMA.solution : type_of% @OMA.S_mo_297608.main := by
  intro p q
  simp_rw [expr]
  let r := p+q
  have h : Tendsto (fun i : ℕ => Mbound r p i + Ebound r p i / ((r+i+1).factorial : ℝ)) atTop (𝓝 0) := by
    simpa using (Mbound_lim r p).add (Ebound_lim r p)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun i => div_nonneg (Lpos _ _) (by positivity)) (fun i => ?_)
  have hp : (0:ℝ) < (r+i+1).factorial := by positivity
  have h₀ := (shift_bnd r p i).trans (add_le_add (poly_bnd (i+(p+1)) r p i) le_rfl)
  change L i (U^(r+i+2)*orig r p i) / ((r+i+1).factorial : ℝ) ≤ _
  calc
    _ ≤ (((r+i+1).factorial : ℝ) * Mbound r p i + Ebound r p i) / ((r+i+1).factorial : ℝ) :=
      div_le_div_of_nonneg_right h₀ hp.le
    _ = _ := by rw [add_div, mul_comm _ (Mbound r p i), mul_div_cancel_right₀ _ hp.ne']