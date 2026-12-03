import OMAStatements.S_mo_439122

open Filter Topology OMA.S_mo_439122

namespace OMA.Aux439122

abbrev Seq (p : ENNReal) := lp (fun _ : ℕ => ℝ) p
noncomputable abbrev q : ENNReal := ENNReal.ofReal (4 / 3)
instance : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
instance : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩
instance : Fact ((1 : ENNReal) ≤ q) := ⟨by rw [q, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)⟩
instance : ENNReal.HolderConjugate (4 : ENNReal) q := by
  apply ENNReal.HolderConjugate.of_toReal
  simp only [q, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (4 / 3 : ℝ))]
  norm_num [Real.holderConjugate_iff]

lemma qreal : q.toReal = 4 / 3 := ENNReal.toReal_ofReal (by norm_num)

lemma mul_bound (_i : ℕ) : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ ((1 : NNReal) : ℝ) := by simp

noncomputable def pairing (p r : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    [ENNReal.HolderConjugate p r] : Seq p →L[ℝ] StrongDual ℝ (Seq r) :=
  lp.dualPairing p r (fun _ => ContinuousLinearMap.mul ℝ ℝ) (K := 1) mul_bound

lemma pairing_bound (p r : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    [ENNReal.HolderConjugate p r] (z : Seq p) : ‖pairing p r z‖ ≤ ‖z‖ := by
  have h : ‖pairing p r‖ ≤ 1 := by
    unfold pairing
    exact lp.norm_dualPairing _ _
  calc
    _ ≤ ‖pairing p r‖ * ‖z‖ := (pairing p r).le_opNorm z
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right h (norm_nonneg z)

noncomputable def basis (p : ENNReal) (n : ℕ) : Seq p := lp.single p n 1

@[simp] lemma bas_at (p : ENNReal) (n j : ℕ) : basis p n j = if j = n then 1 else 0 := by
  by_cases hn : j = n <;> simp [basis, hn, lp.single_apply]

lemma pairing_basis (p r : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    [ENNReal.HolderConjugate p r] (n : ℕ) (z : Seq r) : pairing p r (basis p n) z = z n := by
  unfold pairing
  rw [lp.dualPairing_apply, tsum_eq_single n]
  · simp
  · intro j hj; simp [hj]

lemma norm_eq (p : ENNReal) (hp : 0 < p.toReal) (s : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ i ∈ s, ‖a i‖ = 1) :
    ‖∑ i ∈ s, a i • basis p i‖ = (s.card : ℝ) ^ (1 / p.toReal) := by
  classical
  have hsum (j : ℕ) : ((∑ i ∈ s, a i • basis p i : Seq p) : ℕ → ℝ) j = if j ∈ s then a j else 0 := by
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, bas_at, smul_eq_mul]
    simp [Finset.sum_ite_eq]
  rw [lp.norm_eq_tsum_rpow hp]
  simp_rw [hsum, apply_ite (fun x : ℝ => ‖x‖ ^ p.toReal), norm_zero, Real.zero_rpow hp.ne']
  congr 1
  rw [tsum_eq_sum (s := s) (fun i hi => if_neg hi)]
  simp +contextual [ha]

lemma tendsto_of_growth (C r : ℝ) (hr : r < 1) (a : ℕ → ℝ)
    (h : ∀ s : Finset ℕ, ∑ i ∈ s, ‖a i‖ ≤ C * (s.card : ℝ) ^ r) :
    Tendsto a atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  simp only [dist_zero_right]
  have hlim : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(1 - r))) atTop (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (sub_pos.mpr hr)).comp tendsto_natCast_atTop_atTop)
  have he : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (-(1 - r)) < ε := hlim.eventually_lt_const (by simpa using hε)
  by_contra hn
  have hi : {n : ℕ | ε ≤ ‖a n‖}.Infinite := by
    intro hf
    obtain ⟨b, hb⟩ := hf.bddAbove
    apply hn
    exact eventually_atTop.mpr ⟨b + 1, fun n hn' => lt_of_not_ge (fun hh => by
      have hnb : n ≤ b := hb (show n ∈ {k : ℕ | ε ≤ ‖a k‖} from hh)
      omega)⟩
  obtain ⟨m, hm⟩ := eventually_atTop.mp he
  obtain ⟨s, hs, hc⟩ := hi.exists_subset_card_eq (m + 1)
  have h1 : (s.card : ℝ) * ε ≤ ∑ i ∈ s, ‖a i‖ := by
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s := s) (fun i hi => (show ε ≤ ‖a i‖ from hs hi)))
  have hp : 0 < (s.card : ℝ) := by rw [hc]; positivity
  have hv : C * ((m + 1 : ℕ) : ℝ) ^ (-(1 - r)) < ε := hm (m + 1) (Nat.le_succ m)
  rw [← hc, show -(1 - r) = r + (-1) by ring, Real.rpow_add hp, Real.rpow_neg_one, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ hp] at hv
  linarith [h s]

noncomputable def tilt (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

@[simp] lemma norm_tilt (x : ℝ) : ‖tilt x‖ = 1 := by unfold tilt; split <;> simp

lemma tilt_mul (x : ℝ) : tilt x * x = ‖x‖ := by
  by_cases hx : 0 ≤ x
  · simp [tilt, hx, Real.norm_eq_abs, abs_of_nonneg hx]
  · simp [tilt, hx, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hx)]

lemma eval_null {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : ℕ → F)
    (r : ℝ) (hr : r < 1)
    (hv : ∀ (s : Finset ℕ) (a : ℕ → ℝ), (∀ i ∈ s, ‖a i‖ = 1) →
      ‖∑ i ∈ s, a i • v i‖ ≤ (s.card : ℝ) ^ r)
    (L : StrongDual ℝ F) : Tendsto (fun n => L (v n)) atTop (𝓝 0) := by
  apply tendsto_of_growth ‖L‖ r hr
  intro s
  let a (i : ℕ) := tilt (L (v i))
  let z := ∑ i ∈ s, a i • v i
  calc
    (∑ i ∈ s, ‖L (v i)‖) = L z := by simp [z, a, tilt_mul]
    _ ≤ ‖L z‖ := le_abs_self _
    _ ≤ ‖L‖ * ‖z‖ := L.le_opNorm z
    _ ≤ _ := mul_le_mul_of_nonneg_left (hv s a (fun i _ => norm_tilt (L (v i)))) (norm_nonneg L)

def sg (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma norm_sg (b : Bool) : ‖sg b‖ = 1 := by cases b <;> simp [sg]

@[simp] lemma sg_not (b : Bool) : sg (!b) = - sg b := by cases b <;> simp [sg]

@[simp] lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> norm_num [sg]

def flip {ι : Type*} [DecidableEq ι] (i : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun σ j := if j = i then !σ j else σ j
  invFun σ j := if j = i then !σ j else σ j
  left_inv σ := by funext j; by_cases h : j = i <;> simp [h]
  right_inv σ := by funext j; by_cases h : j = i <;> simp [h]

lemma sum_sign {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ∑ σ : ι → Bool, sg (σ i) * sg (σ j) = if i = j then (Fintype.card (ι → Bool) : ℝ) else 0 := by
  by_cases h : i = j
  · subst j; simp
  · rw [if_neg h]
    have he := Equiv.sum_comp (flip i) (fun σ => sg (σ i) * sg (σ j))
    have hv (σ : ι → Bool) : sg (flip i σ i) * sg (flip i σ j) = -(sg (σ i) * sg (σ j)) := by
      simp [flip, Ne.symm h]
    simp only [hv, Finset.sum_neg_distrib] at he
    linarith

lemma diag_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ι → ℝ) (C : ℝ)
    (h : ∀ σ : ι → Bool, ∑ i, ∑ j, (sg (σ i) * sg (σ j)) * a i j ≤ C) : ∑ i, a i i ≤ C := by
  have he (i : ι) : (∑ σ : ι → Bool, ∑ j : ι, (sg (σ i) * sg (σ j)) * a i j) =
      (Fintype.card (ι → Bool) : ℝ) * a i i := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_sign, ite_mul, zero_mul]
    simp [Finset.sum_ite_eq]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (ι → Bool))) (fun σ _ => h σ)
  rw [Finset.sum_comm] at hs
  simp only [he, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have : Nonempty (ι → Bool) := ⟨fun _ => false⟩
  exact le_of_mul_le_mul_left hs (by exact_mod_cast Fintype.card_pos)

noncomputable abbrev E := Seq 2 × Seq q
noncomputable abbrev D := StrongDual ℝ E

noncomputable def e (n : ℕ) : E := (basis 2 n, 0)
noncomputable def w (n : ℕ) : E := (0, basis q n)

noncomputable def coords (p r : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    [ENNReal.HolderConjugate p r] (P : E →L[ℝ] Seq r) : Seq p →ₗ[ℝ] D :=
  (ContinuousLinearMap.lcomp ℝ P).comp (pairing p r).toLinearMap

lemma coords_bound (p r : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    [ENNReal.HolderConjugate p r] (P : E →L[ℝ] Seq r) (hP : ‖P‖ ≤ 1) (z : Seq p) :
    ‖coords p r P z‖ ≤ ‖z‖ := by
  change ‖(pairing p r z).comp P‖ ≤ ‖z‖
  calc
    _ ≤ ‖pairing p r z‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ _ := by simpa using mul_le_mul (pairing_bound p r z) hP (norm_nonneg P) (norm_nonneg z)

noncomputable def leftC : Seq 2 →ₗ[ℝ] D := coords 2 2 (ContinuousLinearMap.fst ℝ _ _)
noncomputable def rightC : Seq 4 →ₗ[ℝ] D := coords 4 q (ContinuousLinearMap.snd ℝ _ _)
noncomputable def f (n : ℕ) : D := leftC (basis 2 n)
noncomputable def φ (n : ℕ) : D := rightC (basis 4 n)

lemma left_bound (z : Seq 2) : ‖leftC z‖ ≤ ‖z‖ := by
  apply coords_bound
  exact ContinuousLinearMap.norm_fst_le ℝ _ _

lemma right_bound (z : Seq 4) : ‖rightC z‖ ≤ ‖z‖ := by
  apply coords_bound
  exact ContinuousLinearMap.norm_snd_le ℝ _ _

@[simp] lemma f_e (n : ℕ) : f n (e n) = 1 := by
  change pairing 2 2 (basis 2 n) (basis 2 n) = 1
  simp [pairing_basis]

@[simp] lemma phi_w (n : ℕ) : φ n (w n) = 1 := by
  change pairing 4 q (basis 4 n) (basis q n) = 1
  simp [pairing_basis]

lemma sum_e (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ i ∈ s, ‖a i‖ = 1) :
    ‖∑ i ∈ s, a i • e i‖ = (s.card : ℝ) ^ (1 / 2 : ℝ) := by
  let I := LinearMap.inl ℝ (Seq 2) (Seq q)
  change ‖∑ i ∈ s, a i • I (basis 2 i)‖ = _
  simp_rw [← map_smul]
  rw [← map_sum]
  have hI (z : Seq 2) : ‖I z‖ = ‖z‖ := by change ‖(z, (0 : Seq q))‖ = _; simp
  rw [hI]
  simpa using norm_eq 2 (by norm_num) s a ha

lemma sum_w (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ i ∈ s, ‖a i‖ = 1) :
    ‖∑ i ∈ s, a i • w i‖ = (s.card : ℝ) ^ (3 / 4 : ℝ) := by
  let I := LinearMap.inr ℝ (Seq 2) (Seq q)
  change ‖∑ i ∈ s, a i • I (basis q i)‖ = _
  simp_rw [← map_smul]
  rw [← map_sum]
  have hI (z : Seq q) : ‖I z‖ = ‖z‖ := by change ‖((0 : Seq 2), z)‖ = _; simp
  rw [hI]
  have hh := norm_eq q (by rw [qreal]; norm_num) s a ha
  simpa [qreal] using hh

lemma sum_c (p : ENNReal) (hp : 0 < p.toReal) (P : Seq p →ₗ[ℝ] D)
    (hP : ∀ z, ‖P z‖ ≤ ‖z‖) (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ i ∈ s, ‖a i‖ = 1) :
    ‖∑ i ∈ s, a i • P (basis p i)‖ ≤ (s.card : ℝ) ^ (1 / p.toReal) := by
  have hh := hP (∑ i ∈ s, a i • basis p i)
  simpa only [norm_eq p hp s a ha, map_sum, map_smul] using hh

lemma sum_phi (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ i ∈ s, ‖a i‖ = 1) :
    ‖∑ i ∈ s, a i • φ i‖ ≤ (s.card : ℝ) ^ (1 / 4 : ℝ) := by
  simpa [φ] using sum_c 4 (by norm_num) rightC right_bound s a ha

lemma norm_w (n : ℕ) : ‖w n‖ = 1 := by simpa using sum_w {n} (fun _ => 1) (by simp)

lemma norm_f (n : ℕ) : ‖f n‖ ≤ 1 := by
  simpa [f] using sum_c 2 (by norm_num) leftC left_bound {n} (fun _ => 1) (by simp)

lemma weak_w (L : D) : Tendsto (fun n => L (w n)) atTop (𝓝 0) :=
  eval_null w (3 / 4) (by norm_num) (fun s a ha => (sum_w s a ha).le) L

lemma weak_f (G : StrongDual ℝ D) : Tendsto (fun n => G (f n)) atTop (𝓝 0) := by
  refine eval_null f (1 / 2) (by norm_num) (fun s a ha => ?_) G
  simpa [f] using sum_c 2 (by norm_num) leftC left_bound s a ha

noncomputable def x (n : ℕ) : DualOperators ℝ E :=
  (ContinuousLinearMap.apply ℝ ℝ (w n)).smulRight (f n)

lemma x_apply (n : ℕ) (ψ : D) : x n ψ = ψ (w n) • f n := rfl

lemma x_sot_bound (n : ℕ) (ψ : D) : ‖x n ψ‖ ≤ ‖ψ (w n)‖ := by
  rw [x_apply, norm_smul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm_f n) (norm_nonneg (ψ (w n)))

lemma x_bound (n : ℕ) : ‖x n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun ψ => ?_)
  calc
    _ ≤ ‖ψ (w n)‖ := x_sot_bound n ψ
    _ ≤ _ := by simpa [norm_w] using ψ.le_opNorm (w n)

lemma x_star_bound (G : StrongDual ℝ D) (n : ℕ) : ‖G.comp (x n)‖ ≤ ‖G (f n)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun ψ => ?_)
  have hw : ‖ψ (w n)‖ ≤ ‖ψ‖ := by simpa [norm_w] using ψ.le_opNorm (w n)
  rw [ContinuousLinearMap.comp_apply, x_apply, map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)

lemma dominated {F : Type*} [NormedAddCommGroup F] (a : ℕ → ℝ) (b : ℕ → F)
    (ha : Tendsto a atTop (𝓝 0)) (h : ∀ n, ‖b n‖ ≤ ‖a n‖) : Tendsto b atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at ha ⊢
  intro ε hε
  filter_upwards [ha ε hε] with n hn
  simpa only [dist_zero_right] using (h n).trans_lt (by simpa only [dist_zero_right] using hn)

noncomputable def elem {k F : Type*} [RCLike k] [NormedAddCommGroup F] [NormedSpace k F]
    (v : F) (ψ : StrongDual k F) : ↥(projectiveTensor k F) := by
  let ev : StrongDual k (DualOperators k F) :=
    (ContinuousLinearMap.apply k k v).comp (ContinuousLinearMap.apply k (StrongDual k F) ψ)
  let S : Submodule k (StrongDual k (DualOperators k F)) :=
    Submodule.span k (Set.range fun p : F × StrongDual k F =>
      (ContinuousLinearMap.apply k k p.1).comp (ContinuousLinearMap.apply k (StrongDual k F) p.2))
  refine ⟨ev, ?_⟩
  have h : ev ∈ S := Submodule.subset_span ⟨(v, ψ), rfl⟩
  exact @subset_closure _ ContinuousLinearMap.topologicalSpace _ _ h

@[simp] lemma elem_at {k F : Type*} [RCLike k] [NormedAddCommGroup F] [NormedSpace k F]
    (v : F) (ψ : StrongDual k F) (T : DualOperators k F) : (elem v ψ).val T = T ψ v := rfl

lemma transfer_sum {F : Type*} [AddCommMonoid F] [SMul ℝ F]
    (s : Finset ℕ) (v : ℕ → F) (c : s → ℝ) (b : ℕ → ℝ) (hb : ∀ i : s, b i = c i) :
    (∑ i ∈ s, b i • v i) = ∑ i : s, c i • v i := by
  rw [← Finset.sum_attach]
  simp only [hb, Finset.attach_eq_univ]

lemma weak_u (T : DualOperators ℝ E) : Tendsto (fun n => T (φ n) (e n)) atTop (𝓝 0) := by
  apply tendsto_of_growth ‖T‖ (3 / 4) (by norm_num)
  intro s
  classical
  let d (i : ℕ) := tilt (T (φ i) (e i))
  have hd (i : ℕ) : d i * T (φ i) (e i) = ‖T (φ i) (e i)‖ := tilt_mul _
  rw [← Finset.sum_attach]
  simp only [Finset.attach_eq_univ, ← hd]
  apply diag_bound (fun (i j : s) => d i * T (φ j) (e i))
  intro σ
  let b (i : ℕ) : ℝ := if hi : i ∈ s then sg (σ ⟨i, hi⟩) else 1
  have hb (i : s) : b i = sg (σ i) := dif_pos i.2
  have hbn (i : ℕ) (hi : i ∈ s) : ‖b i‖ = 1 := by rw [hb ⟨i, hi⟩]; exact norm_sg _
  have hbd (i : ℕ) (hi : i ∈ s) : ‖d i * b i‖ = 1 := by
    rw [norm_mul, hbn i hi, norm_tilt (T (φ i) (e i)), mul_one]
  let V := ∑ j : s, sg (σ j) • φ j
  let W := ∑ i : s, (d i * sg (σ i)) • e i
  have hV : ‖V‖ ≤ (s.card : ℝ) ^ (1 / 4 : ℝ) := by
    dsimp only [V]
    rw [← transfer_sum s φ _ b hb]
    exact sum_phi s b hbn
  have hW : ‖W‖ = (s.card : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp only [W]
    rw [← transfer_sum s e (fun i => d i * sg (σ i)) (fun i => d i * b i) (by intro i; rw [hb])]
    exact sum_e s _ hbd
  have he : (∑ i : s, ∑ j : s, (sg (σ i) * sg (σ j)) * (d i * T (φ j) (e i))) = T V W := by
    simp only [V, W, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he]
  calc
    T V W ≤ ‖T V W‖ := le_abs_self _
    _ ≤ ‖T V‖ * ‖W‖ := (T V).le_opNorm W
    _ ≤ (‖T‖ * ‖V‖) * ‖W‖ := mul_le_mul_of_nonneg_right (T.le_opNorm V) (norm_nonneg W)
    _ ≤ (‖T‖ * (s.card : ℝ) ^ (1 / 4 : ℝ)) * (s.card : ℝ) ^ (1 / 2 : ℝ) := by
      rw [hW]
      gcongr
    _ = ‖T‖ * (s.card : ℝ) ^ (3 / 4 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add' (by positivity : 0 ≤ (s.card : ℝ)) (by norm_num : (1 / 4 : ℝ) + 1 / 2 ≠ 0)]
      congr 2
      norm_num

universe u v

structure K : Type u where
  down : ℝ

def equivK : K.{u} ≃ ℝ := ⟨K.down, K.mk, fun _ => rfl, fun _ => rfl⟩
noncomputable instance kField : Field K.{u} := equivK.field
noncomputable abbrev downR : K.{u} ≃+* ℝ :=
  { equivK with map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }

noncomputable instance liftDense : DenselyNormedField K.{u} where
  toNormedField := NormedField.induced _ ℝ downR downR.injective
  lt_norm_lt a b ha hab := by
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm_lt ℝ ha hab
    exact ⟨⟨c⟩, hc⟩

noncomputable instance liftNA : NormedAlgebra ℝ K.{u} where
  toAlgebra := downR.symm.toRingHom.toAlgebra
  norm_smul_le a b := by
    change ‖a * b.down‖ ≤ ‖a‖ * ‖b.down‖
    rw [norm_mul]

noncomputable instance liftRCL : RCLike K.{u} where
  toDenselyNormedField := liftDense
  toStarRing := starRingOfComm
  toNormedAlgebra := liftNA
  toCompleteSpace := (show K.{u} ≃ᵢ ℝ from ⟨equivK, fun _ _ => rfl⟩).completeSpace
  re := downR.toAddMonoidHom
  im := 0
  I := 0
  I_re_ax := rfl
  I_mul_I_ax := Or.inl rfl
  re_add_im_ax z := by
    apply equivK.injective
    change z.down + 0 * 0 = z.down
    simp
  ofReal_re_ax _ := rfl
  ofReal_im_ax _ := rfl
  mul_re_ax z w := by change z.down * w.down = z.down * w.down - 0 * 0; simp
  mul_im_ax z w := by change (0 : ℝ) = z.down * 0 + 0 * w.down; simp
  conj_re_ax _ := rfl
  conj_im_ax _ := neg_zero.symm
  conj_I_ax := by change (0 : K) = -0; rw [neg_zero]
  norm_sq_eq_def_ax z := by
    change |z.down| ^ 2 = z.down * z.down + 0 * 0
    rw [sq_abs, sq, mul_zero, add_zero]
  mul_im_I_ax _ := mul_zero _
  toPartialOrder := PartialOrder.lift K.down equivK.injective
  le_iff_re_im := (and_iff_left rfl).symm
  toDecidableEq := Classical.decEq _

noncomputable instance liftSpace (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace K.{u} (ULift.{v} F) where
  toModule := Module.compHom _ downR.toRingHom
  norm_smul_le a b := by change ‖a.down • b.down‖ ≤ ‖a.down‖ * ‖b.down‖; rw [norm_smul]

instance : RingHomIsometric downR.{u}.toRingHom where norm_map := rfl
instance : RingHomIsometric downR.{u}.symm.toRingHom where norm_map := rfl
instance : RingHomInvPair downR.{u}.toRingHom downR.{u}.symm.toRingHom := RingHomInvPair.of_ringEquiv downR
instance : RingHomInvPair downR.{u}.symm.toRingHom downR.{u}.toRingHom := RingHomInvPair.of_ringEquiv downR.symm

noncomputable def vecLift (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    F ≃ₛₗᵢ[downR.{u}.symm.toRingHom] ULift.{v} F where
  toFun := ULift.up
  invFun := ULift.down
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

noncomputable def scalarLift : ℝ ≃ₛₗᵢ[downR.{u}.symm.toRingHom] K.{u} where
  toFun := K.mk
  invFun := K.down
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

section
variable {F H : Type*} {F' H' : Type*}
  [NormedAddCommGroup F] [NormedAddCommGroup H] [NormedAddCommGroup F'] [NormedAddCommGroup H']
  [NormedSpace ℝ F] [NormedSpace ℝ H] [NormedSpace K.{u} F'] [NormedSpace K.{u} H']

noncomputable def cong (i : F ≃ₛₗᵢ[downR.{u}.symm.toRingHom] F')
    (j : H ≃ₛₗᵢ[downR.{u}.symm.toRingHom] H') :
    (F →L[ℝ] H) ≃ₛₗᵢ[downR.{u}.symm.toRingHom] (F' →L[K.{u}] H') where
  toLinearEquiv := (i.toContinuousLinearEquiv.arrowCongrSL j.toContinuousLinearEquiv).toLinearEquiv
  norm_map' L := by
    let M : F' →L[K.{u}] H' := (i.toContinuousLinearEquiv.arrowCongrSL j.toContinuousLinearEquiv) L
    change ‖M‖ = ‖L‖
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
      intro z
      change ‖j (L (i.symm z))‖ ≤ ‖L‖ * ‖z‖
      simpa only [j.norm_map, i.symm.norm_map] using L.le_opNorm (i.symm z)
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M)
      intro z
      have hh := M.le_opNorm (i z)
      change ‖j (L (i.symm (i z)))‖ ≤ ‖M‖ * ‖i z‖ at hh
      simpa only [i.symm_apply_apply, j.norm_map, i.norm_map] using hh

lemma cong_at (i : F ≃ₛₗᵢ[downR.{u}.symm.toRingHom] F')
    (j : H ≃ₛₗᵢ[downR.{u}.symm.toRingHom] H') (L : F →L[ℝ] H) (z : F') :
    cong i j L z = j (L (i.symm z)) := rfl
end

lemma lift_tendsto {F H : Type*} [NormedAddCommGroup F] [NormedAddCommGroup H]
    [NormedSpace ℝ F] [NormedSpace K.{u} H]
    (i : F ≃ₛₗᵢ[downR.{u}.symm.toRingHom] H) {a : ℕ → F} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => i (a n)) atTop (𝓝 0) := by
  have h := (i.continuous.tendsto (0 : F)).comp ha
  rw [map_zero] at h
  exact h

set_option maxHeartbeats 800000 in
lemma noLifted (hh : ∀ (U : ℕ → ↥(projectiveTensor K.{u} (ULift.{v} E)))
      (X : ℕ → DualOperators K.{u} (ULift.{v} E)),
    (∀ T, Tendsto (fun n => (U n).val T) atTop (𝓝 0)) →
    (∃ C : ℝ, ∀ n, ‖X n‖ ≤ C) →
    (∀ ψ, Tendsto (fun n => X n ψ) atTop (𝓝 0)) →
    (∀ G : StrongDual K.{u} (StrongDual K.{u} (ULift.{v} E)),
      Tendsto (fun n => G.comp (X n)) atTop (𝓝 0)) →
    Tendsto (fun n => (U n).val (X n)) atTop (𝓝 0)) : False := by
  let A : E ≃ₛₗᵢ[downR.{u}.symm.toRingHom] ULift.{v} E := vecLift E
  let R := scalarLift.{u}
  let B := cong A R
  let J := cong B B
  let L := cong B R
  let U (n : ℕ) := elem (A (e n)) (B (φ n))
  let X (n : ℕ) := J (x n)
  have mid (T : DualOperators K.{u} (ULift.{v} E)) (ψ : D) :
      T (B ψ) = B (J.symm T ψ) := by
    have hT : J (J.symm T) (B ψ) = B (J.symm T ψ) := by
      change cong B B (J.symm T) (B ψ) = _
      rw [cong_at, B.symm_apply_apply]
    rwa [J.apply_symm_apply] at hT
  have eval (T : DualOperators K.{u} (ULift.{v} E)) (n : ℕ) :
      (U n).val T = R (J.symm T (φ n) (e n)) := by
    change (elem (A (e n)) (B (φ n))).val T = _
    rw [elem_at, mid]
    change cong A R (J.symm T (φ n)) (A (e n)) = _
    rw [cong_at, A.symm_apply_apply]
  have hw (T : DualOperators K.{u} (ULift.{v} E)) :
      Tendsto (fun n => (U n).val T) atTop (𝓝 0) := by
    simpa only [eval] using lift_tendsto R (weak_u (J.symm T))
  have hs (ψ : StrongDual K.{u} (ULift.{v} E)) :
      Tendsto (fun n => X n ψ) atTop (𝓝 0) := by
    have h0 := dominated _ _ (weak_w (B.symm ψ)) (fun n => x_sot_bound n (B.symm ψ))
    change Tendsto (fun n => cong B B (x n) ψ) atTop (𝓝 0)
    simpa only [cong_at] using lift_tendsto B h0
  have ha (G : StrongDual K.{u} (StrongDual K.{u} (ULift.{v} E))) :
      Tendsto (fun n => G.comp (X n)) atTop (𝓝 0) := by
    have h0 := dominated _ (fun n => (L.symm G).comp (x n)) (weak_f (L.symm G)) (x_star_bound (L.symm G))
    have he (n : ℕ) : G.comp (X n) = L ((L.symm G).comp (x n)) := by
      ext ψ
      change G (cong B B (x n) ψ) = cong B R ((L.symm G).comp (x n)) ψ
      rw [cong_at, cong_at, ContinuousLinearMap.comp_apply]
      have hG : L (L.symm G) (B (x n (B.symm ψ))) = R (L.symm G (x n (B.symm ψ))) := by
        change cong B R (L.symm G) (B (x n (B.symm ψ))) = _
        rw [cong_at, B.symm_apply_apply]
      rwa [L.apply_symm_apply] at hG
    simpa only [he] using lift_tendsto L h0
  have hz := hh U X hw ⟨1, fun n => (J.norm_map (x n)).le.trans (x_bound n)⟩ hs ha
  have hone (n : ℕ) : (U n).val (X n) = 1 := by
    rw [eval]
    change R (J.symm (J (x n)) (φ n) (e n)) = 1
    rw [J.symm_apply_apply, x_apply, phi_w, one_smul, f_e]
    rfl
  simp only [hone] at hz
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hz)

end OMA.Aux439122

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439122.main) := by
  intro h
  exact OMA.Aux439122.noLifted (h _ _)
