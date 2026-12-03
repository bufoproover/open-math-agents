import OMAStatements.S_mo_271214

open Set Metric

namespace OMA

universe u
variable {X : Type u} [MetricSpace X]

abbrev DoublingBound (X : Type*) [MetricSpace X] (K : ℕ) : Prop :=
  ∀ (x : X) (r : ℝ), 0 < r → ∃ C : Finset X, C.card ≤ K ∧
    ball x r ⊆ ⋃ y ∈ C, ball y (r / 2)

lemma dy_pos (n : ℕ) : 0 < (2 : ℝ)⁻¹ ^ n := by positivity

lemma refine_centers {K : ℕ} (h : DoublingBound X K) (C : Finset X)
    {r : ℝ} (hr : 0 < r) :
    ∃ D : Finset X, D.card ≤ C.card * K ∧
      (⋃ x ∈ C, ball x r) ⊆ ⋃ y ∈ D, ball y (r / 2) := by
  classical
  choose f hcard hcov using fun x : X => h x r hr
  refine ⟨C.biUnion f, Finset.card_biUnion_le_card_mul C f K (fun x _ => hcard x), ?_⟩
  intro z hz
  simp only [mem_iUnion] at hz ⊢
  obtain ⟨x, hx, hzx⟩ := hz
  have hzf := hcov x hzx
  simp only [mem_iUnion] at hzf
  obtain ⟨y, hy, hzy⟩ := hzf
  exact ⟨y, Finset.mem_biUnion.mpr ⟨x, hx, hy⟩, hzy⟩

lemma prefix_centers {K : ℕ} (hK : 2 ≤ K) (h : DoublingBound X K)
    (f : ℕ → X) (m n : ℕ) :
    ∃ C : Finset X, C.card + 1 ≤ 2 * K ^ n ∧
      (⋃ i ≤ n, ball (f i) ((2 : ℝ)⁻¹ ^ (m + i))) ⊆
        ⋃ y ∈ C, ball y ((2 : ℝ)⁻¹ ^ (m + n)) := by
  classical
  induction n with
  | zero =>
    refine ⟨{f 0}, by simp, ?_⟩
    simp
  | succ n ih =>
    obtain ⟨C, hC, hcov⟩ := ih
    obtain ⟨D, hD, href⟩ := refine_centers h C (dy_pos (m + n))
    have hstep : (2 : ℝ)⁻¹ ^ (m + n) / 2 = (2 : ℝ)⁻¹ ^ (m + (n + 1)) := by
      simp only [Nat.add_succ, pow_succ, div_eq_mul_inv]
    rw [hstep] at href
    refine ⟨insert (f (n + 1)) D, ?_, ?_⟩
    · have hins := Finset.card_insert_le (f (n + 1)) D
      calc
        (insert (f (n + 1)) D).card + 1 ≤ C.card * K + 2 := by omega
        _ ≤ (C.card + 1) * K := by simpa [Nat.add_mul] using (Nat.add_le_add_left hK (C.card * K))
        _ ≤ (2 * K ^ n) * K := Nat.mul_le_mul_right K hC
        _ = 2 * K ^ (n + 1) := by rw [pow_succ, mul_assoc]
    · intro z hz
      simp only [mem_iUnion] at hz ⊢
      obtain ⟨i, hi, hzi⟩ := hz
      by_cases hin : i ≤ n
      · have hzD := href (hcov (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hin, hzi⟩⟩))
        simp only [mem_iUnion] at hzD
        obtain ⟨y, hy, hzy⟩ := hzD
        exact ⟨y, Finset.mem_insert_of_mem hy, hzy⟩
      · have : i = n + 1 := by omega
        subst i
        exact ⟨f (n + 1), Finset.mem_insert_self _ _, hzi⟩

lemma dy_rpow {K : ℕ} (hK : 0 < (K : ℝ)) (n : ℕ) :
    Real.rpow ((2 : ℝ)⁻¹ ^ n) (-(Real.logb 2 (K : ℝ))) = (K : ℝ) ^ n := by
  change ((2 : ℝ)⁻¹ ^ n) ^ (-(Real.logb 2 (K : ℝ))) = (K : ℝ) ^ n
  rw [← Real.rpow_pow_comm (by positivity : 0 ≤ (2 : ℝ)⁻¹),
    Real.rpow_neg_eq_inv_rpow, inv_inv, Real.rpow_logb (by norm_num) (by norm_num) hK]

lemma dy_lt_of_large {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (hn : 1 / δ < (2 : ℝ) ^ n) :
    (2 : ℝ)⁻¹ ^ n < δ := by
  rw [inv_pow, ← one_div]
  apply (div_lt_iff₀ (by positivity)).2
  have h := (div_lt_iff₀ hδ).1 hn
  simpa [mul_comm] using h

lemma not_countable_of_growth {K : ℕ} (hK : 2 ≤ K) (h : DoublingBound X K)
    (hcomp : IsCompact (univ : Set X)) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hgrowth : ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ C : Finset X, (univ : Set X) ⊆ (⋃ y ∈ C, ball y ε) →
        c * Real.rpow ε (-(Real.logb 2 (K : ℝ))) ≤ (C.card : ℝ)) : ¬Countable X := by
  classical
  intro hcount
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : 0 < (K : ℝ) := by linarith
  let : Nonempty X := by
    by_contra hn
    have hδ2 : 0 < δ / 2 := by linarith
    have he : (univ : Set X) ⊆ ⋃ y ∈ (∅ : Finset X), ball y (δ / 2) :=
      fun x _ => (hn ⟨x⟩).elim
    have hb := hgrowth (δ / 2) hδ2 (by linarith) ∅ he
    rw [Finset.card_empty, Nat.cast_zero] at hb
    exact (not_lt_of_ge hb) (mul_pos hc (Real.rpow_pos_of_pos hδ2 _))
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max (1 / δ) (2 / c)) (by norm_num : (1 : ℝ) < 2)
  have hmδ : 1 / δ < (2 : ℝ) ^ m := (le_max_left _ _).trans_lt hm
  have hmK : 2 < c * (K : ℝ) ^ m := by
    have hp := (le_max_right (1 / δ) (2 / c)).trans_lt hm
    have hpow : (2 : ℝ) ^ m ≤ (K : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) hKR m
    simpa [mul_comm] using (div_lt_iff₀ hc).1 (hp.trans_le hpow)
  obtain ⟨f, hf⟩ := exists_surjective_nat X
  obtain ⟨S, hS⟩ := hcomp.elim_finite_subcover (fun i => ball (f i) ((2 : ℝ)⁻¹ ^ (m + i)))
    (fun _ => isOpen_ball) (by
      intro x _
      obtain ⟨i, rfl⟩ := hf x
      exact mem_iUnion.2 ⟨i, mem_ball_self (dy_pos _)⟩)
  let n := S.sup id
  have hSn : (univ : Set X) ⊆ ⋃ i ≤ n, ball (f i) ((2 : ℝ)⁻¹ ^ (m + i)) := by
    intro x hx
    have hx' := hS hx
    simp only [mem_iUnion] at hx' ⊢
    obtain ⟨i, hi, hxi⟩ := hx'
    exact ⟨i, Finset.le_sup (f := id) hi, hxi⟩
  obtain ⟨C, hC, hcov⟩ := prefix_centers hK h f m n
  have hε : (2 : ℝ)⁻¹ ^ (m + n) < δ := by
    apply dy_lt_of_large hδ
    exact hmδ.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right m n))
  have hl := hgrowth _ (dy_pos _) hε C (hSn.trans hcov)
  rw [dy_rpow hKpos, pow_add, ← mul_assoc] at hl
  have huN : C.card ≤ 2 * K ^ n := by omega
  have hu : (C.card : ℝ) ≤ 2 * (K : ℝ) ^ n := by exact_mod_cast huN
  exact (not_lt_of_ge (hl.trans hu)) (mul_lt_mul_of_pos_right hmK (pow_pos hKpos n))

lemma continuum_of_not_countable (hcomp : IsCompact (univ : Set X)) (hu : ¬Countable X) :
    Cardinal.mk X = Cardinal.continuum := by
  let : CompactSpace X := ⟨hcomp⟩
  obtain ⟨B, hB⟩ := TopologicalSpace.exists_seq_basis X
  let g (x : X) : Set ℕ := {n | x ∈ B n}
  have hg : Function.Injective g := by
    intro x y he
    by_contra hxy
    have hx : x ∈ ({y} : Set X)ᶜ := by simpa using hxy
    obtain ⟨_, ⟨n, rfl⟩, hxn, hsub⟩ := hB.exists_subset_of_mem_open hx isClosed_singleton.isOpen_compl
    have hn : n ∈ g x := hxn
    rw [he] at hn
    exact (hsub hn) (mem_singleton y)
  have hupper : Cardinal.lift.{0, u} (Cardinal.mk X) ≤
      Cardinal.lift.{u, 0} (Cardinal.mk (Set ℕ)) := Cardinal.lift_mk_le'.2 ⟨⟨g, hg⟩⟩
  apply le_antisymm
  · simpa [Cardinal.mk_set_nat] using hupper
  have hunc : ¬(univ : Set X).Countable := fun h => hu (Set.countable_univ_iff.1 h)
  obtain ⟨f, _, _, hf⟩ := isClosed_univ.exists_nat_bool_injection_of_not_countable hunc
  have hbool : Cardinal.mk (ℕ → Bool) = Cardinal.continuum.{0} := by simp
  have hlower : Cardinal.lift.{u, 0} (Cardinal.mk (ℕ → Bool)) ≤
      Cardinal.lift.{0, u} (Cardinal.mk X) := Cardinal.lift_mk_le'.2 ⟨⟨f, hf⟩⟩
  simpa [hbool] using hlower

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_271214.main := by
  intro X m hcomp K hK hleast hgrowth
  obtain ⟨c, δ, hc, hδ, hg⟩ := hgrowth
  exact OMA.continuum_of_not_countable hcomp
    (OMA.not_countable_of_growth hK hleast.1 hcomp hc hδ hg)
