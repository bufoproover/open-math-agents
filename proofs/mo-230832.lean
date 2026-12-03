import OMAStatements.S_mo_230832

open OMA.S_mo_230832 Set Filter
open scoped Topology BigOperators Pointwise
universe u v w
namespace OMA.VStarAux

variable {K : Type} [RCLike K] {X : Type v} {Y : Type w} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace K X] [NormedSpace K Y]

abbrev L {I : Type u} (V : I → Type v) [∀ i, NormedAddCommGroup (V i)] := lp V 1

lemma sumNorm {I : Type u} {V : I → Type v} [∀ i, NormedAddCommGroup (V i)] (x : L V) :
    HasSum (fun i => ‖x i‖) ‖x‖ := by
  simpa using lp.hasSum_norm (p := 1) (by simp) x

lemma mass_le {I : Type u} {V : I → Type v} [∀ i, NormedAddCommGroup (V i)] (x : L V) (s : Finset I) :
    ∑ i ∈ s, ‖x i‖ ≤ ‖x‖ := by
  rw [← (sumNorm x).tsum_eq]
  exact (sumNorm x).summable.sum_le_tsum _ fun _ _ => norm_nonneg _

noncomputable def ev {I : Type u} {V : I → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, NormedSpace K (V i)] (i : I) : L V →L[K] V i :=
  ({ toFun := fun x => x i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : L V →ₗ[K] V i).mkContinuous 1
    (fun x => by change ‖x i‖ ≤ 1 * ‖x‖; simpa using lp.norm_apply_le_norm (by norm_num : (1 : ENNReal) ≠ 0) x i)

@[simp] lemma ev_apply {I : Type u} {V : I → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, NormedSpace K (V i)] (i : I) (x : L V) : ev (K := K) i x = x i := rfl

noncomputable def phase (x : K) : K := (RCLike.exists_norm_eq_mul_self x).choose
lemma phase_le (x : K) : ‖phase x‖ ≤ 1 := le_of_eq (RCLike.exists_norm_eq_mul_self x).choose_spec.1
lemma phase_mul (x : K) : phase x * x = (‖x‖ : K) := (RCLike.exists_norm_eq_mul_self x).choose_spec.2.symm

lemma wuc_of_sum (f : ℕ → StrongDual K X) (C : ℝ)
    (h : ∀ (s : Finset ℕ) (c : ℕ → K), (∀ i, ‖c i‖ ≤ 1) → ‖∑ i ∈ s, c i • f i‖ ≤ C) :
    WeaklyUnconditionallyCauchy (𝕜 := K) f := by
  intro z
  apply summable_of_sum_le (c := ‖z‖ * C) (fun _ => norm_nonneg _)
  intro s
  have h1 := z.le_opNorm (∑ i ∈ s, phase (z (f i)) • f i)
  have h2 := mul_le_mul_of_nonneg_left (h s _ (fun i => phase_le (z (f i)))) (norm_nonneg z)
  apply le_trans _ (h1.trans h2)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, phase_mul, ← RCLike.ofReal_sum, RCLike.norm_ofReal]
  exact le_abs_self _

lemma uniform_wuc [CompleteSpace X]
    (f : ℕ → StrongDual K X) (hw : WeaklyUnconditionallyCauchy (𝕜 := K) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ∀ s : Finset ℕ, (∑ i ∈ s, ‖f i x‖) ≤ C * ‖x‖ := by
  let g : (Finset ℕ × {c : ℕ → K // ∀ i, ‖c i‖ ≤ 1}) → StrongDual K X := fun a =>
    ∑ i ∈ a.1, a.2.val i • f i
  have hb (x : X) : ∃ C : ℝ, ∀ a, ‖g a x‖ ≤ C := by
    have hs := hw (NormedSpace.inclusionInDoubleDual K X x)
    change Summable (fun n => ‖f n x‖) at hs
    refine ⟨∑' n, ‖f n x‖, fun ⟨s, c⟩ => ?_⟩
    simp only [g, sum_apply, smul_apply]
    apply (norm_sum_le _ _).trans
    refine (Finset.sum_le_sum (g := fun i => ‖f i x‖) fun i _ => ?_).trans (hs.sum_le_tsum _ fun i _ => norm_nonneg _)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (c.property i)
  obtain ⟨C, hC⟩ := banach_steinhaus (g := g) hb
  refine ⟨max C 0, le_max_right _ _, fun x s => ?_⟩
  let c : {c : ℕ → K // ∀ i, ‖c i‖ ≤ 1} := ⟨fun i => phase (f i x), fun i => phase_le _⟩
  have hh := (g (s, c)).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right ((hC (s, c)).trans (le_max_left C 0)) (norm_nonneg x))
  simp only [g, sum_apply, smul_apply, c, smul_eq_mul, phase_mul, ← RCLike.ofReal_sum, RCLike.norm_ofReal] at hh
  exact (le_abs_self _).trans hh

lemma extract {A : Type u} {B : Type v} (a₀ : A) (R : A → B → A → Prop) (h : ∀ a, ∃ b a', R a b a') :
    ∃ a : ℕ → A, ∃ b : ℕ → B, a 0 = a₀ ∧ ∀ n, R (a n) (b n) (a (n + 1)) := by
  choose b d hd using h
  let a : ℕ → A := Nat.rec a₀ (fun _ x => d x)
  exact ⟨a, fun n => b (a n), rfl, fun n => hd (a n)⟩

def Good (K : Type) [RCLike K] {Z : Type u} [NormedAddCommGroup Z] [NormedSpace K Z] (A : Set Z) : Prop :=
  ∀ f : ℕ → StrongDual K Z, WeaklyUnconditionallyCauchy (𝕜 := K) f →
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ A, ‖f n x‖ < ε

lemma good_image {A : Set X} (hA : Good K A) (M : X →L[K] Y) : Good K (M '' A) := by
  intro f hf ε hε
  let g := fun n => (f n).comp M
  have hg : WeaklyUnconditionallyCauchy (𝕜 := K) g := fun z => hf (z.comp (banachAdjoint M))
  filter_upwards [hA g hg ε hε] with n hn y hy
  rcases hy with ⟨x, hx, rfl⟩
  exact hn x hx

lemma good_op (M : Y →L[K] X)
    (h : ∀ f : ℕ → StrongDual K X, WeaklyUnconditionallyCauchy (𝕜 := K) f → Summable (fun n => banachAdjoint M (f n))) :
    Good K (M '' Metric.closedBall 0 1) := by
  intro f hf ε hε
  have ht := (h f hf).tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at ht
  filter_upwards [(Metric.tendsto_nhds.mp ht) ε hε] with n hn y hy
  obtain ⟨x, hx, rfl⟩ := hy
  have h1 : ‖x‖ ≤ 1 := by simpa using hx
  have h2 : ‖banachAdjoint M (f n)‖ < ε := by simpa [dist_eq_norm] using hn
  exact (((banachAdjoint M (f n)).le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) h1)).trans_lt h2

lemma uniform_mass {I : Type u} {V : I → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, NormedSpace K (V i)] {A : Set (L V)} (hA : Good K A) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset I, ∀ x ∈ A, ∀ t : Finset I, Disjoint t s → ∑ i ∈ t, ‖x i‖ ≤ ε := by
  classical
  by_contra! h
  obtain ⟨s, w, _, hw⟩ := extract (∅ : Finset I)
    (fun s (w : L V × Finset I) s' => w.1 ∈ A ∧ Disjoint w.2 s ∧ ε < ∑ i ∈ w.2, ‖w.1 i‖ ∧ s' = s ∪ w.2)
    (fun s => by obtain ⟨x, hx, t, hd, ht⟩ := h s; exact ⟨(x,t), s ∪ t, hx, hd, ht, rfl⟩)
  have hs : Monotone s := monotone_nat_of_le_succ (fun n => by rw [(hw n).2.2.2]; exact Finset.subset_union_left)
  have hpair : Pairwise (fun i j => Disjoint (w i).2 (w j).2) := by
    have aux (i j : ℕ) (hij : i < j) : Disjoint (w i).2 (w j).2 := by
      have hi : (w i).2 ⊆ s (i+1) := by rw [(hw i).2.2.2]; exact Finset.subset_union_right
      exact (((hw j).2.1).mono_right (hi.trans (hs (by omega : i+1 ≤ j)))).symm
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact aux i j hij
    · exact (aux j i hij).symm
  have hg (n : ℕ) (i : I) := exists_dual_vector'' K ((w n).1 i)
  choose g hgn hgv using hg
  let f : ℕ → StrongDual K (L V) := fun n => ∑ i ∈ (w n).2, (g n i).comp (ev i)
  have hf : WeaklyUnconditionallyCauchy (𝕜 := K) f := by
    apply wuc_of_sum f 1
    intro J c hc
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp only [sum_apply, smul_apply, one_mul]
    apply (norm_sum_le _ _).trans
    refine (Finset.sum_le_sum (g := fun n => ∑ i ∈ (w n).2, ‖x i‖) fun n _ => ?_).trans ?_
    · rw [norm_smul]
      calc
        ‖c n‖ * ‖f n x‖ ≤ ‖f n x‖ := mul_le_of_le_one_left (norm_nonneg _) (hc n)
        _ ≤ ∑ i ∈ (w n).2, ‖x i‖ := by
          simp only [f, sum_apply, ContinuousLinearMap.comp_apply, ev_apply]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ((g n i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hgn n i)))
    · rw [← Finset.sum_biUnion (fun i _ j _ hij => hpair hij)]
      exact mass_le x _
  obtain ⟨n, hn⟩ := (hA f hf ε hε).exists
  have hn' := hn _ (hw n).1
  have hv : ‖f n (w n).1‖ = ∑ i ∈ (w n).2, ‖(w n).1 i‖ := by
    simp only [f, sum_apply, ContinuousLinearMap.comp_apply, ev_apply, hgv, ← RCLike.ofReal_sum, RCLike.norm_ofReal]
    exact abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rw [hv] at hn'
  exact (not_lt_of_ge (hw n).2.2.1.le) hn'

lemma tb_add {s t : Set X} (hs : TotallyBounded s) (ht : TotallyBounded t) : TotallyBounded (s + t) := by
  rw [Metric.totallyBounded_iff] at hs ht ⊢
  intro e he
  obtain ⟨S, hS, hsc⟩ := hs (e / 2) (by positivity)
  obtain ⟨T, hT, htc⟩ := ht (e / 2) (by positivity)
  refine ⟨(fun p : X × X => p.1 + p.2) '' (S ×ˢ T), (hS.prod hT).image _, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have h₁ := hsc ha
  have h₂ := htc hb
  simp only [mem_iUnion, Metric.mem_ball] at h₁ h₂ ⊢
  obtain ⟨c, hc, hca⟩ := h₁
  obtain ⟨d, hd, hdb⟩ := h₂
  exact ⟨c+d, ⟨(c,d), ⟨hc,hd⟩, rfl⟩, by linarith [dist_add_add_le a b c d]⟩

lemma tb_of_mass {I : Type u} {V : I → Type v} [∀ i, NormedAddCommGroup (V i)]
    {A : Set (L V)} (hmass : ∀ ε > (0:ℝ), ∃ s : Finset I, ∀ x ∈ A, ∀ t : Finset I, Disjoint t s → ∑ i ∈ t, ‖x i‖ ≤ ε)
    (hcoord : ∀ i, TotallyBounded ((fun x : L V => x i) '' A)) : TotallyBounded A := by
  classical
  let P (s : Finset I) (x : L V) : L V := ∑ i ∈ s, lp.single 1 i (x i)
  have hproj (s : Finset I) : TotallyBounded (P s '' A) := by
    induction s using Finset.induction_on with
    | empty =>
      apply (finite_singleton (0 : L V)).totallyBounded.subset
      rintro _ ⟨x, hx, rfl⟩
      simp [P]
    | insert i s hi ih =>
      have hsmall := (hcoord i).image (lp.isometry_single (E := V) (p := 1) i).uniformContinuous
      apply (tb_add hsmall ih).subset
      rintro _ ⟨x, hx, rfl⟩
      rw [show P (insert i s) x = lp.single 1 i (x i) + P s x by simp [P, hi]]
      exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨s, hs⟩ := hmass (ε / 2) (by positivity)
  obtain ⟨N, hN, hcover⟩ := Metric.totallyBounded_iff.mp (hproj s) (ε / 2) (by positivity)
  refine ⟨N, hN, fun x hx => ?_⟩
  have hP : ‖x - P s x‖ ≤ ε / 2 := by
    apply lp.norm_le_of_forall_sum_le (p := 1) (by simp) (by positivity)
    intro t
    have hval (i : I) : (x - P s x) i = if i ∈ s then 0 else x i := by
      simp only [P, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply, lp.single_apply]
      by_cases hi : i ∈ s <;> simp [hi]
    simp only [ENNReal.toReal_one, Real.rpow_one, hval, apply_ite norm, norm_zero]
    have hh := hs x hx (t.filter (· ∉ s)) (Finset.disjoint_left.mpr (fun j hj hj' => (Finset.mem_filter.mp hj).2 hj'))
    simpa only [Finset.sum_filter, ite_not] using hh
  have ht := hcover (mem_image_of_mem (P s) hx)
  simp only [mem_iUnion, Metric.mem_ball] at ht ⊢
  obtain ⟨y, hy, hy'⟩ := ht
  exact ⟨y, hy, by linarith [dist_triangle x (P s x) y, show dist x (P s x) ≤ ε / 2 by simpa [dist_eq_norm] using hP]⟩

lemma upper_tri (x y z : K) (r : ℝ) (h : ‖x-y-z‖ ≤ r) : ‖x‖ ≤ ‖y‖ + ‖z‖ + r := by
  calc
    ‖x‖ = ‖(x-y-z)+(y+z)‖ := by congr 1; ring
    _ ≤ _ := by linarith [norm_add_le (x-y-z) (y+z), norm_add_le y z]

lemma lower_tri (x y z : K) (r : ℝ) (h : ‖x-y-z‖ ≤ r) : ‖z‖ ≤ ‖x‖ + ‖y‖ + r := by
  calc
    ‖z‖ = ‖x - ((x-y-z)+y)‖ := by congr 1; ring
    _ ≤ _ := by linarith [norm_sub_le x ((x-y-z)+y), norm_add_le (x-y-z) y]

lemma tail_of_bound (a : Finset ℕ → X) (δ : ℝ) (hδ : 0 < δ)
    (hdisj : ∀ (S : ℕ → Finset ℕ) (I : Finset ℕ), (I : Set ℕ).Pairwise (fun i j => Disjoint (S i) (S j)) →
      ∀ c : ℕ → K, (∀ i, ‖c i‖ ≤ 1) → ‖∑ i ∈ I, c i • a (S i)‖ ≤ max 1 (δ * I.card))
    (f : StrongDual K X) (hf : ‖f‖ ≤ 1) : ∃ Q : Finset ℕ, ∀ s, Disjoint s Q → ‖f (a s)‖ ≤ 2 * δ := by
  classical
  by_contra! h
  choose S hS hb using h
  let Q : ℕ → Finset ℕ := Nat.rec ∅ (fun _ q => q ∪ S q)
  have hmono : Monotone Q := monotone_nat_of_le_succ (fun n => by change Q n ⊆ Q n ∪ S (Q n); exact Finset.subset_union_left)
  have hpair : Pairwise (fun i j : ℕ => Disjoint (S (Q i)) (S (Q j))) := by
    have hs : ∀ i j, i < j → Disjoint (S (Q i)) (S (Q j)) := by
      intro i j hij
      have hc : S (Q i) ⊆ Q (i+1) := Finset.subset_union_right
      exact ((hS (Q j)).mono_right (hc.trans (hmono (by omega : i+1 ≤ j)))).symm
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hs i j hlt
    · exact (hs j i hgt).symm
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  let I := Finset.range m
  let c := fun i : ℕ => phase (f (a (S (Q i))))
  have ht := hdisj (fun i => S (Q i)) I (fun _ _ _ _ h => hpair h) c (fun i => phase_le _)
  have hnorm := (f.le_opNorm (∑ i ∈ I, c i • a (S (Q i)))).trans (mul_le_of_le_one_left (norm_nonneg _) hf)
  rw [map_sum] at hnorm
  simp only [map_smul, smul_eq_mul, c, phase_mul, ← RCLike.ofReal_sum, RCLike.norm_ofReal] at hnorm
  have hlow : (∑ i ∈ I, 2*δ) ≤ ∑ i ∈ I, ‖f (a (S (Q i)))‖ := Finset.sum_le_sum fun i _ => (hb (Q i)).le
  simp only [I, Finset.card_range, Finset.sum_const, nsmul_eq_mul] at hlow ht
  have hle : 1 ≤ δ * (m : ℝ) := by linarith [(div_lt_iff₀ hδ).1 hm]
  rw [max_eq_right hle] at ht
  linarith [(le_abs_self _).trans hnorm, ht]

lemma gliding (a : Finset ℕ → X) (δ : ℝ) (hδ : 0 < δ)
    (f : ℕ → StrongDual K X)
    (hsmall : ∀ s : Finset ℕ, ∀ᶠ i in atTop, ‖f i (a s)‖ < δ)
    (hadd : ∀ i s t, Disjoint s t → ‖f i (a (s ∪ t)) - f i (a s) - f i (a t)‖ ≤ 3 * δ)
    (hcut : ∀ i, ∃ Q : Finset ℕ, ∀ s, Disjoint s Q → ‖f i (a s)‖ ≤ 2 * δ)
    (hbound : ∃ C : ℝ, ∀ s : Finset ℕ, ∀ I : Finset ℕ, (∑ i ∈ I, ‖f i (a s)‖) ≤ C) :
    ∀ᶠ i in atTop, ∀ s, ‖f i (a s)‖ ≤ 16 * δ := by
  classical
  by_contra! hbad
  change ∃ᶠ i in atTop, ∃ s, 16 * δ < ‖f i (a s)‖ at hbad
  have hex (k : ℕ) : ∃ I P Q : Finset ℕ, I.card = k ∧ P ⊆ Q ∧
      ∀ G, Disjoint G Q → ∀ i ∈ I, δ < ‖f i (a (P ∪ G))‖ := by
    induction k with
    | zero => exact ⟨∅, ∅, ∅, rfl, fun _ hx => hx, by simp⟩
    | succ k ih =>
      obtain ⟨I, P, Q, hI, hPQ, hrob⟩ := ih
      have hall : ∀ᶠ i in atTop, ∀ s ∈ Q.powerset, ‖f i (a s)‖ < δ :=
        (Filter.eventually_all_finset Q.powerset).2 (fun s _ => hsmall s)
      have hnot : ∀ᶠ i in atTop, i ∉ I := by
        rw [← Nat.cofinite_eq_atTop]
        exact I.finite_toSet.compl_mem_cofinite
      obtain ⟨i, ⟨F, hF⟩, hi, hnew⟩ := (hbad.and_eventually (hall.and hnot)).exists
      obtain ⟨R, hR⟩ := hcut i
      let B := F \ Q
      let D := F ∩ Q
      have hBQ : Disjoint B Q := Finset.sdiff_disjoint
      have hDP : D ⊆ Q := Finset.inter_subset_right
      have hFB : D ∪ B = F := by
        ext n
        simp only [D, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have hDB : Disjoint D B := (hBQ.mono_right hDP).symm
      have hPB : Disjoint P B := (hBQ.mono_right hPQ).symm
      have hd : ‖f i (a D)‖ < δ := hi _ (Finset.mem_powerset.2 hDP)
      have hp : ‖f i (a P)‖ < δ := hi _ (Finset.mem_powerset.2 hPQ)
      have hsub : P ∪ B ⊆ (Q ∪ B) ∪ R := (Finset.union_subset_union hPQ (fun _ h => h)).trans Finset.subset_union_left
      refine ⟨insert i I, P ∪ B, (Q ∪ B) ∪ R, by simp [hnew, hI], hsub, ?_⟩
      intro G hG m hm
      have hGQ : Disjoint G Q := hG.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
      have hGR : Disjoint G R := hG.mono_right Finset.subset_union_right
      have hGPB : Disjoint (P ∪ B) G := (hG.mono_right hsub).symm
      rcases Finset.mem_insert.mp hm with heq | hm
      · rw [heq]
        have hh₁ := upper_tri _ _ _ _ (hadd i D B hDB)
        rw [hFB] at hh₁
        have hh₂ := lower_tri _ _ _ _ (hadd i P B hPB)
        have hh₃ := lower_tri _ _ _ _ (by simpa [add_comm, sub_sub] using hadd i (P ∪ B) G hGPB :
          ‖f i (a ((P ∪ B) ∪ G)) - f i (a G) - f i (a (P ∪ B))‖ ≤ 3 * δ)
        linarith [hR G hGR]
      · rw [Finset.union_assoc]
        exact hrob _ (Finset.disjoint_union_left.2 ⟨hBQ, hGQ⟩) _ hm
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨k, hk⟩ := exists_nat_gt (C / δ)
  obtain ⟨I, P, Q, hI, _, hrob⟩ := hex k
  have hsum := Finset.sum_le_sum (s := I) (fun i hi => le_of_lt (hrob ∅ (by simp) i hi))
  rw [Finset.sum_const, nsmul_eq_mul, hI] at hsum
  exact (not_lt_of_ge (hC (P ∪ ∅) I)).elim (lt_of_lt_of_le ((div_lt_iff₀ hδ).1 hk) hsum)

lemma wkLower (T : Y →L[K] X) (x : ℕ → Y) (hx : ∀ n, ‖x n‖ ≤ 1)
    (g : ℕ → StrongDual K X) (hg : ∀ j, ‖g j‖ ≤ 1)
    (hg0 : ∀ y, Tendsto (fun j => g j y) atTop (𝓝 0))
    (hg1 : ∀ j, ∀ᶠ n in atTop, g j (T (x n)) = 1) :
    1 ≤ wk (𝕜 := K) (T '' Metric.closedBall 0 1) := by
  classical
  let A := T '' Metric.closedBall 0 1
  let J := NormedSpace.inclusionInDoubleDual K X
  let B : Set (WeakDual K (StrongDual K X)) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 ‖T‖
  have hb : IsCompact B := WeakDual.isCompact_closedBall (0 : StrongDual K (StrongDual K X)) ‖T‖
  have hsub : weakStarClosure (𝕜 := K) A ⊆ B := by
    apply closure_minimal _ hb.isClosed
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hJ : ‖J (T y)‖ = ‖T y‖ := (NormedSpace.inclusionInDoubleDualLi K).norm_map _
    change dist (J (T y)) 0 ≤ ‖T‖
    exact (dist_zero_right (J (T y))).trans_le (hJ.trans_le ((T.le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg _) (by simpa using hy))))
  let u : ℕ → WeakDual K (StrongDual K X) := fun n => J (T (x n))
  have hu : ∀ n, u n ∈ weakStarClosure (𝕜 := K) A := fun n =>
    subset_closure ⟨T (x n), ⟨x n, by simpa using hx n, rfl⟩, rfl⟩
  have huB : B ∈ Filter.map u atTop := by
    change ∀ᶠ n in atTop, u n ∈ B
    exact Eventually.of_forall (fun n => hsub (hu n))
  rcases hb.exists_mapClusterPt (le_principal_iff.mpr huB) with ⟨z, _, hz⟩
  have hzA : z ∈ weakStarClosure (𝕜 := K) A := isClosed_closure.mem_of_mapClusterPt hz (Eventually.of_forall hu)
  have hz1 (j : ℕ) : z (g j) = 1 := by
    apply isClosed_singleton.mem_of_mapClusterPt (hz.continuousAt_comp (WeakDual.eval_continuous (g j)).continuousAt)
    exact hg1 j
  let zs := WeakDual.toStrongDual z
  have hd (y : X) : 1 ≤ ‖zs - J y‖ := by
    have h (j : ℕ) : ‖(1 : K) - g j y‖ ≤ ‖zs - J y‖ := by
      rw [← hz1 j]
      exact ((zs - J y).le_opNorm (g j)).trans (mul_le_of_le_one_right (norm_nonneg _) (hg j))
    have ht : Tendsto (fun j => ‖(1 : K) - g j y‖) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : K))).sub (hg0 y)).norm
    exact le_of_tendsto ht (Eventually.of_forall h)
  unfold wk
  refine le_trans ?_ (le_csSup ?_ ⟨zs, hzA, rfl⟩)
  · apply (Metric.le_infDist (range_nonempty J)).2
    rintro _ ⟨y, rfl⟩
    exact (hd y).trans_eq (dist_eq_norm zs (J y)).symm
  · refine ⟨‖T‖, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hwb : WeakDual.toStrongDual (show WeakDual K (StrongDual K X) from w) ∈ Metric.closedBall 0 ‖T‖ := hsub hw
    have hzero : (0 : StrongDual K (StrongDual K X)) ∈ Set.range J := ⟨0, map_zero J⟩
    exact (Metric.infDist_le_dist_of_mem hzero).trans hwb

lemma ucUpper (S : X →L[K] Y) (b : ℝ)
    (h : ∀ f : ℕ → X, WeaklyUnconditionallyCauchy (𝕜 := K) f →
      (∀ n, ‖f n‖ ≤ 1) → ∀ᶠ n in atTop, ‖S (f n)‖ ≤ b) : uc S ≤ b := by
  unfold uc
  apply csSup_le
  · exact ⟨_, fun _ => 0, by simp [WeaklyUnconditionallyCauchy], by simp, rfl⟩
  rintro _ ⟨f, hf, hB, rfl⟩
  exact Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) (fun _ => norm_nonneg _)) (h f hf (fun n => by simpa using hB n))

abbrev A (K : Type) [RCLike K] := L (fun _ : ULift.{u} (Finset ℕ) => K)
abbrev C₀N (K : Type) [RCLike K] := ZeroAtInftyContinuousMap ℕ K

lemma cNorm (f : C₀N K) (r : ℝ) (hr : 0 ≤ r) (hf : ∀ j, ‖f j‖ ≤ r) : ‖f‖ ≤ r := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := f)]
  exact (BoundedContinuousFunction.norm_le hr).2 (fun j => hf j)

lemma cNorm2 (f : C₀N K) (j : ℕ) : ‖f j‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := f)]
  exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF j

noncomputable def cev (j : ℕ) : C₀N K →L[K] K :=
  ({toFun := fun f => f j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl} : C₀N K →ₗ[K] K).mkContinuous 1 (fun f => by
    change ‖f j‖ ≤ 1 * ‖f‖
    simpa using cNorm2 f j)

lemma c0lim (f : C₀N K) : Tendsto (fun j => f j) atTop (𝓝 0) := by
  have h := f.zero_at_infty'
  rwa [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h

noncomputable def synthesis {I : Type u} {V : Type v} [NormedAddCommGroup V] [NormedSpace K V]
    [CompleteSpace V] (a : I → V) (M : ℝ) (ha : ∀ i, ‖a i‖ ≤ M) : L (fun _ : I => K) →L[K] V := by
  have hs (x : L (fun _ : I => K)) : Summable (fun i => x i • a i) := by
    apply Summable.of_norm_bounded ((sumNorm x).summable.mul_right M)
    intro i
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (ha i) (norm_nonneg _)
  refine LinearMap.mkContinuous ?_ M ?_
  · exact { toFun := fun x => ∑' i, x i • a i
            map_add' := fun x y => by simp only [lp.coeFn_add, Pi.add_apply, add_smul]; exact (hs x).tsum_add (hs y)
            map_smul' := fun c x => by simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]; simp_rw [smul_eq_mul, mul_smul]; exact ((ContinuousLinearMap.lsmul K K c : V →L[K] V).map_tsum (hs x)).symm }
  · intro x
    change ‖∑' i, x i • a i‖ ≤ M * ‖x‖
    rw [mul_comm]
    refine tsum_of_norm_bounded ((sumNorm x).mul_right M) ?_
    intro i
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (ha i) (norm_nonneg _)

noncomputable def indicator (s : Finset ℕ) : C₀N K :=
  ⟨⟨fun j => if j ∈ s then 1 else 0, continuous_of_discreteTopology⟩, by
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [s.finite_toSet.isCompact.compl_mem_cocompact] with j hj
    simp [show j ∉ s from hj]⟩

@[simp] lemma indicator_apply (s : Finset ℕ) (j : ℕ) :
    (indicator (K := K) s) j = (if j ∈ s then (1:K) else 0) := rfl

lemma norm_indicator (s : Finset ℕ) : ‖indicator (K := K) s‖ ≤ 1 :=
  cNorm _ 1 zero_le_one (fun j => by rw [indicator_apply]; split <;> simp)

noncomputable def discr : A.{u} K →L[K] C₀N K := synthesis (fun i => indicator i.down) 1 (fun i => norm_indicator i.down)
noncomputable def singleA (s : Finset ℕ) : A.{u} K := lp.single 1 (ULift.up s) 1
lemma norm_singleA (s : Finset ℕ) : ‖(singleA s : A.{u} K)‖ = 1 := by simp [singleA]

@[simp] lemma discr_single (s : Finset ℕ) : discr (singleA s : A.{u} K) = indicator s := by
  change (∑' i : ULift.{u} (Finset ℕ), (singleA s : A.{u} K) i • indicator i.down) = indicator s
  rw [tsum_eq_single (ULift.up s)]
  · simp [singleA]
  · intro t ht
    simp [singleA, ht]

noncomputable def block (D : A.{u} K →L[K] C₀N K) (c : ℕ → K) (j : ℕ) : Submodule K (C₀N K × A.{u} K) :=
  (ContinuousLinearMap.fst K (C₀N K) (A.{u} K) - ((c j)⁻¹ • D.comp (ContinuousLinearMap.snd K (C₀N K) (A.{u} K)))).ker

noncomputable instance blockGroup (D : A.{u} K →L[K] C₀N K) (c : ℕ → K) (j : ℕ) : NormedAddCommGroup (block D c j) :=
  Submodule.normedAddCommGroup (block D c j)

noncomputable instance blockComplete (D : A.{u} K →L[K] C₀N K) (c : ℕ → K) (j : ℕ) : CompleteSpace (block D c j) := by
  unfold block
  exact (ContinuousLinearMap.isClosed_ker _).completeSpace_coe

noncomputable instance blockNormed (D : A.{u} K →L[K] C₀N K) (c : ℕ → K) (j : ℕ) : NormedSpace K (block D c j) :=
  Submodule.normedSpace (block D c j)

instance blockBound (D : A.{u} K →L[K] C₀N K) (c : ℕ → K) (j : ℕ) : IsBoundedSMul K (block D c j) :=
  @NormedSpace.toIsBoundedSMul K (block D c j) _ _ (blockNormed D c j)

noncomputable abbrev E (D : A.{u} K →L[K] C₀N K) (c : ℕ → K) := L (fun j : ℕ => ↥(block D c j))

noncomputable def step (D : A.{u} K →L[K] C₀N K) (c : ℕ → K) (hc : ∀ j, c j ≠ 0) (j : ℕ) : A.{u} K →L[K] block D c j :=
  (D.prod (c j • ContinuousLinearMap.id K (A.{u} K))).codRestrict _ (fun x => by
    change (ContinuousLinearMap.fst K (C₀N K) (A.{u} K) - ((c j)⁻¹ • D.comp (ContinuousLinearMap.snd K (C₀N K) (A.{u} K)))) (D x, c j • x) = 0
    simp [smul_smul, hc])

noncomputable def T (D : A.{u} K →L[K] C₀N K) (c : ℕ → K) (hc : ∀ j, c j ≠ 0) (j : ℕ) : A.{u} K →L[K] E D c :=
  (lp.singleContinuousLinearMap K (fun j : ℕ => ↥(block D c j)) 1 j).comp (step D c hc j)

lemma T_norm (D : A.{u} K →L[K] C₀N K) (c : ℕ → K) (hc : ∀ j, c j ≠ 0) (j : ℕ) (x : A.{u} K) :
    ‖T D c hc j x‖ = max ‖D x‖ (‖c j‖ * ‖x‖) := by
  change ‖lp.single (E := fun i => ↥(block D c i)) 1 j (step D c hc j x)‖ = _
  rw [lp.norm_single (by norm_num : (0:ENNReal) < 1)]
  change ‖(D x, c j • x)‖ = _
  rw [Prod.norm_def, norm_smul]

noncomputable def und (D : A.{u} K →L[K] C₀N K) (c : ℕ → K) (j : ℕ) : block D c j →L[K] A.{u} K :=
  (c j)⁻¹ • ((ContinuousLinearMap.snd K (C₀N K) (A.{u} K)).comp (block D c j).subtypeL)

lemma step_und (D : A.{u} K →L[K] C₀N K) (c : ℕ → K) (hc : ∀ j, c j ≠ 0) (j : ℕ) (x : block D c j) : step D c hc j (und D c j x) = x := by
  apply Subtype.ext
  have hx : (ContinuousLinearMap.fst K (C₀N K) (A.{u} K) - ((c j)⁻¹ • D.comp (ContinuousLinearMap.snd K (C₀N K) (A.{u} K)))) x.val = 0 := x.property
  have hx' : x.val.1 = (c j)⁻¹ • D x.val.2 := by simpa [sub_eq_zero] using hx
  change (D ((c j)⁻¹ • x.val.2), c j • ((c j)⁻¹ • x.val.2)) = x.val
  apply Prod.ext <;> simp [hx', smul_smul, hc]

noncomputable def observation (D : A.{u} K →L[K] C₀N K) (c : ℕ → K) (j n : ℕ) : StrongDual K (E D c) :=
  (cev n).comp ((ContinuousLinearMap.fst K (C₀N K) (A.{u} K)).comp ((block D c j).subtypeL.comp (ev j)))

lemma observe_norm (D : A.{u} K →L[K] C₀N K) (c : ℕ → K) (j n : ℕ) : ‖observation D c j n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  change ‖(x j).val.1 n‖ ≤ ‖x‖
  exact (cNorm2 _ _).trans ((le_max_left _ _).trans (lp.norm_apply_le_norm one_ne_zero x j))

lemma observe_T (D : A.{u} K →L[K] C₀N K) (c : ℕ → K) (hc : ∀ j, c j ≠ 0) (j n : ℕ) (x : A.{u} K) :
    observation D c j n (T D c hc j x) = D x n := by
  change ((lp.single (E := fun i => ↥(block D c i)) 1 j (step D c hc j x)) j).val.1 n = _
  rw [lp.single_apply_self]
  rfl

lemma haddGraph (D : A.{u} K →L[K] C₀N K) (c : ℕ → K) (hc : ∀ j, c j ≠ 0)
    (hD : ∀ s n, D (singleA s) n = if n ∈ s then 1 else 0)
    (j : ℕ) (f : StrongDual K (E D c)) (hf : ‖f‖ ≤ 1) (s t : Finset ℕ) (hst : Disjoint s t) :
    ‖f (T D c hc j (singleA (s ∪ t))) - f (T D c hc j (singleA s)) - f (T D c hc j (singleA t))‖ ≤ 3 * ‖c j‖ := by
  rw [← map_sub, ← map_sub, ← map_sub, ← map_sub]
  let x : A.{u} K := singleA (s ∪ t) - singleA s - singleA t
  change ‖f (T D c hc j x)‖ ≤ _
  have hx : ‖x‖ ≤ 3 := by
    dsimp [x]
    have h1 := norm_sub_le (singleA.{u} (K := K) (s ∪ t) - singleA s) (singleA t)
    have h2 := norm_sub_le (singleA.{u} (K := K) (s ∪ t)) (singleA s)
    simp only [norm_singleA] at h1 h2
    linarith
  have hDx : D x = 0 := by
    ext n
    simp only [x, map_sub]
    change D (singleA (s ∪ t)) n - D (singleA s) n - D (singleA t) n = 0
    simp only [hD, Finset.mem_union]
    by_cases hns : n ∈ s <;> by_cases hnt : n ∈ t
    · exact False.elim (Finset.disjoint_left.mp hst hns hnt)
    all_goals simp [hns, hnt]
  apply ((f.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hf)).trans
  rw [T_norm, hDx, norm_zero, max_eq_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

lemma hdisjGraph (D : A.{u} K →L[K] C₀N K) (c : ℕ → K) (hc : ∀ j, c j ≠ 0)
    (hD : ∀ s n, D (singleA s) n = if n ∈ s then 1 else 0)
    (j : ℕ) (S : ℕ → Finset ℕ) (I : Finset ℕ) (hI : (I : Set ℕ).Pairwise (fun i q => Disjoint (S i) (S q)))
    (b : ℕ → K) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖∑ i ∈ I, b i • T D c hc j (singleA (S i))‖ ≤ max 1 (‖c j‖ * I.card) := by
  simp_rw [← map_smul, ← map_sum]
  rw [T_norm]
  apply max_le_max
  · apply cNorm _ _ zero_le_one
    intro n
    simp only [map_sum, map_smul]
    change ‖(∑ i ∈ I, b i • D (singleA (S i))) n‖ ≤ 1
    have hval : (∑ i ∈ I, b i • D (singleA (S i))) n = ∑ i ∈ I, if n ∈ S i then b i else 0 := by
      change cev n (∑ i ∈ I, b i • D (singleA (S i))) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      change b i * D (singleA (S i)) n = _
      rw [hD]; split <;> simp
    rw [hval]
    by_cases hn : ∃ i ∈ I, n ∈ S i
    · obtain ⟨i, hi, hni⟩ := hn
      rw [Finset.sum_eq_single_of_mem i hi]
      · simpa [hni] using hb i
      · intro q hq hqi
        exact if_neg (fun hnq => Finset.disjoint_left.mp (hI hq hi hqi) hnq hni)
    · push Not at hn
      simp [Finset.sum_eq_zero fun i hi => if_neg (hn i hi)]
  · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    simpa using Finset.sum_le_sum (s := I) (g := fun _ => (1:ℝ)) (fun i _ => by simpa [norm_smul, norm_singleA] using hb i)

lemma lOneGood {B : Set (A.{u} K)} (hB : Good K B) (C : ℝ) (hC : ∀ x ∈ B, ‖x‖ ≤ C) : TotallyBounded B := by
  apply tb_of_mass (uniform_mass hB)
  intro i
  apply (isCompact_closedBall (0 : K) C).totallyBounded.subset
  rintro _ ⟨x, hx, rfl⟩
  simpa using (lp.norm_apply_le_norm one_ne_zero x i).trans (hC x hx)

lemma goodBlock (D : A.{u} K →L[K] C₀N K) (c : ℕ → K) (hc : ∀ j, c j ≠ 0)
    (j : ℕ) {B : Set (block D c j)} (hB : Good K B) (C : ℝ) (hC : ∀ x ∈ B, ‖x‖ ≤ C) : TotallyBounded B := by
  have hU := lOneGood (good_image hB (und D c j)) (‖und D c j‖ * C) (by
    rintro _ ⟨x, hx, rfl⟩
    exact ((und D c j).le_opNorm x).trans (mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _)))
  apply (hU.image (step D c hc j).uniformContinuous).subset
  intro x hx
  exact ⟨und D c j x, ⟨x, hx, rfl⟩, step_und D c hc j x⟩

lemma qualitative (D : A.{u} K →L[K] C₀N K) (c : ℕ → K) (hc : ∀ j, c j ≠ 0) : HasVStar (𝕜 := K) (E D c) := by
  intro F _ _ _ M hM
  let B := M '' Metric.closedBall 0 1
  have hB : Good K B := good_op M hM
  have htot : TotallyBounded B := by
    apply tb_of_mass (uniform_mass hB)
    intro j
    apply goodBlock D c hc j (good_image hB (ev (K := K) j)) ‖M‖
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (lp.norm_apply_le_norm one_ne_zero (M x) j).trans ((M.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) (by simpa using hx)))
  have hcomp : IsCompact (closure B) := htot.closure.isCompact_of_isClosed isClosed_closure
  have hw : IsCompact ((toWeakSpace K (E D c)) '' closure B) := hcomp.image (toWeakSpaceCLM K (E D c)).continuous
  apply hw.of_isClosed_subset isClosed_closure
  exact closure_minimal (image_mono subset_closure) hw.isClosed

lemma singleA_smul (s : ULift.{u} (Finset ℕ)) (k : K) :
    lp.single (E := fun _ : ULift.{u} (Finset ℕ) => K) 1 s k = k • singleA s.down := by
  have hh := lp.single_smul (E := fun _ : ULift.{u} (Finset ℕ) => K) 1 s k (1 : K)
  change lp.single (E := fun _ : ULift.{u} (Finset ℕ) => K) 1 s (k * 1) = k • singleA s.down at hh
  simpa only [mul_one] using hh

lemma adj_norm (T : A.{u} K →L[K] X) (f : StrongDual K X) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ s, ‖f (T (singleA s))‖ ≤ b) : ‖banachAdjoint T f‖ ≤ b := by
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro x
  let q := banachAdjoint T f
  have hs := (lp.hasSum_single (by simp : (1:ENNReal) ≠ ⊤) x).map q q.continuous
  have hq : ‖q x‖ ≤ ‖x‖ * b := by
    apply hs.norm_le_of_bounded ((sumNorm x).mul_right b)
    intro s
    change ‖q (lp.single (E := fun _ : ULift.{u} (Finset ℕ) => K) 1 s (x s))‖ ≤ ‖x s‖ * b
    rw [singleA_smul, map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (h s.down) (norm_nonneg _)
  simpa only [q, mul_comm] using hq

lemma graph_lower (c : ℕ → K) (hc : ∀ j, c j ≠ 0) (j : ℕ) :
    1 ≤ wk (𝕜 := K) (T discr.{u} c hc j '' Metric.closedBall 0 1) := by
  apply wkLower (T discr.{u} c hc j) (fun n => singleA (Finset.range n)) (fun n => (norm_singleA.{u} (K := K) _).le)
    (observation discr.{u} c j) (observe_norm discr.{u} c j)
  · intro x
    exact c0lim (x j).val.1
  · intro n
    filter_upwards [eventually_ge_atTop (n + 1)] with m hm
    rw [observe_T, discr_single, indicator_apply, if_pos (Finset.mem_range.mpr (by omega))]

set_option maxHeartbeats 1600000 in
lemma graph_upper (c : ℕ → K) (hc : ∀ j, c j ≠ 0) (hc1 : ∀ j, ‖c j‖ ≤ 1) (j : ℕ) :
    uc (banachAdjoint (T discr.{u} c hc j)) ≤ 16 * ‖c j‖ := by
  apply ucUpper
  intro f hf hf1
  let a : Finset ℕ → E discr.{u} c := fun s => T discr.{u} c hc j (singleA s)
  have hd : 0 < ‖c j‖ := norm_pos_iff.mpr (hc j)
  have hD (s : Finset ℕ) (n : ℕ) : discr (singleA s : A.{u} K) n = if n ∈ s then 1 else 0 := by simp
  have ha (s : Finset ℕ) : ‖a s‖ ≤ 1 := by
    change ‖T discr.{u} c hc j (singleA s)‖ ≤ 1
    rw [T_norm, norm_singleA, mul_one, discr_single]
    exact max_le (norm_indicator s) (hc1 j)
  have hsmall (s : Finset ℕ) : ∀ᶠ i in atTop, ‖f i (a s)‖ < ‖c j‖ := by
    have hs := hf (NormedSpace.inclusionInDoubleDual K _ (a s))
    change Summable (fun i => ‖f i (a s)‖) at hs
    have ht := hs.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at ht
    simpa only [dist_zero_right, Real.norm_eq_abs, abs_norm] using (Metric.tendsto_nhds.mp ht) _ hd
  have hadd (i : ℕ) := haddGraph discr.{u} c hc hD j (f i) (hf1 i)
  have hcut (i : ℕ) := tail_of_bound a _ hd (hdisjGraph discr.{u} c hc hD j) (f i) (hf1 i)
  obtain ⟨C, hC0, hC⟩ := uniform_wuc f hf
  have hbound : ∃ C : ℝ, ∀ s : Finset ℕ, ∀ I : Finset ℕ, (∑ i ∈ I, ‖f i (a s)‖) ≤ C :=
    ⟨C, fun s I => (hC (a s) I).trans (mul_le_of_le_one_right hC0 (ha s))⟩
  filter_upwards [gliding a _ hd f hsmall hadd hcut hbound] with i hi
  exact adj_norm _ _ _ (by positivity) hi

noncomputable def weight (j : ℕ) : K := RCLike.ofReal ((j + 1 : ℝ)⁻¹)

lemma weight_ne (j : ℕ) : weight (K := K) j ≠ 0 := by
  have hd : 0 < (j + 1 : ℝ) := by positivity
  change (RCLike.ofReal ((j + 1 : ℝ)⁻¹) : K) ≠ 0
  exact_mod_cast inv_ne_zero hd.ne'

lemma weight_norm (j : ℕ) : ‖weight (K := K) j‖ = (j + 1 : ℝ)⁻¹ := by
  change ‖(RCLike.ofReal ((j + 1 : ℝ)⁻¹) : K)‖ = _
  rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity)]

set_option maxHeartbeats 1600000 in
lemma not_quantitative : ¬ HasQuantitativeVStar (𝕜 := K) (E discr.{u} (weight (K := K))) := by
  rintro ⟨C, hC, hquant⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (16 * C)
  have hc1 (i : ℕ) : ‖weight (K := K) i‖ ≤ 1 := by
    rw [weight_norm]
    exact (inv_le_one₀ (by positivity : (0:ℝ) < i + 1)).2 (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hlow := graph_lower.{u} (weight (K := K)) weight_ne j
  have hu := graph_upper.{u} (weight (K := K)) weight_ne hc1 j
  have hb := hlow.trans ((hquant (A.{u} K) (T discr.{u} weight weight_ne j)).trans (mul_le_mul_of_nonneg_left hu hC.le))
  rw [weight_norm, ← mul_assoc, mul_comm C 16, ← div_eq_mul_inv] at hb
  linarith [(le_div_iff₀ (by positivity : (0:ℝ) < j + 1)).1 hb]

end OMA.VStarAux

open OMA.VStarAux in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_230832.main := by
  intro K hK
  refine ⟨↥(E discr (weight (K := K))), inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · exact qualitative discr weight weight_ne
  · exact not_quantitative
