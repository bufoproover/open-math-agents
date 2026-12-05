import OMAStatements.S_mo_352937

open Set Filter Manifold TopologicalSpace Topology
open scoped Manifold ContDiff Topology BigOperators
open OMA.S_mo_352937 (Eucl)
namespace BundleCounter

lemma rational_above {s : Set ℝ} (ho : IsOpen s) {x : ℝ} (hx : x ∈ s) :
    ∃ q : ℚ, x < (q : ℝ) ∧ (q : ℝ) ∈ s := by
  obtain ⟨ε, he, hε⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show x < x + ε by linarith)
  refine ⟨q, hq, hε ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq)]
  linarith

lemma incRats {s : Set ℝ} (ho : IsOpen s) {c : ℝ} (hcs : c ∈ s) :
    ∃ a : ℕ → ℚ, (∀ n, (a n : ℝ) ∈ s) ∧ c < (a 0 : ℝ) ∧ StrictMono a ∧
      ∀ x ∈ s, ∃ n, x < (a n : ℝ) := by
  classical
  let T := {q : ℚ | (q : ℝ) ∈ s}
  obtain ⟨r, hr, hrs⟩ := rational_above ho hcs
  let q : ℕ → T := fun n => ((Encodable.decode (α := T) n).getD ⟨r, hrs⟩)
  have hq : Function.Surjective q := fun b => ⟨Encodable.encode b, by simp [q]⟩
  have next (a : T) (n : ℕ) : ∃ b : T, a < b ∧ q n < b := by
    have hh₁ : ((a : ℚ) : ℝ) ∈ s := a.property
    have hh₂ : ((q n : ℚ) : ℝ) ∈ s := (q n).property
    have hm : max ((a : ℚ) : ℝ) ((q n : ℚ) : ℝ) ∈ s := by
      rcases le_total ((a : ℚ) : ℝ) ((q n : ℚ) : ℝ) with h|h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
    obtain ⟨b, hb, hb'⟩ := rational_above ho hm
    exact ⟨⟨b, hb'⟩, Rat.cast_lt.mp ((le_max_left _ _).trans_lt hb),
       Rat.cast_lt.mp ((le_max_right _ _).trans_lt hb)⟩
  let a : ℕ → T := fun n => Nat.rec ⟨r, hrs⟩ (fun n a => (next a n).choose) n
  refine ⟨fun n => Subtype.val (a n), fun n => (a n).property, hr, ?_, ?_⟩
  · exact strictMono_nat_of_lt_succ fun n => (next (a n) n).choose_spec.1
  · intro x hx
    obtain ⟨b, hb, hbs⟩ := rational_above ho hx
    obtain ⟨n, hn⟩ := hq ⟨b, hbs⟩
    refine ⟨n+1, hb.trans (Rat.cast_lt.mpr ?_)⟩
    have hh := (next (a n) n).choose_spec.2
    change (q n : ℚ) < (a (n+1) : ℚ) at hh
    simpa [hn] using hh

noncomputable def stepQ (p : ℚ × ℚ) (x : ℝ) : ℝ :=
  Real.smoothTransition ((x - (p.1 : ℝ)) / |(p.2 : ℝ) - p.1|)
lemma stepQ_mono (p : ℚ × ℚ) : Monotone (stepQ p) := by
  intro x y h
  exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right h _) (abs_nonneg _))
lemma stepQ_smooth (p : ℚ × ℚ) : ContDiff ℝ ∞ (stepQ p) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
lemma stepQ_zero (p : ℚ × ℚ) {x : ℝ} (h : x ≤ (p.1 : ℝ)) : stepQ p x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (abs_nonneg _)
lemma stepQ_one (p : ℚ × ℚ) (hp : (p.1 : ℝ) < p.2) {x : ℝ} (h : (p.2 : ℝ) ≤ x) : stepQ p x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [abs_of_pos (sub_pos.mpr hp), le_div_iff₀ (sub_pos.mpr hp)]
  linarith

abbrev Menu := Σ n : ℕ, Σ m : ℕ, (Fin n → ℚ × ℚ) × (Fin m → ℚ × ℚ)
noncomputable def menu (p : Menu) (x : ℝ) : ℝ :=
  x + ((∑ i, stepQ (p.2.2.1 i) x) - (∑ j, stepQ (p.2.2.2 j) (-x)))
lemma menu_shift_mono (p : Menu) : Monotone (fun x => menu p x - x) := by
  intro x y h
  simp only [menu, add_sub_cancel_left]
  exact sub_le_sub (Finset.sum_le_sum fun _ _ => stepQ_mono _ h)
    (Finset.sum_le_sum fun _ _ => stepQ_mono _ (neg_le_neg h))
lemma menu_strict (p : Menu) : StrictMono (menu p) := by
  intro x y h
  have := menu_shift_mono p h.le
  linarith
lemma menu_smooth (p : Menu) : ContDiff ℝ ∞ (menu p) :=
  contDiff_id.add ((ContDiff.sum fun _ _ => stepQ_smooth _).sub
    (ContDiff.sum fun _ _ => (stepQ_smooth _).comp contDiff_id.neg))
lemma menu_deriv (p : Menu) (x : ℝ) : ∃ v > (0 : ℝ), HasDerivAt (menu p) v x := by
  have hd : DifferentiableAt ℝ (fun x => menu p x - x) x :=
    ((menu_smooth p).sub contDiff_id).differentiable (by simp) x
  refine ⟨1 + deriv (fun y => menu p y - y) x, ?_, ?_⟩
  · have := hd.hasDerivAt.nonneg_of_monotone (menu_shift_mono p)
    linarith
  · convert (hasDerivAt_id x).add hd.hasDerivAt using 1 <;> first | rfl | (funext y; dsimp; ring)

noncomputable def stage : ℕ → Set ℝ
  | 0 => {0}
  | n + 1 => stage n ∪ (⋃ p : Menu, menu p '' stage n) ∪ (⋃ p : Menu, menu p ⁻¹' stage n)
lemma stage_countable (n : ℕ) : (stage n).Countable := by
  induction n with
  | zero => exact countable_singleton _
  | succ n ih =>
    exact (ih.union (countable_iUnion fun p => ih.image _)).union
      (countable_iUnion fun p => ih.preimage (menu_strict p).injective)
noncomputable def D : Set ℝ := ⋃ n, stage n
lemma D_countable : D.Countable := countable_iUnion stage_countable
lemma zero_mem_D : (0 : ℝ) ∈ D := mem_iUnion.mpr ⟨0, rfl⟩
lemma menu_mem (p : Menu) (x : ℝ) : menu p x ∈ D ↔ x ∈ D := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨n+1, Or.inr (mem_iUnion.mpr ⟨p, hn⟩)⟩
  · intro h
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨n+1, Or.inl (Or.inr (mem_iUnion.mpr ⟨p, ⟨x, hn, rfl⟩⟩))⟩

noncomputable def staircase (a : ℕ → ℚ) (x : ℝ) := ∑' i, stepQ (a i, a (i+1)) x
lemma stair_cut (a : ℕ → ℚ) (ha : Monotone a) {x : ℝ} {n : ℕ}
    (hx : x ≤ (a n : ℝ)) : staircase a x = ∑ i : Fin n, stepQ (a i, a ((i : ℕ)+1)) x := by
  rw [staircase, Fin.sum_univ_eq_sum_range (fun i => stepQ (a i, a (i+1)) x)]
  apply tsum_eq_sum
  intro i hi
  apply stepQ_zero
  exact hx.trans (Rat.cast_le.mpr (ha (by simpa using hi)))
lemma stair_zero (a : ℕ → ℚ) (ha : Monotone a) {x : ℝ} (hx : x ≤ (a 0 : ℝ)) : staircase a x = 0 := by
  rw [stair_cut a ha hx]
  simp
lemma stair_mono (a : ℕ → ℚ) (ha : Monotone a) {x y : ℝ} {n : ℕ}
    (hxy : x ≤ y) (hy : y ≤ (a n : ℝ)) : staircase a x ≤ staircase a y := by
  rw [stair_cut a ha (hxy.trans hy), stair_cut a ha hy]
  exact Finset.sum_le_sum fun _ _ => stepQ_mono _ hxy
lemma stair_large (a : ℕ → ℚ) (ha : StrictMono a) {n : ℕ} : (n : ℝ) ≤ staircase a (a n) := by
  rw [stair_cut a ha.monotone (n := n) le_rfl,
    Fin.sum_univ_eq_sum_range (fun i => stepQ (a i, a (i+1)) (a n))]
  have hs : (∑ i ∈ Finset.range n, stepQ (a i, a (i+1)) (a n)) = (n : ℝ) := by
    trans (∑ _i ∈ Finset.range n, (1 : ℝ))
    · apply Finset.sum_congr rfl
      intro i hi
      apply stepQ_one _ (Rat.cast_lt.mpr (ha (Nat.lt_succ_self _)))
      exact Rat.cast_le.mpr (ha.monotone (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
    · simp
  exact hs.ge
noncomputable def stairMap (a b : ℕ → ℚ) (x : ℝ) := x + (staircase a x - staircase b (-x))
lemma stair_loc (a b : ℕ → ℚ) (ha : Monotone a) (hb : Monotone b) {x : ℝ} {n m : ℕ}
    (hn : x < (a n : ℝ)) (hm : -x < (b m : ℝ)) :
    ∃ p : Menu, stairMap a b =ᶠ[𝓝 x] menu p := by
  refine ⟨⟨n,m,fun i => (a i,a ((i : ℕ)+1)),fun i => (b i,b ((i : ℕ)+1))⟩, ?_⟩
  filter_upwards [Iio_mem_nhds hn, Ioi_mem_nhds (show -(b m : ℝ) < x by linarith)] with y hy hy'
  have hy' : -(b m : ℝ) < y := hy'
  change stairMap a b y = _
  rw [stairMap, stair_cut a ha (le_of_lt hy), stair_cut b hb (show -y ≤ (b m : ℝ) by linarith)]
  rfl

lemma baseData (I : Opens ℝ) (hI : (I : Set ℝ).Nonempty) (hOrd : (I : Set ℝ).OrdConnected) :
    ∃ F : ℝ → ℝ, StrictMonoOn F I ∧ SurjOn F I univ ∧
      (∀ x ∈ (I : Set ℝ), ContDiffAt ℝ ∞ F x) ∧
      (∀ x ∈ (I : Set ℝ), ∃ v ≠ (0 : ℝ), HasDerivAt F v x) ∧
      (∀ x ∈ (I : Set ℝ), F x ∈ D ↔ x ∈ D) := by
  obtain ⟨c,hc⟩ := hI
  obtain ⟨a,has,ha0,ha,hCa⟩ := incRats I.is_open' hc
  obtain ⟨b,hbs,hb0,hb,hCb⟩ := incRats (I.is_open'.preimage (f := fun x : ℝ => -x) continuous_neg)
    (show -(-c) ∈ (I : Set ℝ) by simpa using hc)
  let F := stairMap a b
  have hB (x : ℝ) (hx : x ∈ (I : Set ℝ)) : ∃ k, -x < (b k : ℝ) :=
    hCb (-x) (by simpa using hx)
  have hl (x : ℝ) (hx : x ∈ (I : Set ℝ)) : ∃ p : Menu, F =ᶠ[𝓝 x] menu p := by
    obtain ⟨n,hn⟩ := hCa x hx
    obtain ⟨m,hm⟩ := hB x hx
    exact stair_loc a b ha.monotone hb.monotone hn hm
  have hs (x : ℝ) (hx : x ∈ (I : Set ℝ)) : ContDiffAt ℝ ∞ F x := by
    obtain ⟨p,hp⟩ := hl x hx
    exact (menu_smooth p).contDiffAt.congr_of_eventuallyEq hp
  refine ⟨F, ?_, ?_, hs, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨n,hn⟩ := hCa y hy
    obtain ⟨m,hm⟩ := hB x hx
    exact add_lt_add_of_lt_of_le hxy (sub_le_sub (stair_mono a ha.monotone hxy.le hn.le)
      (stair_mono b hb.monotone (neg_le_neg hxy.le) hm.le))
  · intro y hy
    obtain ⟨n, hn⟩ := exists_nat_gt (max (y-c) (c-y))
    have ha' : c < (a n : ℝ) := ha0.trans_le (Rat.cast_le.mpr (ha.monotone (Nat.zero_le _)))
    have hb' : -c < (b n : ℝ) := hb0.trans_le (Rat.cast_le.mpr (hb.monotone (Nat.zero_le _)))
    have hza := stair_zero a ha.monotone (x := -(b n : ℝ)) (by linarith)
    have hzb := stair_zero b hb.monotone (x := -(a n : ℝ)) (by linarith)
    have hla := stair_large a ha (n := n)
    have hlb := stair_large b hb (n := n)
    apply hOrd.isPreconnected.intermediate_value (hbs n) (has n)
      (fun x hx => (hs x hx).continuousAt.continuousWithinAt)
    simp only [F, stairMap, mem_Icc, neg_neg, hza, hzb, zero_sub, sub_zero]
    constructor <;> linarith [le_max_left (y-c) (c-y), le_max_right (y-c) (c-y)]
  · intro x hx
    obtain ⟨p,hp⟩ := hl x hx
    obtain ⟨v,hv,hd⟩ := menu_deriv p x
    exact ⟨v,hv.ne',hd.congr_of_eventuallyEq hp⟩
  · intro x hx
    obtain ⟨p,hp⟩ := hl x hx
    rw [hp.eq_of_nhds]
    exact menu_mem _ _

lemma baseDiffeo (I : Opens ℝ) (hI : (I : Set ℝ).Nonempty) (hOrd : (I : Set ℝ).OrdConnected) :
    ∃ e : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) I ℝ ∞, ∀ x : I, e x ∈ D ↔ x.val ∈ D := by
  obtain ⟨F,hm,hS,hC,hD,hmem⟩ := baseData I hI hOrd
  haveI : Nonempty I := hI.to_subtype
  haveI : (I : Set ℝ).OrdConnected := hOrd
  haveI : OrderTopology I := orderTopology_of_ordConnected (t := (I : Set ℝ))
  let e : I ≃o ℝ := StrictMono.orderIsoOfSurjective (fun x : I => F x.val)
    (fun a b h => hm a.property b.property h) (fun y => by obtain ⟨x,hx,h⟩ := hS (mem_univ y); exact ⟨⟨x,hx⟩,h⟩)
  let H : I ≃ₜ ℝ := e.toHomeomorph
  let P := I.openPartialHomeomorphSubtypeCoe (inferInstance : Nonempty I)
  let Q := P.symm.trans H.toOpenPartialHomeomorph
  have Qt : Q.target = (univ : Set ℝ) := by simp [Q,P]
  have hinv (y : ℝ) : Q.symm y = (e.symm y).val := rfl
  have hfor (x : ℝ) (hx : x ∈ (I : Set ℝ)) : Q x = F x := by
    have hh := P.left_inv (x := (⟨x, hx⟩ : I)) (by simp [P])
    change P.symm x = (⟨x,hx⟩ : I) at hh
    change H (P.symm x) = F x
    rw [hh]
    rfl
  refine ⟨⟨e.toEquiv, ?_, ?_⟩, fun x => hmem x.val x.property⟩
  · intro x
    apply contMDiffAt_subtype_iff.mpr
    exact contMDiffAt_iff_contDiffAt.mpr (hC x.val x.property)
  · apply (ContMDiff.subtypeVal_comp_iff I _).mp
    apply contMDiff_iff_contDiff.mpr
    apply contDiff_iff_contDiffAt.mpr
    intro y
    change ContDiffAt ℝ ∞ (fun y => (e.symm y).val) y
    have hy : (e.symm y).val ∈ (I : Set ℝ) := (e.symm y).property
    have hEq : Q =ᶠ[𝓝 (e.symm y).val] F := by
      filter_upwards [I.is_open'.mem_nhds hy] with x hx using hfor x hx
    obtain ⟨v,hv,hd⟩ := hD _ hy
    have hdy : HasDerivAt Q v (Q.symm y) := by rw [hinv]; exact hd.congr_of_eventuallyEq hEq
    have hcy : ContDiffAt ℝ ∞ Q (Q.symm y) := by rw [hinv]; exact (hC _ hy).congr_of_eventuallyEq hEq
    exact Q.contDiffAt_symm_deriv hv (by simp [Qt]) hdy hcy

noncomputable def bump (n : ℕ) (x : ℝ) :=
  Real.smoothTransition (2+4*(x-n)) * Real.smoothTransition (2-4*(x-n))
lemma bump_smooth (n : ℕ) : ContDiff ℝ ∞ (bump n) := by
  unfold bump
  apply ContDiff.mul <;> apply Real.smoothTransition.contDiff.comp <;> fun_prop
lemma bump_one (n : ℕ) {x : ℝ} (hx : |x-(n : ℝ)| ≤ 1/4) : bump n x = 1 := by
  unfold bump
  rw [abs_le] at hx
  rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le (by linarith), mul_one]
lemma bump_zero {n : ℕ} {x : ℝ} (hx : (1:ℝ)/2 ≤ |x-(n : ℝ)|) : bump n x = 0 := by
  unfold bump
  rcases le_abs.mp hx with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2-4*(x-n)) (by linarith), mul_zero]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2+4*(x-n)) (by linarith), zero_mul]
lemma separated {i j : ℕ} (h : i ≠ j) : (1:ℝ) ≤ |(i:ℝ)-(j:ℝ)| := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [abs_of_nonpos (by exact sub_nonpos.mpr (Nat.cast_le.mpr h.le))]
    have hh : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
    linarith
  · rw [abs_of_nonneg (by exact sub_nonneg.mpr (Nat.cast_le.mpr h.le))]
    have hh : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast h
    linarith
noncomputable def interp (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑' i, a i * bump i x
lemma interp_smooth (a : ℕ → ℝ) : ContDiff ℝ ∞ (interp a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt (x+1)
  have hS : ContDiff ℝ ∞ (fun y => ∑ i ∈ Finset.range n, a i * bump i y) :=
    ContDiff.sum (fun i _ => contDiff_const.mul (bump_smooth i))
  apply hS.contDiffAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds (show x < (n : ℝ) - 1/2 by linarith)] with y hy
  apply tsum_eq_sum
  intro j hj
  have hj' : (n : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by simpa using hj)
  have hy' : y < (n : ℝ) - 1/2 := hy
  rw [bump_zero (by rw [abs_of_nonpos (by linarith : y - (j:ℝ) ≤ 0)]; linarith), mul_zero]
lemma interp_eq (a : ℕ → ℝ) {n : ℕ} {x : ℝ} (hx : |x-(n : ℝ)| ≤ 1/4) : interp a x = a n := by
  rw [interp, tsum_eq_single n, bump_one n hx, mul_one]
  intro j hj
  have hh := separated hj
  have ht := abs_sub_le (j : ℝ) x (n : ℝ)
  rw [abs_sub_comm (j : ℝ) x] at ht
  rw [bump_zero (by linarith), mul_zero]

abbrev P := ℝ × ℝ
abbrev L := ℝ × P
noncomputable def planeMap (u v w : ℝ → ℝ) : P ≃ P where
  toFun p := (p.1 + v (p.2 + u p.1), p.2 + u p.1 - w (p.1 + v (p.2 + u p.1)))
  invFun q := (q.1 - v (q.2 + w q.1), q.2 + w q.1 - u (q.1 - v (q.2 + w q.1)))
  left_inv p := by simp
  right_inv p := by simp
lemma plane_smooth {u v w : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (planeMap u v w) := by
  let f : P → ℝ := fun p => p.2 + u p.1
  have hf : ContDiff ℝ ∞ f := contDiff_snd.add (hu.comp contDiff_fst)
  let g : P → ℝ := fun p => p.1 + v (f p)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.add (hv.comp hf)
  exact hg.prodMk (hf.sub (hw.comp hg))
lemma plane_inv_smooth {u v w : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (planeMap u v w).symm := by
  let f : P → ℝ := fun p => p.2 + w p.1
  have hf : ContDiff ℝ ∞ f := contDiff_snd.add (hw.comp contDiff_fst)
  let g : P → ℝ := fun p => p.1 - v (f p)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.sub (hv.comp hf)
  exact hg.prodMk (hf.sub (hu.comp hg))
noncomputable def shear (σ τ : ℕ → ℕ) : P ≃ P :=
  planeMap (interp fun n => n) (interp fun n => (σ n : ℝ) - n) (interp fun n => τ n)
lemma plane_translate (σ τ : ℕ → ℕ) {i j : ℕ} (hij : σ i = j) (hji : τ j = i)
    (p : P) (h1 : |p.1-(i : ℝ)| ≤ 1/4) (h2 : |p.2| ≤ 1/4) :
    shear σ τ p = (p.1 + ((j : ℝ) - i), p.2) := by
  change (p.1 + interp _ (p.2 + interp _ p.1), p.2 + interp _ p.1 - interp _ (p.1 + interp _ (p.2 + interp _ p.1))) = _
  rw [interp_eq _ h1]
  have hh : |p.2 + (i : ℝ) - (i : ℝ)| ≤ 1/4 := by simpa using h2
  rw [interp_eq _ hh, hij]
  have hm : p.1 + ((j : ℝ) - i) - j = p.1 - i := by ring
  rw [interp_eq _ (show |p.1 + ((j : ℝ)-i)-j| ≤ 1/4 by rw [hm]; exact h1), hji, add_sub_cancel_right]

def rad (i : ℕ) (w : P) := max |w.1 - (i : ℝ)| |w.2|
def mark {A : Set ℝ} (c : A → ℕ) (d : A) : Set L := {p | p.1 = d.val ∧ rad (c d) p.2 = 1/4}
def good {A : Set ℝ} (c : A → ℕ) : Set L := (⋃ d, mark c d)ᶜ
lemma good_iff {A : Set ℝ} {c : A → ℕ} {p : L} :
    p ∈ good c ↔ ∀ d : A, p.1 = d.val → rad (c d) p.2 ≠ 1/4 := by simp [good, mark]

lemma plane_rad (p : P ≃ P) {i j : ℕ}
    (h : ∀ w : P, |w.1-(i : ℝ)| ≤ 1/4 → |w.2| ≤ 1/4 → p w = (w.1+((j : ℝ)-i),w.2))
    (w : P) : rad j (p w) = 1/4 ↔ rad i w = 1/4 := by
  have hr (v : P) : rad j (v.1+((j:ℝ)-i),v.2) = rad i v := by
    unfold rad
    congr 2 <;> ring
  have hb {k : ℕ} {v : P} (h : rad k v = 1/4) : |v.1-(k : ℝ)| ≤ 1/4 ∧ |v.2| ≤ 1/4 :=
    ⟨(le_max_left _ _).trans_eq h, (le_max_right _ _).trans_eq h⟩
  constructor
  · intro hw
    let v : P := ((p w).1 + ((i:ℝ)-j), (p w).2)
    have hvc : v.1 + ((j:ℝ)-i) = (p w).1 := by dsimp [v]; ring
    have hv : rad i v = 1/4 := by rw [← hr, hvc]; exact hw
    have he : p v = p w := by rw [h v (hb hv).1 (hb hv).2, hvc]
    exact (p.injective he) ▸ hv
  · intro hw
    rw [h w (hb hw).1 (hb hw).2, hr, hw]

lemma changeFibre {A : Set ℝ} {c : A → ℕ} {I J : Opens ℝ} (φ : I ≃ J)
    (hφ : ∀ t : I, (φ t).val ∈ A ↔ t.val ∈ A) (e : P ≃ P)
    (he : ∀ (t : I) (ht : t.val ∈ A) (w : P),
      rad (c ⟨(φ t).val, (hφ t).mpr ht⟩) (e w) = 1/4 ↔ rad (c ⟨t.val, ht⟩) w = 1/4)
    (t : I) (w : P) : ((φ t).val, e w) ∈ good c ↔ (t.val,w) ∈ good c := by
  simp only [good_iff]
  constructor
  · intro h d hd hr
    change t.val = d.val at hd
    have ht : t.val ∈ A := hd ▸ d.property
    exact h ⟨(φ t).val, (hφ t).mpr ht⟩ rfl ((he t ht w).mpr (by
      have hdt : (⟨t.val, ht⟩ : A) = d := Subtype.ext hd
      simpa only [hdt] using hr))
  · intro h d hd hr
    change (φ t).val = d.val at hd
    have ht : t.val ∈ A := (hφ t).mp (hd ▸ d.property)
    have hdt : (⟨(φ t).val, (hφ t).mpr ht⟩ : A) = d := Subtype.ext hd
    exact h ⟨t.val,ht⟩ rfl ((he t ht w).mp (by simpa only [hdt] using hr))

lemma matchCodes {A : Set ℝ} {c : A → ℕ} (hc : Function.Injective c) {I J : Opens ℝ}
    (φ : I ≃ J) (hφ : ∀ t : I, (φ t).val ∈ A ↔ t.val ∈ A) :
    ∃ σ τ : ℕ → ℕ, ∀ (t : I) (ht : t.val ∈ A),
      σ (c ⟨t.val,ht⟩) = c ⟨(φ t).val, (hφ t).mpr ht⟩ ∧
      τ (c ⟨(φ t).val, (hφ t).mpr ht⟩) = c ⟨t.val,ht⟩ := by
  classical
  let T := {t : I // t.val ∈ A}
  let s : T → ℕ := fun t => c ⟨t.val.val, t.property⟩
  let r : T → ℕ := fun t => c ⟨(φ t.val).val, (hφ t.val).mpr t.property⟩
  have hs : Function.Injective s := fun a b hab => Subtype.ext (Subtype.ext (congrArg (Subtype.val : A → ℝ) (hc hab)))
  have hr : Function.Injective r := fun a b hab => Subtype.ext (φ.injective (Subtype.ext (congrArg (Subtype.val : A → ℝ) (hc hab))))
  refine ⟨Function.extend s r (fun _ => 0), Function.extend r s (fun _ => 0), ?_⟩
  intro t ht
  exact ⟨hs.extend_apply r _ ⟨t,ht⟩, hr.extend_apply s _ ⟨t,ht⟩⟩

lemma good_open {A : Set ℝ} {c : A → ℕ} (hc : Function.Injective c) : IsOpen (good c) := by
  change IsOpen (⋃ d, mark c d)ᶜ
  rw [isOpen_compl_iff]
  apply LocallyFinite.isClosed_iUnion
  · intro p
    obtain ⟨N,hN⟩ := exists_nat_gt (p.2.1 + 1)
    let U : Set L := {q | q.2.1 < (N : ℝ) - 1/4}
    have hUo : IsOpen U := isOpen_lt (continuous_fst.comp continuous_snd) continuous_const
    have hUp : p ∈ U := show p.2.1 < (N : ℝ) - 1/4 by linarith
    refine ⟨U, hUo.mem_nhds hUp, ?_⟩
    apply ((Finset.range N).finite_toSet.preimage hc.injOn).subset
    intro d hd
    obtain ⟨q,hqm,hqU⟩ := hd
    have hqU' : q.2.1 < (N : ℝ) - 1/4 := hqU
    have hq' : |q.2.1 - (c d : ℝ)| ≤ (1:ℝ)/4 := (le_max_left _ _).trans_eq hqm.2
    have hle := (abs_le.mp hq').1
    have hh : (c d : ℝ) < N := by linarith
    exact Finset.mem_range.mpr (Nat.cast_lt.mp hh)
  · intro d
    have hr : Continuous (fun p : L => rad (c d) p.2) := by unfold rad; fun_prop
    exact (isClosed_eq continuous_fst continuous_const).inter (isClosed_eq hr continuous_const)

lemma dense_goodbase {A : Set ℝ} (ha : A.Countable) : Dense Aᶜ := by
  haveI : Countable A := ha.to_subtype
  have h : Dense (⋂ d : A, ({d.val} : Set ℝ)ᶜ) :=
    dense_iInter_of_isOpen (fun _ => isOpen_compl_singleton) (fun d => dense_compl_singleton d.val)
  apply h.mono
  intro x hx hxa
  exact (mem_iInter.mp hx ⟨x, hxa⟩) rfl

lemma good_line {A : Set ℝ} (c : A → ℕ) (t : ℝ) : (t, (0, 1)) ∈ good c := by
  apply good_iff.mpr
  intro d hd
  have h : (1 : ℝ) ≤ rad (c d) (0,1) := by simpa [rad] using
    (le_max_right (|(0 : ℝ) - (c d : ℝ)|) |(1:ℝ)|)
  linarith

lemma good_connected {A : Set ℝ} (ha : A.Countable) (c : A → ℕ) : IsConnected (good c) := by
  let W : Set L := univ ×ˢ ({(0,1)} : Set P)
  let F : ↥(Aᶜ) → Set L := fun d => {d.val} ×ˢ univ
  let K : Set L := ⋃ d, W ∪ F d
  have hD := dense_goodbase ha
  haveI : Nonempty ↥(Aᶜ) := hD.nonempty.to_subtype
  have hW : IsConnected W := isConnected_univ.prod isConnected_singleton
  have hK : IsConnected K := by
    apply IsConnected.iUnion_of_reflTransGen
    · intro d
      apply IsConnected.union (⟨(d.val, (0,1)), by simp [W,F]⟩ : (W ∩ F d).Nonempty) hW
      exact isConnected_singleton.prod isConnected_univ
    · intro d e
      apply Relation.ReflTransGen.single
      exact ⟨(0,(0,1)), by simp [W]⟩
  apply hK.subset_closure
  · intro p hp
    obtain ⟨d, hd⟩ := mem_iUnion.mp hp
    rcases hd with hd|hd
    · have hh : p.2 = (0,1) := hd.2
      have he := good_line c p.1
      rwa [← hh] at he
    · have hh : p.1 = d.val := hd.1
      apply good_iff.mpr
      intro a hpa hbad
      exact d.property (show d.val ∈ A by rw [← hh, hpa]; exact a.property)
  · have hdu : Dense ((Aᶜ : Set ℝ) ×ˢ (univ : Set P)) := hD.prod dense_univ
    intro p hp
    apply closure_mono (s := (Aᶜ : Set ℝ) ×ˢ univ) _ (hdu p)
    intro q hq
    exact mem_iUnion.mpr ⟨⟨q.1, hq.1⟩, Or.inr ⟨rfl, mem_univ _⟩⟩

universe u
abbrev G := ULift.{u} (PUnit.{1})
noncomputable def gHomeo : G.{u} ≃ₜ Eucl 0 where
  toEquiv := ⟨fun _ => 0, fun _ => 1, fun _ => Subsingleton.elim _ _, fun x => by ext i; exact Fin.elim0 i⟩
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const
noncomputable def gChart : OpenPartialHomeomorph G.{u} (Eucl 0) := gHomeo.toOpenPartialHomeomorph
lemma gChart_src : gChart.{u}.source = univ := rfl
noncomputable instance : ChartedSpace (Eucl 0) G.{u} := gChart.singletonChartedSpace gChart_src
instance : ContMDiffMul 𝓘(ℝ, Eucl 0) ∞ G.{u} where
  toIsManifold := gChart.isManifold_singleton gChart_src
  contMDiff_mul := by
    convert (contMDiff_const (c := (1 : G.{u}))) using 1
    exact Subsingleton.elim _ _
instance : LieGroup 𝓘(ℝ, Eucl 0) ∞ G.{u} where
  contMDiff_inv := by
    convert (contMDiff_const (c := (1 : G.{u}))) using 1
    exact Subsingleton.elim _ _
instance (M : Type*) : MulAction G.{u} M where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
instance (M : Type*) [TopologicalSpace M] [ChartedSpace (Eucl 3) M] :
    ContMDiffSMul 𝓘(ℝ, Eucl 0) 𝓘(ℝ, Eucl 3) ∞ G.{u} M := ⟨contMDiff_snd⟩
lemma not_pre (M : Type*) (x y : M) (hn : x ≠ y) : ¬MulAction.IsPretransitive G.{u} M := by
  intro hp
  obtain ⟨g,hg⟩ := hp.exists_smul_eq x y
  exact hn hg

abbrev E := Eucl 3
abbrev Ambient := ULift.{u} E
lemma openDown : IsOpenEmbedding (ULift.down : Ambient.{u} → E) :=
  (Homeomorph.ulift : Ambient.{u} ≃ₜ E).isOpenEmbedding
noncomputable def ambientChart := openDown.{u}.toOpenPartialHomeomorph ULift.down
noncomputable instance : ChartedSpace E Ambient.{u} :=
  ambientChart.singletonChartedSpace (by simp [ambientChart])
instance : IsManifold 𝓘(ℝ, E) ∞ Ambient.{u} :=
  ambientChart.isManifold_singleton (by simp [ambientChart])
lemma hDown : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (ULift.down : Ambient.{u} → E) :=
  contMDiff_isOpenEmbedding openDown
lemma hUp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (ULift.up : E → Ambient.{u}) :=
  ContMDiff.of_comp_isOpenEmbedding openDown contMDiff_id
noncomputable def coords : E ≃L[ℝ] L := by
  apply LinearEquiv.toContinuousLinearEquiv
  apply LinearEquiv.ofFinrankEq
  simp [L, P, Module.finrank_prod]
noncomputable def coordH : Ambient.{u} ≃ₜ L := Homeomorph.ulift.trans coords.toHomeomorph
noncomputable def dom (S : Opens L) : Opens Ambient.{u} :=
  ⟨coordH ⁻¹' (S : Set L), S.is_open'.preimage coordH.continuous⟩
noncomputable def cv {S : Opens L} (p : dom.{u} S) := coordH p.val
noncomputable def base {S : Opens L} (p : dom.{u} S) := (cv p).1
lemma cv_smooth (S : Opens L) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,L) ∞ (cv (S := S) : dom.{u} S → L) :=
  (contMDiff_iff_contDiff.mpr coords.contDiff).comp (hDown.comp contMDiff_subtype_val)
lemma base_smooth (S : Opens L) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (base (S := S) : dom.{u} S → ℝ) :=
  (contMDiff_iff_contDiff.mpr contDiff_fst).comp (cv_smooth S)
noncomputable def zone (S : Opens L) (I : Opens ℝ) : Opens (dom.{u} S) :=
  ⟨base ⁻¹' (I : Set ℝ), I.is_open'.preimage (base_smooth S).continuous⟩

noncomputable def point {S : Opens L} (t : ℝ) (w : P) (hw : (t,w) ∈ (S : Set L)) : dom.{u} S :=
  ⟨coordH.symm (t,w), by change coordH (coordH.symm _) ∈ (S : Set L); rwa [coordH.apply_symm_apply]⟩
@[simp] lemma cv_point {S : Opens L} (t : ℝ) (w : P) (hw : (t,w) ∈ (S : Set L)) :
    cv (point.{u} t w hw) = (t,w) := coordH.apply_symm_apply _
@[simp] lemma base_point {S : Opens L} (t : ℝ) (w : P) (hw : (t,w) ∈ (S : Set L)) :
    base (point.{u} t w hw) = t := congrArg Prod.fst (cv_point t w hw)

noncomputable def liftFun {S : Opens L} {I J : Opens ℝ} (φ : I → J) (p : P → P)
    (h : ∀ t : I, ∀ w : P, (t.val,w) ∈ (S : Set L) → ((φ t).val, p w) ∈ (S : Set L)) :
    zone.{u} S I → zone.{u} S J := fun x =>
  let t : I := ⟨base x.val, x.property⟩
  let w := (cv x.val).2
  let y : dom.{u} S := point (φ t).val (p w) (h t w x.val.property)
  ⟨y, by change base y ∈ (J : Set ℝ); simpa [y] using (φ t).property⟩
lemma lift_coord {S : Opens L} {I J : Opens ℝ} (φ : I → J) (p : P → P)
    (h : ∀ t : I, ∀ w : P, (t.val,w) ∈ (S : Set L) → ((φ t).val, p w) ∈ (S : Set L))
    (x : zone.{u} S I) :
    cv (liftFun φ p h x).val = ((φ ⟨base x.val, x.property⟩).val, p (cv x.val).2) :=
  coordH.apply_symm_apply _
lemma lift_pair {S : Opens L} {I J : Opens ℝ} (φ : I ≃ J) (p : P ≃ P)
    (h : ∀ t : I, ∀ w : P, (t.val,w) ∈ (S : Set L) → ((φ t).val, p w) ∈ (S : Set L))
    (hi : ∀ t : J, ∀ w : P, (t.val,w) ∈ (S : Set L) → ((φ.symm t).val, p.symm w) ∈ (S : Set L))
    (x : zone.{u} S I) : liftFun φ.symm p.symm hi (liftFun φ p h x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  apply coordH.injective
  change cv (liftFun φ.symm p.symm hi (liftFun φ p h x)).val = cv x.val
  rw [lift_coord]
  have ht : (⟨base (liftFun φ p h x).val, (liftFun φ p h x).property⟩ : J) = φ ⟨base x.val,x.property⟩ := by
    apply Subtype.ext
    exact congrArg Prod.fst (lift_coord φ p h x)
  rw [ht, lift_coord, φ.symm_apply_apply, p.symm_apply_apply]
  rfl
lemma lift_smooth {S : Opens L} {I J : Opens ℝ} (φ : I → J) (p : P → P)
    (h : ∀ t : I, ∀ w : P, (t.val,w) ∈ (S : Set L) → ((φ t).val, p w) ∈ (S : Set L))
    (hφ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ φ) (hp : ContDiff ℝ ∞ p) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (liftFun.{u} φ p h) := by
  apply (ContMDiff.subtypeVal_comp_iff (zone.{u} S J) _).mp
  apply (ContMDiff.subtypeVal_comp_iff (dom.{u} S) _).mp
  have ht : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun x : zone.{u} S I => (⟨base x.val, x.property⟩ : I)) := by
    apply (ContMDiff.subtypeVal_comp_iff I _).mp
    exact (base_smooth S).comp contMDiff_subtype_val
  have h₁ := contMDiff_subtype_val.comp (hφ.comp ht)
  have h₂ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,P) ∞ (fun x : zone.{u} S I => p (cv x.val).2) :=
    (contMDiff_iff_contDiff.mpr (hp.comp contDiff_snd)).comp ((cv_smooth S).comp contMDiff_subtype_val)
  have h₃ := h₁.prodMk h₂
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h₃
  exact hUp.comp ((contMDiff_iff_contDiff.mpr coords.symm.contDiff).comp h₃)

lemma intervalLift {c : D → ℕ} (hc : Function.Injective c) (S : Opens L) (hs : (S : Set L) = good c)
    (I J : Opens ℝ) (hi : (I : Set ℝ).Nonempty) (hoi : (I : Set ℝ).OrdConnected)
    (hj : (J : Set ℝ).Nonempty) (hoj : (J : Set ℝ).OrdConnected) :
    ∃ Φ : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) (zone.{u} S I) (zone.{u} S J) ∞,
    ∃ φ : Diffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) I J ∞,
      ∀ x : zone.{u} S I, base (Φ x).val = (φ ⟨base x.val,x.property⟩).val := by
  obtain ⟨f,hf⟩ := baseDiffeo I hi hoi
  obtain ⟨g,hg⟩ := baseDiffeo J hj hoj
  let φ := f.trans g.symm
  have hφ (t : I) : (φ t).val ∈ D ↔ t.val ∈ D := by
    rw [← hg (φ t)]
    change g (g.symm (f t)) ∈ D ↔ t.val ∈ D
    rw [g.apply_symm_apply, hf]
  obtain ⟨σ,τ,hστ⟩ := matchCodes hc φ.toEquiv hφ
  let p := shear σ τ
  have he (t : I) (w : P) : ((φ t).val, p w) ∈ (S : Set L) ↔ (t.val,w) ∈ (S : Set L) := by
    rw [hs]
    apply changeFibre φ.toEquiv hφ p _ t w
    intro t ht w
    exact plane_rad p (plane_translate σ τ (hστ t ht).1 (hστ t ht).2) w
  have he' (t : J) (w : P) : (t.val,w) ∈ (S : Set L) → ((φ.symm t).val,p.symm w) ∈ (S : Set L) := by
    intro hw
    apply (he (φ.symm t) (p.symm w)).mp
    rwa [φ.apply_symm_apply, p.apply_symm_apply]
  have hp : ContDiff ℝ ∞ p := plane_smooth (interp_smooth _) (interp_smooth _) (interp_smooth _)
  have hpi : ContDiff ℝ ∞ p.symm := plane_inv_smooth (interp_smooth _) (interp_smooth _) (interp_smooth _)
  let hFor (t : I) (w : P) := (he t w).mpr
  let Φ : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) (zone.{u} S I) (zone.{u} S J) ∞ :=
    ⟨⟨liftFun φ p hFor, liftFun φ.symm p.symm he',
      lift_pair φ.toEquiv p hFor he', lift_pair φ.toEquiv.symm p.symm he' hFor⟩,
      lift_smooth φ p hFor φ.contMDiff hp, lift_smooth φ.symm p.symm he' φ.symm.contMDiff hpi⟩
  exact ⟨Φ, φ, fun x => congrArg Prod.fst (lift_coord φ p hFor x)⟩

lemma noProduct (b : ℝ) (hb : b ∉ D) (c : D → ℕ)
    (S : Opens L) (hs : (S : Set L) = good c)
    {Z : Type*} [TopologicalSpace Z] (e : dom.{u} S ≃ₜ ℝ × Z) (he : ∀ x, (e x).1 = base x) : False := by
  let d : D := ⟨0,zero_mem_D⟩
  have hgood (w : P) : (b,w) ∈ (S : Set L) := by
    rw [hs]
    apply good_iff.mpr
    intro a h hr
    change b = a.val at h
    exact hb (h ▸ a.property)
  let i : P → dom.{u} S := fun w => point b w (hgood w)
  let k : P → dom.{u} S := fun w => e.symm (0, (e (i w)).2)
  have hk : Continuous k := by
    apply e.symm.continuous.comp
    apply continuous_const.prodMk
    apply continuous_snd.comp (e.continuous.comp _)
    apply Continuous.subtype_mk
    exact coordH.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hkt (w : P) : base (k w) = 0 := by
    rw [← he (k w)]
    change (e (e.symm (0, (e (i w)).2))).1 = 0
    rw [e.apply_symm_apply]
  have hsur (x : dom.{u} S) (hx : base x = 0) : ∃ w, k w = x := by
    let y := e.symm (b,(e x).2)
    have hy : base y = b := by
      rw [← he y]
      change (e (e.symm (b,(e x).2))).1 = b
      rw [e.apply_symm_apply]
    have hiy : cv (i (cv y).2) = (b, (cv y).2) := cv_point _ _ _
    have hi : i (cv y).2 = y := by
      apply Subtype.ext
      apply coordH.injective
      change cv (i (cv y).2) = cv y
      rw [hiy, ← hy]
      rfl
    refine ⟨(cv y).2, ?_⟩
    change e.symm (0, (e (i (cv y).2)).2) = x
    rw [hi]
    change e.symm (0, (e (e.symm (b,(e x).2))).2) = x
    rw [e.apply_symm_apply]
    apply e.symm_apply_eq.mpr
    exact Prod.ext ((he x).trans hx).symm rfl
  let R : P → ℝ := fun w => rad (c d) (cv (k w)).2
  have hc : Continuous R := by
    have hv : Continuous (fun w => (cv (k w)).2) :=
      continuous_snd.comp (coordH.continuous.comp (continuous_subtype_val.comp hk))
    exact ((continuous_fst.sub continuous_const).abs.max continuous_snd.abs).comp hv
  have hn (w : P) : R w ≠ 1/4 := by
    have hm : cv (k w) ∈ good c := by rw [← hs]; exact (k w).property
    exact good_iff.mp hm d (hkt w)
  have two : ∀ w : P, rad (c d) w ≠ 1/4 → ∃ v, R v = rad (c d) w := by
    intro w hw
    have hw' : (0,w) ∈ (S : Set L) := by
      rw [hs]
      apply good_iff.mpr
      intro a ha
      have hh : a = d := Subtype.ext ha.symm
      simpa only [hh] using hw
    obtain ⟨v,hv⟩ := hsur (point 0 w hw') (base_point 0 w hw')
    refine ⟨v, ?_⟩
    simp [R, hv]
  obtain ⟨v,hv⟩ := two (c d,0) (by norm_num [rad])
  obtain ⟨w,hw⟩ := two (c d,1) (by norm_num [rad])
  simp [rad] at hv hw
  rcases isPreconnected_univ.mapsTo_Ioi_or_Iio hc.continuousOn (fun w _ => hn w) with H|H
  · have h := H (mem_univ v)
    norm_num [hv] at h
  · have h := H (mem_univ w)
    norm_num [hw] at h

end BundleCounter
open BundleCounter

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352937.main) := by
  intro h
  let c : D → ℕ := @Encodable.encode _ D_countable.toEncodable
  have hc : Function.Injective c := @Encodable.encode_injective _ D_countable.toEncodable
  let S : Opens L := ⟨good c, good_open hc⟩
  have hcS : IsConnected (S : Set L) := good_connected D_countable c
  haveI hconn : ∀ {M : Type*}, M = M → True := fun _ => trivial
  have hConnected : ConnectedSpace (dom S) := isConnected_iff_connectedSpace.mp
    (hcS.preimage_of_isOpenMap coordH.injective coordH.isOpenMap (by simp [coordH.surjective.range_eq]))
  have hn : ¬ MulAction.IsPretransitive G (dom S) :=
    not_pre _ (point 0 (0,1) (good_line c 0)) (point 1 (0,1) (good_line c 1)) (by
      intro hp
      have hzero : (0 : ℝ) = 1 := by simpa using congrArg base hp
      exact zero_ne_one hzero)
  have hh := h (G := G) (M := dom S) (m := 0) (n := 3) (by exact hn)
    base (base_smooth S) (fun _ _ => rfl) (by
      intro I J hi hoi hj hoj
      obtain ⟨Φ,φ,hφ⟩ := intervalLift hc S rfl I J hi hoi hj hoj
      exact ⟨Φ,φ,fun _ _ => rfl,hφ⟩)
  obtain ⟨d, charts, hZ, hemb, e, he, heq⟩ := hh
  obtain ⟨b,hb⟩ := (dense_goodbase D_countable).nonempty
  exact noProduct b hb c S rfl e.toHomeomorph he
