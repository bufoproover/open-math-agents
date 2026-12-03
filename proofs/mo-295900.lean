import OMAStatements.S_mo_295900

namespace OMA.GraphExample
open Set Filter
open scoped ENNReal NNReal Topology

structure Vertex where
  n : ℕ
  flag : Bool
  deriving DecidableEq
abbrev Label := ℕ ⊕ (Vertex × Vertex)
noncomputable def tiny (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
lemma tiny_pos (n : ℕ) : 0 < tiny n := by unfold tiny; positivity
lemma tiny_le (n : ℕ) : tiny n ≤ 1 := by
  unfold tiny
  exact (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2 (by simp)
lemma tiny_small {r : ℝ} (hr : 0 < r) : ∃ n, tiny n < r := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / r)
  refine ⟨n, (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2 ?_⟩
  nlinarith [(div_lt_iff₀ hr).1 hn]
noncomputable def len : Label → ℝ
  | .inl n => tiny n
  | .inr _ => 1
lemma len_pos (i : Label) : 0 < len i := by cases i <;> simp [len, tiny_pos]

structure Data (V : Type) [MetricSpace V] where
  step : Label → V ≃ V
  bound : ∀ v i, dist v (step i v) ≤ len i

noncomputable def vd (v w : Vertex) : ℝ := if v = w then 0 else if v.n = w.n then tiny v.n else 1
lemma vd_nonneg (v w : Vertex) : 0 ≤ vd v w := by
  unfold vd; split_ifs <;> first | positivity | exact (tiny_pos _).le
lemma vd_le (v w : Vertex) : vd v w ≤ 1 := by
  unfold vd; split_ifs <;> first | exact tiny_le _ | norm_num
lemma vd_diff {v w : Vertex} (h : v ≠ w) : tiny v.n ≤ vd v w := by
  simp only [vd, if_neg h]; split_ifs <;> first | exact tiny_le _ | rfl
lemma vd_far {v w : Vertex} (h : v.n ≠ w.n) : vd v w = 1 := by
  have hvw : v ≠ w := fun k => h (congrArg Vertex.n k)
  simp [vd, h, hvw]
noncomputable instance : MetricSpace Vertex where
  dist := vd
  dist_self v := by simp [vd]
  dist_comm v w := by
    by_cases h : v = w
    · subst w; rfl
    by_cases h' : v.n = w.n
    · simp only [vd, if_neg h, if_neg (Ne.symm h), h', if_true]
    · rw [vd_far h', vd_far (Ne.symm h')]
  dist_triangle v w z := by
    by_cases h : v = w
    · subst w; simp [vd]
    by_cases h' : w = z
    · subst z; simp [vd]
    by_cases hvw : v.n = w.n
    · by_cases hwz : w.n = z.n
      · have H : vd v z ≤ tiny v.n := by
          simp only [vd, hvw.trans hwz, if_true]; split_ifs <;> first | exact (tiny_pos _).le | rfl
        linarith [vd_diff h, H, vd_nonneg w z]
      · linarith [vd_far hwz, vd_le v z, vd_nonneg v w]
    · linarith [vd_far hvw, vd_le v z, vd_nonneg w z]
  eq_of_dist_eq_zero {v w} h := by
    by_contra hne; change vd v w = 0 at h
    linarith [vd_diff hne, tiny_pos v.n]

lemma vertex_complete : CompleteSpace Vertex := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf 1 zero_lt_one
  obtain ⟨K,hK⟩ := Metric.cauchySeq_iff.mp hf (tiny (f N).n) (tiny_pos _)
  let M := max N K
  have heq (j : ℕ) (hj : M ≤ j) : f j = f M := by
    have hs : (f M).n = (f N).n := by
      by_contra hn
      have h := hN M (le_max_left _ _) N le_rfl
      change vd (f M) (f N) < 1 at h
      rw [vd_far hn] at h
      exact (lt_irrefl _ h)
    by_contra hne
    have h := hK M (le_max_right _ _) j ((le_max_right N K).trans hj)
    change vd (f M) (f j) < tiny (f N).n at h
    rw [← hs] at h
    exact (not_lt_of_ge (vd_diff (Ne.symm hne))) h
  exact ⟨f M, tendsto_const_nhds.congr' ((eventually_ge_atTop M).mono fun j hj => (heq j hj).symm)⟩

noncomputable def toggle (i : Label) : Vertex ≃ Vertex := by
  cases i with
  | inl n => exact Equiv.swap ⟨n, false⟩ ⟨n, true⟩
  | inr v => exact Equiv.swap v.1 v.2
noncomputable def total : Data Vertex where
  step := toggle
  bound v i := by
    cases i with
    | inl n =>
      change vd v (Equiv.swap ⟨n, false⟩ ⟨n, true⟩ v) ≤ tiny n
      by_cases h : v = ⟨n, false⟩
      · subst v; simp [vd]
      by_cases h' : v = ⟨n, true⟩
      · subst v; simp [vd]
      rw [Equiv.swap_apply_of_ne_of_ne h h']; simpa [vd] using (tiny_pos n).le
    | inr p => exact vd_le ..
noncomputable def base : Data Unit := ⟨fun _ => Equiv.refl _, fun v i => by simp [(len_pos i).le]⟩
lemma vertex_edge (v w : Vertex) (h : v ≠ w) : ∃ i, total.step i v = w ∧ len i = dist v w := by
  by_cases hn : v.n = w.n
  · refine ⟨.inl v.n, ?_, by change tiny v.n = vd v w; simp [vd,h,hn]⟩
    rcases v with ⟨n,b⟩
    rcases w with ⟨m,c⟩
    change n = m at hn
    subst m
    cases b <;> cases c <;> simp_all [total, toggle]
  · exact ⟨.inr (v,w), Equiv.swap_apply_left .., (vd_far hn).symm⟩

structure Raw {V : Type} [MetricSpace V] (g : Data V) where
  edge : V × Label
  t : ℝ
  lo : 0 ≤ t
  hi : t ≤ len edge.2

section
variable {V : Type} [MetricSpace V] {g : Data V}
namespace Raw

def anchor (x : Raw g) (b : Bool) : V := if b then g.step x.edge.2 x.edge.1 else x.edge.1
noncomputable def cost (x : Raw g) (b : Bool) : ℝ := if b then len x.edge.2 - x.t else x.t
lemma cost_nonneg (x : Raw g) (b : Bool) : 0 ≤ x.cost b := by
  cases b
  · exact x.lo
  · exact sub_nonneg.mpr x.hi
lemma cost_sum (x : Raw g) {a b : Bool} (h : a ≠ b) : x.cost a + x.cost b = len x.edge.2 := by
  cases a <;> cases b <;> simp_all [cost]
lemma anchor_bound (x : Raw g) (a b : Bool) : dist (x.anchor a) (x.anchor b) ≤ x.cost a + x.cost b := by
  cases a <;> cases b
  · simpa using add_nonneg (x.cost_nonneg false) (x.cost_nonneg false)
  · simpa [anchor, cost] using g.bound x.edge.1 x.edge.2
  · simpa [anchor, cost, dist_comm, add_comm] using g.bound x.edge.1 x.edge.2
  · simpa using add_nonneg (x.cost_nonneg true) (x.cost_nonneg true)
lemma anchor_eq {x y : Raw g} (h : x.edge = y.edge) (b : Bool) : x.anchor b = y.anchor b := by simp [anchor, h]
lemma cost_diff {x y : Raw g} (h : x.edge.2 = y.edge.2) (b : Bool) : x.cost b ≤ |x.t - y.t| + y.cost b := by
  cases b <;> simp [cost, h] <;> linarith [le_abs_self (x.t - y.t), neg_le_abs (x.t - y.t)]
lemma cost_le {x y : Raw g} (h : x.edge = y.edge) (b : Bool) : x.cost b ≤ |x.t - y.t| + y.cost b :=
  cost_diff (congrArg Prod.snd h) b

noncomputable def via (x y : Raw g) (a b : Bool) : ℝ := x.cost a + dist (x.anchor a) (y.anchor b) + y.cost b
lemma via_nonneg (x y : Raw g) (a b : Bool) : 0 ≤ via x y a b := by
  unfold via; linarith [x.cost_nonneg a, y.cost_nonneg b, dist_nonneg (x := x.anchor a) (y := y.anchor b)]
noncomputable def cross (x y : Raw g) : ℝ := min (min (via x y false false) (via x y false true)) (min (via x y true false) (via x y true true))
noncomputable def D (x y : Raw g) : ℝ := by
  classical
  exact if x.edge = y.edge then min |x.t - y.t| (cross x y) else cross x y
lemma D_via (x y : Raw g) (a b : Bool) : D x y ≤ via x y a b := by
  have hc : cross x y ≤ via x y a b := by cases a <;> cases b <;> simp [cross]
  unfold D; split <;> (first | exact (min_le_right _ _).trans hc | exact hc)
lemma D_dir {x y : Raw g} (h : x.edge = y.edge) : D x y ≤ |x.t - y.t| := by
  classical
  simpa [D, h] using min_le_left (|x.t - y.t|) (cross x y)
lemma D_cases (x y : Raw g) : (∃ a b, D x y = via x y a b) ∨ (x.edge = y.edge ∧ D x y = |x.t - y.t|) := by
  have hc : ∃ a b, cross x y = via x y a b := by
    unfold cross
    rcases min_choice (min (via x y false false) (via x y false true)) (min (via x y true false) (via x y true true)) with h | h <;> rw [h]
    · rcases min_choice (via x y false false) (via x y false true) with h | h
      · exact ⟨false, false, h⟩
      · exact ⟨false, true, h⟩
    · rcases min_choice (via x y true false) (via x y true true) with h | h
      · exact ⟨true, false, h⟩
      · exact ⟨true, true, h⟩
  unfold D
  split
  · rename_i h
    rcases min_choice (|x.t - y.t|) (cross x y) with he | he
    · exact Or.inr ⟨h, he⟩
    · exact Or.inl (by rwa [he])
  · exact Or.inl hc
lemma D_nonneg (x y : Raw g) : 0 ≤ D x y := by
  rcases D_cases x y with ⟨a,b,h⟩ | ⟨_,h⟩ <;> rw [h]
  · exact via_nonneg ..
  · exact abs_nonneg _
lemma D_self (x : Raw g) : D x x = 0 := by
  have h := D_dir (x := x) (y := x) rfl
  simp at h
  exact le_antisymm h (D_nonneg ..)
lemma D_symm_le (x y : Raw g) : D x y ≤ D y x := by
  rcases D_cases y x with ⟨a,b,h⟩ | ⟨he,h⟩
  · rw [h]; refine (D_via x y b a).trans_eq ?_
    simp only [via, dist_comm (x.anchor b) (y.anchor a)]; ring
  · rw [h, abs_sub_comm]; exact D_dir he.symm
lemma D_triangle (x y z : Raw g) : D x z ≤ D x y + D y z := by
  rcases D_cases x y with ⟨a,b,h⟩ | ⟨he,h⟩ <;> rcases D_cases y z with ⟨c,d,k⟩ | ⟨ke,k⟩ <;> rw [h,k]
  · refine (D_via x z a d).trans ?_
    unfold via
    linarith [dist_triangle (x.anchor a) (y.anchor b) (z.anchor d), dist_triangle (y.anchor b) (y.anchor c) (z.anchor d), y.anchor_bound b c]
  · refine (D_via x z a b).trans ?_
    simp only [via, ← anchor_eq ke b]
    linarith [cost_le ke.symm b, abs_sub_comm z.t y.t]
  · refine (D_via x z c d).trans ?_
    simp only [via, anchor_eq he c]
    linarith [cost_le he c]
  · exact (D_dir (he.trans ke)).trans (abs_sub_le _ _ _)
lemma D_near_edge {x y : Raw g} {r : ℝ} (hx : ∀ b, r ≤ x.cost b) (h : x.D y < r) :
    x.edge = y.edge ∧ |x.t - y.t| < r := by
  rcases D_cases x y with ⟨a,b,hh⟩ | ⟨he,hh⟩
  · rw [hh, via] at h
    linarith [hx a, y.cost_nonneg b, dist_nonneg (x := x.anchor a) (y := y.anchor b)]
  · exact ⟨he, hh ▸ h⟩

noncomputable instance : PseudoMetricSpace (Raw g) where
  dist := D
  dist_self := D_self
  dist_comm x y := le_antisymm (D_symm_le x y) (D_symm_le y x)
  dist_triangle := D_triangle
end Raw

abbrev Space (g : Data V) := SeparationQuotient (Raw g)
noncomputable def mk (x : Raw g) : Space g := SeparationQuotient.mk x
lemma mk_surj : Function.Surjective (@mk V _ g) := SeparationQuotient.surjective_mk
@[simp] lemma dist_mk (x y : Raw g) : dist (mk x) (mk y) = x.D y := SeparationQuotient.dist_mk x y

def edgePt (e : V × Label) (t : Icc (0:ℝ) (len e.2)) : Raw g := ⟨e, t, t.2.1, t.2.2⟩
noncomputable def endPt (e : V × Label) (b : Bool) : Raw g :=
  edgePt e (if b then ⟨len e.2, (len_pos _).le, le_rfl⟩ else ⟨0, le_rfl, (len_pos _).le⟩)
noncomputable def boot (v : V) : Raw g := endPt (v, .inl 0) false
noncomputable def vert (v : V) : Space g := mk (boot v)
@[simp] lemma end_cost (e : V × Label) (b : Bool) : (endPt (g := g) e b).cost b = 0 := by cases b <;> simp [endPt, edgePt, Raw.cost]
@[simp] lemma end_anchor (e : V × Label) (a b : Bool) : (endPt (g := g) e a).anchor b = (if b then g.step e.2 e.1 else e.1) := by cases a <;> cases b <;> rfl
@[simp] lemma boot_cost (v : V) : (boot (g := g) v).cost false = 0 := end_cost ..
@[simp] lemma boot_anchor (v : V) : (boot (g := g) v).anchor false = v := rfl
lemma end_eq_vert (e : V × Label) (b : Bool) : mk (endPt (g := g) e b) = vert (if b then g.step e.2 e.1 else e.1) := by
  apply dist_le_zero.mp
  rw [vert, dist_mk]
  simpa only [Raw.via, end_cost, end_anchor, boot_anchor, boot_cost, dist_self, add_zero] using Raw.D_via (endPt (g := g) e b) (boot (if b then g.step e.2 e.1 else e.1)) b false

lemma to_vert_le (x : Raw g) (v : V) (a : Bool) : dist (mk x) (vert (g := g) v) ≤ x.cost a + dist (x.anchor a) v := by
  rw [vert, dist_mk]
  simpa only [Raw.via, boot_anchor, boot_cost, add_zero] using Raw.D_via x (boot v) a false
lemma to_vert_exists (x : Raw g) (v : V) : ∃ a, dist (mk x) (vert (g := g) v) = x.cost a + dist (x.anchor a) v := by
  rw [vert, dist_mk]
  rcases Raw.D_cases x (boot v) with ⟨a,b,h⟩ | ⟨he,h⟩
  · refine ⟨a, le_antisymm (by simpa only [vert, dist_mk] using to_vert_le x v a) ?_⟩
    rw [h, Raw.via]
    have H := (boot (g := g) v).anchor_bound b false
    simp only [boot_anchor, boot_cost, add_zero] at H
    linarith [dist_triangle (x.anchor a) ((boot (g := g) v).anchor b) v]
  · refine ⟨false, ?_⟩
    have he' : x.anchor false = v := (Raw.anchor_eq he false).trans (boot_anchor v)
    rw [h, he', dist_self, add_zero]
    change |x.t - 0| = x.t
    simpa using abs_of_nonneg x.lo
@[simp] lemma dist_vert (v w : V) : dist (vert (g := g) v) (vert w) = dist v w := by
  obtain ⟨a,h⟩ := to_vert_exists (boot (g := g) v) w
  change dist (vert (g := g) v) (vert w) = _ at h
  refine le_antisymm (by simpa only [vert, boot_anchor, boot_cost, zero_add] using to_vert_le (boot (g := g) v) w false) ?_
  rw [h]
  have H := (boot (g := g) v).anchor_bound false a
  simp only [boot_cost, zero_add, boot_anchor] at H
  linarith [dist_triangle v ((boot (g := g) v).anchor a) w]
lemma raw_eq_end (x : Raw g) (a : Bool) (h : x.cost a = 0) : mk x = vert (x.anchor a) := by
  apply dist_le_zero.mp
  simpa only [h, dist_self, add_zero] using to_vert_le x (x.anchor a) a

lemma edge_lip (e : V × Label) : LipschitzWith 1 (fun t : Icc (0:ℝ) (len e.2) => mk (edgePt (g := g) e t)) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [NNReal.coe_one, one_mul, dist_mk]
  exact Raw.D_dir rfl

lemma complete_graph [CompleteSpace V] : CompleteSpace (Space g) := by
  classical
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  choose x hx using fun n => mk_surj (g := g) (u n)
  let b (n : ℕ) : Bool := if (x n).cost false ≤ (x n).cost true then false else true
  have hb (n : ℕ) (a : Bool) : (x n).cost (b n) ≤ (x n).cost a := by cases a <;> unfold b <;> split_ifs <;> first | rfl | assumption | exact le_of_not_ge (by assumption)
  by_cases h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (x n).cost (b n) < ε
  · let v (n : ℕ) := (x n).anchor (b n)
    have hv (n : ℕ) : dist (u n) (vert (g := g) (v n)) ≤ (x n).cost (b n) := by
      rw [← hx n]
      simpa only [v, dist_self, add_zero] using to_vert_le (x n) (v n) (b n)
    have hvc : CauchySeq v := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu (ε/3) (by positivity)
      obtain ⟨K,hK⟩ := eventually_atTop.mp (h (ε/3) (by positivity))
      refine ⟨max N K, fun i hi j hj => ?_⟩
      have H := hN i ((le_max_left _ _).trans hi) j ((le_max_left _ _).trans hj)
      have H' := dist_triangle (vert (g := g) (v i)) (u i) (vert (v j))
      rw [dist_vert, dist_comm (vert (v i)) (u i)] at H'
      linarith [hv i, hv j, dist_triangle (u i) (u j) (vert (g := g) (v j)), hK i ((le_max_right _ _).trans hi), hK j ((le_max_right _ _).trans hj)]
    obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hvc
    refine ⟨vert w, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hw (ε/2) (by positivity)
    obtain ⟨K,hK⟩ := eventually_atTop.mp (h (ε/2) (by positivity))
    refine ⟨max N K, fun j hj => ?_⟩
    have H := dist_triangle (u j) (vert (g := g) (v j)) (vert w)
    rw [dist_vert] at H
    linarith [hv j, hN j ((le_max_left _ _).trans hj), hK j ((le_max_right _ _).trans hj)]
  · push Not at h
    obtain ⟨ε,hε,h⟩ := h
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    obtain ⟨k,hk,hk'⟩ := frequently_atTop.mp h N
    let e := (x k).edge
    have he (j : ℕ) (hj : N ≤ j) : (x j).edge = e := by
      have H := hN k hk j hj
      rw [← hx k, ← hx j, dist_mk] at H
      exact (Raw.D_near_edge (fun b => hk'.trans (hb k b)) H).1.symm
    have hC : IsCompact (range (fun t : Icc (0:ℝ) (len e.2) => mk (edgePt (g := g) e t))) := isCompact_range (edge_lip e).continuous
    have hmem (j : ℕ) (hj : N ≤ j) : u j ∈ range (fun t : Icc (0:ℝ) (len e.2) => mk (edgePt (g := g) e t)) := by
      let t : Icc (0:ℝ) (len e.2) := ⟨(x j).t, (x j).lo, by simpa only [← he j hj] using (x j).hi⟩
      refine ⟨t, ?_⟩
      rw [← hx j]
      apply dist_le_zero.mp
      rw [dist_mk]
      have H := Raw.D_dir (x := edgePt (g := g) e t) (y := x j) (he j hj).symm
      simpa [edgePt, t] using H
    obtain ⟨w,_,hw⟩ := hC.isComplete (map u atTop) hu (le_principal_iff.mpr (eventually_atTop.mpr ⟨N,hmem⟩))
    exact ⟨w,hw⟩
end

section
variable {X : Type} [MetricSpace X]
noncomputable def plen {x y : X} (p : Path x y) := eVariationOn p.extend (Icc (0 : ℝ) 1)
lemma plen_trans {x y z : X} (p : Path x y) (q : Path y z) : plen (p.trans q) ≤ plen p + plen q := by
  unfold plen
  have H := eVariationOn.Icc_add_Icc (s := univ) (p.trans q).extend (show (0:ℝ) ≤ 1/2 by norm_num) (show (1:ℝ)/2 ≤ 1 by norm_num) (mem_univ _)
  simp only [univ_inter] at H
  rw [← H]
  apply add_le_add
  · rw [eVariationOn.eq_of_eqOn (fun _ ht => Path.extend_trans_of_le_half p q ht.2)]
    exact eVariationOn.comp_le_of_monotoneOn p.extend (fun t : ℝ => 2*t) (by intro s _ t _ h; linarith) (by intro s hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  · rw [eVariationOn.eq_of_eqOn (fun _ ht => Path.extend_trans_of_half_le p q ht.1)]
    exact eVariationOn.comp_le_of_monotoneOn q.extend (fun t : ℝ => 2*t-1) (by intro s _ t _ h; linarith) (by intro s hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
lemma plen_le {x y : X} (p : Path x y) (K : ℝ≥0) (h : LipschitzWith K p) : plen p ≤ (K : ℝ≥0∞) := by
  have hp : LipschitzOnWith K p.extend (Icc (0 : ℝ) 1) := by
    intro s hs t ht
    rw [Path.extend_apply p hs, Path.extend_apply p ht]
    exact h (⟨s, hs⟩ : unitInterval) (⟨t, ht⟩ : unitInterval)
  have H := hp.comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) 1) (mapsTo_id _)
  simpa [plen, eVariationOn_id_Icc] using H
lemma plen_refl (x : X) : plen (Path.refl x) = 0 := by
  apply le_antisymm _ bot_le
  exact plen_le (Path.refl x) 0 (LipschitzWith.of_dist_le_mul (by intro a b; simp))
end

section
variable {V : Type} [MetricSpace V] {g : Data V}
lemma edge_path (e : V × Label) (s t : Icc (0:ℝ) (len e.2)) :
    ∃ p : Path (mk (edgePt (g := g) e s)) (mk (edgePt (g := g) e t)), plen p ≤ ENNReal.ofReal |(s:ℝ) - t| := by
  let line (u : unitInterval) : Icc (0:ℝ) (len e.2) :=
    ⟨(s:ℝ) + (t-s) * (u:ℝ), by
      constructor
      · nlinarith [s.2.1, t.2.1, u.2.1, u.2.2, mul_nonneg s.2.1 (sub_nonneg.mpr u.2.2), mul_nonneg t.2.1 u.2.1]
      · nlinarith [mul_nonneg (sub_nonneg.mpr s.2.2) (sub_nonneg.mpr u.2.2), mul_nonneg (sub_nonneg.mpr t.2.2) u.2.1]⟩
  have hl : LipschitzWith (Real.toNNReal |(s:ℝ) - t|) line := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    change |((s:ℝ) + (t-s)*(u:ℝ))-((s:ℝ)+(t-s)*(v:ℝ))| ≤ (Real.toNNReal |(s:ℝ)-t| : ℝ) * |(u:ℝ)-v|
    rw [Real.coe_toNNReal _ (abs_nonneg _), ← abs_sub_comm (t:ℝ) s, ← abs_mul]
    ring_nf
    rfl
  have lg := edge_lip (g := g) e
  let p : Path (mk (edgePt (g := g) e s)) (mk (edgePt (g := g) e t)) :=
    { toFun := fun u => mk (edgePt e (line u))
      continuous_toFun := (lg.comp hl).continuous
      source' := by congr 2; ext; simp [line]
      target' := by congr 2; ext; simp [line] }
  have hp : LipschitzWith (Real.toNNReal |(s:ℝ)-t|) p := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    change dist (mk (edgePt (g := g) e (line u))) (mk (edgePt e (line v))) ≤ _
    have H := lg.dist_le_mul (line u) (line v)
    rw [NNReal.coe_one, one_mul] at H
    exact H.trans (hl.dist_le_mul u v)
  exact ⟨p, plen_le p _ hp⟩
lemma raw_path {x y : Raw g} (h : x.edge = y.edge) : ∃ p : Path (mk x) (mk y), plen p ≤ ENNReal.ofReal |x.t-y.t| := by
  rcases x with ⟨e,s,hs,hs'⟩
  rcases y with ⟨f,t,ht,ht'⟩
  change e = f at h
  subst f
  exact edge_path (g := g) e ⟨s,hs,hs'⟩ ⟨t,ht,ht'⟩
lemma anchor_path (x : Raw g) (a : Bool) : ∃ p : Path (mk x) (vert (x.anchor a)), plen p ≤ ENNReal.ofReal (x.cost a) := by
  have H := raw_path (x := x) (y := endPt x.edge a) (by cases a <;> rfl)
  rw [end_eq_vert] at H
  change ∃ p : Path (mk x) (vert (x.anchor a)), plen p ≤ _ at H
  cases a
  · simpa [endPt, edgePt, Raw.cost, abs_of_nonneg x.lo] using H
  · simpa [endPt, edgePt, Raw.cost, abs_of_nonpos (sub_nonpos.mpr x.hi), neg_sub] using H
lemma anchor_path_rev (x : Raw g) (a : Bool) : ∃ p : Path (vert (x.anchor a)) (mk x), plen p ≤ ENNReal.ofReal (x.cost a) := by
  have H := raw_path (x := endPt x.edge a) (y := x) (by cases a <;> rfl)
  rw [end_eq_vert, abs_sub_comm] at H
  change ∃ p : Path (vert (x.anchor a)) (mk x), plen p ≤ _ at H
  cases a
  · simpa [endPt, edgePt, Raw.cost, abs_of_nonneg x.lo] using H
  · simpa [endPt, edgePt, Raw.cost, abs_of_nonpos (sub_nonpos.mpr x.hi), neg_sub] using H
lemma whole_edge (v : V) (i : Label) : ∃ p : Path (vert (g := g) v) (vert (g.step i v)), plen p ≤ ENNReal.ofReal (len i) := by
  have H := raw_path (x := endPt (g := g) (v,i) false) (y := endPt (g := g) (v,i) true) rfl
  rw [end_eq_vert, end_eq_vert] at H
  simpa [endPt, edgePt, abs_of_nonneg (len_pos i).le, abs_neg] using H
lemma graph_length (hv : ∀ v w : V, ∃ p : Path (vert (g := g) v) (vert w), plen p ≤ ENNReal.ofReal (dist v w)) :
    OMA.S_mo_295900.IsLengthSpace (Space g) := by
  intro X Y ε hε
  obtain ⟨x,rfl⟩ := mk_surj (g := g) X
  obtain ⟨y,rfl⟩ := mk_surj (g := g) Y
  suffices ∃ p : Path (mk x) (mk y), plen p ≤ ENNReal.ofReal (x.D y) by
    obtain ⟨p,hp⟩ := this
    refine ⟨p,hp.trans_lt ?_⟩
    rw [edist_dist, dist_mk, ← ENNReal.ofReal_add (Raw.D_nonneg ..) hε.le]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith [Raw.D_nonneg x y]) |>.mpr (by linarith)
  rcases Raw.D_cases x y with ⟨a,b,h⟩ | ⟨he,h⟩
  · obtain ⟨p,hp⟩ := anchor_path x a
    obtain ⟨q,hq⟩ := hv (x.anchor a) (y.anchor b)
    obtain ⟨r,hr⟩ := anchor_path_rev y b
    refine ⟨(p.trans q).trans r, (plen_trans ..).trans (add_le_add ((plen_trans ..).trans (add_le_add hp hq)) hr) |>.trans_eq ?_⟩
    rw [h, Raw.via, ENNReal.ofReal_add (add_nonneg (x.cost_nonneg a) dist_nonneg) (y.cost_nonneg b), ENNReal.ofReal_add (x.cost_nonneg a) dist_nonneg]
  · rw [h]; exact raw_path he
end

section
variable {V : Type} [MetricSpace V] {g : Data V}
def forget (x : Raw g) : Raw base := ⟨((),x.edge.2), x.t, x.lo, x.hi⟩
@[simp] lemma forget_cost (x : Raw g) (a : Bool) : (forget x).cost a = x.cost a := by cases a <;> rfl
@[simp] lemma forget_via (x y : Raw g) (a b : Bool) : (forget x).via (forget y) a b = x.cost a + y.cost b := by
  simp [Raw.via, Subsingleton.elim (forget x |>.anchor a) (forget y |>.anchor b)]
lemma forget_dist (x y : Raw g) : (forget x).D (forget y) ≤ x.D y := by
  rcases Raw.D_cases x y with ⟨a,b,h⟩ | ⟨he,h⟩
  · rw [h]; refine (Raw.D_via _ _ a b).trans ?_
    rw [forget_via, Raw.via]; linarith [dist_nonneg (x := x.anchor a) (y := y.anchor b)]
  · rw [h]; exact Raw.D_dir (congrArg (fun p : V × Label => ((), p.2)) he)
lemma forget_lip : LipschitzWith 1 (@forget V _ g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul]
  exact forget_dist x y
noncomputable def proj : Space g → Space base := SeparationQuotient.map forget
@[simp] lemma proj_mk (x : Raw g) : proj (mk x) = mk (forget x) := SeparationQuotient.map_mk forget_lip.uniformContinuous x
@[simp] lemma proj_vert (v : V) : proj (vert (g := g) v) = vert (g := base) () := by rw [vert,proj_mk]; rfl
lemma proj_dist (x y : Space g) : dist (proj x) (proj y) ≤ dist x y := by
  obtain ⟨x,rfl⟩ := mk_surj x
  obtain ⟨y,rfl⟩ := mk_surj y
  simpa only [proj_mk,dist_mk] using forget_dist x y
noncomputable def pull (y : Raw base) (v : V) (a : Bool) : Raw g :=
  ⟨(if a then (g.step y.edge.2).symm v else v, y.edge.2), y.t, y.lo, y.hi⟩
@[simp] lemma forget_pull (y : Raw base) (v : V) (a : Bool) : forget (pull (g := g) y v a) = y := by
  rcases y with ⟨⟨⟨⟩,i⟩,t,h,k⟩; rfl
@[simp] lemma pull_cost (y : Raw base) (v : V) (a b : Bool) : (pull (g := g) y v a).cost b = y.cost b := by cases b <;> rfl
@[simp] lemma pull_anchor (y : Raw base) (v : V) (a : Bool) : (pull (g := g) y v a).anchor a = v := by cases a <;> simp [pull, Raw.anchor]

lemma ball_image (p : Space g) (r : ℝ)
    (h : ∀ y ∈ Metric.ball (proj p) r, ∃ x ∈ Metric.ball p r, proj x = y) :
    proj '' Metric.ball p r = Metric.ball (proj p) r := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (proj_dist x p).trans_lt hx
  · exact h
lemma ball_chart {p : Space g} {r : ℝ} (hr : 0 < r)
    (hi : proj '' Metric.ball p r = Metric.ball (proj p) r)
    (hh : ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r, dist x y ≤ dist (proj x) (proj y)) :
    ∃ U : Set (Space g), IsOpen U ∧ p ∈ U ∧ IsOpen (proj '' U) ∧ Isometry (fun u : U => proj u.val) := by
  refine ⟨Metric.ball p r, Metric.isOpen_ball, Metric.mem_ball_self hr, hi ▸ ?_, Isometry.of_dist_eq ?_⟩
  · exact Metric.isOpen_ball
  · intro x y
    change dist (proj x.val) (proj y.val) = dist x.val y.val
    exact le_antisymm (proj_dist x.val y.val) (hh x.val x.2 y.val y.2)

lemma interior_chart (p : Raw g) (h : ∀ a, 0 < p.cost a) :
    ∃ U : Set (Space g), IsOpen U ∧ mk p ∈ U ∧ IsOpen (proj '' U) ∧ Isometry (fun u : U => proj u.val) := by
  let r := min (p.cost false) (p.cost true) / 4
  have hr : 0 < r := div_pos (lt_min (h false) (h true)) (by norm_num)
  have hcost (b : Bool) : 4 * r ≤ p.cost b := by
    dsimp only [r]
    cases b
    · linarith [min_le_left (p.cost false) (p.cost true)]
    · linarith [min_le_right (p.cost false) (p.cost true)]
  have near (x : Raw g) (hx : x.D p < r) : p.edge = x.edge ∧ |p.t - x.t| < r :=
    Raw.D_near_edge (fun b => by linarith [hcost b]) ((Raw.D_symm_le p x).trans_lt hx)
  apply ball_chart hr (ball_image (mk p) r ?_)
  · intro X hx Y hy
    obtain ⟨x,rfl⟩ := mk_surj X
    obtain ⟨y,rfl⟩ := mk_surj Y
    change dist (mk x) (mk p) < r at hx
    change dist (mk y) (mk p) < r at hy
    rw [dist_mk] at hx hy
    obtain ⟨hex,htx⟩ := near x hx
    obtain ⟨hey,_⟩ := near y hy
    simp only [proj_mk, dist_mk]
    have hd : (forget x).D (forget y) < 2*r := by
      linarith [forget_dist x y, Raw.D_triangle x p y, Raw.D_symm_le p y]
    rcases Raw.D_cases (forget x) (forget y) with ⟨a,b,k⟩ | ⟨_,k⟩
    · rw [k,forget_via] at hd
      have H := Raw.cost_le hex a
      linarith [hcost a,y.cost_nonneg b]
    · rw [k]; exact Raw.D_dir (hex.symm.trans hey)
  · intro Y hY
    obtain ⟨y,rfl⟩ := mk_surj Y
    change dist (mk y) (proj (mk p)) < r at hY
    rw [proj_mk,dist_mk] at hY
    obtain ⟨he,ht⟩ := Raw.D_near_edge (x := forget p) (y := y) (fun b => by rw [forget_cost]; linarith [hcost b]) ((Raw.D_symm_le _ _).trans_lt hY)
    have he' : (pull (g := g) y p.edge.1 false).edge = p.edge := Prod.ext rfl (congrArg (fun e : Unit × Label => e.2) he).symm
    refine ⟨mk (pull (g := g) y p.edge.1 false), ?_, by simp⟩
    change dist (mk (pull (g := g) y p.edge.1 false)) (mk p) < r
    rw [dist_mk]
    exact (Raw.D_dir he').trans_lt (by simpa [pull, forget, abs_sub_comm] using ht)

lemma vertex_chart (v : V) (R : ℝ) (hR : 0 < R) (hsep : ∀ w, w ≠ v → R ≤ dist w v) :
    ∃ U : Set (Space g), IsOpen U ∧ vert (g := g) v ∈ U ∧ IsOpen (proj '' U) ∧ Isometry (fun u : U => proj u.val) := by
  let r := R/5
  have hr : 0 < r := by dsimp [r]; positivity
  have close (x : Raw g) (hx : dist (mk x) (vert (g := g) v) < r) : ∃ a, x.anchor a = v ∧ x.cost a < r := by
    obtain ⟨a,ha⟩ := to_vert_exists x v
    rw [ha] at hx
    refine ⟨a, ?_, by linarith [dist_nonneg (x := x.anchor a) (y := v)]⟩
    by_contra hn
    linarith [hsep _ hn, x.cost_nonneg a, show 5*r = R by dsimp [r]; ring]
  have long (x : Raw g) (a b : Bool) (ha : x.anchor a = v) (hb : x.anchor b ≠ v) : R ≤ len x.edge.2 := by
    have hab : b ≠ a := fun e => hb (e.symm ▸ ha)
    have H := x.anchor_bound b a
    rw [ha, x.cost_sum hab] at H
    exact (hsep _ hb).trans H
  have short (x : Raw g) (a b : Bool) (ha : x.anchor a = v) (hua : x.cost a < r) (hub : x.cost b < 2*r) : x.anchor b = v := by
    by_contra hn
    have hab : a ≠ b := fun e => hn (e ▸ ha)
    linarith [long x a b ha hn, x.cost_sum hab, show 5*r = R by dsimp [r]; ring]
  apply ball_chart hr (ball_image (vert (g := g) v) r ?_)
  · intro X hx Y hy
    obtain ⟨x,rfl⟩ := mk_surj X
    obtain ⟨y,rfl⟩ := mk_surj Y
    change dist (mk x) (vert (g := g) v) < r at hx
    change dist (mk y) (vert (g := g) v) < r at hy
    obtain ⟨a,ha,hca⟩ := close x hx
    obtain ⟨b,hb,hcb⟩ := close y hy
    have hd : (forget x).D (forget y) < 2*r := by
      have H := dist_triangle (mk x) (vert (g := g) v) (mk y)
      rw [dist_mk,dist_comm (vert (g := g) v) (mk y)] at H
      linarith [forget_dist x y]
    simp only [proj_mk,dist_mk]
    rcases Raw.D_cases (forget x) (forget y) with ⟨a',b',k⟩ | ⟨he,k⟩
    · rw [k,forget_via] at hd
      have ha' := short x a a' ha hca (by linarith [y.cost_nonneg b'])
      have hb' := short y b b' hb hcb (by linarith [x.cost_nonneg a'])
      rw [k,forget_via]
      simpa only [Raw.via,ha',hb',dist_self,add_zero] using Raw.D_via x y a' b'
    · have hl : x.edge.2 = y.edge.2 := congrArg (fun e : Unit × Label => e.2) he
      have hel (c : Bool) (hc : x.anchor c = y.anchor c) : x.edge = y.edge := by
        apply Prod.ext _ hl
        cases c
        · exact hc
        · apply (g.step x.edge.2).injective
          simpa only [Raw.anchor, if_true, hl] using hc
      rw [k]
      apply Raw.D_dir
      by_cases hab : a = b
      · subst b; exact hel a (ha.trans hb.symm)
      · have hsmall : len x.edge.2 < R := by
          rw [k] at hd
          change |x.t - y.t| < 2*r at hd
          have H := Raw.cost_diff hl b
          linarith [x.cost_sum hab, show 5*r = R by dsimp [r]; ring]
        have hx' : x.anchor false = v := by
          by_contra hn; exact (not_lt_of_ge (long x a false ha hn)) hsmall
        have hy' : y.anchor false = v := by
          by_contra hn; exact (not_lt_of_ge (long y b false hb hn)) (hl ▸ hsmall)
        exact hel false (hx'.trans hy'.symm)
  · intro Y hY
    obtain ⟨y,rfl⟩ := mk_surj Y
    change dist (mk y) (proj (vert (g := g) v)) < r at hY
    rw [proj_vert] at hY
    obtain ⟨a,ha⟩ := to_vert_exists y ()
    have hac : y.cost a < r := by
      have H : y.anchor a = () := Subsingleton.elim ..
      rwa [ha,H,dist_self,add_zero] at hY
    refine ⟨mk (pull (g := g) y v a), ?_, by simp⟩
    change dist (mk (pull (g := g) y v a)) (vert (g := g) v) < r
    refine (to_vert_le _ v a).trans_lt ?_
    simpa only [pull_anchor,pull_cost,dist_self,add_zero] using hac

lemma graph_local (hs : ∀ v : V, ∃ R > 0, ∀ w, w ≠ v → R ≤ dist w v) : OMA.S_mo_295900.IsLocalIsometry (@proj V _ g) := by
  intro X
  obtain ⟨x,rfl⟩ := mk_surj (g := g) X
  by_cases h : ∀ a, 0 < x.cost a
  · exact interior_chart x h
  · push Not at h
    obtain ⟨a,ha⟩ := h
    rw [raw_eq_end x a (le_antisymm ha (x.cost_nonneg a))]
    obtain ⟨R,hR,hsep⟩ := hs (x.anchor a)
    exact vertex_chart _ R hR hsep
end

lemma not_cover : ¬ IsCoveringMap (@proj Vertex _ total) := by
  intro h
  obtain ⟨hd,U,hU,ho,_,H,hH⟩ := h (vert (g := base) ())
  letI := hd
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp ho _ hU
  obtain ⟨n,hn⟩ := tiny_small hr
  let e : Vertex × Label := (⟨n,false⟩,.inl n)
  let f (t : Icc (0:ℝ) (len e.2)) := mk (edgePt (g := total) e t)
  have hf : Continuous f := (edge_lip e).continuous
  have hmem (t : Icc (0:ℝ) (len e.2)) : proj (f t) ∈ U := by
    apply hrU
    change dist (proj (f t)) (vert (g := base) ()) < r
    rw [show f t = mk (edgePt (g := total) e t) from rfl,proj_mk]
    refine (to_vert_le _ () false).trans_lt ?_
    have H' : (forget (edgePt (g := total) e t)).anchor false = () := Subsingleton.elim ..
    rw [H',dist_self,add_zero,forget_cost]
    exact t.2.2.trans_lt hn
  let F (t : Icc (0:ℝ) (len e.2)) : (proj (g := total)) ⁻¹' U := ⟨f t,hmem t⟩
  let a : Icc (0:ℝ) (len e.2) := ⟨0,le_rfl,(len_pos _).le⟩
  let b : Icc (0:ℝ) (len e.2) := ⟨len e.2,(len_pos _).le,le_rfl⟩
  have hF : Continuous F := hf.subtype_mk hmem
  have h₂ : (H (F a)).2 = (H (F b)).2 := PreconnectedSpace.constant (isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc) (continuous_snd.comp (H.continuous.comp hF))
  have ha : f a = vert (g := total) ⟨n,false⟩ := end_eq_vert (g := total) e false
  have hb : f b = vert (g := total) ⟨n,true⟩ := (end_eq_vert (g := total) e true).trans (by simp [e,total,toggle])
  have h₁ : (H (F a)).1 = (H (F b)).1 := by
    apply Subtype.ext
    rw [hH, hH]
    change proj (f a) = proj (f b)
    rw [ha,hb,proj_vert,proj_vert]
  have he : f a = f b := congrArg Subtype.val (H.injective (Prod.ext h₁ h₂))
  rw [ha,hb] at he
  have hh := congrArg (fun x => dist x (vert (g := total) ⟨n,true⟩)) he
  simp only [dist_vert,dist_self] at hh
  change vd ⟨n,false⟩ ⟨n,true⟩ = 0 at hh
  simp [vd, (tiny_pos n).ne'] at hh

end OMA.GraphExample

open OMA.GraphExample in
theorem OMA.solution : type_of% @OMA.S_mo_295900.main := by
  letI := vertex_complete
  refine ⟨Space total, Space base, inferInstance, inferInstance, complete_graph, complete_graph, ?_, ?_, proj, ?_, ?_, not_cover⟩
  · apply graph_length
    intro v w
    by_cases h : v = w
    · subst w; exact ⟨Path.refl _, by rw [plen_refl]; exact bot_le⟩
    · obtain ⟨i,hi,he⟩ := vertex_edge v w h
      rw [← he, ← hi]
      exact whole_edge (g := total) v i
  · apply graph_length
    intro v w
    have h : v = w := Subsingleton.elim ..
    subst w
    exact ⟨Path.refl _, by rw [plen_refl]; exact bot_le⟩
  · intro Y
    obtain ⟨y,rfl⟩ := mk_surj Y
    exact ⟨mk (pull (g := total) y ⟨0,false⟩ false), by simp⟩
  · apply graph_local
    intro v
    refine ⟨tiny v.n, tiny_pos _, fun w hw => ?_⟩
    rw [dist_comm]
    exact vd_diff (Ne.symm hw)