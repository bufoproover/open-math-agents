import OMAStatements.S_mo_431661

open Filter Topology Set
open scoped ENNReal BigOperators Pointwise
open OMA.S_mo_431661

namespace OMA.Local

abbrev DD (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := StrongDual ℝ (StrongDual ℝ E)
abbrev Row (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] := DD E →₀ (E →L[ℝ] Y)

section Core
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

noncomputable def ev (l : Row E Y) (x : DD E → E) : Y := l.sum fun a L => L (x a)
noncomputable def evd (l : Row E Y) (φ : StrongDual ℝ Y) : ℝ := l.sum fun a L => a (φ.comp L)
def Supports (z : StrongDual ℝ Y → ℝ) (C : Set Y) : Prop :=
  ∀ (φ : StrongDual ℝ Y) (r : ℝ), (∀ x ∈ C, φ x ≤ r) → z φ ≤ r

@[simp] theorem ev_single (a : DD E) (L : E →L[ℝ] Y) (x : DD E → E) :
    ev (Finsupp.single a L) x = L (x a) := by
  classical
  simp [ev, Finsupp.sum_single_index]
@[simp] theorem evd_single (a : DD E) (L : E →L[ℝ] Y) (φ : StrongDual ℝ Y) :
    evd (Finsupp.single a L) φ = a (φ.comp L) := by
  classical
  simp [evd, Finsupp.sum_single_index]
@[simp] theorem ev_add (a b : Row E Y) (x : DD E → E) : ev (a+b) x = ev a x + ev b x := by
  classical
  apply Finsupp.sum_add_index' <;> simp
@[simp] theorem ev_sub (a b : Row E Y) (x : DD E → E) : ev (a-b) x = ev a x - ev b x := by
  classical
  apply Finsupp.sum_sub_index; simp
@[simp] theorem evd_add (a b : Row E Y) (φ : StrongDual ℝ Y) : evd (a+b) φ = evd a φ + evd b φ := by
  classical
  apply Finsupp.sum_add_index' <;> simp
@[simp] theorem evd_sub (a b : Row E Y) (φ : StrongDual ℝ Y) : evd (a-b) φ = evd a φ - evd b φ := by
  classical
  apply Finsupp.sum_sub_index; simp

theorem nonpos_bound (φ : StrongDual ℝ Y) (y : Y) (r : ℝ)
    (h : ∀ c : ℝ, 0 ≤ c → φ (c • y) ≤ r) : φ y ≤ 0 := by
  by_contra! hp
  have hh := h ((max r 0 + 1) / φ y) (div_nonneg (by positivity) hp.le)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne'] at hh
  linarith [le_max_left r 0]

theorem sum_support {ι : Type*} (C : ι → Set Y) (z : ι → StrongDual ℝ Y → ℝ)
    (h : ∀ i, Supports (z i) (C i)) (φ : ι → StrongDual ℝ Y)
    (s : Finset ι) (r : ℝ)
    (hb : ∀ x : ι → Y, (∀ i ∈ s, x i ∈ C i) → ∑ i ∈ s, φ i (x i) ≤ r) :
    ∑ i ∈ s, z i (φ i) ≤ r := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty => simpa using hb (fun _ => 0) (by simp)
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    apply le_of_le_of_eq (add_le_add_right (ih (r - z j (φ j)) ?_) _) (by ring)
    intro x hx
    have h₁ : z j (φ j) ≤ r - ∑ i ∈ s, φ i (x i) := by
      apply h j
      intro y hy
      have hy' := hb (Function.update x j y) (by
        intro i hi
        rcases Finset.mem_insert.mp hi with hEq | hmem
        · subst i; simpa using hy
        · have hne : i ≠ j := fun ee => hj (ee ▸ hmem)
          simpa [Function.update_of_ne hne] using hx i hmem)
      rw [Finset.sum_insert hj, Function.update_self] at hy'
      have he : ∑ i ∈ s, φ i (Function.update x j y i) = ∑ i ∈ s, φ i (x i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ j := fun ee => hj (ee ▸ hi)
        rw [Function.update_of_ne hne]
      linarith
    linarith

theorem finite_approx {ι : Type*} [Fintype ι] (l : ι → Row E Y) (C : ι → Set Y)
    (hC : ∀ i, Convex ℝ (C i)) (hn : ∀ i, (C i).Nonempty)
    (hs : ∀ i, Supports (evd (l i)) (C i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : DD E → E) (y : ι → Y), (∀ i, y i ∈ C i) ∧ ∀ i, ‖ev (l i) x - y i‖ < ε := by
  classical
  let L : (DD E → E) →ₗ[ℝ] (ι → Y) := {
    toFun := fun x i => ev (l i) x
    map_add' := by intro x y; ext i; simp [ev, Finsupp.sum, Finset.sum_add_distrib]
    map_smul' := by intro c x; ext i; simp [ev, Finsupp.sum, Finset.smul_sum] }
  let P : Set (ι → Y) := Set.pi Set.univ C
  let D : Set (ι → Y) := P + (L.range : Set (ι → Y))
  have hP : Convex ℝ P := convex_pi fun i _ => hC i
  have hD : Convex ℝ D := hP.add L.range.convex
  have hzero : (0 : ι → Y) ∈ closure D := by
    by_contra hh
    obtain ⟨f, r, hf, hr⟩ := geometric_hahn_banach_closed_point hD.closure isClosed_closure hh
    rw [map_zero] at hr
    have hb (y : ι → Y) (hy : ∀ i, y i ∈ C i) (x : DD E → E) : f (y + L x) ≤ r :=
      (hf _ (subset_closure (Set.add_mem_add (fun i _ => hy i) ⟨x, rfl⟩))).le
    choose y₀ hy₀ using hn
    have hvan (x : DD E → E) : f (L x) = 0 := by
      have hneg (u : DD E → E) : f (L u) ≤ 0 := by
        apply nonpos_bound f (L u) (r - f y₀)
        intro c hc
        have hh' := hb y₀ hy₀ (c • u)
        rw [map_add, map_smul] at hh'
        linarith
      have h' := hneg (-x)
      rw [map_neg, map_neg] at h'
      linarith [hneg x]
    let φ (i : ι) : StrongDual ℝ Y := f.comp (ContinuousLinearMap.single ℝ (fun _ : ι => Y) i)
    have hφ (y : ι → Y) : ∑ i, φ i (y i) = f y := f.sum_comp_single ℝ (fun _ : ι => Y) y
    have hbs : ∑ i, evd (l i) (φ i) ≤ r := by
      apply sum_support C _ hs φ Finset.univ r
      intro y hy
      rw [hφ]
      simpa using hb y (fun i => hy i (Finset.mem_univ i)) 0
    let K := Finset.univ.biUnion (fun i => (l i).support)
    have hsub (i : ι) : (l i).support ⊆ K := Finset.subset_biUnion_of_mem (fun i => (l i).support) (Finset.mem_univ i)
    have he (i : ι) : evd (l i) (φ i) = ∑ a ∈ K, a ((φ i).comp (l i a)) := by
      apply Finsupp.sum_of_support_subset _ (hsub i)
      simp
    have hsum (a : DD E) : (∑ i, (φ i).comp (l i a)) = 0 := by
      ext v
      have hsingle (i : ι) : L (Pi.single a v) i = l i a v := by
        change ev (l i) (Pi.single a v) = l i a v
        simp only [ev, Finsupp.sum]
        by_cases ha : a ∈ (l i).support
        · rw [Finset.sum_eq_single_of_mem a ha]
          · simp
          · intro b hb hba
            simp [Pi.single_eq_of_ne hba]
        · have hz : l i a = 0 := Finsupp.notMem_support_iff.mp ha
          rw [hz]
          apply Finset.sum_eq_zero
          intro b hb
          have hba : b ≠ a := by rintro rfl; exact ha hb
          simp [Pi.single_eq_of_ne hba]
      simp only [sum_apply, ContinuousLinearMap.comp_apply, ← hsingle, hφ, hvan, zero_apply]
    simp_rw [he, Finset.sum_comm (s := Finset.univ) (t := K)] at hbs
    have hz : ∑ a ∈ K, ∑ i, a ((φ i).comp (l i a)) = 0 := by
      simp only [← map_sum, hsum, map_zero, Finset.sum_const_zero]
    linarith
  obtain ⟨d, hd, hdist⟩ := Metric.mem_closure_iff.mp hzero ε hε
  obtain ⟨y, hy, _, ⟨x, rfl⟩, rfl⟩ := hd
  refine ⟨-x, y, fun i => hy i trivial, fun i => ?_⟩
  have hdi : ‖(y + L x) i‖ < ε := lt_of_le_of_lt (norm_le_pi_norm _ i) (by simpa [dist_comm] using hdist)
  have hEq : ev (l i) (-x) - y i = -((y + L x) i) := by
    change L (-x) i - y i = _
    simp [Pi.add_apply, sub_eq_add_neg, add_comm]
  rwa [hEq, norm_neg]

structure Site (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  row : Row E Y
  set : Set Y
  convex : Convex ℝ set
  ne : set.Nonempty
  supports : Supports (evd row) set

abbrev Ind (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] := Finset (Site E Y) × ℕ

theorem approx_filter :
    ∃ (U : Ultrafilter (Ind E Y)) (v : Ind E Y → DD E → E),
      (U : Filter (Ind E Y)) ≤ cofinite ∧
      ∀ (s : Site E Y) (ε : ℝ), 0 < ε →
        ∀ᶠ i in (U : Filter (Ind E Y)), ∃ y ∈ s.set, ‖ev s.row (v i) - y‖ < ε := by
  classical
  let I := Ind E Y
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have H (i : I) : ∃ v : DD E → E, ∀ s ∈ i.1, ∃ y ∈ s.set, ‖ev s.row v - y‖ < e i.2 := by
    obtain ⟨x, y, hy, hx⟩ := finite_approx (ι := ↥i.1) (fun s => s.val.row) (fun s => s.val.set)
      (fun s => s.val.convex) (fun s => s.val.ne) (fun s => s.val.supports) (ε := e i.2) (by dsimp [e]; positivity)
    exact ⟨x, fun s hs => ⟨y ⟨s, hs⟩, hy ⟨s, hs⟩, hx ⟨s, hs⟩⟩⟩
  choose v hv using H
  let U := Ultrafilter.of (atTop : Filter I)
  have hU : (U : Filter I) ≤ atTop := Ultrafilter.of_le _
  refine ⟨U, v, ?_, ?_⟩
  · apply le_trans hU
    rw [le_cofinite_iff_compl_singleton_mem]
    intro i
    apply eventually_atTop.2
    refine ⟨(∅, i.2 + 1), fun j hj => ?_⟩
    change j ≠ i
    intro hij
    subst j
    have hh : i.2 + 1 ≤ i.2 := hj.2
    omega
  · intro s ε hε
    obtain ⟨n, hn⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds hε))
    apply Eventually.filter_mono hU
    apply eventually_atTop.2
    refine ⟨({s}, n), fun j hj => ?_⟩
    obtain ⟨y, hy, hdist⟩ := hv j s (hj.1 (Finset.mem_singleton_self s))
    exact ⟨y, hy, hdist.trans (hn j.2 hj.2)⟩

end Core

section Approx
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Lattice E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]

noncomputable abbrev inE : E →L[ℝ] (E × ℝ) := ContinuousLinearMap.inl ℝ E ℝ
noncomputable abbrev inR : ℝ →L[ℝ] (E × ℝ) := ContinuousLinearMap.inr ℝ E ℝ

lemma norm_support (a : DD E) : Supports (evd (Finsupp.single a (inE (E := E))))
    (inE '' Metric.closedBall 0 ‖a‖) := by
  intro φ r h
  simp only [evd_single]
  have hr : 0 ≤ r := by simpa using h 0 ⟨0, Metric.mem_closedBall_self (norm_nonneg a), map_zero _⟩
  by_cases hza : a = 0
  · simp [hza, hr]
  have ha' : 0 < ‖a‖ := (norm_pos_iff (a := a)).2 hza
  let f := φ.comp (inE (E := E))
  change a f ≤ r
  have hf (x : E) (hx : ‖x‖ ≤ ‖a‖) : f x ≤ r :=
    h _ ⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx, rfl⟩
  have hfn : ‖f‖ ≤ r / ‖a‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hr ha'.le)
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let z := (‖a‖ / ‖x‖) • x
    have hz : ‖z‖ ≤ ‖a‖ := by
      simp [z, norm_smul, Real.norm_of_nonneg (div_nonneg ha'.le hx'.le), hx'.ne']
    have hval : ‖f z‖ ≤ r := by
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have hh := hf (-z) (by simpa using hz)
        simpa [neg_le] using hh
      · exact hf z hz
    have heq : ‖a‖ / ‖x‖ * ‖f x‖ ≤ r := by
      simpa [z, norm_smul, Real.norm_of_nonneg (div_nonneg ha'.le hx'.le)] using hval
    rw [div_mul_eq_mul_div, div_le_iff₀ hx'] at heq
    rw [div_mul_eq_mul_div, le_div_iff₀ ha']
    simpa [mul_comm] using heq
  calc
    a f ≤ ‖a f‖ := Real.le_norm_self _
    _ ≤ ‖a‖ * ‖f‖ := a.le_opNorm f
    _ ≤ ‖a‖ * (r / ‖a‖) := mul_le_mul_of_nonneg_left hfn ha'.le
    _ = r := mul_div_cancel₀ _ ha'.ne'

lemma cone_support (a b : DD E) (hab : bidualLE a b) :
    Supports (evd (Finsupp.single b (inE (E := E)) - Finsupp.single a (inE (E := E))))
    (inE '' Set.Ici 0) := by
  intro φ r h
  have hr : 0 ≤ r := by simpa using h 0 ⟨0, le_rfl, map_zero _⟩
  let f := φ.comp (inE (E := E))
  have hf (x : E) (hx : 0 ≤ x) : f x ≤ 0 := by
    apply nonpos_bound f x r
    intro c hc
    exact h _ ⟨c • x, smul_nonneg hc hx, rfl⟩
  have he := hab (-f) (by intro x hx; simpa using hf x hx)
  simp only [evd_sub, evd_single]
  change b f - a f ≤ r
  simp only [map_neg] at he
  linarith

structure Data (I E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [LE E] (U : Ultrafilter I) where
  val : I → DD E → E
  bdd : ∀ a i, ‖val i a‖ ≤ ‖a‖+1
  upper : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ i in (U : Filter I), ‖val i a‖ ≤ ‖a‖+ε
  add : ∀ a b, Tendsto (fun i => val i (a+b) - (val i a + val i b)) (U : Filter I) (𝓝 0)
  smul : ∀ (c : ℝ) a, Tendsto (fun i => val i (c • a) - c • val i a) (U : Filter I) (𝓝 0)
  diag : ∀ x, Tendsto (fun i => val i (NormedSpace.inclusionInDoubleDual ℝ E x) - x) (U : Filter I) (𝓝 0)
  pair : ∀ (a : DD E) (φ : StrongDual ℝ E), Tendsto (fun i => φ (val i a)) (U : Filter I) (𝓝 (a φ))
  pos : ∀ a b, bidualLE a b → ∀ ε > 0, ∀ᶠ i in (U : Filter I), ∃ y : E, 0 ≤ y ∧ ‖(val i b - val i a) - y‖ < ε

set_option maxHeartbeats 1000000 in
theorem make_data {I : Type*} (U : Ultrafilter I) (v₀ : I → DD E → E)
    (h : ∀ (s : Site E (E × ℝ)) (ε : ℝ), 0 < ε →
        ∀ᶠ i in (U : Filter I), ∃ y ∈ s.set, ‖ev s.row (v₀ i) - y‖ < ε) :
    Nonempty (Data I E U) := by
  classical
  let R (a : DD E) : Row E (E × ℝ) := Finsupp.single a inE
  have hup (a : DD E) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in (U : Filter I), ‖v₀ i a‖ ≤ ‖a‖ + ε := by
    let C := Metric.closedBall (0 : E) ‖a‖
    let s : Site E (E × ℝ) := ⟨R a, inE '' C,
      (convex_closedBall (0 : E) _).linear_image inE.toLinearMap,
      ⟨0, ⟨0, Metric.mem_closedBall_self (norm_nonneg a), map_zero _⟩⟩, norm_support a⟩
    filter_upwards [h s ε hε] with i hi
    obtain ⟨_, ⟨y, hy, rfl⟩, herr⟩ := hi
    have herr' := (norm_fst_le (ev (R a) (v₀ i) - inE y)).trans_lt herr
    have herr'' : ‖v₀ i a - y‖ < ε := by simpa [R] using herr'
    have hy' : ‖y‖ ≤ ‖a‖ := by simpa [C, Metric.mem_closedBall, dist_zero_right] using hy
    calc
      _ ≤ ‖v₀ i a - y‖ + ‖y‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by linarith
  let v (i : I) (a : DD E) := if ‖v₀ i a‖ ≤ ‖a‖+1 then v₀ i a else 0
  have hb (a : DD E) (i : I) : ‖v i a‖ ≤ ‖a‖+1 := by
    dsimp [v]
    split_ifs with hi
    · exact hi
    · simp; positivity
  have he (a : DD E) : ∀ᶠ i in (U : Filter I), v₀ i a = v i a := by
    filter_upwards [hup a 1 zero_lt_one] with i hi
    simp [v, hi]
  have hnear (s : Site E (E × ℝ)) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in (U : Filter I), ∃ y ∈ s.set, ‖ev s.row (v i) - y‖ < ε := by
    have hall : ∀ᶠ i in (U : Filter I), ∀ a ∈ s.row.support, v₀ i a = v i a :=
      (Filter.eventually_all_finset _).2 fun a _ => he a
    filter_upwards [hall, h s ε hε] with i hi ⟨y, hy, herr⟩
    refine ⟨y, hy, ?_⟩
    have hh : ev s.row (v₀ i) = ev s.row (v i) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact congrArg (s.row a) (hi a ha)
    rwa [← hh]
  have hSingle (l : Row E (E × ℝ)) (y : E × ℝ) (hl : ∀ φ, evd l φ = φ y) :
      Tendsto (fun i => ev l (v i)) (U : Filter I) (𝓝 y) := by
    let s : Site E (E × ℝ) := ⟨l, {y}, convex_singleton _, ⟨y, by simp⟩, by
      intro φ r hr
      rw [hl]
      exact hr y (by simp)⟩
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hnear s ε hε] with i ⟨z, hz, hj⟩
    have hzy : z = y := hz
    subst z
    simpa [dist_eq_norm] using hj
  let fst : (E × ℝ) →L[ℝ] E := ContinuousLinearMap.fst ℝ E ℝ
  let snd : (E × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ E ℝ
  refine ⟨⟨v, hb, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a ε hε
    filter_upwards [hup a ε hε, he a] with i hi hj
    rwa [← hj]
  · intro a b
    have ht := hSingle (R (a+b) - (R a + R b)) 0 (by intro φ; simp [R])
    have hh := (fst.continuous.tendsto _).comp ht
    change Tendsto (fun i => (ev (R (a+b) - (R a + R b)) (v i)).1) (U : Filter I) (𝓝 (0 : E)) at hh
    simpa [R] using hh
  · intro c a
    let l := R (c • a) - Finsupp.single a (c • inE)
    have ht := hSingle l 0 (by intro φ; simp [l, R])
    have hh := (fst.continuous.tendsto _).comp ht
    change Tendsto (fun i => (ev l (v i)).1) (U : Filter I) (𝓝 (0 : E)) at hh
    simpa [l, R] using hh
  · intro x
    let l := R (NormedSpace.inclusionInDoubleDual ℝ E x)
    have ht := hSingle l (inE x) (by intro φ; simp [l, R])
    have hh := (fst.continuous.tendsto _).comp ht
    change Tendsto (fun i => (ev l (v i)).1) (U : Filter I) (𝓝 x) at hh
    simpa [l, R] using hh.sub (tendsto_const_nhds (x := x) (f := (U : Filter I)))
  · intro a ψ
    let l : Row E (E × ℝ) := Finsupp.single a (inR.comp ψ)
    have ht := hSingle l (inR (a ψ)) (by
      intro φ
      change evd (Finsupp.single a (inR.comp ψ)) φ = φ (inR (a ψ))
      rw [evd_single]
      let g := φ.comp (inR (E := E))
      change a (g.comp ψ) = g (a ψ)
      have hg (x : ℝ) : g x = x * g 1 := by simpa using g.map_smul x (1 : ℝ)
      have hh : g.comp ψ = (g 1) • ψ := by
        ext x
        change g (ψ x) = g 1 * ψ x
        rw [hg, mul_comm]
      rw [hh, map_smul, smul_eq_mul, hg (a ψ), mul_comm])
    have hh := (snd.continuous.tendsto _).comp ht
    change Tendsto (fun i => (ev l (v i)).2) (U : Filter I) (𝓝 (a ψ)) at hh
    simpa [l] using hh
  · intro a b hab ε hε
    let s : Site E (E × ℝ) := ⟨R b - R a, inE '' Set.Ici 0,
      (convex_Ici (0 : E)).linear_image inE.toLinearMap,
      ⟨0, ⟨0, le_rfl, map_zero _⟩⟩, cone_support a b hab⟩
    filter_upwards [hnear s ε hε] with i hi
    obtain ⟨_, ⟨y, hy, rfl⟩, hj⟩ := hi
    refine ⟨y, hy, ?_⟩
    have hh := (norm_fst_le (ev (R b - R a) (v i) - inE y)).trans_lt hj
    simpa [R] using hh

end Approx

section Assembly
variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] [Fact (1 ≤ (⊤ : ℝ≥0∞))]

noncomputable def bf (f : I → E) (C : ℝ) (hf : ∀ i, ‖f i‖ ≤ C) : BoundedFamilies I E :=
  ⟨f, by apply memℓp_infty; exact ⟨C, by rintro y ⟨i, rfl⟩; exact hf i⟩⟩

theorem eq_ultra (U : Ultrafilter I) (p q : BoundedFamilies I E) :
    (ultraNull U).mkQ p = (ultraNull U).mkQ q ↔
      Tendsto (fun i => p i - q i) (U : Filter I) (𝓝 0) :=
  Submodule.Quotient.eq _

theorem eq_ultra_of_eventually (U : Ultrafilter I) (p q : BoundedFamilies I E)
    (h : ∀ᶠ i in (U : Filter I), p i = q i) : (ultraNull U).mkQ p = (ultraNull U).mkQ q := by
  apply (eq_ultra U p q).2
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [h] with i hi
  simp [hi]

theorem ultrapower_norm (U : Ultrafilter I) (p : BoundedFamilies I E) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ ε > 0, ∀ᶠ i in (U : Filter I), ‖p i‖ ≤ r + ε) : ‖(ultraNull U).mkQ p‖ ≤ r := by
  classical
  apply le_of_forall_pos_le_add
  intro ε hε
  let g (i : I) := if ‖p i‖ ≤ r + ε then p i else 0
  have hg (i : I) : ‖g i‖ ≤ r+ε := by
    dsimp [g]
    split_ifs with hi
    · exact hi
    · simpa using add_nonneg hr hε.le
  let q : BoundedFamilies I E := bf g (r+ε) hg
  have he : (ultraNull U).mkQ p = (ultraNull U).mkQ q := by
    apply eq_ultra_of_eventually
    filter_upwards [h ε hε] with i hi
    change p i = g i
    simp [g, hi]
  rw [he]
  exact (Submodule.Quotient.norm_mk_le _ q).trans (lp.norm_le_of_forall_le (add_nonneg hr hε.le) hg)

lemma pair_transfer (U : Ultrafilter I) (p q : BoundedFamilies I E)
    (h : (ultraNull U).mkQ p = (ultraNull U).mkQ q) (φ : StrongDual ℝ E) (v : ℝ)
    (hp : Tendsto (fun i => φ (p i)) (U : Filter I) (𝓝 v)) :
    Tendsto (fun i => φ (q i)) (U : Filter I) (𝓝 v) := by
  have hh := (eq_ultra U p q).1 h
  have hc := (φ.continuous.tendsto 0).comp hh
  have hzero : Tendsto (fun i => φ (p i) - φ (q i)) (U : Filter I) (𝓝 0) := by
    change Tendsto (fun i => φ (p i - q i)) (U : Filter I) (𝓝 (φ 0)) at hc
    simpa only [map_zero, map_sub] using hc
  simpa using hp.sub hzero

set_option maxHeartbeats 1000000 in
lemma norm_lower (U : Ultrafilter I) (p : BoundedFamilies I E) (a : DD E)
    (h : ∀ φ : StrongDual ℝ E, Tendsto (fun i => φ (p i)) (U : Filter I) (𝓝 (a φ))) :
    ‖a‖ ≤ ‖(ultraNull U).mkQ p‖ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨q, hq, hqnorm⟩ := Submodule.Quotient.norm_mk_lt (S := ultraNull (E := E) U) ((ultraNull U).mkQ p) hε
  have hq' : (ultraNull U).mkQ p = (ultraNull U).mkQ q := hq.symm
  have hn : ‖a‖ ≤ ‖q‖ := by
    apply ContinuousLinearMap.opNorm_le_bound a (norm_nonneg q)
    intro φ
    have ht := (pair_transfer U p q hq' φ _ (h φ)).norm
    apply le_of_tendsto ht
    apply Eventually.of_forall
    intro i
    calc
      ‖φ (q i)‖ ≤ ‖φ‖ * ‖q i‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * ‖q‖ := mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero q i) (norm_nonneg φ)
      _ = ‖q‖ * ‖φ‖ := mul_comm _ _
  exact hn.trans hqnorm.le

lemma norm_sup_zero_le (d : E) : ‖d ⊔ 0‖ ≤ ‖d‖ := by
  apply norm_le_norm_of_abs_le_abs
  rw [abs_of_nonneg (le_sup_right : (0 : E) ≤ d ⊔ 0)]
  exact sup_le (le_abs_self d) (abs_nonneg d)

lemma norm_error_sup (d y : E) (hy : 0 ≤ y) : ‖(d ⊔ 0) - d‖ ≤ ‖d - y‖ := by
  apply norm_le_norm_of_abs_le_abs
  rw [abs_of_nonneg (sub_nonneg.mpr le_sup_left), sub_le_iff_le_add]
  apply sup_le (le_add_of_nonneg_left (abs_nonneg _))
  rw [← neg_le_iff_add_nonneg']
  have hh : -d ≤ y - d := by simpa using sub_le_sub_right hy d
  have hneg : -d ≤ |d - y| := hh.trans (by simpa using neg_le_abs (d-y))
  simpa using neg_le_neg hneg

lemma forward_order (U : Ultrafilter I) (p q : BoundedFamilies I E)
    (h : ∀ ε > 0, ∀ᶠ i in (U : Filter I), ∃ y : E, 0 ≤ y ∧ ‖(q i - p i) - y‖ < ε) :
    ultrapowerLE U ((ultraNull U).mkQ p) ((ultraNull U).mkQ q) := by
  let z : BoundedFamilies I E := bf (fun i => (q i - p i) ⊔ 0) (‖p‖ + ‖q‖) (by
    intro i
    calc
      _ ≤ ‖q i - p i‖ := norm_sup_zero_le _
      _ ≤ ‖q i‖ + ‖p i‖ := norm_sub_le _ _
      _ ≤ ‖q‖ + ‖p‖ := add_le_add (lp.norm_apply_le_norm ENNReal.top_ne_zero q i)
        (lp.norm_apply_le_norm ENNReal.top_ne_zero p i)
      _ = ‖p‖ + ‖q‖ := add_comm _ _)
  refine ⟨p, p + z, rfl, (eq_ultra U _ _).2 ?_, fun i => ?_⟩
  · apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [h ε hε] with i hi
    obtain ⟨y, hy, hdist⟩ := hi
    rw [dist_zero_right]
    change ‖p i + ((q i - p i) ⊔ 0) - q i‖ < ε
    have he : p i + ((q i - p i) ⊔ 0) - q i = ((q i - p i) ⊔ 0) - (q i - p i) := by abel
    rw [he]
    exact (norm_error_sup _ y hy).trans_lt hdist
  · change p i ≤ p i + ((q i - p i) ⊔ 0)
    exact le_add_of_nonneg_right le_sup_right

lemma reverse_order (U : Ultrafilter I) (p q : BoundedFamilies I E) (a b : DD E)
    (hp : ∀ φ : StrongDual ℝ E, Tendsto (fun i => φ (p i)) (U : Filter I) (𝓝 (a φ)))
    (hq : ∀ φ : StrongDual ℝ E, Tendsto (fun i => φ (q i)) (U : Filter I) (𝓝 (b φ)))
    (h : ultrapowerLE U ((ultraNull U).mkQ p) ((ultraNull U).mkQ q)) : bidualLE a b := by
  obtain ⟨f, g, hf, hg, hfg⟩ := h
  intro φ hφ
  apply le_of_tendsto_of_tendsto (pair_transfer U p f hf.symm φ _ (hp φ))
    (pair_transfer U q g hg.symm φ _ (hq φ))
  apply Eventually.of_forall
  intro i
  have hh := hφ (g i - f i) (sub_nonneg.mpr (hfg i))
  rwa [map_sub, sub_nonneg] at hh

set_option maxHeartbeats 1000000 in
theorem assemble (U : Ultrafilter I) (D : Data I E U) :
    ∃ T : DD E →ₗᵢ[ℝ] Ultrapower E U,
      (∀ x : E, T (NormedSpace.inclusionInDoubleDual ℝ E x) = diagonal U x) ∧
      (∀ a b, ultrapowerLE U (T a) (T b) ↔ bidualLE a b) := by
  let p (a : DD E) : BoundedFamilies I E := bf (fun i => D.val i a) (‖a‖+1) (D.bdd a)
  let Q := (ultraNull (E := E) U).mkQ
  let T : DD E →ₗᵢ[ℝ] Ultrapower E U := {
    toFun := fun a => Q (p a)
    map_add' := by
      intro a b
      change Q (p (a+b)) = Q (p a) + Q (p b)
      rw [← map_add]
      exact (eq_ultra U _ _).2 (D.add a b)
    map_smul' := by
      intro c a
      change Q (p (c • a)) = c • Q (p a)
      rw [← map_smul]
      exact (eq_ultra U _ _).2 (D.smul c a)
    norm_map' := by
      intro a
      exact le_antisymm (ultrapower_norm U (p a) ‖a‖ (norm_nonneg a) (D.upper a))
        (norm_lower U (p a) a (D.pair a)) }
  refine ⟨T, fun x => ?_, fun a b => ?_⟩
  · change Q (p (NormedSpace.inclusionInDoubleDual ℝ E x)) = Q (bf (fun _ => x) ‖x‖ (fun _ => le_rfl))
    exact (eq_ultra U _ _).2 (D.diag x)
  · change ultrapowerLE U (Q (p a)) (Q (p b)) ↔ bidualLE a b
    exact ⟨reverse_order U (p a) (p b) a b (D.pair a) (D.pair b),
      fun h => forward_order U (p a) (p b) (D.pos a b h)⟩

end Assembly
end OMA.Local

open OMA.Local

theorem OMA.solution : type_of% @OMA.S_mo_431661.main := by
  intro E _ _ _ _ _ _ _
  letI : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  obtain ⟨U, v, hU, hv⟩ := approx_filter (E := E) (Y := E × ℝ)
  obtain ⟨D⟩ := make_data U v hv
  obtain ⟨T, hT⟩ := assemble U D
  exact ⟨Ind E (E × ℝ), U, T, hU, hT⟩
