import OMAStatements.S_mo_386159

namespace OMA.S_mo_386159
open Set

abbrev CutIdx (n : ℕ) := Fin n × Bool
noncomputable abbrev ip (u x : Plane) : ℝ := @Inner.inner ℝ Plane _ u x

noncomputable def height {n : ℕ} (a : Fin n → ℝ) (j : CutIdx n) : ℝ :=
  a j.1 + if j.2 then 3 / 4 else 0

noncomputable def signset {n : ℕ} (u : Fin n → Plane) (a : Fin n → ℝ) (x : Plane) : Finset (CutIdx n) := by
  classical
  exact Finset.univ.filter fun j => height a j < ip (u j.1) x

def rest {n : ℕ} (u : Fin n → Plane) (a : Fin n → ℝ) : Set Plane :=
  Metric.closedBall 0 1 \ ⋃ i : Fin n, (chord 0 1 (u i) (a i) ∪ chord 0 1 (u i) (a i + 3 / 4))

noncomputable def signs {n : ℕ} (u : Fin n → Plane) (a : Fin n → ℝ) : Finset (Finset (CutIdx n)) := by
  classical
  exact Finset.univ.filter fun s => ∃ x ∈ rest u a, signset u a x = s

lemma mem_rest_iff {n : ℕ} (u : Fin n → Plane) (a : Fin n → ℝ) (x : Plane) :
    x ∈ rest u a ↔ ‖x‖ ≤ 1 ∧ ∀ j : CutIdx n, ip (u j.1) x ≠ height a j := by
  simp only [rest, Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, Set.mem_iUnion,
    Set.mem_union, chord, Set.mem_inter_iff, Set.mem_ofPred_eq, sub_zero, not_exists, not_or]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rintro ⟨i,b⟩
    cases b
    · simpa [height] using fun he => (h i).1 ⟨hx, he⟩
    · simpa [height] using fun he => (h i).2 ⟨hx, he⟩
  · rintro ⟨hx,h⟩
    refine ⟨hx, fun i => ⟨?_, ?_⟩⟩
    · rintro ⟨_,e⟩
      exact h (i,false) (by simpa [height] using e)
    · rintro ⟨_,e⟩
      exact h (i,true) (by simpa [height] using e)

@[simp] lemma mem_signset {n : ℕ} (u : Fin n → Plane) (a : Fin n → ℝ) (x : Plane) (j : CutIdx n) :
    j ∈ signset u a x ↔ height a j < ip (u j.1) x := by
  classical
  simp [signset]

@[simp] lemma mem_signs {n : ℕ} (u : Fin n → Plane) (a : Fin n → ℝ) (s : Finset (CutIdx n)) :
    s ∈ signs u a ↔ ∃ x ∈ rest u a, signset u a x = s := by
  classical
  simp [signs]

lemma components_eq_of_sign {n : ℕ} (u : Fin n → Plane) (a : Fin n → ℝ) {x y : Plane}
    (hx : x ∈ rest u a) (hy : y ∈ rest u a) (he : signset u a x = signset u a y) :
    connectedComponentIn (rest u a) x = connectedComponentIn (rest u a) y := by
  have hx' := (mem_rest_iff u a x).1 hx
  have hy' := (mem_rest_iff u a y).1 hy
  have hcv : Convex ℝ (segment ℝ x y) := convex_segment x y
  apply connectedComponentIn_eq
  refine hcv.isPreconnected.subset_connectedComponentIn (left_mem_segment ℝ x y)
    ?_ (right_mem_segment ℝ x y)
  intro z hz
  have hb := (convex_closedBall (0 : Plane) 1).segment_subset hx.1 hy.1 hz
  refine (mem_rest_iff u a z).2 ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hb, ?_⟩
  intro j
  have hxy : height a j < ip (u j.1) x ↔ height a j < ip (u j.1) y := by
    rw [← mem_signset, ← mem_signset, he]
  let L : Plane →ₗ[ℝ] ℝ := (innerSL ℝ (u j.1)).toLinearMap
  by_cases h : height a j < ip (u j.1) x
  · have hz' : height a j < ip (u j.1) z :=
      (convex_halfSpace_gt L.isLinear (height a j)).segment_subset h (hxy.mp h) hz
    exact ne_of_gt hz'
  · have hxl := lt_of_le_of_ne (le_of_not_gt h) (hx'.2 j)
    have hyl := lt_of_le_of_ne (le_of_not_gt (mt hxy.mpr h)) (hy'.2 j)
    have hz' : ip (u j.1) z < height a j :=
      (convex_halfSpace_lt L.isLinear (height a j)).segment_subset hxl hyl hz
    exact ne_of_lt hz'

lemma region_bound {n : ℕ} (u : Fin n → Plane) (a : Fin n → ℝ) :
    (countedRegions 0 1 (3/4) u a).encard ≤ ((signs u a).card : ENat) := by
  classical
  let p := fun A : Set Plane => ∃ x ∈ rest u a, A = connectedComponentIn (rest u a) x
  let f := fun A : Set Plane => if h : p A then signset u a (Classical.choose h) else ∅
  have hp : ∀ A ∈ countedRegions 0 1 (3/4) u a, p A := fun _ h => h.1
  have hm : MapsTo f (countedRegions 0 1 (3/4) u a) (↑(signs u a) : Set (Finset (CutIdx n))) := by
    intro A hA
    rw [Finset.mem_coe, show f A = signset u a (Classical.choose (hp A hA)) from dif_pos (hp A hA)]
    exact (mem_signs u a _).2 ⟨_, (Classical.choose_spec (hp A hA)).1, rfl⟩
  have hi : InjOn f (countedRegions 0 1 (3/4) u a) := by
    intro A hA B hB he
    have hA' := Classical.choose_spec (hp A hA)
    have hB' := Classical.choose_spec (hp B hB)
    simp only [f, dif_pos (hp A hA), dif_pos (hp B hB)] at he
    exact hA'.2.trans ((components_eq_of_sign u a hA'.1 hB'.1 he).trans hB'.2.symm)
  simpa using encard_le_encard_of_injOn hm hi

lemma shatters_realize {n : ℕ} (u : Fin n → Plane) (a : Fin n → ℝ) {s : Finset (CutIdx n)}
    (h : (signs u a).Shatters s) (p : s → Prop) :
    ∃ x ∈ rest u a, ∀ j : s, (height a j.val < ip (u j.val.1) x ↔ p j) := by
  classical
  let t := s.filter fun j => ∃ hj : j ∈ s, p ⟨j, hj⟩
  obtain ⟨v, hv, ht⟩ := h (Finset.filter_subset _ _ : t ⊆ s)
  obtain ⟨x, hx, rfl⟩ := (mem_signs u a v).1 hv
  refine ⟨x, hx, fun j => ?_⟩
  have he := Finset.ext_iff.mp ht j.val
  simpa [t, j.property] using he

lemma shatters_small {n : ℕ} (u : Fin n → Plane) (a : Fin n → ℝ) {s : Finset (CutIdx n)}
    (h : (signs u a).Shatters s) : s.card ≤ 2 := by
  classical
  by_contra! hc
  have hd : ¬ LinearIndependent ℝ (fun j : s => u j.val.1) := by
    intro hi
    have := hi.fintype_card_le_finrank
    simp [Plane] at this
    omega
  obtain ⟨g, hg, k, hk⟩ := Fintype.not_linearIndependent_iff.mp hd
  obtain ⟨x, hx, hxp⟩ := shatters_realize u a h fun j => 0 < g j
  obtain ⟨y, hy, hyp⟩ := shatters_realize u a h fun j => g j < 0
  have hterms : ∀ j : s, g j ≠ 0 → 0 < g j * (ip (u j.val.1) x - ip (u j.val.1) y) := by
    intro j hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · have hy' := (hyp j).2 hj
      have hx' := le_of_not_gt (mt (hxp j).1 (not_lt_of_gt hj))
      exact mul_pos_of_neg_of_neg hj (sub_neg.mpr (hx'.trans_lt hy'))
    · have hx' := (hxp j).2 hj
      have hy' := le_of_not_gt (mt (hyp j).1 (not_lt_of_gt hj))
      exact mul_pos hj (sub_pos.mpr (hy'.trans_lt hx'))
  have hp : 0 < ∑ j : s, g j * (ip (u j.val.1) x - ip (u j.val.1) y) := by
    apply Finset.sum_pos' _ ⟨k, Finset.mem_univ _, hterms k hk⟩
    intro j _
    by_cases hj : g j = 0
    · simp [hj]
    · exact (hterms j hj).le
  have hzero := congrArg (fun v : Plane => ip v (x - y)) hg
  have hz : ∑ j : s, g j * (ip (u j.val.1) x - ip (u j.val.1) y) = 0 := by
    simpa only [ip, sum_inner, real_inner_smul_left, inner_sub_right, inner_zero_left,
      mul_sub, Finset.sum_sub_distrib, sub_zero] using hzero
  exact hp.ne' hz

noncomputable def bucket (x : ℝ) : Fin 8 :=
  if x < -3/4 then 0 else if x < -1/2 then 1 else if x < -1/4 then 2 else
  if x < 0 then 3 else if x < 1/4 then 4 else if x < 1/2 then 5 else
  if x < 3/4 then 6 else 7

set_option maxHeartbeats 1000000 in
lemma bucket_close {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : bucket x = bucket y) :
    |x-y| ≤ 1/4 := by
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  apply abs_le.mpr
  unfold bucket at h
  split_ifs at h <;> (try simp at h) <;> constructor <;> linarith

lemma coord_le {x : Plane} (hx : ‖x‖ ≤ 1) (k : Fin 2) : |x.ofLp k| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le x k).trans hx

lemma ip_formula (u x : Plane) :
    ip u x = u.ofLp 0 * x.ofLp 0 + u.ofLp 1 * x.ofLp 1 := by
  change inner ℝ u x = _
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

lemma ip_close {u v x : Plane} (hx : ‖x‖ ≤ 1)
    (h₀ : |v.ofLp 0 - u.ofLp 0| ≤ 1/4) (h₁ : |v.ofLp 1 - u.ofLp 1| ≤ 1/4) :
    ip v x - ip u x ≤ 1/2 := by
  have hterm (k : Fin 2) (hk : |v.ofLp k - u.ofLp k| ≤ 1/4) :
      (v.ofLp k - u.ofLp k) * x.ofLp k ≤ 1/4 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    calc
      _ ≤ (1/4 : ℝ) * 1 := mul_le_mul hk (coord_le hx k) (abs_nonneg _) (by norm_num)
      _ = _ := mul_one _
  have ha := hterm 0 h₀
  have hb := hterm 1 h₁
  rw [ip_formula, ip_formula]
  linarith

noncomputable def boxes {n : ℕ} (u : Fin n → Plane) (a : Fin n → ℝ) (i : Fin n) : Fin 8 × Fin 8 × Fin 8 :=
  (bucket ((u i).ofLp 0), bucket ((u i).ofLp 1), bucket (a i))

def mixed {n : ℕ} (p : Fin n × Fin n) : Finset (CutIdx n) := {(p.1,false), (p.2,true)}

lemma mixed_inj (n : ℕ) : Function.Injective (@mixed n) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  apply Prod.ext
  · simpa [mixed] using Finset.ext_iff.mp h (i,false)
  · simpa [mixed] using Finset.ext_iff.mp h (j,true)

lemma card_mixed {n : ℕ} (p : Fin n × Fin n) : (mixed p).card = 2 := by
  simp [mixed, Finset.card_insert_of_notMem]

lemma mixed_forbidden {n : ℕ} (u : Fin n → Plane) (a : Fin n → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (ha : ∀ i, |a i| < 1) {i j : Fin n} (h : boxes u a i = boxes u a j) :
    ¬ (signs u a).Shatters (mixed (i,j)) := by
  classical
  intro hs
  have hsub : ({(j,true)} : Finset (CutIdx n)) ⊆ mixed (i,j) := by simp [mixed]
  obtain ⟨v,hv,he⟩ := hs hsub
  obtain ⟨x,hx,rfl⟩ := (mem_signs u a v).mp hv
  have hlo : ¬ a i < ip (u i) x := by
    simpa [mixed, height] using Finset.ext_iff.mp he (i,false)
  have hhi : a j + 3/4 < ip (u j) x := by
    simpa [mixed, height] using Finset.ext_iff.mp he (j,true)
  have hc (i : Fin n) (k : Fin 2) : |(u i).ofLp k| ≤ 1 := coord_le (hu i).le k
  have h₀ := bucket_close (hc j 0) (hc i 0) (congrArg Prod.fst h.symm)
  have h₁ := bucket_close (hc j 1) (hc i 1) (congrArg (fun p => p.2.1) h.symm)
  have h₂ := bucket_close (ha i).le (ha j).le (congrArg (fun p => p.2.2) h)
  have hb := ip_close ((mem_rest_iff u a x).1 hx).1 h₀ h₁
  have hh := (abs_le.mp h₂).2
  have hl := le_of_not_gt hlo
  linarith

lemma bound_big {n : ℕ} (hn : n = 1048576) (u : Fin n → Plane) (a : Fin n → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (ha : ∀ i, |a i| < 1) :
    (signs u a).card < 2 * n ^ 2 - 2 * n + 1 := by
  classical
  have hsize : Fintype.card (Fin 8 × Fin 8 × Fin 8) * 2048 ≤ Fintype.card (Fin n) := by
    simp [hn, Fintype.card_prod]
  obtain ⟨b, hb⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (boxes u a) hsize
  let s := Finset.univ.filter fun i => boxes u a i = b
  change 2048 ≤ s.card at hb
  let bad := (s ×ˢ s).image mixed
  let sh := (signs u a).shatterer
  let base : Finset (CutIdx n) := Finset.univ
  let small := base.powersetCard 0 ∪ base.powersetCard 1 ∪ base.powersetCard 2
  have hbad : bad.card = s.card * s.card := by
    rw [Finset.card_image_of_injective _ (mixed_inj n), Finset.card_product]
  have hdis : Disjoint sh bad := by
    refine Finset.disjoint_left.mpr ?_
    intro t ht htb
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_image.mp htb
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    have hbi := (Finset.mem_filter.mp hi).2
    have hbj := (Finset.mem_filter.mp hj).2
    exact mixed_forbidden u a hu ha (hbi.trans hbj.symm) (Finset.mem_shatterer.mp ht)
  have hsub : sh ∪ bad ⊆ small := by
    intro t ht
    have htcard : t.card ≤ 2 := by
      rcases Finset.mem_union.mp ht with ht | ht
      · exact shatters_small u a (Finset.mem_shatterer.mp ht)
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht
        exact (card_mixed p).le
    simpa [small, base, Finset.mem_union, Finset.mem_powersetCard, or_assoc] using
      (show t.card = 0 ∨ t.card = 1 ∨ t.card = 2 by omega)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, hbad] at hle
  have hsmall : small.card ≤ 1 + n * 2 + (n * 2).choose 2 := by
    unfold small
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _ |>.trans ?_)
    simp [base, Fintype.card_prod]
  have hsh : (signs u a).card ≤ sh.card := Finset.card_le_card_shatterer _
  have hsq : 2048 * 2048 ≤ s.card * s.card := Nat.mul_le_mul hb hb
  have harith : 1 + n * 2 + (n * 2).choose 2 < (2 * n ^ 2 - 2 * n + 1) + 2048 * 2048 := by
    rw [hn, Nat.choose_two_right]
    norm_num
  omega

end OMA.S_mo_386159

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386159.main) := by
  intro h
  have hg := h 1048576 0 1 (3/4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨u, a, hvalid, _, he⟩ := hg.1
  have hb := OMA.S_mo_386159.bound_big rfl u a (fun i => (hvalid i).1) (fun i => (hvalid i).2.1)
  have hr := OMA.S_mo_386159.region_bound u a
  rw [he] at hr
  exact (not_le_of_gt hb) (by exact_mod_cast hr)
