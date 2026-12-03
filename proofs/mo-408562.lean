import OMAStatements.S_mo_408562

open Set Topology
namespace OMA.S_mo_408562

abbrev I := ↥unitInterval

noncomputable def seg (a b : Plane) : C(I, Plane) := ⟨fun t => a + (t : ℝ) • (b - a), by fun_prop⟩
@[simp] lemma seg_zero (a b : Plane) : seg a b 0 = a := by change a + (0 : ℝ) • (b-a) = a; simp
@[simp] lemma seg_one (a b : Plane) : seg a b 1 = b := by change a + (1 : ℝ) • (b-a) = b; simp
lemma seg_injective {a b : Plane} (h : a ≠ b) : Function.Injective (seg a b) := by
  intro t s hts
  apply Subtype.ext
  have he : (t : ℝ) • (b-a) = (s : ℝ) • (b-a) := add_left_cancel hts
  exact smul_left_injective ℝ (sub_ne_zero.mpr h.symm) he

lemma cross_in_traces {V : Type*} {G : SimpleGraph V} {a : EdgeArcs G} {e f} {x : Plane}
    (h : x ∈ crossings a e f) : x ∈ edgeTrace a e ∩ edgeTrace a f := by
  rcases h with ⟨F, _, rfl, h1, h2⟩
  exact ⟨(h1 (0,0)).mpr rfl, (h2 (0,0)).mpr rfl⟩

lemma crossing_not_end {V : Type*} {G : SimpleGraph V} {a : EdgeArcs G} {e f}
    (he : Function.Injective (a e)) {t : I} (h : a e t ∈ crossings a e f) : 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  rcases h with ⟨F, hF, hp, h1, _⟩
  have hC : IsClosedMap (a e) := fun U hU => (hU.isCompact.image (a e).continuous).isClosed
  let E : I ≃ₜ range (a e) := (IsClosedEmbedding.of_continuous_injective_isClosedMap (a e).continuous he hC).isEmbedding.toHomeomorph
  let g (r : ℝ) : range (a e) := ⟨F (r,0), (h1 (r,0)).mpr rfl⟩
  let q (r : ℝ) : ℝ := (E.symm (g r) : I)
  have hgc : Continuous g := (hF.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  have hqc : Continuous q := continuous_subtype_val.comp (E.symm.continuous.comp hgc)
  have hqi : Function.Injective q := Subtype.val_injective.comp (E.symm.injective.comp (fun r s hrs =>
    congrArg Prod.fst (hF.injective (congrArg Subtype.val hrs))))
  have h0 : q 0 = (t : ℝ) := by
    change ((E.symm (g 0) : I) : ℝ) = _
    have hg : g 0 = E t := Subtype.ext hp
    rw [hg, E.symm_apply_apply]
  rcases hqc.strictMono_of_inj hqi with hm | hm
  · have hn := hm (show (-1 : ℝ) < 0 by norm_num)
    have hs := hm (show (0 : ℝ) < 1 by norm_num)
    rw [h0] at hn hs
    exact ⟨lt_of_le_of_lt (E.symm (g (-1))).2.1 hn, lt_of_lt_of_le hs (E.symm (g 1)).2.2⟩
  · have hn := hm (show (-1 : ℝ) < 0 by norm_num)
    have hs := hm (show (0 : ℝ) < 1 by norm_num)
    rw [h0] at hn hs
    exact ⟨lt_of_le_of_lt (E.symm (g 1)).2.1 hs, lt_of_lt_of_le hn (E.symm (g (-1))).2.2⟩

lemma no_cross_vertex {V : Type*} {G : SimpleGraph V} {a : EdgeArcs G} {p : V → Plane}
    (hd : IsDrawing p a) {e f : G.edgeSet} {v : V} (h : p v ∈ crossings a e f) : False := by
  obtain ⟨hi, hh, hh'⟩ := hd.2.1 e
  have hm : p v ∈ p '' {v : V | v ∈ e.val} := mem_image_of_mem _ (hh' v (cross_in_traces h).1)
  rw [← hh] at hm
  rcases (mem_insert_iff.mp hm) with h₀ | h₁
  · rw [h₀] at h
    exact (lt_irrefl (0 : ℝ)) (crossing_not_end hi h).1
  · rw [mem_singleton_iff.mp h₁] at h
    exact (lt_irrefl (1 : ℝ)) (crossing_not_end hi h).2

noncomputable def det (a b : Plane) : ℝ := a.1*b.2-a.2*b.1
lemma det_seg (a b p q : Plane) (t : I) :
    det (b-a) (seg p q t - a) = (1 - (t : ℝ)) * det (b-a) (p-a) + (t : ℝ) * det (b-a) (q-a) := by
  simp [det, seg]; ring
lemma det_seg_zero (a b : Plane) (t : I) : det (b-a) (seg a b t - a) = 0 := by
  rw [det_seg]
  simp only [sub_self, det, Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add]
  ring
lemma det_seg_unique {a b c d : Plane} (h : det (b-a) (d-c) ≠ 0) {s t u v : I}
    (h1 : seg a b s = seg c d t) (h2 : seg a b u = seg c d v) : s = u := by
  apply Subtype.ext
  have hdet (r : I) : det (d-c) (seg a b r - c) = det (d-c) (a-c) - (r : ℝ) * det (b-a) (d-c) := by
    simp [det, seg]; ring
  have h₁ := det_seg_zero c d t
  have h₂ := det_seg_zero c d v
  rw [← h1, hdet] at h₁
  rw [← h2, hdet] at h₂
  have h' : ((s : ℝ) - (u : ℝ)) * det (b-a) (d-c) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right h)

noncomputable def chartAffine (x u v : Plane) (h : det u v ≠ 0) : Plane ≃ₜ Plane where
  toFun z := x + z.1 • u + z.2 • v
  invFun z := (det (z-x) v / det u v, det u (z-x) / det u v)
  left_inv z := by
    have h₁ : det ((x + z.1 • u + z.2 • v)-x) v = z.1 * det u v := by simp [det]; ring
    have h₂ : det u ((x + z.1 • u + z.2 • v)-x) = z.2 * det u v := by simp [det]; ring
    apply Prod.ext
    · change det ((x + z.1 • u + z.2 • v)-x) v / det u v = z.1
      rw [h₁, mul_div_cancel_right₀ _ h]
    · change det u ((x + z.1 • u + z.2 • v)-x) / det u v = z.2
      rw [h₂, mul_div_cancel_right₀ _ h]
  right_inv z := by
    have hc (a b c d y : ℝ) (he : a*c+b*d = y * det u v) : a / det u v * c + b / det u v * d = y := by
      calc
        _ = (a*c+b*d) / det u v := by ring
        _ = _ := by rw [he, mul_div_cancel_right₀ _ h]
    have hf₁ := hc (det (z-x) v) (det u (z-x)) u.1 v.1 (z.1-x.1) (by simp [det]; ring)
    have hf₂ := hc (det (z-x) v) (det u (z-x)) u.2 v.2 (z.2-x.2) (by simp [det]; ring)
    apply Prod.ext
    · change x.1 + det (z-x) v / det u v * u.1 + det u (z-x) / det u v * v.1 = z.1
      rw [add_assoc, hf₁, add_sub_cancel]
    · change x.2 + det (z-x) v / det u v * u.2 + det u (z-x) / det u v * v.2 = z.2
      rw [add_assoc, hf₂, add_sub_cancel]
  continuous_toFun := by fun_prop
  continuous_invFun := by simp only [det, Prod.fst_sub, Prod.snd_sub]; fun_prop
lemma chartAffine_apply (x u v : Plane) (h : det u v ≠ 0) (z : Plane) :
    chartAffine x u v h z = x + z.1 • u + z.2 • v := rfl

lemma chart_seg {a b c d : Plane} {s t : I} (he : seg a b s = seg c d t)
    (hs : 0 < (s : ℝ)) (hs' : (s : ℝ) < 1) (ht : 0 < (t : ℝ)) (ht' : (t : ℝ) < 1)
    (hn : det (b-a) (d-c) ≠ 0) :
    ∃ f : Plane → Plane, IsOpenEmbedding f ∧ f (0,0) = seg a b s ∧
      (∀ z : Plane, f z ∈ range (seg a b) ↔ z.2 = 0) ∧ (∀ z : Plane, f z ∈ range (seg c d) ↔ z.1 = 0) := by
  let r := min (min (s : ℝ) (1-s)) (min (t : ℝ) (1-t))
  have hr : 0 < r := lt_min (lt_min hs (sub_pos.mpr hs')) (lt_min ht (sub_pos.mpr ht'))
  let k := r / (Real.pi/2)
  have hk : 0 < k := by dsimp [k]; positivity
  let e := chartAffine (seg a b s) (k • (b-a)) (k • (d-c)) (by
    have hh : det (k • (b-a)) (k • (d-c)) = k^2 * det (b-a) (d-c) := by simp [det]; ring
    rw [hh]; exact mul_ne_zero (pow_ne_zero _ hk.ne') hn)
  let f (z : Plane) := e (Real.arctan z.1,Real.arctan z.2)
  have hArc : IsOpenEmbedding Real.arctan :=
    (isOpen_Ioo.isOpenEmbedding_subtypeVal).comp (Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding)
  have hscale (y : ℝ) : -r < k * Real.arctan y ∧ k * Real.arctan y < r := by
    have hh := Real.arctan_mem_Ioo y
    have hk' : k * (Real.pi / 2) = r := div_mul_cancel₀ _ (by positivity)
    have h₁ := mul_lt_mul_of_pos_left hh.1 hk
    have h₂ := mul_lt_mul_of_pos_left hh.2 hk
    rw [mul_neg, hk'] at h₁
    rw [hk'] at h₂
    exact ⟨h₁,h₂⟩
  have hEA (p : I) : e (((p : ℝ) - s) / k, 0) = seg a b p := by
    simp only [e, chartAffine_apply, smul_smul, div_mul_cancel₀ _ hk.ne', zero_mul, zero_smul, add_zero]
    change a + (s : ℝ) • (b-a) + ((p : ℝ)-s) • (b-a) = a + (p : ℝ) • (b-a)
    rw [add_assoc, ← add_smul]; congr 2; ring
  have hEB (p : I) : e (0, ((p : ℝ) - t) / k) = seg c d p := by
    simp only [e, chartAffine_apply, smul_smul, div_mul_cancel₀ _ hk.ne', zero_mul, zero_smul, add_zero,he]
    change c + (t : ℝ) • (d-c) + ((p : ℝ)-t) • (d-c) = c + (p : ℝ) • (d-c)
    rw [add_assoc, ← add_smul]; congr 2; ring
  refine ⟨f, e.isOpenEmbedding.comp (hArc.prodMap hArc), by simp [f, e, chartAffine_apply], ?_, ?_⟩
  · intro z
    constructor
    · rintro ⟨p,hp⟩
      exact Real.arctan_eq_zero_iff.mp (congrArg Prod.snd (e.injective ((hEA p).trans hp))).symm
    · intro hz
      have hsr : r ≤ min (s : ℝ) (1-s) := min_le_left _ _
      let p : I := ⟨(s : ℝ) + k * Real.arctan z.1, by
        constructor
        · linarith [(hscale z.1).1, min_le_left (s : ℝ) (1-s)]
        · linarith [(hscale z.1).2, min_le_right (s : ℝ) (1-s)]⟩
      refine ⟨p, (hEA p).symm.trans ?_⟩
      apply congrArg e
      apply Prod.ext
      · change ((s : ℝ) + k * Real.arctan z.1 - s) / k = Real.arctan z.1
        field_simp [hk.ne']; ring
      · simp [hz]
  · intro z
    constructor
    · rintro ⟨p,hp⟩
      exact Real.arctan_eq_zero_iff.mp (congrArg Prod.fst (e.injective ((hEB p).trans hp))).symm
    · intro hz
      have htr : r ≤ min (t : ℝ) (1-t) := min_le_right _ _
      let p : I := ⟨(t : ℝ) + k * Real.arctan z.2, by
        constructor
        · linarith [(hscale z.2).1, min_le_left (t : ℝ) (1-t)]
        · linarith [(hscale z.2).2, min_le_right (t : ℝ) (1-t)]⟩
      refine ⟨p, (hEB p).symm.trans ?_⟩
      apply congrArg e
      apply Prod.ext
      · simp [hz]
      · change ((t : ℝ) + k * Real.arctan z.2 - t) / k = Real.arctan z.2
        field_simp [hk.ne']; ring

lemma affine_bounds (a b : ℝ) (t : I) : min a b ≤ a + (t : ℝ) * (b-a) ∧ a + (t : ℝ) * (b-a) ≤ max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact ⟨by linarith [mul_nonneg t.2.1 (sub_nonneg.mpr h)], by nlinarith only [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr h)]⟩
  · rw [min_eq_right h, max_eq_left h]
    exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr h)], by linarith [mul_nonneg t.2.1 (sub_nonneg.mpr h)]⟩

lemma det_nonneg_sep {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < c*d) (hab : a + b = 1) : a*c + b*d ≠ 0 := by
  rcases mul_pos_iff.mp h with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · have h' : 0 < a * min c d + b * min c d := by rw [← add_mul, hab, one_mul]; exact lt_min hc hd
    exact (h'.trans_le (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha) (mul_le_mul_of_nonneg_left (min_le_right _ _) hb))).ne'
  · have h' : a * max c d + b * max c d < 0 := by rw [← add_mul, hab, one_mul]; exact max_lt hc hd
    exact ((add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha) (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)).trans_lt h').ne

lemma det_separates {p q a b : Plane}
    (h : 0 < det (q-p) (a-p) * det (q-p) (b-p)) (s t : I) : seg p q s ≠ seg a b t := by
  intro he
  have hz := det_seg_zero p q s
  rw [he, det_seg] at hz
  exact det_nonneg_sep (sub_nonneg.mpr t.2.2) t.2.1 h (by ring) hz

lemma disjoint_translated {p q a b : Plane}
    (h : 0 < det (q-p) (a-p) * det (q-p) (b-p) ∨ 0 < det (b-a) (p-a) * det (b-a) (q-a) ∨
      max p.2 q.2 < min a.2 b.2 ∨ max a.2 b.2 < min p.2 q.2) : Disjoint (range (seg p q)) (range (seg a b)) := by
  rw [disjoint_left]
  rintro x ⟨s,rfl⟩ ⟨t,ht⟩
  rcases h with h | h | h | h
  · exact det_separates h s t ht.symm
  · exact det_separates h t s ht
  · have h1 : (seg p q s).2 ≤ max p.2 q.2 := (affine_bounds p.2 q.2 s).2
    have h2 : min a.2 b.2 ≤ (seg a b t).2 := (affine_bounds a.2 b.2 t).1
    rw [ht] at h2
    linarith only [h1,h2,h]
  · have h1 : min p.2 q.2 ≤ (seg p q s).2 := (affine_bounds p.2 q.2 s).1
    have h2 : (seg a b t).2 ≤ max a.2 b.2 := (affine_bounds a.2 b.2 t).2
    rw [ht] at h2
    linarith only [h1,h2,h]

lemma pt_translated {p q w : Plane}
    (h : det (q-p) (w-p) ≠ 0 ∨ w.2 < min p.2 q.2 ∨ max p.2 q.2 < w.2 ∨ w.1 < min p.1 q.1 ∨ max p.1 q.1 < w.1) : w ∉ range (seg p q) := by
  rintro ⟨t,rfl⟩
  rcases h with h | h | h | h | h
  · exact h (det_seg_zero p q t)
  · exact h.not_ge (affine_bounds p.2 q.2 t).1
  · exact h.not_ge (affine_bounds p.2 q.2 t).2
  · exact h.not_ge (affine_bounds p.1 q.1 t).1
  · exact h.not_ge (affine_bounds p.1 q.1 t).2

set_option maxHeartbeats 3000000 in
lemma genericStraight {V L : Type*} {G : SimpleGraph V} (tag : L ≃ G.edgeSet)
    (p : V → Plane) (hp : Function.Injective p) (U W : L → V)
    (ends : ∀ i, (tag i).val = s(U i, W i)) (hne : ∀ i, U i ≠ W i)
    (hpt : ∀ i w, w ≠ U i → w ≠ W i → p w ∉ range (seg (p (U i)) (p (W i))))
    (mate : L → Option L)
    (hpair : ∀ i j, i ≠ j → Disjoint (range (seg (p (U i)) (p (W i)))) (range (seg (p (U j)) (p (W j)))) ∨
      (det (p (W i)-p (U i)) (p (W j)-p (U j)) ≠ 0 ∧ ((∃ v : V, v ∈ (tag i).val ∧ v ∈ (tag j).val) ∨ mate i = some j))) :
    ∃ a : EdgeArcs G, IsDrawing p a ∧ IsOnePlanar a := by
  let S (i : L) := seg (p (U i)) (p (W i))
  let a : EdgeArcs G := fun e => S (tag.symm e)
  have ha (i : L) : a (tag i) = S i := by simp [a]
  have tr (i : L) : edgeTrace a (tag i) = range (S i) := by unfold edgeTrace; rw [ha]
  have ve (i : L) (v : V) : p v ∈ range (S i) ↔ v ∈ (tag i).val := by
    rw [ends, Sym2.mem_iff]
    constructor
    · intro h
      by_contra! hn
      exact hpt i v hn.1 hn.2 h
    · rintro (rfl | rfl)
      · exact ⟨0, seg_zero _ _⟩
      · exact ⟨1, seg_one _ _⟩
  have draw : IsDrawing p a := by
    refine ⟨hp, ?_, ?_⟩
    · intro e
      obtain ⟨i,rfl⟩ := tag.surjective e
      refine ⟨?_, ?_, fun v hv => (ve i v).mp (tr i ▸ hv)⟩
      · rw [ha]; exact seg_injective (hp.ne (hne i))
      · rw [ha, ends]
        change ({seg (p (U i)) (p (W i)) 0,seg (p (U i)) (p (W i)) 1} : Set Plane) = _
        rw [seg_zero, seg_one]
        ext x
        simp only [mem_image, mem_ofPred_eq, Sym2.mem_iff, mem_insert_iff, mem_singleton_iff]
        aesop
    · intro e f hef x hx
      obtain ⟨i,rfl⟩ := tag.surjective e
      obtain ⟨j,rfl⟩ := tag.surjective f
      have hi := hx.1
      have hj := hx.2
      rw [tr] at hi hj
      by_cases hv : ∃ v, x = p v
      · obtain ⟨v,rfl⟩ := hv
        exact Or.inl ⟨v, (ve i v).mp hi, (ve j v).mp hj,rfl⟩
      · right
        have hn := (hpair i j (ne_of_apply_ne tag hef)).resolve_left (fun hd => disjoint_left.mp hd hi hj)
        obtain ⟨s, hs⟩ := hi
        obtain ⟨t, ht⟩ := hj
        have interior (i : L) (r : I) (he : S i r = x) : 0 < (r : ℝ) ∧ (r : ℝ) < 1 := by
          constructor
          · refine lt_of_le_of_ne r.2.1 fun hr => ?_
            have rr : r = 0 := Subtype.ext hr.symm
            rw [rr] at he
            exact hv ⟨U i, he.symm.trans (seg_zero _ _)⟩
          · refine lt_of_le_of_ne r.2.2 fun hr => ?_
            have rr : r = 1 := Subtype.ext hr
            rw [rr] at he
            exact hv ⟨W i, he.symm.trans (seg_one _ _)⟩
        obtain ⟨F, hF, hz, h₁, h₂⟩ := chart_seg (hs.trans ht.symm) (interior i s hs).1 (interior i s hs).2 (interior j t ht).1 (interior j t ht).2 hn.1
        exact ⟨F,hF,hz.trans hs,fun z => by rw [tr]; exact h₁ z,fun z => by rw [tr]; exact h₂ z⟩
  have unique (i j : L) (hdet : det (p (W i)-p (U i)) (p (W j)-p (U j)) ≠ 0) :
      (range (S i) ∩ range (S j)).Subsingleton := by
    rintro x ⟨⟨s,rfl⟩,⟨t,ht⟩⟩ y ⟨⟨u,rfl⟩,⟨v,hv⟩⟩
    exact congrArg (S i) (det_seg_unique hdet ht.symm hv.symm)
  have onlyMate (i j : L) (hn : i ≠ j) {x : Plane} (hx : x ∈ crossings a (tag i) (tag j)) :
      mate i = some j ∧ det (p (W i)-p (U i)) (p (W j)-p (U j)) ≠ 0 := by
    have ht' : x ∈ range (S i) ∩ range (S j) := by simpa only [tr] using cross_in_traces hx
    obtain ⟨hh,h'⟩ := (hpair i j hn).resolve_left (fun hd => disjoint_left.mp hd ht'.1 ht'.2)
    refine ⟨h'.resolve_left ?_, hh⟩
    rintro ⟨v,hi,hj⟩
    have he := unique i j hh ht' ⟨(ve i v).mpr hi, (ve j v).mpr hj⟩
    rw [he] at hx
    exact no_cross_vertex draw hx
  refine ⟨a, draw, ?_⟩
  intro e
  obtain ⟨i,rfl⟩ := tag.surjective e
  rintro ⟨f,x⟩ ⟨hfx,hx⟩ ⟨g,y⟩ ⟨hgy,hy⟩
  obtain ⟨j,rfl⟩ := tag.surjective f
  obtain ⟨k,rfl⟩ := tag.surjective g
  obtain ⟨hm,hh⟩ := onlyMate i j (ne_of_apply_ne tag hfx.symm) hx
  obtain ⟨hm',_⟩ := onlyMate i k (ne_of_apply_ne tag hgy.symm) hy
  have h : j = k := Option.some.inj (hm.symm.trans hm')
  subst k
  apply Prod.ext
  · rfl
  · exact unique i j hh (by simpa only [tr] using cross_in_traces hx) (by simpa only [tr] using cross_in_traces hy)

-- Seven parallel two-edge paths replace each edge of the triangular bipyramid.
-- A separate seven-edge path connects the apices.
abbrev VX := Fin 5 ⊕ ((Fin 9 × Fin 7) ⊕ Fin 6)
abbrev VT.{u} := ULift.{u} VX
abbrev ET := ((Fin 9 × Fin 7) × Bool) ⊕ Fin 7

def base (i : Fin 5) : VX := .inl i
def mid (e : Fin 9) (j : Fin 7) : VX := .inr (.inl (e,j))
def bend (i : Fin 6) : VX := .inr (.inr i)
def bv (n : Fin 8) : VX :=
  if h : n.val = 0 then base 3 else if h' : n.val < 7 then bend ⟨n.val-1, by omega⟩ else base 4

def uidx (e : Fin 9) : Fin 5 := ![0,0,1,0,1,2,0,1,2] e
def vidx (e : Fin 9) : Fin 5 := ![1,2,2,3,3,3,4,4,4] e
def tails : ET → VX
  | .inl ((e,_), false) => base (uidx e)
  | .inl ((e,j), true) => mid e j
  | .inr i => bv i.castSucc
def heads : ET → VX
  | .inl ((e,j), false) => mid e j
  | .inl ((e,_), true) => base (vidx e)
  | .inr i => bv i.succ
def Lab (i : Fin 9) (j : Fin 7) (b : Bool) : ET := .inl ((i,j),b)

set_option maxRecDepth 10000 in
lemma ends_ne : ∀ e, tails e ≠ heads e := by decide +kernel

def edgeId (e : ET) : Sym2 VT := s(ULift.up (tails e), ULift.up (heads e))
def CG : SimpleGraph VT := SimpleGraph.fromEdgeSet (range edgeId)
def clip (e : ET) : CG.edgeSet :=
  ⟨edgeId e, by
    unfold CG; rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨mem_range_self e, by simpa [edgeId, Sym2.diagSet] using ends_ne e⟩⟩
lemma clip_surj : Function.Surjective (clip : ET → (CG : SimpleGraph VT).edgeSet) := by
  rintro ⟨x,hx⟩
  unfold CG at hx
  rw [SimpleGraph.edgeSet_fromEdgeSet] at hx
  obtain ⟨i, hi⟩ := hx.1
  exact ⟨i, Subtype.ext hi⟩

def sameEnds (e f : ET) : Prop := (tails e = tails f ∧ heads e = heads f) ∨ (tails e = heads f ∧ heads e = tails f)
instance (e f : ET) : Decidable (sameEnds e f) := by unfold sameEnds; infer_instance
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
lemma tagUnique : ∀ e f : ET, e ≠ f → ¬ sameEnds e f := by decide +kernel

lemma clip_inj : Function.Injective (clip : ET → (CG : SimpleGraph VT).edgeSet) := by
  intro e f h
  by_contra hn
  have he : edgeId e = edgeId f := congrArg Subtype.val h
  exact tagUnique e f hn (by simpa only [sameEnds, edgeId, Sym2.eq_iff, ULift.up_inj] using he)

@[simp] lemma clip_mem (e : ET) (v : VT) : v ∈ (clip e).val ↔ v.down = tails e ∨ v.down = heads e := by cases v; simp [clip,edgeId]

def common (e f : ET) : Prop := tails e = tails f ∨ tails e = heads f ∨ heads e = tails f ∨ heads e = heads f
instance (e f : ET) : Decidable (common e f) := by unfold common; infer_instance
lemma common_iff (e f : ET) : common e f ↔ ∃ v : VT, v ∈ (clip e).val ∧ v ∈ (clip f).val := by
  simp only [clip_mem]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨⟨tails e⟩,Or.inl rfl,Or.inl h⟩
    · exact ⟨⟨tails e⟩,Or.inl rfl,Or.inr h⟩
    · exact ⟨⟨heads e⟩,Or.inr rfl,Or.inl h⟩
    · exact ⟨⟨heads e⟩,Or.inr rfl,Or.inr h⟩
  · rintro ⟨v,h,h'⟩
    rcases h with h | h <;> rcases h' with h' | h' <;> simp [common, h.symm.trans h']

def xy (v : VX) : ℤ × ℤ :=
  match v with
  | .inl i => ![(0,0),(12000,0),(6000,12000),(6000,4000),(6000,-6000)] i
  | .inr (.inl (e,j)) =>
    let d := (j.val : ℤ) + 1
    ![(3000,-3*d),(3000,6000+d),(9000,6000+d),(3000,2000+d),(9000,2000+d),
      (6000+d,8000),(3000,-3000+d),(9000,-3000+d),(-12000+d,3000)] e
  | .inr (.inr i) => (if i.val % 2 = 0 then 6001 else 5999, -3-2*(i.val : ℤ))

def sideZ (p q a : ℤ × ℤ) : ℤ := (q.1-p.1)*(a.2-p.2)-(q.2-p.2)*(a.1-p.1)
def sepZ (p q a b : ℤ × ℤ) : Prop :=
  0 < sideZ p q a * sideZ p q b ∨ 0 < sideZ a b p * sideZ a b q ∨ max p.2 q.2 < min a.2 b.2 ∨ max a.2 b.2 < min p.2 q.2
instance (p q a b : ℤ × ℤ) : Decidable (sepZ p q a b) := by unfold sepZ; infer_instance

def mate (e : ET) : Option ET := match e with
  | .inl ((i,j),true) => if i = 0 then some (.inr j) else none
  | .inr j => some (.inl ((0,j),true))
  | _ => none
def twoDetZ (p q a b : ℤ × ℤ) : ℤ := (q.1-p.1)*(b.2-a.2)-(q.2-p.2)*(b.1-a.1)
def isPairOK (e f : ET) : Prop :=
    let p := xy (tails e)
    let q := xy (heads e)
    let a := xy (tails f)
    let b := xy (heads f)
    sepZ p q a b ∨ (twoDetZ p q a b ≠ 0 ∧ (common e f ∨ mate e = some f))
instance (e f : ET) : Decidable (isPairOK e f) := by dsimp [isPairOK]; infer_instance
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
lemma pair_cert : ∀ e f : ET, e ≠ f → isPairOK e f := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
lemma pt_cert : ∀ (e : ET) (w : VX), w ≠ tails e → w ≠ heads e →
    let p := xy (tails e)
    let q := xy (heads e)
    let a := xy w
    sideZ p q a ≠ 0 ∨ a.2 < min p.2 q.2 ∨ max p.2 q.2 < a.2 ∨ a.1 < min p.1 q.1 ∨ max p.1 q.1 < a.1 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma xy_sep : ∀ u v : VX, xy u = xy v → u = v := by decide +kernel

noncomputable def coords (x : VT) : Plane := ((xy x.down).1, (xy x.down).2)
lemma coords_inj : Function.Injective (coords : VT → Plane) := by
  intro x y h
  apply ULift.ext
  apply xy_sep
  apply Prod.ext
  · have h' := congrArg Prod.fst h
    change ((xy x.down).1 : ℝ) = (xy y.down).1 at h'
    exact_mod_cast h'
  · have h' := congrArg Prod.snd h
    change ((xy x.down).2 : ℝ) = (xy y.down).2 at h'
    exact_mod_cast h'

set_option maxHeartbeats 3000000 in
lemma drawing_exists : ∃ a : EdgeArcs (CG : SimpleGraph VT), IsDrawing coords a ∧ IsOnePlanar a := by
  let E := Equiv.ofBijective (clip : ET → (CG : SimpleGraph VT).edgeSet) ⟨clip_inj,clip_surj⟩
  refine genericStraight E coords coords_inj (fun e => ULift.up (tails e)) (fun e => ULift.up (heads e)) (fun _ => rfl)
    (fun e hn => ends_ne e (congrArg ULift.down hn)) ?_ mate ?_
  · intro e w h1 h2
    apply pt_translated
    have hz := pt_cert e w.down (fun h => h1 (ULift.ext _ _ h)) (fun h => h2 (ULift.ext _ _ h))
    dsimp [sideZ] at hz
    simp only [coords, det, Prod.fst_sub, Prod.snd_sub]
    exact_mod_cast hz
  · intro e f hn
    have hc := pair_cert e f hn
    dsimp [isPairOK] at hc
    rcases hc with hs|⟨hd,hc⟩
    · left; apply disjoint_translated
      dsimp [sepZ,sideZ] at hs
      simp only [coords, det, Prod.fst_sub, Prod.snd_sub]
      exact_mod_cast hs
    · right
      constructor
      · dsimp [twoDetZ] at hd
        simp only [coords, det, Prod.fst_sub, Prod.snd_sub]
        exact_mod_cast hd
      · exact hc.imp (common_iff e f).mp id

def S0 : Set VT := {ULift.up (base 3), ULift.up (base 4)}
lemma S0_size : (S0 : Set VT).encard ≤ 2 := by unfold S0; rw [encard_pair (by simp [base])]
def blue : VX → Bool
  | .inr (.inr _) => true
  | _ => false

def inside (x : VX) : Prop := x ≠ base 3 ∧ x ≠ base 4
instance (x : VX) : Decidable (inside x) := by unfold inside; infer_instance
@[simp] lemma not_mem_S0 (x : VT) : x ∉ S0 ↔ inside x.down := by cases x; simp [S0, inside, not_or]

set_option maxRecDepth 10000 in
lemma colCert : ∀ e, inside (tails e) → inside (heads e) → blue (tails e) = blue (heads e) := by decide +kernel
lemma colAdj (u v : ↥((S0 : Set VT)ᶜ)) (h : (deleteVertices CG S0).Adj u v) : blue u.val.down = blue v.val.down := by
  have h' : CG.Adj u.val v.val := h
  rw [CG, SimpleGraph.fromEdgeSet_adj] at h'
  obtain ⟨e, he⟩ := h'.1
  have hu : inside u.val.down := (not_mem_S0 _).mp u.property
  have hv : inside v.val.down := (not_mem_S0 _).mp v.property
  rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    have ha' := congrArg ULift.down ha <;> have hb' := congrArg ULift.down hb
  · change tails e = u.val.down at ha'
    change heads e = v.val.down at hb'
    simpa only [← ha',← hb'] using colCert e ((ha'.symm) ▸ hu) ((hb'.symm) ▸ hv)
  · change tails e = v.val.down at ha'
    change heads e = u.val.down at hb'
    simpa only [← ha',← hb'] using (colCert e ((ha'.symm) ▸ hv) ((hb'.symm) ▸ hu)).symm
lemma colReach (u v : ↥((S0 : Set VT)ᶜ)) (h : (deleteVertices CG S0).Reachable u v) : blue u.val.down = blue v.val.down := by
  rcases h with ⟨w⟩
  induction w with
  | nil => rfl
  | cons h _ ih => exact (colAdj _ _ h).trans ih
lemma S0_sep : IsSeparator CG (S0 : Set VT) := by
  refine ⟨⟨ULift.up (base 0), (not_mem_S0 _).mpr (by decide)⟩, ⟨ULift.up (bend 0), (not_mem_S0 _).mpr (by decide)⟩, fun h => ?_⟩
  exact Bool.false_ne_true (colReach _ _ h)

lemma internalCert : ∀ (i : Fin 9) (j : Fin 7) (b : Bool), i.val < 3 →
    inside (tails (Lab i j b)) ∧ inside (heads (Lab i j b)) ∧ blue (tails (Lab i j b)) = false := by decide +kernel
lemma pathCert : ∀ (i : Fin 7), i ≠ 0 → i ≠ 6 →
    inside (tails (.inr i)) ∧ inside (heads (.inr i)) ∧ blue (tails (.inr i)) = true := by decide
lemma forbidden {a : EdgeArcs (CG : SimpleGraph VT)} (h : NoIntercomponentCrossings S0 a)
    (i : Fin 9) (j : Fin 7) (b : Bool) (hi : i.val < 3) (k : Fin 7) (hk₀ : k ≠ 0) (hk₆ : k ≠ 6) :
    crossings a (clip (.inr k)) (clip (Lab i j b)) = ∅ := by
  obtain ⟨ht, hh, hb⟩ := internalCert i j b hi
  obtain ⟨ht', hh', hb'⟩ := pathCert k hk₀ hk₆
  apply h
  · intro v hv
    rw [clip_mem] at hv
    rw [not_mem_S0]
    rcases hv with hv | hv <;> rw [hv] <;> assumption
  · intro v hv
    rw [clip_mem] at hv
    rw [not_mem_S0]
    rcases hv with hv | hv <;> rw [hv] <;> assumption
  · refine ⟨⟨ULift.up (tails (.inr k)), (not_mem_S0 _).mpr ht'⟩,
      ⟨ULift.up (tails (Lab i j b)), (not_mem_S0 _).mpr ht⟩, by simp, by simp, ?_⟩
    intro hr
    have hc := colReach _ _ hr
    change blue (tails (.inr k)) = blue (tails (Lab i j b)) at hc
    rw [hb',hb] at hc
    cases hc

-- Pick one path in each bundle, avoiding all crossing partners that matter.
def ind (i k : Fin 9) : Prop := uidx i ≠ uidx k ∧ uidx i ≠ vidx k ∧ vidx i ≠ uidx k ∧ vidx i ≠ vidx k
instance (i k : Fin 9) : Decidable (ind i k) := by unfold ind; infer_instance
lemma triangle_ind : ∀ i k : Fin 9, i < k → k.val < 3 → ¬ ind i k := by decide

def earlier (k : Fin 9) : Finset (Fin 9 × Bool) := Finset.univ.filter fun x => x.1 < k ∧ ind x.1 k
lemma earlier_count : ∀ k, (earlier k).card < 7 := by decide +kernel

lemma bundle_select {T : Type*} (R : T → T → Prop) (hu : ∀ e f g, R e f → R e g → f = g)
    (F : Finset T) (hF : F.card < 7) (E : Fin 7 → Bool → T)
    (hE : ∀ j k b c, E j b = E k c → j = k) :
    ∃ j, ∀ e ∈ F, ∀ b, ¬ R e (E j b) := by
  classical
  by_contra! h
  choose bad hbad b hb using h
  let φ (j : Fin 7) : ↥F := ⟨bad j, hbad j⟩
  have hi : Function.Injective φ := by
    intro j k hjk
    have he : bad j = bad k := congrArg Subtype.val hjk
    exact hE _ _ _ _ (hu _ _ _ (hb j) (he ▸ hb k))
  have hh := Fintype.card_le_of_injective φ hi
  simp [hF.not_ge] at hh

lemma all_select (R : ET → ET → Prop) (hu : ∀ e f g, R e f → R e g → f = g) :
    ∃ pick : Fin 9 → Fin 7,
      (∀ i k, i < k → ind i k → ∀ b c, ¬ R (Lab i (pick i) b) (Lab k (pick k) c)) ∧
      (∀ k : Fin 9, k.val < 3 → ∀ b, ¬ R (.inr 0) (Lab k (pick k) b) ∧ ¬ R (.inr 6) (Lab k (pick k) b)) := by
  classical
  have ht (n : ℕ) (hn : n ≤ 9) : ∃ pick : Fin 9 → Fin 7,
      (∀ i k : Fin 9, i < k → k.val < n → ind i k → ∀ b c, ¬ R (Lab i (pick i) b) (Lab k (pick k) c)) ∧
      (∀ k : Fin 9, k.val < n → k.val < 3 → ∀ b, ¬ R (.inr 0) (Lab k (pick k) b) ∧ ¬ R (.inr 6) (Lab k (pick k) b)) := by
    induction n with
    | zero => exact ⟨fun _ => 0, fun _ _ _ hk => (Nat.not_lt_zero _ hk).elim, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
    | succ n ih =>
      obtain ⟨p,hp,hq⟩ := ih (by omega)
      let k : Fin 9 := ⟨n, by omega⟩
      let F : Finset ET := if k.val < 3 then {Sum.inr 0, Sum.inr 6} else
        (earlier k).image (fun x => Lab x.1 (p x.1) x.2)
      have hF : F.card < 7 := by
        dsimp [F]
        split
        · decide
        · exact (Finset.card_image_le).trans_lt (earlier_count k)
      obtain ⟨j,hj⟩ := bundle_select R hu F hF (fun j b => Lab k j b) (fun _ _ _ _ h => by
        simp only [Lab, Sum.inl.injEq, Prod.mk.injEq] at h
        exact h.1.2)
      refine ⟨Function.update p k j, ?_, ?_⟩
      · intro i k' hik hk' hid b c
        have hiki : i ≠ k := by
          intro hi; subst i
          change n < k'.val at hik
          omega
        by_cases he : k' = k
        · subst k'
          rw [Function.update_of_ne hiki, Function.update_self]
          have hk3 : ¬ k.val < 3 := fun hk3 => triangle_ind i k hik hk3 hid
          apply hj _ _ c
          dsimp [F]
          rw [if_neg hk3]
          apply Finset.mem_image.mpr
          exact ⟨(i,b), by simp [earlier,hik,hid], rfl⟩
        · rw [Function.update_of_ne hiki, Function.update_of_ne he]
          apply hp i k' hik _ hid b c
          have hk'ne : k'.val ≠ n := fun hh => he (Fin.ext hh)
          omega
      · intro l hl h3 b
        by_cases he : l = k
        · subst l
          rw [Function.update_self]
          have hF' : F = {Sum.inr 0, Sum.inr 6} := if_pos h3
          exact ⟨hj _ (by simp [hF']) b, hj _ (by simp [hF']) b⟩
        · rw [Function.update_of_ne he]
          have h'l : l.val ≠ n := fun hh => he (Fin.ext hh)
          exact hq l (by omega) h3 b
  obtain ⟨p,hp,hq⟩ := ht 9 le_rfl
  exact ⟨p, fun i k h => hp i k h k.isLt, fun k => hq k k.isLt⟩

lemma common_ind (i k : Fin 9) (j l : Fin 7) (b c : Bool) (h : ind i k) : ¬ common (Lab i j b) (Lab k l c) := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have hik : i ≠ k := fun he => h1 (congrArg uidx he)
  cases b <;> cases c <;> simp [common, Lab, tails, heads, base, mid, h1,h2,h3,h4,hik]
set_option maxRecDepth 10000 in
lemma between_cert : ∀ (i : Fin 9) (j : Fin 7) (k : Fin 7) (b : Bool), i.val < 3 → ¬ common (.inr k) (Lab i j b) := by decide +kernel
lemma base_avoid (i : Fin 9) (j : Fin 7) (b : Bool) (k : Fin 5) (h1 : k ≠ uidx i) (h2 : k ≠ vidx i) :
    base k ≠ tails (Lab i j b) ∧ base k ≠ heads (Lab i j b) := by
  cases b <;> simp [Lab, tails, heads, base, mid,h1,h2]
set_option maxRecDepth 10000 in
lemma base_avoid_b : ∀ (k : Fin 5) (j : Fin 7), k ≠ 3 → k ≠ 4 → base k ≠ tails (.inr j) ∧ base k ≠ heads (.inr j) := by decide +kernel
lemma triangle_filter : ∀ i : Fin 9, uidx i ≠ 3 → uidx i ≠ 4 → vidx i ≠ 3 → vidx i ≠ 4 → i.val < 3 := by decide

abbrev K := Fin 9 ⊕ Unit

def lo : K → Fin 5 | .inl i => uidx i | .inr _ => 3
def hi : K → Fin 5 | .inl i => vidx i | .inr _ => 4
lemma covers : ∀ i j : Fin 5, i < j → ∃ e : K, lo e = i ∧ hi e = j := by decide
lemma path_mem_or {a b c : Plane} (u : Path a b) (v : Path b c) {x : Plane} (h : x ∈ range (u.trans v)) : x ∈ range u ∨ x ∈ range v := by
  have h' : x ∈ range u ∪ range v := (Path.trans_range u v) ▸ h
  exact h'

lemma path_from_edge {V : Type*} {G : SimpleGraph V} {p : V → Plane} {a : EdgeArcs G}
    (hd : IsDrawing p a) (e : G.edgeSet) (u v : V) (he : e.val = s(u,v)) :
    ∃ q : Path (p u) (p v), range q = edgeTrace a e := by
  have hh := (hd.2.1 e).2.1
  rw [he] at hh
  have hpair : ({a e 0,a e 1} : Set Plane) = {p u,p v} := by
    rw [hh]
    ext z
    simp only [mem_image, mem_ofPred_eq, Sym2.mem_iff, mem_insert_iff, mem_singleton_iff]
    aesop
  rcases pair_eq_pair_iff.mp hpair with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · exact ⟨⟨a e,h0,h1⟩,rfl⟩
  · let q : Path (p v) (p u) := ⟨a e,h0,h1⟩
    exact ⟨q.symm, Path.symm_range q⟩

lemma extract_paths {p : VT → Plane} {a : EdgeArcs CG} (hd : IsDrawing p a)
    (named : ∀ e : ET, ∃ q : Path (p (ULift.up (tails e))) (p (ULift.up (heads e))), range q = edgeTrace a (clip e))
    (pick : Fin 9 → Fin 7)
    (hpi : ∀ i k, i < k → ind i k → ∀ b c,
      Disjoint (edgeTrace a (clip (Lab i (pick i) b))) (edgeTrace a (clip (Lab k (pick k) c))))
    (hpb : ∀ (i : Fin 9), i.val < 3 → ∀ j b,
      Disjoint (edgeTrace a (clip (.inr j))) (edgeTrace a (clip (Lab i (pick i) b)))) :
    let P := fun i : Fin 5 => p (ULift.up (base i))
    ∃ q : ∀ i j : Fin 5, i < j → Path (P i) (P j),
      (∀ i j k (h : i < j), k ≠ i → k ≠ j → P k ∉ range (q i j h)) ∧
      (∀ i j k l (h : i < j) (h' : k < l), i ≠ k → i ≠ l → j ≠ k → j ≠ l → Disjoint (range (q i j h)) (range (q k l h'))) := by
  classical
  dsimp only
  let P (i : Fin 5) := p (ULift.up (base i))
  choose f hf using named
  let A (i : Fin 9) : Path (P (uidx i)) (P (vidx i)) := (f (Lab i (pick i) false)).trans (f (Lab i (pick i) true))
  let B : Path (P 3) (P 4) := ((((((f (.inr 0)).trans (f (.inr 1))).trans (f (.inr 2))).trans
    (f (.inr 3))).trans (f (.inr 4))).trans (f (.inr 5))).trans (f (.inr 6))
  have hA (i : Fin 9) {x : Plane} (hx : x ∈ range (A i)) : ∃ b, x ∈ edgeTrace a (clip (Lab i (pick i) b)) := by
    rcases path_mem_or (f (Lab i (pick i) false)) (f (Lab i (pick i) true)) hx with h | h
    · exact ⟨false, hf _ ▸ h⟩
    · exact ⟨true, hf _ ▸ h⟩
  have hB {x : Plane} (hx : x ∈ range B) : ∃ k : Fin 7, x ∈ edgeTrace a (clip (.inr k)) := by
    rcases path_mem_or _ (f (.inr 6)) hx with h | h
    swap
    · exact ⟨6,hf _ ▸ h⟩
    rcases path_mem_or _ (f (.inr 5)) h with h | h
    swap
    · exact ⟨5,hf _ ▸ h⟩
    rcases path_mem_or _ (f (.inr 4)) h with h | h
    swap
    · exact ⟨4,hf _ ▸ h⟩
    rcases path_mem_or _ (f (.inr 3)) h with h | h
    swap
    · exact ⟨3,hf _ ▸ h⟩
    rcases path_mem_or _ (f (.inr 2)) h with h | h
    swap
    · exact ⟨2,hf _ ▸ h⟩
    rcases path_mem_or _ (f (.inr 1)) h with h | h
    · exact ⟨0,hf _ ▸ h⟩
    · exact ⟨1,hf _ ▸ h⟩
  let qK : (e : K) → Path (P (lo e)) (P (hi e))
    | .inl i => A i
    | .inr _ => B
  have hv (e : K) (k : Fin 5) (h₁ : k ≠ lo e) (h₂ : k ≠ hi e) : P k ∉ range (qK e) := by
    intro hx
    have hn (t : ET) (ht : P k ∈ edgeTrace a (clip t)) : base k = tails t ∨ base k = heads t :=
      (clip_mem _ _).mp ((hd.2.1 (clip t)).2.2 (ULift.up (base k)) ht)
    cases e with
    | inl i =>
      obtain ⟨b,hb⟩ := hA i hx
      obtain ⟨h',h''⟩ := base_avoid i (pick i) b k h₁ h₂
      exact (hn _ hb).elim h' h''
    | inr c =>
      obtain ⟨j,hj⟩ := hB hx
      obtain ⟨h',h''⟩ := base_avoid_b k j h₁ h₂
      exact (hn _ hj).elim h' h''
  have AA (i k : Fin 9) (hk : i < k) (h : ind i k) : Disjoint (range (A i)) (range (A k)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨b,hb⟩ := hA i hx
    obtain ⟨c,hc⟩ := hA k hy
    exact disjoint_left.mp (hpi i k hk h b c) hb hc
  have AB (i : Fin 9) (h : i.val < 3) : Disjoint (range B) (range (A i)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨j,hj⟩ := hB hx
    obtain ⟨b,hb⟩ := hA i hy
    exact disjoint_left.mp (hpb i h j b) hj hb
  have hK (e f : K) (h₁ : lo e ≠ lo f) (h₂ : lo e ≠ hi f) (h₃ : hi e ≠ lo f) (h₄ : hi e ≠ hi f) :
      Disjoint (range (qK e)) (range (qK f)) := by
    cases e with
    | inl i =>
      cases f with
      | inl k =>
        have hn : i ≠ k := fun h => h₁ (congrArg uidx h)
        rcases hn.lt_or_gt with h | h
        · exact AA i k h ⟨h₁,h₂,h₃,h₄⟩
        · exact (AA k i h ⟨h₁.symm,h₃.symm,h₂.symm,h₄.symm⟩).symm
      | inr u => exact (AB i (triangle_filter i h₁ h₂ h₃ h₄)).symm
    | inr u =>
      cases f with
      | inl k => exact AB k (triangle_filter k h₁.symm h₃.symm h₂.symm h₄.symm)
      | inr v => exact (h₁ rfl).elim
  choose e he using covers
  let q (i j : Fin 5) (h : i < j) : Path (P i) (P j) :=
    (qK (e i j h)).cast (congrArg P (he i j h).1.symm) (congrArg P (he i j h).2.symm)
  refine ⟨q, ?_, ?_⟩
  · intro i j k h h₁ h₂
    simpa only [q, Path.cast_coe] using hv (e i j h) k (by rwa [(he i j h).1]) (by rwa [(he i j h).2])
  · intro i j k l h h' h₁ h₂ h₃ h₄
    simpa only [q, Path.cast_coe] using hK (e i j h) (e k l h') (by rwa [(he i j h).1,(he k l h').1])
      (by rwa [(he i j h).1,(he k l h').2]) (by rwa [(he i j h).2,(he k l h').1]) (by rwa [(he i j h).2,(he k l h').2])

-- Angle lifts on the squares of pairs of independent edges give a parity obstruction.
noncomputable def unitDir (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    change dist (z / (‖z‖ : ℂ)) 0 = 1
    rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]⟩
lemma continuous_unitDir {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (hf : Continuous f) (hn : ∀ x, f x ≠ 0) : Continuous (fun x => unitDir (f x) (hn x)) := by
  apply Continuous.subtype_mk
  exact hf.div (Complex.continuous_ofReal.comp hf.norm) (fun x => by exact_mod_cast norm_ne_zero_iff.mpr (hn x))
lemma unitDir_neg (z : ℂ) (hz : z ≠ 0) :
    unitDir (-z) (neg_ne_zero.mpr hz) = Circle.exp Real.pi * unitDir z hz := by
  apply Subtype.ext
  change -z / (‖-z‖ : ℂ) = (Circle.exp Real.pi : ℂ) * (z / (‖z‖ : ℂ))
  rw [Circle.coe_exp, Complex.exp_pi_mul_I, norm_neg, neg_div, neg_one_mul]
lemma unitDir_sub_rev (a b : ℂ) (h : a ≠ b) :
    unitDir (b - a) (sub_ne_zero.mpr h.symm) = Circle.exp Real.pi * unitDir (a - b) (sub_ne_zero.mpr h) := by
  simpa only [neg_sub] using unitDir_neg (a - b) (sub_ne_zero.mpr h)
instance : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
instance : LocallyPathConnectedSpace I := Convex.locallyPathConnectedSpace _ (convex_Icc (0 : ℝ) 1)
lemma expLifts {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (f : C(X, Circle)) (x : X) : ∃ g : C(X, ℝ), ∀ y, Circle.exp (g y) = f y := by
  obtain ⟨g, ⟨_, hg⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f x (Complex.arg (f x : ℂ)) (Circle.exp_arg (f x))
  exact ⟨g, congrFun hg⟩
lemma phaseInc {f g : C(I, ℝ)} (h : ∀ t, Circle.exp (f t) = Circle.exp (g t)) : f 1 - f 0 = g 1 - g 0 := by
  let k : C(I, ℝ) := ⟨fun t => g t + (f 0 - g 0), g.continuous.add continuous_const⟩
  let F : C(I, Circle) := Circle.exp.comp f
  obtain ⟨l, _, hu⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F 0 (f 0) rfl
  have h₁ : f = l := hu f ⟨rfl, rfl⟩
  have h₂ : k = l := hu k ⟨by dsimp [k]; ring, by
    funext t
    change Circle.exp (g t + (f 0 - g 0)) = Circle.exp (f t)
    rw [Circle.exp_add, Circle.exp_sub, h t, h 0, div_self', mul_one]⟩
  have hh := congrArg (fun c : C(I, ℝ) => c 1) (h₁.trans h₂.symm)
  dsimp [k] at hh
  linarith
lemma incrementsSquare (a b : C(I, ℂ)) (h : ∀ s t, a s ≠ b t)
    (f₀ f₁ g₀ g₁ : C(I, ℝ))
    (hf₀ : ∀ s, Circle.exp (f₀ s) = unitDir (a s - b 0) (sub_ne_zero.mpr (h s 0)))
    (hf₁ : ∀ s, Circle.exp (f₁ s) = unitDir (a s - b 1) (sub_ne_zero.mpr (h s 1)))
    (hg₀ : ∀ t, Circle.exp (g₀ t) = unitDir (b t - a 0) (sub_ne_zero.mpr (Ne.symm (h 0 t))))
    (hg₁ : ∀ t, Circle.exp (g₁ t) = unitDir (b t - a 1) (sub_ne_zero.mpr (Ne.symm (h 1 t)))) :
    (f₀ 1 - f₀ 0) + (g₁ 1 - g₁ 0) = (f₁ 1 - f₁ 0) + (g₀ 1 - g₀ 0) := by
  let d (x : I × I) := a x.1 - b x.2
  let hd (x : I × I) : d x ≠ 0 := sub_ne_zero.mpr (h x.1 x.2)
  let U : C(I × I, Circle) := ⟨fun x => unitDir (d x) (hd x),
    continuous_unitDir ((a.continuous.comp continuous_fst).sub (b.continuous.comp continuous_snd)) hd⟩
  obtain ⟨A, hA⟩ := expLifts U (0, 0)
  let F (t : I) : C(I, ℝ) := ⟨fun s => A (s, t), A.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let G (s : I) : C(I, ℝ) := ⟨fun t => A (s, t) + Real.pi, (A.continuous.comp (continuous_const.prodMk continuous_id)).add continuous_const⟩
  have hF₀ := phaseInc (f := F 0) (g := f₀) (fun s => (hA (s, 0)).trans (hf₀ s).symm)
  have hF₁ := phaseInc (f := F 1) (g := f₁) (fun s => (hA (s, 1)).trans (hf₁ s).symm)
  have hG (s t : I) : Circle.exp (G s t) = unitDir (b t - a s) (sub_ne_zero.mpr (Ne.symm (h s t))) := by
    change Circle.exp (A (s, t) + Real.pi) = _
    rw [add_comm, Circle.exp_add, hA (s, t)]
    exact (unitDir_sub_rev (a s) (b t) (h s t)).symm
  have hG₀ := phaseInc (f := G 0) (g := g₀) (fun t => (hG 0 t).trans (hg₀ t).symm)
  have hG₁ := phaseInc (f := G 1) (g := g₁) (fun t => (hG 1 t).trans (hg₁ t).symm)
  dsimp [F, G] at hF₀ hF₁ hG₀ hG₁
  linarith

lemma fiveIntObstruction (N : Fin 5 → Fin 5 → Fin 5 → ℤ)
    (H : ∀ i j k l, i < j → k < l → i < k → j ≠ k → j ≠ l →
      N i j k + N k l j - N i j l - N k l i = if k < j ∧ j < l then -1 else 0) : False := by
  have h1 := H 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := H 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 := H 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 := H 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 := H 0 2 1 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 := H 0 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7 := H 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8 := H 0 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9 := H 0 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10 := H 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11 := H 0 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12 := H 0 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13 := H 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14 := H 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h15 := H 1 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs := congrArg (fun x : ℤ => (x : ZMod 2))
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15)
  norm_num [Fin.lt_def] at hs
  ring_nf at hs
  simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero, sub_zero] at hs
  exact (show (0 : ZMod 2) ≠ -5 by decide) hs

lemma phase_of_vertex (p : Fin 5 → ℂ) (hp : Function.Injective p) :
  ∃ θ : Fin 5 → Fin 5 → ℝ,
    (∀ i j (h : i ≠ j), Circle.exp (θ i j) = unitDir (p i - p j) (sub_ne_zero.mpr (hp.ne h))) ∧
    (∀ i j, i < j → θ j i = θ i j + Real.pi) := by
  classical
  let φ (i j : Fin 5) (h : i ≠ j) := Complex.arg (unitDir (p i - p j) (sub_ne_zero.mpr (hp.ne h)) : ℂ)
  let θ (i j : Fin 5) := if h : i < j then φ i j h.ne else if h : j < i then φ j i h.ne + Real.pi else 0
  refine ⟨θ, ?_, ?_⟩
  · intro i j hij
    rcases hij.lt_or_gt with h | h
    · simpa only [θ, dif_pos h, φ] using Circle.exp_arg (unitDir (p i - p j) (sub_ne_zero.mpr (hp.ne hij)))
    · simpa only [θ, dif_neg h.not_gt, dif_pos h, φ, Circle.exp_add, Circle.exp_arg, mul_comm] using (unitDir_sub_rev (p j) (p i) (hp.ne hij.symm)).symm
  · intro i j hij
    simp [θ, hij, hij.not_gt]

set_option maxHeartbeats 3000000 in
lemma fivePaths (p : Fin 5 → ℂ) (hp : Function.Injective p) (a : Fin 5 → Fin 5 → C(I, ℂ))
    (h0 : ∀ i j, i < j → a i j 0 = p i)
    (h1 : ∀ i j, i < j → a i j 1 = p j)
    (hv : ∀ i j k, i < j → k ≠ i → k ≠ j → ∀ t, a i j t ≠ p k)
    (hd : ∀ i j k l, i < j → k < l → i < k → j ≠ k → j ≠ l → ∀ t u, a i j t ≠ a k l u) : False := by
  classical
  obtain ⟨θ,hθ,hrs⟩ := phase_of_vertex p hp
  have hFF (i j k : Fin 5) (h : i < j) (hi : k ≠ i) (hj : k ≠ j) : ∃ F : C(I, ℝ), ∀ t,
      Circle.exp (F t) = unitDir (a i j t - p k) (sub_ne_zero.mpr (hv i j k h hi hj t)) := by
    exact expLifts ⟨_, continuous_unitDir ((a i j).continuous.sub continuous_const)
      (fun t => sub_ne_zero.mpr (hv i j k h hi hj t))⟩ 0
  let F (i j k : Fin 5) : C(I,ℝ) := if h : i < j ∧ k ≠ i ∧ k ≠ j then Classical.choose (hFF i j k h.1 h.2.1 h.2.2) else ContinuousMap.const _ 0
  have hF (i j k : Fin 5) (h : i < j) (hi : k ≠ i) (hj : k ≠ j) (t : I) :
      Circle.exp (F i j k t) = unitDir (a i j t - p k) (sub_ne_zero.mpr (hv i j k h hi hj t)) := by
    simpa only [F, dif_pos (And.intro h (And.intro hi hj))] using Classical.choose_spec (hFF i j k h hi hj) t
  have hex (i j k : Fin 5) (h : i < j) (hi : k ≠ i) (hj : k ≠ j) : ∃ n : ℤ,
      F i j k 1 - F i j k 0 = θ j k - θ i k + n * (2 * Real.pi) := by
    have he0 : Circle.exp (F i j k 0) = Circle.exp (θ i k) := by
      rw [hθ i k hi.symm]
      simpa only [h0 i j h] using hF i j k h hi hj 0
    have he1 : Circle.exp (F i j k 1) = Circle.exp (θ j k) := by
      rw [hθ j k hj.symm]
      simpa only [h1 i j h] using hF i j k h hi hj 1
    obtain ⟨n0, hn0⟩ := Circle.exp_eq_exp.mp he0
    obtain ⟨n1, hn1⟩ := Circle.exp_eq_exp.mp he1
    refine ⟨n1 - n0, ?_⟩
    push_cast
    linarith
  let N (i j k : Fin 5) := if h : i < j ∧ k ≠ i ∧ k ≠ j then Classical.choose (hex i j k h.1 h.2.1 h.2.2) else 0
  have H (i j k : Fin 5) (h : i < j) (hi : k ≠ i) (hj : k ≠ j) :
      F i j k 1 - F i j k 0 = θ j k - θ i k + N i j k * (2 * Real.pi) := by
    simpa only [N, dif_pos (And.intro h (And.intro hi hj))] using Classical.choose_spec (hex i j k h hi hj)
  apply fiveIntObstruction N
  intro i j k l hij hkl hik hjk hjl
  have hil := hik.trans hkl
  have hr := incrementsSquare (a i j) (a k l) (hd i j k l hij hkl hik hjk hjl)
      (F i j k) (F i j l) (F k l i) (F k l j)
      (fun s => by simpa only [h0 k l hkl] using hF i j k hij hik.ne.symm hjk.symm s)
      (fun s => by simpa only [h1 k l hkl] using hF i j l hij hil.ne.symm hjl.symm s)
      (fun t => by simpa only [h0 i j hij] using hF k l i hkl hik.ne hil.ne t)
      (fun t => by simpa only [h1 i j hij] using hF k l j hkl hjk hjl t)
  rw [H i j k hij hik.ne.symm hjk.symm, H i j l hij hil.ne.symm hjl.symm,
    H k l i hkl hik.ne hil.ne, H k l j hkl hjk hjl, hrs i k hik, hrs i l hil] at hr
  have hr' : ((↑(N i j k) + ↑(N k l j) - ↑(N i j l) - ↑(N k l i)) +
      (if k < j ∧ j < l then 1 else 0)) * (2 * Real.pi) = 0 := by
    rcases hjk.lt_or_gt with h | h
    · rw [if_neg (not_and_of_not_left _ h.not_gt)]
      rw [hrs j k h, hrs j l (h.trans hkl)] at hr
      linarith
    · rcases hjl.lt_or_gt with hh | hh
      · rw [if_pos ⟨h, hh⟩]
        rw [hrs k j h, hrs j l hh] at hr
        linarith
      · rw [if_neg (not_and_of_not_right _ hh.not_gt)]
        rw [hrs k j h, hrs l j hh] at hr
        linarith
  have hn := (mul_eq_zero.mp hr').resolve_right (by positivity)
  split_ifs at hn ⊢
  · have eq : (↑(N i j k) + ↑(N k l j) - ↑(N i j l) - ↑(N k l i) : ℝ) = -1 := by linarith
    exact_mod_cast eq
  · have eq : (↑(N i j k) + ↑(N k l j) - ↑(N i j l) - ↑(N k l i) : ℝ) = 0 := by linarith
    exact_mod_cast eq

lemma noWeakFive (p : Fin 5 → Plane) (hp : Function.Injective p) (q : ∀ i j : Fin 5, i < j → Path (p i) (p j))
    (hv : ∀ i j k (h : i < j), k ≠ i → k ≠ j → p k ∉ range (q i j h))
    (hd : ∀ i j k l (h : i < j) (h' : k < l), i ≠ k → i ≠ l → j ≠ k → j ≠ l → Disjoint (range (q i j h)) (range (q k l h'))) : False := by
  classical
  let E := Complex.equivRealProdCLM.symm
  let a (i j : Fin 5) : C(I,ℂ) := if h : i < j then ⟨E ∘ q i j h, E.continuous.comp (q i j h).continuous⟩ else ContinuousMap.const _ 0
  apply fivePaths (E ∘ p) (E.injective.comp hp) a
  · intro i j h
    simp [a, h]
  · intro i j h
    simp [a, h]
  · intro i j k h hi hj t he
    apply hv i j k h hi hj
    refine ⟨t, E.injective ?_⟩
    simpa only [a, dif_pos h, ContinuousMap.coe_mk, Function.comp_apply] using he
  · intro i j k l h h' hik hjk hjl t u he
    have he' : q i j h t = q k l h' u := E.injective (by simpa only [a, dif_pos h, dif_pos h', ContinuousMap.coe_mk, Function.comp_apply] using he)
    exact disjoint_left.mp (hd i j k l h h' hik.ne (hik.trans h').ne hjk hjl) (mem_range_self t) ⟨u,he'.symm⟩

set_option maxHeartbeats 3000000 in
lemma impossible_drawing (p : VT → Plane) (a : EdgeArcs CG) (hd : IsDrawing p a)
    (ho : IsOnePlanar a) (hs : NoIntercomponentCrossings S0 a) : False := by
  let R (e f : ET) := f ≠ e ∧ (crossings a (clip e) (clip f)).Nonempty
  have hu : ∀ e f g, R e f → R e g → f = g := by
    rintro e f g ⟨hf,x,hx⟩ ⟨hg,y,hy⟩
    have hx' : (clip f,x) ∈ {q : CG.edgeSet × Plane | q.1 ≠ clip e ∧ q.2 ∈ crossings a (clip e) q.1} := ⟨clip_inj.ne hf,hx⟩
    have hy' : (clip g,y) ∈ {q : CG.edgeSet × Plane | q.1 ≠ clip e ∧ q.2 ∈ crossings a (clip e) q.1} := ⟨clip_inj.ne hg,hy⟩
    exact clip_inj (congrArg Prod.fst (ho (clip e) hx' hy'))
  obtain ⟨pick,hpi,hpb⟩ := all_select R hu
  have separate (e f : ET) (hc : ¬ common e f) (hr : ¬ R e f) : Disjoint (edgeTrace a (clip e)) (edgeTrace a (clip f)) := by
    have hne : f ≠ e := fun h => hc (by subst f; exact Or.inl rfl)
    rw [disjoint_left]
    intro x hx hy
    rcases hd.2.2 (clip_inj.ne hne).symm x ⟨hx,hy⟩ with ⟨v,hv,hv',_⟩ | hcross
    · exact hc ((common_iff e f).mpr ⟨v,hv,hv'⟩)
    · exact hr ⟨hne,x,hcross⟩
  have hpB (i : Fin 9) (h : i.val < 3) (j : Fin 7) (b : Bool) :
      Disjoint (edgeTrace a (clip (.inr j))) (edgeTrace a (clip (Lab i (pick i) b))) := by
    apply separate _ _ (between_cert i (pick i) j b h)
    by_cases h0 : j = 0
    · subst j; exact (hpb i h b).1
    by_cases h6 : j = 6
    · subst j; exact (hpb i h b).2
    rintro ⟨_,x,hx⟩
    rw [forbidden hs i (pick i) b h j h0 h6] at hx
    exact hx
  obtain ⟨q,hv,hq⟩ := extract_paths hd (fun e => path_from_edge hd (clip e) _ _ rfl) pick
    (fun i k h hk b c => separate _ _ (common_ind i k _ _ b c hk) (hpi i k h hk b c)) hpB
  refine noWeakFive _ ?_ q hv hq
  intro i j h
  exact Sum.inl.inj (congrArg ULift.down (hd.1 h))

end OMA.S_mo_408562

open OMA.S_mo_408562
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408562.main) := by
  intro h
  have hr := (h VT CG S0 S0_size S0_sep).2
  obtain ⟨a,hd,ho⟩ := drawing_exists
  obtain ⟨p,b,hp,hb,hs⟩ := hr coords a hd ho
  exact impossible_drawing p b hp hb hs
