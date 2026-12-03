import OMAStatements.S_mo_244692

namespace OMA.GridWitness
open Set S_mo_244692

noncomputable def coord : Ambient 2 ≃L[ℝ] (ℝ × ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

noncomputable def pt (x y : ℝ) : Ambient 2 := coord.symm (x,y)

@[simp] lemma coord_pt (x y : ℝ) : coord (pt x y) = (x,y) := coord.apply_symm_apply _

noncomputable def lat : Submodule ℤ (Ambient 2) :=
  Submodule.span ℤ (range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)

instance : DiscreteTopology ↥lat := by unfold lat; infer_instance

lemma isLat : IsZLattice ℝ lat := by unfold lat; infer_instance

lemma basis_xy (i : Fin 2) : coord ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i) =
    (if i = 0 then 1 else 0, if i = 1 then 1 else 0) := by
  fin_cases i <;> simp [coord, ContinuousLinearEquiv.finTwoArrow_apply]

noncomputable def cell (m n : ℤ) : ↥lat := ⟨pt m n, by
  have hx : pt 1 0 = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 := by
    apply coord.injective
    rw [coord_pt, basis_xy]
    norm_num
  have hy : pt 0 1 = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 := by
    apply coord.injective
    rw [coord_pt, basis_xy]
    norm_num
  have he : pt m n = m • pt 1 0 + n • pt 0 1 := by
    apply coord.injective
    simp [Prod.mk_add_mk, Prod.smul_mk, zsmul_eq_mul]
  rw [he, hx, hy]
  exact lat.add_mem (lat.smul_mem m (Submodule.subset_span (mem_range_self 0)))
    (lat.smul_mem n (Submodule.subset_span (mem_range_self 1)))⟩

@[simp] lemma coord_cell (m n : ℤ) : coord (cell m n).val = (↑m,↑n) := coord_pt _ _

lemma integer_rep (l : ↥lat) : ∃ m n : ℤ, coord l.val = (↑m,↑n) := by
  obtain ⟨l,hl⟩ := l
  unfold lat at hl
  induction hl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    fin_cases i
    · exact ⟨1,0,by rw [basis_xy]; norm_num⟩
    · exact ⟨0,1,by rw [basis_xy]; norm_num⟩
  | zero => exact ⟨0,0,by simp; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨m,n,hm⟩ := hx
    obtain ⟨p,q,hp⟩ := hy
    exact ⟨m+p,n+q,by simp [hm, hp, Prod.mk_add_mk]⟩
  | smul a x _ hx =>
    obtain ⟨m,n,hm⟩ := hx
    exact ⟨a*m,a*n,by simp [hm, Prod.smul_mk, zsmul_eq_mul]⟩

lemma cell_surj : Function.Surjective (Function.uncurry cell) := by
  intro l
  obtain ⟨m,n,h⟩ := integer_rep l
  exact ⟨(m,n), Subtype.ext (coord.injective ((coord_cell _ _).trans h.symm))⟩

def box (a b : ℝ) : Set (Ambient 2) :=
  coord ⁻¹' (Icc a (a+1) ×ˢ Icc b (b+1))

lemma box_closed (a b : ℝ) : IsClosed (box a b) :=
  (isClosed_Icc.prod isClosed_Icc).preimage coord.continuous

lemma box_int (a b : ℝ) : interior (box a b) =
    coord ⁻¹' (Ioo a (a+1) ×ˢ Ioo b (b+1)) := by
  change interior (coord.toHomeomorph ⁻¹' _) = _
  rw [← Homeomorph.preimage_interior, interior_prod_eq, interior_Icc, interior_Icc]
  rfl

lemma box_bdd : Bornology.IsBounded (box 0 0) := by
  have h : box 0 0 = coord.symm '' (Icc (0 : ℝ) (0+1) ×ˢ Icc (0 : ℝ) (0+1)) := by
    exact coord.toHomeomorph.symm.image_eq_preimage_symm _ |>.symm
  rw [h]
  exact ((isCompact_Icc.prod isCompact_Icc).image coord.symm.continuous).isBounded

lemma box_homeo : Nonempty (Homeomorph ↥(box 0 0) ↥(Metric.closedBall (0 : Ambient 2) 1)) := by
  have hcon : Convex ℝ (box 0 0) := ((convex_Icc _ _).prod (convex_Icc _ _)).linear_preimage coord.toLinearMap
  have hne : (interior (box 0 0)).Nonempty := by
    refine ⟨pt (1/2) (1/2), ?_⟩
    rw [box_int]
    norm_num [mem_preimage, mem_prod, mem_Ioo]
  obtain ⟨f, _, hf, _⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcon hne box_bdd
  rw [(box_closed 0 0).closure_eq] at hf
  exact ⟨(f.image _).trans (Homeomorph.setCongr hf)⟩

lemma translate_box (m n : ℤ) : translateSet (cell m n).val (box 0 0) = box m n := by
  ext x
  change (∃ y ∈ box 0 0, (cell m n).val + y = x) ↔ x ∈ box m n
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [box, mem_preimage, mem_prod, mem_Icc, map_add, coord_cell, Prod.fst_add, Prod.snd_add, zero_add] at hy ⊢
    exact ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩,
      ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩⟩
  · intro h
    refine ⟨x - (cell m n).val, ?_, by abel⟩
    simp only [box, mem_preimage, mem_prod, mem_Icc, map_sub, coord_cell, Prod.fst_sub, Prod.snd_sub, zero_add] at h ⊢
    exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
      ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩

lemma interval_unique {m p : ℤ} {x : ℝ} (hx : x ∈ Ioo (m : ℝ) (m+1))
    (hy : x ∈ Icc (p : ℝ) (p+1)) : m = p := by
  have h1 : m < p + 1 := by exact_mod_cast (hx.1.trans_le hy.2)
  have h2 : p < m + 1 := by exact_mod_cast (hy.1.trans_lt hx.2)
  omega

lemma box_unique {m n p q : ℤ} {x : Ambient 2}
    (hx : x ∈ interior (box m n)) (hy : x ∈ box p q) : m = p ∧ n = q := by
  rw [box_int] at hx
  exact ⟨interval_unique hx.1 hy.1, interval_unique hx.2 hy.2⟩

lemma fundamental : ClosedFundamentalDomain lat (box 0 0) := by
  refine ⟨box_homeo, ?_, ?_⟩
  · intro x
    let a := (coord x).1
    let b := (coord x).2
    refine ⟨cell ⌊a⌋ ⌊b⌋, ?_⟩
    rw [translate_box]
    exact ⟨⟨Int.floor_le a, (Int.lt_floor_add_one a).le⟩,
      ⟨Int.floor_le b, (Int.lt_floor_add_one b).le⟩⟩
  · intro a b hab
    obtain ⟨⟨m,n⟩, rfl⟩ := cell_surj a
    obtain ⟨⟨p,q⟩, rfl⟩ := cell_surj b
    change cell m n ≠ cell p q at hab
    change translateSet (cell m n).val (box 0 0) ∩ translateSet (cell p q).val (box 0 0) ⊆ _
    simp only [Function.uncurry, translate_box]
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [frontier, (box_closed _ _).closure_eq]
      refine ⟨hx.1, fun hi => ?_⟩
      obtain ⟨rfl,rfl⟩ := box_unique hi hx.2
      exact hab rfl
    · rw [frontier, (box_closed _ _).closure_eq]
      refine ⟨hx.2, fun hi => ?_⟩
      obtain ⟨rfl,rfl⟩ := box_unique hi hx.1
      exact hab rfl

noncomputable def dx (i : Fin 5) : ℝ :=
  if i.val = 1 then 1 else if i.val = 3 then 3/4 else if i.val = 4 then 1/2 else 0
noncomputable def dy (i : Fin 5) : ℝ :=
  if i.val = 2 then 1 else if i.val = 3 then 1/2 else if i.val = 4 then 3/4 else 0
noncomputable def ray (i : Fin 5) (t : ℝ) : Ambient 2 :=
  pt (1/2 + t * (dx i - 1/2)) (1/2 + t * (dy i - 1/2))
noncomputable def tip (i : Fin 5) : Ambient 2 := pt (dx i) (dy i)
noncomputable def center : Ambient 2 := pt (1/2) (1/2)

@[simp] lemma ray_zero (i : Fin 5) : ray i 0 = center := by simp [ray, center]
@[simp] lemma ray_one (i : Fin 5) : ray i 1 = tip i := by simp [ray, tip]

lemma ray_cont (i : Fin 5) : Continuous (ray i) := by
  unfold ray pt
  apply coord.symm.continuous.comp
  fun_prop

lemma tip_box (i : Fin 5) : tip i ∈ box 0 0 := by
  fin_cases i <;> norm_num [tip, dx, dy, Fin.val_ofNat, box, mem_preimage, mem_prod, mem_Icc]

lemma center_box : center ∈ box 0 0 := by
  norm_num [center, box, mem_preimage, mem_prod, mem_Icc]

lemma ray_int (i : Fin 5) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ray i t ∈ interior (box 0 0) := by
  rw [box_int]
  have h₀ := ht.1
  have h₁ := ht.2
  fin_cases i <;> norm_num [ray, dx, dy, Fin.val_ofNat, mem_preimage, mem_prod, mem_Ioo] <;>
    and_intros <;> linarith

lemma ray_inj (i : Fin 5) : Function.Injective (ray i) := by
  intro s t h
  have hx := congrArg (fun x : Ambient 2 => (coord x).1) h
  have hy := congrArg (fun x : Ambient 2 => (coord x).2) h
  fin_cases i <;> norm_num [ray, dx, dy, Fin.val_ofNat] at hx hy <;> linarith

lemma ray_distinct {i j : Fin 5} (hij : i ≠ j) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ray i s ≠ ray j t := by
  intro h
  have hx := congrArg (fun x : Ambient 2 => (coord x).1) h
  have hy := congrArg (fun x : Ambient 2 => (coord x).2) h
  fin_cases i <;> fin_cases j <;> (first | exact hij rfl | skip) <;>
    norm_num [ray, dx, dy, Fin.val_ofNat] at hx hy <;> linarith

def endpointsGraph {V E : Type} (S : Set V) (a b : E → V)
    (ha : ∀ e, a e ∈ S) (hb : ∀ e, b e ∈ S) : Graph V E where
  vertexSet := S
  edgeSet := univ
  IsLink e x y := (x = a e ∧ y = b e) ∨ (x = b e ∧ y = a e)
  isLink_symm := by intro e he; constructor; intro x y h; tauto
  eq_or_eq_of_isLink_of_isLink := by aesop
  edge_mem_iff_exists_isLink e := iff_of_true (mem_univ e) ⟨a e, b e, Or.inl ⟨rfl,rfl⟩⟩
  left_mem_of_isLink := by
    rintro e x y (⟨rfl,_⟩ | ⟨rfl,_⟩)
    · exact ha _
    · exact hb _

noncomputable def motif : Graph (Ambient 2) (Fin 5) :=
  endpointsGraph (insert center (range tip)) (fun _ => center) tip
    (fun _ => mem_insert _ _) (fun i => mem_insert_of_mem _ (mem_range_self i))

noncomputable def edge (i : Fin 5) : ↥motif.edgeSet := ⟨i, mem_univ i⟩

lemma embedded : EmbeddedMotif motif (box 0 0) := by
  refine ⟨(finite_range tip).insert _, finite_univ, ?_, ?_, ⟨fun e => ray e.val, ?_, ?_⟩⟩
  · intro x hx
    change x ∈ insert center (range tip) at hx
    rcases mem_insert_iff.mp hx with rfl | ⟨i, rfl⟩
    · exact center_box
    · exact tip_box i
  · refine ⟨tip 0, mem_insert_of_mem _ (mem_range_self _), ?_⟩
    rw [frontier, (box_closed _ _).closure_eq, box_int]
    exact ⟨tip_box _, by norm_num [tip, dx, dy, Fin.val_ofNat, mem_preimage, mem_prod, mem_Ioo]⟩
  · intro e
    refine ⟨Or.inl ⟨ray_zero _, ray_one _⟩, (ray_cont _).continuousOn,
      (ray_inj _).injOn, fun _ => ray_int _, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨t,ht,rfl⟩ hv
    change ray e.val t ∈ insert center (range tip) at hv
    rcases mem_insert_iff.mp hv with h | ⟨i,h⟩
    · exact ht.1.ne ((ray_inj _) (h.trans (ray_zero _).symm)).symm
    · by_cases hi : e.val = i
      · have he := (ray_one i).trans h
        rw [← hi] at he
        exact ht.2.ne ((ray_inj _) he).symm
      · exact ray_distinct hi ht.1 zero_lt_one (h.symm.trans (ray_one _).symm)
  · intro e f hef
    rw [Set.disjoint_left]
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,h⟩
    exact ray_distinct (fun hh => hef (Subtype.ext hh)) hs.1 ht.1 h.symm

noncomputable def vset : Set (Ambient 2) := ⋃ l : ↥lat, translateSet l.val motif.vertexSet

lemma vertex_mem (l : ↥lat) {x : Ambient 2} (hx : x ∈ motif.vertexSet) : l.val + x ∈ vset :=
  mem_iUnion.mpr ⟨l, x, hx, rfl⟩

abbrev GE := ↥lat × ↥motif.edgeSet

noncomputable def grid : Graph (Ambient 2) GE :=
  endpointsGraph vset (fun e => e.1.val + center) (fun e => e.1.val + tip e.2.val)
    (fun e => vertex_mem e.1 (mem_insert _ _))
    (fun e => vertex_mem e.1 (mem_insert_of_mem _ (mem_range_self _)))

lemma translated : IsTranslatedUnion lat motif grid := by
  refine ⟨rfl, rfl, ?_⟩
  intro e x y
  change ((x = e.1.val + center ∧ y = e.1.val + tip e.2.val) ∨
     (x = e.1.val + tip e.2.val ∧ y = e.1.val + center)) ↔
    ((x - e.1.val = center ∧ y - e.1.val = tip e.2.val) ∨
     (x - e.1.val = tip e.2.val ∧ y - e.1.val = center))
  simp only [sub_eq_iff_eq_add, add_comm]

noncomputable def cv (l : ↥lat) : ↥grid.vertexSet :=
  ⟨l.val + center, vertex_mem l (mem_insert _ _)⟩

noncomputable def tv (l : ↥lat) (i : Fin 5) : ↥grid.vertexSet :=
  ⟨l.val + tip i, vertex_mem l (mem_insert_of_mem _ (mem_range_self i))⟩

lemma grid_link (e : GE) (x y : ↥grid.vertexSet) : grid.IsLink e x.val y.val ↔
    (x = cv e.1 ∧ y = tv e.1 e.2.val) ∨ (x = tv e.1 e.2.val ∧ y = cv e.1) := by
  change ((x.val = (cv e.1).val ∧ y.val = (tv e.1 e.2.val).val) ∨
    (x.val = (tv e.1 e.2.val).val ∧ y.val = (cv e.1).val)) ↔ _
  simp only [Subtype.coe_inj]

lemma star (l : ↥lat) (i : Fin 5) : grid.Adj (cv l).val (tv l i).val :=
  ⟨(l, edge i), Or.inl ⟨rfl,rfl⟩⟩

lemma east (m n : ℤ) : tv (cell m n) 1 = tv (cell (m+1) n) 0 := by
  apply Subtype.ext
  apply coord.injective
  norm_num [tv, tip, dx, dy, Fin.val_ofNat, map_add, Prod.mk_add_mk, Int.cast_add]

lemma north (m n : ℤ) : tv (cell m n) 2 = tv (cell m (n+1)) 0 := by
  apply Subtype.ext
  apply coord.injective
  norm_num [tv, tip, dx, dy, Fin.val_ofNat, map_add, Prod.mk_add_mk, Int.cast_add]

abbrev Reach (u v : ↥grid.vertexSet) :=
  Relation.ReflTransGen (fun (x y : ↥grid.vertexSet) => grid.Adj x.val y.val) u v

lemma reach_star (l : ↥lat) (i : Fin 5) : Reach (cv l) (tv l i) :=
  Relation.ReflTransGen.single (star l i)

lemma reach_symm {a b : ↥grid.vertexSet} (h : Reach a b) : Reach b a := by
  induction h with
  | refl => exact .refl
  | tail _ hh ih => exact ih.head hh.symm

lemma alongInt (f : ℤ → ↥grid.vertexSet) (step : ∀ k, Reach (f k) (f (k+1))) (k : ℤ) :
    Reach (f 0) (f k) := by
  induction k using Int.inductionOn' (b := 0) with
  | zero => exact .refl
  | succ k _ ih => exact ih.trans (step k)
  | pred k _ ih =>
    have hs := step (k-1)
    rw [sub_add_cancel] at hs
    exact ih.trans (reach_symm hs)

lemma reach_centers (m n : ℤ) : Reach (cv (cell 0 0)) (cv (cell m n)) := by
  have h1 : Reach (cv (cell 0 0)) (cv (cell m 0)) := by
    apply alongInt (fun k => cv (cell k 0)) _ m
    intro k
    have hs := reach_star (cell k 0) 1
    rw [east] at hs
    exact hs.trans (reach_symm (reach_star (cell (k+1) 0) 0))
  apply h1.trans
  apply alongInt (fun k => cv (cell m k)) _ n
  intro k
  have hs := reach_star (cell m k) 2
  rw [north] at hs
  exact hs.trans (reach_symm (reach_star (cell m (k+1)) 0))

lemma reach_all (u : ↥grid.vertexSet) : Reach (cv (cell 0 0)) u := by
  have hu : u.val ∈ vset := u.property
  obtain ⟨l, x, hx, he⟩ := mem_iUnion.mp hu
  obtain ⟨⟨m,n⟩, rfl⟩ := cell_surj l
  change x ∈ insert center (range tip) at hx
  rcases mem_insert_iff.mp hx with rfl | ⟨i,rfl⟩
  · have h : cv (cell m n) = u := Subtype.ext he
    rw [← h]
    exact reach_centers m n
  · have h : tv (cell m n) i = u := Subtype.ext he
    rw [← h]
    exact (reach_centers m n).trans (reach_star (cell m n) i)

lemma infinite_grid : Infinite ↥grid.vertexSet := by
  apply Infinite.of_injective (fun m : ℤ => cv (cell m 0))
  intro m n h
  have he := congrArg (fun u : ↥grid.vertexSet => (coord u.val).1) h
  simp only [cv, map_add, coord_cell, Prod.fst_add, add_left_inj] at he
  exact_mod_cast he

lemma tip_inj : Function.Injective tip := by
  intro i j h
  by_contra hn
  exact ray_distinct hn (zero_lt_one : (0 : ℝ) < 1) zero_lt_one (by simpa using h)

lemma center_ne_tip (i : Fin 5) : center ≠ tip i := by
  intro h
  have he : ray i 0 = ray i 1 := by simpa using h
  exact zero_ne_one (ray_inj i he)

lemma leaf_cell {l : ↥lat} {x : Ambient 2} (hx : x ∈ box 0 0) {i : Fin 5}
    (hi : i = 3 ∨ i = 4) (he : l.val + x = (cell 0 0).val + tip i) : l = cell 0 0 := by
  have hz : (cell 0 0).val = 0 := by apply coord.injective; simp
  rw [hz,zero_add] at he
  obtain ⟨⟨m,n⟩, rfl⟩ := cell_surj l
  change cell m n = cell 0 0
  have ht : tip i ∈ box (↑m) (↑n) := by
    rw [← translate_box]
    exact ⟨x,hx,he⟩
  have hf : tip i ∈ interior (box (↑(0 : ℤ)) (↑(0 : ℤ))) := by
    rcases hi with rfl | rfl <;> rw [box_int] <;>
      norm_num [tip, dx, dy, Fin.val_ofNat, mem_preimage, mem_prod, mem_Ioo]
  obtain ⟨rfl,rfl⟩ := box_unique hf ht
  rfl

lemma center_ne_leaf (l : ↥lat) {i : Fin 5} (hi : i = 3 ∨ i = 4) :
    cv l ≠ tv (cell 0 0) i := by
  intro h
  have he : l.val + center = (cell 0 0).val + tip i := congrArg Subtype.val h
  have hl := leaf_cell center_box hi he
  subst l
  exact center_ne_tip i (add_left_cancel he)

lemma leaf_edge {e : GE} {i : Fin 5} (hi : i = 3 ∨ i = 4)
    (h : tv e.1 e.2.val = tv (cell 0 0) i) : e = (cell 0 0, edge i) := by
  obtain ⟨l,j⟩ := e
  have he : l.val + tip j.val = (cell 0 0).val + tip i := congrArg Subtype.val h
  have hl := leaf_cell (tip_box j.val) hi he
  subst l
  exact Prod.ext rfl (Subtype.ext (tip_inj (add_left_cancel he)))

noncomputable def psi : Equiv.Perm ↥grid.vertexSet := by
  classical
  exact Equiv.swap (tv (cell 0 0) 3) (tv (cell 0 0) 4)

noncomputable def phi : Equiv.Perm GE := by
  classical
  exact Equiv.swap (cell 0 0, edge 3) (cell 0 0, edge 4)

lemma endpoints_swap (e : GE) : psi (cv e.1) = cv (phi e).1 ∧
    psi (tv e.1 e.2.val) = tv (phi e).1 (phi e).2.val := by
  classical
  have hc : psi (cv e.1) = cv e.1 :=
    Equiv.swap_apply_of_ne_of_ne (center_ne_leaf e.1 (Or.inl rfl)) (center_ne_leaf e.1 (Or.inr rfl))
  by_cases h3 : e = (cell 0 0, edge 3)
  · subst e
    exact ⟨by simpa only [phi, Equiv.swap_apply_left] using hc,
      by simp only [phi, Equiv.swap_apply_left, psi]; exact Equiv.swap_apply_left _ _⟩
  by_cases h4 : e = (cell 0 0, edge 4)
  · subst e
    exact ⟨by simpa only [phi, Equiv.swap_apply_right] using hc,
      by simp only [phi, Equiv.swap_apply_right, psi]; exact Equiv.swap_apply_right _ _⟩
  have he : phi e = e := Equiv.swap_apply_of_ne_of_ne h3 h4
  rw [he]
  exact ⟨hc, Equiv.swap_apply_of_ne_of_ne (fun h => h3 (leaf_edge (Or.inl rfl) h))
    (fun h => h4 (leaf_edge (Or.inr rfl) h))⟩

lemma incidence (e : GE) (u v : ↥grid.vertexSet) :
    grid.IsLink (phi e) (psi u).val (psi v).val ↔ grid.IsLink e u.val v.val := by
  obtain ⟨hc, ht⟩ := endpoints_swap e
  rw [grid_link, grid_link, ← hc, ← ht]
  simp only [psi.injective.eq_iff]

lemma not_color : ¬ ∃ ρ : Equiv.Perm ↥motif.edgeSet, ∀ e : GE, (phi e).2 = ρ e.2 := by
  classical
  rintro ⟨ρ,hρ⟩
  have hcell : cell 1 0 ≠ cell 0 0 := by
    intro h
    have he := congrArg (fun l : ↥lat => (coord l.val).1) h
    norm_num at he
  have h1 : phi (cell 1 0, edge 3) = (cell 1 0, edge 3) :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hcell (congrArg Prod.fst h)) (fun h => hcell (congrArg Prod.fst h))
  have h0 := hρ (cell 0 0, edge 3)
  have h2 := hρ (cell 1 0, edge 3)
  rw [h1] at h2
  simp only [phi, Equiv.swap_apply_left] at h0
  have he : (3 : Fin 5) = 4 := congrArg Subtype.val (h2.trans h0.symm)
  exact (by decide : (3 : Fin 5) ≠ 4) he

end OMA.GridWitness

open OMA.GridWitness in
theorem OMA.solution : type_of% @OMA.S_mo_244692.main := by
  refine ⟨2, lat, box 0 0, Fin 5, motif, grid, ⟨inferInstance, isLat⟩, fundamental,
    embedded, translated, infinite_grid, ?_, psi, phi, incidence, not_color⟩
  intro u v
  exact (reach_symm (reach_all u)).trans (reach_all v)
