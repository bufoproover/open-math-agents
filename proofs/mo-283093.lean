import OMAStatements.S_mo_283093

namespace OMA.S_mo_283093

noncomputable abbrev ip (x y : Plane) := inner ℝ x y
noncomputable abbrev nq (x : Plane) := ‖x‖ ^ 2
lemma ss (v : Plane) : ip v v = nq v := real_inner_self_eq_norm_sq v
lemma ip_comm (v w : Plane) : ip v w = ip w v := real_inner_comm _ _
lemma ip_smulL (v w : Plane) (r : ℝ) : ip (r • v) w = r * ip v w := real_inner_smul_left _ _ _
lemma ip_smulR (v w : Plane) (r : ℝ) : ip v (r • w) = r * ip v w := real_inner_smul_right _ _ _
lemma ip_addL (u v w : Plane) : ip (u+v) w = ip u w + ip v w := inner_add_left _ _ _
lemma ip_addR (u v w : Plane) : ip u (v+w) = ip u v + ip u w := inner_add_right _ _ _
lemma ip_subR (u v w : Plane) : ip u (v-w) = ip u v - ip u w := inner_sub_right _ _ _
lemma nq_pos {x : Plane} (h : x ≠ 0) : 0 < nq x := pow_pos (norm_pos_iff.mpr h) _
lemma nq_zero : nq (0 : Plane) = 0 := by simp [nq]

noncomputable def pos (o v : Plane) (r : ℝ) := r • v + o
@[local simp] lemma pos_sub (o v : Plane) (r : ℝ) : pos o v r - o = r • v := add_sub_cancel_right _ _
@[local simp] lemma pos_zero (o v : Plane) : pos o v 0 = o := by simp [pos]
noncomputable def powAt (o z w : Plane) : ℝ := nq (w-o) - 2 * ip (z-o) (w-o)
lemma nq_sub (u v : Plane) : nq (u-v) = nq u + nq v - 2*ip v u := by
  have h := norm_sub_sq_real u v
  change nq (u-v) = nq u - 2*ip u v + nq v at h
  rw [ip_comm u v] at h
  linarith
lemma nq_scale (v : Plane) (r : ℝ) : nq (r • v) = r*(r*nq v) := by
  rw [← ss, ip_smulL, ip_smulR, ss]
lemma dist_powAt (o z w : Plane) : dist w z ^ 2 = nq (z-o) + powAt o z w := by
  rw [dist_eq_norm, ← show (w-o)-(z-o) = w-z by abel, powAt]
  change nq ((w-o)-(z-o)) = _
  rw [nq_sub (w-o) (z-o)]
  ring
lemma powAt_le (o z u v : Plane) : powAt o z u ≤ powAt o z v ↔ dist u z ≤ dist v z := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_powAt o z u, dist_powAt o z v, add_le_add_iff_left]
lemma powAt_eq (o z u v : Plane) : powAt o z u = powAt o z v ↔ dist u z = dist v z := by
  simp only [le_antisymm_iff, powAt_le]
@[local simp] lemma powAt_origin (o z : Plane) : powAt o z o = 0 := by simp [powAt]

lemma span_full {p : Fin 3 → Plane} (h : AffineIndependent ℝ p) : affineSpan ℝ (Set.range p) = ⊤ :=
  h.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Plane, finrank_euclideanSpace])
lemma center_unique (t : Affine.Triangle ℝ Plane) (z : Plane) (r : ℝ)
    (h : ∀ i, dist (t.points i) z = r) : z = t.circumcenter := by
  apply t.eq_circumcenter_of_dist_eq (r := r)
  · rw [span_full t.independent]; trivial
  · exact h
lemma dot_col {v x y z : Plane} (hv : v ≠ 0) (hy : ip v (y-x) = 0) (hz : ip v (z-x) = 0) :
    Collinear ℝ {x,y,z} := by
  by_contra hn
  let f : Plane →ₗ[ℝ] ℝ := ⟨⟨ip v, ip_addR v⟩, fun r w => ip_smulR v w r⟩
  let S := AffineSubspace.mk' x f.ker
  have H : ∀ w : Plane, w ∈ S ↔ ip v (w-x) = 0 := by
    intro w
    change w ∈ AffineSubspace.mk' x f.ker ↔ _
    rw [AffineSubspace.mem_mk']
    rfl
  have hsub : Set.range (![x,y,z] : Fin 3 → Plane) ⊆ S := by
    rintro _ ⟨i,rfl⟩
    apply (H _).mpr
    fin_cases i
    · change ip v (x-x) = _; simp [ip]
    · exact hy
    · exact hz
  have Hall : (⊤ : AffineSubspace ℝ Plane) ≤ S := by
    rw [← span_full (affineIndependent_iff_not_collinear_set.mpr hn)]
    exact affineSpan_le.mpr hsub
  have hzero := (H (v+x)).mp (Hall (show v+x ∈ (⊤ : AffineSubspace ℝ Plane) from trivial))
  rw [add_sub_cancel_right, ss] at hzero
  exact (ne_of_gt (nq_pos hv)) hzero
lemma line_col (o v : Plane) (r s t : ℝ) : Collinear ℝ {pos o v r, pos o v s, pos o v t} := by
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨o,v,?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with h | h | h
  · exact ⟨r,h⟩
  · exact ⟨s,h⟩
  · exact ⟨t,h⟩
lemma not_col_of_dot {o a w v : Plane} (ha : a ≠ o) (hva : ip v (a-o) = 0)
    (hvw : 0 < ip v (w-o)) : ¬ Collinear ℝ {o,a,w} := by
  intro h
  obtain ⟨u, hu⟩ := (collinear_iff_of_mem (k := ℝ) (show o ∈ ({o,a,w} : Set Plane) from by simp)).mp h
  obtain ⟨r, hr⟩ := hu a (by simp)
  obtain ⟨s, hs⟩ := hu w (by simp)
  change a = r • u + o at hr
  change w = s • u + o at hs
  have hrr : r ≠ 0 := by intro e; exact ha (by simpa [e] using hr)
  have hu0 : ip v u = 0 := by
    rw [hr, add_sub_cancel_right, ip_smulR] at hva
    exact (mul_eq_zero.mp hva).resolve_left hrr
  rw [hs, add_sub_cancel_right, ip_smulR, hu0, mul_zero] at hvw
  exact (lt_irrefl _ hvw)

lemma keep (P : Finset Plane) : P ⊆ step P := by
  classical
  unfold step
  exact Finset.subset_union_left
lemma different {P : Finset Plane} {x y : Plane} (hx : x ∈ P) (hy : y ∉ P) : x ≠ y :=
  fun h => hy ((congrArg (fun z => z ∈ P) h).mp hx)
lemma disk_mem (P : Finset Plane) (p : Fin 3 → ↥P)
    (hi : AffineIndependent ℝ (fun i => (p i).val)) (z : Plane) (r : ℝ)
    (hr : ∀ i, dist (p i).val z = r) (he : ∀ w ∈ P, r ≤ dist w z) : z ∈ step P := by
  classical
  let t : Affine.Triangle ℝ Plane := ⟨fun i => (p i).val, hi⟩
  have hz := center_unique t z r hr
  have hrad := t.dist_circumcenter_eq_circumradius 0
  change dist (p 0).val t.circumcenter = t.circumradius at hrad
  rw [← hz, hr] at hrad
  unfold step
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  refine ⟨p, Finset.mem_univ _, ?_⟩
  rw [dif_pos hi]
  change z ∈ (if ∀ x ∈ P, x ∉ Metric.ball t.circumcenter t.circumradius then {t.circumcenter} else ∅ : Finset Plane)
  rw [← hz, ← hrad]
  simp only [Metric.mem_ball, not_lt]
  rw [if_pos he]
  exact Finset.mem_singleton_self _
lemma adjoin (P : Finset Plane) {o z a b c : Plane} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hn : ¬ Collinear ℝ {a,b,c}) (hab : powAt o z b = powAt o z a)
    (hac : powAt o z c = powAt o z a) (he : ∀ w ∈ P, powAt o z a ≤ powAt o z w) : z ∈ step P := by
  let p : Fin 3 → ↥P := ![⟨a,ha⟩, ⟨b,hb⟩, ⟨c,hc⟩]
  have eqp : (fun i => (p i).val) = ![a,b,c] := by funext i; fin_cases i <;> rfl
  apply disk_mem P p (eqp ▸ affineIndependent_iff_not_collinear_set.mpr hn) z (dist a z)
  · intro i
    change dist ((fun j => (p j).val) i) z = _
    rw [eqp]
    fin_cases i
    · rfl
    · exact (powAt_eq o z b a).mp hab
    · exact (powAt_eq o z c a).mp hac
  · exact fun w hw => (powAt_le o z a w).mp (he w hw)
lemma step_cases (P : Finset Plane) {z : Plane} (hz : z ∈ step P) :
    z ∈ P ∨ ∃ t : Affine.Triangle ℝ Plane, z = t.circumcenter ∧
      (∀ i, t.points i ∈ P) ∧ ∀ w ∈ P, t.circumradius ≤ dist w z := by
  classical
  unfold step at hz
  rcases Finset.mem_union.mp hz with h | h
  · exact Or.inl h
  obtain ⟨p, _, h⟩ := Finset.mem_biUnion.mp h
  split at h
  next hi =>
    let t : Affine.Triangle ℝ Plane := ⟨fun i => (p i).val, hi⟩
    change z ∈ (if ∀ x ∈ P, x ∉ Metric.ball t.circumcenter t.circumradius then {t.circumcenter} else ∅ : Finset Plane) at h
    split at h
    next he =>
      have hzt := Finset.mem_singleton.mp h
      exact Or.inr ⟨t, hzt, fun i => (p i).property, fun w hw => by
        rw [hzt]; exact not_lt.mp (he w hw)⟩
    next => simp at h
  next => simp at h
lemma fresh {P : Finset Plane} {o z a b : Plane} (hab : a ≠ b)
    (h : powAt o z a = powAt o z b) (he : ∀ w ∈ P, powAt o z a ≤ powAt o z w) : z ∉ P := by
  intro hz
  have ha := (powAt_le o z a z).mp (he z hz)
  have h1 : a = z := dist_le_zero.mp (by simpa using ha)
  have h2 := (powAt_eq o z a b).mp h
  rw [h1, dist_self, eq_comm, dist_eq_zero] at h2
  exact hab (h1.trans h2.symm)

def Good (P : Finset Plane) : Prop := ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P,
  a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ {a,b,c}
structure Seed (P : Finset Plane) (o : Plane) (q : ℝ) : Prop where
  qpos : 0 < q
  rad : ∀ w ∈ P, nq (w-o) = q
  origin : o ∈ step P
  old : ∀ w ∈ step P, w ∈ P ∨ w = o
  polar : ∀ z ∈ step (step P), z ∉ P → ∀ w ∈ P, 0 ≤ powAt o z w
  touch : ∀ z ∈ step (step P), z ∉ P → z ≠ o → ∀ a : Plane,
    ∃ w ∈ P, w ≠ a ∧ powAt o z w = 0
  uniq : ∀ z : Plane, (∀ w ∈ P, powAt o z w = 0) → z = o

lemma make_seed (P : Finset Plane) {a b c : Plane} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hP : ∀ w ∈ P, w = a ∨ w = b ∨ w = c) (hn : ¬ Collinear ℝ {a,b,c}) :
    ∃ o q, Seed P o q := by
  classical
  let T : Affine.Triangle ℝ Plane := ⟨![a,b,c], affineIndependent_iff_not_collinear_set.mpr hn⟩
  let o := T.circumcenter
  let r := T.circumradius
  have hdist (w : Plane) (hw : w ∈ P) : dist w o = r := by
    rcases hP w hw with rfl | rfl | rfl
    · exact T.dist_circumcenter_eq_circumradius 0
    · exact T.dist_circumcenter_eq_circumradius 1
    · exact T.dist_circumcenter_eq_circumradius 2
  have hTp (i : Fin 3) : T.points i ∈ P := by fin_cases i; exact ha; exact hb; exact hc
  have hor : o ∈ step P := by
    let p : Fin 3 → ↥P := fun i => ⟨T.points i,hTp i⟩
    exact disk_mem P p T.independent o r (fun i => hdist _ (hTp i)) (fun w hw => (hdist w hw).ge)
  have hold (w : Plane) (hw : w ∈ step P) : w ∈ P ∨ w = o := by
    rcases step_cases P hw with h | ⟨t,ht,hpt,_⟩
    · exact Or.inl h
    · exact Or.inr (ht.trans (center_unique t o r (fun i => hdist _ (hpt i))).symm)
  have htri (z : Plane) (hz : z ∈ step (step P)) (hnew : z ∉ P) (hzo : z ≠ o) :
      ∃ t : Affine.Triangle ℝ Plane, z = t.circumcenter ∧ (∀ i, t.points i ∈ step P) ∧
        (∀ w ∈ step P, t.circumradius ≤ dist w z) ∧ ∃ i, t.points i = o := by
    rcases step_cases (step P) hz with hp | ⟨t,ht,htp,he⟩
    · exact (hzo ((hold _ hp).resolve_left hnew)).elim
    refine ⟨t,ht,htp,he,?_⟩
    by_contra hnO
    have hp (i : Fin 3) : t.points i ∈ P := (hold _ (htp i)).resolve_right (fun h => hnO ⟨i,h⟩)
    exact hzo (ht.trans (center_unique t o r (fun i => hdist _ (hp i))).symm)
  refine ⟨o,r^2,⟨pow_pos T.circumradius_pos _,?_,hor,hold,?_,?_,?_⟩⟩
  · intro w hw
    rw [← hdist w hw, dist_eq_norm]
  · intro z hz hnew w hw
    by_cases hzo : z = o
    · subst z; simp [powAt,ip]
    obtain ⟨t,ht,htp,he,i,hi⟩ := htri z hz hnew hzo
    have heq : dist o z = t.circumradius := by
      rw [← hi, ht]; exact t.dist_circumcenter_eq_circumradius i
    rw [← powAt_origin o z]
    exact (powAt_le o z o w).mpr (heq.trans_le (he w (keep P hw)))
  · intro z hz hnew hzo a'
    obtain ⟨t,ht,htp,he,i,hi⟩ := htri z hz hnew hzo
    have hW : ∃ j, t.points j ≠ o ∧ t.points j ≠ a' := by
      by_contra hh
      have H (j : Fin 3) : t.points j = o ∨ t.points j = a' := by
        by_cases h : t.points j = o
        · exact Or.inl h
        · exact Or.inr (by by_contra h'; exact hh ⟨j,h,h'⟩)
      have h01 : t.points 0 ≠ t.points 1 := t.independent.injective.ne (by decide)
      have h02 : t.points 0 ≠ t.points 2 := t.independent.injective.ne (by decide)
      have h12 : t.points 1 ≠ t.points 2 := t.independent.injective.ne (by decide)
      rcases H 0 with h | h <;> rcases H 1 with h' | h' <;> rcases H 2 with h'' | h'' <;> grind
    obtain ⟨j,hjo,hja⟩ := hW
    refine ⟨t.points j,(hold _ (htp j)).resolve_right hjo,hja,?_⟩
    rw [← powAt_origin o z]
    apply (powAt_eq o z _ _).mpr
    rw [← hi,ht,t.dist_circumcenter_eq_circumradius,t.dist_circumcenter_eq_circumradius]
  · intro z hz
    apply center_unique T z (dist o z)
    intro i
    apply (powAt_eq o z _ o).mp
    rw [powAt_origin]
    exact hz _ (hTp i)

lemma pair_ip {o a b : Plane} {q : ℝ} (ha : nq (a-o)=q) (hb : nq (b-o)=q) :
    let s := (a-o)+(b-o)
    let d := ip (a-o) (b-o)
    ip s (a-o) = q+d ∧ ip s (b-o) = q+d ∧ ip s s = 2*(q+d) := by
  dsimp only
  have e1 : ip ((a-o)+(b-o)) (a-o) = q + ip (a-o) (b-o) := by rw [ip_addL, ss, ha, ip_comm (b-o) (a-o)]
  have e2 : ip ((a-o)+(b-o)) (b-o) = q + ip (a-o) (b-o) := by rw [ip_addL, ss, hb, add_comm]
  exact ⟨e1,e2,by rw [ip_addR,e1,e2]; ring⟩
lemma pair_algebra {o a b : Plane} {q l : ℝ} (ha : nq (a-o) = q) (hb : nq (b-o) = q)
    (hl : 2*l*(q + ip (a-o) (b-o)) = q) :
    let s := (a-o)+(b-o)
    let x := pos o s l
    powAt o x a = 0 ∧ powAt o x b = 0 ∧ ip s (x-o) = q ∧ nq (x-o) = l*q := by
  dsimp only
  obtain ⟨e1,e2,eS⟩ := pair_ip ha hb
  have hX : ip ((a-o)+(b-o)) (pos o ((a-o)+(b-o)) l-o) = q := by
    rw [pos_sub, ip_smulR, eS]; linarith
  refine ⟨?_, ?_, hX, ?_⟩
  · simp only [powAt, pos_sub, ip_smulL, ha, e1]; linarith
  · simp only [powAt, pos_sub, ip_smulL, hb, e2]; linarith
  · rw [← ss, pos_sub, ip_smulL]
    rw [pos_sub] at hX
    rw [hX]
lemma pair_center {P : Finset Plane} {o a b : Plane} {q : ℝ} (D : Seed P o q) (g : Good (step P))
    (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b)
    (hp : 0 < q + ip (a-o) (b-o))
    (hbound : ∀ w ∈ P, ip ((a-o)+(b-o)) (w-o) ≤ q + ip (a-o) (b-o)) :
    ∃ l : ℝ, 0 < l ∧ 2*l*(q+ip (a-o) (b-o))=q ∧
      let x := pos o ((a-o)+(b-o)) l
      x ∈ step (step P) ∧ x ∉ step P ∧ powAt o x a = 0 ∧ powAt o x b = 0 := by
  let l := q/(2*(q+ip (a-o) (b-o)))
  let x := pos o ((a-o)+(b-o)) l
  have hl : 0 < l := div_pos D.qpos (by positivity)
  have hL : 2*l*(q+ip (a-o) (b-o))=q := by
    have hh : l*(2*(q+ip (a-o) (b-o)))=q := div_mul_cancel₀ _ (by positivity)
    linarith only [hh]
  obtain ⟨hxa,hxb,_,_⟩ := pair_algebra (D.rad _ ha) (D.rad _ hb) hL
  have ne_o (w : Plane) (hw : w ∈ P) : w ≠ o := by
    intro h; have hr := D.rad _ hw; rw [h,sub_self,nq_zero] at hr; linarith [D.qpos]
  have H (w : Plane) (hw : w ∈ step P) : 0 ≤ powAt o x w := by
    rcases D.old w hw with hw' | rfl
    · simp only [x,powAt,pos_sub,ip_smulL,D.rad _ hw']
      have h := mul_le_mul_of_nonneg_left (hbound w hw') (by positivity : 0 ≤ 2*l)
      linarith only [h,hL]
    · simp
  have hx := adjoin (step P) (o:=o) (z:=x) D.origin (keep P ha) (keep P hb)
    (g o D.origin a (keep P ha) b (keep P hb) (ne_o a ha).symm (ne_o b hb).symm hab)
    (by simpa only [powAt_origin] using hxa) (by simpa only [powAt_origin] using hxb)
    (by simpa only [powAt_origin] using H)
  refine ⟨l,hl,hL,hx,?_,hxa,hxb⟩
  apply fresh (o:=o) (z:=x) (ne_o a ha).symm (by rw [powAt_origin]; exact hxa.symm)
  simpa only [powAt_origin] using H

lemma pow_shift (o x z s : Plane) (l k : ℝ) (hx : x-o = l • s) (ht : z-o = k • s) (w : Plane) :
    powAt o z w - powAt o z x = nq (w-x) + 2*(l-k)*(ip s (w-o)-ip s (x-o)) := by
  have hn := nq_sub (w-o) (x-o)
  rw [show w-o-(x-o) = w-x by abel] at hn
  rw [powAt, powAt, hn]
  simp only [ht, hx, ip_smulL, ip_smulR, ss, nq_scale]
  ring
lemma small_power {o a b w : Plane} {q l k : ℝ}
    (ha : nq (a-o) = q) (hb : nq (b-o) = q)
    (hl : 2*l*(q+ip (a-o) (b-o))=q) (hk : 2*k*ip (a-o) (b-o) = (1-l)*q)
    (hw : nq (w-o)=q) (hbound : ip ((a-o)+(b-o)) (w-o) ≤ q+ip (a-o) (b-o)) (hkp : 0 < k) :
    let s := (a-o)+(b-o)
    let t := pos o s k
    let x := pos o s l
    powAt o t b = powAt o t a ∧ powAt o t x = powAt o t a ∧ powAt o t a ≤ powAt o t w := by
  dsimp only
  obtain ⟨_,_,hX,hNX⟩ := pair_algebra ha hb hl
  obtain ⟨e1,e2,_⟩ := pair_ip ha hb
  have h1 : powAt o (pos o ((a-o)+(b-o)) k) a = q - 2*k*(q+ip (a-o) (b-o)) := by
    simp only [powAt, pos_sub, ip_smulL, ha, e1]; ring
  have h2 : powAt o (pos o ((a-o)+(b-o)) k) b = q - 2*k*(q+ip (a-o) (b-o)) := by
    simp only [powAt, pos_sub, ip_smulL, hb, e2]; ring
  rw [h1,h2]
  refine ⟨rfl, ?_, ?_⟩
  · rw [powAt,hNX,pos_sub o _ k,ip_smulL,hX]
    linarith only [hk]
  · simp only [powAt, hw, pos_sub, ip_smulL]
    have h := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2*k)
    linarith

lemma nonneg_case {P : Finset Plane} {o a b : Plane} {q : ℝ} (D : Seed P o q)
    (g1 : Good (step P)) (g2 : Good (step (step P))) (g3 : Good (step (step (step P))))
    (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b)
    (hp : 0 ≤ ip (a-o) (b-o))
    (hbound : ∀ w ∈ P, ip ((a-o)+(b-o)) (w-o) ≤ q + ip (a-o) (b-o)) : False := by
  let d := ip (a-o) (b-o)
  let s := (a-o)+(b-o)
  have hd : 0 ≤ d := hp
  obtain ⟨l,hl,hL,hx,hxnew,hxa,hxb⟩ := pair_center D g1 ha hb hab (by linarith [D.qpos]) hbound
  let x := pos o s l
  have hA := keep (step P) (keep P ha)
  have hB := keep (step P) (keep P hb)
  have hn := g2 a hA b hB x hx hab (different (keep P ha) hxnew) (different (keep P hb) hxnew)
  rcases hd.eq_or_lt with hzero | hpos
  · have hlhalf : l = 1/2 := by
      change 2*l*(q+d)=q at hL
      have hh : (2*l)*q=1*q := by rw [one_mul]; simpa only [← hzero,add_zero] using hL
      have e : 2*l=1 := mul_right_cancel₀ (ne_of_gt D.qpos) hh
      linarith only [e]
    have hmid : x = pos a (b-a) (1/2) := by
      change l • ((a-o)+(b-o)) + o = (1/2:ℝ) • (b-a) + a
      rw [hlhalf]
      module
    apply hn
    rw [hmid]
    simpa [pos] using line_col a (b-a) 0 1 (1/2)
  · let k := (1-l)*q/(2*d)
    let t := pos o s k
    have hk : 2*k*d=(1-l)*q := by
      have hh : k*(2*d)=(1-l)*q := div_mul_cancel₀ _ (by positivity)
      linarith only [hh]
    have hkl : l < k := by
      have hh : 0 < l*q := mul_pos hl D.qpos
      change 2*l*(q+d)=q at hL
      have hdiff : 0 < (2*(k-l))*d := by linarith only [hk,hL,hh]
      linarith only [(mul_pos_iff_of_pos_right hpos).mp hdiff]
    have hkp : 0 < k := hl.trans hkl
    obtain ⟨htb,htx,_⟩ := small_power (D.rad _ ha) (D.rad _ hb) hL hk (D.rad _ ha) (hbound _ ha) hkp
    obtain ⟨_,_,hxs,_⟩ := pair_algebra (D.rad _ ha) (D.rad _ hb) hL
    have he (w : Plane) (hw : w ∈ step (step P)) : powAt o t a ≤ powAt o t w := by
      by_cases hw' : w ∈ P
      · exact (small_power (D.rad _ ha) (D.rad _ hb) hL hk (D.rad _ hw') (hbound _ hw') hkp).2.2
      · have hwa := D.polar w hw hw' a ha
        have hwb := D.polar w hw hw' b hb
        simp only [powAt, D.rad _ ha, D.rad _ hb] at hwa hwb
        have hws : ip s (w-o) ≤ q := by
          change ip ((a-o)+(b-o)) (w-o) ≤ q
          rw [ip_addL,ip_comm (a-o) (w-o),ip_comm (b-o) (w-o)]
          linarith only [hwa,hwb]
        have hprod := mul_nonneg (sub_nonneg.mpr hkl.le) (sub_nonneg.mpr hws)
        have hdiff := pow_shift o x t s l k (pos_sub o s l) (pos_sub o s k) w
        change ip s (x-o)=q at hxs
        rw [hxs] at hdiff
        change powAt o t x = powAt o t a at htx
        rw [← htx]
        linarith only [hdiff,hprod,sq_nonneg ‖w-x‖]
    have ht : t ∈ step (step (step P)) := adjoin _ hA hB hx hn htb htx he
    have htn : t ∉ step (step P) := fresh hab htb.symm he
    have ho2 := keep (step P) D.origin
    apply g3 o (keep _ ho2) x (keep _ hx) t ht (different D.origin hxnew) (different ho2 htn) (different hx htn)
    simpa only [pos_zero] using line_col o s 0 l k

lemma diameter_calc (u v p : Plane) (hw : nq v = nq u) (hn : ip u v < 0)
    (hz : nq v - 2*ip p v = 0) : 0 < nq p - ip u p := by
  have h0 : 0 ≤ nq (p - (1/2:ℝ) • (u+v)) := sq_nonneg _
  rw [nq_sub, nq_scale, ip_smulL, ip_addL, ← ss (u+v), ip_addL, ip_addR, ip_addR,
    ss u, ss v, hw, ip_comm v u, ip_comm v p] at h0
  linarith
lemma diameter_clear {o a w z : Plane} (hw : nq (w-o) = nq (a-o))
    (hneg : ip (a-o) (w-o) < 0) (hz : powAt o z w = 0) :
    0 < powAt o (pos o (a-o) (1/2)) z := by
  simp only [powAt,pos_sub,ip_smulL]
  linarith only [diameter_calc (a-o) (w-o) (z-o) hw hneg hz]
lemma hit_circle (P : Finset Plane) {o a v x : Plane} (hx : x ∈ P)
    (hva : ip v (a-o) = 0) (hvx : 0 < ip v (x-o))
    (hclear : ∀ w ∈ P, w ≠ o → w ≠ a → 0 < powAt o (pos o (a-o) (1/2)) w) :
    ∃ z w, w ∈ P ∧ 0 < ip v (w-o) ∧ powAt o z a = 0 ∧ powAt o z w = 0 ∧
      ∀ y ∈ P, 0 ≤ powAt o z y := by
  classical
  let m := pos o (a-o) (1/2)
  have hm : powAt o m a = 0 := by simp only [m,powAt,pos_sub,ip_smulL,ss]; ring
  have hm0 (y : Plane) (hy : y ∈ P) : 0 ≤ powAt o m y := by
    by_cases h : y = o
    · simp [h]
    by_cases h' : y = a
    · simp [h',hm]
    exact (hclear y hy h h').le
  let F := P.filter (fun y => 0 < ip v (y-o))
  let f (y : Plane) := powAt o m y / (2 * ip v (y-o))
  obtain ⟨w,hw,hmin⟩ := F.exists_min_image f ⟨x,Finset.mem_filter.mpr ⟨hx,hvx⟩⟩
  obtain ⟨hwp, hwv⟩ := Finset.mem_filter.mp hw
  let t := f w
  let z := pos m v t
  have ht : 0 ≤ t := div_nonneg (hm0 w hwp) (by positivity)
  have hstep (y : Plane) : powAt o z y = powAt o m y - 2*t*ip v (y-o) := by
    have hz : z-o = t • v + (m-o) := by change t • v + m - o = _; abel
    simp only [powAt, hz, ip_addL, ip_smulL]
    ring
  have htw : t * (2 * ip v (w-o)) = powAt o m w := (div_mul_cancel₀ _ (by positivity))
  refine ⟨z,w,hwp,hwv,by rw [hstep,hm,hva]; ring,by rw [hstep]; linarith,?_⟩
  intro y hy
  rw [hstep]
  by_cases h : 0 < ip v (y-o)
  · have h1 : t ≤ f y := hmin _ (Finset.mem_filter.mpr ⟨hy,h⟩)
    have h2 : t * (2 * ip v (y-o)) ≤ powAt o m y := (le_div_iff₀ (by positivity)).mp h1
    linarith
  · have h2 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht) (le_of_not_gt h)
    linarith [hm0 y hy]

lemma negative_pair {P : Finset Plane} {o a b c : Plane} {q : ℝ} (D : Seed P o q)
    (g1 : Good (step P)) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hP : ∀ w ∈ P, w = a ∨ w = b ∨ w = c)
    (hneg : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ip (u-o) (v-o) < 0) :
    ∃ x ∈ step (step P), x ∉ step P ∧ powAt o x a = 0 ∧ powAt o x b = 0 := by
  let s := (a-o)+(b-o)
  obtain ⟨hA,hB,hS⟩ := pair_ip (D.rad _ ha) (D.rad _ hb)
  have hh : ip s (c-o) < 0 := by
    change ip ((a-o)+(b-o)) (c-o) < 0
    rw [ip_addL]
    exact add_neg (hneg a ha c hc hac) (hneg b hb c hc hbc)
  have hsn : s ≠ 0 := by
    intro hz; rw [hz] at hh; simp [ip] at hh
  have hp : 0 < q+ip (a-o) (b-o) := by
    change ip s s = _ at hS
    rw [ss] at hS
    linarith only [hS,nq_pos hsn]
  have hbound (w : Plane) (hw : w ∈ P) : ip s (w-o) ≤ q + ip (a-o) (b-o) := by
    rcases hP w hw with rfl | rfl | rfl
    · exact hA.le
    · exact hB.le
    · exact hh.le.trans hp.le
  obtain ⟨l,_,_,hx,hxnew,hxa,hxb⟩ := pair_center D g1 ha hb hab hp hbound
  exact ⟨_,hx,hxnew,hxa,hxb⟩

lemma negative_case {P : Finset Plane} {o a b c : Plane} {q : ℝ} (D : Seed P o q)
    (g1 : Good (step P)) (g3 : Good (step (step (step P))))
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hP : ∀ w ∈ P, w = a ∨ w = b ∨ w = c)
    (hneg : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ip (u-o) (v-o) < 0) : False := by
  obtain ⟨x,hx,hxn,hxa,hxb⟩ := negative_pair D g1 ha hb hc hab hac hbc hP hneg
  obtain ⟨y,hy,hyn,hya,hyc⟩ := negative_pair D g1 ha hc hb hac hab hbc.symm
    (fun w hw => by rcases hP w hw with h|h|h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)) hneg
  have hxy : x ≠ y := by
    intro e
    have hxo : x = o := D.uniq x (fun w hw => by
      rcases hP w hw with rfl | rfl | rfl
      · exact hxa
      · exact hxb
      · exact e ▸ hyc)
    exact (different D.origin hxn) hxo.symm
  have haq := D.rad a ha
  have hao : a ≠ o := by
    intro h; rw [h,sub_self,nq_zero] at haq; linarith [D.qpos]
  let u := a-o
  let m := pos o u (1/2)
  let v := (x-o)-(m-o)
  have bis (p : Plane) (hp : powAt o p a = 0) : ip u (p-o) = q/2 := by
    change ip (a-o) (p-o) = _
    rw [ip_comm]; unfold powAt at hp; linarith only [hp,haq]
  have hva : ip v u = 0 := by
    change ip ((x-o)-(m-o)) (a-o)=0
    have hsub : ip ((x-o)-(m-o)) (a-o) = ip (x-o) (a-o) - ip (m-o) (a-o) := inner_sub_left _ _ _
    rw [hsub,ip_comm (x-o) (a-o),bis x hxa,pos_sub,ip_smulL,ss,haq]
    ring
  have hvn : v ≠ 0 := by
    intro hv
    have e : x-o = m-o := sub_eq_zero.mp hv
    have he : ip (x-o) (b-o) = (1/2)*ip u (b-o) := by rw [e,pos_sub,ip_smulL]
    have hn := hneg a ha b hb hab
    change ip u (b-o) < 0 at hn
    unfold powAt at hxb
    linarith only [he,hn,hxb,D.rad _ hb,D.qpos]
  have hvx : 0 < ip v (x-o) := by
    have hxx : x-o = v+(m-o) := by dsimp only [v]; abel
    rw [hxx,ip_addR,ss,pos_sub,ip_smulR,hva,mul_zero,add_zero]
    exact nq_pos hvn
  have hclear (w : Plane) (hw : w ∈ step (step P)) (hwo : w ≠ o) (hwa : w ≠ a) : 0 < powAt o m w := by
    by_cases h : w ∈ P
    · simp only [m,powAt,pos_sub,ip_smulL,D.rad w h]
      change 0 < q - 2*(1/2*ip (a-o) (w-o))
      linarith only [D.qpos,hneg a ha w h hwa.symm]
    · obtain ⟨p,hp,hpa,he⟩ := D.touch w hw h hwo a
      exact diameter_clear ((D.rad p hp).trans haq.symm) (hneg a ha p hp hpa.symm) he
  obtain ⟨z,w,hw,hwv,hza,hzw,hZ⟩ := hit_circle (step (step P)) hx hva hvx hclear
  have hz : z ∈ step (step (step P)) := adjoin _ (o:=o) (keep _ D.origin) (keep _ (keep _ ha)) hw
    (not_col_of_dot hao hva hwv) (by simpa only [powAt_origin] using hza)
    (by simpa only [powAt_origin] using hzw) (by simpa only [powAt_origin] using hZ)
  have hzn : z ∉ step (step P) := fresh (o:=o) (z:=z) hao.symm
    (by simp only [powAt_origin,hza]) (by simpa only [powAt_origin] using hZ)
  apply g3 x (keep _ hx) y (keep _ hy) z hz hxy (different hx hzn) (different hy hzn)
  apply dot_col (sub_ne_zero.mpr hao)
  · rw [← show (y-o)-(x-o)=y-x by abel,ip_subR,bis y hya,bis x hxa,sub_self]
  · rw [← show (z-o)-(x-o)=z-x by abel,ip_subR,bis z hza,bis x hxa,sub_self]

lemma max_cases (x y z : ℝ) :
    (0 ≤ x ∧ y ≤ x ∧ z ≤ x) ∨ (0 ≤ y ∧ x ≤ y ∧ z ≤ y) ∨
    (0 ≤ z ∧ x ≤ z ∧ y ≤ z) ∨ (x < 0 ∧ y < 0 ∧ z < 0) := by
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · rcases le_or_gt 0 z with hz | hz
      · exact Or.inr (Or.inr (Or.inl ⟨hz,hxy.trans hyz,hyz⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨(hxy.trans hyz).trans_lt hz,hyz.trans_lt hz,hz⟩))
    · rcases le_or_gt 0 y with hy | hy
      · exact Or.inr (Or.inl ⟨hy,hxy,hzy⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hxy.trans_lt hy,hy,hzy.trans_lt hy⟩))
  · rcases le_total x z with hxz | hzx
    · rcases le_or_gt 0 z with hz | hz
      · exact Or.inr (Or.inr (Or.inl ⟨hz,hxz,hyx.trans hxz⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hxz.trans_lt hz,(hyx.trans hxz).trans_lt hz,hz⟩))
    · rcases le_or_gt 0 x with hx | hx
      · exact Or.inl ⟨hx,hyx,hzx⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hx,hyx.trans_lt hx,hzx.trans_lt hx⟩))

lemma three_stages (P : Finset Plane) {a b c : Plane} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hP : ∀ w ∈ P, w = a ∨ w = b ∨ w = c) (hn : ¬ Collinear ℝ {a,b,c})
    (g1 : Good (step P)) (g2 : Good (step (step P))) (g3 : Good (step (step (step P)))) : False := by
  obtain ⟨o,q,D⟩ := make_seed P ha hb hc hP hn
  have useSmall (u v w : Plane) (hu : u ∈ P) (hv : v ∈ P) (huv : u ≠ v)
      (hP' : ∀ p ∈ P, p = u ∨ p = v ∨ p = w) (hp : 0 ≤ ip (u-o) (v-o))
      (huw : ip (u-o) (w-o) ≤ ip (u-o) (v-o)) (hvw : ip (v-o) (w-o) ≤ ip (u-o) (v-o)) : False := by
    obtain ⟨hU,hV,_⟩ := pair_ip (D.rad u hu) (D.rad v hv)
    apply nonneg_case D g1 g2 g3 hu hv huv hp
    intro p hp'
    rcases hP' p hp' with rfl | rfl | rfl
    · exact hU.le
    · exact hV.le
    · rw [ip_addL]
      have h := nq_sub (u-o) (v-o)
      rw [D.rad _ hu,D.rad _ hv,ip_comm (v-o) (u-o)] at h
      linarith only [h,huw,hvw,sq_nonneg ‖(u-o)-(v-o)‖]
  rcases max_cases (ip (a-o) (b-o)) (ip (a-o) (c-o)) (ip (b-o) (c-o)) with
    ⟨p,h1,h2⟩ | ⟨p,h1,h2⟩ | ⟨p,h1,h2⟩ | ⟨h1,h2,h3⟩
  · exact useSmall a b c ha hb hab hP p h1 h2
  · apply useSmall a c b ha hc hac _ p h1 (by rwa [ip_comm (c-o) (b-o)])
    intro w hw; rcases hP w hw with h|h|h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)
  · apply useSmall b c a hb hc hbc _ p (by rwa [ip_comm (b-o) (a-o)]) (by rwa [ip_comm (c-o) (a-o)])
    intro w hw; rcases hP w hw with h|h|h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h)
  · apply negative_case D g1 g3 ha hb hc hab hac hbc hP
    intro u hu v hv h
    rcases hP u hu with rfl | rfl | rfl <;> rcases hP v hv with rfl | rfl | rfl
    all_goals first | exact (h rfl).elim | assumption | rw [ip_comm]; assumption

end OMA.S_mo_283093

open OMA.S_mo_283093

theorem OMA.solution : type_of% @OMA.S_mo_283093.main := by
  classical
  intro P hp hn
  left
  change ∃ (n : ℕ) (a b c : Plane), (a ∈ step^[n] P) ∧ (b ∈ step^[n] P) ∧ (c ∈ step^[n] P) ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Collinear ℝ {a,b,c}
  by_contra h
  have g (n : ℕ) : Good (step^[n] P) := fun a ha b hb c hc hab hac hbc hcol =>
    h ⟨n,a,b,c,ha,hb,hc,hab,hac,hbc,hcol⟩
  have gi (n : ℕ) : step^[n+1] P = step (step^[n] P) := Function.iterate_succ_apply' _ _ _
  have g1 : Good (step P) := by simpa only [gi,Function.iterate_zero, id_eq] using g 1
  have g2 : Good (step (step P)) := by simpa only [gi,Function.iterate_zero,id_eq] using g 2
  have g3 : Good (step (step (step P))) := by simpa only [gi,Function.iterate_zero,id_eq] using g 3
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp hp
  refine three_stages P (a:=a) (b:=b) (c:=c) ?_ ?_ ?_ hab hac hbc ?_ ?_ g1 g2 g3
  · simp [he]
  · simp [he]
  · simp [he]
  · intro w hw; simpa [he] using hw
  · simpa [he] using hn
