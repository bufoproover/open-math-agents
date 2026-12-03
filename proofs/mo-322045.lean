import OMAStatements.S_mo_322045

open OMA.S_mo_322045 Set
open scoped BigOperators
namespace Ag
abbrev I := Fin 8
abbrev M := Fin 256
abbrev V := Ambient 8

def bit (m : M) (i : I) : ℕ := if m.val.testBit i.val then 1 else 0

def good (m : M) : Prop := (∑ i : I, bit m i) = 4 ∧
  (List.range 8).foldl (fun a i => if m.val.testBit i then a ^^^ i else a) 0 ≠ 0
instance (m : M) : Decidable (good m) := by unfold good; infer_instance
noncomputable def pt (m : M) : V := WithLp.toLp 2 fun i => (bit m i : ℝ)
@[simp] lemma pt_apply (m : M) (i : I) : pt m i = (bit m i : ℝ) := rfl

def typ (j : Fin 3) (m : M) : Prop := good m ∧ (j.val ≥ 1 → bit m 0 = 1) ∧ (j.val ≥ 2 → bit m 7 = 0)
instance (j : Fin 3) (m : M) : Decidable (typ j m) := by unfold typ; infer_instance
noncomputable def S (j : Fin 3) : Set V := pt '' {m | typ j m}
noncomputable def P (j : Fin 3) : Set V := convexHull ℝ (S j)
lemma good_typ (m : M) : typ 0 m ↔ good m := by simp [typ]
lemma memP {j : Fin 3} {m : M} (h : typ j m) : pt m ∈ P j := subset_convexHull ℝ _ ⟨m,h,rfl⟩
lemma ptSpan {j : Fin 3} {m : M} (h : typ j m) : pt m ∈ affineSpan ℝ (P j) :=
  subset_affineSpan ℝ _ (memP h)
lemma t23 : ∀ j : Fin 3, typ j (23 : M) := by decide
lemma t39 : typ 2 (39 : M) := by decide
lemma g23 : good (23 : M) := by decide
lemma g27 : good (27 : M) := by decide
lemma bit01 (m : M) (i : I) : bit m i = 0 ∨ bit m i = 1 := by unfold bit; split <;> simp

lemma pt_inj : Function.Injective pt := by
  intro m n h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · have h' := congrArg (fun x : V => x (⟨i,hi⟩ : I)) h
    simp only [pt_apply, Nat.cast_inj, bit] at h'
    change (if m.val.testBit i then (1 : ℕ) else 0) = (if n.val.testBit i then 1 else 0) at h'
    cases hm : m.val.testBit i <;> cases hn : n.val.testBit i <;> simp_all
  · have hp : 2 ^ 8 ≤ (2 : ℕ) ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hm : m.val < 2 ^ i := lt_of_lt_of_le m.isLt hp
    have hn : n.val < 2 ^ i := lt_of_lt_of_le n.isLt hp
    rw [Nat.testBit_eq_false_of_lt hm, Nat.testBit_eq_false_of_lt hn]

lemma comb (a b : ℝ) (x y : V) (i : I) : (a • x + b • y) i = a * x i + b * y i := rfl

lemma face_hull {s F : Set V} (hF : IsExtreme ℝ (convexHull ℝ s) F) (hc : Convex ℝ F) :
    F = convexHull ℝ (s ∩ F) := by
  apply Subset.antisymm ?_ (convexHull_min inter_subset_right hc)
  suffices h : convexHull ℝ s ⊆ {x | x ∈ convexHull ℝ s ∧ (x ∈ F → x ∈ convexHull ℝ (s ∩ F))} from
    fun x hx => (h (hF.subset hx)).2 hx
  apply convexHull_min
  · exact fun x hx => ⟨subset_convexHull ℝ _ hx, fun h => subset_convexHull ℝ _ ⟨hx,h⟩⟩
  · intro x hx y hy a b ha hb hab
    refine ⟨convex_convexHull ℝ s hx.1 hy.1 ha hb hab, fun hz => ?_⟩
    by_cases ha' : a = 0
    · simpa [ha', show b = 1 by linarith] using hy.2 (by simpa [ha', show b = 1 by linarith] using hz)
    by_cases hb' : b = 0
    · simpa [hb', show a = 1 by linarith] using hx.2 (by simpa [hb', show a = 1 by linarith] using hz)
    have hs : a • x + b • y ∈ openSegment ℝ x y := ⟨a,b,lt_of_le_of_ne ha (Ne.symm ha'),lt_of_le_of_ne hb (Ne.symm hb'),hab,rfl⟩
    exact convex_convexHull ℝ _ (hx.2 (hF.left_mem_of_mem_openSegment hx.1 hy.1 hz hs))
      (hy.2 (hF.right_mem_of_mem_openSegment hx.1 hy.1 hz hs)) ha hb hab

lemma box {j : Fin 3} {x : V} (hx : x ∈ P j) (i : I) : 0 ≤ x i ∧ x i ≤ 1 := by
  apply convexHull_min (t := {z : V | 0 ≤ z i ∧ z i ≤ 1}) ?_ ?_ hx
  · rintro _ ⟨m, hm, rfl⟩
    rcases bit01 m i with h | h <;> simp [h]
  · intro x hx y hy a b ha hb hab
    change 0 ≤ x i ∧ x i ≤ 1 at hx
    change 0 ≤ y i ∧ y i ≤ 1 at hy
    change 0 ≤ (a • x + b • y) i ∧ (a • x + b • y) i ≤ 1
    rw [comb]
    constructor <;> nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1,
      mul_nonneg ha (sub_nonneg.mpr hx.2), mul_nonneg hb (sub_nonneg.mpr hy.2)]

lemma vertices (j : Fin 3) : (P j).extremePoints ℝ = S j := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨m, hm, rfl⟩
  refine ⟨subset_convexHull ℝ _ ⟨m,hm,rfl⟩, ?_⟩
  rintro x hx y hy ⟨a,b,ha,hb,hab,he⟩
  ext i
  have he' := congrArg (fun v : V => v i) he
  rw [comb, pt_apply] at he'
  rcases box hx i with ⟨hx0,hx1⟩
  rcases box hy i with ⟨hy0,hy1⟩
  rw [pt_apply]
  rcases bit01 m i with h | h <;> rw [h] at he' ⊢ <;> push_cast at he' ⊢ <;>
    nlinarith [mul_nonneg ha.le hx0, mul_nonneg hb.le hy0, mul_nonneg ha.le (sub_nonneg.mpr hx1),
      mul_nonneg hb.le (sub_nonneg.mpr hy1), mul_pos_iff_of_pos_left ha (b := x i),
      mul_pos_iff_of_pos_left ha (b := 1 - x i)]

def dif (m n : M) : ℕ := ∑ i : I, if bit m i = bit n i then 0 else 1

def pm (k : Fin 5) (i : I) : I :=
  ![![0,2,1,3,4,6,5,7], ![0,1,4,5,2,3,6,7], ![1,0,2,3,4,5,7,6],
    ![1,0,3,2,5,4,7,6], ![0,1,3,2,4,5,7,6]] k i
lemma pm_inv : ∀ (k : Fin 5) (i : I), pm k (pm k i) = i := by decide

def perm (k : Fin 5) : I ≃ I := ⟨pm k, pm k, pm_inv k, pm_inv k⟩
def act (k : Fin 5) (m : M) : M := Fin.ofNat _ (∑ i : I, 2 ^ i.val * bit m (pm k i))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma bit_act : ∀ (k : Fin 5) (m : M), good m → ∀ i : I, bit (act k m) i = bit m (pm k i) := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma good_act : ∀ (k : Fin 5) (m : M), good m → good (act k m) := by decide

noncomputable def iso (k : Fin 5) : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (perm k)

lemma iso_act (k : Fin 5) {m : M} (hm : good m) : iso k (pt m) = pt (act k m) := by
  ext i
  change (bit m (pm k i) : ℝ) = bit (act k m) i
  rw [bit_act k m hm]

abbrev L := V ≃ₗᵢ[ℝ] V

def Pres (e : L) : Prop := e '' S 0 = S 0

lemma iso_pres (k : Fin 5) : Pres (iso k) := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    have h := (good_typ m).mp hm
    rw [iso_act k h]
    exact ⟨_, (good_typ _).mpr (good_act k m h), rfl⟩
  · rintro _ ⟨m,hm,rfl⟩
    have h := (good_typ m).mp hm
    refine ⟨pt (act k m), ⟨_, (good_typ _).mpr (good_act k m h), rfl⟩, ?_⟩
    ext i
    change (bit (act k m) (pm k i) : ℝ) = bit m i
    rw [bit_act k m h, pm_inv]

lemma pres_trans {e f : L} (he : Pres e) (hf : Pres f) : Pres (e.trans f) := by
  change (fun x => f (e x)) '' S 0 = S 0
  rw [← image_image, he, hf]
lemma pres_symm {e : L} (he : Pres e) : Pres e.symm := by
  change e.symm '' S 0 = S 0
  calc
    e.symm '' S 0 = e.symm '' (e '' S 0) := congrArg _ he.symm
    _ = _ := by simp [image_image]

lemma preserveP {e : L} (he : Pres e) : e '' P 0 = P 0 := by
  change (e.toLinearEquiv.toLinearMap) '' convexHull ℝ (S 0) = P 0
  rw [LinearMap.image_convexHull]
  change convexHull ℝ (e '' S 0) = _
  rw [he]
  rfl

lemma preserveSpan {e : L} (he : Pres e) :
    e '' (affineSpan ℝ (P 0) : Set V) = (affineSpan ℝ (P 0) : Set V) := by
  let f := e.toLinearEquiv.toLinearMap.toAffineMap
  change (AffineSubspace.map f (affineSpan ℝ (P 0)) : Set V) = _
  rw [AffineSubspace.map_span]
  change (affineSpan ℝ (e '' P 0) : Set V) = _
  rw [preserveP he]

noncomputable def restrict (e : L) (he : Pres e) : IsometryEquiv (SpanPoints (P 0)) (SpanPoints (P 0)) where
  toEquiv := (show Set.BijOn e (affineSpan ℝ (P 0) : Set V) (affineSpan ℝ (P 0) : Set V) from
    ⟨(image_subset_iff.mp (preserveSpan he).le), e.injective.injOn, (preserveSpan he).ge⟩).equiv e
  isometry_toFun := Isometry.of_dist_eq fun x y => e.isometry.dist_eq x.val y.val

lemma span_image {e : L} (he : Pres e) (F : Set V) (hF : F ⊆ (affineSpan ℝ (P 0) : Set V)) :
    restrict e he '' inSpan (P 0) F = inSpan (P 0) (e '' F) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.val, hy, rfl⟩
  · rintro ⟨v,hv,h⟩
    exact ⟨⟨v, hF hv⟩, hv, Subtype.ext h⟩

noncomputable def symmetry (e : L) (he : Pres e) : Symmetry (P 0) :=
  ⟨restrict e he, by rw [span_image he _ (subset_affineSpan ℝ _), preserveP he]⟩

def goodSet := (Finset.univ : Finset M).filter good
def nearSet := (Finset.univ : Finset M).filter (fun n => good n ∧ dif 23 n = 2)
def reach (K : Finset (Fin 5)) (o : M) : ℕ → Finset M
  | 0 => {o}
  | t+1 => let r := reach K o t; r ∪ K.biUnion (fun k => r.image (act k))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma all_reach : reach Finset.univ 23 10 = goodSet := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma near_reach : reach {0,1,2} 27 6 = nearSet := by decide

lemma stab : ∀ k : Fin 5, k ∈ ({0,1,2} : Finset (Fin 5)) → act k 23 = 23 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma test_edge : ∀ n : M, good n → n ≠ 23 → dif 23 n = 2 ∨ ∃ q ∈ nearSet,
    let r : M := Fin.ofNat _ ((23 : ℕ) ^^^ n.val ^^^ q.val)
    good r ∧ q ≠ n ∧ ∀ i : I, bit 23 i + bit n i = bit q i + bit r i := by decide

lemma reach_iso (K : Finset (Fin 5)) (o : M) (ho : good o) {t : ℕ} {m : M} (h : m ∈ reach K o t) :
    ∃ e : L, Pres e ∧ good m ∧ e (pt o) = pt m ∧ ((∀ k ∈ K, act k 23 = 23) → e (pt 23) = pt 23) := by
  induction t generalizing m with
  | zero =>
    have : m = o := by simpa [reach] using h
    subst m
    exact ⟨LinearIsometryEquiv.refl ℝ V, by simp [Pres], ho, rfl, fun _ => rfl⟩
  | succ t ih =>
    rw [reach, Finset.mem_union] at h
    rcases h with h | h
    · exact ih h
    · obtain ⟨k,hk,h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨e,he,hn',heq,hfix⟩ := ih hn
      refine ⟨e.trans (iso k), pres_trans he (iso_pres k), good_act k n hn', ?_, ?_⟩
      · change iso k (e (pt o)) = _
        rw [heq, iso_act k hn']
      · intro hK
        change iso k (e (pt 23)) = _
        rw [hfix hK, iso_act k g23, hK k hk]

lemma v_orbit (m : M) (hm : good m) : ∃ e : L, Pres e ∧ e (pt 23) = pt m := by
  have h : m ∈ reach Finset.univ 23 10 := by rw [all_reach]; simp [goodSet,hm]
  obtain ⟨e,he,_,hv,_⟩ := reach_iso _ _ g23 h
  exact ⟨e,he,hv⟩

lemma n_orbit (m : M) (hm : good m) (hd : dif 23 m = 2) :
    ∃ e : L, Pres e ∧ e (pt 27) = pt m ∧ e (pt 23) = pt 23 := by
  have h : m ∈ reach {0,1,2} 27 6 := by rw [near_reach]; simp [nearSet,hm,hd]
  obtain ⟨e,he,_,hv,hfix⟩ := reach_iso _ _ g27 h
  exact ⟨e,he,hv,hfix stab⟩

lemma vt : VertexTransitive (P 0) := by
  intro x y hx hy
  change x.val ∈ (P 0).extremePoints ℝ at hx
  change y.val ∈ (P 0).extremePoints ℝ at hy
  rw [vertices] at hx hy
  obtain ⟨m,hm,hmx⟩ := hx
  obtain ⟨n,hn,hny⟩ := hy
  obtain ⟨e,he,hem⟩ := v_orbit m ((good_typ m).mp hm)
  obtain ⟨f,hf,hfn⟩ := v_orbit n ((good_typ n).mp hn)
  refine ⟨symmetry (e.symm.trans f) (pres_trans (pres_symm he) hf), Subtype.ext ?_⟩
  change f (e.symm x.val) = y.val
  rw [← hmx, ← hem, e.symm_apply_apply, hfn, hny]

lemma rank_one {F : Set V} (h : affineDim F = 1) {x y : V} (hx : x ∈ F) (hy : y ∈ F) (hne : x ≠ y) :
    (affineSpan ℝ ({x,y} : Set V)).direction = (affineSpan ℝ F).direction := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_mono ℝ (by rw [insert_subset_iff, singleton_subset_iff]; exact ⟨hx,hy⟩))
  · rw [direction_affineSpan, vectorSpan_pair]
    change Module.finrank ℝ ↥(Submodule.span ℝ ({x -ᵥ y} : Set V)) = affineDim F
    rw [h]
    exact finrank_span_singleton (vsub_ne_zero.mpr hne)

lemma line_pair {F : Set V} (hF : affineDim F = 1)
    {m n q : M} (hm : pt m ∈ F) (hn : pt n ∈ F) (hq : pt q ∈ F) (hne : m ≠ n) : q = m ∨ q = n := by
  have hne' : pt m ≠ pt n := fun h => hne (pt_inj h)
  have hdir := rank_one hF hm hn hne'
  have hlin : pt q ∈ affineSpan ℝ ({pt m,pt n} : Set V) := by
    apply (AffineSubspace.vsub_right_mem_direction_iff_mem (left_mem_affineSpan_pair ℝ (pt m) (pt n)) _).mp
    rw [hdir]
    exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ F hq) (subset_affineSpan ℝ F hm)
  obtain ⟨a,ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hlin
  have hi : ∃ i : I, bit m i ≠ bit n i := by
    by_contra! h
    apply hne'
    ext i
    simp [h i]
  obtain ⟨i,hi⟩ := hi
  have he := congrArg (fun x : V => x i) ha
  rw [AffineMap.lineMap_apply_module, comb, pt_apply, pt_apply, pt_apply] at he
  have h01 : a = 0 ∨ a = 1 := by
    rcases bit01 m i with hm | hm <;> rcases bit01 n i with hn | hn <;> rcases bit01 q i with hq | hq <;>
      simp_all <;> (first | exact Or.inl (by linarith) | exact Or.inr (by linarith))
  rcases h01 with rfl | rfl
  · left; apply pt_inj; simpa using ha.symm
  · right; apply pt_inj; simpa using ha.symm

lemma edge_pair {F : Set V} (hF : IsFaceOfDim 1 (P 0) F) :
    ∃ m n : M, good m ∧ good n ∧ m ≠ n ∧ S 0 ∩ F = {pt m, pt n} ∧ F = convexHull ℝ {pt m, pt n} := by
  have he := face_hull hF.2.2.1 hF.2.1
  have hne : (S 0 ∩ F).Nonempty := convexHull_nonempty_iff.mp (he ▸ hF.1)
  obtain ⟨_,⟨m,hm,rfl⟩,hmF⟩ := hne
  have hn : ∃ n : M, typ 0 n ∧ pt n ∈ F ∧ m ≠ n := by
    by_contra! H
    have hh : S 0 ∩ F = {pt m} := by
      apply Subset.antisymm
      · rintro _ ⟨⟨n,hn,rfl⟩,hnF⟩
        rw [← H n hn hnF]
        exact mem_singleton _
      · exact singleton_subset_iff.mpr ⟨⟨m,hm,rfl⟩,hmF⟩
    have hdim := hF.2.2.2
    have hp : ({pt m, pt m} : Set V) = {pt m} := by simp
    rw [he, hh, convexHull_singleton, affineDim, ← hp, direction_affineSpan, vectorSpan_pair,
      vsub_self, Submodule.span_zero_singleton, finrank_bot] at hdim
    omega
  obtain ⟨n,hn,hnF,hmn⟩ := hn
  have hh : S 0 ∩ F = {pt m, pt n} := by
    apply Subset.antisymm
    · rintro _ ⟨⟨q,hq,rfl⟩,hqF⟩
      rcases line_pair hF.2.2.2 hmF hnF hqF hmn with rfl | rfl <;> simp
    · rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨⟨⟨m,hm,rfl⟩,hmF⟩,⟨⟨n,hn,rfl⟩,hnF⟩⟩
  exact ⟨m,n,(good_typ _).mp hm,(good_typ _).mp hn,hmn,hh,he.trans (congrArg _ hh)⟩

lemma image_pair_hull (e : L) (x y : V) :
    e '' convexHull ℝ ({x,y} : Set V) = convexHull ℝ {e x,e y} := by
  change (e.toLinearEquiv.toLinearMap) '' convexHull ℝ ({x,y} : Set V) = _
  rw [LinearMap.image_convexHull, image_pair]
  rfl

lemma edge_orbit (F : Set V) (hF : IsFaceOfDim 1 (P 0) F) :
    ∃ e : L, Pres e ∧ e '' convexHull ℝ ({pt 23,pt 27} : Set V) = F := by
  obtain ⟨m,n,hm,hn,hmn,hSF,hFE⟩ := edge_pair hF
  obtain ⟨f,hf,hfm⟩ := v_orbit m hm
  have hn' : pt n ∈ f '' S 0 := hf.symm ▸ (show pt n ∈ S 0 from ⟨n,(good_typ _).mpr hn,rfl⟩)
  obtain ⟨_,⟨w,hw,rfl⟩,hfw⟩ := hn'
  have hw' : good w := (good_typ _).mp hw
  have hwne : w ≠ 23 := by
    rintro rfl
    exact hmn (pt_inj (hfm.symm.trans hfw))
  have hd : dif 23 w = 2 := by
    rcases test_edge w hw' hwne with h | ⟨q,hq,hr,hqn,hbal⟩
    · exact h
    let r : M := Fin.ofNat _ ((23 : ℕ) ^^^ w.val ^^^ q.val)
    change good r at hr
    have hq' : good q ∧ dif 23 q = 2 := by simpa [nearSet] using hq
    have hqne : q ≠ 23 := by intro h; subst q; simp [dif] at hq'
    have hvsum : pt 23 + pt w = pt q + pt r := by
      ext i
      change (bit 23 i : ℝ) + bit w i = (bit q i : ℝ) + bit r i
      exact_mod_cast hbal i
    have hsum : pt m + pt n = f (pt q) + f (pt r) := by
      simpa only [map_add, hfm, hfw] using congrArg f hvsum
    let x : V := (1/2 : ℝ) • pt m + (1/2 : ℝ) • pt n
    have hmF : pt m ∈ F := (show pt m ∈ S 0 ∩ F by rw [hSF]; simp).2
    have hnF : pt n ∈ F := (show pt n ∈ S 0 ∩ F by rw [hSF]; simp).2
    have hx : x ∈ F := hF.2.1 hmF hnF (by norm_num) (by norm_num) (by norm_num)
    have hx' : x ∈ openSegment ℝ (f (pt q)) (f (pt r)) := by
      refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
      dsimp [x]
      rw [← smul_add, ← smul_add, hsum]
    have hqS : f (pt q) ∈ S 0 := hf ▸ (show f (pt q) ∈ f '' S 0 from ⟨pt q,⟨q,(good_typ _).mpr hq'.1,rfl⟩,rfl⟩)
    have hrS : f (pt r) ∈ S 0 := hf ▸ (show f (pt r) ∈ f '' S 0 from ⟨pt r,⟨r,(good_typ _).mpr hr,rfl⟩,rfl⟩)
    have hqF := hF.2.2.1.left_mem_of_mem_openSegment (subset_convexHull ℝ _ hqS) (subset_convexHull ℝ _ hrS) hx hx'
    have hqSF : f (pt q) ∈ S 0 ∩ F := ⟨hqS,hqF⟩
    rw [hSF, mem_insert_iff, mem_singleton_iff, ← hfm, ← hfw] at hqSF
    exact False.elim (hqSF.elim (fun h => hqne (pt_inj (f.injective h))) (fun h => hqn (pt_inj (f.injective h))))
  obtain ⟨e,he,h27,h23⟩ := n_orbit w hw' hd
  refine ⟨e.trans f, pres_trans he hf, ?_⟩
  rw [image_pair_hull]
  change convexHull ℝ ({f (e (pt 23)), f (e (pt 27))} : Set V) = F
  rw [h23, h27, hfm, hfw, ← hFE]

lemma et : EdgeTransitive (P 0) := by
  intro F G hF hG
  obtain ⟨e,he,heF⟩ := edge_orbit F hF
  obtain ⟨f,hf,hfG⟩ := edge_orbit G hG
  have hg := pres_trans (pres_symm he) hf
  refine ⟨symmetry (e.symm.trans f) hg, ?_⟩
  change restrict (e.symm.trans f) hg '' inSpan (P 0) F = _
  rw [span_image hg F (hF.2.2.1.subset.trans (subset_affineSpan ℝ _))]
  have hi : (e.symm.trans f) '' F = G := by
    change (fun x => f (e.symm x)) '' F = _
    have hcancel (T : Set V) : e.symm '' (e '' T) = T := by simp [image_image]
    rw [← image_image, ← heF, hcancel, hfG]
  rw [hi]

def free (j : Fin 3) (i : I) : Prop := (j.val ≥ 1 → i ≠ 0) ∧ (j.val ≥ 2 → i ≠ 7)
instance (j : Fin 3) (i : I) : Decidable (free j i) := by unfold free; infer_instance
abbrev K (j : Fin 3) := {i : I // free j i ∧ i ≠ 1}
lemma cardK : ∀ j : Fin 3, Fintype.card (K j) = 7 - j.val := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma swap_witness : ∀ (j : Fin 3) (i : I), free j i → i ≠ 1 →
    ∃ m : M, ∃ n : M, typ j m ∧ typ j n ∧ ∀ k : I,
      bit m k + (if k = 1 then 1 else 0) = bit n k + (if k = i then 1 else 0) := by decide

noncomputable def coord (i : I) : V →ₗ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap
@[simp] lemma coord_apply (i : I) (x : V) : coord i x = x i := rfl
noncomputable def lsum : V →ₗ[ℝ] ℝ := ∑ i : I, coord i
@[simp] lemma lsum_apply (x : V) : lsum x = ∑ i : I, x i := by simp [lsum, LinearMap.sum_apply]

noncomputable def C (j : Fin 3) : Submodule ℝ V :=
  lsum.ker ⊓ ⨅ i : {i : I // ¬free j i}, (coord i.val).ker
lemma memC {j : Fin 3} {v : V} : v ∈ C j ↔ lsum v = 0 ∧ ∀ i : I, ¬free j i → coord i v = 0 := by
  simp [C, Submodule.mem_iInf, Subtype.forall]

lemma sum_pt {m : M} (hm : good m) : lsum (pt m) = 4 := by
  simp only [lsum_apply, pt_apply, ← Nat.cast_sum, hm.1]
  norm_num

lemma dir_sub (j : Fin 3) : (affineSpan ℝ (P j)).direction ≤ C j := by
  have ht : affineSpan ℝ (P j) ≤ AffineSubspace.mk' (pt 23) (C j) := by
    rw [P, affineSpan_convexHull, affineSpan_le]
    rintro _ ⟨m,hm,rfl⟩
    change pt m ∈ AffineSubspace.mk' (pt 23) (C j)
    rw [AffineSubspace.mem_mk']
    change pt m - pt 23 ∈ C j
    change typ j m at hm
    rw [memC, map_sub, sum_pt hm.1, sum_pt (t23 j).1, sub_self]
    refine ⟨rfl, fun i hi => ?_⟩
    have hh := t23 j
    have hcases : (j.val ≥ 1 ∧ i = 0) ∨ (j.val ≥ 2 ∧ i = 7) := by
      simpa only [free, not_and_or, Classical.not_imp, not_not] using hi
    rcases hcases with ⟨h,rfl⟩ | ⟨h,rfl⟩
    · simp [map_sub, hm.2.1 h, hh.2.1 h]
    · simp [map_sub, hm.2.2 h, hh.2.2 h]
  simpa using AffineSubspace.direction_le ht

noncomputable def proj (j : Fin 3) : (affineSpan ℝ (P j)).direction →ₗ[ℝ] (K j → ℝ) :=
  LinearMap.pi fun i => (coord i.val).comp (affineSpan ℝ (P j)).direction.subtype

lemma proj_apply (j : Fin 3) (x : (affineSpan ℝ (P j)).direction) (i : K j) : proj j x i = (x.val : V) i := rfl

lemma proj_inj (j : Fin 3) : Function.Injective (proj j) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx' := (LinearMap.mem_ker.mp hx)
  have hC := memC.mp (dir_sub j x.property)
  have hzero : ∀ i : I, i ≠ 1 → x.val i = 0 := by
    intro i hi
    by_cases h : free j i
    · exact congrFun hx' ⟨i,h,hi⟩
    · exact hC.2 i h
  have hsum := Finset.sum_erase_add (Finset.univ : Finset I) (fun i => x.val i) (Finset.mem_univ (1 : I))
  have hrest : ∑ i ∈ (Finset.univ : Finset I).erase (1 : I), x.val i = 0 :=
    Finset.sum_eq_zero fun i hi => hzero i (Finset.ne_of_mem_erase hi)
  rw [hrest, zero_add, ← lsum_apply, hC.1] at hsum
  apply Subtype.ext
  ext i
  by_cases hi : i = 1
  · simpa [hi] using hsum
  · exact hzero i hi

lemma proj_surj (j : Fin 3) : Function.Surjective (proj j) := by
  apply LinearMap.range_eq_top.mp
  let b := Pi.basisFun ℝ (K j)
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨m,n,hm,hn,he⟩ := swap_witness j i.val i.property.1 i.property.2
  use ⟨pt m - pt n, AffineSubspace.vsub_mem_direction (ptSpan hm) (ptSpan hn)⟩
  ext k
  rw [proj_apply]
  have hk := he k.val
  have hk1 : k.val ≠ 1 := k.property.2
  rw [if_neg hk1] at hk
  have hif : (if k.val = i.val then 1 else 0 : ℕ) = if k = i then 1 else 0 := by
    by_cases h : k = i
    · simp [h]
    · have h' : k.val ≠ i.val := fun hv => h (Subtype.ext hv)
      simp only [if_neg h, if_neg h']
  rw [hif] at hk
  have hh : (bit m k.val : ℝ) + 0 = (bit n k.val : ℝ) + ((if k = i then 1 else 0 : ℕ) : ℝ) := by
    exact_mod_cast hk
  change ((bit m k.val : ℝ) - (bit n k.val : ℝ)) = b i k
  have hbi : b i k = if k = i then 1 else 0 := by
    simp [b, Pi.basisFun_apply, Pi.single_apply, eq_comm]
  rw [hbi]
  by_cases h : k = i
  · rw [if_pos h] at hh ⊢
    norm_num only [Nat.cast_one, add_zero] at hh
    linarith
  · rw [if_neg h] at hh ⊢
    norm_num only [Nat.cast_zero, add_zero] at hh
    linarith

lemma dim (j : Fin 3) : affineDim (P j) = 7 - j.val := by
  unfold affineDim
  rw [(LinearEquiv.ofBijective (proj j) ⟨proj_inj j, proj_surj j⟩).finrank_eq]
  simpa using cardK j

def level (j : Fin 3) (i : I) (c : ℝ) : Set V := {x | x ∈ P j ∧ x i = c}

lemma level_convex (j : Fin 3) (i : I) (c : ℝ) : Convex ℝ (level j i c) := by
  intro x hx y hy a b ha hb hab
  change x ∈ P j ∧ x i = c at hx
  change y ∈ P j ∧ y i = c at hy
  refine ⟨convex_convexHull ℝ _ hx.1 hy.1 ha hb hab, ?_⟩
  rw [comb, hx.2, hy.2, ← add_mul, hab, one_mul]

lemma level_extreme (j : Fin 3) (i : I) (c : ℝ) (hc : c = 0 ∨ c = 1) : IsExtreme ℝ (P j) (level j i c) := by
  refine ⟨fun _ hx => hx.1, ?_⟩
  rintro x hx y hy z hz ⟨a,b,ha,hb,hab,he⟩
  have he' := congrArg (fun v : V => v i) he
  have hz' : z i = c := hz.2
  rw [comb,hz'] at he'
  refine ⟨hx, ?_⟩
  rcases box hx i with ⟨hx0,hx1⟩
  rcases box hy i with ⟨hy0,hy1⟩
  rcases hc with rfl | rfl <;>
    nlinarith [mul_nonneg ha.le hx0, mul_nonneg hb.le hy0, mul_nonneg ha.le (sub_nonneg.mpr hx1),
      mul_nonneg hb.le (sub_nonneg.mpr hy1), mul_pos_iff_of_pos_left ha (b := x i),
      mul_pos_iff_of_pos_left ha (b := 1 - x i)]

lemma slice {j k : Fin 3} {i : I} {c : ℕ}
    (hc : c = 0 ∨ c = 1) (ht : ∀ m, typ k m ↔ typ j m ∧ bit m i = c) :
    IsFaceOfDim (7-k.val) (P j) (P k) := by
  have he := level_extreme j i (c : ℝ) (by exact_mod_cast hc)
  have hv := level_convex j i (c : ℝ)
  have hh : S j ∩ level j i (c : ℝ) = S k := by
    ext x
    constructor
    · rintro ⟨⟨m,hm,rfl⟩,hx⟩
      refine ⟨m,(ht m).mpr ⟨hm,?_⟩,rfl⟩
      have hx' : pt m i = (c : ℝ) := hx.2
      simpa using hx'
    · rintro ⟨m,hm,rfl⟩
      obtain ⟨hm',hb⟩ := (ht m).mp hm
      exact ⟨⟨m,hm',rfl⟩,memP hm',by simp [hb]⟩
  have h : level j i (c : ℝ) = P k := by
    change IsExtreme ℝ (convexHull ℝ (S j)) (level j i (c : ℝ)) at he
    rw [face_hull he hv, hh, P]
  exact ⟨⟨pt 23,memP (t23 k)⟩, h ▸ hv, h ▸ he, dim k⟩

lemma f01 : IsFaceOfDim 6 (P 0) (P 1) := by
  exact slice (i := 0) (c := 1) (Or.inr rfl) (by intro m; simp [typ])
lemma f12 : IsFaceOfDim 5 (P 1) (P 2) := by
  exact slice (i := 7) (c := 0) (Or.inl rfl) (by intro m; simp [typ, and_assoc])

def nn (m : M) := {n ∈ (Finset.univ : Finset M) | typ 2 n ∧ dif m n = 2}
lemma deg₁ : (nn 23).card = 6 := by decide
lemma deg₂ : (nn 39).card = 7 := by decide

lemma dist2 (m n : M) : dist (pt m) (pt n) ^ 2 = (dif m n : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq, dif, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [pt_apply, pt_apply]
  rcases bit01 m i with hm | hm <;> rcases bit01 n i with hn | hn <;>
    norm_num [hm, hn, Real.dist_eq]

abbrev A := SpanPoints (P 2)
noncomputable def a23 : A := ⟨pt 23, ptSpan (t23 2)⟩
noncomputable def a39 : A := ⟨pt 39, ptSpan t39⟩

def vert (x : A) : Prop := x ∈ inSpan (P 2) ((P 2).extremePoints ℝ)

def neigh (x : A) : Set A := {y | vert y ∧ dist x y ^ 2 = 2}

lemma map_vert (g : Symmetry (P 2)) {x : A} (hx : vert x) : vert (g.val x) := by
  let : Nonempty A := ⟨a23⟩
  let f := g.val.symm.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  have hmem (y : A) (hy : y ∈ inSpan (P 2) (P 2)) : g.val.symm y ∈ inSpan (P 2) (P 2) := by
    rw [← g.property] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    simpa using hz
  change (g.val x).val ∈ (P 2).extremePoints ℝ
  change x.val ∈ (P 2).extremePoints ℝ at hx
  have hgx : g.val x ∈ inSpan (P 2) (P 2) :=
    (show g.val '' inSpan (P 2) (P 2) ⊆ inSpan (P 2) (P 2) from g.property.le) ⟨x,hx.1,rfl⟩
  refine ⟨hgx, ?_⟩
  intro y hy z hz hs
  let y' : A := ⟨y, subset_affineSpan ℝ _ hy⟩
  let z' : A := ⟨z, subset_affineSpan ℝ _ hz⟩
  obtain ⟨a,b,ha,hb,hab,h⟩ := hs
  have coeline (u v : A) : (AffineMap.lineMap u v b).val = AffineMap.lineMap u.val v.val b :=
    (affineSpan ℝ (P 2)).subtype.apply_lineMap u v b
  have hline : AffineMap.lineMap y' z' b = g.val x := by
    apply Subtype.ext
    rw [coeline, AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
    exact h
  have hf := f.apply_lineMap y' z' b
  rw [hline] at hf
  change g.val.symm (g.val x) = AffineMap.lineMap (g.val.symm y') (g.val.symm z') b at hf
  have hp := congrArg (fun u : A => u.val) hf
  simp only [IsometryEquiv.symm_apply_apply] at hp
  rw [coeline, AffineMap.lineMap_apply_module, show 1 - b = a by linarith] at hp
  have hyx := hx.2 (hmem y' hy) (hmem z' hz) ⟨a,b,ha,hb,hab,hp.symm⟩
  have he : g.val.symm y' = x := Subtype.ext hyx
  have hyy := congrArg g.val he
  simp only [IsometryEquiv.apply_symm_apply] at hyy
  exact congrArg (fun u : A => u.val) hyy

noncomputable def symmS (g : Symmetry (P 2)) : Symmetry (P 2) := ⟨g.val.symm, by
  calc
    g.val.symm '' inSpan (P 2) (P 2) = g.val.symm '' (g.val '' inSpan (P 2) (P 2)) := congrArg _ g.property.symm
    _ = _ := by simp [image_image]⟩

lemma same_deg (g : Symmetry (P 2)) (x : A) : Nat.card (neigh x) = Nat.card (neigh (g.val x)) := by
  apply Nat.card_congr
  refine (show BijOn g.val (neigh x) (neigh (g.val x)) from ⟨?_,g.val.injective.injOn,?_⟩).equiv g.val
  · intro y hy
    exact ⟨map_vert g hy.1, by rw [g.val.isometry.dist_eq]; exact hy.2⟩
  · intro y hy
    refine ⟨g.val.symm y, ⟨map_vert (symmS g) hy.1, ?_⟩, g.val.apply_symm_apply y⟩
    have h := g.val.isometry.dist_eq x (g.val.symm y)
    rw [g.val.apply_symm_apply] at h
    rw [← h]
    exact hy.2

lemma deg (m : M) (hm : typ 2 m) : Nat.card (neigh ⟨pt m,ptSpan hm⟩) = (nn m).card := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  symm
  apply Nat.card_congr
  let f : ↥(↑(nn m) : Set M) → ↥(neigh ⟨pt m, ptSpan hm⟩) := fun n => by
    have hn : typ 2 n.val ∧ dif m n.val = 2 := by simpa [nn] using n.property
    refine ⟨⟨pt n.val, ptSpan hn.1⟩, ⟨?_,?_⟩⟩
    · change pt n.val ∈ (P 2).extremePoints ℝ
      rw [vertices]
      exact ⟨_, hn.1, rfl⟩
    · change dist (pt m) (pt n.val) ^ 2 = 2
      rw [dist2, hn.2]
      norm_num
  apply Equiv.ofBijective f
  constructor
  · intro n₁ n₂ h
    apply Subtype.ext
    apply pt_inj
    exact congrArg (fun u : ↥(neigh ⟨pt m, ptSpan hm⟩) => u.val.val) h
  · intro y
    have hy : y.val.val ∈ (P 2).extremePoints ℝ := y.property.1
    rw [vertices] at hy
    obtain ⟨n,hn,he⟩ := hy
    have hd : dist (pt m) y.val.val ^ 2 = 2 := y.property.2
    rw [← he, dist2] at hd
    have hd' : dif m n = 2 := by exact_mod_cast hd
    refine ⟨⟨n, by simp [nn, show typ 2 n from hn, hd']⟩, ?_⟩
    exact Subtype.ext (Subtype.ext he)

lemma not_vt : ¬ VertexTransitive (P 2) := by
  intro hv
  have Vtx (m : M) (hm : typ 2 m) : vert ⟨pt m, ptSpan hm⟩ := by
    change pt m ∈ (P 2).extremePoints ℝ
    rw [vertices]
    exact ⟨m,hm,rfl⟩
  obtain ⟨g,hg⟩ := hv a23 a39 (Vtx 23 (t23 2)) (Vtx 39 t39)
  have h := same_deg g a23
  rw [hg] at h
  change Nat.card (neigh ⟨pt 23,ptSpan (t23 2)⟩) = Nat.card (neigh ⟨pt 39,ptSpan t39⟩) at h
  rw [deg 23 (t23 2), deg 39 t39, deg₁, deg₂] at h
  omega

lemma not_uniform : ¬ Uniform (P 0) := by
  intro h
  unfold Uniform at h
  rw [show affineDim (P 0) = 7 from dim 0] at h
  rw [UniformAtDim] at h
  have h1 := h.2 (P 1) f01
  rw [UniformAtDim] at h1
  have h2 := h1.2 (P 2) f12
  rw [UniformAtDim] at h2
  exact not_vt h2.1

def gen (m : M) : M := if good m then m else 23
noncomputable def points (m : M) : V := pt (gen m)
lemma gen_range : range points = S 0 := by
  ext x
  constructor
  · rintro ⟨m,rfl⟩
    refine ⟨gen m, (good_typ _).mpr ?_, rfl⟩
    unfold gen
    split
    · assumption
    · exact g23
  · rintro ⟨m,hm,rfl⟩
    exact ⟨m, by simp [points, gen, hm.1]⟩

end Ag

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322045.main) := by
  intro h
  have hu := h 8 256 Ag.points (by decide)
  dsimp only at hu
  rw [Ag.gen_range] at hu
  exact Ag.not_uniform (hu Ag.vt Ag.et)
