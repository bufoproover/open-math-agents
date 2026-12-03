import OMAStatements.S_mo_315336

open OMA.S_mo_315336 Function
open scoped BigOperators Topology
namespace OMABasisPath

abbrev E (n : ℕ) := Fin n → ℝ
abbrev Spaces (n : ℕ) := Fin n → Submodule ℝ (E n)
abbrev Tuple {n : ℕ} (V : Spaces n) := (i : Fin n) → V i
noncomputable def D {n : ℕ} (V : Spaces n) : MultilinearMap ℝ (fun i => V i) ℝ :=
  (Pi.basisFun ℝ (Fin n)).det.toMultilinearMap.compLinearMap (fun i => (V i).subtype)

lemma D_eq {n : ℕ} (V : Spaces n) (x : Tuple V) : D V x = columnDet V x := by
  change (Pi.basisFun ℝ (Fin n)).det (fun i => (x i : E n)) = _
  rw [Pi.basisFun_det_apply, columnDet, ← Matrix.det_transpose]
  rfl

abbrev B {n : ℕ} := Module.Basis (Fin n) ℝ (E n)
abbrev raw {n : ℕ} {V : Spaces n} (x : Tuple V) : Fin n → E n := fun i => x i
noncomputable abbrev F {n : ℕ} := (Pi.basisFun ℝ (Fin n)).det

noncomputable def bas {n : ℕ} {V : Spaces n} {x : Tuple V} (h : D V x ≠ 0) : B (n := n) :=
  let H := (Pi.basisFun ℝ (Fin n)).is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)
  Module.Basis.mk H.1 H.2.ge

@[simp] lemma bas_apply {n : ℕ} {V : Spaces n} {x : Tuple V} (h : D V x ≠ 0) (i : Fin n) :
    bas h i = (x i : E n) := by simp [bas]

lemma raw_update {n : ℕ} {V : Spaces n} (x : Tuple V) (i : Fin n) (v : V i) :
    raw (update x i v) = update (raw x) i (v : E n) := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [update_of_ne h]

lemma det_coord {n : ℕ} {V : Spaces n} {x : Tuple V} (h : D V x ≠ 0) (i : Fin n) (v : E n) :
    F (update (raw x) i v) = D V x * (bas h).coord i v := by
  exact (congrArg (fun f : E n →ₗ[ℝ] ℝ => f v)
    ((Pi.basisFun ℝ (Fin n)).det_smul_mk_coord_eq_det_update
      ((Pi.basisFun ℝ (Fin n)).is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)).1
      ((Pi.basisFun ℝ (Fin n)).is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)).2.ge i)).symm

lemma det_update {n : ℕ} {V : Spaces n} {x : Tuple V} (h : D V x ≠ 0) (i : Fin n) (v : V i) :
    D V (update x i v) = D V x * (bas h).coord i v := by
  change F (raw (update x i v)) = _
  rw [raw_update, det_coord h]

abbrev Good {n : ℕ} (V : Spaces n) : Set (Tuple V) := {x | D V x ≠ 0}

section
variable {n : ℕ} {V : Spaces n}

lemma coord_self {x : Tuple V} (h : D V x ≠ 0) (i j : Fin n) :
    (bas h).coord i (x j : E n) = if i = j then 1 else 0 := by
  rw [Module.Basis.coord_apply, ← bas_apply h j, Module.Basis.repr_self]
  simp [Finsupp.single_apply, eq_comm]

lemma continuous_update' {i : Fin n} {X : Type} [TopologicalSpace X]
    {x : X → Tuple V} (hx : Continuous x) {g : X → V i} (hg : Continuous g) :
    Continuous (fun t => update (x t) i (g t)) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j; simpa using hg
  · simpa [update_of_ne h, Function.comp_def] using (continuous_apply j).comp hx

lemma join_update {x : Tuple V} (i : Fin n) (v : V i)
    (h : 0 < D V x * D V (update x i v)) : JoinedIn (Good V) x (update x i v) := by
  let g : ℝ → V i := fun t => (1-t) • x i + t • v
  have hg : Continuous g := by dsimp [g]; fun_prop
  refine JoinedIn.ofLine (continuous_update' (x := fun _ => x) continuous_const hg).continuousOn
    (by simp [g]) (by simp [g]) ?_
  rintro _ ⟨t, ht, rfl⟩
  change D V (update x i (g t)) ≠ 0
  rw [show g t = (1-t) • x i + t • v from rfl, (D V).map_update_add,
    (D V).map_update_smul, (D V).map_update_smul, update_eq_self]
  simp only [smul_eq_mul]
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hcomb : ∀ a b : ℝ, 0 < a → 0 < b → 0 < (1-t)*a + t*b := by
    intro a b ha hb
    rcases ht0.eq_or_lt with h0 | hp
    · rw [← h0]; simpa using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) ha.le) (mul_pos hp hb)
  rcases mul_pos_iff.mp h with hh | hh
  · exact (hcomb _ _ hh.1 hh.2).ne'
  · have H := hcomb _ _ (neg_pos.mpr hh.1) (neg_pos.mpr hh.2)
    simp only [mul_neg, ← neg_add, neg_pos] at H
    exact H.ne

lemma shear_det {x : Tuple V} (hx : D V x ≠ 0) (j : Fin n) (z : V j)
    (hz : (bas hx).coord j (z : E n) = 0) (t : ℝ) :
    D V (update x j (x j + t • z)) = D V x := by
  rw [det_update hx]
  simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, coord_self, eq_self,
    if_true, hz, smul_zero, add_zero, mul_one]

lemma shear_coord {x : Tuple V} (hx : D V x ≠ 0) (j : Fin n) (z : V j)
    (hz : (bas hx).coord j (z : E n) = 0) (t : ℝ)
    (hy : D V (update x j (x j + t • z)) ≠ 0) (i : Fin n) (v : E n) :
    (bas hy).coord i v = (bas hx).coord i v - t * (bas hx).coord i (z : E n) * (bas hx).coord j v := by
  change (bas hy).coord i v = ((bas hx).coord i - (t * (bas hx).coord i (z : E n)) • (bas hx).coord j) v
  congr 1
  apply (bas hy).ext
  intro k
  rw [bas_apply hy, coord_self hy]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  by_cases hj : k = j
  · subst k
    simp only [update_self, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, coord_self,
      hz, eq_self, if_true, mul_zero, add_zero, mul_one, smul_eq_mul, add_sub_cancel_right]
  · simp only [update_of_ne hj, coord_self, if_neg (Ne.symm hj), mul_zero, sub_zero]

lemma rank_sup_bound {m : ℕ} (hd : ∀ i, Module.finrank ℝ (V i) = m)
    (s : Finset (Fin n)) : Module.finrank ℝ ↥(s.sup V) ≤ s.card * m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by rw [hd]; omega)

lemma rank_strict {m : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (hd : ∀ i, Module.finrank ℝ (V i) = m)
    (ht : ∀ s : Finset (Fin n), s.card = Nat.ceil ((n : ℝ) / (m : ℝ)) → s.sup V = ⊤)
    (s : Finset (Fin n)) (hs : s.Nonempty) (hsn : s.card < n) :
    s.card < Module.finrank ℝ ↥(s.sup V) := by
  classical
  let k := Nat.ceil ((n : ℝ) / (m : ℝ))
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hk : k ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ hmR).2 (by
    have hnR : (0 : ℝ) ≤ n := by positivity
    have hmo : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith))
  by_cases hsk : k ≤ s.card
  · obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hsk
    have htop : s.sup V = ⊤ := top_le_iff.mp (ht t htc ▸ Finset.sup_mono hts)
    rw [htop, finrank_top, Module.finrank_fin_fun]
    exact hsn
  · have hmle : m ≤ Module.finrank ℝ ↥(s.sup V) := by
      obtain ⟨i, hi⟩ := hs
      rw [← hd i]
      exact Submodule.finrank_mono (Finset.le_sup hi)
    by_contra! hle
    have hs2 : 2 ≤ s.card := by omega
    obtain ⟨t, hst, -, htc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s)
      (show s.card ≤ k by omega) (show k ≤ (Finset.univ : Finset (Fin n)).card by simpa)
    have hu : s ∪ (t \ s) = t := by ext i; simp; aesop
    have htop : s.sup V ⊔ (t \ s).sup V = ⊤ := by rw [← Finset.sup_union, hu, ht t htc]
    have hr := (Submodule.finrank_add_le_finrank_add_finrank (s.sup V) ((t \ s).sup V))
    rw [htop, finrank_top, Module.finrank_fin_fun] at hr
    have hbound := rank_sup_bound hd (t \ s)
    rw [Finset.card_sdiff_of_subset hst, htc] at hbound
    have hlt : ((k - 1 : ℕ) : ℝ) < (n : ℝ) / (m : ℝ) := Nat.lt_ceil.mp (by omega)
    have hnlt : (k - 1) * m < n := by exact_mod_cast ((lt_div_iff₀ hmR).mp hlt)
    have hl : s.card ≤ (s.card - 1) * m := by
      have := Nat.mul_le_mul_left (s.card - 1) hm
      omega
    have he : (s.card - 1) + (k - s.card) = k - 1 := by omega
    rw [← he, Nat.add_mul] at hnlt
    omega

def Edge {x : Tuple V} (hx : D V x ≠ 0) (j i : Fin n) : Prop :=
  ∃ z : V j, (bas hx).coord i (z : E n) ≠ 0

lemma edge_self {x : Tuple V} (hx : D V x ≠ 0) (i : Fin n) : Edge hx i i :=
  ⟨x i, by rw [coord_self, if_pos rfl]; exact one_ne_zero⟩

lemma normalized_edge {x : Tuple V} (hx : D V x ≠ 0) {i j : Fin n} (hij : i ≠ j)
    (h : Edge hx i j) : ∃ z : V i, (bas hx).coord i (z : E n) = 0 ∧ (bas hx).coord j (z : E n) = 1 := by
  obtain ⟨v, hv⟩ := h
  let z := ((bas hx).coord j (v : E n))⁻¹ • (v - (bas hx).coord i (v : E n) • x i)
  refine ⟨z, ?_, ?_⟩
  · simp only [z, Submodule.coe_smul, Submodule.coe_sub, map_smul, map_sub, coord_self,
      eq_self, if_true, smul_eq_mul, mul_one, sub_self, mul_zero]
  · simp only [z, Submodule.coe_smul, Submodule.coe_sub, map_smul, map_sub, coord_self,
      if_neg hij.symm, smul_eq_mul, mul_zero, sub_zero, inv_mul_cancel₀ hv]

lemma improve {x : Tuple V} (hx : D V x ≠ 0) {i j k : Fin n}
    (hkj : Edge hx k j) (hji : Edge hx j i) (hki : ¬ Edge hx k i) :
    ∃ (y : Tuple V) (hy : D V y ≠ 0), D V y = D V x ∧ JoinedIn (Good V) x y ∧
      (∀ a b, Edge hx a b → Edge hy a b) ∧ Edge hy k i := by
  classical
  have hji' : j ≠ i := by rintro rfl; exact hki hkj
  obtain ⟨z, hz, hzi⟩ := normalized_edge hx hji' hji
  choose v hv using (show ∀ (p : Fin n × Fin n), ∃ v : V p.1, Edge hx p.1 p.2 →
      (bas hx).coord p.2 (v : E n) ≠ 0 by
    intro p
    by_cases h : Edge hx p.1 p.2
    · obtain ⟨v,hv⟩ := h; exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun hp => (h hp).elim⟩)
  let f (p : Fin n × Fin n) (t : ℝ) := (bas hx).coord p.2 (v p : E n) -
    t * (bas hx).coord p.2 (z : E n) * (bas hx).coord j (v p : E n)
  have he : ∀ p, ∀ᶠ t in 𝓝 (0 : ℝ), Edge hx p.1 p.2 → f p t ≠ 0 := by
    intro p
    by_cases h : Edge hx p.1 p.2
    · have hc : Continuous (f p) := by dsimp [f]; fun_prop
      exact (hc.continuousAt.eventually_ne (show f p 0 ≠ 0 by simpa [f] using hv p h)).mono (fun _ h' _ => h')
    · exact Filter.Eventually.of_forall (fun _ hp => (h hp).elim)
  have hea : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p, Edge hx p.1 p.2 → f p t ≠ 0 := Filter.eventually_all.mpr he
  have heb := hea.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨t, ht, hta⟩ := (heb.and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := hta
  let y := update x j (x j + t • z)
  have hd : D V y = D V x := shear_det hx j z hz t
  have hy : D V y ≠ 0 := hd ▸ hx
  refine ⟨y, hy, hd, join_update j _ (by change 0 < D V x * D V y; rw [hd]; exact mul_self_pos.mpr hx), ?_, ?_⟩
  · intro a b hab
    refine ⟨v (a,b), ?_⟩
    rw [shear_coord hx j z hz t hy]
    exact ht (a,b) hab
  · obtain ⟨w, hw⟩ := hkj
    refine ⟨w, ?_⟩
    have hw0 : (bas hx).coord i (w : E n) = 0 := not_not.mp (fun h => hki ⟨w,h⟩)
    rw [shear_coord hx j z hz t hy, hw0, hzi, mul_one, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero ht0.ne' hw)

lemma trans_full {x : Tuple V} (hx : D V x ≠ 0)
    (hr : ∀ s : Finset (Fin n), s.Nonempty → s.card < n → s.card < Module.finrank ℝ ↥(s.sup V))
    (htr : ∀ a b c, Edge hx a b → Edge hx b c → Edge hx a c) (k i : Fin n) : Edge hx k i := by
  classical
  by_contra hi
  let s := Finset.univ.filter (Edge hx k)
  have hs : s.Nonempty := ⟨k, by simp [s, edge_self]⟩
  have hin : i ∉ s := by simpa [s] using hi
  have hsn : s.card < n := by
    have hss : s ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, by
      intro h; exact hin (h ▸ Finset.mem_univ _)⟩
    simpa using Finset.card_lt_card hss
  let W := Submodule.span ℝ (↑(s.image (bas hx)) : Set (E n))
  have hle : s.sup V ≤ W := by
    apply Finset.sup_le
    intro a ha w hw
    rw [← (bas hx).sum_repr w]
    apply Submodule.sum_mem
    intro b _
    by_cases hb : b ∈ s
    · apply Submodule.smul_mem
      exact Submodule.subset_span (Finset.mem_image_of_mem _ hb)
    · have hz : (bas hx).coord b w = 0 := by
        by_contra h
        apply hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr k a b
          (Finset.mem_filter.mp ha).2 ⟨⟨w, hw⟩, h⟩⟩
      rw [← Module.Basis.coord_apply, hz, zero_smul]
      exact W.zero_mem
  exact (not_le.mpr (hr s hs hsn)) ((Submodule.finrank_mono hle).trans
    ((finrank_span_finset_le_card _).trans Finset.card_image_le))

noncomputable def edges {x : Tuple V} (hx : D V x ≠ 0) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun p => Edge hx p.1 p.2)

@[simp] lemma mem_edges {x : Tuple V} (hx : D V x ≠ 0) (p : Fin n × Fin n) :
    p ∈ edges hx ↔ Edge hx p.1 p.2 := by
  classical
  simp [edges]

lemma saturated {u : Tuple V} (hu : D V u ≠ 0)
    (hr : ∀ s : Finset (Fin n), s.Nonempty → s.card < n → s.card < Module.finrank ℝ ↥(s.sup V)) :
    ∃ (x : Tuple V) (hx : D V x ≠ 0), D V x = D V u ∧ JoinedIn (Good V) u x ∧ ∀ i j, Edge hx i j := by
  classical
  let S : Set (Finset (Fin n × Fin n)) := {s | ∃ (x : Tuple V) (hx : D V x ≠ 0),
    D V x = D V u ∧ JoinedIn (Good V) u x ∧ s = edges hx}
  have hS : S.Nonempty := ⟨edges hu, u, hu, rfl, JoinedIn.refl hu, rfl⟩
  obtain ⟨s, ⟨x, hx, hd, hJ, rfl⟩, hmax⟩ := Set.exists_max_image S Finset.card (Set.toFinite _) hS
  refine ⟨x, hx, hd, hJ, trans_full hx hr ?_⟩
  intro k j i hkj hji
  by_contra hki
  obtain ⟨y, hy, he, hJy, hsub, hnew⟩ := improve hx hkj hji hki
  have hss : edges hx ⊂ edges hy := Finset.ssubset_iff_subset_ne.mpr ⟨by
    intro p hp
    exact (mem_edges hy p).mpr (hsub _ _ ((mem_edges hx p).mp hp)), by
    intro heq
    have H : (k,i) ∈ edges hy := (mem_edges hy (k,i)).mpr hnew
    rw [← heq] at H
    exact hki ((mem_edges hx (k,i)).mp H)⟩
  exact (not_lt.mpr (hmax _ ⟨y, hy, he.trans hd, hJ.trans hJy, rfl⟩)) (Finset.card_lt_card hss)

abbrev scale (c : Fin n → ℝ) (x : Tuple V) : Tuple V := fun i => c i • x i

def tag (s : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ s then -1 else 1

lemma det_two_ne {x y : Tuple V} (hx : D V x ≠ 0) {i j : Fin n} (hij : i ≠ j)
    (a b : ℝ) (hab : a^2 + b^2 ≠ 0)
    (hii : (bas hx).coord i (y i : E n) = a) (hij' : (bas hx).coord i (y j : E n) = -b)
    (hji : (bas hx).coord j (y i : E n) = b) (hjj : (bas hx).coord j (y j : E n) = a)
    (hout : ∀ k, k ≠ i → k ≠ j → y k = x k) : D V y ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  change IsUnit (F (raw y))
  apply (Pi.basisFun ℝ (Fin n)).is_basis_iff_det.mp
  suffices h : LinearIndependent ℝ (raw y) from
    ⟨h, h.span_eq_top_of_card_eq_finrank' (by simp [Module.finrank_fin_fun])⟩
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  have hsum (k : Fin n) : (∑ l, g l * (bas hx).coord k (y l : E n)) = 0 := by
    simpa only [raw, map_sum, map_smul, smul_eq_mul, map_zero] using congrArg ((bas hx).coord k) hg
  have aux (k : Fin n) (hk : k = i ∨ k = j) :
      g i * (bas hx).coord k (y i : E n) + g j * (bas hx).coord k (y j : E n) = 0 := by
    have hs : (∑ l ∈ ({i,j} : Finset (Fin n)), g l * (bas hx).coord k (y l : E n)) =
        ∑ l : Fin n, g l * (bas hx).coord k (y l : E n) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro l _ hl
      have hi : l ≠ i := by aesop
      have hj : l ≠ j := by aesop
      have hkl : k ≠ l := hk.elim (fun e => e ▸ hi.symm) (fun e => e ▸ hj.symm)
      rw [hout l hi hj, coord_self, if_neg hkl, mul_zero]
    rw [hsum k] at hs
    simpa [Finset.sum_insert, hij] using hs
  have e1 := aux i (Or.inl rfl)
  have e2 := aux j (Or.inr rfl)
  rw [hii, hij'] at e1
  rw [hji, hjj] at e2
  have hgi : g i = 0 := (mul_eq_zero.mp (show (a^2+b^2) * g i = 0 by linear_combination a * e1 + b * e2)).resolve_left hab
  have hgj : g j = 0 := (mul_eq_zero.mp (show (a^2+b^2) * g j = 0 by linear_combination a * e2 - b * e1)).resolve_left hab
  intro k
  calc
    g k = ∑ l : Fin n, g l * (bas hx).coord k (x l : E n) := by
      symm
      rw [Finset.sum_eq_single k]
      · rw [coord_self, if_pos rfl, mul_one]
      · intro l _ hl; rw [coord_self, if_neg hl.symm, mul_zero]
      · simp
    _ = ∑ l : Fin n, g l * (bas hx).coord k (y l : E n) := by
      apply Finset.sum_congr rfl
      intro l _
      by_cases hi : l = i
      · subst l; simp only [hgi, zero_mul]
      by_cases hj : l = j
      · subst l; simp only [hgj, zero_mul]
      rw [hout l hi hj]
    _ = 0 := hsum k

lemma pair_path {x : Tuple V} (hx : D V x ≠ 0) {i j : Fin n} (hij : i ≠ j)
    (z : V i) (w : V j)
    (hzi : (bas hx).coord i (z : E n) = 0) (hzj : (bas hx).coord j (z : E n) = 1)
    (hwj : (bas hx).coord j (w : E n) = 0) (hwi : (bas hx).coord i (w : E n) = 1) :
    JoinedIn (Good V) x (scale (tag {i,j}) x) := by
  let a (t : ℝ) := 1 - 2*t
  let b (t : ℝ) := t*(1-t)
  let f (t : ℝ) : V i := a t • x i + b t • z
  let g (t : ℝ) : V j := a t • x j - b t • w
  have hf : Continuous f := by dsimp [f,a,b]; fun_prop
  have hg : Continuous g := by dsimp [g,a,b]; fun_prop
  refine JoinedIn.ofLine ((continuous_update' (x := fun _ => x) continuous_const hf |> fun H => continuous_update' H hg).continuousOn)
    (by norm_num [f,g,a,b]) ?_ ?_
  · ext k : 1
    by_cases hj : k = j
    · subst k; norm_num [f,g,a,b,scale,tag]
    by_cases hi : k = i
    · subst k; norm_num [f,g,a,b,scale,tag,update_of_ne hij]
    · norm_num [scale,tag,hi,hj,update_of_ne hi,update_of_ne hj]
  · rintro _ ⟨t, ht, rfl⟩
    have hh : a t ^ 2 + b t ^ 2 ≠ 0 := by
      by_cases h : a t = 0
      · have he : t = 1/2 := by dsimp [a] at h; linarith
        norm_num [he,a,b]
      · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)).ne'
    apply det_two_ne hx hij (a t) (b t) hh
    · simp only [update_of_ne hij, update_self, f, Submodule.coe_add, Submodule.coe_smul,
        map_add, map_smul, coord_self, eq_self, if_true, hzi, smul_eq_mul, mul_one, mul_zero, add_zero]
    · simp only [update_self, g, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul,
        coord_self, if_neg hij, hwi, smul_eq_mul, mul_zero, mul_one, zero_sub]
    · simp only [update_of_ne hij, update_self, f, Submodule.coe_add, Submodule.coe_smul,
        map_add, map_smul, coord_self, if_neg hij.symm, hzj, smul_eq_mul, mul_zero, mul_one, zero_add]
    · simp only [update_self, g, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul,
        coord_self, eq_self, if_true, hwj, smul_eq_mul, mul_one, mul_zero, sub_zero]
    · intro k hi hj; simp only [update_of_ne hi, update_of_ne hj]

lemma det_scale (c : Fin n → ℝ) (x : Tuple V) : D V (scale c x) = (∏ i, c i) * D V x := by
  simpa only [smul_eq_mul] using (D V).map_smul_univ c x

lemma join_scale {x y : Tuple V} (h : JoinedIn (Good V) x y) (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0) :
    JoinedIn (Good V) (scale c x) (scale c y) := by
  have hcont : Continuous (scale (V := V) c) := by
    apply continuous_pi
    intro i
    change Continuous (fun x : Tuple V => c i • x i)
    fun_prop
  refine ⟨h.somePath.map hcont, fun t => ?_⟩
  change D V (scale c (h.somePath t)) ≠ 0
  rw [det_scale]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hc i) (h.somePath_mem t)

lemma tag_ne (s : Finset (Fin n)) (i : Fin n) : tag s i ≠ 0 := by unfold tag; split <;> norm_num

lemma tag_prod (s : Finset (Fin n)) : (∏ i, tag s i) = (-1 : ℝ)^s.card := by
  calc
    (∏ i, tag s i) = ∏ i ∈ s, tag s i := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ hi
      simp [tag, hi]
    _ = (-1 : ℝ)^s.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      simp [tag, hi]

lemma join_even {x : Tuple V} (hx : D V x ≠ 0)
    (hp : ∀ i j : Fin n, i ≠ j → JoinedIn (Good V) x (scale (tag {i,j}) x))
    (s : Finset (Fin n)) (hs : Even s.card) : JoinedIn (Good V) x (scale (tag s) x) := by
  classical
  revert hs
  refine Finset.strongInductionOn s ?_
  intro s ih hs
  by_cases hempty : s = ∅
  · subst s
    have H : scale (tag (∅ : Finset (Fin n))) x = x := by funext k; simp [scale, tag]
    rw [H]
    exact JoinedIn.refl hx
  have hcard : 1 < s.card := by
    rcases hs with ⟨k, hk⟩
    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard
  let p : Finset (Fin n) := {i,j}
  have hps : p ⊆ s := by intro a ha; simp [p] at ha; rcases ha with rfl | rfl <;> assumption
  have hpc : p.card = 2 := by simp [p, hij]
  have he : Even (s \ p).card := by
    rw [Finset.card_sdiff_of_subset hps, hpc]
    rcases hs with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  have hlt : s \ p ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, by
    intro hh
    have hnot : i ∉ s \ p := by simp [p]
    rw [hh] at hnot
    exact hnot hi⟩
  have hjpath := join_scale (ih (s \ p) hlt he) (tag p) (tag_ne p)
  have hscale : scale (tag p) (scale (tag (s \ p)) x) = scale (tag s) x := by
    funext k
    by_cases hk : k ∈ p
    · have hks := hps hk
      simp [scale, tag, hk, hks]
    · simp [scale, tag, hk]
  exact (hp i j hij).trans (hscale ▸ hjpath)

lemma nonzero_pair {M : Type} [AddCommGroup M] [Module ℝ M]
    (f g : M →ₗ[ℝ] ℝ) {x y : M} (hx : f x ≠ 0) (hy : g y ≠ 0) :
    ∃ z, f z ≠ 0 ∧ g z ≠ 0 := by
  by_cases h : g x = 0
  · by_cases h' : f y = 0
    · exact ⟨x+y, by simpa [h'] using hx, by simpa [h] using hy⟩
    · exact ⟨y,h',hy⟩
  · exact ⟨x,hx,h⟩

lemma signed_update {x : Tuple V} (i : Fin n) (v : V i)
    (hx : D V x ≠ 0) (hv : D V (update x i v) ≠ 0) :
    ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ 0 < D V x * D V (update x i (a • v)) := by
  rcases (mul_ne_zero hx hv).lt_or_gt with h | h
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [(D V).map_update_smul, smul_eq_mul, neg_one_mul, mul_neg]
    exact neg_pos.mpr h
  · exact ⟨1, Or.inl rfl, by simpa using h⟩

lemma pos_chain {a b c : ℝ} (h : 0 < a*b) (hh : 0 < b*c) : 0 < a*c := by
  rcases mul_pos_iff.mp h with h | h <;> rcases mul_pos_iff.mp hh with hh | hh
  · exact mul_pos h.1 hh.2
  · linarith [h.2, hh.1]
  · linarith [h.2, hh.1]
  · exact mul_pos_of_neg_of_neg h.1 hh.2

lemma align {x w : Tuple V} (hx : D V x ≠ 0) (hw : D V w ≠ 0)
    (s : Finset (Fin n)) :
    ∃ y z : Tuple V, JoinedIn (Good V) x y ∧ JoinedIn (Good V) w z ∧
      0 < D V x * D V y ∧ 0 < D V w * D V z ∧
      ∀ i ∈ s, ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ z i = a • y i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x,w,JoinedIn.refl hx,JoinedIn.refl hw,mul_self_pos.mpr hx,mul_self_pos.mpr hw,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,z,hxy,hwz,hxy',hwz',hs⟩ := ih
    have hy : D V y ≠ 0 := hxy.target_mem
    have hz : D V z ≠ 0 := hwz.target_mem
    obtain ⟨v,hvy,hvz⟩ := nonzero_pair ((D V).toLinearMap y i) ((D V).toLinearMap z i)
      (x := y i) (y := z i) (by simpa using hy) (by simpa using hz)
    obtain ⟨a,ha,hay⟩ := signed_update i v hy hvy
    obtain ⟨b,hb,hbz⟩ := signed_update i v hz hvz
    refine ⟨_, _, hxy.trans (join_update i _ hay), hwz.trans (join_update i _ hbz),
      pos_chain hxy' hay, pos_chain hwz' hbz, ?_⟩
    intro j hj
    by_cases he : j = i
    · subst j
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact ⟨1, Or.inl rfl, by simp⟩
      · exact ⟨-1, Or.inr rfl, by simp⟩
      · exact ⟨-1, Or.inr rfl, by norm_num [smul_smul]⟩
      · exact ⟨1, Or.inl rfl, by simp⟩
    · simpa only [update_of_ne he] using hs j ((Finset.mem_insert.mp hj).resolve_left he)

lemma finish {x w : Tuple V} (hx : D V x ≠ 0) (hw : D V w ≠ 0)
    (hor : 0 < D V x * D V w)
    (hp : ∀ i j : Fin n, i ≠ j → JoinedIn (Good V) x (scale (tag {i,j}) x)) : JoinedIn (Good V) x w := by
  classical
  obtain ⟨y,z,hxy,hwz,hyp,hzp,hh⟩ := align hx hw Finset.univ
  choose c hc hc' using fun i => hh i (Finset.mem_univ i)
  let s := Finset.univ.filter (fun i => c i = -1)
  have hz : z = scale (tag s) y := by
    funext i
    rw [hc' i]
    rcases hc i with hci | hci <;> norm_num [scale, tag, s, hci]
  have hmul : 0 < D V y * D V z := pos_chain (pos_chain (by rwa [mul_comm]) hor) hzp
  have heven : Even s.card := by
    rw [hz, det_scale, tag_prod] at hmul
    by_contra h
    have ho : Odd s.card := Nat.not_even_iff_odd.mp h
    rw [ho.neg_one_pow] at hmul
    nlinarith [sq_nonneg (D V y)]
  exact (join_even hx hp s heven).trans ((hz ▸ join_scale hxy (tag s) (tag_ne s)).trans hwz.symm)

end
end OMABasisPath

open OMABasisPath

theorem OMA.solution : type_of% @OMA.S_mo_315336.main := by
  intro n m hm hmn V hV hs u w hu hw hor
  simp only [← D_eq] at hu hw hor ⊢
  obtain ⟨x, hx, he, hj, hfull⟩ := saturated hu (rank_strict hm hmn hV hs)
  refine hj.trans (finish hx hw ?_ ?_)
  · rw [he]
    by_cases h : 0 < D V u
    · exact mul_pos h (hor.mp h)
    · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt h) hu)
        (lt_of_le_of_ne (le_of_not_gt (mt hor.mpr h)) hw)
  · intro i j hij
    obtain ⟨z, hzi, hzj⟩ := normalized_edge hx hij (hfull i j)
    obtain ⟨v, hvj, hvi⟩ := normalized_edge hx hij.symm (hfull j i)
    exact pair_path hx hij z v hzi hzj hvj hvi
