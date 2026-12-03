import OMAStatements.S_mo_234778

open Set Finset Filter
open scoped BigOperators ContDiff Manifold Topology
open OMA.S_mo_234778
namespace Blur
universe u v
abbrev P := ℝ × ℝ
abbrev Q := EuclideanSpace ℝ (Fin 2)
abbrev Cell := ℤ × ℤ × Bool
abbrev D := Set.Icc (0 : ℝ) 1

def vertex (i j : ℤ) : P := (i, j)
def vs (c : Cell) : Fin 3 → P :=
  ![vertex c.1 c.2.1,
    if c.2.2 then vertex (c.1+1) c.2.1 else vertex c.1 (c.2.1+1),
    vertex (c.1+1) (c.2.1+1)]
noncomputable def tri (c : Cell) : Finset P := Finset.univ.image (vs c)
lemma tri_range (c : Cell) : (tri c : Set P) = Set.range (vs c) := by simp [tri]
lemma vsIndep (c : Cell) : AffineIndependent ℝ (vs c) := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro a b ha hb he
  rw [affineCombination_eq_linear_combination _ _ _ ha,
    affineCombination_eq_linear_combination _ _ _ hb] at he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp only [Fin.sum_univ_three, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at ha hb h1 h2
  rcases c with ⟨i,j,⟨⟩⟩ <;> simp [vs, vertex, Int.cast_add] at h1 h2 <;>
    have hh := congrArg (fun z : ℝ => z * (i : ℝ)) (ha.trans hb.symm) <;>
    have hk := congrArg (fun z : ℝ => z * (j : ℝ)) (ha.trans hb.symm) <;>
    funext k <;> fin_cases k <;> simp <;> linarith
noncomputable def coord (k : Fin 3) : P →L[ℝ] ℝ :=
  ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ,
    ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ] k
def lo (c : Cell) : Fin 3 → ℤ :=
  ![c.1, c.2.1, if c.2.2 then c.1-c.2.1 else c.1-c.2.1-1]
lemma inTri_iff (c : Cell) (i j : ℤ) : vertex i j ∈ tri c ↔
    ∀ k, (lo c k : ℝ) ≤ coord k (vertex i j) ∧ coord k (vertex i j) ≤ (lo c k : ℝ) + 1 := by
  rcases c with ⟨a,b,⟨⟩⟩ <;>
    simp [tri, Fin.exists_fin_succ, Fin.forall_fin_succ, vs, vertex, lo, coord, Prod.mk.injEq] <;>
    norm_cast <;> omega
lemma triInt {c : Cell} {p : P} (hp : p ∈ tri c) : ∃ i j, p = vertex i j := by
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hp
  rcases c with ⟨i,j,⟨⟩⟩ <;> fin_cases l <;> exact ⟨_, _, rfl⟩
lemma triBounds {c : Cell} {p : P} (hp : p ∈ tri c) (k : Fin 3) :
    (lo c k : ℝ) ≤ coord k p ∧ coord k p ≤ (lo c k : ℝ) + 1 := by
  obtain ⟨i,j,rfl⟩ := triInt hp
  exact (inTri_iff _ _ _).mp hp k
lemma supportBounds (s : Finset P) (w : P → ℝ) (hn : ∀ q ∈ s, 0 ≤ w q)
    (hs : ∑ q ∈ s, w q = 1) (k : Fin 3) (a b : ℝ)
    (hb : ∀ q ∈ s, a ≤ coord k q ∧ coord k q ≤ b) :
    a ≤ coord k (∑ q ∈ s, w q • q) ∧ coord k (∑ q ∈ s, w q • q) ≤ b := by
  rw [map_sum, ← one_mul a, ← one_mul b, ← hs, Finset.sum_mul, Finset.sum_mul]
  constructor <;> apply Finset.sum_le_sum <;> intro q hq
  · simpa using mul_le_mul_of_nonneg_left (hb q hq).1 (hn q hq)
  · simpa using mul_le_mul_of_nonneg_left (hb q hq).2 (hn q hq)
lemma hullBounds {c : Cell} {p : P} (hp : p ∈ convexHull ℝ (tri c : Set P)) (k : Fin 3) :
    (lo c k : ℝ) ≤ coord k p ∧ coord k p ≤ (lo c k : ℝ) + 1 := by
  obtain ⟨w,hn,hs,rfl⟩ := Finset.mem_convexHull'.1 hp
  exact supportBounds _ _ hn hs k _ _ fun q hq => triBounds hq k
lemma hullCover (p : P) : ∃ c, p ∈ convexHull ℝ (tri c : Set P) := by
  let i := ⌊p.1⌋
  let j := ⌊p.2⌋
  have hi : (i : ℝ) ≤ p.1 := Int.floor_le _
  have hi' : p.1 < (i : ℝ) + 1 := Int.lt_floor_add_one _
  have hj : (j : ℝ) ≤ p.2 := Int.floor_le _
  have hj' : p.2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  let x := p.1 - i
  let y := p.2 - j
  by_cases h : y ≤ x
  · refine ⟨(i,j,true), ?_⟩
    rw [tri_range]
    apply mem_convexHull_of_exists_fintype (w := ![1-x,x-y,y]) (z := vs (i,j,true))
    · intro k; fin_cases k <;> dsimp [x,y] at * <;> linarith
    · simp [Fin.sum_univ_three]
    · exact fun k => mem_range_self k
    · ext <;> simp [Fin.sum_univ_three, x,y,vs,vertex,Int.cast_add] <;> ring
  · refine ⟨(i,j,false), ?_⟩
    rw [tri_range]
    apply mem_convexHull_of_exists_fintype (w := ![1-y,y-x,x]) (z := vs (i,j,false))
    · intro k; fin_cases k <;> dsimp [x,y] at * <;> linarith
    · simp [Fin.sum_univ_three]
    · exact fun k => mem_range_self k
    · ext <;> simp [Fin.sum_univ_three, x,y,vs,vertex,Int.cast_add] <;> ring
lemma tight (s : Finset P) (w : P → ℝ) {l : P →L[ℝ] ℝ} {b : ℝ}
    (hn : ∀ q ∈ s, 0 ≤ w q) (hs : ∑ q ∈ s, w q = 1)
    (hb : ∀ q ∈ s, l q ≤ b) (he : l (∑ q ∈ s, w q • q) = b)
    {q : P} (hq : q ∈ s) (hw : 0 < w q) : l q = b := by
  have hz : ∑ r ∈ s, w r * (b - l r) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
    rw [map_sum] at he
    simpa using sub_eq_zero.mpr he.symm
  have hh := Finset.single_le_sum (f := fun r => w r * (b - l r))
    (fun r hr => mul_nonneg (hn r hr) (sub_nonneg.mpr (hb r hr))) hq
  rw [hz] at hh
  refine (hb q hq).antisymm ?_
  by_contra! h
  exact (not_lt_of_ge hh) (mul_pos hw (sub_pos.mpr h))
lemma supportInter (s : Finset P) (w : P → ℝ) {c d : Cell}
    (hc : s ⊆ tri c) (hn : ∀ q ∈ s, 0 ≤ w q) (hs : ∑ q ∈ s, w q = 1)
    (h : ∑ q ∈ s, w q • q ∈ convexHull ℝ (tri d : Set P)) {q : P}
    (hq : q ∈ s) (hw : 0 < w q) : q ∈ tri d := by
  obtain ⟨i,j,rfl⟩ := triInt (hc hq)
  apply (inTri_iff d i j).2
  intro k
  have hC := supportBounds _ _ hn hs k (lo c k) ((lo c k : ℝ) + 1) (fun r hr => triBounds (hc hr) k)
  have hD := hullBounds h k
  have hqC := triBounds (hc hq) k
  rcases lt_trichotomy (lo c k) (lo d k) with hl | he | hg
  · have hle : (lo c k : ℝ) + 1 ≤ (lo d k : ℝ) := by exact_mod_cast (show lo c k + 1 ≤ lo d k by omega)
    have hq' := tight s w hn hs (fun r hr => (triBounds (hc hr) k).2) (le_antisymm hC.2 (hle.trans hD.1)) hq hw
    constructor <;> linarith [hC.2,hD.1]
  · simpa [he] using hqC
  · have hle : (lo d k : ℝ) + 1 ≤ (lo c k : ℝ) := by exact_mod_cast (show lo d k + 1 ≤ lo c k by omega)
    have hE := le_antisymm (hD.2.trans hle) hC.1
    have hq' := tight s w (l := -coord k) (b := -(lo c k : ℝ)) hn hs
      (fun r hr => by simpa using (triBounds (hc hr) k).1) (congrArg Neg.neg hE) hq hw
    simp only [neg_apply, neg_inj] at hq'
    constructor <;> linarith [hD.2,hC.1]
lemma restrictWeights (s t : Finset P) (w : P → ℝ) (hn : ∀ q ∈ s, 0 ≤ w q)
    (hs : ∑ q ∈ s, w q = 1) (h : ∀ q ∈ s, 0 < w q → q ∈ t) :
    ∑ q ∈ s, w q • q ∈ convexHull ℝ (s ∩ t : Set P) := by
  classical
  have hz : ∀ q ∈ s, q ∉ s ∩ t → w q = 0 := by
    intro q hq hh
    by_contra hz
    exact hh (Finset.mem_inter.mpr ⟨hq, h q hq (lt_of_le_of_ne (hn q hq) (Ne.symm hz))⟩)
  rw [← Finset.coe_inter]
  apply Finset.mem_convexHull'.2
  refine ⟨w, fun q hq => hn q (Finset.mem_inter.mp hq).1, ?_, ?_⟩
  · rw [← hs]; exact Finset.sum_subset Finset.inter_subset_left hz
  · exact Finset.sum_subset Finset.inter_subset_left (fun q hq hh => by rw [hz q hq hh, zero_smul])
lemma triIndep (c : Cell) : AffineIndependent ℝ (fun p : (tri c : Set P) => (p : P)) := by
  rw [tri_range]; exact (vsIndep c).range
noncomputable def grid : Geometry.SimplicialComplex ℝ P := by
  classical
  apply Geometry.SimplicialComplex.ofErase (𝕜 := ℝ) (E := P) {s | ∃ c, s ⊆ tri c}
  · rintro s ⟨c,hc⟩
    let e : s → (tri c : Set P) := fun x => ⟨x.val, hc x.property⟩
    have he : Function.Injective e := by
      intro a b h
      apply Subtype.ext
      exact congrArg (fun z : (tri c : Set P) => (z : P)) h
    exact (triIndep c).comp_embedding ⟨e,he⟩
  · rintro t s h ⟨c,hc⟩
    exact ⟨c,h.trans hc⟩
  · rintro s ⟨c,hc⟩ t ⟨d,hd⟩ p ⟨hp,hp'⟩
    obtain ⟨w,hn,hs,rfl⟩ := Finset.mem_convexHull'.1 hp
    have hp'' := restrictWeights s (tri d) w hn hs
      (fun q hq hw => supportInter s w hc hn hs (convexHull_mono (mod_cast hd) hp') hq hw)
    have he : ((s ∩ tri d : Finset P) : Set P) ∩ (t : Set P) = (s : Set P) ∩ (t : Set P) := by
      ext x
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hd h.2⟩,h.2⟩⟩
    rw [← he, (triIndep d).convexHull_inter Finset.inter_subset_right hd]
    exact ⟨by simpa only [Finset.coe_inter] using hp'', hp'⟩
lemma gridFaces (s : Finset P) : s ∈ grid.faces ↔ (∃ c, s ⊆ tri c) ∧ s.Nonempty := by
  change (∃ c, s ⊆ tri c) ∧ s ∉ ({∅} : Set (Finset P)) ↔ _
  simp [Finset.nonempty_iff_ne_empty]

lemma locallyGrid : LocallyFinite (fun c => convexHull ℝ (tri c : Set P)) := by
  intro p
  let U := Set.Ioo (p.1-1) (p.1+1) ×ˢ Set.Ioo (p.2-1) (p.2+1)
  have hu : U ∈ 𝓝 p := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds (show p ∈ U from ⟨⟨by linarith,by linarith⟩,⟨by linarith, by linarith⟩⟩)
  refine ⟨U,hu,?_⟩
  apply ((Set.finite_Icc (a := ⌊p.1⌋-2) (b := ⌊p.1⌋+1)).prod ((Set.finite_Icc (a := ⌊p.2⌋-2) (b := ⌊p.2⌋+1)).prod (finite_univ : (univ : Set Bool).Finite))).subset
  rintro c ⟨q,hq,hq'⟩
  obtain ⟨ha,hb⟩ : (c.1 : ℝ) ≤ q.1 ∧ q.1 ≤ (c.1 : ℝ)+1 := hullBounds hq 0
  obtain ⟨hc,hd⟩ : (c.2.1 : ℝ) ≤ q.2 ∧ q.2 ≤ (c.2.1 : ℝ)+1 := hullBounds hq 1
  obtain ⟨⟨ha',hb'⟩,⟨hc',hd'⟩⟩ := hq'
  have hf1 := Int.floor_le p.1
  have hf2 := Int.lt_floor_add_one p.1
  have hf3 := Int.floor_le p.2
  have hf4 := Int.lt_floor_add_one p.2
  refine ⟨⟨?_,?_⟩,⟨⟨?_,?_⟩,mem_univ _⟩⟩
  · exact_mod_cast (show (⌊p.1⌋ : ℝ) - 2 ≤ (c.1 : ℝ) by linarith)
  · have hh : c.1 < ⌊p.1⌋+2 := by exact_mod_cast (show (c.1 : ℝ) < (⌊p.1⌋ : ℝ)+2 by linarith)
    omega
  · exact_mod_cast (show (⌊p.2⌋ : ℝ) - 2 ≤ (c.2.1 : ℝ) by linarith)
  · have hh : c.2.1 < ⌊p.2⌋+2 := by exact_mod_cast (show (c.2.1 : ℝ) < (⌊p.2⌋ : ℝ)+2 by linarith)
    omega
lemma include_cont {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Geometry.SimplicialComplex ℝ W} (s : K.faces) :
    @Continuous _ _ _ (realizationTopology K) (faceInclusion s) := by
  unfold realizationTopology
  exact continuous_iSup_rng (i := s) continuous_coinduced_rng
noncomputable def realHome {W V ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace V] [T2Space V] {K : Geometry.SimplicialComplex ℝ W}
    (l : W ≃ₜ V) (s : ι → K.faces)
    (hcover : ∀ x : W, ∃ i, x ∈ convexHull ℝ ((s i).val : Set W))
    (hloc : LocallyFinite (fun i => l '' convexHull ℝ ((s i).val : Set W))) : RealizationHomeomorph K V := by
  letI : TopologicalSpace (realization K) := realizationTopology K
  let f : realization K → V := fun p => l p.val
  have fs : Function.Surjective f := by
    intro y
    obtain ⟨i,hi⟩ := hcover (l.symm y)
    exact ⟨⟨_, (s i).val, (s i).property, hi⟩, l.apply_symm_apply y⟩
  have fi : Function.Injective f := fun a b h => Subtype.ext (l.injective h)
  let E := Equiv.ofBijective f ⟨fi, fs⟩
  refine @Homeomorph.mk _ _ (realizationTopology K) _ E ?_ ?_
  · change @Continuous _ _ (realizationTopology K) _ f
    unfold realizationTopology
    apply continuous_iSup_dom.mpr
    intro j
    rw [continuous_coinduced_dom]
    exact l.continuous.comp continuous_subtype_val
  · apply continuous_iff_isClosed.mpr
    intro T hT
    let S := fun i => (fun p : convexHull ℝ ((s i).val : Set W) => l p.val) '' (faceInclusion (s i) ⁻¹' T)
    have he : E.symm ⁻¹' T = ⋃ i, S i := by
      ext y
      constructor
      · intro hy
        obtain ⟨i,hi⟩ := hcover (l.symm y)
        have hz : faceInclusion (s i) ⟨l.symm y,hi⟩ = E.symm y := by
          apply E.injective
          exact (l.apply_symm_apply y).trans (E.apply_symm_apply y).symm
        exact mem_iUnion.mpr ⟨i, ⟨⟨l.symm y,hi⟩, (show faceInclusion (s i) ⟨l.symm y,hi⟩ ∈ T by rw [hz]; exact hy), l.apply_symm_apply y⟩⟩
      · intro hy
        obtain ⟨i,⟨q,hq,rfl⟩⟩ := mem_iUnion.mp hy
        change E.symm (E (faceInclusion (s i) q)) ∈ T
        rwa [Equiv.symm_apply_apply]
    change IsClosed (E.symm ⁻¹' T)
    rw [he]
    have hsub : ∀ i, S i ⊆ l '' convexHull ℝ ((s i).val : Set W) := by
      rintro i _ ⟨q,hq,rfl⟩
      exact ⟨q.val,q.property,rfl⟩
    apply (hloc.subset hsub).isClosed_iUnion
    intro i
    have hi := hT.preimage (include_cont (s i))
    have : CompactSpace (convexHull ℝ ((s i).val : Set W)) :=
      isCompact_iff_compactSpace.mp ((s i).val.finite_toSet.isCompact_convexHull ℝ)
    exact (hi.isCompact.image (l.continuous.comp continuous_subtype_val)).isClosed

section
variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℝ V] [NormedSpace ℝ W]
variable (l : W ≃L[ℝ] V)
noncomputable def pull (s : Finset W) : Finset V := s.map l.toEquiv.toEmbedding
lemma pullHull (s : Finset W) : (convexHull ℝ (pull l s : Set V)) = l '' convexHull ℝ (s : Set W) := by
  simp only [pull, Finset.coe_map]
  exact (l.toLinearEquiv.toAffineEquiv.toAffineMap.image_convexHull _).symm
lemma pull_memHull {s : Finset W} {p : W} : l p ∈ convexHull ℝ (pull l s : Set V) ↔ p ∈ convexHull ℝ (s : Set W) := by
  rw [pullHull]; exact l.injective.mem_set_image
noncomputable def pullComplex (K : Geometry.SimplicialComplex ℝ V) : Geometry.SimplicialComplex ℝ W := by
  classical
  apply Geometry.SimplicialComplex.ofErase (𝕜 := ℝ) (E := W) {s | pull l s ∈ K.faces ∨ s = ∅}
  · intro s hs
    rcases hs with hs | rfl
    · have h := K.indep hs
      let f : s → (pull l s) := fun x => ⟨l x.val, Finset.mem_map.mpr ⟨_, x.property, rfl⟩⟩
      have hf : Function.Injective f := fun a b hab => Subtype.ext (l.injective (congrArg Subtype.val hab))
      have h' : AffineIndependent ℝ (fun x : s => l x.val) := h.comp_embedding ⟨f,hf⟩
      exact (l.toLinearEquiv.toAffineEquiv.affineIndependent_iff).mp h'
    · exact affineIndependent_of_subsingleton _ _
  · rintro t s h (ht | ht)
    · by_cases hs : s = ∅
      · exact Or.inr hs
      · exact Or.inl (K.down_closed ht (Finset.map_subset_map.mpr h)
          ((Finset.nonempty_iff_ne_empty.mpr hs).map))
    · right; simpa [ht] using h
  · rintro s (hs | rfl) t (ht | rfl) p ⟨hp,hp'⟩
    · have hh := K.inter_subset_convexHull hs ht ⟨(pull_memHull l).mpr hp, (pull_memHull l).mpr hp'⟩
      rw [← Finset.coe_inter] at hh
      change l p ∈ convexHull ℝ (↑(s.map l.toEquiv.toEmbedding ∩ t.map l.toEquiv.toEmbedding) : Set V) at hh
      rw [← Finset.map_inter] at hh
      simpa only [Finset.coe_inter] using (pull_memHull l).mp hh
    · simp at hp'
    · simp at hp
    · simp at hp
lemma pullFaces (K : Geometry.SimplicialComplex ℝ V) (s : Finset W) :
    s ∈ (pullComplex l K).faces ↔ pull l s ∈ K.faces := by
  change (pull l s ∈ K.faces ∨ s = ∅) ∧ s ∉ ({∅} : Set (Finset W)) ↔ _
  simp only [Set.mem_singleton_iff]
  constructor
  · tauto
  · intro hs
    refine ⟨Or.inl hs, ?_⟩
    rintro rfl
    exact K.nonempty_of_mem_faces hs |>.ne_empty (by simp [pull])
end
noncomputable def liftL : ULift.{v} P ≃L[ℝ] P := (LinearIsometryEquiv.ulift ℝ P).toContinuousLinearEquiv
noncomputable def liftF (s : Finset P) : Finset (ULift.{v} P) := s.map liftL.symm.toEquiv.toEmbedding
@[simp] lemma pull_liftF (s : Finset P) : pull liftL.{v} (liftF s) = s := by
  ext p; simp [pull,liftF]
noncomputable def model : Geometry.SimplicialComplex ℝ (ULift.{v} P) := pullComplex liftL grid
noncomputable def liftFace (s : Finset P) (hs : s ∈ grid.faces) : model.{v}.faces :=
  ⟨liftF s, (pullFaces liftL grid _).2 (by simpa using hs)⟩
noncomputable def cellFace (c : Cell) : model.{v}.faces :=
  liftFace (tri c) ((gridFaces _).2 ⟨⟨c,subset_rfl⟩,⟨vs c 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩⟩)
lemma liftedHull (c : Cell) : liftL.{v} '' convexHull ℝ ((cellFace c).val : Set (ULift.{v} P)) = convexHull ℝ (tri c : Set P) := by
  rw [← pullHull]; simp [cellFace,liftFace]
noncomputable def gridHome : RealizationHomeomorph model.{v} P :=
  realHome liftL.toHomeomorph cellFace (by
    intro p
    obtain ⟨c,hc⟩ := hullCover (liftL p)
    refine ⟨c,(pull_memHull liftL).mp ?_⟩
    simpa [cellFace,liftFace] using hc) (by
    simpa only [ContinuousLinearEquiv.coe_toHomeomorph, liftedHull] using (locallyGrid : _))

lemma sumInd {ι R : Type*} [Fintype ι] [AddCommMonoid R] (s : Finset ι) (g : ι → R) :
    ∑ i, (s : Set ι).indicator g i = ∑ i ∈ s, g i := by
  rw [← Finset.sum_subset (f := (s : Set ι).indicator g) (Finset.subset_univ s)
    (fun i hi hn => Set.indicator_of_notMem hn _)]
  exact Finset.sum_congr rfl (fun i hi => Set.indicator_of_mem hi g)
section
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
noncomputable def weight (d : ℕ) : (Fin d → ℝ) →ᵃ[ℝ] (Fin (d+1) → ℝ) where
  toFun z := Fin.cons (1-∑ i, z i) z
  linear :=
    { toFun := fun z => Fin.cons (-(∑ i, z i)) z
      map_add' := by intro x y; ext i; cases i using Fin.cases <;> simp [Finset.sum_add_distrib, add_comm]
      map_smul' := by intro r x; ext i; cases i using Fin.cases <;> simp [Finset.mul_sum, mul_neg] }
  map_vadd' := by intro v p; ext i; cases i using Fin.cases <;> simp [Finset.sum_add_distrib] <;> ring
lemma weight_sum (d : ℕ) (z : Fin d → ℝ) : ∑ i, weight d z i = 1 := by
  change ∑ i, Fin.cons (1-∑ i, z i) z i = 1
  simp [Fin.sum_univ_succ]
noncomputable def param {d : ℕ} (v : Fin (d+1) → W) : (Fin d → ℝ) →ᵃ[ℝ] W :=
  (Finset.univ.affineCombination ℝ v).comp (weight d)
lemma param_inj {d : ℕ} {v : Fin (d+1) → W} (hv : AffineIndependent ℝ v) :
    Function.Injective (param v) := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq] at hv
  intro x y h
  have hh := hv _ _ (weight_sum d x) (weight_sum d y) h
  funext i
  exact congrFun hh i.succ
lemma param_image {d : ℕ} (v : Fin (d+1) → W) :
    param v '' simplexDomain d = convexHull ℝ (Set.range v) := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact affineCombination_mem_convexHull (fun i _ => hx.1 i) (weight_sum d x)
  · intro hp
    rw [convexHull_range_eq_exists_affineCombination] at hp
    obtain ⟨s,w,hw,hs,he⟩ := hp
    classical
    let z := (s : Set (Fin (d+1))).indicator w
    have hz : ∑ i, z i = 1 := (sumInd s w).trans hs
    let x : Fin d → ℝ := fun i => z i.succ
    have hh : weight d x = z := by
      funext i; cases i using Fin.cases with
      | zero =>
        change 1 - ∑ i : Fin d, z i.succ = z 0
        rw [Fin.sum_univ_succ] at hz
        linarith
      | succ i => rfl
    refine ⟨x, ?_, ?_⟩
    · change weight d x ∈ stdSimplex ℝ _
      rw [hh]
      refine ⟨fun i => ?_,hz⟩
      by_cases hi : i ∈ s <;> simp [z,hi,hw]
    · change Finset.univ.affineCombination ℝ v (weight d x) = p
      rw [hh, affineCombination_eq_linear_combination _ _ _ hz, ← he,
        affineCombination_eq_linear_combination _ _ _ hs]
      refine (Finset.sum_congr rfl ?_).trans (sumInd s (fun i => w i • v i))
      intro i hi
      by_cases h : i ∈ s <;> simp [z,h]
lemma affine_eq {d : ℕ} (a : (Fin d → ℝ) →ᵃ[ℝ] W) (x : Fin d → ℝ) :
    a x = a.linear.toContinuousLinearMap x + a 0 := by
  simpa [vadd_eq_add] using a.map_vadd (0 : Fin d → ℝ) x
lemma affine_cd {d : ℕ} (a : (Fin d → ℝ) →ᵃ[ℝ] W) : ContDiff ℝ ∞ a := by
  rw [show (a : (Fin d → ℝ) → W) = fun x => a.linear.toContinuousLinearMap x + a 0 from funext (affine_eq a)]
  exact a.linear.toContinuousLinearMap.contDiff.add contDiff_const
lemma affine_fd {d : ℕ} (a : (Fin d → ℝ) →ᵃ[ℝ] W) (h : Function.Injective a) (x : Fin d → ℝ) :
    Function.Injective (fderiv ℝ a x) := by
  have hh : HasFDerivAt a a.linear.toContinuousLinearMap x := by
    rw [show (a : (Fin d → ℝ) → W) = fun x => a.linear.toContinuousLinearMap x + a 0 from funext (affine_eq a)]
    exact a.linear.toContinuousLinearMap.hasFDerivAt.add_const _
  rw [hh.fderiv]
  intro y z he
  apply h
  rw [affine_eq a y, affine_eq a z, he]
end

noncomputable def toP : Q ≃L[ℝ] P :=
  (PiLp.continuousLinearEquiv 2 ℝ _).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
noncomputable def xDown : ULift.{u} Q ≃ₜ Q := Homeomorph.ulift
noncomputable instance : ChartedSpace Q (ULift.{u} Q) := xDown.toOpenPartialHomeomorph.singletonChartedSpace rfl
instance : IsManifold (𝓡 2) ∞ (ULift.{u} Q) := xDown.toOpenPartialHomeomorph.isManifold_singleton rfl
lemma xDown_smooth : ContMDiff (𝓡 2) (𝓡 2) ∞ (xDown : ULift.{u} Q → Q) := by
  let x : ULift.{u} Q := ⟨0⟩
  exact contMDiffOn_univ.mp (contMDiffOn_chart (I := 𝓡 2) (n := ∞) (x := x))
lemma xUp_smooth : ContMDiff (𝓡 2) (𝓡 2) ∞ (xDown.symm : Q → ULift.{u} Q) := by
  let x : ULift.{u} Q := ⟨0⟩
  exact contMDiffOn_univ.mp (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := x))
noncomputable def xP : ULift.{u} Q ≃ₜ P := xDown.trans toP.toHomeomorph
lemma xP_smooth : ContMDiff (𝓡 2) (modelWithCornersSelf ℝ P) ∞ (xP : ULift.{u} Q → P) :=
  toP.contDiff.contMDiff.comp xDown_smooth
lemma pX_smooth : ContMDiff (modelWithCornersSelf ℝ P) (𝓡 2) ∞ (xP.symm : P → ULift.{u} Q) :=
  xUp_smooth.comp toP.symm.contDiff.contMDiff
lemma pX_fd (p : P) : Function.Injective (mfderiv (modelWithCornersSelf ℝ P) (𝓡 2) xP.{u}.symm p) := by
  have hc := mfderiv_comp p (xP_smooth.{u}.mdifferentiable (by simp) _) (pX_smooth.{u}.mdifferentiable (by simp) p)
  have hi : (xP : ULift.{u} Q → P) ∘ xP.symm = id := funext xP.{u}.apply_symm_apply
  rw [hi, mfderiv_id] at hc
  intro a b hab
  have ha := congrArg (fun z : P →L[ℝ] P => z a) hc
  have hb := congrArg (fun z : P →L[ℝ] P => z b) hc
  change a = mfderiv (𝓡 2) (modelWithCornersSelf ℝ P) xP.{u} (xP.symm p)
    (mfderiv (modelWithCornersSelf ℝ P) (𝓡 2) xP.{u}.symm p a) at ha
  change b = mfderiv (𝓡 2) (modelWithCornersSelf ℝ P) xP.{u} (xP.symm p)
    (mfderiv (modelWithCornersSelf ℝ P) (𝓡 2) xP.{u}.symm p b) at hb
  rw [ha,hb,hab]
noncomputable def shear : P ≃ₜ P where
  toFun p := (p.1, p.2 + (max 0 p.1)^2)
  invFun p := (p.1, p.2 - (max 0 p.1)^2)
  left_inv p := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv p := Prod.ext rfl (sub_add_cancel _ _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
noncomputable def plus (p : P) : P := (p.1, p.2 + p.1^2)
noncomputable def minus (p : P) : P := (p.1, p.2 - p.1^2)
lemma plus_cd : ContDiff ℝ ∞ plus := by unfold plus; fun_prop
lemma minus_cd : ContDiff ℝ ∞ minus := by unfold minus; fun_prop
lemma plus_fd (p : P) : Function.Injective (fderiv ℝ plus p) := by
  have he : minus ∘ plus = id := by funext x; exact Prod.ext rfl (add_sub_cancel_right _ _)
  have h := fderiv_comp p (minus_cd.differentiable (by simp) _) (plus_cd.differentiable (by simp) p)
  rw [he, fderiv_id] at h
  intro x y hh
  have hx := congrArg (fun l : P →L[ℝ] P => l x) h
  have hy := congrArg (fun l : P →L[ℝ] P => l y) h
  change x = fderiv ℝ minus (plus p) (fderiv ℝ plus p x) at hx
  change y = fderiv ℝ minus (plus p) (fderiv ℝ plus p y) at hy
  rw [hx, hy, hh]
lemma shearLeft (p : P) (h : p.1 ≤ 0) : shear p = p := by
  exact Prod.ext rfl (by change p.2 + (max 0 p.1)^2 = p.2; simp [max_eq_left h])
lemma shearRight (p : P) (h : 0 ≤ p.1) : shear p = plus p := by
  exact Prod.ext rfl (by change p.2 + (max 0 p.1)^2 = p.2 + p.1^2; rw [max_eq_right h])
noncomputable def target : RealizationHomeomorph model.{v} (ULift.{u} Q) := by
  letI : TopologicalSpace (realization model.{v}) := realizationTopology model
  exact gridHome.trans (shear.trans xP.symm)
lemma targetApply (x : realization model.{v}) : xP.{u} (target x) = shear (liftL x.val) := by
  unfold target
  change xP.{u} (xP.symm (shear (liftL x.val))) = _
  exact xP.apply_symm_apply _

lemma smoothModel : IsSmoothTriangulation 2 (target : RealizationHomeomorph model.{v} (ULift.{u} Q)) := by
  classical
  intro s
  let d := s.val.card-1
  have hn := model.nonempty_of_mem_faces s.property
  have hd : s.val.card = d+1 := by have := Finset.card_pos.mpr hn; dsimp [d]; omega
  let en : s.val ≃ Fin (d+1) := s.val.equivFin.trans (finCongr hd)
  let w : Fin (d+1) → ULift.{v} P := fun i => (en.symm i).val
  have hw : AffineIndependent ℝ w := (model.indep s.property).comp_embedding en.symm.toEmbedding
  have hrange : range w = (s.val : Set (ULift.{v} P)) := by
    ext p
    constructor
    · rintro ⟨j,rfl⟩; exact (en.symm j).property
    · intro h; exact ⟨en ⟨p,h⟩, congrArg Subtype.val (en.symm_apply_apply ⟨p,h⟩)⟩
  let a := param w
  have ha := param_inj hw
  have hI : a '' simplexDomain d = convexHull ℝ (s.val : Set (ULift.{v} P)) := (param_image w).trans (congrArg (convexHull ℝ) hrange)
  obtain ⟨⟨c,hc⟩,_⟩ := (gridFaces _).1 ((pullFaces liftL grid _).1 s.property)
  let b : P → P := if 0 ≤ c.1 then plus else id
  have hb : ContDiff ℝ ∞ b := by dsimp [b]; split; exact plus_cd; exact contDiff_id
  have hbd (p : P) : Function.Injective (fderiv ℝ b p) := by
    dsimp [b]; split
    · exact plus_fd p
    · rw [fderiv_id]; exact fun _ _ h => h
  have hbe (p : P) (hp : p ∈ convexHull ℝ (tri c : Set P)) : b p = shear p := by
    have h : (c.1 : ℝ) ≤ p.1 ∧ p.1 ≤ (c.1 : ℝ)+1 := hullBounds hp 0
    dsimp [b]; split
    · have hc' : (0 : ℝ) ≤ c.1 := by exact_mod_cast (show (0 : ℤ) ≤ c.1 by assumption)
      exact (shearRight p (hc'.trans h.1)).symm
    · have hc' : (c.1 : ℝ)+1 ≤ 0 := by exact_mod_cast (show c.1+1 ≤ 0 by omega)
      exact (shearLeft p (h.2.trans hc')).symm
  let B : (Fin d → ℝ) → P := b ∘ (liftL ∘ a)
  have hLa : ContDiff ℝ ∞ ((liftL : ULift.{v} P → P) ∘ a) := liftL.contDiff.comp (affine_cd a)
  have hB : ContDiff ℝ ∞ B := hb.comp hLa
  refine ⟨a,Set.univ,xP.{u}.symm ∘ B,ha,hI,isOpen_univ,subset_univ _,
    (pX_smooth.comp hB.contMDiff).contMDiffOn,?_⟩
  intro x hx
  constructor
  · have hLa' : Function.Injective (fderiv ℝ ((liftL : ULift.{v} P → P) ∘ a) x) := by
      rw [fderiv_comp x (liftL.differentiable _) ((affine_cd a).differentiable (by simp) x), liftL.fderiv]
      exact liftL.injective.comp (affine_fd a ha x)
    have hB' : Function.Injective (fderiv ℝ B x) := by
      dsimp only [B]
      rw [fderiv_comp x (hb.differentiable (by simp) _) (hLa.differentiable (by simp) x)]
      exact (hbd _).comp hLa'
    change Function.Injective (mfderiv (modelWithCornersSelf ℝ (Fin d → ℝ)) (𝓡 2) (xP.{u}.symm ∘ B) x)
    rw [mfderiv_comp x (pX_smooth.mdifferentiable (by simp) _) (hB.contMDiff.mdifferentiable (by simp) x), mfderiv_eq_fderiv]
    exact (pX_fd.{u} (B x)).comp hB'
  · have hz : a x ∈ convexHull ℝ (s.val : Set (ULift.{v} P)) := hI ▸ mem_image_of_mem a hx
    refine ⟨⟨a x,hz⟩,rfl,?_⟩
    apply xP.{u}.injective
    rw [targetApply]
    change xP.{u} (xP.symm (b (liftL (a x)))) = shear (liftL (a x))
    rw [xP.apply_symm_apply, hbe _ (convexHull_mono (mod_cast hc) ((pull_memHull liftL).mpr hz))]

lemma faceMem (s : Finset P) (hs : s ∈ grid.faces) (p : P) :
    xP.{u}.symm p ∈ simplexImage (target : RealizationHomeomorph model.{v} (ULift.{u} Q)) (liftFace s hs) ↔
    p ∈ shear '' convexHull ℝ (s : Set P) := by
  constructor
  · rintro ⟨q,hq⟩
    have hh := congrArg xP.{u} hq
    rw [targetApply, xP.apply_symm_apply] at hh
    refine ⟨liftL q.val, ?_, hh⟩
    simpa [liftFace] using (pull_memHull liftL.{v}).2 q.property
  · rintro ⟨q,hq,rfl⟩
    have h : liftL.{v}.symm q ∈ convexHull ℝ (↑(liftF s) : Set (ULift.{v} P)) := by
      apply (pull_memHull liftL).1
      simpa using hq
    refine ⟨⟨_,h⟩, xP.{u}.injective ?_⟩
    rw [targetApply, xP.apply_symm_apply]
    exact congrArg shear (liftL.{v}.apply_symm_apply q)

noncomputable def L (a b : ℝ) (r : ℝ) : P := (a*r,b*r)
noncomputable def C (r : ℝ) : P := (r, r^2)
noncomputable def edge (i j : ℤ) : Finset P := {vertex 0 0,vertex i j}
lemma edgeH : edge (-1) 0 ∈ grid.faces := by
  apply (gridFaces _).2
  refine ⟨⟨(-1,0,true),?_⟩, by simp [edge]⟩
  norm_num [edge,tri,vs,vertex,Fin.exists_fin_succ,Finset.insert_subset_iff,Prod.mk.injEq]
lemma edgeV : edge 0 1 ∈ grid.faces := by
  apply (gridFaces _).2
  refine ⟨⟨(0,0,false),?_⟩, by simp [edge]⟩
  norm_num [edge,tri,vs,vertex,Fin.exists_fin_succ,Finset.insert_subset_iff,Prod.mk.injEq]
lemma edgeD : edge (-1) (-1) ∈ grid.faces := by
  apply (gridFaces _).2
  refine ⟨⟨(-1,-1,true),?_⟩, by simp [edge]⟩
  norm_num [edge,tri,vs,vertex,Fin.exists_fin_succ,Finset.insert_subset_iff,Prod.mk.injEq]
lemma edgeC : edge 1 0 ∈ grid.faces := by
  apply (gridFaces _).2
  refine ⟨⟨(0,0,true),?_⟩, by simp [edge]⟩
  norm_num [edge,tri,vs,vertex,Fin.exists_fin_succ,Finset.insert_subset_iff,Prod.mk.injEq]
lemma pointF : ({0} : Finset P) ∈ grid.faces := by
  apply grid.down_closed edgeC _ (Finset.singleton_nonempty _)
  have h : vertex 0 0 = (0 : P) := by simp [vertex]
  simp [edge,h]
lemma imageEdge (i j : ℤ) : shear '' convexHull ℝ (↑(edge i j) : Set P) = (fun r => shear (L i j r)) '' D := by
  rw [edge,Finset.coe_insert,Finset.coe_singleton,convexHull_pair,segment_eq_image,Set.image_image]
  congr 1
  funext r
  congr 1
  ext <;> simp [vertex,L,mul_comm]
lemma imageLeft (i j : ℤ) (hi : i ≤ 0) : shear '' convexHull ℝ (↑(edge i j) : Set P) = L i j '' D := by
  rw [imageEdge]
  apply Set.image_congr
  intro r hr
  apply shearLeft
  exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hi) hr.1
lemma imageC : shear '' convexHull ℝ (↑(edge 1 0) : Set P) = C '' D := by
  rw [imageEdge]
  apply Set.image_congr
  intro r hr
  rw [shearRight _ (by simpa [L] using hr.1)]
  simp [plus,L,C]
lemma imagePoint : shear '' convexHull ℝ (↑({0} : Finset P) : Set P) = {0} := by
  simp [shearLeft (0 : P) (by norm_num)]

lemma eqDeriv {f g : ℝ → ℝ} {x : ℝ} (hx : x ∈ D) (he : EqOn f g D)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) : deriv f x = deriv g x := by
  have hu : UniqueDiffWithinAt ℝ D x := (uniqueDiffOn_Icc zero_lt_one) x hx
  rw [← hf.hasDerivAt.hasDerivWithinAt.derivWithin hu,
    ← hg.hasDerivAt.hasDerivWithinAt.derivWithin hu]
  exact derivWithin_congr he (he hx)
lemma eqDeriv2 {f g : ℝ → ℝ} (he : EqOn f g D)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) : deriv (deriv f) 0 = deriv (deriv g) 0 := by
  apply eqDeriv (x := 0) (by simp [D]) _ (hf.differentiable_deriv_two _) (hg.differentiable_deriv_two _)
  intro x hx
  exact eqDeriv hx he (hf.differentiable (by norm_num) _) (hg.differentiable (by norm_num) _)
lemma chain1 {f : P → ℝ} {c : ℝ → P} (hf : Differentiable ℝ f) (hc : Differentiable ℝ c) (t : ℝ) :
    deriv (fun x => f (c x)) t = fderiv ℝ f (c t) (deriv c t) :=
  ((hf _).hasFDerivAt.comp_hasDerivAt t (hc t).hasDerivAt).deriv
lemma chain2 {f : P → ℝ} {c : ℝ → P} (hf : ContDiff ℝ 2 f) (hc : ContDiff ℝ 2 c) (t : ℝ) :
    deriv (deriv (fun x => f (c x))) t =
      fderiv ℝ (fderiv ℝ f) (c t) (deriv c t) (deriv c t) +
        fderiv ℝ f (c t) (deriv (deriv c) t) := by
  have hfd : Differentiable ℝ (fderiv ℝ f) := by
    have hh : ContDiff ℝ (1 + 1) f := hf
    exact (contDiff_succ_iff_fderiv.mp hh).2.2.differentiable (by norm_num)
  have hh := ((hfd _).hasFDerivAt.comp_hasDerivAt t ((hc.differentiable (by norm_num) t).hasDerivAt)).clm_apply
    (hc.differentiable_deriv_two t).hasDerivAt
  rw [show deriv (fun x => f (c x)) = fun x => fderiv ℝ f (c x) (deriv c x) by
    funext x; exact chain1 (hf.differentiable (by norm_num)) (hc.differentiable (by norm_num)) x]
  exact hh.deriv
lemma deriv_L (a b x : ℝ) : deriv (L a b) x = (a,b) := by
  unfold L
  simpa using (((hasDerivAt_id x).const_mul a).prodMk ((hasDerivAt_id x).const_mul b)).deriv
lemma deriv_C (x : ℝ) : deriv C x = (1, 2*x) := by
  unfold C
  simpa using ((hasDerivAt_id x).prodMk ((hasDerivAt_id x).pow 2)).deriv
lemma deriv_C2 (x : ℝ) : deriv (deriv C) x = (0, 2) := by
  rw [funext deriv_C]
  simpa using ((hasDerivAt_const x (1 : ℝ)).prodMk ((hasDerivAt_id x).const_mul 2)).deriv
lemma sqDeriv2 {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (h0 : g 0 = 0) :
    deriv (deriv (fun x => g x ^ 2)) 0 = 2 * deriv g 0 ^ 2 := by
  have hd := hg.differentiable (by norm_num)
  have he : deriv (fun x => g x ^ 2) = fun x => 2 * g x * deriv g x := by
    funext x
    change deriv (g ^ 2) x = _
    simpa using ((hd x).hasDerivAt.pow 2).deriv
  rw [he]
  have hh := (((hd 0).hasDerivAt.const_mul 2).mul (hg.differentiable_deriv_two 0).hasDerivAt).deriv
  change deriv ((fun x => 2 * g x) * deriv g) 0 = _
  rw [hh,h0]
  ring
lemma linearZero {f : P → ℝ} (hf : ContDiff ℝ 2 f) (a b : ℝ)
    (he : ∀ r ∈ D, f (L a b r) = 0) : fderiv ℝ f 0 (a,b) = 0 := by
  have hL : ContDiff ℝ 2 (L a b) := by unfold L; fun_prop
  have hh := eqDeriv (f := fun r => f (L a b r)) (g := fun _ => 0) (x := 0) (by simp [D]) he
    ((hf.comp hL).differentiable (by norm_num) _) (differentiableAt_const _)
  rw [chain1 (hf.differentiable (by norm_num)) (hL.differentiable (by norm_num)),deriv_L] at hh
  have hz : L a b 0 = 0 := by simp [L]
  rwa [hz, deriv_const] at hh
lemma rigid {f : P → P} (hf : ContDiff ℝ 2 f) (h0 : f 0 = 0)
    (h1 : ∀ r ∈ D, (f (L (-1) 0 r)).2 = 0)
    (h2 : ∀ r ∈ D, (f (L 0 1 r)).1 = 0)
    (h3 : ∀ r ∈ D, (f (L (-1) (-1) r)).2 = (f (L (-1) (-1) r)).1)
    (h4 : ∀ r ∈ D, (f (C r)).2 = (f (C r)).1 ^ 2) :
    (fderiv ℝ f 0 (1,0)).1 = 0 ∨ (fderiv ℝ f 0 (1,0)).1 = 1 := by
  let F : P → ℝ := fun x => (f x).1
  let G : P → ℝ := fun x => (f x).2
  have hF : ContDiff ℝ 2 F := hf.fst
  have hG : ContDiff ℝ 2 G := hf.snd
  have hC : ContDiff ℝ 2 C := by unfold C; fun_prop
  have hL : ContDiff ℝ 2 (L (-1) 0) := by unfold L; fun_prop
  let u : P := (1,0)
  let v : P := (0,1)
  have hneg : (-1,0) = -u := by norm_num [u]
  have hdiag : (-1,-1) = -(u+v) := by norm_num [u,v]
  have hg1 := linearZero hG (-1) 0 h1
  rw [hneg, map_neg, neg_eq_zero] at hg1
  have hf2 : fderiv ℝ F 0 v = 0 := linearZero hF 0 1 h2
  have hg2 := linearZero (hG.sub hF) (-1) (-1) (by intro r hr; exact sub_eq_zero.mpr (h3 r hr))
  change (fderiv ℝ (G-F) 0) (-1,-1) = 0 at hg2
  rw [fderiv_sub (hG.differentiable (by norm_num) _) (hF.differentiable (by norm_num) _),
    hdiag, sub_apply, map_neg, map_neg, map_add, map_add, hg1, hf2] at hg2
  have heq : fderiv ℝ G 0 v = fderiv ℝ F 0 u := by linarith
  have hh := eqDeriv2 (f := fun r => G (L (-1) 0 r)) (g := fun _ => 0) h1 (hG.comp hL) contDiff_const
  rw [chain2 hG hL, deriv_L, funext (deriv_L (-1) 0)] at hh
  have hL0 : L (-1) 0 0 = 0 := by simp [L]
  rw [hL0,hneg] at hh
  have hH : fderiv ℝ (fderiv ℝ G) 0 u u = 0 := by simpa using hh
  have hC0 : C 0 = 0 := by simp [C]
  have hk := eqDeriv2 (f := fun r => G (C r)) (g := fun r => F (C r) ^ 2) h4 (hG.comp hC) ((hF.comp hC).pow 2)
  have hs : ContDiff ℝ 2 (fun r => F (C r)) := hF.comp hC
  have hs0 : F (C 0) = 0 := by simp [hC0,F,h0]
  rw [chain2 hG hC, deriv_C, deriv_C2, sqDeriv2 hs hs0,
    chain1 (hF.differentiable (by norm_num)) (hC.differentiable (by norm_num)), deriv_C, hC0, mul_zero] at hk
  change fderiv ℝ (fderiv ℝ G) 0 u u + fderiv ℝ G 0 (0,2) = 2 * (fderiv ℝ F 0 u) ^ 2 at hk
  have hv2 : (0,2) = (2 : ℝ) • v := by norm_num [v]
  rw [hv2, map_smul, smul_eq_mul, heq, hH, zero_add] at hk
  have hf1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp 0 ((hf.differentiable (by norm_num) 0).hasFDerivAt)
  have hhf : fderiv ℝ F 0 u = (fderiv ℝ f 0 u).1 := congrArg (fun l : P →L[ℝ] ℝ => l u) hf1.fderiv
  change (fderiv ℝ f 0 u).1 = 0 ∨ (fderiv ℝ f 0 u).1 = 1
  rw [← hhf]
  have hmul : fderiv ℝ F 0 u * (fderiv ℝ F 0 u - 1) = 0 := by nlinarith
  exact (mul_eq_zero.mp hmul).imp id sub_eq_zero.mp

lemma timeCont {h : ↑unitInterval × P → P}
    (hh : ContMDiff ((𝓡∂ 1).prod (modelWithCornersSelf ℝ P)) (modelWithCornersSelf ℝ P) ∞ h) :
    Continuous (fun t : ↑unitInterval => fderiv ℝ (fun x : P => h (t,x)) 0) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let J := 𝓡∂ 1
  let I := modelWithCornersSelf ℝ P
  let g : ↑unitInterval → P := fun _ => 0
  have hg : ContMDiffAt J I 0 g t := contMDiffAt_const
  have hd : ContMDiffAt (J.prod I) I ∞ (Function.uncurry (fun t x => h (t,x))) (t,g t) := hh.contMDiffAt
  have hcc := (ContMDiffAt.mfderiv (fun t x => h (t,x)) g hd hg (by simp)).continuousAt
  simpa [inTangentCoordinates_model_space, I, g, mfderiv_eq_fderiv] using hcc
lemma conjugate {h : ↑unitInterval × ULift.{u} Q → ULift.{u} Q}
    (hh : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2) ∞ h) :
    ContMDiff ((𝓡∂ 1).prod (modelWithCornersSelf ℝ P)) (modelWithCornersSelf ℝ P) ∞
      (fun p : ↑unitInterval × P => xP (h (p.1, xP.symm p.2))) :=
  xP_smooth.comp (hh.comp (contMDiff_fst.prodMk (pX_smooth.comp contMDiff_snd)))
lemma preserving {h : ↑unitInterval × P → P}
    (hh : ContMDiff ((𝓡∂ 1).prod (modelWithCornersSelf ℝ P)) (modelWithCornersSelf ℝ P) ∞ h)
    (hId : ∀ x, h (0,x) = x) (hEnd : (fun x => h (1,x)) =ᶠ[𝓝 (0:P)] fun _ => 0)
    (hrigid : ∀ t : ↑unitInterval, (fderiv ℝ (fun x : P => h (t,x)) 0 (1,0)).1 = 0 ∨
      (fderiv ℝ (fun x : P => h (t,x)) 0 (1,0)).1 = 1) : False := by
  let a : ↑unitInterval → ℝ := fun t => (fderiv ℝ (fun x : P => h (t,x)) 0 (1,0)).1
  have hc : Continuous a := ((timeCont hh).clm_apply continuous_const).fst
  have ha : a 0 = 1 := by
    change (fderiv ℝ (fun x : P => h (0,x)) 0 (1,0)).1 = 1
    rw [show (fun x : P => h (0,x)) = id from funext hId, fderiv_id]
    rfl
  have hb : a 1 = 0 := by
    change (fderiv ℝ (fun x : P => h (1,x)) 0 (1,0)).1 = 0
    rw [hEnd.fderiv_eq]
    simp
  have hconn : IsPreconnected (range a) := isPreconnected_range hc
  obtain ⟨t,ht⟩ := hconn.ordConnected.out (show 0 ∈ range a from ⟨1,hb⟩) (show 1 ∈ range a from ⟨0,ha⟩)
    (show (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
  rcases hrigid t with hr | hr <;> change a t = _ at hr <;> linarith
end Blur

open Blur
set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234778.main) := by
  intro H
  obtain ⟨h,hsm,hid,hmap,hend⟩ := H 2 (ULift Q) (ULift P) model target smoothModel
  let g : ↑unitInterval × P → P := fun p => xP (h (p.1,xP.symm p.2))
  have hg : ContMDiff ((𝓡∂ 1).prod (modelWithCornersSelf ℝ P)) (modelWithCornersSelf ℝ P) ∞ g := conjugate hsm
  have hm (t : ↑unitInterval) (s : Finset P) (hs : s ∈ grid.faces) :
      MapsTo (fun x => g (t,x)) (shear '' convexHull ℝ (s : Set P)) (shear '' convexHull ℝ (s : Set P)) := by
    intro p hp
    apply (faceMem s hs _).1
    change xP.symm (xP (h (t,xP.symm p))) ∈ _
    rw [xP.symm_apply_apply]
    exact hmap t (liftFace s hs) ((faceMem s hs p).2 hp)
  refine preserving hg (fun p => by simp [g,hid]) ?_ ?_
  · obtain ⟨U,hU,hsub,hend'⟩ := hend (liftFace {0} pointF)
    have hmem : xP.symm (0 : P) ∈ U := hsub ((faceMem {0} pointF 0).2 (by rw [imagePoint]; simp))
    filter_upwards [(hU.preimage xP.symm.continuous).mem_nhds hmem] with p hp
    have hz := hend' hp
    have hz' : xP.symm (g (1,p)) ∈ simplexImage target (liftFace {0} pointF) := by
      change xP.symm (xP (h (1, xP.symm p))) ∈ _
      rwa [xP.symm_apply_apply]
    change g (1,p) = 0
    simpa only [imagePoint, Set.mem_singleton_iff] using (faceMem {0} pointF _).1 hz'
  · intro t
    have hsl0 : ContMDiff (modelWithCornersSelf ℝ P) (modelWithCornersSelf ℝ P) ∞ (fun p => g (t,p)) :=
      hg.comp (contMDiff_const.prodMk contMDiff_id)
    have hsl : ContDiff ℝ 2 (fun p => g (t,p)) := hsl0.contDiff.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    apply rigid hsl
    · have hp := hm t {0} pointF
      rw [imagePoint] at hp
      exact hp (Set.mem_singleton 0)
    · have hp := hm t (edge (-1) 0) edgeH
      rw [imageLeft _ _ (by norm_num)] at hp
      simp only [Int.cast_neg,Int.cast_one,Int.cast_zero] at hp
      intro r hr
      obtain ⟨q,hq,he⟩ := hp (mem_image_of_mem _ hr)
      change L (-1) 0 q = g (t, L (-1) 0 r) at he
      rw [← he]; simp [L]
    · have hp := hm t (edge 0 1) edgeV
      rw [imageLeft _ _ (by norm_num)] at hp
      simp only [Int.cast_one,Int.cast_zero] at hp
      intro r hr
      obtain ⟨q,hq,he⟩ := hp (mem_image_of_mem _ hr)
      change L 0 1 q = g (t, L 0 1 r) at he
      rw [← he]; simp [L]
    · have hp := hm t (edge (-1) (-1)) edgeD
      rw [imageLeft _ _ (by norm_num)] at hp
      simp only [Int.cast_neg,Int.cast_one] at hp
      intro r hr
      obtain ⟨q,hq,he⟩ := hp (mem_image_of_mem _ hr)
      change L (-1) (-1) q = g (t, L (-1) (-1) r) at he
      rw [← he]
      rfl
    · have hp := hm t (edge 1 0) edgeC
      rw [imageC] at hp
      intro r hr
      obtain ⟨q,hq,he⟩ := hp (mem_image_of_mem C hr)
      change C q = g (t, C r) at he
      rw [← he]
      rfl
