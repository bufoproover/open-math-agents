import OMAStatements.S_mo_372100

open Set Topology unitInterval OMA.S_mo_372100

namespace OMA

abbrev col {X : Type*} (s : Set X) : X → Collapse s := Quot.mk _

lemma col_eq {X : Type*} {s : Set X} {x y : X} :
    col s x = col s y ↔ x = y ∨ x ∈ s ∧ y ∈ s := by
  let r : Setoid X := ⟨fun a b => a = b ∨ a ∈ s ∧ b ∈ s, by
    constructor
    · intro a; exact Or.inl rfl
    · intro a b h; rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · intro a b c h k
      rcases h with rfl | h
      · exact k
      rcases k with rfl | k
      · exact Or.inr h
      · exact Or.inr ⟨h.1, k.2⟩⟩
  constructor
  · intro h
    let f : Collapse s → Quotient r := Quot.lift (Quotient.mk r) (fun _ _ h => Quotient.sound (Or.inr h))
    exact Quotient.exact (congrArg f h)
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound h

lemma col_at {X : Type*} {s : Set X} {x y : X} (hy : y ∈ s) :
    col s x = col s y ↔ x ∈ s := by
  rw [col_eq]
  aesop

lemma col_surj {X : Type*} (s : Set X) : Function.Surjective (col s) := by
  intro q
  induction q using Quot.ind with
  | mk x => exact ⟨x, rfl⟩

lemma continuous_col {X : Type*} [TopologicalSpace X] (s : Set X) : Continuous (col s) :=
  continuous_quot_mk

lemma col_closed {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsClosed s) :
    IsClosedMap (col s) := by
  intro t ht
  apply (isQuotientMap_quot_mk (r := fun x y => x ∈ s ∧ y ∈ s)).isClosed_preimage.mp
  by_cases h : (t ∩ s).Nonempty
  · obtain ⟨z, hz, hzs⟩ := h
    have e : col s ⁻¹' (col s '' t) = t ∪ s := by
      ext x
      constructor
      · rintro ⟨y, hy, he⟩
        rcases col_eq.mp he with rfl | he
        · exact Or.inl hy
        · exact Or.inr he.2
      · rintro (hx | hx)
        · exact ⟨x, hx, rfl⟩
        · exact ⟨z, hz, col_eq.mpr (Or.inr ⟨hzs, hx⟩)⟩
    rw [e]
    exact ht.union hs
  · have e : col s ⁻¹' (col s '' t) = t := by
      ext x
      constructor
      · rintro ⟨y, hy, he⟩
        rcases col_eq.mp he with rfl | he
        · exact hy
        · exact (h ⟨y, hy, he.1⟩).elim
      · intro hx
        exact ⟨x, hx, rfl⟩
    rwa [e]

lemma col_t2 {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {s : Set X} (hs : IsClosed s) : T2Space (Collapse s) := by
  constructor
  intro a b hab
  let F (p : Collapse s) := col s ⁻¹' ({p} : Set (Collapse s))
  have hc (p : Collapse s) : IsClosed (F p) := by
    obtain ⟨x, rfl⟩ := col_surj s p
    by_cases hx : x ∈ s
    · have h : F (col s x) = s := by
        ext y
        exact col_at hx
      rwa [h]
    · have h : F (col s x) = {x} := by
        ext y
        change col s y = col s x ↔ y = x
        simp [col_eq, hx]
      rw [h]
      exact isClosed_singleton
  have hd : Disjoint (F a) (F b) := Set.disjoint_left.mpr fun x ha hb => hab (ha.symm.trans hb)
  obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := normal_separation (hc a) (hc b) hd
  refine ⟨(col s '' uᶜ)ᶜ, (col s '' vᶜ)ᶜ, (col_closed hs _ hu.isClosed_compl).isOpen_compl,
    (col_closed hs _ hv.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨x, hx, he⟩
    exact hx (hau he)
  · rintro ⟨x, hx, he⟩
    exact hx (hbv he)
  · apply Set.disjoint_left.mpr
    intro p hp hq
    obtain ⟨x, rfl⟩ := col_surj s p
    classical
    exact Set.disjoint_left.mp huv (not_not.mp (fun hx => hp ⟨x, hx, rfl⟩))
      (not_not.mp (fun hx => hq ⟨x, hx, rfl⟩))

lemma coneT2 {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (x₀ : X) : T2Space (ReducedCone x₀) := by
  apply col_t2
  exact (isClosed_eq continuous_snd continuous_const).union
    (isClosed_eq continuous_fst continuous_const)

lemma csT2 {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B]
    (a₀ : A) (b₀ : B) : T2Space (ConeSmash a₀ b₀) := by
  haveI := coneT2 a₀
  haveI := coneT2 b₀
  apply col_t2
  exact (isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_snd continuous_const)

lemma descend_homeo {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [CompactSpace Y] [T2Space Y] [T2Space Z]
    {f : X → Y} {g : X → Z} (hf : Continuous f) (hg : Continuous g)
    (hfs : Function.Surjective f) (hgs : Function.Surjective g)
    (hker : ∀ x y, f x = f y ↔ g x = g y) : ∃ h : Y ≃ₜ Z, ∀ x, h (f x) = g x := by
  classical
  let F : Y → Z := fun y => g (Classical.choose (hfs y))
  have comm (x : X) : F (f x) = g x := (hker _ _).mp (Classical.choose_spec (hfs (f x)))
  have he : F ∘ f = g := funext comm
  have hF : Continuous F := (IsQuotientMap.of_surjective_continuous hfs hf).continuous_iff.mpr (he.symm ▸ hg)
  have hb : Function.Bijective F := by
    constructor
    · intro a b h
      obtain ⟨x, rfl⟩ := hfs a
      obtain ⟨y, rfl⟩ := hfs b
      rw [comm, comm] at h
      exact (hker x y).mpr h
    · intro z
      obtain ⟨x, rfl⟩ := hgs z
      exact ⟨f x, comm x⟩
  let e := Equiv.ofBijective F hb
  exact ⟨(show Continuous (⇑e) from hF).homeoOfEquivCompactToT2, comm⟩

abbrev cut {X : Type*} (x₀ : X) : Set (X × I) := {p | p.2 = 0 ∨ p.1 = x₀}

lemma cone_at {X : Type*} (x₀ : X) (p : X × I) :
    col (cut x₀) p = conePoint x₀ ↔ p ∈ cut x₀ :=
  col_at (x := p) (y := (x₀, 0)) (Or.inl rfl)

abbrev Square (A B : Type*) := (A × I) × (B × I)

abbrev Face (A B : Type*) := {p : Square A B // p.1.2 = 1 ∨ p.2.2 = 1}

abbrev bad {A B : Type*} (a₀ : A) (b₀ : B) (p : Square A B) : Prop :=
  p.1 ∈ cut a₀ ∨ p.2 ∈ cut b₀

abbrev smashCut {X Y : Type*} (x₀ : X) (y₀ : Y) : Set (X × Y) :=
  {p | p.1 = x₀ ∨ p.2 = y₀}

abbrev sq {A B : Type*} (a₀ : A) (b₀ : B) (p : Square A B) : ConeSmash a₀ b₀ :=
  col (smashCut (conePoint a₀) (conePoint b₀)) (col (cut a₀) p.1, col (cut b₀) p.2)

section
variable {A B : Type*} (a₀ : A) (b₀ : B)

lemma sq_at (p : Square A B) : sq a₀ b₀ p = (joinPoint a₀ b₀).val ↔ bad a₀ b₀ p := by
  have h : (conePoint a₀, coneMk b₀ b₀ 1) ∈ smashCut (conePoint a₀) (conePoint b₀) := Or.inl rfl
  change col (smashCut (conePoint a₀) (conePoint b₀)) _ =
    col (smashCut (conePoint a₀) (conePoint b₀)) (conePoint a₀, coneMk b₀ b₀ 1) ↔ _
  rw [col_at h]
  change (col (cut a₀) p.1 = conePoint a₀ ∨ col (cut b₀) p.2 = conePoint b₀) ↔ _
  rw [cone_at, cone_at]

lemma sq_eq (p q : Square A B) : sq a₀ b₀ p = sq a₀ b₀ q ↔ p = q ∨ bad a₀ b₀ p ∧ bad a₀ b₀ q := by
  rw [col_eq]
  change ((col (cut a₀) p.1, col (cut b₀) p.2) = (col (cut a₀) q.1, col (cut b₀) q.2) ∨
    (_ = conePoint a₀ ∨ _ = conePoint b₀) ∧ (_ = conePoint a₀ ∨ _ = conePoint b₀)) ↔ _
  simp only [Prod.mk.injEq, cone_at, col_eq]
  constructor
  · rintro (⟨h, k⟩ | h)
    · rcases h with h | h <;> rcases k with k | k
      · exact Or.inl (Prod.ext h k)
      · exact Or.inr ⟨Or.inr k.1, Or.inr k.2⟩
      · exact Or.inr ⟨Or.inl h.1, Or.inl h.2⟩
      · exact Or.inr ⟨Or.inl h.1, Or.inl h.2⟩
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inl ⟨Or.inl rfl, Or.inl rfl⟩
    · exact Or.inr h

lemma sq_surj : Function.Surjective (sq a₀ b₀) := by
  intro z
  obtain ⟨⟨x,y⟩, rfl⟩ := col_surj (smashCut (conePoint a₀) (conePoint b₀)) z
  obtain ⟨p, rfl⟩ := col_surj (cut a₀) x
  obtain ⟨q, rfl⟩ := col_surj (cut b₀) y
  exact ⟨(p,q), rfl⟩

def intoJoin (p : Face A B) : JoinImage a₀ b₀ :=
  ⟨sq a₀ b₀ p.val, by
    rcases p with ⟨⟨⟨a,s⟩,⟨b,t⟩⟩, h⟩
    change s = 1 ∨ t = 1 at h
    rcases h with rfl | rfl
    · exact Or.inr ⟨(a, coneMk b₀ b t), rfl⟩
    · exact Or.inl ⟨(coneMk a₀ a s, b), rfl⟩⟩

lemma join_surj : Function.Surjective (intoJoin a₀ b₀) := by
  rintro ⟨j, hj⟩
  rcases hj with ⟨⟨x,b⟩, rfl⟩ | ⟨⟨a,y⟩, rfl⟩
  · obtain ⟨p, rfl⟩ := col_surj (cut a₀) x
    exact ⟨⟨(p, (b, 1)), Or.inr rfl⟩, rfl⟩
  · obtain ⟨p, rfl⟩ := col_surj (cut b₀) y
    exact ⟨⟨((a, 1), p), Or.inl rfl⟩, rfl⟩

noncomputable def scale (p : Square A B) (r : I) : Square A B :=
  ((p.1.1, p.1.2 * r), (p.2.1, p.2.2 * r))

lemma scale_one (p : Square A B) : scale p 1 = p := by
  rcases p with ⟨⟨a,s⟩,⟨b,t⟩⟩
  simp [scale]

lemma scale_bad (p : Square A B) (r : I) : bad a₀ b₀ (scale p r) ↔ r = 0 ∨ bad a₀ b₀ p := by
  simp only [bad, cut, Set.mem_ofPred_eq, scale, mul_eq_zero]
  tauto

lemma scale_radius (p : Face A B) (r : I) :
    max ((scale p.val r).1.2 : ℝ) ((scale p.val r).2.2 : ℝ) = (r : ℝ) := by
  change max ((p.val.1.2 : ℝ) * r) ((p.val.2.2 : ℝ) * r) = (r : ℝ)
  have e : ((1 : I) : ℝ) = 1 := rfl
  rcases p.property with h | h
  · rw [h, e, one_mul, max_eq_left]
    exact mul_le_of_le_one_left (unitInterval.nonneg r) (unitInterval.le_one _)
  · rw [h, e, one_mul, max_eq_right]
    exact mul_le_of_le_one_left (unitInterval.nonneg r) (unitInterval.le_one _)

lemma scale_inj (r : I) (hr : r ≠ 0) : Function.Injective (fun p : Square A B => scale p r) := by
  rintro ⟨⟨a,s⟩,⟨b,t⟩⟩ ⟨⟨a',s'⟩,⟨b',t'⟩⟩ h
  change ((a, s * r), (b, t * r)) = ((a', s' * r), (b', t' * r)) at h
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨⟨h.1.1, mul_right_cancel₀ hr h.1.2⟩, ⟨h.2.1, mul_right_cancel₀ hr h.2.2⟩⟩

noncomputable def quotHeight (s r : I) (h : s ≤ r) (hr : 0 < (r : ℝ)) : I :=
  ⟨(s : ℝ) / r, div_nonneg (unitInterval.nonneg s) hr.le, (div_le_one hr).2 h⟩

lemma quotHeight_mul (s r : I) (h : s ≤ r) (hr : 0 < (r : ℝ)) : quotHeight s r h hr * r = s := by
  apply Subtype.ext
  change (s : ℝ) / r * r = (s : ℝ)
  exact div_mul_cancel₀ _ hr.ne'

lemma sq_scale_surj : Function.Surjective (fun pr : Face A B × I => sq a₀ b₀ (scale pr.1.val pr.2)) := by
  intro z
  obtain ⟨p, rfl⟩ := sq_surj a₀ b₀ z
  by_cases h : bad a₀ b₀ p
  · let f : Face A B := ⟨((a₀,1),(b₀,1)), Or.inl rfl⟩
    refine ⟨(f, 0), (sq_eq a₀ b₀ _ _).2 (Or.inr ⟨?_, h⟩)⟩
    exact (scale_bad a₀ b₀ _ _).2 (Or.inl rfl)
  · rcases p with ⟨⟨a,s⟩,⟨b,t⟩⟩
    have hs : s ≠ 0 := fun he => h (Or.inl (Or.inl he))
    have ht : t ≠ 0 := fun he => h (Or.inr (Or.inl he))
    have pos (r : I) (hr : r ≠ 0) : 0 < (r : ℝ) :=
      lt_of_le_of_ne (unitInterval.nonneg r) (fun he => hr (Subtype.ext he.symm))
    rcases le_total s t with hst | hts
    · let f : Face A B := ⟨((a, quotHeight s t hst (pos t ht)), (b, 1)), Or.inr rfl⟩
      refine ⟨(f,t), congrArg (sq a₀ b₀) ?_⟩
      change ((a, quotHeight s t hst (pos t ht) * t), (b, 1 * t)) = ((a,s),(b,t))
      rw [quotHeight_mul, one_mul]
    · let f : Face A B := ⟨((a, 1), (b, quotHeight t s hts (pos s hs))), Or.inl rfl⟩
      refine ⟨(f,s), congrArg (sq a₀ b₀) ?_⟩
      change ((a, 1 * s), (b, quotHeight t s hts (pos s hs) * s)) = ((a,s),(b,t))
      rw [quotHeight_mul, one_mul]

lemma face_fiber (p q : Face A B × I) :
    coneMk (joinPoint a₀ b₀) (intoJoin a₀ b₀ p.1) p.2 =
      coneMk (joinPoint a₀ b₀) (intoJoin a₀ b₀ q.1) q.2 ↔
    sq a₀ b₀ (scale p.1.val p.2) = sq a₀ b₀ (scale q.1.val q.2) := by
  let j₀ := joinPoint a₀ b₀
  have base (x : Face A B) : intoJoin a₀ b₀ x = j₀ ↔ bad a₀ b₀ x.val :=
    Subtype.ext_iff.trans (sq_at a₀ b₀ x.val)
  have eqj (x y : Face A B) : intoJoin a₀ b₀ x = intoJoin a₀ b₀ y ↔
      x.val = y.val ∨ bad a₀ b₀ x.val ∧ bad a₀ b₀ y.val :=
    Subtype.ext_iff.trans (sq_eq a₀ b₀ _ _)
  change col (cut j₀) (intoJoin a₀ b₀ p.1, p.2) = col (cut j₀) (intoJoin a₀ b₀ q.1, q.2) ↔ _
  rw [col_eq, sq_eq]
  change ((intoJoin a₀ b₀ p.1, p.2) = (intoJoin a₀ b₀ q.1, q.2) ∨
    (p.2 = 0 ∨ intoJoin a₀ b₀ p.1 = j₀) ∧ (q.2 = 0 ∨ intoJoin a₀ b₀ q.1 = j₀)) ↔ _
  simp only [Prod.mk.injEq, eqj, base, scale_bad]
  constructor
  · rintro (⟨h | h, hr⟩ | h)
    · exact Or.inl (congrArg₂ scale h hr)
    · exact Or.inr ⟨Or.inr h.1, Or.inr h.2⟩
    · exact Or.inr h
  · rintro (h | h)
    · have he := congrArg (fun x : Square A B => max (x.1.2 : ℝ) (x.2.2 : ℝ)) h
      change max ((scale p.1.val p.2).1.2 : ℝ) ((scale p.1.val p.2).2.2 : ℝ) =
        max ((scale q.1.val q.2).1.2 : ℝ) ((scale q.1.val q.2).2.2 : ℝ) at he
      rw [scale_radius, scale_radius] at he
      have hr : p.2 = q.2 := Subtype.ext he
      by_cases hz : p.2 = 0
      · exact Or.inr ⟨Or.inl hz, Or.inl (hr.symm.trans hz)⟩
      · exact Or.inl ⟨Or.inl (scale_inj p.2 hz (h.trans (congrArg (scale q.1.val) hr.symm))), hr⟩
    · exact Or.inr h

variable [TopologicalSpace A] [TopologicalSpace B]

lemma continuous_sq : Continuous (sq a₀ b₀) :=
  (continuous_col _).comp (((continuous_col _).comp continuous_fst).prodMk
    ((continuous_col _).comp continuous_snd))

lemma continuous_intoJoin : Continuous (intoJoin a₀ b₀) :=
  ((continuous_sq a₀ b₀).comp continuous_subtype_val).subtype_mk _

lemma continuous_face_scale : Continuous (fun pr : Face A B × I => scale pr.1.val pr.2) := by
  unfold scale
  fun_prop

lemma face_compact [CompactSpace A] [CompactSpace B] : CompactSpace (Face A B) := by
  apply isCompact_iff_compactSpace.mp
  exact ((isClosed_eq (continuous_snd.comp continuous_fst) continuous_const).union
    (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const)).isCompact

end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_372100.main := by
  intro A B _ _ _ _ _ _ a₀ b₀
  haveI : CompactSpace (Face A B) := face_compact
  haveI := csT2 a₀ b₀
  haveI := (join_surj a₀ b₀).compactSpace (continuous_intoJoin a₀ b₀)
  haveI := coneT2 (joinPoint a₀ b₀)
  let f : Face A B × I → ReducedCone (joinPoint a₀ b₀) := fun pr =>
    coneMk (joinPoint a₀ b₀) (intoJoin a₀ b₀ pr.1) pr.2
  let g : Face A B × I → ConeSmash a₀ b₀ := fun pr => sq a₀ b₀ (scale pr.1.val pr.2)
  have hf : Continuous f := (continuous_col (cut (joinPoint a₀ b₀))).comp
    (((continuous_intoJoin a₀ b₀).comp continuous_fst).prodMk continuous_snd)
  have hg : Continuous g := (continuous_sq a₀ b₀).comp continuous_face_scale
  have hfs : Function.Surjective f := by
    intro z
    obtain ⟨⟨j,r⟩, rfl⟩ := col_surj (cut (joinPoint a₀ b₀)) z
    obtain ⟨p, rfl⟩ := join_surj a₀ b₀ j
    exact ⟨(p,r), rfl⟩
  obtain ⟨h, hc⟩ := descend_homeo hf hg hfs (sq_scale_surj a₀ b₀) (face_fiber a₀ b₀)
  refine ⟨h, ?_⟩
  intro j
  obtain ⟨p, rfl⟩ := join_surj a₀ b₀ j
  change h (f (p, 1)) = sq a₀ b₀ p.val
  rw [hc]
  change sq a₀ b₀ (scale p.val 1) = _
  rw [scale_one]
