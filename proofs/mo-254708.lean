import OMAStatements.S_mo_254708

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace OMA

lemma amalg_overlap {A B X U V W S : Scheme.{u}}
    {a : A ⟶ X} {a' : B ⟶ X} {b : A ⟶ U} {b' : B ⟶ V}
    {k : X ⟶ S} {i : U ⟶ S} {j : V ⟶ S} {l : W ⟶ U} {r : W ⟶ V}
    (h : IsPullback a b k i) (h' : IsPullback a' b' k j) (hw : IsPullback l r i j) :
    ∃ c : pullback a a' ⟶ W, IsPullback (pullback.fst a a') c b l ∧
      IsPullback (pullback.snd a a') c b' r := by
  let p := pullback.fst a a'
  let q := pullback.snd a a'
  have hp : IsPullback p q a a' := IsPullback.of_hasPullback _ _
  have h₁ : IsPullback (q ≫ b') p j (b ≫ i) := by
    rw [← h.w]
    exact hp.flip.paste_horiz h'.flip
  have h₂ : IsPullback (p ≫ b) q i (b' ≫ j) := by
    rw [← h'.w]
    exact hp.paste_horiz h.flip
  let c := hw.lift (p ≫ b) (q ≫ b') h₂.w
  have hc₁ : c ≫ l = p ≫ b := hw.lift_fst _ _ _
  have hc₂ : c ≫ r = q ≫ b' := hw.lift_snd _ _ _
  refine ⟨c, IsPullback.flip (IsPullback.of_right ?_ hc₁ hw.flip),
    IsPullback.flip (IsPullback.of_right ?_ hc₂ hw)⟩
  · rwa [hc₂]
  · rwa [hc₁]

set_option maxHeartbeats 2000000 in
lemma amalg_glue {X : Scheme.{u}} (D : Scheme.GlueData.{u})
    (Y : D.J → Scheme.{u}) (a : ∀ i, Y i ⟶ X) (b : ∀ i, Y i ⟶ D.U i)
    (ha : ∀ i, IsOpenImmersion (a i))
    (hc : ∀ x : X, ∃ i y, a i y = x)
    (hb : ∀ i, IsClosedImmersion (b i))
    (hov : ∀ i j, ∃ c : pullback (a i) (a j) ⟶ D.V (i, j),
      IsPullback (pullback.fst (a i) (a j)) c (b i) (D.f i j) ∧
      IsPullback (pullback.snd (a i) (a j)) c (b j) (D.t i j ≫ D.f j i)) :
    ∃ k : X ⟶ D.glued, IsClosedImmersion k ∧ ∀ i, a i ≫ k = b i ≫ D.ι i := by
  let C : X.OpenCover := Scheme.Cover.mkOfCovers D.J Y a hc ha
  have hcompat (i j : D.J) :
      pullback.fst (a i) (a j) ≫ b i ≫ D.ι i =
        pullback.snd (a i) (a j) ≫ b j ≫ D.ι j := by
    obtain ⟨c, hp, hq⟩ := hov i j
    rw [hp.w_assoc, hq.w_assoc, Category.assoc, D.glue_condition]
  let k := C.glueMorphisms (fun i ↦ b i ≫ D.ι i) hcompat
  have hk (i : D.J) : a i ≫ k = b i ≫ D.ι i := C.ι_glueMorphisms _ _ i
  refine ⟨k, ?_, hk⟩
  have hpull (i : D.J) : IsPullback (a i) (b i) k (D.ι i) := by
    apply Scheme.isPullback_of_openCover _ _ _ _ C
    intro j
    change D.J at j
    change IsPullback (pullback.snd (a i) (a j))
      (pullback.fst (a i) (a j) ≫ b i) (a j ≫ k) (D.ι i)
    obtain ⟨c, hp, hq⟩ := hov i j
    have hD : IsPullback (D.f i j) (D.t i j ≫ D.f j i) (D.ι i) (D.ι j) :=
      IsPullback.of_isLimit (D.vPullbackConeIsLimit i j)
    rw [hp.w, hk j]
    exact hq.paste_vert hD.flip
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) D.openCover
  intro i
  change D.J at i
  change IsClosedImmersion (pullback.snd k (D.ι i))
  let hi' : IsClosedImmersion (b i) := hb i
  have hi : IsClosedImmersion ((hpull i).isoPullback.inv ≫ b i) := inferInstance
  rwa [(hpull i).isoPullback_inv_snd] at hi

end OMA

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_254708.main := by
  intro X f _
  constructor
  · rintro ⟨S, j, hj, hjf⟩
    let U := S.affineCover
    let D := U.gluedCover
    let Y (n : ℕ) (i : D.J) := pullback (j n) (U.f i)
    let a (n : ℕ) (i : D.J) : Y n i ⟶ X n := pullback.fst _ _
    let b (n : ℕ) (i : D.J) : Y n i ⟶ D.U i := pullback.snd _ _
    let g (n : ℕ) (i : D.J) : Y n i ⟶ Y (n + 1) i :=
      pullback.lift (a n i ≫ f n) (b n i) (by
        rw [Category.assoc, hjf n]
        exact pullback.condition)
    refine ⟨D, Y, a, b, g, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      change IsAffine (Spec (S.affineOpenCover.X i))
      infer_instance
    · intro n i
      exact MorphismProperty.pullback_fst (P := @IsOpenImmersion) (j n) (U.f i) (U.map_prop i)
    · intro n x
      exact Scheme.Cover.exists_eq (U.pullback₁ (j n)) x
    · intro n i
      exact (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion)
        (f := j n) U).mp (hj n) i
    · intro n i
      exact ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    · intro n i j'
      have hu : IsPullback (D.f i j') (D.t i j' ≫ D.f j' i) (U.f i) (U.f j') := by
        change IsPullback (pullback.fst (U.f i) (U.f j'))
          ((pullbackSymmetry (U.f i) (U.f j')).hom ≫ pullback.fst (U.f j') (U.f i))
          (U.f i) (U.f j')
        rw [pullbackSymmetry_hom_comp_fst]
        exact IsPullback.of_hasPullback _ _
      exact OMA.amalg_overlap (IsPullback.of_hasPullback (j n) (U.f i))
        (IsPullback.of_hasPullback (j n) (U.f j')) hu
  · rintro ⟨D, Y, a, b, g, hU, ha, hc, hb, hg, hov⟩
    choose j hj hjb using fun n ↦ OMA.amalg_glue D (Y n) (a n) (b n) (ha n) (hc n) (hb n) (hov n)
    refine ⟨D.glued, j, hj, ?_⟩
    intro n
    let C : (X n).OpenCover := Scheme.Cover.mkOfCovers D.J (Y n) (a n) (hc n) (ha n)
    apply C.hom_ext
    intro i
    change a n i ≫ f n ≫ j (n + 1) = a n i ≫ j n
    rw [← Category.assoc, ← (hg n i).1, Category.assoc, hjb (n + 1) i,
      ← Category.assoc, (hg n i).2, hjb n i]
