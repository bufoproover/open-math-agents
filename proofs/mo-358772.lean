import OMAStatements.S_mo_358772

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open Set Topology TopologicalSpace

namespace OMA.FanProof
universe u

abbrev Sub := ObjectProperty.FullSubcategory (S_mo_358772.closednessTest.{u})

lemma countableTest (X : Type u) [TopologicalSpace X] [Countable X] :
    S_mo_358772.closednessTest (TopCat.of X) := by
  intro A
  refine ⟨fun h K _ => h.preimage continuous_subtype_val, fun h => ?_⟩
  let f : X → (Set.univ : Set X) := fun x => ⟨x, mem_univ x⟩
  have hf : Continuous f := continuous_id.subtype_mk (fun x => mem_univ x)
  exact (h Set.univ inferInstance).preimage hf

def ofCount (X : Type u) [TopologicalSpace X] [Countable X] : Sub.{u} :=
  ⟨TopCat.of X, countableTest X⟩

abbrev app {X Y : Sub.{u}} (f : X ⟶ Y) : X.obj → Y.obj := f.hom

def arr {X Y : Sub.{u}} (f : X.obj → Y.obj) (hf : Continuous f) : X ⟶ Y :=
  ObjectProperty.homMk (TopCat.ofHom ⟨f, hf⟩)

lemma arr_ext {X Y : Sub.{u}} {f g : X ⟶ Y} (h : ∀ x, app f x = app g x) : f = g := by
  apply (S_mo_358772.closednessTest.ι).map_injective
  exact TopCat.ext h

lemma app_cont {X Y : Sub.{u}} (f : X ⟶ Y) : Continuous (app f) := f.hom.hom.continuous

lemma app_comp {X Y Z : Sub.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.obj) :
    app (f ≫ g) x = app g (app f x) := rfl

@[simp] lemma app_arr {X Y : Sub.{u}} (f : X.obj → Y.obj) (hf : Continuous f) (x : X.obj) :
    app (arr f hf) x = f x := rfl

section
variable [CartesianMonoidalCategory Sub.{u}]

variable (A B : Sub.{u})
def prodMap [Countable A.obj] [Countable B.obj] :
    ofCount (A.obj × B.obj) ⟶ A ⊗ B :=
  lift (arr Prod.fst continuous_fst) (arr Prod.snd continuous_snd)

lemma fst_prodMap [Countable A.obj] [Countable B.obj] (p : A.obj × B.obj) :
    app (fst A B) (app (prodMap A B) p) = p.1 := by
  change app (prodMap A B ≫ fst A B) p = p.1
  rw [prodMap, lift_fst]
  rfl

lemma snd_prodMap [Countable A.obj] [Countable B.obj] (p : A.obj × B.obj) :
    app (snd A B) (app (prodMap A B) p) = p.2 := by
  change app (prodMap A B ≫ snd A B) p = p.2
  rw [prodMap, lift_snd]
  rfl

lemma whisk_fst {D E : Sub.{u}} (f : D ⟶ E) (z : (A ⊗ D).obj) :
    app (fst A E) (app (A ◁ f) z) = app (fst A D) z := by
  change app (A ◁ f ≫ fst A E) z = _
  rw [whiskerLeft_fst]

lemma whisk_snd {D E : Sub.{u}} (f : D ⟶ E) (z : (A ⊗ D).obj) :
    app (snd A E) (app (A ◁ f) z) = app f (app (snd A D) z) := by
  change app (A ◁ f ≫ snd A E) z = app (snd A D ≫ f) z
  rw [whiskerLeft_snd]

lemma prod_pt_ext {x y : (A ⊗ B).obj} (hx : app (fst A B) x = app (fst A B) y)
    (hy : app (snd A B) x = app (snd A B) y) : x = y := by
  let c (z : (A ⊗ B).obj) : A ⊗ B ⟶ A ⊗ B := arr (fun _ => z) continuous_const
  have he : c x = c y := CartesianMonoidalCategory.hom_ext _ _
    (arr_ext fun _ => hx) (arr_ext fun _ => hy)
  exact congrArg (fun f => app f x) he

open MonoidalClosed

set_option maxHeartbeats 800000 in
lemma glueProd (D S : Sub.{u}) [Countable A.obj] [Countable B.obj] [Countable D.obj]
    [Closed A] (q : ℕ → (D ⟶ B))
    (hsurj : ∀ b : B.obj, ∃ i d, app (q i) d = b)
    (hfinal : ∀ (T : TopCat.{u}) (k : B.obj → T),
      (∀ i, Continuous (k ∘ app (q i))) → Continuous k)
    (W : A.obj × B.obj → S.obj)
    (hW : ∀ i, Continuous (fun p : A.obj × D.obj => W (p.1, app (q i) p.2))) :
    Continuous W := by
  let f (i : ℕ) : A ⊗ D ⟶ S :=
    arr (fun z => W (app (fst A D) z, app (q i) (app (snd A D) z)))
      ((hW i).comp ((app_cont (fst A D)).prodMk (app_cont (snd A D))))
  let g (i : ℕ) : D ⟶ (ihom A).obj S := curry (f i)
  let c (d : D.obj) : D ⟶ D := arr (fun _ => d) continuous_const
  have hnat (i : ℕ) (d : D.obj) : curry (A ◁ c d ≫ f i) = c d ≫ g i :=
    curry_natural_left _ _
  have hfiber (i j : ℕ) (d e : D.obj) (h : app (q i) d = app (q j) e) :
      app (g i) d = app (g j) e := by
    have he : A ◁ c d ≫ f i = A ◁ c e ≫ f j := by
      apply arr_ext
      intro z
      simp only [app_comp, f, app_arr, whisk_fst, whisk_snd, c, h]
    have he' : c d ≫ g i = c e ≫ g j := by rw [← hnat, ← hnat, he]
    exact congrArg (fun k => app k d) he'
  choose i d hd using hsurj
  let t : B.obj → ((ihom A).obj S).obj := fun b => app (g (i b)) (d b)
  have ht (k : ℕ) (x : D.obj) : t (app (q k) x) = app (g k) x := hfiber _ _ _ _ (hd _)
  let G : B ⟶ (ihom A).obj S := arr t (hfinal _ t fun k => by
    have h : t ∘ app (q k) = app (g k) := funext (ht k)
    rw [h]
    exact app_cont _)
  let F : A ⊗ B ⟶ S := uncurry G
  have hF (k : ℕ) : A ◁ q k ≫ F = f k := by
    have hG : q k ≫ G = g k := arr_ext (ht k)
    change A ◁ q k ≫ uncurry G = _
    rw [← uncurry_natural_left, hG]
    exact uncurry_curry _
  have eqW (p : A.obj × B.obj) : app F (app (prodMap A B) p) = W p := by
    let z := app (prodMap A D) (p.1, d p.2)
    have hz : app (A ◁ q (i p.2)) z = app (prodMap A B) p := by
      apply prod_pt_ext
      · simp only [whisk_fst, fst_prodMap, z]
      · simp only [whisk_snd, snd_prodMap, z, hd]
    rw [← hz, ← app_comp, hF]
    simp only [f, app_arr, z, fst_prodMap, snd_prodMap, hd, Prod.eta]
  have he : app F ∘ app (prodMap A B) = W := funext eqW
  rw [← he]
  exact (app_cont F).comp (app_cont (prodMap A B))

end

inductive Spoke (tag : ℕ) (α : Type) : Type u
  | tip
  | pt : α → Spoke tag α

open Spoke

instance {tag : ℕ} {α : Type} [Countable α] : Countable (Spoke.{u} tag α) :=
  Function.Injective.countable (f := fun x => match x with | tip => none | pt a => some a) (by
    intro x y h
    cases x <;> cases y <;> simp_all)

abbrev tailTopology {tag : ℕ} {α : Type} (f : α → ℕ) : TopologicalSpace (Spoke.{u} tag α) where
  IsOpen s := tip ∈ s → ∃ n : ℕ, ∀ a, n ≤ f a → pt a ∈ s
  isOpen_univ := fun _ => ⟨0, fun _ _ => mem_univ _⟩
  isOpen_inter s t hs ht h := by
    obtain ⟨m, hm⟩ := hs h.1
    obtain ⟨n, hn⟩ := ht h.2
    exact ⟨max m n, fun a ha => ⟨hm a ((le_max_left m n).trans ha), hn a ((le_max_right m n).trans ha)⟩⟩
  isOpen_sUnion S hS h := by
    obtain ⟨s, hs, ht⟩ := mem_sUnion.mp h
    obtain ⟨n, hn⟩ := hS s hs ht
    exact ⟨n, fun a ha => mem_sUnion_of_mem (hn a ha) hs⟩

abbrev Rows := Spoke.{u} 0 (ℕ × ℕ)
abbrev SeqEnd := Spoke.{u} 1 ℕ
abbrev Fan := Spoke.{u} 2 (ℕ × ℕ)

instance : TopologicalSpace Rows.{u} := tailTopology Prod.fst
instance : TopologicalSpace SeqEnd.{u} := tailTopology id

def branch (i : ℕ) : SeqEnd.{u} → Fan.{u}
  | tip => tip
  | pt j => pt (i, j)

instance : TopologicalSpace Fan.{u} := ⨆ i : ℕ, coinduced (branch i) inferInstance

lemma fan_open {s : Set Fan.{u}} : IsOpen s ↔ ∀ i, IsOpen (branch i ⁻¹' s) :=
  isOpen_iSup_iff

lemma branch_cont (i : ℕ) : Continuous (branch.{u} i) :=
  continuous_def.mpr fun _ hs => fan_open.mp hs i

def ok (x : Rows.{u}) (y : Fan.{u}) : Prop := ¬ ∃ a : ℕ × ℕ, x = pt a ∧ y = pt a

@[simp] lemma ok_tip (x : Rows.{u}) : ok x tip := by simp [ok]

lemma local_open (i : ℕ) : IsOpen {p : Rows.{u} × SeqEnd.{u} | ok p.1 (branch i p.2)} := by
  apply isOpen_prod_iff.mpr
  intro x y h
  change ok x (branch i y) at h
  cases x with
  | tip =>
    let s : Set Rows.{u} := {x | x = tip ∨ ∃ a : ℕ × ℕ, x = pt a ∧ i < a.1}
    have hs : IsOpen s := by
      change tip ∈ s → ∃ n : ℕ, ∀ a : ℕ × ℕ, n ≤ a.1 → pt a ∈ s
      exact fun _ => ⟨i + 1, fun a ha => Or.inr ⟨a, rfl, ha⟩⟩
    refine ⟨s, univ, hs, isOpen_univ, Or.inl rfl, mem_univ _, ?_⟩
    rintro ⟨x, y⟩ ⟨hx, _⟩
    change ok x (branch i y)
    rcases hx with rfl | ⟨a, rfl, ha⟩
    · simp [ok]
    · rintro ⟨b, hb, hby⟩
      have hab := Spoke.pt.inj hb
      subst b
      cases y with
      | tip => exact ok_tip _ ⟨a, rfl, hby⟩
      | pt j =>
        have hh : (i,j) = a := Spoke.pt.inj hby
        exact (ne_of_lt ha) (congrArg Prod.fst hh)
  | pt a =>
    let t : Set SeqEnd.{u} := {y | ok (pt a) (branch i y)}
    have ht : IsOpen t := by
      change tip ∈ t → ∃ n : ℕ, ∀ j : ℕ, n ≤ j → pt j ∈ t
      refine fun _ => ⟨a.2 + 1, fun j hj => ?_⟩
      change ok (pt a) (branch i (pt j))
      obtain ⟨k, l⟩ := a
      simp [ok, branch, Prod.mk.injEq]
      omega
    refine ⟨{pt a}, t, ?_, ht, rfl, h, ?_⟩
    · change tip ∈ ({pt a} : Set Rows.{u}) → ∃ n : ℕ, ∀ b : ℕ × ℕ, n ≤ b.1 → pt b ∈ ({pt a} : Set Rows.{u})
      simp
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hx' : x = pt a := hx
      subst x
      exact hy

lemma not_global_open : ¬ IsOpen {p : Rows.{u} × Fan.{u} | ok p.1 p.2} := by
  intro h
  obtain ⟨s, t, hs, ht, hxs, hyt, hsub⟩ := isOpen_prod_iff.mp h tip tip (ok_tip tip)
  change (tip : Rows.{u}) ∈ s → ∃ n : ℕ, ∀ a : ℕ × ℕ, n ≤ a.1 → pt a ∈ s at hs
  obtain ⟨i, hi⟩ := hs hxs
  have ht' := fan_open.mp ht i
  change (tip : SeqEnd.{u}) ∈ branch i ⁻¹' t →
    ∃ n : ℕ, ∀ j : ℕ, n ≤ j → (pt j : SeqEnd.{u}) ∈ branch i ⁻¹' t at ht'
  obtain ⟨j, hj⟩ := ht' hyt
  have hbad : ok (pt (i,j)) (pt (i,j)) := hsub (show (pt (i,j), pt (i,j)) ∈ s ×ˢ t from
    ⟨hi (i,j) le_rfl, hj j le_rfl⟩)
  exact hbad ⟨(i,j), rfl, rfl⟩

set_option maxHeartbeats 800000 in
lemma notCC : ¬ S_mo_358772.CartesianClosed Sub.{u} := by
  rintro ⟨cc, ⟨mc⟩⟩
  letI := cc
  letI := mc
  let A := ofCount Rows.{u}
  let B := ofCount Fan.{u}
  let D := ofCount SeqEnd.{u}
  let S := ofCount (ULift.{u} Prop)
  haveI : Countable A.obj := inferInstanceAs (Countable Rows.{u})
  haveI : Countable B.obj := inferInstanceAs (Countable Fan.{u})
  haveI : Countable D.obj := inferInstanceAs (Countable SeqEnd.{u})
  let q (i : ℕ) : D ⟶ B := arr (branch i) (branch_cont i)
  have hsurj : ∀ b : B.obj, ∃ i d, app (q i) d = b := by
    intro b
    change Fan.{u} at b
    cases b with
    | tip => exact ⟨0, tip, rfl⟩
    | pt a => exact ⟨a.1, pt a.2, rfl⟩
  have hfinal (T : TopCat.{u}) (k : B.obj → T)
      (hk : ∀ i, Continuous (k ∘ app (q i))) : Continuous k := by
    apply continuous_def.mpr
    intro s hs
    apply fan_open.mpr
    intro i
    exact hs.preimage (hk i)
  let W (p : A.obj × B.obj) : S.obj := ULift.up (ok p.1 p.2)
  have hW (i : ℕ) : Continuous (fun p : A.obj × D.obj => W (p.1, app (q i) p.2)) := by
    exact continuous_uliftUp.comp (continuous_Prop.mpr (local_open i))
  have H : Continuous W := glueProd A B D S q hsurj hfinal W hW
  exact not_global_open (continuous_Prop.mp (continuous_uliftDown.comp H))

end OMA.FanProof

theorem OMA.solution : type_of% @OMA.S_mo_358772.main := by
  exact OMA.FanProof.notCC