import OMAStatements.S_mo_281351

open CategoryTheory CategoryTheory.Limits OMA.S_mo_281351

namespace OMA.S_mo_281351

universe v w u z

variable {C : Type u} {D : Type z} [Category.{v} C] [Category.{w} D]
variable {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G)
variable {B X : C} {I : D} (q : G.obj B ⟶ I)

lemma oma_compat (h : B ⟶ X) (k : F.obj I ⟶ X) :
    adj.counit.app B ≫ h = F.map q ≫ k ↔ q ≫ adj.homEquiv I X k = G.map h := by
  have h₁ : (adj.homEquiv (G.obj B) X).symm (G.map h) = adj.counit.app B ≫ h := by
    rw [adj.homEquiv_counit]
    exact adj.counit.naturality h
  have h₂ : (adj.homEquiv (G.obj B) X).symm (q ≫ adj.homEquiv I X k) = F.map q ≫ k := by
    rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  constructor
  · intro hEq
    apply (adj.homEquiv (G.obj B) X).symm.injective
    rw [h₁, h₂, hEq]
  · intro hEq
    rw [← h₁, ← h₂, hEq]

lemma oma_admissible [Epi q] (h : B ⟶ X) (k : F.obj I ⟶ X)
    (e : adj.counit.app B ≫ h = F.map q ≫ k) :
    ∃! t : I ⟶ G.obj X, q ≫ t = G.map h := by
  refine ⟨adj.homEquiv I X k, (oma_compat adj q h k).mp e, ?_⟩
  intro t ht
  exact (cancel_epi q).mp (ht.trans ((oma_compat adj q h k).mp e).symm)

lemma oma_cancel (adj' : F ⊣ G) [Epi q] {k l : F.obj I ⟶ X}
    (e : F.map q ≫ k = F.map q ≫ l) : k = l := by
  apply (adj'.homEquiv I X).injective
  apply (cancel_epi q).mp
  apply (adj'.homEquiv (G.obj B) X).symm.injective
  simpa only [adj'.homEquiv_naturality_left_symm, Equiv.symm_apply_apply] using e

end OMA.S_mo_281351

theorem OMA.solution : type_of% @OMA.S_mo_281351.main := by
  intro C D _ _ F G adj _ B I q _
  constructor
  · intro h
    obtain ⟨Q, ⟨repr⟩⟩ := h.has_corepresentation
    let a := repr.homEquiv (𝟙 Q)
    obtain ⟨t, ht, _⟩ := a.property
    let k := (adj.homEquiv I Q).symm t
    have w : adj.counit.app B ≫ a.val = F.map q ≫ k := by
      apply (oma_compat adj q a.val k).mpr
      simpa [k] using ht
    have hmap {X : C} (f : Q ⟶ X) : (repr.homEquiv f).val = a.val ≫ f := by
      exact congrArg Subtype.val (repr.homEquiv_eq f)
    let liftArg (s : PushoutCocone (adj.counit.app B) (F.map q)) : (admissibleMaps G q).obj s.pt :=
      ⟨s.inl, oma_admissible adj q s.inl s.inr s.condition⟩
    let d (s : PushoutCocone (adj.counit.app B) (F.map q)) : Q ⟶ s.pt :=
      repr.homEquiv.symm (liftArg s)
    have hd (s : PushoutCocone (adj.counit.app B) (F.map q)) : a.val ≫ d s = s.inl := by
      exact (hmap (d s)).symm.trans
        (congrArg (fun b : (admissibleMaps G q).obj s.pt => b.val)
          (repr.homEquiv.apply_symm_apply (liftArg s)))
    refine HasColimit.mk ⟨PushoutCocone.mk a.val k w, PushoutCocone.IsColimit.mk w d hd ?_ ?_⟩
    · intro s
      apply oma_cancel q adj
      rw [← Category.assoc, ← w, Category.assoc, hd, s.condition]
    · intro s m hm _
      apply repr.homEquiv.injective
      apply Subtype.ext
      exact (hmap m).trans (hm.trans ((hd s).symm.trans (hmap (d s)).symm))
  · intro h
    let Q := pushout (adj.counit.app B) (F.map q)
    let j : B ⟶ Q := pushout.inl (adj.counit.app B) (F.map q)
    let k : F.obj I ⟶ Q := pushout.inr (adj.counit.app B) (F.map q)
    have w : adj.counit.app B ≫ j = F.map q ≫ k := pushout.condition
    let T (X : C) (f : Q ⟶ X) : (admissibleMaps G q).obj X :=
      ⟨j ≫ f, oma_admissible adj q (j ≫ f) (k ≫ f) (by rw [← Category.assoc, ← Category.assoc, w])⟩
    have hT (X : C) : Function.Bijective (T X) := by
      constructor
      · intro f g hfg
        have e : j ≫ f = j ≫ g := congrArg Subtype.val hfg
        apply pushout.hom_ext e
        change k ≫ f = k ≫ g
        apply oma_cancel q adj
        rw [← Category.assoc, ← Category.assoc, ← w, Category.assoc, Category.assoc, e]
      · intro a
        obtain ⟨t, ht, _⟩ := a.property
        let l := (adj.homEquiv I X).symm t
        have e : adj.counit.app B ≫ a.val = F.map q ≫ l := by
          apply (oma_compat adj q a.val l).mpr
          simpa [l] using ht
        refine ⟨pushout.desc a.val l e, Subtype.ext ?_⟩
        exact pushout.inl_desc _ _ _
    refine ⟨Q, ⟨{ homEquiv := fun {X} => Equiv.ofBijective (T X) (hT X), homEquiv_comp := ?_ }⟩⟩
    intro X Y g f
    apply Subtype.ext
    exact (Category.assoc j f g).symm
