import OMAStatements.S_mo_445343

open CategoryTheory OMA.S_mo_445343

namespace FanAux

universe u
variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

def constantPath (J : GrothendieckTopology C) (X : C) (a : ℕ → Bool) : ℕ → Bool → Sieve X :=
  fun n b => if a n = b then ⊤ else J.close ⊥

lemma constantPath_isBinary (a : ℕ → Bool) : isBinaryPath J (constantPath J X a) := by
  have hc : J.IsClosed (⊤ : Sieve X) := by
    intro Y f hf
    trivial
  intro n
  cases ha : a n <;> simp [constantPath, ha, hc, J.close_isClosed, J.top_mem]

def Prefix (w : List Bool) (a : ℕ → Bool) : Prop :=
  ∀ i : Fin w.length, a i.val = w.get i

lemma finite_bar (A : List Bool → Prop) (h : ∀ a, ∃ w, A w ∧ Prefix w a) :
    ∃ t : Finset (List Bool), (∀ w ∈ t, A w) ∧ ∀ a, ∃ w ∈ t, Prefix w a := by
  classical
  let U (w : {w : List Bool // A w}) : Set (ℕ → Bool) := {a | Prefix w.val a}
  have ho (w : {w : List Bool // A w}) : IsOpen (U w) := by
    have he : U w = ⋂ i : Fin w.val.length, (fun a : ℕ → Bool => a i.val) ⁻¹' {w.val.get i} := by
      ext a
      simp [U, Prefix]
    rw [he]
    exact isOpen_iInter_of_finite (fun i => (isOpen_discrete _).preimage (continuous_apply i.val))
  have hu : Set.univ ⊆ ⋃ w, U w := by
    intro a _
    obtain ⟨w, hw, hp⟩ := h a
    exact Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hp⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U ho hu
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro w hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
    exact v.property
  · intro a
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ a))
    obtain ⟨hwt, hp⟩ := Set.mem_iUnion.mp hw
    exact ⟨w.val, Finset.mem_image.mpr ⟨w, hwt, rfl⟩, hp⟩

lemma finite_bits (p : ℕ → Bool → Sieve X) (hp : isBinaryPath J p) (N : ℕ) :
    holdsLocally J X (fun _ f => ∃ a : ℕ → Bool, ∀ i < N, (p i (a i)).arrows f) := by
  induction N with
  | zero =>
      exact ⟨⊤, J.top_mem _, fun _ _ _ => ⟨fun _ => false, fun _ h => (Nat.not_lt_zero _ h).elim⟩⟩
  | succ N ih =>
      classical
      obtain ⟨S, hS, h⟩ := ih
      refine ⟨S ⊓ (p N false ⊔ p N true), J.intersection_covering hS (hp N).2.2.2, ?_⟩
      intro Y f hf
      obtain ⟨hs, hb⟩ : S.arrows f ∧ ((p N false).arrows f ∨ (p N true).arrows f) := hf
      obtain ⟨a, ha⟩ := h Y f hs
      have step (b : Bool) (hbit : (p N b).arrows f) :
          ∃ a : ℕ → Bool, ∀ i < N + 1, (p i (a i)).arrows f := by
        refine ⟨fun i => if i = N then b else a i, ?_⟩
        intro i hi
        by_cases eq : i = N
        · subst i
          simpa using hbit
        · simpa [eq] using ha i (by omega)
      exact hb.elim (step false) (step true)

lemma bound (B : List Bool → Sieve X) (t : Finset (List Bool)) (N : ℕ)
    (hl : ∀ w ∈ t, w.length ≤ N) (hb : ∀ w ∈ t, (B w).arrows (𝟙 X))
    (ht : ∀ a, ∃ w ∈ t, Prefix w a) :
    allPathsMeet J B (fun n => n ≤ N) := by
  intro Y g p hp
  obtain ⟨S, hS, h⟩ := finite_bits p hp N
  refine ⟨S, hS, ?_⟩
  intro Z f hf
  obtain ⟨a, ha⟩ := h Z f hf
  obtain ⟨w, hw, hpref⟩ := ht a
  refine ⟨w, hl w hw, ?_, ?_⟩
  · simpa using (B w).downward_closed (hb w hw) (f ≫ g)
  · intro i
    simpa only [hpref i] using ha i.val (lt_of_lt_of_le i.isLt (hl w hw))

def Lifts (q : GrothendieckTopology.Point.{u,u,u} J) (x : q.fiber.obj X) (S : Sieve X) : Prop :=
  ∃ (Y : C) (f : Y ⟶ X) (_ : S.arrows f) (y : q.fiber.obj Y),
    (ConcreteCategory.hom (q.fiber.map f)) y = x

lemma lifts_inf (q : GrothendieckTopology.Point.{u,u,u} J) (x : q.fiber.obj X) {S T : Sieve X}
    (hs : Lifts q x S) (ht : Lifts q x T) : Lifts q x (S ⊓ T) := by
  let _ : IsCofiltered q.fiber.Elements := q.isCofiltered
  obtain ⟨Y, f, hf, y, hy⟩ := hs
  obtain ⟨Z, g, hg, z, hz⟩ := ht
  let xx : q.fiber.Elements := ⟨X, x⟩
  let yy : q.fiber.Elements := ⟨Y, y⟩
  let zz : q.fiber.Elements := ⟨Z, z⟩
  let ff : yy ⟶ xx := ⟨f, hy⟩
  let gg : zz ⟶ xx := ⟨g, hz⟩
  obtain ⟨a, l, r, _⟩ := IsCofilteredOrEmpty.cone_objs yy zz
  obtain ⟨b, k, hk⟩ := IsCofilteredOrEmpty.cone_maps (l ≫ ff) (r ≫ gg)
  have h₀ := congrArg (fun m : b ⟶ xx => m.val) hk
  change k.val ≫ (l.val ≫ f) = k.val ≫ (r.val ≫ g) at h₀
  have hh : (k ≫ l).val ≫ f = (k ≫ r).val ≫ g := by
    change (k.val ≫ l.val) ≫ f = (k.val ≫ r.val) ≫ g
    simpa only [Category.assoc] using h₀
  refine ⟨b.fst, (k ≫ l).val ≫ f, ⟨S.downward_closed hf _, ?_⟩, b.snd, ?_⟩
  · rw [hh]
    exact T.downward_closed hg _
  · exact ((k ≫ l) ≫ ff).property

lemma lifts_finset (q : GrothendieckTopology.Point.{u,u,u} J) (x : q.fiber.obj X)
    (B : List Bool → Sieve X) (t : Finset (List Bool)) (h : ∀ w ∈ t, Lifts q x (B w)) :
    ∃ (Y : C) (f : Y ⟶ X) (y : q.fiber.obj Y),
      (ConcreteCategory.hom (q.fiber.map f)) y = x ∧ ∀ w ∈ t, (B w).arrows f := by
  classical
  let S (s : Finset (List Bool)) : Sieve X :=
    { arrows := fun _ f => ∀ w ∈ s, (B w).arrows f
      downward_closed := fun h₀ g w hw => (B w).downward_closed (h₀ w hw) g }
  have hl : Lifts q x (S t) := by
    induction t using Finset.induction_on with
    | empty =>
        exact ⟨X, 𝟙 X, by simp [S], x, by simp⟩
    | @insert w t hwt ih =>
        have h₁ := h w (Finset.mem_insert_self _ _)
        have h₂ := ih (fun v hv => h v (Finset.mem_insert_of_mem hv))
        obtain ⟨Y, f, hf, y, hy⟩ := lifts_inf q x h₁ h₂
        refine ⟨Y, f, ?_, y, hy⟩
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hf.1
        · exact hf.2 v hv
  obtain ⟨Y, f, hf, y, hy⟩ := hl
  exact ⟨Y, f, y, hy, hf⟩

lemma point_bar (q : GrothendieckTopology.Point.{u,u,u} J) (x : q.fiber.obj X)
    (B : List Bool → Sieve X) (h : allPathsMeet J B (fun _ => True)) :
    ∀ a, ∃ w, Lifts q x (B w) ∧ Prefix w a := by
  classical
  intro a
  obtain ⟨S, hS, hgood⟩ := h X (𝟙 X) (constantPath J X a) (constantPath_isBinary a)
  obtain ⟨Y, f, hf, y, hy⟩ := q.jointly_surjective S hS x
  obtain ⟨w, _, hw, hp⟩ := hgood Y f hf
  refine ⟨w, ⟨Y, f, by simpa using hw, y, hy⟩, ?_⟩
  intro i
  by_contra hn
  have hpi := hp i
  change (if a i.val = w.get i then (⊤ : Sieve X) else J.close ⊥).arrows f at hpi
  rw [if_neg hn] at hpi
  have hbot : (⊥ : Sieve Y) ∈ J Y := hpi
  obtain ⟨Z, g, hg, z, hz⟩ := q.jointly_surjective ⊥ hbot y
  exact (Sieve.bot_apply _).mp hg

end FanAux

open FanAux

theorem OMA.solution : type_of% @OMA.S_mo_445343.main := by
  intro C inst J hJ X B _ hB
  classical
  obtain ⟨P, hP⟩ := hJ
  let S : Sieve X :=
    { arrows := fun Y f => ∃ t : Finset (List Bool),
        (∀ w ∈ t, (B w).arrows f) ∧ (∀ a, ∃ w ∈ t, Prefix w a)
      downward_closed := by
        intro Y Z f hf g
        obtain ⟨t, ht, hc⟩ := hf
        exact ⟨t, fun w hw => (B w).downward_closed (ht w hw) g, hc⟩ }
  have hc : S ∈ J X := by
    let I := {i : (Y : C) × (Y ⟶ X) // S.arrows i.2}
    let U : I → C := fun i => i.val.1
    let f : (i : I) → U i ⟶ X := fun i => i.val.2
    apply J.superset_covering (S := Sieve.ofArrows U f)
    · intro Y g hg
      obtain ⟨i, k, rfl⟩ := (Sieve.mem_ofArrows_iff U f g).mp hg
      exact S.downward_closed i.property k
    · apply (hP.jointly_reflect_ofArrows_mem f).mpr
      intro q x
      obtain ⟨t, ht, ha⟩ := finite_bar _ (point_bar q.obj x B hB)
      obtain ⟨Y, g, y, hy, hg⟩ := lifts_finset q.obj x B t ht
      exact ⟨⟨⟨Y, g⟩, ⟨t, hg, ha⟩⟩, y, hy⟩
  refine ⟨S, hc, ?_⟩
  intro Y f hf
  obtain ⟨t, ht, ha⟩ := hf
  refine ⟨t.sup List.length, bound _ t _ (fun w hw => Finset.le_sup (f := List.length) hw) ?_ ha⟩
  intro w hw
  change (B w).arrows (𝟙 Y ≫ f)
  simpa using ht w hw