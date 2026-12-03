import OMAStatements.S_mo_442608

open FirstOrder FirstOrder.Language
open Function

namespace OMA.S_mo_442608

universe u
variable {L : FirstOrder.Language.{u,u}}

instance algStr (A : AlgebraType L) : L.Structure A.Carrier := A.struc

abbrev bundle (X : Type u) [L.Structure X] [Nonempty X] : AlgebraType L :=
  FirstOrder.Language.Theory.ModelType.of ∅ X

abbrev Emb (A B : AlgebraType L) := L.Embedding A.Carrier B.Carrier

abbrev eval (A : AlgebraType L) {X : Type*} (v : X → A.Carrier) (t : L.Term X) :=
  @Term.realize L A.Carrier A.struc X v t

lemma map_eval {A B : AlgebraType L} (f : AlgebraHom A B) {X : Type*}
    (v : X → A.Carrier) (t : L.Term X) : f (eval A v t) = eval B (f ∘ v) t :=
  (HomClass.realize_term f).symm

lemma sat_of_inj {A B : AlgebraType L} (f : AlgebraHom A B) (hf : Injective f)
    {e : Identity L} (h : SatisfiesIdentity B e) : SatisfiesIdentity A e := by
  intro v
  apply hf
  rw [map_eval, map_eval]
  exact h (f ∘ v)

lemma sat_of_surj {A B : AlgebraType L} (f : AlgebraHom A B) (hf : Surjective f)
    {e : Identity L} (h : SatisfiesIdentity A e) : SatisfiesIdentity B e := by
  intro v
  obtain ⟨w, hw⟩ := hf.hasRightInverse
  have he := congrArg (fun a => f a) (h (w ∘ v))
  change f (eval A (w ∘ v) e.2.1) = f (eval A (w ∘ v) e.2.2) at he
  rwa [map_eval, map_eval, show (f ∘ (w ∘ v)) = v from funext fun i => hw (v i)] at he

lemma sat_of_family {A : AlgebraType L} {ι : Type u} {B : ι → AlgebraType L}
    (f : (i : ι) → AlgebraHom A (B i)) (hf : Injective (fun a i => f i a))
    {e : Identity L} (h : ∀ i, SatisfiesIdentity (B i) e) : SatisfiesIdentity A e := by
  intro v
  apply hf
  funext i
  change f i (eval A v e.2.1) = f i (eval A v e.2.2)
  rw [map_eval, map_eval]
  exact h i (f i ∘ v)

lemma soundH {K : Set (AlgebraType L)} {e : Identity L}
    (h : ∀ A ∈ K, SatisfiesIdentity A e) : ∀ A ∈ H K, SatisfiesIdentity A e := by
  rintro B ⟨A, hA, f, hf⟩
  exact sat_of_surj f hf (h A hA)

lemma soundS {K : Set (AlgebraType L)} {e : Identity L}
    (h : ∀ A ∈ K, SatisfiesIdentity A e) : ∀ A ∈ S K, SatisfiesIdentity A e := by
  rintro A ⟨B, hB, ⟨f⟩⟩
  exact sat_of_inj f.toHom f.injective (h B hB)

lemma soundP {K : Set (AlgebraType L)} {e : Identity L}
    (h : ∀ A ∈ K, SatisfiesIdentity A e) : ∀ A ∈ P K, SatisfiesIdentity A e := by
  rintro A ⟨ι, B, hB, f, hf⟩
  exact sat_of_family f hf.1 (fun i => h (B i) (hB i))

lemma extensive {K : Set (AlgebraType L)} : K ⊆ H (S (P K)) := by
  intro A hA
  refine ⟨A, ⟨A, ?_, ⟨Embedding.refl L A.Carrier⟩⟩, Hom.id L A.Carrier, fun x => ⟨x,rfl⟩⟩
  refine ⟨PUnit.{u+1}, fun _ => A, fun _ => hA, fun _ => Hom.id L A.Carrier, ?_, ?_⟩
  · intro x y h
    exact congrFun h PUnit.unit
  · intro x
    exact ⟨x PUnit.unit, funext fun i => by cases i; rfl⟩

variable [L.IsAlgebraic]

abbrev homOf (A B : AlgebraType L) (g : A.Carrier → B.Carrier)
    (hg : ∀ {n} (f : L.Functions n) (x : Fin n → A.Carrier),
      g (A.struc.funMap f x) = B.struc.funMap f (g ∘ x)) : AlgebraHom A B where
  toFun := g
  map_fun' := hg
  map_rel' := by intro n r; exact isEmptyElim r

abbrev prodAlg {ι : Type u} (B : ι → AlgebraType L) : AlgebraType L :=
  letI : L.Structure ((i : ι) → (B i).Carrier) :=
    ⟨fun f x i => (B i).struc.funMap f (fun j => x j i), fun _ _ => False⟩
  letI : ∀ i, Nonempty (B i).Carrier := fun i => (B i).nonempty'
  bundle ((i : ι) → (B i).Carrier)

abbrev coord {ι : Type u} (B : ι → AlgebraType L) (i : ι) : AlgebraHom (prodAlg B) (B i) :=
  homOf _ _ (fun x => x i) (fun _ _ => rfl)

lemma prod_mem {ι : Type u} {B : ι → AlgebraType L} {K : Set (AlgebraType L)}
    (h : ∀ i, B i ∈ K) : prodAlg B ∈ P K :=
  ⟨ι, B, h, coord B, Function.bijective_id⟩

abbrev diagonal {ι : Type u} {A : AlgebraType L} {B : ι → AlgebraType L}
    (f : (i : ι) → AlgebraHom A (B i)) : AlgebraHom A (prodAlg B) :=
  homOf _ _ (fun a i => f i a) (fun g x => funext fun i => (f i).map_fun' g x)

abbrev img {A B : AlgebraType L} (f : AlgebraHom A B) : AlgebraType L :=
  letI : L.Structure (Set.range f) :=
    ⟨fun g x => ⟨B.struc.funMap g (fun j => (x j).1), by
      have h : ∀ j, ∃ a, f a = (x j).1 := fun j => (x j).2
      choose a ha using h
      exact ⟨A.struc.funMap g a, ((f.map_fun' g a).trans (congrArg (B.struc.funMap g) (funext ha)))⟩⟩,
      fun _ _ => False⟩
  letI : Nonempty (Set.range f) := A.nonempty'.map (fun a => ⟨f a, ⟨a, rfl⟩⟩)
  bundle (Set.range f)

abbrev toImg {A B : AlgebraType L} (f : AlgebraHom A B) : AlgebraHom A (img f) :=
  homOf _ _ (fun a => ⟨f a, ⟨a, rfl⟩⟩) (fun g x => Subtype.ext (f.map_fun' g x))

lemma toImg_surj {A B : AlgebraType L} (f : AlgebraHom A B) : Surjective (toImg f) := by
  intro x
  obtain ⟨a, ha⟩ := x.2
  exact ⟨a, Subtype.ext ha⟩

abbrev imgIncl {A B : AlgebraType L} (f : AlgebraHom A B) : Emb (img f) B :=
  Embedding.ofInjective (f := homOf _ _ Subtype.val (fun _ _ => rfl)) Subtype.val_injective

lemma hom_desc {A B C : AlgebraType L} (f : AlgebraHom A B) (g : AlgebraHom A C)
    (hf : Surjective f) (hg : Surjective g)
    (h : ∀ x y, f x = f y → g x = g y) : ∃ k : AlgebraHom B C, Surjective k := by
  obtain ⟨w, hw⟩ := hf.hasRightInverse
  let k := g ∘ w
  have hk (x : A.Carrier) : k (f x) = g x := h _ _ (hw (f x))
  refine ⟨homOf B C k ?_, ?_⟩
  · intro n o x
    let y := w ∘ x
    have hy : f ∘ y = x := funext fun i => hw (x i)
    have hz : k ∘ x = g ∘ y := rfl
    rw [← hy, ← f.map_fun, hk, g.map_fun, hy, hz]
  · intro z
    obtain ⟨x, hx⟩ := hg z
    exact ⟨f x, (hk x).trans hx⟩

abbrev termAlg (X : Type u) [Nonempty X] : AlgebraType L :=
  letI : L.Structure (L.Term X) := ⟨fun f x => Term.func f x, fun _ _ => False⟩
  letI : Nonempty (L.Term X) := ‹Nonempty X›.map Term.var
  bundle (L.Term X)

abbrev evalHom {X : Type u} [Nonempty X] (A : AlgebraType L) (v : X → A.Carrier) :
    AlgebraHom (termAlg X) A := homOf _ _ (eval A v) (fun _ _ => rfl)

def IdModels (K : Set (AlgebraType L)) : Set (AlgebraType L) :=
  {A | ∀ e : Identity L, (∀ B ∈ K, SatisfiesIdentity B e) → SatisfiesIdentity A e}

lemma eval_restrict (B : AlgebraType L) {X Y : Type*} [DecidableEq X]
    (s : L.Term X) (fs : ↥s.varFinset → Y) (w : Y → B.Carrier) (v : X → B.Carrier)
    (h : ∀ a, w (fs a) = v a.1) : eval B w (s.restrictVar fs) = eval B v s :=
  @Term.realize_restrictVar L B.Carrier B.struc X Y _ s fs w v h

lemma models_large {K : Set (AlgebraType L)} {A : AlgebraType L} (hA : A ∈ IdModels K)
    {X : Type u} (s t : L.Term X) (h : ∀ B ∈ K, ∀ v : X → B.Carrier, eval B v s = eval B v t)
    (v : X → A.Carrier) : eval A v s = eval A v t := by
  classical
  let F := s.varFinset ∪ t.varFinset
  let E := Fintype.equivFin F
  let fs : ↥s.varFinset → Fin (Fintype.card F) := fun a => E ⟨a.1, Finset.mem_union_left _ a.2⟩
  let ft : ↥t.varFinset → Fin (Fintype.card F) := fun a => E ⟨a.1, Finset.mem_union_right _ a.2⟩
  let e : Identity L := ⟨Fintype.card F, s.restrictVar fs, t.restrictVar ft⟩
  have he : ∀ B ∈ K, SatisfiesIdentity B e := by
    intro B hB w
    let v' : X → B.Carrier := fun a => if ha : a ∈ F then w (E ⟨a,ha⟩) else Classical.choice B.nonempty'
    change eval B w (s.restrictVar fs) = eval B w (t.restrictVar ft)
    rw [eval_restrict B s fs w v' (by intro a; simp [fs, v', F, a.2]),
        eval_restrict B t ft w v' (by intro a; simp [ft, v', F, a.2])]
    exact h B hB v'
  let w : Fin (Fintype.card F) → A.Carrier := fun i => v (E.symm i).1
  have hw := hA e he w
  change eval A w (s.restrictVar fs) = eval A w (t.restrictVar ft) at hw
  rwa [eval_restrict A s fs w v (by intro a; simp [w,fs]),
       eval_restrict A t ft w v (by intro a; simp [w,ft])] at hw

lemma hsp_models (K : Set (AlgebraType L)) : H (S (P K)) = IdModels K := by
  classical
  apply Set.Subset.antisymm
  · intro A hA e he
    exact soundH (soundS (soundP he)) A hA
  · intro A hA
    letI : Nonempty A.Carrier := A.nonempty'
    let T : AlgebraType L := termAlg A.Carrier
    let I := {p : T.Carrier × T.Carrier // ∃ B ∈ K, ∃ v : A.Carrier → B.Carrier,
      eval B v p.1 ≠ eval B v p.2}
    have hI (i : I) := i.2
    choose B hB v hv using hI
    let f : AlgebraHom T (prodAlg B) := diagonal (fun i => evalHom (B i) (v i))
    let g : AlgebraHom T A := evalHom A id
    have hg : Surjective g := fun a => ⟨Term.var a, rfl⟩
    have hcompat (x y : T.Carrier) (hxy : toImg f x = toImg f y) : g x = g y := by
      apply models_large hA x y _ id
      intro C hC w
      by_contra hn
      let i : I := ⟨(x,y), C, hC, w, hn⟩
      exact hv i (congrFun (congrArg Subtype.val hxy) i)
    obtain ⟨k, hk⟩ := hom_desc (toImg f) g (toImg_surj f) hg hcompat
    exact ⟨img f, ⟨prodAlg B, prod_mem hB, ⟨imgIncl f⟩⟩, k, hk⟩

structure CongOK (A : AlgebraType L) (r : Set (A.Carrier × A.Carrier)) : Prop where
  eqv : Equivalence (fun a b => (a,b) ∈ r)
  compat : ∀ {n} (f : L.Functions n) (x y : Fin n → A.Carrier),
    (∀ i, (x i,y i) ∈ r) → (A.struc.funMap f x, A.struc.funMap f y) ∈ r

abbrev congSetoid {A : AlgebraType L} {r : Set (A.Carrier × A.Carrier)} (h : CongOK A r) : Setoid A.Carrier :=
  ⟨_, h.eqv⟩

abbrev qPre {A : AlgebraType L} {r : Set (A.Carrier × A.Carrier)} (h : CongOK A r) :
    L.Prestructure (congSetoid h) where
  toStructure := A.struc
  fun_equiv x y hxy := h.compat _ x y hxy
  rel_equiv := by intro n r; exact isEmptyElim r

abbrev qAlg {A : AlgebraType L} {r : Set (A.Carrier × A.Carrier)} (h : CongOK A r) : AlgebraType L :=
  letI := qPre h
  letI : Nonempty (Quotient (congSetoid h)) := A.nonempty'.map Quotient.mk''
  bundle (Quotient (congSetoid h))

abbrev qHom {A : AlgebraType L} {r : Set (A.Carrier × A.Carrier)} (h : CongOK A r) :
    AlgebraHom A (qAlg h) :=
  letI := qPre h
  homOf _ _ Quotient.mk'' (fun f x => (funMap_quotient_mk' (congSetoid h) f x).symm)

lemma qSurj {A : AlgebraType L} {r : Set (A.Carrier × A.Carrier)} (h : CongOK A r) :
    Surjective (qHom h) := Quotient.mk''_surjective

lemma qEq {A : AlgebraType L} {r : Set (A.Carrier × A.Carrier)} (h : CongOK A r) {x y : A.Carrier} :
    qHom h x = qHom h y ↔ (x,y) ∈ r :=
  ⟨Quotient.exact, @Quotient.sound A.Carrier (congSetoid h) x y⟩

lemma kerOK {A B : AlgebraType L} (f : AlgebraHom A B) : CongOK A {p | f p.1 = f p.2} where
  eqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  compat g x y h := by
    change f (A.struc.funMap g x) = f (A.struc.funMap g y)
    rw [f.map_fun, f.map_fun, show f ∘ x = f ∘ y from funext h]

lemma finite_bound {X : Type*} {c : Set (Set X)} (hne : c.Nonempty)
    (hc : IsChain (· ⊆ ·) c) {n : ℕ} (v : Fin n → X)
    (hv : ∀ j, ∃ r ∈ c, v j ∈ r) : ∃ r ∈ c, ∀ j, v j ∈ r := by
  induction n with
  | zero =>
    obtain ⟨r, hr⟩ := hne
    exact ⟨r, hr, fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨r, hr, hv'⟩ := ih (v ∘ Fin.succ) (fun j => hv j.succ)
    obtain ⟨s, hs, h0⟩ := hv 0
    rcases hc.total hr hs with hrs | hsr
    · exact ⟨s, hs, Fin.cases h0 (fun i => hrs (hv' i))⟩
    · exact ⟨r, hr, Fin.cases (hsr h0) hv'⟩

lemma maxCong (A : AlgebraType L) (p : A.Carrier × A.Carrier) (hp : p.1 ≠ p.2) :
    ∃ r : Set (A.Carrier × A.Carrier), CongOK A r ∧ p ∉ r ∧
      ∀ s : Set (A.Carrier × A.Carrier), CongOK A s → p ∉ s → r ⊆ s → s ⊆ r := by
  let C : Set (Set (A.Carrier × A.Carrier)) := {r | CongOK A r ∧ p ∉ r}
  have hC : ∀ c ⊆ C, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ C, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hchain hne
    let R : Set (A.Carrier × A.Carrier) := {q | ∃ r ∈ c, q ∈ r}
    refine ⟨R, ⟨?_, ?_⟩, fun s hs q hq => ⟨s, hs, hq⟩⟩
    · constructor
      · constructor
        · intro a
          obtain ⟨r, hr⟩ := hne
          exact ⟨r, hr, (hc hr).1.eqv.refl a⟩
        · rintro a b ⟨r, hr, hab⟩
          exact ⟨r, hr, (hc hr).1.eqv.symm hab⟩
        · rintro a b d ⟨r, hr, hab⟩ ⟨s, hs, hbd⟩
          rcases hchain.total hr hs with hrs | hsr
          · exact ⟨s, hs, (hc hs).1.eqv.trans (hrs hab) hbd⟩
          · exact ⟨r, hr, (hc hr).1.eqv.trans hab (hsr hbd)⟩
      · intro n f x y h
        obtain ⟨r, hr, hxy⟩ := finite_bound hne hchain (fun i => (x i,y i)) h
        exact ⟨r, hr, (hc hr).1.compat f x y hxy⟩
    · rintro ⟨r, hr, hp⟩
      exact (hc hr).2 hp
  let r₀ : Set (A.Carrier × A.Carrier) := {q | q.1 = q.2}
  have hr₀ : r₀ ∈ C := ⟨kerOK (Hom.id L A.Carrier), hp⟩
  obtain ⟨r, _, hr⟩ := zorn_subset_nonempty C hC r₀ hr₀
  exact ⟨r, hr.1.1, hr.1.2, fun s hs hps hrs => hr.2 ⟨hs,hps⟩ hrs⟩

lemma sepSI (A : AlgebraType L) (p : A.Carrier × A.Carrier) (hp : p.1 ≠ p.2) :
    ∃ B : AlgebraType L, IsSubdirectlyIrreducible B ∧
      ∃ f : AlgebraHom A B, Surjective f ∧ f p.1 ≠ f p.2 := by
  classical
  obtain ⟨r, hr, hpr, hmax⟩ := maxCong A p hp
  let q := qHom hr
  have hsep : q p.1 ≠ q p.2 := fun h => hpr ((qEq hr).mp h)
  refine ⟨qAlg hr, ⟨⟨⟨q p.1,q p.2,hsep⟩⟩, ?_⟩, q, qSurj hr, hsep⟩
  intro ι B f _ hj
  by_contra hn
  apply hsep (hj (funext fun i => ?_))
  by_contra hne
  let g : AlgebraHom A (B i) := (f i).comp q
  let s : Set (A.Carrier × A.Carrier) := {x | g x.1 = g x.2}
  have hsub : r ⊆ s := fun x hx => congrArg (fun z => f i z) ((qEq hr).mpr hx)
  have hle : s ⊆ r := hmax s (kerOK g) hne hsub
  apply hn
  refine ⟨i, ?_⟩
  intro x y hxy
  obtain ⟨a, rfl⟩ := qSurj hr x
  obtain ⟨b, rfl⟩ := qSurj hr y
  exact (qEq hr).mpr (hle (show (a,b) ∈ s from hxy))

lemma si_coord {K : Set (AlgebraType L)} {A : AlgebraType L}
    (hSI : IsSubdirectlyIrreducible A) (hA : A ∈ S (P (H K))) :
    ∃ B ∈ K, A ∈ S (H ({B} : Set (AlgebraType L))) := by
  obtain ⟨D, ⟨ι, C, hC, f, hf⟩, ⟨j⟩⟩ := hA
  let g : (i : ι) → AlgebraHom A (C i) := fun i => (f i).comp j.toHom
  have hg : Injective (fun a i => toImg (g i) a) := by
    intro x y h
    apply j.injective
    apply hf.1
    exact funext fun i => congrArg Subtype.val (congrFun h i)
  obtain ⟨i, hi⟩ := hSI.2 ι (fun i => img (g i)) (fun i => toImg (g i)) (fun i => toImg_surj (g i)) hg
  obtain ⟨B, hB, q, hq⟩ := hC i
  exact ⟨B, hB, C i, ⟨B, rfl, q, hq⟩,
    ⟨(imgIncl (g i)).comp (Embedding.ofInjective (f := toImg (g i)) hi)⟩⟩

lemma sp_of_sep {K : Set (AlgebraType L)} {A : AlgebraType L}
    (h : ∀ x y : A.Carrier, x ≠ y → ∃ B ∈ K, ∃ f : AlgebraHom A B, f x ≠ f y) :
    A ∈ S (P K) := by
  classical
  let I := {p : A.Carrier × A.Carrier // p.1 ≠ p.2}
  have hs (i : I) := h i.1.1 i.1.2 i.2
  choose B hB f hf using hs
  have hi : Injective (diagonal f) := by
    intro x y he
    by_contra hn
    let i : I := ⟨(x,y), hn⟩
    exact hf i (congrFun he i)
  exact ⟨prodAlg B, prod_mem hB, ⟨Embedding.ofInjective (f := diagonal f) hi⟩⟩

end OMA.S_mo_442608

open OMA.S_mo_442608

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_442608.main := by
  classical
  intro L hL V hV
  letI := hL
  obtain ⟨E, hE⟩ := hV
  constructor
  · intro h A hA hSI
    let K : Set (AlgebraType L) := {B | B ∈ V ∧ A ∉ S (H ({B} : Set (AlgebraType L)))}
    by_contra hn
    have hgen : V = H (S (P K)) := by
      rw [hsp_models]
      apply Set.Subset.antisymm
      · intro C hC e he
        by_contra hc
        exact hn ⟨e, ⟨C, hC, hc⟩, fun B hBV hbad => he B ⟨hBV,hbad⟩⟩
      · intro C hC
        apply (hE C).2
        intro e he
        exact hC e (fun B hB => (hE B).1 hB.1 e he)
    rw [h K hgen] at hA
    obtain ⟨B, hB, hb⟩ := si_coord hSI hA
    exact hB.2 hb
  · intro h K hK
    have hKV : K ⊆ V := hK.symm ▸ extensive
    apply Set.Subset.antisymm
    · intro A hA
      apply sp_of_sep
      intro x y hxy
      obtain ⟨B, hSI, q, hq, hsep⟩ := sepSI A (x,y) hxy
      have hB : B ∈ V := (hE B).2 (fun e he => sat_of_surj q hq ((hE A).1 hA e he))
      obtain ⟨e, ⟨C,hC,hce⟩, he⟩ := h B hB hSI
      have hb : ∃ D ∈ K, B ∈ S (H ({D} : Set (AlgebraType L))) := by
        by_contra hn
        apply hce
        apply soundH (soundS (soundP (K := K) ?_)) C (hK ▸ hC)
        intro D hD
        exact he D (hKV hD) (fun hd => hn ⟨D,hD,hd⟩)
      obtain ⟨D, hD, F, ⟨G, hG, r, hr⟩, ⟨j⟩⟩ := hb
      have hGD : G = D := hG
      subst G
      exact ⟨F, ⟨D, hD, r, hr⟩, j.toHom.comp q, fun hh => hsep (j.injective hh)⟩
    · intro A hA
      apply (hE A).2
      intro e he
      exact soundS (soundP (soundH (fun B hB => (hE B).1 (hKV hB) e he))) A hA
