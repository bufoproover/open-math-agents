import OMAStatements.S_mo_386516

namespace OMA.Build
open Set

abbrev Reg (P : Type) [Preorder P] := Heyting.Regular (LowerSet P)
noncomputable instance (P : Type) [Preorder P] : CompleteBooleanAlgebra (Reg P) :=
  { (inferInstance : BooleanAlgebra (Reg P)),
    (Heyting.Regular.gi (α := LowerSet P)).liftCompleteLattice with }
section
variable {P Q : Type} [Preorder P] [Preorder Q]
abbrev rv (U : LowerSet P) : Reg P := Heyting.Regular.toRegular U
abbrev holds (p : P) (a : Reg P) : Prop := p ∈ a.val
lemma mem_neg (U : LowerSet P) (p : P) : p ∈ Uᶜ ↔ ∀ q ≤ p, q ∉ U := by
  constructor
  · intro hp q hq hU
    have hh : q ∈ Uᶜ ⊓ U := ⟨(Uᶜ).lower hq hp, hU⟩
    rw [compl_inf_self] at hh
    exact hh
  · intro hp
    let V : LowerSet P := ⟨Set.Iic p, fun _ _ h h' => h.trans h'⟩
    have hd : V ⊓ U ≤ ⊥ := fun q hq => (hp q hq.1 hq.2).elim
    exact (le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr hd)) (show p ∈ V from le_rfl)
lemma mem_rv (U : LowerSet P) (p : P) : holds p (rv U) ↔ ∀ q ≤ p, ∃ r ≤ q, r ∈ U := by
  classical
  change p ∈ Uᶜᶜ ↔ _
  simp [mem_neg]
abbrev raw (p : P) : LowerSet P := ⟨Set.Iic p, fun _ _ h h' => h.trans h'⟩
abbrev cone (p : P) : Reg P := rv (raw p)
lemma cone_le (p : P) (a : Reg P) : cone p ≤ a ↔ holds p a := by
  rw [Heyting.Regular.gi.gc]
  exact ⟨fun h => h le_rfl, fun h _ h' => a.val.lower h' h⟩
lemma cone_ne (p : P) : cone p ≠ ⊥ := by
  intro h
  have hh := (cone_le p (cone p)).mp le_rfl
  rw [h] at hh
  exact hh
lemma below (a : Reg P) (ha : a ≠ ⊥) : ∃ p, cone p ≤ a := by
  classical
  by_contra! h
  apply ha
  apply le_antisymm _ bot_le
  intro p hp
  exact (h p ((cone_le p a).mpr hp)).elim
lemma cone_anti (p q : P) (h : q ≤ p) : cone q ≤ cone p :=
  Heyting.Regular.toRegular.monotone (fun _ h' => h'.trans h)
lemma cone_disj (p q : P) (h : ¬ ∃ r, r ≤ p ∧ r ≤ q) : Disjoint (cone p) (cone q) := by
  apply disjoint_iff_inf_le.mpr
  intro u hu
  have hp : holds u (cone p) := hu.1
  have hq : holds u (cone q) := hu.2
  obtain ⟨v,hv,hvp⟩ := (mem_rv (raw p) u).mp hp u le_rfl
  obtain ⟨w,hw,hwq⟩ := (mem_rv (raw q) u).mp hq v hv
  exact (h ⟨w,hw.trans hvp,hwq⟩).elim
lemma reg_atomless (hs : ∀ p : P, ∃ q ≤ p, ∃ r ≤ p, ¬ ∃ s, s ≤ q ∧ s ≤ r) (a : Reg P) : ¬ IsAtom a := by
  intro ha
  obtain ⟨p,hp⟩ := below a ha.1
  obtain ⟨q,hq,r,hr,hqr⟩ := hs p
  have he : a ≤ cone q := by
    by_contra h
    exact cone_ne q (ha.2 _ (lt_of_le_not_ge ((cone_anti _ _ hq).trans hp) h))
  exact cone_ne r ((cone_disj q r hqr).eq_bot_of_ge ((cone_anti _ _ hr).trans (hp.trans he)))
variable (π : Q →o P)
abbrev Lifts : Prop := ∀ q p, p ≤ π q → ∃ r ≤ q, π r = p
abbrev pull (U : LowerSet P) : LowerSet Q := ⟨π ⁻¹' U, fun _ _ h h' => U.lower (π.monotone h) h'⟩
lemma pull_rv (lift : Lifts π) (U : LowerSet P) (q : Q) : holds q (rv (pull π U)) ↔ holds (π q) (rv U) := by
  rw [mem_rv, mem_rv]
  constructor
  · intro h p hp
    obtain ⟨r,hr,he⟩ := lift q p hp
    obtain ⟨s,hs,hU⟩ := h r hr
    exact ⟨π s, he ▸ π.monotone hs,hU⟩
  · intro h r hr
    obtain ⟨p,hp,hU⟩ := h (π r) (π.monotone hr)
    obtain ⟨s,hs,he⟩ := lift r p hp
    exact ⟨s,hs,show π s ∈ U from he.symm ▸ hU⟩
noncomputable def emb (a : Reg P) : Reg Q := rv (pull π a.val)
lemma emb_mem (lift : Lifts π) (a : Reg P) (q : Q) : holds q (emb π a) ↔ holds (π q) a := by
  unfold emb
  rw [pull_rv π lift]
  change holds (π q) (Heyting.Regular.toRegular (a : LowerSet P)) ↔ _
  rw [Heyting.Regular.toRegular_coe]
lemma emb_cone (lift : Lifts π) (p : P) : emb π (cone p) = rv (pull π (raw p)) := by
  apply Heyting.Regular.coe_injective
  apply SetLike.ext
  intro q
  exact (emb_mem π lift _ _).trans (pull_rv π lift _ _).symm
lemma emb_cones (lift : Lifts π) (q : Q) : cone q ≤ emb π (cone (π q)) :=
  (cone_le _ _).mpr ((emb_mem π lift _ _).mpr ((cone_le _ _).mp le_rfl))
lemma setsup {X : Type} [Preorder X] (T : Set (LowerSet X)) (r : X) : r ∈ sSup T ↔ ∃ t ∈ T, r ∈ t := by
  change r ∈ ⋃ t ∈ T, (t : Set X) ↔ _
  simp
lemma emb_sSup (lift : Lifts π) (s : Set (Reg P)) : emb π (sSup s) = sSup (emb π '' s) := by
  have aux {X : Type} [Preorder X] (T : Set (Reg X)) : sSup T = rv (sSup (Heyting.Regular.val '' T)) := rfl
  apply Heyting.Regular.coe_injective
  apply SetLike.ext
  intro q
  change holds q (emb π (sSup s)) ↔ holds q (sSup (emb π '' s))
  rw [emb_mem π lift, aux s, aux (emb π '' s), ← pull_rv π lift]
  have he : pull π (sSup (Heyting.Regular.val '' s)) = sSup (Heyting.Regular.val '' (emb π '' s)) := by
    apply SetLike.ext
    intro r
    change π r ∈ sSup (Heyting.Regular.val '' s) ↔ r ∈ sSup (Heyting.Regular.val '' (emb π '' s))
    simp only [setsup, Set.mem_image]
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,hm⟩
      exact ⟨_,⟨_,⟨a,ha,rfl⟩,rfl⟩,(emb_mem π lift a r).mpr hm⟩
    · rintro ⟨_,⟨_,⟨a,ha,rfl⟩,rfl⟩,hm⟩
      exact ⟨_,⟨a,ha,rfl⟩,(emb_mem π lift a r).mp hm⟩
  rw [he]
noncomputable def hom (lift : Lifts π) : BoundedLatticeHom (Reg P) (Reg Q) where
  toFun := emb π
  map_sup' := by intro a b; simpa [Set.image_insert_eq] using emb_sSup π lift ({a,b} : Set (Reg P))
  map_inf' := by
    intro a b
    apply Heyting.Regular.coe_injective
    apply SetLike.ext
    intro q
    change holds q (emb π (a ⊓ b)) ↔ holds q (emb π a ⊓ emb π b)
    rw [emb_mem π lift]
    change (holds (π q) a ∧ holds (π q) b) ↔ (holds q (emb π a) ∧ holds q (emb π b))
    rw [emb_mem π lift, emb_mem π lift]
  map_bot' := by simpa using emb_sSup π lift (∅ : Set (Reg P))
  map_top' := by
    apply le_antisymm le_top
    intro q _
    exact (emb_mem π lift _ _).mpr (Set.mem_univ _)
lemma emb_inj (lift : Lifts π) (hs : Function.Surjective π) : Function.Injective (emb π) := by
  intro a b he
  apply Heyting.Regular.coe_injective
  apply SetLike.ext
  intro p
  obtain ⟨q,rfl⟩ := hs p
  change holds (π q) a ↔ holds (π q) b
  rw [← emb_mem π lift a, ← emb_mem π lift b, he]
lemma extract (a : Reg Q) (ha : a ≠ ⊥) (U : LowerSet Q) (h : a ≤ rv U) : ∃ u ∈ U, cone u ≤ a := by
  obtain ⟨p,hp⟩ := below a ha
  obtain ⟨u,hu,hm⟩ := (mem_rv U p).mp ((cone_le _ _).mp (hp.trans h)) p le_rfl
  exact ⟨u,hm,(cone_anti _ _ hu).trans hp⟩
lemma extract_base (lift : Lifts π) (a : Reg Q) (ha : a ≠ ⊥) (p : P) (h : a ≤ emb π (cone p)) : ∃ u, π u ≤ p ∧ cone u ≤ a := by
  rw [emb_cone π lift] at h
  exact extract a ha (pull π (raw p)) h
lemma transfer (lift : Lifts π) (e : Reg Q ≃o Reg Q) (hf : ∀ a, e (emb π a) = emb π a)
    (u v : Q) (h : cone u ≤ e (cone v)) : ∃ v' ≤ v, π v' ≤ π u ∧ cone v' ≤ e.symm (cone u) := by
  have hn : e.symm (cone u) ≠ ⊥ := by
    intro he
    apply cone_ne u
    rw [← e.apply_symm_apply (cone u), he, e.map_bot]
  have hbase : e.symm (cone u) ≤ emb π (cone (π u)) := by
    rw [← e.le_iff_le, e.apply_symm_apply, hf]
    exact emb_cones π lift u
  have hcone : e.symm (cone u) ≤ cone v := by
    rw [← e.le_iff_le, e.apply_symm_apply]
    exact h
  obtain ⟨t,ht,hca⟩ := extract_base π lift _ hn _ hbase
  obtain ⟨w,hw,hws⟩ := (mem_rv (raw v) t).mp ((cone_le _ _).mp (hca.trans hcone)) t le_rfl
  exact ⟨w,hws,(π.monotone hw).trans ht,(cone_anti _ _ hw).trans hca⟩
lemma displace (e : Reg Q ≃o Reg Q) (he : e ≠ OrderIso.refl _) :
    ∃ a b, Disjoint a b ∧ a ⊓ e b ≠ ⊥ := by
  classical
  by_contra! hn
  have hh (x : Reg Q) : e x ≤ x :=
    disjoint_compl_left_iff.mp (disjoint_iff_inf_le.mpr (hn xᶜ x disjoint_compl_left).le)
  apply he
  apply OrderIso.ext
  funext x
  change e x = x
  apply (hh x).antisymm
  have htop : (⊤ : Reg Q) ≤ e x ⊔ xᶜ := by
    calc
      ⊤ = e x ⊔ e xᶜ := by rw [← e.map_sup, sup_compl_eq_top, e.map_top]
      _ ≤ e x ⊔ xᶜ := sup_le_sup_left (hh xᶜ) _
  simpa only [compl_compl] using (codisjoint_iff_compl_le_left.mp (codisjoint_iff_le_sup.mpr htop))
end

/- A base condition constrains the allowed assignments on a countable domain.
A marked condition also picks one assignment on that domain. -/
abbrev Idx := ℝ
abbrev Node := Idx → Bool
abbrev Agree (D : Set Idx) (x y : Node) : Prop := ∀ i ∈ D, x i = y i
structure Base where
  dom : Set Idx
  cnt : dom.Countable
  allowed : Set Node
  inhabited : allowed.Nonempty
  local' : ∀ {x y}, Agree dom x y → x ∈ allowed → y ∈ allowed
instance : Preorder Base where
  le q p := p.dom ⊆ q.dom ∧ q.allowed ⊆ p.allowed ∧ ∀ x ∈ p.allowed, ∃ y ∈ q.allowed, Agree p.dom y x
  le_refl p := ⟨Subset.rfl, Subset.rfl, fun x hx => ⟨x,hx,fun _ _ => rfl⟩⟩
  le_trans a b c hab hbc := by
    refine ⟨hbc.1.trans hab.1, hab.2.1.trans hbc.2.1, ?_⟩
    intro x hx
    obtain ⟨y,hy,hey⟩ := hbc.2.2 x hx
    obtain ⟨z,hz,hez⟩ := hab.2.2 y hy
    exact ⟨z,hz,fun i hi => (hez i (hbc.1 hi)).trans (hey i hi)⟩
structure Mark where
  base : Base
  node : Node
  mem : node ∈ base.allowed
instance : Preorder Mark where
  le q p := q.base ≤ p.base ∧ Agree p.base.dom q.node p.node
  le_refl _ := ⟨le_rfl,fun _ _ => rfl⟩
  le_trans a b c hab hbc := ⟨hab.1.trans hbc.1,fun i hi => (hab.2 i (hbc.1.1 hi)).trans (hbc.2 i hi)⟩
abbrev proj : Mark →o Base := ⟨Mark.base, fun _ _ h => h.1⟩
lemma proj_lift : Lifts proj := by
  intro q p hp
  obtain ⟨y,hy,he⟩ := hp.2.2 q.node q.mem
  exact ⟨⟨p,y,hy⟩,⟨hp,he⟩,rfl⟩
lemma proj_surj : Function.Surjective proj := fun p => by
  obtain ⟨x,hx⟩ := p.inhabited
  exact ⟨⟨p,x,hx⟩,rfl⟩
lemma fresh (p : Base) : ∃ i, i ∉ p.dom := by
  classical
  by_contra! h
  exact Set.not_countable_univ (α := Idx) (p.cnt.mono (fun i _ => h i))
noncomputable def upd (x : Node) (i : Idx) (b : Bool) : Node := by
  classical
  exact Function.update x i b
@[local simp] lemma upd_same (x : Node) (i : Idx) (b : Bool) : upd x i b i = b := by classical simp [upd]
lemma upd_agree (x : Node) (p : Base) (i : Idx) (hi : i ∉ p.dom) (b : Bool) : Agree p.dom (upd x i b) x := by
  classical
  intro j hj
  exact Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
def stretch (p : Base) (i : Idx) : Base :=
  ⟨insert i p.dom, p.cnt.insert i, p.allowed, p.inhabited, fun h hx => p.local' (fun j hj => h j (mem_insert_of_mem i hj)) hx⟩
lemma stretch_le (p : Base) (i : Idx) : stretch p i ≤ p :=
  ⟨subset_insert _ _, Subset.rfl, fun x hx => ⟨x,hx,fun _ _ => rfl⟩⟩
def stretchM (q : Mark) (i : Idx) : Mark := ⟨stretch q.base i,q.node,q.mem⟩
lemma stretchM_le (q : Mark) (i : Idx) : stretchM q i ≤ q := ⟨stretch_le _ _,fun _ _ => rfl⟩
lemma mark_incomp {q r : Mark} {i : Idx} (hq : i ∈ q.base.dom) (hr : i ∈ r.base.dom)
    (hne : q.node i ≠ r.node i) : ¬ ∃ t, t ≤ q ∧ t ≤ r := by
  rintro ⟨t,htq,htr⟩
  exact hne ((htq.2 i hq).symm.trans (htr.2 i hr))
noncomputable def pin (p : Base) (i : Idx) (hi : i ∉ p.dom) (b : Bool) : Base where
  dom := insert i p.dom
  cnt := p.cnt.insert i
  allowed := {x | x ∈ p.allowed ∧ x i = b}
  inhabited := by
    obtain ⟨x,hx⟩ := p.inhabited
    exact ⟨upd x i b, p.local' (fun j hj => (upd_agree x p i hi b j hj).symm) hx, upd_same _ _ _⟩
  local' := fun h hx => ⟨p.local' (fun j hj => h j (mem_insert_of_mem i hj)) hx.1,
    (h i (mem_insert i _)).symm.trans hx.2⟩
lemma pin_le (p : Base) (i : Idx) (hi : i ∉ p.dom) (b : Bool) : pin p i hi b ≤ p := by
  refine ⟨subset_insert _ _,fun _ hx => hx.1, fun x hx => ?_⟩
  exact ⟨upd x i b, ⟨p.local' (fun j hj => (upd_agree x p i hi b j hj).symm) hx, upd_same _ _ _⟩, upd_agree x p i hi b⟩
lemma base_split (p : Base) : ∃ q ≤ p, ∃ r ≤ p, ¬ ∃ s, s ≤ q ∧ s ≤ r := by
  obtain ⟨i,hi⟩ := fresh p
  refine ⟨pin p i hi true,pin_le _ _ _ _,pin p i hi false,pin_le _ _ _ _,?_⟩
  rintro ⟨s,hs,ht⟩
  obtain ⟨x,hx⟩ := s.inhabited
  exact Bool.noConfusion (((hs.2.1 hx).2 : x i = true).symm.trans ((ht.2.1 hx).2 : x i = false))
lemma mark_split (q : Mark) : ∃ u ≤ q, ∃ v ≤ q, u.base = v.base ∧ ¬ ∃ s, s ≤ u ∧ s ≤ v := by
  obtain ⟨i,hi⟩ := fresh q.base
  let f (b : Bool) : Mark := ⟨stretch q.base i,upd q.node i b,
    q.base.local' (fun j hj => (upd_agree q.node q.base i hi b j hj).symm) q.mem⟩
  refine ⟨f true,⟨stretch_le _ _,upd_agree _ _ _ hi _⟩,f false,⟨stretch_le _ _,upd_agree _ _ _ hi _⟩, rfl, ?_⟩
  exact mark_incomp (mem_insert i _) (mem_insert i _) (by simp [f])
def root : Base := ⟨∅,countable_empty,univ,⟨fun _ => false,mem_univ _⟩,fun _ _ => mem_univ _⟩
def rootM : Mark := ⟨root,fun _ => false,mem_univ _⟩
lemma not_surj : ¬ Function.Surjective (emb proj) := by
  intro h
  obtain ⟨u,_,v,_,he,hd⟩ := mark_split rootM
  obtain ⟨a,ha⟩ := h (cone u)
  have hu : holds u (emb proj a) := (cone_le _ _).mp ha.ge
  have hb := (emb_mem proj proj_lift _ _).mp hu
  change holds u.base a at hb
  rw [he] at hb
  have hv : holds v (emb proj a) := (emb_mem proj proj_lift _ _).mpr hb
  rw [ha] at hv
  exact cone_ne v ((cone_disj u v hd).eq_bot_of_ge ((cone_le _ _).mpr hv))

lemma glue (D : ℕ → Set Idx) (x : ℕ → Node)
    (h : ∀ n m, n ≤ m → Agree (D n) (x m) (x n)) : ∃ z, ∀ n, Agree (D n) z (x n) := by
  classical
  let z (i : Idx) : Bool := if he : ∃ n, i ∈ D n then x (Classical.choose he) i else false
  refine ⟨z,fun n i hi => ?_⟩
  let he : ∃ n, i ∈ D n := ⟨n,hi⟩
  change z i = x n i
  rw [show z i = x (Classical.choose he) i from dif_pos he]
  rcases le_total n (Classical.choose he) with hh|hh
  · exact h _ _ hh i hi
  · exact (h _ _ hh i (Classical.choose_spec he)).symm
lemma thread (F : ℕ → Base) (hF : Antitone F) (n : ℕ) (x : Node) (hx : x ∈ (F n).allowed) :
    ∃ z, (∀ j, z ∈ (F j).allowed) ∧ Agree (F n).dom z x := by
  classical
  have step (k : ℕ) (y : {y // y ∈ (F (n+k)).allowed}) :
      ∃ w : {w // w ∈ (F (n+(k+1))).allowed}, Agree (F (n+k)).dom w.val y.val := by
    obtain ⟨w,hw,he⟩ := (hF (show n+k ≤ n+(k+1) by omega)).2.2 y.val y.property
    exact ⟨⟨w,hw⟩,he⟩
  let seq : ∀ k, {y // y ∈ (F (n+k)).allowed} :=
    Nat.rec ⟨x,hx⟩ (fun k y => Classical.choose (step k y))
  have hs (k : ℕ) : Agree (F (n+k)).dom (seq (k+1)).val (seq k).val := Classical.choose_spec (step k (seq k))
  have hc (a b : ℕ) (hab : a ≤ b) : Agree (F (n+a)).dom (seq b).val (seq a).val := by
    induction b, hab using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ k hk ih =>
      intro i hi
      exact (hs k i ((hF (show n+a ≤ n+k by omega)).1 hi)).trans (ih i hi)
  obtain ⟨z,hz⟩ := glue (fun k => (F (n+k)).dom) (fun k => (seq k).val) hc
  have hz' (k : ℕ) : z ∈ (F (n+k)).allowed :=
    (F (n+k)).local' (fun i hi => (hz k i hi).symm) (seq k).property
  refine ⟨z, fun j => ?_, hz 0⟩
  by_cases hj : j ≤ n
  · exact (hF hj).2.1 (hz' 0)
  · exact (show n + (j - n) = j by omega) ▸ hz' (j-n)

/- Fuse the two chains of marked assignments, keeping the first and excluding
   the second. The fresh coordinate at each step preserves every old option. -/
lemma fusion (q r : ℕ → Mark) (hq : Antitone q) (hr : Antitone r)
    (hqr : ∀ n, (q n).base ≤ (r n).base) (hrq : ∀ n, (r (n+1)).base ≤ (q n).base)
    (hg : ∀ n, ∃ i ∉ (q n).base.dom, (q (n+1)).base ≤ stretch (q n).base i)
    (hd : ∃ i ∈ (r 0).base.dom, (q 0).node i ≠ (r 0).node i) :
    ∃ t : Mark, (∀ n, t ≤ q n) ∧
      (∀ u ≤ t.base, ∀ x ∈ u.allowed, ∃ n i, i ∈ (r n).base.dom ∧ i ∈ u.dom ∧ x i ≠ (r n).node i) := by
  classical
  obtain ⟨v,hv⟩ := glue (fun n => (r n).base.dom) (fun n => (r n).node) (fun n m h => (hr h).2)
  obtain ⟨w,hw⟩ := glue (fun n => (q n).base.dom) (fun n => (q n).node) (fun n m h => (hq h).2)
  let D := ⋃ n, (q n).base.dom
  have hD : D = ⋃ n, (r n).base.dom := by
    ext i
    simp only [D, mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨n+1,(hrq n).1 hn⟩
    · rintro ⟨n,hn⟩
      exact ⟨n,(hqr n).1 hn⟩
  let S : Set Node := {x | (∀ n, x ∈ (q n).base.allowed) ∧ ¬ Agree D x v}
  have hwS : w ∈ S := by
    refine ⟨fun n => (q n).base.local' (fun i hi => (hw n i hi).symm) (q n).mem, ?_⟩
    intro he
    obtain ⟨i,hi,hne⟩ := hd
    have hi' : i ∈ (q 0).base.dom := (hqr 0).1 hi
    exact hne ((hw 0 i hi').symm.trans ((he i (mem_iUnion.mpr ⟨0,hi'⟩)).trans (hv 0 i hi)))
  let p : Base := ⟨D, countable_iUnion (fun n => (q n).base.cnt), S, ⟨w,hwS⟩, by
    intro x y he hx
    refine ⟨fun n => (q n).base.local' (fun i hi => he i (mem_iUnion.mpr ⟨n,hi⟩)) (hx.1 n), ?_⟩
    exact fun hh => hx.2 (fun i hi => (he i hi).trans (hh i hi))⟩
  have hp (n : ℕ) : p ≤ (q n).base := by
    refine ⟨fun i hi => mem_iUnion.mpr ⟨n,hi⟩,fun x hx => hx.1 n, ?_⟩
    intro x hx
    obtain ⟨i,hi,hs⟩ := hg n
    let y := upd x i (!(v i))
    have hy : y ∈ (stretch (q n).base i).allowed :=
      (q n).base.local' (fun j hj => (upd_agree x (q n).base i hi _ j hj).symm) hx
    obtain ⟨a,ha,he⟩ := hs.2.2 y hy
    obtain ⟨z,hz,hza⟩ := thread (fun n => (q n).base) (fun _ _ h => (hq h).1) (n+1) a ha
    have hzi : Agree (stretch (q n).base i).dom z y :=
      fun j hj => (hza j (hs.1 hj)).trans (he j hj)
    refine ⟨z,⟨hz,?_⟩, fun j hj => (hzi j (mem_insert_of_mem i hj)).trans (upd_agree x (q n).base i hi _ j hj)⟩
    intro h
    have hi' : i ∈ (stretch (q n).base i).dom := mem_insert i _
    have heq := (hzi i hi').symm.trans (h i (mem_iUnion.mpr ⟨n+1,hs.1 hi'⟩))
    change upd x i (!(v i)) i = v i at heq
    rw [upd_same] at heq
    cases hvi : v i <;> simp [hvi] at heq
  refine ⟨⟨p,w,hwS⟩, fun n => ⟨hp n, hw n⟩, ?_⟩
  intro u hu x hx
  have h : ¬ Agree D x v := (hu.2.1 hx).2
  obtain ⟨i,hi,hne⟩ : ∃ i ∈ D, x i ≠ v i := by
    by_contra! hh
    exact h hh
  have hi' := hi
  rw [hD] at hi'
  obtain ⟨n,hn⟩ := mem_iUnion.mp hi'
  exact ⟨n,i,hn,hu.1 hi,fun he => hne (he.trans (hv n i hn).symm)⟩

structure Link (e : Reg Mark ≃o Reg Mark) where
  q : Mark
  r : Mark
  base_le : q.base ≤ r.base
  linked : cone q ≤ e (cone r)
lemma advance (e : Reg Mark ≃o Reg Mark) (hf : ∀ a, e (emb proj a) = emb proj a) (l : Link e) :
    ∃ l' : Link e, l'.q ≤ l.q ∧ l'.r ≤ l.r ∧ l'.r.base ≤ l.q.base ∧
      ∃ i ∉ l.q.base.dom, l'.q.base ≤ stretch l.q.base i := by
  obtain ⟨i,hi⟩ := fresh l.q.base
  let t := stretchM l.q i
  have ht : t ≤ l.q := stretchM_le _ _
  obtain ⟨r,hr,hbr,hcr⟩ := transfer proj proj_lift e hf t l.r ((cone_anti _ _ ht).trans l.linked)
  have hf' (a : Reg Base) : e.symm (emb proj a) = emb proj a := e.injective (by rw [e.apply_symm_apply,hf])
  obtain ⟨q,hq,hbq,hcq⟩ := transfer proj proj_lift e.symm hf' r t hcr
  exact ⟨⟨q,r,hbq,hcq⟩, hq.trans ht, hr, hbr.trans ht.1, i, hi, hq.1⟩
lemma rigid (e : Reg Mark ≃o Reg Mark) (hf : ∀ a, e (emb proj a) = emb proj a) : e = OrderIso.refl _ := by
  classical
  by_contra he
  obtain ⟨a,b,hab,hn⟩ := displace e he
  have hnb : e.symm (a ⊓ e b) ≠ ⊥ := by
    intro h
    apply hn
    rw [← e.apply_symm_apply (a ⊓ e b), h, e.map_bot]
  have heb : e.symm (a ⊓ e b) ≤ b := by
    rw [← e.le_iff_le, e.apply_symm_apply]
    exact inf_le_right
  obtain ⟨r,hr⟩ := below _ hnb
  have hc : e (cone r) ≤ a ⊓ e b := by
    have h := e.monotone hr
    rwa [e.apply_symm_apply] at h
  have hne : e (cone r) ≠ ⊥ := fun h => cone_ne r (e.injective (h.trans e.map_bot.symm))
  have hb : e (cone r) ≤ emb proj (cone r.base) := by
    rw [← hf (cone r.base)]
    exact e.monotone (emb_cones proj proj_lift r)
  obtain ⟨q,hq,hcq⟩ := extract_base proj proj_lift _ hne r.base hb
  let init : Link e := ⟨q,r,hq,hcq⟩
  have hd : ∃ i ∈ r.base.dom, q.node i ≠ r.node i := by
    by_contra! h
    have hqr : q ≤ r := ⟨hq,h⟩
    exact cone_ne q (le_bot_iff.mp ((le_inf (hcq.trans (hc.trans inf_le_left))
      ((cone_anti _ _ hqr).trans (hr.trans heb))).trans hab.le_bot))
  choose next hs using advance e hf
  let L : ℕ → Link e := Nat.rec init (fun _ x => next x)
  have hs' (n : ℕ) : (L (n+1)).q ≤ (L n).q ∧ (L (n+1)).r ≤ (L n).r ∧
      (L (n+1)).r.base ≤ (L n).q.base ∧ ∃ i ∉ (L n).q.base.dom, (L (n+1)).q.base ≤ stretch (L n).q.base i := hs (L n)
  obtain ⟨t,ht,hex⟩ := fusion (fun n => (L n).q) (fun n => (L n).r)
    (antitone_nat_of_succ_le fun n => (hs' n).1)
    (antitone_nat_of_succ_le fun n => (hs' n).2.1)
    (fun n => (L n).base_le) (fun n => (hs' n).2.2.1) (fun n => (hs' n).2.2.2) hd
  have hn' : e.symm (cone t) ≠ ⊥ := fun h => cone_ne t (e.symm.injective (h.trans e.symm.map_bot.symm))
  have hbase : e.symm (cone t) ≤ emb proj (cone t.base) := by
    rw [← e.le_iff_le, e.apply_symm_apply, hf]
    exact emb_cones proj proj_lift t
  obtain ⟨u,hu,hcu⟩ := extract_base proj proj_lift _ hn' t.base hbase
  obtain ⟨n,i,hi,hi',hd'⟩ := hex u.base hu u.node u.mem
  have hlast : cone u ≤ cone (L n).r := by
    rw [← e.le_iff_le]
    have hh := e.monotone hcu
    rw [e.apply_symm_apply] at hh
    exact hh.trans ((cone_anti _ _ (ht n)).trans (L n).linked)
  exact cone_ne u ((cone_disj _ _ (mark_incomp hi' hi hd')).symm.eq_bot_of_ge hlast)

section
variable {A B : Type} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
def double (f : BoundedLatticeHom A B) : BoundedLatticeHom (A × A) (B × B) where
  toFun a := (f a.1, f a.2)
  map_sup' _ _ := Prod.ext (map_sup f _ _) (map_sup f _ _)
  map_inf' _ _ := Prod.ext (map_inf f _ _) (map_inf f _ _)
  map_bot' := Prod.ext (map_bot f) (map_bot f)
  map_top' := Prod.ext (map_top f) (map_top f)
lemma double_sSup (f : BoundedLatticeHom A B) (h : ∀ s : Set A, f (sSup s) = sSup (f '' s)) (s : Set (A × A)) :
    double f (sSup s) = sSup (double f '' s) := by
  apply Prod.ext
  · change f (sSup (Prod.fst '' s)) = sSup (Prod.fst '' (double f '' s))
    rw [h, image_image, image_image]
    rfl
  · change f (sSup (Prod.snd '' s)) = sSup (Prod.snd '' (double f '' s))
    rw [h, image_image, image_image]
    rfl
lemma first_fix (f : BoundedLatticeHom A B)
    (h : ∀ e : B ≃o B, (∀ a, e (f a) = f a) → e = OrderIso.refl B)
    (e : B × B ≃o B × B) (he : ∀ a, e (double f a) = double f a) (b : B) : e (b, ⊥) = (b, ⊥) := by
  have ht : e (⊤,⊥) = (⊤,⊥) := by simpa [double] using he (⊤,⊥)
  have hts : e.symm (⊤,⊥) = (⊤,⊥) := e.injective (by rw [e.apply_symm_apply,ht])
  have aux (k : B × B ≃o B × B) (hk : k (⊤,⊥) = (⊤,⊥)) (z : B) : (k (z,⊥)).2 = ⊥ := by
    have hm := k.monotone (show (z,(⊥ : B)) ≤ (⊤,⊥) from ⟨le_top, le_rfl⟩)
    rw [hk] at hm
    exact le_bot_iff.mp hm.2
  have hh (z : B) : e (z,⊥) = ((e (z,⊥)).1,⊥) := Prod.ext rfl (aux e ht z)
  have hs (z : B) : e.symm (z,⊥) = ((e.symm (z,⊥)).1,⊥) := Prod.ext rfl (aux e.symm hts z)
  let k : B ≃o B :=
    { toFun := fun z => (e (z,⊥)).1
      invFun := fun z => (e.symm (z,⊥)).1
      left_inv := fun z => by
        change (e.symm ((e (z,⊥)).1,⊥)).1 = z
        rw [← hh, e.symm_apply_apply]
      right_inv := fun z => by
        change (e ((e.symm (z,⊥)).1,⊥)).1 = z
        rw [← hs, e.apply_symm_apply]
      map_rel_iff' := by
        intro z w
        change (e (z,⊥)).1 ≤ (e (w,⊥)).1 ↔ z ≤ w
        constructor
        · intro hz
          have j : e (z,⊥) ≤ e (w,⊥) := ⟨hz, by rw [aux e ht, aux e ht]⟩
          exact (e.le_iff_le.mp j).1
        · intro hz
          exact (e.monotone (show (z,(⊥ : B)) ≤ (w,⊥) from ⟨hz,le_rfl⟩)).1 }
  have hk : k = OrderIso.refl B := by
    apply h
    intro a
    have j : e (f a,⊥) = (f a,⊥) := by simpa [double] using he (a,⊥)
    exact congrArg Prod.fst j
  have kb : (e (b,⊥)).1 = b := congrArg (fun g : B ≃o B => g b) hk
  exact Prod.ext kb (aux e ht b)
lemma double_rigid (f : BoundedLatticeHom A B)
    (h : ∀ e : B ≃o B, (∀ a, e (f a) = f a) → e = OrderIso.refl B)
    (e : B × B ≃o B × B) (he : ∀ a, e (double f a) = double f a) : e = OrderIso.refl _ := by
  have hr (b : B) : e (⊥,b) = (⊥,b) := by
    let sw : B × B ≃o B × B := OrderIso.prodComm
    let k := sw.trans (e.trans sw)
    have hk (a : A × A) : k (double f a) = double f a := by
      change Prod.swap (e (double f (a.2,a.1))) = (f a.1,f a.2)
      rw [he]
      rfl
    exact congrArg Prod.swap (first_fix f h k hk b)
  apply OrderIso.ext
  funext z
  change e z = z
  have hz : (z.1, (⊥ : B)) ⊔ (⊥, z.2) = z := by ext <;> simp
  calc
    e z = e ((z.1,⊥) ⊔ (⊥,z.2)) := congrArg e hz.symm
    _ = (z.1,⊥) ⊔ (⊥,z.2) := by rw [e.map_sup,first_fix f h e he,hr]
    _ = z := hz
end
lemma product_atoms {A : Type} [CompleteBooleanAlgebra A] (h : ∀ a : A, ¬ IsAtom a) (a : A × A) : ¬ IsAtom a := by
  classical
  have sm (x : A) (hx : x ≠ ⊥) : ∃ z < x, z ≠ ⊥ := by
    by_contra! hh
    exact h x ⟨hx,hh⟩
  obtain ⟨x,y⟩ := a
  intro ha
  by_cases hx : x = ⊥
  · have hy : y ≠ ⊥ := fun he => ha.1 (Prod.ext hx he)
    obtain ⟨z,hz,hzb⟩ := sm y hy
    have hh : ((⊥ : A),z) < (x,y) := lt_of_le_not_ge ⟨bot_le,hz.le⟩ (fun hh => hz.not_ge hh.2)
    exact hzb (congrArg Prod.snd (ha.2 _ hh))
  · obtain ⟨z,hz,hzb⟩ := sm x hx
    have hh : (z,(⊥ : A)) < (x,y) := lt_of_le_not_ge ⟨hz.le,bot_le⟩ (fun hh => hz.not_ge hh.1)
    exact hzb (congrArg Prod.fst (ha.2 _ hh))
lemma product_nonrigid {A : Type} [CompleteBooleanAlgebra A] (h : (⊤ : A) ≠ ⊥) :
    ∃ e : A × A ≃o A × A, e ≠ OrderIso.refl _ := by
  refine ⟨OrderIso.prodComm, fun he => h ?_⟩
  exact (congrArg (fun g : A × A ≃o A × A => (g (⊤,⊥)).1) he).symm

universe u v
structure Rise (A : Type) : Type u where
  down : A
def downEq (A : Type) : Rise.{u} A ≃ A where
  toFun := Rise.down
  invFun := Rise.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
noncomputable instance liftAlg (A : Type) [CompleteBooleanAlgebra A] : CompleteBooleanAlgebra (Rise.{u} A) := (downEq A).completeBooleanAlgebra
section
variable {A B : Type} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
def lower : Rise.{u} A ≃o A := { downEq A with map_rel_iff' := Iff.rfl }
def liftHom (f : BoundedLatticeHom A B) : BoundedLatticeHom (Rise.{u} A) (Rise.{v} B) where
  toFun a := ⟨f a.down⟩
  map_sup' a b := congrArg Rise.mk (map_sup f a.down b.down)
  map_inf' a b := congrArg Rise.mk (map_inf f a.down b.down)
  map_bot' := congrArg Rise.mk (map_bot f)
  map_top' := congrArg Rise.mk (map_top f)
lemma liftSup (f : BoundedLatticeHom A B) (h : ∀ s : Set A, f (sSup s) = sSup (f '' s)) (s : Set (Rise.{u} A)) :
    liftHom.{u,v} f (sSup s) = sSup (liftHom.{u,v} f '' s) := by
  apply (lower.{v} (A := B)).injective
  change f (lower.{u} (sSup s)) = lower.{v} (sSup (liftHom.{u,v} f '' s))
  rw [OrderIso.map_sSup, ← sSup_image, h, OrderIso.map_sSup, ← sSup_image, image_image, image_image]
  rfl
lemma liftAtoms (h : ∀ a : A, ¬ IsAtom a) (x : Rise.{u} A) : ¬ IsAtom x := by
  intro ha
  apply h x.down
  refine ⟨fun he => ha.1 ((downEq A).injective he), fun y hy => ?_⟩
  exact congrArg Rise.down (ha.2 (Rise.mk y) hy)
lemma liftNonrigid (h : ∃ e : A ≃o A, e ≠ OrderIso.refl _) : ∃ e : Rise.{u} A ≃o Rise.{u} A, e ≠ OrderIso.refl _ := by
  obtain ⟨e,he⟩ := h
  refine ⟨lower.{u}.trans (e.trans lower.{u}.symm), fun hh => he ?_⟩
  apply OrderIso.ext
  funext a
  exact congrArg (fun g : Rise.{u} A ≃o Rise.{u} A => (g (Rise.mk a)).down) hh
lemma liftRigid (f : BoundedLatticeHom A B)
    (h : ∀ e : B ≃o B, (∀ a, e (f a) = f a) → e = OrderIso.refl B)
    (e : Rise.{v} B ≃o Rise.{v} B) (he : ∀ a, e (liftHom.{u,v} f a) = liftHom.{u,v} f a) :
    e = OrderIso.refl _ := by
  let k := lower.{v}.symm.trans (e.trans lower.{v})
  have hk : k = OrderIso.refl B := h k (fun a => congrArg Rise.down (he (Rise.mk a)))
  apply OrderIso.ext
  funext x
  exact (downEq B).injective (congrArg (fun g : B ≃o B => g x.down) hk)
end
end OMA.Build

open OMA.Build in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_386516.main := by
  let f := hom proj proj_lift
  let g := double f
  have hgi : Function.Injective g := by
    intro a b he
    have hi := emb_inj proj proj_lift proj_surj
    exact Prod.ext (hi (congrArg Prod.fst he)) (hi (congrArg Prod.snd he))
  refine ⟨Rise (Reg Base × Reg Base), Rise (Reg Mark × Reg Mark), liftAlg _, liftAlg _, liftHom g,
    ?_, ?_, liftSup g (double_sSup f (emb_sSup proj proj_lift)), liftAtoms (product_atoms (reg_atomless base_split)), ?_,
    liftNonrigid (product_nonrigid ?_), liftNonrigid (product_nonrigid ?_), liftRigid g (double_rigid f rigid)⟩
  · intro a b he
    exact (downEq _).injective (hgi (congrArg Rise.down he))
  · intro h
    apply not_surj
    intro y
    obtain ⟨a,ha⟩ := h (Rise.mk (y,⊥))
    exact ⟨a.down.1,congrArg (fun x => x.down.1) ha⟩
  · apply liftAtoms
    apply product_atoms
    apply reg_atomless
    intro q
    obtain ⟨u,hu,v,hv,_,h⟩ := mark_split q
    exact ⟨u,hu,v,hv,h⟩
  · exact fun h => cone_ne root ((le_top (a := cone root)).trans_eq h |>.antisymm bot_le)
  · exact fun h => cone_ne rootM ((le_top (a := cone rootM)).trans_eq h |>.antisymm bot_le)