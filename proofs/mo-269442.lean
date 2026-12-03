import OMAStatements.S_mo_269442

open Filter Set UniformSpace
open scoped Topology

universe v

namespace RoelckeCounter

-- Every level has two points. An arrow between levels selects one point of its target.
def code (n i : ℕ) : Bool × Bool := ((Encodable.decode (α := List (Bool × Bool)) n.unpair.1).getD [])[i]?.getD (false,false)

theorem code_exists (N : ℕ) (f : ℕ → Bool × Bool) : ∃ n > N, ∀ i < N, code n i = f i := by
  let l := List.ofFn (fun i : Fin N => f i)
  let n := Nat.pair (Encodable.encode l) (N+1)
  refine ⟨n, ?_, fun i hi => by simp [code, n, l, hi]⟩
  have h := Nat.right_le_pair (Encodable.encode l) (N+1)
  omega

abbrev Rel := ℕ → ℕ → Option Bool

def lab (i j : ℕ) : Option Bool :=
  if i < j then (if (code j i).1 then some (code j i).2 else none)
  else if j < i then (if (code i j).1 then none else some (code i j).2) else none

@[simp] theorem lab_self (i : ℕ) : lab i i = none := by simp [lab]

theorem lab_asymm {i j : ℕ} (h : i ≠ j) : (lab i j).isSome ≠ (lab j i).isSome := by
  rcases lt_or_gt_of_ne h with h | h
  · cases e : (code j i).1 <;> simp [lab, h, Nat.not_lt.mpr h.le, e]
  · cases e : (code i j).1 <;> simp [lab, h, Nat.not_lt.mpr h.le, e]

theorem fresh (N : ℕ) (a b : ℕ → Option Bool)
    (hab : ∀ i < N, (a i).isSome ≠ (b i).isSome) :
    ∃ n > N, ∀ i < N, lab i n = a i ∧ lab n i = b i := by
  obtain ⟨n, hn, hf⟩ := code_exists N (fun i => ((a i).isSome, (a i).getD ((b i).getD false)))
  refine ⟨n, hn, fun i hi => ?_⟩
  have hin := hi.trans hn
  have h := hab i hi
  simp [lab, hin, Nat.not_lt.mpr hin.le, hf i hi]
  cases ha : a i <;> cases hb : b i <;> simp_all

abbrev BitPerm := Equiv.Perm Bool
abbrev Triple := ℕ × ℕ × BitPerm

def Valid (L R : Rel) (r : Set Triple) : Prop := ∀ ⦃a b : Triple⦄, a ∈ r → b ∈ r →
  (a.1 = b.1 → a = b) ∧ (a.2.1 = b.2.1 → a = b) ∧
  R a.2.1 b.2.1 = (L a.1 b.1).map b.2.2

abbrev Patch (L R : Rel) := {r : Set Triple // r.Finite ∧ Valid L R r}

theorem Patch.forth {L : Rel} (hs : ∀ j, L j j = none)
    (ha : ∀ ⦃j k⦄, j ≠ k → (L j k).isSome ≠ (L k j).isSome)
    (p : Patch L lab) (i : ℕ) : ∃ q : Patch L lab, p ≤ q ∧ ∃ j s, (i,j,s) ∈ q.val := by
  classical
  by_cases h : ∃ j s, (i,j,s) ∈ p.val
  · exact ⟨p, le_rfl, h⟩
  let T := p.property.1.toFinset.image (fun t => t.2.1)
  let N := T.sup id + 1
  have bound (t : Triple) (ht : t ∈ p.val) : t.2.1 < N := by
    have ht' : t.2.1 ∈ T := Finset.mem_image.mpr ⟨t, by simpa using ht, rfl⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) ht')
  let D (k : ℕ) := if e : ∃ t ∈ p.val, (t : Triple).2.1 = k then e.choose else (0,0,1)
  have hd (t : Triple) (ht : t ∈ p.val) : D t.2.1 = t := by
    have ex : ∃ s ∈ p.val, (s : Triple).2.1 = t.2.1 := ⟨t, ht, rfl⟩
    simp only [D, dif_pos ex]
    exact (p.property.2 ex.choose_spec.1 ht).2.1 ex.choose_spec.2
  let a (k : ℕ) := if ∃ t ∈ p.val, (t : Triple).2.1 = k then L (D k).1 i else some false
  let b (k : ℕ) := if ∃ t ∈ p.val, (t : Triple).2.1 = k then (L i (D k).1).map (D k).2.2 else none
  have hab (k : ℕ) : (a k).isSome ≠ (b k).isSome := by
    by_cases ex : ∃ t ∈ p.val, (t : Triple).2.1 = k
    · have hi : (D k).1 ≠ i := by
        intro hh
        have hm : D k ∈ p.val := by simpa only [D, dif_pos ex] using ex.choose_spec.1
        exact h ⟨(D k).2.1, (D k).2.2, by simpa only [← hh] using hm⟩
      simpa only [a, b, if_pos ex, Option.isSome_map] using ha hi
    · simp only [a,b,if_neg ex, Option.isSome_some, Option.isSome_none]
      decide
  obtain ⟨n, hn, hf⟩ := fresh N a b (fun k _ => hab k)
  let z : Triple := (i,n,1)
  have cross (t : Triple) (ht : t ∈ p.val) :
      lab t.2.1 n = L t.1 i ∧ lab n t.2.1 = (L i t.1).map t.2.2 := by
    have ex : ∃ s ∈ p.val, (s : Triple).2.1 = t.2.1 := ⟨t, ht, rfl⟩
    simpa only [a,b,if_pos ex,hd t ht] using hf t.2.1 (bound t ht)
  have nz (t : Triple) (ht : t ∈ p.val) : t.1 ≠ i := by
    intro hh
    exact h ⟨t.2.1,t.2.2, by simpa only [← hh] using ht⟩
  refine ⟨⟨insert z p.val, p.property.1.insert z, ?_⟩, fun _ ht => Or.inr ht, n, 1, Or.inl rfl⟩
  intro u w hu hw
  rcases hu with rfl | hu <;> rcases hw with rfl | hw
  · simp [z,hs]
  · exact ⟨fun he => (nz w hw he.symm).elim, fun he => (ne_of_lt ((bound w hw).trans hn) he.symm).elim, (cross w hw).2⟩
  · refine ⟨fun he => (nz u hu he).elim, fun he => (ne_of_lt ((bound u hu).trans hn) he).elim, ?_⟩
    simpa [z] using (cross u hu).1
  · exact p.property.2 hu hw

def flip (t : Triple) : Triple := (t.2.1,t.1,t.2.2.symm)

@[simp] theorem flip_flip (t : Triple) : flip (flip t) = t := by simp [flip]

theorem valid_flip {r : Set Triple} (h : Valid lab lab r) : Valid lab lab (flip '' r) := by
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  obtain ⟨h₁,h₂,h₃⟩ := h ha hb
  refine ⟨fun he => congrArg flip (h₂ he), fun he => congrArg flip (h₁ he), ?_⟩
  change lab a.1 b.1 = (lab a.2.1 b.2.1).map b.2.2.symm
  rw [h₃]
  cases lab a.1 b.1 <;> simp

def Patch.flip (p : Patch lab lab) : Patch lab lab := ⟨RoelckeCounter.flip '' p.val, p.property.1.image _, valid_flip p.property.2⟩

theorem Patch.back (p : Patch lab lab) (i : ℕ) : ∃ q : Patch lab lab, p ≤ q ∧ ∃ j s, (j,i,s) ∈ q.val := by
  obtain ⟨q,hq,j,s,hs⟩ := p.flip.forth lab_self (@lab_asymm) i
  refine ⟨q.flip, ?_, j, s.symm, ⟨(i,j,s), hs, rfl⟩⟩
  intro t ht
  exact ⟨RoelckeCounter.flip t, hq ⟨t, ht, rfl⟩, flip_flip t⟩

abbrev X := ℕ × Bool

def Edge (x y : X) := lab x.1 y.1 = some y.2

def Aut : Subgroup (Equiv.Perm X) where
  carrier := {g | ∀ x y, ((g x).1 = (g y).1 ↔ x.1 = y.1) ∧ (Edge (g x) (g y) ↔ Edge x y)}
  one_mem' := by intro x y; exact ⟨Iff.rfl,Iff.rfl⟩
  mul_mem' := by intro a b ha hb x y; exact ⟨(ha (b x) (b y)).1.trans (hb x y).1, (ha (b x) (b y)).2.trans (hb x y).2⟩
  inv_mem' := by
    intro a ha x y
    change (((a.symm x).1 = (a.symm y).1 ↔ x.1 = y.1) ∧ (Edge (a.symm x) (a.symm y) ↔ Edge x y))
    simpa only [Equiv.apply_symm_apply] using And.intro (ha (a.symm x) (a.symm y)).1.symm (ha (a.symm x) (a.symm y)).2.symm

abbrev G := ULift.{v} ↥Aut
abbrev act (g : G.{v}) (x : X) : X := g.down.val x

@[simp] theorem act_one (x : X) : act (1 : G.{v}) x = x := rfl
@[simp] theorem act_mul (g h : G.{v}) (x : X) : act (g*h) x = act g (act h x) := rfl
@[simp] theorem act_inv (g : G.{v}) (x : X) : act g⁻¹ (act g x) = x := g.down.val.symm_apply_apply x
@[simp] theorem act_inv' (g : G.{v}) (x : X) : act g (act g⁻¹ x) = x := g.down.val.apply_symm_apply x

theorem g_pres (g : G.{v}) (x y : X) : ((act g x).1 = (act g y).1 ↔ x.1 = y.1) ∧ (Edge (act g x) (act g y) ↔ Edge x y) := g.down.property x y

def lev (g : G.{v}) (i : ℕ) := (act g (i,false)).1

@[simp] theorem act_fst (g : G.{v}) (x : X) : (act g x).1 = lev g x.1 := (g_pres g x (x.1,false)).1.mpr rfl

noncomputable def bit (g : G.{v}) (i : ℕ) : BitPerm := Equiv.ofBijective (fun b => (act g (i,b)).2) (by
  have hi : Function.Injective (fun b => (act g (i,b)).2) := by
    intro b c h
    have e : act g (i,b) = act g (i,c) := Prod.ext (by simp) h
    exact congrArg Prod.snd (g.down.val.injective e)
  exact ⟨hi, Finite.surjective_of_injective hi⟩)

theorem act_mk (g : G.{v}) (x : X) : act g x = (lev g x.1, bit g x.1 x.2) := Prod.ext (act_fst g x) rfl

theorem lev_inj (g : G.{v}) : Function.Injective (lev g) := fun i j h => (g_pres g (i,false) (j,false)).1.mp h

theorem lab_g (g : G.{v}) (i j : ℕ) : lab (lev g i) (lev g j) = (lab i j).map (bit g j) := by
  have h (b : Bool) : lab (lev g i) (lev g j) = some (bit g j b) ↔ lab i j = some b := by
    simpa only [Edge,act_mk g (i,false),act_mk g (j,b)] using (g_pres g (i,false) (j,b)).2
  cases e : lab i j with
  | some b => simpa only [e, Option.map_some] using (h b).mpr e
  | none =>
    cases e' : lab (lev g i) (lev g j) with
    | none => rfl
    | some b =>
      have hh := h ((bit g j).symm b)
      simp [e,e'] at hh

-- Back-and-forth extends finite level maps to automorphisms.
theorem Patch.extend (p : Patch lab lab) : ∃ g : G.{v}, ∀ t ∈ p.val, ∀ b, act g (t.1,b) = (t.2.1, t.2.2 b) := by
  classical
  let D : ℕ ⊕ ℕ → Order.Cofinal (Patch lab lab) := fun k =>
    match k with
    | Sum.inl i => ⟨{q | ∃ j s, (i,j,s) ∈ q.val}, fun q => by obtain ⟨r,hr,h⟩ := q.forth lab_self (@lab_asymm) i; exact ⟨r,h,hr⟩⟩
    | Sum.inr j => ⟨{q | ∃ i s, (i,j,s) ∈ q.val}, fun q => by obtain ⟨r,hr,h⟩ := q.back j; exact ⟨r,h,hr⟩⟩
  let I := Order.idealOfCofinals p D
  let r : Set Triple := {t | ∃ q ∈ I, t ∈ (q : Patch lab lab).val}
  have hv : Valid lab lab r := by
    rintro a b ⟨u,hu,ha⟩ ⟨w,hw,hb⟩
    obtain ⟨c,hc,huv,hvv⟩ := I.directed' u hu w hw
    exact c.property.2 (huv ha) (hvv hb)
  have hl (i : ℕ) : ∃ js : ℕ × BitPerm, (i,js.1,js.2) ∈ r := by
    obtain ⟨q,hq,hI⟩ := Order.cofinal_meets_idealOfCofinals p D (Sum.inl i)
    obtain ⟨j,s,hs⟩ : ∃ j s, (i,j,s) ∈ q.val := hq
    exact ⟨(j,s), q,hI,hs⟩
  have hr (j : ℕ) : ∃ i s, (i,j,s) ∈ r := by
    obtain ⟨q,hq,hI⟩ := Order.cofinal_meets_idealOfCofinals p D (Sum.inr j)
    obtain ⟨i,s,hs⟩ : ∃ i s, (i,j,s) ∈ q.val := hq
    exact ⟨i,s,q,hI,hs⟩
  let f (i : ℕ) := (hl i).choose
  have hf (i : ℕ) : (i,(f i).1,(f i).2) ∈ r := (hl i).choose_spec
  have inj : Function.Injective (fun i => (f i).1) := fun i j h => congrArg Prod.fst ((hv (hf i) (hf j)).2.1 h)
  let F (x : X) : X := ((f x.1).1, (f x.1).2 x.2)
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨i,b⟩ ⟨j,c⟩ h
      have e : i = j := @inj i j (congrArg (fun x : X => x.1) h)
      subst j
      exact Prod.ext rfl ((f i).2.injective (congrArg (fun x : X => x.2) h))
    · rintro ⟨j,b⟩
      obtain ⟨i,s,hs⟩ := hr j
      have h := (hv (hf i) hs).1 rfl
      have he : f i = (j,s) := congrArg Prod.snd h
      exact ⟨(i,s.symm b), by simp [F,he]⟩
  let g : Equiv.Perm X := Equiv.ofBijective F bij
  have hg : g ∈ Aut := by
    rintro ⟨i,b⟩ ⟨j,c⟩
    refine ⟨inj.eq_iff, ?_⟩
    change lab (f i).1 (f j).1 = some ((f j).2 c) ↔ lab i j = some c
    rw [(hv (hf i) (hf j)).2.2]
    cases lab i j <;> simp
  refine ⟨⟨⟨g,hg⟩⟩, fun t ht b => ?_⟩
  have h := (hv (hf t.1) (show t ∈ r from ⟨p,Order.mem_idealOfCofinals p D,ht⟩)).1 rfl
  change ((f t.1).1, (f t.1).2 b) = _
  rw [show f t.1 = t.2 from congrArg Prod.snd h]

def block (n : ℕ) (i j : ℕ) : Option Bool :=
  if i < n then (if j < n then lab i j else some false) else (if j < n then none else lab (i-n) (j-n))

theorem goodPatch (n : ℕ) : ∃ p : Patch lab lab,
    ∀ j < n, ∃ k s, (j,k,s) ∈ p.val ∧ ∀ i < n, lab i k = some (s false) := by
  have bs (i : ℕ) : block n i i = none := by by_cases h : i < n <;> simp [block, h]
  have ba {i j : ℕ} (h : i ≠ j) : (block n i j).isSome ≠ (block n j i).isSome := by
    by_cases hi : i < n <;> by_cases hj : j < n
    · simpa [block, hi,hj] using lab_asymm h
    · simp [block, hi,hj]
    · simp [block, hi,hj]
    · simpa [block,hi,hj] using lab_asymm (show i-n ≠ j-n by omega)
  let ids := (fun i : ℕ => ((i,i,1) : Triple)) '' (Set.Iio n)
  have vi : Valid (block n) lab ids := by
    rintro _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
    change i < n at hi
    change j < n at hj
    refine ⟨fun h => ?_, fun h => ?_, by simp [block,hi,hj]⟩ <;>
      change i = j at h <;> rw [h]
  let p : Patch (block n) lab := ⟨ids, (Set.finite_Iio n).image _, vi⟩
  have ext (k : ℕ) : ∃ q : Patch (block n) lab, p ≤ q ∧ ∀ i < k, ∃ j s, (i,j,s) ∈ q.val := by
    induction k with
    | zero => exact ⟨p,le_rfl,by simp⟩
    | succ k ih =>
      obtain ⟨q,hq,he⟩ := ih
      obtain ⟨r,hr,hs⟩ := q.forth bs (@ba) k
      refine ⟨r,hq.trans hr,fun i hi => ?_⟩
      by_cases e : i = k
      · simpa [e] using hs
      · obtain ⟨j,s,hm⟩ := he i (by omega)
        exact ⟨j,s,hr hm⟩
  obtain ⟨q,hq,he⟩ := ext (n+n)
  let r := (fun t : Triple => ((t.1-n,t.2) : Triple)) '' (q.val ∩ {t | n ≤ t.1})
  have vr : Valid lab lab r := by
    rintro _ _ ⟨a,⟨ha,na⟩,rfl⟩ ⟨b,⟨hb,nb⟩,rfl⟩
    obtain ⟨hi,hj,hl⟩ := q.property.2 ha hb
    change n ≤ a.1 at na
    change n ≤ b.1 at nb
    refine ⟨fun h => ?_, fun h => ?_, ?_⟩
    · change a.1-n = b.1-n at h
      rw [hi (by omega)]
    · rw [hj h]
    · simpa [block, Nat.not_lt.mpr na, Nat.not_lt.mpr nb] using hl
  refine ⟨⟨r, (q.property.1.inter_of_left _).image _, vr⟩,fun j hj => ?_⟩
  obtain ⟨k,s,hks⟩ := he (j+n) (by omega)
  refine ⟨k,s,⟨(j+n,k,s), ⟨hks,by change n ≤ j+n; omega⟩, by simp⟩,fun i hi => ?_⟩
  have hid : (i,i,(1 : BitPerm)) ∈ q.val := hq (show (i,i,(1 : BitPerm)) ∈ p.val from ⟨i,hi,rfl⟩)
  simpa [block,hi,show ¬j+n<n by omega] using (q.property.2 hid hks).2.2

def Good (n : ℕ) (g : G.{v}) : Prop := ∀ i < n, ∀ j < n, Edge (i,false) (act g (j,false))

theorem good_exists (n : ℕ) : ∃ g : G.{v}, Good n g := by
  obtain ⟨p,hp⟩ := goodPatch n
  obtain ⟨g,hg⟩ := Patch.extend.{v} p
  refine ⟨g, fun i hi j hj => ?_⟩
  obtain ⟨k,s,hs,h⟩ := hp j hj
  rw [hg (j,k,s) hs false]
  exact h i hi

theorem good_mono {n k : ℕ} {g : G.{v}} (h : n ≤ k) (hg : Good k g) : Good n g :=
  fun i hi j hj => hg i (hi.trans_le h) j (hj.trans_le h)

theorem good_lab {n : ℕ} {g : G.{v}} (hg : Good n g) {i j : ℕ} (hi : i < n) (hj : j < n) :
    lab i (lev g j) = some (bit g j false) := by
  simpa only [Edge,act_mk g (j,false)] using hg i hi j hj

theorem good_disjoint {n : ℕ} {g : G.{v}} (hg : Good n g) {i j : ℕ} (hi : i < n) (hj : j < n) :
    i ≠ lev g j := by
  intro h
  have he := good_lab hg hi hj
  rw [h,lab_self] at he
  contradiction

theorem good_rev {n : ℕ} {g : G.{v}} (hg : Good n g) {i j : ℕ} (hi : i < n) (hj : j < n) :
    lab (lev g j) i = none := by
  have h := lab_asymm (good_disjoint hg hi hj)
  rw [good_lab hg hi hj] at h
  cases e : lab (lev g j) i <;> simp_all

def U (n : ℕ) : Subgroup G.{v} where
  carrier := {g | ∀ x : X, x.1 < n → act g x = x}
  one_mem' := by intro x hx; rfl
  mul_mem' := by intro a b ha hb x hx; simp only [act_mul, hb x hx, ha x hx]
  inv_mem' := by intro a ha x hx; exact a.down.val.symm_apply_eq.mpr (ha x hx).symm

theorem U_anti : Antitone U.{v} := fun _ _ h _ hg x hx => hg x (hx.trans_le h)

theorem bound_img (g : G.{v}) (n : ℕ) : ∃ m, ∀ x : X, x.1 < n → (act g x).1 < m := by
  let F := (Finset.range n ×ˢ (Finset.univ : Finset Bool)).image (fun x => (act g x).1)
  refine ⟨F.sup id + 1, fun x hx => ?_⟩
  apply Nat.lt_succ_of_le
  exact Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨x, by simpa using hx, rfl⟩)

def seqBasis {Y : Type*} (B : ℕ → Set Y) (h : Antitone B) : FilterBasis Y where
  sets := Set.range B
  nonempty := ⟨B 0,0,rfl⟩
  inter_sets := by
    rintro _ _ ⟨m,rfl⟩ ⟨n,rfl⟩
    exact ⟨B (max m n),⟨_,rfl⟩,fun _ hx => ⟨h (le_max_left ..) hx,h (le_max_right ..) hx⟩⟩

abbrev B : GroupFilterBasis G.{v} where
  toFilterBasis := seqBasis (fun n => (U.{v} n : Set G.{v})) U_anti.{v}
  one' := by rintro _ ⟨n,rfl⟩; exact (U.{v} n).one_mem
  mul' := by
    rintro _ ⟨n,rfl⟩
    exact ⟨U.{v} n,⟨n,rfl⟩,by rintro _ ⟨a,ha,b,hb,rfl⟩; exact (U.{v} n).mul_mem ha hb⟩
  inv' := by
    rintro _ ⟨n,rfl⟩
    exact ⟨U.{v} n,⟨n,rfl⟩, fun g hg => (U.{v} n).inv_mem hg⟩
  conj' := by
    rintro g _ ⟨n,rfl⟩
    obtain ⟨m,hm⟩ := bound_img g⁻¹ n
    refine ⟨U.{v} m,⟨m,rfl⟩, fun h hh => ?_⟩
    intro x hx
    simp only [act_mul, hh _ (hm x hx), act_inv']

instance : TopologicalSpace G.{v} := B.topology
instance : IsTopologicalGroup G.{v} := B.isTopologicalGroup
instance : T2Space G.{v} := by
  apply (B.t2Space_iff_sInter_subset rfl).mpr
  intro a ha
  have ha' (n : ℕ) : a ∈ U n := Set.mem_sInter.mp ha _ ⟨n,rfl⟩
  apply Set.mem_singleton_iff.mpr
  apply ULift.down_injective
  apply Subtype.ext
  exact Equiv.ext (fun x => ha' (x.1+1) x (Nat.lt_succ_self _))

theorem U_open (n : ℕ) : IsOpen (U n : Set G.{v}) :=
  (U n).isOpen_of_mem_nhds (B.mem_nhds_one ⟨n,rfl⟩)

theorem U_basis (s : Set G.{v}) (hs : IsOpen s) (h1 : (1 : G.{v}) ∈ s) : ∃ n, (U n : Set G.{v}) ⊆ s := by
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := B.nhds_one_hasBasis.mem_iff.mp (hs.mem_nhds h1)
  exact ⟨n,hn⟩

section
variable {H : Type*} [Group H] (K : ℕ → Subgroup H)

def ent (n : ℕ) : Set (H × H) := {p | ∃ a ∈ K n, ∃ b ∈ K n, p.2 = a*p.1*b}

theorem ent_anti (ha : Antitone K) : Antitone (ent K) := by
  rintro _ _ h _ ⟨a,ha',b,hb,e⟩
  exact ⟨a,ha h ha',b,ha h hb,e⟩

theorem ent_refl (n : ℕ) (a : H) : (a,a) ∈ ent K n := ⟨1,(K n).one_mem,1,(K n).one_mem,by simp⟩

theorem ent_symm {n : ℕ} {a b : H} : (a,b) ∈ ent K n → (b,a) ∈ ent K n := by
  rintro ⟨x,hx,y,hy,e⟩
  refine ⟨x⁻¹,(K n).inv_mem hx,y⁻¹,(K n).inv_mem hy,?_⟩
  change b = x*a*y at e
  change a = x⁻¹*b*y⁻¹
  rw [e]
  group

theorem ent_trans {n : ℕ} {a b c : H} : (a,b) ∈ ent K n → (b,c) ∈ ent K n → (a,c) ∈ ent K n := by
  rintro ⟨x,hx,y,hy,e⟩ ⟨z,hz,w,hw,e'⟩
  change b = x*a*y at e
  change c = z*b*w at e'
  exact ⟨z*x,(K n).mul_mem hz hx,y*w,(K n).mul_mem hy hw,by change c = _; rw [e',e]; simp only [mul_assoc]⟩

theorem ent_inv {n : ℕ} {a b : H} : (a,b) ∈ ent K n → (a⁻¹,b⁻¹) ∈ ent K n := by
  rintro ⟨x,hx,y,hy,e⟩
  change b = x*a*y at e
  exact ⟨y⁻¹,(K n).inv_mem hy,x⁻¹,(K n).inv_mem hx,by change b⁻¹ = _; rw [e]; simp [mul_assoc]⟩

abbrev US (ha : Antitone K) : UniformSpace H := UniformSpace.ofCore <| UniformSpace.Core.mk' (⨅ n, 𝓟 (ent K n))
  (by intro s hs x; obtain ⟨n,hn⟩ := (Filter.HasAntitoneBasis.iInf_principal (ent_anti K ha)).mem_iff.mp hs; exact hn (ent_refl K n x))
  (by intro s hs; apply (Filter.HasAntitoneBasis.iInf_principal (ent_anti K ha)).mem_iff.mpr; obtain ⟨n,hn⟩ := (Filter.HasAntitoneBasis.iInf_principal (ent_anti K ha)).mem_iff.mp hs; exact ⟨n,fun _ hp => hn (ent_symm K hp)⟩)
  (by intro s hs; have h := Filter.HasAntitoneBasis.iInf_principal (ent_anti K ha); obtain ⟨n,hn⟩ := h.mem_iff.mp hs; exact ⟨ent K n,h.mem_iff.mpr ⟨n,Subset.rfl⟩,by rintro ⟨a,c⟩ ⟨b,hab,hbc⟩; exact hn (ent_trans K hab hbc)⟩)

variable [TopologicalSpace H]

theorem US_eq (ha : Antitone K) (ho : ∀ n, IsOpen (K n : Set H))
    (hb : ∀ s : Set H, IsOpen s → (1:H) ∈ s → ∃ n, (K n : Set H) ⊆ s) :
    OMA.S_mo_269442.roelckeUniformSpace H = US K ha := by
  have hB := Filter.HasAntitoneBasis.iInf_principal (ent_anti K ha)
  unfold OMA.S_mo_269442.roelckeUniformSpace
  apply le_antisymm
  · apply sSup_le
    intro u hu
    change ∀ s ∈ (US K ha).uniformity, s ∈ u.uniformity
    intro s hs
    obtain ⟨n,hn⟩ := hB.mem_iff.mp hs
    exact Filter.mem_of_superset (hu _ (ho n) (K n).one_mem) hn
  · apply le_sSup
    intro s hs h1
    obtain ⟨n,hn⟩ := hb s hs h1
    exact hB.mem_iff.mpr ⟨n,by rintro p ⟨a,ha',b,hb',e⟩; exact ⟨a,hn ha',b,hn hb',e⟩⟩

end

theorem good_ent {n : ℕ} {g h : G.{v}} (hg : Good n g) (hh : Good n h) : (g,h) ∈ ent U n := by
  let ids (i : ℕ) : Triple := (i,i,1)
  let moves (i : ℕ) : Triple := (lev g i, lev h i, (bit g i).symm.trans (bit h i))
  let r := ids '' Iio n ∪ moves '' Iio n
  have hv : Valid lab lab r := by
    rintro _ _ (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩) (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩)
    · exact ⟨fun e => congrArg ids e, fun e => congrArg ids e, by simp [ids]⟩
    · refine ⟨fun e => (good_disjoint hg hi hj e).elim, fun e => (good_disjoint hh hi hj e).elim, ?_⟩
      change lab i (lev h j) = (lab i (lev g j)).map ((bit g j).symm.trans (bit h j))
      rw [good_lab hg hi hj,good_lab hh hi hj]
      simp
    · refine ⟨fun e => (good_disjoint hg hj hi e.symm).elim, fun e => (good_disjoint hh hj hi e.symm).elim, ?_⟩
      change lab (lev h i) j = (lab (lev g i) j).map (1 : BitPerm)
      rw [good_rev hg hj hi,good_rev hh hj hi]
      rfl
    · refine ⟨fun e => congrArg moves (lev_inj g e), fun e => congrArg moves (lev_inj h e), ?_⟩
      change lab (lev h i) (lev h j) = (lab (lev g i) (lev g j)).map ((bit g j).symm.trans (bit h j))
      rw [lab_g g, lab_g h]
      cases lab i j <;> simp
  let p : Patch lab lab := ⟨r, ((Set.finite_Iio n).image _).union ((Set.finite_Iio n).image _), hv⟩
  obtain ⟨a,ha⟩ := Patch.extend.{v} p
  have ha1 : a ∈ U n := by
    rintro ⟨i,b⟩ hi
    exact ha (ids i) (Or.inl ⟨i,hi,rfl⟩) b
  have ha2 (x : X) (hx : x.1 < n) : act (a*g) x = act h x := by
    rcases x with ⟨i,b⟩
    have he := ha (moves i) (Or.inr ⟨i,hx,rfl⟩) (bit g i b)
    rw [act_mul,act_mk g (i,b),he]
    simpa [moves] using (act_mk h (i,b)).symm
  refine ⟨a,ha1,(a*g)⁻¹*h,?_,?_⟩
  · intro x hx
    rw [act_mul, ← ha2 x hx,act_inv]
  · change h = a*g*((a*g)⁻¹*h)
    group

theorem good_left (a : G.{v}) (n : ℕ) : ∃ k, ∀ g, Good k g → Good n (a*g) := by
  obtain ⟨k,hk⟩ := bound_img a⁻¹ n
  refine ⟨max k n, fun g hg i hi j hj => ?_⟩
  have H := hg (act a⁻¹ (i,false)).1 ((hk _ hi).trans_le (le_max_left _ _)) j (hj.trans_le (le_max_right _ _))
  have hE : Edge (act a⁻¹ (i,false)) (act g (j,false)) := H
  have he := (g_pres a (act a⁻¹ (i,false)) (act g (j,false))).2.mpr hE
  simpa only [act_inv', act_mul] using he

noncomputable instance : UniformSpace G.{v} := OMA.S_mo_269442.roelckeUniformSpace G.{v}

theorem ent_basis : (uniformity G.{v}).HasAntitoneBasis (ent U) := by
  change (OMA.S_mo_269442.roelckeUniformSpace G.{v}).uniformity.HasAntitoneBasis (ent U)
  rw [US_eq U U_anti U_open U_basis]
  exact Filter.HasAntitoneBasis.iInf_principal (ent_anti U U_anti)

-- The prescribed cross-pattern gives a left fixed point; inversion gives a right fixed point.
theorem fixed (m : Completion G.{v} → Completion G.{v} → Completion G.{v})
    (hm : ∀ a b : G.{v}, m ↑a ↑b = ↑(a*b))
    (hc : ∀ a : G.{v}, Continuous (m ↑a) ∧ Continuous (fun x => m x ↑a)) :
    ∃ p q : Completion G.{v}, (∀ a : G.{v}, m ↑a p = p) ∧ (∀ a : G.{v}, m q ↑a = q) := by
  classical
  let f (n : ℕ) := (good_exists.{v} n).choose
  have hf (n : ℕ) : Good n (f n) := (good_exists n).choose_spec
  have hff : CauchySeq f := ent_basis.toHasBasis.cauchySeq_iff.mpr (by
    intro n _; exact ⟨n, fun k hk l hl => good_ent (good_mono hk (hf k)) (good_mono hl (hf l))⟩)
  have hfi : CauchySeq (fun n => (f n)⁻¹) := ent_basis.toHasBasis.cauchySeq_iff.mpr (by
    intro n _; exact ⟨n, fun k hk l hl => ent_inv U (good_ent (good_mono hk (hf k)) (good_mono hl (hf l)))⟩)
  have u := Completion.uniformContinuous_coe G.{v}
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete (u.comp_cauchySeq hff)
  obtain ⟨q,hq⟩ := cauchySeq_tendsto_of_complete (u.comp_cauchySeq hfi)
  have transfer {a b : ℕ → G.{v}} (hab : ∀ n, ∀ᶠ k in atTop, (a k,b k) ∈ ent U n) :
      Tendsto (fun k => ((↑(a k) : Completion G.{v}), (↑(b k) : Completion G.{v}))) atTop (uniformity (Completion G.{v})) := by
    exact Filter.Tendsto.comp u (ent_basis.toHasBasis.tendsto_right_iff.mpr (fun n _ => hab n))
  have step (a : G.{v}) (n : ℕ) : ∀ᶠ k in atTop, (f k,a*f k) ∈ ent U n := by
    obtain ⟨l,hl⟩ := good_left a n
    filter_upwards [eventually_ge_atTop (max n l)] with k hk
    exact good_ent (good_mono ((le_max_left _ _).trans hk) (hf k)) (hl _ (good_mono ((le_max_right _ _).trans hk) (hf k)))
  refine ⟨p,q,fun a => ?_,fun a => ?_⟩
  · have h1 := ((hc a).1.tendsto p).comp hp
    have h2 := hp.congr_uniformity (transfer (step a))
    apply tendsto_nhds_unique _ h2
    change Tendsto (fun k => m ↑a ↑(f k)) atTop _ at h1
    simpa only [hm] using h1
  · have h1 := ((hc a).2.tendsto q).comp hq
    have he (n : ℕ) : ∀ᶠ k in atTop, ((f k)⁻¹,(f k)⁻¹*a) ∈ ent U n := by
      filter_upwards [step a⁻¹ n] with k hk
      simpa using ent_inv U hk
    have h2 := hq.congr_uniformity (transfer he)
    apply tendsto_nhds_unique _ h2
    change Tendsto (fun k => m ↑((f k)⁻¹) ↑a) atTop _ at h1
    simpa only [hm] using h1

instance : UniformSpace Bool := ⊥
instance : DiscreteUniformity Bool := ⟨rfl⟩

def flag (x y : X) (g : G.{v}) : Bool := lab x.1 (act g y).1 == some (act g y).2

theorem flag_true (x y : X) (g : G.{v}) : flag x y g = true ↔ Edge x (act g y) := by simp [flag,Edge]

def rflag (x y : X) (g : G.{v}) := flag x y g⁻¹

theorem rflag_true (x y : X) (g : G.{v}) : rflag x y g = true ↔ Edge (act g x) y := by
  rw [rflag,flag_true]
  simpa only [act_inv'] using (g_pres g x (act g⁻¹ y)).2.symm

theorem flag_ent (x y : X) {n : ℕ} (hx : x.1 < n) (hy : y.1 < n) {g h : G.{v}}
    (he : (g,h) ∈ ent U n) : flag x y g = flag x y h := by
  obtain ⟨a,ha,b,hb,e⟩ := he
  change h = a*g*b at e
  have H : (flag x y h = true) ↔ (flag x y g = true) := by
    rw [flag_true,flag_true,e]
    simp only [act_mul,hb y hy]
    simpa only [ha x hx] using (g_pres a x (act g y)).2
  cases e₁ : flag x y h <;> cases e₂ : flag x y g <;> simp_all

theorem uc_flag (f : G.{v} → Bool) (n : ℕ) (h : ∀ a b, (a,b) ∈ ent U n → f a = f b) : UniformContinuous f := by
  intro s hs
  apply ent_basis.mem_iff.mpr
  refine ⟨n, fun ⟨a,b⟩ hab => ?_⟩
  change (f a, f b) ∈ s
  rw [h a b hab]
  exact refl_mem_uniformity hs

theorem flag_uc (x y : X) : UniformContinuous (flag.{v} x y) := by
  apply uc_flag _ (max x.1 y.1 + 1)
  exact fun _ _ he => flag_ent x y (by omega) (by omega) he

theorem rflag_uc (x y : X) : UniformContinuous (rflag.{v} x y) := by
  apply uc_flag _ (max x.1 y.1 + 1)
  exact fun _ _ he => flag_ent x y (by omega) (by omega) (ent_inv U he)

theorem swap_exists (i : ℕ) : ∃ a : G.{v}, ∀ c : Bool, act a (i,c) = (i,!c) := by
  let s : Triple := (i,i,Equiv.swap false true)
  let p : Patch lab lab := ⟨{s}, Set.finite_singleton _, by
    rintro _ _ rfl rfl
    simp [s]⟩
  obtain ⟨a,ha⟩ := Patch.extend.{v} p
  refine ⟨a,fun c => ?_⟩
  have h := ha s (Set.mem_singleton _) c
  cases c <;> simpa [s] using h

theorem bool_different {a b : Bool} (h : a = true ↔ ¬ b = true) : a ≠ b := by
  cases a <;> cases b <;> simp_all

theorem edge_xor {x y z : X} (hl : y.1 = z.1) (hn : y ≠ z)
    (h : (lab x.1 y.1).isSome = true) : Edge x y ↔ ¬ Edge x z := by
  rcases y with ⟨i,b⟩
  rcases z with ⟨j,c⟩
  change i = j at hl
  subst j
  change (lab x.1 i).isSome = true at h
  change lab x.1 i = some b ↔ ¬lab x.1 i = some c
  cases e : lab x.1 i with
  | none => simp [e] at h
  | some d => cases b <;> cases c <;> cases d <;> simp_all

theorem difference (a b : G.{v}) (ha : ∀ c : Bool, act a (0,c) = (0,!c))
    (hb : ∀ c : Bool, act b (1,c) = (1,!c)) (g : G.{v}) :
    flag (0,false) (0,false) g ≠ flag (0,false) (0,false) (g*a) ∨
    flag (1,false) (0,false) g ≠ flag (1,false) (0,false) (g*a) ∨
    rflag (0,false) (0,false) g ≠ rflag (0,false) (0,false) (a*g) ∨
    rflag (0,false) (1,false) g ≠ rflag (0,false) (1,false) (b*g) := by
  have test (i : ℕ) (s : G.{v}) (hs : ∀ c : Bool, act s (i,c) = (i,!c))
      (hne : i ≠ (act g (0,false)).1) :
      flag (i,false) (0,false) g ≠ flag (i,false) (0,false) (g*a) ∨
      rflag (0,false) (i,false) g ≠ rflag (0,false) (i,false) (s*g) := by
    by_cases h : (lab i (act g (0,false)).1).isSome = true
    · left
      apply bool_different
      simp only [flag_true, act_mul, ha, Bool.not_false]
      apply edge_xor ((g_pres g (0,false) (0,true)).1.mpr rfl) (fun he => ?_) h
      exact Bool.false_ne_true (congrArg Prod.snd (g.down.val.injective he))
    · right
      apply bool_different
      simp only [rflag_true, act_mul]
      have h' : (lab (act g (0,false)).1 i).isSome = true := by
        by_contra hn
        exact lab_asymm hne ((Bool.eq_false_of_not_eq_true h).trans (Bool.eq_false_of_not_eq_true hn).symm)
      have eq := (g_pres s (act g (0,false)) (i,true)).2
      simp only [hs, Bool.not_true] at eq
      rw [eq]
      exact edge_xor rfl (by simp) h'
  by_cases hz : (act g (0,false)).1 = 0
  · rcases test 1 b hb (by rw [hz]; decide) with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases test 0 a ha (Ne.symm hz) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))

theorem closed_disagree {Y : Type*} [TopologicalSpace Y] {f g : Y → Bool}
    (hf : Continuous f) (hg : Continuous g) : IsClosed {x | f x ≠ g x} :=
  (isClosed_discrete {p : Bool × Bool | p.1 ≠ p.2}).preimage (hf.prodMk hg)

-- A finite list of discrete tests precludes any joint fixed point.
theorem no_joint (m : Completion G.{v} → Completion G.{v} → Completion G.{v})
    (hm : ∀ a b : G.{v}, m ↑a ↑b = ↑(a*b))
    (hc : ∀ a : G.{v}, Continuous (m ↑a) ∧ Continuous (fun x => m x ↑a))
    (z : Completion G.{v}) (hl : ∀ a : G.{v}, m ↑a z = z) (hr : ∀ a : G.{v}, m z ↑a = z) : False := by
  obtain ⟨a,ha⟩ := swap_exists.{v} 0
  obtain ⟨b,hb⟩ := swap_exists.{v} 1
  let A := flag.{v} (0,false) (0,false)
  let B' := flag.{v} (1,false) (0,false)
  let C := rflag.{v} (0,false) (0,false)
  let D := rflag.{v} (0,false) (1,false)
  let F := Completion.extension A
  let I := Completion.extension B'
  let J := Completion.extension C
  let K := Completion.extension D
  have cl : IsClosed {x | F x ≠ F (m x ↑a) ∨ I x ≠ I (m x ↑a) ∨ J x ≠ J (m ↑a x) ∨ K x ≠ K (m ↑b x)} := by
    change IsClosed (_ ∪ (_ ∪ (_ ∪ _)))
    have ct (f : G.{v} → Bool) : Continuous (Completion.extension f) := Completion.continuous_extension
    exact (closed_disagree (ct A) ((ct A).comp (hc a).2)).union
      ((closed_disagree (ct B') ((ct B').comp (hc a).2)).union
       ((closed_disagree (ct C) ((ct C).comp (hc a).1)).union (closed_disagree (ct D) ((ct D).comp (hc b).1))))
  have hx : F z ≠ F (m z ↑a) ∨ I z ≠ I (m z ↑a) ∨ J z ≠ J (m ↑a z) ∨ K z ≠ K (m ↑b z) :=
    Completion.induction_on z cl (by
      intro g
      dsimp only [F,I,J,K]
      rw [hm, hm, hm]
      rw [Completion.extension_coe (show UniformContinuous A from flag_uc ..),
          Completion.extension_coe (show UniformContinuous B' from flag_uc ..),
          Completion.extension_coe (show UniformContinuous C from rflag_uc ..),
          Completion.extension_coe (show UniformContinuous D from rflag_uc ..)]
      simpa only [A,B',C,D,Completion.extension_coe (flag_uc ..),Completion.extension_coe (rflag_uc ..)] using difference a b ha hb g)
  simp [hl,hr] at hx

end RoelckeCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269442.main) := by
  intro h
  obtain ⟨m, assoc, hm, hc⟩ := h RoelckeCounter.G
  obtain ⟨p,q,hp,hq⟩ := RoelckeCounter.fixed m hm hc
  apply RoelckeCounter.no_joint m hm hc (m p q)
  · intro a
    rw [← assoc.assoc, hp]
  · intro a
    rw [assoc.assoc, hq]
