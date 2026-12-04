import OMAStatements.S_mo_269471

open Set Filter TopologicalSpace OMA.S_mo_269471

namespace MooreWork

abbrev X (Y : Type) := List ℕ × Y

structure Labels (Y : Type) where
  B : ℕ → Y → Set Y
  self : ∀ n y, y ∈ B n y
  anti : ∀ {m n}, m ≤ n → ∀ y, B n y ⊆ B m y
  stable : ∀ j y z, ∃ m, ∀ w ∈ B m z, (w ∈ B j y ↔ z ∈ B j y)
  sep : ∀ y z, y ≠ z → ∃ m, Disjoint (B m y) (B m z)
  selection : ∀ f : Y → ℕ, ∃ A : Set Y, A.Countable ∧ ∀ z, ∃ y ∈ A, z ∈ B (f y) y

section
variable {Y : Type} (D : Labels Y)

def cone (n : ℕ) (p : X Y) : Set (X Y) :=
  {q | q = p ∨ ∃ j l, q.1 = p.1 ++ j :: l ∧ n ≤ j ∧ (∀ i ∈ l, n ≤ i) ∧ q.2 ∈ D.B j p.2}

lemma self_cone (n : ℕ) (p : X Y) : p ∈ cone D n p := Or.inl rfl

lemma anti_cone {m n : ℕ} (h : m ≤ n) (p : X Y) : cone D n p ⊆ cone D m p := by
  rintro q (e | ⟨j,l,e,hj,hl,hq⟩)
  · subst q
    exact self_cone D m p
  · exact Or.inr ⟨j,l,e,h.trans hj,fun i hi => h.trans (hl i hi),hq⟩

lemma extend_cone (n : ℕ) (p : X Y) (j : ℕ) (l : List ℕ) (y : Y) :
    (p.1 ++ j :: l,y) ∈ cone D n p ↔ n ≤ j ∧ (∀ i ∈ l, n ≤ i) ∧ y ∈ D.B j p.2 := by
  constructor
  · rintro (e | ⟨k,t,h,hk,ht,hy⟩)
    · have he := congrArg (fun q : X Y => q.1.length) e
      simp at he
    · obtain ⟨rfl,rfl⟩ := List.cons.inj (List.append_right_injective p.1 h)
      exact ⟨hk,ht,hy⟩
  · rintro ⟨hj,hl,hy⟩
    exact Or.inr ⟨j,l,rfl,hj,hl,hy⟩

lemma prefix_cone {n : ℕ} {p q : X Y} (h : q ∈ cone D n p) : p.1 <+: q.1 := by
  rcases h with rfl | ⟨j,l,e,_,_,_⟩
  · exact ⟨[], List.append_nil _⟩
  · exact ⟨j::l,e.symm⟩

lemma big (l : List ℕ) : ∃ m : ℕ, ∀ j ∈ l, j < m := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons i l ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨max (i+1) m, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · exact lt_of_lt_of_le (hm j hj) (le_max_right _ _)

lemma prefix_reduce {a b t : List ℕ} {j : ℕ} (hj : j ∉ a)
    (h : a <+: b ++ j :: t) : a <+: b := by
  by_cases hlen : a.length ≤ b.length
  · exact (List.isPrefix_append_of_length hlen).mp h
  · obtain ⟨s,hs⟩ := h
    have hp : b ++ [j] <+: a ++ s := ⟨t, by simpa [List.append_assoc] using hs.symm⟩
    have hpb := (List.isPrefix_append_of_length (by simp; omega : (b ++ [j]).length ≤ a.length)).mp hp
    exact (hj (hpb.subset (by simp))).elim

lemma cone_stable (n : ℕ) (p q : X Y) : ∃ m, ∀ r ∈ cone D m q,
    (r ∈ cone D n p ↔ q ∈ cone D n p) := by
  by_cases hpq : p.1 <+: q.1
  · obtain ⟨s,hs⟩ := hpq
    cases s with
    | nil =>
      simp at hs
      by_cases he : q = p
      · subst q
        exact ⟨n, fun r hr => iff_of_true hr (self_cone D n p)⟩
      · have hne : p.2 ≠ q.2 := fun h => he (Prod.ext hs.symm h.symm)
        obtain ⟨m,hm⟩ := D.sep p.2 q.2 hne
        have hq : q ∉ cone D n p := by
          rintro (e | ⟨j,l,h,_,_,_⟩)
          · exact he e
          · rw [← hs] at h
            simpa using congrArg List.length h
        refine ⟨m, ?_⟩
        rintro r (rfl | ⟨j,l,h,hj,_,hr⟩)
        · rfl
        · have e : r = (p.1 ++ j :: l, r.2) := Prod.ext (h.trans (by rw [hs])) rfl
          apply iff_of_false ?_ hq
          rw [e, extend_cone]
          exact fun h => disjoint_left.mp hm (D.anti hj _ h.2.2) (D.anti hj _ hr)
    | cons j l =>
      obtain ⟨k,hk⟩ := D.stable j p.2 q.2
      refine ⟨max n k, ?_⟩
      rintro r (rfl | ⟨i,t,h,hi,ht,hr⟩)
      · rfl
      · have eq : q = (p.1 ++ j :: l,q.2) := Prod.ext hs.symm rfl
        have er : r = (p.1 ++ j :: (l ++ i :: t),r.2) := Prod.ext (by rw [h, ← hs]; simp [List.append_assoc]) rfl
        have htail : ∀ b ∈ i::t, n ≤ b := by
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact (le_max_left n k).trans hi
          · exact (le_max_left n k).trans (ht b hb)
        have hy := hk r.2 (D.anti ((le_max_right n k).trans hi) q.2 hr)
        conv_lhs => rw [er, extend_cone]
        conv_rhs => rw [eq, extend_cone]
        rw [hy]
        constructor
        · rintro ⟨hj,hl,hh⟩
          exact ⟨hj, fun b hb => hl b (List.mem_append_left _ hb), hh⟩
        · rintro ⟨hj,hl,hh⟩
          exact ⟨hj, fun b hb => (List.mem_append.mp hb).elim (hl b) (htail b), hh⟩
  · obtain ⟨m,hm⟩ := big p.1
    refine ⟨m, ?_⟩
    rintro r (rfl | ⟨j,l,h,hj,_,_⟩)
    · rfl
    · refine iff_of_false (fun hr => hpq ?_) (fun hq => hpq (prefix_cone D hq))
      have hpr := prefix_cone D hr
      rw [h] at hpr
      exact prefix_reduce (fun hj' => (not_lt_of_ge hj) (hm j hj')) hpr

abbrev topo : TopologicalSpace (X Y) where
  IsOpen s := ∀ p ∈ s, ∃ n, cone D n p ⊆ s
  isOpen_univ := fun _ _ => ⟨0, subset_univ _⟩
  isOpen_inter := by
    rintro s t hs ht p ⟨hps,hpt⟩
    obtain ⟨m,hm⟩ := hs p hps
    obtain ⟨n,hn⟩ := ht p hpt
    exact ⟨max m n, fun q h => ⟨hm (anti_cone D (le_max_left _ _) p h), hn (anti_cone D (le_max_right _ _) p h)⟩⟩
  isOpen_sUnion := by
    intro S hS p hp
    obtain ⟨s,hs,hps⟩ := mem_sUnion.mp hp
    obtain ⟨m,hm⟩ := hS s hs p hps
    exact ⟨m, hm.trans (subset_sUnion_of_mem hs)⟩

lemma open_iff (s : Set (X Y)) : @IsOpen _ (topo D) s ↔ ∀ p ∈ s, ∃ n, cone D n p ⊆ s := Iff.rfl

lemma cone_clopen (n : ℕ) (p : X Y) : @IsClopen _ (topo D) (cone D n p) := by
  letI := topo D
  constructor
  · rw [← isOpen_compl_iff]
    apply (open_iff D _).mpr
    intro q hq
    obtain ⟨m,hm⟩ := cone_stable D n p q
    exact ⟨m, fun r hr hn => hq ((hm r hr).mp hn)⟩
  · apply (open_iff D _).mpr
    intro q hq
    obtain ⟨m,hm⟩ := cone_stable D n p q
    exact ⟨m, fun r hr => (hm r hr).mpr hq⟩

lemma only_center {n : ℕ} {p q : X Y} (hn : ∀ j ∈ q.1, j < n) (hq : q ∈ cone D n p) : q = p := by
  rcases hq with h | ⟨j,l,e,hj,_,_⟩
  · exact h
  · exfalso
    exact (not_lt_of_ge hj) (hn j (by rw [e]; simp))

lemma t35 : @T35Space _ (topo D) := by
  classical
  letI := topo D
  letI : T1Space (X Y) := by
    constructor
    intro q
    rw [← isOpen_compl_iff]
    apply (open_iff D _).mpr
    intro p hp
    obtain ⟨n,hn⟩ := big q.1
    refine ⟨n, fun r hr h => ?_⟩
    have e : r = q := mem_singleton_iff.mp h
    subst r
    exact hp (mem_singleton_iff.mpr (only_center D hn hr).symm)
  refine { toT0Space := inferInstance, completely_regular := ?_ }
  intro p K hK hp
  obtain ⟨n,hn⟩ := (open_iff D _).mp hK.isOpen_compl p hp
  let s := cone D n p
  let f : X Y → unitInterval := s.piecewise (fun _ => 0) (fun _ => 1)
  refine ⟨f, Continuous.piecewise ?_ continuous_const continuous_const, ?_, ?_⟩
  · intro q hq
    rw [(cone_clopen D n p).frontier_eq] at hq
    exact hq.elim
  · exact piecewise_eq_of_mem _ _ _ (self_cone D n p)
  · intro q hq
    have hqs : q ∉ s := fun hs => hn hs hq
    exact piecewise_eq_of_notMem _ _ _ hqs

lemma develop : @HasDevelopment _ (topo D) := by
  letI := topo D
  let C : ℕ → X Y → Opens (X Y) := fun n p => ⟨cone D n p, (cone_clopen D n p).isOpen⟩
  refine ⟨fun n => range (C n), ?_, ?_⟩
  · intro n
    apply SetLike.coe_injective
    rw [Opens.coe_iSup, Opens.coe_top]
    exact eq_univ_of_forall fun p => mem_iUnion.mpr ⟨⟨C n p, mem_range_self p⟩, self_cone D n p⟩
  · intro p
    refine ⟨fun s => ?_⟩
    constructor
    · intro h
      obtain ⟨v,hvs,hv,hpv⟩ := mem_nhds_iff.mp h
      obtain ⟨k,hk⟩ := (open_iff D _).mp hv p hpv
      obtain ⟨m,hm⟩ := big p.1
      refine ⟨max m k, trivial, ?_⟩
      intro q hq
      obtain ⟨u,hu⟩ := mem_iUnion.mp hq
      obtain ⟨hu,hpu,hqu⟩ := mem_iUnion₂.mp hu
      obtain ⟨a,rfl⟩ := hu
      have hp : p = a := only_center D (fun j hj => (hm j hj).trans_le (le_max_left _ _)) hpu
      subst a
      exact hvs (hk (anti_cone D (le_max_right _ _) p hqu))
    · rintro ⟨n,_,hn⟩
      apply mem_of_superset ((cone_clopen D n p).isOpen.mem_nhds (self_cone D n p))
      intro q hq
      apply hn
      exact mem_iUnion.mpr ⟨C n p, mem_iUnion₂.mpr ⟨mem_range_self p, self_cone D n p, hq⟩⟩

lemma weak : @WeaklyLindelof _ (topo D) := by
  classical
  letI := topo D
  intro U hU
  have hcov : (⋃ u : U, (u.val : Set (X Y))) = univ := by
    rw [← Opens.coe_iSup]
    exact congrArg (fun s : Opens (X Y) => (s : Set (X Y))) hU
  have hex (p : X Y) : ∃ u : U, ∃ n, cone D n p ⊆ (u.val : Set (X Y)) := by
    have hp : p ∈ ⋃ u : U, (u.val : Set (X Y)) := by rw [hcov]; trivial
    obtain ⟨u,hu⟩ := mem_iUnion.mp hp
    obtain ⟨n,hn⟩ := (open_iff D _).mp u.val.isOpen p hu
    exact ⟨u,n,hn⟩
  choose u n hn using hex
  have hsel (a : List ℕ) (k : ℕ) := D.selection (fun y => max k (n (a,y)))
  choose A hA hcover using hsel
  let V : Set (Opens (X Y)) := ⋃ a : List ℕ, ⋃ k : ℕ, (fun y => (u (a,y)).val) '' A a k
  refine ⟨V, ?_, countable_iUnion (fun a => countable_iUnion (fun k => (hA a k).image _)), ?_⟩
  · intro v hv
    obtain ⟨a,k,ha⟩ := mem_iUnion₂.mp hv
    obtain ⟨y,hy,rfl⟩ := ha
    exact (u (a,y)).property
  · apply dense_iff_inter_open.mpr
    rintro S hs ⟨p,hp⟩
    obtain ⟨k,hk⟩ := (open_iff D _).mp hs p hp
    obtain ⟨y,hy,hyp⟩ := hcover p.1 k p.2
    let j := max k (n (p.1,y))
    let q : X Y := (p.1 ++ [j],p.2)
    have hq : q ∈ cone D k p := (extend_cone D k p j [] _).mpr ⟨le_max_left _ _, by simp, D.self _ _⟩
    have hq' : q ∈ cone D (n (p.1,y)) (p.1,y) := (extend_cone D _ (p.1,y) j [] _).mpr
      ⟨le_max_right _ _, by simp, hyp⟩
    have hu : (u (p.1,y)).val ∈ V := mem_iUnion₂.mpr ⟨p.1, k, y, hy, rfl⟩
    exact ⟨q, hk hq, mem_iUnion.mpr ⟨⟨_,hu⟩, hn _ hq'⟩⟩

end

abbrev Cantor := ℕ → Bool
abbrev Y₀ := Bool × Cantor

def cylinder (n : ℕ) (x : Cantor) : Set Cantor := {y | ∀ i < n, y i = x i}

def lab (n : ℕ) (y : Y₀) : Set Y₀ :=
  if y.1 = true then {y} else {z | z.2 ∈ cylinder n y.2 ∧ z ≠ (true,y.2)}

lemma lab_upper (n : ℕ) (x : Cantor) : lab n (true,x) = {(true,x)} := by simp [lab]

lemma lab_lower (n : ℕ) (x : Cantor) (z : Y₀) :
    z ∈ lab n (false,x) ↔ z.2 ∈ cylinder n x ∧ z ≠ (true,x) := by simp [lab]

lemma lab_self (n : ℕ) (y : Y₀) : y ∈ lab n y := by
  rcases y with ⟨_ | _,x⟩
  · simp [lab_lower, cylinder]
  · simp [lab_upper]

lemma lab_agrees {n : ℕ} {y z : Y₀} (h : z ∈ lab n y) : z.2 ∈ cylinder n y.2 := by
  rcases y with ⟨_ | _,x⟩
  · exact ((lab_lower _ _ _).mp h).1
  · rw [lab_upper, mem_singleton_iff] at h
    subst z
    exact fun _ _ => rfl

lemma lab_anti {m n : ℕ} (h : m ≤ n) (y : Y₀) : lab n y ⊆ lab m y := by
  rcases y with ⟨_ | _,x⟩
  · intro z hz
    obtain ⟨ha,hb⟩ := (lab_lower _ _ _).mp hz
    exact (lab_lower _ _ _).mpr ⟨fun i hi => ha i (hi.trans_le h), hb⟩
  · simp only [lab_upper, subset_rfl]

lemma differing {x y : Cantor} (h : x ≠ y) : ∃ i, x i ≠ y i := by
  by_contra! hn
  exact h (funext hn)

lemma lab_away {x : Cantor} {z : Y₀} (h : z ≠ (true,x)) :
    ∃ m, (true,x) ∉ lab m z := by
  rcases z with ⟨_ | _,y⟩
  · by_cases he : x = y
    · subst y
      exact ⟨0, fun hm => ((lab_lower _ _ _).mp hm).2 rfl⟩
    · obtain ⟨i,hi⟩ := differing he
      exact ⟨i+1, fun hm => hi (lab_agrees hm i (Nat.lt_succ_self _))⟩
  · exact ⟨0, by simpa [lab_upper, eq_comm] using h⟩

lemma lab_stable (j : ℕ) (y z : Y₀) : ∃ m, ∀ w ∈ lab m z,
    (w ∈ lab j y ↔ z ∈ lab j y) := by
  rcases z with ⟨_ | _,b⟩
  · rcases y with ⟨_ | _,a⟩
    · obtain ⟨k,hk⟩ := lab_away (x := a) (z := (false,b)) (by simp)
      refine ⟨max j k, fun w hw => ?_⟩
      have hn : w ≠ (true,a) := by
        rintro rfl
        exact hk (lab_anti (le_max_right _ _) _ hw)
      have hw' := lab_agrees (lab_anti (le_max_left _ _) _ hw)
      simp only [lab_lower, hn, ne_eq, Prod.mk.injEq, Bool.false_eq_true, false_and,
        not_false_eq_true, and_true]
      change (∀ i < j, w.2 i = a i) ↔ ∀ i < j, b i = a i
      exact forall_congr' fun i => imp_congr_right fun hi => by rw [hw' i hi]
    · obtain ⟨k,hk⟩ := lab_away (x := a) (z := (false,b)) (by simp)
      exact ⟨k, fun w hw => iff_of_false (by rintro h; rw [lab_upper, mem_singleton_iff] at h; exact hk (h ▸ hw)) (by simp [lab_upper])⟩
  · refine ⟨0, fun w hw => ?_⟩
    rw [lab_upper, mem_singleton_iff] at hw
    subst w
    rfl

lemma lab_sep (y z : Y₀) (h : y ≠ z) : ∃ m, Disjoint (lab m y) (lab m z) := by
  by_cases he : y.2 = z.2
  · rcases y with ⟨_ | _,a⟩ <;> rcases z with ⟨_ | _,b⟩
    · exact (h (Prod.ext rfl he)).elim
    · exact ⟨0, disjoint_left.mpr (fun w hy hz => by
        rw [lab_upper, mem_singleton_iff] at hz
        subst w
        exact ((lab_lower _ _ _).mp hy).2 (Prod.ext rfl he.symm))⟩
    · exact ⟨0, disjoint_left.mpr (fun w hy hz => by
        rw [lab_upper, mem_singleton_iff] at hy
        subst w
        exact ((lab_lower _ _ _).mp hz).2 (Prod.ext rfl he))⟩
    · exact (h (Prod.ext rfl he)).elim
  · obtain ⟨i,hi⟩ := differing he
    exact ⟨i+1, disjoint_left.mpr (fun w hw hz => hi
      ((lab_agrees hw i (Nat.lt_succ_self _)).symm.trans (lab_agrees hz i (Nat.lt_succ_self _))))⟩

lemma cylinder_open (n : ℕ) (x : Cantor) : IsOpen (cylinder n x) := by
  have he : cylinder n x = ⋂ i : Fin n, (fun y : Cantor => y i) ⁻¹' {x i} := by
    ext y
    simp only [cylinder, mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
    exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i,hi⟩⟩
  rw [he]
  exact isOpen_iInter_of_finite (fun i => (isOpen_discrete _).preimage (continuous_apply (i : ℕ)))

lemma lab_selection (f : Y₀ → ℕ) : ∃ A : Set Y₀, A.Countable ∧ ∀ z, ∃ y ∈ A, z ∈ lab (f y) y := by
  classical
  let C := fun x : Cantor => cylinder (f (false,x)) x
  have hc : (univ : Set Cantor) ⊆ ⋃ x, C x := fun x _ => mem_iUnion.mpr ⟨x,fun _ _ => rfl⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover C (fun x => cylinder_open _ x) hc
  let A := (fun x : Cantor => (false,x)) '' (t : Set Cantor) ∪ (fun x : Cantor => (true,x)) '' (t : Set Cantor)
  refine ⟨A, (t.finite_toSet.countable.image _).union (t.finite_toSet.countable.image _), ?_⟩
  intro z
  by_cases h : z.2 ∈ t ∧ z.1 = true
  · exact ⟨z, Or.inr ⟨z.2,h.1,Prod.ext h.2.symm rfl⟩, lab_self _ _⟩
  · obtain ⟨x,hx,hz⟩ := mem_iUnion₂.mp (ht (mem_univ z.2))
    refine ⟨(false,x), Or.inl ⟨x,hx,rfl⟩, (lab_lower _ _ _).mpr ⟨hz, ?_⟩⟩
    rintro rfl
    exact h ⟨hx,rfl⟩

def labels : Labels Y₀ := ⟨lab, lab_self, lab_anti, lab_stable, lab_sep, lab_selection⟩

lemma cant_unc : ¬ (univ : Set Cantor).Countable := by
  intro h
  obtain ⟨f,hf⟩ := h.exists_eq_range ⟨fun _ => false, mem_univ _⟩
  have hm : (fun i => !(f i i)) ∈ range f := hf ▸ mem_univ _
  obtain ⟨i,hi⟩ := hm
  have he := congrFun hi i
  cases hh : f i i <;> simp [hh] at he

lemma cone_label (x : Cantor) {q : X Y₀} (hq : q ∈ cone labels 0 ([],(true,x))) : q.2 = (true,x) := by
  rcases hq with rfl | ⟨j,l,_,_,_,h⟩
  · rfl
  · change q.2 ∈ lab j (true,x) at h
    simpa [lab_upper] using h

lemma nonccc : @FailsCCC _ (topo labels) := by
  letI := topo labels
  let C : Cantor → Opens (X Y₀) := fun x => ⟨cone labels 0 ([],(true,x)), (cone_clopen labels 0 _).isOpen⟩
  have hC : Function.Injective C := by
    intro x y e
    have h : ([],(true,x)) ∈ (C y : Set (X Y₀)) := e ▸ self_cone labels 0 ([],(true,x))
    exact congrArg Prod.snd (cone_label y h)
  refine ⟨range C, ?_, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨_, self_cone labels 0 ([],(true,x))⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
    refine disjoint_left.mpr fun q hq hr => h (congrArg C ?_)
    exact congrArg Prod.snd ((cone_label x hq).symm.trans (cone_label y hr))
  · intro h
    apply cant_unc
    refine (h.preimage hC).mono ?_
    exact fun x _ => mem_range_self x

end MooreWork

theorem OMA.solution : type_of% @OMA.S_mo_269471.main := by
  exact ⟨MooreWork.X MooreWork.Y₀, MooreWork.topo MooreWork.labels, MooreWork.weak _, MooreWork.t35 _,
    MooreWork.develop _, MooreWork.nonccc⟩