import OMAStatements.S_mo_459636

namespace OMA.Mo459636
open OMA.S_mo_459636 FirstOrder Set

variable {L : Language} (A : L.Structure ℕ)

abbrev op (n : ℕ) (f : L.Functions n) := @Language.Structure.funMap L ℕ A n f

lemma cong_iff (hL : L.IsAlgebraic) (R : Setoid ℕ) : IsCongruence A R ↔
    ∀ n (f : L.Functions n) (x y : Fin n → ℕ), (∀ i, R.r (x i) (y i)) →
      R.r (op A n f x) (op A n f y) := by
  constructor
  · rintro ⟨B, rfl⟩ n f x y h
    exact @Language.Prestructure.fun_equiv L ℕ R B n f x y h
  · intro h
    exact ⟨{ toStructure := A
             fun_equiv := fun {_ f} x y e => h _ f x y e
             rel_equiv := fun {n r} _ _ _ => ((hL n).false r).elim }, rfl⟩

def Stable (g : ℕ → ℕ) : Prop :=
  ∀ R : Setoid ℕ, IsCongruence A R → ∀ x y, R.r x y → R.r (g x) (g y)

abbrev Pair := ℕ × ℕ

def Edges (p : Pair) (u v : ℕ) : Prop :=
  ∃ g : ℕ → ℕ, Stable A g ∧ g p.1 = u ∧ g p.2 = v

def core {β : Type} (c : ℕ → β) : Setoid ℕ where
  r x y := ∀ g, Stable A g → c (g x) = c (g y)
  iseqv := ⟨fun _ _ _ => rfl, fun h g hg => (h g hg).symm,
    fun h j g hg => (h g hg).trans (j g hg)⟩

lemma core_cong (hL : L.IsAlgebraic) {β : Type} (c : ℕ → β) :
    IsCongruence A (core A c) := by
  classical
  apply (cong_iff A hL _).2
  intro n f x y hxy
  have H (s : Finset (Fin n)) : (core A c).r (op A n f x) (op A n f (s.piecewise y x)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (core A c).refl (op A n f x)
    | @insert i s hi ih =>
      apply (core A c).trans ih
      let z := s.piecewise y x
      let k := fun a => op A n f (Function.update z i a)
      have hk : Stable A k := by
        intro R hR a b hab
        apply (cong_iff A hL R).1 hR
        intro j
        by_cases e : j = i
        · subst j; simpa [z, Function.update] using hab
        · simpa [Function.update, e] using R.refl (z j)
      have e₁ : Function.update z i (x i) = z := by
        ext j
        by_cases e : j = i
        · subst j; simp [z, hi]
        · simp [Function.update, e]
      have e₂ : Function.update z i (y i) = (insert i s).piecewise y x := by
        ext j
        by_cases e : j = i
        · subst j; simp
        · simp [z, Function.update, e, Finset.piecewise]
      have he : (core A c).r (k (x i)) (k (y i)) := by
        intro g hg
        exact hxy i (g ∘ k) (fun R hR a b hab => hg R hR _ _ (hk R hR a b hab))
      simpa only [k, e₁, e₂] using he
  simpa using H Finset.univ

lemma core_greatest (hL : L.IsAlgebraic) {β : Type} (c : ℕ → β) :
    IsGreatest {S : Setoid ℕ | IsCongruence A S ∧ S ≤ Setoid.ker c} (core A c) := by
  refine ⟨⟨core_cong A hL c, ?_⟩, ?_⟩
  · intro a b h
    exact h id (fun _ _ _ _ h => h)
  · intro S hS a b hab g hg
    exact hS.2 (hg S hS.1 a b hab)

lemma coloring_of_para (hL : L.IsAlgebraic) (R : Setoid ℕ) (h : IsParafinite A R) :
    ∃ k : ℕ, ∃ c : ℕ → Fin (k+1), (∀ x y, R.r x y → c x = c y) ∧
      ∀ p : Pair, ¬ R.r p.1 p.2 → ∃ u v, Edges A p u v ∧ c u ≠ c v := by
  classical
  obtain ⟨E, hE, h⟩ := h
  letI : Finite (Quotient E) := hE
  letI := Fintype.ofFinite (Quotient E)
  let k := Fintype.card (Quotient E)
  let c : ℕ → Fin (k+1) := fun x => (Fintype.equivFin (Quotient E) (Quotient.mk E x)).castSucc
  have he : Setoid.ker c = E := by
    ext x y
    change c x = c y ↔ E.r x y
    simp [c, Quotient.eq]
  have hh := core_greatest A hL c
  rw [he] at hh
  have hr : R = core A c := h.unique hh
  refine ⟨k, c, fun x y e => ?_, ?_⟩
  · exact (core_greatest A hL c).1.2 (hr ▸ e)
  · intro p hp
    rw [hr] at hp
    change ¬ (∀ g, Stable A g → c (g p.1) = c (g p.2)) at hp
    push Not at hp
    obtain ⟨g, hg, hne⟩ := hp
    exact ⟨g p.1, g p.2, ⟨g, hg, rfl, rfl⟩, hne⟩

lemma para_of_coloring (hL : L.IsAlgebraic) (R : Setoid ℕ) (hR : IsCongruence A R)
    {β : Type} [Finite β] (c : ℕ → β) (hc : ∀ x y, R.r x y → c x = c y)
    (hd : ∀ p : Pair, ¬ R.r p.1 p.2 → ∃ u v, Edges A p u v ∧ c u ≠ c v) :
    IsParafinite A R := by
  classical
  let E := Setoid.ker c
  let f : Quotient E → β := Quotient.lift c (fun _ _ h => h)
  have hf : Function.Injective f := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    exact fun x y h => Quotient.sound h
  have hr : R = core A c := by
    ext x y
    constructor
    · intro h g hg
      exact hc _ _ (hg R hR x y h)
    · intro h
      by_contra hn
      obtain ⟨_, _, ⟨g, hg, rfl, rfl⟩, hne⟩ := hd (x,y) hn
      exact hne (h g hg)
  exact ⟨E, Finite.of_injective f hf, hr ▸ core_greatest A hL c⟩

section
variable {X I : Type}

def hits {C : Type} (D : X → X → Prop) (c : X → C) : Prop :=
  ∃ x y, D x y ∧ c x ≠ c y

def bounded (D : X → X → Prop) : Prop :=
  ∃ s : Finset X, ∀ x y, D x y → x ∈ s ∧ y ∈ s

lemma isOpen_hits {C : Type} [TopologicalSpace C] [T2Space C] (D : X → X → Prop) :
    IsOpen {c : X → C | hits D c} := by
  have he : {c : X → C | hits D c} = ⋃ x, ⋃ y, ⋃ (_ : D x y), {c | c x ≠ c y} := by
    ext c
    simp [hits]
  rw [he]
  exact isOpen_iUnion fun x => isOpen_iUnion fun y => isOpen_iUnion fun _ =>
    isOpen_ne_fun (continuous_apply x) (continuous_apply y)

lemma isClosed_hits {C : Type} [TopologicalSpace C] [DiscreteTopology C]
    (D : X → X → Prop) (h : bounded D) : IsClosed {c : X → C | hits D c} := by
  classical
  obtain ⟨s, hs⟩ := h
  rw [show {c : X → C | hits D c} = ⋃ x : s, ⋃ y : s, {c | D x y ∧ c x ≠ c y} by
    ext c
    simp only [mem_ofPred_eq, mem_iUnion, hits]
    constructor
    · rintro ⟨x,y,h,hn⟩
      exact ⟨⟨x, (hs x y h).1⟩, ⟨y, (hs x y h).2⟩, h, hn⟩
    · rintro ⟨x,y,h,hn⟩
      exact ⟨x,y,h,hn⟩]
  refine isClosed_iUnion_of_finite fun x => isClosed_iUnion_of_finite fun y => ?_
  change IsClosed ((fun c : X → C => (c x, c y)) ⁻¹' {p : C × C | D x y ∧ p.1 ≠ p.2})
  exact (isClosed_discrete _).preimage
    ((continuous_apply (x : X)).prodMk (continuous_apply (y : X)))

lemma change_one {s : Finset X} (f : X → Bool) {x y : X} (hne : x ≠ y) (hx : x ∉ s) :
    ∃ g : X → Bool, (∀ z ∈ s, g z = f z) ∧ g x ≠ g y := by
  classical
  refine ⟨Function.update f x (!f y), ?_, ?_⟩
  · intro z hz
    have hzx : z ≠ x := by intro h; exact hx (h ▸ hz)
    rw [Function.update_of_ne hzx]
  · rw [Function.update_self, Function.update_of_ne hne.symm]
    cases f y <;> simp

lemma dense_hits (D : X → X → Prop) (hd : ∀ x y, D x y → x ≠ y)
    (h : ¬ bounded D) :
    letI : TopologicalSpace Bool := ⊥
    Dense {c : X → Bool | hits D c} := by
  classical
  letI : TopologicalSpace Bool := ⊥
  haveI : DiscreteTopology Bool := ⟨rfl⟩
  intro f
  apply mem_closure_iff_nhds.2
  intro U hU
  rw [nhds_pi] at hU
  have hb (x : X) : (nhds (f x)).HasBasis (fun _ : Unit => True) (fun _ => {f x}) := by
    rw [nhds_discrete]
    exact Filter.hasBasis_pure _
  obtain ⟨⟨s, _⟩, ⟨hs, _⟩, hsub⟩ := (Filter.hasBasis_pi hb).mem_iff.1 hU
  have hs' : ¬ ∀ x y, D x y → x ∈ hs.toFinset ∧ y ∈ hs.toFinset := fun ht => h ⟨_, ht⟩
  push Not at hs'
  obtain ⟨x,y,hxy,hn⟩ := hs'
  have ex : ∃ g : X → Bool, (∀ z ∈ hs.toFinset, g z = f z) ∧ g x ≠ g y := by
    by_cases hx : x ∈ hs.toFinset
    · obtain ⟨g, hg, hne⟩ := change_one f (hd x y hxy).symm (hn hx)
      exact ⟨g, hg, hne.symm⟩
    · exact change_one f (hd x y hxy) hx
  obtain ⟨g,hg,hne⟩ := ex
  exact ⟨g, hsub (fun z hz => hg z (hs.mem_toFinset.2 hz)), x, y, hxy, hne⟩

lemma generic [Countable I] (D : I → X → X → Prop) (hd : ∀ i x y, D i x y → x ≠ y) :
    ∃ g : X → Bool, ∀ i, ¬ bounded (D i) → hits (D i) g := by
  letI : TopologicalSpace Bool := ⊥
  haveI : DiscreteTopology Bool := ⟨rfl⟩
  haveI : CompactSpace Bool := Finite.compactSpace
  let J := {i : I // ¬ bounded (D i)}
  let U : J → Set (X → Bool) := fun i => {g | hits (D i.val) g}
  have h : Dense (⋂ i, U i) := dense_iInter_of_isOpen
    (fun i => isOpen_hits (D i.val)) (fun i => dense_hits _ (hd i.val) i.property)
  obtain ⟨g,hg⟩ := h.nonempty
  exact ⟨g, fun i hi => mem_iInter.1 hg (⟨i,hi⟩ : J)⟩

lemma compact_colors (D : I → X → X → Prop) (active : I → Prop) (k : ℕ)
    (hs : ∀ i, active i → bounded (D i))
    (h : ∀ F : Finset I, (∀ i ∈ F, active i) →
      ∃ c : X → Fin (k+1), ∀ i ∈ F, hits (D i) c) :
    ∃ c : X → Fin (k+1), ∀ i, active i → hits (D i) c := by
  classical
  letI : TopologicalSpace (Fin (k+1)) := ⊥
  haveI : DiscreteTopology (Fin (k+1)) := ⟨rfl⟩
  haveI : CompactSpace (Fin (k+1)) := Finite.compactSpace
  let K := {i : I // active i}
  let U : K → Set (X → Fin (k+1)) := fun i => {c | hits (D i.val) c}
  obtain ⟨c, _, hc⟩ := (isCompact_univ (X := X → Fin (k+1))).inter_iInter_nonempty U
    (fun i => isClosed_hits _ (hs i.val i.property)) (fun F => by
      obtain ⟨c,hc⟩ := h (F.image Subtype.val) (by
        intro i hi
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.1 hi
        exact j.property)
      exact ⟨c, mem_univ c, mem_iInter.2 fun i => mem_iInter.2 fun hi =>
        hc i.val (Finset.mem_image_of_mem _ hi)⟩)
  exact ⟨c, fun i hi => mem_iInter.1 hc (⟨i,hi⟩ : K)⟩
end

variable (E : Pair → ℕ → ℕ → Prop)

def small (r : ℕ → ℕ → Prop) (p : Pair) : Prop :=
  ∃ s : Finset ℕ, ∀ u v, E p u v → ¬ r u v → (∃ a : s, r u a) ∧ (∃ b : s, r v b)

def active (r : ℕ → ℕ → Prop) (p : Pair) : Prop := ¬ r p.1 p.2 ∧ small E r p

def witness (r : ℕ → ℕ → Prop) (k : ℕ) (F : Finset Pair) : Prop :=
  ∃ w : F → Bool → ℕ, ∃ c : F → Bool → Fin (k+1),
    (∀ i, E i.val (w i false) (w i true) ∧ c i false ≠ c i true) ∧
    ∀ i j b d, r (w i b) (w j d) → c i b = c j d

def test (r : ℕ → ℕ → Prop) (k : ℕ) : Prop :=
  ∀ F : Finset Pair, (∀ i : F, active E r i.val) → witness E r k F

variable (R : Setoid ℕ)

abbrev q := Quotient.mk R

def edgeQ (p : Pair) (x y : Quotient R) : Prop :=
  x ≠ y ∧ ∃ u v, E p u v ∧ q R u = x ∧ q R v = y

lemma bounded_iff (p : Pair) : bounded (edgeQ E R p) ↔ small E R.r p := by
  classical
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.image Quotient.out, ?_⟩
    intro u v h hn
    obtain ⟨hu,hv⟩ := hs (q R u) (q R v) ⟨fun h => hn (Quotient.exact h), u,v,h,rfl,rfl⟩
    have aux (w : ℕ) (hw : q R w ∈ s) : ∃ a : s.image Quotient.out, R.r w a := by
      refine ⟨⟨(q R w).out, Finset.mem_image_of_mem _ hw⟩, Quotient.exact ?_⟩
      exact (Quotient.out_eq (q R w)).symm
    exact ⟨aux u hu, aux v hv⟩
  · rintro ⟨s, hs⟩
    refine ⟨s.image (q R), ?_⟩
    rintro x y ⟨hne,u,v,he,rfl,rfl⟩
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hs u v he (fun hv => hne (Quotient.sound hv))
    exact ⟨Finset.mem_image.2 ⟨a, a.property, (Quotient.sound ha).symm⟩,
      Finset.mem_image.2 ⟨b, b.property, (Quotient.sound hb).symm⟩⟩

lemma hits_iff {C : Type} (p : Pair) (c : Quotient R → C) : hits (edgeQ E R p) c ↔
    ∃ u v, E p u v ∧ c (q R u) ≠ c (q R v) := by
  constructor
  · rintro ⟨x,y,⟨_,u,v,he,rfl,rfl⟩,hn⟩
    exact ⟨u,v,he,hn⟩
  · rintro ⟨u,v,he,hn⟩
    exact ⟨_,_,⟨fun h => hn (congrArg c h),u,v,he,rfl,rfl⟩,hn⟩

lemma witness_iff (k : ℕ) (F : Finset Pair) : witness E R.r k F ↔
    ∃ c : Quotient R → Fin (k+1), ∀ i ∈ F, hits (edgeQ E R i) c := by
  classical
  constructor
  · rintro ⟨w,c,hE,hc⟩
    let f : Quotient R → Fin (k+1) := fun x =>
      if h : ∃ t : F × Bool, q R (w t.1 t.2) = x then c h.choose.1 h.choose.2 else 0
    have hf (i : F) (b : Bool) : f (q R (w i b)) = c i b := by
      have h : ∃ t : F × Bool, q R (w t.1 t.2) = q R (w i b) := ⟨(i,b),rfl⟩
      simp only [f, dif_pos h]
      exact hc _ _ _ _ (Quotient.exact h.choose_spec)
    refine ⟨f, fun i hi => (hits_iff E R i f).2 ?_⟩
    let j : F := ⟨i,hi⟩
    exact ⟨w j false, w j true, (hE j).1, by rw [hf, hf]; exact (hE j).2⟩
  · rintro ⟨c,hc⟩
    have h (i : F) := (hits_iff E R i c).1 (hc i i.property)
    choose u v hv using h
    let w : F → Bool → ℕ := fun i b => if b then v i else u i
    refine ⟨w, fun i b => c (q R (w i b)), ?_, ?_⟩
    · intro i
      simpa [w] using hv i
    · intro i j b d h
      exact congrArg c (Quotient.sound h)

lemma criterion (hL : L.IsAlgebraic) (hR : IsCongruence A R) :
    IsParafinite A R ↔ ∃ k, test (Edges A) R.r k := by
  constructor
  · intro h
    obtain ⟨k,c,hc,hd⟩ := coloring_of_para A hL R h
    let cq : Quotient R → Fin (k+1) := Quotient.lift c hc
    refine ⟨k, fun F hf => (witness_iff (Edges A) R k F).2 ⟨cq, ?_⟩⟩
    intro i hi
    exact (hits_iff (Edges A) R i cq).2 (hd i (hf ⟨i,hi⟩).1)
  · rintro ⟨k, hk⟩
    obtain ⟨c,hc⟩ := compact_colors (edgeQ (Edges A) R) (active (Edges A) R.r) k
      (fun i hi => (bounded_iff (Edges A) R i).2 hi.2)
      (fun F h => (witness_iff (Edges A) R k F).1 (hk F (fun i => h i i.property)))
    obtain ⟨g,hg⟩ := generic (edgeQ (Edges A) R) (fun _ _ _ h => h.1)
    refine para_of_coloring A hL R hR (fun x => (c (q R x),g (q R x))) (fun x y hr => ?_) ?_
    · exact congrArg (fun z => (c z,g z)) (Quotient.sound hr)
    · intro p hp
      by_cases hs : small (Edges A) R.r p
      · obtain ⟨u,v,he,hn⟩ := (hits_iff (Edges A) R p c).1 (hc p ⟨hp,hs⟩)
        exact ⟨u,v,he,fun e => hn (congrArg Prod.fst e)⟩
      · obtain ⟨u,v,he,hn⟩ := (hits_iff (Edges A) R p g).1
          (hg p (fun hb => hs ((bounded_iff (Edges A) R p).1 hb)))
        exact ⟨u,v,he,fun e => hn (congrArg Prod.snd e)⟩

section
variable {Y J : Type} [MeasurableSpace Y]

lemma mAll [Countable J] {P : J → Y → Prop} (h : ∀ i, MeasurableSet {y | P i y}) :
    MeasurableSet {y | ∀ i, P i y} := by
  convert MeasurableSet.iInter h using 1
  ext y; simp

lemma mEx [Countable J] {P : J → Y → Prop} (h : ∀ i, MeasurableSet {y | P i y}) :
    MeasurableSet {y | ∃ i, P i y} := by
  convert MeasurableSet.iUnion h using 1
  ext y; simp

lemma mAnd {P Q : Y → Prop} (hP : MeasurableSet {y | P y}) (hQ : MeasurableSet {y | Q y}) :
    MeasurableSet {y | P y ∧ Q y} := hP.inter hQ

lemma mImp {P Q : Y → Prop} (hP : MeasurableSet {y | P y}) (hQ : MeasurableSet {y | Q y}) :
    MeasurableSet {y | P y → Q y} := by
  classical
  convert hP.compl.union hQ using 1
  ext y; simp [imp_iff_not_or]

lemma mConst (p : Prop) : MeasurableSet {_y : Y | p} := by
  by_cases h : p <;> simp [h]

variable (r : Y → ℕ → ℕ → Prop)

lemma mSmall (hr : ∀ u v, MeasurableSet {y | r y u v}) (p : Pair) :
    MeasurableSet {y | small E (r y) p} := by
  unfold small
  refine mEx fun s => mAll fun u => mAll fun v => mImp (mConst _) (mImp (hr u v).compl ?_)
  exact mAnd (mEx fun a : s => hr u a) (mEx fun b : s => hr v b)

lemma mWitness (hr : ∀ u v, MeasurableSet {y | r y u v}) (k : ℕ) (F : Finset Pair) :
    MeasurableSet {y | witness E (r y) k F} := by
  unfold witness
  refine mEx fun w => mEx fun c => mAnd (mConst _) ?_
  exact mAll fun i => mAll fun j => mAll fun b => mAll fun d => mImp (hr _ _) (mConst _)

lemma mTests (hr : ∀ u v, MeasurableSet {y | r y u v}) : MeasurableSet {y | ∃ k, test E (r y) k} := by
  apply mEx
  intro k
  unfold test
  refine mAll fun F => mImp (mAll fun i => ?_) (mWitness E r hr k F)
  exact mAnd (hr i.val.1 i.val.2).compl (mSmall E r hr i.val)
end

def rr (c : ↥(congruenceSpace A)) (x y : ℕ) : Prop := c.val (x,y) = true

lemma rr_code (c : ↥(congruenceSpace A)) (hc : c.val = relationCode R) : rr A c = R.r := by
  classical
  funext x y
  rw [rr, hc]
  simp [relationCode, Set.boolIndicator]

section
variable [TopologicalSpace Bool] [DiscreteTopology Bool]

lemma mRR (u v : ℕ) : @MeasurableSet _ (borel ↥(congruenceSpace A)) {c | rr A c u v} := by
  letI : MeasurableSpace ↥(congruenceSpace A) := borel _
  haveI : BorelSpace ↥(congruenceSpace A) := ⟨rfl⟩
  let f : ↥(congruenceSpace A) → Bool := fun c => c.val (u,v)
  have hf : Continuous f := (continuous_apply (u,v)).comp continuous_subtype_val
  exact (isClosed_singleton.preimage hf).measurableSet

lemma mPara (hL : L.IsAlgebraic) :
    @MeasurableSet _ (borel ↥(congruenceSpace A)) (parafiniteCongruences A) := by
  letI : MeasurableSpace ↥(congruenceSpace A) := borel _
  have he : parafiniteCongruences A = {c | ∃ k, test (Edges A) (rr A c) k} := by
    ext c
    obtain ⟨R,hR,hr⟩ := c.property
    change (∃ S, IsParafinite A S ∧ c.val = relationCode S) ↔ ∃ k, test (Edges A) (rr A c) k
    rw [rr_code A R c hr, ← criterion A R hL hR]
    constructor
    · rintro ⟨S,hS,hs⟩
      have h : R.r = S.r := (rr_code A R c hr).symm.trans (rr_code A S c hs)
      have e : R = S := by ext x y; rw [h]
      exact e.symm ▸ hS
    · exact fun h => ⟨R,h,hr⟩
  rw [he]
  exact mTests (Edges A) (rr A) (mRR A)
end
end OMA.Mo459636

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459636.main) := by
  letI : TopologicalSpace Bool := ⊥
  haveI : DiscreteTopology Bool := ⟨rfl⟩
  rintro ⟨⟨L,A,hL,_,h⟩,_⟩
  exact h (OMA.Mo459636.mPara A hL)
