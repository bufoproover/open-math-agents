import OMAStatements.S_mo_243861

open Set Filter Topology OMA.S_mo_243861

namespace Counter243861

universe u

instance : TopologicalSpace Bool := ⊥
instance : DiscreteTopology Bool := ⟨rfl⟩
instance : TopologicalSpace Prop := ⊥
instance : DiscreteTopology Prop := ⟨rfl⟩

abbrev K := ℕ × ℕ → Bool
abbrev A := ULift.{u} ℝ
abbrev I := ℕ × A.{u}
abbrev E := K × (I.{u} → Prop)

def stage (n : ℕ) : Set K := {q | ∀ i j, n ≤ i → q (i,j) = false}
def core : Set K := {q | ∀ n, q ∉ stage n}
def support (x : E.{u}) : Set I.{u} := x.2
def space : Set E.{u} := {x | (support x = ∅ → x.1 ∈ core) ∧ ∀ i ∈ support x, x.1 ∈ stage i.1}
abbrev X := ↥space.{u}
def target : Set X.{u} := {x | x.1.1 ∈ core}

lemma closed_stage (n : ℕ) : IsClosed (stage n) := by
  have h : stage n = ⋂ i : ℕ, ⋂ j : ℕ, ⋂ _ : n ≤ i, (fun q : K => q (i,j)) ⁻¹' {false} := by
    ext q
    simp [stage]
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_singleton.preimage (continuous_apply (i,j))

lemma mono_stage {m n : ℕ} (h : m ≤ n) : stage m ⊆ stage n := by
  intro q hq i j hi
  exact hq i j (h.trans hi)

lemma bar_target : IsBarGDelta target.{u} := by
  let U (n : ℕ) : Set X := (fun x : X => x.1.1) ⁻¹' (stage n)ᶜ
  have hopen (n : ℕ) : IsOpen (U n) := (closed_stage n).isOpen_compl.preimage
    (continuous_fst.comp continuous_subtype_val)
  have heq : target = ⋂ n, U n := by
    ext x
    simp [target, core, U]
  refine ⟨U, hopen, heq, ?_⟩
  ext x
  constructor
  · intro hx
    rw [heq, mem_iInter] at hx
    exact mem_iInter.mpr fun n => subset_closure (hx n)
  · intro hx
    have hnos (k : I) (hk : k ∈ support x.1) : False := by
      let V : Set X := (fun y : X => y.1.2 k) ⁻¹' {True}
      have ho : IsOpen V := (isOpen_discrete _).preimage
        ((continuous_apply k).comp (continuous_snd.comp continuous_subtype_val))
      have hm : x ∈ V := by
        change x.1.2 k = True
        exact eq_true hk
      obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp (mem_iInter.mp hx k.1) V ho hm
      have hy : k ∈ support y.1 := of_eq_true (show y.1.2 k = True from hyV)
      exact hyU (y.2.2 k hy)
    exact x.2.1 (eq_empty_iff_forall_notMem.mpr hnos)

def mark (q : K) (s : Set I.{u}) : E.{u} := (q, s)

def zeroNode (q : ↥core) : X.{u} := ⟨mark q.1 ∅, fun _ => q.2, fun _ h => False.elim h⟩

lemma lind_target : LindelofSpace (↥target.{u}) := by
  let emb (q : ↥core) : ↥target.{u} := ⟨zeroNode q, q.2⟩
  have hc : Continuous emb := (continuous_subtype_val.prodMk continuous_const).subtype_mk _ |>.subtype_mk _
  have hs : Function.Surjective emb := by
    intro x
    refine ⟨⟨x.1.1.1, x.2⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl ?_
    symm
    exact eq_empty_iff_forall_notMem.mpr fun k hk => x.2 k.1 (x.1.2.2 k hk)
  exact LindelofSpace.of_continuous_surjective hc hs

def oneNode (q : K) (k : I.{u}) (h : q ∈ stage k.1) : X.{u} :=
  ⟨mark q {k}, by
    refine ⟨fun he => (singleton_ne_empty k he).elim, ?_⟩
    intro i hi
    have hi' : i = k := mem_singleton_iff.mp hi
    subst i
    exact h⟩

def twoNode (q : K) (k l : I.{u}) (hk : q ∈ stage k.1) (hl : q ∈ stage l.1) : X.{u} :=
  ⟨mark q {k,l}, by
    constructor
    · intro h
      have hh : k ∈ ({k,l} : Set I) := by simp
      change ({k,l} : Set I) = ∅ at h
      rw [h] at hh
      exact False.elim hh
    · intro i hi
      change i ∈ ({k,l} : Set I) at hi
      simp only [mem_insert_iff, mem_singleton_iff] at hi
      rcases hi with rfl | rfl
      · exact hk
      · exact hl⟩

lemma tends_insert {D : Type*} {b : D → I.{u}} (hb : Function.Injective b)
    (q : K) (s : Set I.{u}) :
    Tendsto (fun d => mark q (insert (b d) s)) cofinite (𝓝 (mark q s)) := by
  refine tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
  apply tendsto_const_nhds.congr'
  have he : ∀ᶠ d in cofinite, b d ≠ i := hb.tendsto_cofinite.eventually (eventually_cofinite_ne i)
  filter_upwards [he] with d hd
  apply propext
  change (i ∈ s) ↔ (i ∈ insert (b d) s)
  simp [Ne.symm hd]

lemma tends_two {D : Type*} {b : D → I.{u}} (hb : Function.Injective b)
    (q : K) (k : I.{u}) (hk : q ∈ stage k.1) (h : ∀ d, q ∈ stage (b d).1) :
    Tendsto (fun d => twoNode q (b d) k (h d) hk) cofinite (𝓝 (oneNode q k hk)) := by
  apply tendsto_subtype_rng.mpr
  exact tends_insert hb q {k}

lemma two_swap (q : K) (k l : I.{u}) (hk : q ∈ stage k.1) (hl : q ∈ stage l.1) :
    twoNode q k l hk hl = twoNode q l k hl hk := by
  apply Subtype.ext
  exact Prod.ext rfl (by change ({k,l} : Set I) = {l,k}; ext i; simp [or_comm])

lemma cocountable_value {D : Type*} {g : D → ℝ} {r : ℝ}
    (hg : Tendsto g cofinite (𝓝 r)) : ∀ᶠ d in cocountable, g d = r := by
  have hh := hg.countable_compl_preimage_ker
  rw [ker_nhds] at hh
  exact mem_cocountable.mpr hh

instance {D : Type*} : CountableInterFilter (cocountable : Filter D) :=
  CardinalInterFilter.toCountableInterFilter _ Cardinal.aleph0_lt_aleph_one

instance : (cocountable : Filter A.{u}).NeBot := by
  rw [neBot_iff]
  intro h
  have hempty : (∅ : Set A.{u}) ∈ (cocountable : Filter A.{u}) := by rw [h]; simp
  have hh : (univ : Set A.{u}).Countable := by simpa only [compl_empty] using mem_cocountable.mp hempty
  exact not_countable (countable_univ_iff.mp hh)

lemma generic_same (f : X.{u} → ℝ) (hf : Continuous f) (q : K) (n m : ℕ)
    (hn : q ∈ stage n) (hm : q ∈ stage m) :
    ∀ᶠ a : A.{u} in cocountable, f (oneNode q (n,a) hn) = f (oneNode q (m,a) hm) := by
  let b (j : ℕ) : I.{u} := (n, ⟨(j : ℝ)⟩)
  have hb : Function.Injective b := by
    intro i j hij
    have he : (i : ℝ) = (j : ℝ) := congrArg (fun k : I.{u} => k.2.down) hij
    exact_mod_cast he
  have hcol (t : ℕ) (ht : q ∈ stage t) (j : ℕ) :
      ∀ᶠ a : A.{u} in cocountable,
        f (twoNode q (b j) (t,a) hn ht) = f (oneNode q (b j) hn) := by
    apply cocountable_value
    have hh := tends_two (b := fun a : A.{u} => (t,a))
      (fun _ _ h => congrArg Prod.snd h) q (b j) hn (fun _ => ht)
    have hc := (hf.tendsto (oneNode q (b j) hn)).comp hh
    simpa only [Function.comp_def, two_swap q (t, _) (b j)] using hc
  have hcols (t : ℕ) (ht : q ∈ stage t) := eventually_countable_forall.mpr (hcol t ht)
  filter_upwards [hcols n hn, hcols m hm] with a ha hb'
  have hlim (t : ℕ) (ht : q ∈ stage t) (he : ∀ j,
      f (twoNode q (b j) (t,a) hn ht) = f (oneNode q (b j) hn)) :
      Tendsto (fun j => f (oneNode q (b j) hn)) cofinite (𝓝 (f (oneNode q (t,a) ht))) := by
    exact ((hf.tendsto _).comp (tends_two hb q (t,a) ht (fun _ => hn))).congr' (Eventually.of_forall he)
  exact tendsto_nhds_unique (hlim n hn ha) (hlim m hm hb')

lemma compatible (f : X.{u} → ℝ) (hf : Continuous f) :
    ∃ a : A.{u}, ∀ n m, ∀ h : n ≤ m, ∀ q : ↥(stage n),
      f (oneNode q.1 (n,a) q.2) = f (oneNode q.1 (m,a) (mono_stage h q.2)) := by
  have (n : ℕ) : Nonempty (↥(stage n)) := ⟨⟨fun _ => false, by simp [stage]⟩⟩
  let d (n : ℕ) : ℕ → ↥(stage n) := TopologicalSpace.denseSeq _
  have hd (n : ℕ) : DenseRange (d n) := TopologicalSpace.denseRange_denseSeq _
  have he : ∀ᶠ a : A.{u} in cocountable, ∀ (n m j : ℕ) (h : n ≤ m),
      f (oneNode (d n j).1 (n,a) (d n j).2) =
        f (oneNode (d n j).1 (m,a) (mono_stage h (d n j).2)) := by
    apply eventually_countable_forall.mpr
    intro n
    apply eventually_countable_forall.mpr
    intro m
    apply eventually_countable_forall.mpr
    intro j
    by_cases h : n ≤ m
    · filter_upwards [generic_same f hf (d n j).1 n m (d n j).2 (mono_stage h (d n j).2)] with a ha _
      exact ha
    · exact Eventually.of_forall fun _ hm => (h hm).elim
  obtain ⟨a, ha⟩ := he.exists
  refine ⟨a, fun n m h q => ?_⟩
  let l (z : ↥(stage n)) := oneNode z.1 (n,a) z.2
  let r (z : ↥(stage n)) := oneNode z.1 (m,a) (mono_stage h z.2)
  have hl : Continuous l := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hr : Continuous r := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hEq : (f ∘ l) = (f ∘ r) := Continuous.ext_on (hd n) (hf.comp hl) (hf.comp hr) (by
    rintro _ ⟨j, rfl⟩
    exact ha n m j h)
  exact congrFun hEq q

lemma perturb (q : K) (i : ℕ) :
    Tendsto (fun j : ℕ => Function.update q (i,j) true) atTop (𝓝 q) := by
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop k.2] with j hj
  have hk : k ≠ (i,j) := fun h => (ne_of_lt hj) (congrArg Prod.snd h)
  exact (Function.update_of_ne hk true q).symm

lemma stage_perturb {n l : ℕ} (hnl : n < l) {q : K} (hq : q ∈ stage l) (j : ℕ) :
    Function.update q (n,j) true ∈ stage l \ stage n := by
  constructor
  · intro i k hik
    have hne : (i,k) ≠ (n,j) := fun h => (ne_of_gt (hnl.trans_le hik)) (congrArg Prod.fst h)
    rw [Function.update_of_ne hne]
    exact hq i k hik
  · intro hbad
    have h := hbad n j le_rfl
    simp at h

lemma baire_point (P : Set K) (hne : P.Nonempty)
    (hP : ∀ n : ℕ, P ⊆ closure (P \ stage n)) : ∃ q ∈ closure P, q ∈ core := by
  let B := closure P
  have : CompactSpace (↥B) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have : Nonempty (↥B) := by
    obtain ⟨q, hq⟩ := hne
    exact ⟨⟨q, subset_closure hq⟩⟩
  let V (n : ℕ) : Set (↥B) := Subtype.val ⁻¹' (stage n)ᶜ
  have ho (n : ℕ) : IsOpen (V n) := (closed_stage n).isOpen_compl.preimage continuous_subtype_val
  have hd (n : ℕ) : Dense (V n) := by
    apply Subtype.dense_iff.mpr
    refine (closure_minimal (hP n) isClosed_closure).trans (closure_mono ?_)
    intro q hq
    exact ⟨⟨q, subset_closure hq.1⟩, hq.2, rfl⟩
  obtain ⟨q, hq⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  exact ⟨q.1, q.2, fun n => mem_iInter.mp hq n⟩

lemma not_zero_target : ¬ IsFunctionallyClosed target.{u} := by
  rintro ⟨f, hz⟩
  let g (x : X.{u}) : ℝ := (f x).1
  have hg : Continuous g := continuous_subtype_val.comp f.continuous
  have hzero (x : X.{u}) : x ∈ target ↔ g x = 0 := by
    rw [hz]
    change f x = 0 ↔ (f x).1 = 0
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  obtain ⟨a, ha⟩ := compatible g hg
  let p : K := fun _ => false
  have hp : p ∈ stage 0 := fun _ _ _ => rfl
  have hp' : 0 < g (oneNode p (0,a) hp) := by
    apply lt_of_le_of_ne (f (oneNode p (0,a) hp)).2.1
    intro he
    exact (hzero _ |>.2 he.symm) 0 hp
  let ε := g (oneNode p (0,a) hp) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let P : Set K := {q | ∃ n : ℕ, ∃ h : q ∈ stage n, ε < g (oneNode q (n,a) h)}
  have hne : P.Nonempty := ⟨p, 0, hp, by dsimp [ε]; linarith⟩
  have hP (n : ℕ) : P ⊆ closure (P \ stage n) := by
    intro q hq
    obtain ⟨m, hm, hval⟩ := hq
    let l := max m (n+1)
    have hml : m ≤ l := le_max_left _ _
    have hnl : n < l := lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _)
    have hq' : q ∈ stage l := mono_stage hml hm
    let v (j : ℕ) : ↥(stage l) := ⟨Function.update q (n,j) true, (stage_perturb hnl hq' j).1⟩
    have hv : Tendsto v atTop (𝓝 (⟨q,hq'⟩ : ↥(stage l))) := tendsto_subtype_rng.mpr (perturb q n)
    let w (t : ↥(stage l)) := oneNode t.1 (l,a) t.2
    have hw : Continuous w := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
    have hv' : Tendsto (fun j => g (w (v j))) atTop (𝓝 (g (w ⟨q,hq'⟩))) :=
      ((hg.comp hw).tendsto _).comp hv
    have hval' : ε < g (w ⟨q,hq'⟩) := (ha m l hml ⟨q,hm⟩) ▸ hval
    have hmem : ∀ᶠ j in atTop, g (w (v j)) ∈ Ioi ε := hv'.eventually_mem (Ioi_mem_nhds hval')
    apply mem_closure_of_tendsto (perturb q n)
    filter_upwards [hmem] with j hj
    exact ⟨⟨l, (v j).2, hj⟩, (stage_perturb hnl hq' j).2⟩
  obtain ⟨q, hq, hqc⟩ := baire_point P hne hP
  let S : Set X.{u} := g ⁻¹' Ici ε
  let T : Set E.{u} := closure (Subtype.val '' S)
  have hT : P ⊆ (fun z => mark z (∅ : Set I.{u})) ⁻¹' T := by
    intro z hz'
    obtain ⟨n, hn, hval⟩ := hz'
    let b (j : ℕ) : I.{u} := (n+j,a)
    have hb : Function.Injective b := fun i j h => Nat.add_left_cancel (congrArg Prod.fst h)
    have hlim := tends_insert hb z ∅
    apply isClosed_closure.mem_of_tendsto hlim
    apply Eventually.of_forall
    intro j
    have hij : n ≤ n+j := Nat.le_add_right _ _
    have he := ha n (n+j) hij ⟨z,hn⟩
    refine subset_closure ⟨oneNode z (b j) (mono_stage hij hn), le_of_lt (he ▸ hval), ?_⟩
    change mark z {b j} = mark z (insert (b j) ∅)
    congr 1
    ext i
    simp
  have hqT : mark q (∅ : Set I.{u}) ∈ T := by
    exact closure_minimal hT (isClosed_closure.preimage (continuous_id.prodMk continuous_const)) hq
  have hs : IsClosed S := isClosed_Ici.preimage hg
  have hqS : zeroNode ⟨q,hqc⟩ ∈ S := by
    rw [← hs.closure_eq]
    exact closure_subtype.mpr hqT
  have he : g (zeroNode ⟨q,hqc⟩) = 0 := (hzero _).mp hqc
  change ε ≤ g (zeroNode ⟨q,hqc⟩) at hqS
  linarith

end Counter243861

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243861.main) := by
  intro h
  exact Counter243861.not_zero_target
    ((h Counter243861.X Counter243861.target Counter243861.bar_target).1 Counter243861.lind_target)
