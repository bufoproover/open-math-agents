import OMAStatements.S_mo_270227

namespace Mo270227
open Set Function Filter Topology TopologicalSpace Cardinal
open scoped Cardinal
universe u

abbrev D := AddCircle (1 : ℚ)
instance : TopologicalSpace D := ⊥
instance : DiscreteTopology D := ⟨rfl⟩
abbrev cyc (n : ℕ) := (nsmulAddMonoidHom (α := D) n).ker
lemma cyc_mul {n : ℕ} {x : cyc n} : n • (x : D) = 0 := x.property
instance (n : ℕ) [NeZero n] : Finite (cyc n) :=
  (AddCircle.finite_torsion (1 : ℚ) (Nat.pos_of_ne_zero (NeZero.ne n))).to_subtype
lemma cyc_gen (n : ℕ) (hn : 0 < n) : ∀ x : cyc n, ∃ m : ℕ,
    m • (((n : ℚ)⁻¹ : ℚ) : D) = (x : D) := by
  intro x
  obtain ⟨m, _, he⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) hn).1 (cyc_mul (x := x))
  refine ⟨m, ?_⟩
  rw [← AddCircle.coe_nsmul]
  convert he using 2
  rw [nsmul_eq_mul, div_eq_mul_inv, mul_one]
lemma gen_kill (n : ℕ) (hn : 0 < n) :
    n • (((n : ℚ)⁻¹ : ℚ) : D) = 0 := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_inv_cancel₀ hnq]
  exact AddCircle.coe_period _
lemma sep {A : Type} [AddCommGroup A] {x y : A}
    (h : ∀ f : A →+ D, f x = f y) : x = y := by
  apply sub_eq_zero.mp
  apply CharacterModule.eq_zero_of_character_apply
  intro f
  exact (map_sub (f : A →+ D) x y).trans (sub_eq_zero.mpr (h f))
lemma extend_char {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (r : A →+ B) (hr : Injective r) (g : A →+ D) : ∃ h : B →+ D, h.comp r = g := by
  obtain ⟨h, hh⟩ := CharacterModule.dual_surjective_of_injective (R := ℤ) r.toIntLinearMap hr g
  exact ⟨h, hh⟩
lemma factor {A B C : Type} [AddGroup A] [AddGroup B] [AddGroup C]
    (r : A →+ B) (hr : Surjective r) (g : A →+ C) (hk : r.ker ≤ g.ker) :
    ∃ h : B →+ C, ∀ x, h (r x) = g x := by
  classical
  let h := r.liftOfSurjective hr ⟨g, hk⟩
  exact ⟨h, by simp [h]⟩
lemma surj_rr {A C : Type} [AddGroup A] [AddGroup C] (f : A →+ C) :
    Surjective f.rangeRestrict := fun ⟨_,x,h⟩ => ⟨x, Subtype.ext h⟩

abbrev Dual (A : Type) [AddCommGroup A] := A →+ D
instance (A : Type) [AddCommGroup A] : TopologicalSpace (Dual A) :=
  TopologicalSpace.induced (fun f : Dual A => (f : A → D)) inferInstance
lemma dual_emb (A : Type) [AddCommGroup A] :
    IsEmbedding (fun f : Dual A => (f : A → D)) := ⟨⟨rfl⟩, DFunLike.coe_injective⟩
instance (A : Type) [AddCommGroup A] : T2Space (Dual A) := (dual_emb A).t2Space
instance (A : Type) [AddCommGroup A] : TotallyDisconnectedSpace (Dual A) :=
  (dual_emb A).isTotallyDisconnected_range.mp (isTotallyDisconnected_of_totallyDisconnectedSpace _)
lemma ev_cont {A : Type} [AddCommGroup A] (x : A) : Continuous (fun f : Dual A => f x) :=
  (continuous_apply x).comp (dual_emb A).continuous
instance (A : Type) [AddCommGroup A] : ContinuousAdd (Dual A) :=
  ⟨(dual_emb A).isInducing.continuous_iff.mpr <| continuous_pi fun a =>
    ((ev_cont a).comp continuous_fst).add ((ev_cont a).comp continuous_snd)⟩
instance (A : Type) [AddCommGroup A] : ContinuousNeg (Dual A) :=
  ⟨(dual_emb A).isInducing.continuous_iff.mpr <| continuous_pi fun a => (ev_cont a).neg⟩
instance (A : Type) [AddCommGroup A] : IsTopologicalAddGroup (Dual A) := IsTopologicalAddGroup.mk

lemma dual_compact (A : Type) [AddCommGroup A] (ht : ∀ a : A, ∃ n : ℕ, 0 < n ∧ n • a = 0) :
    CompactSpace (Dual A) := by
  classical
  choose n hn hz using ht
  let (a : A) : NeZero (n a) := ⟨(hn a).ne'⟩
  let emb : Dual A → ((a : A) → cyc (n a)) := fun f a =>
    ⟨f a, by change n a • f a = 0; rw [← map_nsmul, hz, map_zero]⟩
  have he : IsEmbedding emb := by
    have hi : IsEmbedding (fun g : (a : A) → cyc (n a) => fun a => (g a : D)) :=
      IsEmbedding.piMap fun _ => IsEmbedding.subtypeVal
    exact hi.of_comp_iff.mp (dual_emb A)
  have hr : range emb = {g | (g 0 : D) = 0} ∩ ⋂ a : A, ⋂ b : A,
      {g | (g (a+b) : D) = (g a : D) + (g b : D)} := by
    ext g
    simp only [mem_range, mem_inter_iff, mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨map_zero f, fun a b => map_add f a b⟩
    · intro ⟨h0, hab⟩
      exact ⟨{toFun := fun a => (g a : D), map_zero' := h0, map_add' := hab},
        funext fun a => Subtype.ext rfl⟩
  constructor
  rw [he.isCompact_iff, image_univ, hr]
  exact (isClosed_eq (continuous_subtype_val.comp (continuous_apply 0)) continuous_const).inter
    (isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_subtype_val.comp (continuous_apply (a+b)))
        ((continuous_subtype_val.comp (continuous_apply a)).add
          (continuous_subtype_val.comp (continuous_apply b)))) |>.isCompact

lemma pi_finite_test {A T C : Type} [TopologicalSpace T]
    {e : C → A → T} [TopologicalSpace C] (he : IsInducing e) {U : Set C}
    {x : C} (hx : U ∈ 𝓝 x) : ∃ s : Finset A, ∀ y : C, (∀ a ∈ s, e y a = e x a) → y ∈ U := by
  rw [he.nhds_eq_comap, Filter.mem_comap] at hx
  obtain ⟨W,hW,hWU⟩ := hx
  rw [nhds_pi, Filter.mem_pi'] at hW
  obtain ⟨s, t, ht, htW⟩ := hW
  exact ⟨s, fun y hy => hWU (htW (fun a ha => (hy a ha).symm ▸ mem_of_mem_nhds (ht a)))⟩

lemma cyc_char (n : ℕ) (hn : 0 < n) (g : cyc n →+ D) : ∃ m : ℕ,
    ∀ x : cyc n, g x = m • (x : D) := by
  let e : cyc n := ⟨((n : ℚ)⁻¹ : ℚ), gen_kill n hn⟩
  have he : n • e = 0 := Subtype.ext (gen_kill n hn)
  have hge : n • g e = 0 := by rw [← map_nsmul, he, map_zero]
  obtain ⟨m, hm⟩ := cyc_gen n hn ⟨g e, hge⟩
  refine ⟨m, fun x => ?_⟩
  obtain ⟨k,hk⟩ := cyc_gen n hn x
  have hx : k • e = x := Subtype.ext hk
  rw [← hx, map_nsmul]
  change k • g e = m • (k • (e : D))
  change m • (e : D) = g e at hm
  rw [← hm, smul_comm]

lemma eval_surj {A : Type} [AddCommGroup A] (ht : ∀ a : A, ∃ n : ℕ, 0 < n ∧ n • a = 0)
    (g : Dual A →+ D) (hg : Continuous g) : ∃ a : A, ∀ f : Dual A, g f = f a := by
  classical
  have hU : g ⁻¹' ({0} : Set D) ∈ 𝓝 (0 : Dual A) :=
    ((isOpen_discrete ({0} : Set D)).preimage hg).mem_nhds (by simp)
  obtain ⟨s, hs⟩ := pi_finite_test (dual_emb A).isInducing hU
  choose n hn hz using ht
  let r : Dual A →+ ((a : s) → cyc (n a)) :=
    { toFun := fun f a => ⟨f a, by change n a • f a = 0; rw [← map_nsmul, hz, map_zero]⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hker : r.ker ≤ g.ker := by
    intro x hx
    apply hs x
    intro a ha
    exact congrArg (fun z : (a : s) → cyc (n a) => (z ⟨a, ha⟩ : D)) (show r x = 0 from hx)
  obtain ⟨gr, hgr⟩ := factor r.rangeRestrict (surj_rr r) g (fun _ hx => hker (congrArg Subtype.val hx))
  obtain ⟨h, hh⟩ := extend_char r.range.subtype Subtype.val_injective gr
  have hfun (f : Dual A) : h (r f) = g f :=
    (DFunLike.congr_fun hh (r.rangeRestrict f)).trans (hgr f)
  choose m hm using fun i : s => cyc_char (n i) (hn i) (h.comp (AddMonoidHom.single (fun a : s => cyc (n a)) i))
  refine ⟨∑ i : s, m i • (i : A), fun f => ?_⟩
  rw [← hfun]
  calc
    h (r f) = h (∑ i : s, Pi.single i (r f i)) := by rw [Finset.univ_sum_single]
    _ = ∑ i : s, h (Pi.single i (r f i)) := map_sum h _ _
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_nsmul]
      exact hm i (r f i)

lemma finite_chars (A : Type) [AddCommGroup A] [Finite A] : Finite (Dual A) := by
  classical
  have ht (a : A) : ∃ n : ℕ, 0 < n ∧ n • a = 0 := by
    have h : IsOfFinAddOrder a := isOfFinAddOrder_of_finite a
    exact ⟨addOrderOf a, addOrderOf_pos_iff.mpr h, addOrderOf_nsmul_eq_zero a⟩
  choose n hn hz using ht
  let (a : A) : Finite {x : D // n a • x = 0} := (AddCircle.finite_torsion (1 : ℚ) (hn a)).to_subtype
  let C := fun (f : Dual A) (a : A) =>
    (⟨f a, by rw [← map_nsmul, hz, map_zero]⟩ : {x : D // n a • x = 0})
  exact Finite.of_injective C (fun x y h => DFunLike.ext _ _ fun a => congrArg Subtype.val (congrFun h a))

def annih {A : Type} [AddCommGroup A] (L : AddSubgroup A) : AddSubgroup (Dual A) where
  carrier := {x | ∀ a ∈ L, x a = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy a ha; change x a + y a = 0; rw [hx a ha, hy a ha, add_zero]
  neg_mem' := by intro x hx a ha; change -x a = 0; rw [hx a ha, neg_zero]
lemma annih_open {A : Type} [AddCommGroup A] (L : AddSubgroup A) [Finite L] :
    IsOpen ((annih L : AddSubgroup (Dual A)) : Set (Dual A)) := by
  have he : ((annih L : AddSubgroup (Dual A)) : Set (Dual A)) = ⋂ a : L, {f : Dual A | f a = 0} := by
    ext f
    simp [annih]
  rw [he]
  exact isOpen_iInter_of_finite fun a => (isOpen_discrete ({0} : Set D)).preimage (ev_cont (a : A))

lemma dual_to_alg {A : Type} [AddCommGroup A] [CompactSpace (Dual A)]
    (ht : ∀ a : A, ∃ n : ℕ, 0 < n ∧ n • a = 0)
    (F : Dual A →+ Dual A) (hc : Continuous F) (hOpen : IsOpen (range F)) :
    ∃ e : A →+ A, Finite e.ker ∧ ∀ a f, f (e a) = F f a := by
  classical
  have hex (a : A) := eval_surj ht (AddMonoidHom.comp
    { toFun := fun f : Dual A => f a, map_zero' := rfl, map_add' := fun _ _ => rfl } F)
    ((ev_cont a).comp hc)
  choose u hu using hex
  have hh (a : A) (f : Dual A) : f (u a) = F f a := (hu a f).symm
  let e : A →+ A :=
    { toFun := u
      map_zero' := sep (fun f => by rw [hh, map_zero, map_zero])
      map_add' := fun a b => sep (fun f => by rw [hh, map_add, map_add, hh, hh]) }
  let U := F.range
  let : Finite (Dual A ⧸ U) := U.quotient_finite_of_isOpen hOpen
  let : Finite (Dual (Dual A ⧸ U)) := finite_chars _
  have fac (a : e.ker) : ∃ g : Dual (Dual A ⧸ U), ∀ f : Dual A, g (QuotientAddGroup.mk' U f) = f a := by
    let p : Dual A →+ D := { toFun := fun f => f a, map_zero' := rfl, map_add' := fun _ _ => rfl }
    apply factor (QuotientAddGroup.mk' U) (QuotientAddGroup.mk'_surjective U) p
    rw [QuotientAddGroup.ker_mk']
    rintro _ ⟨f, rfl⟩
    change F f (a : A) = 0
    rw [← hh]
    change f (e a) = 0
    rw [show e a = 0 from a.property, map_zero]
  choose g hg using fac
  refine ⟨e, Finite.of_injective g ?_, hh⟩
  intro a b hab
  apply Subtype.ext
  apply sep
  intro f
  rw [← hg a f, hab, hg]

lemma span_small {V I : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (f : I → V) {c : Cardinal} (hc : ℵ₀ < c) (hi : #I < c) :
    #(Submodule.span (ZMod 2) (range f)) < c := by
  classical
  have h : #(I →₀ ZMod 2) < c := by
    cases finite_or_infinite I with
    | inl hf =>
      let : Finite (I →₀ ZMod 2) := Finite.of_injective (fun g : I →₀ ZMod 2 => (g : I → ZMod 2))
        (fun _ _ h => Finsupp.ext (congrFun h))
      exact Cardinal.mk_lt_aleph0.trans hc
    | inr hf =>
      let := hf
      rw [Cardinal.mk_finsupp_of_infinite]
      exact max_lt hi (Cardinal.mk_lt_aleph0.trans hc)
  have hsurj : Surjective ((Finsupp.linearCombination (ZMod 2) f).rangeRestrict) := by
    intro y
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x, Subtype.ext hx⟩
  have hle := Cardinal.mk_le_of_surjective hsurj
  rw [Finsupp.range_linearCombination] at hle
  exact hle.trans_lt h

lemma ordered_indep {I V : Type} [LinearOrder I] [AddCommGroup V] [Module (ZMod 2) V]
    (f : I → V) (hf : ∀ i : I, f i ∉ Submodule.span (ZMod 2) (range fun j : Iio i => f j)) :
    LinearIndependent (ZMod 2) f := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  by_contra hn
  have hne : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hn
  let i := l.support.max' hne
  have his : i ∈ l.support := Finset.max'_mem _ _
  have hi : l i ≠ 0 := Finsupp.mem_support_iff.mp his
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h1 : l i = 1 := (h01 (l i)).resolve_left hi
  let P := Submodule.span (ZMod 2) (range fun j : Iio i => f j)
  have hsum : (∑ j ∈ l.support.erase i, l j • f j) ∈ P := by
    apply Submodule.sum_mem
    intro j hj
    have hj' := Finset.mem_erase.mp hj
    have hji : j < i := lt_of_le_of_ne (Finset.le_max' _ _ hj'.2) hj'.1
    exact P.smul_mem _ (Submodule.subset_span ⟨⟨j, hji⟩, rfl⟩)
  have h0 : (∑ j ∈ l.support.erase i, l j • f j) + f i = 0 := by
    rw [← one_smul (ZMod 2) (f i), ← h1, Finset.sum_erase_add _ _ his]
    exact hl
  apply hf i
  have hh : f i = -(∑ j ∈ l.support.erase i, l j • f j) := by
    have he := congrArg (fun t : V => t - (∑ j ∈ l.support.erase i, l j • f j)) h0
    simpa [add_comm] using he
  rw [hh]
  exact P.neg_mem hsum

lemma select_func {V I : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (s : I → Set V) {c : Cardinal} (hc : ℵ₀ < c) (hi : #I ≤ c)
    (hs : ∀ i, c ≤ #(s i)) : ∃ l : V →ₗ[ZMod 2] ZMod 2, ∀ i, ∃ x ∈ s i, l x = 1 := by
  classical
  obtain ⟨o, w, how⟩ := Cardinal.exists_ord_eq_type_lt I
  let : LinearOrder I := o
  let : WellFoundedLT I := w
  let aux (i : I) (g : ∀ j : I, j < i → V) : ∃ x ∈ s i,
      x ∉ Submodule.span (ZMod 2) (range fun j : Iio i => g j j.property) := by
    by_contra! h
    have hh := Cardinal.mk_le_mk_of_subset h
    exact (not_lt_of_ge ((hs i).trans hh)) (span_small _ hc ((Cardinal.mk_Iio_lt i how).trans_le hi))
  let f : I → V := wellFounded_lt.fix fun i g => (aux i g).choose
  have hf (i : I) : f i ∈ s i ∧ f i ∉ Submodule.span (ZMod 2) (range fun j : Iio i => f j) := by
    have hh := (aux i (fun j _ => f j)).choose_spec
    have he : f i = (aux i (fun j _ => f j)).choose := wellFounded_lt.fix_eq _ i
    exact ⟨he ▸ hh.1, fun h => hh.2 (he ▸ h)⟩
  have hli := ordered_indep f (fun i => (hf i).2)
  let b := Module.Basis.extend hli.linearIndepOn_id
  let l : V →ₗ[ZMod 2] ZMod 2 := b.constr ℕ (fun _ => 1)
  refine ⟨l, fun i => ⟨f i, (hf i).1, ?_⟩⟩
  let j : hli.linearIndepOn_id.extend (subset_univ _) := ⟨f i, hli.linearIndepOn_id.subset_extend _ (mem_range_self i)⟩
  have hj : b j = f i := Module.Basis.extend_apply_self _ _
  rw [← hj]
  exact b.constr_basis ℕ _ _

lemma closed_card (V : Type) [TopologicalSpace V] [SecondCountableTopology V] :
    #{s : Set V // IsClosed s ∧ ¬ s.Countable} ≤ 2 ^ ℵ₀ := by
  classical
  let B := countableBasis V
  have hBc : B.Countable := countable_countableBasis V
  have hB : IsTopologicalBasis B := isBasis_countableBasis V
  let m : {s : Set V // IsClosed s ∧ ¬ s.Countable} → Set B :=
    fun s => {b | (b : Set V) ⊆ (s : Set V)ᶜ}
  have hm : Injective m := by
    intro s t h
    apply Subtype.ext
    apply compl_injective
    ext x
    constructor
    · intro hx
      obtain ⟨b, hb, hxb, hbs⟩ := hB.exists_subset_of_mem_open hx s.property.1.isOpen_compl
      have hb' : (⟨b, hb⟩ : B) ∈ m t := h ▸ hbs
      exact hb' hxb
    · intro hx
      obtain ⟨b, hb, hxb, hbt⟩ := hB.exists_subset_of_mem_open hx t.property.1.isOpen_compl
      have hb' : (⟨b, hb⟩ : B) ∈ m s := h.symm ▸ hbt
      exact hb' hxb
  refine (Cardinal.mk_le_of_injective hm).trans ?_
  rw [Cardinal.mk_set]
  exact Cardinal.power_le_power_left (by norm_num) (Cardinal.mk_le_aleph0_iff.mpr hBc)

lemma bool_card : #(ℕ → Bool) = 2 ^ ℵ₀ := by simp
lemma choose_func (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [TopologicalSpace V] [PolishSpace V] :
    ∃ l : V →ₗ[ZMod 2] ZMod 2, ∀ s : Set V, IsClosed s → ¬ s.Countable → ∃ x ∈ s, l x = 1 := by
  have hc : ℵ₀ < 2 ^ ℵ₀ := Cardinal.cantor _
  obtain ⟨l, hl⟩ := select_func (fun i : {s : Set V // IsClosed s ∧ ¬ s.Countable} => i.1) hc
    (closed_card V) (fun i => by
      obtain ⟨f, hf, _, hi⟩ := i.property.1.exists_nat_bool_injection_of_not_countable i.property.2
      rw [← bool_card]
      exact Cardinal.mk_le_of_injective (f := fun x => (⟨f x, hf (mem_range_self x)⟩ : (i : Set V)))
        (fun _ _ h => hi (congrArg Subtype.val h)))
  exact ⟨l, fun s hs hn => hl ⟨s, hs, hn⟩⟩

abbrev V := ℕ → cyc 2
lemma two_V (x : V) : (2 : ℕ) • x = 0 := funext fun i => Subtype.ext (cyc_mul (x := x i))
instance : Module (ZMod 2) V := AddCommGroup.zmodModule two_V
lemma count_V : ¬ Countable V := by
  intro h
  let z : cyc 2 := ⟨((1 / 2 : ℚ) : D), (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) (by decide : 0 < 2)).2 ⟨1, by decide, by norm_num⟩⟩
  have hz : z ≠ 0 := by
    intro h0
    have hh := congrArg (fun x : cyc 2 => addOrderOf (x : D)) h0
    have h2 := AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1 : ℚ)) (m := 1) (n := 2) (by decide) (by decide)
    norm_num at h2
    change addOrderOf (((1 / 2 : ℚ) : D)) = addOrderOf (0 : D) at hh
    rw [h2, addOrderOf_zero] at hh
    omega
  let b : Bool → cyc 2 := fun x => if x then z else 0
  have hb : Injective b := by intro x y hxy; cases x <;> cases y <;> simp_all [b]
  have hinj : Injective (fun f : ℕ → Bool => fun n => b (f n)) :=
    fun _ _ hxy => funext fun n => hb (congrFun hxy n)
  have hc := Cardinal.mk_le_aleph0_iff.mpr hinj.countable
  rw [bool_card] at hc
  exact (not_le_of_gt (Cardinal.cantor _)) hc

lemma polish_V : PolishSpace V := by
  let m : MetricSpace V := PiNat.metricSpace
  have hm : @CompleteSpace V m.toUniformSpace := PiNat.completeSpace
  let : IsCompletelyMetrizableSpace V := ⟨m, rfl, hm⟩
  exact PolishSpace.mk

lemma kill_ge {M : Type} [AddCommGroup M] {k l : ℕ} (hkl : k ≤ l) {x : M}
    (h : (2 ^ k : ℕ) • x = 0) : (2 ^ l : ℕ) • x = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [pow_add, mul_comm, mul_smul, h, smul_zero]

def Tors : AddSubgroup (ℕ → D) where
  carrier := {x | (∃ k : ℕ, (2 ^ k : ℕ) • x = 0) ∧ ∀ i : ℕ, (2 ^ (i + 2) : ℕ) • x i = 0}
  zero_mem' := ⟨⟨0, smul_zero _⟩, fun _ => smul_zero _⟩
  add_mem' := by
    rintro a b ⟨⟨k, hk⟩, ha⟩ ⟨⟨l, hl⟩, hb⟩
    exact ⟨⟨max k l, by rw [smul_add, kill_ge (le_max_left _ _) hk, kill_ge (le_max_right _ _) hl, add_zero]⟩,
      fun i => by change (2 ^ (i + 2) : ℕ) • (a i + b i) = 0; rw [smul_add, ha, hb, add_zero]⟩
  neg_mem' := by
    rintro a ⟨⟨k, hk⟩, ha⟩
    exact ⟨⟨k, by rw [smul_neg, hk, neg_zero]⟩, fun i => by change (2 ^ (i + 2) : ℕ) • (-a i) = 0; rw [smul_neg, ha, neg_zero]⟩

abbrev B := ↥Tors

def j : V →+ B where
  toFun x := ⟨fun i => x i, ⟨⟨1, funext fun i => cyc_mul (x := x i)⟩,
    fun i => kill_ge (k := 1) (by omega) (cyc_mul (x := x i))⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl
lemma j_inj : Injective j := fun _ _ h => funext fun i => Subtype.ext (congrFun (congrArg Subtype.val h) i)
lemma j_range (b : B) : b ∈ j.range ↔ (2 : ℕ) • b = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [← map_nsmul, two_V, map_zero]
  · intro hb
    refine ⟨fun i => ⟨(b : ℕ → D) i, ?_⟩, Subtype.ext rfl⟩
    exact congrFun (congrArg Subtype.val hb) i

lemma j_div (k : ℕ) (x : V) (hx : ∀ i < k, x i = 0) :
    ∃ y : B, (2 ^ (k + 1) : ℕ) • y = j x := by
  classical
  let v : ℕ → D := fun i => if i < k then 0 else DivisibleBy.div (x i : D) (2 ^ (k + 1) : ℤ)
  have hv (i : ℕ) : (2 ^ (k + 1) : ℕ) • v i = (x i : D) := by
    by_cases hi : i < k
    · simp [v, hi, hx i hi]
    · have he := DivisibleBy.div_cancel (x i : D) (n := (2 ^ (k + 1) : ℤ)) (by positivity)
      rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_pow, natCast_zsmul] at he
      simpa [v, hi] using he
  have hkill (i : ℕ) : (2 ^ (k + 2) : ℕ) • v i = 0 := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_add, mul_comm, mul_smul, hv]
    exact cyc_mul (x := x i)
  let y : B := ⟨v, ⟨⟨k + 2, funext hkill⟩, fun i => by
    by_cases hi : i < k
    · simp [v, hi]
    · exact kill_ge (by omega) (hkill i)⟩⟩
  exact ⟨y, Subtype.ext (funext hv)⟩

lemma cont_soc (g : V →+ V) (hg : ∀ (k : ℕ) (x : V), (∀ i < k, x i = 0) →
    ∃ y : B, (2 ^ k : ℕ) • y = j (g x)) : Continuous g := by
  apply continuous_of_continuousAt_zero g
  apply continuousAt_pi.mpr
  intro i
  have hO := PiNat.isOpen_cylinder (E := fun _ : ℕ => cyc 2) (0 : V) (i + 2)
  have h0 := hO.mem_nhds (PiNat.self_mem_cylinder (0 : V) (i + 2))
  change Tendsto (fun x : V => g x i) (𝓝 (0 : V)) (𝓝 (g (0 : V) i))
  rw [nhds_discrete (cyc 2), tendsto_pure]
  exact Filter.mem_of_superset h0 (fun x hx => by
    change g x i = g 0 i
    obtain ⟨y, hy⟩ := hg (i + 2) x hx
    have he := congrFun (congrArg Subtype.val hy) i
    apply Subtype.ext
    rw [map_zero]
    exact he.symm.trans (y.property.2 i))

lemma fin_pre {A C : Type} [AddGroup A] [AddGroup C] (f : A →+ C)
    [Finite f.ker] {s : Set C} (hs : s.Finite) : (f ⁻¹' s).Finite := by
  apply Set.Finite.of_finite_fibers f (hs.subset (image_preimage_subset _ _))
  rintro y ⟨x, _, rfl⟩
  let m : (f ⁻¹' s ∩ f ⁻¹' {f x} : Set A) → f.ker := fun u =>
    ⟨u - x, by change f ((u : A) - x) = 0; rw [map_sub, show f u = f x from u.property.2, sub_self]⟩
  have : Finite ↑(f ⁻¹' s ∩ f ⁻¹' {f x}) :=
    Finite.of_injective m (fun _ _ h => Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h)))
  exact Set.toFinite _

lemma countable_rng {A C : Type} [AddGroup A] [AddGroup C] (f : A →+ C)
    [Finite f.ker] (h : (range f).Countable) : Countable A := by
  classical
  have : Countable f.range := h
  obtain ⟨g,hg⟩ := (surj_rr f).hasRightInverse
  let emb (x : A) : f.range × f.ker :=
    (f.rangeRestrict x, ⟨x - g (f.rangeRestrict x), by
      change f (x - g (f.rangeRestrict x)) = 0
      rw [map_sub, show f (g (f.rangeRestrict x)) = f x from congrArg Subtype.val (hg (f.rangeRestrict x)), sub_self]⟩)
  apply Injective.countable (f := emb)
  intro a b he
  have hab : f.rangeRestrict a = f.rangeRestrict b := congrArg Prod.fst he
  have h₂ := congrArg (fun y : f.range × f.ker => (y.2 : A)) he
  change a - g (f.rangeRestrict a) = b - g (f.rangeRestrict b) at h₂
  rw [hab] at h₂
  exact sub_left_inj.mp h₂

lemma finite_im {V B C : Type} [AddCommGroup V] [AddCommGroup B] [AddCommGroup C] [Finite C]
    (l : V →+ C) (f : V →+ B) (h : l.ker ≤ f.ker) : Finite f.range := by
  obtain ⟨g,hg⟩ := factor l.rangeRestrict (surj_rr l) f.rangeRestrict
    (fun _ hx => Subtype.ext (h (congrArg Subtype.val hx)))
  exact Finite.of_surjective g (fun ⟨_,x,hx⟩ => ⟨l.rangeRestrict x, (hg x).trans (Subtype.ext hx)⟩)

lemma algebra {V B : Type} [AddCommGroup V] [AddCommGroup B]
    (j : V →+ B) (hj : Injective j) (hV : ∀ x : V, (2 : ℕ) • x = 0)
    (hd : ∀ y : B, y ∈ j.range ↔ (2 : ℕ) • y = 0)
    (hdiv : ∀ x : V, ∃ y : B, (2 : ℕ) • y = j x)
    (l : V →+ ZMod 2) :
    ∃ (N : AddSubgroup B), ∃ (L : AddSubgroup (B ⧸ N)), Finite L ∧
      ∀ (e : (B ⧸ N) →+ (B ⧸ N)), Finite e.ker → L ≤ e.ker →
        ∃ g : V →+ V, Finite g.ker ∧ (∀ x, l (g x) = 0) ∧
          (∀ k : ℕ, ∀ x : V, (∃ y : B, (2 ^ (k+1) : ℕ) • y = j x) →
            ∃ y : B, (2 ^ k : ℕ) • y = j (g x)) := by
  classical
  let N := l.ker.map j
  let A := B ⧸ N
  let q : B →+ A := QuotientAddGroup.mk' N
  have hq : Surjective q := QuotientAddGroup.mk'_surjective N
  have hN : q.ker = N := QuotientAddGroup.ker_mk' N
  have hk (x : V) : q (j x) = 0 ↔ l x = 0 := by
    change j x ∈ q.ker ↔ x ∈ l.ker
    rw [hN]; exact ⟨fun ⟨y, hy, he⟩ => hj he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  let L := (q.comp j).range
  have hL : Finite L := finite_im l (q.comp j) (fun x hx => (hk x).mpr hx)
  refine ⟨N,L,hL,?_⟩
  intro e he hLe
  let d : B →+ B := nsmulAddMonoidHom 2
  let P := d.range
  have hqd : q.ker ≤ d.ker := by
    rw [hN]
    rintro _ ⟨x, _, rfl⟩
    exact (hd _).mp ⟨x, rfl⟩
  obtain ⟨p,hp⟩ := factor q hq d hqd
  have hpker : p.ker = L := by
    ext a
    obtain ⟨y, rfl⟩ := hq a
    constructor
    · intro hy
      have h : d y = 0 := (hp y).symm.trans hy
      obtain ⟨x, rfl⟩ := (hd y).mpr h
      exact ⟨x, rfl⟩
    · rintro ⟨x,hx⟩
      change p (q y) = 0
      rw [← hx]
      exact (hp _).trans ((hd _).mp ⟨x,rfl⟩)
  obtain ⟨v,hv⟩ := factor d.rangeRestrict (surj_rr d) (e.comp q) (by
    intro y hy
    have hh : d y = 0 := congrArg Subtype.val hy
    obtain ⟨x,rfl⟩ := (hd y).mpr hh
    exact hLe ⟨x,rfl⟩)
  let jp : V →+ P := j.codRestrict P hdiv
  let t : V →+ B := p.comp (v.comp jp)
  have htg (x : V) : t x ∈ j.range := by
    apply (hd _).mpr
    rw [← map_nsmul, hV, map_zero]
  let ej : V ≃+ j.range := AddEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ h => hj (congrArg Subtype.val h), surj_rr j⟩
  let g : V →+ V := ej.symm.toAddMonoidHom.comp (t.codRestrict j.range htg)
  have hg (x : V) : j (g x) = t x := congrArg Subtype.val (ej.apply_symm_apply ⟨t x, htg x⟩)
  have ht (x : V) (y : B) (hy : d y = j x) : t x = p (e (q y)) := by
    change p (v (jp x)) = _
    rw [show jp x = d.rangeRestrict y from Subtype.ext hy.symm, hv]
    rfl
  refine ⟨g, ?_, ?_, ?_⟩
  · have hf : (e ⁻¹' (p.ker : Set A)).Finite := fin_pre e (by rw [hpker]; exact Set.toFinite _)
    have hsub : (g.ker : Set V) ⊆ j ⁻¹' (p '' (e ⁻¹' (p.ker : Set A))) := by
      intro x hx
      obtain ⟨y,hy⟩ := hdiv x
      refine ⟨q y, ?_, (hp y).trans hy⟩
      change p (e (q y)) = 0
      rw [← ht x y hy, ← hg, show g x = 0 from hx, map_zero]
    exact ((hf.image p).preimage hj.injOn |>.subset hsub).to_subtype
  · intro x
    obtain ⟨y, hy⟩ := hdiv x
    obtain ⟨z, hz⟩ := hq (e (q y))
    have h1 : q (j (g x)) = (2 : ℕ) • e (q y) := by
      rw [hg, ht x y hy, ← hz, hp, ← map_nsmul]
      rfl
    apply (hk _).mp
    rw [h1, ← map_nsmul, ← map_nsmul, hy]
    exact hLe ⟨x,rfl⟩
  · rintro k x ⟨y,hy⟩
    have hh : jp x = (2 ^ k : ℕ) • d.rangeRestrict y := by
      apply Subtype.ext
      change j x = (2 ^ k : ℕ) • (2 : ℕ) • y
      rw [← mul_smul, ← pow_succ, hy]
    exact ⟨p (v (d.rangeRestrict y)), by rw [hg]; change _ = p (v (jp x)); rw [hh, map_nsmul, map_nsmul]⟩

lemma witness : ∃ (N : AddSubgroup B), ∃ (L : AddSubgroup (B ⧸ N)), Finite L ∧
    ∀ (e : (B ⧸ N) →+ (B ⧸ N)), Finite e.ker → ¬ L ≤ e.ker := by
  let : PolishSpace V := polish_V
  obtain ⟨l,hl⟩ := choose_func V
  have hdiv (x : V) : ∃ y : B, (2 : ℕ) • y = j x := by
    simpa using (j_div 0 x (by simp))
  obtain ⟨N,L,hL,h⟩ := algebra j j_inj two_V j_range hdiv l.toAddMonoidHom
  refine ⟨N,L,hL,fun e he hle => ?_⟩
  obtain ⟨g,hg,hg0,hgd⟩ := h e he hle
  have hgc := cont_soc g (fun k x hx => hgd k x (j_div k x hx))
  have hclosed := (isCompact_range hgc).isClosed
  have hnc : ¬ (range g).Countable := fun hc => count_V (countable_rng g hc)
  obtain ⟨x,⟨y,rfl⟩,hx⟩ := hl (range g) hclosed hnc
  exact one_ne_zero (hx.symm.trans (hg0 y))

lemma tors_quot (N : AddSubgroup B) (a : B ⧸ N) : ∃ n : ℕ, 0 < n ∧ n • a = 0 := by
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective N a
  obtain ⟨k,hk⟩ := b.property.1
  exact ⟨2^k, by positivity, by rw [← map_nsmul, show (2^k : ℕ) • b = 0 from Subtype.ext hk, map_zero]⟩

lemma obstruct {A : Type} [AddCommGroup A] (ht : ∀ a : A, ∃ n : ℕ, 0 < n ∧ n • a = 0)
    (L : AddSubgroup A) (hq : ∀ (e : A →+ A), Finite e.ker → ¬ L ≤ e.ker)
    (Fm : Multiplicative (Dual A) →* Multiplicative (Dual A)) (hc : Continuous Fm)
    (hO : IsOpen (range Fm)) (hK : range Fm ⊆ ((annih L).toSubgroup : Set (Multiplicative (Dual A)))) : False := by
  let : CompactSpace (Dual A) := dual_compact A ht
  let F : Dual A →+ Dual A := Fm.toAdditive
  obtain ⟨e,he,hes⟩ := dual_to_alg ht F hc hO
  apply hq e he
  intro a ha
  change e a = 0
  apply sep
  intro x
  rw [hes, map_zero]
  exact (hK (mem_range_self x) : F x ∈ annih L) a ha

instance (G : Type) [TopologicalSpace G] [TotallyDisconnectedSpace G] : TotallyDisconnectedSpace (ULift.{u} G) :=
  (IsEmbedding.uliftDown (X := G)).isTotallyDisconnected_range.mp (isTotallyDisconnected_of_totallyDisconnectedSpace _)

lemma lift_obstruction {G : Type} [CommGroup G] [TopologicalSpace G] (H : OpenSubgroup G)
    (p : ∀ F : G →* G, Continuous F → IsOpen (range F) → range F ⊆ (H : Set G) → False) :
    ∃ H' : OpenSubgroup (ULift.{u} G), ∀ K : OpenSubgroup (ULift.{u} G),
      K.toSubgroup ≤ H'.toSubgroup → ∀ f : ContinuousMonoidHom (ULift.{u} G) ↥K.toSubgroup, ¬ Surjective f := by
  let d : ULift.{u} G ≃* G := MulEquiv.ulift
  have hd : Continuous d := continuous_uliftDown
  have hu : Continuous d.symm := continuous_uliftUp
  let H' : OpenSubgroup (ULift.{u} G) := ⟨H.toSubgroup.comap d.toMonoidHom, H.isOpen.preimage hd⟩
  refine ⟨H', fun K hK f hf => ?_⟩
  let F : G →* G := d.toMonoidHom.comp (K.toSubgroup.subtype.comp (f.toMonoidHom.comp d.symm.toMonoidHom))
  have hc : Continuous F := by
    have hval : Continuous (fun x : ↥K.toSubgroup => (x : ULift.{u} G)) := continuous_subtype_val
    exact hd.comp (hval.comp (f.continuous.comp hu))
  have hR : range F = d.symm ⁻¹' (K : Set (ULift.{u} G)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change d.symm (d (f (d.symm y))) ∈ K
      rw [d.symm_apply_apply]
      exact (f (d.symm y)).property
    · intro hx
      obtain ⟨y, hy⟩ := hf ⟨d.symm x, hx⟩
      refine ⟨d y, ?_⟩
      change d (f (d.symm (d y))) = x
      rw [d.symm_apply_apply, show (f y : ULift.{u} G) = d.symm x from congrArg Subtype.val hy, d.apply_symm_apply]
  apply p F hc (hR ▸ K.isOpen.preimage hu)
  rintro _ ⟨y, rfl⟩
  exact hK (f (d.symm y)).property

lemma weak_impossible : ¬ (∀ (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (H : OpenSubgroup G),
    ∃ K : OpenSubgroup G, K.toSubgroup ≤ H.toSubgroup ∧ ∃ f : ContinuousMonoidHom G ↥K.toSubgroup, Surjective f) := by
  intro h
  obtain ⟨N,L,hL,hq⟩ := witness
  let A := B ⧸ N
  let G := Multiplicative (Dual A)
  let : CompactSpace (Dual A) := dual_compact A (tors_quot N)
  let H : OpenSubgroup G := ⟨(annih L).toSubgroup, annih_open L⟩
  obtain ⟨U,hU⟩ := lift_obstruction.{u} H (obstruct (tors_quot N) L hq)
  obtain ⟨K,hK,f,hf⟩ := h (ULift.{u} G) U
  exact hU K hK f hf

lemma strong_impossible : ¬ (∀ (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (H : OpenSubgroup G),
    ∃ f : ContinuousMonoidHom G ↥H.toSubgroup, Surjective f) := by
  intro h
  apply weak_impossible
  intro G _ _ _ _ _ _ H
  exact ⟨H, le_rfl, h G H⟩

end Mo270227

theorem OMA.solution : type_of% @OMA.S_mo_270227.main := by
  exact ⟨Mo270227.strong_impossible, Mo270227.weak_impossible⟩
