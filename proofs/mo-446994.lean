import OMAStatements.S_mo_446994

open Set Topology TopologicalSpace Filter OMA.S_mo_446994
universe u

namespace OMA

lemma open_interval_avoid {S : Set ℝ} (hS : S.Countable) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, x ∉ S := by
  by_contra! hn
  exact (not_le_of_gt hab) (Cardinal.Real.Ioo_countable_iff.mp (hS.mono hn))

lemma countable_clopen_basis (X : Type*) [MetricSpace X] [Countable X] : hasClopenBasis X := by
  apply isTopologicalBasis_of_isOpen_of_nhds (fun u hu => (show IsClopen u from hu).2)
  intro x U hx hU
  obtain ⟨ε, hε, hUε⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨r, hr, hrange⟩ := open_interval_avoid (countable_range fun y : X => dist y x) hε
  refine ⟨Metric.ball x r, ⟨?_, Metric.isOpen_ball⟩, Metric.mem_ball_self hr.1, fun y hy => ?_⟩
  · have he : Metric.ball x r = Metric.closedBall x r := by
      ext y
      change dist y x < r ↔ dist y x ≤ r
      exact ⟨le_of_lt, fun hy => lt_of_le_of_ne hy (fun h => hrange ⟨y,h⟩)⟩
    rw [he]
    exact Metric.isClosed_closedBall
  · exact hUε (lt_trans hy hr.2)

lemma basis_under_inducing {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsInducing f) (h : hasClopenBasis Y) : hasClopenBasis X := by
  refine (h.isInducing hf).of_isOpen_of_subset (fun u hu => (show IsClopen u from hu).2) ?_
  rintro u ⟨v, hv, rfl⟩
  exact (show IsClopen v from hv).preimage hf.continuous

lemma basis_subtype_inducing {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsInducing f) {A : Set X} {B : Set Y} (hm : MapsTo f A B) (h : hasClopenBasis B) :
      hasClopenBasis A := by
  let g : A → B := fun a => ⟨f a, hm a.property⟩
  apply basis_under_inducing (f := g) _ h
  exact IsInducing.of_comp (hf.continuous.comp continuous_subtype_val |>.subtype_mk _)
    continuous_subtype_val (hf.comp IsInducing.subtypeVal)

lemma embed_small {X : Type} [MetricSpace X] [SeparableSpace X]
    (h : ∀ (Y : Type u) [MetricSpace Y] [SeparableSpace Y],
      IsTopologicalBasis {U : Set Y | IsOpen U ∧ hasClopenBasis (↥(frontier U))} →
      ¬ hasClopenBasis Y → hasClopenBasis (↥(dimensionalKernel Y)) →
      ∃ f : Y → ℝ × ℝ, IsEmbedding f)
    (hdim : IsTopologicalBasis {U : Set X | IsOpen U ∧ hasClopenBasis (↥(frontier U))})
    (hn : ¬ hasClopenBasis X) (hk : hasClopenBasis (↥(dimensionalKernel X))) :
    ∃ f : X → ℝ × ℝ, IsEmbedding f := by
  let Y := ULift.{u,0} X
  let e : Y ≃ₜ X := Homeomorph.ulift
  have hdY : IsTopologicalBasis {U : Set Y | IsOpen U ∧ hasClopenBasis (↥(frontier U))} := by
    refine (hdim.isInducing e.isInducing).of_isOpen_of_subset (fun _ hp => hp.1) ?_
    rintro _ ⟨V, hV, rfl⟩
    have hv : IsOpen V ∧ hasClopenBasis (↥(frontier V)) := hV
    refine ⟨hv.1.preimage e.continuous, ?_⟩
    rw [← e.preimage_frontier]
    exact basis_subtype_inducing e.isInducing (fun _ hx => hx) hv.2
  have hm : MapsTo e (dimensionalKernel Y) (dimensionalKernel X) := by
    intro y hy hy'
    apply hy
    intro U hU hyU
    obtain ⟨V,hV,heV,hVU⟩ := hy' (e '' U) (e.isOpenMap _ hU) ⟨y,hyU,rfl⟩
    refine ⟨e ⁻¹' V, hV.preimage e.continuous, heV, ?_⟩
    intro z hz
    obtain ⟨w,hw,hwz⟩ := hVU hz
    exact e.injective hwz ▸ hw
  have hsep : SeparableSpace Y := e.isOpenMap.separableSpace_of_isInducing e.isInducing
  obtain ⟨f,hf⟩ := h Y hdY (fun he => hn (basis_under_inducing e.symm.isInducing he))
    (basis_subtype_inducing e.isInducing hm hk)
  exact ⟨f ∘ e.symm, hf.comp e.symm.isEmbedding⟩

lemma prod_clopen_basis {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : hasClopenBasis X) (hY : hasClopenBasis Y) : hasClopenBasis (X × Y) := by
  refine (hX.prod hY).of_isOpen_of_subset (fun u hu => (show IsClopen u from hu).2) ?_
  rintro u ⟨v, hv, w, hw, rfl⟩
  exact (show IsClopen v from hv).prod (show IsClopen w from hw)

lemma clopen_at_finite_fiber {T V : Type*} [MetricSpace T] [MetricSpace V] (hT : hasClopenBasis T)
    {D X : Set (T × V)} (hD : IsCompact D) (hXD : X ⊆ D) (x : X)
    (hfin : ({v : V | (x.val.1,v) ∈ D}).Finite) : x ∉ dimensionalKernel X := by
  classical
  apply not_not.mpr
  intro U hU hx
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hU
  let s : T := x.val.1
  let z : V := x.val.2
  let A : Set (T × V) := {x.val}
  let B : Set (T × V) := (fun y : V => (s,y)) '' ({v : V | (s,v) ∈ D} \ {z})
  have hB : IsClosed B := ((hfin.sdiff).image _).isClosed
  have hd : Disjoint A B := by
    rw [disjoint_singleton_left]
    rintro ⟨y, hy, he⟩
    exact hy.2 (by simpa [z] using congrArg Prod.snd he)
  obtain ⟨P, Q, hP, hQ, hAP, hBQ, hdPQ⟩ := normal_separation isClosed_singleton hB hd
  let Z := Prod.fst '' (D \ ((P ∩ O) ∪ Q))
  have hZ : IsClosed Z := ((hD.diff ((hP.inter hO).union hQ)).image continuous_fst).isClosed
  have hs : s ∉ Z := by
    rintro ⟨⟨s',y⟩, ⟨hyD, hyN⟩, hss⟩
    change s' = s at hss
    subst s'
    apply hyN
    by_cases hz : y = z
    · subst y
      have hxx : (s,z) = x.val := rfl
      exact Or.inl ⟨hxx ▸ hAP (by simp), hxx ▸ hx⟩
    · exact Or.inr (hBQ ⟨y, ⟨hyD, hz⟩, rfl⟩)
  obtain ⟨C, hC, hsC, hCZ⟩ := hT.exists_subset_of_mem_open hs hZ.isOpen_compl
  have hC' : IsClopen C := hC
  let W : Set X := Subtype.val ⁻¹' (Prod.fst ⁻¹' C ∩ (P ∩ O))
  let W' : Set X := Subtype.val ⁻¹' (Prod.fst ⁻¹' C ∩ Q)
  have hWo : IsOpen W := ((hC'.2.preimage continuous_fst).inter (hP.inter hO)).preimage continuous_subtype_val
  have hW'o : IsOpen W' := ((hC'.2.preimage continuous_fst).inter hQ).preimage continuous_subtype_val
  have hWe : Wᶜ = (fun y : X => y.val.1) ⁻¹' Cᶜ ∪ W' := by
    ext y
    change (¬ (y.val.1 ∈ C ∧ y.val ∈ P ∩ O)) ↔ y.val.1 ∉ C ∨ (y.val.1 ∈ C ∧ y.val ∈ Q)
    by_cases hy : y.val.1 ∈ C
    · have hm : y.val ∈ P ∩ O ∨ y.val ∈ Q := by
        by_contra hh
        exact hCZ hy ⟨y.val, ⟨hXD y.property, hh⟩, rfl⟩
      have hnot : ¬ (y.val ∈ P ∩ O ∧ y.val ∈ Q) := fun H => disjoint_left.mp hdPQ H.1.1 H.2
      tauto
    · tauto
  have hWc : IsClosed W := ⟨by
    rw [hWe]
    exact (hC'.1.isOpen_compl.preimage (continuous_fst.comp continuous_subtype_val)).union hW'o⟩
  exact ⟨W, ⟨hWc, hWo⟩, ⟨hsC, hAP (by simp), hx⟩, fun y hy => hy.2.2⟩

lemma graph_basis {T V : Type*} [MetricSpace T] [MetricSpace V]
    (hT : hasClopenBasis T) (X : Set (T × V)) (G : Set V) (hX : ∀ x ∈ X, x.2 ∈ G)
    (hR : ∀ v : V, ∀ ε > 0, ∃ r ∈ Ioo 0 ε, {y ∈ G | dist y v = r}.Finite) :
    IsTopologicalBasis {U : Set X | IsOpen U ∧ hasClopenBasis (↥(frontier U))} := by
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.1)
  intro x U hx hU
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨ε, hε, hOε⟩ := Metric.isOpen_iff.mp hO x.val hx
  obtain ⟨C, hC, hxC, hCsub⟩ := hT.exists_subset_of_mem_open (Metric.mem_ball_self (x := x.val.1) hε) Metric.isOpen_ball
  obtain ⟨r, hr, hfin⟩ := hR x.val.2 ε hε
  let W : Set X := Subtype.val ⁻¹' (C ×ˢ Metric.ball x.val.2 r)
  have hW : IsOpen W := ((show IsClopen C from hC).2.prod Metric.isOpen_ball).preimage continuous_subtype_val
  have hclosed : IsClosed (Subtype.val ⁻¹' (C ×ˢ Metric.closedBall x.val.2 r) : Set X) :=
    ((show IsClopen C from hC).1.prod Metric.isClosed_closedBall).preimage continuous_subtype_val
  have hcl : closure W ⊆ (Subtype.val ⁻¹' (C ×ˢ Metric.closedBall x.val.2 r) : Set X) :=
    closure_minimal (fun y hy => ⟨hy.1, le_of_lt (Metric.mem_ball.mp hy.2)⟩) hclosed
  let S := {y ∈ G | dist y x.val.2 = r}
  have hs (y : frontier W) : y.val.val.2 ∈ S := by
    have hy := y.property
    change y.val ∈ closure W \ interior W at hy
    rw [hW.interior_eq] at hy
    have hu := hcl hy.1
    exact ⟨hX _ y.val.property, le_antisymm hu.2 (le_of_not_gt fun hh => hy.2 ⟨hu.1, hh⟩)⟩
  let f (y : frontier W) : T × S := (y.val.val.1, ⟨y.val.val.2, hs y⟩)
  have hin : IsInducing f := by
    apply IsInducing.of_comp (g := fun p : T × S => (p.1, p.2.val))
    · exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
    · exact continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    · exact IsInducing.subtypeVal.comp IsInducing.subtypeVal
  have : Finite S := hfin
  have hS := countable_clopen_basis S
  refine ⟨W, ⟨hW, basis_under_inducing hin (prod_clopen_basis hT hS)⟩, ⟨hxC, Metric.mem_ball_self hr.1⟩, ?_⟩
  intro y hy
  apply hOε
  change dist y.val x.val < ε
  rw [Prod.dist_eq]
  exact max_lt (hCsub hy.1) (lt_trans hy.2 hr.2)

lemma separated_clopen {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompletelyNormalSpace Y] {f : X → Y} (hf : IsEmbedding f) (A : Set X) (hA : IsClopen A) :
    ∃ U V : Set Y, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ f '' A ⊆ U ∧ f '' Aᶜ ⊆ V := by
  have key (B : Set X) (hB : IsClosed B) : Disjoint (closure (f '' B)) (f '' Bᶜ) := by
    refine disjoint_left.mpr ?_
    rintro _ hy ⟨x, hx, rfl⟩
    apply hx
    rw [← hB.closure_eq, hf.closure_eq_preimage_closure_image]
    exact hy
  obtain ⟨U,V,hU,hV,hu,hv,hd⟩ := separatedNhds_iff_disjoint.mpr (CompletelyNormalSpace.completely_normal
    (key A hA.1) (by simpa using (key Aᶜ hA.2.isClosed_compl).symm))
  exact ⟨U,V,hU,hV,hd,hu,hv⟩

lemma no_fiber_crossing {T : Type*} [MetricSpace T] [CompleteSpace T]
    (F : T → Set ℝ) (X : Set (T × ℝ)) (E : Set T) (hE : E.Countable)
    (hcompact : IsCompact {p : T × ℝ | p.2 ∈ F p.1})
    (hconn : ∀ s, IsPreconnected (F s))
    (hlarge : ∀ s ∉ E, ∀ y ∈ F s, (s,y) ∈ X)
    (hc : ∀ s ∈ E, ∃ y ∈ F s, (s,y) ∈ X ∧ ∀ z ∈ F s, ∀ W ∈ 𝓝 s,
        ∃ t ∈ W, t ≠ s ∧ y ∈ F t ∧ z ∈ F t)
    {U V : Set (T × ℝ)} (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    (hcov : X ⊆ U ∪ V) :
    ¬ ∃ s, (∃ y ∈ F s, (s,y) ∈ U) ∧ ∃ z ∈ F s, (s,z) ∈ V := by
  let P := Prod.fst '' ({p : T × ℝ | p.2 ∈ F p.1} \ (U ∪ V))
  have hPcl : IsClosed P := ((hcompact.diff (hU.union hV)).image continuous_fst).isClosed
  have hPE : P ⊆ E := by
    rintro _ ⟨⟨s,y⟩, ⟨hy, hnot⟩, rfl⟩
    by_contra hs
    exact hnot (hcov (hlarge s hs y hy))
  let Q := {s : T | (∃ y ∈ F s, (s,y) ∈ U) ∧ ∃ z ∈ F s, (s,z) ∈ V}
  have hQP : Q ⊆ P := by
    rintro s ⟨⟨y, hy, hyu⟩, ⟨z, hz, hzv⟩⟩
    by_contra hn
    let g : ℝ → T × ℝ := fun r => (s,r)
    have hg : Continuous g := continuous_const.prodMk continuous_id
    have hmaps : F s ⊆ g ⁻¹' U ∪ g ⁻¹' V := by
      intro r hr
      by_contra hn'
      exact hn ⟨(s,r), ⟨hr, hn'⟩, rfl⟩
    obtain ⟨r, _, hru, hrv⟩ := hconn s _ _ (hU.preimage hg) (hV.preimage hg) hmaps
      ⟨y, hy, hyu⟩ ⟨z, hz, hzv⟩
    exact disjoint_left.mp hd hru hrv
  have hpre : Preperfect Q := by
    apply preperfect_iff_nhds.mpr
    intro s hs W hW
    obtain ⟨y, hy, hyX, H⟩ := hc s (hPE (hQP hs))
    have lift (y : ℝ) {A : Set (T × ℝ)} (hA : IsOpen A) (hyA : (s,y) ∈ A) :
        {t : T | (t,y) ∈ A} ∈ 𝓝 s :=
      (hA.preimage (continuous_id.prodMk continuous_const)).mem_nhds hyA
    rcases hcov hyX with hyu | hyv
    · obtain ⟨z, hz, hzv⟩ := hs.2
      obtain ⟨t, ⟨htW, htu, htv⟩, hts, hyt, hzt⟩ :=
        H z hz _ (inter_mem hW (inter_mem (lift y hU hyu) (lift z hV hzv)))
      exact ⟨t, ⟨htW, ⟨y, hyt, htu⟩, ⟨z, hzt, htv⟩⟩, hts⟩
    · obtain ⟨z, hz, hzu⟩ := hs.1
      obtain ⟨t, ⟨htW, htu, htv⟩, hts, hyt, hzt⟩ :=
        H z hz _ (inter_mem hW (inter_mem (lift z hU hzu) (lift y hV hyv)))
      exact ⟨t, ⟨htW, ⟨z, hzt, htu⟩, ⟨y, hyt, htv⟩⟩, hts⟩
  intro hne
  obtain ⟨e, he, _, hinj⟩ := hpre.perfect_closure.exists_nat_bool_injection (show Q.Nonempty from hne).closure
  have hce : Countable (range e) := hE.mono (he.trans ((closure_minimal hQP hPcl).trans hPE))
  have hCount : Countable (ℕ → Bool) := Function.Injective.countable
    (f := fun b => (⟨e b, mem_range_self b⟩ : range e)) fun a b h => hinj (congrArg Subtype.val h)
  obtain ⟨g,hg⟩ := (show (univ : Set (ℕ → Bool)).Countable from to_countable _).exists_eq_range
    ⟨fun _ => false, mem_univ _⟩
  have hmem : (fun n => !(g n n)) ∈ range g := hg ▸ mem_univ _
  obtain ⟨m,hm⟩ := hmem
  have neq : g m m = !(g m m) := congrFun hm m
  cases hb : g m m <;> rw [hb] at neq <;> contradiction

namespace Edge

abbrev Digits := ℕ → Fin 3
noncomputable instance digitsMetric : MetricSpace Digits := PiNat.metricSpace
instance digitsComplete : CompleteSpace Digits := PiNat.completeSpace

lemma digitBasis : hasClopenBasis Digits := by
  apply (PiNat.isTopologicalBasis_cylinders (fun _ => Fin 3)).of_isOpen_of_subset
  · intro u hu; exact (show IsClopen u from hu).2
  · rintro u ⟨x, n, rfl⟩
    refine ⟨?_, PiNat.isOpen_cylinder _ _ _⟩
    rw [show PiNat.cylinder x n = ⋂ i : Fin n, (fun y : Digits => y i.val) ⁻¹' {x i.val} by
      ext y
      rw [PiNat.mem_cylinder_iff]
      simp only [mem_iInter, mem_preimage, mem_singleton_iff]
      constructor
      · intro h i; exact h i.val i.isLt
      · intro h i hi; exact h ⟨i,hi⟩]
    exact isClosed_iInter fun i => isClosed_singleton.preimage (continuous_apply i.val)

noncomputable def bounds (s : Digits) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | n + 1 =>
    let p := bounds s n
    if s n = 0 then p
    else if s n = 1 then (p.1, (p.1 + p.2) / 2)
    else ((p.1 + p.2) / 2, p.2)

lemma bounds_order (s : Digits) (n : ℕ) : (bounds s n).1 ≤ (bounds s n).2 := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    simp only [bounds]
    split
    · exact ih
    · split <;> dsimp <;> linarith

def stopped (s : Digits) : Prop := ∃ N, ∀ n ≥ N, s n = 0

lemma stopped_countable : {s : Digits | stopped s}.Countable := by
  classical
  let extend (n : ℕ) (t : Fin n → Fin 3) (i : ℕ) : Fin 3 := if hi : i < n then t ⟨i, hi⟩ else 0
  refine (countable_iUnion fun n => countable_range (extend n)).mono ?_
  rintro s ⟨n, hn⟩
  refine mem_iUnion.mpr ⟨n, ⟨fun i => s i, ?_⟩⟩
  ext i
  by_cases hi : i < n
  · simp [extend, hi]
  · rw [hn i (by omega)]; simp [extend, hi]

lemma bounds_continuous (n : ℕ) : Continuous (fun s : Digits => bounds s n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [bounds]
    have h (k : Fin 3) : ∀ a ∈ frontier {s : Digits | s n = k}, False := by
      have hc : IsClopen {s : Digits | s n = k} := (isClopen_discrete {k}).preimage (continuous_apply n)
      simp [hc.frontier_eq]
    apply Continuous.if (fun a ha => (h 0 a ha).elim) ih
    apply Continuous.if (fun a ha => (h 1 a ha).elim)
    · exact ih.fst.prodMk ((ih.fst.add ih.snd).div_const 2)
    · exact ((ih.fst.add ih.snd).div_const 2).prodMk ih.snd

def sectionAt (s : Digits) (n : ℕ) : Set ℝ := Icc (bounds s n).1 (bounds s n).2
def fiber (s : Digits) : Set ℝ := ⋂ n, sectionAt s n
def fence : Set (Digits × ℝ) := {p | p.2 ∈ fiber p.1}

lemma fence_closed : IsClosed fence := by
  rw [show fence = ⋂ n, {p : Digits × ℝ | p.2 ∈ sectionAt p.1 n} by ext p; simp [fence, fiber]]
  apply isClosed_iInter
  intro n
  exact (isClosed_le ((bounds_continuous n).fst.comp continuous_fst) continuous_snd).inter
    (isClosed_le continuous_snd ((bounds_continuous n).snd.comp continuous_fst))

lemma fence_compact : IsCompact fence := by
  apply (isCompact_univ.prod isCompact_Icc).of_isClosed_subset fence_closed
  exact fun p hp => ⟨mem_univ _, (mem_iInter.mp hp) 0⟩

lemma section_anti (s : Digits) : Antitone (sectionAt s) := by
  apply antitone_nat_of_succ_le
  intro n x hx
  have ho := bounds_order s n
  change (bounds s n).1 ≤ x ∧ x ≤ (bounds s n).2
  change (bounds s (n+1)).1 ≤ x ∧ x ≤ (bounds s (n+1)).2 at hx
  simp only [bounds] at hx
  split at hx
  · exact hx
  · split at hx <;> obtain ⟨h₁, h₂⟩ := hx <;> dsimp at h₁ h₂ <;> constructor <;> linarith

lemma stop_eq (s : Digits) {N : ℕ} (hN : ∀ n ≥ N, s n = 0) {k : ℕ} (hk : N ≤ k) :
    bounds s k = bounds s N := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => simp [bounds, hN k hk, ih]

lemma fiber_stop (s : Digits) {N : ℕ} (hN : ∀ n ≥ N, s n = 0) : fiber s = sectionAt s N := by
  refine Subset.antisymm (iInter_subset _ _) ?_
  intro y hy
  apply mem_iInter.mpr
  intro k
  by_cases hk : N ≤ k
  · simpa only [sectionAt, stop_eq s hN hk] using hy
  · exact section_anti s (by omega) hy

noncomputable def width (s : Digits) (n : ℕ) : ℝ := (bounds s n).2 - (bounds s n).1

lemma width_anti (s : Digits) : Antitone (width s) := by
  apply antitone_nat_of_succ_le
  intro n
  have ho := bounds_order s n
  simp only [width, bounds]
  split
  · exact le_rfl
  · split <;> dsimp <;> linarith

lemma width_small {s : Digits} (h : ¬ stopped s) (k : ℕ) : ∃ n, width s n ≤ (1/2 : ℝ)^k := by
  induction k with
  | zero => exact ⟨0, by norm_num [width, bounds]⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    have hv : ∃ m ≥ n, s m ≠ 0 := by
      by_contra! hv
      exact h ⟨n, hv⟩
    obtain ⟨m, hmn, hm⟩ := hv
    refine ⟨m+1, ?_⟩
    have hw := (width_anti s hmn).trans hn
    simp only [pow_succ, width, bounds, if_neg hm] at ⊢
    unfold width at hw
    split <;> dsimp <;> linarith

lemma fiber_single {s : Digits} (h : ¬ stopped s) : (fiber s).Subsingleton := by
  intro x hx y hy
  have hle (a b : ℝ) (ha : a ∈ fiber s) (hb : b ∈ fiber s) : a ≤ b := by
    by_contra! hba
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hba) (show (1/2 : ℝ) < 1 by norm_num)
    obtain ⟨n, hn⟩ := width_small h k
    have ha' : a ≤ (bounds s n).2 := ((mem_iInter.mp ha) n).2
    have hb' : (bounds s n).1 ≤ b := ((mem_iInter.mp hb) n).1
    unfold width at hn
    linarith
  exact le_antisymm (hle x y hx hy) (hle y x hy hx)

def root : Digits := fun _ => 0
noncomputable def mid (s : Digits) (n : ℕ) : ℝ := ((bounds s n).1 + (bounds s n).2) / 2

def edgeSet : Set (Digits × ℝ) := {p | p ∈ fence ∧
    (¬ stopped p.1 ∨ (∃ N, (∀ n ≥ N, p.1 n = 0) ∧ p.2 = mid p.1 N) ∨
      p.1 = root ∧ (p.2 = 0 ∨ p.2 = 1))}

lemma midpoint_mem (s : Digits) {N : ℕ} (hN : ∀ n ≥ N, s n = 0) : (s, mid s N) ∈ edgeSet := by
  refine ⟨?_, Or.inr (Or.inl ⟨N, hN, rfl⟩)⟩
  change mid s N ∈ fiber s
  rw [fiber_stop s hN]
  have ho := bounds_order s N
  change (bounds s N).1 ≤ mid s N ∧ mid s N ≤ (bounds s N).2
  unfold mid
  constructor <;> linarith

lemma root_mem (a : ℝ) (ha : a = 0 ∨ a = 1) : (root, a) ∈ edgeSet := by
  refine ⟨?_, Or.inr (Or.inr ⟨rfl, ha⟩)⟩
  change a ∈ fiber root
  rw [fiber_stop root (N := 0) (by intro _ _; rfl)]
  rcases ha with rfl | rfl <;> norm_num [sectionAt, bounds]

lemma prefix_bounds {s t : Digits} {n : ℕ} (h : ∀ k < n, s k = t k) : bounds s n = bounds t n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bounds, bounds, h n (by omega), ih (fun k hk => h k (by omega))]

lemma child_fiber {s : Digits} {m : ℕ} (hm : ∀ n ≥ m, s n = 0) (k : Fin 3) (hk : k ≠ 0) :
    fiber (Function.update s m k) = if k = 1 then Icc (bounds s m).1 (mid s m)
      else Icc (mid s m) (bounds s m).2 := by
  have hstop : ∀ n ≥ m+1, Function.update s m k n = 0 := by
    intro n hn
    simp [Function.update_of_ne (show n ≠ m by omega), hm n (by omega)]
  rw [fiber_stop _ hstop]
  have hprev : bounds (Function.update s m k) m = bounds s m := by
    apply prefix_bounds
    intro i hi
    exact Function.update_of_ne (by omega) _ _
  simp [sectionAt, bounds, hprev, hk, mid]
  split <;> rfl

lemma update_tendsto (s : Digits) (k : Fin 3) :
    Tendsto (fun m : ℕ => Function.update s m k) atTop (𝓝 s) := by
  apply tendsto_pi_nhds.mpr
  intro n
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop n] with m hm
  simp [Function.update_of_ne (ne_of_lt hm)]

lemma fiber_approximating : ∀ s : Digits, stopped s → ∃ y ∈ fiber s, (s,y) ∈ edgeSet ∧
    ∀ z ∈ fiber s, ∀ W ∈ 𝓝 s, ∃ t ∈ W, t ≠ s ∧ y ∈ fiber t ∧ z ∈ fiber t := by
  rintro s ⟨N, hN⟩
  have hy := midpoint_mem s hN
  refine ⟨mid s N, hy.1, hy, ?_⟩
  intro z hz W hW
  rw [fiber_stop s hN] at hz
  let k : Fin 3 := if z ≤ mid s N then 1 else 2
  have hk : k ≠ 0 := by dsimp [k]; split <;> decide
  have he := (update_tendsto s k).eventually_mem hW
  obtain ⟨m, hm, hmW⟩ := (eventually_ge_atTop N |>.and he).exists
  let t := Function.update s m k
  refine ⟨t, hmW, ?_, ?_⟩
  · intro e
    exact hk (by simpa [t, Function.update_self, hN m hm] using congrFun e m)
  · change mid s N ∈ fiber (Function.update s m k) ∧ z ∈ fiber (Function.update s m k)
    have hb := stop_eq s hN hm
    have hmid : mid s m = mid s N := by simp [mid, hb]
    rw [child_fiber (fun n hn => hN n (hm.trans hn)) k hk, hb, hmid]
    have hxy : mid s N ∈ fiber s := hy.1
    rw [fiber_stop s hN] at hxy
    by_cases hzz : z ≤ mid s N
    · have hk1 : k = 1 := if_pos hzz
      simp only [hk1, if_true, mem_Icc]
      exact ⟨⟨hxy.1, le_rfl⟩, hz.1, hzz⟩
    · have hk2 : k ≠ 1 := by simp [k, hzz]
      simp only [hk2, if_false, mem_Icc]
      exact ⟨⟨le_rfl, hxy.2⟩, le_of_not_ge hzz, hz.2⟩

lemma edge_insep (A : Set edgeSet) (hA : IsClopen A) (ha : ⟨(root,0),root_mem 0 (Or.inl rfl)⟩ ∈ A) :
    ⟨(root,1),root_mem 1 (Or.inr rfl)⟩ ∈ A := by
  by_contra hb
  obtain ⟨U,V,hU,hV,hd,hu,hv⟩ := separated_clopen IsEmbedding.subtypeVal A hA
  have hcov : edgeSet ⊆ U ∪ V := by
    intro p hp
    by_cases h : (⟨p,hp⟩ : edgeSet) ∈ A
    · exact Or.inl (hu ⟨⟨p,hp⟩,h,rfl⟩)
    · exact Or.inr (hv ⟨⟨p,hp⟩,h,rfl⟩)
  refine no_fiber_crossing fiber edgeSet {s | stopped s} stopped_countable fence_compact
    (fun s => (convex_iInter fun _ => convex_Icc _ _).isPreconnected)
    (fun s hs y hy => ⟨hy,Or.inl hs⟩) fiber_approximating hU hV hd hcov ?_
  exact ⟨root, ⟨0, (root_mem 0 (Or.inl rfl)).1, hu ⟨_,ha,rfl⟩⟩,
    ⟨1, (root_mem 1 (Or.inr rfl)).1, hv ⟨_,hb,rfl⟩⟩⟩

lemma exceptional_countable : {p : Digits × ℝ | p ∈ edgeSet ∧ stopped p.1}.Countable := by
  let W := ⋃ n, (fun s : Digits => (s, mid s n)) '' {s | stopped s}
  have hW : W.Countable := countable_iUnion fun _ => stopped_countable.image _
  apply (hW.union ((countable_singleton (root, (0 : ℝ))).union (countable_singleton (root, (1 : ℝ))))).mono
  rintro ⟨s,y⟩ ⟨hp, hs⟩
  rcases hp.2 with hn | ⟨n, _, he⟩ | ⟨he, hh⟩
  · contradiction
  · change y = mid s n at he
    exact Or.inl (mem_iUnion.mpr ⟨n,s,hs,by rw [he]⟩)
  · change s = root at he
    change y = 0 ∨ y = 1 at hh
    rcases hh with h | h <;> subst s <;> subst y <;> simp

end Edge

abbrev V := Fin 5
abbrev Coords := V → ℝ
abbrev Ed := {p : V × V // p.1 ≠ p.2}

def apart (p q : Ed) : Prop := p.val.1 ≠ q.val.1 ∧ p.val.1 ≠ q.val.2 ∧ p.val.2 ≠ q.val.1 ∧ p.val.2 ≠ q.val.2
lemma apart_symm {p q : Ed} (h : apart p q) : apart q p := ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

lemma paths_from_closed_edges {X : Type*} [TopologicalSpace X]
    (v : V → X) (S : Ed → Set X) (hC : ∀ p, IsClosed (S p))
    (hD : ∀ p q, apart p q → Disjoint (S p) (S q))
    (hV : ∀ p k, k ≠ p.val.1 → k ≠ p.val.2 → v k ∉ S p)
    (h₀ : ∀ p, v p.val.1 ∈ S p) (h₁ : ∀ p, v p.val.2 ∈ S p)
    (hsep : ∀ p (U : Set ↑(S p)), IsClopen U → ⟨v p.val.1, h₀ p⟩ ∈ U → ⟨v p.val.2, h₁ p⟩ ∈ U)
    (f : X → ℂ) (hf : IsEmbedding f) :
    ∃ P : ∀ p : Ed, Path (f (v p.val.1)) (f (v p.val.2)),
      (∀ p q, apart p q → ∀ s t, P p s ≠ P q t) ∧
      (∀ p k, k ≠ p.val.1 → k ≠ p.val.2 → ∀ t, P p t ≠ f (v k)) := by
  classical
  let W (p : Ed) : Set ℂ :=
    (⋂ q : Ed, if apart p q then {z | Metric.infEDist z (f '' S p) < Metric.infEDist z (f '' S q)} else univ) ∩
    ⋂ k : V, if k ≠ p.val.1 ∧ k ≠ p.val.2 then {f (v k)}ᶜ else univ
  have hW (p : Ed) : IsOpen (W p) := by
    apply IsOpen.inter <;> apply isOpen_iInter_of_finite <;> intro q <;> split
    · exact isOpen_lt Metric.continuous_infEDist Metric.continuous_infEDist
    · exact isOpen_univ
    · exact isClosed_singleton.isOpen_compl
    · exact isOpen_univ
  have hsub (p : Ed) (x : X) (hx : x ∈ S p) : f x ∈ W p := by
    constructor
    · apply mem_iInter.mpr
      intro q
      by_cases h : apart p q
      · rw [if_pos h]
        change Metric.infEDist (f x) (f '' S p) < Metric.infEDist (f x) (f '' S q)
        rw [Metric.infEDist_zero_of_mem (mem_image_of_mem _ hx), Metric.infEDist_pos_iff_notMem_closure]
        intro hcl
        have hxq : x ∈ S q := by
          rw [← (hC q).closure_eq, hf.closure_eq_preimage_closure_image]
          exact hcl
        exact disjoint_left.mp (hD p q h) hx hxq
      · simp [h]
    · apply mem_iInter.mpr
      intro k
      by_cases h : k ≠ p.val.1 ∧ k ≠ p.val.2
      · rw [if_pos h]
        intro he
        have eq : x = v k := hf.injective (show f x = f (v k) from he)
        exact hV p k h.1 h.2 (eq ▸ hx)
      · simp [h]
  have hj (p : Ed) : JoinedIn (W p) (f (v p.val.1)) (f (v p.val.2)) := by
    let g : S p → W p := fun x => ⟨f x.val, hsub p _ x.property⟩
    have hg : Continuous g := (hf.continuous.comp continuous_subtype_val).subtype_mk _
    have hloc := (hW p).locallyPathConnectedSpace
    let a : S p := ⟨v p.val.1, h₀ p⟩
    let b : S p := ⟨v p.val.2, h₁ p⟩
    have hb : Joined (g a) (g b) := hsep p (g ⁻¹' pathComponent (g a))
      ((IsClopen.pathComponent _).preimage hg) (Joined.refl (g a))
    obtain ⟨path⟩ := hb
    exact ⟨path.map continuous_subtype_val, fun t => (path t).property⟩
  choose P hP using hj
  refine ⟨P, ?_, ?_⟩
  · intro p q h s t he
    have hs := mem_iInter.mp (hP p s).1 q
    have ht := mem_iInter.mp (hP q t).1 p
    rw [if_pos h] at hs
    rw [if_pos (apart_symm h), ← he] at ht
    change Metric.infEDist (P p s) (f '' S p) < Metric.infEDist (P p s) (f '' S q) at hs
    exact lt_asymm hs ht
  · intro p k hki hkj t
    have ht := mem_iInter.mp (hP p t).2 k
    rwa [if_pos ⟨hki,hkj⟩] at ht

instance contract_I : ContractibleSpace unitInterval :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

instance locally_I : LocallyPathConnectedSpace unitInterval := by
  apply LocallyPathConnectedSpace.of_bases (fun x => Metric.nhds_basis_ball (x := x))
  intro x r hr
  let U := Metric.ball (x : ℝ) r ∩ unitInterval
  have hC : Convex ℝ U := (convex_ball _ _).inter (convex_Icc _ _)
  have he : Metric.ball x r = Subtype.val ⁻¹' U := by ext y; simp [U, Metric.mem_ball, Subtype.dist_eq]
  rw [he]
  have hne : U.Nonempty := ⟨x, Metric.mem_ball_self hr, x.property⟩
  let f : U → unitInterval := fun y => ⟨y, y.property.2⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hrange : range f = Subtype.val ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩; exact z.property
    · intro hy; exact ⟨⟨y, hy⟩, Subtype.ext rfl⟩
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp (hC.isPathConnected hne)
  rw [← hrange]
  exact isPathConnected_range hf

lemma continuous_log_of_ne_zero {Y : Type*} [TopologicalSpace Y]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] (f : C(Y, ℂ))
    (h : ∀ y, f y ≠ 0) (y : Y) : ∃ g : C(Y, ℂ), ∀ t, Complex.exp (g t) = f t := by
  obtain ⟨g, ⟨_, he⟩, _⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f (Complex.exp_log (h y)) h
  exact ⟨g, congrFun he⟩

lemma log_increments {f g : C(unitInterval, ℂ)}
    (h : ∀ t, Complex.exp (f t) = Complex.exp (g t)) : f 1 - f 0 = g 1 - g 0 := by
  let z := f 0 - g 0
  have hz : Complex.exp z = 1 := by
    dsimp [z]; rw [Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  let base : C(unitInterval, ℂ) := ⟨fun t => Complex.exp (g t), Complex.continuous_exp.comp g.continuous⟩
  have hg0 : Complex.exp (f 0) = base 0 := h 0
  obtain ⟨F, _, hF⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts base hg0
    (fun t => Complex.exp_ne_zero (g t))
  have hf : f = F := hF f ⟨rfl, funext h⟩
  let G : C(unitInterval, ℂ) := g + ContinuousMap.const _ z
  have hG : G = F := hF G ⟨by change g 0 + (f 0 - g 0) = f 0; abel,
    by funext t; change Complex.exp (g t + z) = Complex.exp (g t); simp [Complex.exp_add, hz]⟩
  rw [hf.trans hG.symm]
  change g 1 + z - (g 0 + z) = g 1 - g 0
  abel

lemma log_square_eq (p q : C(unitInterval, ℂ)) (h : ∀ s t, p s ≠ q t)
    (A₀ A₁ B₀ B₁ : C(unitInterval, ℂ))
    (hA₀ : ∀ t, Complex.exp (A₀ t) = p t - q 0) (hA₁ : ∀ t, Complex.exp (A₁ t) = p t - q 1)
    (hB₀ : ∀ t, Complex.exp (B₀ t) = q t - p 0) (hB₁ : ∀ t, Complex.exp (B₁ t) = q t - p 1) :
    (A₀ 1 - A₀ 0) - (A₁ 1 - A₁ 0) - (B₀ 1 - B₀ 0) + (B₁ 1 - B₁ 0) = 0 := by
  let f : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun st => p st.1 - q st.2, (p.continuous.comp continuous_fst).sub (q.continuous.comp continuous_snd)⟩
  obtain ⟨g, hg⟩ := continuous_log_of_ne_zero f (fun st => sub_ne_zero.mpr (h st.1 st.2)) (0,0)
  let ga (s : unitInterval) : C(unitInterval, ℂ) :=
    ⟨fun t => g (t,s), g.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let gb (s : unitInterval) : C(unitInterval, ℂ) :=
    ⟨fun t => g (s,t) + (Real.pi : ℂ) * Complex.I,
      (g.continuous.comp (continuous_const.prodMk continuous_id)).add continuous_const⟩
  have hga (s t : unitInterval) : Complex.exp (ga s t) = p t - q s := hg (t,s)
  have hgb (s t : unitInterval) : Complex.exp (gb s t) = q t - p s := by
    change Complex.exp (g (s,t) + (Real.pi : ℂ) * Complex.I) = _
    rw [Complex.exp_add_pi_mul_I, hg (s,t)]
    change -(p s - q t) = q t - p s
    abel
  rw [log_increments (fun t => (hA₀ t).trans (hga 0 t).symm),
      log_increments (fun t => (hA₁ t).trans (hga 1 t).symm),
      log_increments (fun t => (hB₀ t).trans (hgb 0 t).symm),
      log_increments (fun t => (hB₁ t).trans (hgb 1 t).symm)]
  dsimp [ga, gb]
  abel

lemma log_avoiding {a b z : ℂ} (p : Path a b) (h : ∀ t, p t ≠ z)
    (L R : ℂ) (hL : Complex.exp L = a - z) (hR : Complex.exp R = b - z) :
    ∃ (g : C(unitInterval, ℂ)) (n : ℤ), (∀ t, Complex.exp (g t) = p t - z) ∧
      g 1 - g 0 = R - L + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
  let f : C(unitInterval, ℂ) := ⟨fun t => p t - z, p.continuous.sub continuous_const⟩
  have hf0 : Complex.exp L = f 0 := by simpa [f] using hL
  obtain ⟨g, ⟨hg0, hg⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f hf0
    (fun t => sub_ne_zero.mpr (h t))
  have hg1 : Complex.exp (g 1) = Complex.exp R := by simpa [f, hR] using congrFun hg 1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (show Complex.exp (g 1 - R) = 1 by
    rw [Complex.exp_sub, hg1, div_self (Complex.exp_ne_zero _)])
  refine ⟨g, n, congrFun hg, ?_⟩
  linear_combination hn - hg0

lemma k5_parity (n : V → V → V → ℤ)
    (h₁ : ∀ a b c d, a < b → b < c → c < d → n a b c - n a b d - n c d a + n c d b = 0)
    (h₂ : ∀ a b c d, a < b → b < c → c < d → n a c b - n a c d - n b d a + n b d c = -1)
    (h₃ : ∀ a b c d, a < b → b < c → c < d → n a d b - n a d c - n b c a + n b c d = 0) : False := by
  have h0123 := h₁ 0 1 2 3 (by decide) (by decide) (by decide)
  have h0124 := h₁ 0 1 2 4 (by decide) (by decide) (by decide)
  have h0134 := h₁ 0 1 3 4 (by decide) (by decide) (by decide)
  have h0234 := h₁ 0 2 3 4 (by decide) (by decide) (by decide)
  have h1234 := h₁ 1 2 3 4 (by decide) (by decide) (by decide)
  have i0123 := h₂ 0 1 2 3 (by decide) (by decide) (by decide)
  have i0124 := h₂ 0 1 2 4 (by decide) (by decide) (by decide)
  have i0134 := h₂ 0 1 3 4 (by decide) (by decide) (by decide)
  have i0234 := h₂ 0 2 3 4 (by decide) (by decide) (by decide)
  have i1234 := h₂ 1 2 3 4 (by decide) (by decide) (by decide)
  have j0123 := h₃ 0 1 2 3 (by decide) (by decide) (by decide)
  have j0124 := h₃ 0 1 2 4 (by decide) (by decide) (by decide)
  have j0134 := h₃ 0 1 3 4 (by decide) (by decide) (by decide)
  have j0234 := h₃ 0 2 3 4 (by decide) (by decide) (by decide)
  have j1234 := h₃ 1 2 3 4 (by decide) (by decide) (by decide)
  have h : ∃ k : ℤ, 2 * k = -5 := by
    refine ⟨n 0 1 2 - n 2 3 0 - n 0 1 4 - n 2 4 0 - n 3 4 0 - n 0 2 4 + n 3 4 2 +
      n 1 2 3 + n 0 2 1 - n 1 3 0 + n 1 3 2 - n 1 4 0 + n 1 4 2 + n 0 3 1 - n 0 3 4 +
      n 2 4 3 - n 1 2 0 + n 0 4 1 - n 0 4 3 + n 2 3 4, ?_⟩
    linear_combination h0123 + h0124 + h0134 + h0234 + h1234 + i0123 + i0124 + i0134 + i0234 +
      i1234 + j0123 + j0124 + j0134 + j0234 + j1234
  obtain ⟨k, hk⟩ := h
  omega

lemma k5_square_arithmetic (S : V → V → ℂ) (hs : ∀ i j, S i j = S j i)
    (n : V → V → V → ℤ) (v : ℂ) (hv : 2 * v ≠ 0)
    (A : V → V → V → ℂ)
    (hA : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → A i j k = S j k + (if k < j then v else 0) -
      (S i k + (if k < i then v else 0)) + (n i j k : ℂ) * (2 * v))
    (hQ : ∀ i j k l, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      A i j k - A i j l - A k l i + A k l j = 0) : False := by
  apply k5_parity n
  all_goals
    intro a b c d hab hbc hcd
    have hac := hab.trans hbc
    have had := hac.trans hcd
    have hbd := hbc.trans hcd
  · have h := hQ a b c d hab.ne hcd.ne hac.ne had.ne hbc.ne hbd.ne
    rw [hA _ _ _ hab.ne hac.ne hbc.ne, hA _ _ _ hab.ne had.ne hbd.ne,
      hA _ _ _ hcd.ne hac.ne.symm had.ne.symm, hA _ _ _ hcd.ne hbc.ne.symm hbd.ne.symm] at h
    simp only [not_lt_of_gt hac, not_lt_of_gt hbc, not_lt_of_gt had, not_lt_of_gt hbd,
      if_false, if_true, hac, hbc, had, hbd, add_zero, hs c a, hs c b, hs d a, hs d b] at h
    have z : ((n a b c : ℂ) - n a b d - n c d a + n c d b) * (2 * v) = 0 := by linear_combination h
    exact_mod_cast (mul_eq_zero.mp z).resolve_right hv
  · have h := hQ a c b d hac.ne hbd.ne hab.ne had.ne hbc.ne.symm hcd.ne
    rw [hA _ _ _ hac.ne hab.ne hbc.ne.symm, hA _ _ _ hac.ne had.ne hcd.ne,
      hA _ _ _ hbd.ne hab.ne.symm had.ne.symm, hA _ _ _ hbd.ne hbc.ne hcd.ne.symm] at h
    simp only [not_lt_of_gt hab, not_lt_of_gt hcd, not_lt_of_gt had, not_lt_of_gt hbc,
      if_false, if_true, hab, hcd, had, hbc, add_zero, hs b a, hs c b, hs d a, hs d c] at h
    have z : ((n a c b : ℂ) - n a c d - n b d a + n b d c + 1) * (2 * v) = 0 := by linear_combination h
    have z' := (mul_eq_zero.mp z).resolve_right hv
    have zz : n a c b - n a c d - n b d a + n b d c + 1 = 0 := by exact_mod_cast z'
    omega
  · have h := hQ a d b c had.ne hbc.ne hab.ne hac.ne hbd.ne.symm hcd.ne.symm
    rw [hA _ _ _ had.ne hab.ne hbd.ne.symm, hA _ _ _ had.ne hac.ne hcd.ne.symm,
      hA _ _ _ hbc.ne hab.ne.symm hac.ne.symm, hA _ _ _ hbc.ne hbd.ne hcd.ne] at h
    simp only [not_lt_of_gt hab, not_lt_of_gt hac, not_lt_of_gt hbd, not_lt_of_gt hcd,
      if_false, if_true, hab, hac, hbd, hcd, add_zero, hs b a, hs c a, hs d b, hs d c] at h
    have z : ((n a d b : ℂ) - n a d c - n b c a + n b c d) * (2 * v) = 0 := by linear_combination h
    exact_mod_cast (mul_eq_zero.mp z).resolve_right hv

lemma k5_analytic (z : V → ℂ) (hz : Function.Injective z)
    (P : ∀ p : Ed, Path (z p.val.1) (z p.val.2))
    (hP : ∀ p q, apart p q → ∀ s t, P p s ≠ P q t)
    (hV : ∀ p k, k ≠ p.val.1 → k ≠ p.val.2 → ∀ t, P p t ≠ z k) : False := by
  classical
  let a := (Real.pi : ℂ) * Complex.I
  let S (i j : V) := Complex.log (z (min i j) - z (max i j))
  have hS (i j : V) : S i j = S j i := by simp [S, min_comm, max_comm]
  let L (i j : V) := S i j + if j < i then a else 0
  have hL (i j : V) (hij : i ≠ j) : Complex.exp (L i j) = z i - z j := by
    rcases lt_or_gt_of_ne hij with h | h
    · simp [L, S, min_eq_left h.le, max_eq_right h.le, not_lt_of_gt h, Complex.exp_log (sub_ne_zero.mpr (hz.ne hij))]
    · simp [L, S, a, min_eq_right h.le, max_eq_left h.le, h, Complex.exp_log (sub_ne_zero.mpr (hz.ne hij.symm))]
  have hx (i j k : V) : ∃ (g : C(unitInterval, ℂ)) (n : ℤ), ∀ (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k),
      (∀ t, Complex.exp (g t) = P ⟨(i,j),hij⟩ t - z k) ∧
        g 1 - g 0 = L j k - L i k + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · obtain ⟨g,n,hg,hn⟩ := log_avoiding (P ⟨(i,j),h.1⟩)
        (hV ⟨(i,j),h.1⟩ k h.2.1.symm h.2.2.symm) _ _ (hL i k h.2.1) (hL j k h.2.2)
      exact ⟨g, n, fun _ _ _ => ⟨hg, hn⟩⟩
    · exact ⟨0,0,fun h₁ h₂ h₃ => (h ⟨h₁,h₂,h₃⟩).elim⟩
  choose g n hn using hx
  let A (i j k : V) := g i j k 1 - g i j k 0
  have ha : 2 * a = 2 * (Real.pi : ℂ) * Complex.I := by unfold a; ring
  apply k5_square_arithmetic S hS n a (ha ▸ Complex.two_pi_I_ne_zero) A
  · intro i j k hij hik hjk
    rw [ha]
    exact (hn i j k hij hik hjk).2
  · intro i j k l hij hkl hik hil hjk hjl
    let p : Ed := ⟨(i,j), hij⟩
    let q : Ed := ⟨(k,l), hkl⟩
    apply log_square_eq (P p).toContinuousMap (P q).toContinuousMap (hP p q ⟨hik,hil,hjk,hjl⟩)
    · intro t; simpa [p,q] using (hn i j k hij hik hjk).1 t
    · intro t; simpa [p,q] using (hn i j l hij hil hjl).1 t
    · intro t; simpa [p,q] using (hn k l i hkl hik.symm hil.symm).1 t
    · intro t; simpa [p,q] using (hn k l j hkl hjk.symm hjl.symm).1 t

namespace G

noncomputable def vert (i : V) (k : V) : ℝ := if k = i then 1 else 0
noncomputable def lin (i j : V) (t : ℝ) (k : V) : ℝ := if k = i then 1-t else if k = j then t else 0

lemma lin_zero (i j : V) : lin i j 0 = vert i := by ext k; by_cases h : k = i <;> simp [lin, vert, h]
lemma lin_one (i j : V) (h : i ≠ j) : lin i j 1 = vert j := by
  ext k
  by_cases hk : k = i
  · subst k; simp [lin, vert, h]
  · simp [lin, vert, hk]

lemma vert_inj : Function.Injective vert := by
  intro i j h
  by_contra hn
  have he := congrFun h i
  simp [vert, hn] at he

lemma lin_cont (i j : V) : Continuous (lin i j) := by
  apply continuous_pi
  intro k
  by_cases hi : k = i
  · simp only [lin, if_pos hi]
    exact (continuous_const (y := (1 : ℝ))).sub continuous_id
  · by_cases hj : k = j
    · simp only [lin, if_neg hi, if_pos hj]
      exact continuous_id
    · simp only [lin, if_neg hi, if_neg hj]
      exact continuous_const

lemma lin_disjoint {i j k l : V} (hij : i ≠ j)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (s t : ℝ) :
    lin i j s ≠ lin k l t := by
  intro he
  have hi := congrFun he i
  have hj := congrFun he j
  simp [lin, hik, hil] at hi
  simp [lin, hij.symm, hjk, hjl] at hj
  linarith

noncomputable def lift {T : Type*} (p : Ed) (u : T × ℝ) : T × Coords := (u.1, lin p.val.1 p.val.2 u.2)
def joinSet {T : Type*} (X : Set (T × ℝ)) : Set (T × Coords) := ⋃ p : Ed, lift p '' X

lemma fiber_join_finite {T : Type*} {D : Set (T × ℝ)} {s : T} (h : {z : ℝ | (s,z) ∈ D}.Finite) :
    {v : Coords | (s,v) ∈ joinSet D}.Finite := by
  apply (finite_iUnion (fun p : Ed => h.image (lin p.val.1 p.val.2))).subset
  rintro x hx
  obtain ⟨p, ⟨⟨t,y⟩, hy, he⟩⟩ := mem_iUnion.mp hx
  change (t,lin p.val.1 p.val.2 y) = (s,x) at he
  obtain ⟨ht,hx⟩ := Prod.mk.inj he
  subst t
  exact mem_iUnion.mpr ⟨p, y, hy, hx⟩

variable {T : Type*} [MetricSpace T]

lemma lift_cont (p : Ed) : Continuous (lift (T := T) p) := continuous_fst.prodMk ((lin_cont _ _).comp continuous_snd)
lemma joinSet_compact {D : Set (T × ℝ)} (hD : IsCompact D) : IsCompact (joinSet D) :=
  isCompact_iUnion fun p => hD.image (lift_cont p)

lemma sphere_finite {x : Coords} {r : ℝ} (hr : 0 < r)
    (hn : ∀ k : V, dist (x k) (0 : ℝ) ≠ r) :
    {v : Coords | (∃ (p : Ed) (t : ℝ), lin p.val.1 p.val.2 t = v) ∧ dist v x = r}.Finite := by
  let C (k : V) := ({x k - r, x k + r, 1 - (x k - r), 1 - (x k + r)} : Set ℝ)
  have hC (k : V) : (C k).Finite := by simp [C]
  apply (finite_iUnion fun p : Ed => finite_iUnion fun k : V => (hC k).image (lin p.val.1 p.val.2)).subset
  rintro v ⟨⟨p,t,rfl⟩, hd⟩
  let y := lin p.val.1 p.val.2 t
  have hle : ∀ k, dist (y k) (x k) ≤ r := fun k => (dist_le_pi_dist y x k).trans (le_of_eq hd)
  have hex : ∃ k, dist (y k) (x k) = r := by
    by_contra! hh
    have H : dist y x < r := (dist_pi_lt_iff hr).2 fun k => lt_of_le_of_ne (hle k) (hh k)
    exact (lt_irrefl r) (hd ▸ H)
  obtain ⟨k, hk⟩ := hex
  have ha : y k = x k - r ∨ y k = x k + r := by
    rw [Real.dist_eq, abs_eq (le_of_lt hr)] at hk
    rcases hk with h | h
    · right; linarith
    · left; linarith
  refine mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨k, t, ?_, rfl⟩⟩
  change lin p.val.1 p.val.2 t k = x k - r ∨ lin p.val.1 p.val.2 t k = x k + r at ha
  by_cases hki : k = p.val.1
  · simp only [lin, if_pos hki] at ha
    rcases ha with h | h
    · have eq : t = 1 - (x k - r) := by linarith
      simp [C, eq]
    · have eq : t = 1 - (x k + r) := by linarith
      simp [C, eq]
  · by_cases hkj : k = p.val.2
    · simp only [lin, if_neg hki, if_pos hkj] at ha
      rcases ha with h | h <;> simp [C, h]
    · have hh : y k = 0 := by simp [y, lin, hki, hkj]
      exact False.elim (hn k (by simpa [hh, dist_comm] using hk))

def band (X : Set (T × ℝ)) (p : Ed) : Set ↑(joinSet X) :=
  (fun x => x.val.2) ⁻¹' (lin p.val.1 p.val.2 '' Icc 0 1)

lemma graph_wrap (X : Set (T × ℝ)) (root : T) (hX : ∀ u ∈ X, u.2 ∈ Icc 0 1)
    (h0 : (root, 0) ∈ X) (h1 : (root, 1) ∈ X)
    (he : ∀ U : Set X, IsClopen U → ⟨(root,0),h0⟩ ∈ U → ⟨(root,1),h1⟩ ∈ U) :
    ∃ v : V → ↑(joinSet X), Function.Injective v ∧
      (∀ p, IsClosed (band X p)) ∧ (∀ p q, apart p q → Disjoint (band X p) (band X q)) ∧
      (∀ p k, k ≠ p.val.1 → k ≠ p.val.2 → v k ∉ band X p) ∧
      ∃ (h₀ : ∀ p, v p.val.1 ∈ band X p) (h₁ : ∀ p, v p.val.2 ∈ band X p),
      ∀ p (U : Set ↑(band X p)), IsClopen U → ⟨v p.val.1, h₀ p⟩ ∈ U → ⟨v p.val.2, h₁ p⟩ ∈ U := by
  have hvert (i : V) : (root,vert i) ∈ joinSet X := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact mem_iUnion.mpr ⟨⟨(i,j),hj.symm⟩, (root,0), h0, by simp [lift,lin_zero]⟩
  let v (i : V) : ↑(joinSet X) := ⟨(root,vert i), hvert i⟩
  have hv : Function.Injective v := fun _ _ h => vert_inj (congrArg (fun x => x.val.2) h)
  refine ⟨v, hv, ?_, ?_, ?_, ?_⟩
  · intro p
    exact (isCompact_Icc.image (lin_cont _ _)).isClosed.preimage (continuous_snd.comp continuous_subtype_val)
  · intro p q h
    refine disjoint_left.mpr ?_
    rintro x ⟨s, _, hs⟩ ⟨t, _, ht⟩
    exact lin_disjoint p.property h.1 h.2.1 h.2.2.1 h.2.2.2 s t (hs.trans ht.symm)
  · intro p k hki hkj
    rintro ⟨t, _, ht⟩
    have h := congrFun ht k
    simp [v, vert, lin, hki, hkj] at h
  · have hv₀ (p : Ed) : v p.val.1 ∈ band X p := ⟨0, by simp, lin_zero _ _⟩
    have hv₁ (p : Ed) : v p.val.2 ∈ band X p := ⟨1, by simp, lin_one _ _ p.property⟩
    refine ⟨hv₀, hv₁, ?_⟩
    intro p U hU hmem
    let map (x : X) : ↑(joinSet X) := ⟨lift p x.val, mem_iUnion.mpr ⟨p, x.val, x.property, rfl⟩⟩
    let g (x : X) : ↑(band X p) := ⟨map x, ⟨x.val.2, hX _ x.property, rfl⟩⟩
    have hg : Continuous g := ((lift_cont p).comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _
    have hg₀ : g ⟨(root,0),h0⟩ = ⟨v p.val.1, hv₀ p⟩ := by
      apply Subtype.ext; apply Subtype.ext; simp [g, map, v, lift, lin_zero]
    have hg₁ : g ⟨(root,1),h1⟩ = ⟨v p.val.2, hv₁ p⟩ := by
      apply Subtype.ext; apply Subtype.ext; simp [g, map, v, lift, lin_one _ _ p.property]
    have hx : ⟨(root,0),h0⟩ ∈ g ⁻¹' U := by rwa [mem_preimage, hg₀]
    have hy := he _ (hU.preimage hg) hx
    rwa [mem_preimage, hg₁] at hy

end G
end OMA

open OMA.Edge OMA.G

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446994.main) := by
  intro h
  let X := joinSet edgeSet
  have hsub : X ⊆ joinSet fence := iUnion_mono fun _ => image_mono fun _ hp => hp.1
  have hdim : IsTopologicalBasis {U : Set X | IsOpen U ∧ hasClopenBasis (↥(frontier U))} := by
    apply graph_basis digitBasis X {v | ∃ (p : Ed) (t : ℝ), lin p.val.1 p.val.2 t = v}
    · rintro x hx
      obtain ⟨p, u, hu, rfl⟩ := mem_iUnion.mp hx
      exact ⟨p,u.2,rfl⟩
    · intro v ε hε
      obtain ⟨r, hr, hn⟩ := open_interval_avoid (countable_range fun k : V => dist (v k) (0 : ℝ)) hε
      exact ⟨r, hr, sphere_finite hr.1 fun k e => hn ⟨k,e⟩⟩
  have hkern : hasClopenBasis (↥(dimensionalKernel X)) := by
    have hk (x : X) (hx : x ∈ dimensionalKernel X) : stopped x.val.1 := by
      by_contra hn
      exact clopen_at_finite_fiber digitBasis (joinSet_compact fence_compact) hsub x
        (fiber_join_finite (fiber_single hn).finite) hx
    have H : (joinSet {p : Digits × ℝ | p ∈ edgeSet ∧ stopped p.1}).Countable :=
      countable_iUnion fun _ => exceptional_countable.image _
    have hmaps : MapsTo (Subtype.val : X → Digits × Coords) (dimensionalKernel X)
        (joinSet {p : Digits × ℝ | p ∈ edgeSet ∧ stopped p.1}) := by
      intro x hx
      have hs := hk x hx
      obtain ⟨p, u, hu, he⟩ := mem_iUnion.mp x.property
      refine mem_iUnion.mpr ⟨p,u,⟨hu,?_⟩,he⟩
      exact (congrArg Prod.fst he).symm ▸ hs
    have hc : Countable (↥(dimensionalKernel X)) := hmaps.countable_of_injOn Subtype.val_injective.injOn H
    exact countable_clopen_basis _
  obtain ⟨v, hv, hvC, hvD, hvV, hl, hr, hsep⟩ := graph_wrap edgeSet root
    (fun u hu => (mem_iInter.mp hu.1) 0) (root_mem 0 (Or.inl rfl)) (root_mem 1 (Or.inr rfl)) edge_insep
  have hn : ¬ hasClopenBasis X := by
    intro hb
    let p : Ed := ⟨(0,1), by decide⟩
    have hmem : v p.val.1 ∈ ({v p.val.2} : Set X)ᶜ := fun eq => p.property (hv eq)
    obtain ⟨U,hU,ha,hsubU⟩ := hb.exists_subset_of_mem_open hmem isClosed_singleton.isOpen_compl
    have hnb := hsep p (Subtype.val ⁻¹' U) ((show IsClopen U from hU).preimage continuous_subtype_val) ha
    exact hsubU hnb rfl
  obtain ⟨f,hf⟩ := embed_small (X := ↥X) h hdim hn hkern
  let g := Complex.equivRealProdCLM.symm.toHomeomorph ∘ f
  have hg : IsEmbedding g := Complex.equivRealProdCLM.symm.toHomeomorph.isEmbedding.comp hf
  obtain ⟨P,hP,havoid⟩ := paths_from_closed_edges v (band edgeSet) hvC hvD hvV hl hr hsep g hg
  exact k5_analytic (g ∘ v) (hg.injective.comp hv) P hP havoid
