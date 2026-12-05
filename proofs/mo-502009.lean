import OMAStatements.S_mo_502009

open Set Filter Function Topology TopologicalSpace

namespace OMAFG

structure Index where
  val : Set ℕ

instance : TopologicalSpace Index := ⊥
instance : DiscreteTopology Index := ⟨rfl⟩
instance : Nonempty Index := ⟨⟨∅⟩⟩
instance : Uncountable Index := by
  classical
  apply not_countable_iff.mp
  intro h
  obtain ⟨f, hf⟩ := exists_injective_nat Index
  let g : ℕ → Index := invFun f
  have hg : Surjective g := (leftInverse_invFun hf).surjective
  let diag : Index := ⟨{n | n ∉ (g n).val}⟩
  obtain ⟨n, hn⟩ := hg diag
  have he : n ∈ (g n).val ↔ n ∉ (g n).val := by
    conv_lhs => rw [hn]
    rfl
  tauto

lemma free_index {I : Type} [Uncountable I] (d : ℕ → Set I) (hd : ∀ n, (d n).Countable) :
    ∃ k : I, ∀ n, k ∉ d n := by
  have hc : (⋃ n, d n).Countable := countable_iUnion hd
  by_contra! h
  rw [show (⋃ n, d n) = univ from eq_univ_of_forall fun k => mem_iUnion.mpr (h k)] at hc
  exact not_countable (countable_univ_iff.mp hc)

lemma cylinder {I A : Type} [TopologicalSpace A] {W : Set ((I → A) × ℝ)}
    {x : I → A} {t : ℝ} (h : W ∈ 𝓝 (x,t)) :
    ∃ d : Finset I, ∀ z : I → A, (∀ i ∈ d, z i = x i) → (z,t) ∈ W := by
  rw [nhds_prod_eq] at h
  obtain ⟨B, hB, D, hD, hBD⟩ := Filter.mem_prod_iff.mp h
  rw [nhds_pi] at hB
  obtain ⟨s, hs, U, hU, hsub⟩ := Filter.mem_pi.mp hB
  refine ⟨hs.toFinset, fun z hz => hBD ⟨hsub ?_, mem_of_mem_nhds hD⟩⟩
  intro i hi
  change z i ∈ U i
  rw [hz i (hs.mem_toFinset.mpr hi)]
  exact mem_of_mem_nhds (hU i)

lemma fresh_closure {I A : Type} [TopologicalSpace A] [DecidableEq I] [Uncountable I]
    {a : A} (ha : IsOpen ({a} : Set A)) {V : Set ((I → A) × ℝ)} (hV : IsOpen V)
    {t : ℝ} (ht : ((fun _ => a), t) ∈ closure V) (extra : ℕ → Finset I) :
    ∃ k : I, (∀ n, k ∉ extra n) ∧ ∀ y : A,
      (Function.update (fun _ => a) k y, t) ∈ closure V := by
  have hw (n : ℕ) (s : Finset I) : ∃ (d : Finset I) (r : ℝ) (f : I → A),
      dist r t < (1 : ℝ)/(n+1) ∧ (∀ i ∈ s, f i = a) ∧ (∀ i ∉ d, f i = a) ∧
      ∀ z : I → A, (∀ i ∈ d, z i = f i) → (z,r) ∈ V := by
    let U := (↑s : Set I).pi (fun _ => ({a} : Set A)) ×ˢ Metric.ball t (1/(n+1))
    have hU : IsOpen U := (isOpen_set_pi s.finite_toSet (fun _ _ => ha)).prod Metric.isOpen_ball
    have hm : ((fun _ : I => a),t) ∈ U :=
      ⟨fun _ _ => rfl, Metric.mem_ball_self (by positivity)⟩
    obtain ⟨⟨x,r⟩, hxU, hxV⟩ := mem_closure_iff.mp ht U hU hm
    obtain ⟨d, hd⟩ := cylinder (hV.mem_nhds hxV)
    let f : I → A := fun i => if i ∈ d then x i else a
    refine ⟨d,r,f,hxU.2,?_,?_,?_⟩
    · intro i hi
      have hxi : x i = a := hxU.1 i hi
      simp [f, hxi]
    · intro i hi
      simp [f,hi]
    · intro z hz
      exact hd z (fun i hi => by simpa [f,hi] using hz i hi)
  choose d r f hdist hstay hsupp hbox using hw
  let acc : ℕ → Finset I := Nat.rec ∅ (fun n s => s ∪ d n s)
  have hstep (n) : acc (n+1) = acc n ∪ d n (acc n) := rfl
  have hmono : Monotone acc := monotone_nat_of_le_succ fun n => hstep n ▸ Finset.subset_union_left
  obtain ⟨k, hk⟩ := free_index (fun n => (↑(d n (acc n) ∪ extra n) : Set I))
    (fun n => Finset.countable_toSet _)
  have hk' (n) : k ∉ d n (acc n) ∪ extra n := hk n
  refine ⟨k, fun n hn => hk' n (Finset.mem_union_right _ hn), ?_⟩
  intro y
  have hreal : Tendsto (fun n => r n (acc n)) atTop (𝓝 t) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => (1 : ℝ)/(↑n+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine ⟨N, fun n hn => (hdist n (acc n)).trans ?_⟩
    have hp : 0 ≤ (n : ℝ) + 1 := by positivity
    simpa [Real.dist_eq, abs_of_nonneg hp] using hN n hn
  have hfun : Tendsto (fun n => Function.update (f n (acc n)) k y) atTop
      (𝓝 (Function.update (fun _ => a) k y)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases hi : i = k
    · subst i
      simp only [update_self]
      exact tendsto_const_nhds
    · simp only [update_of_ne hi]
      apply tendsto_const_nhds.congr'
      by_cases hm : ∃ m, i ∈ d m (acc m)
      · obtain ⟨m,hm⟩ := hm
        filter_upwards [eventually_ge_atTop (m+1)] with n hn
        exact (hstay n (acc n) i (hmono hn (by rw [hstep]; exact Finset.mem_union_right _ hm))).symm
      · exact Eventually.of_forall fun n => (hsupp n (acc n) i (fun hi => hm ⟨n, hi⟩)).symm
  refine mem_closure_of_tendsto (hfun.prodMk_nhds hreal) (Eventually.of_forall fun n => hbox n (acc n) _ ?_)
  intro i hi
  apply update_of_ne
  rintro rfl
  exact hk' n (Finset.mem_union_left _ hi)

abbrev K := OnePoint Index × OnePoint ℕ
abbrev Y := {p : K // p ≠ (OnePoint.infty, OnePoint.infty)}
abbrev X := (Index → Y) × ℝ

def dummy : Y := ⟨((⟨∅⟩ : Index), (0 : ℕ)), by simp⟩

lemma iso_dummy : IsOpen ({dummy} : Set Y) := by
  have h {A : Type} [TopologicalSpace A] [DiscreteTopology A] (a : A) :
      IsOpen ({(a : OnePoint A)} : Set (OnePoint A)) := by
    simpa only [image_singleton] using OnePoint.isOpenMap_coe ({a} : Set A) (isOpen_discrete _)
  have hh := (h (⟨∅⟩ : Index)).prod (h (0 : ℕ))
  have hpre := hh.preimage (continuous_subtype_val : Continuous ((↑) : Y → K))
  convert hpre using 1
  ext x
  simp [dummy, Subtype.ext_iff, Prod.ext_iff]

lemma nat_infty : Tendsto (fun n : ℕ => (n : OnePoint ℕ)) atTop (𝓝 OnePoint.infty) := by
  refine OnePoint.tendsto_coe_infty.mono_left ?_
  rw [← Nat.cofinite_eq_atTop]
  intro s hs
  obtain ⟨a, ha, hb⟩ := (Filter.hasBasis_coclosedCompact.mem_iff).mp hs
  have ha' : aᶜ ∈ (Filter.cofinite : Filter ℕ) := by
    simpa [Filter.mem_cofinite] using ha.2.finite_of_discrete
  exact mem_of_superset ha' hb

lemma finite_exceptions {W : Set (OnePoint Index)} (hW : W ∈ 𝓝 OnePoint.infty) :
    ∃ s : Set Index, s.Finite ∧ ∀ j ∉ s, (j : OnePoint Index) ∈ W := by
  obtain ⟨s, hs, hsub⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hW
  exact ⟨s, hs.2.finite_of_discrete, fun j hj => hsub (Or.inl (mem_image_of_mem _ hj))⟩

def rod [DecidableEq Index] (k : Index) (a : Y) (t : ℝ) : X :=
  (Function.update (fun _ => dummy) k a, t)

def pn (a : OnePoint Index) (n : ℕ) : Y := ⟨(a, n), by simp⟩
def pi (j : Index) : Y := ⟨(j, OnePoint.infty), by simp⟩

lemma bad_slice [DecidableEq Index] (k : Index) {u : ℕ → ℝ} {t : ℝ}
    (hu : Tendsto u atTop (𝓝 t)) (C : Set X)
    (hall : ∀ a, rod k a t ∈ C) (hout : ∀ n, rod k (pn OnePoint.infty n) (u n) ∉ C) :
    ∃ U : Set X, IsOpen U ∧ C ⊆ U ∧ ∀ R : Set X, IsOpen R → C ⊆ R → ¬ closure R ⊆ U := by
  let q : ℕ → K × ℝ := fun n => ((OnePoint.infty, (n : OnePoint ℕ)), u n)
  let p : K × ℝ := ((OnePoint.infty, OnePoint.infty), t)
  have hq : Tendsto q atTop (𝓝 p) := (tendsto_const_nhds.prodMk_nhds nat_infty).prodMk_nhds hu
  let F : Set X := {x | (∀ i ≠ k, x.1 i = dummy) ∧ (((x.1 k).val, x.2) ∈ insert p (range q))}
  have hF : IsClosed F := by
    have hcoord : IsClosed {x : X | ∀ i ≠ k, x.1 i = dummy} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_singleton.preimage ((continuous_apply i).comp continuous_fst)
    exact hcoord.inter (hq.isCompact_insert_range.isClosed.preimage
      ((continuous_subtype_val.comp ((continuous_apply k).comp continuous_fst)).prodMk continuous_snd))
  have hfmem : ∀ n, rod k (pn OnePoint.infty n) (u n) ∈ F := by
    intro n
    refine ⟨fun i hi => by simp [rod, update_of_ne hi], ?_⟩
    exact Or.inr ⟨n, by simp [rod, pn, q]⟩
  have hFC : C ⊆ Fᶜ := by
    intro x hx hxF
    obtain ⟨he, hp | ⟨n, hn⟩⟩ := hxF
    · exact (x.1 k).property (congrArg Prod.fst hp)
    · have hs : x = rod k (pn OnePoint.infty n) (u n) := by
        apply Prod.ext
        · funext i
          by_cases hi : i = k
          · subst i
            simp only [rod, update_self]
            exact Subtype.ext (congrArg Prod.fst hn).symm
          · simpa [rod, update_of_ne hi] using he i hi
        · exact (congrArg Prod.snd hn).symm
      exact hout n (hs ▸ hx)
  refine ⟨Fᶜ, hF.isOpen_compl, hFC, ?_⟩
  intro R hR hCR hRF
  let W := (closure R)ᶜ
  have hW : IsOpen W := isClosed_closure.isOpen_compl
  have hw : F ⊆ W := by
    intro x hx hy
    exact hRF hy hx
  have rod_cont (n : ℕ) : Continuous (fun a : OnePoint Index => rod k (pn a n) (u n)) := by
    apply Continuous.prodMk _ continuous_const
    apply continuous_pi
    intro i
    by_cases hi : i = k
    · subst i
      simpa [rod, pn] using (continuous_id.prodMk (continuous_const (y := (n : OnePoint ℕ)))).subtype_mk (fun _ => by simp)
    · simpa [rod, update_of_ne hi] using (continuous_const (y := dummy) : Continuous (fun _ : OnePoint Index => dummy))
  have havoid (n : ℕ) : ∃ s : Set Index, s.Finite ∧ ∀ j ∉ s, rod k (pn j n) (u n) ∈ W :=
    finite_exceptions ((hW.preimage (rod_cont n)).mem_nhds (hw (hfmem n)))
  choose s hs hex using havoid
  obtain ⟨j, hj⟩ := free_index s (fun n => (hs n).countable)
  have ht : Tendsto (fun n => pn j n) atTop (𝓝 (pi j)) :=
    (IsInducing.subtypeVal.tendsto_nhds_iff).2 (tendsto_const_nhds.prodMk_nhds nat_infty)
  have ht' : Tendsto (fun n => rod k (pn j n) (u n)) atTop (𝓝 (rod k (pi j) t)) := by
    apply Tendsto.prodMk_nhds _ hu
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases hi : i = k
    · subst i
      simpa [rod] using ht
    · simp [update_of_ne hi]
  have he : ∀ᶠ n in atTop, rod k (pn j n) (u n) ∈ R := ht' (hR.mem_nhds (hCR (hall (pi j))))
  obtain ⟨n, hn⟩ := he.exists
  exact hex n j (hj n) (subset_closure hn)

lemma bad_basic {V : Set X} (hV : IsOpen V) (h0 : ((fun _ => dummy), (0 : ℝ)) ∈ V)
    (h1 : ((fun _ => dummy), (1 : ℝ)) ∉ closure V) :
    ∃ U : Set X, IsOpen U ∧ closure V ⊆ U ∧
      ∀ R : Set X, IsOpen R → closure V ⊆ R → ¬ closure R ⊆ U := by
  classical
  let C : Set ℝ := (fun t => ((fun _ => dummy),t)) ⁻¹' closure V
  have hC : IsClosed C := isClosed_closure.preimage (continuous_const.prodMk continuous_id)
  have hex : (frontier C).Nonempty := nonempty_frontier_iff.mpr
    ⟨⟨0, subset_closure h0⟩, fun hh => h1 (show (1:ℝ) ∈ C from hh ▸ mem_univ _)⟩
  obtain ⟨t, ht⟩ := hex
  have ht' : t ∈ C := hC.closure_eq ▸ ht.1
  have htc : t ∈ closure Cᶜ := by
    rw [closure_compl]
    exact ht.2
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp htc
  have hcyl (n : ℕ) : ∃ d : Finset Index, ∀ z : Index → Y, (∀ i ∈ d, z i = dummy) →
      (z,u n) ∉ closure V := cylinder (isClosed_closure.isOpen_compl.mem_nhds (hu n))
  choose d hd using hcyl
  obtain ⟨k,hk,hin⟩ := fresh_closure iso_dummy hV ht' d
  apply bad_slice k hlim (closure V) hin
  intro n
  apply hd n
  intro i hi
  simp [update_of_ne (show i ≠ k from fun he => hk n (he ▸ hi))]

lemma finish (B : Set (Set X)) (hB : OMA.S_mo_502009.IsFanGottesmanBase B) : False := by
  let W : Set X := Prod.snd ⁻¹' Iio (1/2 : ℝ)
  have hW : IsOpen W := isOpen_Iio.preimage continuous_snd
  have hzero : ((fun _ => dummy), (0 : ℝ)) ∈ W := by change 0 < (1/2 : ℝ); norm_num
  have hone : ((fun _ => dummy), (1 : ℝ)) ∉ closure W := by
    have hh : closure W ⊆ Prod.snd ⁻¹' Iic (1/2 : ℝ) :=
      closure_minimal (preimage_mono Iio_subset_Iic_self) (isClosed_Iic.preimage continuous_snd)
    exact fun h => (by norm_num : ¬ (1 : ℝ) ≤ 1/2) (hh h)
  obtain ⟨V, hV, hmem, hsub⟩ := hB.1.exists_subset_of_mem_open hzero hW
  obtain ⟨U, hU, hVU, hbad⟩ := bad_basic (hB.1.isOpen hV) hmem
    (fun h => hone (closure_mono hsub h))
  obtain ⟨R, hR, hr1, hr2⟩ := hB.2.2.2.2.2 V hV U hU hVU
  exact hbad R (hB.1.isOpen hR) hr1 hr2

end OMAFG

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_502009.main) := by
  intro h
  obtain ⟨B, hB⟩ := h OMAFG.X
  exact OMAFG.finish B hB
