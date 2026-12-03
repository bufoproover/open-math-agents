import OMAStatements.S_mo_348728

open Set Cardinal TopologicalSpace

namespace Counter348728

universe u
abbrev Plane := ℝ × ℝ
abbrev Ambient := ℝ × Plane
abbrev Idx := (𝔠 : Cardinal.{0}).ord.ToType

def Wide (K : Set Plane) : Prop := ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ Prod.fst '' K

lemma small_complement {S : Set ℝ} (hS : Cardinal.mk S < 𝔠) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, x ∉ S := by
  by_contra! h
  have hle := Cardinal.mk_le_mk_of_subset (show Ioo a b ⊆ S from h)
  rw [Cardinal.mk_Ioo_real hab] at hle
  exact (not_le_of_gt hS) hle

lemma closed_card : Cardinal.mk {K : Set Plane // IsClosed K} ≤ 𝔠 := by
  obtain ⟨B, hB, _, hbase⟩ := exists_countable_basis Plane
  let f : {K : Set Plane // IsClosed K} → Set B := fun K => {V | (V : Set Plane) ⊆ (K : Set Plane)ᶜ}
  have sub {K L : {K : Set Plane // IsClosed K}} (he : f K = f L) :
      (K : Set Plane)ᶜ ⊆ (L : Set Plane)ᶜ := by
    intro x hx
    obtain ⟨V, hV, hxV, hVK⟩ := hbase.exists_subset_of_mem_open hx K.2.isOpen_compl
    have hv : (⟨V, hV⟩ : B) ∈ f L := he ▸ hVK
    exact hv hxV
  have hinj : Function.Injective f := by
    intro K L he
    apply Subtype.ext
    exact compl_injective (Subset.antisymm (sub he) (sub he.symm))
  calc
    _ ≤ Cardinal.mk (Set B) := Cardinal.mk_le_of_injective hinj
    _ = 2 ^ Cardinal.mk B := Cardinal.mk_set
    _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left (by simp) hB.le_aleph0
    _ = 𝔠 := Cardinal.two_power_aleph0

lemma graph_step (K : Set Plane) (hK : Wide K) (i : Idx) (p : Iio i → Plane) :
    ∃ z ∈ K, Irrational z.1 ∧ ∀ j, z.1 ≠ (p j).1 := by
  let R : Set ℝ := range ((↑) : ℚ → ℝ)
  let T : Set ℝ := range (fun j => (p j).1)
  have hR : Cardinal.mk R < 𝔠 := (countable_range _).le_aleph0.trans_lt aleph0_lt_continuum
  have hT : Cardinal.mk T < 𝔠 := Cardinal.mk_range_le.trans_lt (Cardinal.mk_Iio_toType_ord_lt i)
  have hu : Cardinal.mk ↥(R ∪ T) < 𝔠 := (Cardinal.mk_union_le R T).trans_lt
    (Cardinal.add_lt_of_lt aleph0_lt_continuum.le hR hT)
  obtain ⟨a,b,hab,hsub⟩ := hK
  obtain ⟨x,hx,hn⟩ := small_complement hu hab
  obtain ⟨z,hz,hzz⟩ := hsub hx
  refine ⟨z,hz,?_,?_⟩
  · change Prod.fst z = x at hzz
    rw [hzz]
    exact fun hh => hn (Or.inl hh)
  · intro j he
    exact hn (Or.inr (show x ∈ T from ⟨j, he.symm.trans hzz⟩))

lemma graph_exists : ∃ G : Set Plane, (∀ p ∈ G, Irrational p.1) ∧
    (∀ p ∈ G, ∀ q ∈ G, p.1 = q.1 → p = q) ∧
    (∀ K : Set Plane, IsClosed K → Wide K → (G ∩ K).Nonempty) := by
  classical
  let D := {K : Set Plane // IsClosed K ∧ Wide K}
  letI : Nonempty D := ⟨⟨univ, isClosed_univ, ⟨0, 1, zero_lt_one, by
    intro x hx
    exact ⟨(x, 0), mem_univ _, rfl⟩⟩⟩⟩
  have hc : Cardinal.mk D ≤ Cardinal.mk Idx := by
    rw [Cardinal.mk_ord_toType]
    let f : D → {K : Set Plane // IsClosed K} := fun K => ⟨K.1,K.2.1⟩
    have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun K : {K : Set Plane // IsClosed K} => K.val) h)
    exact (Cardinal.mk_le_of_injective hf).trans closed_card
  obtain ⟨e⟩ := (Cardinal.le_def D Idx).mp hc
  let k : Idx → D := Function.invFun e
  have hk : Function.Surjective k := (Function.leftInverse_invFun e.injective).surjective
  have hchoose (i : Idx) (p : ∀ j : Idx, j < i → Plane) :
      ∃ z ∈ (k i).1, Irrational z.1 ∧ ∀ j (h : j < i), z.1 ≠ (p j h).1 := by
    obtain ⟨z,hz,hi,hn⟩ := graph_step (k i).1 (k i).2.2 i (fun j => p j.1 j.2)
    exact ⟨z,hz,hi,fun j h => hn ⟨j,h⟩⟩
  choose step hstep using hchoose
  let p : Idx → Plane := wellFounded_lt.fix step
  have hp (i : Idx) : p i ∈ (k i).1 ∧ Irrational (p i).1 ∧
      ∀ j, j < i → (p i).1 ≠ (p j).1 := by
    have hh := hstep i (fun j _ => p j)
    rwa [show p i = step i (fun j _ => p j) from WellFounded.fix_eq _ _ _]
  refine ⟨range p, ?_, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (hp i).2.1
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ he
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact False.elim ((hp j).2.2 i hij he.symm)
    · rfl
    · exact False.elim ((hp i).2.2 j hji he)
  · intro K hK hw
    obtain ⟨i,hi⟩ := hk ⟨K,hK,hw⟩
    have hh := (hp i).1
    rw [hi] at hh
    exact ⟨p i, mem_range_self _, hh⟩

lemma graph_dense {G : Set Plane}
    (hit : ∀ K : Set Plane, IsClosed K → Wide K → (G ∩ K).Nonempty) : Dense G := by
  intro z
  rw [Metric.mem_closure_iff]
  intro r hr
  let K := Icc (z.1-r/2) (z.1+r/2) ×ˢ ({z.2} : Set ℝ)
  have hw : Wide K := by
    refine ⟨_, _, show z.1-r/2 < z.1+r/2 by linarith, ?_⟩
    intro x hx
    exact ⟨(x,z.2), ⟨⟨hx.1.le,hx.2.le⟩,rfl⟩, rfl⟩
  obtain ⟨p,hp,hK⟩ := hit K (isClosed_Icc.prod isClosed_singleton) hw
  refine ⟨p,hp,?_⟩
  change p.1 ∈ Icc _ _ ∧ p.2 = z.2 at hK
  rw [Prod.dist_eq, hK.2, dist_self, max_lt_iff, Real.dist_eq]
  refine ⟨abs_lt.mpr ⟨?_,?_⟩, hr⟩ <;> linarith [hK.1.1,hK.1.2]

lemma column {G O V : Set Plane}
    (hit : ∀ K : Set Plane, IsClosed K → Wide K → (G ∩ K).Nonempty)
    (ho : IsOpen O) (hv : IsOpen V) (hc : G ⊆ O ∪ V)
    (hsep : ∀ p ∈ G, p ∈ O → p ∉ V)
    {a b : ℝ} (hab : a < b)
    (h0 : ∀ c ∈ Ioo a b, (c, (0 : ℝ)) ∈ O)
    (h1 : ∀ c ∈ Ioo a b, (c, (1 : ℝ)) ∈ V) : False := by
  have hd : Disjoint O V := by
    rw [Set.disjoint_left]
    intro p hp hq
    obtain ⟨z, hz, hg⟩ := (graph_dense hit).inter_open_nonempty (O ∩ V) (ho.inter hv) ⟨p,hp,hq⟩
    exact hsep z hg hz.1 hz.2
  have hw : Wide (O ∪ V)ᶜ := by
    refine ⟨a,b,hab,?_⟩
    intro c hcb
    by_contra hn
    let f : ℝ → Plane := fun t => (c,t)
    have hf : Continuous f := continuous_const.prodMk continuous_id
    have hc' : (univ : Set ℝ) ⊆ (f ⁻¹' O) ∪ (f ⁻¹' V) := by
      intro t _
      by_contra ht
      exact hn ⟨f t, ht, rfl⟩
    have hdis : Disjoint (f ⁻¹' O) (f ⁻¹' V) := hd.preimage f
    have hs := IsPreconnected.subset_left_of_subset_union (ho.preimage hf) (hv.preimage hf)
      hdis hc' ⟨0, mem_univ 0, h0 c hcb⟩ isPreconnected_univ
    exact (Set.disjoint_left.mp hdis) (hs (mem_univ (1 : ℝ))) (h1 c hcb)
  obtain ⟨p,hp,hq⟩ := hit _ (ho.union hv).isClosed_compl hw
  exact hq (hc hp)

lemma cset {X : Type*} [TopologicalSpace X] {S : Set X}
    (h : ∀ y ∉ S, ∃ U : Set X, IsClopen U ∧ S ⊆ U ∧ y ∉ U) : OMA.S_mo_348728.IsCSet S := by
  refine ⟨{U | IsClopen U ∧ S ⊆ U}, fun U hU => hU.1, ?_⟩
  ext y
  rw [mem_sInter]
  constructor
  · intro hy U hU
    exact hU.2 hy
  · intro hy
    by_contra hn
    obtain ⟨U, hc, hs, hyu⟩ := h y hn
    exact hyu (hy U ⟨hc,hs⟩)

lemma cut {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {r : ℝ} (hr : ∀ x, f x ≠ r) : IsClopen (f ⁻¹' Iio r) := by
  refine ⟨?_, isOpen_Iio.preimage hf⟩
  have he : f ⁻¹' Iio r = f ⁻¹' Iic r := by
    ext x
    change f x < r ↔ f x ≤ r
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hr x)⟩
  rw [he]
  exact isClosed_Iic.preimage hf

lemma fiber_sep {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    (hd : ∀ a b : ℝ, a < b → ∃ r, a < r ∧ r < b ∧ ∀ x, f x ≠ r)
    {c : ℝ} {y : X} (hy : f y ≠ c) :
    ∃ U : Set X, IsClopen U ∧ f ⁻¹' {c} ⊆ U ∧ y ∉ U := by
  rcases lt_or_gt_of_ne hy with h | h
  · obtain ⟨r, hyr, hrc, hr⟩ := hd _ _ h
    refine ⟨(f ⁻¹' Iio r)ᶜ, (cut hf hr).compl, ?_, ?_⟩
    · intro x hx
      change f x = c at hx
      change ¬ f x < r
      rw [hx]
      exact not_lt_of_ge hrc.le
    · exact fun h => h hyr
  · obtain ⟨r, hcr, hry, hr⟩ := hd _ _ h
    refine ⟨f ⁻¹' Iio r, cut hf hr, ?_, not_lt_of_ge hry.le⟩
    intro x hx
    change f x < r
    rw [show f x = c from hx]
    exact hcr

abbrev PosRat := {q : ℚ // 0 < q}
def root (ρ : ℝ) : Plane := (ρ, 0)
def topPoint (ρ : ℝ) (q : PosRat) : Plane := (ρ + (q.val : ℝ), 1)
def base (ρ : ℝ) : Set Plane := {root ρ} ∪ range (topPoint ρ)
def rats : Set ℝ := range ((↑) : ℚ → ℝ)
def room (ρ : ℝ) (G : Set Plane) : Set Ambient :=
  {p | (p.1 = 0 ∧ p.2 ∈ base ρ) ∨ (p.1 ∈ rats ∧ p.1 ≠ 0 ∧ p.2 ∈ G)}

structure RoomPoint (ρ : ℝ) (G : Set Plane) : Type u where
  val : Ambient
  valid : val ∈ room ρ G

lemma base_irr {ρ : ℝ} (hρ : Irrational ρ) {p : Plane} (hp : p ∈ base ρ) : Irrational p.1 := by
  rcases hp with hp | ⟨q, rfl⟩
  · change p = root ρ at hp
    subst p
    exact hρ
  · exact hρ.add_ratCast q.val

lemma base_unique {ρ : ℝ} {p q : Plane} (hp : p ∈ base ρ) (hq : q ∈ base ρ) (he : p.1 = q.1) : p = q := by
  change p = root ρ ∨ p ∈ range (topPoint ρ) at hp
  change q = root ρ ∨ q ∈ range (topPoint ρ) at hq
  rcases hp with rfl | ⟨a,rfl⟩ <;> rcases hq with rfl | ⟨b,rfl⟩
  · rfl
  · have hb : 0 < (b.val : ℝ) := by exact_mod_cast b.property
    change ρ = ρ + (b.val : ℝ) at he
    linarith
  · have ha : 0 < (a.val : ℝ) := by exact_mod_cast a.property
    change ρ + (a.val : ℝ) = ρ at he
    linarith
  · exact Prod.ext he rfl

set_option maxHeartbeats 800000 in
lemma counter (h : ∀ (X : Type u) [MetricSpace X] [SeparableSpace X],
      (∀ y : X, OMA.S_mo_348728.IsCSet ({y} : Set X)) → ∀ (A : Set X) (x : X),
      IsClosed A → A.Countable → x ∉ A → OMA.S_mo_348728.IsCSet (A ∪ {x}) →
      ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ x ∉ U)
    {G : Set Plane} (hi : ∀ p ∈ G, Irrational p.1)
    (hj : ∀ p ∈ G, ∀ q ∈ G, p.1 = q.1 → p = q)
    (hit : ∀ K : Set Plane, IsClosed K → Wide K → (G ∩ K).Nonempty) : False := by
  classical
  let ρ := Real.sqrt 2
  let X := RoomPoint.{u} ρ G
  let val : X → Ambient := RoomPoint.val
  have vinj : Function.Injective val := fun ⟨p,hp⟩ ⟨q,hq⟩ e => by
    change p = q at e
    subst q
    rfl
  letI : MetricSpace X := MetricSpace.induced val vinj inferInstance
  have viso : Isometry val := Isometry.of_dist_eq (fun _ _ => rfl)
  letI : SecondCountableTopology X := viso.isEmbedding.secondCountableTopology
  let t : X → ℝ := fun z => (val z).1
  let s : X → ℝ := fun z => (val z).2.1
  let v : X → ℝ := fun z => (val z).2.2
  have ht : Continuous t := continuous_fst.comp viso.continuous
  have hs : Continuous s := (continuous_fst.comp continuous_snd).comp viso.continuous
  have hv : Continuous v := (continuous_snd.comp continuous_snd).comp viso.continuous
  have hz (z : X) : (t z = 0 ∧ (val z).2 ∈ base ρ) ∨
      (t z ∈ rats ∧ t z ≠ 0 ∧ (val z).2 ∈ G) := z.valid
  have htrat (z : X) : t z ∈ rats := by
    rcases hz z with ⟨hz0, _⟩ | ⟨hr, _, _⟩
    · rw [hz0]
      exact ⟨0, Rat.cast_zero⟩
    · exact hr
  have hsirr (z : X) : Irrational (s z) := by
    rcases hz z with ⟨_, hb⟩ | ⟨_, _, hg⟩
    · exact base_irr irrational_sqrt_two hb
    · exact hi _ hg
  have htgap (a b : ℝ) (hab : a < b) : ∃ r, a < r ∧ r < b ∧ ∀ z, t z ≠ r := by
    obtain ⟨r, hir, har, hrb⟩ := exists_irrational_btwn hab
    exact ⟨r,har,hrb, fun z hzr => hir (hzr ▸ htrat z)⟩
  have hsgap (a b : ℝ) (hab : a < b) : ∃ r, a < r ∧ r < b ∧ ∀ z, s z ≠ r := by
    obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
    exact ⟨r,har,hrb, fun z hzr => hsirr z ⟨r,hzr.symm⟩⟩
  have hpair {z y : X} (e : t z = t y) (f : s z = s y) : z = y := by
    apply vinj
    refine Prod.ext e ?_
    rcases hz z with ⟨h0,hb⟩ | ⟨_,hn,hg⟩ <;> rcases hz y with ⟨h0',hb'⟩ | ⟨_,hn',hg'⟩
    · exact base_unique hb hb' f
    · exact False.elim (hn' (e.symm.trans h0))
    · exact False.elim (hn (e.trans h0'))
    · exact hj _ hg _ hg' f
  have hsingle (x : X) : OMA.S_mo_348728.IsCSet ({x} : Set X) := by
    apply cset
    intro y hy
    by_cases e : t y = t x
    · have ne : s y ≠ s x := fun f => hy (hpair e f)
      obtain ⟨U,hU,hsub,hyn⟩ := fiber_sep hs hsgap ne
      exact ⟨U,hU,singleton_subset_iff.mpr (hsub rfl),hyn⟩
    · obtain ⟨U,hU,hsub,hyn⟩ := fiber_sep ht htgap e
      exact ⟨U,hU,singleton_subset_iff.mpr (hsub rfl),hyn⟩
  let x : X := ⟨(0,root ρ), Or.inl ⟨rfl, Or.inl rfl⟩⟩
  let a : PosRat → X := fun q => ⟨(0,topPoint ρ q), Or.inl ⟨rfl, Or.inr (mem_range_self q)⟩⟩
  let A : Set X := range a
  have hseam : t ⁻¹' ({0} : Set ℝ) = A ∪ {x} := by
    ext z
    constructor
    · intro hz0
      rcases hz z with ⟨_, hbase⟩ | ⟨_, hn, _⟩
      · change (val z).2 = root ρ ∨ (val z).2 ∈ range (topPoint ρ) at hbase
        rcases hbase with hr | ⟨q,hq⟩
        · exact Or.inr (vinj (Prod.ext hz0 hr))
        · exact Or.inl ⟨q, vinj (Prod.ext (Eq.symm hz0) hq)⟩
      · exact False.elim (hn hz0)
    · rintro (⟨q,rfl⟩ | hzx)
      · rfl
      · change z = x at hzx
        subst z
        rfl
  have hAc : IsClosed A := by
    have e : A = t ⁻¹' ({0} : Set ℝ) ∩ v ⁻¹' ({1} : Set ℝ) := by
      rw [hseam]
      ext z
      constructor
      · rintro ⟨q,rfl⟩
        exact ⟨Or.inl (mem_range_self q),rfl⟩
      · rintro ⟨hzU,hv1⟩
        rcases hzU with hzA | he
        · exact hzA
        · change z = x at he
          subst z
          change (0 : ℝ) = 1 at hv1
          norm_num at hv1
    rw [e]
    exact (isClosed_singleton.preimage ht).inter (isClosed_singleton.preimage hv)
  have hxA : x ∉ A := by
    rintro ⟨q,e⟩
    have ev := congrArg v e
    change (1 : ℝ) = 0 at ev
    norm_num at ev
  have hC : OMA.S_mo_348728.IsCSet (A ∪ {x}) := by
    rw [← hseam]
    exact cset (fun _ hy => fiber_sep ht htgap hy)
  obtain ⟨U,hU,hAU,hxU⟩ := h X hsingle A x hAc (countable_range a) hxA hC
  have emb := viso.isEmbedding.isInducing
  obtain ⟨O,ho,hO⟩ := emb.isOpen_iff.mp hU.1.isOpen_compl
  obtain ⟨V,hv',hV⟩ := emb.isOpen_iff.mp hU.2
  have hxO : val x ∈ O := by
    change x ∈ val ⁻¹' O
    rw [hO]
    exact hxU
  obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.mp ho (val x) hxO
  obtain ⟨q,hq0,hqε⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by linarith)
  let qp : PosRat := ⟨q, by exact_mod_cast hq0⟩
  have haV : val (a qp) ∈ V := by
    change a qp ∈ val ⁻¹' V
    rw [hV]
    exact hAU (mem_range_self qp)
  obtain ⟨δ,hδ,hδV⟩ := Metric.isOpen_iff.mp hv' (val (a qp)) haV
  obtain ⟨r,hr0,hrm⟩ := exists_rat_btwn (lt_min hε hδ)
  have hrε : (r : ℝ) < ε := hrm.trans_le (min_le_left _ _)
  have hrδ : (r : ℝ) < δ := hrm.trans_le (min_le_right _ _)
  let slice : Plane → Ambient := fun p => ((r : ℝ), p)
  have hsl : Continuous slice := continuous_const.prodMk continuous_id
  have inX (p : Plane) (hp : p ∈ G) : slice p ∈ room ρ G :=
    Or.inr ⟨⟨r,rfl⟩,ne_of_gt hr0,hp⟩
  have hcov : G ⊆ (slice ⁻¹' O) ∪ (slice ⁻¹' V) := by
    intro p hp
    let z : X := ⟨slice p, inX p hp⟩
    by_cases hm : z ∈ U
    · exact Or.inr (show z ∈ val ⁻¹' V by rwa [hV])
    · exact Or.inl (show z ∈ val ⁻¹' O by rwa [hO])
  have hdis : ∀ p ∈ G, p ∈ slice ⁻¹' O → p ∉ slice ⁻¹' V := by
    intro p hp hpo hpv
    let z : X := ⟨slice p, inX p hp⟩
    change z ∈ val ⁻¹' O at hpo
    change z ∈ val ⁻¹' V at hpv
    rw [hO] at hpo
    rw [hV] at hpv
    exact hpo hpv
  let d := min (ε / 2) δ
  have hd : 0 < d := lt_min (by linarith) hδ
  let c0 := ρ + (q : ℝ)
  have hbig : c0 < c0 + d := by linarith
  apply column hit (ho.preimage hsl) (hv'.preimage hsl) hcov hdis hbig
  · intro c hc
    apply hεO
    change dist ((r : ℝ), (c, (0 : ℝ))) (0, (ρ, 0)) < ε
    have hL := hc.1
    have hR := hc.2
    have hd' : d ≤ ε / 2 := min_le_left _ _
    simp only [Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq, sub_zero]
    exact ⟨abs_lt.mpr ⟨by linarith, hrε⟩,
      abs_lt.mpr ⟨by dsimp [c0] at hL; linarith, by dsimp [c0] at hR; linarith⟩, hε⟩
  · intro c hc
    apply hδV
    change dist ((r : ℝ), (c, (1 : ℝ))) (0, (c0, 1)) < δ
    have hL := hc.1
    have hR := hc.2
    have hd' : d ≤ δ := min_le_right _ _
    simp only [Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq, sub_zero]
    exact ⟨abs_lt.mpr ⟨by linarith, hrδ⟩,
      abs_lt.mpr ⟨by linarith, by linarith⟩, hδ⟩

end Counter348728

theorem OMA.solution : type_of% @OMA.S_mo_348728.main := by
  intro h
  obtain ⟨G,hi,hj,hit⟩ := Counter348728.graph_exists
  exact Counter348728.counter h hi hj hit