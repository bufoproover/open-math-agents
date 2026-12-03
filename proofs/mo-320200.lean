import OMAStatements.S_mo_320200

namespace RemoteCounter
open Set Filter Topology TopologicalSpace Function OMA.S_mo_320200
universe u v
abbrev K := ℕ → Bool
abbrev Y := ℕ × K

lemma cant (x : K) {U : Set K} (h : U ∈ 𝓝 x) :
    ∃ I : Finset ℕ, Set.pi (↑I : Set ℕ) (fun i => {x i}) ⊆ U := by
  rw [nhds_pi] at h
  simp only [nhds_discrete, Filter.mem_pi] at h
  obtain ⟨I, hf, t, ht, hsub⟩ := h
  refine ⟨hf.toFinset, fun y hy => hsub ?_⟩
  intro i hi
  have he : y i = x i := hy i (by simpa using hi)
  simpa [he] using ht i

lemma notIsoK (x : K) : ¬ IsOpen ({x} : Set K) := by
  intro h
  obtain ⟨I, hI⟩ := cant x (h.mem_nhds (by simp))
  let j := I.sup id + 1
  have hj : j ∉ I := fun H => Nat.not_succ_le_self _ (Finset.le_sup (f := id) H)
  let y : K := Function.update x j (!(x j))
  have hy : y ∈ Set.pi (↑I : Set ℕ) (fun i => {x i}) := by
    intro i hi
    have : i ≠ j := fun E => hj (E ▸ hi)
    simp [y, Function.update_of_ne this]
  have he : y = x := hI hy
  have h' := congrFun he j
  cases hx : x j <;> simp [y, hx] at h'

lemma cantClopen (x : K) (I : Finset ℕ) : IsClopen (Set.pi (↑I : Set ℕ) (fun i => {x i})) := by
  have E : Set.pi (↑I : Set ℕ) (fun i => {x i}) = ⋂ i ∈ I, (fun y : K => y i) ⁻¹' {x i} := by
    ext y
    simp [Set.mem_pi]
  rw [E]
  exact ⟨isClosed_iInter (fun i => isClosed_iInter (fun _ => isClosed_singleton.preimage (continuous_apply i))),
    isOpen_biInter_finset (fun i _ => (isOpen_discrete _).preimage (continuous_apply i))⟩

lemma basisK : ∃ B : ℕ → Set K, (∀ i, IsClopen (B i) ∧ (B i).Nonempty) ∧
    ∀ (x : K) (U : Set K), U ∈ 𝓝 x → ∃ i, x ∈ B i ∧ B i ⊆ U := by
  let C := {s : Set K | IsClopen s ∧ s.Nonempty}
  have hC : IsTopologicalBasis C := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · exact fun _ h => h.1.2
    · intro x U hx ho
      obtain ⟨I, hI⟩ := cant x (ho.mem_nhds hx)
      have h : x ∈ Set.pi (↑I : Set ℕ) (fun i => {x i}) := by simp [Set.mem_pi]
      exact ⟨_, ⟨cantClopen x I, ⟨x,h⟩⟩, h, hI⟩
  obtain ⟨D, hDC, hcount, hD⟩ := hC.exists_countable
  have hDn : D.Nonempty := by
    obtain ⟨s,hs,-⟩ := hD.mem_nhds_iff.mp (univ_mem : (univ : Set K) ∈ 𝓝 (fun _ => false))
    exact ⟨s,hs⟩
  obtain ⟨B, rfl⟩ := hcount.exists_eq_range hDn
  refine ⟨B, fun i => hDC (mem_range_self i), ?_⟩
  intro x U h
  obtain ⟨_, ⟨i,rfl⟩, hi, hs⟩ := hD.mem_nhds_iff.mp h
  exact ⟨i,hi,hs⟩

lemma linked {ι : Type} (B : ℕ → Set K) (D : ι → Set K)
    (hb : ∀ j, IsClopen (B j) ∧ (B j).Nonempty)
    (hbase : ∀ (x : K) (U : Set K), U ∈ 𝓝 x → ∃ i, x ∈ B i ∧ B i ⊆ U)
    (hd : ∀ a, IsOpen (D a) ∧ Dense (D a)) (n : ℕ) :
    ∃ C : ι → Set K, (∀ a, IsClopen (C a) ∧ C a ⊆ D a) ∧
      ∀ s : Finset ι, s.card ≤ n → (⋂ a ∈ s, C a).Nonempty := by
  classical
  have hex (a : ι) (i : ℕ) : ∃ j, B j ⊆ B i ∧ B j ⊆ D a := by
    obtain ⟨x,hx,hxd⟩ := (hd a).2.inter_open_nonempty _ (hb i).1.2 (hb i).2
    obtain ⟨j,_,hj⟩ := hbase x _ (((hb i).1.2.inter (hd a).1).mem_nhds ⟨hx,hxd⟩)
    exact ⟨j,fun _ h => (hj h).1,fun _ h => (hj h).2⟩
  choose r hri hrd using hex
  let f (a : ι) (m : ℕ) := max m ((Finset.range (m+1)).sup (r a))
  have hle (a : ι) (m : ℕ) : m ≤ f a m := le_max_left ..
  have hrf (a : ι) (m : ℕ) : r a m ≤ f a m :=
    (Finset.le_sup (f := r a) (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans (le_max_right ..)
  have hmono (a : ι) : Monotone (f a) := by
    intro i j hij
    exact max_le_max hij (Finset.sup_mono (Finset.range_mono (by omega)))
  have hiter (a : ι) (i m : ℕ) : i ≤ (f a)^[m] i := by
    induction m with
    | zero => exact le_rfl
    | succ m ih => rw [Function.iterate_succ_apply']; exact ih.trans (hle a _)
  let A (a : ι) (m i : ℕ) := ⋃ j ∈ Finset.range ((f a)^[m] i + 1), if B j ⊆ D a then B j else ∅
  have H (m : ℕ) (s : Finset ι) (i : ℕ) (hs : s.card ≤ m) :
      ∃ j, B j ⊆ B i ∧ ∀ a ∈ s, B j ⊆ A a m i := by
    induction m generalizing s i with
    | zero =>
      have : s = ∅ := Finset.card_eq_zero.mp (by omega)
      subst s
      exact ⟨i, Subset.rfl, by simp⟩
    | succ m ih =>
      by_cases h : s.Nonempty
      · obtain ⟨a, ha, hmin⟩ := s.exists_min_image (fun a => f a i) h
        let j := r a i
        obtain ⟨k,hkj,hk⟩ := ih (s.erase a) j (by rw [Finset.card_erase_of_mem ha]; omega)
        refine ⟨k, hkj.trans (hri a i), fun b hb' => ?_⟩
        by_cases e : b = a
        · subst b
          intro x hx
          have hj : j ≤ (f a)^[m+1] i := by
            rw [Function.iterate_succ_apply]
            exact (hrf a i).trans (hiter a _ m)
          exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by omega), by simpa [j, hrd a i] using hkj hx⟩
        · intro x hx
          obtain ⟨v,hv,hxv⟩ := mem_iUnion₂.mp (hk b (Finset.mem_erase.mpr ⟨e,hb'⟩) hx)
          apply mem_iUnion₂.mpr
          refine ⟨v, Finset.mem_range.mpr ?_, hxv⟩
          rw [Function.iterate_succ_apply]
          exact (Finset.mem_range.mp hv).trans_le (Nat.succ_le_succ ((hmono b).iterate m ((hrf a i).trans (hmin b hb'))))
      · rw [Finset.not_nonempty_iff_eq_empty.mp h]
        exact ⟨i, Subset.rfl, by simp⟩
  refine ⟨fun a => A a n 0, fun a => ⟨?_, ?_⟩, ?_⟩
  · have hterm (j : ℕ) : IsClopen (if B j ⊆ D a then B j else ∅) := by
      split
      · exact (hb j).1
      · exact ⟨isClosed_empty,isOpen_empty⟩
    exact ⟨isClosed_biUnion_finset (fun j _ => (hterm j).1), isOpen_iUnion (fun j => isOpen_iUnion (fun _ => (hterm j).2))⟩
  · intro x hx
    obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp hx
    by_cases he : B j ⊆ D a
    · exact he (by simpa [he] using hj)
    · simp [he] at hj
  · intro s hs
    obtain ⟨j,_,hj⟩ := H n s 0 hs
    obtain ⟨x,hx⟩ := (hb j).2
    exact ⟨x, mem_iInter₂.mpr (fun a ha => hj a ha hx)⟩

def tail (n : ℕ) : Set Y := {y | n ≤ y.1}
lemma tailClopen (n : ℕ) : IsClopen (tail n) :=
  ⟨(isClosed_discrete _).preimage continuous_fst, (isOpen_discrete _).preimage continuous_fst⟩
def j (n : ℕ) (x : K) : Y := (n,x)
lemma jOpen (n : ℕ) : IsOpenEmbedding (j n) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_const.prodMk continuous_id
  · intro x y h; exact congrArg Prod.snd h
  · intro U hU
    have E : j n '' U = {n} ×ˢ U := by ext ⟨m,x⟩; simp [j, eq_comm, and_comm]
    rw [E]
    exact (isOpen_discrete _).prod hU

lemma layerOpen (D : ℕ → Set K) (hD : ∀ n, IsOpen (D n)) : IsOpen {y : Y | y.2 ∈ D y.1} := by
  have E : {y : Y | y.2 ∈ D y.1} = ⋃ n, j n '' D n := by
    ext ⟨m,x⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, j, Prod.mk.injEq]
    exact ⟨fun h => ⟨m,x,h,rfl,rfl⟩, by rintro ⟨_,_,h,rfl,rfl⟩; exact h⟩
  rw [E]
  exact isOpen_iUnion fun n => (jOpen n).isOpenMap _ (hD n)

lemma remote : ∃ f : Filter Y, f.NeBot ∧ (∀ n, tail n ∈ f) ∧
      (∀ V ∈ f, ∃ W ∈ f, IsClopen W ∧ W ⊆ V) ∧
      (∀ A : Set Y, IsNowhereDense A → Aᶜ ∈ f) := by
  classical
  obtain ⟨B,hB,hbasis⟩ := basisK
  let I := {A : Set Y // IsNowhereDense A}
  let D (n : ℕ) (a : I) := j n ⁻¹' (closure a.val)ᶜ
  have hd n (a : I) : IsOpen (D n a) ∧ Dense (D n a) := by
    have h := (isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_closure, a.prop.closure⟩)
    refine ⟨h.1.preimage (jOpen n).continuous, dense_iff_inter_open.mpr ?_⟩
    intro U hU hUn
    obtain ⟨_,⟨x,hx,rfl⟩,hx'⟩ := h.2.inter_open_nonempty _ ((jOpen n).isOpenMap U hU) (hUn.image (j n))
    exact ⟨x,hx,hx'⟩
  choose C hC hhit using fun n => linked B (D n) hB hbasis (hd n) n
  let G (a : ℕ × I) : Set Y := tail a.1 ∩ {y | y.2 ∈ C y.1 a.2}
  have hg (a) : IsClopen (G a) := (tailClopen _).inter
    ⟨isOpen_compl_iff.mp (layerOpen _ (fun n => (hC n a.2).1.1.isOpen_compl)),
      layerOpen _ (fun n => (hC n a.2).1.2)⟩
  have hfip (s : Finset (ℕ × I)) : (⋂ a ∈ s, G a).Nonempty := by
    let n := max s.card (s.sup Prod.fst)
    have H : (s.image Prod.snd).card ≤ n := Finset.card_image_le.trans (le_max_left ..)
    obtain ⟨x,hx⟩ := hhit n (s.image Prod.snd) H
    refine ⟨(n,x), mem_iInter₂.mpr fun a ha => ⟨?_, ?_⟩⟩
    · exact (Finset.le_sup (f := Prod.fst) ha).trans (le_max_right ..)
    · exact mem_iInter₂.mp hx _ (Finset.mem_image_of_mem _ ha)
  let f := ⨅ a, Filter.principal (G a)
  have hgen (a) : G a ∈ f := mem_iInf_of_mem a (by simp)
  have hbase {V : Set Y} (hV : V ∈ f) : ∃ s : Finset (ℕ × I), (⋂ a ∈ s, G a) ⊆ V := by
    refine Filter.iInf_sets_induct hV ⟨∅, subset_univ _⟩ ?_
    intro a S T hS hT
    obtain ⟨s,hs⟩ := hT
    exact ⟨insert a s, by rw [Finset.set_biInter_insert]; exact inter_subset_inter (mem_principal.mp hS) hs⟩
  have a0 : I := ⟨∅, by simp [IsNowhereDense]⟩
  refine ⟨f, forall_mem_nonempty_iff_neBot.mp (fun V hV => ?_), fun n => ?_, fun V hV => ?_, fun A hA => ?_⟩
  · obtain ⟨s,hs⟩ := hbase hV
    exact (hfip s).mono hs
  · exact mem_of_superset (hgen (n,a0)) inter_subset_left
  · obtain ⟨s,hs⟩ := hbase hV
    refine ⟨_, ?_, ⟨isClosed_iInter (fun a => isClosed_iInter fun _ => (hg a).1), isOpen_biInter_finset fun a _ => (hg a).2⟩, hs⟩
    clear hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih => rw [Finset.set_biInter_insert]; exact inter_mem (hgen a) ih
  · refine mem_of_superset (hgen (0,⟨A,hA⟩)) ?_
    intro y hy ha
    exact (hC y.1 ⟨A,hA⟩).2 hy.2 (subset_closure ha)

def Ext (_ : Filter Y) : Type u := ULift.{u} (Option Y)
def pt (f : Filter Y) : Ext.{u} f := ⟨none⟩
def inc (f : Filter Y) (y : Y) : Ext.{u} f := ⟨some y⟩
variable {f : Filter Y}
@[simp] lemma inc_ne (y : Y) : inc.{u} f y ≠ pt f := nofun
lemma injInc : Injective (inc.{u} f) := fun _ _ h => Option.some.inj (congrArg ULift.down h)
lemma extCases (x : Ext.{u} f) : x = pt f ∨ ∃ y, x = inc f y := by
  rcases x with ⟨x⟩
  cases x with
  | none => exact Or.inl rfl
  | some y => exact Or.inr ⟨y, rfl⟩

instance extTop (f : Filter Y) : TopologicalSpace (Ext.{u} f) where
  IsOpen U := IsOpen (inc f ⁻¹' U) ∧ (pt f ∈ U → inc f ⁻¹' U ∈ f)
  isOpen_univ := ⟨isOpen_univ, fun _ => univ_mem⟩
  isOpen_inter U V hU hV := ⟨hU.1.inter hV.1, fun h => inter_mem (hU.2 h.1) (hV.2 h.2)⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_iUnion (fun U => isOpen_iUnion (fun hU => (hS U hU).1))
    · intro h
      obtain ⟨U,hU,hu⟩ := mem_sUnion.mp h
      exact mem_of_superset ((hS U hU).2 hu) (preimage_mono (subset_sUnion_of_mem hU))

lemma extOpen {U : Set (Ext.{u} f)} : IsOpen U ↔ IsOpen (inc f ⁻¹' U) ∧ (pt f ∈ U → inc f ⁻¹' U ∈ f) := Iff.rfl
lemma incCont : Continuous (inc.{u} f) := continuous_def.mpr fun _ h => (extOpen.mp h).1
lemma incOpen {V : Set Y} (hV : IsOpen V) : IsOpen (inc.{u} f '' V) := by
  refine extOpen.mpr ⟨?_, ?_⟩
  · simpa [injInc.preimage_image] using hV
  · rintro ⟨y,_,hy⟩
    exact False.elim (inc_ne y hy)
lemma incEmbedding : IsOpenEmbedding (inc.{u} f) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap incCont injInc (fun _ => incOpen)

lemma liftClopen {V : Set Y} (hV : IsClopen V) (hf : V ∈ f) :
    IsClopen (insert (pt.{u} f) (inc f '' V)) := by
  have hpre : inc.{u} f ⁻¹' (insert (pt f) (inc f '' V)) = V := by
    ext y
    simp [injInc.mem_set_image]
  refine ⟨?_, extOpen.mpr ⟨by rw [hpre]; exact hV.2, fun _ => by rwa [hpre]⟩⟩
  exact isOpen_compl_iff.mp (extOpen.mpr ⟨by rw [preimage_compl, hpre]; exact hV.1.isOpen_compl,
    fun h => False.elim (h (mem_insert _ _))⟩)

lemma incClosed {V : Set Y} (hV : IsClosed V) (hc : Vᶜ ∈ f) : IsClosed (inc.{u} f '' V) := by
  refine isOpen_compl_iff.mp (extOpen.mpr ⟨?_, fun _ => ?_⟩)
  · simpa [preimage_compl, injInc.preimage_image] using hV.isOpen_compl
  · simpa [preimage_compl, injInc.preimage_image] using hc

lemma layerClosed (n : ℕ) {V : Set K} (hV : IsClosed V) : IsClosed (j n '' V) := by
  have E : j n '' V = {n} ×ˢ V := by ext ⟨m,x⟩; simp [j, eq_comm, and_comm]
  rw [E]
  exact isClosed_singleton.prod hV

lemma layerIncClosed (ht : ∀ n, tail n ∈ f) (n : ℕ) {V : Set K} (hV : IsClosed V) :
    IsClosed (inc.{u} f '' (j n '' V)) := by
  apply incClosed (layerClosed n hV)
  refine mem_of_superset (ht (n+1)) ?_
  rintro z hz ⟨x,_,rfl⟩
  exact Nat.not_succ_le_self _ hz

lemma ptClosed : IsClosed ({pt.{u} f} : Set (Ext.{u} f)) := by
  have H : inc.{u} f ⁻¹' ({pt f} : Set (Ext.{u} f)) = ∅ := by ext y; simp
  exact isOpen_compl_iff.mp (extOpen.mpr ⟨by rw [preimage_compl,H,compl_empty]; exact isOpen_univ,
    fun h => False.elim (h (mem_singleton _))⟩)

lemma extT3 (ht : ∀ n, tail n ∈ f)
    (hc : ∀ V ∈ f, ∃ W ∈ f, IsClopen W ∧ W ⊆ V) : T3Space (Ext.{u} f) := by
  have : T1Space (Ext.{u} f) := ⟨fun x => by
    rcases extCases x with rfl | ⟨⟨n,y⟩,rfl⟩
    · exact ptClosed
    · simpa [j] using layerIncClosed.{u} ht n (isClosed_singleton (x := y))⟩
  have : RegularSpace (Ext.{u} f) := by
    apply RegularSpace.of_exists_mem_nhds_isClosed_subset
    intro x U hu
    obtain ⟨V,hVU,hvo,hx⟩ := mem_nhds_iff.mp hu
    rcases extCases x with rfl | ⟨⟨n,y⟩,rfl⟩
    · obtain ⟨W,hw,hwo,hWV⟩ := hc _ ((extOpen.mp hvo).2 hx)
      have H := liftClopen.{u} hwo hw
      refine ⟨_, H.2.mem_nhds (mem_insert _ _), H.1, ?_⟩
      rintro z (rfl | ⟨w,hw',rfl⟩)
      · exact hVU hx
      · exact hVU (hWV hw')
    · have H : (inc.{u} f ∘ j n) ⁻¹' V ∈ 𝓝 y :=
        (hvo.preimage (incCont.comp (jOpen n).continuous)).mem_nhds hx
      obtain ⟨W,hw,hwc,hwv⟩ := exists_mem_nhds_isClosed_subset H
      refine ⟨inc f '' (j n '' W), ?_, layerIncClosed ht n hwc, ?_⟩
      · obtain ⟨O,hO,hOo,hy⟩ := mem_nhds_iff.mp hw
        exact mem_of_superset ((incOpen ((jOpen n).isOpenMap O hOo)).mem_nhds ⟨j n y,⟨y,hy,rfl⟩,rfl⟩)
          (image_mono (image_mono hO))
      · rintro _ ⟨_,⟨w,hw',rfl⟩,rfl⟩
        exact hVU (hwv hw')
  infer_instance

lemma semiOfNetwork {X : Type u} [TopologicalSpace X] [T3Space X]
    (N : ℕ → Set X) (hC : ∀ n, IsClosed (N n))
    (hN : ∀ (O : Set X), IsOpen O → ∀ x ∈ O, ∃ n, x ∈ N n ∧ N n ⊆ O) :
    SemiStratifiable X := by
  classical
  let U (n : ℕ) (x : X) := (⋃ i ∈ Finset.range (n+1), if x ∈ N i then ∅ else N i)ᶜ
  have hself (n : ℕ) (x : X) : x ∈ U n x := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp h
    split at hi <;> contradiction
  refine ⟨inferInstance, U, fun n x => ⟨?_, hself n x⟩, ?_⟩
  · exact (isClosed_biUnion_finset (fun i _ => by split <;> simp_all)).isOpen_compl
  · intro F hF
    ext x
    constructor
    · exact fun h => mem_iInter.mpr (fun n => mem_iUnion₂.mpr ⟨x,h,hself n x⟩)
    · intro h
      by_contra hx
      obtain ⟨n,hn,hsub⟩ := hN Fᶜ hF.isOpen_compl x hx
      obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (mem_iInter.mp h n)
      have E : y ∉ N n := fun he => hsub he hy
      exact hxy (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), by simpa [E] using hn⟩)

lemma extNetwork (ht : ∀ n, tail n ∈ f) : ∃ N : ℕ → Set (Ext.{u} f),
    (∀ n, IsClosed (N n)) ∧
    ∀ (O : Set (Ext.{u} f)), IsOpen O → ∀ x ∈ O, ∃ n, x ∈ N n ∧ N n ⊆ O := by
  obtain ⟨B,hB,hbasis⟩ := basisK
  let L (a : ℕ × ℕ) := inc.{u} f '' (j a.1 '' B a.2)
  let S := insert ({pt.{u} f} : Set (Ext.{u} f)) (range L)
  have hcount : S.Countable := (countable_range L).insert _
  obtain ⟨N,hN⟩ := hcount.exists_eq_range (show S.Nonempty from ⟨_,mem_insert _ _⟩)
  refine ⟨N, ?_, ?_⟩
  · intro n
    have H : N n ∈ S := hN.symm ▸ mem_range_self n
    rcases H with h | ⟨a,ha⟩
    · rw [h]; exact ptClosed
    · rw [← ha]; exact layerIncClosed ht _ (hB a.2).1.1
  · intro O ho x hx
    have H : ∃ C ∈ S, x ∈ C ∧ C ⊆ O := by
      rcases extCases x with rfl | ⟨⟨n,y⟩,rfl⟩
      · exact ⟨_,mem_insert _ _,mem_singleton _,singleton_subset_iff.mpr hx⟩
      · have H : (inc.{u} f ∘ j n) ⁻¹' O ∈ 𝓝 y :=
          (ho.preimage (incCont.comp (jOpen n).continuous)).mem_nhds hx
        obtain ⟨i,hi,hi'⟩ := hbasis y _ H
        refine ⟨L (n,i), mem_insert_of_mem _ (mem_range_self _), ⟨j n y,⟨y,hi,rfl⟩,rfl⟩, ?_⟩
        rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
        exact hi' hz
    obtain ⟨C,hC,hxC,hsub⟩ := H
    rw [hN] at hC
    obtain ⟨i,rfl⟩ := hC
    exact ⟨i,hxC,hsub⟩

lemma paraOfNetwork {X : Type u} [TopologicalSpace X] [RegularSpace X] (N : ℕ → Set X)
    (hN : ∀ (O : Set X), IsOpen O → ∀ x ∈ O, ∃ n, x ∈ N n ∧ N n ⊆ O) : ParacompactSpace X := by
  classical
  constructor
  intro ι U hU hcov
  by_cases hX : Nonempty X
  · obtain ⟨x0⟩ := hX
    have Hex (x : X) : ∃ i : ι, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U i := by
      have hx : x ∈ ⋃ i, U i := hcov.symm ▸ mem_univ x
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨C,hC,hCc,hCU⟩ := exists_mem_nhds_isClosed_subset ((hU i).mem_nhds hi)
      obtain ⟨V,hVC,hVo,hVx⟩ := mem_nhds_iff.mp hC
      exact ⟨i,V,hVo,hVx,(closure_minimal hVC hCc).trans hCU⟩
    choose i V hVo hVx hVU using Hex
    let x (n : ℕ) := if H : ∃ z, N n ⊆ V z then H.choose else x0
    have hxcover (z : X) : ∃ n, z ∈ V (x n) := by
      obtain ⟨n,hn,hsub⟩ := hN _ (hVo z) z (hVx z)
      have H : ∃ w, N n ⊆ V w := ⟨z,hsub⟩
      exact ⟨n, by rw [show x n = H.choose from dif_pos H]; exact H.choose_spec hn⟩
    let W (n : ℕ) := U (i (x n)) \ ⋃ j ∈ Finset.range n, closure (V (x j))
    refine ⟨ULift.{u} ℕ, fun n => W n.down, fun n => (hU _).sdiff (isClosed_biUnion_finset (fun _ _ => isClosed_closure)), ?_, ?_, fun n => ⟨_, sdiff_subset⟩⟩
    · apply eq_univ_of_forall
      intro z
      obtain ⟨n,hn⟩ := hxcover z
      have H : ∃ n, z ∈ U (i (x n)) := ⟨n,hVU _ (subset_closure hn)⟩
      refine mem_iUnion.mpr ⟨⟨Nat.find H⟩, Nat.find_spec H, ?_⟩
      rintro h
      obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp h
      exact (Nat.find_min H (Finset.mem_range.mp hj)) (hVU _ hzj)
    · intro z
      obtain ⟨n,hn⟩ := hxcover z
      refine ⟨V (x n), (hVo _).mem_nhds hn, ?_⟩
      have H : {a : ULift.{u} ℕ | a.down < n+1}.Finite :=
        (Set.finite_lt_nat (n+1)).preimage ULift.down_injective.injOn
      refine H.subset ?_
      rintro a ⟨y,hWy,hy⟩
      change a.down < n+1
      by_contra h
      exact hWy.2 (mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr (by omega),subset_closure hy⟩)
  · refine ⟨ULift.{u} Empty, fun _ => ∅, fun _ => isOpen_empty, ?_, ?_, fun a => a.down.elim⟩
    · exact eq_univ_of_forall fun x => (hX ⟨x⟩).elim
    · exact fun x => (hX ⟨x⟩).elim

lemma subPara {X : Type u} [TopologicalSpace X] [T3Space X] (N : ℕ → Set X)
    (hN : ∀ (O : Set X), IsOpen O → ∀ x ∈ O, ∃ n, x ∈ N n ∧ N n ⊆ O)
    (S : Set X) : ParacompactSpace S := by
  apply paraOfNetwork (fun n => Subtype.val ⁻¹' N n)
  intro U hU x hx
  obtain ⟨O,hO,rfl⟩ := IsInducing.subtypeVal.isOpen_iff.mp hU
  obtain ⟨n,hn,hsub⟩ := hN O hO x.val hx
  exact ⟨n,hn,preimage_mono hsub⟩

lemma iso {T : Type u} [TopologicalSpace T] {x : T} (h : x ∉ derivedSet (univ : Set T)) : IsOpen ({x} : Set T) := by
  classical
  change ¬ AccPt x (Filter.principal univ) at h
  rw [accPt_iff_nhds] at h
  push Not at h
  obtain ⟨U, hU, hno⟩ := h
  obtain ⟨V,hVU,hVo,hx⟩ := mem_nhds_iff.mp hU
  have e : V = {x} := Set.Subset.antisymm (fun y hy => hno y ⟨hVU hy,mem_univ _⟩) (singleton_subset_iff.mpr hx)
  rwa [e] at hVo

lemma contIso {T : Type u} {R : Type v} [TopologicalSpace T] [TopologicalSpace R] (r : T → R) {x : T}
    (h : IsOpen ({x} : Set T)) : ContinuousAt r x := by
  intro V hV
  change r ⁻¹' V ∈ 𝓝 x
  refine mem_of_superset (h.mem_nhds (mem_singleton x)) ?_
  intro y hy
  have e : y = x := hy
  subst y
  change r x ∈ V
  exact mem_of_mem_nhds hV

lemma retractIsolated {T : Type u} [TopologicalSpace T] [MetrizableSpace T] {D : Set T}
    (hc : IsClosed D) (hn : D.Nonempty) (hi : ∀ x ∉ D, IsOpen ({x} : Set T)) :
    ∃ r : T → D, Continuous r ∧ LeftInverse r (Subtype.val : D → T) := by
  classical
  let : MetricSpace T := metrizableSpaceMetric T
  have H (x : T) (hx : x ∉ D) : ∃ d : D, dist x d < 2 * Metric.infDist x D := by
    have hp : 0 < Metric.infDist x D := (hc.notMem_iff_infDist_pos hn).mp hx
    obtain ⟨d,hd,h⟩ := (Metric.infDist_lt_iff hn).mp (show Metric.infDist x D < 2 * Metric.infDist x D by linarith)
    exact ⟨⟨d,hd⟩,h⟩
  let r (x : T) : D := if hx : x ∈ D then ⟨x,hx⟩ else (H x hx).choose
  have hr (x : T) (hx : x ∈ D) : r x = ⟨x,hx⟩ := dif_pos hx
  refine ⟨r, continuous_iff_continuousAt.mpr (fun x => ?_), fun x => hr x x.prop⟩
  by_cases hx : x ∈ D
  · rw [Metric.continuousAt_iff]
    intro ε he
    refine ⟨ε/3, by positivity, fun y hy => ?_⟩
    change dist (r y).val (r x).val < ε
    rw [hr x hx]
    by_cases hyD : y ∈ D
    · rw [hr y hyD]
      change dist y x < ε
      linarith
    · have h := (H y hyD).choose_spec
      have hbound := Metric.infDist_le_dist_of_mem hx (x := y)
      have htri := dist_triangle (r y).val y x
      rw [dist_comm (r y).val y] at htri
      have hr' : r y = (H y hyD).choose := dif_neg hyD
      rw [hr'] at htri ⊢
      change dist ((H y hyD).choose : T) x < ε
      linarith
  · exact contIso r (hi x hx)

lemma retractionGlue {T : Type u} {Z : Type v} [TopologicalSpace T] [TopologicalSpace Z] [MetrizableSpace Z]
    [T1Space T] {g : Z → T} (hg : IsOpenEmbedding g)
    (hExtra : ∀ x ∉ range g, x ∈ derivedSet (univ : Set T) → derivedSet (univ : Set T) ∈ 𝓝 x) : RPrimeSpace T := by
  classical
  let D := derivedSet (univ : Set T)
  change D.Nonempty → _
  rintro ⟨d,hd⟩
  have H : ∃ b : Z → D, Continuous b ∧ ∀ z : Z, g z ∈ D → (b z).val = g z := by
    by_cases h : (g ⁻¹' D).Nonempty
    · obtain ⟨r,hr,hr'⟩ := retractIsolated ((isClosed_derivedSet univ).preimage hg.continuous) h (fun z hz => by
        have E : g ⁻¹' ({g z} : Set T) = ({z} : Set Z) := by ext w; simp [hg.injective.eq_iff]
        rw [← E]
        exact (iso hz).preimage hg.continuous)
      refine ⟨fun z => ⟨g (r z).val, (r z).prop⟩, (hg.continuous.comp (continuous_subtype_val.comp hr)).subtype_mk _, ?_⟩
      intro z hz
      exact congrArg (fun w : g ⁻¹' D => g w.val) (hr' ⟨z,hz⟩)
    · exact ⟨fun _ => ⟨d,hd⟩, continuous_const, fun z hz => (h ⟨z,hz⟩).elim⟩
  obtain ⟨b,hb,hfix⟩ := H
  let r (x : T) : D := if hx : x ∈ range g then b hx.choose else if h : x ∈ D then ⟨x,h⟩ else ⟨d,hd⟩
  have hr (z : Z) : r (g z) = b z := by
    have h : g z ∈ range g := mem_range_self _
    rw [show r (g z) = b h.choose from dif_pos h, hg.injective h.choose_spec]
  have hrfix (x : T) (hx : x ∈ D) : (r x).val = x := by
    by_cases he : x ∈ range g
    · obtain ⟨z,rfl⟩ := he
      rw [hr]
      exact hfix z hx
    · dsimp only [r]
      rw [dif_neg he, dif_pos hx]
  refine ⟨r, continuous_iff_continuousAt.mpr fun x => ?_, fun x => Subtype.ext (hrfix x x.prop)⟩
  by_cases he : x ∈ range g
  · obtain ⟨z,rfl⟩ := he
    apply hg.continuousAt_iff.mp
    rw [show r ∘ g = b from funext hr]
    exact hb.continuousAt
  · by_cases hx : x ∈ D
    · apply (IsInducing.subtypeVal : IsInducing (Subtype.val : D → T)).continuousAt_iff.mpr
      have hE : (fun y => (r y).val) =ᶠ[𝓝 x] id := Filter.mem_of_superset (hExtra x he hx) (fun y hy => hrfix y hy)
      exact continuousAt_id.congr_of_eventuallyEq hE
    · exact contIso r (iso hx)

lemma avoids {T : Type u} [TopologicalSpace T] [T1Space T] (hT : ∀ x : T, ¬ IsOpen ({x} : Set T))
    (A : Set T) (hA : ∀ x ∈ A, ∃ V : Set T, IsOpen V ∧ x ∈ V ∧ ∀ z ∈ V, z ∈ A → z = x) :
    IsNowhereDense A := by
  rw [isNowhereDense_iff_forall_notMem_nhds]
  intro x hx h
  obtain ⟨V,hVo,hVx,hV⟩ := hA x hx
  let U := V ∩ interior (closure A)
  have hxU : x ∈ U := ⟨hVx,mem_interior_iff_mem_nhds.mpr h⟩
  have hU : IsOpen U := hVo.inter isOpen_interior
  have hn : (U \ {x}).Nonempty := by
    by_contra H
    apply hT x
    have e : U = {x} := Subset.antisymm (fun z hz => by
      by_contra hzx; exact H ⟨z,hz,hzx⟩) (singleton_subset_iff.mpr hxU)
    rwa [← e]
  obtain ⟨z,hz,hne⟩ := hn
  have hzcl : z ∈ closure A := interior_subset hz.2
  obtain ⟨w,hw,hwA⟩ := (mem_closure_iff_nhds.mp hzcl) _ ((hU.sdiff isClosed_singleton).mem_nhds ⟨hz,hne⟩)
  exact hw.2 (hV w hw.1.1 hwA)

lemma notIsoY (y : Y) : ¬ IsOpen ({y} : Set Y) := by
  intro ho
  apply notIsoK y.2
  have H : j y.1 ⁻¹' ({y} : Set Y) = {y.2} := by obtain ⟨m,x⟩ := y; ext z; simp [j]
  rw [← H]
  exact ho.preimage (jOpen y.1).continuous

lemma extRPrime [T3Space (Ext.{u} f)]
    (hc : ∀ V ∈ f, ∃ W ∈ f, IsClopen W ∧ W ⊆ V)
    (hr : ∀ A : Set Y, IsNowhereDense A → Aᶜ ∈ f) : HereditarilyRPrimeSpace (Ext.{u} f) := by
  intro S
  let Z := inc.{u} f ⁻¹' S
  let g (z : Z) : S := ⟨inc f z.val,z.prop⟩
  have HG : range g = Subtype.val ⁻¹' (range (inc f)) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩; exact mem_range_self z.val
    · rintro ⟨z,hz⟩
      have hzS : z ∈ Z := by change inc f z ∈ S; rw [hz]; exact x.prop
      exact ⟨⟨z,hzS⟩,Subtype.ext hz⟩
  have hg : IsOpenEmbedding g :=
    ⟨incEmbedding.isEmbedding.restrict (fun _ h => h), HG.symm ▸ incEmbedding.isOpen_range.preimage continuous_subtype_val⟩
  apply retractionGlue hg
  intro x hx hxd
  have hxp : x.val = pt f := by
    rcases extCases x.val with h | ⟨y,hy⟩
    · exact h
    · exact False.elim (hx (HG.symm ▸ (show x ∈ Subtype.val ⁻¹' range (inc f) from ⟨y,hy.symm⟩)))
  let D := derivedSet (univ : Set S)
  let A : Set Y := {y | ∃ hy : inc f y ∈ S, (⟨inc f y,hy⟩ : S) ∉ D}
  have hA : IsNowhereDense A := avoids notIsoY A (fun y hy => by
    obtain ⟨hys,hyd⟩ := hy
    obtain ⟨V,hV,hE⟩ := IsInducing.subtypeVal.isOpen_iff.mp (iso hyd)
    refine ⟨inc f ⁻¹' V,hV.preimage incCont, ?_, ?_⟩
    · change (⟨inc f y,hys⟩ : S) ∈ Subtype.val ⁻¹' V
      rw [hE]; exact mem_singleton _
    · rintro z hz ⟨hzs,_⟩
      have hz' : (⟨inc f z,hzs⟩ : S) ∈ Subtype.val ⁻¹' V := hz
      rw [hE] at hz'
      exact injInc (congrArg Subtype.val (mem_singleton_iff.mp hz')))
  obtain ⟨W,hW,hWo,hsub⟩ := hc _ (hr A hA)
  let U := insert (pt.{u} f) (inc f '' W)
  have hU : IsOpen U := (liftClopen hWo hW).2
  refine mem_of_superset ((hU.preimage continuous_subtype_val).mem_nhds ?_) ?_
  · change x.val ∈ U
    rw [hxp]
    exact mem_insert _ _
  · intro z hz
    change z.val ∈ U at hz
    rcases hz with hz | ⟨y,hy,hy'⟩
    · have E : z = x := Subtype.ext (hz.trans hxp.symm)
      exact E.symm ▸ hxd
    · by_contra hn
      have hyS : inc f y ∈ S := by rw [hy']; exact z.prop
      have E : (⟨inc f y,hyS⟩ : S) = z := Subtype.ext hy'
      exact hsub hy ⟨hyS, fun H => hn (E ▸ H)⟩

lemma noStrat [f.NeBot] (ht : ∀ n, tail n ∈ f)
    (hr : ∀ A : Set Y, IsNowhereDense A → Aᶜ ∈ f) : ¬ Stratifiable (Ext.{u} f) := by
  classical
  rintro ⟨_,U,hU,hfinal⟩
  let e := inc.{u} f
  have H (n m : ℕ) : ∃ s : Finset K, ∀ x : K, ∃ y ∈ s, e (j m x) ∈ U n (e (j m y)) := by
    let V (y : K) := (e ∘ j m) ⁻¹' (U n (e (j m y)))
    have hv (y : K) : IsOpen (V y) := (hU _ _).1.preimage (incCont.comp (jOpen m).continuous)
    obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V hv
      (fun x _ => mem_iUnion.mpr ⟨x, (hU _ _).2⟩)
    refine ⟨s, fun x => ?_⟩
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨y,hy,hxy⟩
  choose s hs using H
  let t (m : ℕ) := (Finset.range (m+1)).biUnion (fun n => s n m)
  let A : Set Y := {y | y.2 ∈ t y.1}
  have hAcl : IsClosed A := isOpen_compl_iff.mp (layerOpen (fun m => (↑(t m) : Set K)ᶜ) (fun m => (t m).finite_toSet.isClosed.isOpen_compl))
  have hA : IsNowhereDense A := by
    apply avoids notIsoY
    intro w hw
    obtain ⟨m,x⟩ := w
    let V : Set K := ((↑(t m) : Set K) \ {x})ᶜ
    have hV : IsOpen V := ((t m).finite_toSet.sdiff).isClosed.isOpen_compl
    refine ⟨j m '' V, (jOpen m).isOpenMap V hV, ⟨x, by simp [V], rfl⟩, ?_⟩
    intro w hw hwA
    obtain ⟨z,hz,hzw⟩ := hw
    have hh : z ∈ (↑(t m) : Set K) := by rw [← hzw] at hwA; exact hwA
    have he : z = x := by by_contra h; exact hz ⟨hh,h⟩
    exact hzw.symm.trans (congrArg (j m) he)
  let F := e '' A
  have hF : IsClosed F := incClosed hAcl (hr _ hA)
  have H' : pt f ∈ ⋂ n, closure (⋃ x ∈ F, U n x) := by
    apply mem_iInter.mpr
    intro n
    apply mem_closure_iff_nhds.mpr
    intro V hV
    obtain ⟨O,hOV,hOo,hpO⟩ := mem_nhds_iff.mp hV
    obtain ⟨⟨m,x⟩,hm,hx⟩ := Filter.nonempty_of_mem (inter_mem (ht n) ((extOpen.mp hOo).2 hpO))
    obtain ⟨y,hy,hy'⟩ := hs n m x
    have hyt : y ∈ t m := Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hm),hy⟩
    exact ⟨e (j m x),hOV hx,mem_iUnion₂.mpr ⟨e (j m y), ⟨j m y,hyt,rfl⟩, hy'⟩⟩
  rw [← (hfinal F hF).2] at H'
  obtain ⟨y,_,hy⟩ := H'
  exact inc_ne y hy

lemma counter (h : ∀ (X : Type u) [TopologicalSpace X], SemiStratifiable X → HereditarilyRPrimeSpace X →
    (∀ S : Set X, ParacompactSpace ↥S) → Stratifiable X) : False := by
  obtain ⟨f, hn, ht, hc, hr⟩ := remote
  have := hn
  have : T3Space (RemoteCounter.Ext.{u} f) := extT3 ht hc
  obtain ⟨N,hC,hN⟩ := extNetwork.{u} ht
  exact noStrat ht hr (h (RemoteCounter.Ext.{u} f) (semiOfNetwork N hC hN) (extRPrime hc hr) (subPara N hN))

end RemoteCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320200.main) := by
  intro h
  exact RemoteCounter.counter (fun X tX => (@h X tX).2)