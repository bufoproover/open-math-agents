import OMAStatements.S_mo_291783

namespace Src.S_mo_291783

def Claim : Prop :=
    ¬ (∀ (X : Type*) [MetricSpace X] [ConnectedSpace X] (U : Set X),
      IsOpen U →
      let Z : Set (ℝ × X) := ({0} : Set ℝ) ×ˢ closure U
      let Y : Set (ℝ × X) :=
        Z ∪ (Set.range (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ×ˢ (Set.univ \ U))
      let ZY : Set (↥Y) := Set.preimage (fun y : ↥Y => y.val) Z
      ∀ A : Set (↥Y), IsClopen A → (A ∩ ZY).Nonempty → ZY ⊆ A) 

end Src.S_mo_291783


open Set

noncomputable def cxn (n : ℕ) : ℝ := 1 / ((n + 1 : ℕ) : ℝ)

def cL : Set (ℝ × ℝ) := Set.Ico (-1 : ℝ) 0 ×ˢ {0}

def cR : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) 1 ×ˢ {0}

def ctooth (a : ℝ) : Set (ℝ × ℝ) := {a} ×ˢ Set.Icc (0 : ℝ) 1

def cTeeth : Set (ℝ × ℝ) := ⋃ n : ℕ, (ctooth (-cxn n) ∪ ctooth (cxn n))

def cq : ℝ × ℝ := (0, 1)

def cXset : Set (ℝ × ℝ) := cL ∪ cR ∪ cTeeth ∪ {cq}

abbrev cX := {p : ℝ × ℝ // p ∈ cXset}

lemma cxn_pos (n : ℕ) : 0 < cxn n := by
  unfold cxn
  positivity

lemma cX_half {x : cX} (hv : x.val.2 = (1 : ℝ) / 2) :
    ∃ n : ℕ, x.val.1 = -cxn n ∨ x.val.1 = cxn n := by
  rcases x.property with (h | hq)
  · rcases h with (h | hT)
    · rcases h with (hL | hR)
      · simp [cL] at hL
        rw [hL.2] at hv
        norm_num at hv
      · simp [cR] at hR
        rw [hR.2] at hv
        norm_num at hv
    · simp [cTeeth] at hT
      rcases hT with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rcases hn with (hneg | hpos)
      · left
        simp [ctooth] at hneg
        exact hneg.1
      · right
        simp [ctooth] at hpos
        exact hpos.1
  · simp [cq] at hq
    rw [hq] at hv
    norm_num at hv

lemma cX_top {x : cX} (hv : (1 : ℝ) / 2 ≤ x.val.2) :
    (∃ n : ℕ, x.val.1 = -cxn n) ∨ (∃ n : ℕ, x.val.1 = cxn n) ∨ (x.val.1 = 0 ∧ x.val.2 = 1) := by
  rcases x.property with (h | hq)
  · rcases h with (h | hT)
    · rcases h with (hL | hR)
      · simp [cL] at hL
        rw [hL.2] at hv
        norm_num at hv
      · simp [cR] at hR
        rw [hR.2] at hv
        norm_num at hv
    · simp [cTeeth] at hT
      rcases hT with ⟨n, hn⟩
      rcases hn with (hneg | hpos)
      · left
        refine ⟨n, ?_⟩
        simp [ctooth] at hneg
        exact hneg.1
      · right
        left
        refine ⟨n, ?_⟩
        simp [ctooth] at hpos
        exact hpos.1
  · right
    right
    simp [cq] at hq
    rw [hq]
    exact ⟨rfl, rfl⟩

lemma cX_K {x : cX} (hv : x.val.2 ≤ (1 : ℝ) / 2) : x.val.1 ≠ 0 := by
  rcases x.property with (h | hq)
  · rcases h with (h | hT)
    · rcases h with (hL | hR)
      · simp [cL] at hL
        exact ne_of_lt hL.1.2
      · simp [cR] at hR
        exact ne_of_gt hR.1.1
    · simp [cTeeth] at hT
      rcases hT with ⟨n, hn⟩
      rcases hn with (hneg | hpos)
      · simp [ctooth] at hneg
        rw [hneg.1]
        exact neg_ne_zero.2 (ne_of_gt (cxn_pos n))
      · simp [ctooth] at hpos
        rw [hpos.1]
        exact ne_of_gt (cxn_pos n)
  · simp [cq] at hq
    rw [hq] at hv
    norm_num at hv

noncomputable def cU : Set cX := {x | x.val.2 < (1 : ℝ) / 2}

lemma cxn_le_one (n : ℕ) : cxn n ≤ 1 := by
  unfold cxn
  apply div_le_self zero_le_one
  have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left 1 n
  exact this

lemma cxn_antitone {m n : ℕ} (h : m ≤ n) : cxn n ≤ cxn m := by
  unfold cxn
  apply one_div_le_one_div_of_le
  · exact_mod_cast Nat.succ_pos m
  · exact_mod_cast Nat.add_le_add_right h 1

lemma cxn_succ (k : ℕ) : cxn (k + 1) = cxn k / (1 + cxn k) := by
  unfold cxn
  have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by norm_cast
  rw [hcast]
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  field_simp

lemma connected_union_of_meets {ι : Type*} [Nonempty ι] {S : Set (ℝ × ℝ)} {T : ι → Set (ℝ × ℝ)}
    (hS : IsConnected S) (hT : ∀ i, IsConnected (T i)) (hST : ∀ i, (S ∩ T i).Nonempty) :
    IsConnected (S ∪ ⋃ i, T i) := by
  have hEq : S ∪ ⋃ i, T i = ⋃ i, (S ∪ T i) := union_iUnion S T
  rw [hEq]
  rcases hS.nonempty with ⟨s0, hs0⟩
  refine ⟨⟨s0, Set.mem_iUnion.2 ⟨Classical.choice inferInstance, Set.mem_union_left _ hs0⟩⟩, ?_⟩
  apply isPreconnected_iUnion
  · exact ⟨s0, Set.mem_iInter.2 (fun i => Set.mem_union_left _ hs0)⟩
  · intro i
    exact (hS.union (hST i) (hT i)).isPreconnected

lemma q_mem_closure_of_tops {H : Set (ℝ × ℝ)} {p : ℕ → ℝ × ℝ} {a : ℕ → ℝ}
    (hp : ∀ n, p n ∈ H) (hd : ∀ n, dist cq (p n) = a n) (_hpos : ∀ n, 0 < a n)
    (hlim : ∀ ε > 0, ∃ n, a n < ε) : cq ∈ closure H := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  rcases hlim ε hε with ⟨n, hn⟩
  refine ⟨p n, hp n, ?_⟩
  rw [hd n]
  exact hn

lemma cU_open : IsOpen cU := by
  exact isOpen_lt (continuous_snd.comp (continuous_subtype_val.comp continuous_id)) continuous_const

lemma cclosure_U : closure cU = {x : cX | x.val.2 ≤ (1 : ℝ) / 2} := by
  ext x
  constructor
  · intro hx
    have hclosed : IsClosed {x : cX | x.val.2 ≤ (1 : ℝ) / 2} := by
      exact isClosed_le (continuous_snd.comp (continuous_subtype_val.comp continuous_id)) continuous_const
    have hsub : cU ⊆ {x : cX | x.val.2 ≤ (1 : ℝ) / 2} := by
      intro y hy
      change y.val.2 ≤ (1 : ℝ) / 2
      exact le_of_lt hy
    exact closure_minimal hsub hclosed hx
  · intro hx
    by_cases hlt : x.val.2 < (1 : ℝ) / 2
    · exact subset_closure hlt
    · have heq : x.val.2 = (1 : ℝ) / 2 := le_antisymm hx (le_of_not_gt hlt)
      rcases cX_half heq with ⟨n, hn⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ := min (ε / 2) (1 / 4 : ℝ)
      have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδ4 : δ ≤ (1 : ℝ) / 4 := min_le_right _ _
      have hyI : 0 ≤ x.val.2 - δ ∧ x.val.2 - δ ≤ 1 := by
        constructor <;> linarith [heq, hδ4]
      have hyT : (x.val.1, x.val.2 - δ) ∈ cTeeth := by
        simp [cTeeth]
        refine ⟨n, ?_⟩
        rcases hn with (hneg | hpos)
        · left
          simp [ctooth, hneg, hyI]
        · right
          simp [ctooth, hpos, hyI]
      have hyX : (x.val.1, x.val.2 - δ) ∈ cXset :=
        Set.mem_union_left _ (Set.mem_union_right _ hyT)
      refine ⟨⟨(x.val.1, x.val.2 - δ), hyX⟩, ?_, ?_⟩
      · show x.val.2 - δ < (1 : ℝ) / 2
        linarith [heq, hδ]
      · rw [Subtype.dist_eq, dist_prod_same_left, Real.dist_eq]
        have : x.val.2 - (x.val.2 - δ) = δ := by ring
        rw [this, abs_of_pos hδ]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

lemma cX_connected : IsConnected cXset := by
  have hL : IsConnected cL :=
    (isConnected_Ico (by norm_num : (-1 : ℝ) < 0)).prod isConnected_singleton
  have hR : IsConnected cR :=
    (isConnected_Ioc (by norm_num : (0 : ℝ) < 1)).prod isConnected_singleton
  have htooth : ∀ a : ℝ, IsConnected (ctooth a) := fun a =>
    isConnected_singleton.prod (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1))
  have hmeetL : ∀ n : ℕ, (cL ∩ ctooth (-cxn n)).Nonempty := by
    intro n
    refine ⟨(-cxn n, 0), ?_, ?_⟩
    · exact Set.mk_mem_prod ⟨by linarith [cxn_le_one n], by linarith [cxn_pos n]⟩ (Set.mem_singleton 0)
    · exact Set.mk_mem_prod (Set.mem_singleton _) ⟨le_refl 0, zero_le_one⟩
  have hmeetR : ∀ n : ℕ, (cR ∩ ctooth (cxn n)).Nonempty := by
    intro n
    refine ⟨(cxn n, 0), ?_, ?_⟩
    · exact Set.mk_mem_prod ⟨cxn_pos n, cxn_le_one n⟩ (Set.mem_singleton 0)
    · exact Set.mk_mem_prod (Set.mem_singleton _) ⟨le_refl 0, zero_le_one⟩
  have hHL : IsConnected (cL ∪ ⋃ n : ℕ, ctooth (-cxn n)) :=
    connected_union_of_meets hL (fun n => htooth _) hmeetL
  have hHR : IsConnected (cR ∪ ⋃ n : ℕ, ctooth (cxn n)) :=
    connected_union_of_meets hR (fun n => htooth _) hmeetR
  have hqL : cq ∈ closure (cL ∪ ⋃ n : ℕ, ctooth (-cxn n)) := by
    apply q_mem_closure_of_tops (p := fun n => (-cxn n, 1)) (a := cxn)
    · intro n
      apply Set.mem_union_right
      exact Set.mem_iUnion.2 ⟨n, by simp [ctooth]⟩
    · intro n
      rw [cq, dist_prod_same_right, Real.dist_eq]
      simp [abs_of_pos (cxn_pos n)]
    · exact cxn_pos
    · intro ε hε
      rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
      exact ⟨n, by simpa [cxn] using hn⟩
  have hqR : cq ∈ closure (cR ∪ ⋃ n : ℕ, ctooth (cxn n)) := by
    apply q_mem_closure_of_tops (p := fun n => (cxn n, 1)) (a := cxn)
    · intro n
      apply Set.mem_union_right
      exact Set.mem_iUnion.2 ⟨n, by simp [ctooth]⟩
    · intro n
      rw [cq, dist_prod_same_right, Real.dist_eq]
      simp [abs_of_pos (cxn_pos n)]
    · exact cxn_pos
    · intro ε hε
      rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
      exact ⟨n, by simpa [cxn] using hn⟩
  have hHL' : IsConnected ((cL ∪ ⋃ n : ℕ, ctooth (-cxn n)) ∪ {cq}) :=
    hHL.subset_closure (Set.subset_union_left)
      (Set.union_subset subset_closure (Set.singleton_subset_iff.2 hqL))
  have hHR' : IsConnected ((cR ∪ ⋃ n : ℕ, ctooth (cxn n)) ∪ {cq}) :=
    hHR.subset_closure (Set.subset_union_left)
      (Set.union_subset subset_closure (Set.singleton_subset_iff.2 hqR))
  have hunion : cXset =
      ((cL ∪ ⋃ n : ℕ, ctooth (-cxn n)) ∪ {cq}) ∪ ((cR ∪ ⋃ n : ℕ, ctooth (cxn n)) ∪ {cq}) := by
    unfold cXset cTeeth
    ext p
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · rintro (((hL | hR) | ⟨n, hneg | hpos⟩) | hq)
      · exact Or.inl (Or.inl (Or.inl hL))
      · exact Or.inr (Or.inl (Or.inl hR))
      · exact Or.inl (Or.inl (Or.inr ⟨n, hneg⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨n, hpos⟩))
      · exact Or.inl (Or.inr hq)
    · rintro ((h | hq) | (h | hq))
      · rcases h with (hL | ⟨n, hneg⟩)
        · exact Or.inl (Or.inl (Or.inl hL))
        · exact Or.inl (Or.inr ⟨n, Or.inl hneg⟩)
      · exact Or.inr hq
      · rcases h with (hR | ⟨n, hpos⟩)
        · exact Or.inl (Or.inl (Or.inr hR))
        · exact Or.inl (Or.inr ⟨n, Or.inr hpos⟩)
      · exact Or.inr hq
  rw [hunion]
  apply IsConnected.union
  · exact ⟨cq, Or.inr rfl, Or.inr rfl⟩
  · exact hHL'
  · exact hHR'

noncomputable def ch (y : ℝ × cX) : ℝ :=
  y.1 + y.2.val.1 - (1 / 2) * (y.1 ^ 2 / (1 + |y.1|))

lemma ch_cont : Continuous ch := by
  unfold ch
  apply Continuous.sub
  · exact continuous_fst.add (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  · apply Continuous.mul continuous_const
    apply Continuous.div
    · exact continuous_fst.pow 2
    · exact continuous_const.add (continuous_abs.comp continuous_fst)
    · intro y
      have : (0:ℝ) < 1 + |y.1| := by
        have := abs_nonneg y.1
        linarith
      exact ne_of_gt this

lemma ch_ne_zero {Z : Set (ℝ × cX)} {Y : Set (ℝ × cX)}
    (hZ : Z = {0} ×ˢ closure cU)
    (hY : Y = Z ∪ (Set.range cxn ×ˢ (Set.univ \ cU)))
    {y : ℝ × cX} (hy : y ∈ Y) : ch y ≠ 0 := by
  rw [hY] at hy
  simp only [Set.mem_union] at hy
  rcases hy with (hyZ | hyS)
  · rw [hZ] at hyZ
    simp only [Set.mem_prod, Set.mem_singleton_iff] at hyZ
    rcases hyZ with ⟨hr, hxK⟩
    have hr0 : y.1 = 0 := hr
    have hv : y.2.val.2 ≤ (1 : ℝ) / 2 := by
      have := hxK
      rw [cclosure_U] at this
      exact this
    have hu : y.2.val.1 ≠ 0 := cX_K hv
    simpa [ch, hr0] using hu
  · simp only [Set.mem_prod, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_range] at hyS
    rcases hyS with ⟨hr, hxF⟩
    rcases hr with ⟨k, hk⟩
    have hrk : y.1 = cxn k := hk.symm
    have hv : (1 : ℝ) / 2 ≤ y.2.val.2 := by
      exact le_of_not_gt hxF
    have hrpos : 0 < y.1 := hrk.symm ▸ cxn_pos k
    have habs : |y.1| = y.1 := abs_of_pos hrpos
    have hden : 0 < 1 + y.1 := by linarith
    have hδpos : 0 < y.1 ^ 2 / (1 + |y.1|) := by
      rw [habs]
      exact div_pos (sq_pos_of_pos hrpos) hden
    have hδlt : y.1 ^ 2 / (1 + |y.1|) < 2 * y.1 := by
      rw [habs, div_lt_iff₀ hden]
      nlinarith [hrpos]
    rcases cX_top hv with (hleft | hright | hq)
    · rcases hleft with ⟨n, hu⟩
      by_cases hnk : n ≤ k
      · have hcmp : y.1 ≤ cxn n := hrk.symm ▸ cxn_antitone hnk
        have hch : ch y = y.1 - cxn n - (1 / 2) * (y.1 ^ 2 / (1 + |y.1|)) := by
          unfold ch
          rw [hu]
          ring
        have : ch y < 0 := by linarith [hδpos]
        exact ne_of_lt this
      · have hlt : k < n := lt_of_not_ge hnk
        have hcmp : cxn n ≤ cxn (k + 1) := cxn_antitone (Nat.succ_le_iff.2 hlt)
        have hsucc : cxn (k + 1) = y.1 / (1 + y.1) := by
          rw [cxn_succ k, ← hrk]
        have hδeq : y.1 ^ 2 / (1 + |y.1|) = y.1 - cxn (k + 1) := by
          rw [hsucc, habs]
          field_simp
          ring
        have hch : ch y = y.1 - cxn n - (1 / 2) * (y.1 ^ 2 / (1 + |y.1|)) := by
          unfold ch
          rw [hu]
          ring
        have : 0 < ch y := by linarith [hδpos]
        exact ne_of_gt this
    · rcases hright with ⟨n, hu⟩
      have hu0 : 0 ≤ y.2.val.1 := by
        rw [hu]
        exact le_of_lt (cxn_pos n)
      have hch : ch y = y.1 + y.2.val.1 - (1 / 2) * (y.1 ^ 2 / (1 + |y.1|)) := rfl
      have : 0 < ch y := by linarith [hδlt]
      exact ne_of_gt this
    · rcases hq with ⟨hu, hv1⟩
      have hu0 : 0 ≤ y.2.val.1 := le_of_eq hu.symm
      have hch : ch y = y.1 + y.2.val.1 - (1 / 2) * (y.1 ^ 2 / (1 + |y.1|)) := rfl
      have : 0 < ch y := by linarith [hδlt]
      exact ne_of_gt this

lemma claim_lift.{u} : Src.S_mo_291783.Claim.{0} → Src.S_mo_291783.Claim.{u} := by
  intro h0 hu
  apply h0
  intro X instM instC U hU
  let rf : ℕ → ℝ := fun n => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)
  let Z : Set (ℝ × X) := {0} ×ˢ closure U
  let Y : Set (ℝ × X) := Z ∪ (Set.range rf ×ˢ (Set.univ \ U))
  let ZY : Set ↥Y := Subtype.val ⁻¹' Z
  change ∀ A : Set ↥Y, IsClopen A → (A ∩ ZY).Nonempty → ZY ⊆ A
  intro A hAcl hInter
  let X' := ULift.{u} X
  let e : X' ≃ₜ X := Homeomorph.ulift
  have hconn' : ConnectedSpace X' := e.connectedSpace_iff.2 instC
  let U' : Set X' := e ⁻¹' U
  have hU' : IsOpen U' := hU.preimage e.continuous
  have hall := hu X' U' hU'
  let Z' : Set (ℝ × X') := {0} ×ˢ closure U'
  let Y' : Set (ℝ × X') := Z' ∪ (Set.range rf ×ˢ (Set.univ \ U'))
  let ZY' : Set ↥Y' := Subtype.val ⁻¹' Z'
  change ∀ A : Set ↥Y', IsClopen A → (A ∩ ZY').Nonempty → ZY' ⊆ A at hall
  let F : (ℝ × X') ≃ₜ (ℝ × X) := Homeomorph.prodCongr (Homeomorph.refl ℝ) e
  have hZ' : Z' = F ⁻¹' Z := by
    ext ⟨r, x'⟩
    change (r = 0 ∧ x' ∈ closure U') ↔ (r = 0 ∧ e x' ∈ closure U)
    have hcl : e ⁻¹' closure U = closure U' := e.preimage_closure U
    constructor
    · rintro ⟨hr, hx⟩
      refine ⟨hr, ?_⟩
      change x' ∈ e ⁻¹' closure U
      rw [hcl]
      exact hx
    · rintro ⟨hr, hx⟩
      refine ⟨hr, ?_⟩
      change x' ∈ e ⁻¹' closure U at hx
      rw [hcl] at hx
      exact hx
  have hY' : Y' = F ⁻¹' Y := by
    have hslice : Set.range rf ×ˢ (Set.univ \ U') =
        F ⁻¹' (Set.range rf ×ˢ (Set.univ \ U)) := by
      ext ⟨r, x'⟩
      rfl
    change Z' ∪ Set.range rf ×ˢ (Set.univ \ U') = F ⁻¹' (Z ∪ Set.range rf ×ˢ (Set.univ \ U))
    rw [hZ', hslice, ← Set.preimage_union]
  have hiff : ∀ p : ℝ × X', p ∈ Y' ↔ F p ∈ Y := by
    intro p
    rw [hY']
    rfl
  have hiff : ∀ p : ℝ × X', p ∈ Y' ↔ F p ∈ Y := by
    intro p
    rw [hY']
    rfl
  let eY : ↥Y' ≃ₜ ↥Y := F.subtype hiff
  let A' : Set ↥Y' := eY ⁻¹' A
  have hAcl' : IsClopen A' := by
    constructor
    · exact (eY.isClosed_preimage).2 hAcl.1
    · exact (eY.isOpen_preimage).2 hAcl.2
  have hZY' : eY ⁻¹' ZY = ZY' := by
    ext y
    change y.val ∈ F ⁻¹' Z ↔ y.val ∈ Z'
    rw [← hZ']
  have hInter' : (A' ∩ ZY').Nonempty := by
    rcases hInter with ⟨y, hyA, hyZY⟩
    refine ⟨eY.symm y, ?_, ?_⟩
    · change eY (eY.symm y) ∈ A
      rw [Homeomorph.apply_symm_apply]
      exact hyA
    · rw [← hZY']
      change eY (eY.symm y) ∈ ZY
      rw [Homeomorph.apply_symm_apply]
      exact hyZY
  have hsub' := hall A' hAcl' hInter'
  intro y hyZY
  have hy' : eY.symm y ∈ ZY' := by
    have : eY.symm y ∈ eY ⁻¹' ZY := by
      change eY (eY.symm y) ∈ ZY
      rw [Homeomorph.apply_symm_apply]
      exact hyZY
    rw [hZY'] at this
    exact this
  have := hsub' hy'
  change eY (eY.symm y) ∈ A at this
  rw [Homeomorph.apply_symm_apply] at this
  exact this

lemma claim_zero : Src.S_mo_291783.Claim.{0} := by
  intro h
  have hconn : ConnectedSpace cX := isConnected_iff_connectedSpace.1 cX_connected
  let Z : Set (ℝ × cX) := {0} ×ˢ closure cU
  let Y : Set (ℝ × cX) := Z ∪ (Set.range cxn ×ˢ (Set.univ \ cU))
  let ZY : Set ↥Y := Subtype.val ⁻¹' Z
  let A : Set ↥Y := {y | ch y.val < 0}
  have hchcont : Continuous (fun y : ↥Y => ch y.val) :=
    ch_cont.comp continuous_subtype_val
  have hAopen : IsOpen A := isOpen_lt hchcont continuous_const
  have hAcl : IsClosed A := by
    have hne : ∀ y : ↥Y, ch y.val ≠ 0 := fun y =>
      ch_ne_zero (Z := Z) (Y := Y) rfl rfl y.property
    have hEq : A = (fun y : ↥Y => ch y.val) ⁻¹' Set.Iic 0 := by
      ext y
      simp only [A, Set.mem_preimage, Set.mem_Iic]
      constructor
      · intro hy
        exact le_of_lt hy
      · intro hy
        exact lt_of_le_of_ne hy (hne y)
    rw [hEq]
    exact isClosed_Iic.preimage hchcont
  have hAclOpen : IsClopen A := ⟨hAcl, hAopen⟩
  have hxL : (-1 / 2, (0 : ℝ)) ∈ cXset := by
    apply Set.mem_union_left
    apply Set.mem_union_left
    apply Set.mem_union_left
    exact Set.mk_mem_prod (by norm_num : (-1 / 2 : ℝ) ∈ Set.Ico (-1) 0) (Set.mem_singleton 0)
  have hxR : (1 / 2, (0 : ℝ)) ∈ cXset := by
    apply Set.mem_union_left
    apply Set.mem_union_left
    apply Set.mem_union_right
    exact Set.mk_mem_prod (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioc 0 1) (Set.mem_singleton 0)
  let xL : cX := ⟨(-1 / 2, 0), hxL⟩
  let xR : cX := ⟨(1 / 2, 0), hxR⟩
  have hxLK : xL ∈ closure cU := by
    rw [cclosure_U]
    norm_num [xL]
  have hxRK : xR ∈ closure cU := by
    rw [cclosure_U]
    norm_num [xR]
  have hzL : (0, xL) ∈ Z := Set.mk_mem_prod (Set.mem_singleton 0) hxLK
  have hzR : (0, xR) ∈ Z := Set.mk_mem_prod (Set.mem_singleton 0) hxRK
  let yL : ↥Y := ⟨(0, xL), Set.mem_union_left _ hzL⟩
  let yR : ↥Y := ⟨(0, xR), Set.mem_union_left _ hzR⟩
  have hyLA : yL ∈ A := by
    change ch (0, xL) < 0
    norm_num [ch, xL]
  have hyLZY : yL ∈ ZY := hzL
  have hyRA : yR ∉ A := by
    change ¬ ch (0, xR) < 0
    norm_num [ch, xR]
  have hyRZY : yR ∈ ZY := hzR
  have hInter : (A ∩ ZY).Nonempty := ⟨yL, hyLA, hyLZY⟩
  have hnot : ¬ ZY ⊆ A := Set.not_subset.2 ⟨yR, hyRZY, hyRA⟩
  have hall := h cX cU cU_open
  change ∀ A : Set ↥Y, IsClopen A → (A ∩ ZY).Nonempty → ZY ⊆ A at hall
  exact hnot (hall A hAclOpen hInter)

theorem Task.claim_holds : Src.S_mo_291783.Claim :=
  claim_lift claim_zero

namespace Src.S_mo_291783

theorem layers_eq {X : Type} [TopologicalSpace X] (U : Set X) :
    ({0} : Set ℝ) ×ˢ closure U ∪
        (Set.range (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ×ˢ (Set.univ \ U)) =
      OMA.S_mo_291783.layers U := by
  ext z
  simp only [OMA.S_mo_291783.layers, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
    Set.mem_range, Set.mem_diff, Set.mem_univ, true_and, Set.mem_setOf_eq]
  have hr : (∃ n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) = z.1) ↔ ∃ k : ℕ, z.1 = ((k : ℝ) + 1)⁻¹ := by
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [← hn]; push_cast; rw [one_div]⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [hk]; push_cast; rw [one_div]⟩
  rw [hr]

end Src.S_mo_291783

theorem OMA.solution : type_of% @OMA.S_mo_291783.main := by
  intro h
  refine Task.claim_holds.{0} ?_
  intro X _ _ U hU Z Y ZY A hA hAZ
  have hY : Y = OMA.S_mo_291783.layers U := Src.S_mo_291783.layers_eq U
  let e : ↥Y ≃ₜ ↥(OMA.S_mo_291783.layers U) := Homeomorph.setCongr hY
  let A' : Set ↥(OMA.S_mo_291783.layers U) := e.symm ⁻¹' A
  have hA' : IsClopen A' := hA.preimage e.symm.continuous
  have hbase : ∀ y : ↥Y, y ∈ ZY → e y ∈ OMA.S_mo_291783.base U := fun y hy => hy.1
  have hmem : ∀ y : ↥Y, y ∈ A → e y ∈ A' := by
    intro y hy
    change e.symm (e y) ∈ A
    rw [Homeomorph.symm_apply_apply]
    exact hy
  rcases hAZ with ⟨y0, hy0A, hy0Z⟩
  have hsub := h X U hU A' hA' ⟨e y0, hmem y0 hy0A, hbase y0 hy0Z⟩
  intro y hy
  have hyA' : e y ∈ A' := hsub (hbase y hy)
  change e.symm (e y) ∈ A at hyA'
  rw [Homeomorph.symm_apply_apply] at hyA'
  exact hyA'
