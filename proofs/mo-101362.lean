import OMAStatements.S_mo_101362

namespace Src.S_mo_101362

noncomputable def dualCode {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.BilinForm.orthogonal
    (Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) (ZMod 2))) C

def Claim : Prop :=
    ∀ d N : ℕ,
      (∃ n : ℕ, N ≤ n ∧ Odd n ∧
        ∃ C : Submodule (ZMod 2) (Fin n → ZMod 2),
          (∀ x ∈ C, 8 ∣ hammingNorm x) ∧
          (∀ y ∈ dualCode C, y ≠ 0 → d ≤ hammingNorm y) ∧
          (∃ y ∈ dualCode C, y ≠ 0 ∧ hammingNorm y = d)) ↔ 0 < d 

end Src.S_mo_101362


open Finset

namespace Src.S_mo_101362

abbrev F2 := ZMod 2

def mon {I : Type*} [DecidableEq I] (J : Finset I) : (I → F2) → F2 := fun x => ∏ i ∈ J, x i

def RM {I : Type*} [DecidableEq I] (r : ℕ) : Submodule F2 ((I → F2) → F2) where
  carrier := {f | ∃ c : Finset I →₀ F2, (∀ J ∈ c.support, J.card ≤ r) ∧ f = c.sum (fun J a => a • mon J)}
  add_mem' := by
    rintro f g ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    refine ⟨c + d, ?_, ?_⟩
    · intro J hJ
      have := Finsupp.support_add hJ
      exact (Finset.mem_union.1 this).elim (hc J) (hd J)
    · rw [Finsupp.sum_add_index]
      · intro J _
        simp
      · intro J _ a b
        simp [add_smul]
  zero_mem' := by
    refine ⟨0, by simp, ?_⟩
    simp
  smul_mem' := by
    rintro a f ⟨c, hc, rfl⟩
    refine ⟨a • c, ?_, ?_⟩
    · intro J hJ
      exact hc J (Finsupp.support_smul hJ)
    · rw [Finsupp.smul_sum, Finsupp.sum_smul_index' (h := fun J a => a • mon J) (h0 := by intro J; simp)]
      apply Finsupp.sum_congr
      intro J _
      simp [smul_smul]

def flatEquiv {I : Type*} [DecidableEq I] (J : Finset I) : {x : I → F2 // ∀ i ∈ J, x i = 1} ≃ ({i // i ∉ J} → F2) where
  toFun x := fun i => x.val i.val
  invFun y := ⟨fun i => if h : i ∈ J then 1 else y ⟨i, h⟩, by
    intro i hi
    simp [hi]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · simp [hi, x.property i hi]
    · simp [hi]
  right_inv y := by
    funext i
    have hi : i.val ∉ J := i.property
    simp [hi]

lemma hammingNorm_eq_sum_val {ι : Type*} [Fintype ι] (f : ι → F2) :
    hammingNorm f = ∑ x, (f x).val := by
  classical
  unfold hammingNorm
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : f x = 0
  · simp [hx]
  · have hv := ZMod.val_lt (f x)
    have hv0 : (f x).val ≠ 0 := by intro h; exact hx ((ZMod.val_eq_zero _).1 h)
    have h1 : (f x).val = 1 := by omega
    simp [hx, h1]

lemma val_add_mul : ∀ a b : F2, (a + b).val + 2 * (a * b).val = a.val + b.val := by
  decide

lemma hammingNorm_add_mul {ι : Type*} [Fintype ι] (f g : ι → F2) :
    hammingNorm (f + g) + 2 * hammingNorm (f * g) = hammingNorm f + hammingNorm g := by
  classical
  rw [hammingNorm_eq_sum_val, hammingNorm_eq_sum_val, hammingNorm_eq_sum_val, hammingNorm_eq_sum_val]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  exact val_add_mul (f x) (g x)

end Src.S_mo_101362

namespace Src.S_mo_101362

def restrict {I : Type*} [DecidableEq I] (J : Finset I) (g : (I → F2) → F2) : ({i // i ∉ J} → F2) → F2 :=
  fun y => g ((flatEquiv J).symm y).val

lemma restrict_mon {I : Type*} [DecidableEq I] (J K : Finset I) :
    restrict J (mon K) = mon ((K \ J).subtype (· ∉ J)) := by
  funext y
  unfold restrict mon
  change (∏ i ∈ K, (if h : i ∈ J then (1 : F2) else y ⟨i, h⟩)) =
      ∏ i ∈ (K \ J).subtype (· ∉ J), y i
  have hsub : K \ J ⊆ K := Finset.sdiff_subset
  have hone : ∀ x ∈ K, x ∉ K \ J → (if h : x ∈ J then (1 : F2) else y ⟨x, h⟩) = 1 := by
    intro x hxK hx
    have hxJ : x ∈ J := by
      by_contra h
      exact hx (Finset.mem_sdiff.2 ⟨hxK, h⟩)
    simp [hxJ]
  rw [← Finset.prod_subset hsub hone]
  have hmem : ∀ x ∈ K \ J, x ∉ J := by
    intro x hx
    exact (Finset.mem_sdiff.1 hx).2
  conv_lhs => rw [← Finset.subtype_map_of_mem (p := fun x => x ∉ J) (s := K \ J) hmem]
  rw [Finset.prod_subtype_map_embedding]
  intro x hx
  have hxJ : x.val ∉ J := x.property
  simp [hxJ]

end Src.S_mo_101362

namespace Src.S_mo_101362

def restrictLM {I : Type*} [DecidableEq I] (J : Finset I) : ((I → F2) → F2) →ₗ[F2] (({i // i ∉ J} → F2) → F2) where
  toFun := restrict J
  map_add' f g := by funext y; rfl
  map_smul' c f := by funext y; rfl

lemma restrict_mem_RM {I : Type*} [DecidableEq I] (J : Finset I) (r : ℕ) {g : (I → F2) → F2}
    (hg : g ∈ RM r) : restrict J g ∈ RM r := by
  classical
  rcases hg with ⟨c, hc, rfl⟩
  let F : Finset I → Finset {i // i ∉ J} := fun K => (K \ J).subtype (· ∉ J)
  refine ⟨c.mapDomain F, ?_, ?_⟩
  · intro L hL
    have hsub := Finsupp.mapDomain_support (f := F) (s := c)
    have := hsub hL
    rcases Finset.mem_image.1 this with ⟨K, hK, rfl⟩
    have h1 : (F K).card = ((K \ J).filter (· ∉ J)).card := Finset.card_subtype _ _
    have h2 : ((K \ J).filter (· ∉ J)).card ≤ (K \ J).card := Finset.card_filter_le _ _
    have h3 : (K \ J).card ≤ K.card := Finset.card_le_card Finset.sdiff_subset
    exact le_trans (h1.trans_le h2) (le_trans h3 (hc K hK))
  · have hres : restrictLM J (c.sum (fun K a => a • mon K)) =
        c.sum (fun K a => a • restrictLM J (mon K)) := by
      unfold Finsupp.sum
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro K _
      exact map_smul _ _ _
    change restrictLM J (c.sum (fun K a => a • mon K)) = _
    rw [hres, Finsupp.sum_mapDomain_index (h_zero := fun b => by simp) (h_add := fun b m₁ m₂ => by simp [add_smul])]
    apply Finsupp.sum_congr
    intro K _
    exact congrArg (fun h => _ • h) (restrict_mon J K)

end Src.S_mo_101362

namespace Src.S_mo_101362

lemma hammingNorm_of_support_subset_flat {I : Type*} [DecidableEq I] [Fintype I] (J : Finset I)
    {f : (I → F2) → F2} (hf : ∀ x, f x ≠ 0 → ∀ i ∈ J, x i = 1) :
    hammingNorm f = hammingNorm (restrict J f) := by
  classical
  unfold hammingNorm
  rw [← Fintype.card_subtype (p := fun x => f x ≠ 0), ← Fintype.card_subtype (p := fun y => restrict J f y ≠ 0)]
  let F : {x // f x ≠ 0} → {y // restrict J f y ≠ 0} := fun x =>
    ⟨flatEquiv J ⟨x.val, hf x.val x.property⟩, by
      have h := Equiv.symm_apply_apply (flatEquiv J) ⟨x.val, hf x.val x.property⟩
      have hval : ((flatEquiv J).symm (flatEquiv J ⟨x.val, hf x.val x.property⟩)).val = x.val := congrArg Subtype.val h
      simpa [restrict, hval] using x.property⟩
  have hbij : Function.Bijective F := by
    constructor
    · intro x y hxy
      have h1 := congrArg (fun z => (flatEquiv J).symm z.val) hxy
      have h2 : ((flatEquiv J).symm (flatEquiv J ⟨x.val, hf x.val x.property⟩)).val =
          ((flatEquiv J).symm (flatEquiv J ⟨y.val, hf y.val y.property⟩)).val := congrArg Subtype.val h1
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h2
      exact Subtype.ext h2
    · intro y
      refine ⟨⟨(flatEquiv J).symm y.val |>.val, ?_⟩, ?_⟩
      · exact y.property
      · apply Subtype.ext
        exact Equiv.apply_symm_apply (flatEquiv J) y.val
  exact Fintype.card_congr (Equiv.ofBijective F hbij)

lemma hammingNorm_mul_mon {I : Type*} [DecidableEq I] [Fintype I] (J : Finset I) (g : (I → F2) → F2) :
    hammingNorm (g * mon J) = hammingNorm (restrict J g) := by
  classical
  have hres : restrict J (g * mon J) = restrict J g := by
    funext y
    unfold restrict
    change (g ((flatEquiv J).symm y).val * mon J ((flatEquiv J).symm y).val) = g ((flatEquiv J).symm y).val
    have hm : mon J ((flatEquiv J).symm y).val = 1 := by
      unfold mon
      apply Finset.prod_eq_one
      intro i hi
      exact ((flatEquiv J).symm y).property i hi
    rw [hm, mul_one]
  rw [← hres]
  apply hammingNorm_of_support_subset_flat J
  intro x hx i hi
  have hprod : g x * mon J x ≠ 0 := hx
  have hm : mon J x ≠ 0 := by
    intro h
    apply hprod
    simp [h]
  have hxi : x i ≠ 0 := by
    intro h
    apply hm
    unfold mon
    apply Finset.prod_eq_zero hi
    exact h
  exact (by
    have : x i = 1 := by
      have hv := ZMod.val_lt (x i)
      have hv0 : (x i).val ≠ 0 := by intro hh; exact hxi ((ZMod.val_eq_zero _).1 hh)
      have h1 : (x i).val = 1 := by omega
      have := congrArg (fun n : ℕ => (n : F2)) h1
      simpa [ZMod.natCast_zmod_val] using this
    exact this)

end Src.S_mo_101362

namespace Src.S_mo_101362

lemma F2_eq_one_of_ne_zero {a : F2} (h : a ≠ 0) : a = 1 := by
  have hv := ZMod.val_lt a
  have hv0 : a.val ≠ 0 := by intro hh; exact h ((ZMod.val_eq_zero _).1 hh)
  have h1 : a.val = 1 := by omega
  have := congrArg (fun n : ℕ => (n : F2)) h1
  simpa [ZMod.natCast_zmod_val] using this

lemma hammingNorm_mon {I : Type*} [DecidableEq I] [Fintype I] (J : Finset I) :
    hammingNorm (mon J) = 2 ^ (Fintype.card I - J.card) := by
  classical
  have hf : ∀ x, mon J x ≠ 0 → ∀ i ∈ J, x i = 1 := by
    intro x hx i hi
    exact F2_eq_one_of_ne_zero (Finset.prod_ne_zero_iff.1 hx i hi)
  rw [hammingNorm_of_support_subset_flat J hf, restrict_mon]
  have hs : (J \ J).subtype (· ∉ J) = ∅ := by ext i; simp
  rw [hs]
  have hm : mon (∅ : Finset {i // i ∉ J}) = 1 := by funext y; simp [mon]
  rw [hm, hammingNorm_eq_sum_val]
  simp [Fintype.card_subtype_compl, Fintype.card_coe, ZMod.val_one'']

end Src.S_mo_101362

namespace Src.S_mo_101362

lemma weight_div (e r : ℕ) (hr : 1 ≤ r) {I : Type*} [DecidableEq I] [Fintype I]
    (hm : e * r + 1 ≤ Fintype.card I) (c : Finset I →₀ F2) (hc : ∀ J ∈ c.support, J.card ≤ r) :
    2 ^ e ∣ hammingNorm (c.sum (fun J a => a • mon J)) := by
  classical
  induction e generalizing I with
  | zero => simp
  | succ e ih =>
      induction c using Finsupp.induction with
      | zero => simp
      | single_add J a c hJc ha ihc =>
          have ha1 : a = 1 := F2_eq_one_of_ne_zero ha
          have hsum : (Finsupp.single J a + c).sum (fun K b => b • mon K) =
              a • mon J + c.sum (fun K b => b • mon K) := by
            rw [Finsupp.sum_add_index' (h_zero := by intro K; simp) (h_add := by intro K m₁ m₂; simp [add_smul]),
              Finsupp.sum_single_index (by simp)]
          rw [hsum, ha1, one_smul]
          set g := c.sum (fun K b => b • mon K)
          have hJ : J.card ≤ r := hc J (by
            apply Finsupp.mem_support_iff.2
            rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.1 hJc, add_zero]
            exact ha)
          have hc0 : ∀ K ∈ c.support, K.card ≤ r := by
            intro K hK
            apply hc K
            apply Finsupp.mem_support_iff.2
            have hKJ : K ≠ J := by intro h; exact hJc (h ▸ hK)
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hKJ, zero_add]
            exact Finsupp.mem_support_iff.1 hK
          have hgdiv : 2 ^ (e + 1) ∣ hammingNorm g := ihc hc0
          have hgRM : g ∈ RM r := ⟨c, hc0, rfl⟩
          have her : e ≤ e * r := by simpa using Nat.mul_le_mul_left e hr
          have hcardJ : J.card ≤ r := hJ
          have hmul : (e + 1) * r = e * r + r := by ring
          have hmon : 2 ^ (e + 1) ∣ hammingNorm (mon J) := by
            rw [hammingNorm_mon]
            apply pow_dvd_pow
            apply Nat.le_sub_of_add_le
            have := hm
            omega
          have hcard : e * r + 1 ≤ Fintype.card {i // i ∉ J} := by
            rw [Fintype.card_subtype_compl, Fintype.card_coe]
            apply Nat.le_sub_of_add_le
            have := hm
            omega
          have hgrest : restrict J g ∈ RM r := restrict_mem_RM J r hgRM
          obtain ⟨c', hc', heq⟩ := hgrest
          have hprod0 : 2 ^ e ∣ hammingNorm (c'.sum (fun L b => b • mon L)) := ih hcard c' hc'
          have hprod : 2 ^ (e + 1) ∣ 2 * hammingNorm (mon J * g) := by
            rw [mul_comm (mon J) g, hammingNorm_mul_mon J g]
            change 2 ^ (e + 1) ∣ 2 * hammingNorm (restrict J g)
            rw [heq]
            have h2 : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ]; exact mul_comm _ _
            have h := mul_dvd_mul_left 2 hprod0
            rwa [← h2] at h
          have hid := hammingNorm_add_mul (mon J) g
          have hsumdiv : 2 ^ (e + 1) ∣ hammingNorm (mon J) + hammingNorm g := dvd_add hmon hgdiv
          have hid' : 2 ^ (e + 1) ∣ hammingNorm (mon J + g) + 2 * hammingNorm (mon J * g) := by
            rw [hid]
            exact hsumdiv
          have hsub := Nat.dvd_sub hid' hprod
          simpa using hsub

end Src.S_mo_101362

namespace Src.S_mo_101362

lemma F2_mul_self : ∀ a : F2, a * a = a := by decide

lemma mon_mul {I : Type*} [DecidableEq I] (J K : Finset I) : mon J * mon K = mon (J ∪ K) := by
  funext x
  unfold mon
  simp only [Pi.mul_apply]
  have hinter : J ∩ K ⊆ J ∪ K := Finset.inter_subset_union
  let g : I → F2 := fun i => if i ∈ J ∩ K then x i else 1
  have hgsub : ∏ i ∈ J ∩ K, x i = ∏ i ∈ J ∪ K, g i := by
    have h1 : ∏ i ∈ J ∩ K, g i = ∏ i ∈ J ∩ K, x i := by
      apply Finset.prod_congr rfl
      intro i hi
      exact if_pos hi
    have h2 : ∏ i ∈ J ∩ K, g i = ∏ i ∈ J ∪ K, g i := by
      apply Finset.prod_subset hinter
      intro i hi hiK
      exact if_neg hiK
    exact h1.symm.trans h2
  rw [← Finset.prod_union_inter]
  rw [hgsub, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hii : i ∈ J ∩ K
  · dsimp [g]
    rw [if_pos hii]
    exact F2_mul_self (x i)
  · dsimp [g]
    rw [if_neg hii, mul_one]

lemma sum_mon {I : Type*} [DecidableEq I] [Fintype I] (J : Finset I) :
    ∑ x, mon J x = if J = Finset.univ then (1 : F2) else 0 := by
  classical
  have hsum : ∑ x, mon J x = (hammingNorm (mon J) : F2) := by
    rw [hammingNorm_eq_sum_val]
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    exact (ZMod.natCast_zmod_val _).symm
  rw [hsum, hammingNorm_mon]
  by_cases hJ : J = Finset.univ
  · subst hJ
    simp
  · have hlt : J.card < Fintype.card I := by
      have hss : J ⊂ Finset.univ := Finset.ssubset_univ_iff.2 hJ
      simpa using Finset.card_lt_card hss
    have hpos : 0 < Fintype.card I - J.card := Nat.sub_pos_of_lt hlt
    have hzero : ((2 : F2) ^ (Fintype.card I - J.card)) = 0 := by
      have h2 : (2 : F2) = 0 := by decide
      rw [h2]
      exact zero_pow (Nat.ne_of_gt hpos)
    rw [Nat.cast_pow, Nat.cast_ofNat] at *
    simp [hJ, hzero]

end Src.S_mo_101362

namespace Src.S_mo_101362

lemma RM_eq_span {I : Type*} [DecidableEq I] (r : ℕ) :
    RM r = Submodule.span F2 {f | ∃ J : Finset I, J.card ≤ r ∧ f = mon J} := by
  classical
  apply le_antisymm
  · intro f hf
    rcases hf with ⟨c, hc, rfl⟩
    unfold Finsupp.sum
    apply Submodule.sum_mem
    intro J hJ
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨J, hc J hJ, rfl⟩)
  · apply Submodule.span_le.2
    intro f hf
    rcases hf with ⟨J, hJ, rfl⟩
    refine ⟨Finsupp.single J 1, ?_, ?_⟩
    · intro K hK
      have : K = J := by simpa using Finsupp.support_single_subset hK
      simpa [this] using hJ
    · simp

end Src.S_mo_101362

namespace Src.S_mo_101362

lemma hammingNorm_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] {α : Type*} [Zero α] [DecidableEq α]
    (e : ι ≃ κ) (f : κ → α) : hammingNorm (f ∘ e) = hammingNorm f := by
  classical
  unfold hammingNorm
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i _ j _ h
    exact e.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨e.symm j, by simp [hj], e.apply_symm_apply j⟩

abbrev Rest {I : Type*} (i : I) := {j // j ≠ i}

instance {I : Type*} [Fintype I] [DecidableEq I] (i : I) : Fintype (Rest i) := by
  unfold Rest
  infer_instance

def splitEquiv {I : Type*} [DecidableEq I] (i : I) : (F2 × (Rest i → F2)) ≃ (I → F2) :=
  (Equiv.funSplitAt i F2).symm

def splitPoint {I : Type*} [DecidableEq I] (i : I) (b : F2) (y : Rest i → F2) : I → F2 :=
  splitEquiv i (b, y)

lemma splitPoint_apply_self {I : Type*} [DecidableEq I] (i : I) (b : F2) (y : Rest i → F2) :
    splitPoint i b y i = b := by
  simp [splitPoint, splitEquiv]

lemma splitPoint_apply_ne {I : Type*} [DecidableEq I] (i : I) (b : F2) (y : Rest i → F2)
    {j : I} (h : j ≠ i) : splitPoint i b y j = y ⟨j, h⟩ := by
  simp [splitPoint, splitEquiv, h]

lemma splitPoint_eq_splitEquiv {I : Type*} [DecidableEq I] (i : I) (b : F2) (y : Rest i → F2) :
    splitPoint i b y = splitEquiv i (b, y) := rfl

end Src.S_mo_101362

namespace Src.S_mo_101362

lemma prod_splitPoint_erase {I : Type*} [DecidableEq I] (i : I) (b : F2) (y : Rest i → F2)
    (J : Finset I) :
    ∏ x ∈ J.erase i, splitPoint i b y x = mon ((J.erase i).subtype (· ≠ i)) y := by
  classical
  unfold mon
  have hmem : ∀ x ∈ J.erase i, x ≠ i := fun x hx => (Finset.mem_erase.1 hx).1
  conv_lhs => rw [← Finset.subtype_map_of_mem (p := fun x => x ≠ i) (s := J.erase i) hmem]
  rw [Finset.prod_subtype_map_embedding]
  intro x hx
  exact splitPoint_apply_ne i b y x.property

lemma mon_splitPoint {I : Type*} [DecidableEq I] (i : I) (b : F2) (y : Rest i → F2)
    (J : Finset I) :
    mon J (splitPoint i b y) = (if i ∈ J then b else 1) * mon ((J.erase i).subtype (· ≠ i)) y := by
  classical
  unfold mon
  by_cases hi : i ∈ J
  · rw [if_pos hi, ← Finset.mul_prod_erase J (splitPoint i b y) hi, splitPoint_apply_self,
      prod_splitPoint_erase i b y J]
    dsimp [mon]
  · rw [if_neg hi, one_mul, Finset.erase_eq_of_notMem hi]
    have hmem : ∀ x ∈ J, x ≠ i := fun x hx => by
      intro hxi
      exact hi (hxi ▸ hx)
    conv_lhs => rw [← Finset.subtype_map_of_mem (p := fun x => x ≠ i) (s := J) hmem]
    rw [Finset.prod_subtype_map_embedding]
    intro x hx
    exact splitPoint_apply_ne i b y x.property

end Src.S_mo_101362

namespace Src.S_mo_101362

def splitRestrictLM {I : Type*} [DecidableEq I] (i : I) (b : F2) :
    ((I → F2) → F2) →ₗ[F2] ((Rest i → F2) → F2) where
  toFun f y := f (splitPoint i b y)
  map_add' f g := by funext y; rfl
  map_smul' c f := by funext y; rfl

lemma splitRestrictLM_mon {I : Type*} [DecidableEq I] (i : I) (b : F2) (J : Finset I) :
    splitRestrictLM i b (mon J) = (if i ∈ J then b else 1) • mon ((J.erase i).subtype (· ≠ i)) := by
  funext y
  exact mon_splitPoint i b y J

lemma splitRestrictLM_mem_RM {I : Type*} [DecidableEq I] (i : I) (b : F2) {s : ℕ}
    {f : (I → F2) → F2} (hf : f ∈ RM s) : splitRestrictLM i b f ∈ RM s := by
  classical
  rw [RM_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
      rcases hf with ⟨J, hJ, rfl⟩
      rw [splitRestrictLM_mon, RM_eq_span]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      refine ⟨(J.erase i).subtype (· ≠ i), ?_, rfl⟩
      have h1 : ((J.erase i).subtype (· ≠ i)).card = ((J.erase i).filter (· ≠ i)).card :=
        Finset.card_subtype _ _
      have h2 : ((J.erase i).filter (· ≠ i)).card ≤ (J.erase i).card := Finset.card_filter_le _ _
      have h3 : (J.erase i).card ≤ J.card := Finset.card_erase_le
      exact le_trans (h1.trans_le h2) (le_trans h3 hJ)
  | zero => simp
  | add f g _ _ hf hg =>
      rw [map_add]
      exact add_mem hf hg
  | smul a f _ hf =>
      rw [map_smul]
      exact Submodule.smul_mem _ _ hf

def Δ' {I : Type*} [DecidableEq I] (i : I) (f : (I → F2) → F2) : (Rest i → F2) → F2 :=
  splitRestrictLM i 0 f + splitRestrictLM i 1 f

lemma Δ'_mon {I : Type*} [DecidableEq I] (i : I) (J : Finset I) :
    Δ' i (mon J) = if i ∈ J then mon ((J.erase i).subtype (· ≠ i)) else 0 := by
  classical
  funext y
  change mon J (splitPoint i 0 y) + mon J (splitPoint i 1 y) =
    (if i ∈ J then mon ((J.erase i).subtype (· ≠ i)) else 0) y
  rw [mon_splitPoint, mon_splitPoint]
  by_cases hi : i ∈ J
  · rw [if_pos hi, if_pos hi, if_pos hi]
    simp
  · rw [if_neg hi, if_neg hi, if_neg hi]
    simpa using CharTwo.add_self_eq_zero (mon ((J.erase i).subtype (· ≠ i)) y)

lemma Δ'_mem_RM {I : Type*} [DecidableEq I] (i : I) {s : ℕ} {f : (I → F2) → F2}
    (hf : f ∈ RM s) : Δ' i f ∈ RM (s - 1) := by
  classical
  rw [RM_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
      rcases hf with ⟨J, hJ, rfl⟩
      rw [Δ'_mon]
      by_cases hi : i ∈ J
      · rw [if_pos hi, RM_eq_span]
        apply Submodule.subset_span
        refine ⟨(J.erase i).subtype (· ≠ i), ?_, rfl⟩
        have h1 : ((J.erase i).subtype (· ≠ i)).card = ((J.erase i).filter (· ≠ i)).card :=
          Finset.card_subtype _ _
        have h2 : ((J.erase i).filter (· ≠ i)).card ≤ (J.erase i).card := Finset.card_filter_le _ _
        have h3 : (J.erase i).card = J.card - 1 := Finset.card_erase_of_mem hi
        omega
      · rw [if_neg hi]
        exact zero_mem _
  | zero =>
      simp [Δ']
  | add f g _ _ hf hg =>
      have h : Δ' i (f + g) = Δ' i f + Δ' i g := by
        unfold Δ'
        rw [map_add, map_add]
        exact add_add_add_comm _ _ _ _
      rw [h]
      exact add_mem hf hg
  | smul a f _ hf =>
      have h : Δ' i (a • f) = a • Δ' i f := by
        unfold Δ'
        rw [map_smul, map_smul]
        exact (smul_add _ _ _).symm
      rw [h]
      exact Submodule.smul_mem _ _ hf

end Src.S_mo_101362

namespace Src.S_mo_101362

lemma hammingNorm_Δ'_le {I : Type*} [DecidableEq I] [Fintype I] (i : I)
    (f : (I → F2) → F2) : hammingNorm (Δ' i f) ≤ hammingNorm f := by
  classical
  let F : {y // Δ' i f y ≠ 0} → {x // f x ≠ 0} := fun y =>
    ⟨splitPoint i (if f (splitPoint i 0 y.val) ≠ 0 then 0 else 1) y.val, by
      by_cases h : f (splitPoint i 0 y.val) ≠ 0
      · simpa [h] using h
      · have h0 : f (splitPoint i 0 y.val) = 0 := by
          by_contra hh
          exact h hh
        have h1 : f (splitPoint i 1 y.val) ≠ 0 := by
          intro h1
          apply y.property
          change f (splitPoint i 0 y.val) + f (splitPoint i 1 y.val) = 0
          rw [h0, h1, add_zero]
        simpa [h] using h1⟩
  have hF : Function.Injective F := by
    intro y z hEq
    have hval : splitPoint i (if f (splitPoint i 0 y.val) ≠ 0 then 0 else 1) y.val =
        splitPoint i (if f (splitPoint i 0 z.val) ≠ 0 then 0 else 1) z.val :=
      congrArg Subtype.val hEq
    apply Subtype.ext
    funext j
    have hj := congrFun hval j.val
    rw [splitPoint_apply_ne i _ _ j.property, splitPoint_apply_ne i _ _ j.property] at hj
    exact hj
  unfold hammingNorm
  rw [← Fintype.card_subtype (p := fun y => Δ' i f y ≠ 0),
    ← Fintype.card_subtype (p := fun x => f x ≠ 0)]
  exact Fintype.card_le_of_injective F hF

end Src.S_mo_101362

namespace Src.S_mo_101362

lemma F2_add_eq_zero_iff : ∀ a b : F2, a + b = 0 ↔ a = b := by decide

lemma hammingNorm_eq_two_mul_of_Δ'_eq_zero {I : Type*} [DecidableEq I] [Fintype I] (i : I)
    (f : (I → F2) → F2) (h : Δ' i f = 0) :
    hammingNorm f = 2 * hammingNorm (splitRestrictLM i 1 f) := by
  classical
  have hg : splitRestrictLM i 0 f = splitRestrictLM i 1 f := by
    funext y
    have hy := congrFun h y
    exact (F2_add_eq_zero_iff _ _).1 hy
  have hre : ∑ x, (f x).val = ∑ p : F2 × (Rest i → F2), (f (splitEquiv i p)).val := by
    symm
    exact Equiv.sum_comp (splitEquiv i) (fun x => (f x).val)
  have hsum : ∀ y : Rest i → F2, ∑ b : F2, (f (splitPoint i b y)).val =
      2 * (f (splitPoint i 1 y)).val := by
    intro y
    have huniv : (Finset.univ : Finset F2) = {0, 1} := by decide
    have hy : f (splitPoint i 0 y) = f (splitPoint i 1 y) := by
      have := congrFun hg y
      exact this
    rw [huniv]
    simp [hy]
    ring
  rw [hammingNorm_eq_sum_val, hammingNorm_eq_sum_val, hre, Fintype.sum_prod_type_right]
  change (∑ y : Rest i → F2, ∑ b : F2, (f (splitPoint i b y)).val) =
    2 * ∑ y : Rest i → F2, (f (splitPoint i 1 y)).val
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact hsum y

end Src.S_mo_101362

namespace Src.S_mo_101362

lemma F2_eq_zero_or_one : ∀ a : F2, a = 0 ∨ a = 1 := by decide

lemma Δ'_eq_zero_of_mem_RM_zero {I : Type*} [DecidableEq I] (i : I) {f : (I → F2) → F2}
    (hf : f ∈ RM 0) : Δ' i f = 0 := by
  classical
  rw [RM_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
      rcases hf with ⟨J, hJ, rfl⟩
      have hJ0 : J = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hJ)
      subst hJ0
      simp [Δ'_mon]
  | zero =>
      simp [Δ']
  | add f g _ _ hf hg =>
      have h : Δ' i (f + g) = Δ' i f + Δ' i g := by
        unfold Δ'
        rw [map_add, map_add]
        exact add_add_add_comm _ _ _ _
      rw [h, hf, hg, add_zero]
  | smul a f _ hf =>
      have h : Δ' i (a • f) = a • Δ' i f := by
        unfold Δ'
        rw [map_smul, map_smul]
        exact (smul_add _ _ _).symm
      rw [h, hf, smul_zero]

lemma RM_weight_lower {I : Type*} [DecidableEq I] [Fintype I] {s : ℕ} {f : (I → F2) → F2}
    (hs : s ≤ Fintype.card I) (hf : f ∈ RM s) (hne : f ≠ 0) :
    2 ^ (Fintype.card I - s) ≤ hammingNorm f := by
  classical
  induction hcard : Fintype.card I generalizing I s f with
  | zero =>
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero (hcard ▸ hs)
      rw [hs0]
      exact hammingNorm_pos_iff.2 hne
  | succ n ih =>
      have hcardI : Fintype.card I = n + 1 := hcard
      have hpos : 0 < Fintype.card I := by omega
      obtain ⟨i⟩ := Fintype.card_pos_iff.1 hpos
      have hrest : Fintype.card (Rest i) = n := by
        unfold Rest
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        omega
      by_cases hΔ : Δ' i f = 0
      · have hwt := hammingNorm_eq_two_mul_of_Δ'_eq_zero i f hΔ
        have hgmem : splitRestrictLM i 1 f ∈ RM s := splitRestrictLM_mem_RM i 1 hf
        have hgne : splitRestrictLM i 1 f ≠ 0 := by
          intro hg
          apply hne
          have hsr0 : splitRestrictLM i 0 f = 0 := by
            have hsr : splitRestrictLM i 0 f + splitRestrictLM i 1 f = 0 := hΔ
            rwa [hg, add_zero] at hsr
          funext x
          obtain ⟨p, rfl⟩ := (splitEquiv i).surjective x
          rcases p with ⟨b, y⟩
          change f (splitPoint i b y) = 0
          have hb : b = 0 ∨ b = 1 := F2_eq_zero_or_one b
          rcases hb with rfl | rfl
          · exact congrFun hsr0 y
          · exact congrFun hg y
        by_cases hslt : s ≤ n
        · have hslt' : s ≤ Fintype.card (Rest i) := by rwa [hrest]
          have hbound := ih (I := Rest i) (s := s) (f := splitRestrictLM i 1 f) hslt' hgmem hgne hrest
          have hexp : n + 1 - s = (n - s) + 1 := by omega
          have hpow : 2 ^ (n - s + 1) = 2 * 2 ^ (n - s) := by rw [pow_succ]; ring
          rw [hwt, hexp, hpow]
          exact Nat.mul_le_mul_left 2 hbound
        · have hseq : s = n + 1 := by omega
          have hsub : n + 1 - (n + 1) = 0 := Nat.sub_self _
          rw [hseq, hsub, pow_zero]
          exact hammingNorm_pos_iff.2 hne
      · have hs1 : 1 ≤ s := by
          by_contra hs0
          have hs00 : s = 0 := by omega
          exact hΔ (Δ'_eq_zero_of_mem_RM_zero i (hs00 ▸ hf))
        have hmem := Δ'_mem_RM i hf
        have hsle : s - 1 ≤ n := by omega
        have hsle' : s - 1 ≤ Fintype.card (Rest i) := by rwa [hrest]
        have hbound := ih (I := Rest i) (s := s - 1) (f := Δ' i f) hsle' hmem hΔ hrest
        have hexp : n - (s - 1) = n + 1 - s := by omega
        rw [hexp] at hbound
        have hwt := hammingNorm_Δ'_le i f
        exact le_trans hbound hwt

end Src.S_mo_101362

namespace Src.S_mo_101362

lemma dot_mon {I : Type*} [DecidableEq I] [Fintype I] (K J : Finset I) :
    Matrix.toBilin' (1 : Matrix (I → F2) (I → F2) F2) (mon K) (mon J) = ∑ x, mon (K ∪ J) x := by
  classical
  rw [Matrix.toBilin'_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single x]
  · have hm := congrFun (mon_mul K J) x
    simp only [Pi.mul_apply] at hm
    simp [Matrix.one_apply_eq, hm]
  · intro y _ hy
    simp [Matrix.one_apply_ne' hy]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

lemma RM_le_orthogonal_RM {I : Type*} [DecidableEq I] [Fintype I] {r s : ℕ}
    (h : r + s < Fintype.card I) :
    RM r ≤ LinearMap.BilinForm.orthogonal
      (Matrix.toBilin' (1 : Matrix (I → F2) (I → F2) F2)) (RM s) := by
  classical
  rw [RM_eq_span, RM_eq_span]
  apply Submodule.span_le.2
  rintro f ⟨J, hJ, rfl⟩
  intro g hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
      rcases hg with ⟨K, hK, rfl⟩
      rw [dot_mon, sum_mon]
      have hcard : (K ∪ J).card < Fintype.card I := by
        have hle := Finset.card_union_le K J
        omega
      have hne : K ∪ J ≠ Finset.univ := by
        intro hu
        rw [hu, Finset.card_univ] at hcard
        exact lt_irrefl _ hcard
      simp [hne]
  | zero =>
      rw [map_zero, LinearMap.zero_apply]
  | add g h _ _ hg hh =>
      rw [map_add, LinearMap.add_apply, hg, hh, add_zero]
  | smul a g _ hg =>
      rw [map_smul, LinearMap.smul_apply, hg, smul_zero]

end Src.S_mo_101362

namespace Src.S_mo_101362

lemma toBilin'_one_nondegenerate {Q : Type*} [Fintype Q] [DecidableEq Q] :
    (Matrix.toBilin' (1 : Matrix Q Q F2)).Nondegenerate := by
  apply LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero'
  simp

lemma toBilin'_one_isRefl {Q : Type*} [Fintype Q] [DecidableEq Q] :
    (Matrix.toBilin' (1 : Matrix Q Q F2)).IsRefl :=
  (Matrix.isSymm_toBilin'_iff_isSymm.2 Matrix.isSymm_one).isRefl

lemma finrank_functions {I : Type*} [Fintype I] [DecidableEq I] :
    Module.finrank F2 ((I → F2) → F2) = 2 ^ Fintype.card I := by
  rw [Module.finrank_pi, Fintype.card_fun]
  simp

def ind {I : Type*} [DecidableEq I] (K : Finset I) : I → F2 := fun i => if i ∈ K then 1 else 0

lemma mon_ind {I : Type*} [DecidableEq I] (J K : Finset I) :
    mon J (ind K) = if J ⊆ K then 1 else 0 := by
  classical
  unfold mon ind
  by_cases h : J ⊆ K
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro i hi
    simp [h hi]
  · rw [if_neg h]
    obtain ⟨i, hiJ, hiK⟩ := Finset.not_subset.1 h
    exact Finset.prod_eq_zero hiJ (by simp [hiK])

lemma mon_linearIndependent {I : Type*} [DecidableEq I] [Fintype I] :
    LinearIndependent F2 (fun J : Finset I => mon J) := by
  classical
  rw [linearIndependent_iff]
  intro c hc
  by_contra hne
  obtain ⟨K, hKmin⟩ := Finset.exists_minimal (Finsupp.support_nonempty_iff.2 hne)
  rcases hKmin with ⟨hKmem, hKmin⟩
  rw [Finsupp.linearCombination_apply] at hc
  have hev := congrFun hc (ind K)
  simp only [Pi.zero_apply] at hev
  have hsum : (c.sum (fun J a => a • mon J)) (ind K) = c K := by
    unfold Finsupp.sum
    rw [Finset.sum_apply]
    have hterm : ∀ J ∈ c.support, (c J • mon J) (ind K) =
        c J * (if J ⊆ K then (1 : F2) else 0) := by
      intro J _
      rw [Pi.smul_apply, smul_eq_mul, mon_ind]
    rw [Finset.sum_congr rfl hterm]
    have hKsub : K ⊆ K := Finset.Subset.refl K
    have hif : (if K ⊆ K then (1 : F2) else 0) = 1 := if_pos hKsub
    conv_rhs => rw [← mul_one (c K), ← hif]
    apply Finset.sum_eq_single K
    · intro J hJmem hJK
      by_cases hsub : J ⊆ K
      · have hKleJ : K ⊆ J := hKmin hJmem hsub
        exact absurd (Finset.Subset.antisymm hsub hKleJ) hJK
      · simp [hsub]
    · intro hKnot
      exact absurd hKmem hKnot
  rw [hsum] at hev
  exact (Finsupp.mem_support_iff.1 hKmem) hev

end Src.S_mo_101362

namespace Src.S_mo_101362

lemma finrank_RM {I : Type*} [DecidableEq I] [Fintype I] (r : ℕ) :
    Module.finrank F2 (RM (I := I) r) = Fintype.card {J : Finset I // J.card ≤ r} := by
  classical
  rw [RM_eq_span]
  have hset : {f | ∃ J : Finset I, J.card ≤ r ∧ f = mon J} =
      Set.range (fun J : {J : Finset I // J.card ≤ r} => mon J.val) := by
    ext f
    constructor
    · rintro ⟨J, hJ, rfl⟩
      exact ⟨⟨J, hJ⟩, rfl⟩
    · rintro ⟨J, rfl⟩
      exact ⟨J.val, J.property, rfl⟩
  rw [hset]
  exact finrank_span_eq_card
    ((mon_linearIndependent (I := I)).comp
      (fun J : {J : Finset I // J.card ≤ r} => J.val) Subtype.val_injective)

lemma card_subtype_card_le_add {I : Type*} [DecidableEq I] [Fintype I] {r : ℕ}
    (hr : r < Fintype.card I) :
    Fintype.card {J : Finset I // J.card ≤ r} +
      Fintype.card {J : Finset I // J.card ≤ Fintype.card I - r - 1} =
        2 ^ Fintype.card I := by
  classical
  let complEquiv : {J : Finset I // J.card ≤ Fintype.card I - r - 1} ≃
      {J : Finset I // ¬ J.card ≤ r} := {
    toFun := fun J => ⟨J.valᶜ, by
      have hcard := Finset.card_compl J.val
      have hJ := J.property
      omega⟩
    invFun := fun J => ⟨J.valᶜ, by
      have hcard := Finset.card_compl J.val
      have hJ := J.property
      omega⟩
    left_inv := fun J => Subtype.ext (compl_compl J.val)
    right_inv := fun J => Subtype.ext (compl_compl J.val)
  }
  have hcardcompl : Fintype.card {J : Finset I // ¬ J.card ≤ r} =
      Fintype.card (Finset I) - Fintype.card {J : Finset I // J.card ≤ r} :=
    Fintype.card_subtype_compl _
  have hfinset : Fintype.card (Finset I) = 2 ^ Fintype.card I := Fintype.card_finset
  have hle : Fintype.card {J : Finset I // J.card ≤ r} ≤ Fintype.card (Finset I) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hcong := Fintype.card_congr complEquiv
  omega

end Src.S_mo_101362

namespace Src.S_mo_101362

lemma RM_dual {I : Type*} [DecidableEq I] [Fintype I] {r : ℕ} (hr : r < Fintype.card I) :
    LinearMap.BilinForm.orthogonal
      (Matrix.toBilin' (1 : Matrix (I → F2) (I → F2) F2)) (RM r) =
        RM (Fintype.card I - r - 1) := by
  classical
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · apply RM_le_orthogonal_RM
    omega
  · rw [LinearMap.BilinForm.finrank_orthogonal toBilin'_one_nondegenerate,
      finrank_functions, finrank_RM, finrank_RM]
    have hcard := card_subtype_card_le_add hr
    omega

end Src.S_mo_101362

namespace Src.S_mo_101362

lemma toBilin'_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (f g : ι → F2) :
    Matrix.toBilin' (1 : Matrix ι ι F2) f g = ∑ i, f i * g i := by
  classical
  rw [Matrix.toBilin'_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply_eq]
  · intro j _ hj
    simp [Matrix.one_apply_ne' hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

def wA (d : ℕ) : Fin (2 * d + 1) → F2 := fun i => if i.val < d then 1 else 0

lemma hammingNorm_wA (d : ℕ) : hammingNorm (wA d) = d := by
  classical
  unfold hammingNorm wA
  have hfilter : (Finset.univ.filter (fun i : Fin (2 * d + 1) =>
      (if i.val < d then (1 : F2) else 0) ≠ 0)) =
      Finset.univ.filter (fun i : Fin (2 * d + 1) => i.val < d) := by
    apply Finset.filter_congr
    intro i _
    by_cases h : i.val < d <;> simp [h]
  rw [hfilter, ← Fintype.card_subtype (p := fun i : Fin (2 * d + 1) => i.val < d)]
  calc
    Fintype.card {i : Fin (2 * d + 1) // i.val < d} = Fintype.card (Fin d) := by
      apply Fintype.card_congr
      exact {
        toFun := fun i => ⟨i.val.val, i.property⟩
        invFun := fun j => ⟨⟨j.val, by omega⟩, by simpa using j.isLt⟩
        left_inv := fun i => by apply Subtype.ext; apply Fin.ext; rfl
        right_inv := fun j => by apply Fin.ext; rfl
      }
    _ = d := Fintype.card_fin d

def Acode (d : ℕ) : Submodule F2 (Fin (2 * d + 1) → F2) :=
  LinearMap.BilinForm.orthogonal (Matrix.toBilin' (1 : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) F2))
    (Submodule.span F2 {wA d})

lemma dualCode_Acode (d : ℕ) :
    dualCode (Acode d) = Submodule.span F2 {wA d} := by
  unfold dualCode Acode
  exact LinearMap.BilinForm.orthogonal_orthogonal toBilin'_one_nondegenerate toBilin'_one_isRefl _

lemma Acode_dual_distance (d : ℕ) (hd : 0 < d) :
    (∀ y ∈ dualCode (Acode d), y ≠ 0 → d ≤ hammingNorm y) ∧
      ∃ y ∈ dualCode (Acode d), y ≠ 0 ∧ hammingNorm y = d := by
  constructor
  · intro y hy hyne
    rw [dualCode_Acode, Submodule.mem_span_singleton] at hy
    obtain ⟨a, rfl⟩ := hy
    have ha : a ≠ 0 := by
      intro ha
      apply hyne
      simp [ha]
    have ha1 : a = 1 := F2_eq_one_of_ne_zero ha
    subst ha1
    rw [one_smul, hammingNorm_wA]
  · refine ⟨wA d, ?_, ?_, hammingNorm_wA d⟩
    · rw [dualCode_Acode]
      exact Submodule.subset_span (by simp)
    · intro h
      have := congrFun h ⟨0, by omega⟩
      simp [wA, hd] at this

end Src.S_mo_101362

namespace Src.S_mo_101362

def resQ {Q : Type*} [DecidableEq Q] (P : Finset Q) : (Q → F2) →ₗ[F2] ({x // x ∉ P} → F2) where
  toFun f x := f x.val
  map_add' f g := by funext x; rfl
  map_smul' c f := by funext x; rfl

def extQ {Q : Type*} [DecidableEq Q] (P : Finset Q) : ({x // x ∉ P} → F2) →ₗ[F2] (Q → F2) where
  toFun c x := if h : x ∈ P then 0 else c ⟨x, h⟩
  map_add' f g := by
    funext x
    by_cases h : x ∈ P <;> simp [h]
  map_smul' a f := by
    funext x
    by_cases h : x ∈ P <;> simp [h]

lemma resQ_extQ {Q : Type*} [DecidableEq Q] (P : Finset Q) (c : {x // x ∉ P} → F2) :
    resQ P (extQ P c) = c := by
  funext x
  simp [resQ, extQ, x.property]

lemma extQ_vanish {Q : Type*} [DecidableEq Q] (P : Finset Q) (c : {x // x ∉ P} → F2) :
    ∀ p ∈ P, extQ P c p = 0 := by
  intro p hp
  simp [extQ, hp]

lemma dot_ext_res {Q : Type*} [Fintype Q] [DecidableEq Q] (P : Finset Q)
    (h : Q → F2) (c : {x // x ∉ P} → F2) :
    Matrix.toBilin' (1 : Matrix Q Q F2) h (extQ P c) =
      Matrix.toBilin' (1 : Matrix {x // x ∉ P} {x // x ∉ P} F2) (resQ P h) c := by
  classical
  rw [toBilin'_one_apply, toBilin'_one_apply]
  have hsum := Fintype.sum_subtype_add_sum_subtype (fun x => x ∉ P) (fun x => h x * extQ P c x)
  rw [← hsum]
  have hz : ∑ i : {x // ¬ x ∉ P}, h i.val * extQ P c i.val = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : i.val ∈ P := by simpa using i.property
    simp [extQ, hi]
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  simp [resQ, extQ, i.property]

lemma hammingNorm_resQ_eq_of_vanish {Q : Type*} [Fintype Q] [DecidableEq Q] (P : Finset Q)
    {f : Q → F2} (hf : ∀ p ∈ P, f p = 0) :
    hammingNorm (resQ P f) = hammingNorm f := by
  classical
  unfold hammingNorm
  rw [← Fintype.card_subtype (p := fun x : {x // x ∉ P} => resQ P f x ≠ 0),
    ← Fintype.card_subtype (p := fun x : Q => f x ≠ 0)]
  apply Fintype.card_congr
  exact {
    toFun := fun x => ⟨x.val.val, x.property⟩
    invFun := fun x => ⟨⟨x.val, by
      intro hxP
      exact x.property (hf x.val hxP)⟩, x.property⟩
    left_inv := fun x => by apply Subtype.ext; apply Subtype.ext; rfl
    right_inv := fun x => by apply Subtype.ext; rfl
  }

lemma hammingNorm_resQ_ge {Q : Type*} [Fintype Q] [DecidableEq Q] (P : Finset Q) (f : Q → F2) :
    hammingNorm f ≤ hammingNorm (resQ P f) + P.card := by
  classical
  rw [hammingNorm_eq_sum_val, hammingNorm_eq_sum_val]
  have hsplit := Finset.sum_add_sum_compl P (fun x => (f x).val)
  have hres : ∑ x : {x // x ∉ P}, (f x.val).val = ∑ x ∈ Pᶜ, (f x).val := by
    symm
    apply Finset.sum_subtype
    intro x
    simp
  have hP : ∑ x ∈ P, (f x).val ≤ P.card := by
    calc
      ∑ x ∈ P, (f x).val ≤ ∑ x ∈ P, 1 := by
        apply Finset.sum_le_sum
        intro x _
        exact Nat.le_of_lt_succ (ZMod.val_lt (f x))
      _ = P.card := by simp
  change (∑ x, (f x).val) ≤ (∑ x : {x // x ∉ P}, (f x.val).val) + P.card
  omega

end Src.S_mo_101362

namespace Src.S_mo_101362

def Bcode {I : Type*} [DecidableEq I] [Fintype I] (r s : ℕ) (P : Finset (I → F2)) :
    Submodule F2 ({x // x ∉ P} → F2) :=
  LinearMap.BilinForm.orthogonal
    (Matrix.toBilin' (1 : Matrix {x // x ∉ P} {x // x ∉ P} F2)) ((RM s).map (resQ P))

lemma Bcode_dual {I : Type*} [DecidableEq I] [Fintype I] (r s : ℕ) (P : Finset (I → F2)) :
    LinearMap.BilinForm.orthogonal
      (Matrix.toBilin' (1 : Matrix {x // x ∉ P} {x // x ∉ P} F2)) (Bcode r s P) =
        (RM s).map (resQ P) := by
  unfold Bcode
  exact LinearMap.BilinForm.orthogonal_orthogonal toBilin'_one_nondegenerate toBilin'_one_isRefl _

lemma Bcode_weight {I : Type*} [DecidableEq I] [Fintype I] {r s : ℕ} (hr1 : 1 ≤ r)
    (hm : 3 * r + 1 ≤ Fintype.card I) (hs : s = Fintype.card I - r - 1) (P : Finset (I → F2))
    {c : {x // x ∉ P} → F2} (hc : c ∈ Bcode r s P) : 8 ∣ hammingNorm c := by
  classical
  have hslt : s < Fintype.card I := by omega
  have hdual := RM_dual (I := I) (r := s) hslt
  have hsr : Fintype.card I - s - 1 = r := by omega
  rw [hsr] at hdual
  have hext : extQ P c ∈ RM r := by
    rw [← hdual]
    intro h hh
    rw [dot_ext_res]
    exact hc (resQ P h) ⟨h, hh, rfl⟩
  obtain ⟨c', hc', heq⟩ := hext
  have hdiv := weight_div 3 r hr1 hm c' hc'
  have hwt := hammingNorm_resQ_eq_of_vanish P (extQ_vanish P c)
  rw [resQ_extQ] at hwt
  rw [hwt, heq]
  exact hdiv

lemma Bcode_dual_lower {I : Type*} [DecidableEq I] [Fintype I] {r s d : ℕ}
    (hr : r < Fintype.card I) (hs : s = Fintype.card I - r - 1) (P : Finset (I → F2))
    (hdle : d + P.card ≤ 2 ^ (Fintype.card I - s)) :
    ∀ y ∈ LinearMap.BilinForm.orthogonal
      (Matrix.toBilin' (1 : Matrix {x // x ∉ P} {x // x ∉ P} F2)) (Bcode r s P),
        y ≠ 0 → d ≤ hammingNorm y := by
  intro y hy hyne
  rw [Bcode_dual] at hy
  obtain ⟨h, hh, rfl⟩ := hy
  have hH : h ≠ 0 := by
    intro hh0
    apply hyne
    simp [hh0]
  have hlow := RM_weight_lower (s := s) (f := h) (by omega) hh hH
  have hres := hammingNorm_resQ_ge P h
  omega

end Src.S_mo_101362

namespace Src.S_mo_101362

def tensorVec {ι κ : Type*} (a : ι → F2) (b : κ → F2) : ι × κ → F2 :=
  fun p => a p.1 * b p.2

def tensorCode {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Submodule F2 (ι → F2)) (B : Submodule F2 (κ → F2)) :
    Submodule F2 ((ι × κ) → F2) :=
  Submodule.span F2 {v | ∃ a ∈ A, ∃ b ∈ B, v = tensorVec a b}

def Wb {ι κ : Type*} [Fintype κ] (b : κ → F2) (W : ι × κ → F2) : ι → F2 :=
  fun i => ∑ j, b j * W (i, j)

lemma hammingNorm_eq_sum_rows {ι κ : Type*} [Fintype ι] [Fintype κ] (v : ι × κ → F2) :
    hammingNorm v = ∑ i, hammingNorm (fun j => v (i, j)) := by
  rw [hammingNorm_eq_sum_val, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [hammingNorm_eq_sum_val]

lemma tensor_rows_mem {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Submodule F2 (ι → F2)} {B : Submodule F2 (κ → F2)}
    {v : ι × κ → F2} (hv : v ∈ tensorCode A B) (i : ι) :
    (fun j => v (i, j)) ∈ B := by
  unfold tensorCode at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      exact B.smul_mem (a i) hb
  | zero => exact B.zero_mem
  | add x y hx hy ihx ihy => exact B.add_mem ihx ihy
  | smul a x hx ih => exact B.smul_mem a ih

lemma tensor_weight_dvd {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Submodule F2 (ι → F2)} {B : Submodule F2 (κ → F2)}
    (hB : ∀ b ∈ B, 8 ∣ hammingNorm b)
    {v : ι × κ → F2} (hv : v ∈ tensorCode A B) : 8 ∣ hammingNorm v := by
  rw [hammingNorm_eq_sum_rows]
  apply Finset.dvd_sum
  intro i _
  exact hB _ (tensor_rows_mem hv i)

lemma hammingNorm_row_le {ι κ : Type*} [Fintype ι] [Fintype κ] (v : ι × κ → F2) (i : ι) :
    hammingNorm (fun j => v (i, j)) ≤ hammingNorm v := by
  rw [hammingNorm_eq_sum_val, hammingNorm_eq_sum_val, Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun i => ∑ j, (v (i, j)).val)
    (fun x _ => Nat.zero_le _) (Finset.mem_univ i)

lemma hammingNorm_Wb_le {ι κ : Type*} [Fintype ι] [Fintype κ] (b : κ → F2) (W : ι × κ → F2) :
    hammingNorm (Wb b W) ≤ hammingNorm W := by
  rw [hammingNorm_eq_sum_val, hammingNorm_eq_sum_val, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  by_cases h0 : Wb b W i = 0
  · simp [h0]
  · have hv1 : (Wb b W i).val = 1 := by
      have hlt := ZMod.val_lt (Wb b W i)
      have hne : (Wb b W i).val ≠ 0 := by
        intro h
        exact h0 ((ZMod.val_eq_zero _).1 h)
      omega
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (f := fun j => b j * W (i, j)) (s := Finset.univ) (by simpa [Wb] using h0)
    have hWj : W (i, j) ≠ 0 := by
      intro h
      exact hj (by simp [h])
    have hW1 : 1 ≤ (W (i, j)).val := by
      have hlt := ZMod.val_lt (W (i, j))
      have hne : (W (i, j)).val ≠ 0 := by
        intro h
        exact hWj ((ZMod.val_eq_zero _).1 h)
      omega
    have hsingle : (W (i, j)).val ≤ ∑ j, (W (i, j)).val :=
      Finset.single_le_sum (f := fun j => (W (i, j)).val)
        (fun x _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

end Src.S_mo_101362

namespace Src.S_mo_101362

lemma dot_Wb {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (a : ι → F2) (b : κ → F2) (W : ι × κ → F2) :
    Matrix.toBilin' (1 : Matrix ι ι F2) a (Wb b W) =
      Matrix.toBilin' (1 : Matrix (ι × κ) (ι × κ) F2) (tensorVec a b) W := by
  rw [toBilin'_one_apply, toBilin'_one_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Wb, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [tensorVec, mul_assoc]

lemma Wb_tensorVec {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : κ → F2) (y : ι → F2) (δ : κ → F2) :
    Wb b (tensorVec y δ) = (Matrix.toBilin' (1 : Matrix κ κ F2) b δ) • y := by
  funext i
  rw [Wb, toBilin'_one_apply]
  simp [tensorVec, Finset.mul_sum, mul_left_comm, mul_comm]

lemma tensor_dual_lower {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Submodule F2 (ι → F2)} {B : Submodule F2 (κ → F2)} {d : ℕ}
    (hA : ∀ y ∈ LinearMap.BilinForm.orthogonal (Matrix.toBilin' (1 : Matrix ι ι F2)) A,
      y ≠ 0 → d ≤ hammingNorm y)
    (hB : ∀ y ∈ LinearMap.BilinForm.orthogonal (Matrix.toBilin' (1 : Matrix κ κ F2)) B,
      y ≠ 0 → d ≤ hammingNorm y) :
    ∀ W ∈ LinearMap.BilinForm.orthogonal
      (Matrix.toBilin' (1 : Matrix (ι × κ) (ι × κ) F2)) (tensorCode A B),
        W ≠ 0 → d ≤ hammingNorm W := by
  intro W hW hne
  by_cases hcase : ∃ b ∈ B, Wb b W ≠ 0
  · obtain ⟨b, hb, hbn⟩ := hcase
    have hmem : Wb b W ∈ LinearMap.BilinForm.orthogonal
        (Matrix.toBilin' (1 : Matrix ι ι F2)) A := by
      intro a ha
      rw [dot_Wb]
      exact hW _ (Submodule.subset_span ⟨a, ha, b, hb, rfl⟩)
    exact le_trans (hA _ hmem hbn) (hammingNorm_Wb_le b W)
  · push_neg at hcase
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hne
    have hrow : (fun j => W (p.1, j)) ∈ LinearMap.BilinForm.orthogonal
        (Matrix.toBilin' (1 : Matrix κ κ F2)) B := by
      intro b hb
      rw [toBilin'_one_apply]
      have := congrFun (hcase b hb) p.1
      simpa [Wb] using this
    have hrowne : (fun j => W (p.1, j)) ≠ 0 := by
      intro h
      apply hp
      have := congrFun h p.2
      simpa using this
    exact le_trans (hB _ hrow hrowne) (hammingNorm_row_le W p.1)

lemma hammingNorm_tensorVec_delta {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (a : ι → F2) (j0 : κ) :
    hammingNorm (tensorVec a (fun j => if j = j0 then 1 else 0)) = hammingNorm a := by
  classical
  rw [hammingNorm_eq_sum_val, hammingNorm_eq_sum_val, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single j0]
  · simp [tensorVec]
  · intro j _ hj
    simp [tensorVec, hj]
  · intro h
    exact absurd (Finset.mem_univ j0) h

lemma tensor_dual_upper {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Nonempty κ] {A : Submodule F2 (ι → F2)} {B : Submodule F2 (κ → F2)} {d : ℕ}
    (hAup : ∃ y ∈ LinearMap.BilinForm.orthogonal (Matrix.toBilin' (1 : Matrix ι ι F2)) A,
      y ≠ 0 ∧ hammingNorm y = d) :
    ∃ W ∈ LinearMap.BilinForm.orthogonal
      (Matrix.toBilin' (1 : Matrix (ι × κ) (ι × κ) F2)) (tensorCode A B),
        W ≠ 0 ∧ hammingNorm W = d := by
  obtain ⟨y, hy, hyne, hyw⟩ := hAup
  obtain ⟨j0⟩ := (inferInstance : Nonempty κ)
  let δ : κ → F2 := fun j => if j = j0 then 1 else 0
  refine ⟨tensorVec y δ, ?_, ?_, ?_⟩
  · intro v hv
    unfold tensorCode at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        rw [← dot_Wb, Wb_tensorVec]
        have hyA : Matrix.toBilin' (1 : Matrix ι ι F2) a y = 0 := hy a ha
        rw [map_smul, hyA, smul_zero]
    | zero => simp
    | add x x' hx hx' ihx ihx' =>
        rw [LinearMap.map_add, LinearMap.add_apply, ihx, ihx', add_zero]
    | smul c x hx ih =>
        rw [LinearMap.map_smul, LinearMap.smul_apply, ih, smul_zero]
  · intro h
    apply hyne
    funext i
    by_cases hi : y i = 0
    · exact hi
    · have := congrFun h (i, j0)
      simp [tensorVec, δ, hi] at this
  · rw [hammingNorm_tensorVec_delta]
    exact hyw

end Src.S_mo_101362

namespace Src.S_mo_101362

def reindexLM {n : ℕ} {κ : Type*} (e : Fin n ≃ κ) : (κ → F2) →ₗ[F2] (Fin n → F2) where
  toFun f := f ∘ e
  map_add' f g := rfl
  map_smul' c f := rfl

lemma reindexLM_apply {n : ℕ} {κ : Type*} (e : Fin n ≃ κ) (f : κ → F2) :
    reindexLM e f = f ∘ e := rfl

lemma dot_reindex {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (e : Fin n ≃ κ)
    (f : κ → F2) (y : Fin n → F2) :
    Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) F2) (f ∘ e) y =
      Matrix.toBilin' (1 : Matrix κ κ F2) f (y ∘ e.symm) := by
  rw [toBilin'_one_apply, toBilin'_one_apply]
  calc
    ∑ i, (f ∘ e) i * y i = ∑ i, f (e i) * (y ∘ e.symm) (e i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp
    _ = ∑ j, f j * (y ∘ e.symm) j := by
      simpa using Equiv.sum_comp e (fun j => f j * (y ∘ e.symm) j)

lemma dualCode_reindex {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (e : Fin n ≃ κ)
    (C : Submodule F2 (κ → F2)) :
    dualCode (C.map (reindexLM e)) =
      (LinearMap.BilinForm.orthogonal (Matrix.toBilin' (1 : Matrix κ κ F2)) C).map (reindexLM e) := by
  ext y
  constructor
  · intro hy
    have hz : y ∘ e.symm ∈ LinearMap.BilinForm.orthogonal
        (Matrix.toBilin' (1 : Matrix κ κ F2)) C := by
      intro f hf
      have hfm : f ∘ e ∈ C.map (reindexLM e) := ⟨f, hf, by rw [reindexLM_apply]⟩
      have := hy _ hfm
      rwa [dot_reindex] at this
    exact ⟨y ∘ e.symm, hz, by rw [reindexLM_apply]; funext i; simp⟩
  · intro hy
    obtain ⟨z, hz, rfl⟩ := hy
    intro f hf
    obtain ⟨g, hg, rfl⟩ := hf
    rw [reindexLM_apply, reindexLM_apply, dot_reindex]
    have heq : (z ∘ e) ∘ e.symm = z := by funext j; simp
    rw [heq]
    exact hz g hg

lemma reindex_code_properties {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Fin n ≃ κ) (C : Submodule F2 (κ → F2)) {d : ℕ}
    (hwt : ∀ x ∈ C, 8 ∣ hammingNorm x)
    (hlow : ∀ y ∈ LinearMap.BilinForm.orthogonal (Matrix.toBilin' (1 : Matrix κ κ F2)) C,
      y ≠ 0 → d ≤ hammingNorm y)
    (hup : ∃ y ∈ LinearMap.BilinForm.orthogonal (Matrix.toBilin' (1 : Matrix κ κ F2)) C,
      y ≠ 0 ∧ hammingNorm y = d) :
    (∀ x ∈ C.map (reindexLM e), 8 ∣ hammingNorm x) ∧
      (∀ y ∈ dualCode (C.map (reindexLM e)), y ≠ 0 → d ≤ hammingNorm y) ∧
        (∃ y ∈ dualCode (C.map (reindexLM e)), y ≠ 0 ∧ hammingNorm y = d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := hx
    rw [reindexLM_apply, hammingNorm_comp_equiv]
    exact hwt f hf
  · intro y hy hyne
    rw [dualCode_reindex] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hzne : z ≠ 0 := by
      intro h
      apply hyne
      simp [h]
    rw [reindexLM_apply, hammingNorm_comp_equiv]
    exact hlow z hz hzne
  · obtain ⟨y, hy, hyne, hyw⟩ := hup
    refine ⟨y ∘ e, ?_, ?_, ?_⟩
    · rw [dualCode_reindex]
      exact ⟨y, hy, by rw [reindexLM_apply]⟩
    · intro h
      apply hyne
      funext j
      have := congrFun h (e.symm j)
      simpa using this
    · rw [hammingNorm_comp_equiv]
      exact hyw

end Src.S_mo_101362

namespace Src.S_mo_101362

lemma exists_code_of_pos {d N : ℕ} (hd : 0 < d) :
    ∃ n : ℕ, N ≤ n ∧ Odd n ∧
      ∃ C : Submodule F2 (Fin n → F2),
        (∀ x ∈ C, 8 ∣ hammingNorm x) ∧
          (∀ y ∈ dualCode C, y ≠ 0 → d ≤ hammingNorm y) ∧
            (∃ y ∈ dualCode C, y ≠ 0 ∧ hammingNorm y = d) := by
  classical
  let m := max (3 * d + 1) (max (d + 1) (N + 1))
  have hm1 : 3 * d + 1 ≤ m := le_max_left _ _
  have hm2 : d + 1 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm3 : N + 1 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hmpos : 0 < m := by omega
  let I := Fin m
  have hcard : Fintype.card I = m := by simp [I]
  let s := m - d - 1
  let P : Finset (I → F2) := {0}
  have hP : P.card = 1 := by simp [P]
  have hs : s = Fintype.card I - d - 1 := by simp [s, I]
  have hr : d < Fintype.card I := by simp [I]; omega
  have hdle : d + P.card ≤ 2 ^ (Fintype.card I - s) := by
    have hsub : Fintype.card I - s = d + 1 := by simp [I, s]; omega
    rw [hsub, hP]
    exact le_of_lt Nat.lt_two_pow_self
  let κ := {x // x ∉ P}
  have hκ : Fintype.card κ = 2 ^ m - 1 := by
    have hcomp := Fintype.card_subtype_compl (fun x : I → F2 => x ∈ P)
    rw [Fintype.card_fun, Fintype.card_coe P, hP] at hcomp
    simpa [κ, I] using hcomp
  have hκne : Nonempty κ := by
    rw [← Fintype.card_pos_iff, hκ]
    have h2 : 2 ≤ 2 ^ m := by
      calc
        2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hmpos
    omega
  let ι := Fin (2 * d + 1)
  let n := Fintype.card (ι × κ)
  have hι : Fintype.card ι = 2 * d + 1 := by simp [ι]
  have hn : n = (2 * d + 1) * (2 ^ m - 1) := by
    simp [n, Fintype.card_prod, hι, hκ]
  have hN : N ≤ n := by
    have hlt := Nat.lt_two_pow_self (n := m)
    have h1 : 1 ≤ 2 * d + 1 := by omega
    rw [hn]
    calc
      N ≤ 2 ^ m - 1 := by omega
      _ = 1 * (2 ^ m - 1) := by simp
      _ ≤ (2 * d + 1) * (2 ^ m - 1) := Nat.mul_le_mul_right _ h1
  have hodd : Odd n := by
    rw [hn]
    apply Odd.mul
    · exact ⟨d, rfl⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hmpos)
      refine ⟨2 ^ k - 1, ?_⟩
      have hposk : 1 ≤ 2 ^ k := Nat.two_pow_pos k
      have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      rw [hk, h2k]
      omega
  haveI : Nonempty κ := hκne
  let A := Acode d
  let B := Bcode d s P
  have hm1' : 3 * d + 1 ≤ Fintype.card I := by rw [hcard]; exact hm1
  have hBwt : ∀ b ∈ B, 8 ∣ hammingNorm b := fun b hb =>
    Bcode_weight hd hm1' hs P hb
  have hBlow : ∀ y ∈ LinearMap.BilinForm.orthogonal
      (Matrix.toBilin' (1 : Matrix κ κ F2)) B, y ≠ 0 → d ≤ hammingNorm y :=
    Bcode_dual_lower hr hs P hdle
  have hA := Acode_dual_distance d hd
  have htensor_wt : ∀ x ∈ tensorCode A B, 8 ∣ hammingNorm x :=
    fun x hx => tensor_weight_dvd hBwt hx
  have htensor_low : ∀ W ∈ LinearMap.BilinForm.orthogonal
      (Matrix.toBilin' (1 : Matrix (ι × κ) (ι × κ) F2)) (tensorCode A B),
        W ≠ 0 → d ≤ hammingNorm W :=
    tensor_dual_lower hA.1 hBlow
  have htensor_up : ∃ W ∈ LinearMap.BilinForm.orthogonal
      (Matrix.toBilin' (1 : Matrix (ι × κ) (ι × κ) F2)) (tensorCode A B),
        W ≠ 0 ∧ hammingNorm W = d :=
    tensor_dual_upper hA.2
  let e : Fin n ≃ ι × κ := (Fintype.equivFin _).symm
  obtain ⟨hwt, hlow, hup⟩ := reindex_code_properties e (tensorCode A B)
    htensor_wt htensor_low htensor_up
  exact ⟨n, hN, hodd, (tensorCode A B).map (reindexLM e), hwt, hlow, hup⟩

end Src.S_mo_101362

theorem Task.claim_holds : Src.S_mo_101362.Claim := by
  intro d N
  constructor
  · intro h
    by_contra hd0
    have hd : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst hd
    obtain ⟨n, _, _, C, _, _, y, _, hyne, hyw⟩ := h
    exact hyne (hammingNorm_eq_zero.1 hyw)
  · intro hd
    exact Src.S_mo_101362.exists_code_of_pos hd

namespace Src.S_mo_101362

lemma weight_eq_hammingNorm {n : ℕ} (w : Fin n → ZMod 2) :
    OMA.S_mo_101362.weight w = hammingNorm w := by
  unfold OMA.S_mo_101362.weight hammingNorm
  rfl

lemma mem_dualCode_iff {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (y : Fin n → ZMod 2) :
    y ∈ dualCode C ↔ ∀ c ∈ C, (∑ i, y i * c i) = 0 := by
  unfold dualCode
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine forall₂_congr fun c _ => ?_
  rw [toBilin'_one_apply]
  simp only [mul_comm]

end Src.S_mo_101362

theorem OMA.solution : type_of% @OMA.S_mo_101362.main := by
  intro d hd
  obtain ⟨n, -, hodd, C, hwt, hlow, y, hy, hyne, hyw⟩ := (Task.claim_holds d 0).2 hd
  refine ⟨n, C, hodd, fun w hw => ?_, ⟨y, hyne, (Src.S_mo_101362.mem_dualCode_iff C y).1 hy, ?_⟩, ?_⟩
  · rw [Src.S_mo_101362.weight_eq_hammingNorm]
    exact hwt w hw
  · rw [Src.S_mo_101362.weight_eq_hammingNorm]
    exact hyw
  · rintro w ⟨z, hzne, hz, rfl⟩
    rw [Src.S_mo_101362.weight_eq_hammingNorm]
    exact hlow z ((Src.S_mo_101362.mem_dualCode_iff C z).2 hz) hzne
