import OMAStatements.S_mo_351421

open scoped BigOperators
open Finset
namespace OMA.S_mo_351421

variable {n : ℕ}

lemma pair_card (a b : Fin n) (h : a ≠ b) : ({a,b} : Finset (Fin n)).card = 2 := by
  simp [h]

def mp (a b : Fin n) (h : a ≠ b) : MarkPair n := ⟨{a,b}, pair_card a b h⟩

lemma mp_card (p : MarkPair n) : p.val.card = 2 := p.property

lemma mp_cases (p : MarkPair n) : ∃ a b, ∃ h : a ≠ b, p = mp a b h := by
  obtain ⟨a,b,h,he⟩ := Finset.card_eq_two.mp (mp_card p)
  exact ⟨a,b,h,Subtype.ext he⟩

noncomputable def edge (a b : Fin n) (p : MarkPair n) : ℤ :=
  if p.val = {a,b} then 1 else 0

noncomputable def cyc (a b c d : Fin n) : MarkPair n → ℤ :=
  edge a b + edge c d - (edge a c + edge b d)

lemma edge_symm (a b : Fin n) : edge a b = edge b a := by
  funext p
  rw [edge, edge, pair_comm]

lemma edge_mp {a b : Fin n} (h : a ≠ b) (p : MarkPair n) :
    edge a b p = if p = mp a b h then 1 else 0 := by
  classical
  unfold edge
  congr 1
  exact propext ⟨fun he => Subtype.ext he, fun he => congrArg Subtype.val he⟩

lemma edge_off {a b : Fin n} {p : MarkPair n} (h : a ∉ p.val) : edge a b p = 0 := by
  unfold edge
  split
  next he => exact (h (by simp [he])).elim
  next => rfl

lemma sum_edge (a b : Fin n) (h : a ≠ b) (f : MarkPair n → ℤ) :
    ∑ p, f p * edge a b p = f (mp a b h) := by
  classical
  simp [edge_mp h, mul_ite]

lemma inc_apply (w : MarkPair n → ℤ) (a : Fin n) :
    incidence n w a = ∑ p, (if a ∈ p.val then 1 else 0) * w p := by
  classical
  simp [incidence, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

lemma inc_edge (a b : Fin n) (h : a ≠ b) (i : Fin n) :
    incidence n (edge a b) i = (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
  rw [inc_apply, sum_edge a b h]
  by_cases ha : i = a <;> by_cases hb : i = b <;> simp_all [mp, Ne.symm h]

lemma distinct_card {a b c d : Fin n} :
    ({a,b,c,d} : Finset (Fin n)).card = 4 ↔
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  constructor
  · intro h
    have hc : ({c,d} : Finset (Fin n)).card ≤ 2 := by
      calc
        _ ≤ ({d} : Finset (Fin n)).card + 1 := card_insert_le _ _
        _ = _ := by simp
    have hb := card_insert_le b ({c,d} : Finset (Fin n))
    have ha := card_insert_le a ({b,c,d} : Finset (Fin n))
    have h₁ : a ∉ ({b,c,d} : Finset (Fin n)) := by
      intro hx
      rw [insert_eq_of_mem hx] at h
      omega
    have h₂ : b ∉ ({c,d} : Finset (Fin n)) := by
      intro hx
      rw [insert_eq_of_mem hx] at ha
      have hh : ({a,c,d} : Finset (Fin n)).card = 4 := by
        simpa only [insert_eq_of_mem hx] using h
      omega
    have h₃ : c ≠ d := by
      intro he
      subst d
      have hh : ({c,c} : Finset (Fin n)) = {c} := by ext; simp
      rw [hh] at h ha hb
      simp only [card_singleton] at hb
      omega
    simp only [mem_insert, mem_singleton, not_or] at h₁ h₂
    tauto
  · rintro ⟨hab,hac,had,hbc,hbd,hcd⟩
    simp [card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]

lemma cyc_ker {a b c d : Fin n} (h : ({a,b,c,d} : Finset (Fin n)).card = 4) :
    cyc a b c d ∈ LinearMap.ker (incidence n) := by
  obtain ⟨hab,hac,_,_,hbd,hcd⟩ := distinct_card.mp h
  rw [LinearMap.mem_ker]
  ext i
  simp only [cyc, map_sub, map_add, Pi.add_apply, Pi.sub_apply, Pi.zero_apply,
    inc_edge a b hab, inc_edge a c hac, inc_edge b d hbd, inc_edge c d hcd]
  ring

def cycles (n : ℕ) : Set (MarkPair n → ℤ) :=
  {w | ∃ a b c d : Fin n, ({a,b,c,d} : Finset (Fin n)).card = 4 ∧ w = cyc a b c d}

lemma cyc_mem {a b c d : Fin n} (h : ({a,b,c,d} : Finset (Fin n)).card = 4) :
    cyc a b c d ∈ Submodule.span ℤ (cycles n) :=
  Submodule.subset_span ⟨a,b,c,d,h,rfl⟩

lemma cycles_le : Submodule.span ℤ (cycles n) ≤ LinearMap.ker (incidence n) := by
  apply Submodule.span_le.mpr
  rintro w ⟨a,b,c,d,h,rfl⟩
  exact cyc_ker h

lemma cycle_off {a x y z : Fin n} (p : MarkPair n) (h : a ∉ p.val) :
    cyc x y z a p = edge x y p - edge x z p := by
  change edge x y p + edge z a p - (edge x z p + edge y a p) = _
  rw [edge_symm z a, edge_symm y a, edge_off h, edge_off h]
  simp

lemma span_diff (a x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z)
    (hxa : x ≠ a) (hya : y ≠ a) (hza : z ≠ a) :
    ∃ g ∈ Submodule.span ℤ (cycles n), ∀ p : MarkPair n, a ∉ p.val →
      g p = edge x y p - edge x z p := by
  by_cases hyz : y = z
  · subst z
    exact ⟨0, Submodule.zero_mem _, by simp⟩
  · exact ⟨cyc x y z a, cyc_mem (distinct_card.mpr ⟨hxy,hxz,hxa,hyz,hya,hza⟩),
      fun p h => cycle_off p h⟩

lemma span_diff_general (a b c x y : Fin n) (hbc : b ≠ c) (hba : b ≠ a)
    (hca : c ≠ a) (hxy : x ≠ y) (hxa : x ≠ a) (hya : y ≠ a) :
    ∃ g ∈ Submodule.span ℤ (cycles n), ∀ p : MarkPair n, a ∉ p.val →
      g p = edge x y p - edge b c p := by
  by_cases he : x = b
  · subst x
    exact span_diff a b y c hxy hbc hba hya hca
  · obtain ⟨g,hg,hg'⟩ := span_diff a x y b hxy he hxa hya hba
    obtain ⟨f,hf,hf'⟩ := span_diff a b x c (Ne.symm he) hbc hba hxa hca
    refine ⟨g+f, Submodule.add_mem _ hg hf, fun p hp => ?_⟩
    rw [Pi.add_apply, hg' p hp, hf' p hp, edge_symm x b]
    ring

lemma total_zero {w : MarkPair n → ℤ} (hw : w ∈ LinearMap.ker (incidence n)) :
    ∑ p, w p = 0 := by
  classical
  have h : ∑ i : Fin n, incidence n w i = 0 := by rw [LinearMap.mem_ker.mp hw]; simp
  simp_rw [inc_apply] at h
  rw [Finset.sum_comm] at h
  have aux (p : MarkPair n) : ∑ i : Fin n, (if i ∈ p.val then (1 : ℤ) else 0) = 2 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [← Finset.sum_mul, aux, ← Finset.mul_sum] at h
  omega

lemma ker_off_zero (a b c : Fin n) (hbc : b ≠ c) (hba : b ≠ a) (hca : c ≠ a)
    {w : MarkPair n → ℤ} (hw : w ∈ LinearMap.ker (incidence n))
    (hz : ∀ p : MarkPair n, a ∉ p.val → p ≠ mp b c hbc → w p = 0) : w = 0 := by
  classical
  have row (i : Fin n) : ∑ p, (if i ∈ p.val then 1 else 0) * w p = 0 := by
    rw [← inc_apply, LinearMap.mem_ker.mp hw]
    rfl
  have hoff : ∑ p : MarkPair n, (if a ∈ p.val then 0 else 1) * w p = 0 := by
    have h := sub_eq_zero.mpr ((total_zero hw).trans (row a).symm)
    rw [← Finset.sum_sub_distrib] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro p _
    split <;> simp_all
  have hbc0 : w (mp b c hbc) = 0 := by
    rw [Finset.sum_eq_single (mp b c hbc)] at hoff
    · simpa [mp, Ne.symm hba, Ne.symm hca] using hoff
    · intro p _ hp
      by_cases ha : a ∈ p.val
      · simp [ha]
      · simp [hz p ha hp]
    · simp
  have hz' (p : MarkPair n) (ha : a ∉ p.val) : w p = 0 := by
    by_cases he : p = mp b c hbc
    · rwa [he]
    · exact hz p ha he
  have spoke (x : Fin n) (hax : a ≠ x) : w (mp a x hax) = 0 := by
    have hh := row x
    rw [Finset.sum_eq_single (mp a x hax)] at hh
    · simpa [mp] using hh
    · intro q _ hq
      by_cases hqx : x ∈ q.val
      · have hqa : a ∉ q.val := by
          intro ha
          apply hq
          apply Subtype.ext
          exact (Finset.eq_of_subset_of_card_le (by simpa [mp, insert_subset_iff] using And.intro ha hqx)
            (by rw [mp_card, mp_card])).symm
        simp [hz' q hqa]
      · simp [hqx]
    · simp
  funext p
  change w p = 0
  by_cases ha : a ∈ p.val
  · obtain ⟨x,y,hxy,rfl⟩ := mp_cases p
    obtain he | he : a = x ∨ a = y := by simpa [mp] using ha
    · subst x
      exact spoke y hxy
    · subst y
      have he' : mp x a hxy = mp a x (Ne.symm hxy) := Subtype.ext (pair_comm _ _)
      rw [he']
      exact spoke x (Ne.symm hxy)
  · exact hz' p ha

lemma anchors (hn : 3 ≤ n) : ∃ a b c : Fin n, b ≠ c ∧ b ≠ a ∧ c ≠ a := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  refine ⟨a,b,c, ?_, ?_, ?_⟩ <;> intro he <;>
    have hv := congrArg Fin.val he <;> simp [a,b,c] at hv

lemma cycles_eq (hn : 3 ≤ n) : Submodule.span ℤ (cycles n) = LinearMap.ker (incidence n) := by
  classical
  apply le_antisymm cycles_le
  intro w hw
  obtain ⟨a,b,c,hbc,hba,hca⟩ := anchors hn
  have aux (p : MarkPair n) : ∃ g ∈ Submodule.span ℤ (cycles n),
      ∀ q : MarkPair n, a ∉ q.val → q ≠ mp b c hbc → g q = if q = p then 1 else 0 := by
    by_cases hp : a ∈ p.val
    · refine ⟨0, Submodule.zero_mem _, fun q hq _ => ?_⟩
      have hne : q ≠ p := fun he => hq (he.symm ▸ hp)
      simp [hne]
    · obtain ⟨x,y,hxy,rfl⟩ := mp_cases p
      have ⟨hax,hay⟩ : a ≠ x ∧ a ≠ y := by simpa [mp] using hp
      obtain ⟨g,hg,hg'⟩ := span_diff_general a b c x y hbc hba hca hxy (Ne.symm hax) (Ne.symm hay)
      refine ⟨g,hg,fun q hq hq' => ?_⟩
      rw [hg' q hq, edge_mp hxy, edge_mp hbc, if_neg hq', sub_zero]
  choose g hg hg' using aux
  let v : MarkPair n → ℤ := ∑ p, w p • g p
  have hv : v ∈ Submodule.span ℤ (cycles n) :=
    Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hg p)
  have he : w - v = 0 := by
    apply ker_off_zero a b c hbc hba hca (Submodule.sub_mem _ hw (cycles_le hv))
    intro q hq hq'
    rw [Pi.sub_apply, sub_eq_zero]
    symm
    simp [v, hg' _ q hq hq', mul_ite]
  rwa [sub_eq_zero.mp he]

lemma bw_sum (w : MarkPair n → ℤ) (S : Finset (Fin n)) :
    blockWeight w S = ∑ p, (if p.val ⊆ S then 1 else 0) * w p := by
  classical
  simp [blockWeight, Finset.sum_filter, ite_mul]

noncomputable def bw (S : Finset (Fin n)) : (MarkPair n → ℤ) →ₗ[ℤ] ℤ where
  toFun w := blockWeight w S
  map_add' x y := by simp [blockWeight, Finset.sum_add_distrib]
  map_smul' c w := by simp [blockWeight, Finset.mul_sum]

lemma bw_edge (S : Finset (Fin n)) (a b : Fin n) (h : a ≠ b) :
    blockWeight (edge a b) S = if a ∈ S ∧ b ∈ S then 1 else 0 := by
  rw [bw_sum, sum_edge a b h]
  simp [mp, insert_subset_iff]

lemma block_eq {B : Boundary n} {S : Finset (Fin n)} (h : S ∈ B.val) :
    B.val = {S,Sᶜ} := by
  obtain ⟨T,_,_,hT⟩ := B.property
  rw [hT] at h ⊢
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl
  · rfl
  · rw [compl_compl, pair_comm]

lemma split_block {B : Boundary n} {S : Finset (Fin n)} (h : S ∈ B.val)
    (a b c d : Fin n) : splitSum a b c d B =
    if (a ∈ S ∧ b ∈ S ∧ c ∉ S ∧ d ∉ S) ∨ (a ∉ S ∧ b ∉ S ∧ c ∈ S ∧ d ∈ S)
      then 1 else 0 := by
  classical
  simp [splitSum, block_eq h, or_and_right, exists_or]

lemma cyc_block {a b c d : Fin n} (hd : ({a,b,c,d} : Finset (Fin n)).card = 4)
    {B : Boundary n} {S : Finset (Fin n)} (h : S ∈ B.val) :
    blockWeight (cyc a b c d) S = (splitSum a b c d - splitSum a c b d) B := by
  obtain ⟨hab,hac,_,_,hbd,hcd⟩ := distinct_card.mp hd
  change bw S (cyc a b c d) = _
  simp only [cyc, map_sub, map_add, Pi.sub_apply]
  change blockWeight (edge a b) S + blockWeight (edge c d) S -
    (blockWeight (edge a c) S + blockWeight (edge b d) S) = _
  rw [bw_edge S a b hab, bw_edge S c d hcd, bw_edge S a c hac, bw_edge S b d hbd,
    split_block h, split_block h]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
    by_cases hd' : d ∈ S <;> simp [ha,hb,hc,hd']

noncomputable def out (n : ℕ) : (MarkPair n → ℤ) →ₗ[ℤ] (Boundary n → ℤ) where
  toFun w B := bw B.property.choose w
  map_add' x y := by funext B; exact (bw B.property.choose).map_add x y
  map_smul' c x := by funext B; exact (bw B.property.choose).map_smul c x

lemma choose_mem (B : Boundary n) : B.property.choose ∈ B.val := by
  let S := B.property.choose
  have h : B.val = {S,Sᶜ} := B.property.choose_spec.2.2
  exact Eq.mpr (congrArg (fun T => S ∈ T) h) (by simp)

lemma out_cyc {a b c d : Fin n} (h : ({a,b,c,d} : Finset (Fin n)).card = 4) :
    out n (cyc a b c d) = splitSum a b c d - splitSum a c b d := by
  funext B
  exact cyc_block h (choose_mem B)

lemma out_block {w : MarkPair n → ℤ} (hw : w ∈ Submodule.span ℤ (cycles n))
    {B : Boundary n} {S : Finset (Fin n)} (h : S ∈ B.val) : out n w B = blockWeight w S := by
  let T := B.property.choose
  have hle : Submodule.span ℤ (cycles n) ≤ LinearMap.ker (bw T - bw S) := by
    apply Submodule.span_le.mpr
    rintro v ⟨a,b,c,d,hd,rfl⟩
    apply LinearMap.mem_ker.mpr
    change blockWeight (cyc a b c d) T - blockWeight (cyc a b c d) S = 0
    rw [cyc_block hd (choose_mem B), cyc_block hd h, sub_self]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hw))

lemma out_map (hn : 3 ≤ n) : (LinearMap.ker (incidence n)).map (out n) = K n := by
  rw [← cycles_eq hn, Submodule.map_span]
  unfold K
  congr 1
  ext v
  constructor
  · rintro ⟨w,⟨a,b,c,d,h,rfl⟩,rfl⟩
    exact ⟨a,b,c,d,h,out_cyc h⟩
  · rintro ⟨a,b,c,d,h,rfl⟩
    exact ⟨cyc a b c d,⟨a,b,c,d,h,rfl⟩,out_cyc h⟩

lemma bw_pair (w : MarkPair n → ℤ) (p : MarkPair n) : blockWeight w p.val = w p := by
  classical
  have he : Finset.univ.filter (fun q : MarkPair n => q.val ⊆ p.val) = {p} := by
    ext q
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => Subtype.ext (eq_of_subset_of_card_le h (by rw [mp_card, mp_card])),
      fun h => h ▸ Subset.rfl⟩
  unfold blockWeight
  rw [he, Finset.sum_singleton]

lemma out_zero (hn : 3 ≤ n) (w : MarkPair n → ℤ) (hw : w ∈ LinearMap.ker (incidence n))
    (hz : out n w = 0) : w = 0 := by
  have hs : w ∈ Submodule.span ℤ (cycles n) := cycles_eq hn ▸ hw
  by_cases h : 4 ≤ n
  · funext p
    have hc : 2 ≤ (p.valᶜ).card := by rw [Finset.card_compl, mp_card]; simp; omega
    let B : Boundary n := ⟨{p.val,p.valᶜ}, p.val, (mp_card p).ge, hc, rfl⟩
    have he := out_block hs (B := B) (S := p.val) (by simp [B])
    rw [hz, bw_pair] at he
    exact he.symm
  · have he : cycles n = ∅ := by
      ext v
      constructor
      · rintro ⟨a,b,c,d,hd,_⟩
        have hh := Finset.card_le_univ ({a,b,c,d} : Finset (Fin n))
        simp only [hd, Fintype.card_fin] at hh
        omega
      · simp
    simpa [he] using hs

lemma bw_transport (σ : Equiv.Perm (Fin n)) (w w' : MarkPair n → ℤ)
    (h : ∀ p, w' (Set.powersetCard.map 2 σ.toEmbedding p) = w p)
    (S : Finset (Fin n)) : blockWeight w' (S.map σ.toEmbedding) = blockWeight w S := by
  classical
  unfold blockWeight
  symm
  apply Finset.sum_bij (fun p _ => Set.powersetCard.map 2 σ.toEmbedding p)
  · simp only [mem_filter, mem_univ, true_and, Set.powersetCard.val_map]
    intro p hp
    exact Finset.map_subset_map.mpr hp
  · intro p _ q _ hpq
    apply Subtype.ext
    exact Finset.map_injective σ.toEmbedding (congrArg Subtype.val hpq)
  · simp only [mem_filter, mem_univ, true_and]
    intro q hq
    let p := Set.powersetCard.map 2 σ.symm.toEmbedding q
    have he : Set.powersetCard.map 2 σ.toEmbedding p = q := by
      apply Subtype.ext
      ext x
      simp [p]
    refine ⟨p, ?_, he⟩
    apply Finset.map_subset_map.mp
    exact he ▸ hq
  · intro p _
    exact (h p).symm

end OMA.S_mo_351421

open OMA.S_mo_351421 in
theorem OMA.solution : type_of% @OMA.S_mo_351421.main := by
  classical
  intro n hn
  let f : ↥(LinearMap.ker (incidence n)) →ₗ[ℤ] ↥(K n) :=
    ((out n).comp (LinearMap.ker (incidence n)).subtype).codRestrict (K n) fun w =>
      out_map hn ▸ Submodule.mem_map.mpr ⟨w.val,w.property,rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply out_zero hn _ (Submodule.sub_mem _ x.property y.property)
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hxy
    · intro y
      have hy : y.val ∈ (LinearMap.ker (incidence n)).map (out n) := (out_map hn).symm ▸ y.property
      obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp hy
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  let e := LinearEquiv.ofBijective f hf
  have hformula (w : ↥(LinearMap.ker (incidence n))) (B : Boundary n)
      (S : Finset (Fin n)) (hS : S ∈ B.val) : (e w).val B = blockWeight w.val S := by
    apply out_block _ hS
    rw [cycles_eq hn]
    exact w.property
  refine ⟨e,hformula,?_⟩
  intro σ w w' B B' hw hB
  let S := B.property.choose
  have hS : S ∈ B.val := choose_mem B
  have hS' : S.map σ.toEmbedding ∈ B'.val := by
    rw [hB]
    exact Finset.mem_image_of_mem _ hS
  rw [hformula w' B' _ hS', hformula w B _ hS]
  exact bw_transport σ w.val w'.val hw S
