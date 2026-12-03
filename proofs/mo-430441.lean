import OMAStatements.S_mo_430441

namespace OMA.Mo430441

open AddSubmonoid
open Finset

abbrev acl := @AddSubmonoid.closure ℝ _

lemma top_iff (S : Set ℝ) : AddSubsemigroup.closure S = ⊤ ↔ acl S = ⊤ := by
  constructor
  · intro h
    have hle : AddSubsemigroup.closure S ≤ (acl S).toAddSubsemigroup :=
      AddSubsemigroup.closure_le.2 subset_closure
    rw [h] at hle
    apply top_unique
    intro x _
    exact hle (AddSubsemigroup.mem_top x)
  · intro h
    let M : AddSubmonoid ℝ :=
      { carrier := {x | x = 0 ∨ x ∈ AddSubsemigroup.closure S}
        zero_mem' := Or.inl rfl
        add_mem' := by
          intro a b ha hb
          change a = 0 ∨ a ∈ AddSubsemigroup.closure S at ha
          change b = 0 ∨ b ∈ AddSubsemigroup.closure S at hb
          change a + b = 0 ∨ a + b ∈ AddSubsemigroup.closure S
          rcases ha with rfl | ha
          · simpa only [zero_add] using hb
          rcases hb with rfl | hb
          · exact Or.inr (by simpa only [add_zero] using ha)
          exact Or.inr (add_mem ha hb) }
    have hle : acl S ≤ M := closure_le.2 fun x hx => Or.inr (AddSubsemigroup.subset_closure hx)
    have hm (x : ℝ) : x = 0 ∨ x ∈ AddSubsemigroup.closure S := hle (by rw [h]; trivial)
    apply top_unique
    intro x _
    rcases hm x with rfl | hx
    · simpa using add_mem ((hm 1).resolve_left one_ne_zero) ((hm (-1)).resolve_left (neg_ne_zero.mpr one_ne_zero))
    · exact hx

lemma split_set {S F : Set ℝ} (h : acl S = ⊤) (hF : F ⊆ S) (x : ℝ) :
    ∃ y ∈ acl F, ∃ z ∈ acl (S \ F), y + z = x := by
  apply AddSubmonoid.mem_sup.mp
  rw [← AddSubmonoid.closure_union, Set.union_sdiff_cancel hF]
  change x ∈ acl S
  rw [h]
  trivial

def sat (M : AddSubmonoid ℝ) : AddSubmonoid ℝ where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ n • x ∈ M}
  zero_mem' := ⟨1, Nat.one_pos, by simp⟩
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
    rw [nsmul_add, mul_nsmul, Nat.mul_comm m n, mul_nsmul]
    exact M.add_mem (M.nsmul_mem hx n) (M.nsmul_mem hy m)

lemma le_sat (M : AddSubmonoid ℝ) : M ≤ sat M := by
  intro x hx
  exact ⟨1, Nat.one_pos, by simpa using hx⟩

lemma rat_den_mul (q : ℚ) : (q.den : ℚ) * q = q.num := by
  have h := Rat.num_div_den q
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  simpa only [mul_comm] using ((div_eq_iff hd).mp h).symm

lemma sat_smul {M : AddSubmonoid ℝ} {x : ℝ} (hx : x ∈ sat M) {q : ℚ} (hq : 0 ≤ q) :
    q • x ∈ sat M := by
  rcases hx with ⟨n, hn, hx⟩
  refine ⟨n * q.den, Nat.mul_pos hn q.den_pos, ?_⟩
  have hqn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have he : (q.num.toNat : ℚ) = q.num := by exact_mod_cast Int.toNat_of_nonneg hqn
  have heq : (n * q.den) • (q • x) = q.num.toNat • (n • x) := by
    simp only [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_mul, he]
    rw [mul_assoc, rat_den_mul, mul_comm]
  rw [heq]
  exact M.nsmul_mem hx _

def unitsSat (M : AddSubmonoid ℝ) : Submodule ℚ ℝ where
  carrier := {x | x ∈ sat M ∧ -x ∈ sat M}
  zero_mem' := ⟨(sat M).zero_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨ha, hna⟩ ⟨hb, hnb⟩
    exact ⟨(sat M).add_mem ha hb, by simpa only [neg_add_rev, add_comm] using (sat M).add_mem hna hnb⟩
  smul_mem' := by
    rintro q x ⟨hx, hnx⟩
    rcases le_or_gt 0 q with hq | hq
    · exact ⟨sat_smul hx hq, by simpa only [smul_neg] using sat_smul hnx hq⟩
    · have hq' := neg_nonneg.mpr hq.le
      exact ⟨by simpa only [smul_neg, neg_smul, neg_neg] using sat_smul hnx hq',
        by simpa only [neg_smul] using sat_smul hx hq'⟩

lemma sat_missing {S : Set ℝ} (h : acl S = ⊤) {s : ℝ} (hs : s ∈ S)
    (hproper : acl (S \ {s}) ≠ ⊤) : s ∉ sat (acl (S \ {s})) := by
  rintro ⟨n, hn, hns⟩
  apply hproper
  apply top_unique
  intro x _
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨y, hy, z, hz, hyz⟩ := split_set h (Set.singleton_subset_iff.mpr hs) ((n : ℚ)⁻¹ • x)
  obtain ⟨k, rfl⟩ := mem_closure_singleton.mp hy
  have hmem : n • (k • s + z) ∈ acl (S \ {s}) := by
    rw [nsmul_add, smul_comm n k s]
    exact add_mem (nsmul_mem hns k) (nsmul_mem hz n)
  rwa [hyz, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ hnq] at hmem

lemma balanced {S : Set ℝ} (h : acl S = ⊤) :
    ∃ F : Finset ℝ, F.Nonempty ∧ (↑F : Set ℝ) ⊆ S ∧
      ∃ c : ℝ → ℚ, (∀ x ∈ F, 0 < c x) ∧ ∑ x ∈ F, c x • x = 0 := by
  classical
  have hall (x : ℝ) : x ∈ acl S := by rw [h]; trivial
  obtain ⟨l, hl, hls⟩ := exists_multiset_of_mem_closure (hall 1)
  obtain ⟨m, hm, hms⟩ := exists_multiset_of_mem_closure (hall (-1))
  let u := l + m
  refine ⟨u.toFinset, ?_, ?_, fun x => ((u.count x : ℕ) : ℚ), ?_, ?_⟩
  · apply Multiset.toFinset_nonempty.mpr
    intro hh
    have hs : l = 0 := (add_eq_zero.mp hh).1
    simp [hs] at hls
  · intro x hx
    rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hx) with hx | hx
    · exact hl x hx
    · exact hm x hx
  · intro x hx
    change (0 : ℚ) < (u.count x : ℚ)
    exact_mod_cast Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
  · simp only [Nat.cast_smul_eq_nsmul]
    have he := Finset.sum_multiset_map_count u (id : ℝ → ℝ)
    simp only [Multiset.map_id', id_eq] at he
    rw [← he, show u.sum = 0 by simp [u, hls, hms]]

lemma omit_one {S : Set ℝ} {F : Finset ℝ} (hne : F.Nonempty) (hF : (↑F : Set ℝ) ⊆ S)
    {c : ℝ → ℚ} (hc : ∀ x ∈ F, 0 < c x) (hc0 : ∑ x ∈ F, c x • x = 0)
    {y : ℝ} (hy : y ∈ Submodule.span ℚ (↑F : Set ℝ)) :
    ∃ j ∈ F, y ∈ sat (acl (S \ {j})) := by
  classical
  obtain ⟨a, _, ha⟩ := Submodule.mem_span_finset.mp hy
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image F (fun x => a x / c x) hne
  let r := a j / c j
  let b : ℝ → ℚ := fun x => a x - r * c x
  have hb0 : b j = 0 := by
    dsimp [b, r]
    rw [div_mul_cancel₀ _ (hc j hj).ne', sub_self]
  have hb (x : ℝ) (hx : x ∈ F) : 0 ≤ b x := by
    exact sub_nonneg.mpr ((le_div_iff₀ (hc x hx)).mp (hmin x hx))
  have hsum : ∑ x ∈ F, b x • x = y := by
    simp only [b, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, ha, hc0, smul_zero, sub_zero]
  refine ⟨j, hj, ?_⟩
  rw [← hsum]
  apply _root_.sum_mem
  intro x hx
  by_cases hxj : x = j
  · subst x
    rw [hb0, zero_smul]
    exact zero_mem _
  · apply sat_smul _ (hb x hx)
    exact le_sat _ (subset_closure ⟨hF hx, by simpa using hxj⟩)

lemma uniform {S : Set ℝ} {F : Finset ℝ} (hne : F.Nonempty) (hF : (↑F : Set ℝ) ⊆ S)
    {c : ℝ → ℚ} (hc : ∀ x ∈ F, 0 < c x) (hc0 : ∑ x ∈ F, c x • x = 0) :
    ∃ j ∈ F, ∀ y ∈ Submodule.span ℚ (↑F : Set ℝ),
      (∀ s ∈ F, y ∈ sat (acl (S \ {s}))) → y ∈ unitsSat (acl (S \ {j})) := by
  classical
  by_contra! h
  let b (j : ℝ) := if hj : j ∈ F then Classical.choose (h j hj) else 0
  have hb (j : ℝ) (hj : j ∈ F) : b j ∈ Submodule.span ℚ (↑F : Set ℝ) ∧
      (∀ s ∈ F, b j ∈ sat (acl (S \ {s}))) ∧ b j ∉ unitsSat (acl (S \ {j})) := by
    simpa only [b, dif_pos hj] using Classical.choose_spec (h j hj)
  let y := ∑ i ∈ F, b i
  have hy : y ∈ Submodule.span ℚ (↑F : Set ℝ) := sum_mem fun i hi => (hb i hi).1
  obtain ⟨j, hj, hjneg⟩ := omit_one hne hF hc hc0 ((Submodule.span ℚ (↑F : Set ℝ)).neg_mem hy)
  apply (hb j hj).2.2
  refine ⟨(hb j hj).2.1 j hj, ?_⟩
  have hrest : ∑ i ∈ F.erase j, b i ∈ sat (acl (S \ {j})) :=
    sum_mem fun i hi => (hb i (Finset.mem_of_mem_erase hi)).2.1 j hj
  have he := Finset.sum_erase_add F b hj
  have he' : -b j = -y + ∑ i ∈ F.erase j, b i := by dsimp [y]; linarith
  rw [he']
  exact add_mem hjneg hrest

lemma common_den (f : ℝ →ₗ[ℚ] ℚ) (F : Finset ℝ) :
    ∃ D : ℕ, 0 < D ∧ ∀ y ∈ acl (↑F : Set ℝ), ∃ k : ℤ, (D : ℚ) * f y = k := by
  classical
  let D := ∏ t ∈ F, (f t).den
  have hD : 0 < D := Finset.prod_pos fun t _ => (f t).den_pos
  refine ⟨D, hD, ?_⟩
  let P : AddSubmonoid ℝ :=
    { carrier := {y | ∃ k : ℤ, (D : ℚ) * f y = k}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro a b ⟨k, hk⟩ ⟨l, hl⟩
        exact ⟨k + l, by rw [map_add, mul_add, hk, hl, Int.cast_add]⟩ }
  have hle : acl (↑F : Set ℝ) ≤ P := by
    apply closure_le.mpr
    intro t ht
    obtain ⟨m, hm⟩ : (f t).den ∣ D := Finset.dvd_prod_of_mem (fun a => (f a).den) ht
    refine ⟨(m : ℤ) * (f t).num, ?_⟩
    rw [hm, Nat.cast_mul, mul_comm ((f t).den : ℚ), mul_assoc, rat_den_mul, Int.cast_mul, Int.cast_natCast]
  exact fun y hy => hle hy

lemma impossible {S : Set ℝ} (h : acl S = ⊤) (hmin : ∀ s ∈ S, acl (S \ {s}) ≠ ⊤) : False := by
  classical
  obtain ⟨F, hne, hF, c, hc, hc0⟩ := balanced h
  obtain ⟨j, hj, hU⟩ := uniform hne hF hc hc0
  let M := acl (S \ {j})
  have hjU : j ∉ unitsSat M := fun hmem => sat_missing h (hF hj) (hmin j (hF hj)) hmem.1
  obtain ⟨f, hfj, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hjU inferInstance
  have hfzero (z : ℝ) (hz : z ∈ unitsSat M) : f z = 0 := by
    have hm := Submodule.mem_map_of_mem (f := f) hz
    rwa [hf, Submodule.mem_bot] at hm
  obtain ⟨D, hD, hden⟩ := common_den f F
  let V := Submodule.span ℚ (↑F : Set ℝ)
  have hjV : j ∈ V := Submodule.subset_span hj
  let x : ℝ := (2 * (D : ℚ) * f j)⁻¹ • j
  have hx : x ∈ V := V.smul_mem _ hjV
  obtain ⟨y, hy, z, hz, he⟩ := split_set h hF x
  have hyV : y ∈ V := closure_le.2 (fun _ ha => Submodule.subset_span ha) hy
  have hzV : z ∈ V := by
    have hsub : z = x - y := by linarith
    rw [hsub]
    exact V.sub_mem hx hyV
  have hzU : z ∈ unitsSat M := hU z hzV fun s hs => le_sat _ (closure_mono (by
    intro t ht
    exact ⟨ht.1, fun hts => ht.2 ((Set.mem_singleton_iff.mp hts).symm ▸ hs)⟩) hz)
  have heq : f x = f y := by rw [← he, map_add, hfzero z hzU, add_zero]
  obtain ⟨k, hk⟩ := hden y hy
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hhalf : (D : ℚ) * f x = 1 / 2 := by
    dsimp [x]
    rw [map_smul, smul_eq_mul]
    field_simp [hDq, hfj]
  have h2 : (2 : ℤ) * k = 1 := by
    have hrat : (2 : ℚ) * (k : ℚ) = 1 := by rw [← hk, ← heq, hhalf]; norm_num
    exact_mod_cast hrat
  omega

end OMA.Mo430441

theorem OMA.solution : type_of% @OMA.S_mo_430441.main := by
  classical
  intro S hS
  by_contra! h
  apply OMA.Mo430441.impossible ((OMA.Mo430441.top_iff S).mp hS)
  intro s hs hsTop
  exact h (S \ {s}) Set.sdiff_subset (fun he => by
    have hm : s ∈ S \ {s} := by rwa [he]
    exact hm.2 (Set.mem_singleton s)) ((OMA.Mo430441.top_iff _).mpr hsTop)