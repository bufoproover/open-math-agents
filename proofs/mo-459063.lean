import OMAStatements.S_mo_459063
import Mathlib.Data.Nat.Factorization.Basic

namespace OMA.S_mo_459063
open scoped Classical BigOperators

lemma primitive_root_exists {d : ℕ} (hd : 2 ≤ d) :
    ∃ b k : ℕ, IsPrimitiveBase b ∧ 0 < k ∧ b ^ k = d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : IsPrimitiveBase d
    · exact ⟨d, 1, h, by omega, pow_one d⟩
    · have hex : ∃ a k : ℕ, 2 ≤ a ∧ 2 ≤ k ∧ a ^ k = d := by
        unfold IsPrimitiveBase at h
        push Not at h
        exact h hd
      obtain ⟨a, k, ha, hk, he⟩ := hex
      have had : a < d := by
        calc
          a = a ^ 1 := (pow_one a).symm
          _ < a ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
          _ = d := he
      obtain ⟨b, j, hb, hj, hbj⟩ := ih a had ha
      exact ⟨b, j * k, hb, Nat.mul_pos hj (by omega), by rw [pow_mul, hbj, he]⟩

lemma primitive_root_unique {b c j k : ℕ} (hb : IsPrimitiveBase b) (hc : IsPrimitiveBase c)
    (hj : 0 < j) (he : b ^ j = c ^ k) : b = c ∧ j = k := by
  obtain ⟨a, hba, hca⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hj.ne') he
  have ha : 2 ≤ a := by
    by_contra! hn
    have hb₂ := hb.1
    have hoa : a = 0 ∨ a = 1 := by omega
    rcases hoa with rfl | rfl
    · by_cases ht : k / j.gcd k = 0 <;> simp [zero_pow, ht] at hba <;> omega
    · simp at hba
      omega
  have hq : ∀ {d t : ℕ}, IsPrimitiveBase d → d = a ^ t → t = 1 := by
    intro d t hprim hpow
    have ht : t ≠ 0 := by
      rintro rfl
      have := hprim.1
      simp at hpow
      omega
    by_contra hn
    exact hprim.2 a t ha (by omega) hpow.symm
  have hb' : b = a := by simpa only [hq hb hba, pow_one] using hba
  have hc' : c = a := by simpa only [hq hc hca, pow_one] using hca
  have hbc := hb'.trans hc'.symm
  refine ⟨hbc, ?_⟩
  rw [← hbc] at he
  exact (strictMono_nat_of_lt_succ fun i => Nat.pow_lt_pow_right (show 1 < b from hb.1) (Nat.lt_succ_self i)).injective he

abbrev baseNat {m : ℕ} (b : Base m) : ℕ := b.val.val

lemma baseNat_inj {m : ℕ} : Function.Injective (baseNat (m := m)) := by
  intro a b h
  exact Subtype.ext (Fin.ext h)

lemma basePow_inj {m : ℕ} (b : Base m) : Function.Injective (fun k : ℕ => baseNat b ^ k) :=
  (strictMono_nat_of_lt_succ fun i => Nat.pow_lt_pow_right (show 1 < baseNat b from b.property.1) (Nat.lt_succ_self i)).injective

noncomputable def mergePowers {m : ℕ} (f : Base m → Multiset ℕ) : Multiset ℕ :=
  ∑ b, (f b).map (fun k => baseNat b ^ k)

lemma map_power_prod (b : ℕ) (s : Multiset ℕ) : (s.map (fun k => b ^ k)).prod = b ^ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, pow_add]

lemma merge_prod {m : ℕ} (f : Base m → Multiset ℕ) :
    (mergePowers f).prod = ∏ b, baseNat b ^ (f b).sum := by
  simp only [mergePowers, Multiset.prod_sum, map_power_prod]

lemma merge_gt_one {m : ℕ} (f : Base m → Multiset ℕ)
    (hf : ∀ b k, k ∈ f b → 0 < k) : ∀ d ∈ mergePowers f, 2 ≤ d := by
  intro d hd
  rw [mergePowers, Multiset.mem_sum] at hd
  obtain ⟨b, _, hb⟩ := hd
  obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hb
  exact b.property.1.trans (Nat.le_self_pow (hf b k hk).ne' _)

lemma merge_count {m : ℕ} (f : Base m → Multiset ℕ) (hf : ∀ b k, k ∈ f b → 0 < k)
    (b : Base m) (k : ℕ) : (mergePowers f).count (baseNat b ^ k) = (f b).count k := by
  change Multiset.countAddMonoidHom (baseNat b ^ k) (∑ c, (f c).map (fun j => baseNat c ^ j)) = _
  rw [map_sum, Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
  · exact Multiset.count_map_eq_count' _ _ (basePow_inj b) k
  · intro c _ hcb
    apply Multiset.count_eq_zero_of_notMem
    intro hmem
    obtain ⟨j, hj, h⟩ := Multiset.mem_map.mp hmem
    exact hcb (baseNat_inj (primitive_root_unique c.property b.property (hf c j hj) h).1)

lemma merge_inj {m : ℕ} {f g : Base m → Multiset ℕ}
    (hf : ∀ b k, k ∈ f b → 0 < k) (hg : ∀ b k, k ∈ g b → 0 < k)
    (h : mergePowers f = mergePowers g) : f = g := by
  funext b
  ext k
  rw [← merge_count f hf b k, ← merge_count g hg b k, h]

lemma merge_exists {m : ℕ} (s : Multiset ℕ) (hs : ∀ d ∈ s, 2 ≤ d ∧ d ≤ m) :
    ∃ f : Base m → Multiset ℕ, (∀ b k, k ∈ f b → 0 < k) ∧ mergePowers f = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp [mergePowers]⟩
  | cons d s ih =>
    obtain ⟨hd, hdm⟩ := hs d (Multiset.mem_cons_self _ _)
    obtain ⟨b, k, hb, hk, he⟩ := primitive_root_exists hd
    have hbm : b ≤ m := (Nat.le_self_pow hk.ne' b).trans (he ▸ hdm)
    let c : Base m := ⟨⟨b, Nat.lt_succ_of_le hbm⟩, hb⟩
    obtain ⟨f, hf, hfs⟩ := ih (fun a ha => hs a (Multiset.mem_cons_of_mem ha))
    let g (x : Base m) : Multiset ℕ := if x = c then {k} else 0
    refine ⟨fun x => g x + f x, ?_, ?_⟩
    · intro x j hj
      rcases Multiset.mem_add.mp hj with hj | hj
      · by_cases hx : x = c
        · have hjk : j = k := by simpa [g, hx] using hj
          exact hjk.symm ▸ hk
        · simp [g, hx] at hj
      · exact hf x j hj
    · have hg : mergePowers g = {d} := by
        unfold mergePowers
        rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
        · simpa [g, c] using congrArg (fun n : ℕ => ({n} : Multiset ℕ)) he
        · intro x _ hx
          simp [g, hx]
      have hadd : mergePowers (fun x => g x + f x) = mergePowers g + mergePowers f := by
        simp only [mergePowers, Multiset.map_add, Finset.sum_add_distrib]
      rw [hadd, hg, hfs]
      simp

abbrev PowerRows (m : ℕ) := Σ e : Profiles m, (b : Base m) → Nat.Partition (e.val b).val

noncomputable def rowsToFactors {m : ℕ} (r : PowerRows m) : Factorizations m := by
  let f (b : Base m) := (r.2 b).parts
  refine ⟨mergePowers f, merge_gt_one f (fun b _ h => (r.2 b).parts_pos h), ?_⟩
  rw [merge_prod]
  simpa only [f, Nat.Partition.parts_sum] using r.1.property

lemma rowsToFactors_inj {m : ℕ} : Function.Injective (rowsToFactors (m := m)) := by
  rintro ⟨e, p⟩ ⟨e', p'⟩ h
  have hp : (fun b => (p b).parts) = fun b => (p' b).parts :=
    merge_inj (fun b _ => (p b).parts_pos) (fun b _ => (p' b).parts_pos) (congrArg Subtype.val h)
  have he : e = e' := by
    apply Subtype.ext
    funext b
    apply Fin.ext
    exact ((p b).parts_sum.symm.trans (congrArg Multiset.sum (congrFun hp b))).trans (p' b).parts_sum
  subst e'
  have hpp : p = p' := funext fun b => Nat.Partition.ext (congrFun hp b)
  subst p'
  rfl

lemma rowsToFactors_surj {m : ℕ} (hm : 1 ≤ m) : Function.Surjective (rowsToFactors (m := m)) := by
  intro s
  have hs : ∀ d ∈ s.val, 2 ≤ d ∧ d ≤ m := by
    intro d hd
    refine ⟨s.property.1 d hd, Nat.le_of_dvd (by omega) ?_⟩
    rw [← s.property.2]
    exact Multiset.dvd_prod hd
  obtain ⟨f, hf, hfs⟩ := merge_exists s.val hs
  have hp : (∏ b, baseNat b ^ (f b).sum) = m := by rw [← merge_prod, hfs, s.property.2]
  have hb (b : Base m) : (f b).sum < m + 1 := by
    have hd : baseNat b ^ (f b).sum ∣ m := by
      simpa only [hp] using Finset.dvd_prod_of_mem (fun b => baseNat b ^ (f b).sum) (Finset.mem_univ b)
    have hn := Nat.le_of_dvd (show 0 < m by omega) hd
    have ht : (f b).sum < baseNat b ^ (f b).sum := Nat.lt_pow_self (show 1 < baseNat b from b.property.1)
    omega
  let e : Profiles m := ⟨fun b => ⟨(f b).sum, hb b⟩, hp⟩
  refine ⟨⟨e, fun b => ⟨f b, fun h => hf b _ h, rfl⟩⟩, Subtype.ext hfs⟩

end OMA.S_mo_459063

open OMA.S_mo_459063
open scoped Classical BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_459063.main := by
  intro m hm
  rw [← Nat.card_eq_of_bijective rowsToFactors ⟨rowsToFactors_inj, rowsToFactors_surj hm⟩]
  unfold PowerRows
  rw [Nat.card_sigma]
  simp only [Nat.card_pi]
  simp only [Nat.card_eq_fintype_card]
