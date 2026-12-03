import OMAStatements.S_mo_277981

open scoped BigOperators

namespace OMA.S_mo_277981

def countPools {n : ℕ} (C : Finset (Scenario n × Scenario n)) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun pool => (C.filter (fun c => adverse pool c.1 ≠ adverse pool c.2)).card = 0)

lemma mem_countPools {n : ℕ} (C : Finset (Scenario n × Scenario n)) (p : Finset (Fin n)) :
    p ∈ countPools C ↔ ∀ c ∈ C, adverse p c.1 = adverse p c.2 := by
  simp [countPools, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

lemma count_eq_card (n m : ℕ) : ∃ s : Finset (Fin m → Finset (Fin n)),
    (∀ d, d ∈ s ↔ IdentifiesPoison d) ∧ separatingDesignCount n m = (s.card : ℤ) := by
  classical
  let bad (c : Scenario n × Scenario n) : Finset (Fin m → Finset (Fin n)) :=
    Finset.univ.filter (fun d => (fun i => adverse (d i) c.1) = (fun i => adverse (d i) c.2))
  refine ⟨(conflicts n).inf (fun c => (bad c)ᶜ), ?_, ?_⟩
  · intro d
    simp only [Finset.mem_inf, Finset.mem_compl, bad, Finset.mem_filter, Finset.mem_univ,
      true_and, IdentifiesPoison]
  · rw [Finset.inclusion_exclusion_card_inf_compl]
    unfold separatingDesignCount
    refine Finset.sum_congr rfl (fun C _ => ?_)
    have hC : C.inf bad = Fintype.piFinset (fun _ : Fin m => countPools C) := by
      ext d
      simp only [Finset.mem_inf, bad, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset, mem_countPools]
      exact ⟨fun h i c hc => congrFun (h c hc) i, fun h c hc => funext (fun i => h i c hc)⟩
    rw [hC, Fintype.card_piFinset_const, Nat.cast_pow]
    rfl

lemma count_zero (n m : ℕ) : separatingDesignCount n m = 0 ↔
    ¬ ∃ d : Fin m → Finset (Fin n), IdentifiesPoison d := by
  obtain ⟨s, hs, hcard⟩ := count_eq_card n m
  rw [hcard]
  simp only [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, hs, not_exists]

lemma design_mono {n a b : ℕ} (h : a ≤ b)
    (d : Fin a → Finset (Fin n)) (hd : IdentifiesPoison d) :
    ∃ d' : Fin b → Finset (Fin n), IdentifiesPoison d' := by
  let e : Fin b → Finset (Fin n) := fun i => if hi : i.val < a then d ⟨i.val, hi⟩ else ∅
  refine ⟨e, ?_⟩
  intro c hc he
  apply hd c hc
  funext i
  have hi := congrFun he (Fin.castLE h i)
  simpa [e, i.isLt] using hi

lemma single_adverse {n : ℕ} (b : Fin n) (x : Scenario n) (hx : x.1 ≠ x.2) :
    adverse ({b} : Finset (Fin n)) x = decide (x.1 = b) := by
  by_cases h : x.1 = b
  · have hh : x.2 ≠ b := fun he => hx (h.trans he.symm)
    simp [adverse, h, hh]
  · simp [adverse, h]

lemma design_bound (n : ℕ) : ∃ d : Fin (n - 1) → Finset (Fin n), IdentifiesPoison d := by
  let f : Fin (n - 1) → Finset (Fin n) := fun i => {Fin.castLE (by omega) i}
  refine ⟨f, ?_⟩
  intro c hc he
  have ⟨h₁, h₂, h₁₂⟩ := (Finset.mem_filter.mp hc).2
  by_cases hp : c.1.1.val < n - 1
  · have h := congrFun he ⟨c.1.1.val, hp⟩
    change adverse {c.1.1} c.1 = adverse {c.1.1} c.2 at h
    simp [single_adverse, h₁, h₂, Ne.symm h₁₂] at h
  · have hq : c.2.1.val < n - 1 := by
      by_contra! hh
      apply h₁₂
      apply Fin.ext
      have ha := c.1.1.isLt
      have hb := c.2.1.isLt
      omega
    have h := congrFun he ⟨c.2.1.val, hq⟩
    change adverse {c.2.1} c.1 = adverse {c.2.1} c.2 at h
    simp [single_adverse, h₁, h₂, h₁₂] at h

end OMA.S_mo_277981

open OMA.S_mo_277981

theorem OMA.solution : type_of% @OMA.S_mo_277981.main := by
  classical
  intro n _
  let P (m : ℕ) : Prop := ∃ d : Fin m → Finset (Fin n), IdentifiesPoison d
  have he : ∃ m, P m := ⟨n - 1, design_bound n⟩
  let k := Nat.find he
  have hk : P k := Nat.find_spec he
  have hkb : k ≤ n - 1 := Nat.find_min' he (design_bound n)
  have hz (m : ℕ) : separatingDesignCount n m = 0 ↔ m < k := by
    rw [count_zero]
    change (¬ P m) ↔ m < k
    constructor
    · intro hm
      by_contra! h
      obtain ⟨d, hd⟩ := hk
      exact hm (design_mono h d hd)
    · exact Nat.find_min he
  have hs : (∑ m ∈ Finset.range (n - 1), if separatingDesignCount n m = 0 then (1 : ℕ) else 0) = k := by
    simp_rw [hz]
    rw [← Finset.sum_filter]
    have hf : (Finset.range (n - 1)).filter (fun m => m < k) = Finset.range k := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf]
    simp
  rw [hs]
  refine ⟨hk, ?_⟩
  intro m hm
  exact Nat.find_min' he hm
