import OMAStatements.S_mo_195655

namespace OMA.S_mo_195655

lemma oma_lower : lower = (⟨(0, 2), by decide⟩ : Column) := by decide
lemma oma_upper : upper = (⟨(2, 4), by decide⟩ : Column) := by decide

lemma oma_interval (x : Column) : x ∈ Set.Icc lower upper ↔ x.val.1 ≤ 2 ∧ 2 ≤ x.val.2 := by
  rw [oma_lower, oma_upper]
  change ((0 : Fin 5) ≤ x.val.1 ∧ (2 : Fin 5) ≤ x.val.2) ∧
    (x.val.1 ≤ (2 : Fin 5) ∧ x.val.2 ≤ (4 : Fin 5)) ↔ _
  have h₀ : (0 : Fin 5) ≤ x.val.1 := Fin.zero_le _
  have h₄ : x.val.2 ≤ (4 : Fin 5) := Fin.le_last _
  tauto

instance omaFintypeColumn : Fintype Column :=
  Fintype.subtype (Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2)) (by simp)

instance omaDecLTColumn : DecidableRel ((· < ·) : Column → Column → Prop) :=
  fun x y => inferInstanceAs (Decidable ((x.val.1 ≤ y.val.1 ∧ x.val.2 ≤ y.val.2) ∧
    ¬ (y.val.1 ≤ x.val.1 ∧ y.val.2 ≤ x.val.2)))

lemma oma_length (x y : Column) (h : y < x) : bruhatLength y < bruhatLength x := by
  have hle : y.val.1 ≤ x.val.1 ∧ y.val.2 ≤ x.val.2 := h.le
  have hn : ¬ (x.val.1 ≤ y.val.1 ∧ x.val.2 ≤ y.val.2) := h.not_ge
  have hx := x.property
  have hy := y.property
  simp only [Fin.le_def, Fin.lt_def] at hle hn hx hy
  unfold bruhatLength
  omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma oma_swap_support : ∀ x β : Column,
    permuteColumn (Equiv.swap β.val.1 β.val.2) x < x →
    ¬ (β.val.1 = x.val.1 ∨ β.val.1 = x.val.2) ∧ (β.val.2 = x.val.1 ∨ β.val.2 = x.val.2) := by
  decide

lemma oma_pairings (x β : Column) (h : permuteColumn (Equiv.swap β.val.1 β.val.2) x < x) :
    weightCoord x β.val.1 - weightCoord x β.val.2 = -5 := by
  obtain ⟨hp, hq⟩ := oma_swap_support x β h
  norm_num [weightCoord, hp, hq]

def oma_col (a b : ℕ) : Column :=
  if h : Fin.ofNat 5 a < Fin.ofNat 5 b then ⟨(Fin.ofNat 5 a, Fin.ofNat 5 b), h⟩
  else baseColumn

def oma_walk (x y : Column) (j : ℕ) : Column :=
  oma_col (max y.val.1.val (x.val.1.val - j))
    (x.val.2.val - (j - (x.val.1.val - y.val.1.val)))

def oma_root (x y : Column) (j : ℕ) : Column :=
  if j < x.val.1.val - y.val.1.val then oma_col (x.val.1.val - j - 1) (x.val.1.val - j)
  else oma_col (x.val.2.val - (j - (x.val.1.val - y.val.1.val)) - 1)
    (x.val.2.val - (j - (x.val.1.val - y.val.1.val)))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma oma_walk_ok : ∀ x y : Column, y < x →
    oma_walk x y 0 = x ∧ oma_walk x y (bruhatLength x - bruhatLength y) = y ∧
      ∀ j : Fin (bruhatLength x - bruhatLength y),
        oma_walk x y (j.val + 1) = permuteColumn
          (Equiv.swap (oma_root x y j.val).val.1 (oma_root x y j.val).val.2) (oma_walk x y j.val) ∧
        oma_walk x y (j.val + 1) < oma_walk x y j.val := by
  decide

lemma oma_ref (a : ℚ) (x y : Column) (h : y < x) :
    ReflectionChain a x y ↔ ∃ z : ℤ, a * 5 = z := by
  constructor
  · rintro ⟨c, β, _, _, hs⟩
    have hm := oma_length x y h
    let j : Fin (bruhatLength x - bruhatLength y) := ⟨0, by omega⟩
    obtain ⟨he, hl, z, hz⟩ := hs j
    have hp := oma_pairings (c j.castSucc) (β j) (he ▸ hl)
    rw [hp] at hz
    refine ⟨-z, ?_⟩
    push_cast
    linarith
  · rintro ⟨z, hz⟩
    obtain ⟨h₀, h₁, hs⟩ := oma_walk_ok x y h
    refine ⟨fun j => oma_walk x y j.val, fun j => oma_root x y j.val, h₀, h₁, ?_⟩
    intro j
    obtain ⟨he, hl⟩ := hs j
    refine ⟨he, hl, -z, ?_⟩
    change a * (weightCoord (oma_walk x y j.val) (oma_root x y j.val).val.1 -
      weightCoord (oma_walk x y j.val) (oma_root x y j.val).val.2) = _
    rw [oma_pairings _ _ (he ▸ hl)]
    push_cast
    linarith

def omaCuts (b : Fin 4 → Bool) : List (Fin 4) := (List.finRange 4).filter b

def omaPos (b : Fin 4 → Bool) : List (Fin 5) := 0 :: (omaCuts b).map Fin.succ

lemma oma_pos_map {α : Type*} (b : Fin 4 → Bool) (f : Fin 5 → α) :
    (omaPos b).map f = f 0 :: (omaCuts b).map (fun j => f j.succ) := by
  simp [omaPos, List.map_map, Function.comp_def]

def omaTick (j : Fin 4) : Fin 6 := j.succ.castSucc

def omaTicks (b : Fin 4 → Bool) : List (Fin 6) := 0 :: ((omaCuts b).map omaTick ++ [5])

def omaNumber (b : Fin 4 → Bool) (j : Fin 5) : Fin (omaPos b).length :=
  ⟨((omaCuts b).filter (fun i => decide (i.val < j.val))).length, by
    have h := List.length_filter_le (p := fun (i : Fin 4) => decide (i.val < j.val)) (omaCuts b)
    simpa [omaPos] using Nat.lt_succ_of_le h⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma oma_grid : ∀ b : Fin 4 → Bool,
    (∀ i j : Fin (omaTicks b).length, i < j → (omaTicks b).get i < (omaTicks b).get j) ∧
    (∀ i : Fin (omaPos b).length, omaNumber b ((omaPos b).get i) = i) ∧
    (∀ i j : Fin 5, i ≤ j → omaNumber b i ≤ omaNumber b j) ∧
    (∀ j : Fin 4, omaNumber b j.castSucc = omaNumber b j.succ ↔ b j = false) ∧
    (∀ i j : Fin (omaPos b).length, i < j → ∃ k : Fin 4,
      b k = true ∧ (omaPos b).get j = k.succ ∧ (omaPos b).get i ≤ k.castSucc) := by
  decide

lemma oma_list_map {α β : Type*} (l : List α) (f : α → β) {n : ℕ} (h : l.length = n)
    (g : Fin n → β) : List.ofFn g = l.map f ↔ ∀ i : Fin l.length, g (Fin.cast h i) = f (l.get i) := by
  subst n
  have he : List.ofFn (f ∘ fun i : Fin l.length => l[i.val]) = l.map f := by
    rw [← List.map_ofFn, List.ofFn_getElem]
  rw [← he, List.ofFn_inj]
  exact ⟨fun h i => congrFun h i, fun h => funext h⟩

lemma oma_tick_mem (b : Fin 4 → Bool) (i : Fin 6) :
    i ∈ omaTicks b ↔ i = 0 ∨ i = 5 ∨ ∃ j : Fin 4, b j = true ∧ omaTick j = i := by
  simp only [omaTicks, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false,
    omaCuts, List.mem_filter, List.mem_finRange, true_and]
  exact or_congr Iff.rfl or_comm

lemma oma_ticks_cover {r : ℕ} (k : Fin (r + 2) → Fin 6) (hk : StrictMono k)
    (h₀ : k 0 = 0) (h₁ : k (Fin.last (r+1)) = 5) :
    ∃ b : Fin 4 → Bool, omaTicks b = List.ofFn k := by
  let b : Fin 4 → Bool := fun j => decide (omaTick j ∈ List.ofFn k)
  refine ⟨b, List.Pairwise.eq_of_mem_iff ?_ hk.sortedLT_ofFn.pairwise ?_⟩
  · exact List.pairwise_iff_get.2 (fun i j hij => (oma_grid b).1 i j hij)
  · intro i
    rw [oma_tick_mem]
    constructor
    · rintro (rfl | rfl | ⟨j, hj, rfl⟩)
      · exact List.mem_ofFn.mpr ⟨0, h₀⟩
      · exact List.mem_ofFn.mpr ⟨Fin.last _, h₁⟩
      · simpa [b] using hj
    · intro hi
      by_cases hzero : i = 0
      · exact Or.inl hzero
      by_cases hlast : i = 5
      · exact Or.inr (Or.inl hlast)
      have hv₀ : i.val ≠ 0 := fun h => hzero (Fin.ext h)
      have hv₁ : i.val ≠ 5 := fun h => hlast (Fin.ext h)
      let j : Fin 4 := ⟨i.val - 1, by omega⟩
      have hj : omaTick j = i := by
        apply Fin.ext
        change i.val - 1 + 1 = i.val
        omega
      exact Or.inr (Or.inr ⟨j, by simpa [b, hj] using hi, hj⟩)

def omaFrac (i : Fin 6) : ℚ := (i.val : ℚ) / 5

lemma oma_frac_strict : StrictMono omaFrac := by
  intro i j h
  have hv : (i.val : ℚ) < (j.val : ℚ) := by exact_mod_cast (show i.val < j.val from h)
  exact div_lt_div_of_pos_right hv (by norm_num)

lemma oma_tick_map (b : Fin 4 → Bool) : (omaTicks b).map omaFrac =
    0 :: ((omaCuts b).map (fun j => ((j.val : ℚ) + 1) / 5) ++ [1]) := by
  simp [omaTicks, omaFrac, List.map_map, Function.comp_def, omaTick, Nat.cast_add]

lemma oma_breakpoints {r : ℕ} {τ : Fin (r + 1) → Column} {a : Fin (r + 2) → ℚ}
    (hs : StandardLS τ a) : ∃ k : Fin (r + 2) → Fin 6,
      StrictMono k ∧ k 0 = 0 ∧ k (Fin.last (r+1)) = 5 ∧ ∀ i, a i = omaFrac (k i) := by
  classical
  obtain ⟨hτ, ha, h₀, h₁, _, _, href⟩ := hs
  have hint : ∀ i, ∃ z : ℤ, a i * 5 = z := by
    intro i
    by_cases hi : i = 0
    · exact ⟨0, by simp [hi, h₀]⟩
    by_cases hj : i = Fin.last (r + 1)
    · exact ⟨5, by simp [hj, h₁]⟩
    have hv₀ : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have hv₁ : i.val ≠ r + 1 := fun h => hj (Fin.ext h)
    let j : Fin r := ⟨i.val - 1, by omega⟩
    have he : j.succ.castSucc = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
    rw [← he]
    exact (oma_ref _ (τ j.castSucc) (τ j.succ) (hτ Fin.castSucc_lt_succ)).mp (href j)
  have hk : ∀ i, ∃ k : Fin 6, a i = omaFrac k := by
    intro i
    obtain ⟨z, hz⟩ := hint i
    have ha₀ := ha.monotone (Fin.zero_le i)
    have ha₁ := ha.monotone (Fin.le_last i)
    rw [h₀] at ha₀
    rw [h₁] at ha₁
    have hz₀ : (0 : ℚ) ≤ (z : ℚ) := by linarith
    have hz₅ : (z : ℚ) ≤ 5 := by linarith
    have hn : 0 ≤ z := by exact_mod_cast hz₀
    lift z to ℕ using hn
    have hn₅ : z ≤ 5 := by exact_mod_cast hz₅
    refine ⟨⟨z, by omega⟩, ?_⟩
    change a i = (z : ℚ) / 5
    push_cast at hz
    linarith
  choose k hk using hk
  refine ⟨k, ?_, oma_frac_strict.injective ((hk 0).symm.trans (h₀.trans ?_)),
    oma_frac_strict.injective ((hk _).symm.trans (h₁.trans ?_)), hk⟩
  · intro i j hij
    have hl := ha hij
    rw [hk i, hk j] at hl
    exact oma_frac_strict.lt_iff_lt.mp hl
  · norm_num [omaFrac]
  · norm_num [omaFrac, Fin.val_ofNat]

lemma oma_expand {r : ℕ} {τ : Fin (r + 1) → Column} {a : Fin (r + 2) → ℚ}
    (hs : StandardLS τ a) : ∃ t : Fin 5 → Column, Admissible t ∧ Merges t τ a := by
  obtain ⟨k, hk, hk₀, hk₁, ha⟩ := oma_breakpoints hs
  obtain ⟨b, hb⟩ := oma_ticks_cover k hk hk₀ hk₁
  have hl : (omaPos b).length = r + 1 := by
    have h := congrArg List.length hb
    simp [omaTicks, omaPos] at h ⊢
    omega
  let t : Fin 5 → Column := fun j => τ (Fin.cast hl (omaNumber b j))
  have hchange : (fun j : Fin 4 => decide (t j.castSucc ≠ t j.succ)) = b := by
    funext j
    have he : t j.castSucc = t j.succ ↔ b j = false := by
      change (τ _ = τ _) ↔ _
      rw [hs.1.injective.eq_iff, Fin.cast_inj]
      exact (oma_grid b).2.2.2.1 j
    cases hj : b j <;> simp_all
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    exact hs.1.antitone ((oma_grid b).2.2.1 i j hij)
  · intro j
    apply (oma_interval _).mp
    exact ⟨hs.2.2.2.2.2.1.trans (hs.1.antitone (Fin.le_last _)),
      (hs.1.antitone (Fin.zero_le _)).trans hs.2.2.2.2.1⟩
  · unfold Merges
    dsimp only
    rw [hchange]
    constructor
    · change List.ofFn τ = t 0 :: (omaCuts b).map (fun j => t j.succ)
      rw [← oma_pos_map b t]
      apply (oma_list_map _ _ hl _).2
      intro i
      simp only [t, (oma_grid b).2.1 i]
    · change List.ofFn a = 0 :: ((omaCuts b).map _ ++ [1])
      rw [← oma_tick_map, hb, List.map_ofFn, List.ofFn_inj]
      exact funext ha

lemma oma_compress {r : ℕ} {τ : Fin (r + 1) → Column} {a : Fin (r + 2) → ℚ}
    (t : Fin 5 → Column) (ht : Admissible t) (hm : Merges t τ a) : StandardLS τ a := by
  let b : Fin 4 → Bool := fun j => decide (t j.castSucc ≠ t j.succ)
  have ht' : List.ofFn τ = (omaPos b).map t := hm.1.trans (oma_pos_map b t).symm
  have ha : List.ofFn a = (omaTicks b).map omaFrac := hm.2.trans (oma_tick_map b).symm
  have htl : (omaPos b).length = r + 1 := by
    simpa using (congrArg List.length ht').symm
  have hal : (omaTicks b).length = r + 2 := by
    simpa using (congrArg List.length ha).symm
  have htg := (oma_list_map _ _ htl _).1 ht'
  have hag := (oma_list_map _ _ hal _).1 ha
  have hτ : StrictAnti τ := by
    intro i j hij
    let i' := Fin.cast htl.symm i
    let j' := Fin.cast htl.symm j
    obtain ⟨k, hb, hk, hik⟩ := (oma_grid b).2.2.2.2 i' j' hij
    have hn : t k.castSucc ≠ t k.succ := of_decide_eq_true hb
    have hlt := lt_of_le_of_ne (ht.1 (Fin.castSucc_le_succ k)) (Ne.symm hn)
    have hi := htg i'
    have hj := htg j'
    simp only [i', j', Fin.cast_cast, Fin.cast_refl, id_eq] at hi hj
    change τ i = t ((omaPos b).get i') at hi
    change τ j = t ((omaPos b).get j') at hj
    rw [hi, hj, hk]
    exact hlt.trans_le (ht.1 hik)
  have hmono : StrictMono a := by
    intro i j hij
    have hi := hag (Fin.cast hal.symm i)
    have hj := hag (Fin.cast hal.symm j)
    simp only [Fin.cast_cast, Fin.cast_refl, id_eq] at hi hj
    rw [hi, hj]
    exact oma_frac_strict ((oma_grid b).1 _ _ hij)
  have hmem : ∀ i, τ i ∈ Set.Icc lower upper := by
    intro i
    have h : τ i ∈ (omaPos b).map t := by
      rw [← ht']
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    obtain ⟨j, _, hj⟩ := List.mem_map.mp h
    rw [← hj]
    exact (oma_interval _).2 (ht.2 j)
  have h₀ : a 0 = 0 := by
    have h := congrArg List.head? ha
    rw [List.ofFn_succ] at h
    simpa [omaTicks, omaFrac] using h
  have h₁ : a (Fin.last (r + 1)) = 1 := by
    have h := congrArg List.getLast? hm.2
    have hh : (List.ofFn a).getLast? = some (a (Fin.last (r + 1))) := by
      rw [List.getLast?_eq_some_getLast (by simp), List.getLast_ofFn]
      rfl
    rw [hh] at h
    have hlast (l : List ℚ) : (0 :: (l ++ [1])).getLast? = some 1 := by
      change ((0 :: l) ++ [1]).getLast? = some 1
      rw [List.getLast?_append]
      rfl
    exact Option.some.inj (h.trans (hlast _))
  refine ⟨hτ, hmono, h₀, h₁, (hmem 0).2, (hmem _).1, ?_⟩
  intro i
  apply (oma_ref _ (τ i.castSucc) (τ i.succ) (hτ Fin.castSucc_lt_succ)).2
  have h : a i.succ.castSucc ∈ (omaTicks b).map omaFrac := by
    rw [← ha]
    exact List.mem_ofFn.mpr ⟨_, rfl⟩
  obtain ⟨j, _, hj⟩ := List.mem_map.mp h
  refine ⟨(j.val : ℤ), ?_⟩
  rw [← hj]
  push_cast
  unfold omaFrac
  ring

noncomputable def omaU (i : Fin 5) : ℂ := if i ≤ 2 then 1 else 0
noncomputable def omaV (i : Fin 5) : ℂ := if 2 ≤ i then 1 else 0
noncomputable def omaDet (x : Column) : ℂ :=
  omaU x.val.1 * omaV x.val.2 - omaU x.val.2 * omaV x.val.1

lemma oma_value (x : Column) : omaDet x = if x.val.1 ≤ 2 ∧ 2 ≤ x.val.2 then 1 else 0 := by
  have h : omaU x.val.2 * omaV x.val.1 = 0 := by
    by_cases hj : x.val.2 ≤ 2
    · have hi : ¬ (2 : Fin 5) ≤ x.val.1 := fun hi => (not_le_of_gt x.property) (hj.trans hi)
      simp [omaV, hi]
    · simp [omaU, hj]
  rw [omaDet, h, sub_zero]
  by_cases hi : x.val.1 ≤ 2 <;> by_cases hj : 2 ≤ x.val.2 <;> simp [omaU, omaV, hi, hj]

lemma oma_eval_ideal : richardsonIdeal ≤ RingHom.ker (MvPolynomial.eval omaDet) := by
  rw [richardsonIdeal, Ideal.span_le]
  rintro f (⟨i,j,k,l,hij,hjk,hkl,rfl⟩ | ⟨x,hx,rfl⟩)
  · apply RingHom.mem_ker.mpr
    simp only [map_add, map_sub, map_mul, pluckerVar, MvPolynomial.eval_X, omaDet]
    ring
  · apply RingHom.mem_ker.mpr
    rw [MvPolynomial.eval_X, oma_value, if_neg]
    exact fun h => hx ((oma_interval x).2 h)

lemma oma_monomial (t : Fin 5 → Column) (ht : Admissible t) : pathMonomial t ≠ 0 := by
  let ev := Ideal.Quotient.lift richardsonIdeal (MvPolynomial.eval omaDet)
    (fun _ hf => RingHom.mem_ker.mp (oma_eval_ideal hf))
  intro hz
  have h := congrArg ev hz
  simp only [pathMonomial, map_prod, map_zero, ev, Ideal.Quotient.lift_mk, MvPolynomial.eval_X,
    oma_value, if_pos (ht.2 _), Finset.prod_const_one] at h
  exact one_ne_zero h

end OMA.S_mo_195655

open OMA.S_mo_195655

theorem OMA.solution : type_of% @OMA.S_mo_195655.main := by
  exact ⟨fun _ _ _ => ⟨oma_expand, fun ⟨t, ht, hm⟩ => oma_compress t ht hm⟩, oma_monomial⟩