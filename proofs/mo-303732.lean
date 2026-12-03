import OMAStatements.S_mo_303732

open scoped BigOperators
open Finset

namespace OMA

noncomputable def moChar {p : ℕ} (ω : ℂ) (t : ZMod p) : ℂ := ω ^ t.val

noncomputable def moWeight {p : ℕ} (ω : ℂ) (t : ZMod p) : ℂ := 1 - moChar ω (-t)

noncomputable def moValue {F : Type*} [DecidableEq F] [Zero F]
    (u : F → ℂ) (n : ℂ) (q : F × F) : ℂ :=
  (if q.2 = 0 then u q.1 else 0) + (if q.1 = 0 then u q.2 else 0) -
    (if q.1 = q.2 then u q.1 else 0) - (if q.1 = 0 ∧ q.2 = 0 then n else 0)

def moSet (F : Type*) [Fintype F] [DecidableEq F] [Zero F] : Finset (F × F) :=
  (univ.image fun t : F => (t, 0)) ∪
    ((univ.erase (0 : F)).image fun t => (0, t)) ∪
    ((univ.erase (0 : F)).image fun t => (t, t))

lemma moMem {F : Type*} [Fintype F] [DecidableEq F] [Zero F] (a b : F) :
    (a, b) ∈ moSet F ↔ b = 0 ∨ a = 0 ∨ a = b := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  all_goals simp [moSet, Prod.ext_iff, ha, hb, eq_comm (a := a), eq_comm (a := (0 : F))]

lemma moCard {p : ℕ} [NeZero p] : (moSet (ZMod p)).card < 3 * p := by
  have hn : (univ : Finset (ZMod p)).card = p := by simp [ZMod.card]
  have he : ((univ : Finset (ZMod p)).erase 0).card = p - 1 := by
    rw [card_erase_of_mem (mem_univ _), hn]
  unfold moSet
  calc
    _ ≤ _ := card_union_le _ _
    _ ≤ p + (p - 1) + (p - 1) := by
      have h₁ := card_union_le (univ.image fun t : ZMod p => (t, (0 : ZMod p)))
        ((univ.erase (0 : ZMod p)).image fun t => ((0 : ZMod p), t))
      have h₂ := card_image_le (s := (univ : Finset (ZMod p))) (f := fun t => (t, (0 : ZMod p)))
      have h₃ := card_image_le (s := (univ.erase (0 : ZMod p))) (f := fun t => ((0 : ZMod p), t))
      have h₄ := card_image_le (s := (univ.erase (0 : ZMod p))) (f := fun t => (t, t))
      omega
    _ < _ := by have := NeZero.ne p; omega

lemma moFiber {A B : Type*} [DecidableEq A] [Fintype B] (S : Finset A)
    (P : A → Prop) [DecidablePred P] (f : A → ℂ) (g : B → A)
    (hi : Function.Injective g) (hg : ∀ a, P a ↔ ∃ b, g b = a)
    (hf : ∀ a, a ∉ S → f a = 0) :
    (∑ s ∈ S.attach.filter (fun s => P s.val), f s.val) = ∑ t, f (g t) := by
  have ha : (∑ s ∈ S.attach.filter (fun s => P s.val), f s.val) =
      ∑ a ∈ S.filter P, f a := by
    simp only [sum_filter]
    exact sum_attach S (fun a => if P a then f a else 0)
  rw [ha, ← sum_image (fun a _ b _ h => hi h)]
  apply sum_subset
  · intro a ha
    simp only [mem_filter] at ha
    simpa using (hg a).mp ha.2
  · intro a ha hs
    apply hf
    intro hm
    apply hs
    simp only [mem_filter, hm, true_and]
    exact (hg a).mpr (by simpa using ha)

lemma moCharSum {p : ℕ} [NeZero p] {ω : ℂ} (hω : IsPrimitiveRoot ω p) (hp : 1 < p) :
    (∑ t : ZMod p, moChar ω t) = 0 := by
  calc
    _ = ∑ i ∈ range p, ω ^ i := by
      apply sum_bij (fun t _ => t.val)
      · intro t ht
        exact mem_range.mpr (ZMod.val_lt t)
      · intro a ha b hb h
        exact ZMod.val_injective p h
      · intro i hi
        exact ⟨(i : ZMod p), mem_univ _, ZMod.val_cast_of_lt (mem_range.mp hi)⟩
      · intros
        rfl
    _ = 0 := hω.geom_sum_eq_zero hp

lemma moCharMul {p : ℕ} [NeZero p] {ω : ℂ} (hω : IsPrimitiveRoot ω p) (t : ZMod p) :
    moChar ω t * moChar ω (-t) = 1 := by
  by_cases h : t = 0
  · simp [h, moChar]
  · letI : NeZero t := ⟨h⟩
    unfold moChar
    rw [← pow_add, ZMod.val_neg_of_ne_zero, Nat.add_sub_of_le (ZMod.val_lt t).le, hω.pow_eq_one]

lemma moWeightNe {p : ℕ} [NeZero p] {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (t : ZMod p) (ht : t ≠ 0) : moWeight ω t ≠ 0 := by
  intro h
  have hv : ω ^ (-t).val = 1 := (sub_eq_zero.mp h).symm
  have hd := hω.dvd_of_pow_eq_one _ hv
  have hpos : 0 < (-t).val := ZMod.val_pos.mpr (neg_ne_zero.mpr ht)
  exact (not_lt_of_ge (Nat.le_of_dvd hpos hd)) (ZMod.val_lt _)

lemma moValueSymm {F : Type*} [DecidableEq F] [Zero F]
    (u : F → ℂ) (n : ℂ) (a b : F) : moValue u n (a, b) = moValue u n (b, a) := by
  by_cases h : a = b
  · simp [h]
  · simp [moValue, h, Ne.symm h, and_comm, add_comm]

lemma moRow {F : Type*} [Fintype F] [DecidableEq F] [Zero F] (u : F → ℂ) (n : ℂ)
    (hs : (∑ t, u t) = n) (h0 : u 0 = 0) (c : F) :
    (∑ t, moValue u n (t, c)) = 0 := by
  classical
  by_cases hc : c = 0
  · subst c
    have h : ∀ t, moValue u n (t, 0) = u t - (if t = 0 then n else 0) := by
      intro t
      by_cases ht : t = 0 <;> simp [moValue, ht, h0]
    simp [h, sum_sub_distrib, hs]
  · have h : ∀ t, moValue u n (t, c) =
        (if t = 0 then u c else 0) - (if t = c then u c else 0) := by
      intro t
      by_cases ht : t = c <;> simp [moValue, ht, hc]
    simp [h, sum_sub_distrib]

lemma moDiag {p : ℕ} [Fact p.Prime] [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (hχ : (∑ t : ZMod p, moChar ω t) = 0) (c : ZMod p) :
    (∑ t : ZMod p, moChar ω t * moValue (moWeight ω) (p : ℂ) (t, t - c)) = 0 := by
  classical
  have hmul (t : ZMod p) : moChar ω t * moWeight ω t = moChar ω t - 1 := by
    rw [moWeight, mul_sub, mul_one, moCharMul hω]
  by_cases hc : c = 0
  · subst c
    have h (t : ZMod p) : moChar ω t * moValue (moWeight ω) (p : ℂ) (t, t) =
        (1 - moChar ω t) - (if t = 0 then (p : ℂ) else 0) := by
      by_cases ht : t = 0
      · simp [ht, moChar, moValue, moWeight]
      · simp [ht, moValue, mul_neg, hmul]
    simp [h, sum_sub_distrib, hχ, ZMod.card]
  · have h (t : ZMod p) : moChar ω t * moValue (moWeight ω) (p : ℂ) (t, t - c) =
        (if t = c then moChar ω c - 1 else 0) + (if t = 0 then moWeight ω (-c) else 0) := by
      have hd : t ≠ t - c := by
        intro e
        apply hc
        linear_combination e
      by_cases ht : t = c
      · subst t
        simpa [moValue, hc] using hmul c
      · by_cases hz : t = 0
        · subst t
          simp [moValue, moChar, hc, Ne.symm hc]
        · simp [moValue, ht, hz, hd, sub_eq_zero]
    simp [h, sum_add_distrib, moWeight]

end OMA

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_303732.main := by
  intro p hp hp10 ω hω
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let S := OMA.moSet (ZMod p)
  let u : ZMod p → ℂ := OMA.moWeight ω
  let v := OMA.moValue u (p : ℂ)
  let χ : ZMod p → ℂ := OMA.moChar ω
  have hχ : (∑ t, χ t) = 0 := OMA.moCharSum hω (by omega)
  have hu0 : u 0 = 0 := by simp [u, OMA.moWeight, OMA.moChar]
  have hus : (∑ t, u t) = (p : ℂ) := by
    have hn : (∑ t, χ (-t)) = ∑ t, χ t := Equiv.sum_comp (Equiv.neg (ZMod p)) χ
    change (Finset.univ.sum (fun t : ZMod p => (1 : ℂ) - χ (-t))) = (p : ℂ)
    simp [sum_sub_distrib, hn, hχ, ZMod.card]
  have hv (q : ZMod p × ZMod p) (hq : q ∉ S) : v q = 0 := by
    obtain ⟨a,b⟩ := q
    have hn := not_or.mp (mt (OMA.moMem a b).mpr hq)
    have hm := not_or.mp hn.2
    simp [v, OMA.moValue, hn.1, hm.1, hm.2]
  refine ⟨S, fun s => v s.val, OMA.moCard, ?_, ?_, ?_, ?_⟩
  · intro c
    change (∑ s ∈ S.attach.filter (fun s => s.val.2 = c), v s.val) = 0
    rw [OMA.moFiber S (fun q => q.2 = c) v (fun t => (t, c))
      (fun a b h => congrArg Prod.fst h) (by rintro ⟨a,b⟩; simp [Prod.ext_iff, eq_comm]) hv]
    exact OMA.moRow u _ hus hu0 c
  · intro c
    change (∑ s ∈ S.attach.filter (fun s => s.val.1 = c), v s.val) = 0
    rw [OMA.moFiber S (fun q => q.1 = c) v (fun t => (c, t))
      (fun a b h => congrArg Prod.snd h) (by rintro ⟨a,b⟩; simp [Prod.ext_iff, eq_comm]) hv]
    simpa only [v, OMA.moValueSymm u (p : ℂ) c] using OMA.moRow u _ hus hu0 c
  · intro c
    change (∑ s ∈ S.attach.filter (fun s => s.val.1 - s.val.2 = c), χ s.val.1 * v s.val) = 0
    rw [OMA.moFiber S (fun q => q.1 - q.2 = c) (fun q => χ q.1 * v q) (fun t => (t, t - c))
      (fun a b h => congrArg Prod.fst h) (by
        rintro ⟨a,b⟩
        change a - b = c ↔ ∃ t, (t, t - c) = (a,b)
        constructor
        · intro h
          refine ⟨a, Prod.ext rfl ?_⟩
          change a - c = b
          linear_combination h
        · rintro ⟨t,h⟩
          have ht : t = a := congrArg Prod.fst h
          subst t
          have hb : a - c = b := congrArg Prod.snd h
          linear_combination hb)
      (fun q hq => by rw [hv q hq, mul_zero])]
    exact OMA.moDiag hω hχ c
  · rintro ⟨a,b⟩ ⟨d,e⟩ hd
    have ha (t : ZMod p) : v (t, 0) ≠ 0 := by
      by_cases ht : t = 0
      · have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
        simpa [v, OMA.moValue, ht, hu0] using hpC
      · simpa [v, OMA.moValue, ht] using OMA.moWeightNe hω t ht
    by_cases he : e = 0
    · subst e
      have hd0 : d ≠ 0 := by
        intro h
        apply hd
        simp [h]
      refine ⟨-a / d, ⟨(0,b), (OMA.moMem 0 b).mpr (Or.inr (Or.inl rfl))⟩, ?_, ?_⟩
      · apply Prod.ext
        · change 0 = a + (-a / d) * d
          rw [div_mul_cancel₀ _ hd0, add_neg_cancel]
        · change b = b + (-a / d) * 0
          simp
      · change v (0,b) ≠ 0
        rw [show v (0,b) = v (b,0) from OMA.moValueSymm u (p : ℂ) 0 b]
        exact ha b
    · let t := -b / e
      refine ⟨t, ⟨(a + t*d,0), (OMA.moMem _ _).mpr (Or.inl rfl)⟩, ?_, ha _⟩
      apply Prod.ext
      · rfl
      · change 0 = b + (-b / e) * e
        rw [div_mul_cancel₀ _ he, add_neg_cancel]
