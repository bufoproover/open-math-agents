import OMAStatements.S_mo_408912

open Set MeasureTheory
open scoped Pointwise BigOperators

namespace OMA.Minkowski

abbrev Digit := Fin 32

lemma digits_measurable (n : ℕ) : Measurable (fun x : ℝ => x.digits 32 n) := by
  unfold Real.digits
  exact (measurable_of_countable (Fin.ofNat 32)).comp ((measurable_id.mul_const _).nat_floor)

lemma ofDigits_measurable {α : Type} [MeasurableSpace α] {f : α → ℕ → Digit}
    (h : ∀ i, Measurable (fun x => f x i)) : Measurable (fun x => Real.ofDigits (f x)) := by
  apply Measurable.tsum
  intro i
  exact ((measurable_of_countable (fun j : Digit => (j.val : ℝ))).comp (h i)).mul_const _

lemma digit_int (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    ((x.digits 32 n).val : ℤ) = ⌊x * (32 : ℝ) ^ (n + 1)⌋ % 32 := by
  simp only [Real.digits, Fin.val_ofNat, Int.natCast_mod]
  rw [Int.natCast_floor_eq_floor (by positivity)]
  norm_num

lemma prefix_sum_integral (d : ℕ → Digit) (n : ℕ) :
    ∃ z : ℤ, (32 : ℝ)^n * ∑ i ∈ Finset.range n, Real.ofDigitsTerm d i = z := by
  refine ⟨∑ i ∈ Finset.range n, ((d i).val : ℤ) * 32^(n - (i + 1)), ?_⟩
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h₁ : i + 1 ≤ n := by simpa [Nat.succ_le_iff] using hi
  rw [show (32 : ℝ)^n = (32 : ℝ)^(n - (i + 1)) * 32^(i + 1) by rw [← pow_add, Nat.sub_add_cancel h₁]]
  simp only [Real.ofDigitsTerm, Nat.cast_ofNat]
  field_simp

lemma shifted_sum (d : ℕ → Digit) (n : ℕ) :
    ∃ z : ℤ, ((32 : ℝ) ^ (n+1)) * Real.ofDigits d = (32 * z : ℤ) + (d n).val +
      Real.ofDigits (fun i => d (i + (n+1))) := by
  obtain ⟨z, hz⟩ := prefix_sum_integral d n
  refine ⟨z, ?_⟩
  rw [Real.ofDigits_eq_sum_add_ofDigits d (n+1), Finset.sum_range_succ, mul_add, mul_add]
  rw [show (32 : ℝ)^(n+1) * ∑ i ∈ Finset.range n, Real.ofDigitsTerm d i = 32 * z by
    rw [pow_succ, mul_comm ((32 : ℝ)^n), mul_assoc, hz]]
  push_cast
  simp only [Real.ofDigitsTerm, Nat.cast_ofNat]
  field_simp

lemma zero_digit_add {d e : ℕ → Digit} {n : ℕ} (hd : d n = 0) (he : e n = 0) :
    (((Real.ofDigits d + Real.ofDigits e).digits 32 n).val ≤ 2) := by
  obtain ⟨z, hz⟩ := shifted_sum d n
  obtain ⟨w, hw⟩ := shifted_sum e n
  let t := Real.ofDigits (fun i => d (i + (n+1))) + Real.ofDigits (fun i => e (i + (n+1)))
  have ht : (0 : ℝ) ≤ t := add_nonneg (Real.ofDigits_nonneg _) (Real.ofDigits_nonneg _)
  have hT : t ≤ 2 := by
    have h₁ := Real.ofDigits_le_one (fun i => d (i + (n+1)))
    have h₂ := Real.ofDigits_le_one (fun i => e (i + (n+1)))
    dsimp [t]
    linarith
  have H : (Real.ofDigits d + Real.ofDigits e) * (32:ℝ)^(n+1) = t + ↑(32*(z+w) : ℤ) := by
    rw [mul_comm, mul_add, hz, hw, hd, he]
    dsimp [t]
    push_cast
    simp
    ring
  have D := digit_int _ (add_nonneg (Real.ofDigits_nonneg d) (Real.ofDigits_nonneg e)) n
  rw [H, Int.floor_add_intCast] at D
  have h₄ : (⌊t⌋:ℤ) ≤ 2 := by exact_mod_cast ((Int.floor_le t).trans hT)
  have h₅ : (0:ℤ) ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht
  omega

noncomputable def shiftConst (j : Fin 5) : ℝ := 5 * j.val / 31
noncomputable def shift (j : Fin 5) (x : ℝ) : ℝ := Int.fract (x + shiftConst j)

lemma shift_unit (j : Fin 5) (x : ℝ) : shift j x ∈ Ico 0 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma pow_form (n : ℕ) : ∃ z : ℤ, (32:ℤ)^n = 31*z+1 := by
  induction n with
  | zero => exact ⟨0, by norm_num⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨32*z+1, by rw [pow_succ,hz]; ring⟩

lemma shift_digit (x : ℝ) (i : ℕ) (j : Fin 5) :
    ∃ d : ℤ, (0 ≤ d ∧ d ≤ 1) ∧ ((shift j x).digits 32 i).val =
        (⌊x * (32 : ℝ)^(i+1)⌋ + 5*(j.val : ℤ) + d) % 32 := by
  obtain ⟨z,hz⟩ := pow_form (i+1)
  let u := x * (32:ℝ)^(i+1)
  let c := shiftConst j
  have hc : 0 ≤ c ∧ c < 1 := by
    have h := j.isLt
    have h' : (j.val : ℝ) < 5 := by exact_mod_cast h
    constructor
    · dsimp [c, shiftConst]; positivity
    · dsimp [c, shiftConst]; linarith
  let d := ⌊Int.fract u + c⌋
  have hd : 0 ≤ d ∧ d ≤ 1 := by
    have hl := Int.fract_nonneg u
    have hu := Int.fract_lt_one u
    refine ⟨Int.floor_nonneg.mpr (by linarith [hc.1]), ?_⟩
    have hh : ⌊Int.fract u + c⌋ < (2:ℤ) := Int.floor_lt.mpr (by norm_num; linarith [hc.2])
    change ⌊Int.fract u + c⌋ ≤ 1
    omega
  refine ⟨d,hd,?_⟩
  rw [digit_int _ (shift_unit j x).1]
  have hpower : (32:ℝ)^(i+1) = 31 * (z:ℝ) + 1 := by exact_mod_cast hz
  have E : shift j x * (32 : ℝ)^(i+1) = Int.fract u + c +
      (↑(⌊u⌋ + 5 * (j.val : ℤ) * z - ⌊x+c⌋ * (32:ℤ)^(i+1) : ℤ) : ℝ) := by
    push_cast
    unfold shift
    change Int.fract (x+c) * (32:ℝ)^(i+1) = _
    unfold Int.fract
    dsimp only [u,c,shiftConst]
    rw [hpower]
    ring
  rw [E, Int.floor_add_intCast]
  change (d + (⌊u⌋ + 5 * (j.val : ℤ) * z - ⌊x+c⌋ * (32:ℤ)^(i+1))) % 32 = _
  have h32 : (32:ℤ)^(i+1) % 32 = 0 := by rw [pow_succ]; simp
  have hZ : z % 32 = 1 := by rw [hz] at h32; omega
  have hA : (5 * (j.val : ℤ) * z) % 32 = (5 * (j.val : ℤ)) % 32 := by
    rw [Int.mul_emod (5 * (j.val : ℤ)) z, hZ, mul_one, Int.emod_emod]
  have hB : (⌊x+c⌋ * (32:ℤ)^(i+1)) % 32 = 0 := by
    rw [Int.mul_emod ⌊x+c⌋, h32, mul_zero, Int.zero_emod]
  have hInner : (⌊u⌋ + 5 * (j.val : ℤ) * z - ⌊x+c⌋ * (32:ℤ)^(i+1)) % 32 =
      (⌊u⌋ + 5 * (j.val : ℤ)) % 32 := by
    rw [Int.sub_emod, hB, sub_zero, Int.emod_emod, Int.add_emod ⌊u⌋ (5 * (j.val : ℤ) * z), hA, ← Int.add_emod]
  rw [Int.add_emod d, hInner, ← Int.add_emod]
  congr 1
  change d + (⌊u⌋ + 5 * (j.val : ℤ)) = ⌊u⌋ + 5 * (j.val : ℤ) + d
  ring

lemma smallResidue (a b : ℤ) (ha : -21 ≤ a ∧ a ≤ 21) (hb : -2 ≤ b ∧ b ≤ 2)
    (h : a % 32 = b % 32) : a = b := by omega

lemma shift_bad_unique (x : ℝ) (i : ℕ) (j k : Fin 5)
    (hj : ((shift j x).digits 32 i).val ≤ 2) (hk : ((shift k x).digits 32 i).val ≤ 2) : j=k := by
  obtain ⟨d,hd,he⟩ := shift_digit x i j
  obtain ⟨e,he',hf⟩ := shift_digit x i k
  have h₁ := j.isLt
  have h₂ := k.isLt
  have h : (5 * ((j.val : ℤ) - k.val) + d - e) % 32 =
      ((((shift j x).digits 32 i).val : ℤ) - ((shift k x).digits 32 i).val) % 32 := by
    rw [he,hf, ← Int.sub_emod]
    congr 1
    ring
  clear he hf
  have h' := smallResidue _ _ (by omega) (by omega) h
  apply Fin.ext
  omega

abbrev Prefix (n : ℕ) := Fin n → Bool
abbrev Lane (n : ℕ) := Prefix n → Bool

noncomputable def laneIndex (n : ℕ) (k : Lane n) : ℕ :=
  Nat.pair n ((Fintype.equivFin (Lane n) k).val)

noncomputable def decodeLane (i : ℕ) : Option (Σ n, Lane n) :=
  if h : (Nat.unpair i).2 < Fintype.card (Lane (Nat.unpair i).1) then
    some ⟨(Nat.unpair i).1, (Fintype.equivFin _).symm ⟨(Nat.unpair i).2,h⟩⟩ else none

lemma decodeLane_laneIndex (n : ℕ) (k : Lane n) :
    decodeLane (laneIndex n k) = some ⟨n,k⟩ := by
  unfold laneIndex decodeLane
  rw [Nat.unpair_pair]
  simp only [Fin.isLt, dite_true]
  exact congrArg (fun a : Lane n => some (Sigma.mk n a)) ((Fintype.equivFin _).symm_apply_apply k)

abbrev pref (m : ℕ → Bool) (n : ℕ) : Prefix n := fun j => m j.val

noncomputable def mask (m : ℕ → Bool) (i : ℕ) : Bool :=
  if i % 2 = 0 then false else
    match decodeLane (i / 2) with
    | none => false
    | some ⟨n,k⟩ => k (pref m n)

lemma mask_even (m : ℕ → Bool) (i : ℕ) : mask m (2*i) = false := by
  unfold mask
  rw [if_pos (by omega)]

lemma mask_lane (m : ℕ → Bool) (n : ℕ) (k : Lane n) :
    mask m (2 * laneIndex n k + 1) = k (pref m n) := by
  unfold mask
  rw [if_neg (by omega), show (2 * laneIndex n k + 1) / 2 = laneIndex n k by omega,
      decodeLane_laneIndex]

lemma mask_measurable {α : Type} [MeasurableSpace α] {m : α → ℕ → Bool}
    (hm : Measurable m) (i : ℕ) : Measurable fun x => mask (m x) i := by
  unfold mask
  split
  · exact measurable_const
  split
  · exact measurable_const
  · rename_i n k he
    exact (measurable_of_countable k).comp (measurable_pi_lambda _ fun j : Fin n => (measurable_pi_apply j.val).comp hm)

noncomputable def bad (x : ℝ) (n : ℕ) : Finset (Lane n) :=
  Finset.univ.filter fun k => (x.digits 32 (2 * laneIndex n k + 1)).val ≤ 2

def goodAt (x : ℝ) (n : ℕ) : Prop := 4 * (bad x n).card < Fintype.card (Lane n)

def good : Set ℝ := Ico 0 1 ∩ {x | ∀ N : ℕ, ∃ n ≥ N, goodAt x n}

lemma bad_card_ge (n : ℕ) {p q : Prefix n} (hpq : p ≠ q) (B : Finset (Lane n))
    (hB : ∀ k : Lane n, k p = false → k q = true → k ∈ B) :
    Fintype.card (Lane n) ≤ 4 * B.card := by
  classical
  let g : Lane n → Bool × Bool × {k // k ∈ B} := fun k =>
    (k p, k q, ⟨Function.update (Function.update k p false) q true,
      hB _ (by simp [hpq]) (by simp)⟩)
  have hg : Function.Injective g := by
    intro k l h
    have hp := congrArg Prod.fst h
    have hq := congrArg (fun v : Bool × Bool × {k // k ∈ B} => v.2.1) h
    have hk := congrArg (fun v : Bool × Bool × {k // k ∈ B} => v.2.2.val) h
    funext j
    by_cases hjp : j = p
    · subst j
      exact hp
    by_cases hjq : j = q
    · subst j
      exact hq
    have he := congrFun hk j
    simpa [g, Function.update_of_ne hjp, Function.update_of_ne hjq] using he
  simpa [Fintype.card_prod, Fintype.card_coe, ← Nat.mul_assoc] using Fintype.card_le_of_injective g hg

lemma no_missing {x : ℝ} {n : ℕ} (hg : goodAt x n) {p q : Prefix n} (hpq : p ≠ q) :
    ∃ k : Lane n, k p = false ∧ k q = true ∧ 2 < (x.digits 32 (2 * laneIndex n k + 1)).val := by
  classical
  by_contra! h
  have h₁ := bad_card_ge n hpq (bad x n) (fun k hk hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h k hk hl⟩)
  exact (not_lt_of_ge h₁) hg

lemma goodAt_measurable (n : ℕ) : MeasurableSet {x | goodAt x n} := by
  classical
  let f : ℝ → Lane n → Digit := fun x k => x.digits 32 (2 * laneIndex n k + 1)
  have hf : Measurable f := measurable_pi_lambda _ fun k => digits_measurable _
  exact hf (MeasurableSet.of_discrete (s := {g : Lane n → Digit | 4 * (Finset.univ.filter fun k => (g k).val ≤ 2).card < Fintype.card (Lane n)}))

lemma good_measurable : MeasurableSet good := by
  apply measurableSet_Ico.inter
  rw [show {x | ∀ N : ℕ, ∃ n ≥ N, goodAt x n} = ⋂ N : ℕ, ⋃ n : ℕ, {x | n ≥ N ∧ goodAt x n} by ext x; simp]
  apply MeasurableSet.iInter
  intro N
  apply MeasurableSet.iUnion
  intro n
  by_cases h : n ≥ N
  · simpa [h] using goodAt_measurable n
  · simp [h]

lemma block_some_good (u : Fin 5 → ℝ) (n : ℕ)
    (h : ∀ j k : Fin 5, j ≠ k → Disjoint (bad (u j) n) (bad (u k) n)) :
    ∃ j, goodAt (u j) n := by
  classical
  by_contra! H
  have HC : (Finset.univ.biUnion fun j : Fin 5 => bad (u j) n).card = ∑ j : Fin 5, (bad (u j) n).card := by
    apply Finset.card_biUnion
    intro j hj k hk hjk
    exact h j k hjk
  have HU := Finset.card_le_univ (s := Finset.univ.biUnion fun j : Fin 5 => bad (u j) n)
  rw [HC, Fin.sum_univ_five] at HU
  have h0 := H 0
  have h1 := H 1
  have h2 := H 2
  have h3 := H 3
  have h4 := H 4
  unfold goodAt at h0 h1 h2 h3 h4
  have hp : 0 < Fintype.card (Lane n) := Fintype.card_pos
  omega

lemma infinite_pigeonhole {g : Fin 5 → ℕ → Prop} (h : ∀ n, ∃ j, g j n) :
    ∃ j, ∀ N, ∃ n ≥ N, g j n := by
  classical
  by_contra! H
  choose a ha using H
  let b := Finset.univ.sup a
  obtain ⟨j,hj⟩ := h b
  have hb : a j ≤ b := Finset.le_sup (Finset.mem_univ j)
  exact ha j b hb hj

lemma good_cover (x : ℝ) : ∃ j, shift j x ∈ good := by
  have h (n : ℕ) : ∃ j, goodAt (shift j x) n := by
    apply block_some_good (fun j => shift j x) n
    intro j k hjk
    apply Finset.disjoint_left.mpr
    intro l hl hi
    exact hjk (shift_bad_unique x _ j k (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hi).2)
  obtain ⟨j,hj⟩ := infinite_pigeonhole h
  exact ⟨j,shift_unit j x,hj⟩

noncomputable def splitDigits {α : Type} (f : α → ℝ) (m : α → ℕ → Bool) (b : Bool)
    (x : α) (i : ℕ) : Digit := if mask (m x) i = b then (f x).digits 32 i else 0

lemma split_measurable {α : Type} [MeasurableSpace α] {m : α → ℕ → Bool}
    (hm : Measurable m) {f : α → ℝ} (hf : Measurable f) (b : Bool) (i : ℕ) :
    Measurable (fun x => splitDigits f m b x i) := by
  have h : MeasurableSet {x : α | mask (m x) i = b} := (mask_measurable hm i) (measurableSet_singleton b)
  exact Measurable.ite h ((digits_measurable i).comp hf) measurable_const

lemma split_sum {α : Type} (f : α → ℝ) (m : α → ℕ → Bool) {x : α} (hx : f x ∈ Ico 0 1) :
    Real.ofDigits (splitDigits f m true x) + Real.ofDigits (splitDigits f m false x) = f x := by
  conv_rhs => rw [← Real.ofDigits_digits (b := 32) (by norm_num) hx]
  unfold Real.ofDigits
  rw [← Summable.tsum_add Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm]
  apply tsum_congr
  intro i
  cases h : mask (m x) i <;> simp [splitDigits, Real.ofDigitsTerm, h]

lemma cross_eq {α : Type} {f : α → ℝ} {m : α → ℕ → Bool}
    (hm : Function.Injective m) {x y : α}
    (hg : Real.ofDigits (splitDigits f m true x) + Real.ofDigits (splitDigits f m false y) ∈ good) :
    x = y := by
  by_contra hne
  have hmne : m x ≠ m y := fun h => hne (hm h)
  have hdiff : ∃ i : ℕ, m x i ≠ m y i := by
    by_contra! h
    exact hmne (funext h)
  obtain ⟨i,hi⟩ := hdiff
  obtain ⟨n,hn,hgood⟩ := hg.2 (i+1)
  have hpq : pref (m x) n ≠ pref (m y) n := fun h => hi (congrFun h ⟨i, by omega⟩)
  obtain ⟨k,hk,hl,ht⟩ := no_missing hgood hpq
  have hd : splitDigits f m true x (2 * laneIndex n k + 1) = 0 := by simp [splitDigits,mask_lane,hk]
  have he : splitDigits f m false y (2 * laneIndex n k + 1) = 0 := by simp [splitDigits,mask_lane,hl]
  exact (not_lt_of_ge (zero_digit_add hd he)) ht

structure ClosedAlgebra where
  space : MeasurableSpace ℝ
  hb : borel ℝ ≤ space
  hadd : ∀ A B : Set ℝ, @MeasurableSet ℝ space A → @MeasurableSet ℝ space B →
    @MeasurableSet ℝ space (A+B)

lemma ClosedAlgebra.liftBorel (C : ClosedAlgebra) {T : Set ℝ} (hT : MeasurableSet T) :
    @MeasurableSet ℝ C.space T := by
  have h : Real.measurableSpace = borel ℝ := BorelSpace.measurable_eq
  exact C.hb T (h ▸ hT)

structure Code {α : Type} [MeasurableSpace α] (D : Set α) where
  digits : D → ℕ → Digit
  meas : ∀ i, Measurable (fun x => digits x i)
  zero_even : ∀ x i, digits x (2*i) = 0
  inj : Function.Injective (fun x => Real.ofDigits (digits x))

noncomputable abbrev Code.real {α : Type} [MeasurableSpace α] {D : Set α} (c : Code D) : D → ℝ :=
  fun x => Real.ofDigits (c.digits x)

def Tested {α : Type} [MeasurableSpace α] (C : ClosedAlgebra) (S : Set α) : Prop :=
  ∀ (D : Set α), MeasurableSet D → ∀ c : Code D,
    @MeasurableSet ℝ C.space (c.real '' ((Subtype.val : D → α) ⁻¹' S))

lemma good_image {α : Type} [MeasurableSpace α] [StandardBorelSpace α]
    (C : ClosedAlgebra) {S D : Set α} (hS : Tested C S) (hD : MeasurableSet D)
    {f : D → ℝ} (hf : Measurable f) (hfg : ∀ x, f x ∈ good) :
    @MeasurableSet ℝ C.space (f '' ((Subtype.val : D → α) ⁻¹' S)) := by
  letI : StandardBorelSpace D := hD.standardBorel
  obtain ⟨m,hm,hi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated D
  let a (x : D) := Real.ofDigits (splitDigits f m true x)
  let b (x : D) := Real.ofDigits (splitDigits f m false x)
  have diag (x : D) : a x + b x = f x := split_sum f m (hfg x).1
  have cross (x y : D) (h : a x + b y ∈ good) : x = y := cross_eq hi h
  have ha : Function.Injective a := by
    intro x y h
    exact cross x y (by rw [h,diag]; exact hfg y)
  have hb : Function.Injective b := by
    intro x y h
    exact cross x y (by rw [← h,diag]; exact hfg x)
  let c : Code D := ⟨splitDigits f m true, split_measurable hm hf true,
    fun x i => by simp [splitDigits,mask_even], ha⟩
  have hEq : f '' ((Subtype.val : D → α) ⁻¹' S) =
      (c.real '' ((Subtype.val : D → α) ⁻¹' S) + range b) ∩ good := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Set.mem_add.mpr ⟨_, ⟨x,hx,rfl⟩, _, mem_range_self x, diag x⟩, hfg x⟩
    · rintro ⟨h, hz⟩
      obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y,rfl⟩, rfl⟩ := Set.mem_add.mp h
      obtain rfl := cross x y hz
      exact ⟨x,hx,(diag x).symm⟩
  have hmb : Measurable b := ofDigits_measurable (split_measurable hm hf false)
  rw [hEq]
  exact @MeasurableSet.inter _ C.space _ _ (C.hadd _ _ (hS D hD c)
    (C.liftBorel (hmb.measurableEmbedding hb).measurableSet_range)) (C.liftBorel good_measurable)

lemma all_image {α : Type} [MeasurableSpace α] [StandardBorelSpace α]
    (C : ClosedAlgebra) {S D : Set α} (hS : Tested C S) (hD : MeasurableSet D) {f : D → ℝ}
    (hf : Measurable f) : @MeasurableSet ℝ C.space (f '' ((Subtype.val : D → α) ⁻¹' S)) := by
  let A (p : Fin 5 × ℤ) : Set D := {t | shift p.1 (f t) ∈ good ∧ ⌊f t + shiftConst p.1⌋ = p.2}
  let E (p : Fin 5 × ℤ) : Set α := Subtype.val '' A p
  have hmem (p : Fin 5 × ℤ) : MeasurableSet (A p) := by
    exact (((hf.add_const _).fract) good_measurable).inter ((hf.add_const _).floor (measurableSet_singleton p.2))
  let ep (p : Fin 5 × ℤ) (t : E p) : D := ⟨t.val, by
    obtain ⟨v, _, hv⟩ := t.prop
    exact hv ▸ v.prop⟩
  have hep (p : Fin 5 × ℤ) : Measurable (ep p) := measurable_subtype_coe.subtype_mk
  have hA (p : Fin 5 × ℤ) (t : E p) : ep p t ∈ A p := by
    obtain ⟨v,hv,he⟩ := t.prop
    have e : v = ep p t := Subtype.ext he
    rwa [← e]
  let g (p : Fin 5 × ℤ) (t : E p) := shift p.1 (f (ep p t))
  let k (p : Fin 5 × ℤ) : ℝ := p.2 - shiftConst p.1
  have heq (p : Fin 5 × ℤ) (t : E p) : g p t + k p = f (ep p t) := by
    have h := (hA p t).2
    change ⌊f (ep p t) + shiftConst p.1⌋ = p.2 at h
    simp only [g, k, shift, Int.fract, h]
    ring
  let T (p : Fin 5 × ℤ) := (g p '' ((Subtype.val : E p → α) ⁻¹' S)) + {k p}
  have hT (p : Fin 5 × ℤ) : @MeasurableSet ℝ C.space (T p) := by
    apply C.hadd
    · exact good_image C hS (hD.subtype_image (hmem p))
        (((hf.comp (hep p)).add_const _).fract) (fun t => (hA p t).1)
    · exact C.liftBorel (measurableSet_singleton _)
  have eq : f '' ((Subtype.val : D → α) ⁻¹' S) = ⋃ p, T p := by
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨j,hj⟩ := good_cover (f t)
      let p := (j,⌊f t + shiftConst j⌋)
      have htA : t ∈ A p := ⟨hj,rfl⟩
      let tt : E p := ⟨t.val, ⟨t,htA,rfl⟩⟩
      exact ⟨p, Set.mem_add.mpr ⟨g p tt, ⟨tt,ht,rfl⟩, k p, mem_singleton _, heq p tt⟩⟩
    · rintro ⟨p,h⟩
      obtain ⟨_, ⟨t,ht,rfl⟩, v, hv, rfl⟩ := Set.mem_add.mp h
      have hv' : v = k p := hv
      rw [hv',heq]
      exact ⟨ep p t,ht,rfl⟩
  rw [eq]
  exact @MeasurableSet.iUnion _ _ C.space _ _ hT

lemma image_compl {α β : Type} {f : α → β} (hf : Function.Injective f) (S : Set α) :
    f '' Sᶜ = range f \ (f '' S) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨mem_range_self y, ?_⟩
    rintro ⟨z, hz, e⟩
    exact hy ((hf e) ▸ hz)
  · rintro ⟨⟨y, rfl⟩, hy⟩
    exact ⟨y, fun h => hy ⟨y,h,rfl⟩, rfl⟩

abbrev testSpace (α : Type) [MeasurableSpace α] [StandardBorelSpace α] (C : ClosedAlgebra) : MeasurableSpace α where
  MeasurableSet' := Tested C
  measurableSet_empty := by
    intro D hD c
    simp only [preimage_empty, image_empty]
    exact @MeasurableSet.empty _ C.space
  measurableSet_compl := by
    intro S hS D hD c
    rw [preimage_compl, image_compl c.inj]
    letI : StandardBorelSpace D := hD.standardBorel
    have hc := (ofDigits_measurable c.meas).measurableEmbedding c.inj
    exact @MeasurableSet.diff _ C.space _ _ (C.liftBorel hc.measurableSet_range) (hS D hD c)
  measurableSet_iUnion := by
    intro S hS D hD c
    rw [preimage_iUnion, image_iUnion]
    exact @MeasurableSet.iUnion _ _ C.space _ _ fun i => hS i D hD c

lemma base_test {α : Type} [MeasurableSpace α] [StandardBorelSpace α]
    (C : ClosedAlgebra) {S : Set α} (hS : MeasurableSet S) : Tested C S := by
  intro D hD c
  letI : StandardBorelSpace D := hD.standardBorel
  have hc := (ofDigits_measurable c.meas).measurableEmbedding c.inj
  exact C.liftBorel (hc.measurableSet_image.mpr (measurable_subtype_coe hS))

abbrev fam (C : ClosedAlgebra) (n : ℕ) : MeasurableSpace (Fin n → ℝ) := testSpace _ C

lemma finish (C : ClosedAlgebra) : OMA.S_mo_408912.sigmaProjective ≤ C.space := by
  have hN : ∀ n, borel (Fin n → ℝ) ≤ fam C n := by
    intro n S hS
    change Tested C S
    have h : MeasurableSpace.pi (X := fun _ : Fin n => ℝ) = borel (Fin n → ℝ) := BorelSpace.measurable_eq
    exact base_test C (h.symm ▸ hS)
  have hP : ∀ n (S : Set (Fin (n+1) → ℝ)), @MeasurableSet _ (fam C (n+1)) S →
      @MeasurableSet _ (fam C n) (Fin.init '' S) := by
    intro n S hS
    change Tested C (Fin.init '' S)
    intro D hD c
    have hi : Measurable (Fin.init : (Fin (n+1) → ℝ) → (Fin n → ℝ)) :=
      measurable_pi_lambda _ fun j : Fin n => measurable_pi_apply j.castSucc
    let E := (Fin.init : (Fin (n+1) → ℝ) → (Fin n → ℝ)) ⁻¹' D
    let p : E → D := fun t => ⟨Fin.init t.val, t.prop⟩
    have hp : Measurable p := (hi.comp measurable_subtype_coe).subtype_mk
    have h := all_image C (show Tested C S from hS) (hi hD) ((ofDigits_measurable c.meas).comp hp)
    convert h using 1
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, hy⟩, rfl⟩
      exact ⟨⟨z, by change Fin.init z ∈ D; rw [hy]; exact y.prop⟩, hz,
        congrArg c.real (Subtype.ext hy)⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨p z, ⟨z.val, hz, rfl⟩, rfl⟩
  have hL := sInf_le (show fam C ∈ {m : (n : ℕ) → MeasurableSpace (Fin n → ℝ) |
      (∀ n, borel (Fin n → ℝ) ≤ m n) ∧
      (∀ (n : ℕ) (S : Set (Fin (n + 1) → ℝ)),
        @MeasurableSet _ (m (n + 1)) S →
          @MeasurableSet _ (m n) (Fin.init '' S))} from ⟨hN,hP⟩)
  intro S hS
  unfold OMA.S_mo_408912.sigmaProjective at hS
  obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  have ht : Tested C T := hL 1 T hT
  have h := all_image C ht (MeasurableSet.univ (α := Fin 1 → ℝ))
    ((measurable_pi_apply (0 : Fin 1)).comp (measurable_subtype_coe (p := (· ∈ (univ : Set (Fin 1 → ℝ))))))
  convert h using 1
  ext x
  constructor
  · intro hx
    exact ⟨⟨fun _ => x, mem_univ _⟩, hx, rfl⟩
  · rintro ⟨⟨t, ht'⟩, hm, rfl⟩
    have he : (fun _ : Fin 1 => t 0) = t := by funext i; rw [Subsingleton.elim i 0]
    change (fun _ : Fin 1 => t 0) ∈ T
    rwa [he]

end OMA.Minkowski

theorem OMA.solution : type_of% @OMA.S_mo_408912.main := by
  intro M ho hs
  have hb : borel ℝ ≤ M := MeasurableSpace.generateFrom_le ho
  exact OMA.Minkowski.finish ⟨M, hb, hs⟩
