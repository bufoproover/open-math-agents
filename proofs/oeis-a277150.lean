import OMAStatements.S_oeis_a277150
import Mathlib.Tactic.Eval

namespace OMA.BitWord
open OMA.S_oeis_a277150

def Free (b : Nat → Nat) : Prop :=
  ∀ i m, 0 < m → ¬ ∀ j, j < m → b (i+j) = b (i+6*m+j)

def Mark (n : Nat) : Prop := 12 ≤ n ∧ (n-11)%41190 = 0
def comp (x y : Nat) : Prop := x = y ∨ (x = 6 ∧ 3 ≤ y) ∨ (y = 6 ∧ 3 ≤ x)
def solid (x y : Nat) : Prop := x = y ∧ x < 6

def word (tag : Nat → Nat) (n : Nat) : Nat :=
  if _h : 12 ≤ n ∧ (n-11)%41190 = 0 then word tag ((n-12)/41190) + 3 else tag n
termination_by n

theorem word_mark (tag : Nat → Nat) (q : Nat) : word tag (41190*q+41201) = word tag q+3 := by
  rw [word]
  have h : 12 ≤ 41190*q+41201 ∧ (41190*q+41201-11)%41190 = 0 := by omega
  rw [dif_pos h, show (41190*q+41201-12)/41190=q by omega]

theorem word_fixed (tag : Nat → Nat) {n : Nat} (h : ¬ Mark n) : word tag n = tag n := by
  unfold Mark at h
  rw [word, dif_neg h]

theorem mark_form {n : Nat} (h : Mark n) : n = 41190*((n-12)/41190)+41201 := by
  unfold Mark at h
  omega

theorem mark_big (tag : Nat → Nat) {n : Nat} (h : Mark n) : 3 ≤ word tag n := by
  rw [mark_form h, word_mark]
  omega

theorem comparison (tag : Nat → Nat) (ht : ∀ n, tag n = 6 ↔ Mark n)
    {i j : Nat} (h : word tag i = word tag j) : comp (tag i) (tag j) := by
  by_cases hi : Mark i <;> by_cases hj : Mark j
  · exact Or.inl ((ht i).2 hi |>.trans ((ht j).2 hj).symm)
  · exact Or.inr (Or.inl ⟨(ht i).2 hi, by rw [← word_fixed tag hj, ← h]; exact mark_big tag hi⟩)
  · exact Or.inr (Or.inr ⟨(ht j).2 hj, by rw [← word_fixed tag hi, h]; exact mark_big tag hj⟩)
  · exact Or.inl (by simpa only [word_fixed tag hi, word_fixed tag hj] using h)

theorem comparison_solid (tag : Nat → Nat) (ht : ∀ n, tag n = 6 ↔ Mark n)
    {i j : Nat} (h : solid (tag i) (tag j)) : word tag i = word tag j := by
  rw [word_fixed tag (fun z => by have := (ht i).2 z; have := h.2; omega),
      word_fixed tag (fun z => by have := (ht j).2 z; have := h.1; have := h.2; omega)]
  exact h.1

set_option maxHeartbeats 1000000 in
theorem avoid (tag : Nat → Nat) (ht : ∀ n, tag n = 6 ↔ Mark n)
    (hp : ∀ i t, 12 ≤ i → tag (i+247140*t) = tag i) (h11 : tag 11 = 1)
    (hchecks : ∀ m i, 0 < m → m ≤ 41201 → (if m < 41190 then i < 247152 else i < 12) →
        ¬ ∀ j, j < m → comp (tag (i+j)) (tag (i+6*m+j))) : Free (word tag) := by
  intro i m
  induction m using Nat.strong_induction_on generalizing i with
  | h m ih =>
    intro hm he
    by_cases hdiv : m%41190 = 0
    · let q := m/41190
      have hmq : m = 41190*q := by dsimp [q]; omega
      have hq : 0 < q := by omega
      by_cases hi : 12 ≤ i
      · let s := (i-12)/41190
        have hstart : i ≤ 41190*s+41201 := by dsimp [s]; omega
        have hend : 41190*s+41201 < i+41190 := by dsimp [s]; omega
        apply ih q (by omega) s hq
        intro j hj
        have hend' : 41190*(s+j)+41201 < i+m := by omega
        have hi' : i ≤ 41190*(s+j)+41201 := by omega
        have hh := he (41190*(s+j)+41201-i) (by omega)
        rw [show i+(41190*(s+j)+41201-i) = 41190*(s+j)+41201 by omega,
          show i+6*m+(41190*(s+j)+41201-i) = 41190*(s+6*q+j)+41201 by omega,
          word_mark, word_mark] at hh
        omega
      · have hh := he (11-i) (by omega)
        rw [show i+(11-i)=11 by omega,
          show i+6*m+(11-i)=41190*(6*q-1)+41201 by omega,
          word_fixed tag (show ¬ Mark 11 by simp [Mark]), h11, word_mark] at hh
        omega
    · by_cases hsmall : i < 12 ∧ m ≤ 41201
      · exact hchecks m i hm hsmall.2 (by split <;> omega) (fun j hj => comparison tag ht (he j hj))
      · let s := m%41190
        let x := max i 12
        let r := 12+(x-12)%247140
        let t := (x-12)/247140
        have hx : x = r+247140*t := by dsimp [x,r,t]; omega
        have hr : 12 ≤ r := by dsimp [r]; omega
        have hs : 0 < s ∧ s < 41190 := by dsimp [s]; omega
        apply hchecks s r hs.1 (by omega) (by simp only [if_pos hs.2]; dsimp [r]; omega)
        intro j hj
        have hxi : i ≤ x := le_max_left ..
        have hj' : x-i+j < m := by dsimp [x,s] at *; omega
        have hh := comparison tag ht (he (x-i+j) hj')
        rw [show i+(x-i+j)=r+j+247140*t by omega,
          show i+6*m+(x-i+j)= r+6*s+j+247140*(t+m/41190) by dsimp [s]; omega,
          hp _ _ (by omega), hp _ _ (by omega)] at hh
        exact hh

def Witness (a : Nat → Nat) (n c : Nat) : Prop :=
  ∃ m, 0 < m ∧ 7*m ≤ n+1 ∧ a (n-6*m)=c ∧
    ∀ j, j < m-1 → a (n+1-7*m+j) = a (n+1-m+j)

set_option maxHeartbeats 1000000 in
theorem lift (tag : Nat → Nat) (hp : ∀ i t, 12 ≤ i → tag (i+247140*t) = tag i)
    {q c : Nat} (h : Witness (word tag) q c) : Witness (word tag) (41190*q+41201) (c+3) := by
  obtain ⟨m, hm, hb, he, hw⟩ := h
  refine ⟨41190*m, by omega, by omega, ?_, ?_⟩
  · rw [show 41190*q+41201-6*(41190*m)=41190*(q-6*m)+41201 by omega, word_mark, he]
  · intro j hj
    let x := 41190*q+41201+1-7*(41190*m)+j
    let y := 41190*q+41201+1-41190*m+j
    change word tag x = word tag y
    have hxy : y=x+247140*m := by dsimp [x,y]; omega
    have hx : 12 ≤ x := by dsimp [x]; omega
    by_cases hjr : j%41190 = 41189
    · have h0 : j/41190 < m-1 := by omega
      rw [show x = 41190*(q+1-7*m+j/41190)+41201 by dsimp [x]; omega,
        show y = 41190*(q+1-m+j/41190)+41201 by dsimp [y]; omega,
        word_mark, word_mark, hw _ h0]
    · have hx' : ¬ Mark x := by unfold Mark; dsimp [x]; omega
      have hy' : ¬ Mark y := by unfold Mark at *; omega
      rw [word_fixed tag hx', word_fixed tag hy', hxy, hp _ _ hx]

set_option maxHeartbeats 1000000 in
theorem allWitness (tag : Nat → Nat) (ht : ∀ n, tag n = 6 ↔ Mark n)
    (htb : ∀ n, tag n ≤ 6) (hp : ∀ i t, 12 ≤ i → tag (i+247140*t) = tag i)
    (hmin : ∀ n c, n < 261488 → c < 5 →
      (c < tag n ∧ tag n < 6 ∨ c < 3 ∧ tag n = 6) → ∃ m, 0 < m ∧ m ≤ 2048 ∧ 7*m ≤ n+1 ∧
      tag (n-6*m) = c ∧ ∀ j, j < m-1 → solid (tag (n+1-7*m+j)) (tag (n+1-m+j))) :
    ∀ n c, c < word tag n → Witness (word tag) n c := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c hc
    by_cases hh : Mark n ∧ 3 ≤ c
    · let q := (n-12)/41190
      have hn : n = 41190*q+41201 := mark_form hh.1
      have hc' : c-3 < word tag q := by rw [hn, word_mark] at hc; omega
      have h := lift tag hp (ih q (by omega) (c-3) hc')
      simpa only [show c-3+3 = c by omega, ← hn] using h
    · have hsmall : c < 5 ∧ (c < tag n ∧ tag n < 6 ∨ c < 3 ∧ tag n = 6) := by
        by_cases hz : Mark n
        · have hc' : c < 3 := Nat.lt_of_not_ge (fun hv => hh ⟨hz,hv⟩)
          exact ⟨by omega, Or.inr ⟨hc', (ht n).2 hz⟩⟩
        · rw [word_fixed tag hz] at hc
          have := htb n
          have : tag n ≠ 6 := fun he => hz ((ht n).1 he)
          exact ⟨by omega, Or.inl ⟨hc, by omega⟩⟩
      by_cases hn : n < 261488
      · obtain ⟨m, hm, hb, hb', he, hw⟩ := hmin n c hn hsmall.1 hsmall.2
        refine ⟨m, hm, hb', ?_, fun j hj => comparison_solid tag ht (hw j hj)⟩
        rw [word_fixed tag (fun h => by have := (ht _).2 h; omega), he]
      · let r := 14348+(n-14348)%247140
        let t := (n-14348)/247140
        have hn' : n = r+247140*t := by dsimp [r,t]; omega
        have hr : 14348 ≤ r ∧ r < 261488 := by dsimp [r]; omega
        have heq : tag n = tag r := by rw [hn', hp _ _ (by omega)]
        rw [heq] at hsmall
        obtain ⟨m, hm, hb, hb', he, hw⟩ := hmin r c hr.2 hsmall.1 hsmall.2
        have he' : tag (n-6*m)=c := by
          rw [show n-6*m = r-6*m+247140*t by omega, hp _ _ (by omega), he]
        refine ⟨m, hm, by omega, ?_, ?_⟩
        · rw [word_fixed tag (fun h => by have := (ht _).2 h; omega), he']
        · intro j hj
          apply comparison_solid tag ht
          rw [show n+1-7*m+j = r+1-7*m+j+247140*t by omega,
              show n+1-m+j = r+1-m+j+247140*t by omega,
              hp _ _ (by omega), hp _ _ (by omega)]
          exact hw j hj

lemma get_left (w : List Nat) (c i : Nat) (hi : i < w.length) :
    (w ++ [c]).getD i 0 = w.getD i 0 := by
  simp only [List.getD, List.getElem?_append_left hi]

lemma get_last (w : List Nat) (c : Nat) : (w ++ [c]).getD w.length 0 = c := by
  simp [List.getD]

lemma prefix_next (b : Nat → Nat) (hb : Free b) (hW : ∀ n c, c < b n → Witness b n c)
    (n : Nat) (w : List Nat) (hl : w.length = n) (hv : ∀ i < n, w.getD i 0 = b i) :
    next w = b n := by
  have hval (c i : Nat) (hi : i < n) : (w ++ [c]).getD i 0 = b i :=
    (get_left w c i (by omega)).trans (hv i hi)
  have hlast (c : Nat) : (w ++ [c]).getD n 0 = c := hl ▸ get_last w c
  have hgood : Avoids (w ++ [b n]) := by
    intro i m hm hlen he
    simp only [List.length_append, List.length_singleton, hl] at hlen
    have hg (k : Nat) (hk : k ≤ n) : (w ++ [b n]).getD k 0 = b k := by
      obtain h | rfl := Nat.lt_or_eq_of_le hk
      · exact hval _ _ h
      · exact hlast _
    apply hb i m hm
    intro j hj
    rw [← hg (i+j) (by omega), ← hg (i+6*m+j) (by omega)]
    exact he j hj
  have hbad (c : Nat) (hc : c < b n) : ¬ Avoids (w ++ [c]) := by
    obtain ⟨m, hm, hnm, hEq, hprev⟩ := hW n c hc
    intro hh
    apply hh (n+1-7*m) m hm (by simp [hl]; omega)
    intro j hj
    rw [hval c _ (by omega), show n+1-7*m+6*m+j = n+1-m+j by omega]
    by_cases hj' : j < m-1
    · rw [hval c _ (by omega)]
      exact hprev j hj'
    · rw [show n+1-7*m+j = n-6*m by omega, show n+1-m+j=n by omega, hlast]
      exact hEq
  unfold next
  apply Nat.le_antisymm
  · exact Nat.sInf_le hgood
  · by_contra! hh
    have hne : ({c : Nat | Avoids (w ++ [c])} : Set Nat).Nonempty := ⟨b n, hgood⟩
    exact hbad _ hh (Nat.sInf_mem hne)

lemma greedy_eq (b : Nat → Nat) (hb : Free b) (hW : ∀ n c, c < b n → Witness b n c) : a = b := by
  have hpre : ∀ n, (pre n).length = n ∧ ∀ i < n, (pre n).getD i 0 = b i := by
    intro n
    induction n with
    | zero => simp [pre]
    | succ n ih =>
      rw [pre, prefix_next b hb hW n _ ih.1 ih.2]
      refine ⟨by simp [ih.1], ?_⟩
      intro i hi
      obtain h | h := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
      · exact (get_left _ _ _ (by rw [ih.1]; exact h)).trans (ih.2 _ h)
      · rw [h]
        simpa only [ih.1] using get_last (pre n) (b n)
  funext n
  exact (hpre (n+1)).2 n (Nat.lt_succ_self n)

def allBits (n : Nat) : Nat := 2^n-1

@[local simp] theorem allBits_true {i n : Nat} : (allBits n).testBit i = true ↔ i < n := by simp [allBits]

@[local simp] theorem zero_false (i : Nat) : (0 : Nat).testBit i = false := by simp

def vRange (f : Nat → Bool) (s : Nat) : Nat → Bool
  | 0 => f s
  | n+1 => vRange f s n && vRange f (s+2^n) n

theorem vSound (f : Nat → Bool) (l s x : Nat) (h : vRange f s l = true)
    (hs : s ≤ x) (hx : x < s+2^l) : f x = true := by
  induction l generalizing s with
  | zero =>
    have : x=s := by simp at hx; omega
    simpa [vRange, this] using h
  | succ l ih =>
    simp only [vRange, Bool.and_eq_true] at h
    simp only [pow_succ] at hx
    by_cases h' : x<s+2^l
    · exact ih s h.1 hs h'
    · exact ih _ h.2 (by omega) (by omega)

def uRange (f : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => f s
  | n+1 => uRange f s n ||| uRange f (s+2^n) n

theorem uSound (f : Nat → Nat) (l s i : Nat) (h : (uRange f s l).testBit i = true) :
    ∃ x, s ≤ x ∧ x < s+2^l ∧ (f x).testBit i = true := by
  induction l generalizing s with
  | zero => exact ⟨s, le_rfl, by simp, h⟩
  | succ l ih =>
    simp only [uRange, Nat.testBit_or, Bool.or_eq_true] at h
    obtain h | h := h
    · obtain ⟨x, hx, hxx, hb⟩ := ih s h
      exact ⟨x, hx, by rw [pow_succ]; omega, hb⟩
    · obtain ⟨x, hx, hxx, hb⟩ := ih _ h
      exact ⟨x, by omega, by rw [pow_succ]; omega, hb⟩

def decode (f : Nat → Bool) : Nat :=
  if f 0 then 0 else if f 1 then 1 else if f 2 then 2 else if f 3 then 3 else
  if f 4 then 4 else if f 5 then 5 else 6

theorem decode_bound (f : Nat → Bool) : decode f ≤ 6 := by unfold decode; split_ifs <;> omega

theorem decode_set (f : Nat → Bool) (h : f 0=true ∨ f 1=true ∨ f 2=true ∨
    f 3=true ∨ f 4=true ∨ f 5=true ∨ f 6=true) : f (decode f) = true := by
  unfold decode
  split_ifs <;> simp_all

def slot (n : Nat) := if n<12 then n else 12+(n-12)%247140

def tag (bm : Nat → Nat) (n : Nat) := decode (fun c => (bm c).testBit (slot n))

theorem tag_per (bm : Nat → Nat) (i t : Nat) (hi : 12 ≤ i) : tag bm (i+247140*t) = tag bm i := by
  have he : (i+247140*t-12)%247140=(i-12)%247140 := by omega
  simp only [tag, slot, if_neg (show ¬i<12 by omega), if_neg (show ¬i+247140*t<12 by omega), he]

def cover (bm : Nat → Nat) : Prop :=
  bm 0 ||| bm 1 ||| bm 2 ||| bm 3 ||| bm 4 ||| bm 5 ||| bm 6 = allBits 741432

def disjointCheck (bm : Nat → Nat) :=
  vRange (fun c => vRange (fun e => if c≠e ∧ c<7 ∧ e<7 then (bm c &&& bm e)==0 else true) 0 3) 0 3

def repeatCheck (bm : Nat → Nat) :=
  vRange (fun c => if c<7 then
    (((bm c >>> 12) &&& allBits 494280) == ((bm c >>> 247152) &&& allBits 494280))
    else true) 0 3

theorem bit_slot (bm : Nat → Nat) (hr : repeatCheck bm = true) {c i : Nat}
    (hc : c < 7) (hi : i < 741432) : (bm c).testBit i = (bm c).testBit (slot i) := by
  have hv := vSound _ 3 0 c hr (by omega) (by norm_num; omega)
  simp only [if_pos hc, beq_iff_eq] at hv
  have hP (x : Nat) (hx : 12 ≤ x) (hx' : x < 494292) : (bm c).testBit x = (bm c).testBit (x+247140) := by
    have h := congrArg (fun y : Nat => y.testBit (x-12)) hv
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, allBits, Nat.testBit_two_pow_sub_one,
      decide_eq_true (show x-12<494280 by omega), Bool.and_true] at h
    simpa only [show 12+(x-12)=x by omega, show 247152+(x-12)=x+247140 by omega] using h
  unfold slot
  by_cases hlt : i<12
  · rw [if_pos hlt]
  · rw [if_neg hlt]
    let x := 12+(i-12)%247140
    have hx : 12 ≤ x ∧ x < 247152 := by dsimp [x]; omega
    have hc' : i=x ∨ i=x+247140 ∨ i=x+247140+247140 := by dsimp [x]; omega
    change (bm c).testBit i = (bm c).testBit x
    obtain h | h | h := hc'
    · rw [← h]
    · conv => lhs; rw [h]
      exact (hP x hx.1 (by omega)).symm
    · conv => lhs; rw [h]
      rw [← hP (x+247140) (by omega) (by omega), ← hP x hx.1 (by omega)]

def BitSpec (bm : Nat → Nat) : Prop :=
  ∀ c i, c<7 → i<741432 → ((bm c).testBit i = true ↔ tag bm i = c)

theorem bit_tag (bm : Nat → Nat) (hcov : cover bm) (hdj : disjointCheck bm = true)
    (hr : repeatCheck bm = true) : BitSpec bm := by
  intro c i hc hi
  have hslot : slot i < 741432 := by unfold slot; split <;> omega
  have h0 := congrArg (fun n : Nat => n.testBit (slot i)) hcov
  simp only [Nat.testBit_or, allBits, Nat.testBit_two_pow_sub_one, decide_eq_true hslot, Bool.or_eq_true] at h0
  have hself : (bm (tag bm i)).testBit (slot i) = true :=
    decode_set (fun c => (bm c).testBit (slot i)) (by tauto)
  rw [bit_slot bm hr hc hi]
  constructor
  · intro h
    by_contra hh
    have ht : tag bm i < 7 := Nat.lt_succ_of_le (decode_bound _)
    have hd := vSound _ 3 0 (tag bm i) hdj (by omega) (by norm_num; omega)
    have hd' := vSound _ 3 0 c hd (by omega) (by norm_num; omega)
    have hcond : tag bm i ≠ c ∧ tag bm i < 7 ∧ c < 7 := ⟨hh, ht, hc⟩
    simp only [if_pos hcond, beq_iff_eq] at hd'
    have hz := congrArg (fun n : Nat => n.testBit (slot i)) hd'
    simp only [Nat.testBit_and, h, hself, Bool.and_true, zero_false] at hz
    contradiction
  · intro h
    rwa [← h]

def markMask : Nat := 2^41201 ||| 2^82391 ||| 2^123581 ||| 2^164771 ||| 2^205961 ||| 2^247151

theorem tag_mark (bm : Nat → Nat) (hb : BitSpec bm) (hw : bm 6 &&& allBits 247152 = markMask) (i : Nat) :
    tag bm i = 6 ↔ Mark i := by
  have hi : slot i < 247152 := by unfold slot; split <;> omega
  have hx := congrArg (fun t : Nat => t.testBit (slot i)) hw
  have ht : tag bm (slot i) = tag bm i := by
    have : slot (slot i) = slot i := by unfold slot; split_ifs <;> omega
    unfold tag
    rw [this]
  rw [← ht, ← hb 6 (slot i) (by decide) (by omega)]
  simp only [Nat.testBit_and, allBits, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true,
    markMask, Nat.testBit_or, Nat.testBit_two_pow] at hx
  rw [hx]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  unfold Mark slot
  split <;> omega

def eqAt (bm : Nat → Nat) (m : Nat) : Nat :=
  let f := fun c => bm c &&& (bm c >>> (6*m))
  f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5

def maybeEqAt (bm : Nat → Nat) (m : Nat) : Nat :=
  let w := bm 6
  let t := bm 3 ||| bm 4 ||| bm 5 ||| w
  eqAt bm m ||| (t &&& (w >>> (6*m))) ||| (w &&& (t >>> (6*m)))

set_option maxHeartbeats 1000000 in
theorem eq_bits (bm : Nat → Nat) (hb : BitSpec bm) {m i : Nat} (hi : 6*m+i<741432) :
    (eqAt bm m).testBit i = true ↔ solid (tag bm i) (tag bm (6*m+i)) := by
  have hj : i < 741432 := by omega
  simp only [eqAt, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Bool.or_eq_true, Bool.and_eq_true,
    hb 0 _ (by decide) hj, hb 1 _ (by decide) hj, hb 2 _ (by decide) hj, hb 3 _ (by decide) hj,
    hb 4 _ (by decide) hj, hb 5 _ (by decide) hj, hb 0 _ (by decide) hi, hb 1 _ (by decide) hi,
    hb 2 _ (by decide) hi, hb 3 _ (by decide) hi, hb 4 _ (by decide) hi, hb 5 _ (by decide) hi]
  unfold solid
  omega

set_option maxHeartbeats 1000000 in
theorem maybe_bits (bm : Nat → Nat) (hb : BitSpec bm) {m i : Nat} (hi : 6*m+i<741432)
    (hh : comp (tag bm i) (tag bm (6*m+i))) : (maybeEqAt bm m).testBit i = true := by
  have hj : i < 741432 := by omega
  simp only [maybeEqAt, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Bool.or_eq_true,
    Bool.and_eq_true, hb 3 _ (by decide) hj, hb 4 _ (by decide) hj, hb 5 _ (by decide) hj,
    hb 6 _ (by decide) hj, hb 3 _ (by decide) hi, hb 4 _ (by decide) hi, hb 5 _ (by decide) hi,
    hb 6 _ (by decide) hi, eq_bits bm hb hi]
  unfold comp at hh
  unfold solid
  have h₁ := decode_bound (fun c => (bm c).testBit (slot i))
  have h₂ := decode_bound (fun c => (bm c).testBit (slot (6*m+i)))
  change tag bm i ≤ 6 at h₁
  change tag bm (6*m+i) ≤ 6 at h₂
  omega

def run (e m : Nat) : Nat → Nat
  | 0 => e
  | l+1 => if m ≤ 1 then e else if e == 0 then 0 else
      run (e &&& (e >>> (m/2))) ((m+1)/2) l

theorem run_bits (e m l i : Nat) (hm : 0 < m) (hl : m ≤ 2^l) :
    (run e m l).testBit i = true ↔ ∀ j < m, e.testBit (i+j) = true := by
  induction l generalizing m e with
  | zero =>
    have hh : m=1 := by simp at hl; omega
    subst m
    simp only [run, Nat.lt_one_iff]
    simp
  | succ l ih =>
    rw [run]
    split
    · rename_i hs
      have : m=1 := by omega
      subst m
      simp
    · rename_i hs
      split
      · rename_i he
        simp only [beq_iff_eq] at he
        subst e
        simp only [zero_false, Bool.false_eq_true]
        exact ⟨False.elim, fun h => h 0 hm⟩
      · have hb : (m+1)/2 ≤ 2^l := by rw [pow_succ] at hl; omega
        rw [ih _ _ (by omega) hb]
        simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
        constructor
        · intro hh j hj
          by_cases hj' : j<(m+1)/2
          · exact (hh j hj').1
          · simpa only [show m/2+(i+(j-m/2))=i+j by omega] using (hh (j-m/2) (by omega)).2
        · intro hh j hj
          exact ⟨hh j (by omega), by rw [show m/2+(i+j) = i+(m/2+j) by omega]; exact hh _ (by omega)⟩

def valid (bm : Nat → Nat) (m : Nat) : Bool :=
  if m ≥ 41202 then true else
  (run (maybeEqAt bm m) m 16 &&& (if m < 41190 then allBits 247152 else 4095)) == 0

def need (bm : Nat → Nat) (c : Nat) : Nat :=
  (if c < 1 then bm 1 else 0) ||| (if c < 2 then bm 2 else 0) |||
    (if c < 3 then bm 3 ||| bm 6 else 0) ||| (if c < 4 then bm 4 else 0) ||| (if c < 5 then bm 5 else 0)

def cert (bm : Nat → Nat) (c m : Nat) : Nat :=
  let h := if m == 1 then allBits 261488 else run (eqAt bm m) (m-1) 12
  ((h &&& (bm c >>> (m-1))) <<< (7*m-1)) &&& allBits 261488

def minCheck (bm : Nat → Nat) (c : Nat) : Bool :=
  let x := need bm c &&& allBits 261488
  (x &&& uRange (cert bm c) 1 11) == x

theorem finiteAvoid (bm : Nat → Nat) (hb : BitSpec bm) (hv : vRange (valid bm) 1 16 = true)
    (m i : Nat) (hm : 0 < m) (hmb : m ≤ 41201) (hi : if m < 41190 then i < 247152 else i < 12) :
    ¬ ∀ j, j < m → comp (tag bm (i+j)) (tag bm (i+6*m+j)) := by
  intro h
  have hs := vSound _ 16 1 m hv (by omega) (by norm_num; omega)
  simp only [valid, if_neg (show ¬m ≥ 41202 by omega), beq_iff_eq] at hs
  have hh : (run (maybeEqAt bm m) m 16).testBit i = true := by
    apply (run_bits _ _ _ _ hm (by norm_num; omega)).2
    intro j hj
    apply maybe_bits bm hb
    · split at hi <;> omega
    · simpa only [show i+6*m+j = 6*m+(i+j) by omega] using h j hj
  have ht : (if m < 41190 then allBits 247152 else 4095 : Nat).testBit i = true := by
    by_cases ho : m < 41190
    · rw [if_pos ho] at hi ⊢
      exact allBits_true.mpr hi
    · rw [if_neg ho] at hi ⊢
      change (allBits 12).testBit i = true
      exact allBits_true.mpr hi
  have h0 := congrArg (fun n : Nat => n.testBit i) hs
  simp only [Nat.testBit_and, hh, ht, Bool.and_true, zero_false] at h0
  contradiction

set_option maxHeartbeats 1000000 in
theorem finiteMin (bm : Nat → Nat) (hb : BitSpec bm)
    (hv : vRange (fun c => if c < 5 then minCheck bm c else true) 0 3 = true)
    (n c : Nat) (hn : n < 261488) (hc : c < 5)
    (hc' : c < tag bm n ∧ tag bm n < 6 ∨ c < 3 ∧ tag bm n = 6) :
    ∃ m, 0 < m ∧ m ≤ 2048 ∧ 7*m ≤ n+1 ∧ tag bm (n-6*m) = c ∧
      ∀ j, j < m-1 → solid (tag bm (n+1-7*m+j)) (tag bm (n+1-m+j)) := by
  have hv' := vSound _ 3 0 c hv (by omega) (by norm_num; omega)
  simp only [if_pos hc, minCheck, beq_iff_eq] at hv'
  have hn' : n < 741432 := by omega
  have hh : (need bm c).testBit n = true := by
    interval_cases c <;> norm_num [need, Nat.testBit_or, Bool.or_eq_true, zero_false,
      hb 1 _ (by decide) hn', hb 2 _ (by decide) hn', hb 3 _ (by decide) hn',
      hb 4 _ (by decide) hn', hb 5 _ (by decide) hn', hb 6 _ (by decide) hn'] <;> omega
  have h0 := congrArg (fun x : Nat => x.testBit n) hv'
  simp only [Nat.testBit_and, hh, Bool.true_and, allBits_true.mpr hn] at h0
  obtain ⟨m, hm, hmb, hcert⟩ := uSound _ 11 1 n h0
  simp only [cert, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    allBits_true.mpr hn, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hcert
  have hi : n-(7*m-1)=n+1-7*m := by omega
  refine ⟨m, by omega, by norm_num at hmb; omega, by omega, ?_, ?_⟩
  · have hb' := hcert.2.2
    rw [show m-1+(n-(7*m-1))=n-6*m by omega] at hb'
    exact (hb c _ (by omega) (by omega)).1 hb'
  · intro j hj
    have hm' : ¬ (m == 1) = true := by simp; omega
    have hb' := hcert.2.1
    rw [if_neg hm', hi] at hb'
    have he := (run_bits _ _ _ _ (by omega) (by norm_num at hmb ⊢; omega)).1 hb' j hj
    have hsol := (eq_bits bm hb (show 6*m+(n+1-7*m+j)<741432 by omega)).1 he
    rwa [show 6*m+(n+1-7*m+j)=n+1-m+j by omega] at hsol

def matchBack (w : Array Nat) (p q : Nat) : Nat → Bool
  | 0 => true
  | t + 1 => w[p-1-t]! == w[q-1-t]! && matchBack w p q t

def gen (len win : Nat) : Array Nat := Id.run do
  let mut w : Array Nat := #[]
  let mut hs : Array UInt64 := #[0]
  let mut ps : Array UInt64 := #[1]
  let mut tab : Std.HashMap (Nat × UInt64) (List Nat) := ∅
  for n in [:len] do
    let mut f : UInt64 := 0
    let hn := hs[n]!
    for m in [1:min (win+1) ((n+1)/7+1)] do
      let p := n - 6*m
      let val := (1 : UInt64) <<< w[p]!.toUInt64
      if f &&& val == 0 then
        let d := ps[m-1]!
        if hs[p]! - d*hs[p+1-m]! == hn - d*hs[n+1-m]! then
          if matchBack w p n (m-1) then f := f ||| val
    if n ≥ win then
      let key := (n%6, hn-ps[win]!*hs[n-win]!)
      let prev := tab[key]?.getD []
      for p in prev do
        let m := (n-p)/6
        if m > win && m ≤ (n+1)/7 then
          let val := (1 : UInt64) <<< w[p]!.toUInt64
          if f &&& val == 0 then
            let d := ps[m-1]!
            if hs[p]! - d*hs[p+1-m]! == hn - d*hs[n+1-m]! then
              if matchBack w p n (m-1) then f := f ||| val
      tab := tab.insert key (n :: prev)
    let mut c := 0
    while (f &&& ((1 : UInt64) <<< c.toUInt64)) != 0 do c := c + 1
    w := w.push c
    hs := hs.push (hn*23+(c+1).toUInt64)
    ps := ps.push (ps[n]!*23)
  return w

def maskList : List Nat := Id.run do
  let p := 247140
  let w := gen (p+12) 40
  let mut out := []
  for c in [:7] do
    let mut v := 0
    for j in [:p] do
      let i := p+11-j
      let x := if (i-11)%41190 == 0 then 6 else w[i]!
      if x == c then v := 2*v+1 else v := 2*v
    out := out ++ [v]
  return out

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def dataList : List Nat := eval% maskList

def bitmap (c : Nat) : Nat :=
  let a := dataList[c]!
  (if c == 0 then 63 else if c == 1 then 4032 else 0) ||| (a <<< 12) |||
    (a <<< 247152) ||| (a <<< 494292)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem validCalc : vRange (valid bitmap) 1 16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem minCalc : vRange (fun c => if c < 5 then minCheck bitmap c else true) 0 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem bitmapSpec : BitSpec bitmap := by
  apply bit_tag
  · unfold cover; decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
theorem marker (i : Nat) : tag bitmap i = 6 ↔ Mark i := by
  apply tag_mark bitmap bitmapSpec
  decide +kernel

end OMA.BitWord

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a277150.main := by
  open OMA.BitWord in
  have h : S_oeis_a277150.a = word (tag bitmap) :=
    greedy_eq _ (avoid _ marker (tag_per bitmap) (by decide +kernel) (finiteAvoid _ bitmapSpec validCalc))
      (allWitness _ marker (fun n => decode_bound _) (tag_per bitmap) (finiteMin _ bitmapSpec minCalc))
  rw [h]
  exact word_mark _
