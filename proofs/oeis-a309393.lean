import OMAStatements.S_oeis_a309393

namespace OMA.A309
open S_oeis_a309393

lemma ds_step (n : ℕ) : digitSum n = n % 10 + digitSum (n / 10) := by
  by_cases h : n = 0
  · subst n; rfl
  · unfold digitSum
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h]
    rfl

lemma ds_pos (n : ℕ) (h : 0 < n) : 0 < digitSum n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [ds_step]
    by_cases hh : n / 10 = 0
    · omega
    · have := ih (n/10) (by omega) (by omega)
      omega

lemma ds_bound (m n : ℕ) (h : n < 10^m) : digitSum n ≤ 9*m := by
  induction m generalizing n with
  | zero => have : n = 0 := by simpa using h
            simp [this, digitSum]
  | succ m ih =>
    rw [pow_succ] at h
    have h' : n / 10 < 10^m := (Nat.div_lt_iff_lt_mul (by decide)).2 h
    rw [ds_step]
    have := ih _ h'
    omega

def ds (n : ℕ) : ℕ := n%10 + n/10%10 + n/100%10

lemma ds_join (q y : ℕ) (hy : y < 1000) : digitSum (1000*q+y) = digitSum q + ds y := by
  rw [ds_step (1000*q+y), ds_step ((1000*q+y)/10), ds_step ((1000*q+y)/10/10)]
  unfold ds
  have h0 : (1000*q+y)/10/10/10 = q := by omega
  have h1 : (1000*q+y)%10 = y%10 := by omega
  have h2 : (1000*q+y)/10%10 = y/10%10 := by omega
  have h3 : (1000*q+y)/10/10%10 = y/100%10 := by omega
  rw [h0,h1,h2,h3]
  omega

def endSmall : ℕ → ℕ → Bool
  | 0, n => n < 10
  | m+1, n => if n < 10 then true else endSmall m (digitSum n)

def digitTotalAux : ℕ → ℕ → ℕ
  | 0, n => n
  | m+1, n => if n < 10 then n else n + digitTotalAux m (digitSum n)

lemma aux_witness (m n : ℕ) (h : endSmall m n = true) :
    ∃ j : ℕ, IsLeast {i : ℕ | (digitSum^[i]) n < 10} j ∧
      (Finset.range (j+1)).sum (fun i => (digitSum^[i]) n) = digitTotalAux m n := by
  induction m generalizing n with
  | zero =>
    have hn : n < 10 := by simpa [endSmall] using h
    exact ⟨0, ⟨by simpa using hn, fun _ _ => Nat.zero_le _⟩, by simp [digitTotalAux]⟩
  | succ m ih =>
    by_cases hn : n < 10
    · exact ⟨0, ⟨by simpa using hn, fun _ _ => Nat.zero_le _⟩, by simp [digitTotalAux, hn]⟩
    · simp only [endSmall, if_neg hn] at h
      obtain ⟨j, ⟨hj, hleast⟩, hsum⟩ := ih _ h
      refine ⟨j+1, ⟨?_, ?_⟩, ?_⟩
      · change (digitSum^[j+1]) n < 10
        rw [Function.iterate_succ_apply]
        exact hj
      · intro i hi
        change (digitSum^[i]) n < 10 at hi
        cases i with
        | zero => exact False.elim (hn hi)
        | succ i => exact Nat.succ_le_succ (hleast (show (digitSum^[i]) (digitSum n) < 10 by simpa only [Function.iterate_succ_apply] using hi))
      · rw [Finset.sum_range_succ', digitTotalAux, if_neg hn]
        simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
        rw [hsum, Nat.add_comm]

lemma aux_correct (m n : ℕ) (h : endSmall m n = true) : transformed n = digitTotalAux m n := by
  obtain ⟨j, hj, he⟩ := aux_witness m n h
  unfold transformed
  rw [hj.csInf_eq]
  exact he

def total (s : ℕ) : ℕ := if s < 10 then s else s +
    (if ds s < 10 then ds s else ds s +
      (if ds (ds s) < 10 then ds (ds s) else ds (ds s) + ds (ds (ds s))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma total_cert : ∀ i : Fin 226,
    endSmall 4 i.val = true ∧ digitTotalAux 4 i.val = total i.val ∧ total i.val ≤ 300 := by
  decide +kernel

lemma fx (x : ℕ) (hx : x < 10^25) (h : 10 ≤ x) : transformed x = x + total (digitSum x) := by
  have hh := ds_bound 25 x hx
  have hc := total_cert ⟨digitSum x, by omega⟩
  have hn : ¬ x < 10 := by omega
  rw [aux_correct 5 x (by simpa [endSmall, hn] using hc.1), digitTotalAux, if_neg hn, hc.2.1]

lemma fsmall (x : ℕ) (hx : x < 10) : transformed x = x := by
  exact aux_correct 0 x (by simpa [endSmall] using hx)

lemma fbound (x : ℕ) (hx : x < 10^25) : x ≤ transformed x ∧ transformed x ≤ x + 300 := by
  by_cases h : x < 10
  · rw [fsmall x h]; omega
  · rw [fx x hx (by omega)]
    have hb := ds_bound 25 x hx
    have hc : total (digitSum x) ≤ 300 := (total_cert ⟨digitSum x, by omega⟩).2.2
    omega

def img (s y : ℕ) : ℕ := y + total (s + ds y)
def smallImg (y : ℕ) : ℕ := if y = 0 then 1400 else if y < 10 then y else img 0 y

def inp (u : ℕ → ℕ) : List ℕ := (List.range 1000).map u

def leastQ (s : ℕ) : ℕ := (s%9+1)*10^(s/9)-1

lemma least_step (s d : ℕ) (hd : d < 10) : leastQ (s+d) ≤ 10*leastQ s + d := by
  let a := 10^(s/9)
  have ha0 : 0 < a := by dsimp [a]; positivity
  have ha : 1 ≤ a := by omega
  have hs : 1 ≤ (s%9+1)*a := Nat.mul_pos (by omega) ha0
  have help {u v : ℕ} (h : u ≤ v) : u*a ≤ v*a := Nat.mul_le_mul_right _ h
  unfold leastQ
  change ((s+d)%9+1)*10^((s+d)/9)-1 ≤ 10*((s%9+1)*a-1)+d
  by_cases h : s%9+d < 9
  · have h₁ : (s+d)%9 = s%9+d := by omega
    have h₂ : (s+d)/9 = s/9 := by omega
    rw [h₁,h₂]
    change (s%9+d+1)*a-1 ≤ _
    have he := help (show (s%9+d+1)+(9-d) ≤ 10*(s%9+1) by omega)
    rw [Nat.add_mul, Nat.mul_assoc] at he
    have hf := Nat.mul_le_mul_left (9-d) ha
    rw [Nat.mul_one] at hf
    omega
  · have h₁ : (s+d)%9 = s%9+d-9 := by omega
    have h₂ : (s+d)/9 = s/9+1 := by omega
    rw [h₁,h₂,pow_succ]
    change (s%9+d-9+1)*(a*10)-1 ≤ _
    rw [Nat.mul_comm a 10, ← Nat.mul_assoc (s%9+d-9+1) 10 a]
    have he := help (show (s%9+d-9+1)*10+(9-d) ≤ 10*(s%9+1) by omega)
    rw [Nat.add_mul, Nat.mul_assoc 10 (s%9+1) a] at he
    have hf := Nat.mul_le_mul_left (9-d) ha
    rw [Nat.mul_one] at hf
    omega

lemma least_le (n : ℕ) : leastQ (digitSum n) ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · subst n; decide
    · rw [ds_step, Nat.add_comm]
      have h₁ := least_step (digitSum (n/10)) (n%10) (by omega)
      have h₂ := ih (n/10) (by omega)
      omega

lemma quotient_data (q : ℕ) (hq : 0 < q) : ∃ z : ℕ,
    10^z ≤ q ∧ leastQ (digitSum q) * 10^z ≤ q ∧
      digitSum (q-1) = digitSum q - 1 + 9*z := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hh : q % 10 = 0
    · have hp : 0 < q/10 := by omega
      obtain ⟨z,h₁,h₂,h₃⟩ := ih (q/10) (by omega) hp
      refine ⟨z+1, ?_, ?_, ?_⟩
      · rw [pow_succ]; omega
      · rw [pow_succ, ← Nat.mul_assoc, ds_step q, hh, Nat.zero_add]; omega
      · rw [ds_step q, hh, Nat.zero_add, ds_step (q-1)]
        have e1 : (q-1)%10 = 9 := by omega
        have e2 : (q-1)/10 = q/10-1 := by omega
        rw [e1,e2,h₃]; omega
    · refine ⟨0, by simpa using (Nat.succ_le_of_lt hq), by simpa using least_le q, ?_⟩
      rw [ds_step q, ds_step (q-1)]
      have e1 : (q-1)%10 = q%10-1 := by omega
      have e2 : (q-1)/10 = q/10 := by omega
      rw [e1,e2]; omega

-- Each base-2048 digit is one histogram entry, with no carry.
def packL (xs : List ℕ) : ℕ := (xs.map (fun j => 2048^j)).sum
def pack (u : ℕ → ℕ) : ℕ := packL (inp u)
def tailAt (r : ℕ) (xs : List ℕ) := (xs.filter (fun j => r ≤ j)).map (· - r)

@[simp] lemma pack_cons (x : ℕ) (xs : List ℕ) : packL (x::xs) = 2048^x + packL xs := rfl

lemma tail_cons (x r : ℕ) (xs : List ℕ) :
    tailAt r (x::xs) = if r ≤ x then (x-r)::tailAt r xs else tailAt r xs := by
  by_cases h : r ≤ x <;> simp [tailAt, h]

lemma count_mapped (xs : List ℕ) (r j : ℕ) : (tailAt r xs).count j = xs.count (r+j) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : r ≤ x
    · have hh : x-r = j ↔ x = r+j := by omega
      simp only [tail_cons, if_pos h, List.count_cons, beq_iff_eq, hh, ih]
    · have hh : x ≠ r+j := by omega
      simp [tail_cons, h, hh, ih]

lemma pack_split (xs : List ℕ) (r : ℕ) :
    packL xs = packL (xs.filter (fun j => j < r)) + packL (tailAt r xs) * 2048^r := by
  induction xs with
  | nil => simp [packL, tailAt]
  | cons x xs ih =>
    by_cases h : x < r
    · have hh : ¬r ≤ x := by omega
      simp only [pack_cons, tail_cons, List.filter_cons, decide_eq_true_eq, if_pos h, if_neg hh]
      rw [ih, Nat.add_assoc]
    · have hh : r ≤ x := by omega
      have e : 2048^(x-r)*2048^r = (2048:ℕ)^x := by rw [←pow_add]; congr; omega
      simp only [pack_cons, tail_cons, List.filter_cons, decide_eq_true_eq, if_neg h, if_pos hh,
        Nat.add_mul, e]
      omega

lemma pack_bound (xs : List ℕ) (r : ℕ) :
    packL (xs.filter (fun j => j < r+1)) ≤ xs.length * 2048^r := by
  induction xs with
  | nil => simp [packL]
  | cons x xs ih =>
    by_cases h : x < r+1
    · simp only [List.filter_cons, decide_eq_true_eq, if_pos h, pack_cons, List.length_cons, Nat.succ_mul]
      have hh : (2048:ℕ)^x ≤ 2048^r := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · simp only [List.filter_cons, decide_eq_true_eq, if_neg h, List.length_cons]
      exact ih.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

lemma pack_div (xs : List ℕ) (r : ℕ) (h : xs.length < 2048) :
    packL xs / 2048^r = packL (tailAt r xs) := by
  rw [pack_split xs r, Nat.add_mul_div_right _ _ (by positivity)]
  suffices hh : packL (xs.filter (fun j => j < r)) < 2048^r by
    simp [Nat.div_eq_of_lt hh]
  cases r with
  | zero => simp [packL]
  | succ r =>
    rw [pow_succ]
    have hm := pack_bound xs r
    have ht := Nat.mul_lt_mul_of_pos_right h (show 0 < (2048:ℕ)^r by positivity)
    rw [Nat.mul_comm 2048] at ht
    exact hm.trans_lt ht

lemma pack_mod (xs : List ℕ) : packL xs % 2048 = xs.count 0 % 2048 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have e : (2048:ℕ)^x % 2048 = if x = 0 then 1 else 0 := by
      cases x with
      | zero => decide
      | succ x => simp [pow_succ]
    simp only [pack_cons, List.count_cons, beq_iff_eq]
    rw [Nat.add_mod _ (packL xs), ih, e]
    by_cases hh : x = 0
    · simp only [if_pos hh]; omega
    · simp [hh]

lemma pack_lane (xs : List ℕ) (r : ℕ) (h : xs.length < 2048) :
    packL xs / 2048^r % 2048 = xs.count r := by
  rw [pack_div xs r h, pack_mod, count_mapped, Nat.add_zero]
  exact Nat.mod_eq_of_lt ((List.count_le_length).trans_lt h)

lemma pack_append (xs ys : List ℕ) : packL (xs ++ ys) = packL xs + packL ys := by
  simp [packL]

lemma inputLen (u : ℕ → ℕ) : (inp u).length = 1000 := by simp [inp]

lemma pack_single (u : ℕ → ℕ) (r : ℕ) : pack u / 2048^r % 2048 = (inp u).count r :=
  pack_lane _ _ (by rw [inputLen]; decide)

lemma pack_pair (u v : ℕ → ℕ) (r : ℕ) :
    (pack u + pack v / 2048^1000) / 2048^r % 2048 = (inp u).count r + (inp v).count (1000+r) := by
  simp only [pack]
  rw [pack_div _ _ (by rw [inputLen]; decide), ← pack_append, pack_lane, List.count_append, count_mapped]
  have hh := List.length_filter_le (l := inp v) (p := fun j => decide (1000 ≤ j))
  simp only [List.length_append, inputLen, tailAt, List.length_map]
  rw [inputLen] at hh
  omega

lemma count_inp (u : ℕ → ℕ) (n k : ℕ) : ((List.range n).map u).count k =
    ((Finset.range n).filter (fun y => u y = k)).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    have hn : n ∉ (Finset.range n).filter (fun y => u y = k) := by simp
    by_cases h : u n = k
    · simp [h, Finset.card_insert_of_notMem hn]
    · simp [h]

def cap : ℕ := 8900000000000000000000127

lemma base_match (y r : ℕ) (hy : y < 1000) (hr : r < 1000) :
    (0 < y ∧ transformed y = r) ↔ smallImg y = r := by
  by_cases h : y = 0
  · subst y; simp [smallImg]; omega
  by_cases h' : y < 10
  · simp [smallImg, h, h', fsmall y h', show 0 < y by omega]
  · have hd : digitSum y = ds y := by simpa [show digitSum 0 = 0 from rfl] using ds_join 0 y hy
    simp [smallImg, h, h', fx y (by omega) (by omega), show 0 < y by omega, img, hd]

lemma block_match (q y r : ℕ) (hy : y < 1000) (hx : 1000*q+y < 10^25)
    (hq : 0 < q ∨ 1000 ≤ r) :
    (0 < 1000*q+y ∧ transformed (1000*q+y) = 1000*q+r) ↔ img (digitSum q) y = r := by
  by_cases h : 1000*q+y < 10
  · have h0 : q = 0 := by omega
    subst q
    simp only [Nat.mul_zero, Nat.zero_add] at h hx ⊢
    have hd : ds y = y := by unfold ds; omega
    have hr : 1000 ≤ r := by omega
    simp only [fsmall y h, img, hd, show digitSum 0 = 0 from rfl, Nat.zero_add, total, if_pos h]
    omega
  · simp [fx _ hx (by omega), ds_join q y hy, img, show 0 < 1000*q+y by omega, Nat.add_assoc]

lemma preimages_eq (n : ℕ) : preimages n = (by
    classical
    exact ((Finset.range (n+1)).filter (fun x => 0 < x ∧ transformed x = n)).card) := by
  classical
  unfold preimages
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  omega

lemma base_count (r : ℕ) (hr : r < 1000) : preimages r = (inp smallImg).count r := by
  classical
  unfold inp
  rw [preimages_eq, count_inp]
  apply congrArg Finset.card
  ext y
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hy, hpos, heq⟩
    exact ⟨by omega, (base_match y r (by omega) hr).1 ⟨hpos, heq⟩⟩
  · rintro ⟨hy, heq⟩
    obtain ⟨hp, hf⟩ := (base_match y r hy hr).2 heq
    have hb := (fbound y (by omega)).1
    exact ⟨by omega, hp, hf⟩

def emb (q : ℕ) : ℕ ↪ ℕ := ⟨fun y => 1000*q+y, by
  intro a b h
  change 1000*q+a = 1000*q+b at h
  omega⟩

def pre (q r : ℕ) : Finset ℕ := ((Finset.range 1000).filter (fun y => img (digitSum q) y = r)).map (emb q)

@[simp] lemma pre_iff (q r x : ℕ) : x ∈ pre q r ↔ ∃ y < 1000, img (digitSum q) y = r ∧ 1000*q+y=x := by
  simp only [pre, Finset.mem_map, Finset.mem_filter, Finset.mem_range, and_assoc]
  rfl

-- Only the target's block and its immediate predecessor can contribute.
lemma pos_count (q r : ℕ) (hq : 0 < q) (hr : r < 1000) (hk : 1000*q+r ≤ cap) :
    preimages (1000*q+r) = (inp (img (digitSum q))).count r + (inp (img (digitSum (q-1)))).count (1000+r) := by
  classical
  have hcap : 1000*q+r < 10^25 := by unfold cap at hk; omega
  rw [preimages_eq]
  have heq : ((Finset.range (1000*q+r+1)).filter (fun x => 0 < x ∧ transformed x = 1000*q+r)) =
      pre q r ∪ pre (q-1) (1000+r) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_union, pre_iff]
    constructor
    · rintro ⟨hx, hp, hf⟩
      have hb := (fbound x (by omega)).2
      have hd : x/1000 = q ∨ x/1000 = q-1 := by omega
      have hy : x%1000 < 1000 := by omega
      rcases hd with hd | hd
      · have he : 1000*q+x%1000=x := by omega
        refine Or.inl ⟨x%1000, hy, (block_match q _ r hy (by omega) (Or.inl hq)).1 ?_, he⟩
        rw [he]; exact ⟨hp,hf⟩
      · have he : 1000*(q-1)+x%1000=x := by omega
        refine Or.inr ⟨x%1000, hy, (block_match (q-1) _ (1000+r) hy (by omega) (Or.inr (by omega))).1 ?_, he⟩
        rw [he]; exact ⟨hp, hf.trans (by omega)⟩
    · rintro (⟨y,hy,hi,hxy⟩ | ⟨y,hy,hi,hxy⟩) <;> subst x
      · have hyy : y ≤ r := by unfold img at hi; omega
        obtain ⟨hp,hf⟩ := (block_match q y r hy (by omega) (Or.inl hq)).2 hi
        exact ⟨by omega,hp,hf⟩
      · obtain ⟨hp,hf⟩ := (block_match (q-1) y (1000+r) hy (by omega) (Or.inr (by omega))).2 hi
        exact ⟨by omega,hp,hf.trans (by omega)⟩
  rw [heq, Finset.card_union_of_disjoint]
  · simp [pre, inp, count_inp]
  · rw [Finset.disjoint_left]
    intro x h h'
    obtain ⟨y,hy,_,hxy⟩ := (pre_iff ..).1 h
    obtain ⟨z,hz,_,hxz⟩ := (pre_iff ..).1 h'
    omega

lemma prev_zero (q r : ℕ) (hq : 0 < q) (hr : 300 ≤ r) (hk : 1000*q+r ≤ cap) :
    (inp (img (digitSum (q-1)))).count (1000+r) = 0 := by
  unfold inp
  rw [count_inp]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_range] at hy
  obtain ⟨hy,hi⟩ := hy
  have hcap : 1000*(q-1)+y < 10^25 := by unfold cap at hk; omega
  have hm := (block_match (q-1) y (1000+r) hy hcap (Or.inr (by omega))).2 hi
  have hb := (fbound _ hcap).2
  omega

def mark : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 30
  | 3 => 66
  | 4 => 204
  | 5 => 819
  | 6 => 70032
  | 7 => 3000000000096
  | 8 => 20000000000000046
  | 9 => cap
  | _ => cap+1

def good : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | m+1, k, a => if k > cap then true else
    decide (mark (a % 2048) ≤ k) && good m (k+1) (a / 2048)

lemma good_sound (m k a r : ℕ) (h : good m k a = true) (hr : r < m) (hk : k+r ≤ cap) :
    mark (a / 2048^r % 2048) ≤ k+r := by
  induction m generalizing k a r with
  | zero => omega
  | succ m ih =>
    simp only [good, if_neg (show ¬k > cap by omega), Bool.and_eq_true, decide_eq_true_eq] at h
    cases r with
    | zero => simpa using h.1
    | succ r =>
      have hh := ih (k+1) (a/2048) r h.2 (by omega) (by omega)
      rw [Nat.div_div_eq_div_mul, ← pow_succ'] at hh
      rw [show k+(r+1)=k+1+r by omega]
      exact hh

def baseCheck : Bool := good 1000 0 (pack smallImg)

def regCheck (s : ℕ) : Bool := if s = 0 then true else
  good 700 (1000*leastQ s+300) (pack (img s) / 2048^300)

def packs : List ℕ := (List.range 199).map (fun s => pack (img s))

def pairEntry (z : ℕ) (tbl : List ℕ) (a s : ℕ) : Bool :=
  if s = 0 then true else
    let q := leastQ s * 10^z
    if 1000*q > cap ∨ s-1+9*z ≥ 199 then true else
      let p := (tbl[s-1+9*z]?.getD 0) / 2048^1000
      good 300 (1000*q) (a+p)

def pairCheck (z : ℕ) (tbl : List ℕ) : Bool := tbl.zipIdx.all fun (a,s) => pairEntry z tbl a s

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma certBase : baseCheck = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma certReg : ((List.range 199).all regCheck) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma certPairs : ((List.range 22).all (fun z => pairCheck z packs)) = true := by decide +kernel

lemma base_bound (r : ℕ) (hr : r < 1000) : mark (preimages r) ≤ r := by
  have h := good_sound 1000 0 (pack smallImg) r certBase hr (by unfold cap; omega)
  rw [pack_single, ← base_count r hr, Nat.zero_add] at h
  exact h

lemma reg_bound (s r : ℕ) (hs : 0 < s) (hs' : s < 199) (hr : 300 ≤ r) (hr' : r < 1000)
    (hk : 1000*leastQ s+r ≤ cap) : mark ((inp (img s)).count r) ≤ 1000*leastQ s+r := by
  have hh := List.all_eq_true.mp certReg s (List.mem_range.mpr hs')
  unfold regCheck at hh
  rw [if_neg (by omega : ¬s=0)] at hh
  have he : 1000*leastQ s+300+(r-300) = 1000*leastQ s+r := by omega
  have h := good_sound 700 _ _ (r-300) hh (by omega) (he.trans_le hk)
  rw [Nat.div_div_eq_div_mul, ← pow_add, show 300+(r-300)=r by omega, pack_single, he] at h
  exact h

lemma pair_bound (s z r : ℕ) (hs : 0 < s) (hs' : s < 199) (hz : z < 22) (hr : r < 300)
    (ht : s-1+9*z < 199) (hk : 1000*(leastQ s*10^z)+r ≤ cap) :
    mark ((inp (img s)).count r + (inp (img (s-1+9*z))).count (1000+r)) ≤ 1000*(leastQ s*10^z)+r := by
  have hh := List.all_eq_true.mp certPairs z (List.mem_range.mpr hz)
  have hmem : (pack (img s), s) ∈ packs.zipIdx := by
    apply List.mem_iff_getElem.mpr
    refine ⟨s, by simpa [packs] using hs', ?_⟩
    simp [packs]
  have h := List.all_eq_true.mp hh _ hmem
  change pairEntry z packs (pack (img s)) s = true at h
  have hget : packs[s-1+9*z]?.getD 0 = pack (img (s-1+9*z)) := by
    simp [packs, List.getElem?_range ht]
  simp only [pairEntry, if_neg (show s ≠ 0 by omega), if_neg (show ¬(1000*(leastQ s*10^z) > cap ∨ s-1+9*z ≥ 199) by omega), hget] at h
  have hp := good_sound 300 _ _ r h hr hk
  rwa [pack_pair] at hp

lemma global_bound (k : ℕ) (hk : k ≤ cap) : mark (preimages k) ≤ k := by
  let q := k / 1000
  let r := k % 1000
  have eqk : 1000*q+r=k := by dsimp [q,r]; omega
  have hr : r < 1000 := by dsimp [r]; omega
  by_cases hq : q = 0
  · apply base_bound
    omega
  have qp : 0 < q := by omega
  have ql : q < 10^22 := by unfold cap at hk; omega
  have hc := pos_count q r qp hr (eqk.trans_le hk)
  let s := digitSum q
  have hs0 : 0 < s := ds_pos q qp
  have hs1 : s < 199 := by have := ds_bound 22 q ql; dsimp [s]; omega
  by_cases h : 300 ≤ r
  · have he := prev_zero q r qp h (eqk.trans_le hk)
    rw [he, Nat.add_zero] at hc
    have hl := least_le q
    have hb := reg_bound s r hs0 hs1 h hr (by dsimp [s]; omega)
    rw [← eqk, hc]
    dsimp [s] at hb
    omega
  · obtain ⟨z,hz,hlo,hds⟩ := quotient_data q qp
    have hz' : z < 22 := by
      by_contra hn
      have := Nat.pow_le_pow_right (n := 10) (by decide) (show 22 ≤ z by omega)
      omega
    have ht : s-1+9*z < 199 := by
      have := ds_bound 22 (q-1) (by omega)
      dsimp [s]
      omega
    have hh := pair_bound s z r hs0 hs1 hz' (by omega) ht (by dsimp [s]; omega)
    rw [← eqk, hc, hds]
    dsimp [s] at hh
    omega

def fastCount (k : ℕ) : ℕ :=
  let q := k/1000
  let r := k%1000
  if q = 0 then pack smallImg / 2048^r % 2048 else
    (pack (img (digitSum q)) + pack (img (digitSum (q-1))) / 2048^1000) / 2048^r % 2048

lemma fast_eq (k : ℕ) (hk : k ≤ cap) : preimages k = fastCount k := by
  let q := k/1000
  let r := k%1000
  have he : 1000*q+r=k := by dsimp [q,r]; omega
  have hr : r<1000 := by dsimp [r]; omega
  change preimages k = if q = 0 then _ else _
  by_cases hq : q = 0
  · rw [if_pos hq, pack_single, ← base_count r hr]
    congr 1; omega
  · rw [if_neg hq, pack_pair, ← pos_count q r (by omega) hr (he.trans_le hk), he]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma certMarks : ∀ i : Fin 10,
    mark i.val ≤ cap ∧ (0 < i.val → 0 < mark i.val) ∧ fastCount (mark i.val) = i.val := by
  decide +kernel

lemma mark_mono : ∀ i j : Fin 10, i.val ≤ j.val → mark i.val ≤ mark j.val := by decide +kernel

lemma mark_large (n : ℕ) (hn : 10 ≤ n) : mark n = cap+1 := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+10 := ⟨n-10, by omega⟩
  rfl

lemma mark_data (i : ℕ) (hi : i ≤ 9) :
    mark i ≤ cap ∧ (0 < i → 0 < mark i) ∧ preimages (mark i) = i := by
  have hh := certMarks ⟨i, by omega⟩
  exact ⟨hh.1, hh.2.1, (fast_eq (mark i) hh.1).trans hh.2.2⟩

lemma mark_record (i : ℕ) (hi : 0 < i) (hi' : i ≤ 9) : IsRecord (mark i) := by
  obtain ⟨hk,hp,hc⟩ := mark_data i hi'
  refine ⟨hp hi, ?_⟩
  intro j hj hj'
  have hb := global_bound j (by omega)
  rw [hc]
  by_contra h
  by_cases hl : preimages j ≤ 9
  · have hm := mark_mono ⟨i,by omega⟩ ⟨preimages j,by omega⟩ (by simpa using (show i ≤ preimages j by omega))
    change mark i ≤ mark (preimages j) at hm
    omega
  · rw [mark_large _ (by omega)] at hb
    omega

lemma record_marks (k : ℕ) (hk : k ≤ cap) : IsRecord k ↔ ∃ i, 0 < i ∧ i ≤ 9 ∧ mark i = k := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hp,hlt⟩
    have hb := global_bound k hk
    have hc : preimages k ≤ 9 := by
      by_contra hn
      rw [mark_large _ (by omega)] at hb
      omega
    have hcpos : 0 < preimages k := by
      have he : preimages 1 = 1 := (mark_data 1 (by decide)).2.2
      by_cases h : k = 1
      · simp [h, he]
      · have hh := hlt 1 (by decide) (by omega)
        omega
    refine ⟨preimages k,hcpos,hc, by_contra ?_⟩
    intro hn
    have hm := mark_data (preimages k) hc
    have hh := hlt _ (hm.2.1 hcpos) (by omega)
    omega
  · rintro ⟨i,hi,hi',rfl⟩
    exact mark_record i hi hi'

def marks : Finset ℕ := ((List.range' 1 9).map mark).toFinset

lemma mem_marks (k : ℕ) : k ∈ marks ↔ ∃ i, 0 < i ∧ i ≤ 9 ∧ mark i = k := by
  simp only [marks, List.mem_toFinset, List.mem_map, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i,⟨j,hj,rfl⟩,he⟩
    exact ⟨1+j,by omega,by omega,he⟩
  · rintro ⟨i,hi,hi',he⟩
    exact ⟨i,⟨i-1,by omega,by omega⟩,he⟩

lemma nth_record (i b : ℕ) (hb : b ≤ cap) (hm : b ∈ marks)
    (hc : (marks.filter (· < b)).card = i) : Nat.nth IsRecord i = b := by
  classical
  have hrec := (record_marks b hb).2 ((mem_marks b).1 hm)
  have he : Nat.count IsRecord b = i := by
    rw [Nat.count_eq_card_filter_range, ← hc]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, h⟩
      exact ⟨(mem_marks j).2 ((record_marks j (by omega)).1 h), hj⟩
    · rintro ⟨h, hj⟩
      exact ⟨hj, (record_marks j (by omega)).2 ((mem_marks j).1 h)⟩
  rw [← he, Nat.nth_count hrec]

end OMA.A309

open OMA.A309

theorem OMA.solution : type_of% @OMA.S_oeis_a309393.main := by
  exact ⟨nth_record 7 20000000000000046 (by decide) (by decide) (by decide),
    nth_record 8 8900000000000000000000127 (by decide) (by decide) (by decide)⟩
