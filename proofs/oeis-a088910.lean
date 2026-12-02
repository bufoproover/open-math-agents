import OMAStatements.S_oeis_a088910

namespace OMA

open Finset
abbrev SQ (p : ℕ) : ℤ := (p : ℤ)^2

def primeOK (b p : ℕ) : Bool :=
  (List.range b).all (fun d => decide (d ≤ 1 ∨ p ≤ d) || p % d != 0)

lemma primeOK_of_prime (b : ℕ) {p : ℕ} (hp : p.Prime) : primeOK b p = true := by
  apply List.all_eq_true.mpr
  intro d hd
  by_cases h : d ≤ 1 ∨ p ≤ d
  · simp [h]
  · have hn : p % d ≠ 0 := by
      intro he
      have := (Nat.dvd_prime_two_le hp (by omega)).mp (Nat.dvd_of_mod_eq_zero he)
      omega
    simp [hn]

def squareOK (n : ℕ) : ℕ → ℕ → Bool
  | 0, lo => lo^2 == n && primeOK 20 lo
  | k+1, lo =>
    let mid := lo + 2^k
    if n < mid^2 then squareOK n k lo else squareOK n k mid

lemma squareOK_of_prime (k lo p : ℕ) (hp : p.Prime) (hl : lo ≤ p) (hu : p < lo + 2^k) :
    squareOK (p^2) k lo = true := by
  induction k generalizing lo with
  | zero =>
    simp at hu
    have h : lo = p := by omega
    simp [squareOK, h, primeOK_of_prime 20 hp]
  | succ k ih =>
    rw [squareOK]
    have hu' : p < (lo + 2^k) + 2^k := by rw [pow_succ] at hu; omega
    by_cases h : p < lo + 2^k
    · have h' : p^2 < (lo + 2^k)^2 := Nat.pow_lt_pow_left h (by decide)
      simp only [if_pos h']
      exact ih lo hl h
    · have h' : (lo + 2^k)^2 ≤ p^2 := Nat.pow_le_pow_left (by omega) _
      simp only [if_neg (not_lt.mpr h')]
      exact ih (lo + 2^k) (by omega) hu'

def ps388 : List ℕ := (List.range 388).filter (fun p => decide (5 ≤ p) && primeOK 20 p)

lemma mem_ps388 {p : ℕ} (hp : p.Prime) (hl : 5 ≤ p) (hu : p < 388) : p ∈ ps388 := by
  simp [ps388, hl, hu, primeOK_of_prime 20 hp]

def chkTriple : Bool := ps388.any fun p => ps388.any fun q =>
  if p < q && p^2 + q^2 < 149403 then
    squareOK (149403 - (p^2 + q^2)) 9 (q+1)
  else false

def chkPair : Bool := ps388.any fun p => squareOK (149450 - p^2) 9 (p+1)

def chkDiff : Bool := (List.range 194).any fun b =>
  if b != 0 && 37350 % b == 0 then
    let a := 37350 / b
    5 < a-b && primeOK 194 (a-b) && primeOK 194 (a+b)
  else false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma chkTriple_false : chkTriple = false := by rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma chkPair_false : chkPair = false := by rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma chkDiff_false : chkDiff = false := by rfl

lemma chkSingle_false : squareOK 149425 9 0 = false := by rfl

lemma bound_of_sq {p : ℕ} (h : p^2 ≤ 149450) : p < 388 := by
  by_contra! h'
  have h'' : (388 : ℕ)^2 ≤ p^2 := Nat.pow_le_pow_left h' _
  omega

lemma noSingle {p : ℕ} (hp : p.Prime) (he : SQ p = 149425) : False := by
  have hn : p^2 = 149425 := by exact_mod_cast he
  have h := squareOK_of_prime 9 0 p hp (Nat.zero_le _) (by have := bound_of_sq (show p^2 ≤ 149450 by omega); omega)
  rw [hn, chkSingle_false] at h
  contradiction

lemma noPairOrdered {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (hlt : p < q)
    (he : SQ p + SQ q = 149450) : False := by
  have hn : p^2 + q^2 = 149450 := by exact_mod_cast he
  have hbp := bound_of_sq (show p^2 ≤ 149450 by omega)
  have hbq := bound_of_sq (show q^2 ≤ 149450 by omega)
  have hc : chkPair = true := List.any_eq_true.mpr ⟨p, mem_ps388 hp h5 hbp, by
    have ht : 149450 - p^2 = q^2 := by omega
    rw [ht]
    exact squareOK_of_prime 9 (p+1) q hq (by omega) (by omega)⟩
  rw [chkPair_false] at hc
  contradiction

lemma noPair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h5p : 5 ≤ p) (h5q : 5 ≤ q) (hd : p ≠ q)
    (he : SQ p + SQ q = 149450) : False := by
  rcases lt_or_gt_of_ne hd with h|h
  · exact noPairOrdered hp hq h5p h he
  · exact noPairOrdered hq hp h5q h (by linarith)

lemma noTripleOrdered {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (h5 : 5 ≤ p)
    (hpq : p < q) (hqr : q < r) (he : SQ p + SQ q + SQ r = 149403) : False := by
  have hn : p^2 + q^2 + r^2 = 149403 := by exact_mod_cast he
  have hbp := bound_of_sq (show p^2 ≤ 149450 by omega)
  have hbq := bound_of_sq (show q^2 ≤ 149450 by omega)
  have hbr := bound_of_sq (show r^2 ≤ 149450 by omega)
  have hr0 : 0 < r^2 := pow_pos hr.pos _
  have hc : chkTriple = true := List.any_eq_true.mpr ⟨p, mem_ps388 hp h5 hbp,
    List.any_eq_true.mpr ⟨q, mem_ps388 hq (by omega) hbq, by
      have ht : 149403 - (p^2 + q^2) = r^2 := by omega
      have hc : p^2 + q^2 < 149403 := by omega
      simp [hpq, hc, ht, squareOK_of_prime 9 (q+1) r hr (by omega) (by omega)]⟩⟩
  rw [chkTriple_false] at hc
  contradiction

lemma noTriple {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h5p : 5 ≤ p) (h5q : 5 ≤ q) (h5r : 5 ≤ r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (he : SQ p + SQ q + SQ r = 149403) : False := by
  rcases lt_or_gt_of_ne hpq with h₁|h₁ <;>
    rcases lt_or_gt_of_ne hpr with h₂|h₂ <;>
    rcases lt_or_gt_of_ne hqr with h₃|h₃
  all_goals first
    | exact noTripleOrdered hp hq hr h5p (by omega) (by omega) (by linarith)
    | exact noTripleOrdered hp hr hq h5p (by omega) (by omega) (by linarith)
    | exact noTripleOrdered hq hp hr h5q (by omega) (by omega) (by linarith)
    | exact noTripleOrdered hq hr hp h5q (by omega) (by omega) (by linarith)
    | exact noTripleOrdered hr hp hq h5r (by omega) (by omega) (by linarith)
    | exact noTripleOrdered hr hq hp h5r (by omega) (by omega) (by linarith)

lemma prime_not_div {p d : ℕ} (hp : p.Prime) (h : p ≠ d) (hd : 2 ≤ d) : p % d ≠ 0 := by
  intro h0
  exact h ((Nat.dvd_prime_two_le hp hd).mp (Nat.dvd_of_mod_eq_zero h0)).symm

lemma sq5 {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) : Int.ModEq 5 (SQ p) 1 ∨ Int.ModEq 5 (SQ p) (-1) := by
  have hn := prime_not_div hp h5 (by decide)
  let r := (p : ℤ) % 5
  have hl : 1 ≤ r := by dsimp [r]; omega
  have hu : r < 5 := by dsimp [r]; omega
  have h : Int.ModEq 5 (p : ℤ) r := by simp [r, Int.ModEq]
  have hh := h.pow 2
  clear h
  generalize hR : r = R at hl hu hh
  interval_cases R
  · exact Or.inl (hh.trans (by decide))
  · exact Or.inr (hh.trans (by decide))
  · exact Or.inr (hh.trans (by decide))
  · exact Or.inl (hh.trans (by decide))

lemma has5 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (he : SQ p + SQ q - SQ r = 149425) : p = 5 ∨ q = 5 ∨ r = 5 := by
  by_contra! h
  obtain ⟨h₁, h₂, h₃⟩ := h
  rcases sq5 hp h₁ with hp'|hp' <;> rcases sq5 hq h₂ with hq'|hq' <;> rcases sq5 hr h₃ with hr'|hr'
  all_goals
    have hm := (hp'.add hq').sub hr'
    rw [he] at hm
    exact (by decide : ¬ _) hm

lemma noDiff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h5p : 5 < p) (h5q : 5 < q)
    (he : SQ p - SQ q = 149400) : False := by
  have hpodd := prime_not_div hp (show p ≠ 2 by omega) (by decide)
  have hqodd := prime_not_div hq (show q ≠ 2 by omega) (by decide)
  have hpq : q < p := by
    by_contra! h
    have hn := Nat.pow_le_pow_left h 2
    have hni : SQ p ≤ SQ q := by exact_mod_cast hn
    linarith
  let a := (p+q)/2
  let b := (p-q)/2
  have ha : a+b = p := by dsimp [a,b]; omega
  have hb : a-b = q := by dsimp [a,b]; omega
  have hb0 : b ≠ 0 := by dsimp [b]; omega
  have hba : b ≤ a := by dsimp [a,b]; omega
  have haf : (a : ℤ) + b = p := by exact_mod_cast ha
  have hbf : (a : ℤ) - b = q := by omega
  have habi : (a : ℤ) * b = 37350 := by
    change (p : ℤ)^2 - (q : ℤ)^2 = 149400 at he
    rw [← haf, ← hbf] at he
    nlinarith
  have hab : a * b = 37350 := by exact_mod_cast habi
  have hbb : b < 194 := by
    by_contra! h
    have hh := Nat.mul_le_mul h h
    have hh' := Nat.mul_le_mul_right b hba
    omega
  have hdiv : 37350 / b = a := by rw [← hab, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hb0)]
  have hmod : 37350 % b = 0 := by rw [← hab]; simp
  have hc : chkDiff = true := List.any_eq_true.mpr ⟨b, List.mem_range.mpr hbb, by
    simp [hb0, hmod, hdiv, ha, hb, h5q, primeOK_of_prime 194 hq, primeOK_of_prime 194 hp]⟩
  rw [chkDiff_false] at hc
  contradiction

lemma noMixed {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h5p : 5 ≤ p) (h5q : 5 ≤ q) (h5r : 5 ≤ r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (he : SQ p + SQ q - SQ r = 149425) : False := by
  have hf : SQ 5 = 25 := by decide
  rcases has5 hp hq hr he with h|h|h
  · subst p
    rw [hf] at he
    exact noDiff hq hr (by omega) (by omega) (by linarith)
  · subst q
    rw [hf] at he
    exact noDiff hp hr (by omega) (by omega) (by linarith)
  · subst r
    rw [hf] at he
    exact noPair hp hq h5p h5q hpq (by linarith)

lemma sq24 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : Int.ModEq 24 (SQ p) 1 := by
  have h2' := prime_not_div hp h2 (by decide)
  have h3' := prime_not_div hp h3 (by decide)
  let r := (p : ℤ) % 24
  have hr2 : r % 2 ≠ 0 := by dsimp [r]; omega
  have hr3 : r % 3 ≠ 0 := by dsimp [r]; omega
  have hl : 0 ≤ r := by dsimp [r]; omega
  have hu : r < 24 := by dsimp [r]; omega
  have h : Int.ModEq 24 (p : ℤ) r := by simp [r, Int.ModEq]
  refine (h.pow 2).trans ?_
  clear h
  generalize hr' : r = R at hl hu hr2 hr3 ⊢
  interval_cases R <;> first | decide | exact False.elim (hr2 (by decide)) | exact False.elim (hr3 (by decide))

lemma sumSqMod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) :
    Int.ModEq 24 (∑ p ∈ s, SQ p) (s.card : ℤ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp := hs p (by simp)
    have hi := ih (fun q hq => hs q (mem_insert_of_mem hq))
    simpa [sum_insert hps, card_insert_of_notMem hps, Nat.cast_add, add_comm] using
      (sq24 hp.1 hp.2.1 hp.2.2).add hi

lemma strip (s : Finset ℕ) (p : ℕ) (f : ℕ → ℤ) :
    s.card = (s.erase p).card + (if p ∈ s then 1 else 0) ∧
    ∑ q ∈ s, f q = (∑ q ∈ s.erase p, f q) + (if p ∈ s then f p else 0) := by
  by_cases h : p ∈ s
  · simpa [h] using And.intro (card_erase_add_one h).symm (sum_erase_add s f h).symm
  · simp [h, erase_eq_of_notMem]

lemma signCount (s : Finset ℕ) (e : ℕ → ℤ) (he : ∀ p ∈ s, e p = 1 ∨ e p = -1) :
    let a := s.filter (fun p => e p = 1)
    let b := s.filter (fun p => e p = -1)
    a.card + b.card = s.card ∧
    ∑ p ∈ s, e p * SQ p = (∑ p ∈ a, SQ p) - (∑ p ∈ b, SQ p) := by
  dsimp only
  have hb : s.filter (fun p => e p ≠ 1) = s.filter (fun p => e p = -1) := by
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h, (he p h).resolve_left h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨h, by omega⟩
  constructor
  · rw [← hb]
    exact card_filter_add_card_filter_not _
  · rw [← sum_filter_add_sum_filter_not s (fun p => e p = 1), hb]
    have ha' : (∑ p ∈ s.filter (fun p => e p = 1), e p * SQ p) = ∑ p ∈ s.filter (fun p => e p = 1), SQ p := by
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2, one_mul]
    have hb' : (∑ p ∈ s.filter (fun p => e p = -1), e p * SQ p) = -(∑ p ∈ s.filter (fun p => e p = -1), SQ p) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2, neg_one_mul]
    rw [ha', hb', sub_eq_add_neg]

lemma slot (s : Finset ℕ) (p : ℕ) (e : ℕ → ℤ) (he : ∀ p ∈ s, e p = 1 ∨ e p = -1) :
    let c : ℤ := if p ∈ s then e p else 0
    let b : ℕ := if p ∈ s then 1 else 0
    (c = 0 ∧ b = 0) ∨ (c = 1 ∧ b = 1) ∨ (c = -1 ∧ b = 1) := by
  by_cases h : p ∈ s
  · rcases he p h with h' | h' <;> simp [h,h']
  · simp [h]

lemma classify (a b i j : ℕ) (c d : ℤ)
    (hi : (c = 0 ∧ i = 0) ∨ (c = 1 ∧ i = 1) ∨ (c = -1 ∧ i = 1))
    (hj : (d = 0 ∧ j = 0) ∨ (d = 1 ∧ j = 1) ∨ (d = -1 ∧ j = 1))
    (hc : a + b + i + j ≤ 5)
    (hm : Int.ModEq 24 ((a : ℤ) - (b : ℤ) + 4*c + 9*d) 149416) :
    (a = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = -1) ∨
    (a = 2 ∧ b = 1 ∧ c = 0 ∧ d = -1) ∨ (a = 3 ∧ b = 0 ∧ c = 1 ∧ d = 1) := by
  change _ % 24 = 16 at hm
  rcases hi with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;>
    rcases hj with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> omega

lemma counter (s : Finset ℕ) (e : ℕ → ℤ) (hs : s.card ≤ 5)
    (hp : ∀ p ∈ s, p.Prime ∧ (e p = 1 ∨ e p = -1))
    (he : ∑ p ∈ s, e p * SQ p = 149416) : False := by
  let t := s.erase 2
  let u := t.erase 3
  let a := u.filter (fun p => e p = 1)
  let b := u.filter (fun p => e p = -1)
  let f := fun p => e p * SQ p
  let c : ℤ := if 2 ∈ s then e 2 else 0
  let d : ℤ := if 3 ∈ t then e 3 else 0
  let i : ℕ := if 2 ∈ s then 1 else 0
  let j : ℕ := if 3 ∈ t then 1 else 0
  have hpt : ∀ p ∈ t, p.Prime ∧ (e p = 1 ∨ e p = -1) := fun p h => hp p (mem_of_mem_erase h)
  have hpu : ∀ p ∈ u, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p h
    obtain ⟨h3, ht⟩ := mem_erase.mp h
    exact ⟨(hpt p ht).1, (mem_erase.mp ht).1, h3⟩
  have hpa : ∀ p ∈ a, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := fun p h => hpu p (mem_filter.mp h).1
  have hpb : ∀ p ∈ b, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := fun p h => hpu p (mem_filter.mp h).1
  have h5 : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 → 5 ≤ p := by
    rintro p ⟨hp, hp2, hp3⟩
    have h₁ := hp.two_le
    have h₂ := prime_not_div hp hp2 (by decide)
    omega
  obtain ⟨hc, he'⟩ := strip s 2 f
  obtain ⟨hd, he''⟩ := strip t 3 f
  change s.card = t.card + i at hc
  change t.card = u.card + j at hd
  obtain ⟨hab, hsum⟩ := signCount u e (fun p h => (hpt p (mem_of_mem_erase h)).2)
  change a.card + b.card = u.card at hab
  change (∑ p ∈ u, f p) = (∑ p ∈ a, SQ p) - (∑ p ∈ b, SQ p) at hsum
  have hh : 149416 = (∑ p ∈ a, SQ p) - (∑ p ∈ b, SQ p) + 4*c + 9*d := by
    have hc' : (if 2 ∈ s then f 2 else 0) = 4*c := by
      by_cases h : 2 ∈ s
      · simp [h, c, f, SQ]; ring
      · simp [h, c]
    have hd' : (if 3 ∈ t then f 3 else 0) = 9*d := by
      by_cases h : 3 ∈ t
      · simp [h, d, f, SQ]; ring
      · simp [h, d]
    change (∑ p ∈ s, f p) = 149416 at he
    change (∑ p ∈ s, f p) = (∑ p ∈ t, f p) + _ at he'
    change (∑ p ∈ t, f p) = (∑ p ∈ u, f p) + _ at he''
    rw [he', he'', hsum, hc', hd'] at he
    linarith
  have hmm := (((sumSqMod a hpa).sub (sumSqMod b hpb)).add (Int.ModEq.refl (4*c))).add (Int.ModEq.refl (9*d))
  rw [← hh] at hmm
  have hi := slot s 2 e (fun p h => (hp p h).2)
  have hj := slot t 3 e (fun p h => (hpt p h).2)
  change (c = 0 ∧ i = 0) ∨ (c = 1 ∧ i = 1) ∨ (c = -1 ∧ i = 1) at hi
  change (d = 0 ∧ j = 0) ∨ (d = 1 ∧ j = 1) ∨ (d = -1 ∧ j = 1) at hj
  rcases classify a.card b.card i j c d hi hj (by omega) hmm.symm with ha | ⟨ha,hb,hc0,hd1⟩ | ⟨ha,hb,hc0,hd1⟩ | ⟨ha,hb,hc1,hd1⟩
  · have hnonneg : 0 ≤ ∑ p ∈ b, SQ p := sum_nonneg (fun _ _ => sq_nonneg _)
    rw [card_eq_zero.mp ha, sum_empty] at hh
    have hcl : c ≤ 1 := by omega
    have hdl : d ≤ 1 := by omega
    linarith
  · obtain ⟨p,hp'⟩ := card_eq_one.mp ha
    have hpA := hpa p (by simp [hp'])
    rw [hp', card_eq_zero.mp hb, sum_singleton, sum_empty, hc0, hd1] at hh
    exact noSingle hpA.1 (by linarith)
  · obtain ⟨p,q,hpq,ha'⟩ := card_eq_two.mp ha
    obtain ⟨r,hb'⟩ := card_eq_one.mp hb
    have hpA := hpa p (by simp [ha'])
    have hqA := hpa q (by simp [ha'])
    have hrB := hpb r (by simp [hb'])
    have hdis : ∀ x ∈ a, x ∉ b := by
      intro x hx hy
      have hx' : e x = 1 := (mem_filter.mp hx).2
      have hy' : e x = -1 := (mem_filter.mp hy).2
      omega
    have hpr : p ≠ r := by rintro rfl; exact hdis p (by simp [ha']) (by simp [hb'])
    have hqr : q ≠ r := by rintro rfl; exact hdis q (by simp [ha']) (by simp [hb'])
    simp [ha', hb', sum_insert, hpq, hc0, hd1] at hh
    exact noMixed hpA.1 hqA.1 hrB.1 (h5 p hpA) (h5 q hqA) (h5 r hrB) hpq hpr hqr (by linarith)
  · obtain ⟨p,q,r,hpq,hpr,hqr,ha'⟩ := card_eq_three.mp ha
    have hpA := hpa p (by simp [ha'])
    have hqA := hpa q (by simp [ha'])
    have hrA := hpa r (by simp [ha'])
    simp [ha', card_eq_zero.mp hb, sum_insert, hpq, hpr, hqr, hc1, hd1] at hh
    exact noTriple hpA.1 hqA.1 hrA.1 (h5 p hpA) (h5 q hqA) (h5 r hrA) hpq hpr hqr (by linarith)

lemma rep_to_set {n k : ℕ} (hk : 1 ≤ k) (h : OMA.S_oeis_a088910.Rep n k) :
    ∃ s : Finset ℕ, ∃ e : ℕ → ℤ, s.card = k ∧
      (∀ p ∈ s, Nat.Prime p ∧ (e p = 1 ∨ e p = -1)) ∧
      (∑ p ∈ s, e p * SQ p) = (n : ℤ) := by
  classical
  letI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨p, hp, hprime, e, he, hsum⟩ := h
  let s := Finset.univ.map (⟨p, hp⟩ : Fin k ↪ ℕ)
  let f := fun q => e (Function.invFun p q)
  have hf (i : Fin k) : f (p i) = e i := by
    dsimp [f]
    rw [Function.leftInverse_invFun hp i]
  refine ⟨s, f, by simp [s], ?_, ?_⟩
  · intro q hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hq
    refine ⟨hprime i, ?_⟩
    change f (p i) = 1 ∨ f (p i) = -1
    rw [hf]
    exact he i
  · simpa only [s, Finset.sum_map, Function.Embedding.coeFn_mk, hf] using hsum

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088910.main) := by
  intro h
  obtain ⟨k, hk1, hk5, hk⟩ := h 149416
  obtain ⟨s, e, hs, hp, he⟩ := OMA.rep_to_set hk1 hk
  exact OMA.counter s e (hs.trans_le hk5) hp he
