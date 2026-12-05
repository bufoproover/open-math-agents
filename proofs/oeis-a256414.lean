import OMAStatements.S_oeis_a256414

namespace GreedyOrder
open OMA.S_oeis_a256414

noncomputable def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | k+4 => next (terms k)

lemma base {i : ℕ} (hi : i ≤ 3) : a i = i := by
  interval_cases i <;> rfl

lemma history (k : ℕ) : (terms k).reverse = (List.range (k+3)).map (fun j => a (j+1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [terms, List.reverse_cons, ih]
    change _ = (List.range ((k+3).succ)).map _
    rw [List.range_succ (n := k+3), List.map_append]
    rfl

lemma atIndex {k j : ℕ} (hj : j < k+3) : (terms k).reverse.getD j 0 = a (j+1) := by
  rw [history, List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

lemma agrees {i : ℕ} (hi : 0 < i) : A121217 i = a i := by
  unfold A121217
  rw [atIndex (by omega), show i-1+1 = i by omega]

lemma back (k : ℕ) : (terms k).getD 1 0 = a (k+2) := by
  have hlen : (terms k).reverse.length = k+3 := by rw [history]; simp
  have h := congrFun (List.getD_reverse (l := (terms k).reverse) 1 (by omega)) 0
  rw [List.reverse_reverse, hlen, show k+3-1-1=k+1 by omega, atIndex (by omega)] at h
  exact h

lemma used {k m : ℕ} : m ∈ terms k ↔ ∃ j, 0 < j ∧ j < k+4 ∧ a j = m := by
  rw [← List.mem_reverse, history, List.mem_map]
  simp only [List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j+1, by omega, by omega, rfl⟩
  · rintro ⟨j, hj, hj', e⟩
    exact ⟨j-1, by omega, by simpa only [show j-1+1=j by omega]⟩

def candidates (i : ℕ) : Set ℕ :=
  {m | 0 < m ∧ ¬ Nat.Coprime m (a (i-2)) ∧ ∀ j < i, 0 < j → a j ≠ m}

lemma step {i : ℕ} (hi : 3 < i) : a i = sInf (candidates i) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k+4 := ⟨i-4, by omega⟩
  change next (terms k) = sInf (candidates (k+4))
  unfold next
  rw [back]
  congr 1
  ext m
  change (0 < m ∧ m ∉ terms k ∧ 1 < Nat.gcd m (a (k+2))) ↔
    (0 < m ∧ ¬ Nat.Coprime m (a (k+2)) ∧ ∀ j < k+4, 0 < j → a j ≠ m)
  rw [used]
  constructor
  · rintro ⟨hm, hf, hg⟩
    refine ⟨hm, ?_, fun j hj hj' e => hf ⟨j,hj',hj,e⟩⟩
    intro hc
    have := hc.gcd_eq_one
    omega
  · rintro ⟨hm, hc, hf⟩
    refine ⟨hm, ?_, ?_⟩
    · rintro ⟨j, hj, hj', e⟩
      exact hf j hj' hj e
    · have hg := Nat.gcd_pos_of_pos_left (a (k+2)) hm
      change Nat.gcd m (a (k+2)) ≠ 1 at hc
      omega

lemma shared {q v w : ℕ} (hq : q.Prime) (hv : q ∣ v) (hw : q ∣ w) :
    ¬ Nat.Coprime v w := by
  intro h
  exact hq.not_dvd_one (by simpa only [h.gcd_eq_one] using Nat.dvd_gcd hv hw)

lemma factor {v w : ℕ} (h : ¬ Nat.Coprime v w) :
    ∃ q, q.Prime ∧ q ∣ v ∧ q ∣ w := by
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd h
  exact ⟨q, hq, hd.trans (Nat.gcd_dvd_left _ _), hd.trans (Nat.gcd_dvd_right _ _)⟩

lemma available {i : ℕ} (h : 1 < a (i - 2)) : (candidates i).Nonempty := by
  let M := ∑ j ∈ Finset.range i, a j
  let k := (M + 1) * a (i - 2)
  have hk : M < k := by
    have hh := Nat.mul_le_mul_left (M + 1) (show 1 ≤ a (i - 2) by omega)
    simp only [Nat.mul_one] at hh
    change M < (M + 1) * a (i - 2)
    omega
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
  refine ⟨k, by omega, shared hq (hd.trans (by exact dvd_mul_left _ _)) hd, ?_⟩
  intro j hj _ e
  have hle : a j ≤ M := Finset.single_le_sum (fun b _ => Nat.zero_le (a b)) (Finset.mem_range.mpr hj)
  omega

lemma large {i : ℕ} (hi : 1 < i) : 1 < a i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hs : 3 < i
    · have hm : a i ∈ candidates i := by
        rw [step hs]
        exact Nat.sInf_mem (available (ih (i-2) (by omega) (by omega)))
      obtain ⟨q, hq, hd, _⟩ := factor hm.2.1
      exact hq.one_lt.trans_le (Nat.le_of_dvd hm.1 hd)
    · rw [base (by omega)]
      exact hi

lemma chosen {i : ℕ} (hi : 3 < i) : a i ∈ candidates i := by
  rw [step hi]
  exact Nat.sInf_mem (available (large (by omega)))

lemma positive {i : ℕ} (hi : 0 < i) : 0 < a i := by
  by_cases h : 1 < i
  · exact (large h).pos
  · rwa [base (by omega)]

lemma unique {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (e : a i = a j) : i = j := by
  have aux : ∀ {u v : ℕ}, 0 < u → u < v → a u ≠ a v := by
    intro u v hu huv
    by_cases h : 3 < v
    · exact (chosen h).2.2 u huv hu
    · rw [base (by omega : u ≤ 3), base (by omega : v ≤ 3)]
      exact ne_of_lt huv
  rcases lt_trichotomy i j with l | eq | g
  · exact (aux hi l e).elim
  · exact eq
  · exact (aux hj g e.symm).elim

lemma least {i k : ℕ} (hi : 3 < i) (hk : k ∈ candidates i) : a i ≤ k :=
  (step hi).trans_le (Nat.sInf_le hk)

lemma earlier {i k : ℕ} (hi : 3 < i) (hk : 0 < k) (hlt : k < a i)
    (h : ¬ Nat.Coprime k (a (i-2))) : ∃ j, 0 < j ∧ j < i ∧ a j = k := by
  classical
  by_contra hn
  exact (not_le_of_gt hlt) (least hi ⟨hk, h, fun j hj hp e => hn ⟨j, hp, hj, e⟩⟩)

def First (p t : ℕ) : Prop :=
  0 < t ∧ p ∣ a t ∧ ∀ i < t, 0 < i → ¬ p ∣ a i

lemma findFirst {p : ℕ} (h : ∃ t, 0 < t ∧ p ∣ a t) :
    ∃ t, First p t ∧ ∀ j, 0 < j → p ∣ a j → t ≤ j := by
  classical
  exact ⟨Nat.find h, ⟨(Nat.find_spec h).1, (Nat.find_spec h).2,
    fun _ hi hp hd => Nat.find_min h hi ⟨hp, hd⟩⟩,
    fun _ hj hd => Nat.find_min' h ⟨hj, hd⟩⟩

lemma firstShape {p t : ℕ} (hp : p.Prime) (big : 3 < p) (ht : First p t) :
    3 < t ∧ ∃ q, q.Prime ∧ q ∣ a (t-2) ∧ a t = q*p := by
  obtain ⟨hpos, hd, hfirst⟩ := ht
  have hbig : 3 < t := by
    have hle := Nat.le_of_dvd (positive hpos) hd
    by_contra! hb
    rw [base hb] at hle
    omega
  obtain ⟨q, hq, hqt, hqf⟩ := factor (chosen hbig).2.1
  have hne : q ≠ p := by
    rintro rfl
    exact hfirst (t-2) (by omega) (by omega) hqf
  have hcop := hq.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
  have hl := Nat.le_of_dvd (positive hpos) (hcop.mul_dvd_of_dvd_of_dvd hqt hd)
  have hu : a t ≤ q*p := by
    refine least hbig ⟨Nat.mul_pos hq.pos hp.pos, shared hq (dvd_mul_right q p) hqf, ?_⟩
    intro i hi hpi e
    exact hfirst i hi hpi (e ▸ (dvd_mul_left p q))
  exact ⟨hbig, q, hq, hqf, le_antisymm hu hl⟩

lemma smallerIntroduced {p r t : ℕ} (hp : 0 < p) (hr : r.Prime) (hbig : 3 < r)
    (hpr : p < r) (ht : First r t) : ∃ i, 0 < i ∧ i < t ∧ p ∣ a i := by
  obtain ⟨hstep, q, hq, hqf, he⟩ := firstShape hr hbig ht
  have hlt : q*p < a t := he ▸ Nat.mul_lt_mul_of_pos_left hpr hq.pos
  obtain ⟨i, hi, hit, ei⟩ := earlier hstep (Nat.mul_pos hq.pos hp) hlt
    (shared hq (dvd_mul_right q p) hqf)
  exact ⟨i, hi, hit, ei ▸ (dvd_mul_left p q)⟩

lemma soon {p t : ℕ} (hp : p.Prime) (ht : First p t) :
    ∃ i, 0 < i ∧ i ≤ t+2 ∧ a i = p := by
  by_cases hbig : 3 < p
  · obtain ⟨hb, q, hq, hqf, he⟩ := firstShape hp hbig ht
    by_cases hprev : ∃ i, 0 < i ∧ i < t+2 ∧ a i = p
    · obtain ⟨i, hi, hit, ei⟩ := hprev
      exact ⟨i, hi, hit.le, ei⟩
    have ht2 : 3 < t+2 := by omega
    have idx : t+2-2=t := by omega
    have hle : a (t+2) ≤ p := by
      refine least ht2 ⟨hp.pos, shared hp (dvd_refl p) (by rw [idx]; exact ht.2.1), ?_⟩
      exact fun i hi hpi ei => hprev ⟨i, hpi, hi, ei⟩
    obtain ⟨s, hs, hsa, hst⟩ := factor (chosen ht2).2.1
    rw [idx, he] at hst
    rcases hs.dvd_mul.mp hst with hsq | hsp
    · have eq := (Nat.prime_dvd_prime_iff_eq hs hq).mp hsq
      subst s
      have hlt : a (t+2) < a t := by
        rw [he]
        exact hle.trans_lt (by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hp.pos)
      obtain ⟨i, hi, hit, ei⟩ := earlier hb (positive (by omega)) hlt (shared hq hsa hqf)
      exact False.elim ((chosen ht2).2.2 i (by omega) hi ei)
    · have eq := (Nat.prime_dvd_prime_iff_eq hs hp).mp hsp
      subst s
      exact ⟨t+2, by omega, le_rfl, le_antisymm hle (Nat.le_of_dvd (positive (by omega)) hsa)⟩
  · exact ⟨p, hp.pos, by have := ht.1; omega, base (by omega)⟩

lemma ordered {i j p r : ℕ} (hi : 0 < i) (hj : 0 < j) (hp : p.Prime) (hr : r.Prime)
    (epi : a i = p) (erj : a j = r) (hpr : p < r) : i < j := by
  by_cases hb : 3 < r
  · have hjb : 3 < j := by
      by_contra! h
      rw [base h] at erj
      omega
    obtain ⟨q, hq, hqj, hqf⟩ := factor (chosen hjb).2.1
    rw [erj] at hqj
    have eq := (Nat.prime_dvd_prime_iff_eq hq hr).mp hqj
    subst q
    obtain ⟨t, ht, hmin⟩ := findFirst ⟨j-2, by omega, hqf⟩
    have htj := hmin (j-2) (by omega) hqf
    obtain ⟨k, hk, hkt, hpd⟩ := smallerIntroduced hp.pos hr hb hpr ht
    obtain ⟨s, hs, hsk⟩ := findFirst ⟨k, hk, hpd⟩
    have hle := hsk k hk hpd
    obtain ⟨l, hl, hls, el⟩ := soon hp hs
    have eq := unique hl hi (el.trans epi.symm)
    omega
  · have ei := unique hi hp.pos (epi.trans (base (i := p) (by omega)).symm)
    have ej := unique hj hr.pos (erj.trans (base (i := r) (by omega)).symm)
    omega
end GreedyOrder

open GreedyOrder in
theorem OMA.solution : type_of% @OMA.S_oeis_a256414.main := by
  intro i j hi hj hp hr hpr
  rw [agrees hi] at hp
  rw [agrees hj] at hr
  rw [agrees hi, agrees hj] at hpr
  exact ordered hi hj hp hr rfl rfl hpr