import OMAStatements.S_oeis_a361323

namespace A361323Work

def InA000469 (m : ℕ) : Prop := 0 < m ∧ Squarefree m ∧ ¬ m.Prime

def Allowed (s : ℕ → ℕ) (i : ℕ) : Set ℕ :=
  {m | InA000469 m ∧ (∀ j < i+2, s j ≠ m) ∧
    1 < m.gcd (s (i+1)) ∧ m.Coprime (s i) ∧ ¬ m ∣ s (i+1)}

def Greedy (s : ℕ → ℕ) : Prop :=
  s 0 = 1 ∧ s 1 = 6 ∧ ∀ i, s (i+2) ∈ Allowed s i ∧ ∀ m ∈ Allowed s i, s (i+2) ≤ m

lemma allowed_iff (s : ℕ → ℕ) (i m : ℕ) : m ∈ Allowed s i ↔
    OMA.S_oeis_a361323.Admissible (s i) (s (i+1)) ((Finset.range (i+2)).image s) m := by
  classical
  change (InA000469 m ∧ (∀ j < i+2, s j ≠ m) ∧ _) ↔ _
  unfold OMA.S_oeis_a361323.Admissible OMA.S_oeis_a361323.IsA000469 InA000469
  simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
  constructor
  · rintro ⟨⟨_, hsf, hnp⟩, hu, hg⟩
    exact ⟨⟨hsf, hnp⟩, hu, hg⟩
  · rintro ⟨⟨hsf, hnp⟩, hu, hg⟩
    exact ⟨⟨Nat.pos_of_ne_zero hsf.ne_zero, hsf, hnp⟩, hu, hg⟩

lemma adapt {s : ℕ → ℕ} (hs : OMA.S_oeis_a361323.IsA361321 s) : Greedy s := by
  refine ⟨hs.1, hs.2.1, fun i => ?_⟩
  have h := hs.2.2 (i+2) (by omega)
  rw [Nat.add_sub_cancel, show i+2-1 = i+1 by omega] at h
  exact ⟨(allowed_iff s i _).2 h.1, fun m hm =>
    Nat.le_of_not_gt (fun hlt => h.2 m hlt ((allowed_iff s i m).1 hm))⟩

variable {s : ℕ → ℕ}

lemma values (hs : Greedy s) (i : ℕ) : InA000469 (s i) := by
  rcases i with _ | _ | i
  · rw [hs.1]; exact ⟨by decide, squarefree_one, by decide⟩
  · rw [hs.2.1]
    exact ⟨by decide, by simpa using (Nat.squarefree_mul (show Nat.Coprime 2 3 by decide)).2 ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩, by decide⟩
  · exact (hs.2.2 i).1.1

lemma inj (hs : Greedy s) : Function.Injective s := by
  have h : ∀ i j, i < j → s i ≠ s j := by
    intro i j hij
    rcases j with _ | _ | j
    · omega
    · have : i = 0 := by omega
      subst i
      rw [hs.1, hs.2.1]
      decide
    · exact (hs.2.2 j).1.2.1 i hij
  intro i j he
  by_contra! hn
  rcases lt_or_gt_of_ne hn with hij | hij
  · exact h i j hij he
  · exact h j i hij he.symm

lemma eventually_gt (hs : Greedy s) (b : ℕ) : ∃ N, ∀ i ≥ N, b < s i := by
  have hf : Set.Finite (s ⁻¹' Set.Iic b) := (Set.finite_Iic b).preimage (inj hs).injOn
  obtain ⟨N, hN⟩ := hf.bddAbove
  refine ⟨N+1, fun i hi => ?_⟩
  by_contra! hb
  have hle := hN (show i ∈ s ⁻¹' Set.Iic b from hb)
  omega

lemma link (hs : Greedy s) (i : ℕ) : ∃ p, Nat.Prime p ∧ p ∣ s (i+1) ∧ p ∣ s (i+2) := by
  have hgt := (hs.2.2 i).1.2.2.1
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show (s (i+2)).gcd (s (i+1)) ≠ 1 by omega)
  exact ⟨p, hp, hd.trans (Nat.gcd_dvd_right ..), hd.trans (Nat.gcd_dvd_left ..)⟩

lemma forbid {p a b : ℕ} (hp : p.Prime) (h : a.Coprime b) (ha : p ∣ a) : ¬ p ∣ b := by
  intro hb
  have hh := Nat.dvd_gcd ha hb
  have he : Nat.gcd a b = 1 := h
  rw [he] at hh
  exact hp.not_dvd_one hh

lemma connected {p a b : ℕ} (hp : p.Prime) (hpos : 0 < a) (ha : p ∣ a) (hb : p ∣ b) : 1 < Nat.gcd a b := by
  exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b hpos) (Nat.dvd_gcd ha hb))

lemma cp_prime {p a : ℕ} (hp : p.Prime) (h : ¬ p ∣ a) : p.Coprime a :=
  (Nat.Prime.coprime_iff_not_dvd hp).2 h

lemma entry_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) : InA000469 (p*q) := by
  refine ⟨Nat.mul_pos hp.pos hq.pos, (Nat.squarefree_mul ((Nat.coprime_primes hp hq).2 h)).2 ⟨hp.squarefree, hq.squarefree⟩, ?_⟩
  exact Nat.not_prime_mul hp.ne_one hq.ne_one

lemma unbounded_factors (hs : Greedy s) (K : ℕ) : ∃ r, Nat.Prime r ∧ K < r ∧ ∃ i, r ∣ s i := by
  classical
  by_contra! hn
  let F := (Finset.range (K+1)).filter Nat.Prime
  obtain ⟨N,hN⟩ := eventually_gt hs (∏ p ∈ F, p)
  have hsub : (s N).primeFactors ⊆ F := by
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    simp [F, hp'.1]
    by_contra! hh
    exact hn p hp'.1 (by omega) N hp'.2.1
  have hd := Finset.prod_dvd_prod_of_subset (s N).primeFactors F id hsub
  change (∏ p ∈ (s N).primeFactors, p) ∣ ∏ p ∈ F, p at hd
  rw [Nat.prod_primeFactors_of_squarefree (values hs N).2.1] at hd
  have hpos : 0 < ∏ p ∈ F, p := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  exact (not_le_of_gt (hN N le_rfl)) (Nat.le_of_dvd hpos hd)

lemma first_factor (hs : Greedy s) {r : ℕ} (hr : r.Prime) {i : ℕ}
    (hri : r ∣ s (i+2)) (hf : ∀ j < i+2, ¬ r ∣ s j) :
    ∃ p, p.Prime ∧ p ∣ s (i+1) ∧ s (i+2) = p*r := by
  obtain ⟨p,hp,hpl,hpr⟩ := link hs i
  have hne : p ≠ r := fun he => hf (i+1) (by omega) (he ▸ hpl)
  have hprod := (Nat.coprime_primes hp hr).2 hne |>.mul_dvd_of_dvd_of_dvd hpr hri
  have hentry := entry_mul hp hr hne
  have hcp : (s (i+2)).Coprime (s i) := (hs.2.2 i).1.2.2.2.1
  have hle := (hs.2.2 i).2 (p*r) (show p*r ∈ _ from
    ⟨hentry, fun j hj he => hf j hj (he.symm ▸ dvd_mul_left r p),
    connected hp hentry.1 (dvd_mul_right p r) hpl,
    hcp.coprime_dvd_left hprod,
    fun hd => hf (i+1) (by omega) ((dvd_mul_left r p).trans hd)⟩)
  exact ⟨p,hp,hpl,le_antisymm hle (Nat.le_of_dvd (values hs (i+2)).1 hprod)⟩

lemma two_recurs (hs : Greedy s) : ∀ K, ∃ i ≥ K, 2 ∣ s i := by
  by_contra! h
  obtain ⟨K,hK⟩ := h
  obtain ⟨r,hr,hrb,hrex⟩ := unbounded_factors hs ((Finset.range (K+2)).sup s + 2)
  classical
  let k := Nat.find hrex
  have hkr : r ∣ s k := Nat.find_spec hrex
  have hbefore : ∀ j < k, ¬ r ∣ s j := fun j hj => Nat.find_min hrex hj
  have hk : K+2 ≤ k := by
    by_contra! hlt
    have hks : s k ≤ (Finset.range (K+2)).sup s := Finset.le_sup (Finset.mem_range.mpr hlt)
    have := Nat.le_of_dvd (values hs k).1 hkr
    omega
  let i := k-2
  have hei : i+2 = k := by dsimp [i]; omega
  rw [← hei] at hkr hbefore
  obtain ⟨p,hp,hpl,hf⟩ := first_factor hs hr hkr hbefore
  obtain ⟨q,hq,hql,hqr⟩ := link hs (i+1)
  have hnq := forbid hq (hs.2.2 (i+1)).1.2.2.2.1 hqr
  change q ∣ s (i+2) at hql
  rw [hf] at hql
  rcases hq.dvd_mul.mp hql with hup | hur
  · exact hnq (hup.trans hpl)
  have hqr' : r ∣ s (i+1+2) := (Nat.prime_dvd_prime_iff_eq hq hr).mp hur ▸ hqr
  have hr2 : r ≠ 2 := by omega
  have hentry := entry_mul hr Nat.prime_two hr2
  have hnotpred : ¬ 2 ∣ s (i+1) := hK _ (by omega)
  have hnotcur : ¬ 2 ∣ s (i+2) := hK _ (by omega)
  have hle := (hs.2.2 (i+1)).2 (r*2) (show r*2 ∈ _ from
    ⟨hentry, fun j hj he => hK j (by
        by_contra! hsmall
        exact hbefore j (by omega) (he.symm ▸ dvd_mul_right r 2)) (he.symm ▸ dvd_mul_left 2 r),
      connected hr hentry.1 (dvd_mul_right r 2) hkr,
      (cp_prime hr (hbefore (i+1) (by omega))).mul_left (cp_prime Nat.prime_two hnotpred),
      fun hd => hnotcur ((dvd_mul_left 2 r).trans hd)⟩)
  obtain ⟨t,ht⟩ := hqr'
  have htpos : 0 < t := by
    have ha := (values hs (i+1+2)).1
    rw [ht] at ha
    exact Nat.pos_of_mul_pos_left ha
  have htne : t ≠ 1 := by
    intro he
    simp [he] at ht
    exact (values hs (i+1+2)).2.2 (ht.symm ▸ hr)
  have htle : t ≤ 2 := Nat.le_of_mul_le_mul_left (ht ▸ hle) hr.pos
  have hte : t = 2 := by omega
  exact hK (i+1+2) (by omega) (ht ▸ (hte.symm ▸ dvd_mul_left 2 r))

def Recurs (s : ℕ → ℕ) (p : ℕ) : Prop := ∀ K, ∃ i ≥ K, p ∣ s i

lemma recur_heads (hs : Greedy s) {p : ℕ} (hp : p.Prime) (hpR : Recurs s p) (K : ℕ) :
    ∃ i ≥ K, ¬ p ∣ s i ∧ p ∣ s (i+1) := by
  obtain ⟨j,hj,hpj⟩ := hpR (K+2)
  let i := j-2
  have he : i+2 = j := by dsimp [i]; omega
  have hpj' : p ∣ s (i+2) := he.symm ▸ hpj
  have hpi := forbid hp (hs.2.2 i).1.2.2.2.1 hpj'
  by_cases h : p ∣ s (i+1)
  · exact ⟨i,by omega,hpi,h⟩
  · exact ⟨i+1,by omega,h,hpj'⟩

lemma with_absent (hs : Greedy s) {p d : ℕ} (hp : p.Prime) (hpR : Recurs s p)
    (he : InA000469 (p*d)) (hd : ∃ K, ∀ i ≥ K, Nat.Coprime d (s i)) (hd1 : 1 < d) : ∃ i, s i = p*d := by
  by_contra! hn
  obtain ⟨D,hD⟩ := hd
  obtain ⟨N,hN⟩ := eventually_gt hs (p*d)
  obtain ⟨i,hi,hpi,hpj⟩ := recur_heads hs hp hpR (max D N)
  have hle := (hs.2.2 i).2 (p*d) (show p*d ∈ _ from
    ⟨he, fun j _ => hn j, connected hp he.1 (dvd_mul_right p d) hpj,
      (cp_prime hp hpi).mul_left (hD i (by omega)), fun hdd =>
        (Nat.not_coprime_of_dvd_of_dvd hd1 (dvd_refl d) ((dvd_mul_left d p).trans hdd)) (hD (i+1) (by omega))⟩)
  exact (not_le_of_gt (hN (i+2) (by omega))) hle

lemma prime_recurrent (hs : Greedy s) {p : ℕ} (hp : p.Prime) : Recurs s p := by
  unfold Recurs
  by_contra! hn
  obtain ⟨N,hN⟩ := hn
  classical
  let M := (Finset.range N).sup s
  have hbound (i : ℕ) (hi : p ∣ s i) : s i ≤ M := by
    exact Finset.le_sup (Finset.mem_range.mpr (by by_contra! h; exact hN i h hi))
  obtain ⟨q,hqbig,hq⟩ := Nat.exists_infinite_primes (M+p+3)
  have hnq : ¬ Recurs s q := by
    intro hRq
    have hqp : q ≠ p := by omega
    have hcp : ∃ K, ∀ i ≥ K, Nat.Coprime p (s i) := ⟨N, fun i hi => cp_prime hp (hN i hi)⟩
    obtain ⟨j,hj⟩ := with_absent hs hq hRq (entry_mul hq hp hqp) hcp hp.one_lt
    have hb := hbound j (hj.symm ▸ dvd_mul_left p q)
    have hle := Nat.le_of_dvd (values hs j).1 (hj.symm ▸ dvd_mul_right q p)
    omega
  have hnq' : ∃ K, ∀ i ≥ K, ¬ q ∣ s i := by simpa [Recurs, not_forall, not_exists, not_and] using hnq
  obtain ⟨Q,hQ⟩ := hnq'
  have hp2 : p ≠ 2 := fun he => by
    subst p
    obtain ⟨i,hi,h⟩ := two_recurs hs N
    exact hN i hi h
  have hqp : q ≠ p := by omega
  have hq2 : q ≠ 2 := by omega
  have hdcp : (p*q).Coprime 2 := ((Nat.coprime_primes hp Nat.prime_two).2 hp2).mul_left ((Nat.coprime_primes hq Nat.prime_two).2 hq2)
  have hqp' : InA000469 (p*q) := entry_mul hp hq hqp.symm
  have he : InA000469 (2*(p*q)) := ⟨Nat.mul_pos (by decide) hqp'.1,
    (Nat.squarefree_mul hdcp.symm).2 ⟨Nat.prime_two.squarefree, hqp'.2.1⟩,
    Nat.not_prime_mul (by decide) (by nlinarith [hp.two_le,hq.two_le])⟩
  obtain ⟨i,hi⟩ := with_absent hs Nat.prime_two (two_recurs hs) he
    ⟨max N Q, fun i hi => (cp_prime hp (hN i (by omega))).mul_left (cp_prime hq (hQ i (by omega)))⟩
    (by nlinarith [hp.two_le,hq.two_le])
  have hpdiv : p ∣ 2*(p*q) := (dvd_mul_right p q).trans (dvd_mul_left (p*q) 2)
  have hqdiv : q ∣ 2*(p*q) := (dvd_mul_left q p).trans (dvd_mul_left (p*q) 2)
  have hb := hbound i (hi.symm ▸ hpdiv)
  have hle := Nat.le_of_dvd (values hs i).1 (hi.symm ▸ hqdiv)
  omega

lemma finite_heads {H P : ℕ → Prop} {B : ℕ}
    (hP : ∀ j, P j → j < B ∨ ∃ i, H i ∧ j = i + 2)
    (hmap : ∃ f : ℕ × Bool → ℕ, (∀ i b, H i → P (f (i,b)) ∧ f (i,b) ≤ i) ∧
      Set.InjOn f {v | H v.1}) : ∃ N, ∀ i ≥ N, ¬ H i := by
  classical
  obtain ⟨f, hf, hfi⟩ := hmap
  let heads (N : ℕ) := (Finset.range N).filter H
  have hcard (N : ℕ) : (heads N).card ≤ B := by
    let T := (Finset.range B) ∪ (heads N).image (· + 2)
    have hle : ((heads N) ×ˢ (Finset.univ : Finset Bool)).card ≤ T.card := by
      apply Finset.card_le_card_of_injOn f
      · rintro ⟨i,b⟩ hi
        have hii : i < N ∧ H i := by simpa [heads] using hi
        obtain ⟨hP', hb⟩ := hf i b hii.2
        rcases hP _ hP' with hj | ⟨k,hk,he⟩
        · exact Finset.mem_union_left _ (Finset.mem_range.mpr hj)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, by simp [heads, hk]; omega, he.symm⟩)
      · intro a ha b hb
        apply hfi
        · exact (Finset.mem_filter.mp (Finset.mem_product.mp ha).1).2
        · exact (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).2
    have hle' : T.card ≤ B + (heads N).card := by
      calc
        T.card ≤ (Finset.range B).card + ((heads N).image (·+2)).card := Finset.card_union_le _ _
        _ ≤ _ := by simpa using Finset.card_image_le (s := heads N) (f := (· + 2))
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at hle
    omega
  by_contra! hinf
  have hmany (k : ℕ) : ∃ F : Finset ℕ, F.card = k ∧ ∀ i ∈ F, H i := by
    induction k with
    | zero => exact ⟨∅, rfl, by simp⟩
    | succ k ih =>
      obtain ⟨F,hF,hFH⟩ := ih
      obtain ⟨i,hi,hHi⟩ := hinf (F.sup id + 1)
      have hni : i ∉ F := fun h => by
        have hfi : i ≤ F.sup id := Finset.le_sup (f := id) h
        omega
      exact ⟨insert i F, by simp [hni, hF], by simpa [Finset.mem_insert, or_imp, forall_and] using ⟨hHi,hFH⟩⟩
  obtain ⟨F,hF,hFH⟩ := hmany (B+1)
  have hsub : F ⊆ heads (F.sup id + 1) := by
    intro i hi
    have hFi : i ≤ F.sup id := Finset.le_sup (f := id) hi
    have hHi : H i := hFH i hi
    simp [heads, hHi]
    omega
  have hc := Finset.card_le_card hsub
  have hb := hcard (F.sup id + 1)
  omega

lemma classify {T F : ℕ → Prop} {B : ℕ}
    (hB : ¬ T B) (hstep : ∀ i ≥ B, ¬ T i → T (i+1) → F (i+1))
    (hgap : ∀ k, F k → ¬ T (k+2)) :
    ∀ j ≥ B, T j → ∃ i, (B ≤ i ∧ ¬ T i ∧ F (i+1)) ∧ (j = i+1 ∨ j = i+2) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj ht
    have hne : j ≠ B := fun he => hB (he ▸ ht)
    obtain ⟨k, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
    by_cases htk : T k
    · obtain ⟨i, hi, he | he⟩ := ih k (by omega) (by omega) htk
      · exact ⟨i,hi,Or.inr (by omega)⟩
      · exact False.elim (hgap (i+1) hi.2.2 (by simpa [he, Nat.add_assoc] using ht))
    · exact ⟨k,⟨by omega,htk,hstep k (by omega) htk ht⟩,Or.inl rfl⟩

lemma two_factors {m : ℕ} (hm : InA000469 m) (hm1 : m ≠ 1) :
    ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ m ∧ q ∣ m ∧ p < m ∧ q < m := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hm1
  obtain ⟨t, ht⟩ := hd
  have ht1 : t ≠ 1 := by
    intro he
    have : m = p := by simpa [he] using ht
    exact hm.2.2 (this.symm ▸ hp)
  obtain ⟨q,hq,hqt⟩ := Nat.exists_prime_and_dvd ht1
  have hcp : p.Coprime t := Nat.coprime_of_squarefree_mul (ht ▸ hm.2.1)
  have hne : p ≠ q := fun he => forbid hp hcp (dvd_refl p) (he ▸ hqt)
  have hqm : q ∣ m := hqt.trans (ht.symm ▸ dvd_mul_left t p)
  have hlt (r : ℕ) (hr : r.Prime) (hrm : r ∣ m) : r < m :=
    lt_of_le_of_ne (Nat.le_of_dvd hm.1 hrm) (fun he => hm.2.2 (he ▸ hr))
  exact ⟨p,q,hp,hq,hne,ht.symm ▸ dvd_mul_right p t,hqm,hlt p hp (ht.symm ▸ dvd_mul_right p t),hlt q hq hqm⟩

lemma full_gives_partial (hs : Greedy s) {m p i : ℕ}
    (hp : p.Prime) (hpm : p ∣ m) (hlt : p < m)
    (hi : 1 ≤ i) (hprev : m.Coprime (s i))
    (hdvd : m ∣ s (i+1)) :
    ∃ j, j ≤ i ∧ s j = p * (s (i+1) / m) := by
  let d := s (i+1) / m
  have hf : m*d = s (i+1) := Nat.mul_div_cancel' hdvd
  obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
  obtain ⟨r,hr,hrprev,hrcur⟩ := link hs k
  change r ∣ s (k+1+1) at hrcur
  have hrm : ¬ r ∣ m := fun hd => forbid hr hprev hd hrprev
  have hrd : r ∣ d := (hr.dvd_mul.mp (hf.symm ▸ hrcur)).resolve_left hrm
  have hgood := (hs.2.2 k).1
  have hpos : 0 < s (k+2) := hgood.1.1
  have hdpos : 0 < d := Nat.pos_of_mul_pos_left (hf ▸ hpos)
  have hdgt : 1 < d := lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd hdpos hrd)
  have hds : p*d ∣ s (k+2) := hf ▸ Nat.mul_dvd_mul_right hpm d
  have he : InA000469 (p*d) := ⟨Nat.mul_pos hp.pos hdpos,
    hgood.1.2.1.squarefree_of_dvd hds, Nat.not_prime_mul hp.ne_one (by omega)⟩
  by_contra! hn
  have hcp : (s (k+2)).Coprime (s k) := hgood.2.2.2.1
  have hle := (hs.2.2 k).2 (p*d) (show p*d ∈ _ from
    ⟨he, fun j hj => hn j (by omega), connected hr he.1 (hrd.trans (dvd_mul_left d p)) hrprev,
    hcp.coprime_dvd_left hds, fun hh => forbid hp hprev hpm ((dvd_mul_right p d).trans hh)⟩)
  rw [← hf] at hle
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hlt hdpos)) hle

lemma missing_dense (hs : Greedy s) {m : ℕ} (hm : InA000469 m)
    (hmiss : ∀ j, s j ≠ m) : ∃ N, ∀ i ≥ N, ¬ m.Coprime (s i) := by
  classical
  have hm1 : m ≠ 1 := fun he => hmiss 0 (hs.1.trans he.symm)
  obtain ⟨p,q,hp,hq,hpq,hpm,hqm,hpl,hql⟩ := two_factors hm hm1
  obtain ⟨N,hN⟩ := eventually_gt hs m
  by_contra! hn
  obtain ⟨B,hB,hBcp⟩ := hn (max N 1)
  let T (i : ℕ) := ¬ m.Coprime (s i)
  let F (i : ℕ) := m ∣ s i
  let H (i : ℕ) := B ≤ i ∧ ¬ T i ∧ F (i+1)
  let P (i : ℕ) := T i ∧ ¬ F i
  have hstep (i : ℕ) (hi : i ≥ B) (hti : ¬ T i) (htj : T (i+1)) : F (i+1) := by
    by_contra hf
    have hpos := Nat.gcd_pos_of_pos_left (s (i+1)) hm.1
    change m.gcd (s (i+1)) ≠ 1 at htj
    have hle := (hs.2.2 i).2 m (show m ∈ _ from
      ⟨hm, fun j _ => hmiss j, by omega, not_not.mp hti, hf⟩)
    exact (not_le_of_gt (hN (i+2) (by omega))) hle
  have hgap (k : ℕ) (hk : F k) : ¬ T (k+2) := by
    have hcp : (s (k+2)).Coprime (s k) := (hs.2.2 k).1.2.2.2.1
    exact not_not.mpr (hcp.coprime_dvd_right hk).symm
  have hclass : ∀ j ≥ B, T j → ∃ i, H i ∧ (j = i+1 ∨ j = i+2) :=
    classify (not_not.mpr hBcp) hstep hgap
  have hP : ∀ j, P j → j < B ∨ ∃ i, H i ∧ j = i+2 := by
    intro j hj
    by_cases hjb : j < B
    · exact Or.inl hjb
    · obtain ⟨i,hi,he | he⟩ := hclass j (by omega) hj.1
      · exact False.elim (hj.2 (he.symm ▸ hi.2.2))
      · exact Or.inr ⟨i,hi,he⟩
  let d (i : ℕ) := s (i+1) / m
  have hd (i : ℕ) (hi : H i) : m * d i = s (i+1) := Nat.mul_div_cancel' hi.2.2
  have hdcp (i : ℕ) (hi : H i) : m.Coprime (d i) :=
    Nat.coprime_of_squarefree_mul ((hd i hi).symm ▸ (values hs (i+1)).2.1)
  let c (b : Bool) := if b then q else p
  have hcprime (b : Bool) : (c b).Prime := by cases b <;> simp [c, hp, hq]
  have hcm (b : Bool) : c b ∣ m := by cases b <;> simp [c, hpm,hqm]
  have hcl (b : Bool) : c b < m := by cases b <;> simp [c, hpl,hql]
  have hcne {a b : Bool} (hab : a ≠ b) : c a ≠ c b := by
    cases a <;> cases b <;> simpa [c, hpq, Ne.symm hpq] using hab
  have hchoose : ∀ (i : ℕ) (b : Bool), ∃ j, H i → P j ∧ j ≤ i ∧ s j = c b * d i := by
    intro i b
    by_cases hi : H i
    · have hib : B ≤ i := hi.1
      obtain ⟨j,hj,he⟩ := full_gives_partial hs (hcprime b) (hcm b) (hcl b) (by omega)
        (not_not.mp hi.2.1) hi.2.2
      refine ⟨j, fun _ => ⟨⟨?_, ?_⟩,hj,he⟩⟩
      · exact fun h => forbid (hcprime b) h (hcm b) (he.symm ▸ dvd_mul_right (c b) (d i))
      · intro hf
        have hdv : c (!b) ∣ c b * d i := he ▸ (hcm (!b)).trans hf
        rcases (hcprime (!b)).dvd_mul.mp hdv with hh | hh
        · have hb : (!b) ≠ b := by cases b <;> decide
          exact hcne hb ((Nat.prime_dvd_prime_iff_eq (hcprime (!b)) (hcprime b)).mp hh)
        · exact forbid (hcprime (!b)) (hdcp i hi) (hcm (!b)) hh
    · exact ⟨0, fun h => (hi h).elim⟩
  choose f hf using hchoose
  have hmap : ∃ g : ℕ × Bool → ℕ, (∀ i b, H i → P (g (i,b)) ∧ g (i,b) ≤ i) ∧
      Set.InjOn g {v | H v.1} := by
    refine ⟨fun v => f v.1 v.2, fun i b h => ⟨(hf i b h).1, (hf i b h).2.1⟩, ?_⟩
    rintro ⟨i,a⟩ hi ⟨k,b⟩ hk h
    change H i at hi
    change H k at hk
    change f i a = f k b at h
    have he := (hf i a hi).2.2.symm.trans ((congrArg s h).trans (hf k b hk).2.2)
    have hab : a = b := by
      by_contra hh
      have hv : c a ∣ c b * d k := he ▸ dvd_mul_right (c a) (d i)
      rcases (hcprime a).dvd_mul.mp hv with hv | hv
      · exact hcne hh ((Nat.prime_dvd_prime_iff_eq (hcprime a) (hcprime b)).mp hv)
      · exact forbid (hcprime a) (hdcp k hk) (hcm a) hv
    subst b
    have he' : d i = d k := Nat.eq_of_mul_eq_mul_left (hcprime a).pos he
    have hidx := inj hs ((hd i hi).symm.trans ((congrArg (m * ·) he').trans (hd k hk)))
    have hik : i = k := by omega
    subst k
    rfl
  obtain ⟨U,hU⟩ := finite_heads hP hmap
  obtain ⟨j,hj,hpj⟩ := prime_recurrent hs hp (max B U + 3)
  have htj : T j := fun hc => forbid hp hc hpm hpj
  obtain ⟨i,hi,hej⟩ := hclass j (by omega) htj
  exact hU i (by rcases hej with h | h <;> omega) hi

lemma pair_choice (hs : Greedy s) {p q N i : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdense : ∀ k ≥ N, ¬ (p*q).Coprime (s k)) (hi : N ≤ i) :
    (p ∣ s i ∨ q ∣ s i) ∧ ¬ (p ∣ s i ∧ q ∣ s i) := by
  constructor
  · by_contra! h
    exact hdense i hi ((cp_prime hp h.1).mul_left (cp_prime hq h.2))
  · rintro ⟨hpi,hqi⟩
    have hcp : (s (i+2)).Coprime (s i) := (hs.2.2 i).1.2.2.2.1
    exact hdense (i+2) (by omega) ((cp_prime hp (forbid hp hcp.symm hpi)).mul_left (cp_prime hq (forbid hq hcp.symm hqi)))

lemma all_values (hs : Greedy s) : ∀ m, InA000469 m → ∃ n, s n = m := by
  intro m hm
  by_contra! hn
  obtain ⟨N,hN⟩ := missing_dense hs hm hn
  let M := (Finset.range N).sup s
  obtain ⟨p,hpb,hp⟩ := Nat.exists_infinite_primes (M+m+1)
  obtain ⟨q,hqb,hq⟩ := Nat.exists_infinite_primes (p+1)
  obtain ⟨r,hrb,hr⟩ := Nat.exists_infinite_primes (q+1)
  have hmiss (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hab : a < b) (hMa : M < a) (hma : m < a) :
      ∃ J, ∀ i ≥ J, ¬ (a*b).Coprime (s i) := by
    apply missing_dense hs (entry_mul ha hb (by omega))
    intro i he
    by_cases hi : i < N
    · have hle : s i ≤ M := Finset.le_sup (Finset.mem_range.mpr hi)
      have hle' := Nat.le_of_dvd (values hs i).1 (he.symm ▸ dvd_mul_right a b)
      omega
    · have hcpA := cp_prime ha (fun hd => (not_le_of_gt hma) (Nat.le_of_dvd hm.1 hd))
      have hcpB := cp_prime hb (fun hd => (not_le_of_gt (show m < b by omega)) (Nat.le_of_dvd hm.1 hd))
      exact hN i (by omega) (he.symm ▸ (hcpA.mul_left hcpB).symm)
  obtain ⟨A,hA⟩ := hmiss p q hp hq (by omega) (by omega) (by omega)
  obtain ⟨B,hB⟩ := hmiss p r hp hr (by omega) (by omega) (by omega)
  obtain ⟨C,hC⟩ := hmiss q r hq hr (by omega) (by omega) (by omega)
  let i := A+B+C
  have hPQ := pair_choice hs hp hq hA (i := i) (by dsimp [i]; omega)
  have hPR := pair_choice hs hp hr hB (i := i) (by dsimp [i]; omega)
  have hQR := pair_choice hs hq hr hC (i := i) (by dsimp [i]; omega)
  rcases hPQ.1 with hpi | hqi
  · rcases hQR.1 with hqi | hri
    · exact hPQ.2 ⟨hpi,hqi⟩
    · exact hPR.2 ⟨hpi,hri⟩
  · rcases hPR.1 with hpi | hri
    · exact hPQ.2 ⟨hpi,hqi⟩
    · exact hQR.2 ⟨hqi,hri⟩

end A361323Work

theorem OMA.solution : type_of% @OMA.S_oeis_a361323.main := by
  intro s hs m hm
  exact A361323Work.all_values (A361323Work.adapt hs) m ⟨Nat.pos_of_ne_zero hm.1.ne_zero, hm.1, hm.2⟩
