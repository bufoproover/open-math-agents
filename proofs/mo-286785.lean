import OMAStatements.S_mo_286785

namespace Src.S_mo_286785

abbrev Golomb := ℕ+

def golombTopology : TopologicalSpace Golomb :=
  TopologicalSpace.generateFrom
    {U : Set Golomb | ∃ a b : Golomb, PNat.Coprime a b ∧
      U = {x : Golomb | ∃ n : ℕ, (x : ℕ) = (a : ℕ) + (b : ℕ) * n}}

def Claim : Prop :=
    ∀ (F : Finset Golomb) (f : {x : Golomb // x ∈ F} → Golomb),
      ∃ g : Golomb → Golomb,
        @Continuous Golomb Golomb golombTopology golombTopology g ∧
          ∀ x : {x : Golomb // x ∈ F}, g x.val = f x 

end Src.S_mo_286785

namespace Src.S_mo_286785

lemma gcd_lcm_pos {m a b : ℕ} (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
    Nat.gcd m (Nat.lcm a b) = Nat.lcm (Nat.gcd m a) (Nat.gcd m b) := by
  apply Nat.eq_of_factorization_eq
  · exact (Nat.gcd_pos_of_pos_left _ hm).ne'
  · exact (Nat.lcm_pos (Nat.gcd_pos_of_pos_left _ hm) (Nat.gcd_pos_of_pos_left _ hm)).ne'
  · intro p
    rw [Nat.factorization_gcd hm.ne' (Nat.lcm_ne_zero ha.ne' hb.ne'),
      Nat.factorization_lcm ha.ne' hb.ne',
      Nat.factorization_lcm (Nat.gcd_pos_of_pos_left _ hm).ne' (Nat.gcd_pos_of_pos_left _ hm).ne',
      Nat.factorization_gcd hm.ne' ha.ne', Nat.factorization_gcd hm.ne' hb.ne']
    exact inf_sup_left _ _ _

lemma gcd_finset_lcm {ι : Type*} [DecidableEq ι] (t : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ t, 0 < m i) (a : ℕ) (ha : 0 < a) :
    Nat.gcd a (t.lcm m) = t.lcm (fun i => Nat.gcd a (m i)) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
      have hmt : ∀ j ∈ t, 0 < m j := fun j hj => hm j (Finset.mem_insert_of_mem hj)
      have hmi : 0 < m i := hm i (Finset.mem_insert_self i t)
      have hlc : 0 < t.lcm m := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun j hj => (hmt j hj).ne'))
      rw [Finset.lcm_insert]
      change Nat.gcd a (Nat.lcm (m i) (t.lcm m)) = _
      rw [gcd_lcm_pos ha hmi hlc, ih hmt]
      rw [Finset.lcm_insert]
      rfl

lemma modEq_finset_lcm {ι : Type*} [DecidableEq ι] (t : Finset ι) (f : ι → ℕ) {a b : ℕ}
    (h : ∀ i ∈ t, a ≡ b [MOD f i]) : a ≡ b [MOD t.lcm f] := by
  induction t using Finset.induction_on with
  | empty => exact Nat.modEq_one
  | insert i t hi ih =>
      rw [Finset.lcm_insert]
      exact Nat.mod_lcm (h i (Finset.mem_insert_self i t)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma exists_crt {ι : Type*} [DecidableEq ι] (t : Finset ι) (a m : ι → ℕ)
    (hm : ∀ i ∈ t, 0 < m i)
    (h : ∀ i ∈ t, ∀ j ∈ t, a i ≡ a j [MOD Nat.gcd (m i) (m j)]) :
    ∃ k, ∀ i ∈ t, k ≡ a i [MOD m i] := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i t hi ih =>
      have hmt : ∀ j ∈ t, 0 < m j := fun j hj => hm j (Finset.mem_insert_of_mem hj)
      have hmi : 0 < m i := hm i (Finset.mem_insert_self i t)
      obtain ⟨k, hk⟩ := ih hmt (fun j hj l hl => h j (Finset.mem_insert_of_mem hj) l (Finset.mem_insert_of_mem hl))
      have hlc : 0 < t.lcm m := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun j hj => (hmt j hj).ne'))
      have hcom : a i ≡ k [MOD Nat.gcd (m i) (t.lcm m)] := by
        rw [gcd_finset_lcm t m hmt (m i) hmi]
        apply modEq_finset_lcm t (fun j => Nat.gcd (m i) (m j))
        intro j hj
        have h1 := h i (Finset.mem_insert_self i t) j (Finset.mem_insert_of_mem hj)
        have h2 := (hk j hj).symm.of_dvd (Nat.gcd_dvd_right (m i) (m j))
        exact h1.trans h2
      obtain ⟨K, hKi, hKk⟩ := Nat.chineseRemainder' hcom
      refine ⟨K, fun j hj => ?_⟩
      rw [Finset.mem_insert] at hj
      rcases hj with rfl | hj
      · exact hKi
      · exact (hKk.of_dvd (Finset.dvd_lcm hj)).trans (hk j hj)

lemma exists_crt_gt {ι : Type*} [DecidableEq ι] (t : Finset ι) (a m : ι → ℕ)
    (hm : ∀ i ∈ t, 0 < m i)
    (h : ∀ i ∈ t, ∀ j ∈ t, a i ≡ a j [MOD Nat.gcd (m i) (m j)]) (B : ℕ) :
    ∃ k, B < k ∧ ∀ i ∈ t, k ≡ a i [MOD m i] := by
  obtain ⟨k, hk⟩ := exists_crt t a m hm h
  let M := t.lcm m
  have hM : 0 < M := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun i hi => (hm i hi).ne'))
  refine ⟨k + M * (B + 1), ?_, fun i hi => ?_⟩
  · have hBle : B + 1 ≤ M * (B + 1) := Nat.le_mul_of_pos_left (B + 1) hM
    exact lt_of_lt_of_le (Nat.lt_succ_self B) (le_trans hBle (Nat.le_add_left _ k))
  · have hdiv : m i ∣ M * (B + 1) := dvd_trans (Finset.dvd_lcm hi) (dvd_mul_right M (B + 1))
    have hadd : k ≡ k + M * (B + 1) [MOD m i] :=
      (Nat.modEq_iff_dvd' (Nat.le_add_right k (M * (B + 1)))).2 (by simpa using hdiv)
    exact hadd.symm.trans (hk i hi)


section Strip

/-- Remove all prime power factors whose prime belongs to `P`. -/
def strip (P : Finset ℕ) (n : ℕ) : ℕ :=
  (n.factorization.filter (· ∉ P)).prod (· ^ ·)

lemma strip_filter_le (P : Finset ℕ) (n : ℕ) :
    n.factorization.filter (· ∉ P) ≤ n.factorization := by
  intro p
  simp only [Finsupp.filter_apply]
  split_ifs <;> simp

lemma strip_ne_zero (P : Finset ℕ) (n : ℕ) : strip P n ≠ 0 := by
  unfold strip
  apply Finsupp.prod_ne_zero_iff.mpr
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finsupp.support_mono (strip_filter_le P n) hp)).ne_zero

lemma strip_dvd (P : Finset ℕ) (n : ℕ) : strip P n ∣ n :=
  Nat.prod_pow_dvd_of_le_factorization (strip_filter_le P n)

lemma factorization_strip (P : Finset ℕ) (n : ℕ) :
    (strip P n).factorization = n.factorization.filter (· ∉ P) :=
  Nat.factorization_prod_pow_eq_self_of_le_factorization (strip_filter_le P n)

lemma not_dvd_strip (P : Finset ℕ) (n : ℕ) {p : ℕ} (hpP : p ∈ P) (hp : p.Prime) :
    ¬ p ∣ strip P n := by
  intro h
  have hpos := hp.factorization_pos_of_dvd (strip_ne_zero P n) h
  rw [factorization_strip, Finsupp.filter_apply] at hpos
  simp [hpP] at hpos

lemma dvd_strip (P : Finset ℕ) {n d : ℕ} (hn : n ≠ 0) (hd : d ≠ 0) (hdn : d ∣ n)
    (h : ∀ p ∈ P, p.Prime → ¬ p ∣ d) : d ∣ strip P n := by
  rw [← Nat.factorization_le_iff_dvd hd (strip_ne_zero P n), factorization_strip]
  intro p
  by_cases hpP : p ∈ P
  · by_cases hpp : p.Prime
    · have : d.factorization p = 0 := by
        by_contra hne
        exact h p hpP hpp (Nat.dvd_of_factorization_pos hne)
      simp [hpP, this]
    · -- p not prime: factorization d p = 0
      have : d.factorization p = 0 := Nat.factorization_eq_zero_of_not_prime d hpp
      simp [hpP, this]
  · simp [hpP, (Nat.factorization_le_iff_dvd hd hn).mpr hdn p]

lemma coprime_strip (P : Finset ℕ) (n m : ℕ)
    (h : ∀ p, p.Prime → p ∣ m → p ∈ P) : Nat.Coprime (strip P n) m := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hg
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  exact not_dvd_strip P n (h p hp (dvd_trans hpg (Nat.gcd_dvd_right _ _))) hp
    (dvd_trans hpg (Nat.gcd_dvd_left _ _))

end Strip

section Dist

lemma dist_eq_natAbs (a b : ℕ) : Nat.dist a b = Int.natAbs ((a : ℤ) - b) := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    have he : (a : ℤ) - b = -((b - a : ℕ) : ℤ) := by rw [Int.ofNat_sub h]; ring
    rw [he, Int.natAbs_neg, Int.natAbs_natCast]
  · rw [Nat.dist_eq_sub_of_le_right h, ← Int.ofNat_sub h, Int.natAbs_natCast]

lemma dist_ne_zero' {a b : ℕ} (h : a ≠ b) : Nat.dist a b ≠ 0 := by
  intro hd
  apply h
  rcases le_total a b with hab | hab
  · rw [Nat.dist_eq_sub_of_le hab] at hd
    exact le_antisymm hab (Nat.sub_eq_zero_iff_le.mp hd)
  · rw [Nat.dist_eq_sub_of_le_right hab] at hd
    exact le_antisymm (Nat.sub_eq_zero_iff_le.mp hd) hab

lemma dvd_dist_sub {d a b c : ℕ} (h1 : d ∣ Nat.dist a b) (h2 : d ∣ Nat.dist a c) :
    d ∣ Nat.dist b c := by
  rw [dist_eq_natAbs] at h1 h2 ⊢
  have h1' := Int.ofNat_dvd_left.mpr h1
  have h2' := Int.ofNat_dvd_left.mpr h2
  have hsub := Int.dvd_sub h1' h2'
  have heq : (a : ℤ) - b - ((a : ℤ) - c) = -((b : ℤ) - c) := by ring
  rw [heq] at hsub
  exact Int.ofNat_dvd_left.mp (Int.dvd_neg.mp hsub)

lemma dist_dvd_iff_modEq {d a b : ℕ} : d ∣ Nat.dist a b ↔ a ≡ b [MOD d] := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    exact (Nat.modEq_iff_dvd' h).symm
  · rw [Nat.dist_eq_sub_of_le_right h]
    exact (Nat.modEq_iff_dvd' h).symm.trans Nat.ModEq.comm

/-- Data for the recursive construction: a finite prescribed set `F`, a finite set `S`
of primes containing every prime divisor of every point of `F` and of every nonzero
difference of two points of `F`, and a prime `q` outside `S`. -/
structure Data where
  F : Finset ℕ+
  S : Finset ℕ
  q : ℕ
  hS : ∀ p ∈ S, p.Prime
  hq : q.Prime
  hqS : q ∉ S
  hFp : ∀ x ∈ F, ∀ p ∈ (x : ℕ).primeFactors, p ∈ S
  hdiff : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∀ p ∈ (Nat.dist (x : ℕ) y).primeFactors, p ∈ S

namespace Data

variable (D : Data)

/-- The finite set of primes excluded when taking the good part of a difference at `y`. -/
def P (y : ℕ) : Finset ℕ := D.S ∪ y.primeFactors

/-- The part of `|n-y|` all of whose prime factors lie outside `P y`. -/
def C (y n : ℕ) : ℕ := strip (D.P y) (Nat.dist n y)

/-- The `q`-adic valuation of `|n-y|`. -/
def r (y n : ℕ) : ℕ := (Nat.dist n y).factorization D.q

/-- The finitely supported function whose product is the `S`-part `B`. -/
noncomputable def Bfin (y n v : ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (D.S.filter (fun p => ¬ p ∣ v))
    (fun p => if p ∈ D.S.filter (fun p => ¬ p ∣ v) then D.r y n else 0)
    (by
      intro p hp
      by_cases hmem : p ∈ D.S.filter (fun p => ¬ p ∣ v)
      · exact hmem
      · simp [hmem] at hp)

/-- The product of `p^(r y n)` over primes `p∈S` not dividing `v`. -/
noncomputable def B (y n v : ℕ) : ℕ := (D.Bfin y n v).prod (· ^ ·)

/-- The modulus used in the congruence imposed at stage `n` from an earlier point `y`. -/
noncomputable def M (y n v : ℕ) : ℕ := D.C y n * D.B y n v

lemma Bfin_apply (y n v p : ℕ) :
    D.Bfin y n v p = if p ∈ D.S.filter (fun p => ¬ p ∣ v) then D.r y n else 0 := rfl

lemma support_Bfin_subset (y n v : ℕ) :
    (D.Bfin y n v).support ⊆ D.S.filter (fun p => ¬ p ∣ v) := by
  intro p hp
  by_cases hmem : p ∈ D.S.filter (fun p => ¬ p ∣ v)
  · exact hmem
  · simp [Bfin_apply, hmem] at hp

lemma B_ne_zero (y n v : ℕ) : D.B y n v ≠ 0 := by
  unfold B Bfin
  apply Finsupp.prod_ne_zero_iff.mpr
  intro p hp
  have hpS : p ∈ D.S := Finset.mem_filter.mp (support_Bfin_subset D y n v hp) |>.1
  exact pow_ne_zero _ (D.hS p hpS).ne_zero

lemma factorization_B (y n v : ℕ) :
    (D.B y n v).factorization = D.Bfin y n v := by
  unfold B Bfin
  apply Nat.prod_pow_factorization_eq_self
  intro p hp
  exact D.hS p (Finset.mem_filter.mp (support_Bfin_subset D y n v hp) |>.1)

lemma C_ne_zero (y n : ℕ) : D.C y n ≠ 0 := strip_ne_zero _ _

lemma M_ne_zero (y n v : ℕ) : D.M y n v ≠ 0 :=
  Nat.mul_ne_zero (D.C_ne_zero y n) (D.B_ne_zero y n v)

lemma strip_zero (P : Finset ℕ) : strip P 0 = 1 := by
  unfold strip
  rw [Nat.factorization_zero, Finsupp.filter_zero]
  exact Finsupp.prod_zero_index

lemma C_of_dist_zero {y n : ℕ} (h : Nat.dist n y = 0) : D.C y n = 1 := by
  unfold C
  rw [h, strip_zero]


lemma r_min_le {y z n : ℕ} (hyz : y ≠ z) :
    min (D.r y n) (D.r z n) ≤ D.r y z := by
  unfold r
  by_cases hny : Nat.dist n y = 0
  · have h0 : (Nat.dist n y).factorization D.q = 0 := by simp [hny]
    simp [h0]
  by_cases hnz : Nat.dist n z = 0
  · have h0 : (Nat.dist n z).factorization D.q = 0 := by simp [hnz]
    simp [h0]
  have hdist : Nat.dist z y ≠ 0 := dist_ne_zero' (fun h => hyz h.symm)
  have h1 : D.q ^ min ((Nat.dist n y).factorization D.q) ((Nat.dist n z).factorization D.q) ∣ Nat.dist n y :=
    (Nat.Prime.pow_dvd_iff_le_factorization D.hq hny).2 (min_le_left _ _)
  have h2 : D.q ^ min ((Nat.dist n y).factorization D.q) ((Nat.dist n z).factorization D.q) ∣ Nat.dist n z :=
    (Nat.Prime.pow_dvd_iff_le_factorization D.hq hnz).2 (min_le_right _ _)
  have hsub := dvd_dist_sub h1 h2
  rw [Nat.dist_comm y z] at hsub
  exact (Nat.Prime.pow_dvd_iff_le_factorization D.hq hdist).1 hsub

lemma B_gcd_dvd_B {y z n v w : ℕ} (hyz : y ≠ z) :
    Nat.gcd (D.B y n v) (D.B z n w) ∣ D.B y z v := by
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_left (D.B_ne_zero y n v)) (D.B_ne_zero y z v)]
  intro p
  rw [Nat.factorization_gcd (D.B_ne_zero y n v) (D.B_ne_zero z n w),
    D.factorization_B y n v, D.factorization_B z n w, D.factorization_B y z v]
  change min (D.Bfin y n v p) (D.Bfin z n w p) ≤ D.Bfin y z v p
  by_cases hpS : p ∈ D.S
  · by_cases hpv : p ∣ v
    · have h1 : p ∉ D.S.filter (fun p => ¬ p ∣ v) := by simp [Finset.mem_filter, hpS, hpv]
      simp [Bfin_apply, h1]
    · by_cases hpw : p ∣ w
      · have h2 : p ∉ D.S.filter (fun p => ¬ p ∣ w) := by simp [Finset.mem_filter, hpS, hpw]
        simp [Bfin_apply, h2]
      · have h1 : p ∈ D.S.filter (fun p => ¬ p ∣ v) := Finset.mem_filter.mpr ⟨hpS, hpv⟩
        have h2 : p ∈ D.S.filter (fun p => ¬ p ∣ w) := Finset.mem_filter.mpr ⟨hpS, hpw⟩
        simp only [Bfin_apply, if_pos h1, if_pos h2]
        exact D.r_min_le hyz
  · have h1 : p ∉ D.S.filter (fun p => ¬ p ∣ v) := fun h => hpS (Finset.mem_filter.mp h).1
    have h2 : p ∉ D.S.filter (fun p => ¬ p ∣ w) := fun h => hpS (Finset.mem_filter.mp h).1
    simp [Bfin_apply, h1, h2]


lemma C_gcd_dvd_C {y z n : ℕ} (hyz : y ≠ z) :
    Nat.gcd (D.C y n) (D.C z n) ∣ D.C y z := by
  by_cases hny : Nat.dist n y = 0
  · rw [D.C_of_dist_zero hny, Nat.gcd_one_left]
    exact one_dvd _
  by_cases hnz : Nat.dist n z = 0
  · rw [D.C_of_dist_zero hnz, Nat.gcd_one_right]
    exact one_dvd _
  have hdist : Nat.dist z y ≠ 0 := dist_ne_zero' (fun h => hyz h.symm)
  have hd : Nat.gcd (D.C y n) (D.C z n) ≠ 0 := Nat.gcd_ne_zero_left (D.C_ne_zero y n)
  have h1 : Nat.gcd (D.C y n) (D.C z n) ∣ Nat.dist n y :=
    dvd_trans (Nat.gcd_dvd_left _ _) (strip_dvd _ _)
  have h2 : Nat.gcd (D.C y n) (D.C z n) ∣ Nat.dist n z :=
    dvd_trans (Nat.gcd_dvd_right _ _) (strip_dvd _ _)
  have hsub := dvd_dist_sub h1 h2
  rw [Nat.dist_comm y z] at hsub
  apply dvd_strip (D.P y) hdist hd hsub
  intro p hpP hpp hpd
  exact not_dvd_strip (D.P y) _ hpP hpp (dvd_trans hpd (Nat.gcd_dvd_left _ _))


lemma factorization_C_apply_of_mem_S {y n p : ℕ} (hpS : p ∈ D.S) :
    (D.C y n).factorization p = 0 := by
  unfold C
  rw [factorization_strip, Finsupp.filter_apply]
  have hpP : p ∈ D.P y := Finset.mem_union_left _ hpS
  simp [hpP]

lemma factorization_B_apply_of_not_mem_S {y n v p : ℕ} (hpS : p ∉ D.S) :
    (D.B y n v).factorization p = 0 := by
  rw [D.factorization_B, Bfin_apply]
  have h : p ∉ D.S.filter (fun p => ¬ p ∣ v) := fun hh => hpS (Finset.mem_filter.mp hh).1
  simp [h]

lemma M_gcd_dvd_M {y z n v w : ℕ} (hyz : y ≠ z) :
    Nat.gcd (D.M y n v) (D.M z n w) ∣ D.M y z v := by
  have hM1 := D.M_ne_zero y n v
  have hM2 := D.M_ne_zero z n w
  have hMt := D.M_ne_zero y z v
  have hC1 := D.C_ne_zero y n
  have hB1 := D.B_ne_zero y n v
  have hC2 := D.C_ne_zero z n
  have hB2 := D.B_ne_zero z n w
  have hCt := D.C_ne_zero y z
  have hBt := D.B_ne_zero y z v
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_left hM1) hMt]
  intro p
  by_cases hpp : p.Prime
  · have hfM1 : (D.M y n v).factorization = (D.C y n).factorization + (D.B y n v).factorization := by
      unfold M; exact Nat.factorization_mul hC1 hB1
    have hfM2 : (D.M z n w).factorization = (D.C z n).factorization + (D.B z n w).factorization := by
      unfold M; exact Nat.factorization_mul hC2 hB2
    have hfMt : (D.M y z v).factorization = (D.C y z).factorization + (D.B y z v).factorization := by
      unfold M; exact Nat.factorization_mul hCt hBt
    have hCgcd := D.C_gcd_dvd_C (n := n) hyz
    have hBgcd := D.B_gcd_dvd_B (y := y) (z := z) (n := n) (v := v) (w := w) hyz
    have hCle := (Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_left hC1) hCt).mpr hCgcd p
    have hBle := (Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_left hB1) hBt).mpr hBgcd p
    rw [Nat.factorization_gcd hC1 hC2] at hCle
    rw [Nat.factorization_gcd hB1 hB2] at hBle
    have hCle' : min ((D.C y n).factorization p) ((D.C z n).factorization p) ≤ (D.C y z).factorization p := hCle
    have hBle' : min ((D.B y n v).factorization p) ((D.B z n w).factorization p) ≤ (D.B y z v).factorization p := hBle
    rw [Nat.factorization_gcd hM1 hM2, hfM1, hfM2, hfMt]
    change min (((D.C y n).factorization + (D.B y n v).factorization) p) (((D.C z n).factorization + (D.B z n w).factorization) p) ≤ ((D.C y z).factorization + (D.B y z v).factorization) p
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply]
    by_cases hpS : p ∈ D.S
    · have hc1 : (D.C y n).factorization p = 0 := D.factorization_C_apply_of_mem_S hpS
      have hc2 : (D.C z n).factorization p = 0 := D.factorization_C_apply_of_mem_S hpS
      rw [hc1, hc2, zero_add, zero_add]
      exact le_trans hBle' (Nat.le_add_left _ _)
    · have hb1 : (D.B y n v).factorization p = 0 := D.factorization_B_apply_of_not_mem_S hpS
      have hb2 : (D.B z n w).factorization p = 0 := D.factorization_B_apply_of_not_mem_S hpS
      rw [hb1, hb2, add_zero, add_zero]
      exact le_trans hCle' (Nat.le_add_right _ _)
  · have ht0 : (D.M y z v).factorization p = 0 := Nat.factorization_eq_zero_of_not_prime _ hpp
    rw [ht0]
    have hg0 : (Nat.gcd (D.M y n v) (D.M z n w)).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_prime _ hpp
    exact le_of_eq hg0



/-- The product of the primes in `S`. -/
def Sprod : ℕ := ∏ p ∈ D.S, p

/-- The part of the value requirement coming from prime divisors of `n` outside `S`. -/
def Aout (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (· ∉ D.S), p

/-- The value requirement at stage `n`. -/
def A (n : ℕ) : ℕ :=
  if D.q ∣ n then D.Sprod * ∏ p ∈ n.primeFactors, p else D.Aout n

lemma mem_of_prime_dvd_prod_primes {s : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hs : ∀ a ∈ s, a.Prime) (h : p ∣ ∏ a ∈ s, a) : p ∈ s := by
  obtain ⟨a, has, hpa⟩ := (hp.prime.dvd_finsetProd_iff _).1 h
  have hpa' := (Nat.prime_dvd_prime_iff_eq hp (hs a has)).1 hpa
  rwa [hpa']

lemma dvd_of_dvd_dist_left {d n y : ℕ} (hdn : d ∣ n) (hd : d ∣ Nat.dist n y) : d ∣ y := by
  have h := dvd_dist_sub hd (by rwa [Nat.dist_zero_right] : d ∣ Nat.dist n 0)
  rwa [Nat.dist_zero_right] at h

lemma q_not_dvd_dist_of_q_dvd_n {y n : ℕ} (hqn : D.q ∣ n) (hqy : ¬ D.q ∣ y) :
    ¬ D.q ∣ Nat.dist n y := by
  intro hd
  have hmod := dist_dvd_iff_modEq.mp hd
  have hn0 : n ≡ 0 [MOD D.q] := Nat.modEq_zero_iff_dvd.mpr hqn
  exact hqy (Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans hn0))

lemma r_eq_zero_of_q_not_dvd_dist {y n : ℕ} (h : ¬ D.q ∣ Nat.dist n y) : D.r y n = 0 :=
  Nat.factorization_eq_zero_of_not_dvd h

lemma B_eq_one_of_forall_dvd {y n v : ℕ} (h : ∀ p ∈ D.S, p ∣ v) : D.B y n v = 1 := by
  have hf : D.S.filter (fun p => ¬ p ∣ v) = ∅ :=
    Finset.filter_eq_empty_iff.mpr (fun p hp => not_not.mpr (h p hp))
  unfold B Bfin
  rw [Finsupp.prod_onFinset _ _ _ _ (fun p _ => pow_zero p), hf]
  exact Finset.prod_empty

lemma B_eq_one_of_r_zero {y n v : ℕ} (hr : D.r y n = 0) : D.B y n v = 1 := by
  unfold B Bfin
  rw [Finsupp.prod_onFinset _ _ _ _ (fun p _ => pow_zero p)]
  apply Finset.prod_eq_one
  intro p hp
  change p ^ D.Bfin y n v p = 1
  rw [Bfin_apply, if_pos hp, hr, pow_zero]

lemma B_eq_one_of_q_dvd_n {y n v : ℕ} (hqn : D.q ∣ n) (hqv : D.q ∣ y → D.Sprod ∣ v) :
    D.B y n v = 1 := by
  by_cases hqy : D.q ∣ y
  · apply B_eq_one_of_forall_dvd
    intro p hpS
    exact dvd_trans (Finset.dvd_prod_of_mem _ hpS) (hqv hqy)
  · exact B_eq_one_of_r_zero D (r_eq_zero_of_q_not_dvd_dist D (D.q_not_dvd_dist_of_q_dvd_n hqn hqy))


lemma mem_S_of_prime_dvd_B {y n v p : ℕ} (hp : p.Prime) (h : p ∣ D.B y n v) : p ∈ D.S := by
  unfold B Bfin at h
  rw [Finsupp.prod_onFinset _ _ _ _ (fun p _ => pow_zero p)] at h
  obtain ⟨a, has, hpa⟩ := (hp.prime.dvd_finsetProd_iff _).1 h
  have hpa' : p ∣ a := hp.dvd_of_dvd_pow hpa
  have haS : a ∈ D.S := (Finset.mem_filter.mp has).1
  have heq := (Nat.prime_dvd_prime_iff_eq hp (D.hS a haS)).1 hpa'
  rwa [heq]

lemma coprime_A_M {y n v : ℕ} (hy : y ≠ 0) (hqv : D.q ∣ y → D.Sprod ∣ v) :
    Nat.Coprime (D.A n) (D.M y n v) := by
  apply Nat.coprime_of_dvd
  intro p hpp hpA hpM
  unfold M at hpM
  have hpCB : p ∣ D.C y n ∨ p ∣ D.B y n v := hpp.dvd_mul.mp hpM
  have hnotC : ∀ (hpP : p ∈ D.P y), ¬ p ∣ D.C y n := fun hpP => not_dvd_strip (D.P y) _ hpP hpp
  by_cases hqn : D.q ∣ n
  · have hB : D.B y n v = 1 := D.B_eq_one_of_q_dvd_n hqn hqv
    have hpC : p ∣ D.C y n := by
      rcases hpCB with h | h
      · exact h
      · rw [hB] at h
        exact absurd h hpp.not_dvd_one
    unfold A at hpA
    rw [if_pos hqn] at hpA
    rcases hpp.dvd_mul.mp hpA with hpS | hprad
    · have hpSm : p ∈ D.S := mem_of_prime_dvd_prod_primes hpp (fun a ha => D.hS a ha) hpS
      exact hnotC (Finset.mem_union_left _ hpSm) hpC
    · have hpn : p ∈ n.primeFactors :=
        mem_of_prime_dvd_prod_primes hpp (fun a ha => Nat.prime_of_mem_primeFactors ha) hprad
      have hpndvd : p ∣ n := Nat.dvd_of_mem_primeFactors hpn
      have hdp : p ∣ Nat.dist n y := dvd_trans hpC (strip_dvd _ _)
      have hpy : p ∣ y := dvd_of_dvd_dist_left hpndvd hdp
      have hpPf : p ∈ y.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpy, hy⟩
      exact hnotC (Finset.mem_union_right _ hpPf) hpC
  · unfold A at hpA
    rw [if_neg hqn] at hpA
    unfold Aout at hpA
    have hpn : p ∈ n.primeFactors.filter (· ∉ D.S) :=
      mem_of_prime_dvd_prod_primes hpp (fun a ha => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp ha).1) hpA
    have hpn' := Finset.mem_filter.mp hpn
    have hpndvd : p ∣ n := Nat.dvd_of_mem_primeFactors hpn'.1
    rcases hpCB with hpC | hpB
    · have hdp : p ∣ Nat.dist n y := dvd_trans hpC (strip_dvd _ _)
      have hpy : p ∣ y := dvd_of_dvd_dist_left hpndvd hdp
      have hpPf : p ∈ y.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpy, hy⟩
      exact hnotC (Finset.mem_union_right _ hpPf) hpC
    · exact hpn'.2 (D.mem_S_of_prime_dvd_B hpp hpB)


lemma strip_eq_one_of_primeFactors_subset {P : Finset ℕ} {n : ℕ}
    (h : ∀ p ∈ n.primeFactors, p ∈ P) : strip P n = 1 := by
  by_cases hn : n = 0
  · subst hn
    exact strip_zero P
  unfold strip
  have hf : n.factorization.filter (· ∉ P) = 0 := by
    ext p
    simp only [Finsupp.filter_apply, Finsupp.zero_apply]
    by_cases hp : p.Prime
    · by_cases hpd : p ∣ n
      · have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hn⟩
        simp [h p hmem]
      · simp [Nat.factorization_eq_zero_of_not_dvd hpd]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [hf]
  exact Finsupp.prod_zero_index

lemma M_eq_one_of_F {x y : ℕ+} (hx : x ∈ D.F) (hy : y ∈ D.F) (hne : x ≠ y) (v : ℕ) :
    D.M x y v = 1 := by
  have hxy : (x : ℕ) ≠ y := fun h => hne (PNat.eq h)
  have hdist : Nat.dist (y : ℕ) x ≠ 0 := dist_ne_zero' (fun h => hxy h.symm)
  have hP : D.P x = D.S := by
    unfold P
    apply Finset.union_eq_left.mpr
    intro p hp
    exact D.hFp x hx p hp
  have hC : D.C x y = 1 := by
    unfold C
    rw [hP]
    apply strip_eq_one_of_primeFactors_subset
    intro p hp
    exact D.hdiff x hx y hy hne p (by simpa [Nat.dist_comm] using hp)
  have hqd : ¬ D.q ∣ Nat.dist (y : ℕ) x := by
    intro hd
    have hmem : D.q ∈ (Nat.dist (y : ℕ) x).primeFactors := Nat.mem_primeFactors.mpr ⟨D.hq, hd, hdist⟩
    have : D.q ∈ D.S := D.hdiff x hx y hy hne D.q (by simpa [Nat.dist_comm] using hmem)
    exact D.hqS this
  have hB : D.B x y v = 1 := D.B_eq_one_of_r_zero (r_eq_zero_of_q_not_dvd_dist D hqd)
  unfold M
  rw [hC, hB, mul_one]

end Data

lemma exists_crt_gt_dvd {ι : Type*} [DecidableEq ι] (t : Finset ι) (a m : ι → ℕ)
    (hm : ∀ i ∈ t, 0 < m i)
    (h : ∀ i ∈ t, ∀ j ∈ t, a i ≡ a j [MOD Nat.gcd (m i) (m j)]) (B A : ℕ)
    (hApos : 0 < A) (hA : ∀ i ∈ t, Nat.Coprime A (m i)) :
    ∃ k, B < k ∧ A ∣ k ∧ ∀ i ∈ t, k ≡ a i [MOD m i] := by
  classical
  let t' : Finset (Option ι) := insert none (t.image some)
  let a' : Option ι → ℕ := fun i => match i with | none => 0 | some i => a i
  let m' : Option ι → ℕ := fun i => match i with | none => A | some i => m i
  have hm' : ∀ i ∈ t', 0 < m' i := by
    intro i hi
    simp only [t', Finset.mem_insert, Finset.mem_image] at hi
    rcases hi with rfl | ⟨j, hj, rfl⟩
    · exact hApos
    · exact hm j hj
  have hcompat : ∀ i ∈ t', ∀ j ∈ t', a' i ≡ a' j [MOD Nat.gcd (m' i) (m' j)] := by
    intro i hi j hj
    simp only [t', Finset.mem_insert, Finset.mem_image] at hi hj
    rcases hi with rfl | ⟨i, hi, rfl⟩ <;> rcases hj with rfl | ⟨j, hj, rfl⟩
    · dsimp [a', m']
      exact Nat.ModEq.refl 0
    · have hg : Nat.gcd A (m j) = 1 := hA j hj
      dsimp [a', m']
      rw [hg]
      exact Nat.modEq_one
    · have hg : Nat.gcd (m i) A = 1 := by rw [Nat.gcd_comm]; exact hA i hi
      dsimp [a', m']
      rw [hg]
      exact Nat.modEq_one
    · exact h i hi j hj
  obtain ⟨k, hkB, hk⟩ := exists_crt_gt t' a' m' hm' hcompat B
  refine ⟨k, hkB, ?_, fun i hi => ?_⟩
  · have hi : none ∈ t' := Finset.mem_insert_self _ _
    have hcon := hk none hi
    dsimp [a', m'] at hcon
    exact Nat.modEq_zero_iff_dvd.mp hcon
  · apply hk (some i)
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi, rfl⟩)

lemma exists_data (F : Finset ℕ+) :
    ∃ D : Data, D.F = F := by
  classical
  let S : Finset ℕ :=
    (F.biUnion fun x => (x : ℕ).primeFactors) ∪
      ((F.product F).biUnion fun xy =>
        if xy.1 = xy.2 then ∅ else (Nat.dist (xy.1 : ℕ) (xy.2 : ℕ)).primeFactors)
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, Finset.mem_union, Finset.mem_biUnion] at hp
    rcases hp with ⟨x, hx, hpx⟩ | ⟨xy, hxy, hpx⟩
    · exact Nat.prime_of_mem_primeFactors hpx
    · by_cases hne : xy.1 = xy.2
      · rw [if_pos hne] at hpx
        simp at hpx
      · rw [if_neg hne] at hpx
        exact Nat.prime_of_mem_primeFactors hpx
  obtain ⟨q, hqge, hqp⟩ := Nat.exists_infinite_primes (S.sum id + 1)
  have hqS : q ∉ S := by
    intro hq
    have hle := Finset.single_le_sum (f := id) (fun i _ => Nat.zero_le i) hq
    exact not_le_of_gt (Nat.lt_succ_self _) (le_trans hqge hle)
  let D : Data := {
    F := F
    S := S
    q := q
    hS := hS
    hq := hqp
    hqS := hqS
    hFp := by
      intro x hx p hp
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, hx, hp⟩)
    hdiff := by
      intro x hx y hy hne p hp
      apply Finset.mem_union_right _
      apply Finset.mem_biUnion.mpr
      refine ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩
      simpa [hne] using hp }
  exact ⟨D, rfl⟩

/-- The invariant maintained by the finite prefixes of the construction. -/
structure PrefixProp (D : Data) (h : {x : ℕ+ // x ∈ D.F} → ℕ+) (n : ℕ) (f : ℕ → ℕ) : Prop where
  agree : ∀ x : ℕ+, ∀ hx : x ∈ D.F, (x : ℕ) < n → f x = h ⟨x, hx⟩
  value : ∀ y < n, ∀ hy : 0 < y, (⟨y, hy⟩ : ℕ+) ∉ D.F → D.A y ∣ f y
  cong : ∀ y < n, ∀ z < n, y < z → ∀ hy : 0 < y, (⟨y, hy⟩ : ℕ+) ∉ D.F →
    ∀ hz : 0 < z, (⟨z, hz⟩ : ℕ+) ∉ D.F → f z ≡ f y [MOD D.M y z (f y)]
  fcong : ∀ y < n, ∀ hy : 0 < y, (⟨y, hy⟩ : ℕ+) ∉ D.F →
    ∀ x : ℕ+, ∀ hx : x ∈ D.F, f y ≡ h ⟨x, hx⟩ [MOD D.M x y (h ⟨x, hx⟩)]
  growth : ∀ y < n, ∀ z < n, y < z → 0 < y → ∀ hz : 0 < z, (⟨z, hz⟩ : ℕ+) ∉ D.F → f y < f z
  pos : ∀ y < n, 0 < y → 0 < f y

/-- The earlier positive non-prescribed points used as constraint sources at stage `n`. -/
noncomputable def prevSet (D : Data) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun y => ∃ hy : 0 < y, (⟨y, hy⟩ : ℕ+) ∉ D.F)

/-- Constraint indices at stage `n`: earlier non-prescribed points and prescribed points. -/
def ConstrIdx (D : Data) (n : ℕ) := {y : ℕ // y ∈ prevSet D n} ⊕ {x : ℕ+ // x ∈ D.F}

instance (D : Data) (n : ℕ) : DecidableEq (ConstrIdx D n) := by
  unfold ConstrIdx
  infer_instance

/-- The finite set of constraint indices at stage `n`. -/
noncomputable def constrFinset (D : Data) (n : ℕ) : Finset (ConstrIdx D n) :=
  (prevSet D n).attach.map ⟨Sum.inl, fun a b h => Sum.inl.inj h⟩ ∪
    D.F.attach.map ⟨Sum.inr, fun a b h => Sum.inr.inj h⟩

/-- The modulus of a constraint at stage `n`. -/
noncomputable def cMod (D : Data) (h : {x : ℕ+ // x ∈ D.F} → ℕ+) (n : ℕ) (f : ℕ → ℕ)
    (i : ConstrIdx D n) : ℕ :=
  Sum.elim (fun y => D.M y.1 n (f y.1)) (fun x => D.M x.1 n (h x)) i

/-- The residue of a constraint at stage `n`. -/
noncomputable def cRes (D : Data) (h : {x : ℕ+ // x ∈ D.F} → ℕ+) (n : ℕ) (f : ℕ → ℕ)
    (i : ConstrIdx D n) : ℕ :=
  Sum.elim (fun y => f y.1) (fun x => h x) i

lemma mem_constrFinset_inl {D : Data} {n : ℕ} {y : {y : ℕ // y ∈ prevSet D n}} :
    Sum.inl y ∈ constrFinset D n := by
  apply Finset.mem_union_left
  exact Finset.mem_map.mpr ⟨y, Finset.mem_attach _ _, rfl⟩

lemma mem_constrFinset_inr {D : Data} {n : ℕ} {x : {x : ℕ+ // x ∈ D.F}} :
    Sum.inr x ∈ constrFinset D n := by
  apply Finset.mem_union_right
  exact Finset.mem_map.mpr ⟨x, Finset.mem_attach _ _, rfl⟩

lemma mem_constrFinset_cases {D : Data} {n : ℕ} {i : ConstrIdx D n}
    (hi : i ∈ constrFinset D n) :
    (∃ y : {y : ℕ // y ∈ prevSet D n}, i = Sum.inl y) ∨
      ∃ x : {x : ℕ+ // x ∈ D.F}, i = Sum.inr x := by
  simp only [constrFinset, Finset.mem_union, Finset.mem_map] at hi
  rcases hi with ⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩
  · exact Or.inl ⟨y, rfl⟩
  · exact Or.inr ⟨x, rfl⟩

lemma cMod_pos (D : Data) (h : {x : ℕ+ // x ∈ D.F} → ℕ+) (n : ℕ) (f : ℕ → ℕ)
    (i : ConstrIdx D n) (hi : i ∈ constrFinset D n) : 0 < cMod D h n f i := by
  unfold cMod
  cases i with
  | inl y => exact Nat.pos_of_ne_zero (D.M_ne_zero y.1 n (f y.1))
  | inr x => exact Nat.pos_of_ne_zero (D.M_ne_zero x.1 n (h x))

lemma mem_prevSet {D : Data} {n y : ℕ} :
    y ∈ prevSet D n ↔ y < n ∧ ∃ hy : 0 < y, (⟨y, hy⟩ : ℕ+) ∉ D.F := by
  classical
  simp [prevSet]

lemma cRes_compat (D : Data) (h : {x : ℕ+ // x ∈ D.F} → ℕ+) (n : ℕ) (f : ℕ → ℕ)
    (hf : PrefixProp D h n f) :
    ∀ i ∈ constrFinset D n, ∀ j ∈ constrFinset D n,
      cRes D h n f i ≡ cRes D h n f j [MOD Nat.gcd (cMod D h n f i) (cMod D h n f j)] := by
  intro i hi j hj
  rcases mem_constrFinset_cases hi with ⟨y, rfl⟩ | ⟨x, rfl⟩
  · rcases mem_constrFinset_cases hj with ⟨z, rfl⟩ | ⟨w, rfl⟩
    · have hy := mem_prevSet.mp y.2
      have hz := mem_prevSet.mp z.2
      obtain ⟨hyn, hy0, hyF⟩ := hy
      obtain ⟨hzn, hz0, hzF⟩ := hz
      by_cases hyz : y.1 = z.1
      · have hyz' : y = z := Subtype.ext hyz
        subst hyz'
        exact Nat.ModEq.refl _
      · change f y.1 ≡ f z.1 [MOD Nat.gcd (D.M y.1 n (f y.1)) (D.M z.1 n (f z.1))]
        rcases lt_trichotomy y.1 z.1 with hlt | heq | hgt
        · have hM := D.M_gcd_dvd_M (y := y.1) (z := z.1) (n := n) (v := f y.1) (w := f z.1) hyz
          have hc := hf.cong y.1 hyn z.1 hzn hlt hy0 hyF hz0 hzF
          exact hc.symm.of_dvd hM
        · exact absurd heq hyz
        · have hM := D.M_gcd_dvd_M (y := z.1) (z := y.1) (n := n) (v := f z.1) (w := f y.1) (ne_of_lt hgt)
          have hc := hf.cong z.1 hzn y.1 hyn hgt hz0 hzF hy0 hyF
          rw [Nat.gcd_comm]
          exact hc.of_dvd hM
    · have hy := mem_prevSet.mp y.2
      obtain ⟨hyn, hy0, hyF⟩ := hy
      have hyw : (w.1 : ℕ) ≠ y.1 := by
        intro he
        apply hyF
        have heq : (⟨y.1, hy0⟩ : ℕ+) = w.1 := PNat.eq he.symm
        rw [heq]
        exact w.2
      have hM := D.M_gcd_dvd_M (y := (w.1 : ℕ)) (z := y.1) (n := n) (v := (h w : ℕ)) (w := f y.1) hyw
      have hc := hf.fcong y.1 hyn hy0 hyF w.1 w.2
      change f y.1 ≡ (h w : ℕ) [MOD Nat.gcd (D.M y.1 n (f y.1)) (D.M w.1 n (h w))]
      rw [Nat.gcd_comm]
      exact hc.of_dvd hM
  · rcases mem_constrFinset_cases hj with ⟨z, rfl⟩ | ⟨w, rfl⟩
    · have hz := mem_prevSet.mp z.2
      obtain ⟨hzn, hz0, hzF⟩ := hz
      have hxz : (x.1 : ℕ) ≠ z.1 := by
        intro he
        apply hzF
        have heq : (⟨z.1, hz0⟩ : ℕ+) = x.1 := PNat.eq he.symm
        rw [heq]
        exact x.2
      have hM := D.M_gcd_dvd_M (y := (x.1 : ℕ)) (z := z.1) (n := n) (v := (h x : ℕ)) (w := f z.1) hxz
      have hc := hf.fcong z.1 hzn hz0 hzF x.1 x.2
      change (h x : ℕ) ≡ f z.1 [MOD Nat.gcd (D.M x.1 n (h x)) (D.M z.1 n (f z.1))]
      exact hc.symm.of_dvd hM
    · by_cases hxw : x = w
      · subst hxw
        exact Nat.ModEq.refl _
      · have hxy : (x.1 : ℕ) ≠ (w.1 : ℕ) := fun he => hxw (Subtype.ext (PNat.eq he))
        have hM := D.M_gcd_dvd_M (y := (x.1 : ℕ)) (z := (w.1 : ℕ)) (n := n) (v := (h x : ℕ)) (w := (h w : ℕ)) hxy
        have hone := D.M_eq_one_of_F x.2 w.2 (fun he => hxw (Subtype.ext he)) (h x : ℕ)
        rw [hone] at hM
        have hgcd := Nat.dvd_one.mp hM
        change (h x : ℕ) ≡ (h w : ℕ) [MOD Nat.gcd (D.M x.1 n (h x)) (D.M w.1 n (h w))]
        rw [hgcd]
        exact Nat.modEq_one

lemma A_pos (D : Data) (n : ℕ) : 0 < D.A n := by
  unfold Data.A
  by_cases hqn : D.q ∣ n
  · rw [if_pos hqn]
    apply Nat.mul_pos
    · apply Finset.prod_pos
      intro p hp
      exact (D.hS p hp).pos
    · apply Finset.prod_pos
      intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).pos
  · rw [if_neg hqn]
    unfold Data.Aout
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma coprime_A_cMod (D : Data) (h : {x : ℕ+ // x ∈ D.F} → ℕ+) (n : ℕ) (f : ℕ → ℕ)
    (hf : PrefixProp D h n f) (i : ConstrIdx D n) (hi : i ∈ constrFinset D n) :
    Nat.Coprime (D.A n) (cMod D h n f i) := by
  unfold cMod
  cases i with
  | inl y =>
      have hy := mem_prevSet.mp y.2
      obtain ⟨hyn, hy0, hyF⟩ := hy
      apply D.coprime_A_M (y := y.1) (n := n) (v := f y.1) (Nat.ne_of_gt hy0)
      intro hqy
      have hv := hf.value y.1 hyn hy0 hyF
      have hAy : D.A y.1 = D.Sprod * ∏ p ∈ y.1.primeFactors, p := by
        unfold Data.A
        rw [if_pos hqy]
      exact dvd_trans (dvd_mul_right _ _) (hAy ▸ hv)
  | inr x =>
      have hx0 : (x.1 : ℕ) ≠ 0 := (PNat.pos x.1).ne'
      apply D.coprime_A_M (y := (x.1 : ℕ)) (n := n) (v := (h x : ℕ)) hx0
      intro hqy
      exfalso
      have hmem : D.q ∈ (x.1 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨D.hq, hqy, hx0⟩
      exact D.hqS (D.hFp x.1 x.2 D.q hmem)

lemma exists_next (D : Data) (h : {x : ℕ+ // x ∈ D.F} → ℕ+) (n : ℕ) (f : ℕ → ℕ)
    (hf : PrefixProp D h n f) :
    ∃ k, 0 < k ∧ D.A n ∣ k ∧
      (∀ y < n, ∀ hy : 0 < y, (⟨y, hy⟩ : ℕ+) ∉ D.F → k ≡ f y [MOD D.M y n (f y)]) ∧
      (∀ x : ℕ+, ∀ hx : x ∈ D.F, k ≡ (h ⟨x, hx⟩ : ℕ) [MOD D.M x n (h ⟨x, hx⟩)]) ∧
      (∀ y < n, f y < k) := by
  classical
  let B := (Finset.range n).sup f
  obtain ⟨k, hkB, hAdiv, hk⟩ :=
    exists_crt_gt_dvd (constrFinset D n) (cRes D h n f) (cMod D h n f)
      (cMod_pos D h n f) (cRes_compat D h n f hf) B (D.A n) (A_pos D n)
      (coprime_A_cMod D h n f hf)
  refine ⟨k, lt_of_le_of_lt (Nat.zero_le B) hkB, hAdiv, ?_, ?_, ?_⟩
  · intro y hyn hy0 hyF
    have hymem : y ∈ prevSet D n := mem_prevSet.mpr ⟨hyn, hy0, hyF⟩
    let Y : ConstrIdx D n := Sum.inl ⟨y, hymem⟩
    have hcon := hk Y (mem_constrFinset_inl (y := ⟨y, hymem⟩))
    simpa [Y, cRes, cMod] using hcon
  · intro x hx
    let X : ConstrIdx D n := Sum.inr ⟨x, hx⟩
    have hcon := hk X (mem_constrFinset_inr (x := ⟨x, hx⟩))
    simpa [X, cRes, cMod] using hcon
  · intro y hyn
    have hymem : y ∈ Finset.range n := Finset.mem_range.mpr hyn
    have hle := Finset.le_sup (f := f) hymem
    exact lt_of_le_of_lt hle hkB

lemma prefix_step (D : Data) (h : {x : ℕ+ // x ∈ D.F} → ℕ+) (n : ℕ) (f : ℕ → ℕ)
    (hf : PrefixProp D h n f) :
    ∃ g, PrefixProp D h (n + 1) g ∧ ∀ k < n, g k = f k := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨f, ?_, fun k hk => rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx hx1
      exact absurd hx1 (not_lt_of_ge (Nat.succ_le_iff.mpr (PNat.pos x)))
    · intro y hy hy0 hyF
      exact absurd (Nat.lt_one_iff.mp hy) (Nat.pos_iff_ne_zero.mp hy0)
    · intro y hy z hz hyz hy0 hyF hz0 hzF
      exact absurd (Nat.lt_one_iff.mp hy) (Nat.pos_iff_ne_zero.mp hy0)
    · intro y hy hy0 hyF x hx
      exact absurd (Nat.lt_one_iff.mp hy) (Nat.pos_iff_ne_zero.mp hy0)
    · intro y hy z hz hyz hy0 hz0 hzF
      exact absurd (Nat.lt_one_iff.mp hy) (Nat.pos_iff_ne_zero.mp hy0)
    · intro y hy hy0
      exact absurd (Nat.lt_one_iff.mp hy) (Nat.pos_iff_ne_zero.mp hy0)
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    by_cases hF : (⟨n, hn⟩ : ℕ+) ∈ D.F
    · refine ⟨Function.update f n (h ⟨⟨n, hn⟩, hF⟩), ?_, fun k hk => Function.update_of_ne (ne_of_lt hk) _ _⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx hxn1
        by_cases hxn : (x : ℕ) < n
        · rw [Function.update_of_ne (ne_of_lt hxn)]
          exact hf.agree x hx hxn
        · have hxeq : (x : ℕ) = n := Nat.le_antisymm (Nat.le_of_lt_succ hxn1) (Nat.le_of_not_lt hxn)
          have hxN : x = ⟨n, hn⟩ := PNat.eq hxeq
          subst hxN
          dsimp
          rw [Function.update_self]
      · intro y hyn1 hy0 hyF
        have hyle : y ≤ n := Nat.le_of_lt_succ hyn1
        by_cases hyn : y < n
        · rw [Function.update_of_ne (ne_of_lt hyn)]
          exact hf.value y hyn hy0 hyF
        · have hyeq : y = n := Nat.le_antisymm hyle (Nat.le_of_not_lt hyn)
          subst y
          exact absurd hF hyF
      · intro y hy z hz hyz hy0 hyF hz0 hzF
        have hzle : z ≤ n := Nat.le_of_lt_succ hz
        by_cases hzn : z < n
        · have hyn : y < n := lt_trans hyz hzn
          rw [Function.update_of_ne (ne_of_lt hzn), Function.update_of_ne (ne_of_lt hyn)]
          exact hf.cong y hyn z hzn hyz hy0 hyF hz0 hzF
        · have hzeq : z = n := Nat.le_antisymm hzle (Nat.le_of_not_lt hzn)
          subst z
          exact absurd hF hzF
      · intro y hyn1 hy0 hyF x hx
        have hyle : y ≤ n := Nat.le_of_lt_succ hyn1
        by_cases hyn : y < n
        · rw [Function.update_of_ne (ne_of_lt hyn)]
          exact hf.fcong y hyn hy0 hyF x hx
        · have hyeq : y = n := Nat.le_antisymm hyle (Nat.le_of_not_lt hyn)
          subst y
          exact absurd hF hyF
      · intro y hy z hz hyz hy0 hz0 hzF
        have hzle : z ≤ n := Nat.le_of_lt_succ hz
        by_cases hzn : z < n
        · have hyn : y < n := lt_trans hyz hzn
          rw [Function.update_of_ne (ne_of_lt hzn), Function.update_of_ne (ne_of_lt hyn)]
          exact hf.growth y hyn z hzn hyz hy0 hz0 hzF
        · have hzeq : z = n := Nat.le_antisymm hzle (Nat.le_of_not_lt hzn)
          subst z
          exact absurd hF hzF
      · intro y hyn1 hy0
        by_cases hyn : y < n
        · rw [Function.update_of_ne (ne_of_lt hyn)]
          exact hf.pos y hyn hy0
        · have hyeq : y = n := Nat.le_antisymm (Nat.le_of_lt_succ hyn1) (Nat.le_of_not_lt hyn)
          subst y
          rw [Function.update_self]
          exact PNat.pos (h ⟨⟨n, hn⟩, hF⟩)
    · obtain ⟨k, hkpos, hAdiv, hkcong, hkFcong, hkgrowth⟩ := exists_next D h n f hf
      refine ⟨Function.update f n k, ?_, fun k0 hk0 => Function.update_of_ne (ne_of_lt hk0) _ _⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx hxn1
        by_cases hxn : (x : ℕ) < n
        · rw [Function.update_of_ne (ne_of_lt hxn)]
          exact hf.agree x hx hxn
        · have hxeq : (x : ℕ) = n := Nat.le_antisymm (Nat.le_of_lt_succ hxn1) (Nat.le_of_not_lt hxn)
          have hxN : x = ⟨n, hn⟩ := PNat.eq hxeq
          apply absurd _ hF
          rwa [← hxN]
      · intro y hyn1 hy0 hyF
        have hyle : y ≤ n := Nat.le_of_lt_succ hyn1
        by_cases hyn : y < n
        · rw [Function.update_of_ne (ne_of_lt hyn)]
          exact hf.value y hyn hy0 hyF
        · have hyeq : y = n := Nat.le_antisymm hyle (Nat.le_of_not_lt hyn)
          subst y
          rw [Function.update_self]
          exact hAdiv
      · intro y hy z hz hyz hy0 hyF hz0 hzF
        have hzle : z ≤ n := Nat.le_of_lt_succ hz
        by_cases hzn : z < n
        · have hyn : y < n := lt_trans hyz hzn
          rw [Function.update_of_ne (ne_of_lt hzn), Function.update_of_ne (ne_of_lt hyn)]
          exact hf.cong y hyn z hzn hyz hy0 hyF hz0 hzF
        · have hzeq : z = n := Nat.le_antisymm hzle (Nat.le_of_not_lt hzn)
          subst z
          have hyn : y < n := hyz
          rw [Function.update_self, Function.update_of_ne (ne_of_lt hyn)]
          exact hkcong y hyn hy0 hyF
      · intro y hyn1 hy0 hyF x hx
        have hyle : y ≤ n := Nat.le_of_lt_succ hyn1
        by_cases hyn : y < n
        · rw [Function.update_of_ne (ne_of_lt hyn)]
          exact hf.fcong y hyn hy0 hyF x hx
        · have hyeq : y = n := Nat.le_antisymm hyle (Nat.le_of_not_lt hyn)
          subst y
          rw [Function.update_self]
          exact hkFcong x hx
      · intro y hy z hz hyz hy0 hz0 hzF
        have hzle : z ≤ n := Nat.le_of_lt_succ hz
        by_cases hzn : z < n
        · have hyn : y < n := lt_trans hyz hzn
          rw [Function.update_of_ne (ne_of_lt hzn), Function.update_of_ne (ne_of_lt hyn)]
          exact hf.growth y hyn z hzn hyz hy0 hz0 hzF
        · have hzeq : z = n := Nat.le_antisymm hzle (Nat.le_of_not_lt hzn)
          subst z
          have hyn : y < n := hyz
          rw [Function.update_self, Function.update_of_ne (ne_of_lt hyn)]
          exact hkgrowth y hyn
      · intro y hyn1 hy0
        by_cases hyn : y < n
        · rw [Function.update_of_ne (ne_of_lt hyn)]
          exact hf.pos y hyn hy0
        · have hyeq : y = n := Nat.le_antisymm (Nat.le_of_lt_succ hyn1) (Nat.le_of_not_lt hyn)
          subst y
          rw [Function.update_self]
          exact hkpos

/-- The recursively built finite prefixes. -/
noncomputable def prefixFn (D : Data) (h : {x : ℕ+ // x ∈ D.F} → ℕ+) :
    (n : ℕ) → {f : ℕ → ℕ // PrefixProp D h n f}
  | 0 => ⟨fun _ => 1, by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx hx0
        exact absurd hx0 (Nat.not_lt_zero _)
      · intro y hy hy0 hyF
        exact absurd hy (Nat.not_lt_zero _)
      · intro y hy z hz hyz hy0 hyF hz0 hzF
        exact absurd hy (Nat.not_lt_zero _)
      · intro y hy hy0 hyF x hx
        exact absurd hy (Nat.not_lt_zero _)
      · intro y hy z hz hyz hy0 hz0 hzF
        exact absurd hy (Nat.not_lt_zero _)
      · intro y hy hy0
        exact absurd hy (Nat.not_lt_zero _)⟩
  | n + 1 =>
      let p := prefixFn D h n
      let s := prefix_step D h n p.1 p.2
      ⟨Classical.choose s, (Classical.choose_spec s).1⟩

lemma prefixFn_step_agreement (D : Data) (h : {x : ℕ+ // x ∈ D.F} → ℕ+) (n : ℕ) :
    ∀ k < n, (prefixFn D h (n + 1)).1 k = (prefixFn D h n).1 k := by
  intro k hk
  exact (Classical.choose_spec (prefix_step D h n (prefixFn D h n).1 (prefixFn D h n).2)).2 k hk

lemma prefixFn_extends (D : Data) (h : {x : ℕ+ // x ∈ D.F} → ℕ+) (m n : ℕ) (hmn : m ≤ n) :
    ∀ k < m, (prefixFn D h n).1 k = (prefixFn D h m).1 k := by
  induction n with
  | zero =>
      intro k hk
      have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst hm
      exact absurd hk (Nat.not_lt_zero _)
  | succ n ih =>
      by_cases hmn' : m ≤ n
      · intro k hk
        have hkn : k < n := lt_of_lt_of_le hk hmn'
        rw [prefixFn_step_agreement D h n k hkn]
        exact ih hmn' k hk
      · have hmn2 : n + 1 ≤ m := Nat.succ_le_of_lt (lt_of_not_ge hmn')
        have hmeq : m = n + 1 := Nat.le_antisymm hmn hmn2
        subst hmeq
        intro k hk
        rfl

/-- The self-map built from the prefixes. -/
noncomputable def gOf (D : Data) (h : {x : ℕ+ // x ∈ D.F} → ℕ+) (x : ℕ+) : ℕ+ :=
  ⟨(prefixFn D h (x + 1)).1 x,
    (prefixFn D h (x + 1)).2.pos x (Nat.lt_succ_self (x : ℕ)) (PNat.pos x)⟩

lemma gOf_agree (D : Data) (h : {x : ℕ+ // x ∈ D.F} → ℕ+) (x : ℕ+) (hx : x ∈ D.F) :
    gOf D h x = h ⟨x, hx⟩ :=
  PNat.eq ((prefixFn D h (x + 1)).2.agree x hx (Nat.lt_succ_self (x : ℕ)))

lemma gOf_value (D : Data) (h : {x : ℕ+ // x ∈ D.F} → ℕ+) (x : ℕ+) (hx : x ∉ D.F) :
    D.A x ∣ (gOf D h x : ℕ) :=
  (prefixFn D h (x + 1)).2.value x (Nat.lt_succ_self (x : ℕ)) (PNat.pos x) hx

lemma gOf_cong (D : Data) (h : {x : ℕ+ // x ∈ D.F} → ℕ+) (y m : ℕ+)
    (hym : (y : ℕ) < m) (hyF : y ∉ D.F) (hmF : m ∉ D.F) :
    (gOf D h m : ℕ) ≡ (gOf D h y : ℕ) [MOD D.M y m (gOf D h y)] := by
  have hp := (prefixFn D h (m + 1)).2.cong y (lt_trans hym (Nat.lt_succ_self (m : ℕ))) m
    (Nat.lt_succ_self (m : ℕ)) hym (PNat.pos y) hyF (PNat.pos m) hmF
  have hext := prefixFn_extends D h (y + 1) (m + 1)
    (Nat.succ_le_succ (Nat.le_of_lt hym)) y (Nat.lt_succ_self (y : ℕ))
  change (prefixFn D h (m + 1)).1 m ≡ (prefixFn D h (y + 1)).1 y [MOD D.M y m ((prefixFn D h (y + 1)).1 y)]
  rw [← hext]
  exact hp

lemma gOf_Fcong (D : Data) (h : {x : ℕ+ // x ∈ D.F} → ℕ+) (x m : ℕ+)
    (hx : x ∈ D.F) (hmF : m ∉ D.F) :
    (gOf D h m : ℕ) ≡ (h ⟨x, hx⟩ : ℕ) [MOD D.M x m (h ⟨x, hx⟩)] :=
  (prefixFn D h (m + 1)).2.fcong m (Nat.lt_succ_self (m : ℕ)) (PNat.pos m) hmF x hx

lemma gOf_growth (D : Data) (h : {x : ℕ+ // x ∈ D.F} → ℕ+) (y m : ℕ+)
    (hym : (y : ℕ) < m) (hmF : m ∉ D.F) :
    (gOf D h y : ℕ) < (gOf D h m : ℕ) := by
  have hp := (prefixFn D h (m + 1)).2.growth y (lt_trans hym (Nat.lt_succ_self (m : ℕ))) m
    (Nat.lt_succ_self (m : ℕ)) hym (PNat.pos y) (PNat.pos m) hmF
  have hext := prefixFn_extends D h (y + 1) (m + 1)
    (Nat.succ_le_succ (Nat.le_of_lt hym)) y (Nat.lt_succ_self (y : ℕ))
  change (prefixFn D h (y + 1)).1 y < (prefixFn D h (m + 1)).1 m
  rw [← hext]
  exact hp

def basisSet : Set (Set Golomb) :=
  {U : Set Golomb | ∃ a b : Golomb, PNat.Coprime a b ∧
    U = {x : Golomb | ∃ n : ℕ, (x : ℕ) = (a : ℕ) + (b : ℕ) * n}}

lemma golombTopology_eq : golombTopology = TopologicalSpace.generateFrom basisSet := rfl

lemma continuity_of_local (g : Golomb → Golomb)
    (H : ∀ y (c : Golomb), PNat.Coprime (g y) c → ∃ b : Golomb, PNat.Coprime y b ∧
      ∀ m : Golomb, (∃ n : ℕ, (m : ℕ) = y + b * n) →
        (g y : ℕ) ≤ g m ∧ (g m : ℕ) ≡ g y [MOD c]) :
    @Continuous Golomb Golomb golombTopology golombTopology g := by
  rw [golombTopology_eq, continuous_generateFrom_iff]
  intro U hU
  obtain ⟨a, c, hac, rfl⟩ := hU
  change @IsOpen Golomb (TopologicalSpace.generateFrom basisSet)
    (g ⁻¹' {x : Golomb | ∃ n : ℕ, (x : ℕ) = (a : ℕ) + (c : ℕ) * n})
  apply (@isOpen_iff_forall_mem_open Golomb (TopologicalSpace.generateFrom basisSet)
    (g ⁻¹' {x : Golomb | ∃ n : ℕ, (x : ℕ) = (a : ℕ) + (c : ℕ) * n})).2
  intro y hy
  simp only [Set.mem_preimage, Set.mem_setOf_eq] at hy
  obtain ⟨n, hn⟩ := hy
  have hacN := PNat.coprime_coe.mpr hac
  have hnat : Nat.Coprime (g y : ℕ) c := by
    rw [hn]
    exact (Nat.coprime_add_mul_left_left a c n).mpr hacN
  have hcop : PNat.Coprime (g y) c := PNat.coprime_coe.mp hnat
  obtain ⟨b, hyb, hb⟩ := H y c hcop
  refine ⟨{m : Golomb | ∃ k : ℕ, (m : ℕ) = y + b * k}, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨k, hk⟩ := hm
    have hmg := hb m ⟨k, hk⟩
    have ha_le : (a : ℕ) ≤ g m := le_trans (by rw [hn]; exact Nat.le_add_right a (c * n)) hmg.1
    have hycon : (g y : ℕ) ≡ a [MOD c] := by
      rw [hn]
      exact Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl a)
    have hcon : (g m : ℕ) ≡ a [MOD c] := hmg.2.trans hycon
    have hdiv := (Nat.modEq_iff_dvd' ha_le).mp hcon.symm
    obtain ⟨l, hl⟩ := hdiv
    show ∃ l : ℕ, (g m : ℕ) = a + c * l
    exact ⟨l, (Nat.add_sub_of_le ha_le).symm.trans (by rw [hl])⟩
  · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨y, b, hyb, rfl⟩
  · exact ⟨0, by simp⟩

lemma coprime_strip_S_c_y (D : Data) (h : {x : ℕ+ // x ∈ D.F} → ℕ+) (y c : ℕ+)
    (hcop : Nat.Coprime (gOf D h y : ℕ) c) : Nat.Coprime (strip D.S c) y := by
  apply Nat.coprime_of_dvd
  intro p hpp hpc hpy
  have hpS : p ∉ D.S := fun hpS => not_dvd_strip D.S c hpS hpp hpc
  have hpc' : p ∣ (c : ℕ) := dvd_trans hpc (strip_dvd _ _)
  by_cases hyF : y ∈ D.F
  · exact hpS (D.hFp y hyF p (Nat.mem_primeFactors.mpr ⟨hpp, hpy, (PNat.pos y).ne'⟩))
  · have hv := gOf_value D h y hyF
    have hpA : p ∣ D.A y := by
      unfold Data.A
      by_cases hqy : D.q ∣ (y : ℕ)
      · rw [if_pos hqy]
        exact dvd_trans (Finset.dvd_prod_of_mem _
          (Nat.mem_primeFactors.mpr ⟨hpp, hpy, (PNat.pos y).ne'⟩)) (dvd_mul_left _ _)
      · rw [if_neg hqy]
        unfold Data.Aout
        exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpy, (PNat.pos y).ne'⟩, hpS⟩)
    have hpv : p ∣ (gOf D h y : ℕ) := dvd_trans hpA hv
    have hgcd : p ∣ Nat.gcd (gOf D h y : ℕ) c := Nat.dvd_gcd hpv hpc'
    have hgcdeq : Nat.gcd (gOf D h y : ℕ) c = 1 := hcop
    rw [hgcdeq] at hgcd
    exact hpp.not_dvd_one hgcd

lemma local_criterion (D : Data) (h : {x : ℕ+ // x ∈ D.F} → ℕ+) (y c : ℕ+)
    (hcop : PNat.Coprime (gOf D h y) c) :
    ∃ b : ℕ+, PNat.Coprime y b ∧
      ∀ m : ℕ+, (∃ n : ℕ, (m : ℕ) = y + b * n) →
        (gOf D h y : ℕ) ≤ gOf D h m ∧ (gOf D h m : ℕ) ≡ gOf D h y [MOD c] := by
  classical
  have hcopNat : Nat.Coprime (gOf D h y : ℕ) c := PNat.coprime_coe.mpr hcop
  let c' := strip D.S c
  let e := D.S.sup (fun p => (c : ℕ).factorization p)
  let diffBound := max ((D.F.filter (fun x => x ≠ y)).sup (fun x => Nat.dist (y : ℕ) x)) y
  obtain ⟨r, hrge, hrp⟩ := Nat.exists_infinite_primes (diffBound + 1)
  let factor := if D.q ∣ (y : ℕ) then 1 else D.q ^ e
  let b0 := (r * c') * factor
  have hc'pos : 0 < c' := Nat.pos_of_ne_zero (strip_ne_zero _ _)
  have hrpos : 0 < r := hrp.pos
  have hfacpos : 0 < factor := by
    unfold factor
    by_cases hqy : D.q ∣ (y : ℕ)
    · rw [if_pos hqy]
      exact Nat.one_pos
    · rw [if_neg hqy]
      exact pow_pos D.hq.pos e
  have hb0pos : 0 < b0 := Nat.mul_pos (Nat.mul_pos hrpos hc'pos) hfacpos
  let b : ℕ+ := ⟨b0, hb0pos⟩
  have hr_gt_y : (y : ℕ) < r := lt_of_le_of_lt (le_max_right _ _) (Nat.lt_of_succ_le hrge)
  have hrnoty : ¬ r ∣ (y : ℕ) := by
    intro hd
    exact not_lt_of_ge (Nat.le_of_dvd (PNat.pos y) hd) hr_gt_y
  have hyr : Nat.Coprime (y : ℕ) r :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hrp).mpr hrnoty)
  have hyc' : Nat.Coprime (y : ℕ) c' :=
    Nat.coprime_comm.mp (coprime_strip_S_c_y D h y c hcopNat)
  have hyfac : Nat.Coprime (y : ℕ) factor := by
    unfold factor
    by_cases hqy : D.q ∣ (y : ℕ)
    · rw [if_pos hqy]
      exact Nat.coprime_one_right _
    · rw [if_neg hqy]
      exact Nat.coprime_comm.mp
        (((Nat.Prime.coprime_iff_not_dvd D.hq).mpr hqy).pow_left e)
  have hyb : PNat.Coprime y b := by
    apply PNat.coprime_coe.mp
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right hyr hyc') hyfac
  refine ⟨b, hyb, ?_⟩
  intro m hm
  obtain ⟨n, hn⟩ := hm
  change (m : ℕ) = (y : ℕ) + b0 * n at hn
  have hmy : (y : ℕ) ≤ m := by rw [hn]; exact Nat.le_add_right _ _
  have hdist : Nat.dist (m : ℕ) y = b0 * n := by
    rw [Nat.dist_eq_sub_of_le_right hmy, hn]
    exact Nat.add_sub_cancel_left y (b0 * n)
  have hdistdvd : b0 ∣ Nat.dist (m : ℕ) y := by rw [hdist]; exact dvd_mul_right b0 n
  by_cases hmeq : m = y
  · subst hmeq
    exact ⟨le_refl _, Nat.ModEq.refl _⟩
  · have hmgt : (y : ℕ) < m := lt_of_le_of_ne hmy (fun he => hmeq (PNat.eq he.symm))
    have hdistne : Nat.dist (m : ℕ) y ≠ 0 := dist_ne_zero' (ne_of_gt hmgt)
    have hmF : m ∉ D.F := by
      intro hmF
      have hmne : m ≠ y := hmeq
      have hmf : m ∈ D.F.filter (fun x => x ≠ y) := Finset.mem_filter.mpr ⟨hmF, hmne⟩
      have hle := Finset.le_sup (f := fun x : ℕ+ => Nat.dist (y : ℕ) x) hmf
      have hdistlt : Nat.dist (y : ℕ) m < r :=
        lt_of_le_of_lt (le_trans hle (le_max_left _ _)) (Nat.lt_of_succ_le hrge)
      have hrb : r ∣ b0 := dvd_trans (dvd_mul_right r c') (dvd_mul_right (r * c') factor)
      have hrd0 : r ∣ Nat.dist (m : ℕ) y := dvd_trans hrb hdistdvd
      have hrd : r ∣ Nat.dist (y : ℕ) m := by rwa [Nat.dist_comm]
      have hd0 : Nat.dist (y : ℕ) m = 0 := Nat.eq_zero_of_dvd_of_lt hrd hdistlt
      exact dist_ne_zero' (fun he => hmne (PNat.eq he.symm)) hd0
    have hcM : (c : ℕ) ∣ D.M y m (gOf D h y) := by
      have hMne := D.M_ne_zero y m (gOf D h y)
      have hCne := D.C_ne_zero y m
      have hBne := D.B_ne_zero y m (gOf D h y)
      rw [← Nat.factorization_le_iff_dvd (PNat.pos c).ne' hMne]
      intro p
      by_cases hpp : p.Prime
      · by_cases hpS : p ∈ D.S
        · by_cases hpc : p ∣ (c : ℕ)
          · have hpvnot : ¬ p ∣ (gOf D h y : ℕ) := by
              intro hpv
              have hgcd : p ∣ Nat.gcd (gOf D h y : ℕ) c := Nat.dvd_gcd hpv hpc
              have hgcdeq : Nat.gcd (gOf D h y : ℕ) c = 1 := hcopNat
              rw [hgcdeq] at hgcd
              exact hpp.not_dvd_one hgcd
            have hpv_of_q : D.q ∣ (y : ℕ) → p ∣ (gOf D h y : ℕ) := by
              intro hqy
              by_cases hyF : y ∈ D.F
              · exfalso
                have hmem : D.q ∈ (y : ℕ).primeFactors :=
                  Nat.mem_primeFactors.mpr ⟨D.hq, hqy, (PNat.pos y).ne'⟩
                exact D.hqS (D.hFp y hyF D.q hmem)
              · have hv := gOf_value D h y hyF
                have hAy : D.A y = D.Sprod * ∏ q' ∈ (y : ℕ).primeFactors, q' := by
                  unfold Data.A
                  rw [if_pos hqy]
                exact dvd_trans (Finset.dvd_prod_of_mem _ hpS)
                  (dvd_trans (dvd_mul_right _ _) (hAy ▸ hv))
            have hqy : ¬ D.q ∣ (y : ℕ) := fun hqy => hpvnot (hpv_of_q hqy)
            have hqeb : D.q ^ e ∣ b0 := by
              have hfac : factor = D.q ^ e := by unfold factor; rw [if_neg hqy]
              have : factor ∣ b0 := dvd_mul_left factor (r * c')
              rwa [hfac] at this
            have hdistq : D.q ^ e ∣ Nat.dist (m : ℕ) y := dvd_trans hqeb hdistdvd
            have hrge' : e ≤ D.r y m :=
              (Nat.Prime.pow_dvd_iff_le_factorization D.hq hdistne).mp hdistq
            have hce : (c : ℕ).factorization p ≤ e :=
              Finset.le_sup (f := fun p => (c : ℕ).factorization p) hpS
            have hBfac : (D.B y m (gOf D h y)).factorization p = D.r y m := by
              rw [D.factorization_B, Data.Bfin_apply]
              have hmem : p ∈ D.S.filter (fun p => ¬ p ∣ (gOf D h y : ℕ)) :=
                Finset.mem_filter.mpr ⟨hpS, hpvnot⟩
              rw [if_pos hmem]
            have hMfac : (D.M y m (gOf D h y)).factorization p =
                (D.B y m (gOf D h y)).factorization p := by
              unfold Data.M
              rw [Nat.factorization_mul hCne hBne, Finsupp.add_apply,
                D.factorization_C_apply_of_mem_S hpS, zero_add]
            rw [hMfac, hBfac]
            exact le_trans hce hrge'
          · have hc0 : (c : ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpc
            rw [hc0]
            exact Nat.zero_le _
        · have hBfac : (D.B y m (gOf D h y)).factorization p = 0 :=
            D.factorization_B_apply_of_not_mem_S hpS
          have hMfac : (D.M y m (gOf D h y)).factorization p =
              (D.C y m).factorization p := by
            unfold Data.M
            rw [Nat.factorization_mul hCne hBne, Finsupp.add_apply, hBfac, add_zero]
          have hcp : (c : ℕ).factorization p = c'.factorization p := by
            unfold c'
            rw [factorization_strip, Finsupp.filter_apply]
            simp [hpS]
          have hc'b : c' ∣ b0 :=
            dvd_trans (dvd_mul_left c' r) (dvd_mul_right (r * c') factor)
          have hc'dist : c' ∣ Nat.dist (m : ℕ) y := dvd_trans hc'b hdistdvd
          have hcop' : Nat.Coprime c' (y : ℕ) := coprime_strip_S_c_y D h y c hcopNat
          have hc'C : c' ∣ D.C y m := by
            apply dvd_strip (D.P y) hdistne (strip_ne_zero _ _) hc'dist
            intro p' hp' hpp' hp'c'
            rcases Finset.mem_union.mp hp' with hp'S | hp'y
            · exact not_dvd_strip D.S c hp'S hpp' hp'c'
            · have hp'y' : p' ∣ (y : ℕ) := Nat.dvd_of_mem_primeFactors hp'y
              have hgcd : p' ∣ Nat.gcd c' y := Nat.dvd_gcd hp'c' hp'y'
              have hgcdeq : Nat.gcd c' y = 1 := hcop'
              rw [hgcdeq] at hgcd
              exact hpp'.not_dvd_one hgcd
          rw [hMfac, hcp]
          exact (Nat.factorization_le_iff_dvd (strip_ne_zero _ _) hCne).mpr hc'C p
      · have hc0 : (c : ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_prime _ hpp
        rw [hc0]
        exact Nat.zero_le _
    have hgrow : (gOf D h y : ℕ) ≤ gOf D h m := le_of_lt (gOf_growth D h y m hmgt hmF)
    have hcongr : (gOf D h m : ℕ) ≡ gOf D h y [MOD c] := by
      by_cases hyF : y ∈ D.F
      · have hg := gOf_Fcong D h y m hyF hmF
        rw [← gOf_agree D h y hyF] at hg
        exact hg.of_dvd hcM
      · exact (gOf_cong D h y m hmgt hyF hmF).of_dvd hcM
    exact ⟨hgrow, hcongr⟩

end Dist

end Src.S_mo_286785

theorem Task.claim_holds : Src.S_mo_286785.Claim := by
  intro F f
  obtain ⟨D, hD⟩ := Src.S_mo_286785.exists_data F
  let h : {x : ℕ+ // x ∈ D.F} → ℕ+ := fun x => f ⟨x.1, hD ▸ x.2⟩
  let g : Src.S_mo_286785.Golomb → Src.S_mo_286785.Golomb := Src.S_mo_286785.gOf D h
  refine ⟨g, ?_, ?_⟩
  · exact Src.S_mo_286785.continuity_of_local g
      (fun y c hc => Src.S_mo_286785.local_criterion D h y c hc)
  · intro x
    have hx : x.val ∈ D.F := hD.symm ▸ x.2
    have hga := Src.S_mo_286785.gOf_agree D h x.val hx
    simpa [g, h] using hga

theorem OMA.solution : type_of% @OMA.S_mo_286785.main := by
  have htop : OMA.S_mo_286785.golomb = Src.S_mo_286785.golombTopology := by
    unfold OMA.S_mo_286785.golomb Src.S_mo_286785.golombTopology
    congr 1
    ext U
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      exact ⟨a, b, PNat.coprime_coe.mp hab, rfl⟩
    · rintro ⟨a, b, hab, rfl⟩
      exact ⟨a, b, PNat.coprime_coe.mpr hab, rfl⟩
  obtain ⟨g, hg, hgF⟩ := Task.claim_holds ({1, 2} : Finset ℕ+)
    (fun x => if x.val = 1 then 2 else 1)
  have h1 := hgF ⟨1, by simp⟩
  have h2 := hgF ⟨2, by simp⟩
  simp only at h1
  simp only [show (2 : ℕ+) ≠ 1 by decide, if_false] at h2
  refine ⟨g, htop ▸ hg, ⟨1, 2, ?_⟩, 2, by decide, h2⟩
  rw [h1, h2]
  decide
