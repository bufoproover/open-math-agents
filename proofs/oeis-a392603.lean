import OMAStatements.S_oeis_a392603
namespace Sa
open OMA.S_oeis_a392603 Nat Finset

def accum (s : Finset ℕ) (n : ℕ) : ℕ := (range n).sum (fun p => if p ∈ s then primorial (p-1) else 0)
lemma step (s : Finset ℕ) (n : ℕ) : accum s (n+1) = accum s n + if n ∈ s then primorial (n-1) else 0 := sum_range_succ ..
lemma stepP (n : ℕ) : primorial (n+1) = primorial n * if (n+1).Prime then (n+1) else 1 := by
  simp [primorial, prod_filter, prod_range_succ]
lemma low (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) : accum s (n+1) < primorial n := by
  induction n with
  | zero => have h : 0 ∉ s := fun h => Nat.not_prime_zero (hs _ h); simp [accum,h]
  | succ n ih =>
    rw [step, stepP]
    by_cases h : n+1 ∈ s
    · simp [h, hs _ h]
      have := (hs _ h).two_le
      nlinarith [primorial_pos n, Nat.mul_le_mul_left (primorial n) this]
    · simp [h]
      split <;> rename_i hh
      · have := hh.two_le
        nlinarith [Nat.mul_le_mul_left (primorial n) this]
      · simpa using ih
lemma accMod (s : Finset ℕ) (p n : ℕ) (hle : p+1 ≤ n) : accum s n ≡ accum s (p+1) [MOD primorial p] := by
  induction n, hle using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [step]
    have hd := primorial_dvd_primorial (show p ≤ n-1 by omega)
    by_cases hn : n ∈ s
    · simpa [hn] using ih.add (Nat.modEq_zero_iff_dvd.mpr hd)
    · simpa [hn] using ih
lemma dig (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n i : ℕ) (hb : ∀ p ∈ s, p < n) : primorialDigit (accum s n) i = if radix i ∈ s then 1 else 0 := by
  let p := radix i
  have hp : p.Prime := nth_mem_of_infinite infinite_setOfPred_prime i
  have hpl := hp.two_le
  have hp' : p-1+1=p := by omega
  have heq : primorial p = primorial (p-1)*p := by simpa [hp',hp] using stepP (p-1)
  have hl : accum s p < primorial (p-1) := by simpa [hp'] using low s hs (p-1)
  change (accum s n / primorial (p-1)) % p = if p ∈ s then 1 else 0
  by_cases h : p+1 ≤ n
  · have hm := accMod s p n h
    change accum s n % primorial p = accum s (p+1) % primorial p at hm
    have hd := congrArg (· / primorial (p-1)) hm
    simp only [heq, Nat.mod_mul_right_div_self] at hd
    rw [hd,step]
    by_cases mem : p ∈ s
    · simp [mem, Nat.add_div_right _ (primorial_pos _), Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt (by omega : 1 < p)]
    · simp [mem, Nat.div_eq_of_lt hl]
  · have hx : accum s n ≤ accum s p := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by simp)
    have hm : p ∉ s := fun h' => by have := hb p h'; omega
    simp [Nat.div_eq_of_lt (hx.trans_lt hl),hm]

lemma rr : StrictMono radix := Nat.nth_strictMono Nat.infinite_setOfPred_prime
lemma irad (i : ℕ) : i+1 ≤ radix i := by
  induction i with
  | zero => simp [radix]
  | succ i ih => exact (Nat.succ_le_succ ih).trans (rr (Nat.lt_succ_self i))
lemma reprS (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) (hb : ∀ p ∈ s, p < n) : ∃ k, A276086 k = s.prod id ∧ A267263 k = s.card := by
  classical
  let k := accum s n
  have hd (i : ℕ) : primorialDigit k i = if radix i ∈ s then 1 else 0 := dig s hs n i hb
  let f := (range (k+1)).filter (fun i => radix i ∈ s)
  have him : f.image radix = s := by
    ext p
    constructor
    · rintro hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hi).2
    · intro hp
      obtain ⟨i,hi⟩ := Nat.subset_range_nth (hs p hp)
      change radix i = p at hi
      subst p
      have hne : primorialDigit k i ≠ 0 := by simp [hd,hp]
      have hw : primorial (radix i-1) ≤ k := by
        by_contra! h
        exact hne (by simp [primorialDigit,Nat.div_eq_of_lt h])
      have hle := le_primorial_self (n := radix i-1)
      have := irad i
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,rfl⟩
  refine ⟨k,?_,?_⟩
  · calc
      A276086 k = f.prod radix := by
        unfold A276086 f
        rw [prod_filter]
        apply prod_congr rfl
        intro i _
        by_cases hi : radix i ∈ s <;> simp [hd,hi]
      _ = (f.image radix).prod id := by rw [prod_image (fun _ _ _ _ he => rr.injective he)]; rfl
      _ = _ := by rw [him]
  · have hf : ((range (k+1)).filter (fun i => primorialDigit k i ≠ 0)) = f := by
      ext i; by_cases hi : radix i ∈ s <;> simp [f,hd,hi]
    rw [A267263,hf,← him,card_image_of_injective f rr.injective]

def P : ℕ := 594088292451331
def res : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | f+1,n,a,m => (res f (n/2) (a*a%m) m * (if n%2=1 then a else 1)) % m
lemma castRes (f n a m : ℕ) (h : n < 2^f) : ((res f n a m : ℕ) : ZMod m) = (a : ZMod m)^n := by
  induction f generalizing n a with
  | zero => simp at h; simp [res,h]
  | succ f ih =>
    rw [pow_succ] at h
    simp only [res, ZMod.natCast_mod, Nat.cast_mul, ih _ _ (by omega : n/2 < 2^f), ← sq, Nat.cast_pow, ← pow_mul]
    split <;> rename_i hh
    · rw [← pow_succ]; congr 1; omega
    · rw [Nat.cast_one,mul_one]; congr 1; omega
lemma bp : P.Prime := by
  refine lucas_primality P ((3 : ℕ) : ZMod P) ?_ ?_
  · rw [← castRes 50 (P-1) 3 P (by decide)]
    decide +kernel
  · intro q hq hd
    change q ∣ 2*3*3*3*5*2239*2437*403253 at hd
    simp only [hq.dvd_mul] at hd
    have h2 : Nat.Prime 2 := by norm_num
    have h3 : Nat.Prime 3 := by norm_num
    have h5 : Nat.Prime 5 := by norm_num
    have h6 : Nat.Prime 2239 := by norm_num
    have h7 : Nat.Prime 2437 := by norm_num
    have h8 : Nat.Prime 403253 := by norm_num
    simp only [Nat.prime_dvd_prime_iff_eq hq h2,Nat.prime_dvd_prime_iff_eq hq h3,Nat.prime_dvd_prime_iff_eq hq h5,Nat.prime_dvd_prime_iff_eq hq h6,Nat.prime_dvd_prime_iff_eq hq h7,Nat.prime_dvd_prime_iff_eq hq h8] at hd
    rw [← castRes 50 ((P-1)/q) 3 P (lt_of_le_of_lt (Nat.div_le_self ..) (by decide))]
    rcases hd with (((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl) <;> decide +kernel

def S : Finset ℕ := {2,3,41,911,P}
def M := S.prod id
lemma spr (p) (hp : p ∈ S) : Nat.Prime p := by
  simp [S] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> first | exact bp | norm_num
lemma goodSq : Squarefree M := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun x hx => (spr x hx).squarefree)
  intro x hx y hy hxy
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (spr _ hx) (spr _ hy)).mpr hxy)
lemma cf : CarryFree M := by
  have hfac : M.primeFactors = S := Nat.primeFactors_prod spr
  have hc : ∀ q : Fin 61, Nat.Prime (q:ℕ) → S.sum (fun p => (M / p / primorial (q.val-1)) % q.val) < q.val := by decide +kernel
  intro i
  rw [hfac]
  have hp : (radix i).Prime := nth_mem_of_infinite infinite_setOfPred_prime i
  by_cases h : radix i < 61
  · exact hc ⟨_,h⟩ hp
  · have hl : M < primorial (radix i-1) := lt_of_lt_of_le (by decide : M < primorial 60) (primorial_mono (by omega))
    have hzero (p : ℕ) : primorialDigit (M/p) i = 0 := by simp [primorialDigit, Nat.div_eq_of_lt ((Nat.div_le_self M p).trans_lt hl)]
    simpa [hzero] using hp.pos
end Sa

open Sa OMA.S_oeis_a392603

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a392603.main) := by
  intro h
  obtain ⟨k,hk,hc⟩ := reprS S spr (P+1) (by decide)
  change A276086 k = M at hk
  have hv := (h k (hk.symm ▸ goodSq) (hk.symm ▸ cf)).1
  rw [hc] at hv
  exact (by decide : ¬ S.card ≤ 4) hv