import OMAStatements.S_mo_208743

/-!
# Evaluate a multiple integral

Source: https://mathoverflow.net/questions/208743
Credit: @tbarton16

For a fixed natural number N ≥ 1, compute the integral of
exp(−∑ᵢ rᵢ²) ∏ᵢⱼ sinh(rᵢ − rⱼ), with the product over 1 ≤ i < j ≤ N,
on the chamber 0 ≤ r_N ≤ ··· ≤ r_1, with respect to product Lebesgue
measure. The n in the displayed integral is taken to be N. Lean coordinate
i represents r_(i+1), and an empty product is 1. The source welcomes a
matrix-theoretic interpretation or one from any other field.

The exact evaluation stated here is π^(N/2) exp(N(N²−1)/12) Pf(B) / 2^(N choose 2),
where N/2 in the exponent of π is real division. With zero-based indices,
let X_i be independent normal variables with mean (N−1−2i)/2 and variance 1/2.
For distinct i and j, entry B_ij is the probability of 0 ≤ X_j ≤ X_i minus
the probability of 0 ≤ X_i ≤ X_j. The diagonal is zero. For odd N, append
a last column with entries Pr(X_i ≥ 0), its negative transpose as the last
row, and a zero corner. For a matrix of size 2m, the Pfaffian is the signed
sum over all permutations, pairing positions 2k and 2k+1 for 0 ≤ k < m,
divided by 2^m m!.
-/

namespace Src.S_mo_208743

open MeasureTheory
open scoped BigOperators

def chamber (N : ℕ) : Set (Fin N → ℝ) :=
  {r | (∀ i, 0 ≤ r i) ∧ Antitone r}

noncomputable def gaussian (a : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal a (1 / 2)

noncomputable def orderedProbability (a b : ℝ) : ℝ :=
  ((gaussian a).prod (gaussian b)).real
    {xy : ℝ × ℝ | 0 ≤ xy.2 ∧ xy.2 ≤ xy.1}

noncomputable def gaussianMean (N i : ℕ) : ℝ :=
  ((N : ℝ) - 1 - 2 * (i : ℝ)) / 2

noncomputable def probabilityMatrix (N : ℕ) :
    Matrix (Fin (2 * ((N + 1) / 2))) (Fin (2 * ((N + 1) / 2))) ℝ :=
  Matrix.of fun i j =>
    let a := gaussianMean N i.val
    let b := gaussianMean N j.val
    if i.val < N then
      if j.val < N then orderedProbability a b - orderedProbability b a
      else (gaussian a).real (Set.Ici 0)
    else if j.val < N then -((gaussian b).real (Set.Ici 0))
    else 0

noncomputable def pfaffian {m : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin (2 * m)),
    (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) *
      (∏ k : Fin m,
        A (σ ⟨2 * k.val, by have hk := k.isLt; omega⟩)
          (σ ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩))) /
    ((2 : ℝ) ^ m * (Nat.factorial m : ℝ))

def Claim : Prop := ∀ N : ℕ, 1 ≤ N →
    (∫ r in chamber N,
      Real.exp (-(∑ i : Fin N, (r i) ^ 2)) *
        (∏ ij ∈ (Finset.univ.filter fun ij : Fin N × Fin N => ij.1 < ij.2),
          Real.sinh (r ij.1 - r ij.2))
      ∂(Measure.pi (fun _ : Fin N => (volume : Measure ℝ)))) =
    (Real.pi ^ ((N : ℝ) / 2) *
        Real.exp ((N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12) /
        (2 : ℝ) ^ (Nat.choose N 2)) *
      pfaffian (m := (N + 1) / 2) (probabilityMatrix N) 

end Src.S_mo_208743

namespace Src.S_mo_208743

open MeasureTheory
open scoped BigOperators

lemma pfaffian_submatrix {m : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (σ : Equiv.Perm (Fin (2 * m))) :
    pfaffian (A.submatrix σ σ) = (Equiv.Perm.sign σ : ℝ) * pfaffian A := by
  classical
  unfold pfaffian
  have hden : ((2 : ℝ) ^ m * (Nat.factorial m : ℝ)) ≠ 0 := by positivity
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hnum : (∑ τ : Equiv.Perm (Fin (2 * m)),
      (↑(↑(Equiv.Perm.sign τ) : ℤ) : ℝ) *
        (∏ k : Fin m, A
          (τ ⟨2 * k.val, by have hk := k.isLt; omega⟩)
          (τ ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩)))
      = (Equiv.Perm.sign σ : ℝ) *
        (∑ τ : Equiv.Perm (Fin (2 * m)),
      (↑(↑(Equiv.Perm.sign τ) : ℤ) : ℝ) *
        (∏ k : Fin m, A.submatrix σ σ
          (τ ⟨2 * k.val, by have hk := k.isLt; omega⟩)
          (τ ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩))) := by
    let e : Equiv.Perm (Fin (2 * m)) ≃ Equiv.Perm (Fin (2 * m)) :=
      { toFun := fun τ => τ.trans σ
        invFun := fun τ => τ.trans σ.symm
        left_inv := by
          intro τ
          ext x
          simp
        right_inv := by
          intro τ
          ext x
          simp }
    have hsc := Equiv.sum_comp e (fun τ : Equiv.Perm (Fin (2 * m)) =>
      (↑(↑(Equiv.Perm.sign τ) : ℤ) : ℝ) *
        (∏ k : Fin m, A
          (τ ⟨2 * k.val, by have hk := k.isLt; omega⟩)
          (τ ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩)))
    rw [← hsc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ hτ
    simp only [e, Equiv.coe_fn_mk]
    rw [Equiv.Perm.sign_trans]
    have hprod : (∏ k : Fin m, A
          ((τ.trans σ) ⟨2 * k.val, by have hk := k.isLt; omega⟩)
          ((τ.trans σ) ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩)) =
        (∏ k : Fin m, A.submatrix σ σ
          (τ ⟨2 * k.val, by have hk := k.isLt; omega⟩)
          (τ ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩)) := by
      apply Finset.prod_congr rfl
      intro k hk
      rfl
    rw [hprod]
    push_cast
    ring
  have hnum' : (∑ τ : Equiv.Perm (Fin (2 * m)),
      (↑(↑(Equiv.Perm.sign τ) : ℤ) : ℝ) *
        (∏ k : Fin m, A.submatrix σ σ
          (τ ⟨2 * k.val, by have hk := k.isLt; omega⟩)
          (τ ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩)))
      = (Equiv.Perm.sign σ : ℝ) *
        (∑ τ : Equiv.Perm (Fin (2 * m)),
      (↑(↑(Equiv.Perm.sign τ) : ℤ) : ℝ) *
        (∏ k : Fin m, A
          (τ ⟨2 * k.val, by have hk := k.isLt; omega⟩)
          (τ ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩))) := by
    have h2 : (Equiv.Perm.sign σ : ℝ) *
        (∑ τ : Equiv.Perm (Fin (2 * m)),
      (↑(↑(Equiv.Perm.sign τ) : ℤ) : ℝ) *
        (∏ k : Fin m, A
          (τ ⟨2 * k.val, by have hk := k.isLt; omega⟩)
          (τ ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩))) =
        (Equiv.Perm.sign σ : ℝ) * ((Equiv.Perm.sign σ : ℝ) *
        (∑ τ : Equiv.Perm (Fin (2 * m)),
      (↑(↑(Equiv.Perm.sign τ) : ℤ) : ℝ) *
        (∏ k : Fin m, A.submatrix σ σ
          (τ ⟨2 * k.val, by have hk := k.isLt; omega⟩)
          (τ ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩)))) := by
      rw [hnum]
    have h3 : (Equiv.Perm.sign σ : ℝ) * ((Equiv.Perm.sign σ : ℝ) *
        (∑ τ : Equiv.Perm (Fin (2 * m)),
      (↑(↑(Equiv.Perm.sign τ) : ℤ) : ℝ) *
        (∏ k : Fin m, A.submatrix σ σ
          (τ ⟨2 * k.val, by have hk := k.isLt; omega⟩)
          (τ ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩)))) =
        (∑ τ : Equiv.Perm (Fin (2 * m)),
      (↑(↑(Equiv.Perm.sign τ) : ℤ) : ℝ) *
        (∏ k : Fin m, A.submatrix σ σ
          (τ ⟨2 * k.val, by have hk := k.isLt; omega⟩)
          (τ ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩))) := by
      rw [← mul_assoc, hsign, one_mul]
    exact (h2.trans h3).symm
  rw [hnum']
  rw [mul_div_assoc]

section Recurrence
open Finset

variable {m : ℕ}

def aPos (k : Fin m) : Fin (2*m) := ⟨2*k.val, by have := k.isLt; omega⟩
def bPos (k : Fin m) : Fin (2*m) := ⟨2*k.val+1, by have := k.isLt; omega⟩

def Sfun (i j : Fin (2*m)) : ℤ := if i < j then 1 else if i = j then 0 else -1

def oZ (σ : Equiv.Perm (Fin (2*m))) (i j : Fin (2*m)) : ℤ := if σ i < σ j then 1 else -1

def allPairs : Finset (Fin (2*m) × Fin (2*m)) := univ.filter (fun p => p.1 < p.2)
def pairPos : Finset (Fin (2*m) × Fin (2*m)) := univ.image (fun k : Fin m => (aPos k, bPos k))
def QPairs : Finset (Fin (2*m) × Fin (2*m)) := allPairs \ pairPos

lemma mem_allPairs (p : Fin (2*m) × Fin (2*m)) : p ∈ allPairs ↔ p.1 < p.2 := by simp [allPairs]
lemma mem_pairPos (p : Fin (2*m) × Fin (2*m)) : p ∈ pairPos ↔ ∃ k, (aPos k, bPos k) = p := by simp [pairPos]

lemma pairPos_subset : pairPos (m:=m) ⊆ allPairs := by
  intro p hp
  rw [mem_pairPos] at hp
  obtain ⟨k, hk⟩ := hp
  rw [← hk, mem_allPairs]
  simp [aPos, bPos]

lemma prod_allPairs (f : Fin (2*m) × Fin (2*m) → ℤ) :
    ∏ p ∈ allPairs, f p = ∏ i, ∏ j ∈ Ioi i, f (i,j) := by
  have h := Finset.prod_finset_product' allPairs univ (fun i => Ioi i)
    (fun p => by simp [allPairs]) (f := fun i j => f (i,j))
  simpa using h

lemma prod_pairPos (f : Fin (2*m) × Fin (2*m) → ℤ) :
    ∏ p ∈ pairPos, f p = ∏ k, f (aPos k, bPos k) := by
  unfold pairPos
  apply Finset.prod_image
  intro x hx y hy hxy
  have := congrArg Prod.fst hxy
  simp [aPos] at this
  exact Fin.ext this

lemma oZ_mul_self (σ : Equiv.Perm (Fin (2*m))) (i j : Fin (2*m)) : oZ σ i j * oZ σ i j = 1 := by
  unfold oZ
  split_ifs <;> norm_num

lemma Sfun_eq_oZ (σ : Equiv.Perm (Fin (2*m))) (i j : Fin (2*m)) (h : σ i ≠ σ j) :
    Sfun (σ i) (σ j) = oZ σ i j := by
  unfold Sfun oZ
  by_cases hlt : σ i < σ j
  · simp [hlt]
  · have : ¬ σ i = σ j := h
    simp [hlt, this]

lemma term_eq_Q (σ : Equiv.Perm (Fin (2*m))) :
    (σ.sign : ℤ) * ∏ k, Sfun (σ (aPos k)) (σ (bPos k)) = ∏ p ∈ QPairs, oZ σ p.1 p.2 := by
  have hsign : (σ.sign : ℤ) = ∏ i, ∏ j ∈ Ioi i, oZ σ i j := by
    have h := congrArg (fun u : ℤˣ => (u : ℤ)) (Equiv.Perm.sign_eq_prod_prod_Ioi σ)
    simpa [Units.coe_prod, oZ, apply_ite ((↑) : ℤˣ → ℤ)] using h
  have hpair : (∏ k, Sfun (σ (aPos k)) (σ (bPos k))) = ∏ p ∈ pairPos, oZ σ p.1 p.2 := by
    rw [prod_pairPos]
    apply Finset.prod_congr rfl
    intro k hk
    apply Sfun_eq_oZ
    intro hc
    have := σ.injective hc
    have hlt : aPos k < bPos k := by simp [aPos, bPos]
    exact (ne_of_lt hlt) this
  have hall : (∏ i, ∏ j ∈ Ioi i, oZ σ i j) = ∏ p ∈ allPairs, oZ σ p.1 p.2 := by
    rw [prod_allPairs]
  have hsplit : (∏ p ∈ QPairs, oZ σ p.1 p.2) * (∏ p ∈ pairPos, oZ σ p.1 p.2) = ∏ p ∈ allPairs, oZ σ p.1 p.2 := by
    exact Finset.prod_sdiff pairPos_subset
  have hsq : (∏ p ∈ pairPos, oZ σ p.1 p.2) * (∏ p ∈ pairPos, oZ σ p.1 p.2) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p hp
    exact oZ_mul_self σ p.1 p.2
  rw [hsign, hall, ← hsplit, hpair]
  calc
    ((∏ p ∈ QPairs, oZ σ p.1 p.2) * ∏ p ∈ pairPos, oZ σ p.1 p.2) * ∏ p ∈ pairPos, oZ σ p.1 p.2
        = (∏ p ∈ QPairs, oZ σ p.1 p.2) * ((∏ p ∈ pairPos, oZ σ p.1 p.2) * ∏ p ∈ pairPos, oZ σ p.1 p.2) := by ring
    _ = (∏ p ∈ QPairs, oZ σ p.1 p.2) * 1 := by rw [hsq]
    _ = ∏ p ∈ QPairs, oZ σ p.1 p.2 := mul_one _

variable {m : ℕ}

def restPos : Finset (Fin (2*m)) := univ.filter (fun q => 2 ≤ q.val)

lemma mem_restPos (q : Fin (2*m)) : q ∈ restPos ↔ 2 ≤ q.val := by simp [restPos]

def sval (a v : Fin (2*m)) : ℤ := if a < v then 1 else -1

lemma sval_mul_self (a v : Fin (2*m)) : sval a v * sval a v = 1 := by
  unfold sval; split_ifs <;> norm_num

def Cross0 (hm : 1 ≤ m) : Finset (Fin (2*m) × Fin (2*m)) :=
  (restPos (m:=m)).image (fun q => (⟨0, by omega⟩, q))
def Cross1 (hm : 1 ≤ m) : Finset (Fin (2*m) × Fin (2*m)) :=
  (restPos (m:=m)).image (fun q => (⟨1, by omega⟩, q))

lemma not_pair_zero (hm : 1 ≤ m) (q : Fin (2*m)) (hq : 2 ≤ q.val) :
    ((⟨0, by omega⟩ : Fin (2*m)), q) ∉ pairPos (m:=m) := by
  intro hp
  rw [mem_pairPos] at hp
  obtain ⟨k, hk⟩ := hp
  have h1 := congrArg (fun p => p.1.val) hk
  simp [aPos] at h1
  have hk0 : k.val = 0 := by omega
  have h2 := congrArg (fun p => p.2.val) hk
  simp [bPos, hk0] at h2
  omega

lemma not_pair_one (hm : 1 ≤ m) (q : Fin (2*m)) (hq : 2 ≤ q.val) :
    ((⟨1, by omega⟩ : Fin (2*m)), q) ∉ pairPos (m:=m) := by
  intro hp
  rw [mem_pairPos] at hp
  obtain ⟨k, hk⟩ := hp
  have h1 := congrArg (fun p => p.1.val) hk
  simp [aPos] at h1

lemma mem_Cross0 (hm : 1 ≤ m) (p : Fin (2*m) × Fin (2*m)) :
    p ∈ Cross0 hm ↔ ∃ q ∈ restPos (m:=m), ((⟨0, by omega⟩ : Fin (2*m)), q) = p := by
  simp [Cross0]
lemma mem_Cross1 (hm : 1 ≤ m) (p : Fin (2*m) × Fin (2*m)) :
    p ∈ Cross1 hm ↔ ∃ q ∈ restPos (m:=m), ((⟨1, by omega⟩ : Fin (2*m)), q) = p := by
  simp [Cross1]

def CrossQ : Finset (Fin (2*m) × Fin (2*m)) :=
  QPairs.filter (fun p => p.1.val < 2)

lemma mem_CrossQ (p : Fin (2*m) × Fin (2*m)) : p ∈ CrossQ ↔ p ∈ QPairs ∧ p.1.val < 2 := by
  simp [CrossQ]

lemma CrossQ_eq (hm : 1 ≤ m) : CrossQ = Cross0 hm ∪ Cross1 hm := by
  ext p
  constructor
  · intro hp
    rw [mem_CrossQ] at hp
    obtain ⟨hpQ, hp2⟩ := hp
    have hpQ' : p ∈ allPairs ∧ p ∉ pairPos := by simpa [QPairs] using hpQ
    obtain ⟨hlt, hnp⟩ := hpQ'
    rw [mem_allPairs] at hlt
    have h01 : p.1.val = 0 ∨ p.1.val = 1 := by omega
    rcases h01 with h0 | h1
    · apply Finset.mem_union_left
      rw [mem_Cross0]
      refine ⟨p.2, (mem_restPos p.2).mpr ?_, ?_⟩
      · have hp2lt := p.2.isLt
        have hpair : p ≠ ((⟨0, by omega⟩ : Fin (2*m)), (⟨1, by omega⟩ : Fin (2*m))) := by
          intro hc
          apply hnp
          rw [mem_pairPos]
          exact ⟨⟨0, by omega⟩, by
            apply Prod.ext <;> simp [aPos, bPos, hc]⟩
        -- p.2 cannot be 1; since p.1=0 and 0<p.2, p.2≥1; if p.2=1 then p is pair
        by_contra hlt2
        have hp2v : p.2.val = 1 := by omega
        apply hpair
        apply Prod.ext <;> simp [Fin.ext_iff, h0, hp2v]
      · apply Prod.ext <;> simp [Fin.ext_iff, h0]
    · apply Finset.mem_union_right
      rw [mem_Cross1]
      refine ⟨p.2, (mem_restPos p.2).mpr ?_, ?_⟩
      · have := p.2.isLt; omega
      · apply Prod.ext <;> simp [Fin.ext_iff, h1]
  · intro hp
    rw [Finset.mem_union] at hp
    rcases hp with hp | hp
    · rw [mem_Cross0] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rw [mem_CrossQ]
      constructor
      · have hq2 := (mem_restPos q).mp hq
        have hlt : (⟨0, by omega⟩ : Fin (2*m)) < q := by
          rw [Fin.lt_def]; simp; omega
        simp [QPairs, mem_allPairs, hlt, not_pair_zero hm q hq2]
      · simp
    · rw [mem_Cross1] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rw [mem_CrossQ]
      constructor
      · have hq2 := (mem_restPos q).mp hq
        have hlt : (⟨1, by omega⟩ : Fin (2*m)) < q := by
          rw [Fin.lt_def]; simp; omega
        simp [QPairs, mem_allPairs, hlt, not_pair_one hm q hq2]
      · simp

lemma Cross0_disjoint_Cross1 (hm : 1 ≤ m) : Disjoint (Cross0 hm) (Cross1 hm) := by
  rw [Finset.disjoint_left]
  intro p hp0 hp1
  rw [mem_Cross0] at hp0
  obtain ⟨q, hq, rfl⟩ := hp0
  rw [mem_Cross1] at hp1
  obtain ⟨q', hq', hp1⟩ := hp1
  have h := congrArg (fun p => p.1.val) hp1
  simp at h

lemma cross_product (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (2*m))) :
    ∏ p ∈ CrossQ, oZ σ p.1 p.2 =
      (∏ q ∈ restPos (m:=m), oZ σ ⟨0, by omega⟩ q) *
      (∏ q ∈ restPos (m:=m), oZ σ ⟨1, by omega⟩ q) := by
  rw [CrossQ_eq hm, Finset.prod_union (Cross0_disjoint_Cross1 hm)]
  congr 1
  · unfold Cross0
    rw [Finset.prod_image]
    intro x hx y hy hxy
    exact congrArg Prod.snd hxy
  · unfold Cross1
    rw [Finset.prod_image]
    intro x hx y hy hxy
    exact congrArg Prod.snd hxy

lemma rest_image (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (2*m))) :
    restPos.image σ = univ \ {σ ⟨0, by omega⟩, σ ⟨1, by omega⟩} := by
  ext v
  simp only [Finset.mem_image, mem_restPos, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨q, hq, rfl⟩ h
    rcases h with h | h
    · apply σ.injective at h
      have := congrArg Fin.val h
      simp at this
      omega
    · apply σ.injective at h
      have := congrArg Fin.val h
      simp at this
      omega
  · intro hv
    refine ⟨σ.symm v, ?_, by simp⟩
    by_contra hlt
    have hq2 : (σ.symm v).val < 2 := by omega
    have hcases : (σ.symm v).val = 0 ∨ (σ.symm v).val = 1 := by omega
    rcases hcases with h0 | h1
    · apply hv
      left
      have hsymm : σ.symm v = ⟨0, by omega⟩ := Fin.ext h0
      calc v = σ (σ.symm v) := (σ.apply_symm_apply v).symm
        _ = σ ⟨0, by omega⟩ := by rw [hsymm]
    · apply hv
      right
      have hsymm : σ.symm v = ⟨1, by omega⟩ := Fin.ext h1
      calc v = σ (σ.symm v) := (σ.apply_symm_apply v).symm
        _ = σ ⟨1, by omega⟩ := by rw [hsymm]

lemma cross_reindex (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (2*m))) :
    (∏ q ∈ restPos (m:=m), oZ σ ⟨0, by omega⟩ q) *
      (∏ q ∈ restPos (m:=m), oZ σ ⟨1, by omega⟩ q) =
      ∏ v ∈ (univ \ {σ ⟨0, by omega⟩, σ ⟨1, by omega⟩}),
        sval (σ ⟨0, by omega⟩) v * sval (σ ⟨1, by omega⟩) v := by
  rw [← Finset.prod_mul_distrib]
  have himg := Finset.prod_image (s := restPos (m:=m)) (g := σ)
    (f := fun v => sval (σ ⟨0, by omega⟩) v * sval (σ ⟨1, by omega⟩) v)
    (by intro x hx y hy h; exact σ.injective h)
  rw [rest_image hm σ] at himg
  exact himg.symm

lemma sval_eq_ite_lt (a v : Fin (2*m)) (hva : v ≠ a) :
    sval a v = if v < a then -1 else 1 := by
  by_cases hlt : v < a
  · have hna : ¬ a < v := not_lt_of_gt hlt
    simp [sval, hlt, hna]
  · have hle : a ≤ v := le_of_not_gt hlt
    have hne : a ≠ v := fun h => hva h.symm
    have hgt : a < v := lt_of_le_of_ne hle hne
    simp [sval, hlt, hgt]

lemma filter_sdiff_lt (a b : Fin (2*m)) :
    (univ \ {a, b}).filter (fun v => v < a) = Finset.Iio a \ {b} := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_Iio]
  constructor
  · rintro ⟨hn, hlt⟩
    exact ⟨hlt, fun hvb => hn (Or.inr hvb)⟩
  · rintro ⟨hlt, hnb⟩
    exact ⟨fun h => h.elim (ne_of_lt hlt) hnb, hlt⟩

lemma card_Iio_sdiff_singleton (a b : Fin (2*m)) :
    (Finset.Iio a \ {b}).card = a.val - (if b < a then 1 else 0) := by
  by_cases hlt : b < a
  · rw [if_pos hlt]
    have hsub : {b} ⊆ Finset.Iio a := by
      intro x hx
      simp at hx
      subst hx
      exact Finset.mem_Iio.mpr hlt
    rw [Finset.card_sdiff]
    have hinter : {b} ∩ Finset.Iio a = {b} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_Iio]
      constructor
      · rintro ⟨hx, _⟩
        exact hx
      · intro hx
        exact ⟨hx, hx ▸ hlt⟩
    rw [hinter]
    simp [Fin.card_Iio]
  · rw [if_neg hlt]
    have hdisj : Disjoint (Finset.Iio a) {b} := by
      rw [Finset.disjoint_singleton_right]
      exact fun hb => hlt (Finset.mem_Iio.mp hb)
    rw [Finset.sdiff_eq_self_of_disjoint hdisj]
    simp [Fin.card_Iio]

lemma prod_sval_sdiff (a b : Fin (2*m)) (_hab : a ≠ b) :
    ∏ v ∈ univ \ {a, b}, sval a v =
      (-1 : ℤ) ^ (a.val - (if b < a then 1 else 0)) := by
  have hcongr : ∀ v ∈ univ \ {a, b}, sval a v = if v < a then (-1 : ℤ) else 1 := by
    intro v hv
    apply sval_eq_ite_lt
    have := Finset.mem_sdiff.mp hv
    simp at this
    exact this.1
  rw [Finset.prod_congr rfl hcongr]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  rw [filter_sdiff_lt, card_Iio_sdiff_singleton]
  simp

lemma prod_sval_sdiff_right (a b : Fin (2*m)) (hab : a ≠ b) :
    ∏ v ∈ univ \ {a, b}, sval b v =
      (-1 : ℤ) ^ (b.val - (if a < b then 1 else 0)) := by
  have h := prod_sval_sdiff b a (Ne.symm hab)
  have hset : (univ \ {b, a} : Finset (Fin (2*m))) = univ \ {a, b} := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro h h'
      rcases h' with h' | h'
      · exact h (Or.inr h')
      · exact h (Or.inl h')
    · rintro h h'
      rcases h' with h' | h'
      · exact h (Or.inr h')
      · exact h (Or.inl h')
  rwa [hset] at h

lemma prod_sval_mul (a b : Fin (2*m)) (hab : a ≠ b) :
    ∏ v ∈ univ \ {a, b}, sval a v * sval b v = -(-1 : ℤ) ^ (a.val + b.val) := by
  rw [Finset.prod_mul_distrib]
  rw [prod_sval_sdiff a b hab, prod_sval_sdiff_right a b hab]
  rw [← pow_add]
  have hexp : (a.val - (if b < a then 1 else 0)) + (b.val - (if a < b then 1 else 0)) =
      a.val + b.val - 1 := by
    by_cases hlt : a < b
    · have hnot : ¬ b < a := not_lt_of_gt hlt
      have hval : a.val < b.val := hlt
      simp [hnot, hlt]
      omega
    · have hba : b < a := lt_of_le_of_ne (le_of_not_gt hlt) (fun h => hab h.symm)
      have hval : b.val < a.val := hba
      simp [hlt, hba]
      omega
  rw [hexp]
  have hpos : 1 ≤ a.val + b.val := by
    by_contra h
    have ha0 : a.val = 0 := by omega
    have hb0 : b.val = 0 := by omega
    exact hab (Fin.ext (ha0.trans hb0.symm))
  have hsum : a.val + b.val = (a.val + b.val - 1) + 1 := by omega
  conv_rhs => rw [hsum, pow_succ]
  simp

lemma cross_factor (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (2*m))) (hab : σ ⟨0, by omega⟩ ≠ σ ⟨1, by omega⟩) :
    ∏ p ∈ CrossQ, oZ σ p.1 p.2 = -(-1 : ℤ) ^ ((σ ⟨0, by omega⟩).val + (σ ⟨1, by omega⟩).val) := by
  rw [cross_product hm σ, cross_reindex hm σ]
  exact prod_sval_mul _ _ hab

def pPos (hm : 1 ≤ m) (x : Fin (2*(m-1))) : Fin (2*m) :=
  ⟨x.val + 2, by
    have := x.isLt
    omega⟩

def qPos (hm : 1 ≤ m) (q : Fin (2*m)) (hq : 2 ≤ q.val) : Fin (2*(m-1)) :=
  ⟨q.val - 2, by
    have := q.isLt
    omega⟩

lemma pPos_val (hm : 1 ≤ m) (x : Fin (2*(m-1))) : (pPos hm x).val = x.val + 2 := rfl

lemma qPos_val (hm : 1 ≤ m) (q : Fin (2*m)) (hq : 2 ≤ q.val) : (qPos hm q hq).val = q.val - 2 := rfl

lemma pPos_qPos (hm : 1 ≤ m) (q : Fin (2*m)) (hq : 2 ≤ q.val) : pPos hm (qPos hm q hq) = q := by
  apply Fin.ext
  simp [pPos, qPos]
  omega

lemma qPos_pPos (hm : 1 ≤ m) (x : Fin (2*(m-1))) :
    qPos hm (pPos hm x) (by simp [pPos]) = x := by
  apply Fin.ext
  simp [pPos, qPos]

def PMap (hm : 1 ≤ m) (p : Fin (2*(m-1)) × Fin (2*(m-1))) : Fin (2*m) × Fin (2*m) :=
  (pPos hm p.1, pPos hm p.2)

def RestQ : Finset (Fin (2*m) × Fin (2*m)) :=
  QPairs.filter (fun p => 2 ≤ p.1.val)

lemma mem_RestQ (p : Fin (2*m) × Fin (2*m)) : p ∈ RestQ ↔ p ∈ QPairs ∧ 2 ≤ p.1.val := by
  simp [RestQ]

lemma RestQ_eq_image (hm : 1 ≤ m) :
    RestQ (m:=m) = (QPairs (m:=m-1)).image (PMap hm) := by
  ext p
  constructor
  · intro hp
    rw [mem_RestQ] at hp
    obtain ⟨hpQ, hp2⟩ := hp
    have hpQ' : p ∈ allPairs ∧ p ∉ pairPos := by simpa [QPairs] using hpQ
    obtain ⟨hlt, hnp⟩ := hpQ'
    rw [mem_allPairs] at hlt
    have hq1 : 2 ≤ p.1.val := hp2
    have hq2 : 2 ≤ p.2.val := by
      have := p.2.isLt
      have : p.1.val < p.2.val := hlt
      omega
    refine Finset.mem_image.mpr ⟨(qPos hm p.1 hq1, qPos hm p.2 hq2), ?_, ?_⟩
    · have hlt' : qPos hm p.1 hq1 < qPos hm p.2 hq2 := by
        rw [Fin.lt_def]
        simp [qPos]
        have : p.1.val < p.2.val := hlt
        omega
      have hnp' : (qPos hm p.1 hq1, qPos hm p.2 hq2) ∉ pairPos (m:=m-1) := by
        intro hpair
        rw [mem_pairPos] at hpair
        obtain ⟨k, hk⟩ := hpair
        apply hnp
        rw [mem_pairPos]
        refine ⟨⟨k.val + 1, by have := k.isLt; omega⟩, ?_⟩
        apply Prod.ext
        · apply Fin.ext
          have h1 := congrArg (fun p => p.1.val) hk
          simp [aPos, qPos] at h1 ⊢
          have : p.1.val = (qPos hm p.1 hq1).val + 2 := by simp [qPos]; omega
          omega
        · apply Fin.ext
          have h2 := congrArg (fun p => p.2.val) hk
          simp [aPos, bPos, qPos] at h2 ⊢
          have : p.2.val = (qPos hm p.2 hq2).val + 2 := by simp [qPos]; omega
          omega
      exact Finset.mem_sdiff.mpr ⟨(mem_allPairs _).mpr hlt', hnp'⟩
    · apply Prod.ext <;> simp [PMap, pPos_qPos]
  · intro hp
    rw [Finset.mem_image] at hp
    obtain ⟨xy, hxy, rfl⟩ := hp
    rw [mem_RestQ]
    have hxy' : xy ∈ allPairs ∧ xy ∉ pairPos := by simpa [QPairs] using hxy
    obtain ⟨hlt, hnp⟩ := hxy'
    rw [mem_allPairs] at hlt
    constructor
    · have hlt' : (PMap hm xy).1 < (PMap hm xy).2 := by
        rw [Fin.lt_def]
        simp [PMap, pPos]
        have : xy.1.val < xy.2.val := hlt
        omega
      have hnp' : PMap hm xy ∉ pairPos (m:=m) := by
        intro hpair
        rw [mem_pairPos] at hpair
        obtain ⟨k, hk⟩ := hpair
        apply hnp
        rw [mem_pairPos]
        have hk2 : 2 ≤ (PMap hm xy).1.val := by simp [PMap, pPos]
        have hk1 : 1 ≤ k.val := by
          have h1 := congrArg (fun p => p.1.val) hk
          simp [aPos, PMap, pPos] at h1
          omega
        refine ⟨⟨k.val - 1, by have := k.isLt; omega⟩, ?_⟩
        apply Prod.ext
        · apply Fin.ext
          have h1 := congrArg (fun p => p.1.val) hk
          simp [aPos, PMap, pPos] at h1 ⊢
          omega
        · apply Fin.ext
          have h2 := congrArg (fun p => p.2.val) hk
          simp [aPos, bPos, PMap, pPos] at h2 ⊢
          omega
      exact Finset.mem_sdiff.mpr ⟨(mem_allPairs _).mpr hlt', hnp'⟩
    · simp [PMap, pPos]

lemma Q_split : QPairs (m:=m) = CrossQ ∪ RestQ := by
  ext p
  simp only [Finset.mem_union, mem_CrossQ, mem_RestQ]
  constructor
  · intro hp
    by_cases h : p.1.val < 2
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, by omega⟩
  · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp

lemma CrossQ_disjoint_RestQ : Disjoint (CrossQ (m:=m)) RestQ := by
  rw [Finset.disjoint_left]
  intro p hp0 hp1
  rw [mem_CrossQ] at hp0
  rw [mem_RestQ] at hp1
  omega

lemma Q_product (σ : Equiv.Perm (Fin (2*m))) :
    ∏ p ∈ QPairs, oZ σ p.1 p.2 =
      (∏ p ∈ CrossQ, oZ σ p.1 p.2) * ∏ p ∈ RestQ, oZ σ p.1 p.2 := by
  rw [← Finset.prod_union CrossQ_disjoint_RestQ, ← Q_split]

lemma RestQ_product (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (2*m))) :
    ∏ p ∈ RestQ (m:=m), oZ σ p.1 p.2 =
      ∏ p' ∈ QPairs (m:=m-1), oZ σ (pPos hm p'.1) (pPos hm p'.2) := by
  have hinj : Set.InjOn (PMap hm) ↑(QPairs (m:=m-1)) := by
    intro x hx y hy hxy
    apply Prod.ext
    · apply Fin.ext
      have h1 := congrArg (fun p => p.1.val) hxy
      simp [PMap, pPos] at h1
      exact h1
    · apply Fin.ext
      have h2 := congrArg (fun p => p.2.val) hxy
      simp [PMap, pPos] at h2
      exact h2
  rw [RestQ_eq_image hm, Finset.prod_image hinj]
  apply Finset.prod_congr rfl
  intro p' hp'
  rfl

def Rset (a b : Fin (2*m)) : Finset (Fin (2*m)) := univ \ {a, b}

lemma mem_Rset (a b v : Fin (2*m)) : v ∈ Rset a b ↔ v ≠ a ∧ v ≠ b := by
  simp [Rset]

lemma card_Rset (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b) :
    (Rset a b).card = 2*(m-1) := by
  rw [Rset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
  omega

noncomputable def κIso (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b) :
    Fin (2*(m-1)) ≃o Rset a b :=
  (Rset a b).orderIsoOfFin (card_Rset hm a b hab)

lemma κIso_val_ne (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b) (x : Fin (2*(m-1))) :
    ((κIso hm a b hab x).val : Fin (2*m)) ≠ a ∧ ((κIso hm a b hab x).val : Fin (2*m)) ≠ b := by
  have h := (κIso hm a b hab x).property
  rwa [mem_Rset] at h

noncomputable def τfun (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (σ : Equiv.Perm (Fin (2*m))) (hσ : σ ⟨0, by omega⟩ = a ∧ σ ⟨1, by omega⟩ = b)
    (x : Fin (2*(m-1))) : Fin (2*(m-1)) :=
  (κIso hm a b hab).symm ⟨σ (pPos hm x), by
    have hp0 : pPos hm x ≠ ⟨0, by omega⟩ := by
      intro h
      have := congrArg Fin.val h
      simp [pPos] at this
    have hp1 : pPos hm x ≠ ⟨1, by omega⟩ := by
      intro h
      have := congrArg Fin.val h
      simp [pPos] at this
    rw [mem_Rset]
    constructor
    · intro h
      apply hp0
      exact σ.injective (h.trans hσ.1.symm)
    · intro h
      apply hp1
      exact σ.injective (h.trans hσ.2.symm)⟩

noncomputable def σfun (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (τ : Equiv.Perm (Fin (2*(m-1)))) (q : Fin (2*m)) : Fin (2*m) :=
  if h0 : q.val = 0 then a
  else if h1 : q.val = 1 then b
  else ((κIso hm a b hab) (τ (qPos hm q (by
    have hqlt := q.isLt
    omega)))).val

lemma σfun_zero (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (τ : Equiv.Perm (Fin (2*(m-1)))) :
    σfun hm a b hab τ ⟨0, by omega⟩ = a := by
  simp [σfun]

lemma σfun_one (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (τ : Equiv.Perm (Fin (2*(m-1)))) :
    σfun hm a b hab τ ⟨1, by omega⟩ = b := by
  have h0 : (1 : ℕ) ≠ 0 := by norm_num
  simp [σfun, h0]

lemma σfun_rest (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (τ : Equiv.Perm (Fin (2*(m-1)))) (q : Fin (2*m)) (hq : 2 ≤ q.val) :
    σfun hm a b hab τ q = ((κIso hm a b hab) (τ (qPos hm q hq))).val := by
  have h0 : q.val ≠ 0 := by omega
  have h1 : q.val ≠ 1 := by omega
  simp [σfun, h0, h1]

lemma κ_τfun (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (σ : Equiv.Perm (Fin (2*m))) (hσ : σ ⟨0, by omega⟩ = a ∧ σ ⟨1, by omega⟩ = b)
    (x : Fin (2*(m-1))) :
    ((κIso hm a b hab) (τfun hm a b hab σ hσ x)).val = σ (pPos hm x) := by
  unfold τfun
  rw [OrderIso.apply_symm_apply]

lemma τinv_rest (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (σ : Equiv.Perm (Fin (2*m))) (hσ : σ ⟨0, by omega⟩ = a ∧ σ ⟨1, by omega⟩ = b)
    (x : Fin (2*(m-1))) :
    2 ≤ (σ.symm ((κIso hm a b hab x).val)).val := by
  by_contra hlt
  have hlt2 : (σ.symm ((κIso hm a b hab x).val)).val < 2 := by omega
  have hcases : (σ.symm ((κIso hm a b hab x).val)).val = 0 ∨
      (σ.symm ((κIso hm a b hab x).val)).val = 1 := by omega
  have hv := κIso_val_ne hm a b hab x
  rcases hcases with h0 | h1
  · apply hv.1
    have hq : σ.symm ((κIso hm a b hab x).val) = ⟨0, by omega⟩ := Fin.ext h0
    calc (κIso hm a b hab x).val = σ (σ.symm ((κIso hm a b hab x).val)) := (σ.apply_symm_apply _).symm
      _ = σ ⟨0, by omega⟩ := by rw [hq]
      _ = a := hσ.1
  · apply hv.2
    have hq : σ.symm ((κIso hm a b hab x).val) = ⟨1, by omega⟩ := Fin.ext h1
    calc (κIso hm a b hab x).val = σ (σ.symm ((κIso hm a b hab x).val)) := (σ.apply_symm_apply _).symm
      _ = σ ⟨1, by omega⟩ := by rw [hq]
      _ = b := hσ.2

noncomputable def τinv (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (σ : Equiv.Perm (Fin (2*m))) (hσ : σ ⟨0, by omega⟩ = a ∧ σ ⟨1, by omega⟩ = b)
    (x : Fin (2*(m-1))) : Fin (2*(m-1)) :=
  qPos hm (σ.symm ((κIso hm a b hab x).val)) (τinv_rest hm a b hab σ hσ x)

lemma τfun_τinv (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (σ : Equiv.Perm (Fin (2*m))) (hσ : σ ⟨0, by omega⟩ = a ∧ σ ⟨1, by omega⟩ = b)
    (x : Fin (2*(m-1))) :
    τfun hm a b hab σ hσ (τinv hm a b hab σ hσ x) = x := by
  simp [τfun, τinv, pPos_qPos]

lemma τinv_τfun (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (σ : Equiv.Perm (Fin (2*m))) (hσ : σ ⟨0, by omega⟩ = a ∧ σ ⟨1, by omega⟩ = b)
    (x : Fin (2*(m-1))) :
    τinv hm a b hab σ hσ (τfun hm a b hab σ hσ x) = x := by
  simp [τinv, κ_τfun, qPos_pPos]

noncomputable def τperm (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (σ : Equiv.Perm (Fin (2*m))) (hσ : σ ⟨0, by omega⟩ = a ∧ σ ⟨1, by omega⟩ = b) :
    Equiv.Perm (Fin (2*(m-1))) :=
  { toFun := τfun hm a b hab σ hσ
    invFun := τinv hm a b hab σ hσ
    left_inv := τinv_τfun hm a b hab σ hσ
    right_inv := τfun_τinv hm a b hab σ hσ }


lemma σfun_τfun (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (σ : Equiv.Perm (Fin (2*m))) (hσ : σ ⟨0, by omega⟩ = a ∧ σ ⟨1, by omega⟩ = b) :
    σfun hm a b hab (τperm hm a b hab σ hσ) = σ := by
  funext q
  by_cases h0 : q.val = 0
  · have hq : q = ⟨0, by omega⟩ := Fin.ext h0
    rw [hq, σfun_zero]
    exact hσ.1.symm
  · by_cases h1 : q.val = 1
    · have hq : q = ⟨1, by omega⟩ := Fin.ext h1
      rw [hq, σfun_one]
      exact hσ.2.symm
    · have hq : 2 ≤ q.val := by omega
      rw [σfun_rest hm a b hab _ q hq]
      dsimp [τperm]
      rw [κ_τfun hm a b hab σ hσ (qPos hm q hq)]
      rw [pPos_qPos hm q hq]


noncomputable def σinv (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (τ : Equiv.Perm (Fin (2*(m-1)))) (v : Fin (2*m)) : Fin (2*m) :=
  if h0 : v = a then ⟨0, by omega⟩
  else if h1 : v = b then ⟨1, by omega⟩
  else pPos hm (τ.symm ((κIso hm a b hab).symm ⟨v, by rw [mem_Rset]; exact ⟨h0, h1⟩⟩))

lemma σfun_σinv (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (τ : Equiv.Perm (Fin (2*(m-1)))) (v : Fin (2*m)) :
    σfun hm a b hab τ (σinv hm a b hab τ v) = v := by
  by_cases h0 : v = a
  · subst h0
    simp [σinv, σfun_zero]
  · by_cases h1 : v = b
    · subst h1
      simp [σinv, h0, σfun_one]
    · have hrest : 2 ≤ (pPos hm (τ.symm ((κIso hm a b hab).symm ⟨v, by rw [mem_Rset]; exact ⟨h0, h1⟩⟩))).val := by
        simp [pPos]
      rw [σinv, dif_neg h0, dif_neg h1]
      rw [σfun_rest hm a b hab τ _ hrest]
      rw [qPos_pPos]
      rw [τ.apply_symm_apply]
      have := OrderIso.apply_symm_apply (κIso hm a b hab) ⟨v, by rw [mem_Rset]; exact ⟨h0, h1⟩⟩
      exact congrArg Subtype.val this

lemma σinv_σfun (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (τ : Equiv.Perm (Fin (2*(m-1)))) (q : Fin (2*m)) :
    σinv hm a b hab τ (σfun hm a b hab τ q) = q := by
  by_cases h0 : q.val = 0
  · have hq : q = ⟨0, by omega⟩ := Fin.ext h0
    rw [hq, σfun_zero]
    simp [σinv]
  · by_cases h1 : q.val = 1
    · have hq : q = ⟨1, by omega⟩ := Fin.ext h1
      rw [hq, σfun_one]
      simp [σinv, hab.symm]
    · have hq : 2 ≤ q.val := by omega
      rw [σfun_rest hm a b hab τ q hq]
      have hκ := κIso_val_ne hm a b hab (τ (qPos hm q hq))
      rw [σinv, dif_neg hκ.1, dif_neg hκ.2]
      have hsub : (⟨((κIso hm a b hab) (τ (qPos hm q hq))).val, by
          rw [mem_Rset]; exact hκ⟩ : Rset a b) = (κIso hm a b hab) (τ (qPos hm q hq)) :=
        Subtype.ext rfl
      rw [hsub]
      rw [OrderIso.symm_apply_apply]
      rw [Equiv.symm_apply_apply]
      exact pPos_qPos hm q hq

noncomputable def σperm (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (τ : Equiv.Perm (Fin (2*(m-1)))) : Equiv.Perm (Fin (2*m)) :=
  { toFun := σfun hm a b hab τ
    invFun := σinv hm a b hab τ
    left_inv := σinv_σfun hm a b hab τ
    right_inv := σfun_σinv hm a b hab τ }

lemma σperm_zero (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (τ : Equiv.Perm (Fin (2*(m-1)))) :
    σperm hm a b hab τ ⟨0, by omega⟩ = a := σfun_zero hm a b hab τ

lemma σperm_one (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (τ : Equiv.Perm (Fin (2*(m-1)))) :
    σperm hm a b hab τ ⟨1, by omega⟩ = b := σfun_one hm a b hab τ

lemma τperm_σperm (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (τ : Equiv.Perm (Fin (2*(m-1)))) :
    τperm hm a b hab (σperm hm a b hab τ)
      ⟨σperm_zero hm a b hab τ, σperm_one hm a b hab τ⟩ = τ := by
  apply Equiv.ext
  intro x
  have hrest : 2 ≤ (pPos hm x).val := by simp [pPos]
  have hσ := σfun_rest hm a b hab τ (pPos hm x) hrest
  simp [τperm, τfun, σperm, hσ, qPos_pPos]

abbrev Fiber (hm : 1 ≤ m) (a b : Fin (2*m)) : Type :=
  {σ : Equiv.Perm (Fin (2*m)) // σ ⟨0, by omega⟩ = a ∧ σ ⟨1, by omega⟩ = b}

noncomputable def fiberEquiv (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b) :
    Fiber hm a b ≃ Equiv.Perm (Fin (2*(m-1))) :=
  { toFun := fun σ => τperm hm a b hab σ.1 σ.2
    invFun := fun τ => ⟨σperm hm a b hab τ, σperm_zero hm a b hab τ, σperm_one hm a b hab τ⟩
    left_inv := by
      intro σ
      apply Subtype.ext
      apply Equiv.ext
      intro q
      exact congrFun (σfun_τfun hm a b hab σ.1 σ.2) q
    right_inv := τperm_σperm hm a b hab }

lemma σperm_pPos (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (τ : Equiv.Perm (Fin (2*(m-1)))) (x : Fin (2*(m-1))) :
    σperm hm a b hab τ (pPos hm x) = ((κIso hm a b hab) (τ x)).val := by
  have hrest : 2 ≤ (pPos hm x).val := by simp [pPos]
  have h := σfun_rest hm a b hab τ (pPos hm x) hrest
  rw [qPos_pPos] at h
  exact h

lemma oZ_σperm_pPos (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (τ : Equiv.Perm (Fin (2*(m-1)))) (x y : Fin (2*(m-1))) :
    oZ (σperm hm a b hab τ) (pPos hm x) (pPos hm y) = oZ τ x y := by
  unfold oZ
  rw [σperm_pPos hm a b hab τ x, σperm_pPos hm a b hab τ y]
  by_cases h : τ x < τ y
  · have hlt := (OrderIso.lt_iff_lt (κIso hm a b hab)).mpr h
    simp [h, hlt]
  · have hnot : ¬ (κIso hm a b hab) (τ x) < (κIso hm a b hab) (τ y) := by
      intro hc
      exact h ((OrderIso.lt_iff_lt (κIso hm a b hab)).mp hc)
    simp [h, hnot]

lemma term_σperm (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b)
    (τ : Equiv.Perm (Fin (2*(m-1)))) :
    ((σperm hm a b hab τ).sign : ℤ) * ∏ k, Sfun (σperm hm a b hab τ (aPos k))
        (σperm hm a b hab τ (bPos k)) =
      (-(-1 : ℤ) ^ (a.val + b.val)) *
        ((τ.sign : ℤ) * ∏ k, Sfun (τ (aPos k)) (τ (bPos k))) := by
  rw [term_eq_Q (σperm hm a b hab τ)]
  rw [Q_product]
  have h01 : σperm hm a b hab τ ⟨0, by omega⟩ ≠ σperm hm a b hab τ ⟨1, by omega⟩ := by
    rw [σperm_zero, σperm_one]
    exact hab
  rw [cross_factor hm (σperm hm a b hab τ) h01]
  rw [σperm_zero, σperm_one]
  rw [RestQ_product hm (σperm hm a b hab τ)]
  have hrest : (∏ p' ∈ QPairs (m:=m-1), oZ (σperm hm a b hab τ) (pPos hm p'.1) (pPos hm p'.2)) =
      ∏ p' ∈ QPairs (m:=m-1), oZ τ p'.1 p'.2 := by
    apply Finset.prod_congr rfl
    intro p' hp'
    exact oZ_σperm_pPos hm a b hab τ p'.1 p'.2
  rw [hrest]
  rw [← term_eq_Q τ]

def Tfun {m : ℕ} (σ : Equiv.Perm (Fin (2*m))) : ℤ :=
  (σ.sign : ℤ) * ∏ k, Sfun (σ (aPos k)) (σ (bPos k))

def Nfun (m : ℕ) : ℤ := ∑ σ : Equiv.Perm (Fin (2*m)), Tfun σ

lemma fiber_sum (hm : 1 ≤ m) (a b : Fin (2*m)) (hab : a ≠ b) :
    ∑ σ ∈ (univ.filter (fun σ : Equiv.Perm (Fin (2*m)) =>
        σ ⟨0, by omega⟩ = a ∧ σ ⟨1, by omega⟩ = b)), Tfun σ =
      (-(-1 : ℤ) ^ (a.val + b.val)) * Nfun (m-1) := by
  classical
  letI : Fintype (Fiber hm a b) := Fintype.ofFinite _
  have hsub : (∑ σ ∈ (univ.filter (fun σ : Equiv.Perm (Fin (2*m)) =>
        σ ⟨0, by omega⟩ = a ∧ σ ⟨1, by omega⟩ = b)), Tfun σ) =
      ∑ σ : Fiber hm a b, Tfun σ.1 := by
    apply Finset.sum_subtype
    intro σ
    simp
  have hcomp := Equiv.sum_comp (fiberEquiv hm a b hab).symm (fun σ : Fiber hm a b => Tfun σ.1)
  have hterm : ∀ τ : Equiv.Perm (Fin (2*(m-1))),
      Tfun ((fiberEquiv hm a b hab).symm τ).1 =
        (-(-1 : ℤ) ^ (a.val + b.val)) * Tfun τ := by
    intro τ
    exact term_σperm hm a b hab τ
  rw [hsub, ← hcomp]
  calc ∑ τ : Equiv.Perm (Fin (2*(m-1))), Tfun ((fiberEquiv hm a b hab).symm τ).1
      = ∑ τ : Equiv.Perm (Fin (2*(m-1))), (-(-1 : ℤ) ^ (a.val + b.val)) * Tfun τ := by
        apply Finset.sum_congr rfl
        intro τ hτ
        exact hterm τ
    _ = (-(-1 : ℤ) ^ (a.val + b.val)) * ∑ τ : Equiv.Perm (Fin (2*(m-1))), Tfun τ := by
        rw [← Finset.mul_sum]

lemma sum_neg_one_pow_fin (hm : 1 ≤ m) :
    ∑ a : Fin (2*m), (-1 : ℤ) ^ a.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i) (2*m)]
  have hgeom := geom_sum_mul (-1 : ℤ) (2*m)
  have hpow : (-1 : ℤ) ^ (2*m) = 1 := by
    rw [pow_mul]
    simp
  rw [hpow] at hgeom
  have hsum : (∑ i ∈ Finset.range (2*m), (-1 : ℤ) ^ i) = 0 := by
    have h2 : (∑ i ∈ Finset.range (2*m), (-1 : ℤ) ^ i) * (-2 : ℤ) = 0 := by
      calc (∑ i ∈ Finset.range (2*m), (-1 : ℤ) ^ i) * (-2 : ℤ)
          = (∑ i ∈ Finset.range (2*m), (-1 : ℤ) ^ i) * ((-1 : ℤ) - 1) := by ring
        _ = 1 - 1 := hgeom
        _ = 0 := by norm_num
    exact (mul_eq_zero.mp h2).resolve_right (by norm_num)
  exact hsum

def Cfun {m : ℕ} (ab : Fin (2*m) × Fin (2*m)) : ℤ := -(-1 : ℤ) ^ (ab.1.val + ab.2.val)

lemma sum_C_univ (hm : 1 ≤ m) :
    ∑ ab : Fin (2*m) × Fin (2*m), Cfun ab = 0 := by
  rw [Fintype.sum_prod_type]
  have h : ∀ a b : Fin (2*m), Cfun (a, b) = - ((-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val) := by
    intro a b
    rw [Cfun, ← pow_add]
  simp_rw [h]
  simp_rw [Finset.sum_neg_distrib]
  rw [← Fintype.sum_mul_sum, sum_neg_one_pow_fin hm, zero_mul, neg_zero]

lemma sum_C_diag :
    ∑ a : Fin (2*m), Cfun (a, a) = - (2*m : ℤ) := by
  have h : ∀ a : Fin (2*m), Cfun (a, a) = -1 := by
    intro a
    have haa : a.val + a.val = 2 * a.val := by omega
    rw [Cfun, haa, pow_mul]
    simp
  rw [Finset.sum_congr rfl (fun a _ => h a)]
  simp

lemma sum_C_off (hm : 1 ≤ m) :
    ∑ ab ∈ (univ.filter (fun ab : Fin (2*m) × Fin (2*m) => ab.1 ≠ ab.2)), Cfun ab = 2*m := by
  have hsplit := Finset.sum_filter_add_sum_filter_not univ
    (fun ab : Fin (2*m) × Fin (2*m) => ab.1 ≠ ab.2) Cfun
  rw [sum_C_univ hm] at hsplit
  have hfilter : (univ.filter (fun ab : Fin (2*m) × Fin (2*m) => ¬ ab.1 ≠ ab.2)) =
      univ.image (fun a : Fin (2*m) => (a, a)) := by
    ext ab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      have hab := not_ne_iff.mp h
      exact ⟨ab.1, Prod.ext rfl hab⟩
    · rintro ⟨a, rfl⟩
      simp
  have hdiag : ∑ ab ∈ (univ.filter (fun ab : Fin (2*m) × Fin (2*m) => ¬ ab.1 ≠ ab.2)), Cfun ab =
      ∑ a : Fin (2*m), Cfun (a, a) := by
    rw [hfilter, Finset.sum_image]
    intro x hx y hy hxy
    exact congrArg Prod.fst hxy
  rw [hdiag, sum_C_diag] at hsplit
  linarith

def gfun (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (2*m))) : Fin (2*m) × Fin (2*m) :=
  (σ ⟨0, by omega⟩, σ ⟨1, by omega⟩)

set_option maxHeartbeats 1000000 in
lemma N_recurrence (hm : 1 ≤ m) :
    Nfun m = (2*m : ℤ) * Nfun (m-1) := by
  classical
  unfold Nfun
  have hfib := Finset.sum_fiberwise (univ : Finset (Equiv.Perm (Fin (2*m)))) (gfun hm) Tfun
  rw [← hfib]
  let D := univ.filter (fun ab : Fin (2*m) × Fin (2*m) => ab.1 ≠ ab.2)
  have hD : (∑ ab ∈ D, ∑ σ ∈ univ with gfun hm σ = ab, Tfun σ) =
      ∑ ab : Fin (2*m) × Fin (2*m), ∑ σ ∈ univ with gfun hm σ = ab, Tfun σ := by
    apply Finset.sum_subset (Finset.subset_univ D)
    intro ab _ habD
    have hab : ab.1 = ab.2 := not_ne_iff.mp (by simpa [D] using habD)
    apply Finset.sum_eq_zero
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have h1 := congrArg Prod.fst hσ
    have h2 := congrArg Prod.snd hσ
    have h01 : σ ⟨0, by omega⟩ = σ ⟨1, by omega⟩ := by
      exact h1.trans (hab.trans h2.symm)
    have hinj := σ.injective h01
    have hval := congrArg Fin.val hinj
    simp at hval
  rw [← hD]
  have hfiber : ∀ ab ∈ D, (∑ σ ∈ univ with gfun hm σ = ab, Tfun σ) =
      Cfun ab * Nfun (m-1) := by
    intro ab habD
    have hab : ab.1 ≠ ab.2 := by simpa [D] using habD
    have hfilter : (univ.filter (fun σ : Equiv.Perm (Fin (2*m)) => gfun hm σ = ab)) =
        univ.filter (fun σ : Equiv.Perm (Fin (2*m)) =>
          σ ⟨0, by omega⟩ = ab.1 ∧ σ ⟨1, by omega⟩ = ab.2) := by
      ext σ
      simp [gfun, Prod.ext_iff]
    rw [hfilter]
    exact fiber_sum hm ab.1 ab.2 hab
  calc ∑ ab ∈ D, ∑ σ ∈ univ with gfun hm σ = ab, Tfun σ
      = ∑ ab ∈ D, Cfun ab * Nfun (m-1) := by
        apply Finset.sum_congr rfl
        intro ab habD
        exact hfiber ab habD
    _ = (∑ ab ∈ D, Cfun ab) * Nfun (m-1) := by rw [← Finset.sum_mul]
    _ = (2*m : ℤ) * Nfun (m-1) := by rw [sum_C_off hm]

lemma N_eq_factorial (m : ℕ) :
    Nfun m = (2 : ℤ) ^ m * (Nat.factorial m : ℤ) := by
  induction m with
  | zero =>
    unfold Nfun Tfun
    simp only [Nat.mul_zero]
    rw [Fintype.sum_unique]
    have hdef : (default : Equiv.Perm (Fin 0)) = Equiv.refl _ := Unique.eq_default _
    rw [hdef, Equiv.Perm.sign_refl]
    simp
  | succ k ih =>
    have h := N_recurrence (m := k + 1) (by omega)
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub] at h
    rw [h, ih]
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    ring

end Recurrence

lemma pfaffian_standard {m : ℕ} :
    pfaffian (Matrix.of fun i j : Fin (2 * m) =>
      if i < j then (1 : ℝ) else if i = j then 0 else -1) = 1 := by
  have hnum : (∑ σ : Equiv.Perm (Fin (2 * m)),
      (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) *
        (∏ k : Fin m,
          (Matrix.of fun i j : Fin (2 * m) =>
            if i < j then (1 : ℝ) else if i = j then 0 else -1)
            (σ ⟨2 * k.val, by have hk := k.isLt; omega⟩)
            (σ ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩))) = (Nfun m : ℝ) := by
    rw [Nfun, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [Tfun]
    push_cast
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    simp only [Matrix.of_apply]
    unfold Sfun aPos bPos
    split_ifs <;> simp
  unfold pfaffian
  rw [hnum, N_eq_factorial]
  push_cast
  exact div_self (by positivity)

lemma pfaffian_sign_matrix {m : ℕ} (x : Fin (2 * m) → ℝ) :
    pfaffian (Matrix.of fun i j : Fin (2 * m) => Real.sign (x i - x j)) =
      ∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, Real.sign (x i - x j) := by
  classical
  by_cases hinj : Function.Injective x
  · let σ : Equiv.Perm (Fin (2 * m)) := Tuple.sort (fun i => OrderDual.toDual (x i))
    have hanti : Antitone (x ∘ σ) := by
      have := Tuple.monotone_sort (fun i => OrderDual.toDual (x i))
      intro a b hab
      exact this hab
    have hstrict : StrictAnti (x ∘ σ) := by
      intro a b hab
      have hle := hanti (le_of_lt hab)
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        exact (ne_of_lt hab) (σ.injective (hinj heq.symm))
    have hsub : (Matrix.of fun i j : Fin (2 * m) => Real.sign ((x ∘ σ) i - (x ∘ σ) j)) =
        (Matrix.of fun i j : Fin (2 * m) => Real.sign (x i - x j)).submatrix σ σ := by
      ext a b
      rfl
    have hstd : (Matrix.of fun i j : Fin (2 * m) => Real.sign ((x ∘ σ) i - (x ∘ σ) j)) =
        Matrix.of (fun i j : Fin (2 * m) => if i < j then (1 : ℝ) else if i = j then 0 else -1) := by
      ext a b
      simp only [Matrix.of_apply]
      by_cases hlt : a < b
      · have h := hstrict hlt
        rw [if_pos hlt]
        exact Real.sign_of_pos (sub_pos.mpr h)
      · by_cases heq : a = b
        · subst heq
          simp
        · have hgt : b < a := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
          have h := hstrict hgt
          rw [if_neg hlt, if_neg heq]
          exact Real.sign_of_neg (sub_neg.mpr h)
    have hcov := pfaffian_submatrix
      (Matrix.of fun i j : Fin (2 * m) => Real.sign (x i - x j)) σ
    rw [← hsub, hstd, pfaffian_standard] at hcov
    have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hPf : pfaffian (Matrix.of fun i j : Fin (2 * m) => Real.sign (x i - x j)) =
        (Equiv.Perm.sign σ : ℝ) := by
      have h2 := congrArg (fun z => (Equiv.Perm.sign σ : ℝ) * z) hcov
      simp only [mul_one] at h2
      rw [← mul_assoc, hsign, one_mul] at h2
      exact h2.symm
    have hprod : (∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, Real.sign (x i - x j)) =
        (Equiv.Perm.sign σ : ℝ) := by
      let τ := σ.symm
      have hτ : ∀ i j : Fin (2 * m), i < j →
          Real.sign (x i - x j) = (if τ i < τ j then (1 : ℝ) else -1) := by
        intro i j hij
        have hxi : x i = (x ∘ σ) (τ i) := by simp [τ]
        have hxj : x j = (x ∘ σ) (τ j) := by simp [τ]
        rw [hxi, hxj]
        rcases lt_trichotomy (τ i) (τ j) with h | h | h
        · have hs := hstrict h
          rw [if_pos h]
          exact Real.sign_of_pos (sub_pos.mpr hs)
        · exfalso
          apply ne_of_lt hij
          have := congrArg σ h
          simpa [τ] using this
        · have hs := hstrict h
          rw [if_neg (not_lt_of_gt h)]
          exact Real.sign_of_neg (sub_neg.mpr hs)
      have hcast : ((Equiv.Perm.sign τ : ℤ) : ℝ) =
          ∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, (if τ i < τ j then (1 : ℝ) else -1) := by
        have hsign_eq := Equiv.Perm.sign_eq_prod_prod_Ioi τ
        have := congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) hsign_eq
        simpa [Units.coe_prod, Int.cast_prod, apply_ite] using this
      calc
        (∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, Real.sign (x i - x j)) =
            ∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, (if τ i < τ j then (1 : ℝ) else -1) := by
              apply Finset.prod_congr rfl
              intro i hi
              apply Finset.prod_congr rfl
              intro j hj
              exact hτ i j (Finset.mem_Ioi.mp hj)
        _ = ((Equiv.Perm.sign τ : ℤ) : ℝ) := hcast.symm
        _ = (Equiv.Perm.sign σ : ℝ) := by simp [τ]
    rw [hPf, hprod]
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hinj
    have hswap : (Matrix.of fun a b : Fin (2 * m) => Real.sign (x a - x b)).submatrix
        (Equiv.swap i j) (Equiv.swap i j) =
        Matrix.of fun a b : Fin (2 * m) => Real.sign (x a - x b) := by
      have hcomp : x ∘ Equiv.swap i j = x := by
        funext k
        by_cases hki : k = i
        · subst hki
          simp [Equiv.swap_apply_left, hij]
        · by_cases hkj : k = j
          · subst hkj
            simp [Equiv.swap_apply_right, hij]
          · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.of_apply]
      have ha := congrFun hcomp a
      have hb := congrFun hcomp b
      simp only [Function.comp_apply] at ha hb
      rw [ha, hb]
    have hcov := pfaffian_submatrix
      (Matrix.of fun a b : Fin (2 * m) => Real.sign (x a - x b)) (Equiv.swap i j)
    rw [hswap, Equiv.Perm.sign_swap hne] at hcov
    have hPf : pfaffian (Matrix.of fun a b : Fin (2 * m) => Real.sign (x a - x b)) = 0 := by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hcov
      linarith
    have hprod : (∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, Real.sign (x i - x j)) = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · apply Finset.prod_eq_zero (Finset.mem_univ i)
        apply Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt)
        simp [hij]
      · apply Finset.prod_eq_zero (Finset.mem_univ j)
        apply Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt)
        simp [hij]
    rw [hPf, hprod]


lemma measurePreserving_curry_pi {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α]
    (μ : ι × κ → Measure α) [∀ p, SigmaFinite (μ p)] :
    MeasurePreserving (MeasurableEquiv.curry ι κ α)
      (Measure.pi μ) (Measure.pi fun i => Measure.pi fun j => μ (i, j)) := by
  refine ⟨(MeasurableEquiv.curry ι κ α).measurable, ?_⟩
  have h : Measure.pi μ = (Measure.pi fun i => Measure.pi fun j => μ (i, j)).map
      (MeasurableEquiv.curry ι κ α).symm := by
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply (MeasurableEquiv.curry ι κ α).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (MeasurableEquiv.curry ι κ α).symm ⁻¹' (Set.pi Set.univ s) =
        Set.pi Set.univ (fun i => Set.pi Set.univ (fun j => s (i, j))) := by
      ext f
      simp [Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    rw [← Finset.univ_product_univ, Finset.prod_product]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Measure.pi_pi]
  rw [h, Measure.map_map (MeasurableEquiv.curry ι κ α).measurable (MeasurableEquiv.curry ι κ α).symm.measurable]
  have hcomp : (MeasurableEquiv.curry ι κ α) ∘ (MeasurableEquiv.curry ι κ α).symm = id := by
    ext f
    simp
  rw [hcomp, Measure.map_id]

def pairConsec (m : ℕ) : Fin m × Fin 2 ≃ Fin (2 * m) :=
  (finProdFinEquiv (m := m) (n := 2)).trans (finCongr (Nat.mul_comm m 2))

def pairProductEquiv {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) :
    ((k : Fin m) → (Fin 2 → ℝ)) ≃ᵐ (Fin (2 * m) → ℝ) :=
  (MeasurableEquiv.curry (Fin m) (Fin 2) ℝ).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) ((pairConsec m).trans σ))

lemma measurePreserving_pairProduct {m : ℕ} {μ : Fin (2 * m) → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    (σ : Equiv.Perm (Fin (2 * m))) :
    MeasurePreserving (pairProductEquiv σ)
      (Measure.pi fun k => Measure.pi fun r => μ (σ (pairConsec m (k, r)))) (Measure.pi μ) := by
  let eσ : Fin m × Fin 2 ≃ Fin (2 * m) := (pairConsec m).trans σ
  have hcurry := (measurePreserving_curry_pi (fun p => μ (eσ p))).symm
  have hpi := measurePreserving_piCongrLeft (α := fun _ => ℝ) μ eσ
  exact hcurry.trans hpi

lemma pairProductEquiv_apply {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (y : (k : Fin m) → (Fin 2 → ℝ)) (k : Fin m) (r : Fin 2) :
    pairProductEquiv σ y (σ (pairConsec m (k, r))) = y k r := by
  have h1 : σ (pairConsec m (k, r)) = ((pairConsec m).trans σ) (k, r) := rfl
  rw [h1]
  have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) ((pairConsec m).trans σ)
    ((MeasurableEquiv.curry (Fin m) (Fin 2) ℝ).symm y) (k, r)
  simpa [pairProductEquiv] using this

lemma pairConsec_zero {m : ℕ} (k : Fin m) :
    pairConsec m (k, 0) = ⟨2 * k.val, by have hk := k.isLt; omega⟩ := by
  apply Fin.ext
  simp [pairConsec, finProdFinEquiv]

lemma pairConsec_one {m : ℕ} (k : Fin m) :
    pairConsec m (k, 1) = ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩ := by
  apply Fin.ext
  dsimp [pairConsec, finProdFinEquiv]
  omega

lemma pairMeasure_eq {m : ℕ} {μ : Fin (2 * m) → Measure ℝ} (σ : Equiv.Perm (Fin (2 * m)))
    (k : Fin m) :
    (Measure.pi fun r : Fin 2 => μ (σ (pairConsec m (k, r)))) =
      Measure.pi (fun r : Fin 2 =>
        μ (if r = 0 then σ ⟨2 * k.val, by have hk := k.isLt; omega⟩
            else σ ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩)) := by
  congr 1
  funext r
  fin_cases r
  · simp [pairConsec_zero]
  · simp [pairConsec_one]

lemma integrable_pair_product {m : ℕ} {μ : Fin (2 * m) → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    (σ : Equiv.Perm (Fin (2 * m))) (F : Fin m → (Fin 2 → ℝ) → ℝ)
    (hF : ∀ k, Integrable (F k) (Measure.pi fun r => μ (σ (pairConsec m (k, r))))) :
    Integrable (fun x : Fin (2 * m) → ℝ => ∏ k : Fin m,
        F k (fun r => x (σ (pairConsec m (k, r))))) (Measure.pi μ) := by
  have he := measurePreserving_pairProduct (μ := μ) σ
  have h := Integrable.fintype_prod (fun k => hF k)
  have hcomp : (fun x : Fin (2 * m) → ℝ => ∏ k : Fin m,
        F k (fun r => x (σ (pairConsec m (k, r))))) ∘ pairProductEquiv σ =
      fun y => ∏ k : Fin m, F k (y k) := by
    funext y
    simp only [Function.comp_apply]
    apply Finset.prod_congr rfl
    intro k hk
    apply congrArg (F k)
    funext r
    exact pairProductEquiv_apply σ y k r
  rw [← hcomp] at h
  exact (he.integrable_comp_emb (pairProductEquiv σ).measurableEmbedding).mp h

lemma integral_pair_product {m : ℕ} {μ : Fin (2 * m) → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    (σ : Equiv.Perm (Fin (2 * m))) (F : Fin m → (Fin 2 → ℝ) → ℝ) :
    ∫ x : Fin (2 * m) → ℝ, ∏ k : Fin m,
        F k (fun r => x (σ (pairConsec m (k, r)))) ∂(Measure.pi μ)
      = ∏ k : Fin m, ∫ y : Fin 2 → ℝ, F k y
          ∂(Measure.pi (fun r => μ (σ (pairConsec m (k, r))))) := by
  have he := measurePreserving_pairProduct (μ := μ) σ
  have hcomp := he.integral_comp' (g := fun x : Fin (2 * m) → ℝ => ∏ k : Fin m,
        F k (fun r => x (σ (pairConsec m (k, r)))))
  rw [← hcomp]
  have hF : (fun y : (k : Fin m) → (Fin 2 → ℝ) => (fun x : Fin (2 * m) → ℝ => ∏ k : Fin m,
        F k (fun r => x (σ (pairConsec m (k, r))))) (pairProductEquiv σ y)) =
      fun y => ∏ k : Fin m, F k (y k) := by
    funext y
    apply Finset.prod_congr rfl
    intro k hk
    apply congrArg (F k)
    funext r
    exact pairProductEquiv_apply σ y k r
  rw [hF]
  exact MeasureTheory.integral_fintype_prod_eq_prod (fun k => F k)

lemma pairProduct_term {m : ℕ} (F : Fin (2 * m) → Fin (2 * m) → ℝ → ℝ → ℝ)
    (σ : Equiv.Perm (Fin (2 * m))) (x : Fin (2 * m) → ℝ) :
    (∏ k : Fin m,
        Matrix.of (fun i j => F i j (x i) (x j))
          (σ ⟨2 * k.val, by have hk := k.isLt; omega⟩)
          (σ ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩)) =
      ∏ k : Fin m,
        (fun y : Fin 2 → ℝ => F (σ ⟨2 * k.val, by have hk := k.isLt; omega⟩)
            (σ ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩) (y 0) (y 1))
          (fun r => x (σ (pairConsec m (k, r)))) := by
  apply Finset.prod_congr rfl
  intro k hk
  dsimp only [Matrix.of_apply]
  rw [pairConsec_zero, pairConsec_one]

lemma integral_pfaffian {m : ℕ} {μ : Fin (2 * m) → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    (F : Fin (2 * m) → Fin (2 * m) → ℝ → ℝ → ℝ)
    (hF : ∀ i j, Integrable (fun y : Fin 2 → ℝ => F i j (y 0) (y 1))
      (Measure.pi fun r : Fin 2 => μ (if r = 0 then i else j))) :
    ∫ x : Fin (2 * m) → ℝ, pfaffian (Matrix.of fun i j => F i j (x i) (x j)) ∂(Measure.pi μ) =
      pfaffian (Matrix.of fun i j => ∫ y : Fin 2 → ℝ, F i j (y 0) (y 1)
        ∂(Measure.pi fun r : Fin 2 => μ (if r = 0 then i else j))) := by
  classical
  unfold pfaffian
  rw [integral_div]
  congr 1
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro σ hσ
    rw [integral_const_mul]
    congr 1
    simp only [Matrix.of_apply]
    have hpp := integral_pair_product (μ := μ) σ (fun k (y : Fin 2 → ℝ) =>
      F (σ ⟨2 * k.val, by have hk := k.isLt; omega⟩)
        (σ ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩) (y 0) (y 1))
    trans (∏ k : Fin m, ∫ y : Fin 2 → ℝ,
        F (σ ⟨2 * k.val, by have hk := k.isLt; omega⟩)
          (σ ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩) (y 0) (y 1)
        ∂(Measure.pi fun r => μ (σ (pairConsec m (k, r)))))
    · rw [← hpp]
      apply integral_congr_ae
      filter_upwards with x
      apply Finset.prod_congr rfl
      intro k hk
      simp only [pairConsec_zero, pairConsec_one]
    · apply Finset.prod_congr rfl
      intro k hk
      rw [pairMeasure_eq]
  · intro σ hσ
    apply Integrable.const_mul
    simp only [Matrix.of_apply]
    have hint := integrable_pair_product (μ := μ) σ (fun k (y : Fin 2 → ℝ) =>
      F (σ ⟨2 * k.val, by have hk := k.isLt; omega⟩)
        (σ ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩) (y 0) (y 1)) (fun k => by
      rw [pairMeasure_eq]
      exact hF _ _)
    apply hint.congr
    filter_upwards with x
    apply Finset.prod_congr rfl
    intro k hk
    simp only [pairConsec_zero, pairConsec_one]

noncomputable def pairF (u v : ℝ) : ℝ := if 0 ≤ u ∧ 0 ≤ v then Real.sign (u - v) else 0

lemma measurable_sign_real : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

lemma measurable_pairF : Measurable (fun y : Fin 2 → ℝ => pairF (y 0) (y 1)) := by
  unfold pairF
  apply Measurable.ite
  · exact MeasurableSet.inter ((measurable_pi_apply 0) measurableSet_Ici)
      ((measurable_pi_apply 1) measurableSet_Ici)
  · exact measurable_sign_real.comp ((measurable_pi_apply 0).sub (measurable_pi_apply 1))
  · exact measurable_const

lemma abs_pairF_le_one (u v : ℝ) : |pairF u v| ≤ 1 := by
  unfold pairF
  by_cases h : 0 ≤ u ∧ 0 ≤ v
  · rw [if_pos h]
    rcases Real.sign_apply_eq (u - v) with hs | hs | hs <;> simp [hs]
  · rw [if_neg h]
    simp

lemma integrable_pairF_pairMeasure {m : ℕ} {μ : Fin (2 * m) → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (i j : Fin (2 * m)) :
    Integrable (fun y : Fin 2 → ℝ => pairF (y 0) (y 1))
      (Measure.pi fun r : Fin 2 => μ (if r = 0 then i else j)) := by
  apply Integrable.of_bound measurable_pairF.aestronglyMeasurable 1
  filter_upwards with y
  simpa using abs_pairF_le_one (y 0) (y 1)

lemma exists_pair_slot {m : ℕ} (a : Fin (2 * m)) :
    ∃ p : Fin m, a = ⟨2 * p.val, by have hk := p.isLt; omega⟩ ∨
      a = ⟨2 * p.val + 1, by have hk := p.isLt; omega⟩ := by
  refine ⟨⟨a.val / 2, by have ha := a.isLt; omega⟩, ?_⟩
  have ha := a.isLt
  have hmod : a.val % 2 = 0 ∨ a.val % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  have hdiv := Nat.div_add_mod a.val 2
  rcases hmod with h | h
  · left
    apply Fin.ext
    simp
    omega
  · right
    apply Fin.ext
    simp
    omega

lemma pfaffian_pairF {m : ℕ} (x : Fin (2 * m) → ℝ) :
    pfaffian (Matrix.of fun i j => pairF (x i) (x j)) =
      if ∀ i, 0 ≤ x i then ∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, Real.sign (x i - x j) else 0 := by
  classical
  by_cases hall : ∀ i, 0 ≤ x i
  · rw [if_pos hall]
    have hmat : (Matrix.of fun i j => pairF (x i) (x j)) =
        Matrix.of fun i j => Real.sign (x i - x j) := by
      ext i j
      simp [pairF, hall i, hall j]
    rw [hmat]
    exact pfaffian_sign_matrix x
  · rw [if_neg hall]
    push_neg at hall
    obtain ⟨k, hk⟩ := hall
    have hzero : ∀ σ : Equiv.Perm (Fin (2 * m)),
        (∏ p : Fin m, (Matrix.of fun i j => pairF (x i) (x j))
          (σ ⟨2 * p.val, by have hk' := p.isLt; omega⟩)
          (σ ⟨2 * p.val + 1, by have hk' := p.isLt; omega⟩)) = 0 := by
      intro σ
      obtain ⟨p, hp⟩ := exists_pair_slot (σ.symm k)
      apply Finset.prod_eq_zero (Finset.mem_univ p)
      rcases hp with hp | hp
      · have h0 : σ ⟨2 * p.val, by have hk' := p.isLt; omega⟩ = k := by
          have := congrArg σ hp
          simpa using this.symm
        simp [Matrix.of_apply, h0, pairF, hk]
      · have h1 : σ ⟨2 * p.val + 1, by have hk' := p.isLt; omega⟩ = k := by
          have := congrArg σ hp
          simpa using this.symm
        simp [Matrix.of_apply, h1, pairF, hk]
    unfold pfaffian
    apply div_eq_zero_iff.mpr
    left
    apply Finset.sum_eq_zero
    intro σ hσ
    rw [hzero σ, mul_zero]

lemma integral_pfaffian_pairF {m : ℕ} {μ : Fin (2 * m) → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] :
    ∫ x : Fin (2 * m) → ℝ, pfaffian (Matrix.of fun i j => pairF (x i) (x j)) ∂(Measure.pi μ) =
      pfaffian (Matrix.of fun i j => ∫ y : Fin 2 → ℝ, pairF (y 0) (y 1)
        ∂(Measure.pi fun r : Fin 2 => μ (if r = 0 then i else j))) :=
  integral_pfaffian (fun i j u v => pairF u v) (fun i j => integrable_pairF_pairMeasure i j)


lemma prod_diagonal_null {μ ν : Measure ℝ} [SFinite ν] [NullSingletonClass ν] :
    (μ.prod ν) {xy : ℝ × ℝ | xy.1 = xy.2} = 0 := by
  have hdiag : MeasurableSet {xy : ℝ × ℝ | xy.1 = xy.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.prod_apply hdiag]
  have hsec : ∀ x : ℝ, (Prod.mk x ⁻¹' {xy : ℝ × ℝ | xy.1 = xy.2}) = {x} := by
    intro x
    ext y
    simp
  simp [hsec]

lemma pairMeasure_integral_eq_prod {m : ℕ} {μ : Fin (2 * m) → Measure ℝ}
    [∀ i, SigmaFinite (μ i)] (i j : Fin (2 * m)) :
    ∫ y : Fin 2 → ℝ, pairF (y 0) (y 1)
        ∂(Measure.pi fun r : Fin 2 => μ (if r = 0 then i else j)) =
      ∫ xy : ℝ × ℝ, pairF xy.1 xy.2 ∂((μ i).prod (μ j)) := by
  have hmp := measurePreserving_piFinTwo (fun r : Fin 2 => μ (if r = 0 then i else j))
  have hmap : (μ (if (0 : Fin 2) = 0 then i else j)).prod (μ (if (1 : Fin 2) = 0 then i else j)) =
      (μ i).prod (μ j) := by
    simp
  have := hmp.integral_comp' (g := fun xy : ℝ × ℝ => pairF xy.1 xy.2)
  rw [hmap] at this
  exact this

lemma pairF_eq_indicator (xy : ℝ × ℝ) :
    pairF xy.1 xy.2 =
      ({xy : ℝ × ℝ | 0 ≤ xy.2 ∧ xy.2 ≤ xy.1} \ {xy : ℝ × ℝ | xy.1 = xy.2}).indicator
        (1 : ℝ × ℝ → ℝ) xy -
      ({xy : ℝ × ℝ | 0 ≤ xy.1 ∧ xy.1 ≤ xy.2} \ {xy : ℝ × ℝ | xy.1 = xy.2}).indicator
        (1 : ℝ × ℝ → ℝ) xy := by
  by_cases h1 : 0 ≤ xy.1 ∧ 0 ≤ xy.2
  · by_cases hlt : xy.1 < xy.2
    · have hmem2 : xy ∈ {xy : ℝ × ℝ | 0 ≤ xy.1 ∧ xy.1 ≤ xy.2} \ {xy : ℝ × ℝ | xy.1 = xy.2} :=
        ⟨⟨h1.1, le_of_lt hlt⟩, ne_of_lt hlt⟩
      have hnot1 : xy ∉ {xy : ℝ × ℝ | 0 ≤ xy.2 ∧ xy.2 ≤ xy.1} \ {xy : ℝ × ℝ | xy.1 = xy.2} := by
        rintro ⟨hs1, _⟩
        exact not_le.mpr hlt hs1.2
      rw [pairF, if_pos h1, Real.sign_of_neg (sub_neg.mpr hlt),
        Set.indicator_of_notMem hnot1, Set.indicator_of_mem hmem2]
      norm_num
    · have hle : xy.2 ≤ xy.1 := le_of_not_gt hlt
      by_cases heq : xy.1 = xy.2
      · have hnot1 : xy ∉ {xy : ℝ × ℝ | 0 ≤ xy.2 ∧ xy.2 ≤ xy.1} \ {xy : ℝ × ℝ | xy.1 = xy.2} := by
          rintro ⟨_, hd⟩
          exact hd heq
        have hnot2 : xy ∉ {xy : ℝ × ℝ | 0 ≤ xy.1 ∧ xy.1 ≤ xy.2} \ {xy : ℝ × ℝ | xy.1 = xy.2} := by
          rintro ⟨_, hd⟩
          exact hd heq
        rw [pairF, if_pos h1, show xy.1 - xy.2 = 0 by rw [heq, sub_self], Real.sign_zero,
          Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
        norm_num
      · have hlt' : xy.2 < xy.1 := lt_of_le_of_ne hle (Ne.symm heq)
        have hmem1 : xy ∈ {xy : ℝ × ℝ | 0 ≤ xy.2 ∧ xy.2 ≤ xy.1} \ {xy : ℝ × ℝ | xy.1 = xy.2} :=
          ⟨⟨h1.2, hle⟩, heq⟩
        have hnot2 : xy ∉ {xy : ℝ × ℝ | 0 ≤ xy.1 ∧ xy.1 ≤ xy.2} \ {xy : ℝ × ℝ | xy.1 = xy.2} := by
          rintro ⟨hs2, _⟩
          exact heq (le_antisymm hs2.2 hle)
        rw [pairF, if_pos h1, Real.sign_of_pos (sub_pos.mpr hlt'),
          Set.indicator_of_mem hmem1, Set.indicator_of_notMem hnot2]
        norm_num
  · have hnot1 : xy ∉ {xy : ℝ × ℝ | 0 ≤ xy.2 ∧ xy.2 ≤ xy.1} \ {xy : ℝ × ℝ | xy.1 = xy.2} := by
      rintro ⟨hs1, _⟩
      exact h1 ⟨le_trans hs1.1 hs1.2, hs1.1⟩
    have hnot2 : xy ∉ {xy : ℝ × ℝ | 0 ≤ xy.1 ∧ xy.1 ≤ xy.2} \ {xy : ℝ × ℝ | xy.1 = xy.2} := by
      rintro ⟨hs2, _⟩
      exact h1 ⟨hs2.1, le_trans hs2.1 hs2.2⟩
    rw [pairF, if_neg h1, Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
    norm_num

lemma pairF_prod_gaussian (a b : ℝ) :
    ∫ xy : ℝ × ℝ, pairF xy.1 xy.2 ∂((gaussian a).prod (gaussian b)) =
      orderedProbability a b - orderedProbability b a := by
  classical
  haveI : IsProbabilityMeasure (gaussian a) := by unfold gaussian; infer_instance
  haveI : IsProbabilityMeasure (gaussian b) := by unfold gaussian; infer_instance
  haveI : NullSingletonClass (gaussian b) := by
    unfold gaussian
    exact ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num)
  have hdiag : (gaussian a).prod (gaussian b) {xy : ℝ × ℝ | xy.1 = xy.2} = 0 :=
    prod_diagonal_null
  have hdiagreal : ((gaussian a).prod (gaussian b)).real {xy : ℝ × ℝ | xy.1 = xy.2} = 0 := by
    simp [Measure.real, hdiag]
  have hS1 : MeasurableSet {xy : ℝ × ℝ | 0 ≤ xy.2 ∧ xy.2 ≤ xy.1} :=
    MeasurableSet.inter (measurableSet_le measurable_const measurable_snd)
      (measurableSet_le measurable_snd measurable_fst)
  have hS2 : MeasurableSet {xy : ℝ × ℝ | 0 ≤ xy.1 ∧ xy.1 ≤ xy.2} :=
    MeasurableSet.inter (measurableSet_le measurable_const measurable_fst)
      (measurableSet_le measurable_fst measurable_snd)
  have hD : MeasurableSet {xy : ℝ × ℝ | xy.1 = xy.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hind : (fun xy : ℝ × ℝ => pairF xy.1 xy.2) =
      fun xy => ({xy : ℝ × ℝ | 0 ≤ xy.2 ∧ xy.2 ≤ xy.1} \ {xy : ℝ × ℝ | xy.1 = xy.2}).indicator
          (1 : ℝ × ℝ → ℝ) xy -
        ({xy : ℝ × ℝ | 0 ≤ xy.1 ∧ xy.1 ≤ xy.2} \ {xy : ℝ × ℝ | xy.1 = xy.2}).indicator
          (1 : ℝ × ℝ → ℝ) xy := funext pairF_eq_indicator
  rw [hind]
  have hI1 : Integrable (fun xy : ℝ × ℝ =>
      ({xy : ℝ × ℝ | 0 ≤ xy.2 ∧ xy.2 ≤ xy.1} \ {xy : ℝ × ℝ | xy.1 = xy.2}).indicator
        (1 : ℝ × ℝ → ℝ) xy) ((gaussian a).prod (gaussian b)) := by
    apply Integrable.indicator _ (hS1.diff hD)
    exact integrable_const 1
  have hI2 : Integrable (fun xy : ℝ × ℝ =>
      ({xy : ℝ × ℝ | 0 ≤ xy.1 ∧ xy.1 ≤ xy.2} \ {xy : ℝ × ℝ | xy.1 = xy.2}).indicator
        (1 : ℝ × ℝ → ℝ) xy) ((gaussian a).prod (gaussian b)) := by
    apply Integrable.indicator _ (hS2.diff hD)
    exact integrable_const 1
  rw [integral_sub hI1 hI2, integral_indicator_one (hS1.diff hD), integral_indicator_one (hS2.diff hD)]
  have h1 : ((gaussian a).prod (gaussian b)).real
      ({xy : ℝ × ℝ | 0 ≤ xy.2 ∧ xy.2 ≤ xy.1} \ {xy : ℝ × ℝ | xy.1 = xy.2}) =
      ((gaussian a).prod (gaussian b)).real {xy : ℝ × ℝ | 0 ≤ xy.2 ∧ xy.2 ≤ xy.1} :=
    measureReal_sdiff_null hdiagreal
  have h2 : ((gaussian a).prod (gaussian b)).real
      ({xy : ℝ × ℝ | 0 ≤ xy.1 ∧ xy.1 ≤ xy.2} \ {xy : ℝ × ℝ | xy.1 = xy.2}) =
      ((gaussian a).prod (gaussian b)).real {xy : ℝ × ℝ | 0 ≤ xy.1 ∧ xy.1 ≤ xy.2} :=
    measureReal_sdiff_null hdiagreal
  rw [h1, h2]
  have hA : ((gaussian a).prod (gaussian b)).real {xy : ℝ × ℝ | 0 ≤ xy.2 ∧ xy.2 ≤ xy.1} =
      orderedProbability a b := rfl
  have hB : ((gaussian a).prod (gaussian b)).real {xy : ℝ × ℝ | 0 ≤ xy.1 ∧ xy.1 ≤ xy.2} =
      orderedProbability b a := by
    have hswap : (gaussian b).prod (gaussian a) =
        Measure.map Prod.swap ((gaussian a).prod (gaussian b)) := Measure.prod_swap.symm
    have hT : MeasurableSet {xy : ℝ × ℝ | 0 ≤ xy.2 ∧ xy.2 ≤ xy.1} := hS1
    unfold orderedProbability
    rw [hswap, map_measureReal_apply measurable_swap hT]
    have hset : {xy : ℝ × ℝ | 0 ≤ xy.1 ∧ xy.1 ≤ xy.2} =
        Prod.swap ⁻¹' {xy : ℝ × ℝ | 0 ≤ xy.2 ∧ xy.2 ≤ xy.1} := by
      ext xy
      simp [Prod.swap]
    rw [hset]
  rw [hA, hB]


lemma measurable_pairF_prod : Measurable (fun xy : ℝ × ℝ => pairF xy.1 xy.2) := by
  unfold pairF
  apply Measurable.ite
  · exact MeasurableSet.inter (measurableSet_le measurable_const measurable_fst)
      (measurableSet_le measurable_const measurable_snd)
  · exact measurable_sign_real.comp (measurable_fst.sub measurable_snd)
  · exact measurable_const

lemma pairF_zero_right (u : ℝ) : pairF u 0 = Set.indicator (Set.Ioi 0) (1 : ℝ → ℝ) u := by
  by_cases hu : 0 < u
  · rw [pairF, if_pos ⟨le_of_lt hu, le_refl 0⟩, sub_zero, Real.sign_of_pos hu,
      Set.indicator_of_mem (Set.mem_Ioi.mpr hu)]
    rfl
  · have hle : u ≤ 0 := le_of_not_gt hu
    by_cases hu0 : u = 0
    · subst hu0
      simp [pairF, Set.indicator_apply]
    · have hlt : u < 0 := lt_of_le_of_ne hle hu0
      have hnot : u ∉ Set.Ioi 0 := Set.mem_Ioi.not.mpr (not_lt.mpr hle)
      rw [pairF, if_neg (fun h => not_le.mpr hlt h.1), Set.indicator_of_notMem hnot]

lemma pairF_zero_left (v : ℝ) : pairF 0 v = -Set.indicator (Set.Ioi 0) (1 : ℝ → ℝ) v := by
  by_cases hv : 0 < v
  · rw [pairF, if_pos ⟨le_refl 0, le_of_lt hv⟩, zero_sub, Real.sign_of_neg (neg_lt_zero.mpr hv),
      Set.indicator_of_mem (Set.mem_Ioi.mpr hv)]
    simp
  · have hle : v ≤ 0 := le_of_not_gt hv
    by_cases hv0 : v = 0
    · subst hv0
      simp [pairF, Set.indicator_apply]
    · have hlt : v < 0 := lt_of_le_of_ne hle hv0
      have hnot : v ∉ Set.Ioi 0 := Set.mem_Ioi.not.mpr (not_lt.mpr hle)
      rw [pairF, if_neg (fun h => not_le.mpr hlt h.2), Set.indicator_of_notMem hnot]
      simp

lemma pairF_prod_dirac_right (a : ℝ) :
    ∫ xy : ℝ × ℝ, pairF xy.1 xy.2 ∂((gaussian a).prod (Measure.dirac 0)) =
      (gaussian a).real (Set.Ici 0) := by
  haveI : IsProbabilityMeasure (gaussian a) := by unfold gaussian; infer_instance
  haveI : NullSingletonClass (gaussian a) := by
    unfold gaussian
    exact ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num)
  rw [Measure.prod_dirac]
  have hφ : AEMeasurable (fun u : ℝ => (u, (0 : ℝ))) (gaussian a) :=
    (measurable_id.prodMk measurable_const).aemeasurable
  have hfm : AEStronglyMeasurable (fun xy : ℝ × ℝ => pairF xy.1 xy.2)
      (Measure.map (fun u : ℝ => (u, (0 : ℝ))) (gaussian a)) :=
    measurable_pairF_prod.aestronglyMeasurable
  rw [integral_map hφ hfm]
  have hcongr : (fun u : ℝ => pairF u 0) = Set.indicator (Set.Ioi 0) (1 : ℝ → ℝ) :=
    funext pairF_zero_right
  rw [hcongr, integral_indicator_one measurableSet_Ioi]
  exact measureReal_congr Ioi_ae_eq_Ici

lemma pairF_prod_dirac_left (b : ℝ) :
    ∫ xy : ℝ × ℝ, pairF xy.1 xy.2 ∂((Measure.dirac 0).prod (gaussian b)) =
      -((gaussian b).real (Set.Ici 0)) := by
  haveI : IsProbabilityMeasure (gaussian b) := by unfold gaussian; infer_instance
  haveI : NullSingletonClass (gaussian b) := by
    unfold gaussian
    exact ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num)
  rw [Measure.dirac_prod]
  have hφ : AEMeasurable (fun v : ℝ => ((0 : ℝ), v)) (gaussian b) :=
    (measurable_const.prodMk measurable_id).aemeasurable
  have hfm : AEStronglyMeasurable (fun xy : ℝ × ℝ => pairF xy.1 xy.2)
      (Measure.map (fun v : ℝ => ((0 : ℝ), v)) (gaussian b)) :=
    measurable_pairF_prod.aestronglyMeasurable
  rw [integral_map hφ hfm]
  have hcongr : (fun v : ℝ => pairF 0 v) =
      fun v => -Set.indicator (Set.Ioi 0) (1 : ℝ → ℝ) v := funext pairF_zero_left
  rw [hcongr, integral_neg, integral_indicator_one measurableSet_Ioi]
  exact congrArg Neg.neg (measureReal_congr Ioi_ae_eq_Ici)

lemma pairF_prod_dirac_dirac :
    ∫ xy : ℝ × ℝ, pairF xy.1 xy.2 ∂((Measure.dirac 0).prod (Measure.dirac 0)) = 0 := by
  rw [Measure.dirac_prod_dirac, integral_dirac]
  simp [pairF]

noncomputable def paddedGaussian (N : ℕ) : Fin (2 * ((N + 1) / 2)) → Measure ℝ :=
  fun i => if i.val < N then gaussian (gaussianMean N i.val) else Measure.dirac 0

lemma paddedGaussian_isProbabilityMeasure (N : ℕ) (i : Fin (2 * ((N + 1) / 2))) :
    IsProbabilityMeasure (paddedGaussian N i) := by
  unfold paddedGaussian
  by_cases h : i.val < N
  · rw [if_pos h]
    unfold gaussian
    infer_instance
  · rw [if_neg h]
    infer_instance

lemma pairF_pairMeasure_eq_probabilityMatrix (N : ℕ) (i j : Fin (2 * ((N + 1) / 2))) :
    ∫ y : Fin 2 → ℝ, pairF (y 0) (y 1)
        ∂(Measure.pi fun r : Fin 2 => paddedGaussian N (if r = 0 then i else j)) =
      probabilityMatrix N i j := by
  classical
  haveI : ∀ i, IsProbabilityMeasure (paddedGaussian N i) := paddedGaussian_isProbabilityMeasure N
  haveI : ∀ i, SigmaFinite (paddedGaussian N i) := fun i => by infer_instance
  have hconv := pairMeasure_integral_eq_prod (μ := paddedGaussian N) i j
  rw [hconv]
  unfold probabilityMatrix
  simp only [Matrix.of_apply]
  by_cases hi : i.val < N
  · by_cases hj : j.val < N
    · have hμi : paddedGaussian N i = gaussian (gaussianMean N i.val) := if_pos hi
      have hμj : paddedGaussian N j = gaussian (gaussianMean N j.val) := if_pos hj
      rw [hμi, hμj]
      simp only [hi, hj, if_true]
      exact pairF_prod_gaussian _ _
    · have hμi : paddedGaussian N i = gaussian (gaussianMean N i.val) := if_pos hi
      have hμj : paddedGaussian N j = Measure.dirac 0 := if_neg hj
      rw [hμi, hμj]
      simp only [hi, hj, if_true, if_false]
      exact pairF_prod_dirac_right _
  · by_cases hj : j.val < N
    · have hμi : paddedGaussian N i = Measure.dirac 0 := if_neg hi
      have hμj : paddedGaussian N j = gaussian (gaussianMean N j.val) := if_pos hj
      rw [hμi, hμj]
      simp only [hi, hj, if_true, if_false]
      exact pairF_prod_dirac_left _
    · have hμi : paddedGaussian N i = Measure.dirac 0 := if_neg hi
      have hμj : paddedGaussian N j = Measure.dirac 0 := if_neg hj
      rw [hμi, hμj]
      simp only [hi, hj, if_false]
      exact pairF_prod_dirac_dirac


lemma expectation_eq_pfaffian (N : ℕ) :
    ∫ x : Fin (2 * ((N + 1) / 2)) → ℝ,
        (if ∀ i, 0 ≤ x i then ∏ i : Fin (2 * ((N + 1) / 2)),
          ∏ j ∈ Finset.Ioi i, Real.sign (x i - x j) else 0)
        ∂(Measure.pi (paddedGaussian N)) =
      pfaffian (probabilityMatrix N) := by
  haveI : ∀ i, IsProbabilityMeasure (paddedGaussian N i) := paddedGaussian_isProbabilityMeasure N
  have h1 := integral_pfaffian_pairF (m := (N + 1) / 2) (μ := paddedGaussian N)
  have hmat : (Matrix.of fun i j => ∫ y : Fin 2 → ℝ, pairF (y 0) (y 1)
        ∂(Measure.pi fun r : Fin 2 => paddedGaussian N (if r = 0 then i else j))) =
      probabilityMatrix N := by
    ext i j
    simp only [Matrix.of_apply]
    exact pairF_pairMeasure_eq_probabilityMatrix N i j
  rw [hmat] at h1
  rw [← h1]
  apply integral_congr_ae
  filter_upwards with x
  exact (pfaffian_pairF x).symm


lemma withDensity_real_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f : X → ℝ}
    (hfint : Integrable f μ) (hnn : ∀ x, 0 ≤ f x) (s : Set X) (hs : MeasurableSet s) :
    ((μ.withDensity (fun x => ENNReal.ofReal (f x))).real s) = ∫ x in s, f x ∂μ := by
  rw [measureReal_def, withDensity_apply _ hs]
  have h := ofReal_integral_eq_lintegral_ofReal (μ := μ.restrict s)
    (hfint.restrict) (ae_of_all _ hnn)
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (integral_nonneg hnn)] at h2
  exact h2.symm

lemma pi_withDensity {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    {f : ι → ℝ → ℝ} (hfint : ∀ i, Integrable (f i) (μ i)) (hnn : ∀ i x, 0 ≤ f i x) :
    (Measure.pi fun i => (μ i).withDensity (fun x => ENNReal.ofReal (f i x))) =
      (Measure.pi μ).withDensity (fun x => ∏ i, ENNReal.ofReal (f i (x i))) := by
  let Freal : (ι → ℝ) → ℝ := fun x => ∏ i, f i (x i)
  have hFint : Integrable Freal (Measure.pi μ) := Integrable.fintype_prod hfint
  have hFnn : ∀ x, 0 ≤ Freal x := fun x => Finset.prod_nonneg fun i _ => hnn i (x i)
  have hFdens : (fun x => ∏ i, ENNReal.ofReal (f i (x i))) = fun x => ENNReal.ofReal (Freal x) := by
    funext x
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => hnn i (x i))).symm
  apply Measure.pi_eq
  intro s hs
  -- finiteness of both sides
  have hne1 : ((Measure.pi μ).withDensity (fun x => ∏ i, ENNReal.ofReal (f i (x i)))) (Set.pi Set.univ s) ≠ ⊤ := by
    have hle : ((Measure.pi μ).withDensity (fun x => ∏ i, ENNReal.ofReal (f i (x i)))) (Set.pi Set.univ s) ≤
        ((Measure.pi μ).withDensity (fun x => ∏ i, ENNReal.ofReal (f i (x i)))) Set.univ :=
      measure_mono (Set.subset_univ _)
    apply ne_top_of_le_ne_top _ hle
    rw [hFdens, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h := ofReal_integral_eq_lintegral_ofReal (μ := Measure.pi μ) hFint (ae_of_all _ hFnn)
    rw [← h]
    exact ENNReal.ofReal_ne_top
  have hne2 : (∏ i, (μ i).withDensity (fun x => ENNReal.ofReal (f i x)) (s i)) ≠ ⊤ := by
    apply ENNReal.prod_ne_top
    intro i hi
    have hle : (μ i).withDensity (fun x => ENNReal.ofReal (f i x)) (s i) ≤
        (μ i).withDensity (fun x => ENNReal.ofReal (f i x)) Set.univ := measure_mono (Set.subset_univ _)
    apply ne_top_of_le_ne_top _ hle
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h := ofReal_integral_eq_lintegral_ofReal (μ := μ i) (hfint i) (ae_of_all _ (hnn i))
    rw [← h]
    exact ENNReal.ofReal_ne_top
  apply (ENNReal.toReal_eq_toReal_iff' hne1 hne2).mp
  rw [← measureReal_def, ENNReal.toReal_prod]
  -- real integral equality
  have hreal : ((Measure.pi μ).withDensity (fun x => ∏ i, ENNReal.ofReal (f i (x i)))).real (Set.pi Set.univ s) =
      ∏ i, ((μ i).withDensity (fun x => ENNReal.ofReal (f i x))).real (s i) := by
    rw [hFdens, withDensity_real_eq_integral hFint hFnn _ (MeasurableSet.univ_pi hs)]
    rw [← integral_indicator (MeasurableSet.univ_pi hs)]
    have hind : ((Set.pi Set.univ s).indicator Freal) =
        fun x => ∏ i, (s i).indicator (f i) (x i) := by
      funext x
      by_cases hx : ∀ i, x i ∈ s i
      · have hxmem : x ∈ Set.pi Set.univ s := by simpa using hx
        rw [Set.indicator_of_mem hxmem]
        dsimp [Freal]
        exact Finset.prod_congr rfl (fun i _ => (Set.indicator_of_mem (hx i) (f i)).symm)
      · have hxmem : x ∉ Set.pi Set.univ s := by simpa using hx
        rw [Set.indicator_of_notMem hxmem]
        obtain ⟨i, hi⟩ := not_forall.mp hx
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (f i))).symm
    rw [hind]
    rw [integral_fintype_prod_eq_prod (fun i => (s i).indicator (f i))]
    apply Finset.prod_congr rfl
    intro i hi
    rw [integral_indicator (hs i)]
    exact (withDensity_real_eq_integral (hfint i) (hnn i) (s i) (hs i)).symm
  rw [hreal]
  apply Finset.prod_congr rfl
  intro i hi
  rfl

lemma integral_pi_gaussian {ι : Type*} [Fintype ι] (μ : ι → ℝ) (g : (ι → ℝ) → ℝ) :
    ∫ x, g x ∂(Measure.pi (fun i => gaussian (μ i))) =
      ∫ x, (∏ i, ProbabilityTheory.gaussianPDFReal (μ i) (1 / 2) (x i)) * g x
        ∂(Measure.pi (fun _ => (volume : Measure ℝ))) := by
  have hg : (fun i => gaussian (μ i)) =
      fun i => (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal (μ i) (1 / 2) x)) := by
    funext i
    exact ProbabilityTheory.gaussianReal_of_var_ne_zero _ (by norm_num)
  rw [hg, pi_withDensity (fun i => ProbabilityTheory.integrable_gaussianPDFReal _ _)
      (fun i x => ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
  have hmeas : Measurable (fun x : ι → ℝ => ∏ i, ENNReal.ofReal
      (ProbabilityTheory.gaussianPDFReal (μ i) (1 / 2) (x i))) :=
    Finset.measurable_prod _ (fun i _ =>
      (ProbabilityTheory.measurable_gaussianPDF _ _).comp (measurable_pi_apply i))
  have hlt : ∀ᵐ x ∂(Measure.pi fun _ => (volume : Measure ℝ)),
      (∏ i, ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal (μ i) (1 / 2) (x i))) < ⊤ :=
    ae_of_all _ (fun x => ENNReal.prod_lt_top
      (fun i _ => ProbabilityTheory.gaussianPDF_lt_top))
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt g]
  apply integral_congr_ae
  filter_upwards with x
  simp [smul_eq_mul, ENNReal.toReal_prod, ProbabilityTheory.gaussianPDF,
    ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]



lemma pi_pair_eq_null {n : ℕ} {μ : Fin (n + 1) → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    (k l : Fin (n + 1)) (hkl : k ≠ l) [NullSingletonClass (μ k)] :
    Measure.pi μ {x : Fin (n + 1) → ℝ | x k = x l} = 0 := by
  have hne : l ≠ k := fun h => hkl h.symm
  obtain ⟨l', hl'⟩ := Fin.exists_succAbove_eq hne
  set e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k with he
  have hemp : MeasurePreserving e (Measure.pi μ)
      ((μ k).prod (Measure.pi fun j => μ (k.succAbove j))) :=
    measurePreserving_piFinSuccAbove μ k
  have hD'meas : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 = p.2 l'} :=
    measurableSet_eq_fun measurable_fst ((measurable_pi_apply l').comp measurable_snd)
  have hD : {x : Fin (n + 1) → ℝ | x k = x l} = e ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 = p.2 l'} := by
    ext x
    have hx : e x = (x k, fun j => x (k.succAbove j)) := rfl
    rw [Set.mem_preimage, hx]
    show x k = x l ↔ x k = x (k.succAbove l')
    rw [hl']
  rw [hD, hemp.measure_preimage hD'meas.nullMeasurableSet, Measure.prod_apply_symm hD'meas]
  have hinner : ∀ rest : Fin n → ℝ,
      (μ k) ((fun x => (x, rest)) ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 = p.2 l'}) = 0 := by
    intro rest
    have hset : ((fun x => (x, rest)) ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 = p.2 l'}) = {rest l'} := by
      ext x
      simp
    rw [hset]
    exact measure_singleton _
  rw [lintegral_congr hinner]
  simp

lemma ties_measurable {n : ℕ} :
    MeasurableSet {x : Fin (n + 1) → ℝ | ∃ i j : Fin (n + 1), i < j ∧ x i = x j} := by
  have h : {x : Fin (n + 1) → ℝ | ∃ i j : Fin (n + 1), i < j ∧ x i = x j} =
      ⋃ p ∈ {p : Fin (n + 1) × Fin (n + 1) | p.1 < p.2}, {x | x p.1 = x p.2} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    constructor
    · rintro ⟨i, j, hij, hxij⟩
      exact ⟨⟨i, j⟩, hij, hxij⟩
    · rintro ⟨⟨i, j⟩, hij, hxij⟩
      exact ⟨i, j, hij, hxij⟩
  rw [h]
  apply MeasurableSet.biUnion (Set.to_countable _)
  intro p hp
  exact measurableSet_eq_fun (measurable_pi_apply p.1) (measurable_pi_apply p.2)

lemma ties_null {n : ℕ} {μ : Fin (n + 1) → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    (hnull : ∀ k : Fin (n + 1), NullSingletonClass (μ k)) :
    Measure.pi μ {x : Fin (n + 1) → ℝ | ∃ i j : Fin (n + 1), i < j ∧ x i = x j} = 0 := by
  have hset : {x : Fin (n + 1) → ℝ | ∃ i j : Fin (n + 1), i < j ∧ x i = x j} =
      ⋃ p ∈ {p : Fin (n + 1) × Fin (n + 1) | p.1 < p.2}, {x | x p.1 = x p.2} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    constructor
    · rintro ⟨i, j, hij, hxij⟩
      exact ⟨⟨i, j⟩, hij, hxij⟩
    · rintro ⟨⟨i, j⟩, hij, hxij⟩
      exact ⟨i, j, hij, hxij⟩
  rw [hset]
  apply (measure_biUnion_null_iff (Set.to_countable _)).mpr
  intro p hp
  haveI := hnull p.1
  exact pi_pair_eq_null p.1 p.2 (ne_of_lt hp)

noncomputable def FN (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  if ∀ i, 0 ≤ x i then ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sign (x i - x j) else 0

noncomputable def realExpectation (N : ℕ) : ℝ :=
  ∫ x : Fin N → ℝ, FN N x ∂(Measure.pi (fun i => gaussian (gaussianMean N i.val)))

lemma measurable_FN (N : ℕ) : Measurable (FN N) := by
  unfold FN
  apply Measurable.ite
  · have h : {x : Fin N → ℝ | ∀ i, 0 ≤ x i} = ⋂ i, {x | 0 ≤ x i} := by
      ext x
      simp
    rw [h]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  · exact Finset.measurable_prod _ fun i _ =>
      Finset.measurable_prod _ fun j _ =>
        measurable_sign_real.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  · exact measurable_const

lemma abs_FN_le_one (N : ℕ) (x : Fin N → ℝ) : |FN N x| ≤ 1 := by
  have hsign : ∀ r : ℝ, |Real.sign r| ≤ 1 := fun r => by
    rcases Real.sign_apply_eq r with h | h | h <;> rw [h] <;> norm_num
  unfold FN
  by_cases h : ∀ i, 0 ≤ x i
  · rw [if_pos h]
    have habs : |∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sign (x i - x j)| =
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |Real.sign (x i - x j)| := by
      rw [Finset.abs_prod]
      exact Finset.prod_congr rfl fun i _ => Finset.abs_prod _ _
    rw [habs]
    apply Finset.prod_le_one
    · intro i _
      exact Finset.prod_nonneg fun j _ => abs_nonneg _
    · intro i _
      exact Finset.prod_le_one (fun j _ => abs_nonneg _) (fun j _ => hsign _)
  · rw [if_neg h]
    simp

lemma FN_insertNth_last (n : ℕ) (rest : Fin n → ℝ) :
    FN (n + 1) (Fin.insertNth (α := fun _ => ℝ) (Fin.last n) 0 rest) =
      (if ∀ j, 0 ≤ rest j then
        (∏ i' : Fin n, ∏ j' ∈ Finset.Ioi i', Real.sign (rest i' - rest j')) *
          ∏ i' : Fin n, Real.sign (rest i')
       else 0) := by
  unfold FN
  have hcond : (∀ i, 0 ≤ Fin.insertNth (α := fun _ => ℝ) (Fin.last n) 0 rest i) ↔ ∀ j, 0 ≤ rest j := by
    rw [Fin.forall_fin_succ']
    have hc : ∀ i' : Fin n, Fin.castSucc i' = (Fin.last n).succAbove i' := fun i' =>
      (Fin.succAbove_last_apply i').symm
    constructor
    · rintro ⟨h1, h2⟩ i'
      have := h1 i'
      rwa [hc i', Fin.insertNth_apply_succAbove] at this
    · intro h
      refine ⟨fun i' => ?_, ?_⟩
      · rw [hc i', Fin.insertNth_apply_succAbove]
        exact h i'
      · rw [Fin.insertNth_apply_same]
  by_cases hrest : ∀ j, 0 ≤ rest j
  · rw [if_pos (hcond.mpr hrest), if_pos hrest]
    have hlastIoi : Finset.Ioi (Fin.last n) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact not_lt_of_ge (Fin.le_last j) (Finset.mem_Ioi.mp hj)
    have hflast : (∏ j ∈ Finset.Ioi (Fin.last n), Real.sign
        (Fin.insertNth (α := fun _ => ℝ) (Fin.last n) 0 rest (Fin.last n) -
          Fin.insertNth (α := fun _ => ℝ) (Fin.last n) 0 rest j)) = 1 := by
      rw [hlastIoi]
      simp
    rw [Fin.prod_univ_castSucc, hflast, mul_one]
    have hinner : ∀ i' : Fin n,
        (∏ j ∈ Finset.Ioi (Fin.castSucc i'), Real.sign
          (Fin.insertNth (α := fun _ => ℝ) (Fin.last n) 0 rest (Fin.castSucc i') -
            Fin.insertNth (α := fun _ => ℝ) (Fin.last n) 0 rest j)) =
        Real.sign (rest i') * ∏ j' ∈ Finset.Ioi i', Real.sign (rest i' - rest j') := by
      intro i'
      have hIoi : Finset.Ioi (Fin.castSucc i') =
          insert (Fin.last n) ((Finset.Ioi i').image Fin.castSucc) := by
        ext j
        by_cases hj : j = Fin.last n
        · subst hj
          simp [Fin.castSucc_lt_last]
        · obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last hj
          constructor
          · intro h
            apply Finset.mem_insert_of_mem
            apply Finset.mem_image.mpr
            exact ⟨j', Finset.mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mp (Finset.mem_Ioi.mp h)), rfl⟩
          · intro h
            rcases Finset.mem_insert.mp h with hcon | himg
            · exact absurd hcon hj
            · obtain ⟨j'', hj'', hcon⟩ := Finset.mem_image.mp himg
              have hjj : j'' = j' := Fin.castSucc_injective _ hcon
              subst hjj
              exact Finset.mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_Ioi.mp hj''))
      have hnotmem : Fin.last n ∉ (Finset.Ioi i').image Fin.castSucc := by
        intro h
        obtain ⟨j', _, hcon⟩ := Finset.mem_image.mp h
        exact Fin.castSucc_ne_last j' hcon
      have hc : Fin.castSucc i' = (Fin.last n).succAbove i' :=
        (Fin.succAbove_last_apply i').symm
      rw [hIoi, Finset.prod_insert hnotmem, Finset.prod_image
        (fun a _ b _ h => Fin.castSucc_injective _ h)]
      congr 1
      · rw [hc, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
        simp
      · apply Finset.prod_congr rfl
        intro j' _
        have hc' : Fin.castSucc j' = (Fin.last n).succAbove j' :=
          (Fin.succAbove_last_apply j').symm
        rw [hc, hc', Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    rw [Finset.prod_congr rfl (fun i' _ => hinner i'), Finset.prod_mul_distrib]
    exact mul_comm _ _
  · rw [if_neg (fun h => hrest (hcond.mp h)), if_neg hrest]

lemma integral_FN_split {n : ℕ} {μ : Fin (n + 1) → Measure ℝ} {ν : Fin n → Measure ℝ}
    [∀ i, SigmaFinite (μ i)] [∀ j, SigmaFinite (ν j)] [∀ j, IsProbabilityMeasure (ν j)]
    (hlast : μ (Fin.last n) = Measure.dirac 0)
    (hcast : ∀ j : Fin n, μ (Fin.castSucc j) = ν j)
    (hnull : ∀ j : Fin n, NullSingletonClass (ν j)) :
    ∫ x, FN (n + 1) x ∂(Measure.pi μ) = ∫ x, FN n x ∂(Measure.pi ν) := by
  classical
  haveI : ∀ j, NullSingletonClass (ν j) := hnull
  set p := Fin.last n
  set e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) p
  have hemp : MeasurePreserving e (Measure.pi μ)
      ((μ p).prod (Measure.pi fun j => μ (p.succAbove j))) :=
    measurePreserving_piFinSuccAbove μ p
  have hpineq : (Measure.pi fun j => μ (p.succAbove j)) = Measure.pi ν := by
    apply congrArg
    funext j
    rw [show p.succAbove j = Fin.castSucc j from Fin.succAbove_last_apply j, hcast j]
  rw [← hemp.symm.integral_comp' (FN (n + 1))]
  rw [hlast, hpineq]
  have hGmeas : Measurable (fun y : ℝ × (Fin n → ℝ) => FN (n + 1) (e.symm y)) :=
    (measurable_FN _).comp e.symm.measurable
  have hGbound : ∀ y : ℝ × (Fin n → ℝ), ‖FN (n + 1) (e.symm y)‖ ≤ 1 := fun y => by
    rw [Real.norm_eq_abs]
    exact abs_FN_le_one _ _
  have hGint : Integrable (fun y : ℝ × (Fin n → ℝ) => FN (n + 1) (e.symm y))
      ((Measure.dirac 0).prod (Measure.pi ν)) :=
    Integrable.of_bound hGmeas.aestronglyMeasurable 1 (ae_of_all _ hGbound)
  rw [integral_prod _ hGint]
  rw [integral_dirac _ (0 : ℝ)]
  have hsymm : ∀ rest : Fin n → ℝ,
      e.symm (0, rest) = Fin.insertNth (α := fun _ => ℝ) p 0 rest := fun rest => rfl
  apply integral_congr_ae
  filter_upwards [Filter.eventually_all.mpr (fun j => Measure.ae_eval_ne (μ := ν) j 0)] with rest hrest0
  have hne : ∀ j, rest j ≠ 0 := hrest0
  rw [hsymm rest, FN_insertNth_last]
  by_cases hrest : ∀ j, 0 ≤ rest j
  · rw [if_pos hrest]
    have hsign1 : ∀ j, Real.sign (rest j) = 1 := fun j =>
      Real.sign_of_pos (lt_of_le_of_ne (hrest j) (Ne.symm (hne j)))
    rw [show (∏ i' : Fin n, Real.sign (rest i')) = 1 from
      Finset.prod_eq_one (fun i _ => hsign1 i), mul_one]
    unfold FN
    rw [if_pos hrest]
  · rw [if_neg hrest]
    unfold FN
    rw [if_neg hrest]

lemma expectation_eq_real {M N : ℕ} (hMN : M = 2 * ((N + 1) / 2)) (hN : 1 ≤ N) :
    ∫ x, FN M x ∂(Measure.pi (fun i : Fin M =>
        if i.val < N then gaussian (gaussianMean N i.val) else Measure.dirac 0)) =
      realExpectation N := by
  by_cases heven : Even N
  · obtain ⟨t, ht⟩ := heven
    subst ht
    have hM : M = t + t := by omega
    subst hM
    have hg : (fun i : Fin (t + t) =>
        if i.val < t + t then gaussian (gaussianMean (t + t) i.val) else Measure.dirac 0) =
        fun i : Fin (t + t) => gaussian (gaussianMean (t + t) i.val) := by
      funext i
      exact if_pos i.isLt
    rw [hg]
    rfl
  · obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp heven
    subst ht
    have hM : M = 2 * t + 1 + 1 := by omega
    subst hM
    haveI : ∀ i, IsProbabilityMeasure ((fun i : Fin (2 * t + 1 + 1) =>
        if i.val < 2 * t + 1 then gaussian (gaussianMean (2 * t + 1) i.val)
          else Measure.dirac 0) i) := fun i => by
      dsimp only
      by_cases hi : i.val < 2 * t + 1
      · rw [if_pos hi]
        unfold gaussian
        infer_instance
      · rw [if_neg hi]
        infer_instance
    haveI : ∀ j : Fin (2 * t + 1), IsProbabilityMeasure (gaussian (gaussianMean (2 * t + 1) j.val)) := fun j => by
      unfold gaussian
      infer_instance
    unfold realExpectation
    apply integral_FN_split (ν := fun j : Fin (2 * t + 1) =>
      gaussian (gaussianMean (2 * t + 1) j.val))
    · exact if_neg (lt_irrefl _)
    · intro j
      exact if_pos (by simpa using j.isLt)
    · intro j
      unfold gaussian
      exact ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num)

lemma expectation_eq_real' (N : ℕ) (hN : 1 ≤ N) :
    ∫ x, FN (2 * ((N + 1) / 2)) x ∂(Measure.pi (paddedGaussian N)) = realExpectation N :=
  expectation_eq_real rfl hN

lemma realExpectation_eq_pfaffian (N : ℕ) (hN : 1 ≤ N) :
    realExpectation N = pfaffian (probabilityMatrix N) := by
  rw [← expectation_eq_real' N hN]
  exact expectation_eq_pfaffian N

lemma FN_eq_sign {N : ℕ} (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N))
    (hnn : ∀ i, 0 ≤ x i) (hC : Antitone (x ∘ σ))
    (hnt : ∀ i j : Fin N, i < j → x i ≠ x j) :
    FN N x = (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) := by
  unfold FN
  rw [if_pos hnn]
  have hpair : ∀ i j : Fin N, i < j →
      Real.sign (x i - x j) = if σ.symm i < σ.symm j then (1:ℝ) else -1 := by
    intro i j hij
    have hne : σ.symm i ≠ σ.symm j := fun h => (ne_of_lt hij) (σ.symm.injective h)
    rcases lt_or_gt_of_ne hne with hab | hab
    · rw [if_pos hab]
      have hle : x (σ (σ.symm j)) ≤ x (σ (σ.symm i)) := hC hab.le
      rw [σ.apply_symm_apply, σ.apply_symm_apply] at hle
      have hne' : x i ≠ x j := hnt i j hij
      exact Real.sign_of_pos (sub_pos.mpr (lt_of_le_of_ne hle (fun h => hne' h.symm)))
    · rw [if_neg (not_lt_of_gt hab)]
      have hle : x (σ (σ.symm i)) ≤ x (σ (σ.symm j)) := hC hab.le
      rw [σ.apply_symm_apply, σ.apply_symm_apply] at hle
      have hne' : x i ≠ x j := hnt i j hij
      exact Real.sign_of_neg (sub_neg.mpr (lt_of_le_of_ne hle hne'))
  have hsign' : (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) =
      ∏ i, ∏ j ∈ Finset.Ioi i, (if σ.symm i < σ.symm j then (1:ℝ) else -1) := by
    have h := congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) (Equiv.Perm.sign_eq_prod_prod_Ioi σ.symm)
    rw [Equiv.Perm.sign_symm σ] at h
    simpa [Units.coe_prod, apply_ite ((↑) : ℤˣ → ℤ), apply_ite ((↑) : ℤ → ℝ)] using h
  rw [hsign']
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j hj
  exact hpair i j (Finset.mem_Ioi.mp hj)

def Oset (N : ℕ) : Set (Fin N → ℝ) :=
  {x | ∀ i, 0 ≤ x i}

def Cset (N : ℕ) (σ : Equiv.Perm (Fin N)) : Set (Fin N → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ Antitone (x ∘ σ)}

def Dset (N : ℕ) : Set (Fin N → ℝ) :=
  {x | ∃ i j : Fin N, i < j ∧ x i = x j}

lemma measurableSet_Cset {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurableSet (Cset N σ) := by
  have hnn : MeasurableSet {x : Fin N → ℝ | ∀ i, 0 ≤ x i} := by
    have h : {x : Fin N → ℝ | ∀ i, 0 ≤ x i} = ⋂ i, {x | 0 ≤ x i} := by
      ext x
      simp
    rw [h]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  have hanti : MeasurableSet {x : Fin N → ℝ | Antitone (x ∘ σ)} := by
    have h : {x : Fin N → ℝ | Antitone (x ∘ σ)} =
        ⋂ a, ⋂ b, {x | a ≤ b → x (σ b) ≤ x (σ a)} := by
      ext x
      simp [Antitone]
    rw [h]
    apply MeasurableSet.iInter
    intro a
    apply MeasurableSet.iInter
    intro b
    by_cases hab : a ≤ b
    · have h2 : {x : Fin N → ℝ | a ≤ b → x (σ b) ≤ x (σ a)} =
          {x | x (σ b) ≤ x (σ a)} := by
        ext x
        simp [hab]
      rw [h2]
      exact measurableSet_le (measurable_pi_apply (σ b)) (measurable_pi_apply (σ a))
    · have h2 : {x : Fin N → ℝ | a ≤ b → x (σ b) ≤ x (σ a)} = Set.univ := by
        ext x
        simp [hab]
      rw [h2]
      exact MeasurableSet.univ
  exact hnn.inter hanti

lemma Cset_cover {n : ℕ} (x : Fin (n + 1) → ℝ) (hnn : ∀ i, 0 ≤ x i) :
    x ∈ ⋃ σ : Equiv.Perm (Fin (n + 1)), Cset (n + 1) σ := by
  refine Set.mem_iUnion.mpr ⟨Tuple.sort (fun i => -x i), hnn, ?_⟩
  intro a b hab
  have h := Tuple.monotone_sort (fun i => -x i) hab
  exact neg_le_neg_iff.mp h

lemma Cset_eq_of_not_ties {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : x ∉ Dset (n + 1))
    {σ τ : Equiv.Perm (Fin (n + 1))} (hσ : Antitone (x ∘ σ)) (hτ : Antitone (x ∘ τ)) :
    σ = τ := by
  have h := Tuple.unique_antitone hσ hτ
  by_contra hne
  obtain ⟨i, hi⟩ := not_forall.mp (fun hh => hne (Equiv.ext hh))
  have hxeq : x (σ i) = x (τ i) := congrFun h i
  apply hx
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · exact ⟨σ i, τ i, hlt, hxeq⟩
  · exact ⟨τ i, σ i, hlt, hxeq.symm⟩

lemma Union_Cset' {n : ℕ} :
    (⋃ σ : Equiv.Perm (Fin (n + 1)), (Cset (n + 1) σ \ Dset (n + 1))) =
      Oset (n + 1) \ Dset (n + 1) := by
  ext x
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp h
    exact ⟨hσ.1.1, hσ.2⟩
  · rintro ⟨hnn, hx⟩
    obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp (Cset_cover x hnn)
    exact Set.mem_iUnion.mpr ⟨σ, hσ, hx⟩

lemma Cset'_disjoint {n : ℕ} :
    Pairwise (fun σ τ : Equiv.Perm (Fin (n + 1)) =>
      Disjoint (Cset (n + 1) σ \ Dset (n + 1)) (Cset (n + 1) τ \ Dset (n + 1))) := by
  intro σ τ hne
  apply Set.disjoint_left.mpr
  intro x hxσ hxτ
  exact hne (Cset_eq_of_not_ties hxσ.2 hxσ.1.2 hxτ.1.2)

lemma Cset_ae_diff {n : ℕ} {μ : Fin (n + 1) → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    (hnull : ∀ k, NullSingletonClass (μ k)) (σ : Equiv.Perm (Fin (n + 1))) :
    Cset (n + 1) σ =ᵐ[Measure.pi μ] Cset (n + 1) σ \ Dset (n + 1) :=
  (MeasureTheory.sdiff_null_ae_eq_self (ties_null hnull)).symm

noncomputable def phi (N : ℕ) (j : Fin N) (r : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal (gaussianMean N j.val) (1 / 2) r

noncomputable def detPhi (N : ℕ) (r : Fin N → ℝ) : ℝ :=
  (Matrix.of fun i j => phi N j (r i)).det

noncomputable def chamberIntegral (N : ℕ) : ℝ :=
  ∫ r in chamber N, detPhi N r ∂(Measure.pi (fun _ => (volume : Measure ℝ)))

lemma detPhi_eq (N : ℕ) (r : Fin N → ℝ) :
    detPhi N r = ∑ σ : Equiv.Perm (Fin N),
      (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) * ∏ i, phi N (σ i) (r i) := by
  unfold detPhi
  rw [← Matrix.det_transpose, Matrix.det_apply']
  exact Finset.sum_congr rfl fun σ _ => rfl

lemma I_eq_J (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    ∫ r in chamber (n + 1), (∏ i, phi (n + 1) (σ i) (r i))
        ∂(Measure.pi (fun _ => (volume : Measure ℝ))) =
      ∫ x in Cset (n + 1) σ, (∏ i, phi (n + 1) i (x i))
        ∂(Measure.pi (fun _ => (volume : Measure ℝ))) := by
  set e := MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ
  have hemp : MeasurePreserving e (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure ℝ)))
      (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure ℝ))) :=
    measurePreserving_piCongrLeft (fun _ : Fin (n + 1) => (volume : Measure ℝ)) σ
  have he_symm_apply : ∀ (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)), e.symm x i = x (σ i) := by
    intro x i
    show (Equiv.piCongrLeft (fun _ => ℝ) σ).symm x i = x (σ i)
    exact Equiv.piCongrLeft_symm_apply (fun _ => ℝ) σ x i
  have he_apply : ∀ (r : Fin (n + 1) → ℝ) (i : Fin (n + 1)), e r i = r (σ.symm i) := by
    intro r i
    show Equiv.piCongrLeft (fun _ => ℝ) σ r i = r (σ.symm i)
    rw [Equiv.piCongrLeft_apply_eq_cast]
    rfl
  have himg : e '' chamber (n + 1) = Cset (n + 1) σ := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨fun i => by rw [he_apply]; exact hr.1 (σ.symm i), ?_⟩
      intro a b hab
      simp only [Function.comp_apply]
      rw [he_apply, he_apply, σ.symm_apply_apply, σ.symm_apply_apply]
      exact hr.2 hab
    · intro hx
      refine ⟨e.symm x, ⟨fun i => by rw [he_symm_apply]; exact hx.1 (σ i),
        fun a b hab => by rw [he_symm_apply, he_symm_apply]; exact hx.2 hab⟩,
        e.apply_symm_apply x⟩
  rw [← himg]
  rw [hemp.setIntegral_image_emb e.measurableEmbedding
    (fun x => ∏ i, phi (n + 1) i (x i)) (chamber (n + 1))]
  apply setIntegral_congr_fun (measurableSet_Cset (Equiv.refl (Fin (n + 1))))
  intro r hr
  have hreindex : (∏ i, phi (n + 1) i (e r i)) = ∏ j, phi (n + 1) (σ j) (r j) := by
    rw [← Equiv.prod_comp σ (fun i => phi (n + 1) i (e r i))]
    apply Finset.prod_congr rfl
    intro j _
    rw [he_apply, σ.symm_apply_apply]
  exact hreindex.symm

lemma chamberIntegral_eq (n : ℕ) :
    chamberIntegral (n + 1) = realExpectation (n + 1) := by
  classical
  have hvol : ∀ k : Fin (n + 1), NullSingletonClass (volume : Measure ℝ) :=
    fun k => inferInstance
  have hdetI : ∀ σ : Equiv.Perm (Fin (n + 1)),
      Integrable (fun r => ∏ i, phi (n + 1) (σ i) (r i))
        (Measure.pi (fun _ => (volume : Measure ℝ))) :=
    fun σ => Integrable.fintype_prod
      (fun i => ProbabilityTheory.integrable_gaussianPDFReal _ _)
  have hFint : Integrable (fun x => (∏ i, phi (n + 1) i (x i)) * FN (n + 1) x)
      (Measure.pi (fun _ => (volume : Measure ℝ))) :=
    (Integrable.fintype_prod
      (fun i => ProbabilityTheory.integrable_gaussianPDFReal _ _)).mul_bdd
      (measurable_FN (n + 1)).aestronglyMeasurable
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs]
        exact abs_FN_le_one (n + 1) x))
  have hK : chamberIntegral (n + 1) = ∑ σ : Equiv.Perm (Fin (n + 1)),
      (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) *
        ∫ r in chamber (n + 1), (∏ i, phi (n + 1) (σ i) (r i))
          ∂(Measure.pi (fun _ => (volume : Measure ℝ))) := by
    unfold chamberIntegral
    simp_rw [detPhi_eq (n + 1)]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro σ _
      rw [integral_const_mul]
    · intro σ _
      exact ((hdetI σ).const_mul _).integrableOn
  have hK' : chamberIntegral (n + 1) = ∑ σ : Equiv.Perm (Fin (n + 1)),
      (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) *
        ∫ x in Cset (n + 1) σ, (∏ i, phi (n + 1) i (x i))
          ∂(Measure.pi (fun _ => (volume : Measure ℝ))) := by
    rw [hK]
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    exact I_eq_J n σ
  have hphi : ∀ (i : Fin (n + 1)) (x : ℝ),
      ProbabilityTheory.gaussianPDFReal (gaussianMean (n + 1) i.val) (1 / 2) x =
        phi (n + 1) i x := fun i x => rfl
  have hO : (∫ x, (∏ i, phi (n + 1) i (x i)) * FN (n + 1) x
        ∂(Measure.pi (fun _ => (volume : Measure ℝ)))) =
      ∫ x in Oset (n + 1), (∏ i, phi (n + 1) i (x i)) * FN (n + 1) x
        ∂(Measure.pi (fun _ => (volume : Measure ℝ))) := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hnot : ¬ ∀ i, 0 ≤ x i := hx
    simp [FN, hnot]
  have hFNs : ∀ (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → ℝ),
      x ∈ Cset (n + 1) σ \ Dset (n + 1) →
        FN (n + 1) x = (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) := by
    intro σ x hx
    apply FN_eq_sign x σ hx.1.1 hx.1.2
    intro i j hij hne
    exact hx.2 ⟨i, j, hij, hne⟩
  have hOU : Oset (n + 1) =ᵐ[Measure.pi (fun _ => (volume : Measure ℝ))]
      ⋃ σ : Equiv.Perm (Fin (n + 1)), (Cset (n + 1) σ \ Dset (n + 1)) := by
    have hU : Oset (n + 1) \ Dset (n + 1) =
        ⋃ σ : Equiv.Perm (Fin (n + 1)), (Cset (n + 1) σ \ Dset (n + 1)) := Union_Cset'.symm
    have hsd : Oset (n + 1) =ᵐ[Measure.pi (fun _ => (volume : Measure ℝ))]
        Oset (n + 1) \ Dset (n + 1) :=
      (MeasureTheory.sdiff_null_ae_eq_self (ties_null hvol)).symm
    exact hsd.trans (Filter.EventuallyEq.of_eq hU)
  have h3 : (∫ x in Oset (n + 1), (∏ i, phi (n + 1) i (x i)) * FN (n + 1) x
        ∂(Measure.pi (fun _ => (volume : Measure ℝ)))) =
      ∫ x in ⋃ σ : Equiv.Perm (Fin (n + 1)), (Cset (n + 1) σ \ Dset (n + 1)),
        (∏ i, phi (n + 1) i (x i)) * FN (n + 1) x
          ∂(Measure.pi (fun _ => (volume : Measure ℝ))) :=
    setIntegral_congr_set hOU
  have h4 : (∫ x in ⋃ σ : Equiv.Perm (Fin (n + 1)), (Cset (n + 1) σ \ Dset (n + 1)),
        (∏ i, phi (n + 1) i (x i)) * FN (n + 1) x
          ∂(Measure.pi (fun _ => (volume : Measure ℝ)))) =
      ∑ σ : Equiv.Perm (Fin (n + 1)), ∫ x in Cset (n + 1) σ \ Dset (n + 1),
        (∏ i, phi (n + 1) i (x i)) * FN (n + 1) x
          ∂(Measure.pi (fun _ => (volume : Measure ℝ))) :=
    integral_iUnion_fintype
      (fun σ => (measurableSet_Cset σ).diff ties_measurable)
      Cset'_disjoint
      (fun σ => hFint.integrableOn)
  have hE : realExpectation (n + 1) = ∑ σ : Equiv.Perm (Fin (n + 1)),
      (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) *
        ∫ x in Cset (n + 1) σ, (∏ i, phi (n + 1) i (x i))
          ∂(Measure.pi (fun _ => (volume : Measure ℝ))) := by
    unfold realExpectation
    have h1 : (∫ x, FN (n + 1) x ∂(Measure.pi (fun i => gaussian (gaussianMean (n + 1) i.val)))) =
        ∫ x, (∏ i, phi (n + 1) i (x i)) * FN (n + 1) x
          ∂(Measure.pi (fun _ => (volume : Measure ℝ))) := by
      rw [integral_pi_gaussian (fun i => gaussianMean (n + 1) i.val) (FN (n + 1))]
      simp_rw [hphi]
    rw [h1, hO, h3, h4]
    apply Finset.sum_congr rfl
    intro σ _
    calc
      (∫ x in Cset (n + 1) σ \ Dset (n + 1), (∏ i, phi (n + 1) i (x i)) * FN (n + 1) x
          ∂(Measure.pi (fun _ => (volume : Measure ℝ))))
          = ∫ x in Cset (n + 1) σ \ Dset (n + 1),
              (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) * ∏ i, phi (n + 1) i (x i)
                ∂(Measure.pi (fun _ => (volume : Measure ℝ))) := by
            apply setIntegral_congr_fun ((measurableSet_Cset σ).diff ties_measurable)
            intro x hx
            dsimp only
            rw [hFNs σ x hx]
            exact mul_comm _ _
      _ = (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) *
            ∫ x in Cset (n + 1) σ \ Dset (n + 1), ∏ i, phi (n + 1) i (x i)
              ∂(Measure.pi (fun _ => (volume : Measure ℝ))) :=
            integral_const_mul _ _
      _ = (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) *
            ∫ x in Cset (n + 1) σ, ∏ i, phi (n + 1) i (x i)
              ∂(Measure.pi (fun _ => (volume : Measure ℝ))) := by
            congr 1
            exact setIntegral_congr_set (Cset_ae_diff hvol σ).symm
  rw [hK', hE]

lemma chamberIntegral_eq_pfaffian (N : ℕ) (hN : 1 ≤ N) :
    chamberIntegral N = pfaffian (probabilityMatrix N) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (lt_of_lt_of_le (by norm_num) hN))
  rw [chamberIntegral_eq n, realExpectation_eq_pfaffian (n + 1) hN]

lemma prod_filter_lt {N : ℕ} {M : Type*} [CommMonoid M] (f : Fin N × Fin N → M) :
    ∏ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2), f ij =
      ∏ i, ∏ j ∈ Finset.Ioi i, f (i, j) := by
  have h := Finset.prod_finset_product'
    (Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2)) Finset.univ
    (fun i => Finset.Ioi i) (fun p => by simp) (f := fun i j => f (i, j))
  simpa using h

lemma sum_filter_lt {N : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin N × Fin N → M) :
    ∑ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2), f ij =
      ∑ i, ∑ j ∈ Finset.Ioi i, f (i, j) := by
  have h := Finset.sum_finset_product'
    (Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2)) Finset.univ
    (fun i => Finset.Ioi i) (fun p => by simp) (f := fun i j => f (i, j))
  simpa using h

lemma card_filter_lt (N : ℕ) :
    (Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2)).card = Nat.choose N 2 := by
  have h : (Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2)).card =
      ∑ i : Fin N, (Finset.Ioi i).card := by
    have h1 : (Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2)).card =
        ∑ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2), (1 : ℕ) := by simp
    rw [h1, sum_filter_lt (fun _ => (1 : ℕ))]
    apply Finset.sum_congr rfl
    intro i _
    simp
  rw [h]
  have h2 : ∀ i : Fin N, (Finset.Ioi i).card = N - 1 - i := fun i => Fin.card_Ioi i
  rw [Finset.sum_congr rfl (fun i _ => h2 i)]
  rw [Fin.sum_univ_eq_sum_range (fun i => N - 1 - i) N]
  rw [Finset.sum_range_reflect (fun i => i) N]
  rw [Finset.sum_range_id, Nat.choose_two_right]

lemma sinh_factor (a b : ℝ) :
    Real.sinh (a - b) = Real.exp (a + b) * (Real.exp (-2 * b) - Real.exp (-2 * a)) / 2 := by
  have h1 : Real.exp (a + b) * Real.exp (-2 * b) = Real.exp (a - b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (a + b) * Real.exp (-2 * a) = Real.exp (b - a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.sinh_eq, mul_sub, h1, h2]
  congr 1
  rw [neg_sub]

lemma prod_sinh (N : ℕ) (r : Fin N → ℝ) :
    ∏ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2),
        Real.sinh (r ij.1 - r ij.2) =
      (∏ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2),
        Real.exp (r ij.1 + r ij.2) * (Real.exp (-2 * r ij.2) - Real.exp (-2 * r ij.1)) / 2) := by
  apply Finset.prod_congr rfl
  intro ij _
  exact sinh_factor _ _

lemma sum_pairs (N : ℕ) (hN : 1 ≤ N) (r : Fin N → ℝ) :
    ∑ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2), (r ij.1 + r ij.2) =
      ((N : ℝ) - 1) * ∑ i, r i := by
  rw [sum_filter_lt (fun ij => r ij.1 + r ij.2)]
  have hinner : ∀ i : Fin N, ∑ j ∈ Finset.Ioi i, (r i + r j) =
      ((Finset.Ioi i).card : ℝ) * r i + ∑ j ∈ Finset.Ioi i, r j := by
    intro i
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun i _ => hinner i), Finset.sum_add_distrib]
  have hcard : ∀ i : Fin N, ((Finset.Ioi i).card : ℝ) = (N : ℝ) - 1 - i := by
    intro i
    rw [Fin.card_Ioi, Nat.cast_sub (by omega : i.val ≤ N - 1), Nat.cast_sub hN]
    simp
  have hA : (∑ i : Fin N, ((Finset.Ioi i).card : ℝ) * r i) =
      ∑ i : Fin N, ((N : ℝ) - 1 - i) * r i :=
    Finset.sum_congr rfl (fun i _ => by rw [hcard i])
  have hB : (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, r j) = ∑ j : Fin N, (j.val : ℝ) * r j := by
    rw [← sum_filter_lt (fun ij => r ij.2)]
    have h := Finset.sum_finset_product_right
      (Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2)) Finset.univ
      (fun j => Finset.Iio j) (fun p => by simp [Finset.mem_Iio]) (f := fun p => r p.2)
    rw [h]
    apply Finset.sum_congr rfl
    intro j _
    show ∑ a ∈ Finset.Iio j, r j = (j.val : ℝ) * r j
    rw [Finset.sum_const, nsmul_eq_mul, Fin.card_Iio]
  rw [hA, hB, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma prod_sinh_eq (N : ℕ) (hN : 1 ≤ N) (r : Fin N → ℝ) :
    ∏ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2),
        Real.sinh (r ij.1 - r ij.2) =
      (2 : ℝ)⁻¹ ^ (Nat.choose N 2) * Real.exp (((N : ℝ) - 1) * ∑ i, r i) *
        ∏ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2),
          (Real.exp (-2 * r ij.2) - Real.exp (-2 * r ij.1)) := by
  rw [prod_sinh N r]
  have hsplit : ∀ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2),
      Real.exp (r ij.1 + r ij.2) * (Real.exp (-2 * r ij.2) - Real.exp (-2 * r ij.1)) / 2 =
        (Real.exp (r ij.1 + r ij.2) * (Real.exp (-2 * r ij.2) - Real.exp (-2 * r ij.1))) *
          (2 : ℝ)⁻¹ := fun ij _ => by ring
  rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_mul_distrib]
  have hexp : (∏ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2),
        Real.exp (r ij.1 + r ij.2)) = Real.exp (((N : ℝ) - 1) * ∑ i, r i) := by
    rw [← Real.exp_sum]
    congr 1
    exact sum_pairs N hN r
  rw [hexp, card_filter_lt N]
  ring

lemma det_exp (N : ℕ) (r : Fin N → ℝ) :
    (Matrix.of fun i j => Real.exp (-2 * (j.val : ℝ) * r i)).det =
      ∏ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2),
        (Real.exp (-2 * r ij.2) - Real.exp (-2 * r ij.1)) := by
  have hmat : (Matrix.of fun i j => Real.exp (-2 * (j.val : ℝ) * r i)) =
      Matrix.vandermonde (fun i => Real.exp (-2 * r i)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.vandermonde_apply]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hmat, Matrix.det_vandermonde]
  exact (prod_filter_lt (fun ij => Real.exp (-2 * r ij.2) - Real.exp (-2 * r ij.1))).symm


lemma phi_eq (N : ℕ) (j : Fin N) (r : ℝ) :
    phi N j r = (Real.sqrt Real.pi)⁻¹ * Real.exp (-(r - gaussianMean N j.val)^2) := by
  unfold phi ProbabilityTheory.gaussianPDFReal
  congr 1
  · congr 1; congr 1; push_cast; ring
  · congr 1; norm_num

lemma exp_neg_sq_sub (r μ : ℝ) :
    Real.exp (-(r - μ)^2) = Real.exp (-r^2) * Real.exp (2*μ*r) * Real.exp (-μ^2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1; ring

lemma two_mul_gaussianMean (N : ℕ) (j : Fin N) :
    2 * gaussianMean N j.val = (N:ℝ) - 1 - 2*(j.val:ℝ) := by
  unfold gaussianMean; ring

lemma exp_two_mul_mean_mul (N : ℕ) (j : Fin N) (r : ℝ) :
    Real.exp (2 * gaussianMean N j.val * r) = Real.exp (((N:ℝ) - 1) * r) * Real.exp (-2*(j.val:ℝ)*r) := by
  have h : 2 * gaussianMean N j.val * r = ((N:ℝ) - 1) * r - 2 * (j.val:ℝ) * r := by
    rw [two_mul_gaussianMean]; ring
  rw [h, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
  congr 2
  ring

lemma det_factor {n : Type*} [Fintype n] [DecidableEq n] (v w : n → ℝ) (A : Matrix n n ℝ) :
    (Matrix.of fun i j => v i * (w j * A i j)).det = (∏ i, v i) * ((∏ i, w i) * A.det) := by
  have h1 : (Matrix.of fun i j => v i * (w j * A i j)) =
      Matrix.of fun i j => v i * (Matrix.of fun i j => w j * A i j) i j := by
    ext i j
    simp only [Matrix.of_apply]
  rw [h1, Matrix.det_mul_column, Matrix.det_mul_row]

lemma det_phi_eq (N : ℕ) (r : Fin N → ℝ) :
    detPhi N r = (Real.sqrt Real.pi)⁻¹ ^ N * Real.exp (-∑ i, (r i)^2) *
      (∏ j : Fin N, Real.exp (-(gaussianMean N j.val)^2)) * Real.exp (((N:ℝ)-1) * ∑ i, r i) *
      (Matrix.of fun i j => Real.exp (-2 * (j.val:ℝ) * r i)).det := by
  have hentry : ∀ i j, phi N j (r i) =
      ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(r i)^2) * Real.exp (((N:ℝ)-1) * r i)) *
        (Real.exp (-(gaussianMean N j.val)^2) *
          (Matrix.of fun i j => Real.exp (-2 * (j.val:ℝ) * r i)) i j) := by
    intro i j
    simp only [Matrix.of_apply]
    rw [phi_eq, exp_neg_sq_sub, exp_two_mul_mean_mul]
    ring
  have hmat : (Matrix.of fun i j => phi N j (r i)) =
      Matrix.of fun i j =>
        ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(r i)^2) * Real.exp (((N:ℝ)-1) * r i)) *
          (Real.exp (-(gaussianMean N j.val)^2) *
            (Matrix.of fun i j => Real.exp (-2 * (j.val:ℝ) * r i)) i j) := by
    ext i j
    simp only [Matrix.of_apply]
    exact hentry i j
  unfold detPhi
  rw [hmat, det_factor]
  have hprod : (∏ i, ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(r i)^2) * Real.exp (((N:ℝ)-1) * r i))) =
      (Real.sqrt Real.pi)⁻¹ ^ N * Real.exp (-∑ i, (r i)^2) * Real.exp (((N:ℝ)-1) * ∑ i, r i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Real.exp_sum, ← Real.exp_sum]
    have h1 : (∑ i, -(r i)^2) = -∑ i, (r i)^2 := Finset.sum_neg_distrib _
    have h2 : (∑ i, ((N:ℝ)-1) * r i) = ((N:ℝ)-1) * ∑ i, r i := (Finset.mul_sum _ _ _).symm
    rw [h1, h2]
  rw [hprod]
  ring

lemma sum_range_sq (n : ℕ) : ∑ j ∈ Finset.range n, (j:ℝ)^2 = (n:ℝ)*(n-1)*(2*n-1)/6 := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

lemma sum_range_id' (n : ℕ) : ∑ j ∈ Finset.range n, (j:ℝ) = (n:ℝ)*(n-1)/2 := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

lemma sum_mu_sq (N : ℕ) :
    ∑ j : Fin N, (gaussianMean N j.val)^2 = (N:ℝ) * ((N:ℝ)^2 - 1) / 12 := by
  have hμ : ∀ j : Fin N, (gaussianMean N j.val)^2 = ((N:ℝ) - 1 - 2*(j.val:ℝ))^2 / 4 := by
    intro j; unfold gaussianMean; ring
  have h1 : ∑ j : Fin N, (gaussianMean N j.val)^2 =
      (∑ j : Fin N, ((N:ℝ) - 1 - 2*(j.val:ℝ))^2) / 4 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun j _ => hμ j)
  rw [h1, Fin.sum_univ_eq_sum_range (fun j => ((N:ℝ) - 1 - 2*(j:ℝ))^2) N]
  have hexp : ∀ j : ℕ, ((N:ℝ) - 1 - 2*(j:ℝ))^2 =
      (N:ℝ)^2 - 2*(N:ℝ) + 1 - 4*((N:ℝ)-1)*(j:ℝ) + 4*(j:ℝ)^2 := fun j => by ring
  have h2 : ∑ j ∈ Finset.range N, ((N:ℝ) - 1 - 2*(j:ℝ))^2 =
      ∑ j ∈ Finset.range N, ((N:ℝ)^2 - 2*(N:ℝ) + 1 - 4*((N:ℝ)-1)*(j:ℝ) + 4*(j:ℝ)^2) :=
    Finset.sum_congr rfl (fun j _ => hexp j)
  rw [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_range_id', sum_range_sq]
  ring

lemma sqrt_pi_pow (N : ℕ) : (Real.sqrt Real.pi)^N = Real.pi ^ ((N:ℝ)/2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt Real.pi_pos)]
  congr 1
  ring

lemma sinh_integrand (N : ℕ) (hN : 1 ≤ N) (r : Fin N → ℝ) :
    Real.exp (-(∑ i : Fin N, (r i)^2)) *
        (∏ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2),
          Real.sinh (r ij.1 - r ij.2)) =
      (Real.pi ^ ((N:ℝ)/2) * Real.exp ((N:ℝ) * ((N:ℝ)^2 - 1) / 12) / (2:ℝ)^(Nat.choose N 2)) *
        detPhi N r := by
  have hsqrtne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hprodexp_ne : (∏ j : Fin N, Real.exp (-(gaussianMean N j.val)^2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => Real.exp_ne_zero _)
  have hprodexp : (∏ j : Fin N, Real.exp (-(gaussianMean N j.val)^2)) =
      Real.exp (-((N:ℝ) * ((N:ℝ)^2 - 1) / 12)) := by
    rw [← Real.exp_sum]
    congr 1
    rw [← sum_mu_sq]
    exact Finset.sum_neg_distrib _
  have hsolve : Real.exp (-∑ i, (r i)^2) * Real.exp (((N:ℝ)-1) * ∑ i, r i) *
      (Matrix.of fun i j => Real.exp (-2 * (j.val:ℝ) * r i)).det =
      (Real.sqrt Real.pi)^N * (∏ j : Fin N, Real.exp (-(gaussianMean N j.val)^2))⁻¹ *
        detPhi N r := by
    have hcancel : (Real.sqrt Real.pi)^N * (Real.sqrt Real.pi)⁻¹ ^ N = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hsqrtne, one_pow]
    have hcancel2 : (∏ j : Fin N, Real.exp (-(gaussianMean N j.val)^2))⁻¹ *
        (∏ j : Fin N, Real.exp (-(gaussianMean N j.val)^2)) = 1 :=
      inv_mul_cancel₀ hprodexp_ne
    rw [det_phi_eq]
    calc Real.exp (-∑ i, (r i)^2) * Real.exp (((N:ℝ)-1) * ∑ i, r i) *
          (Matrix.of fun i j => Real.exp (-2 * (j.val:ℝ) * r i)).det
        = 1 * (1 * (Real.exp (-∑ i, (r i)^2) * Real.exp (((N:ℝ)-1) * ∑ i, r i) *
            (Matrix.of fun i j => Real.exp (-2 * (j.val:ℝ) * r i)).det)) := by ring
      _ = ((Real.sqrt Real.pi)^N * (Real.sqrt Real.pi)⁻¹ ^ N) *
            ((∏ j : Fin N, Real.exp (-(gaussianMean N j.val)^2))⁻¹ *
              (∏ j : Fin N, Real.exp (-(gaussianMean N j.val)^2)) *
              (Real.exp (-∑ i, (r i)^2) * Real.exp (((N:ℝ)-1) * ∑ i, r i) *
                (Matrix.of fun i j => Real.exp (-2 * (j.val:ℝ) * r i)).det)) := by
          rw [hcancel, hcancel2]
      _ = (Real.sqrt Real.pi)^N * (∏ j : Fin N, Real.exp (-(gaussianMean N j.val)^2))⁻¹ *
            ((Real.sqrt Real.pi)⁻¹ ^ N * Real.exp (-∑ i, (r i)^2) *
              (∏ j : Fin N, Real.exp (-(gaussianMean N j.val)^2)) *
              Real.exp (((N:ℝ)-1) * ∑ i, r i) *
              (Matrix.of fun i j => Real.exp (-2 * (j.val:ℝ) * r i)).det) := by ring
  calc Real.exp (-(∑ i : Fin N, (r i)^2)) *
        (∏ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2),
          Real.sinh (r ij.1 - r ij.2))
      = Real.exp (-(∑ i : Fin N, (r i)^2)) * ((2:ℝ)⁻¹ ^ (Nat.choose N 2) *
          Real.exp (((N:ℝ)-1) * ∑ i, r i) *
          ∏ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2),
            (Real.exp (-2 * r ij.2) - Real.exp (-2 * r ij.1))) := by
        rw [prod_sinh_eq N hN r]
    _ = Real.exp (-(∑ i : Fin N, (r i)^2)) * ((2:ℝ)⁻¹ ^ (Nat.choose N 2) *
          Real.exp (((N:ℝ)-1) * ∑ i, r i) *
          (Matrix.of fun i j => Real.exp (-2 * (j.val:ℝ) * r i)).det) := by
        rw [← det_exp N r]
    _ = (2:ℝ)⁻¹ ^ (Nat.choose N 2) * ((Real.sqrt Real.pi)^N *
          (∏ j : Fin N, Real.exp (-(gaussianMean N j.val)^2))⁻¹ * detPhi N r) := by
        rw [← hsolve]
        ring
    _ = (Real.pi ^ ((N:ℝ)/2) * Real.exp ((N:ℝ) * ((N:ℝ)^2 - 1) / 12) / (2:ℝ)^(Nat.choose N 2)) *
          detPhi N r := by
        rw [sqrt_pi_pow, hprodexp, Real.exp_neg, inv_inv, inv_pow, div_eq_mul_inv]
        ring

lemma measurableSet_chamber (N : ℕ) : MeasurableSet (chamber N) := by
  have h : chamber N = Cset N (Equiv.refl (Fin N)) := by
    ext r
    simp [chamber, Cset, Function.comp_id]
  rw [h]
  exact measurableSet_Cset _

end Src.S_mo_208743

namespace Task

open Src.S_mo_208743
open MeasureTheory

theorem claim_holds : Src.S_mo_208743.Claim := by
  intro N hN
  calc ∫ r in chamber N,
        Real.exp (-(∑ i : Fin N, (r i) ^ 2)) *
          (∏ ij ∈ (Finset.univ.filter fun ij : Fin N × Fin N => ij.1 < ij.2),
            Real.sinh (r ij.1 - r ij.2))
        ∂(Measure.pi (fun _ : Fin N => (volume : Measure ℝ)))
      = ∫ r in chamber N,
        (Real.pi ^ ((N : ℝ) / 2) *
            Real.exp ((N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12) /
            (2 : ℝ) ^ (Nat.choose N 2)) * detPhi N r
        ∂(Measure.pi (fun _ : Fin N => (volume : Measure ℝ))) :=
        setIntegral_congr_fun (measurableSet_chamber N) (fun r _ => sinh_integrand N hN r)
    _ = (Real.pi ^ ((N : ℝ) / 2) *
            Real.exp ((N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12) /
            (2 : ℝ) ^ (Nat.choose N 2)) *
          ∫ r in chamber N, detPhi N r ∂(Measure.pi (fun _ : Fin N => (volume : Measure ℝ))) :=
        integral_const_mul _ _
    _ = (Real.pi ^ ((N : ℝ) / 2) *
            Real.exp ((N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12) /
            (2 : ℝ) ^ (Nat.choose N 2)) *
          pfaffian (m := (N + 1) / 2) (probabilityMatrix N) := by
        show (Real.pi ^ ((N : ℝ) / 2) *
            Real.exp ((N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12) /
            (2 : ℝ) ^ (Nat.choose N 2)) * chamberIntegral N = _
        rw [chamberIntegral_eq_pfaffian N hN]

end Task

namespace Src.S_mo_208743

open MeasureTheory Set

lemma gaussian_zero_Ici : (gaussian 0).real (Ici 0) = 1 / 2 := by
  have : NullSingletonClass (gaussian 0) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num)
  have : IsProbabilityMeasure (gaussian 0) := by
    unfold gaussian
    infer_instance
  have hm : (gaussian 0).map (fun x : ℝ => -x) = gaussian 0 := by
    unfold gaussian
    rw [ProbabilityTheory.gaussianReal_map_neg, neg_zero]
  have hsym : (gaussian 0).real (Iic 0) = (gaussian 0).real (Ici 0) := by
    calc (gaussian 0).real (Iic 0) = ((gaussian 0).map (fun x : ℝ => -x)).real (Iic 0) := by
          rw [hm]
      _ = (gaussian 0).real ((fun x : ℝ => -x) ⁻¹' Iic 0) := by
          rw [measureReal_def, measureReal_def, Measure.map_apply measurable_neg measurableSet_Iic]
      _ = (gaussian 0).real (Ici 0) := by
          congr 1
          ext x
          simp
  have hIoi : (gaussian 0).real (Ioi 0) = (gaussian 0).real (Ici 0) :=
    measureReal_congr Ioi_ae_eq_Ici
  have hunion : (gaussian 0).real (Iic 0) + (gaussian 0).real (Ioi 0) = 1 := by
    rw [← measureReal_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Iic_union_Ioi,
      probReal_univ]
  linarith

lemma pfaffian_one (A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ) :
    pfaffian (m := 1) A = (A 0 1 - A 1 0) / 2 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin (2 * 1)))) = {1, Equiv.swap 0 1} := by
    decide
  have hne : (1 : Equiv.Perm (Fin (2 * 1))) ∉ ({Equiv.swap 0 1} : Finset _) := by
    decide
  unfold pfaffian
  rw [huniv, Finset.sum_insert hne, Finset.sum_singleton]
  simp
  ring

lemma pfaffian_probabilityMatrix_one :
    pfaffian (m := (1 + 1) / 2) (probabilityMatrix 1) = 1 / 2 := by
  show pfaffian (m := 1) (probabilityMatrix 1) = 1 / 2
  rw [pfaffian_one]
  simp [probabilityMatrix, gaussianMean, gaussian_zero_Ici]

lemma chamber_one : chamber 1 = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Ici 0 := by
  ext r
  simp only [chamber, mem_ofPred_eq, mem_preimage, mem_Ici, MeasurableEquiv.funUnique_apply]
  constructor
  · intro h
    exact h.1 default
  · intro h
    refine ⟨fun i => ?_, Subsingleton.antitone r⟩
    rw [Subsingleton.elim i default]
    exact h

lemma chamber_integral_one :
    (∫ r in chamber 1,
      Real.exp (-(∑ i : Fin 1, (r i) ^ 2)) *
        (∏ ij ∈ (Finset.univ.filter fun ij : Fin 1 × Fin 1 => ij.1 < ij.2),
          Real.sinh (r ij.1 - r ij.2))
      ∂(Measure.pi (fun _ : Fin 1 => (volume : Measure ℝ)))) =
    ∫ x in Ioi (0:ℝ), Real.exp (-(x ^ 2)) := by
  have hf : ∀ r : Fin 1 → ℝ,
      Real.exp (-(∑ i : Fin 1, (r i) ^ 2)) *
        (∏ ij ∈ (Finset.univ.filter fun ij : Fin 1 × Fin 1 => ij.1 < ij.2),
          Real.sinh (r ij.1 - r ij.2)) =
      (fun x : ℝ => Real.exp (-(x ^ 2))) (MeasurableEquiv.funUnique (Fin 1) ℝ r) := by
    intro r
    have hempty : (Finset.univ.filter fun ij : Fin 1 × Fin 1 => ij.1 < ij.2) = ∅ := by
      ext ij
      simp [Subsingleton.elim ij.1 ij.2]
    simp [hempty]
  simp_rw [hf, chamber_one]
  rw [← integral_Ici_eq_integral_Ioi]
  exact (measurePreserving_funUnique volume (Fin 1)).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding (fun x : ℝ => Real.exp (-(x ^ 2)))
    (Ici 0)

end Src.S_mo_208743

theorem OMA.solution : type_of% @OMA.S_mo_208743.main := by
  have h1 := Task.claim_holds 1 le_rfl
  rw [Src.S_mo_208743.chamber_integral_one, Src.S_mo_208743.pfaffian_probabilityMatrix_one] at h1
  rw [h1, Real.sqrt_eq_rpow]
  norm_num
  ring
