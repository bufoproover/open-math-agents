import OMAStatements.S_mo_330704

open scoped BigOperators
open Finset
namespace OMA.S_mo_330704

lemma card_filter_nat {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ i ∈ s, if p i then 1 else 0 := by
  exact Finset.natCast_card_filter (R := ℕ) p s

lemma load_snoc {n k : ℕ} (h : Fin k → Fin n) (i x : Fin n) (t : ℕ) :
    historyLoad (Fin.snoc h i) t x = historyLoad h t x + (if k < t ∧ i = x then 1 else 0) := by
  unfold historyLoad
  simp only [card_filter_nat, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last]

def loads {n k : ℕ} (h : Fin k → Fin n) (i : Fin n) := historyLoad h k i

def incBin {n : ℕ} (u : Fin n → ℕ) (i : Fin n) (x : Fin n) := u x + (if i = x then 1 else 0)

lemma load_final {n k : ℕ} (h : Fin k → Fin n) (i : Fin n) :
    loads (Fin.snoc h i) = incBin (loads h) i := by
  funext x
  have hf : historyLoad h (k+1) x = historyLoad h k x := by
    unfold historyLoad
    congr 1
    ext s
    simp
  simpa [loads, hf, incBin] using load_snoc h i x (k+1)

def binStep {n : ℕ} (c : ℕ) (u : Fin n → ℕ) (i : Fin n) : ℚ :=
  if u i < c then (1 : ℚ) / ((univ.filter fun x : Fin n => u x < c).card : ℚ) else 0

lemma weight_snoc {n k : ℕ} (c : ℕ) (h : Fin k → Fin n) (i : Fin n) :
    historyWeight c (Fin.snoc h i) = historyWeight c h * binStep c (loads h) i := by
  unfold historyWeight loads binStep
  rw [Fin.prod_univ_castSucc]
  simp [load_snoc, Nat.not_lt_of_ge]

lemma load_bounded {n k c : ℕ} (h : Fin k → Fin n) (hw : historyWeight c h ≠ 0) :
    ∀ i, loads h i ≤ c := by
  induction k with
  | zero => intro i; simp [loads, historyLoad]
  | succ k ih =>
    refine Fin.snocCases (fun g i => ?_) h hw
    intro hw
    rw [weight_snoc] at hw
    have hg : historyWeight c g ≠ 0 := fun e => hw (by simp [e])
    have hi : loads g i < c := by
      by_contra! hi
      exact hw (by simp [binStep, Nat.not_lt.mpr hi])
    intro x
    rw [load_final]
    by_cases e : i = x
    · subst x
      simpa [incBin] using Nat.succ_le_of_lt hi
    · simpa [incBin, e] using ih g hg x

lemma sum_snoc {n k : ℕ} (f : (Fin (k+1) → Fin n) → ℚ) :
    ∑ h, f h = ∑ g : (Fin k → Fin n), ∑ i : Fin n, f (Fin.snoc g i) := by
  calc
    _ = ∑ p : Fin n × (Fin k → Fin n), f (Fin.snoc p.2 p.1) := by
      symm
      exact Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (k+1) => Fin n)) _ _ (fun _ => rfl)
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_comm]

def binsHist {n : ℕ} (c : ℕ) (u : Fin n → ℕ) : Histogram n c := fun l =>
  ⟨(univ.filter fun i => u i = l.val).card, Nat.lt_succ_of_le (by
    simpa using card_le_card (filter_subset (fun i => u i = l.val) univ))⟩

abbrev nextSpec {n c : ℕ} (a b : Histogram n c) (v : ℕ) : Prop :=
  ∀ l : Fin (c + 1), (b l).val = (a l).val - (if l.val = v then 1 else 0) +
    (if l.val = v + 1 then 1 else 0)

lemma binsHist_inc {n c : ℕ} (u : Fin n → ℕ) (i : Fin n) (l : Fin (c+1)) :
    (binsHist c (incBin u i) l).val = (binsHist c u l).val - (if l.val = u i then 1 else 0) +
      (if l.val = u i + 1 then 1 else 0) := by
  simp only [binsHist, card_filter_nat]
  rw [← Finset.sum_erase_add univ (fun x => if incBin u i x = l.val then 1 else 0) (mem_univ i)]
  rw [← Finset.sum_erase_add univ (fun x => if u x = l.val then 1 else 0) (mem_univ i)]
  have he : (∑ x ∈ (univ : Finset (Fin n)).erase i, if incBin u i x = l.val then (1 : ℕ) else 0) =
      ∑ x ∈ (univ : Finset (Fin n)).erase i, if u x = l.val then 1 else 0 := by
    apply sum_congr rfl
    intro x hx
    simp [incBin, Ne.symm (ne_of_mem_erase hx)]
  rw [he]
  simp [incBin, eq_comm]

lemma binsHist_next {n c : ℕ} (u : Fin n → ℕ) (i : Fin n) (b : Histogram n c) :
    binsHist c (incBin u i) = b ↔ nextSpec (binsHist c u) b (u i) := by
  constructor
  · intro h l
    rw [← h, binsHist_inc]
  · intro h
    funext l
    apply Fin.ext
    rw [binsHist_inc, h l]

lemma binsHist_available {n c : ℕ} (u : Fin n → ℕ) (hu : ∀ i, u i ≤ c) :
    (univ.filter fun i : Fin n => u i < c).card = n - (binsHist c u (Fin.last c)).val := by
  have he : (univ.filter fun i : Fin n => u i < c) = (univ.filter fun i : Fin n => u i = c)ᶜ := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_compl]
    have := hu i
    omega
  rw [he, Finset.card_compl]
  simp [binsHist]

lemma transition_spec {n c : ℕ} (a b : Histogram n c) (j : Fin c) :
    histogramTransition a b j =
      if nextSpec a b j.val then ((a j.castSucc).val : ℚ) / ((n - (a (Fin.last c)).val : ℕ) : ℚ)
      else 0 := by
  classical
  unfold histogramTransition
  have hc (l : Fin (c+1)) : (l = j.castSucc) ↔ l.val = j.val := Fin.ext_iff
  have hs (l : Fin (c+1)) : (l = j.succ) ↔ l.val = j.val+1 := Fin.ext_iff
  simp only [hc, hs]
  change (if 0 < (a j.castSucc).val ∧ nextSpec a b j.val then _ else _) = _
  by_cases he : nextSpec a b j.val
  · rw [if_pos he]
    by_cases hp : 0 < (a j.castSucc).val
    · rw [if_pos (And.intro hp he)]
    · have hn : ¬ (0 < (a j.castSucc).val ∧ nextSpec a b j.val) := fun h => hp h.1
      rw [if_neg hn, Nat.eq_zero_of_not_pos hp, Nat.cast_zero, zero_div]
  · have hn : ¬ (0 < (a j.castSucc).val ∧ nextSpec a b j.val) := fun h => he h.2
    rw [if_neg hn, if_neg he]

lemma hist_group {n c : ℕ} (u : Fin n → ℕ) (hu : ∀ i, u i ≤ c) (f : Fin (c+1) → ℚ) :
    ∑ i : Fin n, f ⟨u i, Nat.lt_succ_of_le (hu i)⟩ =
      ∑ l : Fin (c+1), ((binsHist c u l).val : ℚ) * f l := by
  let p (i : Fin n) : Fin (c+1) := ⟨u i, Nat.lt_succ_of_le (hu i)⟩
  change ∑ i : Fin n, f (p i) = _
  rw [← Finset.sum_fiberwise' univ p f]
  simp [nsmul_eq_mul, binsHist, Fin.ext_iff, p]

lemma transition_sum {n c : ℕ} (u : Fin n → ℕ) (hu : ∀ i, u i ≤ c) (b : Histogram n c) :
    (∑ i : Fin n, if binsHist c (incBin u i) = b then binStep c u i else 0) =
      ∑ j : Fin c, histogramTransition (binsHist c u) b j := by
  classical
  let f (l : Fin (c+1)) : ℚ := if l.val < c ∧ nextSpec (binsHist c u) b l.val then
    (1 : ℚ) / ((n - (binsHist c u (Fin.last c)).val : ℕ) : ℚ) else 0
  calc
    _ = ∑ i : Fin n, f ⟨u i, Nat.lt_succ_of_le (hu i)⟩ := by
      apply sum_congr rfl
      intro i _
      simp only [f, binsHist_next, binStep, binsHist_available u hu]
      split_ifs <;> simp_all
    _ = ∑ l : Fin (c+1), ((binsHist c u l).val : ℚ) * f l := hist_group u hu f
    _ = _ := by
      rw [Fin.sum_univ_castSucc]
      simp only [f, Fin.val_last, lt_irrefl, false_and, if_false, mul_zero, add_zero,
        Fin.val_castSucc, Fin.isLt, true_and, transition_spec]
      apply sum_congr rfl
      intro j _
      split_ifs <;> simp [div_eq_mul_inv]

lemma mass_zero {n c : ℕ} (b : Histogram n c) :
    histogramMass n c 0 b =
      ∑ h : Fin 0 → Fin n, if binsHist c (loads h) = b then historyWeight c h else 0 := by
  classical
  let h : Fin 0 → Fin n := Fin.elim0
  let : Unique (Fin 0 → Fin n) := ⟨⟨h⟩, fun g => funext (fun x => Fin.elim0 x)⟩
  have hh (g : Fin 0 → Fin n) (l : Fin (c+1)) :
      (binsHist c (loads g) l).val = if l.val = 0 then n else 0 := by
    by_cases e : l.val = 0 <;> simp [binsHist, loads, historyLoad, eq_comm, e]
  have he (g : Fin 0 → Fin n) : binsHist c (loads g) = b ↔
      (∀ l : Fin (c+1), (b l).val = (if l.val = 0 then n else 0)) := by
    simp only [funext_iff, Fin.ext_iff, hh, eq_comm]
  simp [histogramMass, he, historyWeight]

lemma combine_mass {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (p : α → β)
    (w : α → ℚ) (f : β → ℚ) :
    ∑ b : β, (∑ h : α, if p h = b then w h else 0) * f b = ∑ h : α, w h * f (p h) := by
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  simp [ite_mul, eq_comm]

lemma mass_push {n c : ℕ} (k : ℕ) (b : Histogram n c) :
    histogramMass n c k b =
      ∑ h : Fin k → Fin n, if binsHist c (loads h) = b then historyWeight c h else 0 := by
  classical
  induction k generalizing b with
  | zero => exact mass_zero b
  | succ k ih =>
    rw [histogramMass]
    simp only [ih]
    rw [combine_mass, sum_snoc]
    apply sum_congr rfl
    intro h _
    by_cases hw : historyWeight c h = 0
    · simp [weight_snoc, hw]
    · rw [← transition_sum _ (load_bounded h hw), mul_sum]
      apply sum_congr rfl
      intro i _
      rw [load_final, weight_snoc]
      split_ifs <;> simp

def histScore {n c : ℕ} (r : ℕ) (a : Histogram n c) : ℚ :=
  ∑ l : Fin (c+1), if r ≤ l.val then ((a l).val : ℚ) else 0

lemma hist_score {n c : ℕ} (u : Fin n → ℕ) (hu : ∀ i, u i ≤ c) (r : ℕ) :
    histScore r (binsHist c u) = ((univ.filter fun i : Fin n => r ≤ u i).card : ℚ) := by
  rw [Finset.natCast_card_filter]
  rw [hist_group u hu (fun l => if r ≤ l.val then 1 else 0)]
  unfold histScore
  apply sum_congr rfl
  intro l _
  split_ifs <;> simp

lemma expectations_agree (n c r k : ℕ) :
    histogramExpectation n c r k = historyExpectation n c r k := by
  classical
  change (∑ a : Histogram n c, histogramMass n c k a * histScore r a) = _
  simp only [mass_push]
  rw [combine_mass]
  unfold historyExpectation
  apply sum_congr rfl
  intro h _
  by_cases hw : historyWeight c h = 0
  · simp [hw]
  · exact congrArg (historyWeight c h * ·) (hist_score _ (load_bounded h hw) r)

end OMA.S_mo_330704

open OMA.S_mo_330704

theorem OMA.solution : type_of% @OMA.S_mo_330704.main := by
  intro m n c n' _ _ _ _
  have he (r : ℕ) : histogramExpectation n c r = historyExpectation n c r :=
    funext (expectations_agree n c r)
  constructor <;> rw [he]
