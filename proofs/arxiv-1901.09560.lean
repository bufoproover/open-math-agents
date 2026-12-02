import OMAStatements.S_arxiv_1901_09560

open Finset Filter
open scoped BigOperators
namespace OMA.Counter
open S_arxiv_1901_09560

noncomputable def indicator (p : Prop) : ℕ := by
  classical
  exact if p then 1 else 0

@[simp] lemma indicator_true : indicator True = 1 := by simp [indicator]
@[simp] lemma indicator_false : indicator False = 0 := by simp [indicator]

noncomputable def d {A : Type} [Fintype A] (G : SimpleGraph A) (x : A) : ℕ :=
  ∑ y : A, indicator (G.Adj x y)

noncomputable def e {A : Type} [Fintype A] (G : SimpleGraph A) : ℕ :=
  ∑ x : A, d G x

noncomputable def t {A : Type} [Fintype A] (G : SimpleGraph A) (x : A) : ℕ :=
  ∑ y : A, ∑ z : A, indicator (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)

def joinRel {A B : Type} (G : SimpleGraph A) (H : SimpleGraph B) : A ⊕ B → A ⊕ B → Prop
  | .inl x, .inl y => G.Adj x y
  | .inr x, .inr y => H.Adj x y
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True

def join {A B : Type} (G : SimpleGraph A) (H : SimpleGraph B) : SimpleGraph (A ⊕ B) where
  Adj := joinRel G H
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact G.symm.symm _ _ h
    · trivial
    · trivial
    · exact H.symm.symm _ _ h⟩
  loopless := ⟨by
    intro x
    cases x
    · apply G.irrefl
    · apply H.irrefl⟩

section
variable {A B : Type} [Fintype A] [Fintype B] (G : SimpleGraph A) (H : SimpleGraph B)

@[simp] lemma d_join_l (x : A) : d (join G H) (.inl x) = d G x + Fintype.card B := by
  simp [d, Fintype.sum_sum_type, join, joinRel]

@[simp] lemma d_join_r (x : B) : d (join G H) (.inr x) = Fintype.card A + d H x := by
  simp [d, Fintype.sum_sum_type, join, joinRel]

@[simp] lemma e_join : e (join G H) = e G + e H + 2 * Fintype.card A * Fintype.card B := by
  simp [e, Fintype.sum_sum_type, sum_add_distrib]
  ring

@[simp] lemma t_join_l (x : A) : t (join G H) (.inl x) =
    t G x + e H + 2 * d G x * Fintype.card B := by
  simp [t, Fintype.sum_sum_type, join, joinRel, sum_add_distrib, e, d, ← mul_sum]
  ring

@[simp] lemma t_join_r (x : B) : t (join G H) (.inr x) =
    t H x + e G + 2 * d H x * Fintype.card A := by
  simp [t, Fintype.sum_sum_type, join, joinRel, sum_add_distrib, e, d, ← mul_sum]
  ring
end

def biRel {A : Type} (P : A → A → Prop) : A ⊕ A → A ⊕ A → Prop
  | .inl x, .inr y => P x y
  | .inr y, .inl x => P x y
  | _, _ => False

def bi {A : Type} (P : A → A → Prop) : SimpleGraph (A ⊕ A) where
  Adj := biRel P
  symm := ⟨by intro x y h; cases x <;> cases y <;> exact h⟩
  loopless := ⟨by intro x; cases x <;> exact not_false⟩

@[simp] lemma t_bi {A : Type} [Fintype A] (P : A → A → Prop) (x : A ⊕ A) : t (bi P) x = 0 := by
  cases x <;> simp [t, Fintype.sum_sum_type, bi, biRel]

lemma d_bi {A : Type} [Fintype A] [AddGroup A] (S : Finset A) (x : A ⊕ A) :
    d (bi (fun a b => a + b ∈ S)) x = S.card := by
  classical
  have hs : (∑ y : A, indicator (y ∈ S)) = S.card := by
    calc
      _ = ∑ y : A, (if y ∈ S then (1 : ℕ) else 0) := by
        apply sum_congr rfl
        intro y _
        by_cases h : y ∈ S <;> simp [indicator, h]
      _ = _ := by simp
  cases x with
  | inl a =>
    simp only [d, Fintype.sum_sum_type, bi, biRel, indicator_false, sum_const_zero, zero_add]
    change (∑ y : A, indicator ((Equiv.addLeft a) y ∈ S)) = S.card
    exact (Equiv.sum_comp (Equiv.addLeft a) (fun y => indicator (y ∈ S))).trans hs
  | inr b =>
    simp only [d, Fintype.sum_sum_type, bi, biRel, indicator_false, sum_const_zero, add_zero]
    change (∑ y : A, indicator ((Equiv.addRight b) y ∈ S)) = S.card
    exact (Equiv.sum_comp (Equiv.addRight b) (fun y => indicator (y ∈ S))).trans hs

lemma e_const {A : Type} [Fintype A] {G : SimpleGraph A} {j : ℕ} (h : ∀ x, d G x = j) :
    e G = Fintype.card A * j := by
  simp [e, h]

lemma e_eq {A : Type} [Fintype A] (G : SimpleGraph A) : e G = 2 * G.edgeSet.ncard := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges]
  unfold e
  congr 1
  funext x
  simp [d, indicator, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

def link {A : Type} (G : SimpleGraph A) (x : A) : SimpleGraph A where
  Adj y z := G.Adj x y ∧ G.Adj x z ∧ G.Adj y z
  symm := ⟨by intro a b h; exact ⟨h.2.1, h.1, G.symm.symm _ _ h.2.2⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.2.2⟩

lemma triangle_bound {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) :
    2 * triangleDegree G x ≤ t G x := by
  unfold triangleDegree
  change _ ≤ e (link G x)
  rw [e_eq]
  apply Nat.mul_le_mul_left
  apply Set.ncard_le_ncard_of_injOn (fun p => s(p.1,p.2))
  · intro a ha
    exact ha.2
  · intro a ha b hb hab
    have h₁ : a.1 < a.2 := ha.1
    have h₂ : b.1 < b.2 := hb.1
    rcases Sym2.eq_iff.mp hab with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Prod.ext h h'
    · exfalso
      rw [h, h'] at h₁
      exact (lt_asymm h₁ h₂)

lemma d_comap {A B : Type} [Fintype A] [Fintype B] (f : A ≃ B) (G : SimpleGraph B) (x : A) :
    d (G.comap f) x = d G (f x) := by
  exact f.sum_comp (fun y => indicator (G.Adj (f x) y))

lemma e_comap {A B : Type} [Fintype A] [Fintype B] (f : A ≃ B) (G : SimpleGraph B) :
    e (G.comap f) = e G := by
  simp only [e, d_comap]
  exact f.sum_comp (d G)

lemma t_comap {A B : Type} [Fintype A] [Fintype B] (f : A ≃ B) (G : SimpleGraph B) (x : A) :
    t (G.comap f) x = t G (f x) := by
  simp only [t, SimpleGraph.comap_adj]
  trans ∑ y : A, ∑ z : B, indicator (G.Adj (f x) (f y) ∧ G.Adj (f x) z ∧ G.Adj (f y) z)
  · exact sum_congr rfl (fun y _ => f.sum_comp (fun z => indicator (G.Adj (f x) (f y) ∧ G.Adj (f x) z ∧ G.Adj (f y) z)))
  · exact f.sum_comp (fun y => ∑ z : B, indicator (G.Adj (f x) y ∧ G.Adj (f x) z ∧ G.Adj y z))

lemma construction (k : ℕ) (hk : 0 < k) :
    ∃ G : SimpleGraph (Fin (756*k)), e G = 447720*k^2 ∧ ∀ x, t G x = 257208*k^2 := by
  classical
  let A := Fin (84*k)
  let B := Fin (105*k)
  let : NeZero (84*k) := ⟨by omega⟩
  let : NeZero (105*k) := ⟨by omega⟩
  obtain ⟨S, _, hs⟩ : ∃ S ⊆ (univ : Finset A), S.card = 7*k :=
    exists_subset_card_eq (by simp [A]; omega)
  obtain ⟨T, _, ht⟩ : ∃ T ⊆ (univ : Finset B), T.card = 44*k :=
    exists_subset_card_eq (by simp [B]; omega)
  let U := bi (fun a b : A => a+b ∈ S)
  let V := bi (fun a b : B => a+b ∈ T)
  have du (x : A ⊕ A) : d U x = 7*k := (d_bi S x).trans hs
  have dv (x : B ⊕ B) : d V x = 44*k := (d_bi T x).trans ht
  have eu := e_const du
  have ev := e_const dv
  let J := join (join U U) (join V V)
  have hc : Fintype.card (((A ⊕ A) ⊕ (A ⊕ A)) ⊕ ((B ⊕ B) ⊕ (B ⊕ B))) = 756*k := by
    simp [A,B,Fintype.card_sum]
    ring
  let f : Fin (756*k) ≃ (((A ⊕ A) ⊕ (A ⊕ A)) ⊕ ((B ⊕ B) ⊕ (B ⊕ B))) :=
    (finCongr hc.symm).trans (Fintype.equivFin _).symm
  refine ⟨J.comap f, ?_, ?_⟩
  · rw [e_comap]
    simp [J, eu, ev, A, B, Fintype.card_sum]
    ring
  · intro x
    rw [t_comap]
    obtain (x | x) | (x | x) := f x <;>
      simp [J, du, dv, eu, ev, U, V, A, B, Fintype.card_sum] <;> ring

noncomputable def rho : ℝ := 447720 / 571536
noncomputable def cutoff : ℝ := 45004 / 100000

lemma choose_eq (n : ℕ) : 2 * n.choose 2 = n*(n-1) := by
  cases n with
  | zero => decide
  | succ n =>
    simpa [Nat.choose_one_right, Nat.mul_comm] using (Nat.add_one_mul_choose_eq n 1).symm

lemma lower_bound (ρ : ℝ) (n : ℕ) : BddBelow
    {t : ℝ | ∃ G : SimpleGraph (Fin n), ρ ≤ density G ∧
      t = (maxTriangleDegree G : ℝ) / ((n - 1).choose 2 : ℝ)} := by
  use 0
  rintro y ⟨G, _, rfl⟩
  positivity

lemma min_nonneg (ρ : ℝ) (n : ℕ) : 0 ≤ minNormalized ρ n := by
  unfold minNormalized
  apply Real.sInf_nonneg
  rintro y ⟨G, _, rfl⟩
  positivity

lemma actual_bound (k : ℕ) (hk : 1000 ≤ k) (G : SimpleGraph (Fin (756*k)))
    (he : 2 * G.edgeSet.ncard = 447720*k^2)
    (ht : ∀ x, 2 * triangleDegree G x ≤ 257208*k^2) :
    minNormalized rho (756*k) ≤ cutoff := by
  let n := 756*k
  have hn : 3 ≤ n := by dsimp [n]; omega
  have hpos : (0 : ℝ) < (n.choose 2 : ℝ) := by
    exact_mod_cast (Nat.choose_pos (show 2 ≤ n by omega))
  have hpos' : (0 : ℝ) < ((n-1).choose 2 : ℝ) := by
    exact_mod_cast (Nat.choose_pos (show 2 ≤ n-1 by omega))
  have hden : rho ≤ density G := by
    unfold density
    apply (le_div_iff₀ hpos).2
    have he' : (2 : ℝ) * (G.edgeSet.ncard : ℝ) = 447720*(k : ℝ)^2 := by exact_mod_cast he
    have hchN : 2 * n.choose 2 ≤ n^2 := by
      rw [choose_eq, pow_two]
      exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
    have hch : (2 : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hchN
    have hb := mul_le_mul_of_nonneg_left hch (show 0 ≤ rho by norm_num [rho])
    have heq : rho * (n : ℝ)^2 = 447720 * (k : ℝ)^2 := by
      dsimp [n, rho]
      push_cast
      ring
    rw [heq, ← he'] at hb
    change rho * (n.choose 2 : ℝ) ≤ _
    linarith
  have hmax : 2 * maxTriangleDegree G ≤ 257208*k^2 := by
    have h : maxTriangleDegree G ≤ 257208*k^2 / 2 := by
      unfold maxTriangleDegree
      apply csSup_le
      · exact ⟨_, ⟨⟨0, by change 0 < n; omega⟩, rfl⟩⟩
      · rintro _ ⟨x, rfl⟩
        have := ht x
        omega
    omega
  have hmin : minNormalized rho n ≤ (maxTriangleDegree G : ℝ) / ((n-1).choose 2 : ℝ) :=
    csInf_le (lower_bound rho n) ⟨G, hden, rfl⟩
  refine hmin.trans ((div_le_iff₀ hpos').2 ?_)
  have hmaxR : (2 : ℝ) * (maxTriangleDegree G : ℝ) ≤ 257208*(k : ℝ)^2 := by
    exact_mod_cast hmax
  have hchoose : (2 : ℝ) * ((n-1).choose 2 : ℝ) = ((n : ℝ)-1)*((n : ℝ)-2) := by
    have hs : ((n-1)-1 : ℕ) = n-2 := by omega
    have hc := choose_eq (n-1)
    rw [hs] at hc
    have hh : (2 : ℝ) * ((n-1).choose 2 : ℝ) = ((n-1 : ℕ) : ℝ)*((n-2 : ℕ) : ℝ) := by
      exact_mod_cast hc
    simpa only [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_one, Nat.cast_ofNat] using hh
  have hkR : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hpoly : 257208*(k : ℝ)^2 ≤ cutoff * (((n : ℝ)-1)*((n : ℝ)-2)) := by
    dsimp [cutoff, n]
    push_cast
    nlinarith only [mul_nonneg (sub_nonneg.mpr hkR) hk0, hkR]
  rw [← hchoose] at hpoly
  linarith

lemma tau_bound : tau rho ≤ cutoff := by
  unfold tau
  apply Filter.liminf_le_of_frequently_le
  · rw [Filter.frequently_atTop]
    intro N
    obtain ⟨G, hG, ht⟩ := construction (N+1000) (by omega)
    rw [e_eq] at hG
    refine ⟨_, by omega, actual_bound (N+1000) (by omega) G hG ?_⟩
    intro x
    rw [← ht x]
    exact triangle_bound G x
  · exact Filter.isBoundedUnder_of ⟨0, min_nonneg rho⟩

end OMA.Counter

open OMA.Counter OMA.S_arxiv_1901_09560

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1901_09560.main) := by
  intro h
  have he := h.2 4 (by norm_num) rho
  have heq : tau rho = predicted 4 rho := he (by norm_num [rho]) (by norm_num [rho])
  have hg : cutoff < predicted 4 rho := by norm_num [cutoff, predicted, rho]
  exact (not_le_of_gt hg) (heq ▸ tau_bound)
