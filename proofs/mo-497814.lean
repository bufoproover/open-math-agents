import OMAStatements.S_mo_497814

namespace Squares
open Polynomial OMA.S_mo_497814
abbrev F := ZMod 2
abbrev P := Polynomial F
noncomputable abbrev z : P := X * (X + 1)

lemma luc (n m : ℕ) : (n.choose m : F) = ((n%2).choose (m%2) : F) * ((n/2).choose (m/2) : F) := by
  rw [← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2))

lemma compChoose (k n m : ℕ) (hn : n+m+1 = 2^k) : (n.choose m : F) = if m=0 then 1 else 0 := by
  induction k generalizing n m with
  | zero => simp_all
  | succ k ih =>
    rw [pow_succ] at hn
    have ht : n/2 + m/2 + 1 = 2^k := by omega
    rw [luc, ih _ _ ht]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · have hnz : m/2 = 0 ↔ m = 0 := by omega
      simp [h, hnz]
    · have h₁ : n%2 = 0 := by omega
      simp [h, h₁, show m≠0 by omega]

lemma residueZ (k n : ℕ) : (z^n).coeff (2^k-1) = if n=2^k-1 then 1 else 0 := by
  have hp : 0 < 2^k := by positivity
  rw [mul_pow, coeff_X_pow_mul']
  split_ifs with h h' h'
  · simp [h', coeff_X_add_one_pow]
  · rw [coeff_X_add_one_pow, compChoose k]
    · simp [show 2^k-1-n ≠ 0 by omega]
    · omega
  · omega
  · rfl

lemma rhsCoeff (a b k t : ℕ) (hab : a<2*b) (ha : a<2^k) (ht : t ≤ a+b) :
    (z^(2^k-1-a) * ((X+1)^(a+b-t) * X^(2*t))).coeff (2^k-1) =
      if 2*t ≤ a then ((b-t-1).choose (a-2*t) : F) else 0 := by
  have he : z^(2^k-1-a) * ((X+1)^(a+b-t) * X^(2*t)) = X^(2^k-1-a+2*t) * (X+1)^(2^k-1-a+(a+b-t)) := by rw [mul_pow, pow_add, pow_add]; ring
  rw [he, coeff_X_pow_mul']
  split_ifs with h h' h'
  · have e : 2^k - 1 - (2^k - 1 - a + 2*t) = a-2*t := by omega
    have f : 2^k-1-a+(a+b-t) = (b-t-1) + 2^k := by omega
    rw [e, f, pow_add, add_pow_char_pow]
    rw [one_pow, mul_add, coeff_add, coeff_mul_X_pow', mul_one, if_neg (by omega), zero_add, coeff_X_add_one_pow]
  · omega
  · omega
  · rfl

lemma extract (V : ℕ → F) (a b : ℕ) (hab : a < 2*b)
    (H : ∑ t ∈ Finset.range (a+b+1), z^(a+b-t) * C (V t) =
         ∑ t ∈ Finset.range (a+b+1), ((X+1)^(a+b-t) * X^(2*t)) * C (V t)) :
    V b = ∑ t ∈ Finset.range (a/2+1), ((b-t-1).choose (a-2*t) : F) * V t := by
  let k := a+1
  have ha : a < 2^k := by dsimp [k]; exact lt_trans (Nat.lt_succ_self a) (Nat.lt_two_pow_self)
  have eq := congrArg (fun p : P => (z^(2^k-1-a)*p).coeff (2^k-1)) H
  simp only [Finset.mul_sum, ← mul_assoc, ← pow_add, finsetSum_coeff, coeff_mul_C, residueZ] at eq
  have hl : (∑ t ∈ Finset.range (a+b+1), (if 2^k-1-a+(a+b-t)=2^k-1 then (1:F) else 0)*V t) = V b := by
    rw [Finset.sum_eq_single b]
    · rw [if_pos (by omega),one_mul]
    · intro t ht ne; simp only [Finset.mem_range] at ht; simp [show 2^k-1-a+(a+b-t)≠2^k-1 by omega]
    · simp
  rw [hl] at eq
  rw [eq, ← Finset.sum_subset (s₁ := Finset.range (a/2+1)) (s₂ := Finset.range (a+b+1))]
  · apply Finset.sum_congr rfl
    intro t ht
    simp only [Finset.mem_range] at ht
    rw [mul_assoc, rhsCoeff a b k t hab ha (by omega), if_pos (by omega)]
  · exact Finset.range_mono (by omega)
  · intro t ht hn
    simp only [Finset.mem_range] at ht hn
    rw [mul_assoc, rhsCoeff a b k t hab ha (by omega), if_neg (by omega), zero_mul]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : ℕ}
abbrev Cnt (H : ℕ) := Fin (H+1)
abbrev St (ι : Type) (H : ℕ) := ι → Cnt H
abbrev PM (ι : Type) (H : ℕ) := Matrix (St ι H) (St ι H) P
abbrev Mat (ι : Type) (H : ℕ) := Matrix (St ι H) (St ι H) F

noncomputable def cell (x : P) (s t : Cnt H) : P := if s = t then 1 else if s.val = t.val+1 then x^(2^t.val) else 0

noncomputable def tot (x : P) : PM ι H := fun s t => ∏ i, cell x (s i) (t i)
lemma local_mul (s t : Cnt H) (p q : P) :
    ∑ u, cell p s u * cell q u t = cell p s t + (if s.val=t.val+1 then q^(2^t.val) else 0) +
      (if s.val=t.val+2 then p^(2^(t.val+1))*q^(2^t.val) else 0) := by
  classical
  by_cases h : t.val+1 < H+1
  · let v : Cnt H := ⟨t.val+1,h⟩
    have hv : v ≠ t := by intro e; have := congrArg Fin.val e; dsimp [v] at this; omega
    have he : ∀ u : Cnt H, cell q u t = (if u=t then 1 else 0) + (if u=v then q^(2^t.val) else 0) := by
      intro u
      by_cases e : u=t
      · simp [cell,e,hv.symm]
      · have heq : u.val=t.val+1 ↔ u=v := (@Fin.ext_iff _ u v).symm
        simp [cell,e,heq]
    simp only [he, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have es : s=v ↔ s.val=t.val+1 := Fin.ext_iff
    conv_lhs => arg 2; lhs; unfold cell; simp only [es]
    change cell p s t + (if s.val=t.val+1 then 1 else if s.val=t.val+2 then p^(2^(t.val+1)) else 0)*_ = _
    by_cases h₁ : s.val=t.val+1
    · simp only [if_pos h₁, if_neg (show s.val≠t.val+2 by omega), one_mul, add_zero]
    · by_cases h₂ : s.val=t.val+2
      · simp only [if_neg h₁, if_pos h₂, add_zero]
      · simp only [if_neg h₁, if_neg h₂, add_zero, zero_mul]
  · have he : ∀ u : Cnt H, cell q u t = if u=t then 1 else 0 := by
      intro u
      have hu := u.isLt
      simp [cell, show u.val ≠ t.val+1 by omega]
    have hs := s.isLt
    simp [he, mul_ite, show s.val ≠ t.val+1 by omega, show s.val ≠ t.val+2 by omega]

lemma local_bm (s t : Cnt H) : ∑ u, cell z s u * cell 1 u t = ∑ u, cell (X+1) s u * cell (X^2) u t := by
  rw [local_mul, local_mul]
  simp only [cell, one_pow, mul_one]
  by_cases e : s=t
  · simp [e]
  · by_cases h : s.val=t.val+1
    · have hn : s.val ≠ t.val+2 := by omega
      simp only [if_neg e, if_pos h, if_neg hn, add_zero]
      calc
        _ = (z+1)^(2^t.val) := by rw [add_pow_char_pow, one_pow]
        _ = ((X+1)^ (2^t.val) + (X^2)^(2^t.val) : P) := by rw [← add_pow_char_pow]; congr 1; ring
    · simp only [e,h,if_false,add_zero,zero_add]
      split <;> simp [z, mul_pow, pow_succ, pow_mul] <;> ring

lemma bm : (tot z : PM ι H) * tot 1 = tot (X+1) * tot (X^2) := by
  classical
  ext s t : 1
  simp only [Matrix.mul_apply, tot, ← Finset.prod_mul_distrib]
  convert congrArg (fun f : ι → P => ∏ i, f i) (funext (fun i => local_bm (s i) (t i))) using 1 <;>
    simpa using (Fintype.prod_sum (fun i (u : Cnt H) => cell _ (s i) u * cell _ u (t i))).symm

def wt (s : St ι H) : ℕ := ∑ i, 2^(s i).val
def arrow (s t : St ι H) := ∀ i, s i = t i ∨ (s i).val = (t i).val+1
instance (s t : St ι H) : Decidable (arrow s t) := inferInstanceAs (Decidable (∀ i, _))
lemma wt_le {s t : St ι H} (h : arrow s t) : wt t ≤ wt s := by
  apply Finset.sum_le_sum; intro i hi; apply Nat.pow_le_pow_right (by decide); rcases h i with e|e <;> simp [e]

lemma tot_eq (p : P) (s t : St ι H) : tot p s t = if arrow s t then p^(wt s - wt t) else 0 := by
  classical
  split_ifs with h
  · change (∏ i, cell _ _ _) = _
    have he i : cell p (s i) (t i) = p^(2^(s i).val-2^(t i).val) := by
      rcases h i with e|e
      · simp [cell,e]
      · have en : s i ≠ t i := by intro he; rw [he] at e; omega
        simp [cell, if_neg en, e, pow_succ, Nat.mul_two]
    simp_rw [he]
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_tsub_distrib]
    · rfl
    · intro i hi; apply Nat.pow_le_pow_right (by decide); rcases h i with e|e <;> simp [e]
  · obtain ⟨i,hi⟩ : ∃ i, ¬(s i=t i ∨ (s i).val=(t i).val+1) := by simpa [arrow] using h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [cell, (not_or.mp hi).1, (not_or.mp hi).2])

def M (n : ℕ) : Mat ι H := fun s t => if arrow s t ∧ wt s = wt t + n then 1 else 0

lemma conv_tot (p q : P) (D : ℕ) (s v : St ι H) (hs : wt s = wt v + D) :
    (∑ t ∈ Finset.range (D+1), (p^(D-t)*q^t)*C ((M (D-t) * M t : Mat ι H) s v)) = (tot p * tot q : PM ι H) s v := by
  classical
  simp only [Matrix.mul_apply, map_sum, Finset.mul_sum, map_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [tot_eq, tot_eq]
  by_cases h₁ : arrow s u <;> by_cases h₂ : arrow u v
  · have hw₁ := wt_le h₁
    have hw₂ := wt_le h₂
    have h₃ : wt s - wt u = D-(wt u-wt v) := by omega
    rw [if_pos h₁, if_pos h₂, Finset.sum_eq_single (wt u-wt v), h₃]
    · simp only [M,if_pos (And.intro h₁ (show wt s = wt u+(D-(wt u-wt v)) by omega)), if_pos (And.intro h₂ (show wt u = wt v + (wt u-wt v) by omega)),map_one, mul_one]
    · intro t ht hn; simp [M,h₂, show wt u ≠ wt v + t by omega]
    · intro hn; simp only [Finset.mem_range] at hn; omega
  all_goals simp [M,h₁,h₂]

lemma Mzero : (M 0 : Mat ι H) = 1 := by
  classical
  ext s t : 1
  rw [Matrix.one_apply]
  by_cases e : s=t
  · simp [M,e,arrow]
  · simp only [M, if_neg e]; apply if_neg; rintro ⟨ha, he⟩
    obtain ⟨i,hi⟩ : ∃ i, s i ≠ t i := Function.ne_iff.mp e
    have h := Finset.sum_lt_sum (s := Finset.univ) (f := fun i => 2^(t i).val) (g := fun i => 2^(s i).val)
    have hh : wt t < wt s := h (by intro j hj; apply Nat.pow_le_pow_right (by decide); rcases ha j with h|h <;> simp [h]) ⟨i, Finset.mem_univ _, Nat.pow_lt_pow_right (by decide) (by have := (ha i).resolve_left hi; omega)⟩
    omega

lemma pair_off (a b : ℕ) (s v : St ι H) (hd : wt s ≠ wt v + (a+b)) : (M a * M b : Mat ι H) s v = 0 := by
  rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro u _
  by_cases h : wt s = wt u + a
  · simp [M, show wt u ≠ wt v+b by omega]
  · simp [M,h]

lemma mat_adem (a b : ℕ) (hab : a<2*b) : (M a : Mat ι H)*M b = ∑ t ∈ Finset.range (a/2+1), ((b-t-1).choose (a-2*t) : F) • (M (a+b-t)*M t) := by
  ext s v : 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hs : wt s = wt v + (a+b)
  · let V (t : ℕ) := (M (a+b-t)*M t : Mat ι H) s v
    have he := extract V a b hab (by
      have l := conv_tot z 1 (a+b) s v hs
      have r := conv_tot (X+1) (X^2) (a+b) s v hs
      rw [bm] at l
      simpa [V, ← pow_mul] using l.trans r.symm)
    simpa [V] using he
  · rw [pair_off a b s v hs]
    symm; apply Finset.sum_eq_zero; intro t ht
    simp only [Finset.mem_range] at ht
    rw [pair_off _ _ s v (by omega),mul_zero]

def gain : ℕ → ℕ | 0 => 0 | n+1 => 2^n
def peak (s : List ℕ) := (s.map gain).sum
def code : List ℕ → List ℕ → Prop
  | [],s => peak s = 0
  | a::l,s => peak s = a ∧ code l (s.map Nat.pred)

lemma code_pad (l s : List ℕ) (n : ℕ) (h : code l s) : code l (s ++ List.replicate n 0) := by
  induction l generalizing s with
  | nil => simpa [code,peak,gain] using h
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := h
    refine ⟨?_, ?_⟩
    · simpa [peak,gain] using ha
    · simpa using ih _ hl

lemma peak_succ (s : List ℕ) (hpos : ∀ i ∈ s, 0 < i) : peak (s.map Nat.succ) = 2 * peak s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    have hb := hpos b (by simp)
    have et := ih (fun i hi => hpos i (by simp [hi]))
    cases b with
    | zero => omega
    | succ b => simp [peak,gain,pow_succ] at et ⊢; omega

lemma realize (I : List ℕ) (ha : Admissible I) : ∃ s : List ℕ, (∀ i ∈ s, 0 < i) ∧ code I s := by
  induction I with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons a l ih =>
    have ht : Admissible l := ⟨fun i hi => ha.1 i (.tail _ hi), ha.2.tail⟩
    obtain ⟨s,hpos,hs⟩ := ih ht
    have hp : 2*peak s ≤ a := by
      cases l with
      | nil => simp [code] at hs; omega
      | cons b l => have := (List.isChain_cons_cons.mp ha.2).1; have hh : peak s = b := hs.1; omega
    let n := a-2*peak s
    refine ⟨s.map Nat.succ ++ List.replicate n 1, ?_, ?_, ?_⟩
    · simp; rintro i (⟨b,hb,rfl⟩ | ⟨_,rfl⟩) <;> omega
    · have hmul := peak_succ s hpos
      change peak (s.map Nat.succ ++ List.replicate n 1) = a
      simpa [peak, gain, n] using (show peak (s.map Nat.succ) + n = a by omega)
    · simpa [List.map_map, show Nat.pred ∘ Nat.succ = id from rfl] using code_pad _ _ n hs

def down (s : St ι H) : St ι H := fun i => ⟨(s i).val.pred, lt_of_le_of_lt (Nat.pred_le _) (s i).isLt⟩
def topN (s : St ι H) := ∑ i, gain (s i).val

lemma step_down (s : St ι H) : arrow s (down s) := by
  intro i
  by_cases h : (s i).val=0
  · left; apply Fin.ext; simp [down,h]
  · right; simp [down]; omega

lemma wt_down (s : St ι H) : wt s = wt (down s) + topN s := by
  simp only [wt,topN, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _; change 2^(s i).val = 2^(s i).val.pred + gain (s i).val
  cases (s i).val with
  | zero => decide
  | succ n => simp [gain,pow_succ,Nat.mul_two]

lemma wt_min {s t : St ι H} (h : arrow s t) (hn : t≠down s) : wt (down s) < wt t := by
  have ge i : (down s i).val ≤ (t i).val := by rcases h i with e|e <;> simp [down,e]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  apply Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ i, Nat.pow_lt_pow_right (by decide) (lt_of_le_of_ne (ge i) (by intro e; exact hi (Fin.ext e.symm)))⟩
  intro i _; exact Nat.pow_le_pow_right (by decide) (ge i)

lemma biggest (s t : St ι H) (a : ℕ) (h : topN s ≤ a) : M a s t = if a=topN s ∧ t=down s then 1 else 0 := by
  have hd := wt_down s
  by_cases ht : t=down s
  · subst t; have he : wt s = wt (down s) + a ↔ a = topN s := by omega
    simp [M,step_down,he]
  · simp only [M,ht,and_false,if_false]; apply if_neg; rintro ⟨ha,hh⟩; have := wt_min ha ht; omega

variable {m : ℕ}
def bag (s : St (Fin m) H) := List.ofFn (fun i => (s i).val)
lemma bag_peak (s : St (Fin m) H) : peak (bag s) = topN s := by simp [peak,bag,topN,List.sum_ofFn,Function.comp_def]
lemma bag_down (s : St (Fin m) H) : bag (down s) = (bag s).map Nat.pred := by simp [bag,down,Function.comp_def]

def mw (l : List ℕ) : Mat (Fin m) H := (l.map M).prod

lemma first_row (a : ℕ) (l : List ℕ) (s v : St (Fin m) H) (ha : topN s ≤ a) : mw (a::l) s v = if a=topN s then mw l (down s) v else 0 := by
  classical
  change (M a * mw l : Mat (Fin m) H) s v = _
  rw [Matrix.mul_apply]
  simp_rw [biggest s _ a ha]
  by_cases h : a=topN s <;> simp [h,ite_mul]

lemma tri (I : List ℕ) (s : St (Fin m) H) (hc : code I (bag s)) : ∃ v, mw I s v = 1 ∧
    ∀ J : List ℕ, (∀ i ∈ J, 0 < i) → I < J → mw J s v = 0 := by
  induction I generalizing s with
  | nil =>
    have hs : topN s = 0 := by simpa [code,bag_peak] using hc
    refine ⟨s,by simp [mw],?_⟩
    intro J hpos hJ
    cases J with
    | nil => exact (lt_irrefl _ hJ).elim
    | cons a l =>
      have ha := hpos a (by simp)
      rw [first_row _ _ _ _ (by omega),if_neg (by omega)]
  | cons a l ih =>
    have ha : a = topN s := by simpa [bag_peak] using hc.1.symm
    obtain ⟨v,hv,hh⟩ := ih (down s) (by rw [bag_down]; exact hc.2)
    refine ⟨v,?_,?_⟩
    · rwa [first_row _ _ _ _ ha.ge, if_pos ha]
    · intro J hpos hJ
      cases J with
      | nil => cases hJ
      | cons b J =>
        cases hJ with
        | rel h => rw [first_row _ _ _ _ (by omega), if_neg (by omega)]
        | cons h => rw [first_row _ _ _ _ ha.ge, if_pos ha]; exact hh J (fun i hi => hpos i (.tail _ hi)) h

def rhs (a b : ℕ) : WordAlgebra := ∑ t ∈ Finset.range (a/2+1), ((b-t-1).choose (a-2*t) : F) • (Sq (a+b-t) * Sq t)
def Rel (x y : WordAlgebra) : Prop := (x = Sq 0 ∧ y = 1) ∨ ∃ a b : ℕ, a < 2*b ∧ x = Sq a * Sq b ∧ y = rhs a b

abbrev Q := RingQuot Rel
abbrev mkQ := RingQuot.mkAlgHom F Rel
noncomputable def w (l : List ℕ) : Q := mkQ (sqWord l)
noncomputable abbrev lc := Finsupp.linearCombination F w
noncomputable abbrev space (S : Set (List ℕ)) := (Finsupp.supported F F S).map lc

noncomputable def rep : WordAlgebra →ₐ[F] Mat (Fin m) H := FreeAlgebra.lift F M
lemma rep_gen (a : ℕ) : rep (Sq a) = (M a : Mat (Fin m) H) := by simp [rep,Sq]
lemma rep_word (l : List ℕ) : rep (sqWord l) = (mw l : Mat (Fin m) H) := by
  induction l with
  | nil => simp [sqWord,mw]
  | cons a l ih => change rep (Sq a * sqWord l) = M a * mw l; rw [map_mul,rep_gen,ih]

lemma rep_rel ⦃x y⦄ (hh : Rel x y) : (rep x : Mat (Fin m) H) = rep y := by
  rcases hh with ⟨rfl,rfl⟩ | ⟨a,b,hab,rfl,rfl⟩
  · rw [rep_gen, map_one, Mzero]
  · simpa only [rhs,map_sum,map_smul,map_mul,rep_gen] using mat_adem (ι := Fin m) (H := H) a b hab

lemma rep_sep (s v : St (Fin m) H) : ∃ f : Q →ₗ[F] F, ∀ l, f (w l) = mw l s v := by
  let g := RingQuot.liftAlgHom F ⟨(rep : WordAlgebra →ₐ[F] Mat (Fin m) H), rep_rel⟩
  let f : Q →ₗ[F] F := { toFun := fun x => g x s v, map_add' := fun x y => by simp, map_smul' := fun x y => by simp }
  refine ⟨f,?_⟩
  intro l
  change g (mkQ (sqWord l)) s v = _
  simp only [g,RingQuot.liftAlgHom_mkAlgHom_apply,rep_word]

lemma sep (I : List ℕ) (ha : Admissible I) : ∃ f : Q →ₗ[F] F, f (w I) = 1 ∧ ∀ J, Admissible J → I < J → f (w J) = 0 := by
  obtain ⟨l,_,hl⟩ := realize I ha
  let s : St (Fin l.length) l.sum := fun i => ⟨l[i.val], Nat.lt_succ_of_le (List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.getElem_mem _))⟩
  obtain ⟨v,hv,hJ⟩ := tri I s (by simpa [bag,s] using hl)
  obtain ⟨f,hf⟩ := rep_sep s v
  exact ⟨f,(hf _).trans hv,fun J ha h => (hf _).trans (hJ J ha.1 h)⟩

lemma kill {x : WordAlgebra} (h : x ∈ ademIdeal) : mkQ x = 0 := by
  have hle : ademIdeal ≤ TwoSidedIdeal.ker mkQ := by
    apply TwoSidedIdeal.span_le.mpr
    intro y hy
    apply (TwoSidedIdeal.mem_ker mkQ).2
    rcases hy with hy | ⟨a,b,hab,rfl⟩
    · have he : y = Sq 0 - 1 := hy
      rw [he, map_sub, RingQuot.mkAlgHom_rel F (show Rel (Sq 0) 1 from Or.inl ⟨rfl,rfl⟩), sub_self]
    · change mkQ (Sq a * Sq b - rhs a b) = 0
      rw [map_sub, RingQuot.mkAlgHom_rel F (show Rel (Sq a * Sq b) (rhs a b) from Or.inr ⟨a,b,hab,rfl,rfl⟩),sub_self]
  exact (TwoSidedIdeal.mem_ker mkQ).1 (hle h)

lemma qeq (n : ℕ) (I : List ℕ) (s : Finset (List ℕ)) (h : Sq n * sqWord I - (∑ J ∈ s, sqWord J) ∈ ademIdeal) : w (n::I) = lc (∑ j ∈ s, Finsupp.single j 1) := by
  have he := kill h
  rw [map_sub, sub_eq_zero, map_sum] at he
  simpa [w, sqWord] using he

lemma mem_coeff (s : Finset (List ℕ)) (j : List ℕ) : j ∈ (∑ i ∈ s, (Finsupp.single i (1:F))).support ↔ j ∈ s := by
  classical
  rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply]
  by_cases hj : j ∈ s
  · rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro i hi hij; simp [hij]
    · exact fun h => (h hj).elim
  · rw [Finset.sum_eq_zero]; exact by simp [hj]
    intro i hi
    have hne : i ≠ j := by rintro rfl; exact hj hi
    simp [hne]

lemma unique (d : List ℕ →₀ F) (hz : lc d = 0) (ha : ∀ j ∈ d.support, Admissible j) : d = 0 := by
  classical
  by_contra hn
  have hne : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hn
  let i := d.support.min' hne
  have hi : i ∈ d.support := Finset.min'_mem _ _
  obtain ⟨f,hf,hh⟩ := sep i (ha i hi)
  have he := congrArg f hz
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, map_zero, smul_eq_mul] at he
  rw [Finset.sum_eq_single i, hf, mul_one] at he
  · exact (Finsupp.mem_support_iff.mp hi) he
  · intro j hj hji; rw [hh j (ha j hj) (lt_of_le_of_ne (Finset.min'_le _ _ hj) hji.symm),mul_zero]
  · exact fun h => (h hi).elim

lemma finish (l : List ℕ) (c : List ℕ →₀ F) (hec : w l = lc c) (hac : ∀ i ∈ c.support, Admissible i) (S : Set (List ℕ))
    (hs : ∀ i ∈ S, Admissible i) (hm : w l ∈ space S) : ∀ j ∈ c.support, j ∈ S := by
  obtain ⟨e,he,heq⟩ := hm
  have hes : (e.support : Set _) ⊆ S := he
  have hd := unique (c-e) (by rw [map_sub, heq, hec, sub_self]) (by
    intro j hj
    by_cases hc : j ∈ c.support
    · exact hac j hc
    · apply hs _ (hes ?_)
      contrapose! hj
      simp_all [Finsupp.mem_support_iff])
  rw [sub_eq_zero.mp hd]
  exact fun _ hj => hes hj

def mom : List ℕ → ℕ | [] => 0 | _::l => mom l + l.sum + 1
lemma mom_app (p : List ℕ) {x y : List ℕ} (h : x.sum = y.sum) (hm : mom x < mom y) : mom (p++x) < mom (p++y) := by
  induction p with
  | nil => exact hm
  | cons a p ih => simp only [List.cons_append,mom,List.sum_append,h]; omega

lemma split_bad (l : List ℕ) : Admissible l ∨ (∃ p r, l = p ++ 0 :: r) ∨ ∃ p r a b, a < 2*b ∧ l = p ++ a :: b :: r := by
  induction l with
  | nil => exact Or.inl (by simp [Admissible])
  | cons a l ih =>
    rcases ih with ha|⟨p,r,rfl⟩|⟨p,r,x,y,h,rfl⟩
    · by_cases hz : a = 0
      · exact Or.inr (Or.inl ⟨[],l,by simp [hz]⟩)
      cases l with
      | nil => exact Or.inl (by simp [Admissible,Nat.pos_of_ne_zero hz])
      | cons b r =>
        by_cases hb : 2*b ≤ a
        · refine Or.inl ⟨?_, List.isChain_cons_cons.mpr ⟨hb,ha.2⟩⟩
          intro i hi; rcases List.mem_cons.mp hi with rfl|h; exact Nat.pos_of_ne_zero hz; exact ha.1 _ h
        · exact Or.inr (Or.inr ⟨[],r,a,b,by omega,rfl⟩)
    · exact Or.inr (Or.inl ⟨a::p,r,rfl⟩)
    · exact Or.inr (Or.inr ⟨a::p,r,x,y,h,rfl⟩)

lemma w_app (p l : List ℕ) : w (p++l) = w p * w l := by simp [w,sqWord]
lemma w_zero (p l : List ℕ) : w (p ++ 0 :: l) = w (p++l) := by
  rw [w_app,w_app]
  simp only [w,sqWord,List.map_cons,List.prod_cons,map_mul]
  rw [RingQuot.mkAlgHom_rel F (show Rel (Sq 0) 1 from Or.inl ⟨rfl,rfl⟩), map_one, one_mul]
lemma w_adem (p l : List ℕ) (a b : ℕ) (hab : a < 2*b) : w (p ++ a :: b :: l) =
    ∑ t ∈ Finset.range (a/2+1), ((b-t-1).choose (a-2*t) : F) • w (p ++ (a+b-t) :: t :: l) := by
  have h : Rel (Sq a * Sq b) (rhs a b) := Or.inr ⟨a,b,hab,rfl,rfl⟩
  have e := congrArg (fun x => w p * x * w l) (RingQuot.mkAlgHom_rel F h)
  simp only [rhs,map_sum,map_smul,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc] at e
  simpa only [w, sqWord, List.map_append, List.prod_append, List.map_cons,List.prod_cons, map_mul, mul_assoc] using e

lemma norm_mem (S : Set (List ℕ)) (keep : List ℕ → Prop)
    (hend : ∀ l, keep l → Admissible l → l ∈ S)
    (hz : ∀ p l, keep (p ++ 0 :: l) → keep (p ++ l))
    (hr : ∀ p l a b t, a<2*b → t≤a/2 → ((b-t-1).choose (a-2*t) : F) ≠ 0 → keep (p++a::b::l) → keep (p++(a+b-t)::t::l))
    (l : List ℕ) (hk : keep l) : w l ∈ space S := by
  induction l using (measure mom).wf.induction with
  | h l ih =>
    rcases split_bad l with ha|⟨p,r,rfl⟩|⟨p,r,a,b,hab,rfl⟩
    · exact ⟨Finsupp.single l 1,Finsupp.single_mem_supported _ _ (hend _ hk ha),by simp⟩
    · rw [w_zero]; apply ih _ (mom_app _ (by simp) (by simp [mom])) (hz _ _ hk)
    · rw [w_adem _ _ _ _ hab]; apply Submodule.sum_mem; intro t ht
      have ht' : t ≤ a/2 := by simpa using ht
      by_cases hc : ((b-t-1).choose (a-2*t) : F) = 0
      · simp [hc]
      apply Submodule.smul_mem
      apply ih _ _ (hr p r a b t hab ht' hc hk)
      apply mom_app
      · simp only [List.sum_cons]; omega
      · simp only [mom,List.sum_cons]; omega

def high (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => (if d + l.sum ≤ a then 1 else 0) + high d l

lemma indicator_le {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (if P then 1 else 0 : ℕ) ≤ (if Q then 1 else 0) := by
  by_cases hp : P <;> simp [hp, h]

lemma pair_high (d a b t : ℕ) (l : List ℕ) (hab : a < 2*b) (ht : t ≤ a/2)
    (hc : (Nat.choose (b-t-1) (a-2*t) : F) ≠ 0) :
    high d (a :: b :: l) ≤ high d ((a+b-t) :: t :: l) := by
  have h : a-2*t ≤ b-t-1 := by
    by_contra! h
    simp [Nat.choose_eq_zero_of_lt h] at hc
  simp only [high]
  conv_lhs => rw [Nat.add_left_comm]
  apply Nat.add_le_add
  · apply indicator_le
    simp only [List.sum_cons]
    omega
  · apply Nat.add_le_add_right
    apply indicator_le
    simp only [List.sum_cons]
    omega

lemma pref (d : ℕ) {x y : List ℕ} (hs : x.sum = y.sum) (hh : high d x ≤ high d y)
    (p : List ℕ) : high d (p ++ x) ≤ high d (p ++ y) := by
  induction p with
  | nil => exact hh
  | cons a p ih => simpa only [List.cons_append, high, List.sum_append, hs] using
        (Nat.add_le_add_left ih (if d + (p.sum + y.sum) ≤ a then 1 else 0))

lemma admissible_bound {a : ℕ} {l : List ℕ} (ha : Admissible (a :: l)) :
    (a :: l).getLastD 0 + l.sum ≤ a := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    have hr := ha.2
    rw [List.isChain_cons_cons] at hr
    have hb := ih (a := b) ⟨fun i hi => ha.1 i (by simp [hi]), hr.2⟩
    have h := hr.1
    change (b :: l).getLastD 0 + (b + l.sum) ≤ a
    omega

lemma all_high {l : List ℕ} (ha : Admissible l) {d : ℕ} (hd : d ≤ l.getLastD 0) : high d l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h := admissible_bound ha
    have h₁ : d + l.sum ≤ a := by omega
    simp only [high, if_pos h₁, List.length_cons]
    cases l with
    | nil => rfl
    | cons b l =>
      have hr := ha.2
      rw [List.isChain_cons_cons] at hr
      rw [ih ⟨fun i hi => ha.1 i (by simp [hi]), hr.2⟩ (by simpa using hd)]
      omega

lemma last_of_high (d : ℕ) {l : List ℕ} (hn : l ≠ []) (h : l.length ≤ high d l) : d ≤ l.getLastD 0 := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    simp only [high, List.length_cons] at h
    cases l with
    | nil =>
      by_contra! hbad
      simp at hbad
      simp [high, not_le.mpr hbad] at h
    | cons b l =>
      apply ih (by simp)
      split at h <;> omega

lemma lastD (l : List ℕ) : l.getLast?.getD 0 = l.getLastD 0 := by cases l <;> rfl

end Squares

open Squares OMA.S_mo_497814

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_497814.main := by
  intro n I s hI ha has he J hj hJ
  rw [lastD,lastD]
  let d := I.getLastD 0
  by_cases hd : 0 < d
  · let keep := fun l => I.length ≤ high d l
    let S := {l : List ℕ | Admissible l ∧ keep l}
    have hs : w (n::I) ∈ space S := by
      apply norm_mem S keep (fun _ hh ha => ⟨ha,hh⟩)
      · intro p l h
        apply h.trans (pref _ (by simp) _ _)
        simp [high, show ¬d + l.sum ≤ 0 by omega]
      · intro p l a b t hab ht hc h
        apply h.trans (pref _ _ (pair_high d a b t l hab ht hc) _)
        simp only [List.sum_cons]; omega
      · change I.length ≤ (if _ then 1 else 0) + high d I
        rw [all_high ha (by rfl : d ≤ I.getLastD 0)]; omega
    have hm := finish _ _ (qeq n I s he) (fun j hj => has j ((mem_coeff s j).1 hj)) S (fun _ h => h.1) hs J ((mem_coeff s J).2 hj)
    have h : I.length ≤ high d J := hm.2
    have hn : J ≠ [] := by
      intro e
      subst J
      exact hI (List.length_eq_zero_iff.mp hJ.symm)
    apply last_of_high d hn
    rw [hJ]; exact h
  · change d ≤ _; omega