import OMAStatements.S_mo_200264

open Finset BigOperators OMA.S_mo_200264

namespace CounterShell

abbrev E := Fin 3 → ℝ
abbrev A := Fin 14
abbrev T := Fin 8 × Fin 3

def sign (s : Fin 8) (i : Fin 3) : ℤ := if s.val.testBit i.val then -1 else 1

def code (a : A) (i : Fin 3) : ℤ :=
  if a.val < 6 then
    if a.val / 2 = i.val then if a.val % 2 = 0 then 5 else -5 else 0
  else 2 * sign ⟨a.val - 6, by omega⟩ i

def axis (s : Fin 8) (i : Fin 3) : A :=
  ⟨2*i.val + (if s.val.testBit i.val then 1 else 0), by split <;> omega⟩

def cube (s : Fin 8) : A := ⟨s.val + 6, by omega⟩

def tri (t : T) : Finset A := insert (cube t.1) ((univ.erase t.2).image (axis t.1))

def coeff (t : T) (i : Fin 3) : ℤ := (if t.2 = i then 1 else 2) * sign t.1 i

def dotZ (t : T) (a : A) : ℤ := coeff t 0 * code a 0 + coeff t 1 * code a 1 + coeff t 2 * code a 2

def selfZ (a b : A) : ℤ := code a 0 * code b 0 + code a 1 * code b 1 + code a 2 * code b 2

def good (a b : A) : Prop := ∃ t : T, a ∈ tri t ∧ b ∈ tri t

instance (a b : A) : Decidable (good a b) := by unfold good; infer_instance

def l1Z (a b : A) : ℤ := |code a 0 + code b 0| + |code a 1 + code b 1| + |code a 2 + code b 2|

def R0 : Finset A := univ.filter (fun a => a.val < 6)
def B0 : Finset A := univ.filter (fun a => 6 ≤ a.val)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma support_cert : ∀ (t : T) (a : A), dotZ t a ≤ 10 ∧ (dotZ t a = 10 ↔ a ∈ tri t) := by decide

lemma self_cert : ∀ a b : A, b ≠ a → selfZ a b < selfZ a a := by decide

lemma inj_cert : ∀ a b : A, (∀ i : Fin 3, code a i = code b i) → a = b := by decide

lemma opp_cert : ∀ a : A, ∃ b : A, ∀ i : Fin 3, code b i = - code a i := by decide

lemma axes_cert : ∀ i : Fin 3, ∃ a b : A, ∀ j : Fin 3,
    code a j = (if j = i then 5 else 0) ∧ code b j = (if j = i then -5 else 0) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma pair_cert : ∀ a b : A, a ≠ b → good a b ∨ l1Z a b < 10 := by decide

lemma no_blue_pair : ∀ a ∈ B0, ∀ b ∈ B0, good a b → a = b := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma three_red : ∀ a ∈ R0, ∀ b ∈ R0, ∀ c ∈ R0, a ≠ b → a ≠ c → b ≠ c →
    good a b → good a c → good b c →
    ∃ d : A, ∀ i : Fin 3, 2 * (code a i + code b i + code c i) = 5 * code d i := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma blue_red_red : ∀ a ∈ B0, ∀ b ∈ R0, ∀ c ∈ R0, b ≠ c →
    good a b → good a c → good b c → ∃ t : T, a ∈ tri t ∧ b ∈ tri t ∧ c ∈ tri t := by decide

lemma all_good : ∀ a : A, good a a := by decide
lemma color : ∀ a : A, a ∈ R0 ∨ a ∈ B0 := by decide
lemma tri_card : ∀ t : T, (tri t).card = 3 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma tri_cert : ∀ t : T, ∃ b x y : A, b ∈ B0 ∧ x ∈ R0 ∧ y ∈ R0 ∧ x ≠ y ∧ tri t = {b,x,y} := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
lemma neighbor_cert : ∀ t : T, ∀ a ∈ tri t,
    ∃ u : T, a ∉ tri u ∧ (tri t).erase a ⊆ tri u := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma two_facets_cert : ∀ x ∈ R0, ∀ y ∈ R0, x ≠ y →
    ((univ : Finset T).filter (fun t => x ∈ tri t ∧ y ∈ tri t)).card ≤ 2 := by decide

lemma colors_disjoint : Disjoint R0 B0 := by decide

lemma colors_count : R0.card + 1 < B0.card := by decide

def pt (a : A) (i : Fin 3) : ℝ := code a i

lemma pt_inj : Function.Injective pt := by
  intro a b h
  apply inj_cert
  intro i
  have h' := congrFun h i
  change (code a i : ℝ) = (code b i : ℝ) at h'
  exact_mod_cast h'

def pte : A ↪ E := ⟨pt, pt_inj⟩

def V : Finset E := univ.map pte

def P : Set E := convexHull ℝ (V : Set E)

lemma ptV (a : A) : pt a ∈ V := mem_map.mpr ⟨a,mem_univ _,rfl⟩
lemma ptP (a : A) : pt a ∈ P := subset_convexHull ℝ (V : Set E) (ptV a)

lemma hull_slice {W U : Finset E} {l : E →ₗ[ℝ] ℝ} {c : ℝ}
    (hle : ∀ x ∈ W, l x ≤ c) (heq : ∀ x ∈ W, l x = c ↔ x ∈ U)
    (hUW : U ⊆ W) :
    convexHull ℝ (U : Set E) = {x ∈ convexHull ℝ (W : Set E) | l x = c} := by
  classical
  ext x
  constructor
  · intro h
    have hh : x ∈ convexHull ℝ (W : Set E) := convexHull_mono (by exact hUW) h
    obtain ⟨w,hw,hs,he⟩ := Finset.mem_convexHull'.mp h
    refine ⟨hh, ?_⟩
    rw [← he, map_sum]
    simp only [map_smul, smul_eq_mul]
    calc
      ∑ y ∈ U, w y * l y = ∑ y ∈ U, w y * c := sum_congr rfl (fun y hy => by rw [(heq y (hUW hy)).2 hy])
      _ = c := by rw [← Finset.sum_mul,hs,one_mul]
  · rintro ⟨hx, hcx⟩
    obtain ⟨w,hw,hs,he⟩ := Finset.mem_convexHull'.mp hx
    have he' := congrArg l he
    simp only [map_sum, map_smul, smul_eq_mul] at he'
    have hsum : ∑ y ∈ W, w y * (c - l y) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul,he',hcx,sub_self]
    have hz : ∀ y ∈ W, y ∉ U → w y = 0 := by
      intro y hy hyU
      have hnon : ∀ z ∈ W, 0 ≤ w z * (c - l z) :=
        fun z hz => mul_nonneg (hw z hz) (sub_nonneg.mpr (hle z hz))
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnon).mp hsum y hy
      exact (mul_eq_zero.mp hzero).resolve_right (by
        intro h
        exact hyU ((heq y hy).1 (sub_eq_zero.mp h).symm))
    refine Finset.mem_convexHull'.mpr ⟨w,fun y hy => hw y (hUW hy),?_,?_⟩
    · exact (Finset.sum_subset hUW hz).trans hs
    · exact (Finset.sum_subset (f := fun y => w y • y) hUW
        (fun y hy hyU => by rw [hz y hy hyU,zero_smul])).trans he

lemma support_le {W : Finset E} {l : E →ₗ[ℝ] ℝ} {c : ℝ}
    (hle : ∀ x ∈ W, l x ≤ c) {x : E} (hx : x ∈ convexHull ℝ (W : Set E)) : l x ≤ c := by
  exact convexHull_min (s := (W : Set E)) (t := {x | l x ≤ c}) hle ((convex_Iic c).linear_preimage l) hx

lemma slice_extreme {W U : Finset E} {l : E →ₗ[ℝ] ℝ} {c : ℝ}
    (hle : ∀ x ∈ W, l x ≤ c) (heq : ∀ x ∈ W, l x = c ↔ x ∈ U)
    (hUW : U ⊆ W) :
    IsExtreme ℝ (convexHull ℝ (W : Set E)) (convexHull ℝ (U : Set E)) := by
  rw [hull_slice hle heq hUW]
  refine ⟨fun x hx => hx.1, ?_⟩
  intro x hx y hy z hz hseg
  obtain ⟨a,b,ha,hb,hab,h⟩ := hseg
  have hh := congrArg l h
  simp only [map_add,map_smul,smul_eq_mul] at hh
  have hxc := support_le hle hx
  have hyc := support_le hle hy
  have hzc : l z = c := hz.2
  refine ⟨hx,le_antisymm hxc ?_⟩
  by_contra! hlt
  have h1 := mul_lt_mul_of_pos_left hlt ha
  have h2 := mul_le_mul_of_nonneg_left hyc hb.le
  rw [hzc] at hh
  have h3 : a * c + b * c = c := by rw [← add_mul,hab,one_mul]
  linarith only [h1,h2,h3,hh]

def lin (f : Fin 3 → ℤ) : E →ₗ[ℝ] ℝ where
  toFun x := (f 0 : ℝ) * x 0 + (f 1 : ℝ) * x 1 + (f 2 : ℝ) * x 2
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma self_support (a b : A) : lin (code a) (pt b) = (selfZ a b : ℝ) := by
  simp [lin,pt,selfZ]

lemma dot_support (t : T) (a : A) : lin (coeff t) (pt a) = (dotZ t a : ℝ) := by
  simp [lin,pt,dotZ]

lemma vert : (V : Set E) = Set.extremePoints ℝ P := by
  apply Set.Subset.antisymm _ (extremePoints_convexHull_subset (A := (V : Set E)))
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_map.mp (show x ∈ V from hx)
  change pt a ∈ Set.extremePoints ℝ P
  have h := slice_extreme (W := V) (U := {pt a}) (l := lin (code a)) (c := selfZ a a)
  have hle (y : E) (hy : y ∈ V) : lin (code a) y ≤ (selfZ a a : ℝ) := by
    obtain ⟨b,_,rfl⟩ := mem_map.mp hy
    rw [show pte b = pt b from rfl, self_support]
    by_cases hb : b = a
    · simp [hb]
    · exact_mod_cast (self_cert a b hb).le
  have heq (y : E) (hy : y ∈ V) : lin (code a) y = (selfZ a a : ℝ) ↔ y ∈ ({pt a} : Finset E) := by
    obtain ⟨b,_,rfl⟩ := mem_map.mp hy
    rw [show pte b = pt b from rfl,self_support,mem_singleton]
    constructor
    · intro hh
      by_contra hn
      have hb : b ≠ a := fun h => hn (congrArg pt h)
      have hlt : (selfZ a b : ℝ) < (selfZ a a : ℝ) := by exact_mod_cast self_cert a b hb
      exact hlt.ne hh
    · intro hh
      rw [pt_inj hh]
  have hh := h hle heq (singleton_subset_iff.mpr (ptV a))
  simpa [coe_singleton,convexHull_singleton, P, isExtreme_singleton] using hh

lemma dot_le (t : T) (a : A) : lin (coeff t) (pt a) ≤ 10 := by
  rw [dot_support]
  exact_mod_cast (support_cert t a).1

lemma dot_eq (t : T) (a : A) : lin (coeff t) (pt a) = 10 ↔ a ∈ tri t := by
  rw [dot_support]
  exact_mod_cast (support_cert t a).2

lemma tri_extreme (t : T) : IsExtreme ℝ P (convexHull ℝ ((tri t).map pte : Set E)) := by
  apply slice_extreme (l := lin (coeff t)) (c := 10)
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    exact dot_le t a
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    exact (dot_eq t a).trans (mem_map' pte).symm
  · exact map_subset_map.mpr (subset_univ _)

lemma opp (a : A) : ∃ b : A, pt b = - pt a := by
  obtain ⟨b,hb⟩ := opp_cert a
  refine ⟨b, funext fun i => ?_⟩
  change (code b i : ℝ) = -(code a i : ℝ)
  exact_mod_cast hb i

lemma zero_seg (x : E) : (0 : E) ∈ openSegment ℝ x (-x) := by
  refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
  ext i
  simp [Pi.smul_apply, smul_eq_mul]

lemma zeroP : (0 : E) ∈ P := by
  obtain ⟨b,hb⟩ := opp 0
  exact (convex_convexHull ℝ _).openSegment_subset (ptP 0) (hb ▸ ptP b) (zero_seg _)

lemma axisP (i : Fin 3) (r : ℝ) : (fun j : Fin 3 => if j = i then (if r < 0 then -5 else 5) else 0) ∈ P := by
  obtain ⟨a,b,h⟩ := axes_cert i
  by_cases hr : r < 0
  · simp only [if_pos hr]
    have he : (fun j : Fin 3 => if j = i then (-5 : ℝ) else 0) = pt b := by
      ext j
      have hh := (h j).2
      by_cases hj : j = i <;> simp [pt,hj] at hh ⊢ <;> exact_mod_cast hh.symm
    rw [he]; exact ptP b
  · simp only [if_neg hr]
    have he : (fun j : Fin 3 => if j = i then (5 : ℝ) else 0) = pt a := by
      ext j
      have hh := (h j).1
      by_cases hj : j = i <;> simp [pt,hj] at hh ⊢ <;> exact_mod_cast hh.symm
    rw [he]; exact ptP a

lemma l1P (x : E) (hx : |x 0| + |x 1| + |x 2| ≤ 5) : x ∈ P := by
  let w : Option (Fin 3) → ℝ := fun i => match i with
    | none => 1 - (|x 0| + |x 1| + |x 2|) / 5
    | some j => |x j| / 5
  let z : Option (Fin 3) → E := fun i => match i with
    | none => 0
    | some j => fun k => if k = j then (if x j < 0 then -5 else 5) else 0
  have hw (i : Option (Fin 3)) : 0 ≤ w i := by
    cases i with
    | none => dsimp [w]; linarith
    | some j => exact div_nonneg (abs_nonneg _) (by norm_num)
  have hz (i : Option (Fin 3)) : z i ∈ P := by
    cases i with
    | none => exact zeroP
    | some j => exact axisP j (x j)
  have hs : ∑ i, w i = 1 := by
    rw [Fintype.sum_option,Fin.sum_univ_three]
    dsimp [w]
    ring
  have hmem := (convex_convexHull ℝ (V : Set E)).sum_mem (t := univ) (w := w) (z := z)
    (fun i _ => hw i) hs (fun i _ => hz i)
  have he : (∑ i, w i • z i) = x := by
    rw [Fintype.sum_option, Fin.sum_univ_three]
    ext j
    fin_cases j <;> simp [w,z, Pi.smul_apply, Pi.add_apply, smul_eq_mul] <;>
      split <;> simp_all [abs_of_neg, abs_of_nonneg]
  exact he ▸ hmem

lemma zero_not_face {F : Finset E} (hF : F < V)
    (he : IsExtreme ℝ P (convexHull ℝ (F : Set E))) : (0 : E) ∉ convexHull ℝ (F : Set E) := by
  intro h0
  apply (not_le_of_gt hF)
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_map.mp hx
  obtain ⟨b,hb⟩ := opp a
  have hh := he.2 (ptP a) (hb ▸ ptP b) h0 (zero_seg (pt a))
  change pt a ∈ F
  by_contra hf
  have hs : (F : Set E) ⊆ (V : Set E) := hF.le
  have hfs : (F : Set E) ⊆ P \ {pt a} := by
    intro y hy
    exact ⟨subset_convexHull ℝ _ (hs hy), fun h => hf ((show y = pt a from h) ▸ hy)⟩
  have hpt : pt a ∈ Set.extremePoints ℝ P := vert ▸ (show pt a ∈ (V : Set E) from ptV a)
  have hconv : Convex ℝ (P \ {pt a}) := ((convex_convexHull ℝ _).mem_extremePoints_iff_convex_sdiff.mp hpt).2
  exact (convexHull_min hfs hconv hh).2 rfl

lemma good_mem {F : Finset E} (hF : F < V)
    (he : IsExtreme ℝ P (convexHull ℝ (F : Set E))) {a b : A}
    (ha : pt a ∈ F) (hb : pt b ∈ F) : good a b := by
  by_cases hab : a = b
  · subst b; exact all_good a
  rcases pair_cert a b hab with hg | hl
  · exact hg
  exfalso
  let y : E := (1/2 : ℝ) • (pt a + pt b)
  let z : E := (10/9 : ℝ) • y
  have hlt : l1Z a b ≤ 9 := by omega
  have hlt' : |pt a 0 + pt b 0| + |pt a 1 + pt b 1| + |pt a 2 + pt b 2| ≤ 9 := by
    have h : ((l1Z a b : ℤ) : ℝ) ≤ 9 := by exact_mod_cast hlt
    simpa [l1Z,pt] using h
  have hz : z ∈ P := by
    apply l1P
    simp only [z,y,Pi.smul_apply,Pi.add_apply,smul_eq_mul,abs_mul]
    norm_num
    linarith
  have hy : y ∈ convexHull ℝ (F : Set E) := by
    have hh := (convex_convexHull ℝ (F : Set E)) (subset_convexHull ℝ _ ha)
      (subset_convexHull ℝ _ hb) (show 0 ≤ (1/2 : ℝ) by norm_num)
      (show 0 ≤ (1/2 : ℝ) by norm_num) (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
    simpa [y,smul_add] using hh
  apply zero_not_face hF he
  apply he.2 zeroP hz hy
  refine ⟨1/10,9/10,by norm_num,by norm_num,by norm_num,?_⟩
  ext i
  simp [z,Pi.smul_apply,smul_eq_mul]
  ring

lemma red_triple_absurd {F : Finset E} (hF : F < V)
    (he : IsExtreme ℝ P (convexHull ℝ (F : Set E))) {a b c : A}
    (ha : pt a ∈ F) (hb : pt b ∈ F) (hc : pt c ∈ F)
    (haR : a ∈ R0) (hbR : b ∈ R0) (hcR : c ∈ R0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  obtain ⟨d,hd⟩ := three_red a haR b hbR c hcR hab hac hbc
    (good_mem hF he ha hb) (good_mem hF he ha hc) (good_mem hF he hb hc)
  let y : E := (1/3 : ℝ) • pt a + (1/3 : ℝ) • pt b + (1/3 : ℝ) • pt c
  have hy : y ∈ convexHull ℝ (F : Set E) := by
    have cv := convex_convexHull ℝ (F : Set E)
    have hab' := cv (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb)
      (show 0 ≤ (1/2 : ℝ) by norm_num) (show 0 ≤ (1/2 : ℝ) by norm_num)
      (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
    have h' := cv hab' (subset_convexHull ℝ _ hc) (show 0 ≤ (2/3 : ℝ) by norm_num)
      (show 0 ≤ (1/3 : ℝ) by norm_num) (show (2/3 : ℝ) + 1/3 = 1 by norm_num)
    have hh : (2/3 : ℝ) • ((1/2 : ℝ) • pt a + (1/2 : ℝ) • pt b) + (1/3 : ℝ) • pt c = y := by
      ext i
      simp [y,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      ring
    exact hh ▸ h'
  apply zero_not_face hF he
  apply he.2 zeroP (ptP d) hy
  refine ⟨1/6,5/6,by norm_num,by norm_num,by norm_num,?_⟩
  ext i
  have hi : (2 : ℝ) * (pt a i + pt b i + pt c i) = 5 * pt d i := by
    unfold pt
    exact_mod_cast hd i
  simp [y,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  linarith

lemma subset_tri {F : Finset E} (hF : F < V) (he : IsExtreme ℝ P (convexHull ℝ (F : Set E))) :
    ∃ t : T, F ⊆ (tri t).map pte := by
  classical
  let red := R0.filter (fun a => pt a ∈ F)
  let blue := B0.filter (fun a => pt a ∈ F)
  have hr {a : A} (h : a ∈ red) : a ∈ R0 ∧ pt a ∈ F := mem_filter.mp h
  have hb {a : A} (h : a ∈ blue) : a ∈ B0 ∧ pt a ∈ F := mem_filter.mp h
  have hr2 : red.card ≤ 2 := by
    by_contra! h
    obtain ⟨a,ha,b,hb',c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp h
    exact red_triple_absurd hF he (hr ha).2 (hr hb').2 (hr hc).2 (hr ha).1 (hr hb').1 (hr hc).1 hab hac hbc
  have hb1 : blue.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb' =>
    no_blue_pair a (hb ha).1 b (hb hb').1 (good_mem hF he (hb ha).2 (hb hb').2))
  suffices ∃ t : T, red ⊆ tri t ∧ blue ⊆ tri t by
    obtain ⟨t,ht,hu⟩ := this
    refine ⟨t, fun x hx => ?_⟩
    obtain ⟨a,_,rfl⟩ := mem_map.mp (hF.le hx)
    refine mem_map.mpr ⟨a,?_,rfl⟩
    rcases color a with h | h
    · exact ht (mem_filter.mpr ⟨h,hx⟩)
    · exact hu (mem_filter.mpr ⟨h,hx⟩)
  have aux (a b : A) (ha : pt a ∈ F) (hb' : pt b ∈ F) : ∃ t : T, {a,b} ⊆ tri t := by
    obtain ⟨t,h1,h2⟩ := good_mem hF he ha hb'
    exact ⟨t, by simpa [insert_subset_iff, singleton_subset_iff] using And.intro h1 h2⟩
  rcases Nat.eq_zero_or_pos blue.card with hblue | hblue
  · rw [card_eq_zero.mp hblue]
    rcases Nat.eq_zero_or_pos red.card with hred | hred
    · rw [card_eq_zero.mp hred]; exact ⟨(0,0),empty_subset _,empty_subset _⟩
    · by_cases hr1 : red.card = 1
      · obtain ⟨a,ea⟩ := card_eq_one.mp hr1
        have ha : a ∈ red := by rw [ea]; simp
        obtain ⟨t,ht⟩ := aux a a (hr ha).2 (hr ha).2
        exact ⟨t, ea ▸ (by simpa using ht), empty_subset _⟩
      · obtain ⟨a,b,_,er⟩ := card_eq_two.mp (by omega : red.card = 2)
        have ha : a ∈ red := by rw [er]; simp
        have hb' : b ∈ red := by rw [er]; simp
        obtain ⟨t,ht⟩ := aux a b (hr ha).2 (hr hb').2
        exact ⟨t, er ▸ ht, empty_subset _⟩
  · obtain ⟨a,ea⟩ := card_eq_one.mp (by omega : blue.card = 1)
    have ha : a ∈ blue := by rw [ea]; simp
    rw [ea]
    rcases Nat.eq_zero_or_pos red.card with hred | hred
    · obtain ⟨t,ht⟩ := aux a a (hb ha).2 (hb ha).2
      exact ⟨t, by rw [card_eq_zero.mp hred]; exact empty_subset _, by simpa using ht⟩
    · by_cases hr1 : red.card = 1
      · obtain ⟨b,eb⟩ := card_eq_one.mp hr1
        have hb' : b ∈ red := by rw [eb]; simp
        obtain ⟨t,ht⟩ := good_mem hF he (hb ha).2 (hr hb').2
        exact ⟨t, eb ▸ singleton_subset_iff.mpr ht.2, singleton_subset_iff.mpr ht.1⟩
      · obtain ⟨b,c,hbc,er⟩ := card_eq_two.mp (by omega : red.card = 2)
        have hb' : b ∈ red := by rw [er]; simp
        have hc : c ∈ red := by rw [er]; simp
        obtain ⟨t,h1,h2,h3⟩ := blue_red_red a (hb ha).1 b (hr hb').1 c (hr hc).1 hbc
          (good_mem hF he (hb ha).2 (hr hb').2) (good_mem hF he (hb ha).2 (hr hc).2)
          (good_mem hF he (hr hb').2 (hr hc).2)
        rw [er]
        exact ⟨t, by simp [insert_subset_iff,h2,h3], singleton_subset_iff.mpr h1⟩

lemma proper_tri (t : T) : (tri t).map pte < V := by
  apply lt_of_le_of_ne
  · exact map_subset_map.mpr (subset_univ _)
  · intro h
    have hh := congrArg Finset.card h
    simp [V,tri_card] at hh

lemma facets_eq : polytopeFacets V = Set.range (fun t : T => (tri t).map pte) := by
  ext F
  constructor
  · intro h
    change Maximal (fun G : Finset E => G < V ∧ IsExtreme ℝ P (convexHull ℝ (G : Set E))) F at h
    obtain ⟨t,ht⟩ := subset_tri h.1.1 h.1.2
    exact ⟨t, le_antisymm (h.2 ⟨proper_tri t,tri_extreme t⟩ ht) ht⟩
  · rintro ⟨t,rfl⟩
    change Maximal (fun G : Finset E => G < V ∧ IsExtreme ℝ P (convexHull ℝ (G : Set E))) ((tri t).map pte)
    refine ⟨⟨proper_tri t,tri_extreme t⟩,?_⟩
    intro G hG hsub
    obtain ⟨u,hu⟩ := subset_tri hG.1 hG.2
    have hc := card_le_card hu
    simp [tri_card] at hc
    exact (eq_of_subset_of_card_le hsub (by simpa [tri_card] using hc)).ge

lemma tri_independent (t : T) : AffineIndependent ℝ
    (Subtype.val : ↥(((tri t).map pte : Finset E) : Set E) → E) := by
  classical
  apply LinearIndependent.affineIndependent
  apply Fintype.linearIndependent_iff.mpr
  intro w hw q
  obtain ⟨a, ha, hqa⟩ := mem_map.mp (show q.val ∈ (tri t).map pte from q.property)
  obtain ⟨u, hua, hu⟩ := neighbor_cert t a ha
  let L := lin (coeff u) - lin (coeff t)
  have hL (b : A) (hb : b ∈ tri t) : L (pt b) = 0 ↔ b ≠ a := by
    have hlt := (dot_eq t b).2 hb
    change lin (coeff u) (pt b) - lin (coeff t) (pt b) = 0 ↔ b ≠ a
    rw [hlt,sub_eq_zero,dot_eq]
    refine ⟨fun h eq => hua (eq ▸ h),fun h => hu (mem_erase.mpr ⟨h,hb⟩)⟩
  have hq : L q.val ≠ 0 := by
    intro h
    apply (hL a ha).1 _ rfl
    change pt a = q.val at hqa
    rwa [hqa]
  have hh := congrArg L hw
  simp only [map_sum,map_smul,map_zero,smul_eq_mul] at hh
  rw [Finset.sum_eq_single q] at hh
  · exact (mul_eq_zero.mp hh).resolve_right hq
  · intro v _ hv
    obtain ⟨b,hb,hvb⟩ := mem_map.mp (show v.val ∈ (tri t).map pte from v.property)
    have hba : b ≠ a := fun he => hv (Subtype.ext (hvb.symm.trans (he ▸ hqa)))
    have hz : L v.val = 0 := by
      rw [← hvb]
      exact (hL b hb).2 hba
    rw [hz,mul_zero]
  · simp

lemma obstruction {α : Type*} [DecidableEq α] (facets : Set (Finset α))
    (R B : Finset α) (hd : Disjoint R B) (hc : R.card + 1 < B.card)
    (hs : ∀ F ∈ facets, ∃ b ∈ B, ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ F = {b,x,y})
    (hv : ∀ b ∈ B, ∃ F ∈ facets, b ∈ F)
    (hp : ∀ F ∈ facets, ∀ G ∈ facets, ∀ H ∈ facets,
      ∀ x y : α, x ≠ y → x ∈ R → y ∈ R →
      {x,y} ⊆ F → {x,y} ⊆ G → {x,y} ⊆ H → F = G ∨ F = H ∨ G = H) :
    ¬ HasSelfIndexingShelling facets := by
  classical
  rintro ⟨m,e,r,hr,hm⟩
  let F (j : Fin m) := (e j).val
  have hF (j : Fin m) : F j ∈ facets := (e j).property
  have hFi : Function.Injective F := fun _ _ h => e.injective (Subtype.ext h)
  have new (j : Fin m) (s : Finset α) (hsj : s ⊆ F j) :
      r j ⊆ s ↔ ¬ ∃ i, i < j ∧ s ⊆ F i := by
    have hh := Set.ext_iff.mp (hr j).2 s
    change (s ⊆ F j ∧ ¬ ∃ i, i < j ∧ s ⊆ F i) ↔ r j ⊆ s ∧ s ⊆ F j at hh
    simpa [hsj] using hh.symm
  have pos : 0 < m := by
    obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < B.card)
    obtain ⟨G,hG,_⟩ := hv b hb
    exact Nat.zero_lt_of_lt (e.symm ⟨G,hG⟩).isLt
  let j0 : Fin m := ⟨0,pos⟩
  obtain ⟨b0,hb0,_,_,_,_,_,h0⟩ := hs (F j0) (hF j0)
  have uB (j : Fin m) (b c : α) (hb : b ∈ B) (hc' : c ∈ B)
      (hbf : b ∈ F j) (hcf : c ∈ F j) : b = c := by
    obtain ⟨v,hv',x,hx,y,hy,_,he⟩ := hs (F j) (hF j)
    rw [he] at hbf hcf
    simp only [mem_insert, mem_singleton] at hbf hcf
    have aux (z : α) (hz : z ∈ B) (h : z = v ∨ z = x ∨ z = y) : z = v := by
      rcases h with h | rfl | rfl
      · exact h
      · exact (Finset.disjoint_left.mp hd hx hz).elim
      · exact (Finset.disjoint_left.mp hd hy hz).elim
    exact (aux _ hb hbf).trans (aux _ hc' hcf).symm
  have uR (j : Fin m) (x y x' y' : α) (hxy : x ≠ y) (hxy' : x' ≠ y')
      (hx : x ∈ R) (hy : y ∈ R) (hx' : x' ∈ R) (hy' : y' ∈ R)
      (h : {x,y} ⊆ F j) (h' : {x',y'} ⊆ F j) : ({x,y} : Finset α) = {x',y'} := by
    obtain ⟨b,hb,u,hu,v,hv',huv,he⟩ := hs (F j) (hF j)
    have aux (z : α) (hz : z ∈ R) (hf : z ∈ F j) : z ∈ ({u,v} : Finset α) := by
      rw [he] at hf
      simp only [mem_insert, mem_singleton] at hf ⊢
      rcases hf with rfl | hh
      · exact (Finset.disjoint_left.mp hd hz hb).elim
      · exact hh
    have aux2 (a c : α) (hac : a ≠ c) (ha : a ∈ R) (hc : c ∈ R)
        (hh : {a,c} ⊆ F j) : ({a,c} : Finset α) = {u,v} := by
      apply eq_of_subset_of_card_le
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact aux _ ha (hh (by simp))
        · exact aux _ hc (hh (by simp))
      · simp [hac,huv]
    exact (aux2 _ _ hxy hx hy h).trans (aux2 _ _ hxy' hx' hy' h').symm
  have fresh_at (j : Fin m) (x : α) (hx : x ∈ F j)
      (hn : ∀ i < j, x ∉ F i) : r j ⊆ {x} := by
    apply (new j {x} (by simpa)).2
    rintro ⟨i,hi,hh⟩
    exact hn i hi (hh (by simp))
  have nonempty_r (j : Fin m) (hj : j0 < j) : (r j).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro hh
    exact (new j ∅ (empty_subset _)).1 (by simp [hh]) ⟨j0,hj,empty_subset _⟩
  have produce (b : α) (hb : b ∈ B.erase b0) :
      ∃ j k : Fin m, ∃ x y a : α, k < j ∧ b ∈ F j ∧
        x ∈ R ∧ y ∈ R ∧ x ≠ y ∧ {x,y} ⊆ F j ∧ {x,y} ⊆ F k ∧
        a ∈ R ∧ a ∈ F k ∧ (∀ i < k, a ∉ F i) := by
    have hbB := mem_of_mem_erase hb
    let S := univ.filter (fun j : Fin m => b ∈ F j)
    have hS : S.Nonempty := by
      obtain ⟨G,hG,hbG⟩ := hv b hbB
      refine ⟨e.symm ⟨G,hG⟩, ?_⟩
      simp [S,F,hbG]
    let j := S.min' hS
    have hbF : b ∈ F j := (mem_filter.mp (min'_mem S hS)).2
    have hn (i : Fin m) (hi : i < j) : b ∉ F i := by
      intro hh
      exact (not_le_of_gt hi) (min'_le S i (mem_filter.mpr ⟨mem_univ _,hh⟩))
    have hb0F : b0 ∈ F j0 := by rw [h0]; simp
    have j0j : j0 < j := by
      apply lt_of_le_of_ne (show j0 ≤ j from Nat.zero_le _)
      intro h
      exact (ne_of_mem_erase hb) (uB j0 b b0 hbB hb0 (h ▸ hbF) hb0F)
    obtain ⟨v,hv',x,hx,y,hy,hxy,he⟩ := hs (F j) (hF j)
    have he' : F j = {b,x,y} := by
      have hvF : v ∈ F j := by rw [he]; simp
      rw [uB j v b hv' hbB hvF hbF] at he
      exact he
    have hsub : {x,y} ⊆ F j := by rw [he']; exact subset_insert _ _
    have hrj : r j = {b} := by
      have h := fresh_at j b hbF hn
      obtain ⟨a,ha⟩ := nonempty_r j j0j
      have eq : a = b := by simpa using h ha
      exact subset_antisymm h (singleton_subset_iff.mpr (eq ▸ ha))
    have hxB : x ≠ b := fun h => Finset.disjoint_left.mp hd hx (h ▸ hbB)
    have hyB : y ≠ b := fun h => Finset.disjoint_left.mp hd hy (h ▸ hbB)
    have hnot : ¬ r j ⊆ ({x,y} : Finset α) := by simp [hrj, Ne.symm hxB, Ne.symm hyB]
    obtain ⟨k,hkj,hk⟩ := not_not.mp (mt (new j _ hsub).2 hnot)
    have hearly : r k ⊆ ({x,y} : Finset α) := by
      apply (new k _ hk).2
      rintro ⟨i,hik,hi⟩
      rcases hp (F i) (hF i) (F k) (hF k) (F j) (hF j) x y hxy hx hy hi hk hsub with h | h | h
      · exact (ne_of_lt hik) (hFi h)
      · exact (ne_of_lt (hik.trans hkj)) (hFi h)
      · exact (ne_of_lt hkj) (hFi h)
    have hac : ∃ a, a ∈ ({x,y} : Finset α) ∧ (∀ i < k, a ∉ F i) := by
      by_cases h : k = j0
      · exact ⟨x, by simp, fun i hi => by subst k; exact (Nat.not_lt_zero i.val hi).elim⟩
      · have hl : j0 < k := lt_of_le_of_ne (show j0 ≤ k from Nat.zero_le _) (Ne.symm h)
        obtain ⟨a,ha⟩ := nonempty_r k hl
        have hc' : (r k).card ≤ (r j).card := hm (le_of_lt hkj)
        rw [hrj,card_singleton] at hc'
        have hsing : r k = {a} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr ha) (by simpa using hc')).symm
        have hak : a ∈ F k := (hr k).1 ha
        have hin : r k ⊆ ({a} : Finset α) := by rw [hsing]
        have hh := (new k {a} (singleton_subset_iff.mpr hak)).1 hin
        exact ⟨a, hearly ha, fun i hi hi' => hh ⟨i,hi,singleton_subset_iff.mpr hi'⟩⟩
    obtain ⟨a,ha,han⟩ := hac
    refine ⟨j,k,x,y,a,hkj,hbF,hx,hy,hxy,hsub,hk,?_,hk ha,han⟩
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  choose j k x y a hkj hbF hx hy hxy hj hk haR haF han using produce
  have hInject (b : α) (hb : b ∈ B.erase b0) (c : α) (hc' : c ∈ B.erase b0)
      (he : a b hb = a c hc') : b = c := by
    have ek : k b hb = k c hc' := by
      rcases lt_trichotomy (k b hb) (k c hc') with h | h | h
      · exact (han c hc' _ h (he ▸ haF b hb)).elim
      · exact h
      · exact (han b hb _ h (he.symm ▸ haF c hc')).elim
    have ee := uR (k b hb) _ _ _ _ (hxy b hb) (hxy c hc') (hx b hb) (hy b hb)
      (hx c hc') (hy c hc') (hk b hb) (ek ▸ hk c hc')
    have ej : j b hb = j c hc' := by
      have sub : {x b hb,y b hb} ⊆ F (j c hc') := ee ▸ hj c hc'
      rcases hp _ (hF (k b hb)) _ (hF (j b hb)) _ (hF (j c hc')) _ _ (hxy b hb)
        (hx b hb) (hy b hb) (hk b hb) (hj b hb) sub with h | h | h
      · exact (ne_of_lt (hkj b hb) (hFi h)).elim
      · exact (ne_of_lt (ek ▸ hkj c hc') (hFi h)).elim
      · exact hFi h
    exact uB (j b hb) b c (mem_of_mem_erase hb) (mem_of_mem_erase hc') (hbF b hb) (ej ▸ hbF c hc')
  let f (b : α) := if h : b ∈ B.erase b0 then a b h else b
  have hf (b : α) (hb : b ∈ B.erase b0) : f b = a b hb := by
    unfold f
    rw [dif_pos hb]
  have cc := Finset.card_le_card_of_injOn f (s := B.erase b0) (t := R)
    (fun b hb => by rw [hf b hb]; exact haR b hb)
    (fun b hb c hc' he => by rw [hf b hb,hf c hc'] at he; exact hInject b hb c hc' he)
  rw [card_erase_of_mem hb0] at cc
  omega

lemma not_shell : ¬ HasSelfIndexingShelling (polytopeFacets V) := by
  classical
  rw [facets_eq]
  apply obstruction (R := R0.map pte) (B := B0.map pte)
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    exact Finset.disjoint_left.mp colors_disjoint ha ((mem_map' pte).mp hy)
  · simpa only [card_map] using colors_count
  · rintro F ⟨t,rfl⟩
    obtain ⟨b,x,y,hb,hx,hy,hne,he⟩ := tri_cert t
    refine ⟨pt b,mem_map.mpr ⟨b,hb,rfl⟩,pt x,mem_map.mpr ⟨x,hx,rfl⟩,
      pt y,mem_map.mpr ⟨y,hy,rfl⟩,fun h => hne (pt_inj h),?_⟩
    simp [he,pte]
  · intro b hb
    obtain ⟨a,_,rfl⟩ := mem_map.mp hb
    obtain ⟨t,ht,_⟩ := all_good a
    exact ⟨(tri t).map pte, ⟨t,rfl⟩,mem_map.mpr ⟨a,ht,rfl⟩⟩
  · rintro F ⟨t,rfl⟩ G ⟨u,rfl⟩ H ⟨v,rfl⟩ x y hxy hx hy hF hG hH
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    have hab : a ≠ b := fun h => hxy (congrArg pte h)
    let S := (univ : Finset T).filter (fun w => a ∈ tri w ∧ b ∈ tri w)
    have hm (w : T) (h : {pte a,pte b} ⊆ (tri w).map pte) : w ∈ S :=
      mem_filter.mpr ⟨mem_univ _,(mem_map' pte).mp (h (by simp)),(mem_map' pte).mp (h (by simp))⟩
    by_contra! hh
    have htu : t ≠ u := fun h => hh.1 (h ▸ rfl)
    have htv : t ≠ v := fun h => hh.2.1 (h ▸ rfl)
    have huv : u ≠ v := fun h => hh.2.2 (h ▸ rfl)
    exact (not_lt_of_ge (two_facets_cert a ha b hb hab))
      (Finset.two_lt_card.mpr ⟨t,hm t hF,u,hm u hG,v,hm v hH,htu,htv,huv⟩)

end CounterShell

theorem OMA.solution : type_of% @OMA.S_mo_200264.main := by
  open CounterShell in
  refine ⟨3,V,⟨pt 0,ptV 0⟩,vert,?_,not_shell⟩
  rw [facets_eq]
  rintro F ⟨t,rfl⟩
  exact tri_independent t