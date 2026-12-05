import OMAStatements.S_mo_120602
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Src.S_mo_120602
open Set
abbrev Site (n : ℕ) := Fin n × Bool
abbrev State (n : ℕ) := Site n → ℝ
def box (n : ℕ) : Set (State n) := Icc 0 1

noncomputable def strength (w : ℝ) := Real.exp |w| - 1
noncomputable def factor (a v z : ℝ) := 1 + a*z/(1+a*(1-v)*(1-z))
noncomputable def bias {n} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (c : Site n) :=
  if c.2 then -θ c.1 - ∑ j, max (w c.1 j) 0 else θ c.1 - ∑ j, max (-w c.1 j) 0
noncomputable def neighbor {n} (w : Fin n → Fin n → ℝ) (c : Site n) (j : Fin n) : Site n :=
  (j, if 0 ≤ w c.1 j then c.2 else !c.2)
noncomputable def step {n} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (u : State n) : State n :=
  fun c => (1+Real.exp (-bias w θ c) /
    (∏ j, factor (strength (w c.1 j)) (u (c.1,!c.2)) (u (neighbor w c j))))⁻¹

def sweep {n} (F : State n → State n) (u : State n) : State n :=
  (List.finRange n).foldl (fun v i c => if c.1 = i then F v c else v c) u

/-- A static test involving the update, the unit box and its fixed points.
Its threshold bounds the gain in the coordinate sum away from the target. -/
def certificate {n} (F : State n → State n) (ε κ : ℝ) : Prop :=
  ∀ z ∈ box n, z ≤ F z →
    (∀ p ∈ box n, F p = p → ∃ i, ε ≤ p i - z i) →
    κ ≤ ∑ i, (F z i - z i)

noncomputable def rowSlope {n} (w : Fin n → Fin n → ℝ) (i : Fin n) :=
  (∑ j, (strength (w i j) + 2*(strength (w i j))^2))/4

/-- Every choice of signed interactions has a positive accuracy certificate.
For weak interactions the row sums give a closed-form geometric bound. -/
def Claim : Prop :=
    ∀ (n : ℕ) (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ),
    let F := step w θ
    ∃ p ∈ box n, F p = p ∧ (∀ v ∈ box n, F v = v → p ≤ v) ∧
      (∀ k : ℕ, (sweep F)^[k] 0 ≤ p) ∧
      (∀ ε > 0, ∃ κ > 0, certificate F ε κ) ∧
      (∀ ε κ : ℝ, 0 < ε → 0 < κ → certificate F ε κ → ∀ k : ℕ,
        2*(n:ℝ) < (k:ℝ)*κ → ∀ i, p i - (sweep F)^[k] 0 i < ε) ∧
      (∀ q : ℝ, 0 ≤ q → q < 1 → (∀ i, rowSlope w i ≤ q) → ∀ (k : ℕ) i,
        p i - (sweep F)^[k] 0 i ≤ q^k)
end Src.S_mo_120602


open Set
open Src.S_mo_120602

namespace Task

lemma box_iff {n : ℕ} {u : State n} : u ∈ box n ↔ ∀ c, 0 ≤ u c ∧ u c ≤ 1 := by
  constructor
  · intro h c
    exact ⟨h.1 c, h.2 c⟩
  · intro h
    exact ⟨fun c => (h c).1, fun c => (h c).2⟩

lemma strength_nonneg (r : ℝ) : 0 ≤ strength r := by
  unfold strength
  linarith [Real.one_le_exp (abs_nonneg r)]

lemma factor_den_one_le {a v z : ℝ} (ha : 0 ≤ a) (hv : v ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    1 ≤ 1 + a*(1-v)*(1-z) := by
  have h1 : 0 ≤ 1-v := sub_nonneg.2 hv.2
  have h2 : 0 ≤ 1-z := sub_nonneg.2 hz.2
  have h3 : 0 ≤ a*(1-v)*(1-z) := mul_nonneg (mul_nonneg ha h1) h2
  linarith

lemma factor_one_le {a v z : ℝ} (ha : 0 ≤ a) (hv : v ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    1 ≤ factor a v z := by
  unfold factor
  have hd : 0 < 1 + a*(1-v)*(1-z) := lt_of_lt_of_le zero_lt_one (factor_den_one_le ha hv hz)
  have h : 0 ≤ a*z/(1 + a*(1-v)*(1-z)) := div_nonneg (mul_nonneg ha hz.1) hd.le
  linarith

lemma factor_pos {a v z : ℝ} (ha : 0 ≤ a) (hv : v ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    0 < factor a v z := lt_of_lt_of_le zero_lt_one (factor_one_le ha hv hz)

end Task

namespace Task

lemma factor_mono {a v₁ v₂ z₁ z₂ : ℝ} (ha : 0 ≤ a)
    (hv₁ : v₁ ∈ Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Icc (0:ℝ) 1)
    (hz₁ : z₁ ∈ Icc (0:ℝ) 1) (hz₂ : z₂ ∈ Icc (0:ℝ) 1)
    (hvv : v₁ ≤ v₂) (hzz : z₁ ≤ z₂) :
    factor a v₁ z₁ ≤ factor a v₂ z₂ := by
  unfold factor
  have hd₁ : 0 < 1 + a*(1-v₁)*(1-z₁) := lt_of_lt_of_le zero_lt_one (factor_den_one_le ha hv₁ hz₁)
  have hd₂ : 0 < 1 + a*(1-v₂)*(1-z₂) := lt_of_lt_of_le zero_lt_one (factor_den_one_le ha hv₂ hz₂)
  have hd : 1 + a*(1-v₂)*(1-z₂) ≤ 1 + a*(1-v₁)*(1-z₁) := by
    have h1 : 0 ≤ 1-v₂ := sub_nonneg.2 hv₂.2
    have h2 : 0 ≤ 1-z₂ := sub_nonneg.2 hz₂.2
    have h3 : 1-v₂ ≤ 1-v₁ := sub_le_sub_left hvv 1
    have h4 : 1-z₂ ≤ 1-z₁ := sub_le_sub_left hzz 1
    have h5 : a*(1-v₂) ≤ a*(1-v₁) := mul_le_mul_of_nonneg_left h3 ha
    have h6 : a*(1-v₂)*(1-z₂) ≤ a*(1-v₁)*(1-z₁) := by
      apply mul_le_mul h5 h4 h2
      exact mul_nonneg ha (sub_nonneg.2 hv₁.2)
    linarith
  have hnum : a*z₁ ≤ a*z₂ := mul_le_mul_of_nonneg_left hzz ha
  have hdiv : a*z₁/(1 + a*(1-v₁)*(1-z₁)) ≤ a*z₂/(1 + a*(1-v₂)*(1-z₂)) :=
    div_le_div₀ (mul_nonneg ha hz₂.1) hnum hd₂ hd
  linarith

lemma step_maps_box {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) {u : State n}
    (hu : u ∈ box n) : step w θ u ∈ box n := by
  rw [box_iff] at hu ⊢
  intro c
  unfold step
  set P := ∏ j, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j))
  have hP : 1 ≤ P := by
    apply Finset.one_le_prod
    intro j _
    exact factor_one_le (strength_nonneg _) (hu _) (hu _)
  have hPp : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hE : 0 < Real.exp (-bias w θ c) := Real.exp_pos _
  have hden : 1 ≤ 1 + Real.exp (-bias w θ c)/P := le_add_of_nonneg_right (div_nonneg hE.le hPp.le)
  constructor
  · exact inv_nonneg.2 (le_trans zero_le_one hden)
  · exact inv_le_one_of_one_le₀ hden

lemma step_mono {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) {u v : State n}
    (hu : u ∈ box n) (hv : v ∈ box n) (huv : u ≤ v) : step w θ u ≤ step w θ v := by
  intro c
  unfold step
  rw [box_iff] at hu hv
  set Pu := ∏ j, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j))
  set Pv := ∏ j, factor (strength (w c.1 j)) (v (c.1, !c.2)) (v (neighbor w c j))
  have hPu : 1 ≤ Pu := by
    apply Finset.one_le_prod
    intro j _
    exact factor_one_le (strength_nonneg _) (hu _) (hu _)
  have hPv : 1 ≤ Pv := by
    apply Finset.one_le_prod
    intro j _
    exact factor_one_le (strength_nonneg _) (hv _) (hv _)
  have hPup : 0 < Pu := lt_of_lt_of_le zero_lt_one hPu
  have hPvp : 0 < Pv := lt_of_lt_of_le zero_lt_one hPv
  have hPP : Pu ≤ Pv := by
    apply Finset.prod_le_prod
    · intro j _
      exact le_trans zero_le_one (factor_one_le (strength_nonneg _) (hu _) (hu _))
    · intro j _
      exact factor_mono (strength_nonneg _) (hu _) (hv _) (hu _) (hv _) (huv _) (huv _)
  have hE : 0 < Real.exp (-bias w θ c) := Real.exp_pos _
  have hdiv : Real.exp (-bias w θ c)/Pv ≤ Real.exp (-bias w θ c)/Pu :=
    div_le_div_of_nonneg_left hE.le hPup hPP
  have hden : 1 + Real.exp (-bias w θ c)/Pv ≤ 1 + Real.exp (-bias w θ c)/Pu := by linarith
  exact inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (div_nonneg hE.le hPvp.le))) hden

end Task

namespace Task

def upd {n : ℕ} (F : State n → State n) (v : State n) (i : Fin n) : State n :=
  fun c => if c.1 = i then F v c else v c

lemma sweep_eq_foldl {n : ℕ} (F : State n → State n) (u : State n) :
    sweep F u = (List.finRange n).foldl (upd F) u := rfl

lemma upd_mem_box {n : ℕ} {F : State n → State n} (hF : ∀ u ∈ box n, F u ∈ box n)
    {u : State n} (hu : u ∈ box n) (i : Fin n) : upd F u i ∈ box n := by
  rw [box_iff] at hu ⊢
  intro c
  by_cases h : c.1 = i
  · simpa [upd, h] using (box_iff.1 (hF u (box_iff.2 hu))) c
  · simpa [upd, h] using hu c

lemma upd_mono {n : ℕ} {F : State n → State n}
    (hF : ∀ u ∈ box n, ∀ v ∈ box n, u ≤ v → F u ≤ F v)
    {u v : State n} (hu : u ∈ box n) (hv : v ∈ box n) (huv : u ≤ v) (i : Fin n) :
    upd F u i ≤ upd F v i := by
  intro c
  by_cases h : c.1 = i
  · simpa [upd, h] using hF u hu v hv huv c
  · simpa [upd, h] using huv c

lemma foldl_upd_mem_box {n : ℕ} {F : State n → State n} (hF : ∀ u ∈ box n, F u ∈ box n)
    (l : List (Fin n)) : ∀ u ∈ box n, l.foldl (upd F) u ∈ box n := by
  induction l with
  | nil => intro u hu; simpa using hu
  | cons i l ih =>
      intro u hu
      rw [List.foldl_cons]
      exact ih (upd F u i) (upd_mem_box hF hu i)

lemma foldl_upd_mono {n : ℕ} {F : State n → State n}
    (hF : ∀ u ∈ box n, ∀ v ∈ box n, u ≤ v → F u ≤ F v)
    (hFb : ∀ u ∈ box n, F u ∈ box n)
    (l : List (Fin n)) : ∀ u ∈ box n, ∀ v ∈ box n, u ≤ v →
      l.foldl (upd F) u ≤ l.foldl (upd F) v := by
  induction l with
  | nil => intro u hu v hv huv; simpa using huv
  | cons i l ih =>
      intro u hu v hv huv
      rw [List.foldl_cons, List.foldl_cons]
      exact ih (upd F u i) (upd_mem_box hFb hu i) (upd F v i) (upd_mem_box hFb hv i)
        (upd_mono hF hu hv huv i)

lemma foldl_upd_fixed {n : ℕ} {F : State n → State n} {p : State n} (hp : F p = p)
    (l : List (Fin n)) : l.foldl (upd F) p = p := by
  induction l with
  | nil => rfl
  | cons i l ih =>
      rw [List.foldl_cons]
      have h : upd F p i = p := by
        funext c
        by_cases hc : c.1 = i
        · simp [upd, hc, hp]
        · simp [upd, hc]
      rw [h]
      exact ih

lemma upd_spec {n : ℕ} {F : State n → State n}
    (hF : ∀ u ∈ box n, ∀ v ∈ box n, u ≤ v → F u ≤ F v)
    (hFb : ∀ u ∈ box n, F u ∈ box n)
    {u : State n} (hu : u ∈ box n) (huF : u ≤ F u) (i : Fin n) :
    u ≤ upd F u i ∧ upd F u i ≤ F (upd F u i) := by
  have hu' : upd F u i ∈ box n := upd_mem_box hFb hu i
  have huu' : u ≤ upd F u i := by
    intro c
    by_cases h : c.1 = i
    · simpa [upd, h] using huF c
    · simp [upd, h]
  refine ⟨huu', ?_⟩
  intro c
  have h1 : upd F u i c ≤ F u c := by
    by_cases h : c.1 = i
    · simp [upd, h]
    · simpa [upd, h] using huF c
  exact h1.trans (hF u hu (upd F u i) hu' huu' c)

lemma foldl_upd_spec {n : ℕ} {F : State n → State n}
    (hF : ∀ u ∈ box n, ∀ v ∈ box n, u ≤ v → F u ≤ F v)
    (hFb : ∀ u ∈ box n, F u ∈ box n)
    (l : List (Fin n)) : ∀ u ∈ box n, u ≤ F u →
      u ≤ l.foldl (upd F) u ∧ l.foldl (upd F) u ≤ F (l.foldl (upd F) u) := by
  induction l with
  | nil => intro u hu huF; exact ⟨le_refl u, huF⟩
  | cons i l ih =>
      intro u hu huF
      rw [List.foldl_cons]
      have h1 := upd_spec hF hFb hu huF i
      have h2 := ih (upd F u i) (upd_mem_box hFb hu i) h1.2
      exact ⟨h1.1.trans h2.1, h2.2⟩

end Task

namespace Task

lemma exists_least_fixed {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    ∃ p ∈ box n, step w θ p = p ∧ ∀ v ∈ box n, step w θ v = v → p ≤ v := by
  haveI : Fact ((0:State n) ≤ 1) := ⟨fun c => zero_le_one⟩
  let Fb : Set.Icc (0:State n) 1 →o Set.Icc (0:State n) 1 :=
    { toFun := fun z => ⟨step w θ z.1, step_maps_box w θ z.2⟩
      monotone' := fun a b hab => step_mono w θ a.2 b.2 hab }
  refine ⟨Fb.lfp.1, Fb.lfp.2, ?_, ?_⟩
  · exact congrArg Subtype.val (OrderHom.map_lfp Fb)
  · intro v hv hfix
    exact OrderHom.lfp_le_fixed Fb (a := ⟨v, hv⟩) (Subtype.ext hfix)

end Task

namespace Task

lemma iterate_spec {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {p : State n} (hp : p ∈ box n) (hfix : step w θ p = p) :
    ∀ k : ℕ, ((sweep (step w θ))^[k] 0 ∈ box n) ∧
      (sweep (step w θ))^[k] 0 ≤ step w θ ((sweep (step w θ))^[k] 0) ∧
      (sweep (step w θ))^[k] 0 ≤ p ∧
      (sweep (step w θ))^[k] 0 ≤ sweep (step w θ) ((sweep (step w θ))^[k] 0) := by
  intro k
  induction k with
  | zero =>
      have h0 : (0:State n) ∈ box n := ⟨fun c => le_refl 0, fun c => zero_le_one⟩
      have hF0 : (0:State n) ≤ step w θ 0 := fun c => (box_iff.1 (step_maps_box w θ h0) c).1
      have hspec := foldl_upd_spec (fun u hu v hv huv => step_mono w θ hu hv huv)
        (fun u hu => step_maps_box w θ hu) (List.finRange n) 0 h0 hF0
      rw [← sweep_eq_foldl] at hspec
      exact ⟨h0, hF0, fun c => (box_iff.1 hp c).1, hspec.1⟩
  | succ k ih =>
      rcases ih with ⟨hb, hFb, hbp, hasc⟩
      have hspec := foldl_upd_spec (fun u hu v hv huv => step_mono w θ hu hv huv)
        (fun u hu => step_maps_box w θ hu) (List.finRange n) _ hb hFb
      rw [← sweep_eq_foldl] at hspec
      have hmono := foldl_upd_mono (fun u hu v hv huv => step_mono w θ hu hv huv)
        (fun u hu => step_maps_box w θ hu) (List.finRange n) _ hb p hp hbp
      rw [← sweep_eq_foldl, foldl_upd_fixed hfix] at hmono
      have hb' : sweep (step w θ) ((sweep (step w θ))^[k] 0) ∈ box n :=
        foldl_upd_mem_box (fun u hu => step_maps_box w θ hu) (List.finRange n) _ hb
      have hspec' := foldl_upd_spec (fun u hu v hv huv => step_mono w θ hu hv huv)
        (fun u hu => step_maps_box w θ hu) (List.finRange n) _ hb' hspec.2
      rw [← sweep_eq_foldl] at hspec'
      rw [Function.iterate_succ_apply']
      exact ⟨hb', hspec.2, hmono, hspec'.1⟩

lemma iterate_mono {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {p : State n} (hp : p ∈ box n) (hfix : step w θ p = p) :
    Monotone (fun k => (sweep (step w θ))^[k] 0) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [Function.iterate_succ_apply']
  exact (iterate_spec w θ hp hfix k).2.2.2

end Task

namespace Task

lemma step_continuousOn {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    ContinuousOn (step w θ) (box n) := by
  apply continuousOn_pi.2
  intro c
  unfold step
  have hfac : ∀ j ∈ (Finset.univ : Finset (Fin n)), ContinuousOn
      (fun u : State n => factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j))) (box n) := by
    intro j _
    unfold factor
    apply ContinuousOn.add continuousOn_const
    apply ContinuousOn.div
    · exact continuousOn_const.mul (continuous_apply (neighbor w c j)).continuousOn
    · apply ContinuousOn.add continuousOn_const
      apply ContinuousOn.mul
      · exact continuousOn_const.mul (continuousOn_const.sub (continuous_apply (c.1, !c.2)).continuousOn)
      · exact continuousOn_const.sub (continuous_apply (neighbor w c j)).continuousOn
    · intro u hu
      have hd := factor_den_one_le (strength_nonneg (w c.1 j)) (box_iff.1 hu (c.1, !c.2)) (box_iff.1 hu (neighbor w c j))
      linarith
  have hprod := continuousOn_finsetProd (Finset.univ : Finset (Fin n)) hfac
  have hPpos : ∀ u ∈ box n, 0 < ∏ j, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)) := by
    intro u hu
    apply Finset.prod_pos
    intro j _
    exact factor_pos (strength_nonneg _) (box_iff.1 hu (c.1, !c.2)) (box_iff.1 hu (neighbor w c j))
  apply ContinuousOn.inv₀
  · apply ContinuousOn.add continuousOn_const
    exact continuousOn_const.div hprod (fun u hu => (hPpos u hu).ne')
  · intro u hu
    have h1 : 0 < Real.exp (-bias w θ c)/∏ j, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)) :=
      div_pos (Real.exp_pos _) (hPpos u hu)
    linarith

end Task

namespace Task

lemma certificate_exists {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {p : State n} (hp : p ∈ box n) (hfix : step w θ p = p)
    (hleast : ∀ v ∈ box n, step w θ v = v → p ≤ v) (ε : ℝ) (hε : 0 < ε) :
    ∃ κ > 0, certificate (step w θ) ε κ := by
  classical
  let K := Set.Icc (0:State n) 1
  have hK : IsCompact K := isCompact_Icc
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A : Set K := {z | (z:State n) ≤ step w θ z}
  let B : Set K := {z | ∃ i, ε ≤ p i - (z:State n) i}
  have hval : Continuous (fun z : K => (z:State n)) := continuous_subtype_val
  have hF : Continuous (fun z : K => step w θ (z:State n)) := (step_continuousOn w θ).domRestrict
  have hA : IsClosed A := by
    have hAe : A = ⋂ c, {z : K | (z:State n) c ≤ step w θ (z:State n) c} := by
      ext z
      simp only [A, mem_setOf_eq, mem_iInter, Pi.le_def]
    rw [hAe]
    exact isClosed_iInter (fun c => isClosed_le ((continuous_apply c).comp hval)
      ((continuous_apply c).comp hF))
  have hB : IsClosed B := by
    have hBe : B = ⋃ i, {z : K | ε ≤ p i - (z:State n) i} := by
      ext z
      simp only [B, mem_setOf_eq, mem_iUnion]
    rw [hBe]
    exact isClosed_iUnion_of_finite (fun i => isClosed_le continuous_const
      (continuous_const.sub ((continuous_apply i).comp hval)))
  have hs : IsCompact (A ∩ B) := isCompact_univ.of_isClosed_subset (hA.inter hB) (subset_univ _)
  have hfcont : Continuous (fun z : K => ∑ c, (step w θ (z:State n) c - (z:State n) c)) := by
    apply continuous_finset_sum
    intro c _
    exact ((continuous_apply c).comp hF).sub ((continuous_apply c).comp hval)
  have hfpos : ∀ z ∈ A ∩ B, 0 < ∑ c, (step w θ (z:State n) c - (z:State n) c) := by
    intro z hz
    have hnn : 0 ≤ ∑ c, (step w θ (z:State n) c - (z:State n) c) :=
      Finset.sum_nonneg (fun c _ => sub_nonneg.2 (hz.1 c))
    rcases lt_or_eq_of_le hnn with h | h
    · exact h
    · exfalso
      have hzero : ∀ c ∈ (Finset.univ : Finset (Site n)), step w θ (z:State n) c - (z:State n) c = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sub_nonneg.2 (hz.1 c))).1 h.symm
      have hzfix : step w θ (z:State n) = (z:State n) :=
        funext (fun c => sub_eq_zero.1 (hzero c (Finset.mem_univ c)))
      have hpz : p ≤ (z:State n) := hleast z.1 z.2 hzfix
      rcases hz.2 with ⟨i, hi⟩
      have hpi := hpz i
      linarith
  obtain ⟨κ, hκ, hbound⟩ := hs.exists_forall_le' hfcont.continuousOn hfpos
  refine ⟨κ, hκ, ?_⟩
  intro z hzbox hzF H
  have hpz := H p hp hfix
  apply hbound ⟨z, hzbox⟩
  exact ⟨hzF, hpz⟩

end Task

namespace Task

lemma foldl_upd_not_mem {n : ℕ} {F : State n → State n} (l : List (Fin n))
    {u : State n} {c : Site n} (h : c.1 ∉ l) : l.foldl (upd F) u c = u c := by
  induction l generalizing u with
  | nil => rfl
  | cons i l ih =>
      have h1 : c.1 ≠ i := fun e => h (List.mem_cons.2 (Or.inl e))
      have h2 : c.1 ∉ l := fun e => h (List.mem_cons.2 (Or.inr e))
      rw [List.foldl_cons, ih h2]
      simp [upd, h1]

lemma foldl_upd_F_le {n : ℕ} {F : State n → State n}
    (hF : ∀ u ∈ box n, ∀ v ∈ box n, u ≤ v → F u ≤ F v)
    (hFb : ∀ u ∈ box n, F u ∈ box n)
    (l : List (Fin n)) (hnodup : l.Nodup) : ∀ u ∈ box n, u ≤ F u → ∀ c : Site n, c.1 ∈ l →
      F u c ≤ l.foldl (upd F) u c := by
  induction l with
  | nil => intro u hu huF c hc; simp at hc
  | cons i l ih =>
      intro u hu huF c hc
      have hn := List.nodup_cons.1 hnodup
      have hspec := upd_spec hF hFb hu huF i
      have hu' : upd F u i ∈ box n := upd_mem_box hFb hu i
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hc with hci | hci
      · have hnot : c.1 ∉ l := by simpa [hci] using hn.1
        rw [foldl_upd_not_mem l hnot]
        simp [upd, hci]
      · exact (hF u hu (upd F u i) hu' hspec.1 c).trans (ih hn.2 (upd F u i) hu' hspec.2 c hci)

end Task

namespace Task

lemma certificate_convergence {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {p : State n} (hp : p ∈ box n) (hfix : step w θ p = p)
    (hleast : ∀ v ∈ box n, step w θ v = v → p ≤ v)
    {ε κ : ℝ} (_hε : 0 < ε) (_hκ : 0 < κ)
    (hcert : certificate (step w θ) ε κ) (k : ℕ) (hk : 2*(n:ℝ) < (k:ℝ)*κ) (i : Site n) :
    p i - (sweep (step w θ))^[k] 0 i < ε := by
  by_contra hge
  have hge' : ε ≤ p i - (sweep (step w θ))^[k] 0 i := not_lt.1 hge
  let u : ℕ → State n := fun j => (sweep (step w θ))^[j] 0
  have hu : ∀ j, u j = (sweep (step w θ))^[j] 0 := fun j => rfl
  have hmono : Monotone u := iterate_mono w θ hp hfix
  have hspec : ∀ j, u j ∈ box n ∧ u j ≤ step w θ (u j) ∧ u j ≤ p ∧
      u j ≤ sweep (step w θ) (u j) := fun j => iterate_spec w θ hp hfix j
  have hstep : ∀ j ∈ Finset.range k, κ ≤ ∑ c, (step w θ (u j) c - u j c) := by
    intro j hj
    have hjk : j ≤ k := le_of_lt (Finset.mem_range.1 hj)
    have hle : u j ≤ u k := hmono hjk
    have hgap : ε ≤ p i - u j i := le_trans hge' (sub_le_sub_left (hle i) (p i))
    apply hcert (u j) (hspec j).1 (hspec j).2.1
    intro p' hp' hfix'
    exact ⟨i, le_trans hgap (sub_le_sub_right (hleast p' hp' hfix' i) (u j i))⟩
  have hsw : ∀ j ∈ Finset.range k, κ ≤ ∑ c, (sweep (step w θ) (u j) c - u j c) := by
    intro j hj
    refine (hstep j hj).trans (Finset.sum_le_sum (fun c _ => sub_le_sub_right ?_ (u j c)))
    rw [sweep_eq_foldl]
    exact foldl_upd_F_le (fun a ha b hb hab => step_mono w θ ha hb hab)
      (fun a ha => step_maps_box w θ ha) (List.finRange n) (List.nodup_finRange n) (u j)
      (hspec j).1 (hspec j).2.1 c (List.mem_finRange c.1)
  have hsum : ∑ j ∈ Finset.range k, κ ≤ ∑ j ∈ Finset.range k, ∑ c, (sweep (step w θ) (u j) c - u j c) :=
    Finset.sum_le_sum hsw
  have hswap : ∑ j ∈ Finset.range k, ∑ c, (sweep (step w θ) (u j) c - u j c) =
      ∑ c, ∑ j ∈ Finset.range k, (u (j+1) c - u j c) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro j _
    have hstepiter : u (j+1) = sweep (step w θ) (u j) := Function.iterate_succ_apply' _ j 0
    rw [hstepiter]
  have htel : ∑ c, ∑ j ∈ Finset.range k, (u (j+1) c - u j c) = ∑ c, u k c := by
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_range_sub (fun j => u j c) k]
    simp [u, Function.iterate_zero_apply]
  have hcard : Fintype.card (Site n) = 2*n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have hub : ∑ c, u k c ≤ 2*(n:ℝ) := by
    calc
      ∑ c, u k c ≤ ∑ _c : Site n, (1:ℝ) := Finset.sum_le_sum (fun c _ => (box_iff.1 (hspec k).1 c).2)
      _ = (Fintype.card (Site n) : ℝ) := by simp
      _ = 2*(n:ℝ) := by rw [hcard]; norm_cast
  have hlhs : ∑ j ∈ Finset.range k, κ = (k:ℝ)*κ := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hfinal : (k:ℝ)*κ ≤ 2*(n:ℝ) := by
    calc
      (k:ℝ)*κ = ∑ j ∈ Finset.range k, κ := hlhs.symm
      _ ≤ ∑ j ∈ Finset.range k, ∑ c, (sweep (step w θ) (u j) c - u j c) := hsum
      _ = ∑ c, ∑ j ∈ Finset.range k, (u (j+1) c - u j c) := hswap
      _ = ∑ c, u k c := htel
      _ ≤ 2*(n:ℝ) := hub
  exact absurd hfinal (not_le.2 hk)

end Task

namespace Task

lemma factor_hasDerivAt {a v0 dv z0 dz t : ℝ}
    (hD0 : 1 + a*(1-(v0+t*dv))*(1-(z0+t*dz)) ≠ 0) :
    HasDerivAt (fun t => factor a (v0+t*dv) (z0+t*dz))
      ((a*dz + a^2*(z0+t*dz)*(1-(z0+t*dz))*dv + a^2*(1-(v0+t*dv))*dz)/
        (1 + a*(1-(v0+t*dv))*(1-(z0+t*dz)))^2) t := by
  unfold factor
  have hv : HasDerivAt (fun t => v0 + t*dv) dv t := by
    simpa using ((hasDerivAt_id t).mul_const dv).const_add v0
  have hz : HasDerivAt (fun t => z0 + t*dz) dz t := by
    simpa using ((hasDerivAt_id t).mul_const dz).const_add z0
  have h1 : HasDerivAt (fun t => 1 - (v0 + t*dv)) (-dv) t := hv.const_sub 1
  have h2 : HasDerivAt (fun t => 1 - (z0 + t*dz)) (-dz) t := hz.const_sub 1
  have h3 : HasDerivAt (fun t => (a*(1 - (v0 + t*dv)))*(1 - (z0 + t*dz)))
      ((a*(-dv))*(1 - (z0 + t*dz)) + (a*(1 - (v0 + t*dv)))*(-dz)) t :=
    (h1.const_mul a).mul h2
  have hD : HasDerivAt (fun t => 1 + (a*(1 - (v0 + t*dv)))*(1 - (z0 + t*dz)))
      ((a*(-dv))*(1 - (z0 + t*dz)) + (a*(1 - (v0 + t*dv)))*(-dz)) t :=
    h3.const_add 1
  have hN : HasDerivAt (fun t => a*(z0 + t*dz)) (a*dz) t := hz.const_mul a
  have hr := hN.div hD hD0
  have hf := hr.const_add 1
  refine hf.congr_deriv ?_
  ring

end Task

namespace Task

lemma step_eq_sigmoid {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {u : State n} (hu : u ∈ box n) (c : Site n) :
    step w θ u c = Real.sigmoid (bias w θ c +
      ∑ j, Real.log (factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)))) := by
  have hPpos : 0 < ∏ j, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)) := by
    apply Finset.prod_pos
    intro j _
    exact factor_pos (strength_nonneg _) (box_iff.1 hu _) (box_iff.1 hu _)
  have hlog : Real.log (∏ j, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j))) =
      ∑ j, Real.log (factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j))) :=
    Real.log_prod (fun j _ => (factor_pos (strength_nonneg _) (box_iff.1 hu _) (box_iff.1 hu _)).ne')
  have hexp : Real.exp (-(bias w θ c + ∑ j, Real.log (factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j))))) =
      Real.exp (-bias w θ c)/∏ j, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)) := by
    have hneg : -(bias w θ c + ∑ j, Real.log (factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)))) =
        -bias w θ c - Real.log (∏ j, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j))) := by
      rw [← hlog]
      ring
    rw [hneg, Real.exp_sub, Real.exp_log hPpos]
  unfold step Real.sigmoid
  rw [hexp]

end Task

namespace Task

noncomputable def segState {n : ℕ} (u v : State n) (t : ℝ) : State n :=
  fun c => u c + t*(v c - u c)

lemma segState_apply {n : ℕ} (u v : State n) (t : ℝ) (c : Site n) :
    segState u v t c = u c + t*(v c - u c) := rfl

lemma segState_hasDerivAt {n : ℕ} (u v : State n) (c : Site n) (t : ℝ) :
    HasDerivAt (fun t => segState u v t c) (v c - u c) t := by
  unfold segState
  simpa using ((hasDerivAt_id t).mul_const (v c - u c)).const_add (u c)

lemma segState_mem_box {n : ℕ} {u v : State n} (hu : u ∈ box n) (hv : v ∈ box n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : segState u v t ∈ box n := by
  rw [box_iff] at hu hv ⊢
  intro c
  have heq : u c + t*(v c - u c) = (1-t)*u c + t*v c := by ring
  rw [segState_apply, heq]
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (hu c).1) (mul_nonneg ht.1 (hv c).1)
  · calc
      (1-t)*u c + t*v c ≤ (1-t)*1 + t*1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hu c).2 (sub_nonneg.2 ht.2))
          (mul_le_mul_of_nonneg_left (hv c).2 ht.1)
      _ = 1 := by ring

end Task

namespace Task

lemma segState_zero {n : ℕ} (u v : State n) : segState u v 0 = u := by
  funext c
  simp [segState]

lemma segState_one {n : ℕ} (u v : State n) : segState u v 1 = v := by
  funext c
  simp [segState]

end Task

namespace Task

noncomputable def segFactor {n : ℕ} (w : Fin n → Fin n → ℝ) (u v : State n) (c : Site n)
    (j : Fin n) (t : ℝ) : ℝ :=
  factor (strength (w c.1 j)) (segState u v t (c.1, !c.2)) (segState u v t (neighbor w c j))

noncomputable def segFactorDeriv {n : ℕ} (w : Fin n → Fin n → ℝ) (u v : State n) (c : Site n)
    (j : Fin n) (t : ℝ) : ℝ :=
  (strength (w c.1 j)*(v (neighbor w c j) - u (neighbor w c j)) +
    (strength (w c.1 j))^2*(segState u v t (neighbor w c j))*(1 - segState u v t (neighbor w c j))*(v (c.1, !c.2) - u (c.1, !c.2)) +
    (strength (w c.1 j))^2*(1 - segState u v t (c.1, !c.2))*(v (neighbor w c j) - u (neighbor w c j)))/
    (1 + strength (w c.1 j)*(1 - segState u v t (c.1, !c.2))*(1 - segState u v t (neighbor w c j)))^2

noncomputable def segB {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (u v : State n)
    (c : Site n) (t : ℝ) : ℝ :=
  bias w θ c + ∑ j, Real.log (segFactor w u v c j t)

noncomputable def segH {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (u v : State n)
    (c : Site n) (t : ℝ) : ℝ :=
  Real.sigmoid (segB w θ u v c t)

noncomputable def segHDeriv {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (u v : State n)
    (c : Site n) (t : ℝ) : ℝ :=
  Real.sigmoid (segB w θ u v c t)*(1 - Real.sigmoid (segB w θ u v c t))*
    ∑ j, segFactorDeriv w u v c j t/segFactor w u v c j t

lemma segFactor_hasDerivAt {n : ℕ} (w : Fin n → Fin n → ℝ) (u v : State n) (c : Site n)
    (j : Fin n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ box n) (hv : v ∈ box n) :
    HasDerivAt (segFactor w u v c j) (segFactorDeriv w u v c j t) t := by
  have hseg := segState_mem_box hu hv ht
  have hD := factor_den_one_le (strength_nonneg (w c.1 j)) (box_iff.1 hseg (c.1, !c.2))
    (box_iff.1 hseg (neighbor w c j))
  have hD0 : 1 + strength (w c.1 j)*(1 - segState u v t (c.1, !c.2))*(1 - segState u v t (neighbor w c j)) ≠ 0 := by
    linarith
  have := factor_hasDerivAt (a := strength (w c.1 j)) (v0 := u (c.1, !c.2)) (dv := v (c.1, !c.2) - u (c.1, !c.2))
    (z0 := u (neighbor w c j)) (dz := v (neighbor w c j) - u (neighbor w c j)) (t := t) (by
      simpa [segState] using hD0)
  unfold segFactor segFactorDeriv segState
  exact this

end Task

namespace Task

lemma segH_hasDerivAt {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (u v : State n)
    (c : Site n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ box n) (hv : v ∈ box n) :
    HasDerivAt (segH w θ u v c) (segHDeriv w θ u v c t) t := by
  have hseg := segState_mem_box hu hv ht
  have hpos : ∀ j, 0 < segFactor w u v c j t := fun j =>
    factor_pos (strength_nonneg _) (box_iff.1 hseg (c.1, !c.2)) (box_iff.1 hseg (neighbor w c j))
  have hf := fun j => segFactor_hasDerivAt w u v c j ht hu hv
  have hlog : ∀ j, HasDerivAt (fun t => Real.log (segFactor w u v c j t))
      (segFactorDeriv w u v c j t/segFactor w u v c j t) t := fun j => HasDerivAt.log (hf j) (hpos j).ne'
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hlog j)
  have hB : HasDerivAt (segB w θ u v c) (∑ j, segFactorDeriv w u v c j t/segFactor w u v c j t) t := by
    unfold segB
    simpa using hsum.const_add (bias w θ c)
  have hsig := (Real.hasDerivAt_sigmoid (segB w θ u v c t)).comp t hB
  unfold segH segHDeriv
  simpa only [Function.comp_def] using hsig

end Task

namespace Task

lemma segH_bound {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (u v : State n)
    (c : Site n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ box n) (hv : v ∈ box n) :
    |segHDeriv w θ u v c t| ≤ rowSlope w c.1 * dist u v := by
  have hseg := segState_mem_box hu hv ht
  have hv0 : 0 ≤ segState u v t (c.1, !c.2) := (box_iff.1 hseg (c.1, !c.2)).1
  have hv1 : segState u v t (c.1, !c.2) ≤ 1 := (box_iff.1 hseg (c.1, !c.2)).2
  have hd0 : 0 ≤ dist u v := dist_nonneg
  have hcoord : ∀ x : Site n, |v x - u x| ≤ dist u v := by
    intro x
    have h := dist_le_pi_dist u v x
    rw [Real.dist_eq] at h
    rwa [abs_sub_comm]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      |segFactorDeriv w u v c j t/segFactor w u v c j t| ≤
        (strength (w c.1 j) + 2*(strength (w c.1 j))^2)*dist u v := by
    intro j _
    have ha := strength_nonneg (w c.1 j)
    have hz0 : 0 ≤ segState u v t (neighbor w c j) := (box_iff.1 hseg (neighbor w c j)).1
    have hz1 : segState u v t (neighbor w c j) ≤ 1 := (box_iff.1 hseg (neighbor w c j)).2
    have hD1 : 1 ≤ 1 + strength (w c.1 j)*(1 - segState u v t (c.1, !c.2))*(1 - segState u v t (neighbor w c j)) :=
      factor_den_one_le ha (box_iff.1 hseg (c.1, !c.2)) (box_iff.1 hseg (neighbor w c j))
    have hD2 : 1 ≤ (1 + strength (w c.1 j)*(1 - segState u v t (c.1, !c.2))*(1 - segState u v t (neighbor w c j)))^2 :=
      one_le_pow₀ hD1
    have hf1 : 1 ≤ segFactor w u v c j t := factor_one_le ha (box_iff.1 hseg (c.1, !c.2)) (box_iff.1 hseg (neighbor w c j))
    have hzprod : segState u v t (neighbor w c j)*(1 - segState u v t (neighbor w c j)) ≤ 1 :=
      mul_le_one₀ hz1 (sub_nonneg.2 hz1) (sub_le_self 1 hz0)
    have hvsub : 1 - segState u v t (c.1, !c.2) ≤ 1 := sub_le_self 1 hv0
    have hdv := hcoord (c.1, !c.2)
    have hdz := hcoord (neighbor w c j)
    have hnum : |strength (w c.1 j)*(v (neighbor w c j) - u (neighbor w c j)) +
          (strength (w c.1 j))^2*(segState u v t (neighbor w c j))*(1 - segState u v t (neighbor w c j))*(v (c.1, !c.2) - u (c.1, !c.2)) +
          (strength (w c.1 j))^2*(1 - segState u v t (c.1, !c.2))*(v (neighbor w c j) - u (neighbor w c j))| ≤
        (strength (w c.1 j) + 2*(strength (w c.1 j))^2)*dist u v := by
      have htri : |strength (w c.1 j)*(v (neighbor w c j) - u (neighbor w c j)) +
            (strength (w c.1 j))^2*(segState u v t (neighbor w c j))*(1 - segState u v t (neighbor w c j))*(v (c.1, !c.2) - u (c.1, !c.2)) +
            (strength (w c.1 j))^2*(1 - segState u v t (c.1, !c.2))*(v (neighbor w c j) - u (neighbor w c j))| ≤
          |strength (w c.1 j)*(v (neighbor w c j) - u (neighbor w c j))| +
            |(strength (w c.1 j))^2*(segState u v t (neighbor w c j))*(1 - segState u v t (neighbor w c j))*(v (c.1, !c.2) - u (c.1, !c.2))| +
            |(strength (w c.1 j))^2*(1 - segState u v t (c.1, !c.2))*(v (neighbor w c j) - u (neighbor w c j))| := by
        have h1 := abs_add_le (strength (w c.1 j)*(v (neighbor w c j) - u (neighbor w c j)) +
          (strength (w c.1 j))^2*(segState u v t (neighbor w c j))*(1 - segState u v t (neighbor w c j))*(v (c.1, !c.2) - u (c.1, !c.2)))
          ((strength (w c.1 j))^2*(1 - segState u v t (c.1, !c.2))*(v (neighbor w c j) - u (neighbor w c j)))
        have h2 := abs_add_le (strength (w c.1 j)*(v (neighbor w c j) - u (neighbor w c j)))
          ((strength (w c.1 j))^2*(segState u v t (neighbor w c j))*(1 - segState u v t (neighbor w c j))*(v (c.1, !c.2) - u (c.1, !c.2)))
        linarith
      have heq1 : |strength (w c.1 j)*(v (neighbor w c j) - u (neighbor w c j))| =
          strength (w c.1 j)*|v (neighbor w c j) - u (neighbor w c j)| := by
        rw [abs_mul, abs_of_nonneg ha]
      have heq2 : |(strength (w c.1 j))^2*(segState u v t (neighbor w c j))*(1 - segState u v t (neighbor w c j))*(v (c.1, !c.2) - u (c.1, !c.2))| =
          (strength (w c.1 j))^2*(segState u v t (neighbor w c j)*(1 - segState u v t (neighbor w c j)))*|v (c.1, !c.2) - u (c.1, !c.2)| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hz0,
          abs_of_nonneg (sub_nonneg.2 hz1)]
        ring
      have heq3 : |(strength (w c.1 j))^2*(1 - segState u v t (c.1, !c.2))*(v (neighbor w c j) - u (neighbor w c j))| =
          (strength (w c.1 j))^2*(1 - segState u v t (c.1, !c.2))*|v (neighbor w c j) - u (neighbor w c j)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sub_nonneg.2 hv1)]
      have hb1 : strength (w c.1 j)*|v (neighbor w c j) - u (neighbor w c j)| ≤ strength (w c.1 j)*dist u v :=
        mul_le_mul_of_nonneg_left hdz ha
      have hb2 : (strength (w c.1 j))^2*(segState u v t (neighbor w c j)*(1 - segState u v t (neighbor w c j)))*|v (c.1, !c.2) - u (c.1, !c.2)| ≤
          (strength (w c.1 j))^2*1*dist u v := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hzprod (sq_nonneg _)
        · exact hdv
        · exact abs_nonneg _
        · exact mul_nonneg (sq_nonneg _) zero_le_one
      have hb3 : (strength (w c.1 j))^2*(1 - segState u v t (c.1, !c.2))*|v (neighbor w c j) - u (neighbor w c j)| ≤
          (strength (w c.1 j))^2*1*dist u v := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hvsub (sq_nonneg _)
        · exact hdz
        · exact abs_nonneg _
        · exact mul_nonneg (sq_nonneg _) zero_le_one
      rw [heq1, heq2, heq3] at htri
      nlinarith [htri, hb1, hb2, hb3]
    have hdenpos : 0 < (1 + strength (w c.1 j)*(1 - segState u v t (c.1, !c.2))*(1 - segState u v t (neighbor w c j)))^2 :=
      lt_of_lt_of_le zero_lt_one hD2
    have hfpos : 0 < segFactor w u v c j t := lt_of_lt_of_le zero_lt_one hf1
    have hdiv : |segFactorDeriv w u v c j t/segFactor w u v c j t| =
        (|strength (w c.1 j)*(v (neighbor w c j) - u (neighbor w c j)) +
          (strength (w c.1 j))^2*(segState u v t (neighbor w c j))*(1 - segState u v t (neighbor w c j))*(v (c.1, !c.2) - u (c.1, !c.2)) +
          (strength (w c.1 j))^2*(1 - segState u v t (c.1, !c.2))*(v (neighbor w c j) - u (neighbor w c j))|/
          (1 + strength (w c.1 j)*(1 - segState u v t (c.1, !c.2))*(1 - segState u v t (neighbor w c j)))^2)/segFactor w u v c j t := by
      unfold segFactorDeriv
      rw [abs_div, abs_div, abs_of_pos hdenpos, abs_of_pos hfpos]
    rw [hdiv]
    have h1 : |strength (w c.1 j)*(v (neighbor w c j) - u (neighbor w c j)) +
          (strength (w c.1 j))^2*(segState u v t (neighbor w c j))*(1 - segState u v t (neighbor w c j))*(v (c.1, !c.2) - u (c.1, !c.2)) +
          (strength (w c.1 j))^2*(1 - segState u v t (c.1, !c.2))*(v (neighbor w c j) - u (neighbor w c j))|/
          (1 + strength (w c.1 j)*(1 - segState u v t (c.1, !c.2))*(1 - segState u v t (neighbor w c j)))^2 ≤
        |strength (w c.1 j)*(v (neighbor w c j) - u (neighbor w c j)) +
          (strength (w c.1 j))^2*(segState u v t (neighbor w c j))*(1 - segState u v t (neighbor w c j))*(v (c.1, !c.2) - u (c.1, !c.2)) +
          (strength (w c.1 j))^2*(1 - segState u v t (c.1, !c.2))*(v (neighbor w c j) - u (neighbor w c j))| :=
      div_le_self (abs_nonneg _) hD2
    have hnn : 0 ≤ |strength (w c.1 j)*(v (neighbor w c j) - u (neighbor w c j)) +
          (strength (w c.1 j))^2*(segState u v t (neighbor w c j))*(1 - segState u v t (neighbor w c j))*(v (c.1, !c.2) - u (c.1, !c.2)) +
          (strength (w c.1 j))^2*(1 - segState u v t (c.1, !c.2))*(v (neighbor w c j) - u (neighbor w c j))|/
          (1 + strength (w c.1 j)*(1 - segState u v t (c.1, !c.2))*(1 - segState u v t (neighbor w c j)))^2 :=
      div_nonneg (abs_nonneg _) (le_trans zero_le_one hD2)
    exact (div_le_self hnn hf1).trans (h1.trans hnum)
  have hS : |∑ j, segFactorDeriv w u v c j t/segFactor w u v c j t| ≤
      (∑ j, (strength (w c.1 j) + 2*(strength (w c.1 j))^2))*dist u v := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_mul]
  have hs0 : 0 < Real.sigmoid (segB w θ u v c t) := Real.sigmoid_pos _
  have hs1 : Real.sigmoid (segB w θ u v c t) < 1 := Real.sigmoid_lt_one _
  have hprod : Real.sigmoid (segB w θ u v c t)*(1 - Real.sigmoid (segB w θ u v c t)) ≤ 1/4 := by
    nlinarith [sq_nonneg (Real.sigmoid (segB w θ u v c t) - 1/2)]
  have hprod0 : 0 ≤ Real.sigmoid (segB w θ u v c t)*(1 - Real.sigmoid (segB w θ u v c t)) :=
    mul_nonneg hs0.le (sub_nonneg.2 hs1.le)
  have hH : |segHDeriv w θ u v c t| = Real.sigmoid (segB w θ u v c t)*(1 - Real.sigmoid (segB w θ u v c t))*
      |∑ j, segFactorDeriv w u v c j t/segFactor w u v c j t| := by
    unfold segHDeriv
    rw [abs_mul, abs_of_nonneg hprod0]
  rw [hH]
  calc
    Real.sigmoid (segB w θ u v c t)*(1 - Real.sigmoid (segB w θ u v c t))*
        |∑ j, segFactorDeriv w u v c j t/segFactor w u v c j t| ≤
      (1/4)*((∑ j, (strength (w c.1 j) + 2*(strength (w c.1 j))^2))*dist u v) :=
        mul_le_mul hprod hS (abs_nonneg _) (by norm_num)
    _ = rowSlope w c.1 * dist u v := by unfold rowSlope; ring

end Task

namespace Task

lemma segH_zero {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (u v : State n)
    (c : Site n) (hu : u ∈ box n) : segH w θ u v c 0 = step w θ u c := by
  unfold segH segB segFactor
  rw [segState_zero]
  exact (step_eq_sigmoid w θ hu c).symm

lemma segH_one {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (u v : State n)
    (c : Site n) (hv : v ∈ box n) : segH w θ u v c 1 = step w θ v c := by
  unfold segH segB segFactor
  rw [segState_one]
  exact (step_eq_sigmoid w θ hv c).symm

lemma step_lipschitz {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {u v : State n} (hu : u ∈ box n) (hv : v ∈ box n) (c : Site n) :
    dist (step w θ u c) (step w θ v c) ≤ rowSlope w c.1 * dist u v := by
  have hderiv : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt (segH w θ u v c) (segHDeriv w θ u v c x) (Icc (0:ℝ) 1) x :=
    fun x hx => (segH_hasDerivAt w θ u v c hx hu hv).hasDerivWithinAt
  have hbound : ∀ x ∈ Ico (0:ℝ) 1, ‖segHDeriv w θ u v c x‖ ≤ rowSlope w c.1 * dist u v := by
    intro x hx
    rw [Real.norm_eq_abs]
    exact segH_bound w θ u v c (Ico_subset_Icc_self hx) hu hv
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  have hdist : dist (step w θ u c) (step w θ v c) = ‖segH w θ u v c 1 - segH w θ u v c 0‖ := by
    rw [segH_one w θ u v c hv, segH_zero w θ u v c hu, Real.dist_eq, Real.norm_eq_abs, abs_sub_comm]
  rw [hdist]
  exact hmvt

end Task

namespace Task

lemma foldl_upd_contract {n : ℕ} {F : State n → State n} {q : ℝ}
    (hFb : ∀ u ∈ box n, F u ∈ box n)
    (hLip : ∀ u ∈ box n, ∀ v ∈ box n, ∀ c, dist (F u c) (F v c) ≤ q*dist u v)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (l : List (Fin n)) :
    ∀ u ∈ box n, ∀ v ∈ box n, ∀ c : Site n, c.1 ∈ l → l.Nodup →
      dist (l.foldl (upd F) u c) (l.foldl (upd F) v c) ≤ q*dist u v := by
  induction l with
  | nil => intro u hu v hv c hc; simp at hc
  | cons i l ih =>
      intro u hu v hv c hc hnodup
      have hn := List.nodup_cons.1 hnodup
      have hu1 : upd F u i ∈ box n := upd_mem_box hFb hu i
      have hv1 : upd F v i ∈ box n := upd_mem_box hFb hv i
      have hd1 : dist (upd F u i) (upd F v i) ≤ dist u v := by
        apply (dist_pi_le_iff dist_nonneg).2
        intro x
        by_cases h : x.1 = i
        · have hL := hLip u hu v hv x
          have hqd : q*dist u v ≤ dist u v := mul_le_of_le_one_left dist_nonneg hq1
          simpa [upd, h] using hL.trans hqd
        · simpa [upd, h] using dist_le_pi_dist u v x
      rw [List.foldl_cons, List.foldl_cons]
      rcases List.mem_cons.mp hc with hci | hci
      · have hnot : c.1 ∉ l := by simpa [hci] using hn.1
        rw [foldl_upd_not_mem l hnot, foldl_upd_not_mem l hnot]
        simpa [upd, hci] using hLip u hu v hv c
      · exact (ih (upd F u i) hu1 (upd F v i) hv1 c hci hn.2).trans
          (mul_le_mul_of_nonneg_left hd1 hq0)

lemma sweep_contract {n : ℕ} {F : State n → State n} {q : ℝ}
    (hFb : ∀ u ∈ box n, F u ∈ box n)
    (hLip : ∀ u ∈ box n, ∀ v ∈ box n, ∀ c, dist (F u c) (F v c) ≤ q*dist u v)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {u v : State n} (hu : u ∈ box n) (hv : v ∈ box n) (c : Site n) :
    dist (sweep F u c) (sweep F v c) ≤ q*dist u v := by
  rw [sweep_eq_foldl, sweep_eq_foldl]
  exact foldl_upd_contract hFb hLip hq0 hq1 (List.finRange n) u hu v hv c
    (List.mem_finRange c.1) (List.nodup_finRange n)

lemma step_contract {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) {q : ℝ}
    (hrow : ∀ i, rowSlope w i ≤ q) :
    ∀ u ∈ box n, ∀ v ∈ box n, ∀ c, dist (step w θ u c) (step w θ v c) ≤ q*dist u v := by
  intro u hu v hv c
  exact (step_lipschitz w θ hu hv c).trans (mul_le_mul_of_nonneg_right (hrow c.1) dist_nonneg)

end Task

namespace Task

lemma geometric_error {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {p : State n} (hp : p ∈ box n) (hfix : step w θ p = p) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hrow : ∀ i, rowSlope w i ≤ q) :
    ∀ (k : ℕ) (i : Site n), p i - (sweep (step w θ))^[k] 0 i ≤ q^k := by
  intro k
  induction k with
  | zero =>
      intro i
      rw [Function.iterate_zero_apply, Pi.zero_apply, sub_zero, pow_zero]
      exact (box_iff.1 hp i).2
  | succ k ih =>
      intro i
      have hspec := iterate_spec w θ hp hfix k
      have hspec1 := iterate_spec w θ hp hfix (k+1)
      have hdist : dist p ((sweep (step w θ))^[k] 0) ≤ q^k := by
        apply (dist_pi_le_iff (pow_nonneg hq0 k)).2
        intro c
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hspec.2.2.1 c))]
        exact ih c
      have hsw : dist (sweep (step w θ) p i) (sweep (step w θ) ((sweep (step w θ))^[k] 0) i) ≤
          q*dist p ((sweep (step w θ))^[k] 0) :=
        sweep_contract (fun u hu => step_maps_box w θ hu) (step_contract w θ hrow) hq0 hq1.le hp hspec.1 i
      have hpfix : sweep (step w θ) p = p := by
        rw [sweep_eq_foldl]
        exact foldl_upd_fixed hfix _
      rw [hpfix] at hsw
      have hiter : (sweep (step w θ))^[k+1] 0 = sweep (step w θ) ((sweep (step w θ))^[k] 0) :=
        Function.iterate_succ_apply' _ k 0
      have hle : dist (p i) ((sweep (step w θ))^[k+1] 0 i) ≤ q*q^k := by
        rw [hiter]
        exact hsw.trans (mul_le_mul_of_nonneg_left hdist hq0)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hspec1.2.2.1 i))] at hle
      exact hle.trans (le_of_eq (pow_succ' q k).symm)

end Task

theorem Task.claim_holds : Src.S_mo_120602.Claim := by
  intro n w θ
  dsimp
  obtain ⟨p, hp, hfix, hleast⟩ := Task.exists_least_fixed w θ
  refine ⟨p, hp, hfix, hleast, ?_, ?_, ?_, ?_⟩
  · intro k
    exact (Task.iterate_spec w θ hp hfix k).2.2.1
  · intro ε hε
    exact Task.certificate_exists w θ hp hfix hleast ε hε
  · intro ε κ hε hκ hcert k hk i
    exact Task.certificate_convergence w θ hp hfix hleast hε hκ hcert k hk i
  · intro q hq0 hq1 hrow k i
    exact Task.geometric_error w θ hp hfix hq0 hq1 hrow k i

theorem OMA.solution : type_of% @OMA.S_mo_120602.main := Task.claim_holds
