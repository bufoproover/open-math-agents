import OMAStatements.S_mo_321989
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic

open Set Filter Topology

namespace OMA.Mo321989

lemma smooth_direction {f : ℝ × ℝ → ℝ} {m n : WithTop ENat}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (v : ℝ × ℝ) :
    ContDiff ℝ m (fun p => fderiv ℝ f p v) :=
  (hf.contDiff_fderiv_apply hmn).comp (contDiff_id.prodMk contDiff_const)

lemma first_slice {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (t x : ℝ) :
    deriv (fun s => f (s, x)) t = fderiv ℝ f (t, x) (1, 0) := by
  exact ((hf (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv

lemma second_slice {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (t x : ℝ) :
    deriv (fun y => f (t, y)) x = fderiv ℝ f (t, x) (0, 1) := by
  exact ((hf (t, x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).deriv

lemma deriv_zero_on {g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hg : ∀ x ∈ s, g x = 0) : ∀ x ∈ s, deriv g x = 0 := by
  intro x hx
  have h : g =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact hg y hy
  exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h).deriv

end OMA.Mo321989

open OMA.Mo321989 in
theorem OMA.solution : type_of% @OMA.S_mo_321989.main := by
  rintro T hT ⟨f, hf, hz, _, he⟩
  let g (p : ℝ × ℝ) := fderiv ℝ f p (0, 1)
  have hg : ContDiff ℝ 1 g := smooth_direction hf (by norm_num) (0, 1)
  have hf' : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg' : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hxx (t x : ℝ) :
      deriv (fun y => deriv (fun z => f (t, z)) y) x = fderiv ℝ g (t, x) (0, 1) := by
    rw [show (fun y => deriv (fun z => f (t, z)) y) = (fun y => g (t, y)) from
      funext (second_slice hf' t)]
    exact second_slice hg' t x
  let P (t : ℝ) := 4 * fderiv ℝ f (t, 0) (1, 0) * fderiv ℝ g (t, 0) (0, 1)
  have hline : Continuous (fun t : ℝ => (t, (0 : ℝ))) :=
    continuous_id.prodMk continuous_const
  have hc₁ := (smooth_direction (m := 0) hf (by norm_num) (1, 0)).continuous.comp hline
  have hc₂ := (smooth_direction (m := 0) hg (by norm_num) (0, 1)).continuous.comp hline
  have hc : Continuous P := (continuous_const.mul hc₁).mul hc₂
  have hx : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hP : T ∈ {t | P t = 1} := by
    have hcl : T ∈ closure (Ico (0 : ℝ) T) := by
      rw [closure_Ico hT.ne]
      exact ⟨hT.le, le_rfl⟩
    apply closure_minimal _ (isClosed_eq hc continuous_const) hcl
    intro t ht
    have h := he t ht 0 hx
    rwa [first_slice hf' t 0, hxx t 0] at h
  have hzero := deriv_zero_on isOpen_Ioo (deriv_zero_on isOpen_Ioo hz) 0 hx
  rw [hxx T 0] at hzero
  change P T = 1 at hP
  simp [P, hzero] at hP