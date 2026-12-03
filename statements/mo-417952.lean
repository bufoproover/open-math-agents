import Mathlib

/-!
# Are fibers in the corona of $H^\infty$ separable?

Source: https://mathoverflow.net/questions/417952
Credit: @bufoproover

Let $\mathbb D$ be the open unit disk in $\mathbb C$, and let $\mathcal M$ be
the spectrum of the complex Banach algebra $H^\infty(\mathbb D)$ of bounded
holomorphic functions on $\mathbb D$, with pointwise operations and the
supremum norm. The spectrum consists of nonzero continuous multiplicative
complex-linear functionals, with the topology of pointwise convergence on
$H^\infty(\mathbb D)$. The fiber $\mathcal M_z$ consists of the characters
$\varphi$ satisfying $\varphi(\mathrm{Id}) = z$, where $\mathrm{Id}$ is the
coordinate function $w \mapsto w$ on $\mathbb D$. The fiber has the subspace
topology.

For every $z$ on the boundary $\partial\mathbb D$, the fiber contains an
embedded copy of $\beta\mathbb N \setminus \mathbb N$, the remainder of the
Stone–Čech compactification of the discrete natural numbers. Thus it is not
metrizable and contains a nonseparable subset. Is the boundary fiber itself
separable, meaning that it has a countable subset dense in the fiber? The
suggested answer, stated below, is that no boundary fiber is separable.
-/

namespace OMA.S_mo_417952

noncomputable def HInfinity :
    Subalgebra ℂ (BoundedContinuousFunction Complex.UnitDisc ℂ) where
  carrier := {f | ∃ F : ℂ → ℂ,
    DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) ∧
      ∀ w : Complex.UnitDisc, F (w : ℂ) = f w}
  zero_mem' := ⟨fun _ => 0, differentiableOn_const (0 : ℂ), fun _ => rfl⟩
  one_mem' := ⟨fun _ => 1, differentiableOn_const (1 : ℂ), fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨F, hF, hFval⟩ ⟨G, hG, hGval⟩
    refine ⟨fun w => F w + G w, hF.add hG, ?_⟩
    intro w
    change F (w : ℂ) + G (w : ℂ) = f w + g w
    rw [hFval w, hGval w]
  mul_mem' := by
    rintro f g ⟨F, hF, hFval⟩ ⟨G, hG, hGval⟩
    refine ⟨fun w => F w * G w, hF.mul hG, ?_⟩
    intro w
    change F (w : ℂ) * G (w : ℂ) = f w * g w
    rw [hFval w, hGval w]
  algebraMap_mem' := by
    intro c
    refine ⟨fun _ => c, differentiableOn_const c, ?_⟩
    intro w
    have hc : algebraMap ℂ (BoundedContinuousFunction Complex.UnitDisc ℂ) c =
        c • (1 : BoundedContinuousFunction Complex.UnitDisc ℂ) := by
      rw [Algebra.smul_def, mul_one]
    rw [hc]
    change c = c • (1 : ℂ)
    simp [smul_eq_mul]

noncomputable def coordinate : ↥HInfinity := by
  let f : BoundedContinuousFunction Complex.UnitDisc ℂ :=
    { toFun := Complex.UnitDisc.coe
      continuous_toFun := Complex.UnitDisc.continuous_coe
      map_bounded' := by
        refine ⟨2, ?_⟩
        intro x y
        rw [dist_eq_norm]
        have hx := Complex.UnitDisc.norm_lt_one x
        have hy := Complex.UnitDisc.norm_lt_one y
        have hxy := norm_sub_le (x : ℂ) (y : ℂ)
        linarith }
  exact ⟨f, ⟨id, differentiable_id.differentiableOn, fun _ => rfl⟩⟩

abbrev fiber (z : ℂ) : Type :=
  {φ : ↥(WeakDual.characterSpace ℂ ↥HInfinity) // φ coordinate = z}

theorem main :
    ∀ z ∈ frontier (Metric.ball (0 : ℂ) 1),
      ¬ TopologicalSpace.SeparableSpace (fiber z) := by
  sorry

end OMA.S_mo_417952
