import OMAStatements.S_mo_44753

open OMA.S_mo_44753 Filter
open scoped Topology

lemma OMA.dualEval_sound_aux {e : Expr} {a b : ℂ} {used : Bool} (h : DualEval e a b used) :
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), e.DefinedAt z) ∧
    Tendsto e.eval (𝓝[≠] 0) (𝓝 a) ∧
    (used = false → e.eval 0 = a ∧ HasDerivAt e.eval b 0) := by
  induction h with
  | var =>
    exact ⟨Eventually.of_forall fun _ => trivial, tendsto_id.mono_left nhdsWithin_le_nhds,
      fun _ => ⟨rfl, hasDerivAt_id (0 : ℂ)⟩⟩
  | const c =>
    exact ⟨Eventually.of_forall fun _ => trivial, tendsto_const_nhds,
      fun _ => ⟨rfl, hasDerivAt_const (0 : ℂ) c⟩⟩
  | add hf hg ihf ihg =>
    obtain ⟨df, lf, jf⟩ := ihf
    obtain ⟨dg, lg, jg⟩ := ihg
    refine ⟨df.and dg, lf.add lg, ?_⟩
    intro hu
    obtain ⟨hu, hv⟩ := Bool.or_eq_false_iff.mp hu
    obtain ⟨vf, sf⟩ := jf hu
    obtain ⟨vg, sg⟩ := jg hv
    exact ⟨by simp [Expr.eval, vf, vg], sf.fun_add sg⟩
  | neg hf ihf =>
    obtain ⟨df, lf, jf⟩ := ihf
    refine ⟨df, lf.neg, ?_⟩
    intro hu
    obtain ⟨vf, sf⟩ := jf hu
    exact ⟨by simp [Expr.eval, vf], sf.fun_neg⟩
  | mul hf hg ihf ihg =>
    obtain ⟨df, lf, jf⟩ := ihf
    obtain ⟨dg, lg, jg⟩ := ihg
    refine ⟨df.and dg, lf.mul lg, ?_⟩
    intro hu
    obtain ⟨hu, hv⟩ := Bool.or_eq_false_iff.mp hu
    obtain ⟨vf, sf⟩ := jf hu
    obtain ⟨vg, sg⟩ := jg hv
    exact ⟨by simp [Expr.eval, vf, vg], by simpa [Expr.eval, vf, vg, add_comm] using sf.fun_mul sg⟩
  | @div f g af bf c d u v hf hg hc ihf ihg =>
    obtain ⟨df, lf, jf⟩ := ihf
    obtain ⟨dg, lg, jg⟩ := ihg
    have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g.eval z ≠ 0 := lg (isOpen_ne.mem_nhds hc)
    refine ⟨df.and (dg.and hn), lf.div lg hc, ?_⟩
    intro hu
    obtain ⟨hu, hv⟩ := Bool.or_eq_false_iff.mp hu
    obtain ⟨vf, sf⟩ := jf hu
    obtain ⟨vg, sg⟩ := jg hv
    have hg0 : g.eval 0 ≠ 0 := vg ▸ hc
    exact ⟨by simp [Expr.eval, vf, vg], by simpa [Expr.eval, vf, vg] using sf.fun_div sg hg0⟩
  | @cancel f g bf d hf hg hd ihf ihg =>
    obtain ⟨df, _, jf⟩ := ihf
    obtain ⟨dg, _, jg⟩ := ihg
    obtain ⟨vf, sf⟩ := jf rfl
    obtain ⟨vg, sg⟩ := jg rfl
    have lf : Tendsto (fun z => f.eval z / z) (𝓝[≠] (0 : ℂ)) (𝓝 bf) := by
      simpa [vf, smul_eq_mul, div_eq_mul_inv, mul_comm] using sf.tendsto_slope_zero
    have lg : Tendsto (fun z => g.eval z / z) (𝓝[≠] (0 : ℂ)) (𝓝 d) := by
      simpa [vg, smul_eq_mul, div_eq_mul_inv, mul_comm] using sg.tendsto_slope_zero
    have hn' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g.eval z / z ≠ 0 := lg (isOpen_ne.mem_nhds hd)
    have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g.eval z ≠ 0 :=
      hn'.mono fun z hz he => hz (by simp [he])
    have hz : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := eventually_nhdsWithin_of_forall (by simp)
    refine ⟨df.and (dg.and hn), ?_, by simp⟩
    apply (lf.div lg hd).congr'
    filter_upwards [hz, hn] with z hz hg
    change (f.eval z / z) / (g.eval z / z) = f.eval z / g.eval z
    field_simp
  | @exp f af bf u hf ihf =>
    obtain ⟨df, lf, jf⟩ := ihf
    refine ⟨df, (Complex.hasDerivAt_exp af).continuousAt.tendsto.comp lf, ?_⟩
    intro hu
    obtain ⟨vf, sf⟩ := jf hu
    exact ⟨by simp [Expr.eval, vf], by simpa [Expr.eval, vf, mul_comm] using sf.cexp⟩
  | @log f af bf u hf ha ihf =>
    obtain ⟨df, lf, jf⟩ := ihf
    have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f.eval z ∈ Complex.slitPlane :=
      lf (Complex.isOpen_slitPlane.mem_nhds ha)
    refine ⟨df.and hn, (Complex.hasDerivAt_log ha).continuousAt.tendsto.comp lf, ?_⟩
    intro hu
    obtain ⟨vf, sf⟩ := jf hu
    have ha0 : f.eval 0 ∈ Complex.slitPlane := vf ▸ ha
    exact ⟨by simp [Expr.eval, vf], by simpa [Expr.eval, vf, div_eq_mul_inv, mul_comm] using sf.clog ha0⟩

theorem OMA.solution : type_of% @OMA.S_mo_44753.main := by
  intro e a b used h
  obtain ⟨hdom, hlim, _⟩ := OMA.dualEval_sound_aux h
  exact ⟨hdom, hlim⟩
