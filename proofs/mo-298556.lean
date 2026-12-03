import OMAStatements.S_mo_298556

open MeasureTheory Filter

lemma OMA.martingale_sum_mo298556 {Ω ι κ : Type*} [mΩ : MeasurableSpace Ω]
    [Preorder ι] (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ι mΩ)
    (G : κ → ι → Ω → ℝ) (hG : ∀ k, Martingale (G k) F μ) (s : Finset κ) :
    Martingale (∑ k ∈ s, G k) F μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using martingale_zero ℝ F μ
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (hG k).add ih

theorem OMA.solution : type_of% @OMA.S_mo_298556.main := by
  classical
  intro Ω mΩ μ hμ m R X hX hR F _
  have hI (n : Fin (m + 1)) : Integrable (X n) μ :=
    (integrable_const R).mono' (hX n).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hR n)
  have had : StronglyAdapted F X := Filtration.stronglyAdapted_natural hX
  have hbase : Martingale (fun _ => X 0) F μ := by
    have hm (n : Fin (m + 1)) : StronglyMeasurable[F n] (X 0) :=
      (had 0).mono (F.mono (Fin.zero_le n))
    exact ⟨hm, fun n _ _ => (condExp_of_stronglyMeasurable (F.le n) (hm n) (hI 0)).eventuallyEq⟩
  let D (i : Fin m) : Ω → ℝ := X i.succ - μ[X i.succ | F i.castSucc]
  let G (i : Fin m) (n : Fin (m + 1)) : Ω → ℝ := if i.succ ≤ n then D i else 0
  have hDmeas (i : Fin m) (n : Fin (m + 1)) (hin : i.succ ≤ n) :
      StronglyMeasurable[F n] (D i) := by
    have hprev : i.castSucc ≤ n := by
      change i.val ≤ n.val
      change i.val + 1 ≤ n.val at hin
      omega
    exact ((had i.succ).mono (F.mono hin)).sub
      (stronglyMeasurable_condExp.mono (F.mono hprev))
  have hG (i : Fin m) : Martingale (G i) F μ := by
    constructor
    · intro n
      change StronglyMeasurable[F n] (if i.succ ≤ n then D i else 0)
      by_cases h : i.succ ≤ n
      · rw [if_pos h]
        exact hDmeas i n h
      · rw [if_neg h]
        exact stronglyMeasurable_const (b := (0 : ℝ))
    · intro n k hnk
      change μ[(if i.succ ≤ k then D i else 0) | F n] =ᵐ[μ] (if i.succ ≤ n then D i else 0)
      by_cases hn : i.succ ≤ n
      · rw [if_pos hn, if_pos (hn.trans hnk)]
        exact (condExp_of_stronglyMeasurable (F.le n) (hDmeas i n hn)
          ((hI i.succ).sub integrable_condExp)).eventuallyEq
      · rw [if_neg hn]
        by_cases hk : i.succ ≤ k
        · rw [if_pos hk]
          have hprev : n ≤ i.castSucc := by
            change n.val ≤ i.val
            change ¬ (i.val + 1 ≤ n.val) at hn
            omega
          have ht : μ[μ[X i.succ | F i.castSucc] | F n] =ᵐ[μ] μ[X i.succ | F n] :=
            condExp_condExp_of_le (F.mono hprev) (F.le _)
          refine (condExp_sub (hI i.succ) integrable_condExp (F n)).trans ?_
          filter_upwards [ht] with ω hω
          simp [hω]
        · rw [if_neg hk, condExp_zero]
  have hmart := hbase.add (OMA.martingale_sum_mo298556 μ F G hG Finset.univ)
  convert hmart using 1
  funext n ω
  simp only [Pi.add_apply, Finset.sum_apply, G, D, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> rfl
