import OMAStatements.S_mo_298478

open Set

lemma OMA.mo298478_sup_cont {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {q : X → Y → ℝ} (hq : Continuous (Function.uncurry q)) :
    Continuous (fun x => sSup (Set.range (q x))) := by
  simpa only [Set.image_univ] using (isCompact_univ (X := Y)).continuous_sSup hq

theorem OMA.solution : type_of% @OMA.S_mo_298478.main := by
  intro K _ _ _ A hA f L hf
  classical
  by_cases hne : A.Nonempty
  · let : CompactSpace A := isCompact_iff_compactSpace.mp hA
    let : Nonempty A := hne.to_subtype
    let Q (x : ContinuousMap K ℝ) (t : K) (a : A) : ℝ :=
      (f a).val t - (L : ℝ) * dist x a.val
    have hQ (x : ContinuousMap K ℝ) : Continuous (Function.uncurry (Q x)) := by
      exact ((continuous_subtype_val.comp (hf.continuous.comp continuous_snd)).eval
        continuous_fst).sub (continuous_const.mul
          (continuous_const.dist (continuous_subtype_val.comp continuous_snd)))
    let F (x : ContinuousMap K ℝ) : ContinuousMap K ℝ :=
      ⟨fun t => sSup (Set.range (Q x t)), OMA.mo298478_sup_cont (hQ x)⟩
    have hterm (x : ContinuousMap K ℝ) (t : K) (a : A) : Q x t a ≤ F x t := by
      have hc : Continuous (Q x t) := (hQ x).comp (continuous_const.prodMk continuous_id)
      exact le_csSup (isCompact_range hc).bddAbove (Set.mem_range_self a)
    have hbound (x : ContinuousMap K ℝ) (t : K) (r : ℝ)
        (hr : ∀ a, Q x t a ≤ r) : F x t ≤ r := by
      apply csSup_le (Set.range_nonempty (Q x t))
      rintro _ ⟨a, rfl⟩
      exact hr a
    have hL : (0 : ℝ) ≤ L := L.property
    refine ⟨F, LipschitzWith.of_dist_le_mul ?_, ?_⟩
    · intro x y
      apply (ContinuousMap.dist_le (mul_nonneg hL (dist_nonneg (x := x) (y := y)))).2
      intro t
      apply (LipschitzWith.of_le_add_mul (f := fun z => F z t) L ?_).dist_le_mul x y
      intro u v
      apply hbound u t
      intro a
      have ht := mul_le_mul_of_nonneg_left (dist_triangle v u a.val) hL
      rw [dist_comm v u, mul_add] at ht
      dsimp only [Q] at *
      linarith only [ht, hterm v t a]
    · intro a
      ext t
      apply le_antisymm
      · apply hbound a.val t
        intro b
        have hd := (ContinuousMap.dist_apply_le_dist (f := (f b).val)
          (g := (f a).val) t).trans (hf.dist_le_mul b a)
        change dist ((f b).val t) ((f a).val t) ≤ (L : ℝ) * dist b.val a.val at hd
        rw [Real.dist_eq, dist_comm b.val a.val] at hd
        exact sub_le_comm.mp ((le_abs_self _).trans hd)
      · have ht := hterm a.val t a
        simpa only [Q, dist_self, mul_zero, sub_zero] using ht
  · refine ⟨fun _ => 0, LipschitzWith.const' _, ?_⟩
    intro a
    exact (hne ⟨a.val, a.property⟩).elim
