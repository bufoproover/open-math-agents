import OMAStatements.S_mo_263006

lemma oma263006_cos {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Module.Basis (Fin 8) ℝ V) (i j : Fin 8) (hij : i ≠ j) (t : ℝ)
    (h : e i = Real.cos t • e i + Real.sin t • e j) : Real.cos t = 1 := by
  have hh := congrArg (fun v => e.repr v i) h
  simpa [Finsupp.single_apply, Ne.symm hij] using hh.symm

lemma oma263006_angles (a b c : ℝ) (ha : Real.cos a = 1) (hb : Real.cos b = 1)
    (hc : Real.cos c = 1) (hs : a + b + c = Real.pi) : False := by
  have sin_zero (t : ℝ) (ht : Real.cos t = 1) : Real.sin t = 0 := by
    have h := Real.sin_sq_add_cos_sq t
    rw [ht] at h
    nlinarith
  have h : Real.cos (a + b + c) = 1 := by
    simp [Real.cos_add, Real.sin_add, ha, hb, hc, sin_zero a ha, sin_zero b hb, sin_zero c hc]
  rw [hs, Real.cos_pi] at h
  norm_num at h

open OMA.S_mo_263006 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263006.main) := by
  intro h
  obtain ⟨e, a, b, c, _, _, _, _, _, _, _, _, _, _, _, hs, _, h2, _, h4, _, h6, _⟩ :=
    h (LinearEquiv.refl ℝ Octonion) rfl (fun _ _ => rfl)
  exact oma263006_angles a b c
    (oma263006_cos e 2 3 (by decide) a h2)
    (oma263006_cos e 4 5 (by decide) b h4)
    (oma263006_cos e 6 7 (by decide) c h6) hs
