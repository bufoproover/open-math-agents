import OMAStatements.S_mo_235577

namespace OMA.S_mo_235577

open CategoryTheory TrivSqZeroExt IsLocalRing

universe u v

abbrev K := ZMod 2
abbrev V := ℕ → K
abbrev B := TrivSqZeroExt K V
abbrev R := ULift.{u} B
abbrev D := ULift.{v} (B →ₗ[K] K)
abbrev N := ULift.{v} (V →ₗ[K] K)

abbrev proj : R.{u} →+* K := (TrivSqZeroExt.fstHom K K V).toRingHom.comp ULift.ringEquiv.toRingHom

lemma unit_iff (r : R.{u}) : IsUnit r ↔ r.down.fst ≠ 0 := by
  have h : IsUnit r ↔ IsUnit r.down := by
    constructor
    · intro hr
      exact hr.map (ULift.ringEquiv.toRingHom : R.{u} →+* B)
    · intro hr
      exact hr.map (ULift.ringEquiv.symm.toRingHom : B →+* R.{u})
  rw [h, TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]

instance : IsLocalRing R.{u} where
  isUnit_or_isUnit_of_add_one {a b} h := by
    have hh : a.down.fst + b.down.fst = 1 := congrArg (fun r : R.{u} => r.down.fst) h
    by_cases ha : a.down.fst = 0
    · right
      apply (unit_iff b).mpr
      rw [ha, zero_add] at hh
      rw [hh]
      exact one_ne_zero
    · exact Or.inl ((unit_iff a).mpr ha)

lemma fst_zero_iff (r : R.{u}) : r.down.fst = 0 ↔ r ∈ maximalIdeal R.{u} := by
  rw [mem_maximalIdeal]
  change _ ↔ ¬ IsUnit r
  rw [unit_iff, not_not]

lemma m_sq : maximalIdeal R.{u} ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  apply Ideal.mem_bot.mpr
  apply ULift.ext
  change x.down * y.down = 0
  ext <;> simp [(fst_zero_iff x).mpr hx, (fst_zero_iff y).mpr hy]

instance : Module R.{u} D.{v} where
  smul r f := ⟨f.down.comp (Algebra.lmul K B r.down)⟩
  one_smul f := by ext x; change f.down (1 * x) = f.down x; rw [one_mul]
  mul_smul r s f := by ext x; change f.down ((r.down * s.down) * x) = f.down (s.down * (r.down * x)); rw [mul_comm r.down s.down, mul_assoc]
  smul_zero r := by ext x; rfl
  smul_add r f g := by ext x; rfl
  add_smul r s f := by ext x; change f.down ((r.down+s.down)*x) = f.down (r.down*x) + f.down (s.down*x); rw [add_mul, map_add]
  zero_smul f := by ext x; change f.down (0*x) = 0; rw [zero_mul, map_zero]

lemma d_smul (r : R.{u}) (f : D.{v}) (x : B) : (r • f).down x = f.down (r.down * x) := rfl

instance : Module R.{u} N.{v} := Module.compHom N.{v} proj.{u}

lemma weak_of_finite_hom (M : ModuleCat.{v} R.{u})
    (h : Finite (ResidueField R.{u} →ₗ[R.{u}] M)) : WeaklyFinite R.{u} M := by
  refine ⟨fun A => Finite (ResidueField R.{u} →ₗ[R.{u}] A), ?_, h⟩
  intro A hA
  change Finite (ResidueField R.{u} →ₗ[R.{u}] A) at hA
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact @Module.Finite.of_finite _ _ _ _ _ hA
  · intro hn r hr hreg
    have hz : r ^ 2 = 0 := Ideal.mem_bot.mp (m_sq ▸ Ideal.pow_mem_pow hr 2)
    have hall (a : A) : a = 0 := by
      apply hreg
      apply hreg
      change r • (r • a) = r • (r • (0 : A))
      rw [← mul_smul, ← pow_two, hz, zero_smul, smul_zero, smul_zero]
    obtain ⟨a, b, hab⟩ := hn.exists_pair_ne
    exact (hab ((hall a).trans (hall b).symm)).elim
  · apply (Set.finite_singleton (maximalIdeal R.{u})).subset
    intro p hp
    apply Set.mem_singleton_iff.mpr
    have hprime : p.IsPrime := hp.1
    apply le_antisymm (le_maximalIdeal hprime.ne_top)
    apply hprime.le_of_pow_le (n := 2)
    rw [m_sq]
    exact bot_le
  · have ht : Ideal.primaryComponent A (maximalIdeal R.{u}) = ⊤ := by
      apply eq_top_iff.mpr
      intro x _
      apply (Ideal.primaryComponent_mem A _ x).mpr
      refine ⟨2, (Submodule.mem_torsionBySet_iff _ _).mpr ?_⟩
      rintro ⟨r, hr⟩
      change r ∈ maximalIdeal R.{u} ^ 2 at hr
      rw [m_sq] at hr
      change r • x = 0
      rw [Ideal.mem_bot.mp hr, zero_smul]
    have : Subsingleton (A ⧸ Ideal.primaryComponent A (maximalIdeal R.{u})) := by
      rw [ht]
      infer_instance
    change Finite (ResidueField R.{u} →ₗ[R.{u}] (A ⧸ Ideal.primaryComponent A (maximalIdeal R.{u})))
    infer_instance

lemma finite_good : Finite (ResidueField R.{u} →ₗ[R.{u}] D.{v}) := by
  refine Finite.of_injective (fun f : ResidueField R.{u} →ₗ[R.{u}] D.{v} => (f 1).down 1) ?_
  intro f g he
  change (f 1).down 1 = (g 1).down 1 at he
  have annih (h : ResidueField R.{u} →ₗ[R.{u}] D.{v}) (w : V) : (h 1).down (inr w) = 0 := by
    let r : R.{u} := ⟨inr w⟩
    have hr : residue R.{u} r = 0 := (residue_eq_zero_iff r).mpr ((fst_zero_iff r).mp rfl)
    have hm : r • h 1 = 0 := by
      rw [← map_smul]
      have hs : r • (1 : ResidueField R.{u}) = 0 := by change residue R.{u} r * 1 = 0; simp [hr]
      rw [hs, map_zero]
    have hh := congrArg (fun l : D.{v} => l.down 1) hm
    change (r • h 1).down 1 = (0 : B →ₗ[K] K) 1 at hh
    simpa only [d_smul, mul_one, LinearMap.zero_apply] using hh
  have hfg : f 1 = g 1 := by
    apply ULift.ext
    apply LinearMap.ext
    intro x
    rw [← inl_fst_add_inr_snd_eq x, map_add, map_add, annih f, annih g, add_zero, add_zero]
    have hs (k : K) : (inl k : B) = k • (1 : B) := by rw [← inl_mul_eq_smul, mul_one]
    rw [hs, map_smul, map_smul, he]
  apply LinearMap.ext
  intro x
  obtain ⟨r, rfl⟩ := residue_surjective (R := R.{u}) x
  have hr : residue R.{u} r = r • (1 : ResidueField R.{u}) := by change _ = residue R.{u} r * 1; simp
  rw [hr, map_smul, map_smul, hfg]

abbrev toN : D.{v} →ₗ[R.{u}] N.{v} where
  toFun f := ⟨f.down.comp (TrivSqZeroExt.inrHom K V)⟩
  map_add' f g := rfl
  map_smul' r f := by
    apply ULift.ext
    apply LinearMap.ext
    intro w
    change (r • f).down (inr w) = r.down.fst • f.down (inr w)
    rw [d_smul]
    have hm : r.down * inr w = r.down.fst • (inr w : B) := by ext <;> simp
    rw [hm, map_smul]

lemma surj_toN : Function.Surjective (toN.{u,v} : D.{v} →ₗ[R.{u}] N.{v}) := by
  intro n
  refine ⟨⟨n.down.comp (TrivSqZeroExt.sndHom K V)⟩, ?_⟩
  apply ULift.ext
  apply LinearMap.ext
  intro w
  rfl

lemma bad : ¬ WeaklyFinite R.{u} (ModuleCat.of R.{u} N.{v}) := by
  rintro ⟨S, hS, hN⟩
  have : Module.Finite R.{u} (ResidueField R.{u} →ₗ[R.{u}] N.{v}) := (hS _ hN).1
  let E : (ResidueField R.{u} →ₗ[R.{u}] N.{v}) →ₗ[R.{u}] N.{v} := LinearMap.applyₗ 1
  have hE : Function.Surjective E := by
    intro n
    let f : R.{u} →ₗ[R.{u}] N.{v} := LinearMap.toSpanSingleton R.{u} N.{v} n
    have hf : maximalIdeal R.{u} ≤ f.ker := by
      intro r hr
      change r.down.fst • n = 0
      rw [(fst_zero_iff r).mpr hr, zero_smul]
    refine ⟨(maximalIdeal R.{u}).liftQ f hf, ?_⟩
    change (maximalIdeal R.{u}).liftQ f hf (Submodule.Quotient.mk (1 : R.{u})) = n
    rw [Submodule.liftQ_apply]
    exact one_smul _ _
  have : Module.Finite R.{u} N.{v} := Module.Finite.of_surjective E hE
  let I : N.{v} →ₛₗ[proj.{u}] N.{v} := ⟨⟨id, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have : Module.Finite K N.{v} := Module.Finite.of_surjective I Function.surjective_id
  have : Finite N.{v} := Module.finite_of_finite K
  have : Finite ℕ := Finite.of_injective (fun i : ℕ => (⟨LinearMap.proj i⟩ : N.{v})) (by
    intro i j h
    by_contra hne
    have hji : j ≠ i := fun e => hne e.symm
    let w : V := Pi.single i 1
    have hh := congrArg (fun l : N.{v} => l.down w) h
    change w i = w j at hh
    simpa [w, Pi.single_eq_of_ne hji] using hh)
  exact not_finite ℕ

lemma counterexample : ¬ (∀ (A : Type u) [CommRing A] [IsLocalRing A],
    (WeaklyFinite.{u,v} A).IsSerreClass) := by
  intro h
  have : (WeaklyFinite.{u,v} R.{u}).IsSerreClass := h R.{u}
  let f : ModuleCat.of R.{u} D.{v} ⟶ ModuleCat.of R.{u} N.{v} := ModuleCat.ofHom toN
  have : Epi f := (ModuleCat.epi_iff_surjective f).mpr surj_toN.{u,v}
  exact bad ((WeaklyFinite R.{u}).prop_of_epi f (weak_of_finite_hom _ finite_good))

end OMA.S_mo_235577

theorem OMA.solution : type_of% @OMA.S_mo_235577.main := by
  exact OMA.S_mo_235577.counterexample
