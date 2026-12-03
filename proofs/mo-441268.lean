import OMAStatements.S_mo_441268

open OMA.S_mo_441268

universe u

lemma oma_derivation_zero {K : Type u} [Field K] (D : Derivation ℤ K K)
    (h : FullyConcrete D) (a : K) : D a = 0 := by
  classical
  obtain ⟨π, comp, hc, _, hcomp, hadd, hmul, _⟩ := h
  let C := ↥(constantSubfield D)
  have total (b : K) (x : C) : (π b x).Dom := by
    by_contra hn
    have hall (c : K) : Agrees (π c) (PFun.comp (π b) (π (x : K))) := by
      intro t y z _ hz
      rw [hc x] at hz
      change z ∈ (Part.some (x : ↥(constantSubfield D))).bind
        (fun v : ↥(constantSubfield D) => π b v) at hz
      rw [Part.bind_some] at hz
      exact (hn (Part.dom_iff_mem.mpr ⟨z, hz⟩)).elim
    exact zero_ne_one (((hcomp b x 0).mp (hall 0)).trans ((hcomp b x 1).mp (hall 1)).symm)
  let ev (b : K) : C := (π b 0).get (total b 0)
  have hev (b : K) : ev b ∈ π b 0 := Part.get_mem _
  have hec (c : C) : ev (c : K) = c := by
    have hm := hev (c : K)
    rw [hc c] at hm
    exact Part.mem_some_iff.mp hm
  have hop (opK : K → K → K) (opC : C → C → C)
      (hh : ∀ b c : K, Agrees (π (opK b c)) (pointwise₂ opC (π b) (π c)))
      (b c : K) : ev (opK b c) = opC (ev b) (ev c) := by
    apply hh b c 0 _ _ (hev _)
    exact Part.mem_bind (hev b) (Part.mem_bind (hev c) (Part.mem_some _))
  let f : K →+* C :=
    { toFun := ev
      map_zero' := hec 0
      map_one' := hec 1
      map_add' := hop _ _ hadd
      map_mul' := hop _ _ hmul }
  have ha : a = (ev a : K) := f.injective (hec (ev a)).symm
  exact ha ▸ (ev a).property

lemma oma_ratfunc_derivation (k : Type u) [Field k] :
    letI : Algebra ℤ (RatFunc k) := Ring.toIntAlgebra _
    ∃ D : Derivation ℤ (RatFunc k) (RatFunc k), D RatFunc.X = 1 := by
  let F := RatFunc k
  letI : Algebra ℤ F := Ring.toIntAlgebra _
  let v : DualNumber F := TrivSqZeroExt.inl RatFunc.X + DualNumber.eps
  let p : Polynomial k →+* DualNumber F := (Polynomial.aeval v).toRingHom
  let f : DualNumber F →+* F := (TrivSqZeroExt.fstHom k F F).toRingHom
  have hf : f.comp p = algebraMap (Polynomial k) F := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [p, f, IsScalarTower.algebraMap_apply k (Polynomial k) F]
    · simp [p, f, v]
      exact (RatFunc.algebraMap_X (K := k)).symm
  have hu (q : ↥(nonZeroDivisors (Polynomial k))) : IsUnit (p q) := by
    have hq : (p q).fst ≠ 0 := by
      change (f.comp p) q ≠ 0
      rw [hf]
      exact IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors F
        (M := nonZeroDivisors (Polynomial k)) le_rfl q.property
    exact ⟨⟨p q, (p q)⁻¹, TrivSqZeroExt.mul_inv_cancel hq,
      TrivSqZeroExt.inv_mul_cancel hq⟩, rfl⟩
  let g : F →+* DualNumber F := IsLocalization.lift hu
  have hg (q : Polynomial k) : g (algebraMap (Polynomial k) F q) = p q :=
    IsLocalization.lift_eq hu q
  have hgf : f.comp g = RingHom.id F := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k))
    apply RingHom.ext
    intro q
    change f (g (algebraMap (Polynomial k) F q)) = algebraMap (Polynomial k) F q
    rw [hg]
    exact DFunLike.congr_fun hf q
  have hfst (x : F) : (g x).fst = x := DFunLike.congr_fun hgf x
  let d : F →+ F := (TrivSqZeroExt.sndHom F F).toAddMonoidHom.comp g.toAddMonoidHom
  let D : Derivation ℤ F F :=
    { toLinearMap := d.toIntLinearMap
      map_one_eq_zero' := by change (g 1).snd = 0; rw [map_one]; rfl
      leibniz' := fun a b => by
        change (g (a * b)).snd = a * (g b).snd + b * (g a).snd
        rw [map_mul, DualNumber.snd_mul, hfst, hfst, mul_comm (g a).snd b] }
  refine ⟨D, ?_⟩
  change (g RatFunc.X).snd = 1
  rw [← RatFunc.algebraMap_X, hg]
  simp [p, v]

lemma oma_card {K : Type u} [Field K] [CharZero K] [Countable K]
    (D : Derivation ℤ K K) : Cardinal.mk K = Cardinal.mk (↥(constantSubfield D)) := by
  have : Infinite (↥(constantSubfield D)) := by
    let f (n : ℕ) : ↥(constantSubfield D) := ⟨n, D.map_natCast n⟩
    exact Infinite.of_injective f (fun a b h => Nat.cast_injective (congrArg Subtype.val h))
  exact le_antisymm (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk _))
    (Cardinal.mk_le_of_injective Subtype.val_injective)

lemma oma_counterexample : ∃ (K : Type u) (inst : Field K),
    letI : Field K := inst
    ∃ (D : Derivation ℤ K K) (x : K), D x = 1 ∧
      Cardinal.mk K = Cardinal.mk (↥(constantSubfield D)) := by
  let k := ULift.{u} ℚ
  have : Countable k := inferInstanceAs (Countable (ULift.{u} ℚ))
  have : CharZero k := by
    constructor
    intro a b h
    exact Nat.cast_injective (congrArg ULift.down h)
  have : Countable (Polynomial k) :=
    (AddMonoidAlgebra.coeff_injective.comp Polynomial.toFinsupp_injective).countable
  have : Countable (RatFunc k) := by
    refine Function.Injective.countable (f := fun x : RatFunc k => (x.num, x.denom)) ?_
    intro x y h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change x.num = y.num at h1
    change x.denom = y.denom at h2
    rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y, h1, h2]
  have : CharZero (RatFunc k) := charZero_of_injective_ringHom (algebraMap k (RatFunc k)).injective
  obtain ⟨D, hD⟩ := oma_ratfunc_derivation k
  exact ⟨RatFunc k, inferInstance, D, RatFunc.X, hD, oma_card D⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441268.main) := by
  intro h
  obtain ⟨K, hK, D, x, hD, hcard⟩ := oma_counterexample
  obtain ⟨L, hL, E, i, hi, _, hf⟩ := h K D hcard
  have he := oma_derivation_zero E hf (i x)
  rw [hi, hD, map_one] at he
  exact one_ne_zero he
