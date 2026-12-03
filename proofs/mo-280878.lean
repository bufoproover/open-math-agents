import OMAStatements.S_mo_280878

namespace OMA.S_mo_280878

open scoped Pointwise

lemma gen_cases (s : C₂) : s = 1 ∨ s = generator := by
  have h (z : Fin 2) : z = 0 ∨ z = 1 := by fin_cases z <;> decide
  exact h s

lemma gen_sq : generator * generator = 1 := by decide

lemma gen_ne : generator ≠ 1 := by decide

lemma eval_bijective (A : Type*) [Group A] :
    Function.Bijective (fun f : C₂ →* A => (⟨f generator, by
      rw [pow_two, ← map_mul, gen_sq, map_one]⟩ : Involutions A)) := by
  classical
  constructor
  · intro f g h
    have hh : f generator = g generator := congrArg Subtype.val h
    apply MonoidHom.ext
    intro s
    rcases gen_cases s with rfl | rfl
    · simp
    · exact hh
  · intro a
    have ha : a.val * a.val = 1 := by simpa only [pow_two] using a.property
    let f : C₂ →* A :=
      { toFun := fun s => if s = 1 then 1 else a.val
        map_one' := if_pos rfl
        map_mul' := by
          intro x y
          rcases gen_cases x with rfl | rfl <;> rcases gen_cases y with rfl | rfl <;>
            simp [gen_sq, gen_ne, ha] }
    refine ⟨f, Subtype.ext ?_⟩
    change (if generator = 1 then 1 else a.val) = a.val
    exact if_neg gen_ne

lemma class_iff {A : Type*} [Group A] (f g : C₂ →* A) :
    cohomologyClass f = cohomologyClass g ↔ IsConj (f generator) (g generator) := by
  constructor
  · let q : TrivialHOne A → ConjClasses A := Quot.lift
      (fun h : C₂ →* A => ConjClasses.mk (h generator)) (by
        intro h k hk
        obtain ⟨a, ha⟩ := hk
        apply ConjClasses.mk_eq_mk_iff_isConj.mpr
        exact isConj_iff.mpr ⟨a⁻¹, by simpa using (ha generator).symm⟩)
    intro h
    exact ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg q h)
  · intro h
    obtain ⟨a, ha⟩ := isConj_iff.mp h
    apply Quot.sound
    refine ⟨a⁻¹, fun s => ?_⟩
    rcases gen_cases s with rfl | rfl
    · simp
    · simpa using ha.symm

universe u

lemma finite_torsor (P : Type u) [Finite P] [Nonempty P] :
    ∃ (T : Type u) (groupT : Group T),
      letI : Group T := groupT
      Nonempty (Torsor T P) := by
  classical
  let : Fintype P := Fintype.ofFinite P
  let : NeZero (Fintype.card P) := ⟨Fintype.card_ne_zero⟩
  let T := ULift.{u} (Multiplicative (ZMod (Fintype.card P)))
  let e₀ : ZMod (Fintype.card P) ≃ P := Fintype.equivOfCardEq (ZMod.card _)
  let e : T ≃ P := Equiv.ulift.trans e₀
  refine ⟨T, inferInstance, ⟨?_⟩⟩
  exact {
    smul := fun t p => e (t * e.symm p)
    one_smul := fun p => by
      change e (1 * e.symm p) = p
      simp
    mul_smul := fun t s p => by
      change e (t * s * e.symm p) = e (t * e.symm (e (s * e.symm p)))
      simp [mul_assoc]
    sdiv := fun p q => e.symm p / e.symm q
    nonempty := inferInstance
    sdiv_smul' := fun p q => by
      change e ((e.symm p / e.symm q) * e.symm q) = p
      simp
    smul_sdiv' := fun t p => by
      change e.symm (e (t * e.symm p)) / e.symm p = t
      simp }

lemma finite_classification (A : Type*) [Group A] [Finite A] : HasClassification A := by
  classical
  refine ⟨⟨Equiv.ofBijective _ (eval_bijective A), fun f => rfl, ?_⟩, ?_⟩
  · exact class_iff
  · let : Nonempty (Involutions A) := ⟨⟨1, one_pow 2⟩⟩
    exact finite_torsor _

lemma basis_aut_finite {R : Type*} [Ring R] {n : ℕ} (b : Module.Basis (Fin n) ℤ R) :
    Finite ↥(basisAut b) := by
  let S := Set.range b
  have : Finite S := (Set.finite_range b).to_subtype
  have mem (f : basisAut b) (i : Fin n) : f.val (b i) ∈ S := by
    have hf : RingAut.toPerm R f.val • S = S := f.property
    rw [← hf]
    exact Set.smul_mem_smul_set (a := RingAut.toPerm R f.val) (Set.mem_range_self i)
  refine Finite.of_injective (fun f : basisAut b => fun i : Fin n => (⟨f.val (b i), mem f i⟩ : S)) ?_
  intro f g h
  have hlin : f.val.toAddEquiv.toAddMonoidHom.toIntLinearMap =
      g.val.toAddEquiv.toAddMonoidHom.toIntLinearMap := b.ext (fun i =>
    congrArg Subtype.val (congrFun h i))
  apply Subtype.ext
  ext x
  exact LinearMap.congr_fun hlin x

end OMA.S_mo_280878

open OMA.S_mo_280878

theorem OMA.solution : type_of% @OMA.S_mo_280878.main := by
  constructor
  · intro G _ _ _
    have : Finite (MulAut G) := Finite.of_injective (fun f : MulAut G => (f : G → G))
      (fun f g h => DFunLike.ext f g (congrFun h))
    exact finite_classification _
  · intro R _ n b u d _ _ _ _
    have := basis_aut_finite b
    exact finite_classification _
