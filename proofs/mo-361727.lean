import OMAStatements.S_mo_361727

namespace OMA.S_mo_361727

open scoped Pointwise

lemma extendAny {G Ω : Type*} [Group G] {P : Subgroup G}
    (ρ : P →* Equiv.Perm Ω) : HasEquivariantExtension ρ := by
  classical
  refine ⟨fun g => if h : g ∈ P then ρ ⟨g, h⟩ else 1, ?_, ?_⟩
  · intro a
    simp only [dif_pos a.property]
  · intro a g
    by_cases hg : g ∈ P
    · have ht := P.mul_mem (P.mul_mem a.property hg) (P.inv_mem a.property)
      simp only [dif_pos ht, dif_pos hg]
      change ρ (a * (⟨g, hg⟩ : P) * a⁻¹) = _
      simp only [map_mul, map_inv]
    · have ht : (a : G) * g * (a : G)⁻¹ ∉ P := by
        intro h
        have hh := P.mul_mem (P.mul_mem (P.inv_mem a.property) h) a.property
        apply hg
        convert hh using 1
        group
      simp [dif_neg ht, dif_neg hg]

lemma rangeMatch {ι A B : Type*} (f : ι → A) (g : ι → B)
    (h : ∀ i j, f i = f j ↔ g i = g j) :
    ∃ e : Set.range f ≃ Set.range g, ∀ i, (e ⟨f i, ⟨i, rfl⟩⟩).val = g i := by
  classical
  let F : Set.range f → Set.range g := fun a =>
    ⟨g (Classical.choose a.property), ⟨_, rfl⟩⟩
  have hF (i : ι) : F ⟨f i, ⟨i, rfl⟩⟩ = ⟨g i, ⟨i, rfl⟩⟩ := by
    apply Subtype.ext
    exact (h _ i).mp (Classical.choose_spec (show f i ∈ Set.range f from ⟨i, rfl⟩))
  have hbij : Function.Bijective F := by
    constructor
    · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hh
      rw [hF, hF] at hh
      exact Subtype.ext ((h i j).mpr (congrArg Subtype.val hh))
    · rintro ⟨_, i, rfl⟩
      exact ⟨⟨f i, ⟨i, rfl⟩⟩, hF i⟩
  exact ⟨Equiv.ofBijective F hbij, fun i => congrArg Subtype.val (hF i)⟩

lemma orbitTest {A V : Type*} [Group A] [MulAction A V] (v w : V) :
    MulAction.orbit A w = MulAction.orbit A v ↔ ∃ a : A, a • v = w := by
  constructor
  · intro h
    have hw : w ∈ MulAction.orbit A w := ⟨1, one_smul A w⟩
    rw [h] at hw
    exact hw
  · rintro ⟨a, rfl⟩
    ext z
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b * a, mul_smul b a v⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b * a⁻¹, by simp only [mul_smul, inv_smul_smul]⟩

lemma adjointTest {G : Type*} [Group G] (P : Subgroup G) (v w : G) :
    adjointOrbit P w = adjointOrbit P v ↔ ∃ a ∈ P, a * v * a⁻¹ = w := by
  rw [orbitTest]
  constructor
  · rintro ⟨⟨_, a, ha, rfl⟩, hh⟩
    exact ⟨a, ha, hh⟩
  · rintro ⟨a, ha, hh⟩
    exact ⟨⟨ConjAct.toConjAct a, a, ha, rfl⟩, hh⟩

lemma cosetTest {G : Type*} [Group G] (P C : Subgroup G) (g h : G) :
    DoubleCoset.doubleCoset h (P : Set G) (C : Set G) =
      DoubleCoset.doubleCoset g (P : Set G) (C : Set G) ↔
        ∃ a ∈ P, ∃ c ∈ C, h = a * g * c := by
  constructor
  · intro he
    apply DoubleCoset.mem_doubleCoset.mp
    rw [← he]
    exact DoubleCoset.mem_doubleCoset_self P C h
  · intro he
    exact DoubleCoset.doubleCoset_eq_of_mem (DoubleCoset.mem_doubleCoset.mpr he)

lemma conjugateTest {G : Type*} [Group G] (P : Subgroup G) (x g h : G) :
    (∃ a ∈ P, a * (g * x * g⁻¹) * a⁻¹ = h * x * h⁻¹) ↔
      ∃ a ∈ P, ∃ c ∈ Subgroup.centralizer ({x} : Set G), h = a * g * c := by
  constructor
  · rintro ⟨a, ha, hh⟩
    let u := a * g
    have hu : u * x * u⁻¹ = h * x * h⁻¹ := by
      calc
        u * x * u⁻¹ = a * (g * x * g⁻¹) * a⁻¹ := by dsimp [u]; group
        _ = _ := hh
    refine ⟨a, ha, u⁻¹ * h, Subgroup.mem_centralizer_singleton_iff.mpr ?_, ?_⟩
    · calc
        (u⁻¹ * h) * x = u⁻¹ * (h * x * h⁻¹) * h := by group
        _ = u⁻¹ * (u * x * u⁻¹) * h := by rw [hu]
        _ = x * (u⁻¹ * h) := by group
    · change h = u * (u⁻¹ * h)
      group
  · rintro ⟨a, ha, c, hc, rfl⟩
    have hx : c * x = x * c := Subgroup.mem_centralizer_singleton_iff.mp hc
    refine ⟨a, ha, ?_⟩
    calc
      a * (g * x * g⁻¹) * a⁻¹ = (a * g) * (x * c * c⁻¹) * (a * g)⁻¹ := by group
      _ = (a * g) * (c * x * c⁻¹) * (a * g)⁻¹ := by rw [hx]
      _ = _ := by group

lemma allCosets {G : Type*} [Group G] (P : Subgroup G) : OrbitsByDoubleCosets P := by
  intro x
  dsimp only
  apply rangeMatch
  intro h g
  rw [cosetTest, adjointTest, conjugateTest]

lemma stabilizerTest {G V : Type*} [Group G] [MulAction G V]
    (C : Subgroup G) (W : V) (g h : G) :
    MulAction.orbit (↥C) (h⁻¹ • W) = MulAction.orbit (↥C) (g⁻¹ • W) ↔
      ∃ a ∈ MulAction.stabilizer G W, ∃ c ∈ C, h = a * g * c := by
  rw [orbitTest]
  constructor
  · rintro ⟨c, hc⟩
    change (c : G) • (g⁻¹ • W) = h⁻¹ • W at hc
    refine ⟨h * (c : G) * g⁻¹, ?_, (c : G)⁻¹, C.inv_mem c.property, by group⟩
    change (h * (c : G) * g⁻¹) • W = W
    rw [mul_smul, mul_smul, ← mul_smul h, mul_smul, hc, smul_inv_smul]
  · rintro ⟨a, ha, c, hc, rfl⟩
    refine ⟨⟨c⁻¹, C.inv_mem hc⟩, ?_⟩
    change c⁻¹ • (g⁻¹ • W) = (a * g * c)⁻¹ • W
    change a • W = W at ha
    have hinv : a⁻¹ • W = W := by rw [← ha, inv_smul_smul, ha]
    rw [mul_inv_rev, mul_inv_rev, mul_smul, mul_smul, hinv]

lemma planeTransitive {k : Type*} [Field k] (W U : Submodule k (Fin 3 → k))
    (h : Module.finrank k ↥W = Module.finrank k ↥U) :
    ∃ g : LinearGL3 k, g • W = U := by
  let f : W ≃ₗ[k] U := LinearEquiv.ofFinrankEq _ _ h
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, ?_⟩
  change Submodule.map g.toLinearMap W = U
  ext v
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have he : (f ⟨w, hw⟩ : Fin 3 → k) = g w := hg ⟨w, hw⟩
    change g w ∈ U
    rw [← he]
    exact (f ⟨w, hw⟩).property
  · intro hv
    obtain ⟨w, hw⟩ := f.surjective ⟨v, hv⟩
    exact ⟨w, w.property, (hg w).symm.trans (congrArg Subtype.val hw)⟩

lemma allPlanes {k : Type*} [Field k] (W : Submodule k (Fin 3 → k))
    (hW : Module.finrank k ↥W = 2) : OrbitsByPlanes W := by
  intro x
  let C := Subgroup.centralizer ({x} : Set (LinearGL3 k))
  let P := MulAction.stabilizer (LinearGL3 k) W
  let q : LinearGL3 k → {U : Submodule k (Fin 3 → k) // Module.finrank k ↥U = 2} :=
    fun g => ⟨g⁻¹ • W, (LinearEquiv.finrank_map_eq g⁻¹ W).trans hW⟩
  let s := fun U : {U : Submodule k (Fin 3 → k) // Module.finrank k ↥U = 2} =>
    MulAction.orbit (↥C) U.val
  let t := fun g : LinearGL3 k => adjointOrbit P (g * x * g⁻¹)
  have hq : Function.Surjective q := by
    intro U
    obtain ⟨g, hg⟩ := planeTransitive W U.val (hW.trans U.property.symm)
    refine ⟨g⁻¹, Subtype.ext ?_⟩
    change (g⁻¹)⁻¹ • W = U.val
    rwa [inv_inv]
  have hr : Set.range (s ∘ q) = Set.range s := by
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨q g, rfl⟩
    · rintro ⟨U, rfl⟩
      obtain ⟨g, rfl⟩ := hq U
      exact ⟨g, rfl⟩
  obtain ⟨e, he⟩ := rangeMatch (s ∘ q) t (by
    intro h g
    change MulAction.orbit (↥C) (h⁻¹ • W) = MulAction.orbit (↥C) (g⁻¹ • W) ↔ _
    rw [stabilizerTest, adjointTest, conjugateTest])
  let i : Set.range s ≃ Set.range (s ∘ q) := Equiv.setCongr hr.symm
  refine ⟨i.trans e, ?_⟩
  intro g
  let b : Set.range (s ∘ q) := ⟨s (q g), ⟨g, rfl⟩⟩
  refine ⟨i.symm b, ?_, ?_⟩
  · rfl
  · change (e (i (i.symm b))).val = t g
    rw [i.apply_symm_apply]
    exact he g

end OMA.S_mo_361727

open OMA.S_mo_361727

theorem OMA.solution : type_of% @OMA.S_mo_361727.main := by
  constructor
  · intro k _ _ n G P _ _ _ _
    dsimp only
    exact ⟨allCosets _, fun _ => extendAny⟩
  · intro p _ W hW
    exact ⟨allPlanes W hW, fun _ => extendAny⟩
