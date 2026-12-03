import OMAStatements.S_mo_211449

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace OMA.Count
universe u v
variable {F : Type u} [Field F] {A B : ModuleCat.{v} F}
variable (C : ChainComplex (ModuleCat.{v} F) ℕ)

lemma hasSection (f : A ⟶ B) [Epi f] : ∃ s : B ⟶ A, s ≫ f = 𝟙 B := by
  obtain ⟨s, hs⟩ := f.hom.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective f).mp inferInstance))
  exact ⟨ModuleCat.ofHom s, ModuleCat.hom_ext hs⟩

noncomputable abbrev D (n : ℕ) := image (C.d n (n - 1))
noncomputable abbrev p (n : ℕ) : C.X n ⟶ D C n := factorThruImage (C.d n (n - 1))
noncomputable abbrev b (n : ℕ) : D C (n+1) ⟶ C.X n := image.ι (C.d (n+1) n)

lemma next_eq (n : ℕ) : (ComplexShape.down ℕ).next n = n - 1 := by
  cases n with
  | zero => simp
  | succ n => exact (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (n+1) n from rfl)

@[simp] lemma incoming (n : ℕ) : p C (n+1) ≫ b C n = C.d (n+1) n := image.fac _

lemma homFactor (n : ℕ) (z : A ⟶ C.cycles n) (hz : z ≫ C.homologyπ n = 0) :
    ∃ t : A ⟶ C.X (n+1), z ≫ C.iCycles n = t ≫ C.d (n+1) n := by
  have hc := C.homologyIsCokernel (i := n+1) (j := n) (by simp)
  obtain ⟨M, π, hπ, x, hx⟩ := (CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements hc z).mp hz
  obtain ⟨s, hs⟩ := hasSection π
  have hx' : z = (s ≫ x) ≫ C.toCycles (n+1) n := by
    simp only [Category.assoc, ← hx, ← Category.assoc s π, hs, Category.id_comp]
  exact ⟨s ≫ x, by rw [hx', Category.assoc, HomologicalComplex.toCycles_i]⟩

noncomputable def s (n : ℕ) : D C n ⟶ C.X n := (hasSection (p C n)).choose
noncomputable def h (n : ℕ) : C.homology n ⟶ C.cycles n := (hasSection (C.homologyπ n)).choose
@[simp] lemma sp (n : ℕ) : s C n ≫ p C n = 𝟙 _ := (hasSection (p C n)).choose_spec
@[simp] lemma hh (n : ℕ) : h C n ≫ C.homologyπ n = 𝟙 _ := (hasSection (C.homologyπ n)).choose_spec

lemma sd (n : ℕ) : s C n ≫ C.d n (n-1) = image.ι (C.d n (n-1)) := by
  conv_lhs => rw [← image.fac (C.d n (n-1)), ← Category.assoc, sp, Category.id_comp]

lemma ip (n : ℕ) : C.iCycles n ≫ p C n = 0 := by
  apply (cancel_mono (image.ι (C.d n (n-1)))).mp
  simp [Category.assoc]

noncomputable def l (n : ℕ) : C.X n ⟶ C.cycles n :=
  C.liftCycles (𝟙 _ - p C n ≫ s C n) (n-1) (next_eq n) (by
    simp only [sub_comp, Category.id_comp, Category.assoc, sd, image.fac, sub_self])

@[simp] lemma li (n : ℕ) : l C n ≫ C.iCycles n = 𝟙 _ - p C n ≫ s C n :=
  C.liftCycles_i _ _ _ _

noncomputable abbrev e (n : ℕ) : C.homology n ⟶ C.X n := h C n ≫ C.iCycles n
noncomputable abbrev q (n : ℕ) : C.X n ⟶ C.homology n := l C n ≫ C.homologyπ n

noncomputable def t (n : ℕ) : C.cycles n ⟶ C.X (n+1) :=
  (homFactor C n (𝟙 _ - C.homologyπ n ≫ h C n) (by simp [sub_comp, Category.assoc])).choose

lemma tj (n : ℕ) : t C n ≫ C.d (n+1) n = (𝟙 _ - C.homologyπ n ≫ h C n) ≫ C.iCycles n :=
  ((homFactor C n (𝟙 _ - C.homologyπ n ≫ h C n) (by simp [sub_comp, Category.assoc])).choose_spec).symm

noncomputable abbrev r (n : ℕ) : C.X n ⟶ D C (n+1) := l C n ≫ t C n ≫ p C (n+1)

lemma decomp (n : ℕ) : q C n ≫ e C n + p C n ≫ s C n + r C n ≫ b C n = 𝟙 _ := by
  simp only [Category.assoc, incoming, tj, sub_comp, Category.id_comp, comp_sub, li]
  abel

lemma il (n : ℕ) : C.iCycles n ≫ l C n = 𝟙 _ := by
  apply (cancel_mono (C.iCycles n)).mp
  simp [Category.assoc, comp_sub, ← Category.assoc (C.iCycles n) (p C n), ip]

lemma sl (n : ℕ) : s C n ≫ l C n = 0 := by
  apply (cancel_mono (C.iCycles n)).mp
  simp [Category.assoc, comp_sub, ← Category.assoc (s C n) (p C n)]

lemma ht (n : ℕ) : h C n ≫ t C n ≫ p C (n+1) = 0 := by
  apply (cancel_mono (b C n)).mp
  simp [Category.assoc, incoming, tj, sub_comp, comp_sub,
    ← Category.assoc (h C n) (C.homologyπ n)]

lemma dp (n : ℕ) : C.d (n+1) n ≫ p C n = 0 := by
  apply (cancel_mono (image.ι (C.d n (n-1)))).mp
  simp [Category.assoc]

lemma dl (n : ℕ) : C.d (n+1) n ≫ l C n = C.toCycles (n+1) n := by
  apply (cancel_mono (C.iCycles n)).mp
  simp [Category.assoc, comp_sub, ← Category.assoc (C.d (n+1) n) (p C n), dp]

lemma dr (n : ℕ) : C.d (n+1) n ≫ r C n = p C (n+1) := by
  apply (cancel_mono (b C n)).mp
  simp only [Category.assoc, incoming, tj, sub_comp, Category.id_comp, comp_sub]
  rw [← Category.assoc (C.d (n+1) n) (l C n), dl]
  rw [← Category.assoc (C.d (n+1) n) (l C n), dl]
  simp

lemma dq (n : ℕ) : C.d (n+1) n ≫ q C n = 0 := by
  rw [q, ← Category.assoc, dl]
  simp

lemma eqid (n : ℕ) : e C n ≫ q C n = 𝟙 _ := by
  simp only [e, q, Category.assoc, ← Category.assoc (C.iCycles n) (l C n), il,
    Category.id_comp, hh]

lemma epzero (n : ℕ) : e C n ≫ p C n = 0 := by
  simp [e, Category.assoc, ip]

lemma erzero (n : ℕ) : e C n ≫ r C n = 0 := by
  simp only [e, r, Category.assoc, ← Category.assoc (C.iCycles n) (l C n), il,
    Category.id_comp, ht]

lemma sqzero (n : ℕ) : s C n ≫ q C n = 0 := by
  rw [q, ← Category.assoc, sl, zero_comp]

lemma srzero (n : ℕ) : s C n ≫ r C n = 0 := by
  rw [r, ← Category.assoc, sl, zero_comp]

variable (K : ChainComplex (ModuleCat.{v} F) ℕ)
noncomputable abbrev Coord (n : ℕ) := (C.homology n ⟶ K.cycles n) × (D C n ⟶ K.X n)

noncomputable def assemble (x : (n : ℕ) → Coord C K n) (n : ℕ) : C.X n ⟶ K.X n :=
  q C n ≫ (x n).1 ≫ K.iCycles n + p C n ≫ (x n).2 +
    r C n ≫ (x (n+1)).2 ≫ K.d (n+1) n

noncomputable def assembleHom (x : (n : ℕ) → Coord C K n) : C ⟶ K where
  f := assemble C K x
  comm' := by
    intro i n hn
    change n + 1 = i at hn
    subst i
    simp only [assemble, add_comp, comp_add]
    rw [← Category.assoc (C.d (n+1) n) (q C n), dq, zero_comp,
      ← Category.assoc (C.d (n+1) n) (p C n), dp, zero_comp,
      ← Category.assoc (C.d (n+1) n) (r C n), dr]
    simp [Category.assoc]

noncomputable def assembleLinear : ((n : ℕ) → Coord C K n) →ₗ[F] (C ⟶ K) where
  toFun := assembleHom C K
  map_add' x y := by
    apply HomologicalComplex.Hom.ext
    funext n
    change assemble C K (x+y) n = assemble C K x n + assemble C K y n
    simp [assemble, comp_add, add_comp]
    abel
  map_smul' a x := by
    apply HomologicalComplex.Hom.ext
    funext n
    change assemble C K (a • x) n = a • assemble C K x n
    simp [assemble, CategoryTheory.Linear.comp_smul, CategoryTheory.Linear.smul_comp, smul_add]

lemma testE (x : (n : ℕ) → Coord C K n) (n : ℕ) :
    e C n ≫ (assembleLinear C K x).f n = (x n).1 ≫ K.iCycles n := by
  change e C n ≫ assemble C K x n = _
  rw [assemble, comp_add, comp_add, ← Category.assoc (e C n) (q C n), eqid,
    ← Category.assoc (e C n) (p C n), epzero, ← Category.assoc (e C n) (r C n), erzero]
  simp

lemma testS (x : (n : ℕ) → Coord C K n) (n : ℕ) :
    s C n ≫ (assembleLinear C K x).f n = (x n).2 := by
  change s C n ≫ assemble C K x n = _
  rw [assemble, comp_add, comp_add, ← Category.assoc (s C n) (q C n), sqzero,
    ← Category.assoc (s C n) (p C n), sp, ← Category.assoc (s C n) (r C n), srzero]
  simp

lemma assembleBijective : Function.Bijective (assembleLinear C K) := by
  constructor
  · intro x y hxy
    funext n
    apply Prod.ext
    · apply (cancel_mono (K.iCycles n)).mp
      rw [← testE C K x, ← testE C K y, hxy]
    · rw [← testS C K x, ← testS C K y, hxy]
  · intro f
    let a (n : ℕ) : C.homology n ⟶ K.cycles n :=
      K.liftCycles (e C n ≫ f.f n) (n-1) (next_eq n) (by
        simp [e, Category.assoc, ← Category.assoc (C.iCycles n) (C.d n (n-1))])
    have ha (n : ℕ) : a n ≫ K.iCycles n = e C n ≫ f.f n := by simp [a]
    refine ⟨fun n => (a n, s C n ≫ f.f n), ?_⟩
    apply HomologicalComplex.Hom.ext
    funext n
    change assemble C K (fun n => (a n, s C n ≫ f.f n)) n = f.f n
    have hb : (s C (n+1) ≫ f.f (n+1)) ≫ K.d (n+1) n = b C n ≫ f.f n := by
      rw [Category.assoc, f.comm, ← Category.assoc, show s C (n+1) ≫ C.d (n+1) n = b C n from sd C (n+1)]
    simp only [assemble, ha, hb]
    simpa only [add_comp, Category.assoc, Category.id_comp] using
      congrArg (fun g => g ≫ f.f n) (decomp C n)

lemma coordZero (n : ℕ) (hz : IsZero (K.X n)) : Subsingleton (Coord C K n) := by
  constructor
  intro x y
  apply Prod.ext
  · apply (cancel_mono (K.iCycles n)).mp
    exact hz.eq_of_tgt _ _
  · exact hz.eq_of_tgt _ _

variable (M : ℕ → Type v) [∀ n, AddCommGroup (M n)] [∀ n, Module F (M n)]

lemma rankOfBounded (N : ℕ) (hz : ∀ n ≥ N, Subsingleton (M n)) :
    Module.rank F ((n : ℕ) → M n) = Cardinal.sum (fun n => Module.rank F (M n)) := by
  classical
  have hb : Function.Bijective (DFinsupp.coeFnLinearMap F : DFinsupp M →ₗ[F] ((n : ℕ) → M n)) := by
    constructor
    · intro x y hxy
      apply DFinsupp.ext
      intro n
      exact congrFun hxy n
    · intro x
      refine ⟨DFinsupp.mk (Finset.range N) (fun n => x n), ?_⟩
      funext n
      by_cases hn : n < N
      · simp [DFinsupp.coeFnLinearMap, DFinsupp.mk, hn]
      · exact (hz n (Nat.le_of_not_gt hn)).elim _ _
  exact (LinearEquiv.ofBijective _ hb).rank_eq.symm.trans (rank_directSum F M)

end OMA.Count

open OMA.Count in
theorem OMA.solution : type_of% @OMA.S_mo_211449.main := by
  intro F _ C K hC hK
  obtain ⟨N, hN⟩ := hK
  have hr := rankOfBounded (F := F) (Coord C K) N (fun n hn => coordZero C K n (hN n hn))
  simp only [Coord, rank_prod'] at hr
  exact (LinearEquiv.ofBijective (assembleLinear C K) (assembleBijective C K)).rank_eq.symm.trans hr
