import OMAStatements.S_mo_37964

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite PrimeSpectrum
open AlgebraicGeometry.QuasicoherentTilde OMA.S_mo_37964

namespace OMA.Local37964
variable {R : CommRingCat}

noncomputable abbrev D (f : R) : (Spec R).Opens := basicOpen f

noncomputable def rho {X : Scheme} {W V : X.Opens} (h : V ≤ W) : Γ(X,W) →+* Γ(X,V) :=
  (X.presheaf.map (homOfLE h).op).hom

lemma rho_comp {X : Scheme} {W V T : X.Opens} (h : T ≤ V) (k : V ≤ W) (s : Γ(X,W)) :
    rho h (rho k s) = rho (h.trans k) s := by
  simp [rho, ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp]

noncomputable def alg (V : (Spec R).Opens) : R →+* Γ(Spec R,V) :=
  (rho (show V ≤ ⊤ from le_top)).comp (Scheme.ΓSpecIso R).inv.hom

lemma alg_comp {V W : (Spec R).Opens} (h : V ≤ W) (a : R) : rho h (alg W a) = alg V a :=
  rho_comp _ _ _

lemma alg_unit (a : R) {V : (Spec R).Opens} (h : V ≤ D a) : IsUnit (alg V a) := by
  rw [← alg_comp h]
  have hu : IsUnit (alg (D a) a) := IsLocalization.Away.algebraMap_isUnit (S := Γ(Spec R, D a)) a
  exact hu.map (rho h)

lemma alg_zero (a c : R) (h : alg (D a) c = 0) : ∃ k : ℕ, a ^ k * c = 0 := by
  obtain ⟨⟨_, k, rfl⟩, hz⟩ := (IsLocalization.map_eq_zero_iff (.powers a) Γ(Spec R, D a) c).mp h
  exact ⟨k,hz⟩

lemma alg_surj (a : R) (ha : a*a = a) (s : Γ(Spec R,D a)) : ∃ c : R, alg (D a) c = s := by
  have hu := alg_unit a (V := D a) le_rfl
  have he : alg (D a) a = 1 := by
    have h := congrArg (alg (D a)) ha
    rw [map_mul] at h
    exact hu.mul_left_cancel (h.trans (mul_one _).symm)
  obtain ⟨⟨c, ⟨_, k, rfl⟩⟩, hc⟩ := IsLocalization.surj (.powers a) s
  exact ⟨c, by change s * alg (D a) (a ^ k) = alg (D a) c at hc; simpa [he] using hc.symm⟩

lemma kills {a c : R} {V : (Spec R).Opens} (h : V ≤ D a) {k : ℕ} (hz : a ^ k * c = 0) : alg V c = 0 := by
  have he := congrArg (alg V) hz
  rw [map_mul, map_pow, map_zero] at he
  exact ((alg_unit a h).pow k).mul_right_eq_zero.mp he

lemma clears (M : (Spec R).Modules) [M.IsQuasicoherent] (f : R) (s : Γ(M, D f)) :
    ∃ (n : ℕ) (m : Γ(M, ⊤)), M.presheaf.map (D f).leTop.op m = (alg (D f) f) ^ n • s := by
  have hh := (isIso_fromTildeΓ_iff_isLocalizing M).mp (inferInstance : IsIso M.fromTildeΓ)
  have := hh f
  obtain ⟨⟨m, ⟨_, n, rfl⟩⟩, hm⟩ := IsLocalizedModule.surj (.powers f)
    ((modulesSpecToSheaf.obj M).obj.map (D f).leTop.op).hom s
  use n, m
  change alg (D f) (f ^ n) • s = M.presheaf.map (D f).leTop.op m at hm
  rw [map_pow] at hm
  exact hm.symm

lemma clears_zero (M : (Spec R).Modules) [M.IsQuasicoherent] (f : R) (s : Γ(M, ⊤))
    (hs : M.presheaf.map (D f).leTop.op s = 0) :
    ∃ n : ℕ, (alg (⊤ : (Spec R).Opens) f) ^ n • s = 0 := by
  have hh := (isIso_fromTildeΓ_iff_isLocalizing M).mp (inferInstance : IsIso M.fromTildeΓ)
  let φ := ((modulesSpecToSheaf.obj M).obj.map (D f).leTop.op).hom
  have : IsLocalizedModule (.powers f) φ := hh f
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (.powers f) φ).mp hs
  change alg (⊤ : (Spec R).Opens) (f ^ n) • s = 0 at hn
  exact ⟨n, by simpa only [map_pow] using hn⟩

variable {X : Scheme} (U : X.Opens)

lemma img_le (V : (U : Scheme).Opens) : U.ι ''ᵁ V ≤ U :=
  (U.ι.image_le_opensRange V).trans (by simp)

noncomputable def mulLin {A : Type} [CommRing A] (c : A) : A →ₗ[A] A where
  toFun x := c * x
  map_add' := mul_add c
  map_smul' r x := by change c * (r * x) = r * (c * x); ac_rfl

noncomputable abbrev N : (U : Scheme).Modules :=
  Scheme.Modules.restrict (SheafOfModules.unit X.ringCatSheaf) U.ι

lemma unitqc (U : (Spec R).Opens) : (N U).IsQuasicoherent := by
  let : (SheafOfModules.unit (Spec R).ringCatSheaf).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso (tildeSelf (R := R)) inferInstance
  exact Scheme.Modules.isQuasicoherent_restrictFunctor U.ι (SheafOfModules.unit (Spec R).ringCatSheaf)

noncomputable def mulBy (s : Γ(X,U)) : N U ⟶ N U := by
  refine ⟨⟨fun W => ?_, ?_⟩⟩
  · let c : Γ(X, U.ι ''ᵁ W.unop) := rho (img_le U W.unop) s
    let m := ModuleCat.ofHom (mulLin c)
    exact (ModuleCat.restrictScalars (U.ι.appIso W.unop).inv.hom).map m
  · intro W V f
    ext x
    let h := U.ι.image_mono (leOfHom f.unop)
    change Γ(X, U.ι ''ᵁ W.unop) at x
    change rho (img_le U V.unop) s * rho h x = rho h (rho (img_le U W.unop) s * x)
    rw [map_mul, rho_comp]

lemma glue {ι : Type} (V : ι → X.Opens) (s : ∀ i, Γ(X,V i))
    (hs : ∀ i j, rho (inf_le_left : V i ⊓ V j ≤ V i) (s i) = rho inf_le_right (s j)) :
    ∃ g : Γ(X, iSup V), ∀ i, rho (le_iSup V i) g = s i := by
  have h := TopCat.Sheaf.existsUnique_gluing' X.sheaf V (iSup V)
    (fun i => homOfLE (le_iSup V i)) le_rfl s hs
  exact ⟨h.exists.choose,h.exists.choose_spec⟩

lemma natapp {M P : X.Modules} (f : M ⟶ P) {V W : X.Opens} (h : V ≤ W) (s : Γ(M,W)) :
    f.val.app (op V) (M.presheaf.map (homOfLE h).op s) = P.presheaf.map (homOfLE h).op (f.val.app (op W) s) :=
  congr($(f.val.naturality (homOfLE h).op).hom s)

lemma img {V : X.Opens} (hV : V ≤ U) : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
  simpa using hV

variable {U} {M : X.Modules}

noncomputable def ev (α : M.restrict U.ι ≅ N U) (W : (U : Scheme).Opens) :
    Γ(M,U.ι ''ᵁ W) → Γ(X,U.ι ''ᵁ W) := fun s => α.hom.val.app (op W) s

lemma ev_bij (α : M.restrict U.ι ≅ N U) (W : (U : Scheme).Opens) : Function.Bijective (ev α W) := by
  constructor
  · apply Function.LeftInverse.injective (g := fun s : Γ(X,U.ι ''ᵁ W) => α.inv.val.app (op W) s)
    intro s
    exact congr($(α.hom_inv_id).val.app (op W) s)
  · intro s
    exact ⟨α.inv.val.app (op W) s, congr($(α.inv_hom_id).val.app (op W) s)⟩

lemma ev_smul (α : M.restrict U.ι ≅ N U) (W : (U : Scheme).Opens)
    (r : Γ(X,U.ι ''ᵁ W)) (s : Γ(M,U.ι ''ᵁ W)) : ev α W (r • s) = r * ev α W s := by
  have h := (α.hom.val.app (op W)).hom.map_smul ((U.ι.appIso W).hom r) s
  have he : (U.ι.appIso W).inv ((U.ι.appIso W).hom r) = r :=
    congr($((U.ι.appIso W).hom_inv_id) r)
  change ev α W ((U.ι.appIso W).inv ((U.ι.appIso W).hom r) • s) =
    (U.ι.appIso W).inv ((U.ι.appIso W).hom r) * ev α W s at h
  rwa [he] at h

noncomputable def evTop (α : M.restrict U.ι ≅ N U) (s : Γ(M,⊤)) : Γ(X,U) :=
    rho (show U ≤ U.ι ''ᵁ (⊤ : (U : Scheme).Opens) by simp)
      (ev α ⊤ (M.presheaf.map (U.ι ''ᵁ (⊤ : (U : Scheme).Opens)).leTop.op s))

lemma ev_res (α : M.restrict U.ι ≅ N U) (W : (U : Scheme).Opens) (s : Γ(M,⊤)) :
    ev α W (M.presheaf.map (U.ι ''ᵁ W).leTop.op s) = rho (img_le U W) (evTop α s) := by
  have h := natapp α.hom (show W ≤ ⊤ from le_top)
    (M.presheaf.map (U.ι ''ᵁ (⊤ : (U : Scheme).Opens)).leTop.op s)
  change ev α W (M.presheaf.map (U.ι.opensFunctor.map W.leTop).op
    (M.presheaf.map (U.ι ''ᵁ (⊤ : (U : Scheme).Opens)).leTop.op s)) =
    rho (leOfHom (U.ι.opensFunctor.map W.leTop))
      (ev α ⊤ (M.presheaf.map (U.ι ''ᵁ (⊤ : (U : Scheme).Opens)).leTop.op s)) at h
  rw [evTop, rho_comp]
  rw [← Functor.map_comp_apply, ← op_comp] at h
  exact h

lemma evaluation (α : M.restrict U.ι ≅ N U) (φ : M ⟶ M) (g : Γ(X,U))
    (h : (Scheme.Modules.restrictFunctor U.ι).map φ ≫ α.hom = α.hom ≫ mulBy U g)
    (V : X.Opens) (hV : V ≤ U) :
    ∃ L : Γ(M,V) → Γ(X,V), Function.Bijective L ∧ L 0 = 0 ∧
      (∀ (r : Γ(X,V)) (s : Γ(M,V)), L (r • s) = r * L s) ∧
      (∀ s, L (φ.val.app (op V) s) = rho hV g * L s) ∧
      (∀ s : Γ(M,⊤), L (M.presheaf.map V.leTop.op s) = rho hV (evTop α s)) := by
  have hw : ∃ W : (U : Scheme).Opens, U.ι ''ᵁ W = V := ⟨_, img U hV⟩
  obtain ⟨W, rfl⟩ := hw
  exact ⟨ev α W, ev_bij α W, (α.hom.val.app (op W)).hom.map_zero, ev_smul α W,
    fun s => congr(($h).val.app (op W) s), ev_res α W⟩

lemma liftEnd (F : QCoh (U : Scheme) ⥤ QCoh X) (e : F ⋙ restrictFunctor X U ≅ 𝟭 _)
    (hN : (N U).IsQuasicoherent) (g : N U ⟶ N U) :
    ∃ (M : QCoh X) (φ : M.obj ⟶ M.obj) (α : M.obj.restrict U.ι ≅ N U),
      (Scheme.Modules.restrictFunctor U.ι).map φ ≫ α.hom = α.hom ≫ g := by
  let n : QCoh (U : Scheme) := ⟨N U, hN⟩
  let γ : n ⟶ n := ⟨g⟩
  let α := (quasiCoherent (U : Scheme)).ι.mapIso (e.app n)
  exact ⟨F.obj n, (F.map γ).hom, α, congr($(e.hom.naturality γ).hom)⟩

set_option maxHeartbeats 800000 in
lemma annihilator (U : (Spec R).Opens) (F : QCoh (U : Scheme) ⥤ QCoh (Spec R))
    (e : F ⋙ restrictFunctor (Spec R) U ≅ 𝟭 _) (f : R) (hf : D f ≤ U) (g : Γ(Spec R,U))
    (hg : rho hf g = 0) : ∃ (k : ℕ) (s : Γ(Spec R,U)), rho hf s = alg (D f) (f ^ k) ∧
      ∀ (V : (Spec R).Opens) (hV : V ≤ U), rho hV g * rho hV s = 0 := by
  obtain ⟨P, φ, α, hφ⟩ := liftEnd F e (unitqc U) (mulBy U g)
  let : P.obj.IsQuasicoherent := P.property
  obtain ⟨L, hL, hL0, hLs, hLφ, hLr⟩ := evaluation α φ g hφ (D f) hf
  obtain ⟨x, hx⟩ := hL.2 1
  obtain ⟨n, m, hm⟩ := clears P.obj f x
  have hz : P.obj.presheaf.map (D f).leTop.op (φ.val.app (op ⊤) m) = 0 := by
    refine (natapp φ (show D f ≤ ⊤ from le_top) m).symm.trans (hL.1 ?_)
    exact (hLφ _).trans (by rw [hg, zero_mul, hL0])
  obtain ⟨p,hp⟩ := clears_zero P.obj f _ hz
  let m' : Γ(P.obj,⊤) := (alg (⊤ : (Spec R).Opens) f) ^ p • m
  have hm' : φ.val.app (op ⊤) m' = 0 :=
    ((φ.val.app (op ⊤)).hom.map_smul _ m).trans hp
  refine ⟨p+n, evTop α m', ?_, ?_⟩
  · rw [← hLr, map_pow, pow_add]
    have he := P.obj.val.map_smul (D f).leTop.op ((alg (⊤ : (Spec R).Opens) f) ^ p) m
    change P.obj.presheaf.map (D f).leTop.op m' =
      rho (show D f ≤ ⊤ from le_top) ((alg (⊤ : (Spec R).Opens) f) ^ p) •
        P.obj.presheaf.map (D f).leTop.op m at he
    rw [he, map_pow, alg_comp, hm, hLs, hLs, hx, mul_one]
  · intro V hV
    obtain ⟨K, _, hK0, _, hKφ, hKr⟩ := evaluation α φ g hφ V hV
    have h0 : φ.val.app (op V) (P.obj.presheaf.map V.leTop.op m') = 0 :=
      (natapp φ (show V ≤ ⊤ from le_top) m').trans (congrArg _ hm' |>.trans (map_zero _))
    calc
      rho hV g * rho hV (evTop α m') = rho hV g * K (P.obj.presheaf.map V.leTop.op m') := by rw [hKr]
      _ = K (φ.val.app (op V) (P.obj.presheaf.map V.leTop.op m')) := (hKφ _).symm
      _ = 0 := (congrArg K h0).trans hK0

instance (m : ℕ) : Module ℤᵐᵒᵖ (ZMod m) := Module.compHom _ (RingEquiv.toOpposite ℤ).symm.toRingHom
instance (m : ℕ) : IsCentralScalar ℤ (ZMod m) where
  op_smul_eq_smul _ _ := rfl

abbrev C (n : ℕ) := TrivSqZeroExt ℤ (ZMod (2 ^ (n + 1)))
abbrev A := ∀ n : ℕ, C n
abbrev RR := CommRingCat.of A
noncomputable abbrev S := Spec RR

def t : A := 2
def eps (n : ℕ) : A := fun j => if j = n then 1 else 0
def b (n : ℕ) : A := fun j => if j = n then TrivSqZeroExt.inr (1 : ZMod (2 ^ (j + 1))) else 0

lemma calc_b (n k : ℕ) : (2 : C n) ^ k * TrivSqZeroExt.inr (1 : ZMod (2 ^ (n + 1))) =
    TrivSqZeroExt.inr (2 ^ k : ZMod (2 ^ (n + 1))) := by
  let f := TrivSqZeroExt.inlHom ℤ (ZMod (2 ^ (n + 1)))
  have hf : f ((2 : ℤ) ^ k) = (2 : C n) ^ k := by simp [f]
  rw [← hf]
  change TrivSqZeroExt.inl _ * _ = _
  rw [TrivSqZeroExt.inl_mul_inr, zsmul_eq_mul, mul_one]
  push_cast
  rfl

lemma bt (n : ℕ) : t ^ (n + 1) * b n = 0 := by
  funext j
  change (2 : C j) ^ (n + 1) * b n j = 0
  by_cases h : j = n
  · subst j
    rw [b, if_pos rfl, calc_b]
    have hz := ZMod.natCast_self (2 ^ (n + 1))
    push_cast at hz
    rw [hz, TrivSqZeroExt.inr_zero]
  · simp [b, h]

lemma bt_ne (n k : ℕ) (hk : k ≤ n) : (t ^ k * b n) n ≠ 0 := by
  change (2 : C n) ^ k * b n n ≠ 0
  rw [b, if_pos rfl, calc_b]
  intro h
  have hz : ((2 ^ k : ℕ) : ZMod (2 ^ (n + 1))) = 0 := by exact_mod_cast congrArg TrivSqZeroExt.snd h
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have h₁ : 2 ^ k < (2 : ℕ) ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact (not_le_of_gt h₁) (Nat.le_of_dvd (by positivity) hd)

lemma be (i j : ℕ) (h : i ≠ j) : eps j * b i = 0 := by
  funext k
  change (eps j k) * (b i k) = 0
  by_cases hki : k = i
  · simp [eps, hki, h]
  · simp [b, hki]

lemma eid (i : ℕ) : eps i * eps i = eps i := by
  funext k
  change eps i k * eps i k = eps i k
  by_cases hki : k = i <;> simp [eps,hki]

lemma coord (n : ℕ) (r : A) (h : (r n).fst = 0) : (b n * r) n = 0 := by
  change b n n * r n = 0
  rw [b, if_pos rfl]
  apply TrivSqZeroExt.ext
  · simp
  · simp [TrivSqZeroExt.snd_mul, h]

lemma bad (k p q : ℕ) (r : A) (h1 : (t * eps k) ^ p * (r - t ^ k) = 0)
    (h2 : (eps k) ^ q * (b k * r) = 0) : False := by
  have h := congrFun h1 k
  change ((2 : C k) * eps k k) ^ p * (r k - (2 : C k) ^ k) = 0 at h
  rw [show eps k k = 1 from if_pos rfl, mul_one] at h
  let π := TrivSqZeroExt.fstHom ℤ ℤ (ZMod (2 ^ (k + 1)))
  have hp : (2 : ℤ) ^ p * (π (r k) - (2 : ℤ)^k) = 0 := by
    simpa only [map_mul, map_pow, map_sub, map_zero, map_ofNat] using congrArg π h
  have hz := (mul_eq_zero.mp hp).resolve_left (by positivity)
  have h'' := congrFun h2 k
  change eps k k ^ q * (b k * r) k = 0 at h''
  have hn : (b k * r) k = 0 := by simpa [eps] using h''
  have hr : ((r - t ^ k) k).fst = 0 := by
    change π (r k - (2 : C k) ^ k) = 0
    simpa only [map_sub, map_pow, map_ofNat] using hz
  have hd := coord k (r - t ^ k) hr
  rw [mul_sub] at hd
  change (b k * r) k - (b k * t ^ k) k = 0 at hd
  have hd' := sub_eq_zero.mp hd
  exact bt_ne k k le_rfl (by rw [mul_comm, ← hd', hn])

noncomputable def V : Option ℕ → S.Opens
  | none => D (R := RR) t
  | some n => D (R := RR) (eps n)

noncomputable def loc : ∀ i, Γ(S,V i)
  | none => 0
  | some n => alg (V (some n)) (b n)

lemma compatible (i j : Option ℕ) : rho (inf_le_left : V i ⊓ V j ≤ V i) (loc i) = rho inf_le_right (loc j) := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      change rho inf_le_left (0 : Γ(S,V none)) = rho inf_le_right (alg (V (some j)) (b j))
      rw [map_zero, alg_comp]
      exact (kills (R := RR) (a := t) (V := V none ⊓ V (some j)) inf_le_left (bt j)).symm
  | some i =>
    cases j with
    | none =>
      change rho inf_le_left (alg (V (some i)) (b i)) = rho inf_le_right (0 : Γ(S,V none))
      rw [map_zero, alg_comp]
      exact kills (R := RR) (a := t) (V := V (some i) ⊓ V none) inf_le_right (bt i)
    | some j =>
      by_cases h : i = j
      · subst j; rfl
      · change rho inf_le_left (alg (V (some i)) (b i)) = rho inf_le_right (alg (V (some j)) (b j))
        rw [alg_comp, alg_comp]
        let W := V (some i) ⊓ V (some j)
        exact (kills (R := RR) (a := eps j) (V := W) inf_le_right (k := 1) (by simpa using be i j h)).trans
          (kills (R := RR) (a := eps i) (V := W) inf_le_left (k := 1) (by simpa using be j i (Ne.symm h))).symm

end OMA.Local37964

open OMA.Local37964

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37964.main) := by
  intro h
  let U := iSup V
  obtain ⟨F, ⟨e⟩⟩ := (h S).2 U
  obtain ⟨g, hg⟩ := glue V loc compatible
  have hf : D (R := RR) t ≤ U := le_iSup V none
  have hg0 : rho hf g = 0 := hg none
  obtain ⟨k,s,hs,hgs⟩ := annihilator U F e t hf g hg0
  have hk : D (R := RR) (eps k) ≤ U := le_iSup V (some k)
  obtain ⟨r,hr⟩ := alg_surj (R := RR) (eps k) (eid k) (rho hk s)
  have hgk : rho hk g = alg (D (R := RR) (eps k)) (b k) := hg (some k)
  have hz : alg (D (R := RR) (eps k)) (b k * r) = 0 := by
    rw [map_mul, hr, ← hgk]
    exact hgs _ hk
  have hleft : D (R := RR) (t * eps k) ≤ D (R := RR) t := basicOpen_mul_le_left _ _
  have hright : D (R := RR) (t * eps k) ≤ D (R := RR) (eps k) := basicOpen_mul_le_right _ _
  have ht' := congrArg (rho hleft) hs
  have hr' := congrArg (rho hright) hr
  rw [rho_comp, alg_comp] at ht'
  rw [rho_comp, alg_comp] at hr'
  have hz' : alg (D (R := RR) (t * eps k)) (r - t ^ k) = 0 := by
    rw [map_sub, hr'.trans ht', sub_self]
  obtain ⟨p,hp⟩ := alg_zero _ _ hz'
  obtain ⟨q,hq⟩ := alg_zero _ _ hz
  exact bad k p q r hp hq