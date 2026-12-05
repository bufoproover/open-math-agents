import OMAStatements.S_mo_39615

open CategoryTheory CategoryTheory.Limits OMA.S_mo_39615 Topology Filter Set

universe u

namespace OMA.MC

abbrev N := ULift.{u} ℕ
abbrev F := ℕ → N.{u}
abbrev A := TopCat.of N.{u}
abbrev B := TopCat.of PUnit.{u+1}
abbrev X := TopCat.of (N.{u} × F.{u})
abbrev Y := TopCat.of F.{u}
abbrev I := ↥unitInterval

def fstMap (C D : TopCat.{u}) : TopCat.of (C × D) ⟶ C :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

def sndMap (C D : TopCat.{u}) : TopCat.of (C × D) ⟶ D :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

def constMap (C D : TopCat.{u}) (d : D) : C ⟶ D :=
  TopCat.ofHom ⟨fun _ => d, continuous_const⟩

lemma fibFst (C D : TopCat.{u}) : IsHurewiczFibration (fstMap C D) := by
  intro Z
  constructor
  intro a b sq
  refine ⟨⟨TopCat.ofHom ⟨fun z => (b z, (a z.1).2), b.hom.continuous.prodMk (continuous_snd.comp (a.hom.continuous.comp continuous_fst))⟩, ?_, rfl⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  exact Prod.ext (ConcreteCategory.congr_hom sq.w z).symm rfl

lemma fibConst : IsHurewiczFibration (constMap Y.{u} B.{u} PUnit.unit) := by
  intro Z
  constructor
  intro a b sq
  refine ⟨⟨TopCat.ofHom ⟨fun z => a z.1, a.hom.continuous.comp continuous_fst⟩, rfl, ?_⟩⟩
  ext z

lemma pull : IsPullback (sndMap A.{u} Y.{u}) (fstMap A.{u} Y.{u})
    (constMap Y.{u} B.{u} PUnit.unit) (constMap A.{u} B.{u} PUnit.unit) := by
  refine ⟨⟨rfl⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => TopCat.ofHom ⟨fun x => (s.snd x, s.fst x), s.snd.hom.continuous.prodMk s.fst.hom.continuous⟩) ?_ ?_ ?_⟩⟩
  · intro s
    rfl
  · intro s
    rfl
  · intro s m h1 h2
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (ConcreteCategory.congr_hom h2 x) (ConcreteCategory.congr_hom h1 x)

lemma joint {S C D : TopCat.{u}} (f : S ⟶ C) (g : S ⟶ D) (z : ↥(pushout f g)) :
    (∃ x : C, pushout.inl f g x = z) ∨ (∃ y : D, pushout.inr f g y = z) := by
  obtain ⟨j, a, ha⟩ := Types.jointly_surjective _ (isColimitOfPreserves (forget TopCat) (colimit.isColimit (span f g))) z
  cases j with
  | none => exact Or.inl ⟨f a, (ConcreteCategory.congr_hom (colimit.w (span f g) WalkingSpan.Hom.fst) a).trans ha⟩
  | some j =>
    cases j with
    | left => exact Or.inl ⟨a, ha⟩
    | right => exact Or.inr ⟨a, ha⟩

lemma descL {S C D E : TopCat.{u}} {f : S ⟶ C} {g : S ⟶ D} (a : C ⟶ E) (b : D ⟶ E)
    (h : f ≫ a = g ≫ b) (x : C) : pushout.desc a b h (pushout.inl f g x) = a x :=
  ConcreteCategory.congr_hom (pushout.inl_desc a b h) x

lemma descR {S C D E : TopCat.{u}} {f : S ⟶ C} {g : S ⟶ D} (a : C ⟶ E) (b : D ⟶ E)
    (h : f ≫ a = g ≫ b) (x : D) : pushout.desc a b h (pushout.inr f g x) = b x :=
  ConcreteCategory.congr_hom (pushout.inr_desc a b h) x

abbrev f := sndMap A.{u} Y.{u}
abbrev g := constMap A.{u} B.{u} PUnit.unit
noncomputable abbrev W := MappingCylinder g.{u}
noncomputable abbrev M := MappingCylinder f.{u}
noncomputable abbrev wl := pushout.inl (atZero A.{u}) g.{u}
noncomputable abbrev wr := pushout.inr (atZero A.{u}) g.{u}
noncomputable abbrev ml := pushout.inl (atZero X.{u}) f.{u}
noncomputable abbrev mr := pushout.inr (atZero X.{u}) f.{u}
noncomputable abbrev m := mappingCylinderMap (fstMap A.{u} Y.{u}) (constMap Y.{u} B.{u} PUnit.unit) pull.w
noncomputable abbrev root : W.{u} := wr PUnit.unit

lemma wl_zero (n : N.{u}) : wl (n, (0 : I)) = root :=
  ConcreteCategory.congr_hom (pushout.condition (f := atZero A.{u}) (g := g.{u})) n

lemma m_ml (n : N.{u}) (y : F.{u}) (t : I) : m (ml ((n,y),t)) = wl (n,t) :=
  descL (cylinderMap (fstMap A.{u} Y.{u}) ≫ wl) (constMap Y.{u} B.{u} PUnit.unit ≫ wr) _ ((n,y),t)

lemma m_mr (y : F.{u}) : m (mr y) = root :=
  descR (cylinderMap (fstMap A.{u} Y.{u}) ≫ wl) (constMap Y.{u} B.{u} PUnit.unit ≫ wr) _ y

def labelL : Cylinder X.{u} ⟶ Y.{u} :=
  TopCat.ofHom ⟨fun z => z.1.2, continuous_snd.comp continuous_fst⟩

noncomputable def label : M.{u} ⟶ Y.{u} := pushout.desc labelL (𝟙 Y) (by rfl)

lemma label_ml (n : N.{u}) (y : F.{u}) (t : I) : label (ml ((n,y),t)) = y :=
  descL labelL (𝟙 Y) _ ((n,y),t)

lemma label_mr (y : F.{u}) : label (mr y) = y :=
  descR labelL (𝟙 Y) _ y

noncomputable def realMap (C : TopCat.{u}) (k : ContinuousMap C ℝ) : C ⟶ TopCat.of (ULift.{u} ℝ) :=
  TopCat.ofHom ⟨fun x => ⟨k x⟩, continuous_uliftUp.comp k.continuous⟩

noncomputable def probeL (n : N.{u}) : Cylinder A.{u} ⟶ TopCat.of (ULift.{u} ℝ) := by
  refine realMap (Cylinder A.{u}) ⟨fun z => if z.1 = n then (z.2 : ℝ) else 0, ?_⟩
  apply continuous_prod_of_discrete_left.mpr
  intro j
  by_cases h : j = n
  · simpa only [if_pos h] using (continuous_subtype_val : Continuous (fun t : I => (t : ℝ)))
  · simpa only [if_neg h] using (continuous_const : Continuous (fun _ : I => (0 : ℝ)))

noncomputable def probe (n : N.{u}) : W.{u} ⟶ TopCat.of (ULift.{u} ℝ) := by
  refine pushout.desc (probeL n) (constMap B _ ⟨0⟩) ?_
  apply ConcreteCategory.hom_ext
  intro z
  change ULift.up (if z = n then (0 : ℝ) else 0) = ULift.up 0
  simp

lemma probe_wl (n j : N.{u}) (t : I) : (probe n (wl (j,t))).down = (if j = n then (t : ℝ) else 0) :=
  congrArg ULift.down (descL (probeL n) (constMap B _ ⟨0⟩) _ (j,t) : probe n (wl (j,t)) = _)

lemma probe_root (n : N.{u}) : (probe n root).down = 0 :=
  congrArg ULift.down (descR (probeL n) (constMap B _ ⟨0⟩) _ PUnit.unit : probe n root = _)

noncomputable def meterL : Cylinder X.{u} ⟶ TopCat.of (ULift.{u} ℝ) := by
  refine realMap (Cylinder X.{u}) ⟨fun z => (z.2 : ℝ) * ((z.1.2 z.1.1.down).down : ℝ), ?_⟩
  have hc : Continuous (fun z : N.{u} × (F.{u} × I) => (z.2.2 : ℝ) * ((z.2.1 z.1.down).down : ℝ)) := by
    apply continuous_prod_of_discrete_left.mpr
    intro n
    exact (continuous_subtype_val.comp continuous_snd).mul
      ((continuous_of_discreteTopology : Continuous (fun v : N.{u} => (v.down : ℝ))).comp
        ((continuous_apply n.down).comp continuous_fst))
  exact hc.comp ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

noncomputable def meter : M.{u} ⟶ TopCat.of (ULift.{u} ℝ) := by
  refine pushout.desc meterL (constMap Y _ ⟨0⟩) ?_
  apply ConcreteCategory.hom_ext
  intro z
  change ULift.up (0 * ((z.2 z.1.down).down : ℝ)) = ULift.up 0
  simp

lemma meter_ml (n : N.{u}) (y : F.{u}) (t : I) : (meter (ml ((n,y),t))).down = (t : ℝ) * ((y n.down).down : ℝ) :=
  congrArg ULift.down (descL meterL (constMap Y _ ⟨0⟩) _ ((n,y),t) : meter (ml ((n,y),t)) = _)

lemma meter_mr (y : F.{u}) : (meter (mr y)).down = 0 :=
  congrArg ULift.down (descR meterL (constMap Y _ ⟨0⟩) _ y : meter (mr y) = _)

lemma forced (x : M.{u}) (n : N.{u}) (t : I) (ht : 0 < (t : ℝ))
    (h : m x = wl (n,t)) : (meter x).down = (t : ℝ) * (((label x) n.down).down : ℝ) := by
  rcases joint (atZero X.{u}) f.{u} x with ⟨⟨⟨j,y⟩,s⟩, rfl⟩ | ⟨y, rfl⟩
  · change m (ml ((j,y),s)) = wl (n,t) at h
    have hh := congrArg (fun w : W.{u} => (probe n w).down) ((m_ml j y s).symm.trans h)
    change (probe n (wl (j,s))).down = (probe n (wl (n,t))).down at hh
    rw [probe_wl, probe_wl, if_pos rfl] at hh
    by_cases he : j = n
    · subst j
      rw [if_pos rfl] at hh
      change (meter (ml ((n,y),s))).down = _
      rw [meter_ml, label_ml, hh]
    · rw [if_neg he] at hh
      linarith
  · change m (mr y) = wl (n,t) at h
    have hh := congrArg (fun w : W.{u} => (probe n w).down) ((m_mr y).symm.trans h)
    change (probe n root).down = (probe n (wl (n,t))).down at hh
    rw [probe_root, probe_wl, if_pos rfl] at hh
    linarith

abbrev P := {r : ContinuousMap I W.{u} // r (0 : I) = root}
noncomputable abbrev Z := TopCat.of (P.{u} × F.{u})

noncomputable def ray (n : N.{u}) (s : I) : P.{u} := by
  refine ⟨⟨fun t => wl (n, s * t), wl.hom.continuous.comp (continuous_const.prodMk ?_)⟩, ?_⟩
  · exact (continuous_const.mul continuous_subtype_val).subtype_mk _
  · change wl (n, s * (0 : I)) = root
    rw [mul_zero, wl_zero]

noncomputable def stay : P.{u} := ⟨ContinuousMap.const I root, rfl⟩

lemma ray_zero (n : N.{u}) : ray n 0 = stay := by
  apply Subtype.ext
  ext t
  change wl (n, (0 : I) * t) = root
  rw [zero_mul, wl_zero]

lemma ray_cont (n : N.{u}) : Continuous (ray n) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact wl.hom.continuous.comp (continuous_const.prodMk
    (((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _))

noncomputable def baseHom : Cylinder Z.{u} ⟶ W.{u} :=
  TopCat.ofHom ⟨fun z => z.1.1.val z.2,
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).eval continuous_snd⟩

noncomputable def startHom : Z.{u} ⟶ M.{u} :=
  TopCat.ofHom ⟨fun z => mr z.2, mr.hom.continuous.comp continuous_snd⟩

lemma liftSquare : CommSq startHom.{u} (atZero Z.{u}) m.{u} baseHom.{u} := by
  constructor
  apply ConcreteCategory.hom_ext
  intro z
  change m (mr z.2) = z.1.val (0 : I)
  exact (m_mr z.2).trans z.1.property.symm

lemma label_fixed (l : Cylinder Z.{u} ⟶ M.{u}) (hl : atZero Z.{u} ≫ l = startHom) (z : Z.{u}) (t : I) :
    label (l (z,t)) = z.2 := by
  let k : I → F.{u} := fun s => label (l (z,s))
  have hc : Continuous k := label.hom.continuous.comp (l.hom.continuous.comp (continuous_const.prodMk continuous_id))
  have he : k t = k 0 := (isPreconnected_range hc).subsingleton ⟨t,rfl⟩ ⟨0,rfl⟩
  have hz : l (z, (0 : I)) = mr z.2 := ConcreteCategory.congr_hom hl z
  change label (l (z,t)) = label (l (z,(0 : I))) at he
  rw [he, hz, label_mr]

noncomputable def small (k : ℕ) : I := ⟨1 / ((k : ℝ) + 1), by
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2
    linarith [Nat.cast_nonneg (α := ℝ) k]⟩

lemma small_tendsto : Tendsto small atTop (𝓝 (0 : I)) := by
  apply tendsto_subtype_rng.mpr
  exact tendsto_one_div_add_atTop_nhds_zero_nat

lemma notFib : ¬ IsHurewiczFibration m.{u} := by
  intro hf
  let _ : HasLiftingProperty (atZero Z.{u}) m.{u} := hf Z
  let l : Cylinder Z.{u} ⟶ M.{u} := liftSquare.lift
  have hl : atZero Z.{u} ≫ l = startHom := liftSquare.fac_left
  have hr : l ≫ m = baseHom := liftSquare.fac_right
  let y₀ : F.{u} := fun _ => ⟨0⟩
  let D : Z.{u} → ℝ := fun z => (meter (l (z,(1 : I)))).down
  have hc : Continuous D := continuous_uliftDown.comp (meter.hom.continuous.comp
    (l.hom.continuous.comp (continuous_id.prodMk continuous_const)))
  have hz : D (stay,y₀) < 1 := by
    have h₁ : label (l ((stay,y₀),(1 : I))) = y₀ := label_fixed l hl (stay,y₀) 1
    rcases joint (atZero X.{u}) f.{u} (l ((stay,y₀),(1 : I))) with ⟨⟨⟨n,y⟩,t⟩, he⟩ | ⟨y,he⟩
    · change ml ((n,y),t) = l ((stay,y₀),(1 : I)) at he
      rw [← he, label_ml] at h₁
      change (meter (l ((stay,y₀),(1 : I)))).down < 1
      rw [← he, meter_ml, h₁]
      simp [y₀]
    · change mr y = l ((stay,y₀),(1 : I)) at he
      change (meter (l ((stay,y₀),(1 : I)))).down < 1
      rw [← he, meter_mr]
      norm_num
  have hh : {z : P.{u} × F.{u} | D z < 1} ∈ 𝓝 (stay,y₀) :=
    (isOpen_lt hc continuous_const).mem_nhds hz
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hh
  rw [nhds_pi] at hV
  obtain ⟨J,hJ,T,hT,hTV⟩ := Filter.mem_pi.mp hV
  obtain ⟨n,hn⟩ := hJ.exists_notMem
  have ht : Tendsto (fun k => ray (⟨n⟩ : N.{u}) (small k)) atTop (𝓝 stay) := by
    rw [← ray_zero (⟨n⟩ : N.{u})]
    exact ((ray_cont (⟨n⟩ : N.{u})).tendsto 0).comp small_tendsto
  obtain ⟨k,hk⟩ := (ht.eventually (show ∀ᶠ r in 𝓝 stay, r ∈ U from hU)).exists
  let y : F.{u} := Function.update y₀ n ⟨k + 1⟩
  have hy : y ∈ V := by
    apply hTV
    intro j hj
    have hjn : j ≠ n := fun e => hn (e ▸ hj)
    simpa [y, Function.update_of_ne hjn] using (mem_of_mem_nhds (hT j))
  have hlt : D (ray (⟨n⟩ : N.{u}) (small k),y) < 1 := hUV ⟨hk,hy⟩
  let z : Z.{u} := (ray (⟨n⟩ : N.{u}) (small k),y)
  have hproj : m (l (z,(1 : I))) = wl ((⟨n⟩ : N.{u}),small k) := by
    have h := ConcreteCategory.congr_hom hr (z,(1 : I))
    change m (l (z,(1 : I))) = wl ((⟨n⟩ : N.{u}),small k * 1) at h
    simpa only [mul_one] using h
  have hp : 0 < (small k : ℝ) := by change 0 < 1 / ((k : ℝ) + 1); positivity
  have he := forced (l (z,(1 : I))) (⟨n⟩ : N.{u}) (small k) hp hproj
  rw [label_fixed l hl z 1] at he
  change D z = (1 / ((k : ℝ) + 1)) * ((y n).down : ℝ) at he
  have hyn : y n = ⟨k + 1⟩ := Function.update_self _ _ _
  rw [hyn] at he
  simp only [Nat.cast_add, Nat.cast_one] at he
  have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hkpos] at he
  change D z < 1 at hlt
  linarith

end OMA.MC

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_39615.main) := by
  intro h
  exact OMA.MC.notFib (h _ _ _ _ _ _ _ _ OMA.MC.pull (OMA.MC.fibFst _ _) OMA.MC.fibConst)