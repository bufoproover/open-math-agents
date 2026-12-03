import OMAStatements.S_mo_328311

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
namespace OMA.Mo328311
universe u

abbrev G := Lex (ℕ → ℤ)
abbrev K := HahnSeries G (ULift.{u} ℚ)
noncomputable abbrev v := HahnSeries.addVal G (ULift.{u} ℚ)

noncomputable def R : Subring K.{u} where
  carrier := {x | 0 ≤ v x}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy := (le_min hx hy).trans (v.map_add _ _)
  mul_mem' {x y} hx hy := by
    change 0 ≤ v (x * y)
    rw [v.map_mul]
    exact add_nonneg hx hy
  neg_mem' {x} hx := by simpa only [Set.mem_ofPred_eq, v.map_neg] using hx

abbrev e (i : ℕ) : G := toLex (fun j => if j = i then 1 else 0)

lemma en_apply (i j m : ℕ) : ofLex (m • e i) j = if j = i then (m : ℤ) else 0 := by
  change (m • (fun j : ℕ => if j = i then (1 : ℤ) else 0)) j = _
  by_cases h : j = i <;> simp [Pi.smul_apply, h]

lemma e_pos (i : ℕ) : 0 < e i := by
  refine ⟨i, fun j hj => ?_, ?_⟩
  · change (0 : ℤ) = if j = i then 1 else 0
    simp [ne_of_lt hj]
  · change (0 : ℤ) < if i = i then 1 else 0
    simp

noncomputable def t (i : ℕ) : R.{u} := ⟨HahnSeries.single (e i) 1, by
  change 0 ≤ v.{u} (HahnSeries.single (e i) 1)
  rw [HahnSeries.addVal_apply, HahnSeries.orderTop_single one_ne_zero]
  exact WithTop.coe_le_coe.mpr (e_pos i).le⟩

lemma vt (i : ℕ) : v (t.{u} i : K) = (e i : WithTop G) := HahnSeries.orderTop_single one_ne_zero

lemma val_dvd {x y : R.{u}} (h : v (x : K) ≤ v (y : K)) : x ∣ y := by
  by_cases hy : (y : K) = 0
  · have : y = 0 := Subtype.ext hy
    simp [this]
  have hx : (x : K) ≠ 0 := by
    intro he
    have h' : v (y : K) = ⊤ := top_le_iff.mp (by simpa [he] using h)
    rw [HahnSeries.addVal_apply_of_ne hy] at h'
    exact WithTop.coe_ne_top h'
  have hi : v ((x : K) * ((x : K)⁻¹ * (y : K))) = v (y : K) := by
    rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  rw [v.map_mul, HahnSeries.addVal_apply_of_ne hx] at hi
  rw [HahnSeries.addVal_apply_of_ne hx, ← hi] at h
  have hn : 0 ≤ v ((x : K)⁻¹ * (y : K)) :=
    (WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp (by simpa only [add_zero] using h)
  exact ⟨⟨_, hn⟩, Subtype.ext (by
    change (y : K) = (x : K) * ((x : K)⁻¹ * (y : K))
    rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul])⟩

lemma vt_pow (i m : ℕ) : v (((t.{u} i)^m : R) : K) = ((m • e i : G) : WithTop G) := by
  rw [Subring.coe_pow, v.map_pow, vt, WithTop.coe_nsmul]

noncomputable def pIdeal (i : ℕ) : Ideal R.{u} where
  carrier := {x | ∀ m : ℕ, ((m • e i : G) : WithTop G) < v (x : K)}
  zero_mem' := by
    intro m
    rw [Subring.coe_zero, v.map_zero]
    exact WithTop.coe_lt_top _
  add_mem' {x y} hx hy m := (lt_min (hx m) (hy m)).trans_le (v.map_add _ _)
  smul_mem' a x hx m := by
    change _ < v ((a : K) * (x : K))
    rw [v.map_mul]
    exact (hx m).trans_le (le_add_of_nonneg_left a.property)

lemma prime_pIdeal (i : ℕ) : (pIdeal.{u} i).IsPrime := by
  classical
  refine ⟨?_, ?_⟩
  · intro h
    have hh : (1 : R) ∈ pIdeal.{u} i := by rw [h]; trivial
    have := hh 0
    simp at this
  · intro x y h
    by_contra hn
    push Not at hn
    change (¬ ∀ a : ℕ, ((a • e i : G) : WithTop G) < v (x : K)) ∧
      (¬ ∀ b : ℕ, ((b • e i : G) : WithTop G) < v (y : K)) at hn
    push Not at hn
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hn
    have h' := h (a+b)
    change (((a+b) • e i : G) : WithTop G) < v ((x : K) * (y : K)) at h'
    rw [v.map_mul, add_nsmul, WithTop.coe_add] at h'
    exact h'.not_ge (add_le_add ha hb)

lemma below_e {g : G} {k : ℕ} (hk : ∀ j < k, ofLex g j = 0) :
    g < (Int.toNat (ofLex g k) + 1) • e k := by
  let m := Int.toNat (ofLex g k) + 1
  refine ⟨k, fun j hj => ?_, ?_⟩
  · change ofLex g j = ofLex (m • e k : G) j
    rw [hk _ hj, en_apply, if_neg (ne_of_lt hj)]
  · change ofLex g k < ofLex (m • e k : G) k
    rw [en_apply, if_pos rfl]
    dsimp [m]
    omega

lemma above_e {g : G} {k : ℕ} (hk : ∀ j < k, ofLex g j = 0) (hp : 0 < ofLex g k) :
    e k < (2 : ℕ) • g := by
  refine ⟨k, fun j hj => ?_, ?_⟩
  · change (if j = k then (1 : ℤ) else 0) = (2 : ℕ) • ofLex g j
    simp [ne_of_lt hj, hk _ hj]
  · change (if k = k then (1 : ℤ) else 0) < (2 : ℕ) • ofLex g k
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    omega

lemma t_mem (i k : ℕ) : t.{u} k ∈ pIdeal i ↔ k < i := by
  change (∀ m : ℕ, ((m • e i : G) : WithTop G) < v (t.{u} k : K)) ↔ _
  rw [vt]
  simp only [WithTop.coe_lt_coe]
  have hk : ∀ j < k, ofLex (e k) j = 0 := by
    intro j h
    change (if j = k then (1 : ℤ) else 0) = 0
    simp [ne_of_lt h]
  constructor
  · intro h
    by_contra hn
    have hi : i ≤ k := by omega
    exact (h (Int.toNat (ofLex (e k) i) + 1)).asymm
      (below_e (fun j hj => hk j (lt_of_lt_of_le hj hi)))
  · intro h m
    refine ⟨k, fun j hj => ?_, ?_⟩
    · change ofLex (m • e i) j = ofLex (e k) j
      rw [en_apply, if_neg (by omega), hk _ hj]
    · change ofLex (m • e i) k < (if k = k then (1 : ℤ) else 0)
      rw [en_apply, if_neg (ne_of_lt h), if_pos rfl]
      norm_num

lemma rev_e {i j : ℕ} (h : i < j) : e j < e i := by
  refine ⟨i, fun k hk => ?_, ?_⟩
  · change (if k = j then (1 : ℤ) else 0) = (if k = i then 1 else 0)
    simp [ne_of_lt hk, ne_of_lt (hk.trans h)]
  · change (if i = j then (1 : ℤ) else 0) < (if i = i then 1 else 0)
    simp [ne_of_lt h]

lemma mem_comparison (x : R.{u}) : (∀ P : PrimeSpectrum R, x ∈ P.asIdeal) ∨
    (∀ P : PrimeSpectrum R, x ∉ P.asIdeal) ∨
    ∃ k, ∀ P : PrimeSpectrum R, x ∈ P.asIdeal ↔ t k ∈ P.asIdeal := by
  by_cases hx : x = 0
  · exact Or.inl (fun P => hx ▸ P.asIdeal.zero_mem)
  have hx' : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
  let g := (x : K).order
  have hv : v (x : K) = (g : WithTop G) := HahnSeries.addVal_apply_of_ne hx'
  have hg : 0 ≤ g := WithTop.coe_le_coe.mp (hv ▸ x.property)
  rcases hg.eq_or_lt with h | h
  · right; left
    intro P hp
    have hd : x ∣ (1 : R) := val_dvd (by rw [hv, ← h]; simp)
    exact P.isPrime.ne_top (P.asIdeal.eq_top_of_isUnit_mem (P.asIdeal.mem_of_dvd hd hp) isUnit_one)
  · right; right
    obtain ⟨k, hk, hp⟩ := h
    have hk' : ∀ j < k, ofLex g j = 0 := fun j hj => (hk j hj).symm
    refine ⟨k, fun P => ⟨?_, ?_⟩⟩
    · intro hxP
      have hd : x ∣ (t k) ^ (Int.toNat (ofLex g k) + 1) := val_dvd (by
        rw [hv, vt_pow]
        exact WithTop.coe_le_coe.mpr (below_e hk').le)
      exact P.isPrime.mem_of_pow_mem _ (P.asIdeal.mem_of_dvd hd hxP)
    · intro htP
      have hd : t k ∣ x ^ 2 := val_dvd (by
        rw [vt, Subring.coe_pow, v.map_pow, hv, ← WithTop.coe_nsmul]
        exact WithTop.coe_le_coe.mpr (above_e hk' hp).le)
      exact P.isPrime.mem_of_pow_mem _ (P.asIdeal.mem_of_dvd hd htP)

noncomputable def p (n : ℕ) : PrimeSpectrum R.{u} := ⟨pIdeal n, prime_pIdeal n⟩

lemma classify (P : PrimeSpectrum R.{u}) (hP : ∃ k, t k ∉ P.asIdeal) : ∃ n, p n = P := by
  classical
  let n := Nat.find hP
  have ht (k : ℕ) : t k ∈ P.asIdeal ↔ k < n := by
    refine ⟨fun h => ?_, fun h => Classical.not_not.mp (Nat.find_min hP h)⟩
    by_contra! hn
    have hd : t.{u} k ∣ t n := val_dvd (by
      rw [vt, vt]
      exact WithTop.coe_le_coe.mpr (hn.eq_or_lt.elim (fun h => h ▸ le_rfl) (fun h => (rev_e h).le)))
    exact Nat.find_spec hP (P.asIdeal.mem_of_dvd hd h)
  refine ⟨n, PrimeSpectrum.ext (Ideal.ext (fun x => ?_))⟩
  rcases mem_comparison x with h | h | ⟨k, hk⟩
  · exact iff_of_true (h _) (h _)
  · exact iff_of_false (h _) (h _)
  · exact (hk (p n)).trans ((t_mem n k).trans ((ht k).symm.trans (hk P).symm))

lemma p_le (i j : ℕ) : p.{u} i ≤ p j ↔ i ≤ j := by
  constructor
  · intro h
    by_contra! hn
    exact (Nat.lt_irrefl j) ((t_mem j j).mp (h ((t_mem i j).mpr hn)))
  · intro h x hx
    rcases mem_comparison x with ha | ha | ⟨k, hk⟩
    · exact ha _
    · exact (ha _ hx).elim
    · exact (hk (p j)).mpr ((t_mem j k).mpr (((t_mem i k).mp ((hk (p i)).mp hx)).trans_le h))

lemma both {U X Y : Scheme.{u}} (f : U ⟶ X) (g : U ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g]
    (x : X) (y : Y) : pushout.inl f g x = pushout.inr f g y ↔ ∃ a : U, f a = x ∧ g a = y := by
  have h := Scheme.IsLocallyDirected.ι_eq_ι_iff (span f g) (i := WalkingSpan.left)
    (j := WalkingSpan.right) (xi := x) (xj := y)
  refine h.trans ?_
  constructor
  · rintro ⟨k, fi, fj, z, hi, hj⟩
    cases k with
    | none =>
      have ei : fi = WalkingSpan.Hom.fst := Subsingleton.elim _ _
      have ej : fj = WalkingSpan.Hom.snd := Subsingleton.elim _ _
      subst fi
      subst fj
      exact ⟨z, hi, hj⟩
    | some i =>
      cases i
      · change WidePushoutShape.Hom (.some WalkingPair.left) (.some WalkingPair.right) at fj
        nomatch fj
      · change WidePushoutShape.Hom (.some WalkingPair.right) (.some WalkingPair.left) at fi
        nomatch fi
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨WalkingSpan.zero, WalkingSpan.Hom.fst, WalkingSpan.Hom.snd, a, rfl, rfl⟩

lemma cover {U X Y : Scheme.{u}} (f : U ⟶ X) (g : U ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g]
    (z : (pushout f g : Scheme.{u})) : (∃ x : X, pushout.inl f g x = z) ∨ (∃ y : Y, pushout.inr f g y = z) := by
  let C := Scheme.IsLocallyDirected.openCover (span f g)
  obtain ⟨i, x, hx⟩ := C.exists_eq z
  change ↥((span f g).obj i) at x
  have h : colimit.ι (span f g) i x = z := by
    have he := Scheme.IsLocallyDirected.openCover_f (span f g) i
    exact (congrArg (fun k : (span f g).obj i ⟶ (pushout f g : Scheme.{u}) => k x) he).symm.trans hx
  cases i with
  | none =>
    left
    refine ⟨f x, ?_⟩
    have w := colimit.w (span f g) WalkingSpan.Hom.fst
    exact (congrArg (fun k : U ⟶ (pushout f g : Scheme.{u}) => k x) w).trans h
  | some i =>
    cases i
    · exact Or.inl ⟨x, h⟩
    · exact Or.inr ⟨x, h⟩

lemma embL {U X Y : Scheme.{u}} (f : U ⟶ X) (g : U ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g] :
    IsOpenEmbedding (pushout.inl f g : X → (pushout f g : Scheme.{u})) := by
  have h : IsOpenImmersion (colimit.ι (span f g) WalkingSpan.left) := inferInstance
  exact (colimit.ι (span f g) WalkingSpan.left).isOpenEmbedding

lemma embR {U X Y : Scheme.{u}} (f : U ⟶ X) (g : U ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g] :
    IsOpenEmbedding (pushout.inr f g : Y → (pushout f g : Scheme.{u})) := by
  have h : IsOpenImmersion (colimit.ι (span f g) WalkingSpan.right) := inferInstance
  exact (colimit.ι (span f g) WalkingSpan.right).isOpenEmbedding

lemma range_comp_of_surj {A B C : Type*} (f : B → C) (g : A → B) (h : Function.Surjective g) :
    Set.range (fun x => f (g x)) = Set.range f := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨g a, rfl⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := h b
    exact ⟨a, rfl⟩

set_option maxHeartbeats 1000000 in
lemma charts {A : Type u} [CommRing A] (p : ℕ → PrimeSpectrum A) (t : ℕ → A)
    (pm : ∀ i k, t k ∈ (p i).asIdeal ↔ k < i)
    (pc : ∀ P : PrimeSpectrum A, (∃ k, t k ∉ P.asIdeal) → ∃ i, p i = P)
    (pl : ∀ i j, p i ≤ p j ↔ i ≤ j) (n : ℕ) :
    ∃ (X : Scheme.{u}) (l : ℕ → X) (r : Fin (n+2) → X),
      IsOpen (Set.range l) ∧ IsOpen (Set.range r) ∧
      (∀ x, x ∈ Set.range l ∨ x ∈ Set.range r) ∧
      (∀ i j, l i ⤳ l j ↔ i ≤ j) ∧ (∀ i j, r i ⤳ r j ↔ i ≤ j) ∧
      (∀ i j, l i = r j ↔ i = j.val ∧ i ≤ n) := by
  let S := Spec (CommRingCat.of A)
  let D (i : ℕ) : S.Opens := PrimeSpectrum.basicOpen (t i)
  have dmem (i : ℕ) (x : S) : x ∈ D i ↔ t i ∉ (x : PrimeSpectrum A).asIdeal := Iff.rfl
  have dp (i j : ℕ) : (p i : S) ∈ D j ↔ i ≤ j := by
    change t j ∉ (p i).asIdeal ↔ i ≤ j
    rw [pm]
    omega
  let W : S.Opens := ⨆ i, D i
  have wmem (x : S) : x ∈ W ↔ ∃ i, x ∈ D i := Opens.mem_iSup
  have dw : D n ≤ W := le_iSup D n
  have ds : D n ≤ D (n+1) := by
    intro x hx
    obtain ⟨i, hi⟩ := pc x ⟨n, (dmem _ _).mp hx⟩
    change ↥S at x
    have hi' : (p i : S) = x := hi
    rw [← hi'] at hx ⊢
    exact (dp _ _).mpr (((dp _ _).mp hx).trans (Nat.le_succ n))
  let f := S.homOfLE dw
  let g := S.homOfLE ds
  let X : Scheme.{u} := pushout f g
  let a (i : ℕ) : W.toScheme := ⟨p i, (wmem _).mpr ⟨i, (dp _ _).mpr le_rfl⟩⟩
  let b (j : Fin (n+2)) : (D (n+1)).toScheme := ⟨p j.val, (dp _ _).mpr (by have := j.isLt; omega)⟩
  have asurj : Function.Surjective a := by
    intro x
    obtain ⟨k, hk⟩ := (wmem x.1).mp x.2
    obtain ⟨i, hi⟩ := pc x.1 ⟨k, (dmem _ _).mp hk⟩
    exact ⟨i, Subtype.ext hi⟩
  have bsurj : Function.Surjective b := by
    intro x
    obtain ⟨i, hi⟩ := pc x.1 ⟨n+1, (dmem _ _).mp x.2⟩
    have hx : (p i : S) ∈ D (n+1) := hi.symm ▸ x.2
    have h := (dp _ _).mp hx
    exact ⟨⟨i, by omega⟩, Subtype.ext hi⟩
  let l (i : ℕ) : X := pushout.inl f g (a i)
  let r (j : Fin (n+2)) : X := pushout.inr f g (b j)
  have el := embL f g
  have er := embR f g
  have rl : Set.range l = Set.range (pushout.inl f g : W.toScheme → X) := range_comp_of_surj _ _ asurj
  have rr : Set.range r = Set.range (pushout.inr f g : (D (n+1)).toScheme → X) := range_comp_of_surj _ _ bsurj
  refine ⟨X, l, r, by rw [rl]; exact el.isOpen_range, by rw [rr]; exact er.isOpen_range, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [rl, rr]
    exact cover f g x
  · intro i j
    have h := W.ι.isOpenEmbedding.isInducing.specializes_iff (x := a i) (y := a j)
    exact el.isInducing.specializes_iff.trans
      (h.symm.trans ((PrimeSpectrum.le_iff_specializes (p i) (p j)).symm.trans (pl i j)))
  · intro i j
    have h := (D (n+1)).ι.isOpenEmbedding.isInducing.specializes_iff (x := b i) (y := b j)
    exact er.isInducing.specializes_iff.trans
      (h.symm.trans ((PrimeSpectrum.le_iff_specializes (p i.val) (p j.val)).symm.trans (pl i.val j.val)))
  · intro i j
    apply (both f g (a i) (b j)).trans
    constructor
    · rintro ⟨z, hz, hz'⟩
      have eq1 : z.1 = (p i : S) := (Scheme.homOfLE_apply dw z).symm.trans (congrArg (fun x : W.toScheme => x.1) hz)
      have eq2 : z.1 = (p j.val : S) := (Scheme.homOfLE_apply ds z).symm.trans (congrArg (fun x : (D (n+1)).toScheme => x.1) hz')
      have eq : (p i : PrimeSpectrum A) = p j.val := eq1.symm.trans eq2
      exact ⟨le_antisymm ((pl _ _).mp eq.le) ((pl _ _).mp eq.ge), (dp _ _).mp (eq1 ▸ z.2)⟩
    · rintro ⟨hi, hn⟩
      let z : (D n).toScheme := ⟨p i, (dp _ _).mpr hn⟩
      exact ⟨z, Subtype.ext (Scheme.homOfLE_apply dw z),
        Subtype.ext ((Scheme.homOfLE_apply ds z).trans (congrArg p hi))⟩

lemma chain_height {X : Scheme.{u}} (l : ℕ → X)
    (hs : ∀ i j, l i ⤳ l j ↔ i ≤ j)
    (hr : ∀ k x, x ⤳ l k → ∃ i, l i = x)
    (k : ℕ) : Order.coheight (Specialization.toEquiv (l k)) = (k : ENat) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have key : ∀ (y : Specialization X), Specialization.toEquiv (l k) < y →
        ∃ i < k, y = Specialization.toEquiv (l i) := by
      intro y h
      obtain ⟨x, rfl⟩ := Specialization.toEquiv.surjective y
      obtain ⟨i, rfl⟩ := hr k x h.le
      exact ⟨i, lt_of_le_of_ne ((hs i k).mp h.le) (fun e => h.ne (by rw [e])), rfl⟩
    apply le_antisymm
    · rw [Order.coheight_le_coe_iff]
      intro y hy
      obtain ⟨i, hi, rfl⟩ := key y hy
      simpa [ih i hi] using hi
    · cases k with
      | zero => exact bot_le
      | succ k =>
        by_contra! h
        have hl : Specialization.toEquiv (l (k+1)) < Specialization.toEquiv (l k) :=
          lt_of_le_not_ge ((hs k (k+1)).mpr (by omega)) (fun hh => by have := (hs (k+1) k).mp hh; omega)
        have hk : Order.coheight (Specialization.toEquiv (l (k+1))) ≤ (k : ENat) :=
          ENat.lt_natCast_add_one_iff.mp (by simpa using h)
        have hh := (Order.coheight_le_coe_iff.mp hk) _ hl
        rw [ih k (by omega)] at hh
        exact lt_irrefl _ hh

lemma closed_of_specializes {X : Scheme.{u}} {z : X} (h : ∀ x : X, z ⤳ x → x = z) :
    IsClosed ({z} : Set X) := by
  rw [← closure_eq_iff_isClosed]
  exact Set.Subset.antisymm (fun x hx => Set.mem_singleton_iff.mpr (h x (specializes_iff_mem_closure.mpr hx))) subset_closure

lemma generic_irred {X : Scheme.{u}} (z : X) (h : ∀ x : X, z ⤳ x) : IrreducibleSpace X := by
  have hg : IsGenericPoint z (Set.univ : Set X) := by
    show closure ({z} : Set X) = Set.univ
    exact Set.eq_univ_of_forall (fun x => specializes_iff_mem_closure.mp (h x))
  exact (irreducibleSpace_def X).mpr hg.isIrreducible

lemma fork (n : ℕ) {X : Scheme.{u}} (l : ℕ → X) (r : Fin (n+2) → X)
    (ol : IsOpen (Set.range l)) (or : IsOpen (Set.range r))
    (cv : ∀ x, x ∈ Set.range l ∨ x ∈ Set.range r)
    (ls : ∀ i j, l i ⤳ l j ↔ i ≤ j)
    (rs : ∀ i j, r i ⤳ r j ↔ i ≤ j)
    (lr : ∀ i j, l i = r j ↔ i = j.val ∧ i ≤ n) :
    IrreducibleSpace X ∧
      (∀ x : X, Order.coheight (Specialization.toEquiv x) ≤ (n : ENat) →
        ∃ z : X, z ∈ closure ({x} : Set X) ∧ IsClosed ({z} : Set X)) ∧
      (∃ x : X, Order.coheight (Specialization.toEquiv x) = ((n + 1 : ℕ) : ENat) ∧
        ¬ (∃ z : X, z ∈ closure ({x} : Set X) ∧ IsClosed ({z} : Set X))) := by
  let last : Fin (n+2) := ⟨n+1, by omega⟩
  have lc (i : ℕ) : Order.coheight (Specialization.toEquiv (l i)) = (i : ENat) :=
    chain_height l ls (fun k x hx => hx.mem_open ol ⟨k, rfl⟩) i
  have lastL : r last ∉ Set.range l := by
    rintro ⟨i, hi⟩
    have hh := (lr i last).mp hi
    change i = n+1 ∧ i ≤ n at hh
    omega
  have nextR : l (n+1) ∉ Set.range r := by
    rintro ⟨i, hi⟩
    have hh := ((lr _ _).mp hi.symm).2
    omega
  have cl : IsClosed ({r last} : Set X) := by
    apply closed_of_specializes
    intro x hx
    rcases cv x with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact (lastL (hx.mem_open ol ⟨i, rfl⟩)).elim
    · have h := (rs last j).mp hx
      have he : last = j := Fin.ext (by
        change n+1 ≤ j.val at h
        have := j.isLt
        change n+1 = j.val
        omega)
      rw [he]
  have rz (j : Fin (n+2)) : r j ⤳ r last := (rs _ _).mpr (by
    change j.val ≤ n+1
    have := j.isLt
    omega)
  refine ⟨generic_irred (l 0) ?_, ?_, ⟨l (n+1), lc _, ?_⟩⟩
  · intro x
    rcases cv x with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact (ls _ _).mpr (Nat.zero_le _)
    · rw [(lr 0 0).mpr ⟨rfl, Nat.zero_le _⟩]
      exact (rs _ _).mpr (Fin.zero_le _)
  · intro x hx
    refine ⟨r last, specializes_iff_mem_closure.mp ?_, cl⟩
    rcases cv x with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [lc] at hx
      have hi : i ≤ n := by exact_mod_cast hx
      let j : Fin (n+2) := ⟨i, by omega⟩
      rw [(lr i j).mpr ⟨rfl, hi⟩]
      exact rz j
    · exact rz j
  · rintro ⟨z, hz, hcl⟩
    have hs := specializes_iff_mem_closure.mpr hz
    rcases cv z with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · have hmem := specializes_iff_mem_closure.mp ((ls i (i+1)).mpr (by omega))
      rw [hcl.closure_eq] at hmem
      have he : l (i+1) = l i := Set.mem_singleton_iff.mp hmem
      have hsp : l (i+1) ⤳ l i := he ▸ specializes_rfl
      have := (ls _ _).mp hsp
      omega
    · exact nextR (hs.mem_open or ⟨j, rfl⟩)

end OMA.Mo328311

open OMA.Mo328311 in
theorem OMA.solution : type_of% @OMA.S_mo_328311.main := by
  intro n
  obtain ⟨X, l, r, ol, or, cv, ls, rs, lr⟩ := charts p t t_mem classify p_le n
  exact ⟨X, fork n l r ol or cv ls rs lr⟩
