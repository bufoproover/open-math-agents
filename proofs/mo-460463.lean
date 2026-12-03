import OMAStatements.S_mo_460463

open OMA.S_mo_460463 Set Filter

namespace OMA.MO460463

lemma root_norm {n : ℕ} [NeZero n] (a : ↥(rootsOfUnity n ℂ)) : ‖(a.val : ℂ)‖ = 1 :=
  Complex.norm_eq_one_of_mem_rootsOfUnity a.property

lemma chord_eqn {a b z : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hz : z ∈ segment ℝ a b) : z + a*b*(starRingEnd ℂ) z = a+b := by
  have hA : a * (starRingEnd ℂ) a = 1 := by simp [Complex.mul_conj', ha]
  have hB : b * (starRingEnd ℂ) b = 1 := by simp [Complex.mul_conj', hb]
  rcases hz with ⟨r, s, hr, hs, hrs, rfl⟩
  rw [Complex.real_smul, Complex.real_smul, map_add, map_mul, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal]
  calc
    _ = (r : ℂ)*a + (s : ℂ)*b + ((r : ℂ)*b*(a*(starRingEnd ℂ) a) + (s : ℂ)*a*(b*(starRingEnd ℂ) b)) := by ring
    _ = ((r : ℂ) + (s : ℂ)) * (a+b) := by rw [hA,hB]; ring
    _ = a+b := by rw [← Complex.ofReal_add, hrs, Complex.ofReal_one, one_mul]

lemma chord_unique {a b c d : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (h : segment ℝ a b ≠ segment ℝ c d) :
    (segment ℝ a b ∩ segment ℝ c d).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have h1 := chord_eqn ha hb hx.1
  have h2 := chord_eqn hc hd hx.2
  have h3 := chord_eqn ha hb hy.1
  have h4 := chord_eqn hc hd hy.2
  have hab : a*b = c*d := by
    have hmul : (a*b-c*d)*((starRingEnd ℂ) x-(starRingEnd ℂ) y) = 0 := by
      linear_combination h1 - h2 - h3 + h4
    rcases mul_eq_zero.mp hmul with e | e
    · exact sub_eq_zero.mp e
    · apply (hxy _).elim
      simpa only [Complex.conj_conj] using congrArg (starRingEnd ℂ) (sub_eq_zero.mp e)
  have hs : a+b = c+d := by linear_combination -h1 + h2 + (starRingEnd ℂ) x * hab
  have hc' : (c-a)*(c-b) = 0 := by linear_combination hab - c*hs
  rcases mul_eq_zero.mp hc' with e | e
  · have ec := sub_eq_zero.mp e
    have ed : d = b := by linear_combination -hs - ec
    exact h (by rw [ec, ed])
  · have ec := sub_eq_zero.mp e
    have ed : d = a := by linear_combination -hs - ec
    exact h (by rw [ec, ed, segment_symm])

lemma figures_finite (n : FigureIndex) : (stringSegments n).Finite := by
  classical
  have : NeZero n.val := ⟨by have := n.property; omega⟩
  let f : ↥(rootsOfUnity n.val ℂ) × ↥(rootsOfUnity n.val ℂ) → Set ℂ :=
    fun p => segment ℝ (p.1.val : ℂ) (p.2.val : ℂ)
  have hf : stringSegments n = range f := by
    ext s
    constructor
    · rintro ⟨a,b,rfl⟩
      exact ⟨(a,b),rfl⟩
    · rintro ⟨⟨a,b⟩,rfl⟩
      exact ⟨a,b,rfl⟩
  rw [hf]
  exact finite_range f

lemma points_finite (n : FigureIndex) : (intersectionPoints n).Finite := by
  classical
  have : NeZero n.val := ⟨by have := n.property; omega⟩
  let F (p : stringSegments n × stringSegments n) : Set Disk :=
    {z | p.1.val ≠ p.2.val ∧ z.val ∈ p.1.val ∧ z.val ∈ p.2.val}
  have := (figures_finite n).to_subtype
  have hF (p : stringSegments n × stringSegments n) : (F p).Finite := by
    apply Set.Subsingleton.finite
    rcases p with ⟨⟨s, a,b,rfl⟩,⟨t,c,d,rfl⟩⟩
    intro x hx y hy
    exact Subtype.ext (chord_unique (root_norm a) (root_norm b) (root_norm c)
      (root_norm d) hx.1 ⟨hx.2.1,hx.2.2⟩ ⟨hy.2.1,hy.2.2⟩)
  have h := finite_iUnion hF
  apply h.subset
  rintro z ⟨s,hs,t,ht,hst,hzs,hzt⟩
  exact mem_iUnion.mpr ⟨(⟨s,hs⟩,⟨t,ht⟩),hst,hzs,hzt⟩

def rootDisk {n : ℕ} [NeZero n] (a : ↥(rootsOfUnity n ℂ)) : Disk :=
  ⟨(a.val : ℂ), by simp [Metric.mem_closedBall, dist_zero_right, root_norm a]⟩

lemma disk_inj {n : ℕ} [NeZero n] : Function.Injective (rootDisk (n := n)) := by
  intro a b h
  exact Subtype.ext (Units.ext (congrArg Subtype.val h))

def figure (n : RatioIndex) : FigureIndex := ⟨n.val, by have := n.property; omega⟩

lemma points_lower (n : RatioIndex) : n.val ≤ (intersectionPoints (figure n)).ncard := by
  have : NeZero n.val := ⟨by have := n.property; omega⟩
  have := (points_finite (figure n)).to_subtype
  have exists_other (a : ↥(rootsOfUnity n.val ℂ)) : ∃ b : ↥(rootsOfUnity n.val ℂ), b ≠ a := by
    by_contra! h
    have : Subsingleton (↥(rootsOfUnity n.val ℂ)) := ⟨fun x y => (h x).trans (h y).symm⟩
    have hh := Nat.card_of_subsingleton a
    rw [Complex.card_rootsOfUnity] at hh
    have := n.property
    omega
  have inside (a : ↥(rootsOfUnity n.val ℂ)) : rootDisk a ∈ intersectionPoints (figure n) := by
    obtain ⟨b,hb⟩ := exists_other a
    refine ⟨_, ⟨a,a,rfl⟩, _, ⟨a,b,rfl⟩, ?_, left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
    intro h
    have hh : (b.val : ℂ) ∈ segment ℝ (a.val : ℂ) (a.val : ℂ) := h.symm ▸ right_mem_segment ℝ (a.val : ℂ) (b.val : ℂ)
    rw [segment_same, mem_singleton_iff] at hh
    exact hb (Subtype.ext (Units.ext hh))
  let f (a : ↥(rootsOfUnity n.val ℂ)) : intersectionPoints (figure n) := ⟨rootDisk a, inside a⟩
  have hc := Nat.card_le_card_of_injective f (fun _ _ h => disk_inj (congrArg Subtype.val h))
  rwa [Complex.card_rootsOfUnity, Nat.card_coe_set_eq] at hc

lemma root_dvd {n m : ℕ} (h : n ∣ m) {a : ℂˣ} (ha : a ∈ rootsOfUnity n ℂ) : a ∈ rootsOfUnity m ℂ := by
  obtain ⟨k,rfl⟩ := h
  rw [mem_rootsOfUnity] at ha ⊢
  rw [pow_mul, ha, one_pow]

lemma points_mono {n m : FigureIndex} (h : n.val ∣ m.val) :
    intersectionPoints n ⊆ intersectionPoints m := by
  have hs : stringSegments n ⊆ stringSegments m := by
    rintro s ⟨a,b,rfl⟩
    exact ⟨⟨a.val,root_dvd h a.property⟩,⟨b.val,root_dvd h b.property⟩,rfl⟩
  rintro z ⟨s,hs',t,ht,hst,hzs,hzt⟩
  exact ⟨s,hs hs',t,hs ht,hst,hzs,hzt⟩

def rotate {n : ℕ} [NeZero n] (a : ↥(rootsOfUnity n ℂ)) (z : Disk) : Disk :=
  ⟨(a.val : ℂ) * z.val, by
    have hz := z.property
    rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
    simpa [norm_mul, root_norm a] using hz⟩

lemma rotate_cont {n : ℕ} [NeZero n] (a : ↥(rootsOfUnity n ℂ)) : Continuous (rotate a) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

lemma rotate_inj {n : ℕ} [NeZero n] (a : ↥(rootsOfUnity n ℂ)) : Function.Injective (rotate a) := by
  intro x y h
  apply Subtype.ext
  exact mul_left_cancel₀ a.val.ne_zero (congrArg Subtype.val h)

lemma rotate_root_inj {n : ℕ} [NeZero n] {z : Disk} (hz : z.val ≠ 0) :
    Function.Injective (fun a : ↥(rootsOfUnity n ℂ) => rotate a z) := by
  intro a b h
  exact Subtype.ext (Units.ext (mul_right_cancel₀ hz (congrArg Subtype.val h)))

lemma rotate_points {n : ℕ} [NeZero n] (a : ↥(rootsOfUnity n ℂ)) {m : FigureIndex}
    (hd : n ∣ m.val) : MapsTo (rotate a) (intersectionPoints m) (intersectionPoints m) := by
  let f : ℂ →ᵃ[ℝ] ℂ := (Algebra.lmul ℝ ℂ (a.val : ℂ)).toAffineMap
  have hf : Function.Injective f := fun _ _ h => mul_left_cancel₀ a.val.ne_zero h
  have hseg {s : Set ℂ} (hs : s ∈ stringSegments m) : f '' s ∈ stringSegments m := by
    rcases hs with ⟨b,c,rfl⟩
    let aa : ↥(rootsOfUnity m.val ℂ) := ⟨a.val,root_dvd hd a.property⟩
    exact ⟨aa*b, aa*c, image_segment ℝ f _ _⟩
  rintro z ⟨s,hs,t,ht,hst,hzs,hzt⟩
  exact ⟨_,hseg hs,_,hseg ht,fun h => hst (hf.image_injective h),⟨z.val,hzs,rfl⟩,⟨z.val,hzt,rfl⟩⟩

lemma rot_bound (n : ℕ) [NeZero n] {z : Disk} (hz : z.val ≠ 0) :
    ∃ U : Set Disk, IsOpen U ∧ z ∈ U ∧ ∀ m : FigureIndex, n ∣ m.val →
      n * (intersectionPoints m ∩ U).ncard ≤ (intersectionPoints m).ncard := by
  let R := ↥(rootsOfUnity n ℂ)
  let g : R → Disk := fun a => rotate a z
  obtain ⟨V,hV,hdis⟩ := (finite_range g).t2_separation
  let U : Set Disk := ⋂ a : R, rotate a ⁻¹' (V (g a))
  refine ⟨U,isOpen_iInter_of_finite (fun a => (hV (g a)).2.preimage (rotate_cont a)),
    mem_iInter.mpr (fun a => (hV (g a)).1),?_⟩
  intro m hd
  have := (points_finite m).to_subtype
  let C := intersectionPoints m ∩ U
  let F (p : R × C) : intersectionPoints m :=
    ⟨rotate p.1 p.2.val,rotate_points p.1 hd p.2.property.1⟩
  have hF : Function.Injective F := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have hxy : rotate a x.val = rotate b y.val := congrArg Subtype.val h
    have hax : rotate a x.val ∈ V (g a) := mem_iInter.mp x.property.2 a
    have hby : rotate b y.val ∈ V (g b) := mem_iInter.mp y.property.2 b
    have hab : a = b := by
      apply rotate_root_inj hz
      by_contra hh
      exact Set.disjoint_left.mp (hdis (mem_range_self a) (mem_range_self b) hh) hax (hxy ▸ hby)
    subst b
    have he : x = y := Subtype.ext (rotate_inj a hxy)
    subst y
    rfl
  have hc := Nat.card_le_card_of_injective F hF
  rwa [Nat.card_prod, Complex.card_rootsOfUnity, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hc

section
variable {X : Type} (A : ℕ → Set X)

noncomputable def density (n : ℕ) (U : Set X) : ℝ :=
  ((A n ∩ U).ncard : ℝ) / ((A n).ncard : ℝ)

lemma den_mono (af : ∀ n, (A n).Finite) (n : ℕ) {U V : Set X} (h : U ⊆ V) :
    density A n U ≤ density A n V := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast ncard_le_ncard (fun _ hx => ⟨hx.1,h hx.2⟩ : A n ∩ U ⊆ A n ∩ V) ((af n).inter_of_left V)

lemma den_union (n : ℕ) (U V : Set X) :
    density A n (U ∪ V) ≤ density A n U + density A n V := by
  simp only [density, ← add_div, inter_union_distrib_left]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (ncard_union_le (A n ∩ U) (A n ∩ V))

lemma den_diff (n : ℕ) (F : Set X) (hf : F.Finite) (h : 4 * F.ncard ≤ (A n).ncard)
    (hp : 0 < (A n).ncard) : (3 : ℝ) / 4 ≤ density A n (A n \ F) := by
  have hle := ncard_le_ncard_sdiff_add_ncard (A n) F hf
  have hn : 3 * (A n).ncard ≤ 4 * (A n \ F).ncard := by omega
  have hR : (3 : ℝ) * (A n).ncard ≤ 4 * ((A n \ F).ncard : ℝ) := by exact_mod_cast hn
  unfold density
  rw [inter_eq_right.mpr sdiff_subset]
  apply (le_div_iff₀ (by exact_mod_cast hp)).mpr
  linarith

variable [TopologicalSpace X]

lemma finite_neighborhoods (z : X)
    (small : ∀ x ≠ z, ∀ e : ℝ, 0 < e → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ᶠ n in atTop, density A n U ≤ e)
    {F : Set X} (hf : F.Finite) (hz : z ∉ F) {e : ℝ} (he : 0 < e) :
    ∃ U : Set X, IsOpen U ∧ F ⊆ U ∧ ∀ᶠ n in atTop, density A n U ≤ e := by
  induction F, hf using Set.Finite.induction_on generalizing e with
  | empty =>
    refine ⟨∅, isOpen_empty, empty_subset _, Eventually.of_forall (fun n => ?_)⟩
    simpa [density] using he.le
  | @insert x F hx hf ih =>
    obtain ⟨U,ho,hm,hu⟩ := small x (fun h => hz (h ▸ mem_insert x F)) (e/2) (by linarith)
    obtain ⟨V,hvo,hvm,hv⟩ := ih (fun h => hz (mem_insert_of_mem x h)) (e := e/2) (by linarith)
    refine ⟨U ∪ V, ho.union hvo, insert_subset_iff.mpr ⟨Or.inl hm, hvm.trans subset_union_right⟩, ?_⟩
    filter_upwards [hu,hv] with n hn hn'
    linarith [den_union A n U V]

structure Stage where
  stop : ℕ
  area : Set X
  opened : IsOpen area
  low : density A stop area ≤ 1/4
  small : ∃ b : ℝ, b < 1/4 ∧ ∀ᶠ n in atTop, density A n area ≤ b

variable [T1Space X]

lemma step (af : ∀ n, (A n).Finite) (large : ∀ n, n + 1 ≤ (A n).ncard)
    (z : X) (small : ∀ x ≠ z, ∀ e : ℝ, 0 < e → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ᶠ n in atTop, density A n U ≤ e) (s : Stage A) :
    ∃ t : Stage A, s.stop < t.stop ∧ s.area ⊆ t.area ∧
      A s.stop ∩ t.area ⊆ s.area ∧
      ∃ k, s.stop ≤ k ∧ (3 : ℝ)/4 ≤ density A k t.area := by
  let F := A s.stop ∪ {z}
  have hf : F.Finite := (af s.stop).union (finite_singleton z)
  let k := max s.stop (4 * F.ncard)
  have hk : s.stop ≤ k := le_max_left _ _
  have hk' : 4 * F.ncard ≤ (A k).ncard := (le_max_right s.stop _).trans (by have := large k; omega)
  obtain ⟨b,hb,hs⟩ := s.small
  let e := ((1 : ℝ)/4 - b)/2
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨V,hVo,hVm,hVs⟩ := finite_neighborhoods A z small
    ((af k).subset (sdiff_subset : A k \ F ⊆ A k)) (fun h => h.2 (Or.inr rfl)) he
  let W := V \ F
  have hW : IsOpen W := hVo.sdiff hf.isClosed
  let T := s.area ∪ W
  have hT : ∀ᶠ n in atTop, density A n T ≤ b + e := by
    filter_upwards [hs,hVs] with n h1 h2
    have h3 := (den_mono A af n (sdiff_subset : W ⊆ V)).trans h2
    linarith [den_union A n s.area W]
  obtain ⟨m,hm,hm'⟩ := (hT.and (eventually_gt_atTop k)).exists
  have hbe : b + e < 1/4 := by dsimp [e]; linarith
  refine ⟨⟨m,T,s.opened.union hW,hm.trans hbe.le,⟨b+e,hbe,hT⟩⟩,hk.trans_lt hm',subset_union_left,?_,k,hk,?_⟩
  · rintro x ⟨hx, hx'⟩
    exact hx'.elim id (fun h => (h.2 (Or.inl hx)).elim)
  · have hsub : A k \ F ⊆ T := fun x hx => Or.inr ⟨hVm hx,hx.2⟩
    exact (den_diff A k F hf hk' (by have := large k; omega)).trans (den_mono A af k hsub)

lemma construct (af : ∀ n, (A n).Finite) (am : Monotone A) (large : ∀ n, n + 1 ≤ (A n).ncard)
    (z : X) (small : ∀ x ≠ z, ∀ e : ℝ, 0 < e → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ᶠ n in atTop, density A n U ≤ e) :
    ∃ U : Set X, IsOpen U ∧ ¬ ∃ L : ℝ, Tendsto (fun n => density A n U) atTop (nhds L) := by
  classical
  choose next hn hsub hkeep hhigh using step A af large z small
  let start : Stage A := ⟨0,∅,isOpen_empty,by simp [density],0,by norm_num,by simp [density]⟩
  let S : ℕ → Stage A := fun i => Nat.rec start (fun _ => next) i
  have hrec (i : ℕ) : S (i+1) = next (S i) := rfl
  have hstop : StrictMono (fun i => (S i).stop) := strictMono_nat_of_lt_succ (fun i => by
    change (S i).stop < (S (i+1)).stop
    rw [hrec]
    exact hn (S i))
  have harea : Monotone (fun i => (S i).area) := monotone_nat_of_le_succ (fun i => by
    change (S i).area ⊆ (S (i+1)).area
    rw [hrec]
    exact hsub (S i))
  have stab (i j : ℕ) (hij : i ≤ j) : A (S i).stop ∩ (S j).area ⊆ (S i).area := by
    induction j, hij using Nat.le_induction with
    | base => exact inter_subset_right
    | succ j hij ih =>
      intro x hx
      apply ih
      refine ⟨hx.1,?_⟩
      apply hkeep (S j)
      exact ⟨am (hstop.monotone hij) hx.1,by simpa only [← hrec j] using hx.2⟩
  let U := ⋃ i, (S i).area
  refine ⟨U, isOpen_iUnion (fun i => (S i).opened), ?_⟩
  have hlo (i : ℕ) : density A (S i).stop U ≤ 1/4 := by
    have hi : A (S i).stop ∩ U ⊆ A (S i).stop ∩ (S i).area := by
      rintro x ⟨hx,hxu⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp hxu
      exact ⟨hx,(le_total j i).elim (fun h => harea h hj) (fun h => stab i j h ⟨hx,hj⟩)⟩
    apply le_trans _ (S i).low
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast ncard_le_ncard hi ((af _).inter_of_left _)
  have hhi (i : ℕ) : ∃ k ≥ i, (3 : ℝ)/4 ≤ density A k U := by
    obtain ⟨k,hk,hk'⟩ := hhigh (S i)
    refine ⟨k, (hstop.id_le i).trans hk, hk'.trans (den_mono A af k ?_)⟩
    rw [← hrec]
    exact subset_iUnion (fun j => (S j).area) (i+1)
  rintro ⟨L,hL⟩
  have ev := (Metric.tendsto_nhds.mp hL) (1/8) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ev
  obtain ⟨k,hk,hkl⟩ := hhi N
  have h1 := hN _ (hstop.id_le N)
  have h2 := hN _ hk
  rw [Real.dist_eq, abs_lt] at h1 h2
  linarith [hlo N, h1.1, h2.2]

end

def idx (m : ℕ) : RatioIndex := ⟨2^(m+1), Nat.le_pow (Nat.succ_pos m)⟩

lemma idx_gt (m : ℕ) : m < (idx m).val :=
  (Nat.lt_succ_self m).trans (Nat.lt_pow_self (by decide : 1 < (2 : ℕ)))

lemma idx_dvd {m n : ℕ} (h : m ≤ n) : (idx m).val ∣ (idx n).val :=
  Nat.pow_dvd_pow 2 (Nat.succ_le_succ h)

lemma idx_cofinal : Tendsto idx atTop atTop := by
  refine tendsto_atTop.2 (fun j => eventually_atTop.2 ⟨j.val, ?_⟩)
  intro n hn
  change j.val ≤ (idx n).val
  exact hn.trans (idx_gt n).le

def pointSets (m : ℕ) : Set Disk := intersectionPoints (figure (idx m))

def origin : Disk := ⟨0, by simp⟩

lemma small_sets (x : Disk) (hx : x ≠ origin) (e : ℝ) (he : 0 < e) :
    ∃ U : Set Disk, IsOpen U ∧ x ∈ U ∧ ∀ᶠ n in atTop, density pointSets n U ≤ e := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
  let q := (idx k).val
  have hq : k + 1 ≤ q := idx_gt k
  have hqR : (k : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hε : 1 / (q : ℝ) ≤ e :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hqR).trans hk.le
  have : NeZero q := ⟨by omega⟩
  obtain ⟨U,ho,hm,hu⟩ := rot_bound q (z := x) (fun h => hx (Subtype.ext h))
  refine ⟨U,ho,hm,eventually_atTop.2 ⟨k,?_⟩⟩
  intro n hn
  have hnat : q * (pointSets n ∩ U).ncard ≤ (pointSets n).ncard :=
    hu (figure (idx n)) (idx_dvd hn)
  have hR : (q : ℝ) * ((pointSets n ∩ U).ncard : ℝ) ≤ (pointSets n).ncard := by exact_mod_cast hnat
  have hp : (0 : ℝ) < (pointSets n).ncard := by
    exact_mod_cast (idx_gt n).trans_le (points_lower (idx n)) |>.pos
  apply le_trans _ hε
  unfold density
  apply (div_le_div_iff₀ hp hqpos).mpr
  nlinarith

end OMA.MO460463

theorem OMA.solution : type_of% @OMA.S_mo_460463.main := by
  open OMA.MO460463 in
  intro h
  obtain ⟨U,ho,hU⟩ := construct pointSets (fun n => points_finite (figure (idx n)))
    (fun _ _ hmn => points_mono (idx_dvd hmn))
    (fun n => (idx_gt n).trans_le (points_lower (idx n))) origin small_sets
  obtain ⟨L,hL⟩ := h U ho
  exact hU ⟨L,hL.comp idx_cofinal⟩
