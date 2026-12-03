import OMAStatements.S_mo_257327

open Set Filter Topology
namespace OMA.MO257327

universe u

lemma algebraic {G : Type u} [AddCommGroup G] (N : AddSubgroup G) (a : N →+ ℝ) :
    ∃ r : G →+ ℝ, ∀ n : N, r n = a n := by
  letI : DivisibleBy ℝ ℤ :=
    { div := fun x n => x / (n : ℝ)
      div_zero := by simp
      div_cancel := by
        intro n x hn
        rw [zsmul_eq_mul, mul_div_cancel₀]
        exact_mod_cast hn }
  have h := (Module.Baer.of_divisible ℝ).injective
  letI : Module.Injective ℤ (ULift.{u} ℝ) := Module.ulift_injective_of_injective ℤ h
  let E : ULift.{u} ℝ ≃ₗ[ℤ] ℝ := ULift.moduleEquiv
  let b : N →ₗ[ℤ] ULift.{u} ℝ := E.symm.toLinearMap.comp a.toIntLinearMap
  obtain ⟨r, hr⟩ := Module.Injective.extension_property ℤ (ULift.{u} ℝ) N G
    N.subtype.toIntLinearMap Subtype.val_injective b
  refine ⟨(E.toLinearMap.comp r).toAddMonoidHom, ?_⟩
  intro n
  exact congrArg ULift.down (LinearMap.congr_fun hr n)

-- A globally bounded additive defect can be removed by dyadic averaging.
lemma hyers {A : Type*} [AddCommGroup A] (f : A → ℝ) (C : ℝ)
    (hf : ∀ x y, |f (x + y) - f x - f y| ≤ C) :
    ∃ a : A →+ ℝ, ∀ x, |f x - a x| ≤ C := by
  let g (x : A) (n : ℕ) := f ((2^n : ℕ) • x) / (2^n : ℝ)
  have step (x : A) (n : ℕ) : dist (g x n) (g x (n+1)) ≤ C / 2 / 2^n := by
    rw [Real.dist_eq]
    have he := hf ((2^n : ℕ) • x) ((2^n : ℕ) • x)
    simp only [g, pow_succ, Nat.mul_comm _ 2, two_mul, add_nsmul]
    rw [show f ((2^n : ℕ) • x) / (2^n : ℝ) -
        f ((2^n : ℕ) • x + (2^n : ℕ) • x) / (2^n * 2 : ℝ) =
        -(f ((2^n : ℕ) • x + (2^n : ℕ) • x) - f ((2^n : ℕ) • x) - f ((2^n : ℕ) • x)) / (2 * 2^n) by field_simp; ring]
    rw [abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 2 * 2^n), ← div_div]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right he (by norm_num)) (by positivity)
  have lim (x : A) : ∃ r, Tendsto (g x) atTop (𝓝 r) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (step x))
  choose a ha using lim
  have add (x y : A) : a (x+y) = a x + a y := by
    have hlim := ((ha (x+y)).sub (ha x)).sub (ha y)
    have h0 : Tendsto (fun n => g (x+y) n - g x n - g y n) atTop (𝓝 0) := by
      have hbound : ∀ n, |g (x+y) n - g x n - g y n| ≤ C * (1/2 : ℝ)^n := by
        intro n
        simp only [g, nsmul_add, ← sub_div, abs_div, abs_of_pos (show (0:ℝ) < 2^n by positivity)]
        rw [div_pow, one_pow, mul_one_div]
        exact div_le_div_of_nonneg_right (hf _ _) (by positivity)
      have hz : Tendsto (fun n : ℕ => C * (1/2 : ℝ)^n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)).const_mul C
      exact squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hbound n) hz
    have := tendsto_nhds_unique hlim h0
    linarith
  refine ⟨{ toFun := a, map_zero' := ?_, map_add' := add }, ?_⟩
  · have := add 0 0
    simp only [zero_add] at this
    linarith
  · intro x
    simpa [g, Real.dist_eq] using dist_le_of_le_geometric_two_of_tendsto₀ (step x) (ha x)

def box (S : Finset ℕ) (d : ℝ) : Set (ℕ → ℝ) := {x | ∀ i ∈ S, |x i| < d}

lemma box_nhds (S : Finset ℕ) {d : ℝ} (hd : 0 < d) : box S d ∈ 𝓝 0 := by
  apply set_pi_mem_nhds (Finset.finite_toSet S) (s := fun _ => {x : ℝ | |x| < d})
  intro i hi
  simpa [Metric.ball, Real.dist_eq] using (Metric.ball_mem_nhds (0 : ℝ) hd)

lemma exists_box {U : Set (ℕ → ℝ)} (hU : U ∈ 𝓝 0) :
    ∃ S : Finset ℕ, ∃ d > 0, box S (3*d) ⊆ U := by
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨S, t, ht, hst⟩ := hU
  have h (i : ℕ) : ∃ e > 0, Metric.ball (0 : ℝ) e ⊆ t i := Metric.mem_nhds_iff.mp (ht i)
  choose e he hs using h
  let T := insert (1 : ℝ) (S.image e)
  have hT : T.Nonempty := ⟨1, Finset.mem_insert_self ..⟩
  let m := T.min' hT
  have hm : 0 < m := by
    have hm' := T.min'_mem hT
    simp only [T, Finset.mem_insert, Finset.mem_image] at hm'
    rcases hm' with h1 | ⟨i, _, hi⟩
    · change m = 1 at h1
      simp [h1]
    · change e i = m at hi
      rw [← hi]
      exact he i
  refine ⟨S, m/3, by positivity, fun x hx => hst ?_⟩
  intro i hi
  apply hs i
  have hle : m ≤ e i := T.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem e hi))
  have hx' := hx i hi
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
  linarith

lemma carry (x y : ℝ) :
    Int.fract x + Int.fract y - Int.fract (x+y) = 0 ∨
    Int.fract x + Int.fract y - Int.fract (x+y) = 1 := by
  obtain ⟨z, hz⟩ := Int.fract_add x y
  have h1 : (-2 : ℝ) < z := by
    linarith [Int.fract_nonneg (x+y), Int.fract_lt_one x, Int.fract_lt_one y]
  have h2 : (z : ℝ) < 1 := by
    linarith [Int.fract_lt_one (x+y), Int.fract_nonneg x, Int.fract_nonneg y]
  have h1' : -2 < z := by exact_mod_cast h1
  have h2' : z < 1 := by exact_mod_cast h2
  have hz' : z = 0 ∨ z = -1 := by omega
  rcases hz' with h | h
  · left
    rw [h, Int.cast_zero] at hz
    linarith
  · right
    rw [h, Int.cast_neg, Int.cast_one] at hz
    linarith

-- Reduce the constrained coordinates modulo d. The possible carries are finite.
lemma localHyers (f : (ℕ → ℝ) → ℝ) (S : Finset ℕ) (d C : ℝ) (hd : 0 < d)
    (hf : ∀ x ∈ box S (3*d), ∀ y ∈ box S (3*d), |f (x + y) - f x - f y| ≤ C) :
    ∃ a : (ℕ → ℝ) →+ ℝ, ∃ M : ℝ, ∀ x ∈ box S d, |f x - a x| ≤ M := by
  classical
  let R (x : ℕ → ℝ) (i : ℕ) := if i ∈ S then Int.fract (x i / d) * d else x i
  let bit (T : Finset ℕ) (i : ℕ) := if i ∈ T then d else 0
  let B := ∑ T ∈ S.powerset, |f (bit T)|
  have hb (v : ℕ → ℝ) (h1 : ∀ i ∈ S, v i = 0 ∨ v i = d) (h2 : ∀ i ∉ S, v i = 0) :
      v ∈ box S (3*d) ∧ |f v| ≤ B := by
    let T := S.filter fun i => v i = d
    have eq : v = bit T := by
      funext i
      by_cases hi : i ∈ S
      · rcases h1 i hi with hh | hh <;> simp [bit, T, hi, hh]
      · simp [bit, T, hi, h2 i hi]
    refine ⟨?_, ?_⟩
    · intro i hi
      rcases h1 i hi with hh | hh <;> rw [hh, abs_of_nonneg (by positivity)] <;> linarith
    · rw [eq]
      exact Finset.single_le_sum (fun j _ => abs_nonneg (f (bit j)))
        (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  have hR (x) : R x ∈ box S (3*d) := by
    intro i hi
    simp only [R, if_pos hi]
    rw [abs_of_nonneg (mul_nonneg (Int.fract_nonneg _) hd.le)]
    have := mul_lt_mul_of_pos_right (Int.fract_lt_one (x i / d)) hd
    linarith
  have hcarry (x y : ℕ → ℝ) : ∃ v : ℕ → ℝ, R x + R y = R (x+y) + v ∧
      v ∈ box S (3*d) ∧ |f v| ≤ B := by
    let v := R x + R y - R (x+y)
    refine ⟨v, by dsimp [v]; abel, ?_⟩
    apply hb
    · intro i hi
      change R x i + R y i - R (x+y) i = 0 ∨ R x i + R y i - R (x+y) i = d
      simp only [R, if_pos hi, Pi.add_apply, add_div, ← add_mul, ← sub_mul]
      rcases carry (x i / d) (y i / d) with h | h <;> simp [h]
    · intro i hi
      change R x i + R y i - R (x+y) i = 0
      simp [R, hi]
  obtain ⟨a, ha⟩ := hyers (fun x => f (R x)) (2*C+B) (by
    intro x y
    obtain ⟨v, hv, hvb, hvf⟩ := hcarry x y
    have h₁ := hf _ (hR x) _ (hR y)
    have h₂ := hf _ (hR (x+y)) _ hvb
    rw [← hv] at h₂
    apply abs_le.mpr
    rw [abs_le] at h₁ h₂ hvf
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, hvf.1, hvf.2])
  refine ⟨a, 3*C+2*B, ?_⟩
  intro x hx
  let v := R x - x
  have hv : R x = x + v := by dsimp [v]; abel
  obtain ⟨hvb, hvf⟩ := hb v (by
    intro i hi
    change R x i - x i = 0 ∨ R x i - x i = d
    simp only [R, if_pos hi, Int.fract, sub_mul, div_mul_cancel₀ _ hd.ne']
    have h := abs_lt.mp (hx i hi)
    by_cases hn : 0 ≤ x i
    · have he : ⌊x i / d⌋ = 0 := Int.floor_eq_zero_iff.mpr
        ⟨div_nonneg hn hd.le, (div_lt_iff₀ hd).mpr (by linarith)⟩
      simp [he]
    · have he : ⌊x i / d⌋ = -1 := Int.floor_eq_iff.mpr (by
        push_cast
        constructor
        · apply (le_div_iff₀ hd).mpr; linarith
        · simpa using (div_neg_of_neg_of_pos (lt_of_not_ge hn) hd))
      simp [he]) (by
    intro i hi
    change R x i - x i = 0
    simp [R, hi])
  have h1 := hf x (fun i hi => lt_of_lt_of_le (hx i hi) (by linarith)) v hvb
  rw [← hv] at h1
  have h2 : |f (R x) - a x| ≤ 2*C+B := ha x
  apply abs_le.mpr
  rw [abs_le] at h1 h2 hvf
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hvf.1, hvf.2]

lemma continuous_of_bounded {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (r : G →+ ℝ) {M : ℝ} (h : ∀ᶠ x in 𝓝 (0 : G), |r x| ≤ M) :
    Continuous r := by
  apply continuous_of_tendsto_nhds_zero r
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (M / ε))
  have hc : Tendsto (fun x : G => n • x) (𝓝 0) (𝓝 0) := by
    have hcn : Continuous (fun x : G => n • x) := continuous_id.nsmul n
    simpa [ContinuousAt, nsmul_zero] using hcn.continuousAt (x := (0 : G))
  filter_upwards [hc.eventually h] with x hx
  rw [map_nsmul, nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hx
  rw [Real.dist_eq, sub_zero]
  have hn' : M / ε < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hn0 : (0:ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  exact lt_of_not_ge fun hge => (not_lt_of_ge (le_trans (mul_le_mul_of_nonneg_left hge hn0.le) hx))
    (by simpa [mul_comm] using (div_lt_iff₀ hε).mp hn')

lemma triple {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    {W : Set G} (hW : W ∈ 𝓝 0) : ∃ U : Set G, IsOpen U ∧ 0 ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x+y-z ∈ W := by
  have c : Continuous (fun p : G × G × G => p.1 + p.2.1 - p.2.2) :=
    (continuous_fst.add (continuous_fst.comp continuous_snd)).sub (continuous_snd.comp continuous_snd)
  have h' : (fun p : G × G × G => p.1 + p.2.1 - p.2.2) ⁻¹' W ∈ 𝓝 ((0, 0, 0) : G × G × G) :=
    c.continuousAt.preimage_mem_nhds (by simpa using hW)
  rw [nhds_prod_eq, nhds_prod_eq, Filter.mem_prod_iff] at h'
  obtain ⟨A, hA, BC, hBC, hABC⟩ := h'
  obtain ⟨B, hB, C, hC, hsub⟩ := Filter.mem_prod_iff.mp hBC
  obtain ⟨U, hU, ho, hz⟩ := mem_nhds_iff.mp (inter_mem hA (inter_mem hB hC))
  refine ⟨U, ho, hz, fun x hx y hy z hz' => ?_⟩
  have hmem : (x,y,z) ∈ A ×ˢ BC := ⟨(hU hx).1, hsub ⟨(hU hy).2.1, (hU hz').2.2⟩⟩
  exact hABC hmem

lemma retraction {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (N : AddSubgroup G) (e : N ≃ₜ+ ℝ) (p : G →+ (ℕ → ℝ))
    (pc : Continuous p) (po : IsOpenMap p) (ps : Function.Surjective p)
    (hk : ∀ x, p x = 0 ↔ x ∈ N) :
    ∃ b : G →+ ℝ, Continuous b ∧ ∀ n : N, b n = e n := by
  classical
  obtain ⟨r, hr⟩ := algebraic N e.toAddMonoidHom
  change ∀ n : N, r n = e n at hr
  have hw : e ⁻¹' Metric.ball 0 1 ∈ 𝓝 (0 : N) :=
    e.continuous.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds (0:ℝ) one_pos)
  rw [nhds_subtype, Filter.mem_comap] at hw
  obtain ⟨W, hW, hWe⟩ := hw
  have hw' (x : G) (hx : x ∈ W) (hxN : x ∈ N) : |r x| ≤ 1 := by
    have he : e (⟨x, hxN⟩ : N) ∈ Metric.ball (0:ℝ) 1 := hWe hx
    rw [← hr ⟨x, hxN⟩, Metric.mem_ball, Real.dist_eq, sub_zero] at he
    exact he.le
  obtain ⟨U, hU, hU0, ht⟩ := triple hW
  have hpU : p '' U ∈ 𝓝 (0 : ℕ → ℝ) := (po _ hU).mem_nhds ⟨0, hU0, map_zero p⟩
  obtain ⟨S, D, hD, hS⟩ := exists_box hpU
  let d := D/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hsec (x : ℕ → ℝ) : ∃ y : G, p y = x ∧ (x ∈ p '' U → y ∈ U) := by
    by_cases hx : x ∈ p '' U
    · obtain ⟨y, hy, he⟩ := hx
      exact ⟨y, he, fun _ => hy⟩
    · obtain ⟨y, he⟩ := ps x
      exact ⟨y, he, fun hh => (hx hh).elim⟩
  choose s hs hsU using hsec
  have hsmall {x : ℕ → ℝ} (hx : x ∈ box S (3*d)) : s x ∈ U := hsU _ (hS (by
    intro i hi
    have h := hx i hi
    dsimp [d] at h
    linarith))
  obtain ⟨a, M, ha⟩ := localHyers (r ∘ s) S d 1 hd (by
    intro x hx y hy
    have hxy : x+y ∈ p '' U := hS (by
      intro i hi
      change |x i + y i| < 3*D
      have h₁ := hx i hi
      have h₂ := hy i hi
      dsimp [d] at h₁ h₂
      linarith [abs_add_le (x i) (y i)])
    have hm : p (s x + s y - s (x+y)) = 0 := by simp [hs]
    have he := hw' _ (ht _ (hsmall hx) _ (hsmall hy) _ (hsU _ hxy)) ((hk _).mp hm)
    simp only [map_sub, map_add] at he
    change |r (s (x+y)) - r (s x) - r (s y)| ≤ 1
    rw [show r (s (x+y)) - r (s x) - r (s y) = -(r (s x) + r (s y) - r (s (x+y))) by ring, abs_neg]
    exact he)
  let b := r - a.comp p
  refine ⟨b, continuous_of_bounded b (M := M+1) ?_, ?_⟩
  · have hV : p ⁻¹' box S d ∈ 𝓝 (0:G) :=
      pc.continuousAt.preimage_mem_nhds (by simpa using box_nhds S hd)
    filter_upwards [hU.mem_nhds hU0, hV] with x hx hx'
    have hx'' : p x ∈ box S d := hx'
    have hz : p (x+0-s (p x)) = 0 := by simp [hs]
    have he := hw' _ (ht _ hx _ hU0 _ (hsU _ ⟨x, hx, rfl⟩)) ((hk _).mp hz)
    have hb := ha (p x) hx''
    change |r (s (p x)) - a (p x)| ≤ M at hb
    simp only [add_zero, map_sub] at he
    change |r x - a (p x)| ≤ M+1
    rw [abs_le] at he hb ⊢
    constructor <;> linarith [he.1, he.2, hb.1, hb.2]
  · intro n
    change r n - a (p n) = e n
    rw [hr, (hk _).mpr n.property, map_zero, sub_zero]

lemma split {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (N : AddSubgroup G) (e : N ≃ₜ+ ℝ) (p : G →+ (ℕ → ℝ))
    (pc : Continuous p) (po : IsOpenMap p) (ps : Function.Surjective p)
    (hk : ∀ x, p x = 0 ↔ x ∈ N)
    (b : G →+ ℝ) (bc : Continuous b) (hb : ∀ n : N, b n = e n) :
    Nonempty (G ≃ₜ+ (ℝ × (ℕ → ℝ))) := by
  classical
  let i (t : ℝ) : G := e.symm t
  have ic : Continuous i := continuous_subtype_val.comp e.symm.continuous
  have bi (t) : b (i t) = t := (hb (e.symm t)).trans (e.apply_symm_apply t)
  have pi (t) : p (i t) = 0 := (hk _).mpr (e.symm t).property
  let F := b.prod p
  have Fs : Function.Surjective F := by
    intro y
    obtain ⟨x, hx⟩ := ps y.2
    refine ⟨x + i (y.1 - b x), Prod.ext ?_ ?_⟩
    · change b (x + i (y.1 - b x)) = y.1
      rw [map_add, bi]; abel
    · change p (x + i (y.1 - b x)) = y.2
      rw [map_add, pi, add_zero, hx]
  have Fi : Function.Injective F := by
    intro x y h
    have h1 : b x = b y := congrArg Prod.fst h
    have h2 : p x = p y := congrArg Prod.snd h
    have hn : x-y ∈ N := (hk _).mp (by simp [h2])
    have h0 : e (⟨x-y, hn⟩ : N) = e 0 := by rw [← hb, ← hb]; simp [h1]
    exact sub_eq_zero.mp (congrArg Subtype.val (e.injective h0))
  let A := AddEquiv.ofBijective F ⟨Fi, Fs⟩
  let s (v : ℕ → ℝ) := A.symm (0,v)
  have hid (x : G) : s (p x) = x - i (b x) := by
    apply Fi
    change A (A.symm (0,p x)) = F (x - i (b x))
    rw [A.apply_symm_apply]
    apply Prod.ext
    · change 0 = b (x - i (b x)); simp [bi]
    · change p x = p (x - i (b x)); simp [pi]
  have sc : Continuous s := (po.isQuotientMap pc ps).continuous_iff.mpr (by
    change Continuous (fun x : G => s (p x))
    simp only [hid]
    exact continuous_id.sub (ic.comp bc))
  have hi (v : ℝ × (ℕ → ℝ)) : A.symm v = i v.1 + s v.2 := by
    apply Fi
    change A (A.symm v) = F (i v.1 + s v.2)
    rw [A.apply_symm_apply, map_add]
    have hs : F (s v.2) = (0, v.2) := A.apply_symm_apply _
    rw [hs]
    apply Prod.ext
    · change v.1 = b (i v.1) + 0; simp [bi]
    · change v.2 = p (i v.1) + v.2; simp [pi]
  refine ⟨{ toAddEquiv := A, continuous_toFun := bc.prodMk pc, continuous_invFun := ?_ }⟩
  change Continuous (fun v => A.symm v)
  simp only [hi]
  exact (ic.comp continuous_fst).add (sc.comp continuous_snd)

lemma prepend : Nonempty ((ℝ × (ℕ → ℝ)) ≃ₜ+ (ℕ → ℝ)) := by
  let f (x : ℝ × (ℕ → ℝ)) : ℕ → ℝ := fun n => Nat.rec x.1 (fun k _ => x.2 k) n
  let g (x : ℕ → ℝ) : ℝ × (ℕ → ℝ) := (x 0, fun n => x (n+1))
  refine ⟨{ toFun := f
            invFun := g
            left_inv := fun _ => rfl
            right_inv := ?_
            map_add' := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }⟩
  · intro x
    funext n
    cases n <;> rfl
  · intro x y
    funext n
    cases n <;> rfl
  · apply continuous_pi
    intro n
    cases n with
    | zero => exact continuous_fst
    | succ n => exact (continuous_apply n).comp continuous_snd
  · exact (continuous_apply 0).prodMk (continuous_pi fun n => continuous_apply (n+1))

end OMA.MO257327

theorem OMA.solution : type_of% @OMA.S_mo_257327.main := by
  intro G _ _ _ _ N _ ⟨e⟩ ⟨q⟩
  let p : G →+ (ℕ → ℝ) := q.toAddEquiv.toAddMonoidHom.comp (QuotientAddGroup.mk' N)
  have pc : Continuous p := q.continuous.comp QuotientAddGroup.continuous_mk
  have po : IsOpenMap p := q.toHomeomorph.isOpenMap.comp QuotientAddGroup.isOpenMap_coe
  have ps : Function.Surjective p := q.surjective.comp (QuotientAddGroup.mk'_surjective N)
  have hk (x : G) : p x = 0 ↔ x ∈ N := by
    change q (QuotientAddGroup.mk x) = 0 ↔ _
    rw [show (0 : ℕ → ℝ) = q 0 from (map_zero q).symm, q.injective.eq_iff, QuotientAddGroup.eq_zero_iff]
  obtain ⟨b, bc, hb⟩ := OMA.MO257327.retraction N e p pc po ps hk
  obtain ⟨E⟩ := OMA.MO257327.split N e p pc po ps hk b bc hb
  obtain ⟨F⟩ := OMA.MO257327.prepend
  exact ⟨E.trans F⟩