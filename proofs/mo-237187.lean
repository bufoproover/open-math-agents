import OMAStatements.S_mo_237187

open OMA.S_mo_237187 Filter
open scoped BigOperators

namespace OMA237187

variable {G F : Type*} [CommGroup G] [Field F] [Algebra (MonoidAlgebra ℤ G) F]

@[simp] lemma gm_one : groupCoeff (F := F) (1 : G) = 1 := by
  rw [groupCoeff, ← MonoidAlgebra.one_def, map_one]

@[simp] lemma gm_mul (g h : G) : groupCoeff (F := F) (g * h) = groupCoeff g * groupCoeff h := by
  rw [groupCoeff, groupCoeff, groupCoeff, ← map_mul, MonoidAlgebra.single_mul_single, one_mul]

lemma gm_ne (g : G) : groupCoeff (F := F) g ≠ 0 := by
  intro hz
  have h : groupCoeff (F := F) g * groupCoeff g⁻¹ = 1 := by rw [← gm_mul, mul_inv_cancel, gm_one]
  simp [hz] at h

@[simp] lemma gm_div (g h : G) : groupCoeff (F := F) (g / h) = groupCoeff g / groupCoeff h := by
  apply (eq_div_iff (gm_ne h)).2
  rw [← gm_mul, div_mul_cancel]

abbrev Mono (G : Type*) (F : Type*) [CommGroup G] [Field F] [Algebra (MonoidAlgebra ℤ G) F] :=
  Set.range (groupCoeff (G := G) (F := F))

lemma zero_or_lift (x : F) (hx : x ≠ 0 → x ∈ Mono G F) :
    ∃ b : MonoidAlgebra ℤ G, algebraMap _ F b = x ∧
      (b = 0 ∨ ∃ g, b = MonoidAlgebra.single g 1) := by
  by_cases hz : x = 0
  · exact ⟨0, by simp [hz], Or.inl rfl⟩
  · obtain ⟨g, rfl⟩ := hx hz
    exact ⟨_, rfl, Or.inr ⟨g, rfl⟩⟩

lemma single_color [IsFractionRing (MonoidAlgebra ℤ G) F] {r : ℕ} (x : Fin r → F) (y : F)
    (hx : ∀ i, x i ≠ 0 → x i ∈ Mono G F) (hy : y ≠ 0 → y ∈ Mono G F)
    (hs : ∑ i, x i = y) (i : Fin r) (hi : x i ≠ 0) : y = x i := by
  classical
  choose b hb hB using fun j => zero_or_lift (x j) (hx j)
  obtain ⟨c, hc, hC⟩ := zero_or_lift y hy
  have he : ∑ j, b j = c := by
    apply IsFractionRing.injective (MonoidAlgebra ℤ G) F
    simpa [hb, hc] using hs
  let aug : MonoidAlgebra ℤ G →+ ℤ :=
    (Finsupp.lsum ℤ (fun _ : G => LinearMap.id (R := ℤ) (M := ℤ))).toAddMonoidHom.comp
      (MonoidAlgebra.coeffAddEquiv (R := ℤ) (M := G)).toAddMonoidHom
  have ha (j : Fin r) : aug (b j) = if x j = 0 then 0 else 1 := by
    rcases hB j with hh | ⟨g, hh⟩
    · simp [hh, ← hb j]
    · rw [hh]
      have hne : x j ≠ 0 := by rw [← hb j, hh]; exact gm_ne g
      simp [aug, hne]
  have hca : aug c ≤ 1 := by rcases hC with hh | ⟨g, hh⟩ <;> simp [hh, aug]
  have hh := congrArg aug he
  rw [map_sum] at hh
  simp only [ha, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at hh
  have ho (k : Fin r) (hk : k ≠ i) : x k = 0 := by
    by_contra hkn
    have htwo : ({i,k} : Finset (Fin r)) ⊆ Finset.univ.filter (fun j => ¬ x j = 0) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> simp [hi, hkn]
    have hcard := Finset.card_le_card htwo
    simp [Ne.symm hk] at hcard
    omega
  exact hs.symm.trans (Finset.sum_eq_single i (fun k _ hk => ho k hk) (by simp))

lemma recurrence_of_q (f : PowerSeries F) (q : Polynomial F) (m : ℕ)
    (hq : q.degree = (m : WithBot ℕ)) (hc : ClearsDenominator f q) :
    ∃ a : Fin (m+1) → F, a 0 ≠ 0 ∧ ∃ B : ℕ,
      ∀ n ≥ B, ∑ j, a j * PowerSeries.coeff (n+j) f = 0 := by
  classical
  obtain ⟨p, hp⟩ := hc
  have hd : q.natDegree = m := Polynomial.natDegree_eq_of_degree_eq_some hq
  have hne : q ≠ 0 := by intro h; simp [h] at hq
  refine ⟨fun j => q.coeff (m-j), ?_, p.natDegree+1, ?_⟩
  · change q.coeff (m-0) ≠ 0
    rw [Nat.sub_zero, ← hd]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne
  intro n hn
  have hh := congrArg (PowerSeries.coeff (n+m)) hp
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
    Finset.Nat.antidiagonal_eq_map, Finset.sum_map] at hh
  simp only [Polynomial.coeff_coe] at hh
  change (∑ j ∈ Finset.range (n+m+1), q.coeff j * PowerSeries.coeff (n+m-j) f) = 0 at hh
  have he : (∑ j ∈ Finset.range (m+1), q.coeff j * PowerSeries.coeff (n+m-j) f) = 0 := by
    rw [Finset.sum_subset (Finset.range_mono (by omega : m+1 ≤ n+m+1))]
    · exact hh
    · intro j _ hj
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hj; omega), zero_mul]
  rw [← Fin.sum_univ_eq_sum_range] at he
  calc
    _ = ∑ j : Fin (m+1), q.coeff (Fin.rev j) * PowerSeries.coeff (n+m-(Fin.rev j : ℕ)) f := by
      apply Finset.sum_congr rfl
      intro j _
      have hj := j.isLt
      simp only [Fin.val_rev]
      have h : n + m - (m - (j : ℕ)) = n + j := by omega
      simp [h]
    _ = _ := (Equiv.sum_comp Fin.revPerm (fun j => q.coeff j * PowerSeries.coeff (n+m-(j : ℕ)) f)).trans he

lemma separator [IsFractionRing (MonoidAlgebra ℤ G) F] {I : Type*} [Fintype I] (a : I → F) :
    ∃ C : Finset F, ∀ (x : I → F) (P : I → Prop) [DecidablePred P],
      (∀ j, x j ≠ 0 → x j ∈ Mono G F) → (∑ j, a j * x j) = 0 →
      (∀ j k, P j → ¬ P k → x j ≠ 0 → x k ≠ 0 → x j / x k ∉ C) →
      (∑ j, a j * (if P j then x j else 0)) = 0 := by
  classical
  obtain ⟨u, hu⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (MonoidAlgebra ℤ G)) a
  choose b hb using hu
  simp only [Algebra.smul_def] at hb
  let D : Finset G := Finset.univ.biUnion fun j => (b j).coeff.support
  refine ⟨(D ×ˢ D).image (fun p => groupCoeff (F := F) (p.1 / p.2)), ?_⟩
  intro x P _ hx hsum hfar
  have hrepr (j : I) : ∃ g : G, x j ≠ 0 → groupCoeff (F := F) g = x j := by
    by_cases h : x j = 0
    · exact ⟨1, fun hn => (hn h).elim⟩
    · obtain ⟨g, hg⟩ := hx j h
      exact ⟨g, fun _ => hg⟩
  choose g hg using hrepr
  let Y (j : I) : MonoidAlgebra ℤ G := if x j = 0 then 0 else b j * MonoidAlgebra.single (g j) 1
  have hY (j : I) : algebraMap _ F (Y j) = algebraMap _ F (u : MonoidAlgebra ℤ G) * (a j * x j) := by
    by_cases hz : x j = 0
    · simp [Y, hz]
    · simp only [Y, if_neg hz, map_mul, hb, mul_assoc]
      rw [show algebraMap (MonoidAlgebra ℤ G) F (MonoidAlgebra.single (g j) 1) = x j from hg j hz]
  have hsumY : ∑ j, Y j = 0 := by
    apply IsFractionRing.injective (MonoidAlgebra ℤ G) F
    rw [map_sum, map_zero]
    simp [hY, ← Finset.mul_sum, hsum]
  have hdis (j k : I) (v : G) (hj : P j) (hk : ¬P k)
      (hjv : (Y j).coeff v ≠ 0) (hkv : (Y k).coeff v ≠ 0) : False := by
    have hjx : x j ≠ 0 := by intro h; simp [Y,h] at hjv
    have hkx : x k ≠ 0 := by intro h; simp [Y,h] at hkv
    have hin (l : I) (hl : x l ≠ 0) (hv : (Y l).coeff v ≠ 0) : v * (g l)⁻¹ ∈ D := by
      apply Finset.mem_biUnion.mpr
      exact ⟨l, Finset.mem_univ _, Finsupp.mem_support_iff.mpr (by
        simpa [Y, hl, MonoidAlgebra.coeff_mul_single_apply] using hv)⟩
    apply hfar j k hj hk hjx hkx
    apply Finset.mem_image.mpr
    refine ⟨(v*(g k)⁻¹,v*(g j)⁻¹), Finset.mem_product.mpr ⟨hin k hkx hkv, hin j hjx hjv⟩, ?_⟩
    rw [← hg j hjx, ← hg k hkx, ← gm_div]
    congr 1
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    calc
      _ = (v * v⁻¹) * (g j * (g k)⁻¹) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel, one_mul]
  have hpart : (∑ j, if P j then Y j else 0) = 0 := by
    ext v
    have he := congrArg (fun z : MonoidAlgebra ℤ G => z.coeff v) hsumY
    simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at he ⊢
    by_cases hex : ∃ j, P j ∧ (Y j).coeff v ≠ 0
    · obtain ⟨j, hj, hjv⟩ := hex
      rw [← he]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : P k
      · simp [hk]
      · have hkv : (Y k).coeff v = 0 := by by_contra hv; exact hdis j k v hj hk hjv hv
        simp [hk, hkv]
    · apply Finset.sum_eq_zero
      intro k _
      by_cases hk : P k
      · have hkv : (Y k).coeff v = 0 := by by_contra hv; exact hex ⟨k,hk,hv⟩
        simp [hk, hkv]
      · simp [hk]
  have he := congrArg (algebraMap (MonoidAlgebra ℤ G) F) hpart
  simp only [map_sum, map_zero] at he
  have he' : algebraMap (MonoidAlgebra ℤ G) F (u : MonoidAlgebra ℤ G) * (∑ j, a j * (if P j then x j else 0)) = 0 := by
    calc
      _ = ∑ j, algebraMap (MonoidAlgebra ℤ G) F (if P j then Y j else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : P j <;> simp [hj, hY]
      _ = 0 := he
  exact (mul_eq_zero.mp he').resolve_left (by
    intro hz
    have hh := IsFractionRing.injective (MonoidAlgebra ℤ G) F (hz.trans (map_zero _).symm)
    exact nonZeroDivisors.ne_zero u.property hh)

def Rec {m : ℕ} (a : Fin (m+1) → F) (z : ℕ → F) : Prop :=
  ∀ t : ℕ, ∑ j, a j * z (t+j) = 0

lemma rec_unique {m : ℕ} {a : Fin (m+1) → F} (ha : a 0 ≠ 0)
    {z w : ℕ → F} (hz : Rec a z) (hw : Rec a w)
    (hinit : ∀ j ≤ m, z j = w j) : ∀ j, z j = w j := by
  classical
  let S := Finset.univ.filter fun i => a i ≠ 0
  have hS : S.Nonempty := ⟨0, by simp [S, ha]⟩
  let l := S.max' hS
  have hl : a l ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hmax (i : Fin (m+1)) (hi : l < i) : a i = 0 := by
    by_contra he
    exact (not_le_of_gt hi) (S.le_max' i (by simp [S, he]))
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j ≤ m
    · exact hinit j hj
    have hlj : j - (l : ℕ) + l = j := by have := l.isLt; omega
    have hdiff : (∑ i, (a i * z (j-(l : ℕ)+i) - a i * w (j-(l : ℕ)+i))) = 0 := by
      rw [Finset.sum_sub_distrib, hz _, hw _, sub_zero]
    rw [Finset.sum_eq_single l ?_ (by simp), hlj, sub_eq_zero] at hdiff
    · exact mul_left_cancel₀ hl hdiff
    · intro i _ hin
      rcases lt_or_gt_of_ne hin with hi | hi
      · rw [ih _ (by have := Fin.lt_def.mp hi; omega), sub_self]
      · rw [hmax i hi, zero_mul, zero_mul, sub_self]

lemma rec_back {m : ℕ} {a : Fin (m+1) → F} (ha : a 0 ≠ 0)
    {z : ℕ → F} (hz : Rec a z) (s : Fin (m+1)) (hs : z s ≠ 0) (t : ℕ) :
    ∃ j : Fin (m+1), z (t+j) ≠ 0 := by
  classical
  by_contra! hall
  have hdown (t : ℕ) : (∀ j : Fin (m+1), z (t+j) = 0) → ∀ j : Fin (m+1), z j = 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      intro hh
      apply ih
      have hpos (i : Fin (m+1)) (hi : i ≠ 0) : z (t+i) = 0 := by
        have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext (by simpa using h))
        have h1 := i.isLt
        let k : Fin (m+1) := ⟨(i : ℕ)-1, by omega⟩
        have hk : t+1+(k : ℕ) = t+i := by dsimp [k]; omega
        simpa only [Nat.succ_eq_add_one, hk] using hh k
      have he := hz t
      rw [Finset.sum_eq_single (0 : Fin (m+1)) (fun i _ hi => by rw [hpos i hi, mul_zero]) (by simp)] at he
      have h0 := (mul_eq_zero.mp he).resolve_left ha
      intro i
      by_cases hi : i = 0
      · simpa [hi] using h0
      · exact hpos i hi
  exact hs (hdown t hall s)

def Scatter (z : ℕ → F) (m d : ℕ) (T : Finset F) (n : ℕ) (p : Fin d → Fin (m+1)) : Prop :=
  (∀ i, z (n+p i) ≠ 0) ∧ ∀ i j, i < j → z (n+p i) / z (n+p j) ∉ T

def Spread (z : ℕ → F) (m d : ℕ) : Prop :=
  ∀ (T : Finset F) (N : ℕ), ∃ n ≥ N, ∃ p, Scatter z m d T n p

lemma scatter_mono {z : ℕ → F} {m d : ℕ} {T V : Finset F} {n : ℕ}
    {p : Fin d → Fin (m+1)} (h : Scatter z m d T n p) (hsub : V ⊆ T) : Scatter z m d V n p :=
  ⟨h.1, fun i j hh hv => h.2 i j hh (hsub hv)⟩

lemma spread_ultra {z : ℕ → F} {m d : ℕ} (h : Spread z m d) :
    ∃ (p : Fin d → Fin (m+1)) (U : Ultrafilter ℕ),
      (∀ N : ℕ, ∀ᶠ n in (U : Filter ℕ), N ≤ n) ∧
      ∀ T : Finset F, ∀ᶠ n in (U : Filter ℕ), Scatter z m d T n p := by
  classical
  have hp : ∃ p : Fin d → Fin (m+1), ∀ (T : Finset F) (N : ℕ), ∃ n ≥ N, Scatter z m d T n p := by
    by_contra! hh
    choose T N hTN using hh
    obtain ⟨n, hn, p, hnp⟩ := h (Finset.univ.biUnion T) (Finset.univ.sup N)
    exact hTN p n ((Finset.le_sup (f := N) (Finset.mem_univ p)).trans hn)
      (scatter_mono hnp fun c hc => Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hc⟩)
  obtain ⟨p, hp⟩ := hp
  let W (T : Finset F) (N : ℕ) : Set ℕ := {n | N ≤ n ∧ Scatter z m d T n p}
  let D : FilterBasis ℕ := ⟨{s | ∃ T N, s = W T N}, ⟨W ∅ 0, ∅, 0, rfl⟩, by
    rintro x y ⟨T, N, rfl⟩ ⟨V, M, rfl⟩
    refine ⟨W (T ∪ V) (max N M), ⟨_, _, rfl⟩, ?_⟩
    intro n hn
    exact ⟨⟨(le_max_left N M).trans hn.1, scatter_mono hn.2 Finset.subset_union_left⟩,
      ⟨(le_max_right N M).trans hn.1, scatter_mono hn.2 Finset.subset_union_right⟩⟩⟩
  haveI : D.filter.NeBot := by
    refine ⟨fun hbot => ?_⟩
    have hh : ∅ ∈ D.filter := by simp [hbot]
    obtain ⟨s, hs, hs'⟩ := D.mem_filter_iff.mp hh
    obtain ⟨T, N, rfl⟩ := hs
    obtain ⟨n, hn, hsn⟩ := hp T N
    exact hs' (show n ∈ W T N from ⟨hn, hsn⟩)
  refine ⟨p, Ultrafilter.of D.filter, ?_, ?_⟩
  · intro N
    have hh : W ∅ N ∈ D.filter := D.mem_filter_of_mem ⟨_, _, rfl⟩
    have he : ∀ᶠ n in (Ultrafilter.of D.filter : Filter ℕ), N ≤ n ∧ Scatter z m d ∅ n p :=
      Ultrafilter.of_le D.filter hh
    exact he.mono fun _ hn => hn.1
  · intro T
    have hh : W T 0 ∈ D.filter := D.mem_filter_of_mem ⟨_, _, rfl⟩
    have he : ∀ᶠ n in (Ultrafilter.of D.filter : Filter ℕ), 0 ≤ n ∧ Scatter z m d T n p :=
      Ultrafilter.of_le D.filter hh
    exact he.mono fun _ hn => hn.2

def Near (U : Ultrafilter ℕ) (x y : ℕ → F) : Prop :=
  ∃ c : F, c ≠ 0 ∧ ∀ᶠ n in (U : Filter ℕ), x n = c * y n

lemma near_refl (U : Ultrafilter ℕ) (x : ℕ → F) : Near U x x :=
  ⟨1, one_ne_zero, Eventually.of_forall fun _ => (one_mul _).symm⟩
lemma near_symm {U : Ultrafilter ℕ} {x y : ℕ → F} (h : Near U x y) : Near U y x := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨c⁻¹, inv_ne_zero hc, he.mono fun n hn => ?_⟩
  rw [hn, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
lemma near_trans {U : Ultrafilter ℕ} {x y z : ℕ → F} (h : Near U x y) (hh : Near U y z) : Near U x z := by
  obtain ⟨c,hc,he⟩ := h
  obtain ⟨b,hb,he'⟩ := hh
  exact ⟨c*b, mul_ne_zero hc hb, (he.and he').mono fun n hn => by rw [hn.1, hn.2, mul_assoc]⟩
lemma near_far {U : Ultrafilter ℕ} {x y : ℕ → F} (h : ¬ Near U x y) (T : Finset F) :
    ∀ᶠ n in (U : Filter ℕ), x n ≠ 0 → y n ≠ 0 → x n / y n ∉ T := by
  have he (c : T) : ∀ᶠ n in (U : Filter ℕ), x n ≠ 0 → y n ≠ 0 → x n / y n ≠ (c : F) := by
    by_cases hc : (c : F) = 0
    · exact Eventually.of_forall fun n hx hy => by simp [hc, div_ne_zero hx hy]
    · exact (Ultrafilter.eventually_not.mpr (fun he => h ⟨c, hc, he⟩)).mono
        fun n hn _ hy he => hn ((div_eq_iff hy).mp he)
  exact (eventually_all.mpr he).mono fun n hn hx hy ht => hn ⟨_, ht⟩ hx hy rfl

lemma anchors_far {z : ℕ → F} {m d : ℕ} {p : Fin d → Fin (m+1)} {U : Ultrafilter ℕ}
    (h : ∀ T : Finset F, ∀ᶠ n in (U : Filter ℕ), Scatter z m d T n p)
    {i j : Fin d} (hij : i ≠ j) : ¬ Near U (fun n => z (n+p i)) (fun n => z (n+p j)) := by
  have hlt (i j : Fin d) (hh : i < j) : ¬ Near U (fun n => z (n+p i)) (fun n => z (n+p j)) := by
    rintro ⟨c, hc, he⟩
    obtain ⟨n, hn, heq⟩ := ((h {c}).and he).exists
    exact hn.2 i j hh (by simpa using (div_eq_iff (hn.1 j)).mpr heq)
  rcases lt_or_gt_of_ne hij with hh | hh
  · exact hlt i j hh
  · exact fun he => hlt j i hh (near_symm he)

lemma obstruct {z : ℕ → F} {m d : ℕ} {U : Ultrafilter ℕ}
    (hU : ∀ N : ℕ, ∀ᶠ n in (U : Filter ℕ), N ≤ n)
    {T : Finset F} {N : ℕ} (hbad : ∀ n ≥ N, ∀ p, ¬ Scatter z m (d+1) T n p)
    (t : ℕ) (j : Fin (m+1)) (p : Fin d → Fin (m+1))
    (hnj : ∀ᶠ n in (U : Filter ℕ), z (n+t+j) ≠ 0)
    (hnp : ∀ i, ∀ᶠ n in (U : Filter ℕ), z (n+t+p i) ≠ 0)
    (hfar : ∀ i k : Fin d, i ≠ k → ¬ Near U (fun n => z (n+t+p i)) (fun n => z (n+t+p k)))
    (hhead : ∀ i, ∀ᶠ n in (U : Filter ℕ), z (n+t+j) / z (n+t+p i) ∉ T) : False := by
  have he (i k : Fin d) : ∀ᶠ n in (U : Filter ℕ), i < k → z (n+t+p i) / z (n+t+p k) ∉ T := by
    by_cases h : i < k
    · exact ((near_far (hfar i k h.ne) T).and ((hnp i).and (hnp k))).mono fun n hn _ => hn.1 hn.2.1 hn.2.2
    · exact Eventually.of_forall fun _ hh => (h hh).elim
  obtain ⟨n, hn, hj, hp, hh, hf⟩ := ((hU N).and (hnj.and ((eventually_all.mpr hnp).and
    ((eventually_all.mpr hhead).and (eventually_all.mpr fun i => eventually_all.mpr (he i)))))).exists
  apply hbad (n+t) (by omega) (Fin.cons j p)
  constructor
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa using hj
    · simpa using hp k
  · intro i k
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k
    · simp
    · intro _
      simpa using hh k
    · simp
    · intro hik
      simpa using hf i k (by simpa using hik)

set_option maxHeartbeats 1500000 in
lemma extract {m d B N : ℕ} {a : Fin (m+1) → F} (ha : a 0 ≠ 0)
    (z : ℕ → F) (hz : ∀ j, z j ≠ 0 → z j ∈ Mono G F)
    (hr : ∀ n ≥ B, ∑ j, a j * z (n+j) = 0)
    {T : Finset F} (hbad : ∀ n ≥ N, ∀ p, ¬ Scatter z m (d+1) T n p)
    (p : Fin d → Fin (m+1)) (U : Ultrafilter ℕ)
    (hU : ∀ M : ℕ, ∀ᶠ n in (U : Filter ℕ), M ≤ n)
    (hpn : ∀ i, ∀ᶠ n in (U : Filter ℕ), z (n+p i) ≠ 0)
    (hpf : ∀ i k, i ≠ k → ¬ Near U (fun n => z (n+p i)) (fun n => z (n+p k)))
    (C : Finset F) (hsep : ∀ (x : Fin (m+1) → F) (P : Fin (m+1) → Prop) [DecidablePred P],
      (∀ j, x j ≠ 0 → x j ∈ Mono G F) → (∑ j, a j * x j) = 0 →
      (∀ j k, P j → ¬ P k → x j ≠ 0 → x k ≠ 0 → x j / x k ∉ C) →
      (∑ j, a j * (if P j then x j else 0)) = 0) :
    ∃ b : ℕ, ∃ u : Fin d → ℕ → F,
      (∀ j, ∑ i, u i j = z (b+j)) ∧
      (∀ i j, u i j ≠ 0 → u i j ∈ Mono G F) ∧
      ∀ i j k, Nat.dist j k ≤ m → u i j ≠ 0 → u i k ≠ 0 → u i j / u i k ∈ T := by
  classical
  let X (j : ℕ) (n : ℕ) := z (n+j)
  let A (i : Fin d) := X (p i)
  let P (i : Fin d) (j : ℕ) := Near U (X j) (A i)
  let c (i : Fin d) (j : ℕ) : F := if h : P i j then h.choose else 0
  have hc (i : Fin d) (j : ℕ) : c i j ≠ 0 ↔ P i j := by
    by_cases h : P i j
    · simp [c, h, h.choose_spec.1]
    · simp [c, h]
  have he (i : Fin d) (j : ℕ) (h : P i j) : ∀ᶠ n in (U : Filter ℕ), X j n = c i j * A i n := by
    simpa [c, h] using h.choose_spec.2
  have hnz (i : Fin d) (j : ℕ) (h : P i j) : ∀ᶠ n in (U : Filter ℕ), X j n ≠ 0 :=
    ((he i j h).and (hpn i)).mono fun n hn => hn.1 ▸ mul_ne_zero ((hc i j).mpr h) hn.2
  have hmono (i : Fin d) (j : ℕ) (h : c i j ≠ 0) : c i j ∈ Mono G F := by
    obtain ⟨n, h1, h2⟩ := ((he i j ((hc i j).mp h)).and (hpn i)).exists
    have h3 : X j n ≠ 0 := h1 ▸ mul_ne_zero h h2
    obtain ⟨x,hx⟩ := hz _ h3
    obtain ⟨y,hy⟩ := hz _ h2
    exact ⟨x/y, by rw [gm_div]; exact (div_eq_iff (by rwa [hy])).mpr (by rw [hx, hy]; exact h1)⟩
  have hfar (i k : Fin d) (j l : ℕ) (hik : i ≠ k) (hj : P i j) (hl : P k l) : ¬ Near U (X j) (X l) :=
    fun hh => hpf i k hik (near_trans (near_symm hj) (near_trans hh hl))
  have hdis (i k : Fin d) (j : ℕ) (hik : i ≠ k) (hj : P i j) : ¬ P k j :=
    fun hl => hfar i k j j hik hj hl (near_refl U (X j))
  have hcr (i : Fin d) : Rec a (c i) := by
    intro t
    have hf (j k : Fin (m+1)) : ∀ᶠ n in (U : Filter ℕ), P i (t+j) → ¬ P i (t+k) →
        X (t+j) n ≠ 0 → X (t+k) n ≠ 0 → X (t+j) n / X (t+k) n ∉ C := by
      by_cases hh : P i (t+j) ∧ ¬ P i (t+k)
      · exact (near_far (fun h => hh.2 (near_trans (near_symm h) hh.1)) C).mono fun _ hn _ _ => hn
      · exact Eventually.of_forall fun _ h1 h2 => (hh ⟨h1,h2⟩).elim
    have he' (j : Fin (m+1)) : ∀ᶠ n in (U : Filter ℕ),
        (if P i (t+j) then X (t+j) n else 0) = c i (t+j) * A i n := by
      by_cases h : P i (t+j)
      · simpa [h] using he i (t+j) h
      · exact Eventually.of_forall fun _ => by simp [c, h]
    obtain ⟨n, hn, hA, hfn, hcn⟩ := ((hU B).and ((hpn i).and
      ((eventually_all.mpr fun j => eventually_all.mpr (hf j)).and (eventually_all.mpr he')))).exists
    have hs := hsep (fun j => X (t+j) n) (fun j => P i (t+j)) (fun j => hz _)
      (by simpa only [X, Nat.add_assoc] using hr (n+t) (by omega)) hfn
    have hs' : (∑ j, a j * c i (t+j)) * A i n = 0 := by
      rw [Finset.sum_mul, ← hs]
      apply Finset.sum_congr rfl
      intro j _
      rw [hcn j, mul_assoc]
    exact (mul_eq_zero.mp hs').resolve_right hA
  have hcompact (i : Fin d) (j k : ℕ) (hjk : Nat.dist j k ≤ m)
      (hj : c i j ≠ 0) (hk : c i k ≠ 0) : c i j / c i k ∈ T := by
    by_contra hout
    let t := min j k
    have hd1 : t ≤ j := min_le_left _ _
    have hd2 : t ≤ k := min_le_right _ _
    have hd3 : j-t ≤ m ∧ k-t ≤ m := by
      unfold Nat.dist at hjk
      dsimp [t]
      omega
    let s : Fin (m+1) := ⟨j-t, by omega⟩
    have hs : t+(s : ℕ) = j := by dsimp [s]; omega
    have hreps (l : Fin d) : ∃ u : Fin (m+1), c l (t+u) ≠ 0 ∧ (l=i → t+u=k) := by
      by_cases h : l=i
      · subst l
        let u : Fin (m+1) := ⟨k-t, by omega⟩
        have hu : t+(u : ℕ)=k := by dsimp [u]; omega
        exact ⟨u, by rw [hu]; exact hk, fun _ => hu⟩
      · obtain ⟨u, hu⟩ := rec_back ha (hcr l) (p l) ((hc l _).mpr (near_refl U _)) t
        exact ⟨u, hu, fun h' => (h h').elim⟩
    choose v hv hvi using hreps
    have hP (l : Fin d) : P l (t+v l) := (hc l _).mp (hv l)
    have hJ : P i j := (hc i j).mp hj
    have head (l : Fin d) : ∀ᶠ n in (U : Filter ℕ), X j n / X (t+v l) n ∉ T := by
      by_cases h : i=l
      · subst l
        rw [hvi i rfl]
        exact ((he i j hJ).and ((he i k ((hc i k).mp hk)).and (hpn i))).mono fun n hn => by
          rw [hn.1, hn.2.1, mul_div_mul_right _ _ hn.2.2]
          exact hout
      · exact ((near_far (hfar i l _ _ h hJ (hP l)) T).and ((hnz i _ hJ).and (hnz l _ (hP l)))).mono
          fun _ hn => hn.1 hn.2.1 hn.2.2
    apply obstruct hU hbad t s v
    · simpa only [Nat.add_assoc, hs, X] using hnz i j hJ
    · intro l
      simpa only [X, Nat.add_assoc] using hnz l _ (hP l)
    · intro l l' hh
      simpa only [X, Nat.add_assoc] using hfar l l' _ _ hh (hP l) (hP l')
    · intro l
      simpa only [Nat.add_assoc, hs, X] using head l
  have hinit (j : Fin (m+1)) : ∀ᶠ n in (U : Filter ℕ), (∑ i, A i n * c i j) = X j n := by
    by_cases hh : ∃ i, P i j
    · obtain ⟨i, hi⟩ := hh
      refine (he i j hi).mono fun n hn => ?_
      rw [Finset.sum_eq_single i ?_ (by simp), hn, mul_comm]
      intro l _ hl
      have hzero : c l j = 0 := not_not.mp (fun hn => hdis i l j hl.symm hi ((hc l j).mp hn))
      rw [hzero, mul_zero]
    · have hj : ∀ᶠ n in (U : Filter ℕ), X j n = 0 := by
        have he' : ∀ᶠ n in (U : Filter ℕ), ¬ X j n ≠ 0 := Ultrafilter.eventually_not.mpr (by
          intro hne
          apply obstruct hU hbad 0 j p
          · simpa [X] using hne
          · simpa using hpn
          · simpa using hpf
          · intro i
            have hf := near_far (fun h => hh ⟨i,h⟩) T
            simpa [X, A] using (hf.and (hne.and (hpn i))).mono fun _ hn => hn.1 hn.2.1 hn.2.2)
        exact he'.mono fun _ hn => not_not.mp hn
      refine hj.mono fun n hn => ?_
      rw [hn]
      exact Finset.sum_eq_zero fun i _ => by
        have hzero : c i j = 0 := not_not.mp (fun h => hh ⟨i,(hc i j).mp h⟩)
        rw [hzero, mul_zero]
  obtain ⟨b, hb, hbn, hbi⟩ := ((hU B).and ((eventually_all.mpr hpn).and (eventually_all.mpr hinit))).exists
  let u (i : Fin d) (j : ℕ) := A i b * c i j
  have hru : Rec a (fun j => ∑ i, u i j) := by
    intro t
    simp only [u, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    simp only [mul_left_comm (a _), ← Finset.mul_sum, hcr i t, mul_zero]
  refine ⟨b, u, rec_unique ha hru (fun t => by simpa [Nat.add_assoc] using hr (b+t) (by omega))
    (fun j hj => hbi ⟨j, by omega⟩), ?_, ?_⟩
  · intro i j hh
    obtain ⟨x,hx⟩ := hz _ (hbn i)
    obtain ⟨y,hy⟩ := hmono i j (fun h => hh (by simp [u,h]))
    exact ⟨x*y, by rw [gm_mul, hx, hy]⟩
  · intro i j k hjk hj hk
    dsimp [u]
    rw [mul_div_mul_left _ _ (hbn i)]
    exact hcompact i j k hjk (fun h => hj (by simp [u,h])) (fun h => hk (by simp [u,h]))

lemma assemble {m d b : ℕ} (hd : 0 < d) (f : PowerSeries F) (hf : f ∈ Theta (G := G))
    (u : Fin d → ℕ → F) (hs : ∀ j, ∑ i, u i j = PowerSeries.coeff (b+j) f)
    (hu : ∀ i j, u i j ≠ 0 → u i j ∈ Mono G F)
    (T : Finset F) (ht : ∀ i j k, Nat.dist j k ≤ m → u i j ≠ 0 → u i k ≠ 0 → u i j / u i k ∈ T) :
    ∃ gs : Fin d → PowerSeries F, Admissible (G := G) m f gs := by
  classical
  let i0 : Fin d := ⟨0, hd⟩
  let v (i : Fin d) (j : ℕ) := if j < b then (if i = i0 then PowerSeries.coeff j f else 0) else u i (j-b)
  let gs (i : Fin d) := PowerSeries.mk (v i)
  have hv (i : Fin d) (j : ℕ) (h : v i j ≠ 0) : v i j ∈ Mono G F := by
    by_cases hb : j<b
    · by_cases hi : i=i0
      · simp only [v, if_pos hb, if_pos hi] at h ⊢
        exact hf j h
      · simp [v, hb, hi] at h
    · simp only [v, if_neg hb] at h ⊢
      exact hu _ _ h
  let W : Finset F := T ∪ (Finset.univ : Finset (Fin d × Fin (b+m+1) × Fin (b+m+1))).image
    (fun p => v p.1 p.2.1 / v p.1 p.2.2)
  let lift (x : F) : G := if hx : x ∈ Mono G F then hx.choose else 1
  refine ⟨gs, ?_, ?_, W.image lift, ?_⟩
  · apply PowerSeries.ext
    intro j
    simp only [map_sum, gs, PowerSeries.coeff_mk]
    by_cases hb : j<b
    · simp [v,hb]
    · simpa [v,hb, Nat.add_sub_of_le (Nat.le_of_not_gt hb)] using hs (j-b)
  · intro i j hj
    simpa only [gs, PowerSeries.coeff_mk] using hv i j (by simpa [gs] using hj)
  · intro i j k hjk hj hk
    simp only [gs, PowerSeries.coeff_mk] at hj hk ⊢
    have hW : v i j / v i k ∈ W := by
      by_cases hb : b ≤ j ∧ b ≤ k
      · apply Finset.mem_union_left
        simp only [v, if_neg (not_lt_of_ge hb.1), if_neg (not_lt_of_ge hb.2)] at hj hk ⊢
        apply ht _ _ _ ?_ hj hk
        simp only [Nat.dist] at hjk ⊢
        omega
      · have h1 : j < b+m+1 := by simp only [Nat.dist] at hjk; omega
        have h2 : k < b+m+1 := by simp only [Nat.dist] at hjk; omega
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, ⟨j,h1⟩, ⟨k,h2⟩), Finset.mem_univ _, rfl⟩)
    have hm : v i j / v i k ∈ Mono G F := by
      obtain ⟨g,hg⟩ := hv i j hj
      obtain ⟨h,hh⟩ := hv i k hk
      exact ⟨g/h, by rw [gm_div,hg,hh]⟩
    exact ⟨lift _, Finset.mem_image_of_mem _ hW, by dsimp only [lift]; rw [dif_pos hm]; exact hm.choose_spec⟩

lemma critical (P : ℕ → Prop) (h0 : P 0) (r : ℕ) (hr : ¬ P r) :
    ∃ d < r, P d ∧ ¬ P (d+1) := by
  classical
  induction r with
  | zero => exact (hr h0).elim
  | succ r ih =>
    by_cases hh : P r
    · exact ⟨r, by omega, hh, hr⟩
    · obtain ⟨d, hd, hP, hn⟩ := ih hh
      exact ⟨d, by omega, hP, hn⟩

set_option maxHeartbeats 500000 in
lemma positioned {m r : ℕ} (f : PowerSeries F) (fs : Fin r → PowerSeries F)
    (hs : ∑ i, fs i = f)
    (hcol : ∀ (j : ℕ) (i : Fin r), PowerSeries.coeff j (fs i) ≠ 0 →
      PowerSeries.coeff j f = PowerSeries.coeff j (fs i))
    (K : Finset G) (hK : ∀ (i : Fin r) (j k : ℕ), Nat.dist j k ≤ m →
      PowerSeries.coeff j (fs i) ≠ 0 → PowerSeries.coeff k (fs i) ≠ 0 →
      PowerSeries.coeff j (fs i) / PowerSeries.coeff k (fs i) ∈ Set.image (groupCoeff (F := F)) (K : Set G))
    (hsp : Spread (fun j => PowerSeries.coeff j f) m r)
    (S : Finset G) (N : ℕ) : ∃ n ≥ N,
      ∀ i i' : Fin r, i ≠ i' → ∀ j k : ℕ, j ∈ Set.Icc n (n+m) → k ∈ Set.Icc n (n+m) →
      PowerSeries.coeff j (fs i) ≠ 0 → PowerSeries.coeff k (fs i') ≠ 0 →
      PowerSeries.coeff j (fs i) / PowerSeries.coeff k (fs i') ∉ Set.image (groupCoeff (F := F)) (S : Set G) := by
  classical
  let z := fun j => PowerSeries.coeff j f
  let x := fun i j => PowerSeries.coeff j (fs i)
  let T0 : Finset F := (K.image groupCoeff) ∪ ((K ×ˢ S ×ˢ K).image fun p =>
    groupCoeff p.1 * groupCoeff p.2.1 * groupCoeff p.2.2)
  let T := T0 ∪ T0.image Inv.inv
  obtain ⟨n, hn, p, hp⟩ := hsp T N
  let a (i : Fin r) := n + (p i : ℕ)
  have hwin (i : Fin r) : a i ∈ Set.Icc n (n+m) := by
    have := (p i).isLt
    change n ≤ a i ∧ a i ≤ n+m
    dsimp [a]
    omega
  have hdist {j k : ℕ} (hj : j ∈ Set.Icc n (n+m)) (hk : k ∈ Set.Icc n (n+m)) : Nat.dist j k ≤ m := by
    rcases hj with ⟨hj1,hj2⟩
    rcases hk with ⟨hk1,hk2⟩
    unfold Nat.dist
    omega
  have hfar (i j : Fin r) (hij : i ≠ j) : z (a i) / z (a j) ∉ T0 := by
    intro hh
    rcases lt_or_gt_of_ne hij with h | h
    · exact hp.2 i j h (Finset.mem_union_left _ hh)
    · apply hp.2 j i h
      apply Finset.mem_union_right
      simpa only [inv_div] using Finset.mem_image_of_mem Inv.inv hh
  have hrep (i : Fin r) : ∃ c : Fin r, x c (a i) ≠ 0 := by
    by_contra! hh
    have he := congrArg (PowerSeries.coeff (a i)) hs
    rw [map_sum, Finset.sum_eq_zero (fun j _ => hh j)] at he
    exact hp.1 i he.symm
  choose c hc using hrep
  have hce (i : Fin r) : z (a i) = x (c i) (a i) := hcol _ _ (hc i)
  have hinj : Function.Injective c := by
    intro i j hh
    by_contra hij
    apply hfar i j hij
    rw [hce i, hce j, ← hh]
    obtain ⟨g,hg,he⟩ := hK (c i) _ _ (hdist (hwin i) (hwin j)) (hc i) (by rw [hh]; exact hc j)
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨g, hg, he⟩)
  have hsur : Function.Surjective c := Finite.surjective_of_injective hinj
  refine ⟨n, hn, ?_⟩
  intro i i' hne j k hj hk hjn hkn hh
  obtain ⟨s, hs', hse⟩ := hh
  obtain ⟨l, rfl⟩ := hsur i
  obtain ⟨l', rfl⟩ := hsur i'
  have hll : l ≠ l' := fun eq => hne (congrArg c eq)
  obtain ⟨g,hg,hge⟩ := hK (c l) _ _ (hdist (hwin l) hj) (hc l) hjn
  obtain ⟨h,hh,hhe⟩ := hK (c l') _ _ (hdist hk (hwin l')) hkn (hc l')
  apply hfar l l' hll
  apply Finset.mem_union_right
  refine Finset.mem_image.mpr ⟨(g,s,h), Finset.mem_product.mpr ⟨hg, Finset.mem_product.mpr ⟨hs',hh⟩⟩, ?_⟩
  rw [hce l, hce l']
  change groupCoeff g * groupCoeff s * groupCoeff h = x (c l) (a l) / x (c l') (a l')
  rw [hge, hse, hhe]
  dsimp [x]
  field_simp

end OMA237187

open OMA237187

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_237187.main := by
  classical
  intro G F _ _ _ ι _ hFR f hf _ q m hq hdeg r fs hAdm hmin S N
  letI := hFR
  by_cases hr : r ≤ 1
  · refine ⟨N, le_rfl, ?_⟩
    intro i i' hne
    exfalso
    apply hne
    apply Fin.ext
    have h1 := i.isLt
    have h2 := i'.isLt
    omega
  obtain ⟨hs, htheta, K, hK⟩ := hAdm
  let z := fun j => PowerSeries.coeff j f
  have hsp : Spread z m r := by
    by_contra hb
    have hzero : Spread z m 0 := by
      intro T n
      refine ⟨n, le_rfl, Fin.elim0, ?_⟩
      exact ⟨fun i => i.elim0, fun i => i.elim0⟩
    obtain ⟨d, hdr, hgood, hbad⟩ := critical (Spread z m) hzero r hb
    unfold Spread at hbad
    push Not at hbad
    obtain ⟨T, M, hbad⟩ := hbad
    obtain ⟨a, ha, B, hrec⟩ := recurrence_of_q f q m hdeg hq
    obtain ⟨C, hC⟩ := separator (G := G) a
    obtain ⟨p, U, hU, hp⟩ := spread_ultra hgood
    obtain ⟨b, u, hsum, hu, hut⟩ := extract (G := G) ha z (fun j => hf j) hrec hbad p U hU
      (fun i => (hp ∅).mono fun n hn => hn.1 i) (fun _ _ h => anchors_far hp h) C hC
    by_cases hd : d = 0
    · subst d
      have hz (j : ℕ) : (∑ i : Fin 1, (0 : F)) = PowerSeries.coeff (b+j) f := by
        simpa using hsum j
      obtain ⟨gs, hgs⟩ := assemble (m := m) (b := b) (d := 1) (by omega) f hf (fun _ _ => 0) hz
        (by simp) T (by simp)
      exact hr (hmin 1 gs hgs)
    · obtain ⟨gs, hgs⟩ := assemble (b := b) (by omega : 0 < d) f hf u hsum hu T hut
      exact (not_le_of_gt hdr) (hmin d gs hgs)
  apply positioned f fs hs ?_ K hK hsp S N
  intro j i hi
  apply single_color (G := G) (fun i => PowerSeries.coeff j (fs i)) (PowerSeries.coeff j f)
    (fun i => htheta i j) (hf j) ?_ i hi
  simpa only [map_sum] using congrArg (PowerSeries.coeff j) hs