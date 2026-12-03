import OMAStatements.S_mo_382396
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.LinearMap

open OMA.S_mo_382396
open scoped BigOperators

namespace OMA.Mo382396Aux

noncomputable abbrev c (x : Point) (i : Fin 8) : ℝ := WithLp.ofLp x i
noncomputable abbrev pt (a : Fin 8 → ℝ) : Point := WithLp.toLp 2 a
noncomputable abbrev bv (i : Fin 8) : Point := EuclideanSpace.single i 1
abbrev V (P : Set Point) := Set.extremePoints ℝ P

lemma extP {x y : Point} (h : ∀ i, c x i = c y i) : x = y := WithLp.ofLp_injective 2 (funext h)
lemma bc (i j : Fin 8) : c (bv i) j = if j = i then 1 else 0 := PiLp.single_apply 2 ℝ i 1 j
lemma sc (a : ℝ) (x : Point) (i : Fin 8) : c (a • x) i = a * c x i := rfl
lemma ac (x y : Point) (i : Fin 8) : c (x + y) i = c x i + c y i := rfl
lemma dot (x y : Point) : inner ℝ x y = ∑ i, c x i*c y i := by
  rw [PiLp.inner_apply]
  simp [c,mul_comm]
lemma dot_b (x : Point) (i : Fin 8) : inner ℝ (bv i) x = c x i := by
  rw [dot]
  simp [ite_mul]
lemma dot_row (g : Orthogonal) (x : Point) (i : Fin 8) : inner ℝ (g.symm (bv i)) x = c (g x) i := by
  rw [← dot_b (g x) i]
  simpa only [LinearIsometryEquiv.apply_symm_apply] using (g.inner_map_map (g.symm (bv i)) x).symm
lemma norm_b (i : Fin 8) : ‖bv i‖ = 1 := by simp [bv]
lemma dsq (x y : Point) : dist x y ^ 2 = ∑ i, (c x i - c y i)^2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, dot]
  simp [c, pow_two]
lemma sum_c (s : Finset (Fin 8)) (x : Fin 8 → Point) (j : Fin 8) :
    c (∑ i ∈ s, x i) j = ∑ i ∈ s, c (x i) j := by
  rw [c, WithLp.ofLp_sum]
  simp [c]
lemma basis_expand (x : Point) : (∑ j, c x j • bv j) = x := by
  apply extP
  intro i
  rw [sum_c]
  simp [mul_ite]

noncomputable def signed (s : Fin 8 → ℝ) (p : Equiv.Perm (Fin 8)) : Orthogonal := by
  classical
  exact (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p.symm).trans
    (LinearIsometryEquiv.piLpCongrRight 2 (fun i : Fin 8 =>
      if s i = 1 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ))
lemma signed_apply (s : Fin 8 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (p : Equiv.Perm (Fin 8)) (x : Point) (i : Fin 8) : c (signed s p x) i = s i * c x (p i) := by
  rcases hs i with h | h <;>
    norm_num [signed, c, LinearIsometryEquiv.piLpCongrRight_apply, LinearIsometryEquiv.piLpCongrLeft_apply, h] <;> rfl
lemma signed_mem (s : Fin 8 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (p : Equiv.Perm (Fin 8)) : signed s p ∈ BC8 := ⟨s, hs, p, signed_apply s hs p⟩
lemma extreme_equiv (e : Orthogonal) (P : Set Point) : (fun x => e x) '' V P = V ((fun x => e x) '' P) :=
  image_extremePoints e.toLinearEquiv P
lemma vertex_map {P : Set Point} (hB : VertexTransitiveUnder BC8 P)
    {g : Orthogonal} (hg : g ∈ BC8) {x : Point} (hx : x ∈ V P) : g x ∈ V P := by
  rw [← hB.1 g hg, ← extreme_equiv]
  exact ⟨x, hx, rfl⟩
noncomputable def flipS (j i : Fin 8) : ℝ := if i = j then -1 else 1
lemma flipS_sign (j i : Fin 8) : flipS j i = 1 ∨ flipS j i = -1 := by
  by_cases h : i = j <;> simp [flipS, h]
lemma flipS_prod (j : Fin 8) : ∏ i, flipS j i = -1 := by
  rw [Finset.prod_eq_single j]
  · simp [flipS]
  · intro i _ h; simp [flipS, h]
  · simp
lemma no_zero {P : Set Point} (hB : VertexTransitiveUnder BC8 P)
    (hD : ¬VertexTransitiveUnder D8 P) {x : Point} (hx : x ∈ V P) (j : Fin 8) : c x j ≠ 0 := by
  intro hj
  have all_zero : ∀ u ∈ V P, ∃ k, c u k = 0 := by
    intro u hu
    obtain ⟨g, ⟨s, hs, p, hp⟩, rfl⟩ := hB.2 x hx u hu
    exact ⟨p.symm j, by change (g x).ofLp _ = 0; rw [hp, p.apply_symm_apply]; simp [← show c x j = x.ofLp j from rfl, hj]⟩
  apply hD
  refine ⟨fun g hg => hB.1 g ⟨hg.choose, hg.choose_spec.1⟩, ?_⟩
  intro u hu v hv
  obtain ⟨g, ⟨s, hs, p, hp⟩, rfl⟩ := hB.2 u hu v hv
  obtain ⟨k, hk⟩ := all_zero u hu
  have hprod : (∏ i, s i) = 1 ∨ (∏ i, s i) = -1 := by
    apply Finset.prod_induction s (fun r : ℝ => r = 1 ∨ r = -1)
    · intro a b ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
    · simp
    · exact fun i _ => hs i
  rcases hprod with he | ho
  · exact ⟨g, ⟨s, ⟨hs, p, hp⟩, he⟩, rfl⟩
  let t : Fin 8 → ℝ := fun i => s i * flipS (p.symm k) i
  have ht : ∀ i, t i = 1 ∨ t i = -1 := by
    intro i
    rcases hs i with he | he <;> rcases flipS_sign (p.symm k) i with hf | hf <;> norm_num [t, he, hf]
  refine ⟨signed t p, ⟨t, ⟨ht, p, signed_apply t ht p⟩, ?_⟩, ?_⟩
  · change (∏ i, s i * flipS (p.symm k) i) = 1
    rw [Finset.prod_mul_distrib, ho, flipS_prod]; norm_num
  · apply extP
    intro i
    rw [signed_apply t ht p, show c (g u) i = s i * c u (p i) from hp u i]
    by_cases hi : i = p.symm k
    · subst i; rw [p.apply_symm_apply,hk]; simp
    · simp [t, flipS, hi]
lemma positive_vertex {P : Set Point} (hB : VertexTransitiveUnder BC8 P)
    (hD : ¬VertexTransitiveUnder D8 P) : ∃ x ∈ V P, ∀ j, 0 < c x j := by
  have hv : (V P).Nonempty := by
    by_contra h
    exact hD ⟨fun g hg => hB.1 g ⟨hg.choose, hg.choose_spec.1⟩, fun x hx => False.elim (h ⟨x, hx⟩)⟩
  obtain ⟨x, hx⟩ := hv
  classical
  let s : Fin 8 → ℝ := fun i => if c x i < 0 then -1 else 1
  have hs : ∀ i, s i = 1 ∨ s i = -1 := by intro i; by_cases h : c x i < 0 <;> simp [s, h]
  refine ⟨signed s (Equiv.refl _ ) x, vertex_map hB (signed_mem s hs _) hx, ?_⟩
  intro i
  rw [signed_apply s hs]
  change 0 < s i * c x i
  have hn := no_zero hB hD hx i
  by_cases he : c x i < 0
  · simp [s, he]
  · simp [s, he, lt_of_le_of_ne (le_of_not_gt he) (Ne.symm hn)]
lemma flip_exists {P : Set Point} (hB : VertexTransitiveUnder BC8 P) {x : Point} (hx : x ∈ V P) (i : Fin 8) :
    ∃ y ∈ V P, ∀ k, c y k = if k = i then -c x k else c x k := by
  refine ⟨signed (flipS i) (Equiv.refl _) x, vertex_map hB (signed_mem _ (flipS_sign i) _) hx, ?_⟩
  intro k
  rw [signed_apply _ (flipS_sign i)]
  by_cases hk : k = i <;> simp [flipS,hk]
lemma swap_exists {P : Set Point} (hB : VertexTransitiveUnder BC8 P) {x : Point} (hx : x ∈ V P)
    (i j : Fin 8) (hij : i ≠ j) : ∃ y ∈ V P,
    ∀ k, c y k = if k = i then c x j else if k = j then c x i else c x k := by
  let s : Fin 8 → ℝ := fun _ => 1
  have hs : ∀ i, s i = 1 ∨ s i = -1 := fun _ => Or.inl rfl
  refine ⟨signed s (Equiv.swap i j) x, vertex_map hB (signed_mem s hs _) hx, ?_⟩
  intro k
  rw [signed_apply s hs, show s k = 1 from rfl, one_mul]
  by_cases hk : k = i
  · subst k; simp
  · by_cases he : k = j
    · subst k; simp [hij.symm]
    · simp [Equiv.swap_apply_of_ne_of_ne hk he, hk, he]
lemma orbit_norm {P : Set Point} (hB : VertexTransitiveUnder BC8 P) {x z : Point} (hx : x ∈ V P) (hz : z ∈ V P) : ‖z‖ = ‖x‖ := by
  obtain ⟨g, _, rfl⟩ := hB.2 x hx z hz
  exact g.norm_map x
lemma orbit_abs_sum {P : Set Point} (hB : VertexTransitiveUnder BC8 P) {x z : Point} (hx : x ∈ V P) (hz : z ∈ V P) :
    (∑ i, |c z i|) = ∑ i, |c x i| := by
  obtain ⟨g, ⟨s,hs,p,hp⟩, rfl⟩ := hB.2 x hx z hz
  have hf (i : Fin 8) : |c (g x) i| = |c x (p i)| := by
    rw [show c (g x) i = s i * c x (p i) from hp x i, abs_mul]
    rcases hs i with h | h <;> simp [h]
  rw [Finset.sum_congr rfl (fun i _ => hf i), Equiv.sum_comp p (fun i => |c x i|)]
lemma get_hull (P : Set Point) (hP : IsUniformPolytope P) : P = convexHull ℝ (V P) := by
  obtain ⟨S, hS⟩ := hP.1
  have hK : IsCompact P := hS ▸ (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  have hV : (V P).Finite := by
    rw [hS]
    exact S.finite_toSet.subset extremePoints_convexHull_subset
  have hcl := closure_convexHull_extremePoints hK (hS ▸ convex_convexHull ℝ (S : Set Point))
  rwa [(hV.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq, eq_comm] at hcl

lemma edge_max {U : Set Point} {x y : Point} (hx : x ∈ U) (hy : y ∈ U)
    (l : Point →ₗ[ℝ] ℝ) (hl : l y = l x) (hb : ∀ z ∈ U, l z ≤ l x)
    (he : ∀ z ∈ U, l z = l x → z = x ∨ z = y) :
    IsExtreme ℝ (convexHull ℝ U) (segment ℝ x y) := by
  let S := {z : Point | l z ≤ l x ∧ (l z = l x → z ∈ segment ℝ x y)}
  have hS : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    change l u ≤ l x ∧ _ at hu
    change l v ≤ l x ∧ _ at hv
    change l (a • u + b • v) ≤ l x ∧ _
    have hla : l (a • u + b • v) = a * l u + b * l v := by simp
    have hau := mul_nonneg ha (sub_nonneg.mpr hu.1)
    have hbv := mul_nonneg hb (sub_nonneg.mpr hv.1)
    have hac : a * l x + b * l x = l x := by rw [← add_mul, hab, one_mul]
    refine ⟨by linarith, fun hh => ?_⟩
    rcases ha.eq_or_lt with rfl | hap
    · have hb1 : b = 1 := by linarith
      subst b
      simp only [zero_smul, one_smul, zero_add] at hh ⊢
      exact hv.2 hh
    rcases hb.eq_or_lt with rfl | hbp
    · have ha1 : a = 1 := by linarith
      subst a
      simp only [zero_smul, one_smul, add_zero] at hh ⊢
      exact hu.2 hh
    have hu' : l u = l x := by
      by_contra he
      have hn := mul_pos hap (sub_pos.mpr (lt_of_le_of_ne hu.1 he))
      linarith
    have hv' : l v = l x := by
      by_contra he
      have hn := mul_pos hbp (sub_pos.mpr (lt_of_le_of_ne hv.1 he))
      linarith
    exact (convex_segment (𝕜 := ℝ) x y) (hu.2 hu') (hv.2 hv') ha hb hab
  have hVS : U ⊆ S := by
    intro z hz
    exact ⟨hb z hz, fun hh => (he z hz hh).elim
      (fun h => h.symm ▸ left_mem_segment ℝ x y) (fun h => h.symm ▸ right_mem_segment ℝ x y)⟩
  have hs := convexHull_min hVS hS
  refine ⟨?_, ?_⟩
  · rw [← convexHull_pair]
    apply convexHull_mono
    intro z hz
    rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
    · exact hx
    · exact hy
  · intro u hu v hv w hw hw'
    have hul := (hs hu).1
    have hvl := (hs hv).1
    obtain ⟨a, b, ha, hb, hab, hwa⟩ := hw'
    obtain ⟨d, e, _, _, hde, hwd⟩ := hw
    have hwl := congrArg l (hwa.trans hwd.symm)
    simp only [map_add, map_smul, smul_eq_mul, hl] at hwl
    have hac : a * l x + b * l x = l x := by rw [← add_mul, hab, one_mul]
    have hcd : d * l x + e * l x = l x := by rw [← add_mul, hde, one_mul]
    apply (hs hu).2
    by_contra hh
    have h1 := mul_pos ha (sub_pos.mpr (lt_of_le_of_ne hul hh))
    have h2 := mul_nonneg hb.le (sub_nonneg.mpr hvl)
    linarith
lemma edge_coord {U : Set Point} {x y : Point} (hx : x ∈ U) (hy : y ∈ U)
    (w : Fin 8 → ℝ) (hn : ∀ z ∈ U, ‖z‖ = ‖x‖)
    (hxy : ∀ i, (c x i - w i)^2 = (c y i - w i)^2)
    (hb : ∀ z ∈ U, ∀ i, (c x i - w i)^2 ≤ (c z i - w i)^2)
    (he : ∀ z ∈ U, (∀ i, (c x i - w i)^2 = (c z i - w i)^2) → z = x ∨ z = y) :
    IsExtreme ℝ (convexHull ℝ U) (segment ℝ x y) := by
  let l : Point →ₗ[ℝ] ℝ := (innerSL ℝ (pt w)).toLinearMap
  have hcalc (z : Point) : (∑ i, (c z i - w i)^2) = ‖z‖^2 + ‖pt w‖^2 - 2 * l z := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change _ = inner ℝ z z + inner ℝ (pt w) (pt w) - 2 * inner ℝ (pt w) z
    rw [dot, dot, dot, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (c z i - w i)^2 = c z i * c z i + w i * w i - 2 * (w i * c z i)
    ring
  apply edge_max hx hy l
  · have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hxy i)
    rw [hcalc, hcalc, hn y hy] at hs
    linarith
  · intro z hz
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb z hz i)
    rw [hcalc, hcalc, hn z hz] at hs
    linarith
  · intro z hz hl
    apply he z hz
    have hs : (∑ i, (c x i - w i)^2) = ∑ i, (c z i - w i)^2 := by rw [hcalc, hcalc, hn z hz, hl]
    intro i
    exact (Finset.sum_eq_sum_iff_of_le (fun i _ => hb z hz i)).mp hs i (Finset.mem_univ i)

lemma sum_two (i j : Fin 8) (hij : i ≠ j) (a b : ℝ) :
    ∑ k : Fin 8, (if k = i then a else if k = j then b else 0) = a+b := by
  have hf (k : Fin 8) : (if k = i then a else if k = j then b else 0) =
      (if k = i then a else 0) + (if k = j then b else 0) := by
    by_cases hi : k = i
    · subst k; simp [hij]
    · simp [hi]
  rw [Finset.sum_congr rfl (fun k _ => hf k)]
  simp [Finset.sum_add_distrib]
lemma sum_with_two {u v : Fin 8 → ℝ} {i j : Fin 8} (hij : i ≠ j)
    (h : ∀ k, k ≠ i → k ≠ j → u k = v k) (hs : ∑ k, u k = ∑ k, v k) : u i + u j = v i + v j := by
  have hf : ∀ k : Fin 8, u k - v k = if k = i then u i - v i else if k = j then u j - v j else 0 := by
    intro k
    by_cases hi : k = i
    · subst k; simp
    · by_cases hj : k = j
      · subst k; simp [hij.symm]
      · simp [hi, hj, h k hi hj]
  have hz : ∑ k, (u k - v k) = 0 := by rw [Finset.sum_sub_distrib, hs, sub_self]
  rw [Finset.sum_congr rfl (fun k _ => hf k), sum_two i j hij] at hz
  linarith
lemma flip_edge {P : Set Point} (hP : IsUniformPolytope P) (hB : VertexTransitiveUnder BC8 P)
    {x y : Point} (hx : x ∈ V P) (hy : y ∈ V P) (i : Fin 8) (hi : 0 < c x i)
    (hmin : ∀ z ∈ V P, c x i ≤ |c z i|)
    (hyc : ∀ k, c y k = if k = i then -c x k else c x k) :
    IsExtreme ℝ P (segment ℝ x y) ∧ dist x y = 2 * c x i := by
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [get_hull P hP]
    let w : Fin 8 → ℝ := fun k => if k = i then 0 else c x k
    apply edge_coord hx hy w (fun z hz => orbit_norm hB hx hz)
    · intro k; rw [hyc]; by_cases hk : k = i <;> simp [w, hk]
    · intro z hz k
      by_cases hk : k = i
      · subst k
        have h1 := hmin z hz
        have h2 := sq_abs (c z i)
        simp [w]
        nlinarith [sq_nonneg (|c z i| - c x i)]
      · simpa [w,hk] using sq_nonneg (c z k-c x k)
    · intro z _ he
      have hrest (k : Fin 8) (hk : k ≠ i) : c z k = c x k := by
        have hh := he k
        simp [w, hk] at hh
        nlinarith
      have hh := he i
      simp only [w, if_pos rfl, sub_zero] at hh
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh.symm with h | h
      · left; apply extP; intro k
        by_cases hk : k = i
        · subst k; exact h
        · exact hrest k hk
      · right; apply extP; intro k
        rw [hyc]
        by_cases hk : k = i
        · subst k; simpa using h
        · simpa [hk] using hrest k hk
  · have hd := dsq x y
    have hf (k : Fin 8) : (c x k - c y k)^2 = if k = i then (2*c x i)^2 else 0 := by
      rw [hyc]; by_cases hk : k = i <;> simp [hk] <;> ring
    rw [Finset.sum_congr rfl (fun k _ => hf k)] at hd
    simp at hd
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hd).resolve_right (by linarith [dist_nonneg (x := x) (y := y)])
lemma sq_near_gap {b d t : ℝ} (hbd : b < d) (ht : t ≤ b ∨ d ≤ t) :
    (b - (b+d)/2)^2 ≤ (t - (b+d)/2)^2 := by
  rcases ht with h | h
  · have h1 := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ d-t by linarith)
    nlinarith
  · have h1 := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ t-b by linarith)
    nlinarith
lemma swap_edge {P : Set Point} (hP : IsUniformPolytope P) (hB : VertexTransitiveUnder BC8 P)
    {x y : Point} (hx : x ∈ V P) (hy : y ∈ V P) (i j : Fin 8) (hi : 0 < c x i) (hj : c x i < c x j)
    (hgap : ∀ z ∈ V P, ∀ k, c z k ≤ c x i ∨ c x j ≤ c z k)
    (hyc : ∀ k, c y k = if k = i then c x j else if k = j then c x i else c x k) :
    IsExtreme ℝ P (segment ℝ x y) ∧ dist x y ^ 2 = 2 * (c x j - c x i)^2 := by
  have hij : i ≠ j := fun h => lt_irrefl _ (h ▸ hj)
  let b := c x i
  let d := c x j
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [get_hull P hP]
    let w : Fin 8 → ℝ := fun k => if k = i ∨ k = j then (b+d)/2 else c x k
    have heq : (b - (b+d)/2)^2 = (d - (b+d)/2)^2 := by ring
    apply edge_coord hx hy w (fun z hz => orbit_norm hB hx hz)
    · intro k
      by_cases hk : k = i
      · subst k; simpa [w, hyc, b, d] using heq
      · by_cases hm : k = j
        · subst k; simpa [w, hyc, b, d, hij.symm] using heq.symm
        · simp [w, hyc, hk, hm]
    · intro z hz k
      by_cases hk : k = i
      · subst k; simpa [w, b, d] using sq_near_gap hj (hgap z hz i)
      · by_cases hm : k = j
        · subst k
          have h := sq_near_gap hj (hgap z hz j)
          rw [heq] at h
          simpa [w, b, d] using h
        · simpa [w,hk,hm] using sq_nonneg (c z k-c x k)
    · intro z hz he
      have hrest (k : Fin 8) (hk : k ≠ i) (hm : k ≠ j) : c z k = c x k := by
        have hh := he k
        simp [w, hk, hm] at hh
        nlinarith
      have hzd (k : Fin 8) (hk : k = i ∨ k = j) : c z k = b ∨ c z k = d := by
        have hh : (b - (b+d)/2)^2 = (c z k - (b+d)/2)^2 := by
          rcases hk with hk | hk
          · rw [hk]; simpa [w, b, d] using he i
          · rw [hk, heq]; simpa [w, b, d] using he j
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      have hc : 0 < d := hi.trans hj
      have hadd := sum_with_two hij (fun k hk hm => congrArg abs (hrest k hk hm)) (orbit_abs_sum hB hx hz)
      have hbz : |b| = b := abs_of_pos hi
      have hdz : |d| = d := abs_of_pos hc
      change |c z i| + |c z j| = |b| + |d| at hadd
      rcases hzd i (Or.inl rfl) with hzi | hzi <;> rcases hzd j (Or.inr rfl) with hzj | hzj
      · rw [hzi,hzj,hbz,hdz] at hadd; linarith
      · left; apply extP; intro k
        by_cases hk : k = i
        · subst k; exact hzi
        · by_cases hm : k = j
          · subst k; exact hzj
          · exact hrest k hk hm
      · right; apply extP; intro k
        rw [hyc]
        by_cases hk : k = i
        · subst k; simpa using hzi
        · by_cases hm : k = j
          · subst k; simpa [hij.symm] using hzj
          · simpa [hk, hm] using hrest k hk hm
      · rw [hzi,hzj,hbz,hdz] at hadd; linarith
  · rw [dsq]
    have hf (k : Fin 8) : (c x k - c y k)^2 = if k = i then (d-b)^2 else if k = j then (d-b)^2 else 0 := by
      rw [hyc]
      by_cases hk : k = i
      · subst k; simp; dsimp [b,d]; ring
      · by_cases hm : k = j
        · subst k; simp [hij.symm, b, d]
        · simp [hk, hm]
    rw [Finset.sum_congr rfl (fun k _ => hf k), sum_two i j hij]
    dsimp [b,d]; ring
lemma grid_of_gaps (T : Finset ℝ) (a d : ℝ) (ha : a ∈ T) (hm : ∀ b ∈ T, a ≤ b)
    (hg : ∀ b ∈ T, ∀ q ∈ T, b < q → (∀ z ∈ T, z ≤ b ∨ q ≤ z) → q - b = d) :
    ∀ q ∈ T, ∃ n : ℕ, q = a + d * n := by
  classical
  let r : ℝ → ℕ := fun q => (T.filter (fun z => z < q)).card
  have hw : WellFounded (fun x y => r x < r y) := (measure r).wf
  intro q
  induction q using hw.induction with
  | h q ih =>
    intro hq
    by_cases hqa : q = a
    · exact ⟨0, by simp [hqa]⟩
    have haq : a < q := lt_of_le_of_ne (hm q hq) (Ne.symm hqa)
    have hnon : (T.filter (fun z => z < q)).Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, haq⟩⟩
    let b := (T.filter (fun z => z < q)).max' hnon
    have h0 := Finset.mem_filter.mp (Finset.max'_mem _ hnon)
    have hbq : b < q := h0.2
    have hb : b ∈ T := h0.1
    have hs : r b < r q := by
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨fun z hz => ?_, ?_⟩
      · obtain ⟨hzT, hzb⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hzT, hzb.trans hbq⟩
      · intro h
        have hh : b ∈ T.filter (fun z => z < q) := Finset.mem_filter.mpr ⟨hb, hbq⟩
        rw [← h] at hh
        exact (lt_irrefl _ (Finset.mem_filter.mp hh).2)
    obtain ⟨n, hn⟩ := ih b hs hb
    have hh := hg b hb q hq hbq (by
      intro z hz
      by_cases hzq : z < q
      · exact Or.inl (Finset.le_max' _ z (Finset.mem_filter.mpr ⟨hz, hzq⟩))
      · exact Or.inr (le_of_not_gt hzq))
    refine ⟨n+1, ?_⟩
    push_cast
    linarith
lemma grid_seed {P : Set Point} (hP : IsUniformPolytope P) (hB : VertexTransitiveUnder BC8 P)
    (x : Point) (hx : x ∈ V P) (hx0 : ∀ i, 0 < c x i) :
    ∃ a > (0 : ℝ), ∃ n : Fin 8 → ℕ, (∃ i, n i = 0) ∧ ∀ i, c x i = a * (1 + Real.sqrt 2 * n i) := by
  classical
  let T := Finset.univ.image (c x)
  have hT : T.Nonempty := Finset.univ_nonempty.image _
  let a := T.min' hT
  have ha : a ∈ T := T.min'_mem hT
  obtain ⟨m, -, hm⟩ := Finset.mem_image.mp ha
  have ha0 : 0 < a := hm ▸ hx0 m
  have habs (z : Point) (hz : z ∈ V P) (k : Fin 8) : |c z k| ∈ T := by
    obtain ⟨g, ⟨s, hs, p, hp⟩, rfl⟩ := hB.2 x hx z hz
    refine Finset.mem_image.mpr ⟨p k, Finset.mem_univ _, ?_⟩
    change ∀ y k, c (g y) k = s k * c y (p k) at hp
    rw [hp, abs_mul, abs_of_pos (hx0 _)]
    rcases hs k with h | h <;> norm_num [h]
  obtain ⟨L, _, hLedge⟩ := hP.2.2.2
  obtain ⟨y, hy, hyc⟩ := flip_exists hB hx m
  have hye := flip_edge hP hB hx hy m (hx0 m) (fun z hz => hm.symm ▸ T.min'_le _ (habs z hz m)) hyc
  have hxy : x ≠ y := by
    intro he
    have := hyc m
    rw [if_pos rfl, ← he] at this
    linarith [hx0 m]
  have hLa : L = 2*a := (hLedge x y hxy hye.1).symm.trans (hye.2.trans (by rw [hm]))
  have ht : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have htsq := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  have hgap : ∀ b ∈ T, ∀ q ∈ T, b < q → (∀ z ∈ T, z ≤ b ∨ q ≤ z) → q-b=a*Real.sqrt 2 := by
    intro b hb q hq hbq h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
    have hij : i ≠ j := fun he => lt_irrefl _ (he ▸ hbq)
    obtain ⟨z, hz, hzc⟩ := swap_exists hB hx i j hij
    have hze := swap_edge hP hB hx hz i j (hx0 i) hbq (by
      intro u hu k
      by_cases hk : 0 ≤ c u k
      · simpa [abs_of_nonneg hk] using h _ (habs u hu k)
      · exact Or.inl (le_trans (le_of_lt (lt_of_not_ge hk)) (hx0 i).le)) hzc
    have hxz : x ≠ z := by
      intro he
      have := hzc i
      rw [if_pos rfl, ← he] at this
      linarith
    have hh := hze.2
    rw [hLedge x z hxz hze.1, hLa] at hh
    have hsq : (c x j-c x i)^2 = (a*Real.sqrt 2)^2 := by
      rw [mul_pow, htsq]
      nlinarith only [hh]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (by linarith [mul_pos ha0 ht])
  have hs := grid_of_gaps T a (a*Real.sqrt 2) ha (fun b hb => T.min'_le b hb) hgap
  choose n hn using fun i => hs (c x i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  refine ⟨a,ha0,n,⟨m,?_⟩,fun i => ?_⟩
  · have hh := hn m
    rw [hm] at hh
    have hz : (a*Real.sqrt 2) * (n m : ℝ) = 0 := by linarith
    exact_mod_cast ((mul_eq_zero.mp hz).resolve_left (ne_of_gt (mul_pos ha0 ht)))
  · rw [hn i]; ring

structure OrbitGrid (U : Set Point) where
  a : ℝ
  ha : 0 < a
  n : Fin 8 → ℕ
  n0 : ∃ i, n i = 0
  desc : ∀ z, z ∈ U ↔ ∃ (p : Equiv.Perm (Fin 8)) (s : Fin 8 → ℤ), (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ i, c z i = a * ((s i : ℝ) + Real.sqrt 2 * ((s i : ℝ) * n (p i)))
lemma orbit_model {P : Set Point} (hB : VertexTransitiveUnder BC8 P) {x : Point} (hx : x ∈ V P)
    (a : ℝ) (ha : 0 < a) (n : Fin 8 → ℕ) (h0 : ∃ i, n i = 0)
    (hn : ∀ i, c x i = a*(1+Real.sqrt 2*n i)) : Nonempty (OrbitGrid (V P)) := by
  refine ⟨⟨a,ha,n,h0,fun z => ?_⟩⟩
  constructor
  · intro hz
    obtain ⟨g,⟨s,hs,p,hp⟩,rfl⟩ := hB.2 x hx z hz
    have he (i : Fin 8) : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ (t : ℝ) = s i := by
      rcases hs i with h | h
      · exact ⟨1, Or.inl rfl, by simp [h]⟩
      · exact ⟨-1, Or.inr rfl, by simp [h]⟩
    choose t ht he using he
    refine ⟨p,t,ht,fun i => ?_⟩
    rw [he,show c (g x) i = s i*c x (p i) from hp x i, hn]
    ring
  · rintro ⟨p,s,hs,hz⟩
    have ht (i : Fin 8) : (s i : ℝ) = 1 ∨ (s i : ℝ) = -1 := by exact_mod_cast hs i
    let g := signed (fun i => (s i : ℝ)) p
    have he : g x = z := by
      apply extP
      intro i
      rw [show c (g x) i = (s i : ℝ)*c x (p i) from signed_apply _ ht p x i, hn, hz]
      ring
    rw [← he]
    exact vertex_map hB (signed_mem _ ht p) hx

lemma irr_separate (a b : ℚ) (h : (a : ℝ) + Real.sqrt 2 * (b : ℝ) = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst b
    exact ⟨by exact_mod_cast (by simpa using h : (a : ℝ) = 0), rfl⟩
  · exfalso
    apply irrational_sqrt_two
    refine ⟨-a/b, ?_⟩
    push_cast
    have hh : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    apply (div_eq_iff hh).mpr
    linarith
lemma half_diff (s t : ℤ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    (((s-t)/2 : ℤ) : ℝ) = ((s:ℝ)-(t:ℝ))/2 := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num
lemma grid_columns {U : Set Point} (M : OrbitGrid U) (h : Orthogonal) (hf : ∀ x ∈ U, h x ∈ U) (i : Fin 8) :
    ∃ A B : Fin 8 → ℤ, ∀ j, c (h (bv i)) j = (A j : ℝ) + Real.sqrt 2 / 2 * (B j : ℝ) := by
  obtain ⟨k, hk⟩ := M.n0
  let p := Equiv.swap i k
  let sign : Fin 8 → ℤ := fun j => if j = i then -1 else 1
  let x := pt (fun j => M.a * (1 + Real.sqrt 2 * (M.n (p j) : ℝ)))
  let y := pt (fun j => M.a * ((sign j : ℝ) + Real.sqrt 2 * ((sign j : ℝ) * M.n (p j))))
  have hx : x ∈ U := (M.desc x).mpr ⟨p, fun _ => 1, fun _ => Or.inl rfl, fun j => by simp [x,c]⟩
  have hy : y ∈ U := (M.desc y).mpr ⟨p, sign, fun j => by by_cases hj : j = i <;> simp [sign,hj], fun _ => rfl⟩
  have he : x - y = (2 * M.a) • bv i := by
    apply extP
    intro j
    change c x j - c y j = (2*M.a) * c (bv i) j
    rw [bc]
    have hpi : p i = k := Equiv.swap_apply_left i k
    by_cases hj : j = i
    · subst j; simp [x,y,c,sign,hpi,hk]; ring
    · simp [x,y,c,sign,hj]
  obtain ⟨q,s,hs,hxs⟩ := (M.desc (h x)).mp (hf x hx)
  obtain ⟨r,t,ht,hyt⟩ := (M.desc (h y)).mp (hf y hy)
  refine ⟨fun j => (s j-t j)/2, fun j => s j*(M.n (q j) : ℤ)-t j*(M.n (r j) : ℤ), ?_⟩
  intro j
  have he' := congrArg (fun v : Point => c (h v) j) he
  rw [map_sub, map_smul, sc] at he'
  change c (h x) j - c (h y) j = _ at he'
  rw [hxs,hyt] at he'
  rw [half_diff _ _ (hs j) (ht j)]
  push_cast
  apply (mul_left_cancel₀ (ne_of_gt M.ha))
  linear_combination -he'/2
lemma sum_norm_parts {x : Point} (hx : ‖x‖ = 1) (A B : Fin 8 → ℤ)
    (h : ∀ i, c x i = (A i : ℝ) + Real.sqrt 2 / 2 * (B i : ℝ)) : ∑ i, (2*(A i)^2+(B i)^2) = (2 : ℤ) := by
  let a : ℤ := ∑ i, (2*(A i)^2+(B i)^2)
  let b : ℤ := ∑ i, 2*A i * B i
  have hh : (a : ℝ) + Real.sqrt 2 * (b : ℝ) = 2 * ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, dot, Finset.mul_sum]
    unfold a b
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [h]
    have ht := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
    linear_combination -(B i : ℝ)^2 / 2 * ht
  have hr := irr_separate ((a : ℚ) - 2) (b : ℚ) (by push_cast; rw [hx] at hh; linarith)
  have hp : (a : ℚ) = 2 := sub_eq_zero.mp hr.1
  exact_mod_cast hp
lemma budget_int (A B : Fin 8 → ℤ) (H : ∑ i, (2*(A i)^2+(B i)^2) = 2) :
    (∃ i, (A i = 1 ∨ A i = -1) ∧ (∀ j, j ≠ i → A j = 0) ∧ ∀ j, B j = 0) ∨
    ∃ i j, i ≠ j ∧ (B i = 1 ∨ B i = -1) ∧ (B j = 1 ∨ B j = -1) ∧
      (∀ k, k ≠ i → k ≠ j → B k = 0) ∧ ∀ j, A j = 0 := by
  classical
  let F : Fin 8 → ℤ := fun i => 2*(A i)^2+(B i)^2
  change ∑ i, F i = 2 at H
  have hn (i : Fin 8) : 0 ≤ F i := by dsimp [F]; positivity
  have hle (i : Fin 8) : F i ≤ 2 := by
    rw [← H]
    exact Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  have hs (i : Fin 8) : (-1 ≤ A i ∧ A i ≤ 1) ∧ (-1 ≤ B i ∧ B i ≤ 1) := by
    have h := hle i
    dsimp [F] at h
    constructor <;> constructor <;> by_contra hi
    · have hh : A i ≤ -2 := by omega
      nlinarith [sq_nonneg (A i + 2), sq_nonneg (B i)]
    · have hh : 2 ≤ A i := by omega
      nlinarith [sq_nonneg (A i - 2), sq_nonneg (B i)]
    · have hh : B i ≤ -2 := by omega
      nlinarith [sq_nonneg (B i + 2), sq_nonneg (A i)]
    · have hh : 2 ≤ B i := by omega
      nlinarith [sq_nonneg (B i - 2), sq_nonneg (A i)]
  by_cases hA : ∃ i, A i ≠ 0
  · obtain ⟨i, hi⟩ := hA
    have hsA : A i = 1 ∨ A i = -1 := by have := (hs i).1; omega
    have hF : F i = 2 := by
      have hh := hle i
      rcases hsA with he | he <;> dsimp [F] at hh ⊢ <;> rw [he] at hh ⊢ <;> nlinarith [sq_nonneg (B i)]
    have hall (j : Fin 8) (hj : j ≠ i) : F j = 0 := by
      have hle : ∀ k ∈ (Finset.univ : Finset (Fin 8)), (if k = i then F i else 0) ≤ F k := by
        intro k _; by_cases hk : k = i <;> simp [hk, hn]
      have he : ∑ k : Fin 8, (if k = i then F i else 0) = ∑ k, F k := by simp [hF,H]
      have := (Finset.sum_eq_sum_iff_of_le hle).mp he j (Finset.mem_univ j)
      simpa [hj] using this.symm
    left
    refine ⟨i, hsA, ?_, ?_⟩
    · intro j hj; have hh := hall j hj; dsimp [F] at hh
      have hz : (A j)^2 = 0 := by nlinarith [sq_nonneg (A j), sq_nonneg (B j)]
      simpa using hz
    · intro j
      have hz : (B j)^2 = 0 := by
        by_cases hj : j = i
        · subst j; dsimp [F] at hF
          rcases hsA with he | he <;> rw [he] at hF <;> nlinarith
        · have hh := hall j hj; dsimp [F] at hh
          nlinarith [sq_nonneg (A j), sq_nonneg (B j)]
      simpa using hz
  · push Not at hA
    have hFB (i : Fin 8) : F i = (B i)^2 := by simp [F,hA]
    have hb (i : Fin 8) (hi : B i ≠ 0) : B i = 1 ∨ B i = -1 := by have := (hs i).2; omega
    have hex : ∃ i, B i ≠ 0 := by
      by_contra h
      push Not at h
      simp [hFB, h] at H
    obtain ⟨i, hi⟩ := hex
    have hF (k : Fin 8) (hk : B k ≠ 0) : F k = 1 := by
      rw [hFB]; rcases hb k hk with he | he <;> norm_num [he]
    have hex2 : ∃ j, j ≠ i ∧ B j ≠ 0 := by
      by_contra he
      push Not at he
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hFB, he j hj]) (by simp), hF i hi] at H
      omega
    obtain ⟨j, hj, hbj⟩ := hex2
    right
    refine ⟨i,j,hj.symm,hb i hi,hb j hbj,?_,hA⟩
    intro k hki hkj
    let Q : Fin 8 → ℤ := fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)
    have hle : ∀ k ∈ (Finset.univ : Finset (Fin 8)), Q k ≤ F k := by
      intro k _
      by_cases hki : k = i
      · subst k; simp [Q,hj.symm,hF i hi]
      by_cases hkj : k = j
      · subst k; simp [Q,hj,hF j hbj]
      · simp [Q,hki,hkj,hn]
    have hQ : ∑ k, Q k = ∑ k, F k := by simp [Q,H,Finset.sum_add_distrib]
    have hz := ((Finset.sum_eq_sum_iff_of_le hle).mp hQ k (Finset.mem_univ k)).symm
    simpa [Q,hki,hkj,hFB] using hz
lemma grid_irr_test {U : Set Point} (M : OrbitGrid U) (h : Orthogonal)
    (hf : ∀ x ∈ U, h x ∈ U) (k : Fin 8) (B : Fin 8 → ℤ)
    (hB : ∀ i, c (h.symm (bv k)) i = Real.sqrt 2 / 2 * (B i : ℝ))
    (p : Equiv.Perm (Fin 8)) (s : Fin 8 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (∑ i, B i * s i * (M.n (p i) : ℤ)) = 1 ∨ (∑ i, B i * s i * (M.n (p i) : ℤ)) = -1 := by
  let z := pt (fun i => M.a * ((s i : ℝ) + Real.sqrt 2 * ((s i : ℝ) * M.n (p i))))
  have hz : z ∈ U := (M.desc z).mpr ⟨p,s,hs,fun _ => rfl⟩
  obtain ⟨q,t,ht,htz⟩ := (M.desc (h z)).mp (hf z hz)
  let b : ℤ := ∑ i, B i * s i * (M.n (p i) : ℤ)
  let d : ℤ := ∑ i, B i * s i
  have he : c (h z) k = M.a * ((b : ℝ) + Real.sqrt 2 * ((d : ℝ)/2)) := by
    rw [← dot_row, dot]
    unfold b d
    push_cast
    rw [show Real.sqrt 2 * ((∑ i, (B i : ℝ) * (s i : ℝ))/2) = (Real.sqrt 2 / 2) * ∑ i, (B i : ℝ) * (s i : ℝ) by ring,
      Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hB]
    change Real.sqrt 2 / 2 * (B i : ℝ) * (M.a * ((s i : ℝ) + Real.sqrt 2 * ((s i : ℝ) * M.n (p i)))) = _
    have hh := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
    linear_combination (B i : ℝ) * M.a * (s i : ℝ) * (M.n (p i) : ℝ) / 2 * hh
  rw [htz] at he
  have he' := mul_left_cancel₀ (ne_of_gt M.ha) he
  have hr := irr_separate ((b : ℚ) - (t k : ℚ)) ((d : ℚ)/2 - (t k : ℚ) * (M.n (q k) : ℚ))
    (by push_cast; linarith)
  have hh : b = t k := by exact_mod_cast (sub_eq_zero.mp hr.1)
  change b = 1 ∨ b = -1
  rw [hh]
  exact ht k
lemma two_places (i j u v : Fin 8) (hij : i ≠ j) (huv : u ≠ v) : ∃ p : Equiv.Perm (Fin 8), p i = u ∧ p j = v := by
  let p := Equiv.swap i u
  have hpi : p i = u := Equiv.swap_apply_left i u
  have hpj : p j ≠ u := by intro h; exact hij (p.injective (hpi.trans h.symm))
  refine ⟨p.trans (Equiv.swap (p j) v), ?_, ?_⟩
  · change Equiv.swap (p j) v (p i) = u
    rw [hpi, Equiv.swap_apply_of_ne_of_ne hpj.symm huv]
  · exact Equiv.swap_apply_left (p j) v
lemma no_mixed (n : Fin 8 → ℕ) (B : Fin 8 → ℤ) (i j : Fin 8) (hij : i ≠ j)
    (hi : B i = 1 ∨ B i = -1) (hj : B j = 1 ∨ B j = -1) (ho : ∀ k, k ≠ i → k ≠ j → B k = 0)
    (test : ∀ (p : Equiv.Perm (Fin 8)) (s : Fin 8 → ℤ), (∀ k, s k = 1 ∨ s k = -1) →
      (∑ k, B k * s k * (n (p k) : ℤ)) = 1 ∨ (∑ k, B k * s k * (n (p k) : ℤ)) = -1) : False := by
  have h2 : ∃ u v : Fin 8, u ≠ v ∧ (n u = 0 ↔ n v = 0) := by
    by_cases h0 : n 0 = 0 <;> by_cases h1 : n 1 = 0 <;> by_cases h2 : n 2 = 0
    all_goals first | exact ⟨0,1,by decide,by tauto⟩ | exact ⟨0,2,by decide,by tauto⟩ | exact ⟨1,2,by decide,by tauto⟩
  obtain ⟨u,v,huv,he⟩ := h2
  obtain ⟨p,hpi,hpj⟩ := two_places i j u v hij huv
  let s : Fin 8 → ℤ := fun k => if B k = -1 then -1 else 1
  have hs (k : Fin 8) : s k = 1 ∨ s k = -1 := by by_cases h : B k = -1 <;> simp [s,h]
  have hh := test p s hs
  have hform (k : Fin 8) : B k * s k * (n (p k) : ℤ) =
      (if k = i then (n u : ℤ) else 0) + (if k = j then (n v : ℤ) else 0) := by
    by_cases hki : k = i
    · subst k; rcases hi with h | h <;> simp [s,h,hpi,hij]
    by_cases hkj : k = j
    · subst k; rcases hj with h | h <;> simp [s,h,hpj,hij.symm]
    · simp [ho k hki hkj,hki,hkj]
  rw [Finset.sum_congr rfl (fun k _ => hform k)] at hh
  simp [Finset.sum_add_distrib] at hh
  by_cases hn : n u = 0
  · have hv := he.mp hn; omega
  · have hv := mt he.mpr hn; omega
lemma axes_signed (g : Orthogonal)
    (ax : ∀ i, ∃ (j : Fin 8) (s : ℝ), (s = 1 ∨ s = -1) ∧ g.symm (bv i) = s • bv j) : g ∈ BC8 := by
  choose p s hs ha using ax
  have hp : Function.Injective p := by
    intro i j hij
    by_contra he
    have h := g.symm.inner_map_map (bv i) (bv j)
    rw [ha i, ha j, hij, real_inner_smul_left, real_inner_smul_right, dot_b, bc, if_pos rfl,
      dot_b, bc, if_neg he] at h
    rcases hs i with h1 | h1 <;> rcases hs j with h2 | h2 <;> norm_num [h1,h2] at h
  refine ⟨s,hs,Equiv.ofBijective p ⟨hp,Finite.surjective_of_injective hp⟩,?_⟩
  intro x i
  change c (g x) i = s i * c x (p i)
  rw [← dot_row, ha, real_inner_smul_left, dot_b]
lemma as_axis {w : Point} {A : Fin 8 → ℤ} (ha : ∀ k, c w k = A k)
    {i : Fin 8} (hi : A i = 1 ∨ A i = -1) (ho : ∀ k, k ≠ i → A k = 0) :
    ∃ (j : Fin 8) (s : ℝ), (s = 1 ∨ s = -1) ∧ w = s • bv j := by
  refine ⟨i,A i,by exact_mod_cast hi,?_⟩
  apply extP
  intro j
  rw [ha,sc,bc]
  by_cases h : j = i
  · subst j; simp
  · simp [h,ho j h]
lemma inv_img {g : Orthogonal} {U W : Set Point} (h : (fun x => g x) '' U = W) : (fun x => g.symm x) '' W = U := by
  rw [← h, Set.image_image]
  simp
lemma grid_stab {P : Set Point} (M : OrbitGrid (V P)) (g : Orthogonal) (hg : (fun x => g x) '' P = P) : g ∈ BC8 := by
  have hf : ∀ x ∈ V P, g x ∈ V P := by
    intro x hx; rw [← hg, ← extreme_equiv]; exact ⟨x,hx,rfl⟩
  have hi : ∀ x ∈ V P, g.symm x ∈ V P := by
    have hi := inv_img hg
    intro x hx; rw [← hi, ← extreme_equiv]; exact ⟨x,hx,rfl⟩
  apply axes_signed
  intro k
  obtain ⟨A,B,h⟩ := grid_columns M g.symm hi k
  rcases budget_int A B (sum_norm_parts (by rw [g.symm.norm_map,norm_b]) A B h) with hA | hB
  · obtain ⟨i,hi,ho,hz⟩ := hA
    exact as_axis (fun j => by rw [h,hz]; simp) hi ho
  · obtain ⟨i,j,hij,hi,hj,ho,hz⟩ := hB
    exfalso
    apply no_mixed M.n B i j hij hi hj ho
    exact grid_irr_test M g hf k B (fun i => by rw [h,hz]; simp)

abbrev IRoot : Set Point := {x | (∀ i, c x i = 0 ∨ c x i = 1 ∨ c x i = -1) ∧ (∑ i, (c x i)^2) = 2}
abbrev HRoot : Set Point := {x | (∀ i, c x i = 1/2 ∨ c x i = -(1/2)) ∧ (∏ i, 2*c x i) = 1}
lemma int_root {i j : Fin 8} (h : i ≠ j) : bv i + bv j ∈ IRoot ∧ bv i - bv j ∈ IRoot := by
  have help (s : ℝ) (hs : s = 1 ∨ s = -1) : bv i + s • bv j ∈ IRoot := by
    have formula (k : Fin 8) : c (bv i + s • bv j) k = if k = i then 1 else if k = j then s else 0 := by
      by_cases hi : k = i
      · subst k; simp [h]
      · simp [hi, mul_ite]
    refine ⟨fun k => ?_, ?_⟩
    · rw [formula]; split_ifs <;> tauto
    · change (∑ k, (c (bv i + s • bv j) k)^2) = 2
      have hf (k : Fin 8) : (c (bv i + s • bv j) k)^2 = if k = i then 1 else if k = j then 1 else 0 := by
        rw [formula]; rcases hs with rfl | rfl <;> split_ifs <;> norm_num
      rw [Finset.sum_congr rfl (fun k _ => hf k), sum_two i j h]
      norm_num
  simpa [sub_eq_add_neg] using And.intro (help 1 (Or.inl rfl)) (help (-1) (Or.inr rfl))
lemma signed_I (g : Orthogonal) (s : Fin 8 → ℝ) (hg : IsSignedPermutation g s) {x : Point} (hx : x ∈ IRoot) : g x ∈ IRoot := by
  rcases hg with ⟨hs,p,hp⟩
  have hp' : ∀ i, c (g x) i = s i * c x (p i) := hp x
  refine ⟨fun i => ?_, ?_⟩
  · rw [hp']; rcases hs i with h | h <;> rcases hx.1 (p i) with h' | h' | h' <;> norm_num [h,h']
  · change (∑ i, (c (g x) i)^2) = 2
    have hf (i : Fin 8) : (c (g x) i)^2 = (c x (p i))^2 := by
      rw [hp']; rcases hs i with h | h <;> simp [h]
    rw [Finset.sum_congr rfl (fun i _ => hf i), Equiv.sum_comp p (fun i => (c x i)^2)]
    exact hx.2
lemma signed_H (g : Orthogonal) (s : Fin 8 → ℝ) (hg : IsSignedPermutation g s) {x : Point} (hx : x ∈ HRoot) :
    (∀ i, c (g x) i = 1/2 ∨ c (g x) i = -(1/2)) ∧ (∏ i, 2*c (g x) i) = ∏ i, s i := by
  rcases hg with ⟨hs,p,hp⟩
  have hp' : ∀ i, c (g x) i = s i * c x (p i) := hp x
  refine ⟨fun i => ?_, ?_⟩
  · rw [hp']; rcases hs i with h | h <;> rcases hx.1 (p i) with h' | h' <;> norm_num [h,h']
  · have hf (i : Fin 8) : 2*c (g x) i = s i * (2*c x (p i)) := by rw [hp']; ring
    rw [Finset.prod_congr rfl (fun i _ => hf i), Finset.prod_mul_distrib, Equiv.prod_comp p (fun i => 2*c x i), hx.2, mul_one]
lemma not_int_of_half {x : Point} (h : ∀ i, c x i = 1/2 ∨ c x i = -(1/2)) : x ∉ IRoot := by
  intro hx
  rcases h 0 with a | a <;> rcases hx.1 0 with b | b | b <;> linarith
lemma e8_finite : e8Roots.Finite := by
  classical
  let T : Finset ℝ := {0, 1, -1, 1/2, -(1/2)}
  have ht : {f : Fin 8 → ℝ | ∀ i, f i ∈ (T : Set ℝ)}.Finite := Set.Finite.pi' (fun _ => T.finite_toSet)
  refine (ht.image pt).subset ?_
  intro x hx
  refine ⟨WithLp.ofLp x, ?_, WithLp.toLp_ofLp _ _⟩
  intro i
  change c x i ∈ T
  rcases hx with h | h
  · rcases h.1 i with h1 | h1 | h1 <;> change c x i = _ at h1 <;> simp [T,h1]
  · rcases h.1 i with h1 | h1 <;> change c x i = _ at h1 <;> simp [T,h1]
lemma d8_e8 {g : Orthogonal} (hg : g ∈ D8) : g ∈ E8 := by
  obtain ⟨s,hg,hs⟩ := hg
  change (fun x => g x) '' e8Roots = e8Roots
  apply (e8_finite.image (fun x => g x)).eq_of_subset_of_encard_le
  · rintro _ ⟨x,hx,rfl⟩
    rcases (show x ∈ IRoot ∨ x ∈ HRoot from hx) with h | h
    · exact Or.inl (signed_I g s hg h)
    · have hh := signed_H g s hg h
      exact Or.inr ⟨hh.1,hh.2.trans hs⟩
  · rw [g.injective.encard_image e8Roots]
lemma e8_maps {g : Orthogonal} (hg : g ∈ E8) {x : Point} (hx : x ∈ e8Roots) : g x ∈ e8Roots := by
  rw [← hg]; exact ⟨x,hx,rfl⟩
lemma e8_id : LinearIsometryEquiv.refl ℝ Point ∈ E8 := by
  change (fun x : Point => x) '' e8Roots = e8Roots
  exact Set.image_id _
lemma e8_comp {g h : Orthogonal} (hg : g ∈ E8) (hh : h ∈ E8) : g.trans h ∈ E8 := by
  change (fun x => h (g x)) '' e8Roots = e8Roots
  rw [← Set.image_image, hg, hh]
lemma e8_inv {g : Orthogonal} (hg : g ∈ E8) : g.symm ∈ E8 := inv_img hg
lemma comp_action {P : Set Point} {g : Orthogonal} (hg : g ∈ E8) (Q : Set Point) (hQ : Q ∈ compound P) :
    ((fun x => g x) '' Q) ∈ compound P := by
  obtain ⟨h,hh,rfl⟩ := hQ
  refine ⟨h.trans g, e8_comp hh hg,?_⟩
  change (fun x => g (h x)) '' P = (fun x => g x) '' (fun x => h x) '' P
  rw [Set.image_image]
lemma base_comp (P : Set Point) : P ∈ compound P := ⟨_, e8_id, Set.image_id P⟩
lemma integral_stab (g : Orthogonal) (hg : ∀ z ∈ IRoot, g z ∈ IRoot) : g ∈ BC8 := by
  apply axes_signed
  intro k
  let w := g.symm (bv k)
  have hgi (z : Point) (hz : z ∈ IRoot) : ∃ m : ℤ, c (g z) k = m := by
    rcases (hg z hz).1 k with h|h|h
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by simpa using h⟩
    · exact ⟨-1,by simpa using h⟩
  have hr (j : Fin 8) : c (g (bv j)) k = c w j := by rw [← dot_row, real_inner_comm, dot_b]
  have ha (i : Fin 8) : ∃ a : ℤ, 2*c w i = a := by
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨u,hu⟩ := hgi _ (int_root hj.symm).1
    obtain ⟨v,hv⟩ := hgi _ (int_root hj.symm).2
    refine ⟨u+v,?_⟩
    rw [map_add] at hu; rw [map_sub] at hv
    change c (g (bv i)) k + c (g (bv j)) k = _ at hu
    change c (g (bv i)) k - c (g (bv j)) k = _ at hv
    rw [hr,hr] at hu hv
    push_cast
    linarith
  choose A ha using ha
  have hp (i j : Fin 8) (hij : i ≠ j) : (A i + A j) % 2 = 0 := by
    obtain ⟨u,hu⟩ := hgi _ (int_root hij).1
    rw [map_add] at hu
    change c (g (bv i)) k + c (g (bv j)) k = _ at hu
    rw [hr,hr] at hu
    have hh : (A i : ℝ)+(A j : ℝ)=2*(u:ℝ) := by linarith [ha i,ha j]
    have hh' : A i + A j = 2*u := by exact_mod_cast hh
    omega
  have wn : ‖w‖ = 1 := (g.symm.norm_map _).trans (norm_b k)
  have hw : ∑ i, (c w i)^2 = 1 := by
    have h := real_inner_self_eq_norm_sq w
    rw [dot,wn,one_pow] at h
    simpa [pow_two] using h
  have he : ∀ i, A i % 2 = 0 := by
    intro i
    by_contra hi
    have hall (j : Fin 8) : A j % 2 ≠ 0 := by
      by_cases hj : j = i
      · simpa [hj] using hi
      · have := hp i j (Ne.symm (show j ≠ i from hj)); omega
    have hs (j : Fin 8) : (1/4:ℝ) ≤ (c w j)^2 := by
      have hne : A j ≠ 0 := by intro h; exact hall j (by simp [h])
      rcases lt_or_gt_of_ne hne with h | h
      · have hn : (A j : ℝ) ≤ -1 := by exact_mod_cast (show A j ≤ -1 by omega)
        nlinarith [ha j, sq_nonneg (c w j+1/2)]
      · have hn : (1:ℝ) ≤ (A j : ℝ) := by exact_mod_cast (show 1 ≤ A j by omega)
        nlinarith [ha j, sq_nonneg (c w j-1/2)]
    have hc := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hs j)
    rw [hw] at hc
    norm_num at hc
  let D : Fin 8 → ℤ := fun j => A j / 2
  have hd (j : Fin 8) : c w j = (D j : ℝ) := by
    have hz : D j * 2 = A j := by dsimp [D]; have := he j; omega
    have hz' : (D j : ℝ)*2 = A j := by exact_mod_cast hz
    linarith [ha j]
  have hD : ∑ j, (2*(D j)^2 + (0:ℤ)^2) = 2 := by
    simp_rw [hd] at hw
    have hr : (∑ j, (2*(D j : ℝ)^2 + (0:ℝ)^2)) = 2 := by
      simp only [zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, ← Finset.mul_sum, hw, mul_one]
    exact_mod_cast hr
  rcases budget_int D (fun _ => 0) hD with ⟨i,hi,hrest,_⟩ | ⟨i,j,hij,hi,hj,hrest,ha'⟩
  · exact as_axis hd hi hrest
  · norm_num at hi
lemma exists_mix {P : Set Point} (hB : VertexTransitiveUnder BC8 P) (hc : (compound P).encard = 135) :
    ∃ r ∈ E8, ∃ x ∈ IRoot, r x ∈ HRoot := by
  by_contra hn
  push Not at hn
  have he : compound P = {P} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (base_comp P))
    intro Q hQ
    obtain ⟨g,hg,rfl⟩ := hQ
    have hgi (x : Point) (hx : x ∈ IRoot) : g x ∈ IRoot := by
      have h := e8_maps hg (Or.inl hx)
      exact (show g x ∈ IRoot ∨ g x ∈ HRoot from h).resolve_right (hn g hg x hx)
    exact Set.mem_singleton_iff.mpr (hB.1 g (integral_stab g hgi))
  rw [he, Set.encard_singleton] at hc
  norm_num at hc
lemma comp_to_E8 {P : Set Point} {f : Orthogonal}
    (hf : ∀ Q ∈ compound P, ((fun x => f x) '' Q) ∈ compound P)
    (hStab : ∀ h : Orthogonal, (fun x => h x) '' P = P → h ∈ BC8)
    (r : Orthogonal) (hr : r ∈ E8) (x : Point) (hx : x ∈ IRoot) (hrx : r x ∈ HRoot) : f ∈ E8 := by
  obtain ⟨g,hg,hfg⟩ := hf P (base_comp P)
  let h := f.trans g.symm
  have hh (Q : Set Point) (hQ : Q ∈ compound P) : ((fun x => h x) '' Q) ∈ compound P := by
    change ((fun x => g.symm (f x)) '' Q) ∈ compound P
    rw [← Set.image_image]
    exact comp_action (e8_inv hg) _ (hf Q hQ)
  have hHP : ((fun x => h x) '' P) = P := by
    change ((fun x => g.symm (f x)) '' P) = P
    rw [← Set.image_image, ← hfg]
    exact inv_img rfl
  obtain ⟨s,hs⟩ := hStab h hHP
  have hp : ∏ i, s i = 1 := by
    by_contra he
    obtain ⟨k,hk,hkr⟩ := hh _ ⟨r,hr,rfl⟩
    let z := (r.trans h).trans k.symm
    have hzP : ((fun x => z x) '' P) = P := by
      have h1 : ((fun x => z x) '' P) = (fun x => k.symm x) '' ((fun x => h x) '' ((fun x => r x) '' P)) := by
        rw [Set.image_image (fun x => h x) (fun x => r x), Set.image_image]
        rfl
      rw [h1, ← hkr]
      exact inv_img rfl
    obtain ⟨s',hs'⟩ := hStab z hzP
    have hc : z x ∈ e8Roots := Or.inl (signed_I z s' hs' hx)
    have hc' : h (r x) ∈ e8Roots := by simpa [z] using e8_maps hk hc
    obtain ⟨hhalf,hprod⟩ := signed_H h s hs hrx
    exact he (hprod.symm.trans ((show h (r x) ∈ IRoot ∨ h (r x) ∈ HRoot from hc').resolve_left (not_int_of_half hhalf)).2)
  have hff : h.trans g = f := by ext x; simp [h]
  exact hff ▸ e8_comp (d8_e8 (show h ∈ D8 from ⟨s,hs,hp⟩)) hg

lemma affine_extreme (e : EuclideanMotion) (P : Set Point) : (fun x => e x) '' V P = V ((fun x => e x) '' P) := by
  have hopen (u v : Point) : (fun x => e x) '' openSegment ℝ u v = openSegment ℝ (e u) (e v) := by
    rw [openSegment_eq_image_lineMap, openSegment_eq_image_lineMap, Set.image_image]
    congr 1
    funext t
    exact e.toAffineEquiv.toAffineMap.apply_lineMap u v t
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨⟨x,hx.1,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ hh
    refine congrArg e (hx.2 hu hv ?_)
    rw [← hopen] at hh
    obtain ⟨t,ht,heq⟩ := hh
    exact (e.injective heq) ▸ ht
  · intro x hx
    refine ⟨e.symm x, ⟨?_, ?_⟩, e.apply_symm_apply x⟩
    · obtain ⟨u,hu,h⟩ := hx.1
      rwa [← h, e.symm_apply_apply]
    · intro u hu v hv h
      apply e.injective
      rw [e.apply_symm_apply]
      apply hx.2 ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
      rw [← hopen]
      exact ⟨e.symm x,h,e.apply_symm_apply x⟩
lemma affine_to_orth (f : EuclideanMotion) {U W : Set Point} (h : (fun x => f x) '' U = W)
    (x : Point) (hx : x ∈ U) (hnx : -x ∈ U) (hw : ∀ y ∈ W, ‖y‖ = ‖x‖) : ∃ g : Orthogonal, ∀ y, f y = g y := by
  let g : Orthogonal := f.linearIsometryEquiv
  have hf (z : Point) : f z = g z + f 0 := by
    have he := f.toAffineEquiv.map_vadd (0 : Point) z
    change f (z + 0) = g z + f 0 at he
    simpa using he
  have h1 := hw (f x) (h ▸ ⟨x,hx,rfl⟩)
  have h2 := hw (f (-x)) (h ▸ ⟨-x,hnx,rfl⟩)
  rw [hf] at h1 h2
  rw [map_neg, neg_add_eq_sub, norm_sub_rev] at h2
  have he := parallelogram_law_with_norm (𝕜 := ℝ) (g x) (f 0)
  rw [h1, h2, g.norm_map] at he
  have h0 : ‖f 0‖ ^ 2 = 0 := by linarith
  exact ⟨g,fun y => by rw [hf, norm_eq_zero.mp (sq_eq_zero_iff.mp h0), add_zero]⟩
lemma vertex_neg {P : Set Point} (hB : VertexTransitiveUnder BC8 P) {x : Point} (hx : x ∈ V P) : -x ∈ V P := by
  have hg : LinearIsometryEquiv.neg ℝ (E := Point) ∈ BC8 := by
    refine ⟨fun _ => -1,fun _ => Or.inr rfl,Equiv.refl _,?_⟩
    intro y i; change -c y i = (-1) * c y i; ring
  exact vertex_map hB hg hx
lemma motion_orth {P : Set Point} (hB : VertexTransitiveUnder BC8 P) {x : Point} (hx : x ∈ V P)
    (f : EuclideanMotion) (hf : ∀ Q ∈ compound P, (fun x => f x) '' Q ∈ compound P) : ∃ g : Orthogonal, ∀ y, f y = g y := by
  obtain ⟨g,_,hg⟩ := hf P (base_comp P)
  have hV : (fun x => f x) '' V P = (fun x => g x) '' V P := by rw [affine_extreme, extreme_equiv, hg]
  apply affine_to_orth f hV x hx (vertex_neg hB hx)
  rintro _ ⟨z,hz,rfl⟩
  rw [g.norm_map, orbit_norm hB hx hz]

lemma root_rat {x : Point} (hx : x ∈ e8Roots) (i : Fin 8) : ∃ a : ℚ, c x i = a := by
  rcases (show x ∈ IRoot ∨ x ∈ HRoot from hx) with h | h
  · rcases h.1 i with h0 | h1 | hn
    · exact ⟨0,by simpa using h0⟩
    · exact ⟨1,by simpa using h1⟩
    · exact ⟨-1,by simpa using hn⟩
  · rcases h.1 i with hp | hn
    · exact ⟨1/2,by push_cast; exact hp⟩
    · exact ⟨-(1/2),by push_cast; exact hn⟩
lemma e8_rat_basis {g : Orthogonal} (hg : g ∈ E8) (i k : Fin 8) : ∃ a : ℚ, c (g (bv i)) k = a := by
  obtain ⟨j,hj⟩ := exists_ne i
  have hx := int_root hj.symm
  obtain ⟨u,hu⟩ := root_rat (e8_maps hg (Or.inl hx.1)) k
  obtain ⟨v,hv⟩ := root_rat (e8_maps hg (Or.inl hx.2)) k
  rw [map_add] at hu; rw [map_sub] at hv
  change c (g (bv i)) k + c (g (bv j)) k = _ at hu
  change c (g (bv i)) k - c (g (bv j)) k = _ at hv
  refine ⟨(u+v)/2,?_⟩
  push_cast
  linarith
lemma e8_rat {g : Orthogonal} (hg : g ∈ E8) (x : Point) (hx : ∀ i, ∃ a : ℚ, c x i = a) (k : Fin 8) :
    ∃ a : ℚ, c (g x) k = a := by
  choose a ha using hx
  choose b hb using fun i => e8_rat_basis hg i k
  refine ⟨∑ i, a i*b i,?_⟩
  calc
    c (g x) k = ∑ i, c x i * c (g (bv i)) k := by
      conv_lhs => rw [← basis_expand x, map_sum, sum_c]
      simp only [map_smul, sc]
    _ = _ := by simp only [ha,hb,Rat.cast_sum,Rat.cast_mul]
lemma different_orbits {x y : Point} {a : ℝ} (ha : 0 < a) (n : Fin 8 → ℕ)
    (hx : ∀ i, c x i = a*(1+Real.sqrt 2*n i)) (hy : ∀ i, c y i = if i = 0 then -c x i else c x i)
    {g : Orthogonal} (hg : g ∈ E8) (h : g x = y) : False := by
  let u := pt (fun _ => 1/2)
  let v := pt (fun i => (n i : ℝ)/2)
  let u' := pt (fun i => flipS 0 i / 2)
  let v' := pt (fun i => flipS 0 i * (n i : ℝ)/2)
  have hxe : x = (2*a) • (u + Real.sqrt 2 • v) := by
    apply extP; intro i
    rw [hx,sc,ac,sc]
    change _ = (2*a) * (1/2 + Real.sqrt 2 * ((n i : ℝ)/2))
    ring
  have hye : y = (2*a) • (u' + Real.sqrt 2 • v') := by
    apply extP; intro i
    rw [hy,sc,ac,sc,hx]
    change _ = (2*a) * (flipS 0 i / 2 + Real.sqrt 2 * (flipS 0 i * (n i : ℝ)/2))
    by_cases hi : i = 0 <;> simp [flipS,hi] <;> ring
  have hU : g u = u' := by
    rw [hxe,hye,map_smul,map_add,map_smul] at h
    have he : g u + Real.sqrt 2 • g v = u' + Real.sqrt 2 • v' := by
      apply extP
      intro i
      have hh := congrArg (fun z : Point => c z i) h
      simp only [sc] at hh
      exact mul_left_cancel₀ (by positivity : 2*a ≠ 0) hh
    apply extP; intro i
    have hh := congrArg (fun z : Point => c z i) he
    simp only [ac,sc] at hh
    obtain ⟨p,hp⟩ := e8_rat hg u (fun _ => ⟨1/2,by change (1:ℝ)/2 = _; push_cast; rfl⟩) i
    obtain ⟨q,hq⟩ := e8_rat hg v (fun j => ⟨(n j : ℚ)/2,by change (n j : ℝ)/2 = _; push_cast; rfl⟩) i
    rw [hp]
    rw [hp,hq] at hh
    have hsg : ∃ s : ℚ, (s : ℝ) = flipS 0 i := by
      rcases flipS_sign 0 i with h | h
      · exact ⟨1,by simp [h]⟩
      · exact ⟨-1,by simp [h]⟩
    obtain ⟨s,hs⟩ := hsg
    change (p : ℝ) = flipS 0 i / 2
    change (p : ℝ) + Real.sqrt 2 * (q : ℝ) = flipS 0 i / 2 + Real.sqrt 2 * (flipS 0 i * (n i : ℝ)/2) at hh
    have hr := (irr_separate (p-s/2) (q-s*(n i : ℚ)/2) (by push_cast; rw [hs]; linarith)).1
    have hq := congrArg (fun r : ℚ => (r : ℝ)) (sub_eq_zero.mp hr)
    push_cast at hq
    exact hq.trans (by rw [hs])
  have hu : u ∈ HRoot := by
    refine ⟨fun _ => Or.inl rfl,?_⟩
    change (∏ _ : Fin 8, (2:ℝ)*(1/2)) = 1
    norm_num
  have hh : u' ∈ e8Roots := hU ▸ e8_maps hg (Or.inr hu)
  have hf (i : Fin 8) : c u' i = 1/2 ∨ c u' i = -(1/2) := by
    change flipS 0 i / 2 = 1/2 ∨ flipS 0 i / 2 = -(1/2)
    rcases flipS_sign 0 i with h | h <;> norm_num [h]
  have hp := ((show u' ∈ IRoot ∨ u' ∈ HRoot from hh).resolve_left (not_int_of_half hf)).2
  change (∏ i, 2 * (flipS 0 i / 2)) = 1 at hp
  have he : (∏ i, 2 * (flipS 0 i / 2)) = -1 := by
    rw [Finset.prod_congr rfl (fun i _ => show 2*(flipS 0 i / 2) = flipS 0 i by ring), flipS_prod]
  rw [he] at hp
  norm_num at hp

end OMA.Mo382396Aux

open OMA.Mo382396Aux

theorem OMA.solution : type_of% @OMA.S_mo_382396.main := by
  intro P hP hB hD hCard hC
  obtain ⟨x,hx,hpos⟩ := positive_vertex hB hD
  obtain ⟨a,ha,n,h0,hn⟩ := grid_seed hP hB x hx hpos
  obtain ⟨M⟩ := orbit_model hB hx a ha n h0 hn
  obtain ⟨y,hy,hyc⟩ := flip_exists hB hx 0
  obtain ⟨f,hf,hfx⟩ := hC x ⟨P,base_comp P,hx⟩ y ⟨P,base_comp P,hy⟩
  have hfa (Q : Set Point) (hQ : Q ∈ compound P) : (fun x => f x) '' Q ∈ compound P := by
    rw [← hf]; exact ⟨Q,hQ,rfl⟩
  obtain ⟨g,hg⟩ := motion_orth hB hx f hfa
  have hgC (Q : Set Point) (hQ : Q ∈ compound P) : (fun x => g x) '' Q ∈ compound P := by
    simpa only [← hg] using hfa Q hQ
  obtain ⟨r,hr,u,hu,hru⟩ := exists_mix hB hCard
  have hgE := comp_to_E8 hgC (grid_stab M) r hr u hu hru
  exact different_orbits ha n hn hyc hgE ((hg x).symm.trans hfx)
