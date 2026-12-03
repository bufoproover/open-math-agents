import OMAStatements.S_mo_355954

open OMA.S_mo_355954
open Polynomial Filter
open scoped Topology

namespace SafeDiskProof

abbrev MP (d : ℕ) := MvPolynomial (Fin d) ℝ
abbrev UP (d : ℕ) := Polynomial (MP d)
noncomputable abbrev spec {d : ℕ} (x : Fin d → ℝ) (p : UP d) := p.map (MvPolynomial.eval x)
noncomputable abbrev cRoots (p : Polynomial ℝ) := (p.map Complex.ofRealHom).roots.toFinset
noncomputable abbrev rRoots (p : Polynomial ℝ) := p.roots.toFinset

def Sgn (v w : ℝ) : Prop := (v < 0 ↔ w < 0) ∧ (v = 0 ↔ w = 0)
lemma Sgn.trans {u v w : ℝ} (h : Sgn u v) (h' : Sgn v w) : Sgn u w :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩
def Signs {d : ℕ} (s : Finset (MP d)) (x y : Fin d → ℝ) : Prop :=
  ∀ p ∈ s, Sgn (MvPolynomial.eval x p) (MvPolynomial.eval y p)

lemma deg_mul_lt {K : Type} [Field K] {a b : Polynomial K} {d : ℕ} (hb : b ≠ 0) :
    (a * b).degree < (d + b.natDegree : ℕ) ↔ a.degree < (d : ℕ) := by
  by_cases ha : a = 0
  · simp [ha]
  rw [degree_eq_natDegree (mul_ne_zero ha hb), natDegree_mul ha hb, degree_eq_natDegree ha]
  exact_mod_cast Nat.add_lt_add_iff_right

set_option maxHeartbeats 2000000 in
lemma syl_rank {K : Type} [Field K] [DecidableEq K] (f g : Polynomial K) (hf : f ≠ 0) (hg : g ≠ 0) :
    (f.sylvester g f.natDegree g.natDegree).rank + (EuclideanDomain.gcd f g).natDegree =
      f.natDegree + g.natDegree := by
  letI := EuclideanDomain.gcdMonoid (Polynomial K)
  let d := EuclideanDomain.gcd f g
  have hd : d ≠ 0 := gcd_ne_zero_of_left hf
  let a := f / d
  let b := g / d
  have hfa : d * a = f := EuclideanDomain.mul_div_cancel' hd (EuclideanDomain.gcd_dvd_left f g)
  have hgb : d * b = g := EuclideanDomain.mul_div_cancel' hd (EuclideanDomain.gcd_dvd_right f g)
  have ha : a ≠ 0 := right_ne_zero_of_mul (hfa ▸ hf)
  have hb : b ≠ 0 := right_ne_zero_of_mul (hgb ▸ hg)
  have hfa' : d.natDegree + a.natDegree = f.natDegree := (natDegree_mul hd ha).symm.trans (congrArg natDegree hfa)
  have hgb' : d.natDegree + b.natDegree = g.natDegree := (natDegree_mul hd hb).symm.trans (congrArg natDegree hgb)
  have hcp : IsCoprime a b := isCoprime_div_gcd_div_gcd hg
  let T := f.sylvesterMap g le_rfl le_rfl
  have hh (p₁ p₂ : Polynomial K) : f * p₂ + g * p₁ = 0 ↔ a * p₂ + b * p₁ = 0 := by
    rw [← hfa, ← hgb, mul_assoc, mul_assoc, ← mul_add, mul_eq_zero, or_iff_right hd]
  have hker (p : degreeLT K f.natDegree × degreeLT K g.natDegree) :
      p ∈ LinearMap.ker T ↔ a * (p.2 : Polynomial K) + b * (p.1 : Polynomial K) = 0 := by
    rw [LinearMap.mem_ker, ← Subtype.val_inj]
    exact hh p.1.val p.2.val
  have bd (t : degreeLT K d.natDegree) :
      ((t : Polynomial K) * a) ∈ degreeLT K f.natDegree := by
    rw [mem_degreeLT, ← hfa', deg_mul_lt ha]
    exact mem_degreeLT.mp t.property
  have bd' (t : degreeLT K d.natDegree) :
      (-(t : Polynomial K) * b) ∈ degreeLT K g.natDegree := by
    rw [mem_degreeLT, ← hgb', deg_mul_lt hb, degree_neg]
    exact mem_degreeLT.mp t.property
  let U : degreeLT K d.natDegree →ₗ[K] LinearMap.ker T :=
    { toFun := fun t => ⟨(⟨_, bd t⟩, ⟨_, bd' t⟩), (hker _).mpr (by dsimp; ring)⟩
      map_add' := fun x y => Subtype.ext (Prod.ext (Subtype.ext (add_mul _ _ _))
        (Subtype.ext (by change -(x.val + y.val) * b = -x.val * b + -y.val * b; ring)))
      map_smul' := fun c x => Subtype.ext (Prod.ext (Subtype.ext (smul_mul_assoc _ _ _))
        (Subtype.ext (by change -(c • x.val) * b = c • (-x.val * b)
                         simp only [neg_mul, smul_mul_assoc, smul_neg]))) }
  have hu : Function.Bijective U := by
    constructor
    · intro x y h
      have hh := congrArg (fun t : LinearMap.ker T => (t.val.1 : Polynomial K)) h
      exact Subtype.ext ((mul_left_inj' ha).mp hh)
    · intro p
      have h := (hker _).mp p.property
      have h₁ : a ∣ b * (p.val.1 : Polynomial K) := ⟨-(p.val.2 : Polynomial K), by linear_combination h⟩
      obtain ⟨t, ht⟩ := hcp.dvd_of_dvd_mul_left h₁
      have h₂ : (p.val.2 : Polynomial K) = -t * b := by
        apply (mul_right_inj' ha).mp
        rw [ht] at h
        linear_combination h
      have h₃ : t ∈ degreeLT K d.natDegree := by
        have hp := mem_degreeLT.mp p.val.1.property
        rw [ht, mul_comm a, ← hfa', deg_mul_lt ha] at hp
        exact mem_degreeLT.mpr hp
      refine ⟨⟨t, h₃⟩, Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext h₂.symm))⟩
      change t * a = (p.val.1 : Polynomial K)
      rw [ht, mul_comm]
  have h₁ := (LinearEquiv.ofBijective U hu).finrank_eq
  have h₂ := LinearMap.finrank_range_add_finrank_ker T
  have h₃ := Module.finrank_eq_card_basis (degreeLT.basis K d.natDegree)
  have h₄ := Module.finrank_eq_card_basis (degreeLT.basisProd K f.natDegree g.natDegree)
  let b₁ := degreeLT.basisProd K f.natDegree g.natDegree
  let b₂ := degreeLT.basis K (f.natDegree + g.natDegree)
  have ht : LinearMap.toMatrix b₁ b₂ T = f.sylvester g f.natDegree g.natDegree :=
    Polynomial.toMatrix_sylvesterMap' f g le_rfl le_rfl
  have h₅ := Matrix.rank_eq_finrank_range_toLin (f.sylvester g f.natDegree g.natDegree) b₂ b₁
  rw [← ht, Matrix.toLin_toMatrix, ht] at h₅
  simp only [Fintype.card_fin] at h₃ h₄
  change _ + d.natDegree = _
  omega

lemma gcd_distinct (p : Polynomial ℂ) (hp : p ≠ 0) (hd : p.derivative ≠ 0) :
    (EuclideanDomain.gcd p p.derivative).natDegree + p.roots.toFinset.card = p.natDegree := by
  classical
  let d := EuclideanDomain.gcd p p.derivative
  letI := EuclideanDomain.gcdMonoid (Polynomial ℂ)
  have hne : d ≠ 0 := gcd_ne_zero_of_left hp
  change d.natDegree + p.roots.toFinset.card = p.natDegree
  rw [(IsAlgClosed.splits d).natDegree_eq_card_roots, (IsAlgClosed.splits p).natDegree_eq_card_roots]
  change d.roots.card + p.roots.dedup.card = _
  rw [← Multiset.card_add]
  congr 1
  apply Multiset.ext.2
  intro x
  rw [Multiset.count_add]
  have he : d.rootMultiplicity x = min (p.rootMultiplicity x) (p.derivative.rootMultiplicity x) := by
    apply Nat.le_antisymm
    · exact le_min ((le_rootMultiplicity_iff hp).2 ((pow_rootMultiplicity_dvd d x).trans (EuclideanDomain.gcd_dvd_left _ _)))
        ((le_rootMultiplicity_iff hd).2 ((pow_rootMultiplicity_dvd d x).trans (EuclideanDomain.gcd_dvd_right _ _)))
    · exact (le_rootMultiplicity_iff hne).2 (EuclideanDomain.dvd_gcd
        ((le_rootMultiplicity_iff hp).1 (min_le_left _ _)) ((le_rootMultiplicity_iff hd).1 (min_le_right _ _)))
  rw [count_roots, count_roots, he, Multiset.count_dedup]
  split_ifs with h
  · have hm := Polynomial.derivative_rootMultiplicity_of_root (Polynomial.isRoot_of_mem_roots h)
    have hh : 0 < p.rootMultiplicity x := by rw [← count_roots]; exact Multiset.count_pos.mpr h
    omega
  · have hh : p.rootMultiplicity x = 0 := by rw [← count_roots]; exact Multiset.count_eq_zero.mpr h
    simp [hh]

lemma rank_roots (p : Polynomial ℝ) (hp : 0 < p.natDegree) :
    (p.sylvester p.derivative p.natDegree (p.natDegree-1)).rank = p.natDegree-1 + (cRoots p).card := by
  have hne : p ≠ 0 := by rintro rfl; simp at hp
  have hder : p.derivative ≠ 0 := by
    intro h
    rw [derivative_eq_zero] at h
    omega
  have h₁ := syl_rank p p.derivative hne hder
  have h₂ := gcd_distinct (p.map Complex.ofRealHom) (Polynomial.map_ne_zero hne)
    (by rw [derivative_map]; exact Polynomial.map_ne_zero hder)
  rw [derivative_map, gcd_map, natDegree_map, natDegree_map] at h₂
  rw [natDegree_derivative] at h₁
  change _ + (cRoots p).card = _ at h₂
  omega

lemma support_fixed {d : ℕ} {x y : Fin d → ℝ} {p : UP d}
    (h : ∀ i ∈ p.support, MvPolynomial.eval x (p.coeff i) = 0 ↔ MvPolynomial.eval y (p.coeff i) = 0) :
    (spec x p).support = (spec y p).support := by
  ext i
  simp only [Polynomial.mem_support_iff, coeff_map]
  by_cases hi : i ∈ p.support
  · exact not_congr (h i hi)
  · simp [notMem_support_iff.mp hi]

lemma coeff_support {d : ℕ} {s : Finset (MP (d+1))} (p : UP d)
    (hp : p ∈ s.image (MvPolynomial.finSuccEquiv ℝ d)) {i : ℕ} (hi : i ∈ p.support) :
    p.coeff i ∈ projectPolynomials s := by
  classical
  unfold projectPolynomials
  apply Finset.mem_union_left
  exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hi⟩

lemma rank_support {d : ℕ} {s : Finset (MP (d+1))} {t : Finset (UP d)}
    (ht : t ⊆ s.image (MvPolynomial.finSuccEquiv ℝ d)) (e : ℕ)
    (he : 0 < e) (he' : e ≤ (t.prod id).natDegree) :
    rankCoefficients (t.prod id) e ⊆ projectPolynomials s := by
  classical
  intro q hq
  unfold projectPolynomials
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_powerset.mpr ht, Finset.mem_biUnion.mpr
    ⟨e, Finset.mem_Icc.mpr ⟨he, he'⟩, hq⟩⟩

lemma gram_nullity {j : Type} [Fintype j] [DecidableEq j] (M : Matrix j j ℝ) :
    M.rank + (M.transpose * M).charpoly.rootMultiplicity 0 = Fintype.card j := by
  classical
  have h : (M.transpose * M).IsHermitian := by
    simpa using Matrix.isHermitian_conjTranspose_mul_self M
  have hc := congrArg (Multiset.count (0 : ℝ)) h.roots_charpoly_eq_eigenvalues
  rw [← Polynomial.count_roots, hc, ← Matrix.rank_transpose_mul_self M, h.rank_eq_card_non_zero_eigs]
  rw [Multiset.count_map]
  change Fintype.card {i // h.eigenvalues i ≠ 0} +
    (Finset.univ.filter (fun i => 0 = h.eigenvalues i)).card = _
  rw [Fintype.card_subtype]
  simpa only [eq_comm (a := (0 : ℝ)), Finset.card_univ, add_comm] using
    (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset j)) (fun i => h.eigenvalues i = 0))

lemma rank_test {d : ℕ} {p : UP d} {e : ℕ} {x y : Fin d → ℝ}
    (h : ∀ q ∈ rankCoefficients p e, MvPolynomial.eval x q = 0 ↔ MvPolynomial.eval y q = 0) :
    ((spec x p).sylvester (spec x p).derivative e (e-1)).rank =
    ((spec y p).sylvester (spec y p).derivative e (e-1)).rank := by
  classical
  let A := p.sylvester p.derivative e (e-1)
  let C := (A.transpose * A).charpoly
  have hC : (spec x C).support = (spec y C).support :=
    support_fixed (fun i hi => h _ (Finset.mem_image_of_mem _ hi))
  have hm (z : Fin d → ℝ) : spec z C =
      ((A.map (MvPolynomial.eval z)).transpose * (A.map (MvPolynomial.eval z))).charpoly := by
    change Polynomial.map (MvPolynomial.eval z) (A.transpose * A).charpoly = _
    rw [← Matrix.charpoly_map]
    congr 1
    exact (RingHom.mapMatrix_apply _ _).symm.trans (by rw [map_mul]; rfl)
  have ht : (spec x C).rootMultiplicity 0 = (spec y C).rootMultiplicity 0 := by
    simp only [rootMultiplicity_eq_natTrailingDegree']
    rw [Polynomial.natTrailingDegree, Polynomial.natTrailingDegree]
    congr 1
    unfold Polynomial.trailingDegree
    rw [hC]
  rw [hm x, hm y] at ht
  have h₁ := gram_nullity (A.map (MvPolynomial.eval x))
  have h₂ := gram_nullity (A.map (MvPolynomial.eval y))
  have hh : (A.map (MvPolynomial.eval x)).rank = (A.map (MvPolynomial.eval y)).rank := by omega
  rw [derivative_map, derivative_map, sylvester_map_map, sylvester_map_map]
  exact hh

structure PF (α : Type) [TopologicalSpace α] where
  p : α → Polynomial ℝ
  deg : ℕ
  hd : ∀ x, (p x).natDegree = deg
  hc : ∀ i, Continuous fun x => (p x).coeff i
  hn : ∀ x, p x ≠ 0

lemma close_root {p : Polynomial ℂ} (ε : ℝ) (hε : 0 < ε) (a : ℂ)
    (h : ‖p.eval a‖ < ‖p.leadingCoeff‖ * ε ^ p.natDegree) :
    ∃ b ∈ p.roots.toFinset, dist a b < ε := by
  classical
  by_contra! hc
  have hs := IsAlgClosed.splits p
  have hprod := Multiset.prod_map_le_prod_map₀ (fun _ : ℂ => ε)
    (fun b => ‖a - b‖) (fun _ _ => hε.le)
    (fun b hb => by rw [← dist_eq_norm]; exact hc b (Multiset.mem_toFinset.mpr hb))
  rw [Multiset.map_const', Multiset.prod_replicate, ← hs.natDegree_eq_card_roots] at hprod
  have hnorm : ‖(p.roots.map fun b => a - b).prod‖ = (p.roots.map fun b => ‖a - b‖).prod :=
    (p.roots.prod_hom' (NormedField.toMulRingNorm ℂ) (fun b : ℂ => a - b)).symm
  rw [hs.eval_eq_prod_roots, norm_mul, hnorm] at h
  exact h.not_ge (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))

lemma continuously_eval {α : Type} [TopologicalSpace α] {K : Type} [NontriviallyNormedField K]
    {P : α → Polynomial K} (d : ℕ) (hd : ∀ y, (P y).natDegree = d)
    (hc : ∀ i, Continuous (fun y => (P y).coeff i)) {z : α → K} (hz : Continuous z) :
    Continuous fun y => (P y).eval (z y) := by
  have h (y : α) : (P y).eval (z y) = ∑ i ∈ Finset.range (d+1), (P y).coeff i * (z y) ^ i := by
    rw [← hd y, ← Polynomial.eval_eq_sum_range]
  simp_rw [h]
  exact continuous_finsetSum _ (fun i _ => (hc i).mul (hz.pow _))

lemma PF.near {α : Type} [TopologicalSpace α] (P : PF α) (x : α) (a : ℂ)
    (ha : a ∈ cRoots (P.p x)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∃ b ∈ cRoots (P.p y), dist a b < ε := by
  let Q (y : α) := (P.p y).map Complex.ofRealHom
  have hd (y : α) : (Q y).natDegree = P.deg := (natDegree_map _).trans (P.hd y)
  have hc (i : ℕ) : Continuous (fun y => (Q y).coeff i) := by
    simp only [Q, coeff_map]
    change Continuous (fun y => (↑((P.p y).coeff i) : ℂ))
    exact Complex.continuous_ofReal.comp (P.hc i)
  have ha' : (Q x).eval a = 0 := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp ha)
  have hev := continuously_eval P.deg hd hc (z := fun _ => a) continuous_const
  have hlc : Continuous (fun y => (Q y).leadingCoeff) := by
    simpa only [Polynomial.leadingCoeff, hd] using hc P.deg
  have hb : ∀ᶠ y in 𝓝 x, ‖(Q y).eval a‖ < ‖(Q y).leadingCoeff‖ * ε ^ P.deg :=
    (hev.norm.continuousAt.eventually_lt (hlc.norm.mul continuous_const).continuousAt) (by
      rw [ha', norm_zero]
      exact mul_pos (norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr
        (Polynomial.map_ne_zero (P.hn x)))) (pow_pos hε _))
  filter_upwards [hb] with y hy
  exact close_root ε hε a (by rwa [hd])

lemma separated {Z : Type} [MetricSpace Z] (s : Finset Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → δ + δ < dist a b := by
  classical
  let t := (s ×ˢ s).filter (fun ab => ab.1 ≠ ab.2)
  let u := insert ε (t.image (fun ab => dist ab.1 ab.2 / 3))
  have hu : u.Nonempty := ⟨ε, Finset.mem_insert_self _ _⟩
  refine ⟨u.min' hu, ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _), ?_⟩
  · have hh := Finset.min'_mem u hu
    rcases Finset.mem_insert.mp hh with hh | hh
    · rwa [hh]
    · obtain ⟨⟨a,b⟩, hab, h⟩ := Finset.mem_image.mp hh
      rw [← h]
      exact div_pos (dist_pos.mpr (Finset.mem_filter.mp hab).2) (by norm_num)
  · intro a ha b hb hn
    have hmem : (a,b) ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩, hn⟩
    have hh := Finset.min'_le u _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem
      (fun ab : Z × Z => dist ab.1 ab.2 / 3) hmem))
    dsimp only at hh
    linarith [dist_pos.mpr hn]

lemma bij_near {Z : Type} [MetricSpace Z] {s t : Finset Z} (hc : s.card = t.card)
    {δ : ℝ} (hs : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → δ + δ < dist a b)
    (hn : ∀ a : s, ∃ b : t, dist (a : Z) (b : Z) < δ) :
    ∃ e : s ≃ t, ∀ a : s, ∀ b : t, dist (a : Z) (b : Z) < δ ↔ e a = b := by
  classical
  choose f hf using hn
  have hu (a c : s) (b : t) (ha : dist (a : Z) (b : Z) < δ) (hc : dist (c : Z) (b : Z) < δ) : a = c := by
    by_contra hh
    have hh' := hs a a.property c c.property (fun h => hh (Subtype.ext h))
    have ht := dist_triangle (a : Z) (b : Z) (c : Z)
    rw [dist_comm (b : Z) (c : Z)] at ht
    linarith
  have hi : Function.Injective f := by
    intro a b h
    exact hu a b (f b) (h ▸ hf a) (hf b)
  have hcard : Fintype.card s = Fintype.card t := by simpa using hc
  have hsur := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, hcard⟩
  let e := Equiv.ofBijective f hsur
  refine ⟨e, fun a b => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨c,rfl⟩ := hsur.2 b
    rw [hu a c (f c) h (hf c)]
    rfl
  · rintro rfl
    exact hf a

lemma conj_root (p : Polynomial ℝ) {z : ℂ} (h : z ∈ cRoots p) : (starRingEnd ℂ) z ∈ cRoots p := by
  classical
  simp only [Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.IsRoot, Polynomial.eval_map] at h ⊢
  refine ⟨h.1, ?_⟩
  let F := starRingEnd ℂ
  have hm : F.comp Complex.ofRealHom = Complex.ofRealHom := by
    ext x
    change star (x : ℂ) = (x : ℂ)
    simp
  have hh := congrArg F h.2
  rw [map_zero, Polynomial.hom_eval₂, hm] at hh
  exact hh

lemma real_root (p : Polynomial ℝ) (u : ℝ) : (u : ℂ) ∈ cRoots p ↔ u ∈ rRoots p := by
  classical
  rw [Multiset.mem_toFinset, Multiset.mem_toFinset]
  by_cases hp : p = 0
  · simp [hp]
  rw [Polynomial.mem_roots_map_of_injective Complex.ofReal_injective hp, Polynomial.mem_roots hp]
  change p.eval₂ Complex.ofRealHom (Complex.ofRealHom u) = 0 ↔ p.eval u = 0
  rw [Polynomial.eval₂_at_apply, map_eq_zero]

lemma real_match (p q : Polynomial ℝ) {δ : ℝ}
    (hs : ∀ a ∈ cRoots p, ∀ b ∈ cRoots p, a ≠ b → δ + δ < dist a b)
    (e : cRoots p ≃ cRoots q)
    (he : ∀ a : cRoots p, ∀ b : cRoots q, dist (a : ℂ) (b : ℂ) < δ ↔ e a = b) :
    ∃ f : rRoots p ≃ rRoots q, StrictMono (fun a : rRoots p => (f a : ℝ)) ∧
      (∀ a : rRoots p, dist (a : ℝ) (f a : ℝ) < δ) ∧
      (∀ (a : rRoots p) (b : ℂ), b ∈ cRoots q → dist (a.val : ℂ) b < δ → b = ((f a).val : ℂ)) := by
  classical
  let sp (a : cRoots p) : cRoots p := ⟨(starRingEnd ℂ) a.val, conj_root _ a.property⟩
  let sq (a : cRoots q) : cRoots q := ⟨(starRingEnd ℂ) a.val, conj_root _ a.property⟩
  have hc (a : cRoots p) : e (sp a) = sq (e a) := by
    apply (he _ _).mp
    change dist ((starRingEnd ℂ) a.val) ((starRingEnd ℂ) (e a).val) < δ
    rw [Complex.dist_conj_conj]
    exact (he _ _).mpr rfl
  let ep (a : rRoots p) : cRoots p := ⟨(a.val : ℂ), (real_root _ _).mpr a.property⟩
  let eq (a : rRoots q) : cRoots q := ⟨(a.val : ℂ), (real_root _ _).mpr a.property⟩
  have hp (a : rRoots p) : ((e (ep a)).val.re : ℂ) = (e (ep a)).val := by
    apply Complex.conj_eq_iff_re.mp
    have hsp : sp (ep a) = ep a := Subtype.ext (by simp [sp, ep])
    exact congrArg Subtype.val ((hc _).symm.trans (congrArg e hsp))
  let F (a : rRoots p) : rRoots q := ⟨(e (ep a)).val.re, (real_root _ _).mp (hp a ▸ (e (ep a)).property)⟩
  have hF (a : rRoots p) : eq (F a) = e (ep a) := Subtype.ext (hp a)
  have hnear (a : rRoots p) : dist (a : ℝ) (F a : ℝ) < δ := by
    rw [← Complex.isometry_ofReal.dist_eq a.val (F a).val]
    exact (he (ep a) (eq (F a))).mpr (hF a).symm
  have hmono : StrictMono (fun a : rRoots p => (F a : ℝ)) := by
    intro a b hab
    change a.val < b.val at hab
    have hsep := hs _ (ep a).property _ (ep b).property (Complex.ofReal_injective.ne hab.ne)
    change δ + δ < dist (a.val : ℂ) (b.val : ℂ) at hsep
    rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hab)] at hsep
    have h₁ := hnear a
    have h₂ := hnear b
    rw [Real.dist_eq, abs_lt] at h₁ h₂
    change (F a).val < (F b).val
    linarith [h₁.1, h₂.2]
  have hsur : Function.Surjective F := by
    intro b
    let a := e.symm (eq b)
    have hh : e a = eq b := e.apply_symm_apply _
    have hq : sq (eq b) = eq b := Subtype.ext (by simp [sq, eq])
    have hsp : sp a = a := e.injective (by rw [hc, hh, hq])
    have hreal : (a.val.re : ℂ) = a.val := Complex.conj_eq_iff_re.mp (congrArg Subtype.val hsp)
    let ar : rRoots p := ⟨a.val.re, (real_root _ _).mp (hreal ▸ a.property)⟩
    have heq : ep ar = a := Subtype.ext hreal
    refine ⟨ar, Subtype.ext (Complex.ofReal_injective ?_)⟩
    exact congrArg Subtype.val ((hF _).trans ((congrArg e heq).trans hh))
  refine ⟨Equiv.ofBijective F ⟨fun a b h => hmono.injective (congrArg Subtype.val h), hsur⟩, hmono, hnear, ?_⟩
  intro a b hb hd
  exact (congrArg Subtype.val ((hF a).trans ((he (ep a) ⟨b,hb⟩).mp hd))).symm

section
variable {α : Type} [TopologicalSpace α]

def Clusters (P : PF α) : Prop := ∀ (x : α) (ε : ℝ), 0 < ε → ∃ δ, 0 < δ ∧ δ ≤ ε ∧
    ∀ᶠ y in 𝓝 x, ∃ f : rRoots (P.p x) ≃ rRoots (P.p y),
      StrictMono (fun a : rRoots (P.p x) => (f a : ℝ)) ∧
      (∀ a : rRoots (P.p x), dist (a : ℝ) (f a : ℝ) < δ) ∧
      (∀ (a : rRoots (P.p x)) (b : ℂ), b ∈ cRoots (P.p y) → dist (a.val : ℂ) b < δ → b = ((f a).val : ℂ))

lemma PF.clusters (P : PF α) (hcard : ∀ x y, (cRoots (P.p x)).card = (cRoots (P.p y)).card) :
    Clusters P := by
  classical
  intro x ε hε
  obtain ⟨δ,hδ,hδε,hs⟩ := separated (cRoots (P.p x)) hε
  have hn : ∀ᶠ y in 𝓝 x, ∀ a ∈ cRoots (P.p x), ∃ b ∈ cRoots (P.p y), dist a b < δ :=
    (Filter.eventually_all_finset _).mpr (fun a ha => P.near x a ha δ hδ)
  refine ⟨δ,hδ,hδε,?_⟩
  filter_upwards [hn] with y hy
  have hsub (a : cRoots (P.p x)) : ∃ b : cRoots (P.p y), dist (a : ℂ) (b : ℂ) < δ := by
    obtain ⟨b,hb,hd⟩ := hy a a.property
    exact ⟨⟨b,hb⟩,hd⟩
  obtain ⟨e,he⟩ := bij_near (hcard x y) hs hsub
  exact real_match (P.p x) (P.p y) hs e he

lemma card_real_constant [PreconnectedSpace α] (P : PF α) (clusters : Clusters P) (x y : α) :
    (rRoots (P.p x)).card = (rRoots (P.p y)).card := by
  have hc : IsLocallyConstant (fun x => (rRoots (P.p x)).card) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    obtain ⟨δ, _, _, h⟩ := clusters z 1 zero_lt_one
    filter_upwards [h] with t ht
    obtain ⟨e, _, _, _⟩ := ht
    simpa using (Fintype.card_congr e.symm)
  exact hc.apply_eq_of_preconnectedSpace x y

noncomputable def rr (P : PF α) {n : ℕ} (h : ∀ x, (rRoots (P.p x)).card = n) (i : Fin n) (x : α) : ℝ :=
  (rRoots (P.p x)).orderEmbOfFin (h x) i

lemma rr_close (P : PF α) {n : ℕ} (h : ∀ x, (rRoots (P.p x)).card = n) {x y : α}
    (e : rRoots (P.p x) ≃ rRoots (P.p y))
    (he : StrictMono (fun a : rRoots (P.p x) => (e a : ℝ))) (i : Fin n) :
    (e ((rRoots (P.p x)).orderIsoOfFin (h x) i) : ℝ) = rr P h i y := by
  have hmono : StrictMono (fun j => (e ((rRoots (P.p x)).orderIsoOfFin (h x) j) : ℝ)) :=
    he.comp ((rRoots (P.p x)).orderIsoOfFin (h x)).strictMono
  exact congrFun (Finset.orderEmbOfFin_unique (h y) (fun j => (e _).property) hmono) i

lemma rr_cont (P : PF α) {n : ℕ} (h : ∀ x, (rRoots (P.p x)).card = n)
    (clusters : Clusters P) (i : Fin n) : Continuous (rr P h i) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ, _, hδ, hnear⟩ := clusters x ε he
  filter_upwards [hnear] with y hy
  obtain ⟨e, hm, he, _⟩ := hy
  rw [dist_comm, ← rr_close P h e hm i]
  exact (he _).trans_le hδ

lemma rr_eventual_zero (P Q : PF α) {n : ℕ} (h : ∀ x, (rRoots (P.p x)).card = n)
    (clusters : Clusters P) (hsub : ∀ x, cRoots (Q.p x) ⊆ cRoots (P.p x)) (i : Fin n) (x : α)
    (hz : (Q.p x).eval (rr P h i x) = 0) : ∀ᶠ y in 𝓝 x, (Q.p y).eval (rr P h i y) = 0 := by
  classical
  obtain ⟨δ, hδ, _, hcs⟩ := clusters x 1 zero_lt_one
  have hm : (rr P h i x : ℂ) ∈ cRoots (Q.p x) := (real_root _ _).mpr
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (Q.hn x)).mpr hz))
  have hs := Q.near x _ hm δ hδ
  filter_upwards [hcs, hs] with y hy hny
  obtain ⟨e, he, _, hu⟩ := hy
  obtain ⟨b, hb, hclose⟩ := hny
  let a := (rRoots (P.p x)).orderIsoOfFin (h x) i
  have hh := hu a b (hsub y hb) hclose
  rw [hh, rr_close P h e he i] at hb
  exact (Polynomial.mem_roots (Q.hn y)).mp (Multiset.mem_toFinset.mp ((real_root _ _).mp hb))

end

noncomputable def lifts (s : Finset ℝ) : Finset ℝ := by
  classical
  exact insert 0 (s ∪ (s.image fun r => r - 1) ∪ (s.image fun r => r + 1) ∪
    ((s.product s).image fun rs => (rs.1 + rs.2) / 2))

lemma gap_choice {α : Type} [TopologicalSpace α] {n : ℕ} (r : α → Fin n ↪o ℝ)
    (hr : ∀ i, Continuous (fun x => r x i)) (x : α) (z : ℝ) :
    ∃ g : α → ℝ, Continuous g ∧
      (∀ y, g y ∈ lifts (Finset.univ.image (r y))) ∧
      ∀ y i, (r x i < z → r y i < g y) ∧ (z < r x i → g y < r y i) := by
  classical
  let L := (Finset.univ : Finset (Fin n)).filter (fun i => r x i < z)
  let U := (Finset.univ : Finset (Fin n)).filter (fun i => z < r x i)
  have hL {i} : i ∈ L ↔ r x i < z := by simp [L]
  have hU {i} : i ∈ U ↔ z < r x i := by simp [U]
  have hm (y : α) (i : Fin n) : r y i ∈ (Finset.univ.image (r y)) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  by_cases hl : L.Nonempty <;> by_cases hu : U.Nonempty
  · let a := L.max' hl
    let b := U.min' hu
    have hab : a < b := (r x).lt_iff_lt.mp ((hL.mp (Finset.max'_mem _ _)).trans (hU.mp (Finset.min'_mem _ _)))
    refine ⟨fun y => (r y a + r y b) / 2, (hr a |>.add (hr b)).div_const _, ?_, ?_⟩
    · intro y
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_right
      have hh : (r y a, r y b) ∈ (Finset.univ.image (r y)).product (Finset.univ.image (r y)) :=
        Finset.mem_product.mpr ⟨hm y a, hm y b⟩
      exact Finset.mem_image_of_mem (fun rs : ℝ × ℝ => (rs.1 + rs.2) / 2) hh
    · intro y i
      have hh := (r y).strictMono hab
      exact ⟨fun hi => lt_of_le_of_lt ((r y).monotone (L.le_max' i (hL.mpr hi))) (by linarith),
        fun hi => lt_of_lt_of_le (by linarith) ((r y).monotone (U.min'_le i (hU.mpr hi)))⟩
  · let a := L.max' hl
    refine ⟨fun y => r y a + 1, (hr a).add continuous_const, ?_, ?_⟩
    · intro y
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun v : ℝ => v + 1) (hm y a))))
    · intro y i
      exact ⟨fun hi => lt_of_le_of_lt ((r y).monotone (L.le_max' i (hL.mpr hi))) (by linarith),
        fun hi => (hu ⟨i,hU.mpr hi⟩).elim⟩
  · let b := U.min' hu
    refine ⟨fun y => r y b - 1, (hr b).sub continuous_const, ?_, ?_⟩
    · intro y
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun v : ℝ => v - 1) (hm y b)))))
    · intro y i
      exact ⟨fun hi => (hl ⟨i,hL.mpr hi⟩).elim,
        fun hi => lt_of_lt_of_le (by linarith) ((r y).monotone (U.min'_le i (hU.mpr hi)))⟩
  · refine ⟨fun _ => 0, continuous_const, fun _ => Finset.mem_insert_self _ _, ?_⟩
    intro y i
    exact ⟨fun hi => (hl ⟨i,hL.mpr hi⟩).elim, fun hi => (hu ⟨i,hU.mpr hi⟩).elim⟩

lemma ordered_graph {α : Type} [TopologicalSpace α] {ι : Type}
    (P : PF α) (Q : ι → PF α) {n : ℕ} (r : α → Fin n ↪o ℝ)
    (hm : ∀ y u, u ∈ rRoots (P.p y) ↔ ∃ i, r y i = u)
    (hf : ∀ i y j, ((Q j).p y).eval (r y i) = 0 →
      ∀ᶠ t in 𝓝 y, ((Q j).p t).eval (r t i) = 0)
    (hs : ∀ y j, rRoots ((Q j).p y) ⊆ rRoots (P.p y))
    (hr : ∀ i, Continuous fun y => r y i) (x : α) (z : ℝ) :
    ∃ g : α → ℝ, Continuous g ∧ (∀ y, g y ∈ lifts (rRoots (P.p y))) ∧
      (∀ y j, ((Q j).p y).eval (g y) = 0 → ∀ᶠ t in 𝓝 y, ((Q j).p t).eval (g t) = 0) ∧
      (∀ u ∈ Set.uIcc z (g x), ∀ j, ((Q j).p x).eval u = 0 → g x = z) := by
  classical
  have he (y : α) : Finset.univ.image (r y) = rRoots (P.p y) := by
    ext u
    simpa [Finset.mem_image] using (hm y u).symm
  by_cases hz : z ∈ rRoots (P.p x)
  · obtain ⟨i, hi⟩ := (hm x z).mp hz
    refine ⟨fun y => r y i, hr i, fun y => Finset.mem_insert_of_mem ?_, fun y j => hf i y j, fun _ _ _ _ => hi⟩
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    exact (hm y _).mpr ⟨i,rfl⟩
  · obtain ⟨g,hg,hmem,hnear⟩ := gap_choice r hr x z
    have hgap (i : Fin n) : r x i < z ∨ z < r x i :=
      Ne.lt_or_gt (fun h => hz ((hm x z).mpr ⟨i,h⟩))
    have hroots (y : α) (u : ℝ) (h : ∀ i, (r x i < z → r y i < u) ∧ (z < r x i → u < r y i)) (j : ι) :
        ((Q j).p y).eval u ≠ 0 := by
      intro hh
      obtain ⟨i, rfl⟩ := (hm y u).mp (hs y j (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ((Q j).hn y)).mpr hh)))
      rcases hgap i with hi | hi
      · exact (lt_irrefl _) ((h i).1 hi)
      · exact (lt_irrefl _) ((h i).2 hi)
    refine ⟨g,hg,fun y => he y ▸ hmem y, fun y j h => (hroots y (g y) (hnear y) j h).elim, ?_⟩
    intro u hu j h
    have hb : min z (g x) ≤ u ∧ u ≤ max z (g x) := hu
    apply (hroots x u ?_ j h).elim
    exact fun i => ⟨fun hi => (lt_min hi ((hnear x i).1 hi)).trans_le hb.1,
      fun hi => hb.2.trans_lt (max_lt hi ((hnear x i).2 hi))⟩

lemma neg_constant {α : Type} [TopologicalSpace α] [PreconnectedSpace α] {f : α → ℝ}
    (hf : Continuous f) (hz : ∀ x, f x = 0 → ∀ᶠ y in 𝓝 x, f y = 0) (x y : α) : Sgn (f x) (f y) := by
  have h : IsLocallyConstant (fun x => (f x < 0, f x = 0)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    rcases lt_trichotomy (f x) 0 with hlt | heq | hgt
    · have he := hf.continuousAt.eventually_lt continuousAt_const hlt
      filter_upwards [he] with y hy
      simp [hy, hlt, hy.ne, hlt.ne]
    · filter_upwards [hz x heq] with y hy
      simp [hy, heq]
    · have he := continuousAt_const.eventually_lt hf.continuousAt hgt
      filter_upwards [he] with y hy
      simp [hy.not_gt, hgt.not_gt, hy.ne', hgt.ne']
  have he := h.apply_eq_of_preconnectedSpace x y
  exact ⟨iff_of_eq (congrArg Prod.fst he), iff_of_eq (congrArg Prod.snd he)⟩

lemma segment_sign (q : Polynomial ℝ) {u v : ℝ}
    (h : ∀ w ∈ Set.uIcc u v, q.eval w = 0 → v = u)
    (w : ℝ) (hw : w ∈ Set.uIcc u v) : Sgn (q.eval u) (q.eval w) := by
  let U := Set.uIcc u v
  letI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp isPreconnected_uIcc
  have hh (a : U) (ha : q.eval a.val = 0) : ∀ᶠ b : U in 𝓝 a, q.eval b.val = 0 := by
    have he := h a.val a.property ha
    apply Filter.Eventually.of_forall
    intro b
    have hab : b.val = a.val := by
      have hb : b.val = u := by simpa [U, he] using b.property
      have ha' : a.val = u := by simpa [U, he] using a.property
      exact hb.trans ha'.symm
    rwa [hab]
  exact neg_constant (q.continuous.comp continuous_subtype_val) hh ⟨u,Set.left_mem_uIcc⟩ ⟨w,hw⟩

lemma spec_prod {d : ℕ} (x : Fin d → ℝ) (s : Finset (UP d)) :
    spec x (s.prod id) = ∏ p ∈ s, spec x p := by
  exact map_prod (Polynomial.mapRingHom (MvPolynomial.eval x)) id s

noncomputable def family {d : ℕ} {C : Set (Fin d → ℝ)} (x : C) (p : UP d)
    (hd : ∀ b : C, (spec b.val p).natDegree = (spec x.val p).natDegree)
    (hn : ∀ b : C, spec b.val p ≠ 0) : PF C :=
  ⟨fun b => spec b.val p, (spec x.val p).natDegree, hd,
    fun i => by simpa only [coeff_map, Function.comp_def] using (MvPolynomial.continuous_eval (p.coeff i)).comp continuous_subtype_val,
    hn⟩

lemma cRoots_subset {p q : Polynomial ℝ} (hq : q ≠ 0) (h : p ∣ q) : cRoots p ⊆ cRoots q := by
  classical
  intro z hz
  simp only [Multiset.mem_toFinset, Polynomial.mem_roots'] at hz ⊢
  exact ⟨Polynomial.map_ne_zero hq, hz.2.dvd (Polynomial.map_dvd _ h)⟩

lemma roots_union {d : ℕ} (s : Finset (UP d)) (t : Finset (UP d)) (x : Fin d → ℝ)
    (ht : t ⊆ s) (h : ∀ p ∈ s, p ∈ t ↔ spec x p ≠ 0) :
    rRoots (spec x (t.prod id)) = s.biUnion (fun p => rRoots (spec x p)) := by
  classical
  have hne : ∀ p ∈ t, spec x p ≠ 0 := fun p hp => (h p (ht hp)).mp hp
  ext z
  rw [Finset.mem_biUnion, spec_prod]
  simp only [Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.isRoot_prod]
  exact ⟨fun ⟨_, p, hp, hz⟩ => ⟨p, ht hp, hne p hp, hz⟩,
    fun ⟨p,hp,hn,hz⟩ => ⟨Finset.prod_ne_zero_iff.mpr hne, p, (h p hp).mpr hn, hz⟩⟩

set_option maxHeartbeats 2000000 in
lemma stack (d : ℕ) (ps : Finset (MP (d+1))) (B : Set (Fin d → ℝ)) (x : B) (u : ℝ)
    (hB : IsPreconnected B) (hsg : ∀ b : B, Signs (projectPolynomials ps) x.val b.val) :
    ∃ g : B → ℝ, Continuous g ∧
      (∀ b, g b ∈ lifts ((ps.image (MvPolynomial.finSuccEquiv ℝ d)).biUnion (fun p => rRoots (spec b.val p)))) ∧
      (∀ b, Signs ps (Fin.cons u x.val) (Fin.cons (g b) b.val)) ∧
      (∀ v ∈ Set.uIcc u (g x), Signs ps (Fin.cons u x.val) (Fin.cons v x.val)) := by
  classical
  letI : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp hB
  let qs := ps.image (MvPolynomial.finSuccEquiv ℝ d)
  let t := qs.filter (fun p => spec x.val p ≠ 0)
  let p := t.prod id
  have ht : t ⊆ qs := Finset.filter_subset _ _
  have hSup (q : UP d) (hq : q ∈ qs) (b : B) : (spec x.val q).support = (spec b.val q).support :=
    support_fixed (fun i hi => (hsg b _ (coeff_support q hq hi)).2)
  have hd (q : UP d) (hq : q ∈ qs) (b : B) : (spec b.val q).natDegree = (spec x.val q).natDegree := by
    simp only [natDegree, degree, hSup q hq b]
  have hact (q : UP d) (hq : q ∈ qs) (b : B) : q ∈ t ↔ spec b.val q ≠ 0 := by
    rw [Finset.mem_filter, and_iff_right hq]
    apply not_congr
    calc
      spec x.val q = 0 ↔ (spec x.val q).support = ∅ := Polynomial.support_eq_empty.symm
      _ ↔ (spec b.val q).support = ∅ := by rw [hSup q hq b]
      _ ↔ spec b.val q = 0 := Polynomial.support_eq_empty
  have hn (b : B) (q : UP d) (hq : q ∈ t) : spec b.val q ≠ 0 := (hact q (ht hq) b).mp hq
  have hnd (b : B) : (spec b.val p).natDegree = (spec x.val p).natDegree := by
    change (spec b.val (t.prod id)).natDegree = (spec x.val (t.prod id)).natDegree
    rw [spec_prod, spec_prod, Polynomial.natDegree_prod _ _ (hn b), Polynomial.natDegree_prod _ _ (hn x)]
    exact Finset.sum_congr rfl (fun q hq => hd q (ht hq) b)
  have hnp (b : B) : spec b.val p ≠ 0 := by
    change spec b.val (t.prod id) ≠ 0
    rw [spec_prod, Finset.prod_ne_zero_iff]
    exact hn b
  let P := family x p hnd hnp
  let Q (q : t) := family x q.val (hd q.val (ht q.property)) (fun b => hn b q.val q.property)
  have hsC (b : B) (q : t) : cRoots ((Q q).p b) ⊆ cRoots (P.p b) :=
    cRoots_subset (P.hn b) (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem id q.property))
  have hsR (b : B) (q : t) : rRoots ((Q q).p b) ⊆ rRoots (P.p b) := fun r hr =>
    (real_root _ r).mp (hsC b q ((real_root _ r).mpr hr))
  have hCard (b : B) : (cRoots (P.p x)).card = (cRoots (P.p b)).card := by
    have hd' (y : B) : (spec y.val p).natDegree = P.deg := P.hd y
    by_cases h0 : P.deg = 0
    · have hz (y : B) : (cRoots (P.p y)).card = 0 := by
        apply Nat.eq_zero_of_le_zero
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq
          ((natDegree_map _).trans ((P.hd y).trans h0)))
      rw [hz x, hz b]
    · have hp0 := Nat.pos_of_ne_zero h0
      have hrc : rankCoefficients p P.deg ⊆ projectPolynomials ps :=
        rank_support ht P.deg hp0 ((hd' x).symm ▸ Polynomial.natDegree_map_le)
      have h := rank_test (p := p) (e := P.deg) (x := x.val) (y := b.val) (fun q hq => (hsg b q (hrc hq)).2)
      have h₁ := rank_roots (spec x.val p) (by rwa [hd' x])
      have h₂ := rank_roots (spec b.val p) (by rwa [hd' b])
      rw [hd' x] at h₁
      rw [hd' b] at h₂
      change _ = P.deg - 1 + (cRoots (P.p x)).card at h₁
      change _ = P.deg - 1 + (cRoots (P.p b)).card at h₂
      omega
  have hcl := P.clusters (fun a b => (hCard a).symm.trans (hCard b))
  let N := (rRoots (P.p x)).card
  have hc (b : B) : (rRoots (P.p b)).card = N := card_real_constant P hcl b x
  let r (b : B) : Fin N ↪o ℝ := (rRoots (P.p b)).orderEmbOfFin (hc b)
  have hm (b : B) (v : ℝ) : v ∈ rRoots (P.p b) ↔ ∃ i, r b i = v := by
    constructor
    · intro hv
      let i := ((rRoots (P.p b)).orderIsoOfFin (hc b)).symm ⟨v,hv⟩
      exact ⟨i, congrArg Subtype.val (((rRoots (P.p b)).orderIsoOfFin (hc b)).apply_symm_apply ⟨v,hv⟩)⟩
    · rintro ⟨i,rfl⟩
      exact ((rRoots (P.p b)).orderIsoOfFin (hc b) i).property
  obtain ⟨g,hg,hgm,hgz,hvz⟩ := ordered_graph P Q r hm
    (fun i b q => rr_eventual_zero P (Q q) hc hcl (fun y => hsC y q) i b) hsR
    (rr_cont P hc hcl) x u
  have hV (q : t) (v : ℝ) (hv : v ∈ Set.uIcc u (g x)) :
      Sgn (((Q q).p x).eval u) (((Q q).p x).eval v) :=
    segment_sign _ (fun w hw hz => hvz w hw q hz) v hv
  have hG (q : t) (b : B) : Sgn (((Q q).p x).eval u) (((Q q).p b).eval (g b)) :=
    (hV q _ Set.right_mem_uIcc).trans
      (neg_constant (continuously_eval _ (Q q).hd (Q q).hc hg) (fun y => hgz y q) x b)
  have h0 (q : UP d) (hq : q ∈ qs) (hqt : q ∉ t) (b : B) : spec b.val q = 0 :=
    not_ne_iff.mp (mt (hact q hq b).mpr hqt)
  refine ⟨g,hg,?_,?_,?_⟩
  · intro b
    have h := roots_union qs t b.val ht (fun q hq => hact q hq b)
    exact h ▸ hgm b
  · intro b f hf
    rw [MvPolynomial.eval_eq_eval_mv_eval', MvPolynomial.eval_eq_eval_mv_eval']
    let q := (MvPolynomial.finSuccEquiv ℝ d) f
    have hq : q ∈ qs := Finset.mem_image_of_mem _ hf
    by_cases hqt : q ∈ t
    · exact hG ⟨q,hqt⟩ b
    · change Sgn ((spec x.val q).eval u) ((spec b.val q).eval (g b))
      simp [Sgn, h0 q hq hqt x, h0 q hq hqt b]
  · intro v hv f hf
    rw [MvPolynomial.eval_eq_eval_mv_eval', MvPolynomial.eval_eq_eval_mv_eval']
    let q := (MvPolynomial.finSuccEquiv ℝ d) f
    have hq : q ∈ qs := Finset.mem_image_of_mem _ hf
    by_cases hqt : q ∈ t
    · exact hV ⟨q,hqt⟩ v hv
    · change Sgn ((spec x.val q).eval u) ((spec x.val q).eval v)
      simp [Sgn, h0 q hq hqt x]

lemma lift_test {d : ℕ} (ps : Finset (MP (d+1))) (x : Fin d → ℝ) (z : ℝ)
    (hx : x ∈ signSamples d (projectPolynomials ps))
    (hz : z ∈ lifts ((ps.image (MvPolynomial.finSuccEquiv ℝ d)).biUnion (fun p => rRoots (spec x p)))) :
    Fin.cons z x ∈ signSamples (d+1) ps := by
  classical
  rw [signSamples, Finset.mem_biUnion]
  have heq : ps.biUnion (fun p => rRoots (spec x ((MvPolynomial.finSuccEquiv ℝ d) p))) =
      (ps.image (MvPolynomial.finSuccEquiv ℝ d)).biUnion (fun p => rRoots (spec x p)) := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨p,hp,ha⟩
      exact ⟨_,⟨p,hp,rfl⟩,ha⟩
    · rintro ⟨_,⟨p,hp,rfl⟩,ha⟩
      exact ⟨p,hp,ha⟩
  exact ⟨x,hx,Finset.mem_image.mpr ⟨z, heq.symm ▸ hz, rfl⟩⟩

lemma cons_cont {α : Type} [TopologicalSpace α] {d : ℕ} {g : α → ℝ} {h : α → Fin d → ℝ}
    (hg : Continuous g) (hh : Continuous h) : Continuous (fun t => (Fin.cons (g t) (h t) : Fin (d+1) → ℝ)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hg
  · simpa [Function.comp_def] using (continuous_apply j).comp hh

lemma cells (d : ℕ) (ps : Finset (MP d)) (z : Fin d → ℝ) :
    ∃ y ∈ signSamples d ps, ∃ B : Set (Fin d → ℝ), IsPreconnected B ∧
      z ∈ B ∧ y ∈ B ∧ ∀ b ∈ B, Signs ps z b := by
  classical
  induction d with
  | zero =>
    have hz : z = (fun _ => 0) := Subsingleton.elim _ _
    refine ⟨z, ?_, {z}, isPreconnected_singleton, Set.mem_singleton _, Set.mem_singleton _, ?_⟩
    · simp [signSamples, hz]
    · rintro b (rfl : b = z) p hp
      exact ⟨Iff.rfl,Iff.rfl⟩
  | succ d ih =>
    let u := z 0
    let x := Fin.tail z
    have hz : Fin.cons u x = z := Fin.cons_self_tail z
    obtain ⟨y,hy,B,hB,hxB,hyB,hs⟩ := ih (projectPolynomials ps) x
    let bx : B := ⟨x,hxB⟩
    let by' : B := ⟨y,hyB⟩
    letI : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp hB
    obtain ⟨g,hg,hgm,hgs,hvs⟩ := stack d ps B bx u hB (fun b => hs b.val b.property)
    let graph := Set.range (fun b : B => (Fin.cons (g b) b.val : Fin (d+1) → ℝ))
    let vert := (fun v => (Fin.cons v x : Fin (d+1) → ℝ)) '' Set.uIcc u (g bx)
    let w : Fin (d+1) → ℝ := Fin.cons (g by') y
    have hgraph : IsPreconnected graph := isPreconnected_range (cons_cont hg continuous_subtype_val)
    have hvert : IsPreconnected vert := isPreconnected_uIcc.image _ (cons_cont continuous_id continuous_const).continuousOn
    refine ⟨w, lift_test ps y (g by') hy (hgm by'), graph ∪ vert, ?_, ?_, Or.inl ⟨by',rfl⟩, ?_⟩
    · exact hgraph.union (Fin.cons (g bx) x) ⟨bx,rfl⟩ ⟨g bx, Set.right_mem_uIcc, rfl⟩ hvert
    · exact Or.inr ⟨u,Set.left_mem_uIcc,hz⟩
    · intro b hb
      rcases hb with ⟨c,rfl⟩ | ⟨v,hv,rfl⟩
      · exact hz ▸ hgs c
      · exact hz ▸ hvs v hv

abbrev Center := EuclideanSpace ℝ (Fin 2)

def coords {m : ℕ} (x : Fin (m + m) → ℝ) (i : Fin m) : Center :=
  WithLp.toLp 2 ![x (Fin.castAdd m i), x (Fin.natAdd m i)]

lemma dist_sq (p q : Center) :
    dist p q ^ 2 = (p.ofLp 0 - q.ofLp 0) ^ 2 + (p.ofLp 1 - q.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma packing_bound {a R : ℝ} {k : ℕ} {s : Finset Center}
    (hs : SafePacking a R k s) : s.card ≤ (Nat.ceil a + 1) ^ 2 := by
  classical
  let f (p : Center) : ℕ × ℕ := (⌊p.ofLp 0⌋₊, ⌊p.ofLp 1⌋₊)
  have hmem {p} (hp : p ∈ s) (i : Fin 2) : ⌊p.ofLp i⌋₊ ∈ Finset.range (Nat.ceil a + 1) := by
    have h := (hs.1 p hp i).2
    apply Finset.mem_range.mpr
    have hh : ⌊p.ofLp i⌋₊ ≤ ⌈a⌉₊ :=
      (Nat.floor_mono (show p.ofLp i ≤ a by linarith)).trans (Nat.floor_le_ceil a)
    omega
  have hf : Set.InjOn f (↑s : Set _) := by
    intro p hp q hq he
    by_contra hn
    have hdist := hs.2.1 p hp q hq hn
    have coord (i : Fin 2) (heq : ⌊p.ofLp i⌋₊ = ⌊q.ofLp i⌋₊) :
        (p.ofLp i - q.ofLp i)^2 ≤ 1 := by
      have hp0 : 0 ≤ p.ofLp i := (zero_le_one.trans (hs.1 p hp i).1)
      have hq0 : 0 ≤ q.ofLp i := (zero_le_one.trans (hs.1 q hq i).1)
      have h₁ := Nat.floor_le hp0
      have h₂ := Nat.floor_le hq0
      have h₃ := Nat.lt_floor_add_one (p.ofLp i)
      have h₄ := Nat.lt_floor_add_one (q.ofLp i)
      rw [heq] at h₁ h₃
      nlinarith [mul_nonneg (show 0 ≤ 1 + (p.ofLp i - q.ofLp i) by linarith)
        (show 0 ≤ 1 - (p.ofLp i - q.ofLp i) by linarith)]
    have h₀ := coord 0 (congrArg Prod.fst he)
    have h₁ := coord 1 (congrArg Prod.snd he)
    have h₂ := dist_sq p q
    nlinarith
  calc
    s.card = (s.image f).card := (Finset.card_image_of_injOn hf).symm
    _ ≤ ((Finset.range (Nat.ceil a + 1)).product (Finset.range (Nat.ceil a + 1))).card := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_product.mpr ⟨hmem hp 0, hmem hp 1⟩
    _ = _ := by simp [pow_two]

lemma eval_sq {m : ℕ} (x : Fin (m + m) → ℝ) (i j : Fin m) :
    MvPolynomial.eval x (squaredDistancePolynomial i j) = dist (coords x i) (coords x j) ^ 2 := by
  rw [dist_sq]
  simp [squaredDistancePolynomial, coords, Matrix.cons_val_one]

lemma mem_dist {a R : ℝ} {m : ℕ} (i j : Fin m) :
    squaredDistancePolynomial i j - 4 ∈ packingPolynomials a R m := by
  classical
  unfold packingPolynomials
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨(i,j),rfl⟩)

set_option maxHeartbeats 2000000 in
lemma sampled_transport {a R : ℝ} {k m : ℕ} {x y : Fin (m + m) → ℝ}
    (hR : 0 < R) (hx : SafePacking a R k (sampledCenters m x))
    (hc : (sampledCenters m x).card = m)
    (hs : ∀ p ∈ packingPolynomials a R m, MvPolynomial.eval x p < 0 ↔ MvPolynomial.eval y p < 0) :
    (sampledCenters m y).card = m ∧ SafePacking a R k (sampledCenters m y) := by
  classical
  have hxinj : Function.Injective (coords x) := by
    have he : ((Finset.univ : Finset (Fin m)).image (coords x)).card = (Finset.univ : Finset (Fin m)).card :=
      hc.trans (by simp)
    simpa using Finset.card_image_iff.mp he
  have hmem (z : Fin (m + m) → ℝ) (i : Fin m) : coords z i ∈ sampledCenters m z :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hdist (i j : Fin m) (hij : i ≠ j) : 2 ≤ dist (coords y i) (coords y j) := by
    have hxij := hx.2.1 _ (hmem x i) _ (hmem x j) (hxinj.ne hij)
    have hpoly := hs _ (mem_dist i j)
    simp only [map_sub, map_ofNat, eval_sq, sub_neg] at hpoly
    have ht : (2:ℝ)^2 = 4 := by norm_num
    rw [← ht, sq_lt_sq₀ dist_nonneg (by norm_num : 0 ≤ (2:ℝ)), sq_lt_sq₀ dist_nonneg (by norm_num : 0 ≤ (2:ℝ))] at hpoly
    exact not_lt.mp (mt hpoly.mpr (not_lt.mpr hxij))
  have hyinj : Function.Injective (coords y) := by
    intro i j he
    by_contra hh
    have := hdist i j hh
    rw [he, dist_self] at this
    norm_num at this
  have hclose (i j : Fin m) : dist (coords x i) (coords x j) < R ↔ dist (coords y i) (coords y j) < R := by
    have hpoly := hs (squaredDistancePolynomial i j - MvPolynomial.C (R^2)) (by
      unfold packingPolynomials
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨(i,j),rfl⟩)
    simp only [map_sub, MvPolynomial.eval_C, eval_sq, sub_neg] at hpoly
    rwa [sq_lt_sq₀ dist_nonneg hR.le, sq_lt_sq₀ dist_nonneg hR.le] at hpoly
  have hcoords (j : Fin (m + m)) (h : x j ∈ Set.Icc 1 (a - 1)) : y j ∈ Set.Icc 1 (a - 1) := by
    have h₁ := hs (MvPolynomial.X j - 1) (by
      unfold packingPolynomials
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inl (Or.inl ⟨j,rfl⟩)))
    have h₂ := hs (MvPolynomial.C (a-1) - MvPolynomial.X j) (by
      unfold packingPolynomials
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inl (Or.inr ⟨j,rfl⟩)))
    simp only [map_sub, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X, sub_neg] at h₁ h₂
    exact ⟨not_lt.mp (mt h₁.mpr (not_lt.mpr h.1)), not_lt.mp (mt h₂.mpr (not_lt.mpr h.2))⟩
  have hfilter (z : Fin (m + m) → ℝ) (hinj : Function.Injective (coords z)) (i : Fin m) :
      ((sampledCenters m z).filter (fun q => q ≠ coords z i ∧ dist (coords z i) q < R)).card =
      ((Finset.univ : Finset (Fin m)).filter (fun j => j ≠ i ∧ dist (coords z i) (coords z j) < R)).card := by
    change (((Finset.univ : Finset (Fin m)).image (coords z)).filter _).card = _
    rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
    simp only [Ne, hinj.eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((Finset.univ : Finset (Fin m)).image (coords y)).card = m
    rw [Finset.card_image_of_injective _ hyinj, Finset.card_univ, Fintype.card_fin]
  · intro p hp j
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    have hh := hx.1 _ (hmem x i) j
    fin_cases j
    · exact hcoords (Fin.castAdd m i) hh
    · exact hcoords (Fin.natAdd m i) hh
  · intro p hp q hq hpq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact hdist i j (ne_of_apply_ne (coords y) hpq)
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    change ((sampledCenters m y).filter (fun q => q ≠ coords y i ∧ dist (coords y i) q < R)).card ≤ k - 1
    have hh := hx.2.2 _ (hmem x i)
    rw [hfilter x hxinj i] at hh
    rw [hfilter y hyinj i]
    convert hh using 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hclose i j]

lemma encode {m : ℕ} (s : Finset Center) (hc : s.card = m) :
    ∃ x : Fin (m + m) → ℝ, sampledCenters m x = s := by
  classical
  let e : Fin m ≃ s := Fintype.equivOfCardEq (by simp [hc])
  let x : Fin (m + m) → ℝ := Fin.addCases (fun i => (e i).val.ofLp 0) (fun i => (e i).val.ofLp 1)
  have h (i : Fin m) : coords x i = (e i).val := by
    apply WithLp.ofLp_injective 2
    funext j
    fin_cases j
    · simp [x, coords]
    · change x (Fin.natAdd m i) = (e i).val.ofLp 1
      exact Fin.addCases_right i
  refine ⟨x, Finset.ext fun p => ?_⟩
  change p ∈ (Finset.univ : Finset (Fin m)).image (coords x) ↔ _
  constructor
  · intro hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    simpa [h] using (e i).property
  · intro hp
    refine Finset.mem_image.mpr ⟨e.symm ⟨p, hp⟩, Finset.mem_univ _, ?_⟩
    simp [h]

lemma packing_final (a R : ℝ) (k : ℕ) (hR : 0 < R) :
    IsGreatest {m : ℕ | ∃ s, SafePacking a R k s ∧ s.card = m} (packingNumber a R k) := by
  classical
  let b := (Nat.ceil a + 1)^2
  let F := (Finset.range (b+1)).filter fun m =>
    ((signSamples (m+m) (packingPolynomials a R m)).filter fun x =>
      (sampledCenters m x).card = m ∧ SafePacking a R k (sampledCenters m x)).Nonempty
  change IsGreatest _ (F.sup id)
  have hin (m) : m ∈ F ↔ ∃ s, SafePacking a R k s ∧ s.card = m := by
    constructor
    · intro hm
      rcases (Finset.mem_filter.mp hm).2 with ⟨x,hx⟩
      obtain ⟨hcard,hs⟩ := (Finset.mem_filter.mp hx).2
      exact ⟨sampledCenters m x,hs,hcard⟩
    · rintro ⟨s,hs,hm⟩
      have hb := packing_bound hs
      have hr : m ∈ Finset.range (b+1) := Finset.mem_range.mpr (by change m < (Nat.ceil a + 1)^2+1; omega)
      obtain ⟨x,hx⟩ := encode s hm
      obtain ⟨y,hy,B,_,_,hyB,hsg⟩ := cells (m+m) (packingPolynomials a R m) x
      have h := sampled_transport hR (hx.symm ▸ hs) (hx.symm ▸ hm) (fun p hp => (hsg y hyB p hp).1)
      exact Finset.mem_filter.mpr ⟨hr,⟨y,Finset.mem_filter.mpr ⟨hy,h⟩⟩⟩
  have hne : F.Nonempty := ⟨0,(hin 0).mpr ⟨∅,by simp [SafePacking],Finset.card_empty⟩⟩
  obtain ⟨m,hm,he⟩ := Finset.sup_mem_of_nonempty (f := id) hne
  constructor
  · change ∃ s, SafePacking a R k s ∧ s.card = F.sup id
    rw [← he]
    exact (hin m).mp hm
  · intro m hm
    exact Finset.le_sup (f := id) ((hin m).mpr hm)

end SafeDiskProof

theorem OMA.solution : type_of% @OMA.S_mo_355954.main := by
  intro R n k hR hn hk
  exact SafeDiskProof.packing_final (n * R) R k hR