import OMAStatements.S_mo_309780
import Mathlib.Topology.Compactification.OnePoint.Sphere

open Set Metric Filter Topology OMA.S_mo_309780

namespace Counter309780

abbrev Ambient := ℝ × (ℝ × ℝ)

lemma move_small {p q : Ambient} {r : ℝ} (hr : 0 < r) (hpq : dist q p < r)
    (hh : p.1 = q.1) : ∃ e : Ambient ≃ₜ Ambient, e p = q ∧
      (∀ x, (e x).1 = x.1) ∧ ∀ x ∉ ball p r, e x = x := by
  classical
  let v : Ambient := r⁻¹ • (q - p)
  let φ : Ambient → ℝ := fun x => max (r - dist x p) 0
  let b : Ambient → Ambient := fun x => φ x • v
  let f : Ambient → Ambient := fun x => x + b x
  let k : NNReal := ‖v‖₊
  have hk : (k : ℝ) < 1 := by
    dsimp [k,v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← dist_eq_norm, ← div_eq_inv_mul]
    exact (div_lt_one hr).2 hpq
  have hφ : LipschitzWith 1 φ := by
    apply LipschitzWith.max_const
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := (LipschitzWith.dist_left p).dist_le_mul x y
    simpa only [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm (dist y p)] using h
  have hb (x y : Ambient) : dist (b x) (b y) ≤ k * dist x y := by
    have h := hφ.dist_le_mul x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
    change _ ≤ ‖v‖ * _
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm ‖v‖]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have hanti (x y : Ambient) : dist x y ≤ (1 - (k : ℝ))⁻¹ * dist (f x) (f y) := by
    rw [← div_eq_inv_mul, le_div_iff₀ (sub_pos.mpr hk)]
    have ht : dist x y ≤ dist (f x) (f y) + dist (b x) (b y) := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
      have he : x - y = (f x - f y) - (b x - b y) := by dsimp [f]; abel
      rw [he]
      exact norm_sub_le _ _
    nlinarith [hb x y]
  have hinj : Function.Injective f := by
    intro x y h
    have ht := hanti x y
    rw [h, dist_self, mul_zero] at ht
    exact dist_le_zero.mp ht
  have hsur : Function.Surjective f := by
    intro y
    have hcon : ContractingWith k (fun x => y - b x) := by
      refine ⟨by exact_mod_cast hk, LipschitzWith.of_dist_le_mul ?_⟩
      intro x z
      simpa only [dist_sub_left, dist_comm (b z) (b x)] using hb x z
    obtain ⟨x, hx, _⟩ := hcon.exists_fixedPoint 0 (edist_ne_top _ _)
    exact ⟨x, (eq_sub_iff_add_eq.mp hx.symm)⟩
  let e := Equiv.ofBijective f ⟨hinj, hsur⟩
  have hl : LipschitzWith ⟨(1-(k:ℝ))⁻¹, by positivity⟩ e.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change _ ≤ (1-(k:ℝ))⁻¹ * _
    simpa only [show ∀ z, f (e.symm z) = z from e.apply_symm_apply] using hanti (e.symm x) (e.symm y)
  let g : Ambient ≃ₜ Ambient := ⟨e, continuous_id.add (LipschitzWith.of_dist_le_mul hb).continuous, hl.continuous⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · change p + φ p • v = q
    dsimp [φ,v]
    rw [dist_self, sub_zero, max_eq_left hr.le, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  · intro x
    change x.1 + φ x * (r⁻¹ * (q.1 - p.1)) = x.1
    rw [hh, sub_self, mul_zero, mul_zero, add_zero]
  · intro x hx
    have hx' : r ≤ dist x p := le_of_not_gt hx
    change x + φ x • v = x
    simp [φ, max_eq_right (sub_nonpos.mpr hx')]

lemma move_on {W : Set Ambient} (hW : IsOpen W) {p q : Ambient} (hp : p ∈ W)
    (hq : q ∈ W) (hz : p.1 = q.1)
    (hc : IsPreconnected (W ∩ {z | z.1 = p.1})) :
    ∃ e : Ambient ≃ₜ Ambient, e p = q ∧ (∀ x, (e x).1 = x.1) ∧ ∀ x ∉ W, e x = x := by
  let R : Set Ambient := {y | ∃ e : Ambient ≃ₜ Ambient, e p = y ∧
    (∀ x, (e x).1 = x.1) ∧ ∀ x ∉ W, e x = x}
  have hpR : p ∈ R := ⟨Homeomorph.refl _, rfl, fun _ => rfl, fun _ _ => rfl⟩
  have localTravel {x y : Ambient} {r : ℝ} (hr : 0 < r) (hs : ball x r ⊆ W)
      (hy : y ∈ ball x r) (hxy : x.1 = y.1) : x ∈ R ↔ y ∈ R := by
    obtain ⟨g, hgy, hgh, hgf⟩ := move_small hr hy hxy
    have hgW (z) (hz : z ∉ W) : g z = z := hgf z (fun hz' => hz (hs hz'))
    constructor
    · rintro ⟨e, he, heh, hef⟩
      exact ⟨e.trans g, by change g (e p) = y; rw [he,hgy],
        fun z => (hgh (e z)).trans (heh z), fun z hz => by change g (e z) = z; rw [hef z hz,hgW z hz]⟩
    · rintro ⟨e, he, heh, hef⟩
      refine ⟨e.trans g.symm, ?_, ?_, ?_⟩
      · change g.symm (e p) = x
        rw [he, ← hgy, g.symm_apply_apply]
      · intro z
        change (g.symm (e z)).1 = z.1
        have h := hgh (g.symm (e z))
        rw [g.apply_symm_apply, heh] at h
        exact h.symm
      · intro z hz
        change g.symm (e z) = z
        rw [hef z hz]
        exact g.injective (by rw [g.apply_symm_apply,hgW z hz])
  have hn (x : ↥(W ∩ {z : Ambient | z.1 = p.1})) :
      ∃ r > 0, ∀ y : ↥(W ∩ {z : Ambient | z.1 = p.1}),
      dist (y : Ambient) x < r → ((x : Ambient) ∈ R ↔ (y : Ambient) ∈ R) := by
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 hW x x.2.1
    exact ⟨r, hr, fun y hy => localTravel hr hs hy (x.2.2.trans y.2.2.symm)⟩
  let : PreconnectedSpace ↥(W ∩ {z : Ambient | z.1 = p.1}) := isPreconnected_iff_preconnectedSpace.mp hc
  let T : Set ↥(W ∩ {z : Ambient | z.1 = p.1}) := Subtype.val ⁻¹' R
  have hcl : IsClopen T := by
    constructor
    · apply isOpen_compl_iff.mp
      apply Metric.isOpen_iff.2
      intro x hx
      obtain ⟨r,hr,hy⟩ := hn x
      exact ⟨r,hr,fun y hy' h => hx ((hy y hy').2 h)⟩
    · apply Metric.isOpen_iff.2
      intro x hx
      obtain ⟨r,hr,hy⟩ := hn x
      exact ⟨r,hr,fun y hy' => (hy y hy').1 hx⟩
  have hT : T = univ := hcl.eq_univ ⟨⟨p,hp,rfl⟩,hpR⟩
  have hqT : (⟨q,hq,hz.symm⟩ : ↥(W ∩ {z : Ambient | z.1 = p.1})) ∈ T := by rw [hT]; trivial
  exact hqT

-- The open tubes have successively higher lower ends, except tube zero.
def allowed (i : ℕ) (t : ℝ) : Prop := i = 0 ∨ (i : ℝ) < t

def allowedC (i : ℕ) (t : ℝ) : Prop := i = 0 ∨ (i : ℝ) ≤ t

def tube (r : ℝ) (i : ℕ) : Set Ambient :=
  {x | allowed i x.1 ∧ |x.2.1 - 4 * i| < r ∧ |x.2.2| < r}

def tubeC (r : ℝ) (i : ℕ) : Set Ambient :=
  {x | allowedC i x.1 ∧ |x.2.1 - 4 * i| ≤ r ∧ |x.2.2| ≤ r}

def waste (r : ℝ) : Set Ambient := (⋃ i, tubeC r i)ᶜ

lemma allowed_open (i : ℕ) : IsOpen {x : Ambient | allowed i x.1} := by
  by_cases hi : i = 0
  · simp [allowed, hi]
  · simp only [allowed,hi,false_or]
    exact isOpen_lt continuous_const continuous_fst

lemma isOpen_tube (r : ℝ) (i : ℕ) : IsOpen (tube r i) := by
  have h₁ : IsOpen {x : Ambient | |x.2.1 - 4 * i| < r} := isOpen_lt (by fun_prop) continuous_const
  have h₂ : IsOpen {x : Ambient | |x.2.2| < r} := isOpen_lt (by fun_prop) continuous_const
  exact (allowed_open i).inter (h₁.inter h₂)

lemma isClosed_tubeC (r : ℝ) (i : ℕ) : IsClosed (tubeC r i) := by
  have ht : IsClosed {x : Ambient | allowedC i x.1} := by
    by_cases h : i = 0
    · simp [allowedC,h]
    · simp only [allowedC,h,false_or]
      exact isClosed_le continuous_const continuous_fst
  have h₁ : IsClosed {x : Ambient | |x.2.1 - 4 * i| ≤ r} := isClosed_le (by fun_prop) continuous_const
  have h₂ : IsClosed {x : Ambient | |x.2.2| ≤ r} := isClosed_le (by fun_prop) continuous_const
  exact ht.inter (h₁.inter h₂)

lemma tubeConnected {r : ℝ} (hr : 0 < r) (i : ℕ) : IsConnected (tube r i) := by
  let A : Set ℝ := {t | allowed i t}
  have hA : Convex ℝ A := by
    by_cases h : i = 0
    · simpa [A, allowed,h] using (convex_univ : Convex ℝ (univ : Set ℝ))
    · have he : A = Ioi (i:ℝ) := by ext t; simp [A,allowed,h]
      rw [he]
      exact convex_Ioi (𝕜 := ℝ) (i:ℝ)
  have heq : tube r i = A ×ˢ (Ioo (4*i-r) (4*i+r) ×ˢ Ioo (-r) r) := by
    ext x
    change (_ ∧ |x.2.1 - 4 * i| < r ∧ |x.2.2| < r) ↔ (_ ∧ (_ < x.2.1 ∧ x.2.1 < _) ∧ (-r < x.2.2 ∧ x.2.2 < r))
    simp only [abs_lt]
    constructor <;> rintro ⟨h,⟨h₁,h₂⟩,h₃⟩ <;> exact ⟨h,⟨by linarith,by linarith⟩,h₃⟩
  have hv : Convex ℝ (A ×ˢ (Ioo (4*i-r) (4*i+r) ×ˢ Ioo (-r) r)) :=
    hA.prod ((convex_Ioo _ _).prod (convex_Ioo (-r) r))
  refine (heq ▸ hv).isConnected ?_
  refine ⟨((i : ℝ)+1,(4*i,0)), Or.inr (by linarith), ?_, ?_⟩ <;> simpa using hr

lemma tubes_sep {r : ℝ} (hr : r < 1) {i j : ℕ} (hij : i ≠ j) (x : Ambient)
    (hi : |x.2.1 - 4 * i| ≤ r) (hj : |x.2.1 - 4 * j| ≤ r) : False := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hi
  obtain ⟨h₃,h₄⟩ := abs_le.mp hj
  rcases lt_or_gt_of_ne hij with h | h
  · have hh : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith
  · have hh : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith

lemma waste_mem {r : ℝ} {x : Ambient} : x ∈ waste r ↔
    ∀ i, allowedC i x.1 → r < |x.2.1 - 4 * i| ∨ r < |x.2.2| := by
  simp only [waste, mem_compl_iff, mem_iUnion, not_exists, tubeC, mem_ofPred_eq, not_and, not_le]
  constructor
  · intro h i hi
    by_cases ha : r < |x.2.1 - 4 * i|
    · exact Or.inl ha
    · exact Or.inr (h i hi (le_of_not_gt ha))
  · intro h i hi ha
    exact (h i hi).resolve_left (not_lt_of_ge ha)

lemma waste_open {r : ℝ} (hr : r < 1) : IsOpen (waste r) := by
  have hl : LocallyFinite (tubeC r) := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt (|x.2.1| + 2)
    have ho : IsOpen {y : Ambient | y.2.1 < x.2.1 + 1} := isOpen_lt (by fun_prop) continuous_const
    refine ⟨_, ho.mem_nhds (by simp), (finite_lt_nat N).subset ?_⟩
    rintro i ⟨y, hy, hx⟩
    change y.2.1 < x.2.1 + 1 at hx
    change i < N
    by_contra! hh
    have hh' : (N : ℝ) ≤ i := by exact_mod_cast hh
    have hh'' := (abs_le.mp hy.2.1).1
    linarith [le_abs_self x.2.1]
  exact (hl.isClosed_iUnion (isClosed_tubeC r)).isOpen_compl

lemma waste_slice {r : ℝ} (hr : r < 1) (t : ℝ) :
    IsPreconnected (waste r ∩ {z : Ambient | z.1 = t}) := by
  let W := waste r ∩ {z : Ambient | z.1 = t}
  let p : Ambient := (t, (-2, 2))
  have spine (z : ℝ) : (t, (-2,z)) ∈ W := by
    refine ⟨waste_mem.2 (fun i _ => Or.inl ?_), rfl⟩
    have hn : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
    change r < |(-2:ℝ) - 4 * i|
    rw [abs_of_nonpos (by linarith)]
    linarith
  have horiz (a b : ℝ) (h : r < |b|) : (t, (a,b)) ∈ W :=
    ⟨waste_mem.2 (fun _ _ => Or.inr h),rfl⟩
  suffices h : IsPathConnected W by exact h.isConnected.isPreconnected
  refine ⟨p, spine 2, ?_⟩
  rintro ⟨s, a, b⟩ ⟨hx, (hst : s = t)⟩
  subst s
  let c : ℝ := if 0 ≤ b then max b 2 else min b (-2)
  have hc : r < |c| := by
    dsimp [c]
    split
    · rw [abs_of_nonneg (by positivity)]
      linarith [le_max_right b (2 : ℝ)]
    · rw [abs_of_nonpos ((min_le_right b (-2 : ℝ)).trans (by norm_num))]
      linarith [min_le_right b (-2 : ℝ)]
  have connect {D : Set ℝ} (hcD : Convex ℝ D) {u v : ℝ} (hu : u ∈ D) (hv : v ∈ D)
      (f : ℝ → Ambient) (hf : Continuous f) (hW : MapsTo f D W) : JoinedIn W (f u) (f v) :=
    (((hcD.isPathConnected ⟨_,hu⟩).joinedIn _ hu _ hv).map hf).mono (image_subset_iff.mpr hW)
  have h1 : JoinedIn W p (t,(-2,c)) :=
    connect (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ _) (mem_univ _) (fun z => (t,(-2,z))) (by fun_prop) (fun z _ => spine z)
  have h2 : JoinedIn W (t,(-2,c)) (t,(a,c)) :=
    connect (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ _) (mem_univ _) (fun z => (t,(z,c))) (by fun_prop) (fun z _ => horiz z c hc)
  refine h1.trans (h2.trans ?_)
  have hz (z : ℝ) (hz : |b| ≤ |z|) : (t,(a,z)) ∈ W := by
    refine ⟨waste_mem.2 (fun i hi => ?_),rfl⟩
    exact (waste_mem.1 hx i hi).imp id (fun h => h.trans_le hz)
  by_cases hb : 0 ≤ b
  · have hcb : b ≤ c := by simp [c,hb]
    apply connect (convex_Ici b) hcb (le_refl b) (fun z => (t,(a,z))) (by fun_prop)
    intro z hz'
    exact hz z (by rwa [abs_of_nonneg hb, abs_of_nonneg (hb.trans hz')])
  · have hcb : c ≤ b := by simp [c,hb]
    apply connect (convex_Iic b) hcb (le_refl b) (fun z => (t,(a,z))) (by fun_prop)
    intro z hz'
    exact hz z (by rw [abs_of_nonpos (le_of_not_ge hb), abs_of_nonpos (hz'.trans (le_of_not_ge hb))]; exact neg_le_neg hz')

lemma eitherWaste {r : ℝ} (hr : r < 1) {p : Ambient}
    (hp : ∀ i, p ∈ tubeC r i → ¬ allowed i p.1) : p ∈ closure (waste r) := by
  by_cases h : p ∈ waste r
  · exact subset_closure h
  obtain ⟨i, hi⟩ : ∃ i, p ∈ tubeC r i := by
    simpa only [waste, mem_compl_iff, not_not, mem_iUnion] using h
  have hj : i ≠ 0 := fun he => hp i hi (Or.inl he)
  have ht : p.1 = i := le_antisymm (le_of_not_gt (fun h => hp i hi (Or.inr h))) (hi.1.resolve_left hj)
  apply Metric.mem_closure_iff.2
  intro ε hε
  let q : Ambient := (p.1 - ε/2, p.2)
  refine ⟨q, ?_, ?_⟩
  · apply waste_mem.2
    intro j hj'
    by_cases hij : i = j
    · subst j
      exact False.elim ((not_le_of_gt (by dsimp [q]; linarith : q.1 < (i:ℝ))) (hj'.resolve_left hj))
    · exact Or.inl (lt_of_not_ge (fun h => tubes_sep hr hij p hi.2.1 h))
  · rw [Prod.dist_eq]
    change max (dist p.1 (p.1 - ε / 2)) (dist p.2 p.2) < ε
    rw [dist_self, max_lt_iff, Real.dist_eq, show p.1 - (p.1 - ε / 2) = ε / 2 by ring,
      abs_of_pos (by positivity)]
    constructor <;> linarith

structure Level where
  f : Ambient ≃ₜ Ambient
  height : ∀ x, (f x).1 = x.1

def region (e : Level) (r : ℝ) (i : ℕ) : Set Ambient := e.f '' tube r i

def goalStep (e g : Level) (r s : ℝ) (i : ℕ) (V : Set Ambient) : Prop :=
  (∀ x ∉ waste r, g.f x = e.f x) ∧
    ((V ∩ {x | allowed i x.1} ∩ (e.f '' waste r)).Nonempty → (V ∩ region g s i).Nonempty)

lemma advance (e : Level) {r s : ℝ} (hr : 0 < r) (hrs : r < s) (hs : s < 1) (i : ℕ) (V : Set Ambient) :
    ∃ g : Level, goalStep e g r s i V := by
  classical
  by_cases h : (V ∩ {x : Ambient | allowed i x.1} ∩ (e.f '' waste r)).Nonempty
  · obtain ⟨y, ⟨hyV, hyT⟩, ⟨z,hz,rfl⟩⟩ := h
    change allowed i (e.f z).1 at hyT
    have hzT : allowed i z.1 := by simpa only [e.height] using hyT
    have hs' := hr.trans hrs
    let p : Ambient := (z.1, (4*i,(r+s)/2))
    have hp : p ∈ tube s i := by
      refine ⟨hzT, ?_, ?_⟩
      · change |4*(i:ℝ)-4*i| < s
        simp [hs']
      · change |(r+s)/2| < s
        rw [abs_of_pos (by positivity)]
        linarith
    have hpw : p ∈ waste r := by
      show p ∉ ⋃ k, tubeC r k
      intro hbad
      obtain ⟨j,hj⟩ := mem_iUnion.1 hbad
      by_cases he : i = j
      · subst j
        have hh := hj.2.2
        change |(r+s)/2| ≤ r at hh
        rw [abs_of_pos (by positivity)] at hh
        linarith
      · exact tubes_sep (r := s) hs he p hp.2.1.le (hj.2.1.trans hrs.le)
    obtain ⟨f,hf,hh,hfix⟩ := move_on (waste_open (hrs.trans hs)) hpw hz rfl (waste_slice (hrs.trans hs) p.1)
    let g : Level := ⟨f.trans e.f, fun x => (e.height (f x)).trans (hh x)⟩
    refine ⟨g, fun x hx => ?_, fun _ => ⟨e.f z,hyV, p,hp,?_⟩⟩
    · change e.f (f x) = e.f x
      rw [hfix x hx]
    · change e.f (f p) = e.f z
      rw [hf]
  · exact ⟨e, fun _ _ => rfl, fun h' => (h h').elim⟩

noncomputable def rad (n : ℕ) : ℝ := 1 - 1 / ((n:ℝ)+2)

lemma rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  apply sub_pos.mpr
  apply (div_lt_one (by positivity)).2
  have h : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  linarith

lemma rad_lt (n : ℕ) : rad n < 1 := by
  unfold rad
  have h : 0 < (1:ℝ) / ((n:ℝ)+2) := by positivity
  linarith

lemma rad_mono (n : ℕ) : rad n < rad (n+1) := by
  unfold rad
  simp only [Nat.cast_add, Nat.cast_one]
  apply sub_lt_sub_left
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)

-- Schedule a visit for every pair of a tube and a basic open set.
set_option maxHeartbeats 800000 in
lemma construction : ∃ U : ℕ → Set Ambient,
      (∀ i, IsOpen (U i)) ∧ (∀ i, IsConnected (U i)) ∧
      (Pairwise fun i j => Disjoint (U i) (U j)) ∧
      (∀ i x, x ∈ U i → allowed i x.1) ∧
      (∀ i t, allowed i t → ∃ x ∈ U i, x.1 = t) ∧
      (∀ i x, x ∉ (⋃ j, U j) → allowed i x.1 → x ∈ closure (U i)) ∧
      (∀ i, ∃ x ∈ closure (U i), x.1 = (i:ℝ)) := by
  classical
  obtain ⟨B,hB⟩ := TopologicalSpace.exists_seq_basis Ambient
  let adv' (n : ℕ) (e : Level) := advance e (rad_pos n) (rad_mono n) (rad_lt (n+1))
    (Nat.unpair n).1 (B (Nat.unpair n).2)
  let e : ℕ → Level := Nat.rec ⟨Homeomorph.refl _,fun _ => rfl⟩ (fun n e => (adv' n e).choose)
  have hstep (n : ℕ) : goalStep (e n) (e (n+1)) (rad n) (rad (n+1))
      (Nat.unpair n).1 (B (Nat.unpair n).2) := (adv' n (e n)).choose_spec
  let R (i n : ℕ) := region (e n) (rad n) i
  let U (i : ℕ) := ⋃ n, R i n
  have hnext {i n : ℕ} {x : Ambient} (hx : x ∈ tubeC (rad n) i) (ht : allowed i x.1) :
      (e n).f x ∈ R i (n+1) := by
    have hn : x ∉ waste (rad n) := by
      intro h
      exact h (mem_iUnion_of_mem i hx)
    exact ⟨x, ⟨ht,hx.2.1.trans_lt (rad_mono n),hx.2.2.trans_lt (rad_mono n)⟩, (hstep n).1 x hn⟩
  have hmono (i : ℕ) : Monotone (R i) := monotone_nat_of_le_succ fun n => by
    rintro _ ⟨x,hx,rfl⟩
    exact hnext ⟨hx.1.imp id le_of_lt,hx.2.1.le,hx.2.2.le⟩ hx.1
  have hc (i n : ℕ) : IsConnected (R i n) := (tubeConnected (rad_pos n) i).image _ (e n).f.continuous.continuousOn
  refine ⟨U, fun i => isOpen_iUnion (fun n => (e n).f.isOpenMap _ (isOpen_tube _ _)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(hc i 0).nonempty.mono (subset_iUnion (R i) 0), ?_⟩
    change IsPreconnected (⋃ n, R i n)
    rw [← sUnion_range]
    apply IsPreconnected.sUnion_directed
    · rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩
      exact ⟨R i (max n m), mem_range_self _, hmono i (le_max_left _ _), hmono i (le_max_right _ _)⟩
    · rintro _ ⟨n,rfl⟩
      exact (hc i n).isPreconnected
  · intro i j hij
    apply disjoint_left.2
    intro x hxi hxj
    obtain ⟨n, hn⟩ := mem_iUnion.1 hxi
    obtain ⟨m, hm⟩ := mem_iUnion.1 hxj
    obtain ⟨a, ha, hea⟩ := hmono i (le_max_left n m) hn
    obtain ⟨b, hb, heb⟩ := hmono j (le_max_right n m) hm
    have he := (e (max n m)).f.injective (hea.trans heb.symm)
    subst b
    exact tubes_sep (rad_lt _) hij a ha.2.1.le hb.2.1.le
  · intro i x hx
    obtain ⟨n,y,hy,rfl⟩ := mem_iUnion.1 hx
    simpa only [(e n).height] using hy.1
  · intro i t ht
    let x : Ambient := (t, (4*i,0))
    have hx : x ∈ tube (rad 0) i := by
      refine ⟨ht, ?_, ?_⟩ <;> simpa [x] using rad_pos 0
    exact ⟨(e 0).f x, mem_iUnion_of_mem 0 ⟨x,hx,rfl⟩,(e 0).height x⟩
  · intro i x hx ht
    apply _root_.mem_closure_iff.2
    intro O hO hxO
    obtain ⟨_,⟨j,rfl⟩,hj,hjO⟩ := hB.exists_subset_of_mem_open hxO hO
    let n := Nat.pair i j
    have hpair : Nat.unpair n = (i,j) := Nat.unpair_pair _ _
    let y := (e n).f.symm x
    have ey : (e n).f y = x := (e n).f.apply_symm_apply x
    have hy : y ∈ closure (waste (rad n)) := eitherWaste (rad_lt n) (fun k hk hky =>
      hx (mem_iUnion_of_mem k (mem_iUnion_of_mem (n+1) (ey ▸ hnext hk hky))))
    have hxW : x ∈ closure ((e n).f '' waste (rad n)) := ey ▸ mem_closure_image (e n).f.continuous.continuousAt hy
    have hOpen := (hB.isOpen (mem_range_self j)).inter (allowed_open i)
    obtain ⟨z, hz, hzW⟩ := _root_.mem_closure_iff.1 hxW _ hOpen ⟨hj,ht⟩
    have hh := (hstep n).2
    rw [hpair] at hh
    obtain ⟨w,hwB,hwR⟩ := hh ⟨z,hz,hzW⟩
    exact ⟨w,hjO hwB,mem_iUnion_of_mem (n+1) hwR⟩
  · intro i
    let x : Ambient := ((i:ℝ), (4*i,0))
    refine ⟨(e 0).f x, closure_mono (subset_iUnion (R i) 0) (mem_closure_image (e 0).f.continuous.continuousAt ?_), (e 0).height x⟩
    apply Metric.mem_closure_iff.2
    intro ε hε
    let y : Ambient := ((i:ℝ)+ε/2, (4*i,0))
    have hy : y ∈ tube (rad 0) i := by
      refine ⟨Or.inr (by dsimp [y]; linarith), ?_, ?_⟩ <;> simpa [y] using rad_pos 0
    refine ⟨y, hy, ?_⟩
    rw [Prod.dist_eq]
    change max (dist (i:ℝ) ((i:ℝ)+ε/2)) (dist x.2 x.2) < ε
    rw [dist_self,max_lt_iff,Real.dist_eq,show (i:ℝ)-((i:ℝ)+ε/2) = -(ε/2) by ring,abs_neg,abs_of_pos (by positivity)]
    constructor <;> linarith

lemma infinity_mem {U : Set Ambient} {i : ℕ}
    (hu : ∀ t, allowed i t → ∃ x ∈ U, x.1 = t) :
    (OnePoint.infty : OnePoint Ambient) ∈ closure (OnePoint.some '' U) := by
  apply _root_.mem_closure_iff.2
  intro V hV hi
  have hK := (OnePoint.isOpen_iff_of_mem hi).1 hV |>.2
  obtain ⟨b,hb⟩ := (hK.image (continuous_fst : Continuous (Prod.fst : Ambient → ℝ))).bddAbove
  let t := max b (i:ℝ) + 1
  have hi' : (i:ℝ) < t := by dsimp [t]; linarith [le_max_right b (i:ℝ)]
  obtain ⟨x,hx,hxt⟩ := hu t (Or.inr hi')
  refine ⟨OnePoint.some x, ?_, ⟨x,hx,rfl⟩⟩
  by_contra hn
  have hn' : x ∈ (OnePoint.some ⁻¹' V)ᶜ := hn
  have le := hb (mem_image_of_mem Prod.fst hn')
  rw [hxt] at le
  dsimp [t] at le
  linarith [le_max_left b (i:ℝ)]

lemma passToCompact (U : ℕ → Set Ambient)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, IsConnected (U i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (ht : ∀ i x, x ∈ U i → allowed i x.1)
    (hu : ∀ i t, allowed i t → ∃ x ∈ U i, x.1 = t)
    (hlim : ∀ i x, x ∉ (⋃ j, U j) → allowed i x.1 → x ∈ closure (U i))
    (hcap : ∀ i, ∃ x ∈ closure (U i), x.1 = (i:ℝ)) :
    ∃ L : ℕ → Set (OnePoint Ambient), (∀ i, IsOpen (L i)) ∧ (∀ i, IsConnected (L i)) ∧
      (Pairwise fun i j => Disjoint (L i) (L j)) ∧ Dense (⋃ i, L i) ∧
      (∀ i j : ℕ, i < j → frontier (L j) ⊆ closure (L i)) ∧
      (∀ i j : ℕ, 0 < i → i < j → ¬ frontier (L i) ⊆ frontier (L j)) := by
  have hcoe : Continuous (OnePoint.some : Ambient → OnePoint Ambient) := OnePoint.continuous_coe
  let L (i : ℕ) := OnePoint.some '' U i
  have hO (i : ℕ) : IsOpen (L i) := OnePoint.isOpenMap_coe _ (ho i)
  have hD : Pairwise fun i j => Disjoint (L i) (L j) := by
    intro i j hij
    apply disjoint_left.2
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
    have he := OnePoint.coe_injective hxy
    subst y
    exact disjoint_left.1 (hd hij) hx hy
  have hI (i : ℕ) : (OnePoint.infty : OnePoint Ambient) ∈ closure (L i) := infinity_mem (hu i)
  have hfinite (i : ℕ) (x : Ambient) (hx : OnePoint.some x ∈ closure (L i)) : x ∈ closure (U i) := by
    apply _root_.mem_closure_iff.2
    intro O hO hxO
    obtain ⟨_, ⟨y,hy,rfl⟩, ⟨z,hz,he⟩⟩ := _root_.mem_closure_iff.1 hx _ (OnePoint.isOpenMap_coe O hO) ⟨x,hxO,rfl⟩
    have he' := OnePoint.coe_injective he
    subst z
    exact ⟨y,hy,hz⟩
  have hh (i : ℕ) (hi : i ≠ 0) (x : Ambient) (hx : x ∈ closure (U i)) : (i:ℝ) ≤ x.1 := by
    have hcl : IsClosed {x : Ambient | (i:ℝ) ≤ x.1} := isClosed_le continuous_const continuous_fst
    exact closure_minimal (fun y hy => ((ht i y hy).resolve_left hi).le) hcl hx
  refine ⟨L, hO, fun i => (hc i).image _ hcoe.continuousOn, hD, ?_, ?_, ?_⟩
  · intro x
    induction x using OnePoint.rec with
    | infty => exact closure_mono (subset_iUnion L 0) (hI 0)
    | coe x =>
      by_cases hx : x ∈ ⋃ j, U j
      · obtain ⟨j,hj⟩ := mem_iUnion.1 hx
        exact subset_closure (mem_iUnion_of_mem j ⟨x,hj,rfl⟩)
      · exact closure_mono (subset_iUnion L 0) (mem_closure_image hcoe.continuousAt (hlim 0 x hx (Or.inl rfl)))
  · intro i j hij z hz
    induction z using OnePoint.rec with
    | infty => exact hI i
    | coe x =>
      have hx : x ∉ ⋃ k, U k := by
        intro hx
        obtain ⟨k,hk⟩ := mem_iUnion.1 hx
        have hxk : OnePoint.some x ∈ L k := ⟨x,hk,rfl⟩
        by_cases e : k = j
        · subst k
          exact hz.2 ((hO j).interior_eq.symm ▸ hxk)
        · exact disjoint_left.1 ((hD e).closure_right (hO k)) hxk hz.1
      have hj := hh j (by omega) x (hfinite j x hz.1)
      have hlt : (i:ℝ) < j := by exact_mod_cast hij
      exact mem_closure_image hcoe.continuousAt (hlim i x hx (Or.inr (hlt.trans_le hj)))
  · intro i j hi hij h
    obtain ⟨x,hx,hxt⟩ := hcap i
    have hx' : OnePoint.some x ∈ frontier (L i) := by
      refine ⟨mem_closure_image hcoe.continuousAt hx, ?_⟩
      rw [(hO i).interior_eq]
      rintro ⟨y,hy,he⟩
      have he' := OnePoint.coe_injective he
      subst y
      exact (lt_irrefl (i:ℝ)) (hxt ▸ (ht i x hy).resolve_left (by omega))
    have hj := hh j (by omega) x (hfinite j x (h hx').1)
    have hlt : (i:ℝ) < j := by exact_mod_cast hij
    linarith

lemma split_not_pre {X : Type*} [TopologicalSpace X] {A B : Set X}
    (ha : IsOpen A) (hb : IsOpen B) (hn : A.Nonempty) (hm : B.Nonempty)
    (hd : Disjoint A B) : ¬ IsPreconnected (A ∪ B) := by
  intro h
  obtain ⟨x, _, hx, hy⟩ := h A B ha hb Subset.rfl
    (hn.mono (fun _ h => ⟨Or.inl h, h⟩)) (hm.mono (fun _ h => ⟨Or.inr h, h⟩))
  exact disjoint_left.1 hd hx hy

lemma obstruction {X : Type*} [TopologicalSpace X]
    (U : ℕ → Set X) (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, IsConnected (U i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) (hD : Dense (⋃ i, U i))
    (hF : ∀ i j : ℕ, i < j → frontier (U j) ⊆ closure (U i))
    (hN : ∀ i j : ℕ, 0 < i → i < j → ¬ frontier (U i) ⊆ frontier (U j)) :
    ∃ S : Set X, IsSeparator S ∧ ∀ C ⊆ S, ¬ IsIrreducibleSeparator C := by
  classical
  have hfsep (i : ℕ) : IsSeparator (frontier (U i)) := by
    refine ⟨isClosed_frontier, ?_⟩
    rw [frontier, (ho i).interior_eq, compl_sdiff]
    apply split_not_pre (ho i) isClosed_closure.isOpen_compl (hc i).nonempty
    · obtain ⟨x,hx⟩ := (hc (i+1)).nonempty
      exact ⟨x, fun h => disjoint_left.1 ((hd (by omega : i+1 ≠ i)).closure_right (ho (i+1))) hx h⟩
    · exact disjoint_left.2 (fun _ ha hb => hb (subset_closure ha))
  have hs : IsSeparator (⋃ i, U i)ᶜ := by
    refine ⟨(isOpen_iUnion ho).isClosed_compl, ?_⟩
    rw [compl_compl]
    have heq : (⋃ i, U i) = U 0 ∪ ⋃ i : ℕ, U (i+1) := by
      ext x
      simp only [mem_iUnion, mem_union]
      exact ⟨fun ⟨i,hi⟩ => by cases i <;> aesop, fun h => by rcases h with h | ⟨i, hi⟩ <;> exact ⟨_, ‹_›⟩⟩
    rw [heq]
    refine split_not_pre (ho 0) (isOpen_iUnion fun i => ho (i+1)) (hc 0).nonempty
      (nonempty_iUnion.2 ⟨0, (hc 1).nonempty⟩) (disjoint_left.2 ?_)
    intro x hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.1 hy
    exact disjoint_left.1 (hd (by omega : 0 ≠ i+1)) hx hi
  refine ⟨_, hs, ?_⟩
  intro C hCS hC
  obtain ⟨hsep, hminimal⟩ := hC
  have hnot := hsep.2
  unfold IsPreconnected at hnot
  push Not at hnot
  obtain ⟨A,B,hA,hB,hAB,neA,neB,noAB⟩ := hnot
  have emp : ∀ x, x ∈ Cᶜ → x ∈ A → x ∈ B → False := by
    intro x hx ha hb
    have hmem : x ∈ Cᶜ ∩ (A ∩ B) := ⟨hx,ha,hb⟩
    simp [noAB] at hmem
  have split (V : Set X) (hv : IsOpen V) (hn : (Cᶜ ∩ V).Nonempty) :
      ∃ i, (U i ∩ V).Nonempty := by
    obtain ⟨x, -, hx⟩ := hn
    obtain ⟨y, hy, hV⟩ := _root_.mem_closure_iff.1 (hD x) V hv hx
    obtain ⟨i,hi⟩ := mem_iUnion.1 hV
    exact ⟨i,y,hi,hy⟩
  obtain ⟨i, hi⟩ := split A hA neA
  obtain ⟨j, hj⟩ := split B hB neB
  have hu (k : ℕ) : U k ⊆ Cᶜ := fun x hx h => hCS h (mem_iUnion_of_mem k hx)
  have hsubA : U i ⊆ A := by
    intro x hx
    rcases hAB (hu i hx) with ha | hb
    · exact ha
    · obtain ⟨y, hy, hya, hyb⟩ := (hc i).isPreconnected A B hA hB
          ((hu i).trans hAB) hi ⟨x,hx,hb⟩
      exact (emp y (hu i hy) hya hyb).elim
  have hsubB : U j ⊆ B := by
    intro x hx
    rcases hAB (hu j hx) with ha | hb
    · obtain ⟨y, hy, hya, hyb⟩ := (hc j).isPreconnected A B hA hB
          ((hu j).trans hAB) ⟨x,hx,ha⟩ hj
      exact (emp y (hu j hy) hya hyb).elim
    · exact hb
  have htail (k : ℕ) (hik : i < k) (hjk : j < k) : frontier (U k) ⊆ C := by
    intro x hx
    by_contra hxc
    rcases hAB hxc with ha | hb
    · obtain ⟨y, ⟨hyc,hya⟩, hy⟩ := _root_.mem_closure_iff.1 (hF j k hjk hx)
          (Cᶜ ∩ A) (hsep.1.isOpen_compl.inter hA) ⟨hxc,ha⟩
      exact emp y hyc hya (hsubB hy)
    · obtain ⟨y, ⟨hyc,hyb⟩, hy⟩ := _root_.mem_closure_iff.1 (hF i k hik hx)
          (Cᶜ ∩ B) (hsep.1.isOpen_compl.inter hB) ⟨hxc,hb⟩
      exact emp y hyc (hsubA hy) hyb
  let k := max i j + 1
  have hik : i < k := by dsimp [k]; omega
  have hjk : j < k := by dsimp [k]; omega
  have hle := hminimal (hfsep (k+1)) (htail (k+1) (by omega) (by omega))
  exact hN k (k+1) (by omega) (by omega) ((htail k hik hjk).trans hle)

lemma model : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) (OnePoint Ambient)) := by
  have hf : Module.finrank ℝ Ambient = 3 := by simp [Ambient, Module.finrank_prod]
  let e := onePointEquivSphereOfFinrankEq (ι := Fin 4) (V := Ambient) (by simp [hf])
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  exact ⟨e.symm.chartedSpace⟩

lemma separator_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {S : Set Y} (h : IsSeparator S) : IsSeparator (e ⁻¹' S) := by
  refine ⟨h.1.preimage e.continuous, ?_⟩
  exact fun hpc => h.2 (e.isPreconnected_preimage.mp hpc)

lemma lift_obstruction {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : Y ≃ₜ X) {S : Set X} (hS : IsSeparator S)
    (hno : ∀ C ⊆ S, ¬ IsIrreducibleSeparator C)
    (h : ∀ T : Set Y, IsSeparator T → ∃ C ⊆ T, IsIrreducibleSeparator C) : False := by
  obtain ⟨C, hCS, hC⟩ := h _ (separator_preimage e hS)
  have hD : e.symm ⁻¹' C ⊆ S := by
    intro x hx
    simpa using hCS hx
  apply hno _ hD
  refine ⟨separator_preimage e.symm hC.1, ?_⟩
  intro D hD hle
  have hsub : e ⁻¹' D ⊆ C := by
    intro y hy
    simpa using hle hy
  have hsub' := hC.2 (separator_preimage e hD) hsub
  intro x hx
  have hh := hsub' hx
  simpa using hh

lemma lift_conn : ConnectedSpace (ULift (OnePoint Ambient)) :=
  (Homeomorph.ulift (X := OnePoint Ambient)).connectedSpace_iff.mpr inferInstance

end Counter309780

open Counter309780

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309780.main) := by
  intro h
  obtain ⟨ch⟩ := model
  let := ch
  obtain ⟨U,ho,hc,hd,ht,hu,hl,hcap⟩ := construction
  obtain ⟨L,hLo,hLc,hLd,hLD,hLF,hLN⟩ := passToCompact U ho hc hd ht hu hl hcap
  obtain ⟨S,hS,hno⟩ := obstruction L hLo hLc hLd hLD hLF hLN
  refine lift_obstruction Homeomorph.ulift hS hno ?_
  exact (@h 3 (ULift (OnePoint Ambient)) _ _ _ lift_conn
    (Homeomorph.ulift.symm.chartedSpace (H := EuclideanSpace ℝ (Fin 3)))).1
