import OMAStatements.S_mo_271680
import Mathlib.InformationTheory.Hamming

open Filter Set
open scoped BigOperators Topology

namespace BohrExample
abbrev Cube (n : ℕ) := Fin n → Bool

lemma ham_cons {n : ℕ} (a b : Bool) (x y : Cube n) :
    hammingDist (Fin.cons (α := fun _ : Fin (n+1) => Bool) a x) (Fin.cons b y) = (if a = b then 0 else 1) + hammingDist x y := by
  simp only [hammingDist, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp

noncomputable def avg {n : ℕ} (f : Cube n → ℝ) : ℝ := (∑ a, f a) / 2^n

lemma avg_cons {n : ℕ} (f : Cube (n+1) → ℝ) :
    avg f = (avg (fun x => f (Fin.cons false x)) + avg (fun x => f (Fin.cons true x))) / 2 := by
  let e : Bool × Cube n ≃ Cube (n+1) :=
    ⟨fun p => Fin.cons p.1 p.2, fun x => (x 0, Fin.tail x),
      by rintro ⟨a,b⟩; simp, by intro x; exact Fin.cons_self_tail x⟩
  have he : (∑ a, f a) = ∑ p : Bool × Cube n, f (Fin.cons p.1 p.2) := (e.sum_comp f).symm
  rw [avg, he, Fintype.sum_prod_type, Fintype.sum_bool, pow_succ, avg, avg]
  ring

lemma avg_add {n : ℕ} (f g : Cube n → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, add_div]
lemma avg_const {n : ℕ} (r : ℝ) : avg (fun _ : Cube n => r) = r := by simp [avg]
lemma avg_mono {n : ℕ} {f g : Cube n → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (by positivity)
lemma avg_mul {n : ℕ} (r : ℝ) (f : Cube n → ℝ) : avg (fun x => r * f x) = r * avg f := by
  rw [avg, avg, ← Finset.mul_sum, mul_div_assoc]
lemma avg_diff {n : ℕ} (f g : Cube n → ℝ) : avg f - avg g = avg (fun x => f x - g x) := by
  simp [avg, Finset.sum_sub_distrib, sub_div]
lemma avg_center {n : ℕ} (f : Cube n → ℝ) (r : ℝ) :
    avg (fun x => (f x - r)^2) = avg (fun x => (f x - avg f)^2) + (avg f - r)^2 := by
  have he (s : ℝ) : (fun x => (f x - s)^2) = fun x => f x^2 - (2*s)*f x + s^2 := by funext x; ring
  simp only [he, avg_add, ← avg_diff, avg_mul, avg_const]
  ring

lemma cube_variance (n : ℕ) (f : Cube n → ℝ)
    (hf : ∀ a b, |f a - f b| ≤ (hammingDist a b : ℝ)) :
    avg (fun a => (f a - avg f)^2) ≤ (n : ℝ) := by
  induction n with
  | zero =>
    let a₀ : Cube 0 := fun _ => false
    have he : (fun a => (f a - avg f)^2) = (fun _ : Cube 0 => (0 : ℝ)) := by
      funext a
      have hfe : f = fun _ => f a₀ := funext fun b => congrArg f (Subsingleton.elim b a₀)
      have hm : avg f = f a₀ := hfe ▸ avg_const (f a₀)
      rw [hm, congrArg f (Subsingleton.elim a a₀), sub_self]
      norm_num
    rw [he, avg_const, Nat.cast_zero]
  | succ n ih =>
    let g : Bool → Cube n → ℝ := fun b a => f (Fin.cons b a)
    have hg (b : Bool) := ih (g b) (by intro a c; simpa [g, ham_cons] using hf (Fin.cons b a) (Fin.cons b c))
    have hpoint (a : Cube n) : |g false a - g true a| ≤ 1 := by simpa [g, ham_cons] using hf (Fin.cons false a) (Fin.cons true a)
    have hdiff : |avg (g false) - avg (g true)| ≤ 1 := by
      rw [abs_le, avg_diff]
      constructor
      · rw [← avg_const (n := n) (-1)]
        exact avg_mono fun a => (abs_le.mp (hpoint a)).1
      · rw [← avg_const (n := n) 1]
        exact avg_mono fun a => (abs_le.mp (hpoint a)).2
    have hmean : avg f = (avg (g false) + avg (g true)) / 2 := avg_cons f
    rw [avg_cons]
    change (avg (fun a => (g false a - avg f)^2) + avg (fun a => (g true a - avg f)^2)) / 2 ≤ _
    rw [avg_center (g false), avg_center (g true)]
    have hs : (avg (g false) - avg (g true))^2 ≤ 1 := by
      have hh := abs_le.mp hdiff
      nlinarith [mul_nonneg (sub_nonneg.mpr hh.1) (sub_nonneg.mpr hh.2)]
    rw [hmean, Nat.cast_succ]
    linarith only [hg false, hg true, hs]

lemma avg_sum {n : ℕ} {α : Type*} (s : Finset α) (f : α → Cube n → ℝ) :
    avg (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

def flip {n : ℕ} (a : Cube n) : Cube n := fun i => !a i

def flipEquiv (n : ℕ) : Cube n ≃ Cube n :=
  ⟨flip, flip, fun a => funext fun i => Bool.not_not (a i), fun a => funext fun i => Bool.not_not (a i)⟩

lemma avg_flip {n : ℕ} (f : Cube n → ℝ) : avg (fun a => f (flip a)) = avg f := by
  exact congrArg (fun r : ℝ => r / 2^n) ((flipEquiv n).sum_comp f)

lemma color_cube {α : Type*} [Fintype α] {n : ℕ} (col : Cube n → α) (δ : ℝ) (hδ : 0 < δ)
    (hn : 4 * (Fintype.card α : ℝ) / δ^2 < n) :
    ∃ a b, col a = col b ∧ (hammingDist (flip a) b : ℝ) < δ * n := by
  classical
  by_contra! h
  let s := Finset.univ.image col
  have hclass (i : α) (hi : i ∈ s) (a : Cube n) :
      ∃ b, col b = i ∧ ∀ c, col c = i → hammingDist a b ≤ hammingDist a c := by
    have hh : (Finset.univ.filter (fun b => col b = i)).Nonempty := by
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image _ (hammingDist a) hh
    exact ⟨b, (Finset.mem_filter.mp hb).2, fun c hc => hmin c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)⟩
  have hdist (i : α) : ∃ f : Cube n → ℝ,
      (∀ a b, |f a - f b| ≤ (hammingDist a b : ℝ)) ∧
        (∀ a, col a = i → f a = 0 ∧ δ * n ≤ f (flip a)) := by
    by_cases hi : i ∈ s
    · choose p hp hm using hclass i hi
      refine ⟨fun a => hammingDist a (p a), ?_, ?_⟩
      · have hh (a b : Cube n) : hammingDist a (p a) ≤ hammingDist a b + hammingDist b (p b) :=
          (hm a (p b) (hp b)).trans (hammingDist_triangle a b (p b))
        intro a b
        change |(hammingDist a (p a) : ℝ) - (hammingDist b (p b) : ℝ)| ≤ _
        rw [abs_sub_le_iff]
        have h₁ := hh a b
        have h₂ := hh b a
        rw [hammingDist_comm b a] at h₂
        exact ⟨sub_le_iff_le_add.mpr (by exact_mod_cast h₁), sub_le_iff_le_add.mpr (by exact_mod_cast h₂)⟩
      · intro a ha
        have hz : hammingDist a (p a) = 0 := Nat.eq_zero_of_le_zero ((hm a a ha).trans_eq (hammingDist_self a))
        exact ⟨by simp [hz], h a (p (flip a)) (ha.trans (hp _).symm)⟩
    · refine ⟨fun _ => 0, by intros; simp, fun a ha => ?_⟩
      exact (hi (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)).elim
  choose f hf hf' using hdist
  let g (i : α) (a : Cube n) : ℝ := (f i a - avg (f i))^2
  have hg (i : α) : avg (g i) ≤ (n : ℝ) := cube_variance n _ (hf i)
  have hn₀ : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hpoint (a : Cube n) : (δ * n)^2 ≤ 2 * ∑ i : α, (g i a + g i (flip a)) := by
    obtain ⟨h₀, h₁⟩ := hf' (col a) a rfl
    have ht : (δ * n)^2 ≤ (f (col a) (flip a))^2 := by gcongr
    have hu : (δ * n)^2 ≤ 2 * (g (col a) a + g (col a) (flip a)) := by
      unfold g
      rw [h₀]
      nlinarith only [ht, sq_nonneg (f (col a) (flip a) - 2 * avg (f (col a)))]
    have hv : g (col a) a + g (col a) (flip a) ≤ ∑ i : α, (g i a + g i (flip a)) :=
      Finset.single_le_sum (f := fun i => g i a + g i (flip a)) (fun i _ => by unfold g; positivity) (Finset.mem_univ (col a))
    exact hu.trans (mul_le_mul_of_nonneg_left hv (by norm_num))
  have hav := avg_mono hpoint
  rw [avg_const, avg_mul, avg_sum] at hav
  have hsum : (∑ i : α, avg (fun a => g i a + g i (flip a))) ≤ (Fintype.card α : ℝ) * (2*n) := by
    calc
      _ ≤ ∑ _i : α, (2 * n : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [avg_add, avg_flip]; linarith [hg i]
      _ = _ := by simp
  have hr : (δ * n)^2 ≤ 2 * ((Fintype.card α : ℝ) * (2*n)) := hav.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))
  have hn' := (div_lt_iff₀ (show 0 < δ^2 by positivity)).mp hn
  nlinarith only [hr, mul_pos hn₀ (sub_pos.mpr hn')]

universe u v
abbrev C := Multiplicative (ZMod 2)
abbrev B (n : ℕ) := Fin (2^n) → C
abbrev P := ∀ n : ULift.{u} ℕ, B n.down
def G := P.{u}
instance : CommGroup G.{u} := inferInstanceAs (CommGroup P.{u})
instance : TopologicalSpace C := ⊥
instance : DiscreteTopology C := ⟨rfl⟩
noncomputable instance : Fintype C := Fintype.ofEquiv (ZMod 2) Multiplicative.ofAdd

noncomputable def bd (n : ℕ) (x y : B n) : ℝ := (hammingDist x y : ℝ) / (2:ℝ)^n
noncomputable def gd (x y : G.{u}) : ℝ := ⨆ n : ℕ, bd n (x ⟨n⟩) (y ⟨n⟩)

lemma bd_le (n : ℕ) (x y : B n) : bd n x y ≤ 1 := by
  unfold bd
  apply (div_le_iff₀ (by positivity)).2
  rw [one_mul]
  exact_mod_cast (show hammingDist x y ≤ 2^n by simpa using hammingDist_le_card_fintype (x := x) (y := y))

lemma bd_gd (x y : G.{u}) (n : ℕ) : bd n (x ⟨n⟩) (y ⟨n⟩) ≤ gd x y := by
  have hb : BddAbove (range (fun k : ℕ => bd k (x ⟨k⟩) (y ⟨k⟩))) := ⟨1, by
    rintro _ ⟨k, rfl⟩; exact bd_le _ _ _⟩
  exact le_ciSup hb n

lemma gd_self (x : G.{u}) : gd x x = 0 := by simp [gd, bd]
lemma gd_comm (x y : G.{u}) : gd x y = gd y x := by
  unfold gd
  congr 1
  funext n
  simp only [bd, hammingDist_comm (x ⟨n⟩)]

lemma gd_triangle (x y z : G.{u}) : gd x z ≤ gd x y + gd y z := by
  apply ciSup_le
  intro n
  refine le_trans ?_ (add_le_add (bd_gd x y n) (bd_gd y z n))
  simp only [bd, ← add_div]
  gcongr
  exact_mod_cast hammingDist_triangle (x ⟨n⟩) (y ⟨n⟩) (z ⟨n⟩)

noncomputable instance : MetricSpace G.{u} where
  dist := gd
  dist_self := gd_self
  dist_comm := gd_comm
  dist_triangle := gd_triangle
  eq_of_dist_eq_zero := by
    intro x y h
    change gd x y = 0 at h
    funext i
    have hn := bd_gd x y i.down
    rw [h] at hn
    apply eq_of_hammingDist_eq_zero
    have hh : (hammingDist (x i) (y i) : ℝ) ≤ 0 := by
      have hh := (div_le_iff₀ (show 0 < (2:ℝ)^i.down by positivity)).1 hn
      simpa using hh
    exact_mod_cast (le_antisymm hh (by positivity))

lemma bd_div (n : ℕ) (a b c d : B n) : bd n (a / b) (c / d) ≤ bd n a c + bd n b d := by
  simp only [bd, ← add_div]
  gcongr
  have ht := hammingDist_triangle (a / b) (c / b) (c / d)
  have h₁ : hammingDist (a / b) (c / b) = hammingDist a c := by simp [hammingDist, Pi.div_apply]
  have h₂ : hammingDist (c / b) (c / d) = hammingDist b d := by simp [hammingDist, Pi.div_apply, div_eq_mul_inv]
  rw [h₁, h₂] at ht
  exact_mod_cast ht

instance : IsUniformGroup G.{u} := by
  constructor
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  refine ⟨ε/2, by positivity, ?_⟩
  intro x y hxy
  change gd (x.1 / x.2) (y.1 / y.2) < ε
  have hb : gd (x.1 / x.2) (y.1 / y.2) ≤ gd x.1 y.1 + gd x.2 y.2 := by
    apply ciSup_le
    intro n
    exact (bd_div _ _ _ _ _).trans (add_le_add (bd_gd _ _ _) (bd_gd _ _ _))
  rw [Prod.dist_eq, max_lt_iff] at hxy
  change gd x.1 y.1 < ε/2 ∧ gd x.2 y.2 < ε/2 at hxy
  linarith [hxy.1, hxy.2]

lemma eq_block {x y : G.{u}} {n : ℕ} (h : gd x y < 1 / (2:ℝ)^n) : x ⟨n⟩ = y ⟨n⟩ := by
  have hb := (bd_gd x y n).trans_lt h
  apply eq_of_hammingDist_eq_zero
  have hc := (div_lt_div_iff_of_pos_right (show 0 < (2:ℝ)^n by positivity)).1 hb
  exact Nat.lt_one_iff.mp (by exact_mod_cast hc)

instance : CompleteSpace G.{u} := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro s hs
  rw [Metric.cauchySeq_iff] at hs
  have hblock (n : ℕ) : ∃ N : ℕ, ∀ m ≥ N, s m ⟨n⟩ = s N ⟨n⟩ := by
    obtain ⟨N, hN⟩ := hs (1 / (2:ℝ)^n) (by positivity)
    exact ⟨N, fun m hm => eq_block (hN m hm N le_rfl)⟩
  choose N hN using hblock
  let z : G.{u} := fun i => s (N i.down) i
  refine ⟨z, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨M, hM⟩ := hs (ε/2) (by positivity)
  refine ⟨M, fun m hm => ?_⟩
  change gd (s m) z < ε
  suffices hb : gd (s m) z ≤ ε/2 by linarith
  apply ciSup_le
  intro n
  have he : s (max M (N n)) ⟨n⟩ = z ⟨n⟩ := hN n _ (le_max_right _ _)
  rw [← he]
  exact ((bd_gd _ _ n).trans_lt (hM m hm _ (le_max_left _ _))).le

lemma ham_inv_mul (n : ℕ) (x y : B n) : hammingDist (x⁻¹ * y) (1 : B n) = hammingDist x y := by
  unfold hammingDist
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.mul_apply, Pi.inv_apply, Pi.one_apply]
  apply not_congr
  constructor
  · intro h
    calc
      x i = x i * 1 := (mul_one _).symm
      _ = x i * ((x i)⁻¹ * y i) := congrArg (x i * ·) h.symm
      _ = y i := by simp [← mul_assoc]
  · intro h
    rw [h, inv_mul_cancel]

lemma gd_inv_mul (x y : G.{u}) : gd (x⁻¹ * y) 1 = gd x y := by
  unfold gd
  congr 1
  funext n
  change bd n ((x ⟨n⟩)⁻¹ * y ⟨n⟩) (1 : B n) = bd n (x ⟨n⟩) (y ⟨n⟩)
  unfold bd
  rw [ham_inv_mul]

lemma complete : OMA.S_mo_271680.IsCompleteGroup G.{u} := by
  intro F hF h
  apply CompleteSpace.complete
  rw [Metric.cauchy_iff]
  refine ⟨hF, fun ε hε => ?_⟩
  obtain ⟨A, hA, hAA⟩ := h (Metric.ball 1 ε) (Metric.ball_mem_nhds _ hε)
  refine ⟨A, hA, fun x hx y hy => ?_⟩
  change gd x y < ε
  rw [← gd_inv_mul]
  exact hAA x hx y hy

lemma c_sq (x : C) : x*x = 1 := by
  change Multiplicative.toAdd x + Multiplicative.toAdd x = (0 : ZMod 2)
  rw [← two_mul, show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul]

lemma g_inv (x : G.{u}) : x⁻¹ = x := by
  have hx : x * x = 1 := funext fun i => funext fun a => c_sq (x i a)
  exact (eq_inv_of_mul_eq_one_left hx).symm

def tail (k : ℕ) (x : G.{u}) : G.{u} := fun i => if k ≤ i.down then x i else 1

def chunkEquiv (n k : ℕ) (h : k ≤ n) : Fin (2^k) × Fin (2^(n-k)) ≃ Fin (2^n) :=
  finProdFinEquiv.trans (finCongr (by rw [← pow_add]; congr 1; omega))

def masked (k : ℕ) (x : G.{u}) (b : Cube (2^k)) : G.{u} := fun i a =>
  if h : k ≤ i.down then if b ((chunkEquiv i.down k h).symm a).1 then x i a else 1 else 1

lemma masked_mul (k : ℕ) (x : G.{u}) (b : Cube (2^k)) : masked k x b * masked k x (flip b) = tail k x := by
  funext i a
  change masked k x b i a * masked k x (flip b) i a = tail k x i a
  by_cases h : k ≤ i.down
  · cases hb : b ((chunkEquiv i.down k h).symm a).1 <;> simp [masked, tail, flip, h, hb]
  · simp [masked, tail, h]

lemma masked_dist (k : ℕ) (x : G.{u}) (b c : Cube (2^k)) :
    gd (masked k x b) (masked k x c) ≤ (hammingDist b c : ℝ) / 2^k := by
  apply ciSup_le
  intro n
  change bd n (masked k x b ⟨n⟩) (masked k x c ⟨n⟩) ≤ _
  by_cases h : k ≤ n
  · let e := (chunkEquiv n k h).symm
    have hc : hammingDist (masked k x b ⟨n⟩) (masked k x c ⟨n⟩) ≤ hammingDist b c * 2^(n-k) := by
      unfold hammingDist
      rw [← Fintype.card_fin (2^(n-k)), ← Finset.card_univ, ← Finset.card_product]
      apply Finset.card_le_card_of_injOn e
      · intro a ha
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        intro he
        exact (Finset.mem_filter.mp ha).2 (by simpa [masked, h, e] using congrArg (fun t : Bool => if t then x ⟨n⟩ a else 1) he)
      · intro a _ b _ hab
        exact e.injective hab
    have hp : (2:ℝ)^n = 2^(n-k) * 2^k := by rw [mul_comm, ← pow_add, Nat.add_sub_of_le h]
    have hc' : (hammingDist (masked k x b ⟨n⟩) (masked k x c ⟨n⟩) : ℝ) ≤ (hammingDist b c : ℝ) * 2^(n-k) := by exact_mod_cast hc
    unfold bd
    rw [hp, ← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (div_le_iff₀ (by positivity)).mpr hc'
  · have he (a : Cube (2^k)) : masked k x a ⟨n⟩ = (1 : B n) := by funext j; simp [masked, h]
    rw [he, he]
    simp only [bd, hammingDist_self, Nat.cast_zero, zero_div]
    positivity

lemma block_cont (i : ULift.{u} ℕ) : Continuous (fun x : G.{u} => x i) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hh : (fun y : G.{u} => y i) =ᶠ[𝓝 x] (fun _ : G.{u} => x i) := by
    filter_upwards [Metric.ball_mem_nhds x (show 0 < 1 / (2:ℝ)^i.down by positivity)] with y hy
    exact eq_block (show gd y x < 1 / (2:ℝ)^i.down from hy)
  exact (tendsto_const_nhds : Tendsto (fun _ : G.{u} => x i) (𝓝 x) (𝓝 (x i))).congr' hh.symm

def toProd : G.{u} →* P.{u} := ⟨⟨fun x => x, rfl⟩, fun _ _ => rfl⟩
def fromProd : P.{u} →* G.{u} := ⟨⟨fun x => x, rfl⟩, fun _ _ => rfl⟩

lemma compact_tail {K : Type v} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    (h : G.{u} →* K) (hh : Continuous h) {U : Set K} (hU : U ∈ 𝓝 (1 : K)) :
    ∃ k : ℕ, ∀ x : G.{u}, h (tail k x) ∈ U := by
  classical
  have hm : Continuous (fun p : K × K => p.1 * p.2) := continuous_fst.mul continuous_snd
  have hm' : Tendsto (fun p : K × K => p.1 * p.2) (𝓝 ((1 : K), (1 : K))) (𝓝 1) := by
    simpa [ContinuousAt] using hm.continuousAt (x := ((1 : K), (1 : K)))
  obtain ⟨V₁, hV₁, V₂, hV₂, hmul⟩ := mem_nhds_prod_iff.mp (hm' hU)
  let V := V₁ ∩ V₂
  have hV : V ∈ 𝓝 (1 : K) := inter_mem hV₁ hV₂
  have hi : Continuous (fun p : K × K => p.1⁻¹ * p.2) := continuous_fst.inv.mul continuous_snd
  have hloc (y : K) : ∃ W : Set K, IsOpen W ∧ y ∈ W ∧ ∀ a ∈ W, ∀ b ∈ W, a⁻¹ * b ∈ V := by
    have hi' : Tendsto (fun p : K × K => p.1⁻¹ * p.2) (𝓝 (y,y)) (𝓝 1) := by
      simpa [ContinuousAt] using hi.continuousAt (x := (y,y))
    obtain ⟨A, B, hoA, hyA, hoB, hyB, hs⟩ := mem_nhds_prod_iff'.mp (hi' hV)
    exact ⟨A ∩ B, hoA.inter hoB, ⟨hyA, hyB⟩, fun a ha b hb => hs (show (a,b) ∈ A ×ˢ B from ⟨ha.1, hb.2⟩)⟩
  choose W hWo hWy hW using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hWo (fun y _ => mem_iUnion.mpr ⟨y,hWy y⟩)
  have hcover (y : K) : ∃ i : ↥s, y ∈ W i := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs (mem_univ y))
    obtain ⟨his, hy⟩ := mem_iUnion.mp hi
    exact ⟨⟨i,his⟩,hy⟩
  have ht : Tendsto h (𝓝 (1 : G.{u})) (𝓝 (1 : K)) := by simpa [ContinuousAt] using hh.continuousAt (x := 1)
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp (ht hV)
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * (Fintype.card ↥s : ℝ) / δ^2)
  have hk' : 4 * (Fintype.card ↥s : ℝ) / δ^2 < ((2^k : ℕ) : ℝ) :=
    hk.trans_le (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)
  refine ⟨k, fun x => ?_⟩
  choose col hcol using fun a : Cube (2^k) => hcover (h (masked k x a))
  obtain ⟨a,b,hab,hd⟩ := color_cube col δ hδ hk'
  let A := masked k x a
  let B := masked k x b
  let D := masked k x (flip a)
  have h₁ : h A * h B ∈ V := by
    have he : (h A)⁻¹ = h A := (map_inv h A).symm.trans (congrArg h (g_inv A))
    rw [← he]
    exact hW (col a) _ (hcol a) _ (hab ▸ hcol b)
  have h₂ : (h B)⁻¹ * h D ∈ V := by
    rw [← map_inv, ← map_mul]
    apply hδV
    change gd (B⁻¹ * D) 1 < δ
    rw [gd_inv_mul, gd_comm]
    apply (masked_dist k x _ _).trans_lt
    apply (div_lt_iff₀ (by positivity)).2
    simpa using hd
  have h₃ := hmul (show (h A * h B, (h B)⁻¹ * h D) ∈ V₁ ×ˢ V₂ from ⟨h₁.1, h₂.2⟩)
  change (h A * h B) * ((h B)⁻¹ * h D) ∈ U at h₃
  rw [← masked_mul k x a, map_mul]
  simpa [mul_assoc] using h₃

lemma compact_image {K : Type v} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    (h : G.{u} →* K) (hh : Continuous h) : IsCompact (range h) := by
  let f := h.comp (fromProd : P.{u} →* G.{u})
  have hf : Continuous f := by
    apply continuous_of_continuousAt_one f
    change Tendsto f (𝓝 1) (𝓝 (f 1))
    rw [map_one]
    intro U hU
    change f ⁻¹' U ∈ 𝓝 (1 : P.{u})
    obtain ⟨k,hk⟩ := compact_tail h hh hU
    let q : P.{u} → (∀ j : Fin k, B j.val) := fun x j => x ⟨j.val⟩
    have hq : Continuous q := continuous_pi fun j => continuous_apply _
    have hv : {q (1 : P.{u})} ∈ 𝓝 (q (1 : P.{u})) := IsOpen.mem_nhds (isOpen_discrete _) rfl
    have hv' : q ⁻¹' {q (1 : P.{u})} ∈ 𝓝 (1 : P.{u}) := hq.continuousAt.preimage_mem_nhds hv
    refine mem_of_superset hv' (fun x hx => ?_)
    have he : tail k (fromProd x) = fromProd x := by
      funext i
      by_cases hi : k ≤ i.down
      · simp [tail, hi]
      · have hj : i.down < k := Nat.lt_of_not_ge hi
        have hhx : x i = (1 : B i.down) := congrFun (show q x = q 1 from hx) ⟨i.down, hj⟩
        change (if k ≤ i.down then x i else 1) = x i
        simp [hi, hhx]
    have hhx := hk (fromProd x)
    rw [he] at hhx
    exact hhx
  have hr : IsCompact (range f) := isCompact_range hf
  exact hr

lemma bohr : OMA.S_mo_271680.BohrCompact G.{u} := by
  refine ⟨⟨P.{u}, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    toProd, continuous_pi block_cont, fun _ _ h => h⟩, ?_⟩
  intro K _ _ _ _ _ h hh
  exact compact_image h hh

noncomputable def cNeg : C := Multiplicative.ofAdd (1 : ZMod 2)
lemma cNeg_ne : cNeg ≠ 1 := by
  intro h
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd h)

noncomputable def spike (n : ℕ) : G.{u} := fun i _ => if i.down = n then cNeg else 1

lemma spike_far (n : ℕ) : 1 ≤ gd (spike n : G.{u}) 1 := by
  have he : bd n ((spike n : G.{u}) ⟨n⟩) ((1 : G.{u}) ⟨n⟩) = 1 := by
    change bd n (fun _ => if n = n then cNeg else 1) (1 : B n) = 1
    simp [bd, hammingDist, cNeg_ne]
  rw [← he]
  exact bd_gd _ _ _

lemma noncompact : ¬ CompactSpace G.{u} := by
  intro h
  let : CompactSpace G.{u} := h
  let f : G.{u} → P.{u} := fun x => x
  have hf : Continuous f := continuous_pi block_cont
  let S : Set G.{u} := (Metric.ball 1 1)ᶜ
  have hc : IsClosed (f '' S) := ((Metric.isOpen_ball.isClosed_compl : IsClosed S).isCompact.image hf).isClosed
  have hlim : Tendsto (fun n => f (spike n)) atTop (𝓝 (f 1)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : G.{u}) i) atTop (𝓝 ((1 : G.{u}) i))).congr'
    filter_upwards [eventually_ge_atTop (i.down+1)] with n hn
    have hh : i.down ≠ n := by omega
    change (1 : B i.down) = fun _ => if i.down = n then cNeg else 1
    simp only [if_neg hh]
    rfl
  have hm : f 1 ∈ f '' S := hc.mem_of_tendsto hlim (Eventually.of_forall fun n => ⟨spike n, not_lt.mpr (spike_far n), rfl⟩)
  obtain ⟨y, hy, he⟩ := hm
  have hy' : y = 1 := he
  subst y
  exact hy (Metric.mem_ball_self zero_lt_one)

end BohrExample

open BohrExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271680.main) := by
  intro h
  exact noncompact (h G complete bohr)