import OMAStatements.S_mo_422841

namespace OMA.Ex422841
open S_mo_422841 MonoidAlgebra
universe v
instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

lemma fixedVector {D M : Type*} [Group D] [Finite D] [AddCommGroup M] [Module (ZMod 2) M]
    (hp : IsPGroup 2 D) (ρ : D →* (M →ₗ[ZMod 2] M)) {v : M} (hv : v ≠ 0) :
    ∃ w : M, w ∈ Submodule.span (ZMod 2) (Set.range fun g => ρ g v) ∧ w ≠ 0 ∧ ∀ g : D, ρ g w = w := by
  classical
  let W := Submodule.span (ZMod 2) (Set.range fun g => ρ g v)
  have hvW : v ∈ W := Submodule.subset_span ⟨1, by simp⟩
  have hW (g : D) {w : M} (hw : w ∈ W) : ρ g w ∈ W := by
    refine Submodule.span_induction (p := fun x _ => ρ g x ∈ W) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨h, rfl⟩
      exact Submodule.subset_span ⟨g*h, by simp [map_mul]⟩
    · simp
    · intro x y hx hy ihx ihy
      exact (map_add (ρ g) x y).symm ▸ W.add_mem ihx ihy
    · intro c x hx ih
      exact (map_smul (ρ g) c x).symm ▸ W.smul_mem c ih
  let X := {w : W // w ≠ 0}
  have hne (g : D) {w : M} (hw : w ≠ 0) : ρ g w ≠ 0 := by
    intro hz
    apply hw
    have hi := congrArg (ρ g⁻¹) hz
    simpa [← Module.End.mul_apply, ← map_mul] using hi
  let : MulAction D X :=
    { smul := fun g w => ⟨⟨ρ g w.1.1, hW g w.1.2⟩, fun he => hne g (fun hh => w.2 (Subtype.ext hh)) (congrArg Subtype.val he)⟩
      one_smul := by intro w; apply Subtype.ext; apply Subtype.ext; change ρ 1 w.1.1 = _; simp
      mul_smul := by intro g h w; apply Subtype.ext; apply Subtype.ext; change ρ (g*h) w.1.1 = ρ g (ρ h w.1.1); rw [map_mul]; rfl }
  let : Module.Finite (ZMod 2) W := Module.Finite.span_of_finite _ (Set.finite_range _)
  let : Finite W := Module.finite_of_finite (ZMod 2)
  have cardW : Nat.card W = 2 ^ Module.finrank (ZMod 2) W := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]
  have hnt : Nontrivial W := ⟨⟨⟨v,hvW⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  have hX : Nat.card X + 1 = Nat.card W := by
    let := Fintype.ofFinite W
    let := Fintype.ofFinite X
    simpa only [Nat.card_eq_fintype_card, Fintype.card_option] using Nat.card_congr (Equiv.optionSubtypeNe (0 : W))
  have hdiv : 2 ∣ Nat.card W := by
    rw [cardW]
    exact dvd_pow_self 2 (ne_of_gt (Module.finrank_pos (R := ZMod 2) (M := W)))
  obtain ⟨w, hw⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card X (by omega)
  exact ⟨w.1.1, w.1.2, fun h => w.2 (Subtype.ext h), fun g => congrArg (fun t : X => t.1.1) (hw g)⟩

lemma pAlgIdem {D k : Type*} [Group D] [Finite D] [Field k] [CharP k 2]
    (hD : IsPGroup 2 D) (x : MonoidAlgebra k D) (hx : IsIdempotentElem x) : x = 0 ∨ x = 1 := by
  classical
  let A := MonoidAlgebra k D
  have twoA : (2 : A) = 0 := by
    have H : (2 : k) = 0 := CharP.cast_eq_zero k 2
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap k A) H
  let : Module (ZMod 2) A := AddCommGroup.zmodModule (fun a => by rw [nsmul_eq_mul, Nat.cast_ofNat, twoA, zero_mul])
  let ρ : D →* (A →ₗ[ZMod 2] A) :=
    { toFun := fun g => ((AddMonoidHom.mulLeft (single g 1)) : A →+ A).toZModLinearMap 2
      map_one' := by apply LinearMap.ext; intro a; change single (1 : D) (1:k) * a = a; rw [← one_def, one_mul]
      map_mul' := by intro g h; apply LinearMap.ext; intro a; change single (g*h) (1:k) * a = single g 1 * (single h 1 * a); rw [← mul_assoc, single_mul_single, one_mul] }
  have fixed (y : A) (hy : IsIdempotentElem y) (hn : y ≠ 0) : ∃ v : A, v ≠ 0 ∧ v*y=v ∧ ∀ g : D, v.coeff g = v.coeff 1 := by
    obtain ⟨v, hv, hn, hfix⟩ := fixedVector hD ρ hn
    refine ⟨v, hn, ?_, ?_⟩
    · refine Submodule.span_induction (p := fun z _ => z*y=z) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨g, rfl⟩
        change (single g 1 * y) * y = single g 1 * y
        rw [mul_assoc, show y*y=y from hy]
      · simp
      · intro a b _ _ ha hb
        rw [add_mul, ha, hb]
      · intro c a _ ha
        change (c.val • a) * y = c.val • a
        simp only [nsmul_eq_mul, mul_assoc, ha]
    · intro g
      have hg := congrArg (fun w : A => w.coeff g) (hfix g)
      change (single g 1 * v).coeff g = v.coeff g at hg
      rw [coeff_single_mul_apply v 1 g g, inv_mul_cancel, one_mul] at hg
      exact hg.symm
  by_contra! h
  obtain ⟨v, hv, hvx, hvf⟩ := fixed x hx h.1
  obtain ⟨w, hw, hwy, hwf⟩ := fixed (1-x) hx.one_sub (sub_ne_zero.mpr (Ne.symm h.2))
  have hv₁ : v.coeff 1 ≠ 0 := by
    intro hz
    apply hv
    ext g
    simp [hvf, hz]
  have hvw : w = (w.coeff 1 / v.coeff 1) • v := by
    ext g
    change w.coeff g = (w.coeff 1 / v.coeff 1) * v.coeff g
    rw [hwf g, hvf g, div_mul_cancel₀ _ hv₁]
  apply hw
  calc
    w = w * (1-x) := hwy.symm
    _ = 0 := by rw [mul_sub, mul_one, hvw, smul_mul_assoc, hvx, sub_self]

section Algebra
variable {G k : Type*} [Group G] [Field k]
lemma supp_single {S : Set G} {g : G} (hg : g ∈ S) (c : k) : single g c ∈ algebraOn S := Finsupp.single_mem_supported k c hg
lemma supp_add {S : Set G} {x y : MonoidAlgebra k G} (hx : x ∈ algebraOn S) (hy : y ∈ algebraOn S) : x+y ∈ algebraOn S :=
  (Finsupp.supported k k S).add_mem hx hy
lemma comm_of_single {S : Set G} {x y : MonoidAlgebra k G}
    (hy : y ∈ algebraOn S) (h : ∀ g ∈ S, Commute (single g (1:k)) x) : Commute y x := by
  classical
  change y*x=x*y
  have hy' := (Finsupp.mem_supported k y.coeff).mp hy
  conv_lhs => arg 1; rw [← sum_coeff_single y]
  conv_rhs => arg 2; rw [← sum_coeff_single y]
  simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g hg
  have hc : single g (y.coeff g) = y.coeff g • single g (1:k) := by simp
  rw [hc, smul_mul_assoc, mul_smul_comm, (h g (hy' hg)).eq]
lemma conj_cancel (g : G) (x : MonoidAlgebra k G) : conjugateAlgebra g x * single g 1 = single g 1 * x := by
  refine MonoidAlgebra.induction_linear x ?_ ?_ ?_
  · simp [conjugateAlgebra]
  · intro a b ha hb
    rw [conjugateAlgebra, mapDomain_add, add_mul, mul_add]
    exact congrArg₂ (· + ·) ha hb
  · intro g' c
    simp [conjugateAlgebra, mapDomain_single, single_mul_single, MulAut.conj_apply, mul_assoc]
lemma conj_mul (g : G) (x y : MonoidAlgebra k G) : conjugateAlgebra g (x*y) = conjugateAlgebra g x * conjugateAlgebra g y :=
  map_mul (mapDomainRingHom k (MulAut.conj g).toMonoidHom) x y
lemma conj_eq_of_comm {g : G} {x : MonoidAlgebra k G} (h : Commute (single g 1) x) : conjugateAlgebra g x = x := by
  have H := conj_cancel g x
  rw [h.eq] at H
  have H' := congrArg (fun y => y * single g⁻¹ (1:k)) H
  simpa only [mul_assoc, single_mul_single, mul_inv_cancel, one_mul, ← one_def, mul_one] using H'
lemma proj_eq {U : Subgroup G} {x : MonoidAlgebra k G} (hx : x ∈ algebraOn (Subgroup.centralizer (U : Set G) : Set G)) : brauerProjection U x = x := by
  classical
  ext g
  change (Finsupp.filter (fun a : G => a ∈ Subgroup.centralizer (U : Set G)) x.coeff) g = _
  rw [Finsupp.filter_apply]
  split_ifs with h
  · rfl
  · exact ((Finsupp.mem_supported' k x.coeff).mp hx _ h).symm

noncomputable def E (t : G) (z : k) : MonoidAlgebra k G := single 1 1 + single t z + single (t^2) (z+1)
noncomputable def B (t : G) : MonoidAlgebra k G := single t 1 + single (t^2) 1
lemma E_mem {S : Subgroup G} {t : G} (ht : t ∈ S) (z : k) : E t z ∈ algebraOn (S : Set G) :=
  supp_add (supp_add (supp_single S.one_mem _) (supp_single ht _)) (supp_single (S.pow_mem ht 2) _)
lemma B_mem {S : Subgroup G} {t : G} (ht : t ∈ S) : B (k:=k) t ∈ algebraOn (S : Set G) :=
  supp_add (supp_single ht _) (supp_single (S.pow_mem ht 2) _)
lemma E_ne_zero {t : G} (ht : t ≠ 1) (ht2 : t^2 ≠ 1) (z : k) : E t z ≠ 0 := by
  intro he
  classical
  simpa [E, coeff_add, ht, ht2] using congrArg (fun x : MonoidAlgebra k G => x.coeff 1) he
lemma E_ne_swap {t : G} (ht : t ≠ 1) (ht2 : t^2 ≠ t) (z : k) : E t z ≠ E t (z+1) := by
  intro he
  classical
  simpa [E, coeff_add, Ne.symm ht, ht2] using congrArg (fun x : MonoidAlgebra k G => x.coeff t) he
lemma conj_E (t g : G) (z : k) (h : MulAut.conj g t = t) : conjugateAlgebra g (E t z) = E t z := by
  have h₂ : MulAut.conj g (t^2) = t^2 := by rw [map_pow, h]
  simp only [conjugateAlgebra, E, mapDomain_add, mapDomain_single, map_one, h, h₂]
variable [CharP k 2]
lemma add_self_zero (a : k) : a+a=0 := by
  have H : (2:k)=0 := CharP.cast_eq_zero k 2
  rw [← two_mul, H, zero_mul]
lemma rootFacts (z : k) (h : z*z+z+1=0) : z*z=z+1 ∧ (z+1)*(z+1)=z ∧ z*(z+1)=1 ∧ z+1+1=z := by
  have h2 : (2:k)=0 := CharP.cast_eq_zero k 2
  have hh : z*z=z+1 := by linear_combination h - (z+1)*h2
  exact ⟨hh, by linear_combination hh+(z+1)*h2, by linear_combination hh+z*h2, by linear_combination h2⟩
lemma root_swap (z : k) (h : z*z+z+1=0) : (z+1)*(z+1)+(z+1)+1=0 := by
  have h2 : (2:k)=0 := CharP.cast_eq_zero k 2
  linear_combination h + (z+1)*h2
lemma sum_E (t : G) (z : k) : E t z + E t (z+1) = B (k:=k) t := by
  have h : z+1+1=z := by rw [add_assoc, add_self_zero, add_zero]
  have hz : z+(z+1)=1 := by rw [← add_assoc, add_self_zero, zero_add]
  have hz' : z+1+z=1 := by rwa [add_comm]
  unfold E B
  rw [h]
  calc
    _ = (single (1:G) (1:k) + single 1 1) + (single t z + single t (z+1)) + (single (t^2) (z+1) + single (t^2) z) := by abel
    _ = _ := by rw [← single_add, ← single_add, ← single_add, add_self_zero, hz, hz', single_zero, zero_add]
lemma mul_pows (t : G) (ht : t^3=1) : t*t^2=1 ∧ t^2*t=1 ∧ t^2*t^2=t := by
  have h₁ : t*t^2=1 := by simpa [pow_succ', show 3 = 2+1 by rfl] using ht
  have h₂ : t^2*t=1 := by simpa [pow_succ, show 3 = 2+1 by rfl] using ht
  exact ⟨h₁,h₂, by rw [pow_two t, ← mul_assoc]; simpa [pow_two] using congrArg (· * t) h₂⟩
lemma E_mul_t {t : G} (ht : t^3=1) {z : k} (hz : z*z+z+1=0) : E t z * single t (1:k) = (z+1) • E t z := by
  obtain ⟨_,h₂,_⟩ := mul_pows t ht
  obtain ⟨_,hz₂,hz₃,_⟩ := rootFacts z hz
  unfold E
  simp only [add_mul, single_mul_single, one_mul, mul_one, h₂, smul_add, smul_single, smul_eq_mul, hz₂]
  rw [show z*z+z=1 by simpa only [mul_add, mul_one] using hz₃, pow_two t]
  abel
lemma E_mul_t2 {t : G} (ht : t^3=1) {z : k} (hz : z*z+z+1=0) : E t z * single (t^2) (1:k) = z • E t z := by
  calc
    _ = E t z * (single t 1 * single t 1) := by rw [single_mul_single, one_mul, pow_two]
    _ = _ := by rw [← mul_assoc, E_mul_t ht hz, smul_mul_assoc, E_mul_t ht hz, smul_smul, (rootFacts z hz).2.1]
lemma E_props {t : G} (ht : t^3=1) {z : k} (hz : z*z+z+1=0) : IsIdempotentElem (E t z) ∧ E t z * E t (z+1) = 0 ∧ E t z * B t = E t z := by
  have hB : E t z * B t = E t z := by
    rw [B, mul_add, E_mul_t ht hz, E_mul_t2 ht hz, ← add_smul, add_comm (z+1) z, ← add_assoc, add_self_zero, zero_add, one_smul]
  have hE : E t z * E t z = E t z := by
    conv_lhs => arg 2; rw [E]
    rw [mul_add, mul_add, ← one_def, mul_one]
    have h (g : G) (c : k) : single g c = c • (single g (1:k)) := by simp
    rw [h t z, h (t^2) (z+1), mul_smul_comm, mul_smul_comm, E_mul_t ht hz, E_mul_t2 ht hz, smul_smul, smul_smul,
      (rootFacts z hz).2.2.1, mul_comm (z+1) z, (rootFacts z hz).2.2.1, add_assoc (E t z), ← add_smul, add_self_zero, zero_smul, add_zero]
  have hh := hB
  rw [← sum_E t z, mul_add, hE] at hh
  exact ⟨hE, add_left_cancel (hh.trans (add_zero _).symm), hB⟩
lemma B_idem {t : G} (ht : t^3=1) {z : k} (hz : z*z+z+1=0) : IsIdempotentElem (B (k:=k) t) := by
  calc
    B t * B t = (E t z + E t (z+1))*B t := by rw [sum_E]
    _ = B t := by rw [add_mul, (E_props ht hz).2.2, (E_props ht (root_swap z hz)).2.2, sum_E]
lemma conj_flip (t g : G) (z : k) (ht : t^3=1) (h : MulAut.conj g t = t^2) : conjugateAlgebra g (E t z) = E t (z+1) := by
  have hz : z+1+1=z := by rw [add_assoc, add_self_zero, add_zero]
  have h₂ : MulAut.conj g (t^2) = t := by rw [map_pow, h, pow_two, (mul_pows t ht).2.2]
  simp only [conjugateAlgebra, E, mapDomain_add, mapDomain_single, map_one, h, h₂, hz, add_right_comm]
lemma algOn_image (P : Subgroup G) (x : MonoidAlgebra k P) : mapDomainAlgHom k k P.subtype x ∈ algebraOn (P : Set G) := by
  change (mapDomain (↑P.subtype) x).coeff ∈ Finsupp.supported k k (P : Set G)
  rw [Finsupp.mem_supported']
  intro g hg
  rw [coeff_mapDomain]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨p,rfl⟩
  exact hg p.2
lemma outside {P : Subgroup G} {a : G} (ha : a ∉ P) (p : P) : a⁻¹ * p.1 ∉ Set.range (P.subtype : P → G) := by
  rintro ⟨q,hq⟩
  apply ha
  have h : a = p.1 * q.1⁻¹ := by
    change q.1 = a⁻¹ * p.1 at hq
    rw [hq]
    group
  rw [h]
  exact P.mul_mem p.2 (P.inv_mem q.2)
lemma corner_inj {P : Subgroup G} {t : G} (ht : t ∉ P) (ht2 : t^2 ∉ P) (z : k) :
    Function.Injective fun x : MonoidAlgebra k P => E t z * mapDomainAlgHom k k P.subtype x := by
  intro x y h
  ext p
  have H (v : MonoidAlgebra k P) : (E t z * mapDomainAlgHom k k P.subtype v).coeff p.1 = v.coeff p := by
    let w := mapDomainAlgHom k k P.subtype v
    have hz (b : G) (hb : b ∉ Set.range (P.subtype : P → G)) : w.coeff b = 0 := by
      change (Finsupp.mapDomain (↑P.subtype) v.coeff) b = 0
      exact Finsupp.mapDomain_of_notMem_range _ _ hb
    have hw : w.coeff p.1 = v.coeff p := Finsupp.mapDomain_apply' Set.univ v.coeff (Set.subset_univ _) P.subtype_injective.injOn (Set.mem_univ p)
    change (E t z * w).coeff p.1 = _
    rw [E, add_mul, add_mul, ← one_def, one_mul]
    simp only [coeff_add, Finsupp.add_apply, coeff_single_mul_apply, hz _ (outside ht p), hz _ (outside ht2 p), mul_zero, add_zero]
    exact hw
  exact (H x).symm.trans ((congrArg (fun a : MonoidAlgebra k G => a.coeff p.1) h).trans (H y))
end Algebra

open DihedralGroup (r sr)
def parity {n : ℕ} : DihedralGroup n →* Multiplicative (ZMod 2) where
  toFun x := match x with | r _ => 1 | sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' x y := by cases x <;> cases y <;> simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr] <;> rfl
abbrev D := DihedralGroup 4 × DihedralGroup 4
def sig : D →* Multiplicative (ZMod 2) where
  toFun x := parity x.1 * parity x.2
  map_one' := rfl
  map_mul' x y := by
    change parity (x.1 * y.1) * parity (x.2 * y.2) = _
    rw [map_mul, map_mul]; exact mul_mul_mul_comm ..
def gp : Subgroup (DihedralGroup 3 × D) := (parity.comp (MonoidHom.fst (DihedralGroup 3) D) / sig.comp (MonoidHom.snd (DihedralGroup 3) D)).ker
instance (g : DihedralGroup 3 × D) : Decidable (g ∈ gp) := inferInstanceAs (Decidable (parity g.1 / sig g.2 = 1))
instance : Fintype (↥gp) := Subtype.fintype _
instance : DecidableEq (↥gp) := Subtype.instDecidableEq
abbrev G := ULift.{v} (↥gp)
def first : G.{v} →* DihedralGroup 3 where
  toFun g := g.down.1.1
  map_one' := rfl
  map_mul' _ _ := rfl
def P : Subgroup G.{v} := first.ker
instance (g : G.{v}) : Decidable (g ∈ P) := inferInstanceAs (Decidable (first g = 1))
def t : G.{v} := ⟨⟨(r 1, (1,1)), by decide⟩⟩
def a : G.{v} := ⟨⟨(1, (r 1,1)), by decide⟩⟩
def d : G.{v} := ⟨⟨(1, (1,r 1)), by decide⟩⟩
def s : G.{v} := ⟨⟨(sr 0, (sr 0,1)), by decide⟩⟩
def u : G.{v} := ⟨⟨(sr 0, (1,sr 0)), by decide⟩⟩
def Q : Subgroup G.{v} := Subgroup.zpowers a
def R : Subgroup G.{v} := Subgroup.zpowers d
lemma Q_le : Q.{v} ≤ P := Subgroup.zpowers_le.mpr (by decide)
lemma R_le : R.{v} ≤ P := Subgroup.zpowers_le.mpr (by decide)
lemma t_cube : t.{v} ^ 3 = 1 := by decide
lemma t_ne : t.{v} ≠ 1 := by decide
lemma t_two_ne : t.{v} ^ 2 ≠ t := by decide
lemma t_two_ne_one : t.{v} ^ 2 ≠ 1 := by decide
lemma t_out : t.{v} ∉ P := by decide
lemma t2_out : t.{v}^2 ∉ P := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma conj_a : ∀ g : G.{v}, MulAut.conj g a = a ∨ MulAut.conj g a = a⁻¹ := by decide
lemma norm_Q (g : G.{v}) : Q.map (MulAut.conj g).toMonoidHom = Q := by
  rw [Q, MonoidHom.map_zpowers]
  rcases conj_a g with h | h
  · exact congrArg Subgroup.zpowers h
  · rw [show (MulAut.conj g).toMonoidHom a = a⁻¹ from h, Subgroup.zpowers_inv]
lemma norm_Q' (g : G.{v}) : g ∈ Subgroup.normalizer (Q : Set G.{v}) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  exact norm_Q g
lemma zp_mem_centralizer {x y : G.{v}} (h : Commute x y) : y ∈ Subgroup.centralizer (Subgroup.zpowers x : Set G.{v}) := by
  rw [Subgroup.mem_centralizer_iff]
  rintro _ ⟨n, rfl⟩
  exact (h.zpow_left n).eq
lemma s_R : s ∈ Subgroup.centralizer (R : Set G.{v}) := zp_mem_centralizer (show d*s=s*d by decide)
lemma u_Q : u ∈ Subgroup.centralizer (Q : Set G.{v}) := zp_mem_centralizer (show a*u=u*a by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma flip_or_fix : ∀ g : G.{v}, g * t = t * g ∨ g * t = t ^ 2 * g := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma t_comm_P : ∀ g : G.{v}, g ∈ P → t*g=g*t := by decide
lemma flip_s : s.{v}*t=t^2*s := by decide
lemma flip_u : u.{v}*t=t^2*u := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma no_flip_QR : ∀ g : G.{v}, a*g=g*a → d*g=g*d → t*g=g*t := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma cardP : Nat.card P.{v} = 2^5 := by
  let : Fintype P.{v} := Subtype.fintype _
  rw [Nat.card_eq_fintype_card]
  decide
lemma pP : IsPGroup 2 P.{v} := IsPGroup.of_card cardP
lemma decomp (g : G.{v}) (hg : Commute t g) : ∃ (i : Fin 3) (p : P.{v}), g = t ^ i.val * p.1 := by
  let p : G.{v} := ⟨⟨(1,g.down.1.2), by
    have h : parity g.down.1.1 / sig g.down.1.2 = 1 := g.down.2
    have H : ∀ z : DihedralGroup 3, r 1 * z = z * r 1 → parity z = 1 := by decide
    have hh := H _ (congrArg (fun q : G.{v} => q.down.1.1) hg.eq)
    change parity (1 : DihedralGroup 3) / sig g.down.1.2 = 1
    simpa only [hh, map_one] using h⟩⟩
  have h : ∀ z : DihedralGroup 3, r 1 * z = z * r 1 → ∃ i : Fin 3, z = (r 1) ^ i.val := by decide
  obtain ⟨i, hi⟩ := h _ (congrArg (fun q : G.{v} => q.down.1.1) hg.eq)
  refine ⟨i, ⟨p,rfl⟩, ULift.ext _ _ (Subtype.ext (Prod.ext ?_ ?_))⟩
  · change g.down.1.1 = (r 1)^i.val * 1
    simpa using hi
  · change g.down.1.2 = (1 : D)^i.val * g.down.1.2
    simp
lemma pOver {V : Subgroup G.{v}} (hV : IsPGroup 2 V) (hc : ∀ g ∈ V, Commute t g) : V ≤ P := by
  intro g hg
  obtain ⟨n, hn⟩ := hV ⟨g,hg⟩
  have h₂ : (first g)^(2^n) = 1 := by
    have he := congrArg (first.comp V.subtype) hn
    rw [map_pow, map_one] at he
    exact he
  have h₃ : (first g)^3 = 1 := (show ∀ z : DihedralGroup 3, r 1 * z = z * r 1 → z^3=1 by decide) _
    (congrArg (first : G.{v} → DihedralGroup 3) (hc g hg).eq)
  rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h₃) with hd | hd
  · exact orderOf_eq_one_iff.mp hd
  · have hh := orderOf_dvd_of_pow_eq_one h₂
    rw [hd] at hh
    exact False.elim ((show ¬ 3 ∣ 2 by decide) (Nat.prime_three.dvd_of_dvd_pow hh))
lemma conj_of_mul {g w : G.{v}} (h : g*t = w*g) : MulAut.conj g t = w := by
  rw [MulAut.conj_apply, h, mul_assoc, mul_inv_cancel, mul_one]

section Blocks
variable {k : Type*} [Field k] [CharP k 2]
lemma E_comm {g : G.{v}} (z : k) (h : Commute t g) : Commute (single g (1:k)) (E t z) := by
  have he := conj_cancel g (E t z)
  rw [conj_E t g z (conj_of_mul h.eq.symm)] at he
  exact he.symm
lemma B_conj (g : G.{v}) (z : k) : conjugateAlgebra g (B (k:=k) t) = B t := by
  rw [← sum_E t z]
  change mapDomain _ (E t z + E t (z+1)) = _
  rw [mapDomain_add]
  change conjugateAlgebra g (E t z) + conjugateAlgebra g (E t (z+1)) = _
  rcases flip_or_fix g with hf | hf
  · rw [conj_E t g z (conj_of_mul hf), conj_E t g (z+1) (conj_of_mul hf)]
  · rw [conj_flip t g z t_cube (conj_of_mul hf), conj_flip t g (z+1) t_cube (conj_of_mul hf), add_assoc z, add_self_zero, add_zero, add_comm]
lemma B_central {S : Subgroup G.{v}} (ht : t ∈ S) (z : k) : centralIn (S : Set G.{v}) (B (k:=k) t) := by
  refine ⟨B_mem ht, fun x hx => (comm_of_single hx (fun g _ => ?_)).eq⟩
  change single g 1 * B t = B t * single g (1:k)
  simpa only [B_conj g z] using (conj_cancel g (B (k:=k) t)).symm
lemma B_nonzero : B (k:=k) t.{v} ≠ 0 := by
  intro h
  simpa [B, coeff_add, t_two_ne] using congrArg (fun x : MonoidAlgebra k G.{v} => x.coeff t) h
lemma corner_range (z : k) (hz : z*z+z+1=0) (x : MonoidAlgebra k G.{v}) :
    ∃ y : MonoidAlgebra k P.{v}, E t z * mapDomainAlgHom k k P.subtype y = E t z*x*E t z := by
  let j := mapDomainAlgHom k k P.{v}.subtype
  let f := E t.{v} z
  change ∃ y, f*j y = f*x*f
  have hf : f*f=f := (E_props t_cube hz).1
  have hj (p : P.{v}) : j (single p 1) = single p.1 1 := mapDomain_single
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change ∃ y, f*j y = f*single g 1*f
    rcases flip_or_fix g with hh | hh
    · have H : single g (1:k)*f = f*single g 1 := (E_comm z (show Commute t g from hh.symm)).eq
      rw [mul_assoc, H, ← mul_assoc, hf]
      obtain ⟨i,p,hgp⟩ := decomp g hh.symm
      rw [hgp, ← show single (t^i.val) (1:k) * single p.1 1 = single (t^i.val*p.1) 1 by rw [single_mul_single, one_mul], ← mul_assoc]
      fin_cases i
      · exact ⟨single p 1, by simp only [hj, pow_zero, ← one_def, mul_one]⟩
      · refine ⟨(z+1) • single p 1, ?_⟩
        change f*j ((z+1) • single p 1) = (E t z*single t 1)*single p.1 1
        rw [map_smul, hj, mul_smul_comm, E_mul_t t_cube hz, smul_mul_assoc]
      · refine ⟨z • single p 1, ?_⟩
        change f*j (z • single p 1) = (E t z*single (t^2) 1)*single p.1 1
        rw [map_smul, hj, mul_smul_comm, E_mul_t2 t_cube hz, smul_mul_assoc]
    · have H := conj_cancel g f
      change conjugateAlgebra g (E t z)*single g 1 = single g 1*f at H
      rw [conj_flip t g z t_cube (conj_of_mul hh)] at H
      exact ⟨0, by rw [map_zero, mul_zero, mul_assoc, ← H, ← mul_assoc, show f*E t (z+1)=0 from (E_props t_cube hz).2.1, zero_mul]⟩
  | add a b ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p+q, by rw [map_add, mul_add, hp, hq, ← add_mul, ← mul_add]⟩
  | smul c a ha =>
    obtain ⟨p,hp⟩ := ha
    exact ⟨c • p, by rw [map_smul, mul_smul_comm, hp, mul_smul_comm, smul_mul_assoc]⟩
lemma corner_idem (z : k) (hz : z*z+z+1=0) (x : MonoidAlgebra k G.{v})
    (hx : IsIdempotentElem x) (he : E t z*x*E t z=x) : x=0 ∨ x=E t z := by
  let j := mapDomainAlgHom k k P.{v}.subtype
  let f := E t.{v} z
  obtain ⟨y,hy⟩ := corner_range z hz x
  rw [he] at hy
  change f*j y=x at hy
  have hc : Commute (j y) f := comm_of_single (algOn_image P y) (fun g hg => E_comm z (t_comm_P g hg))
  have hyy : IsIdempotentElem y := by
    apply corner_inj t_out t2_out z
    change f*j (y*y) = f*j y
    rw [map_mul, ← mul_assoc]
    calc
      f*j y*j y = (f*f)*(j y*j y) := by rw [show f*f=f from (E_props t_cube hz).1, mul_assoc]
      _ = f*((f*j y)*j y) := by simp only [mul_assoc]
      _ = f*((j y*f)*j y) := by rw [← hc.eq]
      _ = (f*j y)*(f*j y) := by simp only [mul_assoc]
      _ = _ := by rw [hy, show x*x=x from hx]
  rcases pAlgIdem pP y hyy with h | h
  · left; rw [← hy, h, map_zero, mul_zero]
  · right; rw [← hy, h, map_one, mul_one]
lemma E_block {S : Subgroup G.{v}} (ht : t ∈ S) (hc : ∀ g ∈ S, Commute t g) (z : k) (hz : z*z+z+1=0) : IsBlock S (E t z) := by
  refine ⟨⟨E_mem ht z, fun y hy => (comm_of_single hy fun g hg => E_comm z (hc g hg)).eq⟩,
    (E_props t_cube hz).1, E_ne_zero t_ne t_two_ne_one z, ?_⟩
  intro x hcx hx hxe
  exact corner_idem z hz x hx (by rw [hcx.2 _ (E_mem ht z), hxe, hxe])
lemma B_block {S : Subgroup G.{v}} (ht : t ∈ S) (g : G.{v}) (hg : g ∈ S) (hf : g*t = t^2*g) (z : k) (hz : z*z+z+1=0) : IsBlock S (B (k:=k) t) := by
  have hcen := B_central ht z
  refine ⟨hcen, B_idem t_cube hz, B_nonzero, ?_⟩
  intro x hcx hx hxb
  let f := E t.{v} z
  have hcf : Commute f x := hcx.2 _ (E_mem ht z)
  have hei : IsIdempotentElem f := (E_props t_cube hz).1
  have hy : f*x=0 ∨ f*x=f := corner_idem z hz (f*x) (IsIdempotentElem.mul_of_commute hcf hei hx) (by
    calc
      f*(f*x)*f = (f*f)*(x*f) := by simp only [mul_assoc]
      _ = f*(x*f) := by rw [show f*f=f from hei]
      _ = f*(f*x) := by rw [hcf.eq]
      _ = f*x := by rw [← mul_assoc, show f*f=f from hei])
  have hfix : conjugateAlgebra g x = x := conj_eq_of_comm (hcx.2 _ (supp_single hg (1:k)))
  have hsplit : f*x + E t (z+1)*x=x := by
    rw [← add_mul, show f+E t (z+1)=B t from sum_E t z, ← hcen.2 x hcx.1, hxb]
  rcases hy with hy | hy
  · have H := congrArg (conjugateAlgebra g) hy
    change conjugateAlgebra g (E t z*x) = _ at H
    rw [conj_mul, conj_flip t g z t_cube (conj_of_mul hf), hfix] at H
    change E t (z+1)*x = mapDomain _ 0 at H
    rw [mapDomain_zero] at H
    rw [hy, H, add_zero] at hsplit
    exact Or.inl hsplit.symm
  · have H := congrArg (conjugateAlgebra g) hy
    change conjugateAlgebra g (E t z*x) = conjugateAlgebra g (E t z) at H
    rw [conj_mul, conj_flip t g z t_cube (conj_of_mul hf), hfix] at H
    rw [hy, H, show f+E t (z+1)=B t from sum_E t z] at hsplit
    exact Or.inr hsplit.symm

abbrev C (U : Subgroup G.{v}) := Subgroup.centralizer (U : Set G.{v})
def Good (U : Subgroup G.{v}) : Prop := ∀ g ∈ C U, Commute t g
noncomputable def eAt (z : k) (U : Subgroup G.{v}) : MonoidAlgebra k G.{v} := by
  classical
  exact if Good U then E t z else B t
lemma t_mem_C {U : Subgroup G.{v}} (hU : U ≤ P) : t ∈ C U :=
  Subgroup.mem_centralizer_iff.mpr fun g hg => (t_comm_P g (hU hg)).symm
lemma good_mono {U V : Subgroup G.{v}} (h : U ≤ V) (hh : Good U) : Good V := fun g hg => hh g
  (Subgroup.mem_centralizer_iff.mpr fun w hw => Subgroup.mem_centralizer_iff.mp hg w (h hw))
lemma good_QR : Good (Q.{v} ⊔ R) := by
  intro g hg
  have H := Subgroup.mem_centralizer_iff.mp hg
  exact no_flip_QR g (H a ((show Q ≤ Q ⊔ R from le_sup_left) (Subgroup.mem_zpowers a)))
    (H d ((show R ≤ Q ⊔ R from le_sup_right) (Subgroup.mem_zpowers d)))
lemma not_good_Q : ¬ Good Q.{v} := by
  intro h
  exact t_two_ne (mul_right_cancel (flip_u.symm.trans (h u u_Q).eq.symm))
lemma BP_at (z : k) (hz : z*z+z+1=0) (U : Subgroup G.{v}) (hU : U ≤ P) : IsBrauerPair 2 (B (k:=k) t) (U,eAt z U) := by
  classical
  refine ⟨pP.to_le hU, ?_, ?_⟩
  · by_cases h : Good U
    · simpa only [eAt, if_pos h] using E_block (t_mem_C hU) h z hz
    · obtain ⟨g,hng⟩ := not_forall.mp h
      have hh : g ∈ C U ∧ ¬ Commute t g := Classical.not_imp.mp hng
      rcases flip_or_fix g with hfix | hflip
      · exact (hh.2 hfix.symm).elim
      · simpa only [eAt, if_neg h] using B_block (t_mem_C hU) g hh.1 hflip z hz
  · change brauerProjection U (B t)*eAt z U=eAt z U
    rw [proj_eq (B_mem (t_mem_C hU))]
    by_cases h : Good U
    · rw [eAt, if_pos h, ← (B_central (S:=⊤) (Subgroup.mem_top t) z).2 _ (E_mem (Subgroup.mem_top t) z), (E_props t_cube hz).2.2]
    · rw [eAt, if_neg h]
      exact B_idem t_cube hz
lemma step_at (z : k) (hz : z*z+z+1=0) {U V : Subgroup G.{v}} (hV : V ≤ P) (hUV : U ≤ V)
    (hN : V ≤ Subgroup.normalizer (U : Set G.{v})) : BrauerPairLE 2 (B (k:=k) t) (U,eAt z U) (V,eAt z V) := by
  classical
  refine Relation.ReflTransGen.single ⟨BP_at z hz U (hUV.trans hV), BP_at z hz V hV, hUV, ?_, ?_⟩
  · intro g hg
    refine ⟨hN hg, ?_⟩
    by_cases h : Good U
    · simpa only [eAt, if_pos h] using conj_E t g z (conj_of_mul (t_comm_P g (hV hg)).symm)
    · simpa only [eAt, if_neg h] using B_conj g z
  · change brauerProjection V (eAt z U)*eAt z V=eAt z V
    by_cases h : Good U
    · rw [eAt, if_pos h, proj_eq (E_mem (t_mem_C hV) z), show eAt z V=E t z by simp only [eAt, if_pos (good_mono hUV h)]]
      exact (E_props t_cube hz).1
    · rw [eAt, if_neg h]
      exact (BP_at z hz V hV).2.2
lemma all_at (z : k) (hz : z*z+z+1=0) (U : Subgroup G.{v}) (hU : U ≤ P) :
    BrauerPairLE 2 (B (k:=k) t) (U,eAt z U) (P,E t z) := by
  have he : (U.comap P.subtype).map P.subtype = U := by
    ext x
    exact ⟨fun ⟨y,hy,hxy⟩ => hxy ▸ hy, fun hx => ⟨⟨x,hU hx⟩,hx,rfl⟩⟩
  rw [← he]
  let : Group.IsNilpotent P.{v} := pP.isNilpotent
  generalize U.comap P.subtype = T
  clear he hU U
  refine (wellFounded_gt (α := Subgroup P.{v})).induction (C := fun A =>
    BrauerPairLE 2 (B (k:=k) t) (A.map P.subtype,eAt z (A.map P.subtype)) (P,E t z)) T ?_
  intro T ih
  by_cases h : T = ⊤
  · subst T
    have htop : (⊤ : Subgroup P.{v}).map P.subtype = P := by
      ext x
      exact ⟨fun ⟨y,_,hxy⟩ => hxy ▸ y.2, fun hx => ⟨⟨x,hx⟩,Subgroup.mem_top _,rfl⟩⟩
    rw [htop, show eAt z P.{v}=E t z by simp only [eAt, if_pos (good_mono (sup_le Q_le R_le) good_QR)]]
    exact Relation.ReflTransGen.refl
  · have hh := Group.normalizerCondition_of_isNilpotent T (lt_top_iff_ne_top.mpr h)
    have hm : (Subgroup.normalizer (T : Set P.{v})).map P.subtype ≤ P := by
      rintro _ ⟨g,hg,rfl⟩
      exact g.2
    exact (step_at z hz hm (Subgroup.map_mono hh.le) (Subgroup.le_normalizer_map P.subtype)).trans (ih _ hh)
lemma projection_zero {U : Subgroup G.{v}} (h : t ∉ C U) : brauerProjection U (B (k:=k) t) = 0 := by
  classical
  have h₂ : t^2 ∉ C U := by
    intro ht
    apply h
    simpa only [pow_two (t^2), (mul_pows t t_cube).2.2] using (C U).pow_mem ht 2
  ext g
  change (Finsupp.filter (fun a : G.{v} => a ∈ C U) (B (k:=k) t).coeff) g = 0
  rw [Finsupp.filter_apply]
  split_ifs with hg
  · have h₁ : t ≠ g := fun H => h (H ▸ hg)
    have h₃ : t^2 ≠ g := fun H => h₂ (H ▸ hg)
    simp [B, coeff_add, h₁, h₃]
  · rfl
lemma sub_le {p : ℕ} {b : MonoidAlgebra k G.{v}} {x y : Subgroup G.{v} × MonoidAlgebra k G.{v}}
    (h : BrauerPairLE p b x y) : x.1 ≤ y.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans he.2.2.1
lemma pair_eq {p : ℕ} {b : MonoidAlgebra k G.{v}} {x y : Subgroup G.{v} × MonoidAlgebra k G.{v}}
    (h : BrauerPairLE p b x y) (he : x.1=y.1) : x=y := by
  induction h with
  | refl => rfl
  | @tail w u h₁ h₂ ih =>
    have hh : w.1=u.1 := le_antisymm h₂.2.2.1 (he ▸ sub_le h₁)
    have habs := h₂.2.2.2.2
    have hv' : IsBlock (C u.1) w.2 := hh ▸ h₂.1.2.1
    have hw := h₂.2.1.2.1
    rw [proj_eq hv'.1.1] at habs
    have hprod : u.2*w.2=u.2 := (hv'.1.2 _ hw.1.1).trans habs
    have hlast := (hv'.2.2.2 _ hw.1 hw.2.1 hprod).resolve_left hw.2.2.1
    exact (ih (he.trans hh.symm)).trans (Prod.ext hh hlast.symm)
lemma maximal (z : k) (hz : z*z+z+1=0) : IsMaximalBrauerPair 2 (B (k:=k) t.{v}) (P,E t z) := by
  refine ⟨?_, ?_⟩
  · simpa only [eAt, if_pos (good_mono (sup_le Q_le R_le) good_QR)] using BP_at z hz P le_rfl
  · intro y hy hle
    have hC : t ∈ C y.1 := by
      by_contra h
      have hh := hy.2.2
      rw [projection_zero h, zero_mul] at hh
      exact hy.2.1.2.2.1 hh.symm
    have hyP : y.1 ≤ P := pOver hy.1 fun g hg => (Subgroup.mem_centralizer_iff.mp hC g hg).symm
    exact (pair_eq hle (le_antisymm (sub_le hle) hyP)).symm
end Blocks
lemma root_exist (k : Type*) [Field k] [IsAlgClosed k] : ∃ z : k, z*z+z+1=0 := by
  let f : Polynomial k := Polynomial.X^2+Polynomial.X+1
  have hdeg : f.degree ≠ 0 := by
    have h : f.natDegree = 2 := by
      dsimp [f]
      compute_degree!
    rw [Polynomial.degree_eq_natDegree (fun he => by simp [he] at h), h]
    decide
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root f hdeg
  exact ⟨z, by simpa [Polynomial.IsRoot, f, pow_two] using hz⟩
end OMA.Ex422841

open OMA.Ex422841 OMA.S_mo_422841 MonoidAlgebra in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422841.main) := by
  classical
  intro h
  let k := AlgebraicClosure (ULift (ZMod 2))
  specialize h G k 2 Nat.prime_two
  obtain ⟨z,hz⟩ := root_exist k
  specialize h (B t) (B_block (Subgroup.mem_top t) s (Subgroup.mem_top s) flip_s z hz)
    P (E t z) (maximal z hz) (fun U _ => eAt z U) (fun U hU => ⟨BP_at z hz U hU, all_at z hz U hU⟩) Q Q_le
    (fun U hU g he _ => by rw [← he, norm_Q g]) R (fun g hg => ⟨R_le hg,norm_Q' g⟩)
  change centralIn (pairNormalizer Q (eAt z Q) ∩ (C R : Set G)) (eAt z (Q ⊔ R)) at h
  simp only [eAt, if_pos good_QR, if_neg not_good_Q] at h
  have hs := (show s ∈ pairNormalizer Q (B (k:=k) t) ∩ (C R : Set G) from ⟨⟨norm_Q' s,B_conj s z⟩,s_R⟩)
  have he := conj_eq_of_comm (h.2 _ (supp_single hs (1:k)))
  rw [conj_flip t s z t_cube (conj_of_mul flip_s)] at he
  exact E_ne_swap t_ne t_two_ne z he.symm
