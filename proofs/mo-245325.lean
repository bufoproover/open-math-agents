import OMAStatements.S_mo_245325
open OMA.S_mo_245325
open scoped Pointwise BigOperators
open Subgroup Matrix
namespace OMA.Work245325

noncomputable def quotMapEquiv {A B : Type*} (s : Setoid A) (t : Setoid B) (f : A → B)
    (hf : ∀ a b, s a b ↔ t (f a) (f b)) (hs : ∀ b, ∃ a, t (f a) b) : Quotient s ≃ Quotient t := by
  let F : Quotient s → Quotient t := Quotient.map f (fun a b h => (hf a b).mp h)
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro a b
    induction a using Quotient.inductionOn with | h a =>
      induction b using Quotient.inductionOn with | h b =>
        intro h
        exact Quotient.sound ((hf a b).mpr (Quotient.exact h))
  · intro q
    induction q using Quotient.inductionOn with | h q =>
      obtain ⟨a, ha⟩ := hs q
      exact ⟨Quotient.mk _ a, Quotient.sound ha⟩

section
variable {G : Type*} [Group G] {d : ℕ}

abbrev El (G : Type*) [Group G] (d : ℕ) := {x : G // orderOf x = d}
abbrev Cs (G : Type*) [Group G] (d : ℕ) := Setoid.comap
  (fun H : CyclicSubgroupsOfOrder G d => H.val) (MulAction.orbitRel (ConjAct G) (Subgroup G))
abbrev Cq (G : Type*) [Group G] (d : ℕ) := Quotient (Cs G d)
def cyc (x : El G d) : CyclicSubgroupsOfOrder G d :=
  ⟨zpowers x.val, inferInstance, (Nat.card_zpowers _).trans x.property⟩

lemma cyc_surj : Function.Surjective (cyc (G := G) (d := d)) := by
  intro H
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp H.property.1
  have he : zpowers (x : G) = H.val := by
    have ht : (⊤ : Subgroup H.val).map H.val.subtype = H.val := by
      ext z; exact ⟨fun ⟨w, _, hw⟩ => hw ▸ w.property, fun hz => ⟨⟨z,hz⟩, mem_top _, rfl⟩⟩
    simpa only [MonoidHom.map_zpowers, ht, Subgroup.coe_subtype] using congrArg (Subgroup.map H.val.subtype) hx
  refine ⟨⟨x, ?_⟩, Subtype.ext he⟩
  rw [← Nat.card_zpowers, he, H.property.2]

lemma smul_zp (g : ConjAct G) (x : G) : g • zpowers x = zpowers (g • x) :=
  MonoidHom.map_zpowers _ _

lemma ord_smul (g : ConjAct G) (x : G) : orderOf (g • x) = orderOf x :=
  (MulAut.conj (ConjAct.ofConjAct g)).orderOf_eq x

lemma zp_eq_iff [Finite G] {x y : G} (he : orderOf x = orderOf y) :
    zpowers x = zpowers y ↔ x ∈ zpowers y := by
  refine ⟨fun h => h ▸ mem_zpowers x, fun h => ?_⟩
  have hl : zpowers x ≤ zpowers y := zpowers_le.mpr h
  exact Subgroup.eq_of_le_of_card_ge hl (by simp only [Nat.card_zpowers, he, le_refl])

lemma exp_exists [Finite G] {x y : G} (hx : orderOf x = d) (hy : orderOf y = d) (hm : y ∈ zpowers x) :
    ∃ a : ℕ, a < d ∧ a.Coprime d ∧ x ^ a = y := by
  obtain ⟨b, hb⟩ := mem_zpowers_iff.mp hm
  have hd : 0 < d := hx ▸ orderOf_pos x
  let a := (b % (d : ℤ)).toNat
  have ha : (a : ℤ) = b % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have alt : a < d := by have := Int.emod_lt_of_pos b (show 0 < (d : ℤ) by omega); omega
  have hep : x ^ a = y := by
    rw [← zpow_natCast, ← hb, zpow_eq_zpow_iff_modEq, hx, ha]
    exact Int.mod_modEq _ _
  have hh : d / d.gcd a = d := by simpa only [orderOf_pow, hx] using (congrArg orderOf hep).trans hy
  have he := Nat.div_mul_cancel (Nat.gcd_dvd_left d a)
  rw [hh] at he
  have hg : d.gcd a = 1 := Nat.eq_of_mul_eq_mul_left hd (by simpa only [mul_one] using he)
  exact ⟨a, alt, Nat.Coprime.symm hg, hep⟩

abbrev Agent (G : Type*) (d : ℕ) := ConjAct G × (ZMod d)ˣ

instance [Finite G] [NeZero d] : MulAction (Agent G d) (El G d) where
  smul a x := ⟨a.1 • (x.val ^ (a.2.val).val), (ord_smul _ _).trans
    ((Nat.Coprime.orderOf_pow (x.property.symm ▸ (ZMod.val_coe_unit_coprime a.2).symm)).trans x.property)⟩
  one_smul x := by
    apply Subtype.ext
    change (1 : ConjAct G) • (x.val ^ ((1 : ZMod d).val)) = x.val
    rw [one_smul]
    calc
      _ = x.val ^ (1 : ℕ) := by
        rw [pow_eq_pow_iff_modEq, x.property, ← ZMod.natCast_eq_natCast_iff]
        simp
      _ = _ := pow_one _
  mul_smul a b x := by
    apply Subtype.ext
    change (a.1 * b.1) • (x.val ^ ((a.2 * b.2 : (ZMod d)ˣ).val).val) =
      a.1 • ((b.1 • x.val ^ b.2.val.val) ^ a.2.val.val)
    rw [mul_smul, ← smul_pow', ← pow_mul]
    congr 2
    rw [pow_eq_pow_iff_modEq, x.property, ← ZMod.natCast_eq_natCast_iff]
    simp [mul_comm]

abbrev Es (G : Type*) [Group G] [Finite G] (d : ℕ) [NeZero d] :=
  MulAction.orbitRel (Agent G d) (El G d)

lemma orbit_cyc [Finite G] [NeZero d] (y x : El G d) :
    Es G d y x ↔ Cs G d (cyc y) (cyc x) := by
  change (∃ a : Agent G d, a • x = y) ↔ (∃ g : ConjAct G, g • zpowers x.val = zpowers y.val)
  constructor
  · rintro ⟨⟨g,u⟩, h⟩
    have he : g • (x.val ^ u.val.val) = y.val := congrArg Subtype.val h
    have hp : zpowers (x.val ^ u.val.val) = zpowers x.val :=
      (zp_eq_iff (Nat.Coprime.orderOf_pow (x.property.symm ▸ (ZMod.val_coe_unit_coprime u).symm))).2
        (npow_mem_zpowers _ _)
    exact ⟨g, by rw [← hp, smul_zp, he]⟩
  · rintro ⟨g, hg⟩
    have hm : y.val ∈ zpowers (g • x.val) := by
      rw [← smul_zp, hg]; exact mem_zpowers _
    obtain ⟨a, ha, hc, he⟩ := exp_exists ((ord_smul _ _).trans x.property) y.property hm
    refine ⟨(g, ZMod.unitOfCoprime a hc), Subtype.ext ?_⟩
    change g • (x.val ^ ((a : ZMod d).val)) = y.val
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, smul_pow']

noncomputable def quotEquiv [Finite G] [NeZero d] : Quotient (Es G d) ≃ Cq G d :=
  quotMapEquiv _ _ cyc orbit_cyc (fun b => by
    obtain ⟨a, rfl⟩ := cyc_surj b
    exact ⟨a, (Cs G d).refl _⟩)

def exps (d : ℕ) := (Finset.range d).filter (fun a => a.Coprime d)
abbrev Exp (d : ℕ) := ↥(exps d)

def unitExp [NeZero d] : (ZMod d)ˣ ≃ Exp d where
  toFun u := ⟨u.val.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩⟩
  invFun a := ZMod.unitOfCoprime a.val (Finset.mem_filter.mp a.property).2
  left_inv u := Units.ext (ZMod.natCast_zmod_val _)
  right_inv a := by
    apply Subtype.ext
    change ((a.val : ZMod d).val) = a.val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp a.property).1)]

abbrev Pairs (G : Type*) [Group G] (d a : ℕ) := { z : G × G //
  orderOf z.2 = d ∧ z.1 * z.2 ^ a * z.1⁻¹ = z.2 }

lemma pair_sum [Fintype G] (a : ℕ) : Nat.card (Pairs G d a) =
    ∑ g : G, Nat.card { z : El G d // g * z.val ^ a * g⁻¹ = z.val } := by
  classical
  letI : ∀ g : G, Fintype { z : El G d // g * z.val ^ a * g⁻¹ = z.val } := fun _ => Fintype.ofFinite _
  let e : Pairs G d a ≃ Σ g : G, { z : El G d // g * z.val ^ a * g⁻¹ = z.val } :=
    ⟨fun z => ⟨z.val.1, ⟨⟨z.val.2, z.property.1⟩, z.property.2⟩⟩,
      fun z => ⟨(z.1,z.2.val.val), z.2.val.property,z.2.property⟩,
      by rintro ⟨⟨g,x⟩,h⟩; rfl, by rintro ⟨g,⟨⟨x,h⟩,h'⟩⟩; rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Nat.card_eq_fintype_card]

lemma fixed_sum [Fintype G] [NeZero d] :
    ∑ a ∈ exps d, Nat.card (Pairs G d a) =
      Nat.card (Cq G d) * (Nat.card G * Nat.totient d) := by
  classical
  letI : Fintype (Agent G d) := Fintype.ofFinite _
  letI : ∀ a : Agent G d, Fintype (MulAction.fixedBy (El G d) a) := fun _ => Fintype.ofFinite _
  letI : Fintype (Quotient (Es G d)) := Fintype.ofFinite _
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Agent G d) (El G d)
  simp_rw [← Nat.card_eq_fintype_card] at hb
  rw [Nat.card_congr quotEquiv, Nat.card_prod] at hb
  have hG : Nat.card (ConjAct G) = Nat.card G := Nat.card_congr ConjAct.ofConjAct.toEquiv
  have hd : Nat.card (ZMod d)ˣ = Nat.totient d := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rw [hG, hd] at hb
  rw [← hb, ← Finset.sum_attach]
  let e : (Exp d × G) ≃ Agent G d :=
    (Equiv.prodCongr unitExp.symm ConjAct.toConjAct.toEquiv).trans (Equiv.prodComm _ _)
  calc
    _ = ∑ z : Exp d × G, Nat.card {x : El G d // z.2 * x.val ^ z.1.val * z.2⁻¹ = x.val} := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun a _ => pair_sum a.val)
    _ = _ := by
      apply Finset.sum_equiv e (by simp)
      intro z hz
      have ha := congrArg Subtype.val (unitExp.apply_symm_apply z.1)
      change ((unitExp.symm z.1).val).val = z.1.val at ha
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro x
      change (z.2 * x.val ^ z.1.val * z.2⁻¹ = x.val) ↔ (e z) • x = x
      rw [Subtype.ext_iff]
      change _ ↔ z.2 * x.val ^ ((unitExp.symm z.1).val).val * z.2⁻¹ = x.val
      rw [ha]

lemma formula [Finite G] (hd : 0 < d) : cyclicConjCount G d = powerConjCountFormula G d := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : NeZero d := ⟨hd.ne'⟩
  change Nat.card (Cq G d) = (∑ a ∈ exps d, Nat.card (Pairs G d a)) / _
  rw [fixed_sum, Nat.mul_div_cancel]
  exact Nat.mul_pos (Nat.card_pos) (Nat.totient_pos.mpr hd)

lemma orbit_iff [Finite G] [NeZero d] (y x : El G d) : Es G d y x ↔
    ∃ (g : G) (u : (ZMod d)ˣ), g * x.val ^ u.val.val * g⁻¹ = y.val := by
  constructor
  · rintro ⟨⟨g,u⟩, h⟩
    exact ⟨ConjAct.ofConjAct g, u, congrArg Subtype.val h⟩
  · rintro ⟨g,u,h⟩
    exact ⟨(ConjAct.toConjAct g, u), Subtype.ext h⟩

end

section
variable {G H : Type*} [Group G] [Group H] (f : G →* H) {k : ℕ}

lemma ker_pow (x : G) (hx : f x = 1) : x ^ Nat.card f.ker = 1 := by
  have h : (⟨x,hx⟩ : f.ker) ^ Nat.card f.ker = 1 := pow_card_eq_one'
  simpa only [Subgroup.coe_pow, Subgroup.coe_one] using congrArg (fun a : f.ker => (a : G)) h

lemma ord_reduce (hc : k.Coprime (Nat.card f.ker)) (x : G) (hx : x ^ k = 1) :
    orderOf (f x) = orderOf x := by
  let t := orderOf (f x)
  have hkt : (x ^ t) ^ k = 1 := by rw [← pow_mul, Nat.mul_comm t k, pow_mul, hx, one_pow]
  have hnt : (x ^ t) ^ Nat.card f.ker = 1 := ker_pow f (x ^ t) (by rw [map_pow, pow_orderOf_eq_one])
  have ht : orderOf (x ^ t) ∣ 1 := hc.gcd_eq_one ▸
    Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hkt) (orderOf_dvd_iff_pow_eq_one.mpr hnt)
  have hx1 : x ^ t = 1 := by simpa only [pow_one] using (orderOf_dvd_iff_pow_eq_one.mp ht)
  exact Nat.dvd_antisymm (orderOf_map_dvd f x) (orderOf_dvd_iff_pow_eq_one.mpr hx1)

lemma pw_of_ord {x : G} (hx : orderOf x = k) : x ^ k = 1 := hx ▸ pow_orderOf_eq_one x

noncomputable def reduceEquiv [Finite G] [Finite H] [NeZero k]
    (hf : Function.Surjective f) (hc : k.Coprime (Nat.card f.ker))
    (hconj : ∀ x y : G, x ^ k = 1 → y ^ k = 1 → f x = f y → ∃ g : G, g * x * g⁻¹ = y) :
    Quotient (Es G k) ≃ Quotient (Es H k) := by
  let F : El G k → El H k := fun x => ⟨f x.val, (ord_reduce f hc x.val (pw_of_ord x.property)).trans x.property⟩
  refine quotMapEquiv _ _ F ?_ ?_
  · intro y x
    rw [orbit_iff, orbit_iff]
    constructor
    · rintro ⟨g,u,he⟩
      exact ⟨f g, u, by simpa only [F, map_mul, map_pow, map_inv] using congrArg f he⟩
    · rintro ⟨g,u,he⟩
      obtain ⟨b, hb⟩ := hf g
      let z : El G k := ((ConjAct.toConjAct b, u) : Agent G k) • x
      have hz : f z.val = f y.val := by
        change f (b * x.val ^ u.val.val * b⁻¹) = f y.val
        simpa only [map_mul, map_pow, map_inv, hb] using he
      obtain ⟨c, hcz⟩ := hconj z.val y.val (pw_of_ord z.property) (pw_of_ord y.property) hz
      refine ⟨c*b,u, ?_⟩
      change c * (b * x.val ^ u.val.val * b⁻¹) * c⁻¹ = y.val at hcz
      simpa only [_root_.mul_inv_rev, mul_assoc] using hcz
  · intro y
    obtain ⟨z, hz⟩ := hf y.val
    let N := Nat.card f.ker
    have hzk : f (z ^ k) = 1 := by rw [map_pow, hz, pw_of_ord y.property]
    have hzNk : (z ^ N) ^ k = 1 := by
      rw [← pow_mul, Nat.mul_comm N k, pow_mul]
      exact ker_pow f (z ^ k) hzk
    have hzN : f (z ^ N) = y.val ^ N := by rw [map_pow, hz]
    have horder : orderOf (z ^ N) = k := by
      rw [← ord_reduce f hc (z ^ N) hzNk, hzN,
        Nat.Coprime.orderOf_pow (y.property.symm ▸ hc), y.property]
    refine ⟨⟨z^N,horder⟩, (orbit_iff _ _).mpr ⟨1, ZMod.unitOfCoprime N hc.symm, ?_⟩⟩
    change (1 : H) * y.val ^ ((N : ZMod k).val) * 1⁻¹ = f (z ^ N)
    rw [hzN, one_mul, inv_one, mul_one, ZMod.val_natCast]
    simpa only [y.property] using pow_mod_orderOf y.val N

end

abbrev Mat (n r : ℕ) := Matrix (Fin n) (Fin n) (ZMod r)

def red (p s : ℕ) (hs : 0 < s) : ZMod (p ^ s) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hs.ne') _

abbrev redMat {p s : ℕ} (hs : 0 < s) (n : ℕ) : Mat n (p ^ s) →+* Mat n p :=
  (red p s hs).mapMatrix

abbrev redGL {p s : ℕ} (hs : 0 < s) (n : ℕ) : GLMod n (p ^ s) →* GLMod n p :=
  GeneralLinearGroup.map (red p s hs)

lemma red_unit {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (n : ℕ)
    (A : Mat n (p ^ s)) (h : IsUnit (redMat hs n A)) : IsUnit A := by
  change IsUnit ((red p s hs).mapMatrix A) at h
  rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det] at h
  rw [Matrix.isUnit_iff_isUnit_det]
  letI : NeZero (p ^ s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have ha := ZMod.natCast_zmod_val A.det
  rw [← ha, ZMod.isUnit_natCast_iff_not_dvd_pow hp hs]
  rw [← ha, map_natCast, ZMod.isUnit_iff_coprime] at h
  exact (hp.coprime_iff_not_dvd.mp h.symm)

lemma red_mat_surj {p s : ℕ} (hs : 0 < s) (n : ℕ) :
    Function.Surjective (redMat (p := p) hs n) := by
  classical
  let f := red p s hs
  have hf := ZMod.ringHom_surjective f
  intro A
  refine ⟨fun i j => (hf (A i j)).choose, Matrix.ext fun i j => ?_⟩
  exact (hf (A i j)).choose_spec

lemma red_GL_surj {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (n : ℕ) :
    Function.Surjective (redGL (p := p) hs n) := by
  intro u
  obtain ⟨A, hA⟩ := red_mat_surj hs n u.val
  obtain ⟨v, hv⟩ := red_unit hp hs n A (hA.symm ▸ u.isUnit)
  exact ⟨v, Units.ext (by change redMat hs n v.val = u.val; rw [hv,hA])⟩

lemma mat_card (n r : ℕ) [NeZero r] : Nat.card (Mat n r) = r ^ (n*n) := by
  change Nat.card (Fin n → Fin n → ZMod r) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul]
  simp only [Nat.card_eq_fintype_card, ZMod.card]

noncomputable def ker_equiv {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (n : ℕ) :
    (redGL (p := p) hs n).ker ≃ (redMat (p := p) hs n).toAddMonoidHom.ker := by
  let f := redMat (p := p) hs n
  let u := redGL (p := p) hs n
  let funF : u.ker → f.toAddMonoidHom.ker := fun x =>
    ⟨x.val.val - 1, by
      change f (x.val.val - 1) = 0
      have h : f x.val.val = 1 := congrArg Units.val x.property
      rw [map_sub, map_one, h, sub_self]⟩
  refine Equiv.ofBijective funF ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    apply Units.ext
    have he : x.val.val - 1 = y.val.val - 1 := congrArg Subtype.val h
    exact sub_left_injective he
  · intro A
    have h : f (A.val + 1) = 1 := by
      have hA : f A.val = 0 := A.property
      rw [map_add, hA, map_one, zero_add]
    obtain ⟨v, hv⟩ := red_unit hp hs n (A.val + 1) (h.symm ▸ isUnit_one)
    refine ⟨⟨v, Units.ext ?_⟩, Subtype.ext ?_⟩
    · change f v.val = 1; rw [hv,h]
    · change v.val - 1 = A.val; rw [hv,add_sub_cancel_right]

lemma ker_card {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (n : ℕ) :
    Nat.card (redGL (p := p) hs n).ker = p ^ ((s-1)*(n*n)) := by
  let f := redMat (p := p) hs n
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_congr (ker_equiv hp hs n)]
  have h := AddSubgroup.card_mul_index f.toAddMonoidHom.ker
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr (red_mat_surj hs n)] at h
  rw [Nat.card_congr AddSubgroup.topEquiv.toEquiv, mat_card, mat_card, ← pow_mul] at h
  change Nat.card f.toAddMonoidHom.ker = _
  apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (n*n))
  rw [h, ← pow_add]
  congr 1
  rw [← Nat.succ_mul]
  congr 1
  omega

lemma conj_same_red {p s k n : ℕ} (hp : p.Prime) (hs : 0 < s) (hc : k.Coprime p)
    (x y : GLMod n (p ^ s)) (hx : x ^ k = 1) (hy : y ^ k = 1)
    (he : redGL hs n x = redGL hs n y) : ∃ g : GLMod n (p ^ s), g * x * g⁻¹ = y := by
  let X : Mat n (p ^ s) := x.val
  let Yi : Mat n (p ^ s) := (y⁻¹ : GLMod n (p ^ s)).val
  let Y : Mat n (p ^ s) := y.val
  let T : ℕ → Mat n (p ^ s) := fun i => Yi ^ i * X ^ i
  let A := ∑ i ∈ Finset.range k, T i
  have hA : redMat hs n A = (k : Mat n p) := by
    change redMat hs n (∑ i ∈ Finset.range k, T i) = _
    rw [map_sum]
    trans ∑ _i ∈ Finset.range k, (1 : Mat n p)
    · apply Finset.sum_congr rfl
      intro i hi
      have hh : redGL hs n (y⁻¹ ^ i * x ^ i) = 1 := by
        rw [map_mul, map_pow, map_pow, map_inv, he, inv_pow, inv_mul_cancel]
      exact congrArg Units.val hh
    · simp
  have hku : IsUnit (k : ZMod p) := (ZMod.isUnit_iff_coprime k p).mpr hc
  have hunit : IsUnit (redMat hs n A) := by
    rw [hA]
    simpa only [map_natCast] using hku.map (algebraMap (ZMod p) (Mat n p))
  obtain ⟨g,hg⟩ := red_unit hp hs n A hunit
  have hshift : ∑ i ∈ Finset.range k, T (i+1) = A := by
    have hTk : T k = T 0 := by
      have hX : X ^ k = 1 := congrArg Units.val hx
      have hi : y⁻¹ ^ k = 1 := by rw [inv_pow, hy, inv_one]
      have hY : Yi ^ k = 1 := congrArg Units.val hi
      simp [T,hX,hY]
    have ht := (Finset.sum_range_succ T k).symm.trans (Finset.sum_range_succ' T k)
    change A + T k = _ at ht
    rw [hTk] at ht
    exact add_right_cancel ht.symm
  have hYAX : Yi * A * X = A := by
    change Yi * (∑ i ∈ Finset.range k, T i) * X = A
    rw [Finset.mul_sum, Finset.sum_mul, ← hshift]
    apply Finset.sum_congr rfl
    intro i hi
    change Yi * (Yi ^ i * X ^ i) * X = Yi ^ (i+1) * X ^ (i+1)
    rw [pow_succ' Yi, pow_succ X]
    noncomm_ring
  refine ⟨g, mul_inv_eq_iff_eq_mul.mpr (Units.ext ?_)⟩
  change g.val * X = Y * g.val
  rw [hg]
  have ht := congrArg (Y * ·) hYAX
  have hyi : Y * Yi = 1 := y.val_inv
  simpa only [← mul_assoc, hyi, one_mul] using ht

lemma reduce_count {p s k n : ℕ} (hp : p.Prime) (hs : 0 < s) (hc : k.Coprime p) [NeZero k] :
    cyclicConjCount (GLMod n (p ^ s)) k = cyclicConjCount (GLMod n p) k := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p ^ s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcop : k.Coprime (Nat.card (redGL (p := p) hs n).ker) := by
    rw [ker_card hp hs n]
    exact hc.pow_right _
  let e := reduceEquiv (redGL hs n) (red_GL_surj hp hs n) hcop (conj_same_red hp hs hc)
  exact Nat.card_congr (quotEquiv.symm.trans (e.trans quotEquiv))

end OMA.Work245325

open OMA.Work245325

theorem OMA.solution : type_of% @OMA.S_mo_245325.main := by
  constructor
  · intro p q m n hp hq hpq hm hn
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : NeZero q := ⟨hq.ne_zero⟩
    exact formula (Nat.mul_pos hp.pos hq.pos)
  · intro p k n hp hk hn hc
    dsimp only
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : NeZero k := ⟨hk.ne'⟩
    rw [reduce_count hp (orderOf_pos _) hc]
    exact formula hk
