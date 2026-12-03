import OMAStatements.S_mo_277367

namespace OMA.S_mo_277367
open Subgroup DihedralGroup
open scoped BigOperators
variable {G : Type*} [Group G]

lemma hugNormal (p : ℕ) : (hughesSubgroup G p).Normal := by
  constructor
  intro x hx b
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    apply Subgroup.subset_closure
    change orderOf ((MulAut.conj b) x) ≠ p
    rwa [MulEquiv.orderOf_eq]
  | one => simp
  | mul x y _ _ hx hy =>
    convert (hughesSubgroup G p).mul_mem hx hy using 1 <;> group
  | inv x _ hx =>
    convert (hughesSubgroup G p).inv_mem hx using 1 <;> group

lemma powerGenerator [Finite G] (H : Subgroup G) (hc : IsCyclic H) :
    ∃ a : G, H = zpowers a ∧ ∀ x ∈ H, ∃ k : ℕ, a ^ k = x := by
  obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hc
  have htop : (⊤ : Subgroup H).map H.subtype = H := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, trivial, rfl⟩
  have he : H = zpowers (a : G) := by
    have hh := congrArg (Subgroup.map H.subtype) ha
    simpa [MonoidHom.map_zpowers, htop] using hh.symm
  refine ⟨a, he, ?_⟩
  intro x hx
  rw [he] at hx
  exact mem_powers_iff_mem_zpowers.mpr hx

lemma startReduction [Finite G] (p : ℕ) (hp : Nat.Prime p) (hpg : IsPGroup p G)
    (hnc : ¬ IsMulCommutative G) (hcyc : IsCyclic (hughesSubgroup G p))
    (a0 : G) (ha0 : a0 ^ p ≠ 1) :
    ∃ (a b : G) (n : ℕ), hughesSubgroup G p = zpowers a ∧
      b ∉ hughesSubgroup G p ∧ a ^ p ≠ 1 ∧ 2 ≤ n ∧ orderOf a = p ^ n := by
  let H := hughesSubgroup G p
  have Hprop : H ≠ ⊤ := by
    intro ht
    apply hnc
    have hc : IsCyclic (⊤ : Subgroup G) := ht ▸ hcyc
    letI : IsCyclic G := (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).isCyclic.mp hc
    infer_instance
  have hex : ∃ b : G, b ∉ H := by
    by_contra! h
    exact Hprop (eq_top_iff.mpr fun b _ => h b)
  obtain ⟨b, hb⟩ := hex
  obtain ⟨a, he, hgen⟩ := powerGenerator H hcyc
  have ha0' : a0 ∈ H := subset_closure (fun h => ha0 (h ▸ pow_orderOf_eq_one a0))
  obtain ⟨k, hk⟩ := hgen a0 ha0'
  have ha : a ^ p ≠ 1 := by
    intro hpw
    apply ha0
    rw [← hk, ← pow_mul, Nat.mul_comm k p, pow_mul, hpw, one_pow]
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := hpg.exists_orderOf_eq_pow a
  refine ⟨a, b, n, he, hb, ha, ?_, hn⟩
  by_contra! ht
  apply ha
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [hn]
  simpa only [pow_one] using pow_dvd_pow p (by omega : n ≤ 1)

lemma conjugatePower {a b : G} {k : ℕ}
    (h : b * a * b⁻¹ = a ^ k) (m : ℕ) :
    b ^ m * a * (b ^ m)⁻¹ = a ^ (k ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      b ^ (m+1) * a * (b ^ (m+1))⁻¹ = b * (b^m * a * (b^m)⁻¹) * b⁻¹ := by
        rw [pow_succ']; group
      _ = (b * a * b⁻¹) ^ (k ^ m) := by
        rw [ih]
        change (MulAut.conj b) (a ^ (k ^ m)) = ((MulAut.conj b) a) ^ (k ^ m)
        exact map_pow (MulAut.conj b) a (k ^ m)
      _ = _ := by rw [h, ← pow_mul, pow_succ']

lemma productPower {a b : G} {k : ℕ}
    (h : b * a * b⁻¹ = a ^ k) (m : ℕ) :
    (a*b)^m = a ^ (∑ i ∈ Finset.range m, k^i) * b^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Finset.sum_range_succ, pow_add, pow_succ b]
    have hc := conjugatePower h m
    calc
      a ^ (∑ i ∈ Finset.range m, k^i) * b^m * (a*b) =
          a ^ (∑ i ∈ Finset.range m, k^i) * (b^m*a*(b^m)⁻¹) * (b^m*b) := by group
      _ = _ := by rw [hc]

lemma sumIdTwice (m : ℕ) : 2 * (∑ i ∈ Finset.range m, i) = m * (m-1) := by
  simpa [Nat.mul_comm] using Finset.sum_range_id_mul_two m

lemma oddNorm {p k : ℕ} (hp : p.Prime) (hne : p ≠ 2)
    (hkp : k ^ p ≡ 1 [MOD p]) : ¬ p^2 ∣ ∑ i ∈ Finset.range p, k^i := by
  intro hs
  letI : Fact p.Prime := ⟨hp⟩
  have hk1 : (k : ZMod p) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 hkp
    simpa using h
  let R := ZMod (p^2)
  have hk : (k : R) = 1 + (p : R) * ((k / p : ℕ) : R) := by
    have hm : k % p = 1 := by
      have hm := (ZMod.natCast_eq_natCast_iff' k 1 p).1 (by simpa using hk1)
      simpa [Nat.mod_eq_of_lt hp.one_lt] using hm
    have h := congrArg (fun j : ℕ => (j : R)) (Nat.mod_add_div k p)
    rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h
    exact h.symm
  let t : R := (p : R) * ((k / p : ℕ) : R)
  have hp2 : (p : R)^2 = 0 := by
    change (p : ZMod (p^2))^2 = 0
    exact ZMod.natCast_pow_eq_zero_of_le p le_rfl
  have ht : t*t = 0 := by
    calc
      t*t = (p : R)^2 * ((k / p : ℕ) : R)^2 := by dsimp [t]; ring
      _ = 0 := by rw [hp2, zero_mul]
  have hpow (i : ℕ) : (k : R)^i = 1 + (i : R)*t := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ih, Nat.cast_succ, hk]
      change (1 + (i : R)*t)*(1+t) = 1 + ((i : R)+1)*t
      linear_combination (i : R)*ht
  have hsum : p ∣ ∑ i ∈ Finset.range p, i := by
    have h : p ∣ 2 * (∑ i ∈ Finset.range p, i) := by rw [sumIdTwice]; exact dvd_mul_right _ _
    exact (hp.dvd_mul.mp h).resolve_left (fun hd => hne ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one))
  have hzero : ((∑ i ∈ Finset.range p, k^i : ℕ) : R) = 0 := ZMod.natCast_eq_zero_iff _ _ |>.2 hs
  have hz : ((∑ i ∈ Finset.range p, i : ℕ) : R) * t = 0 := by
    obtain ⟨j, hj⟩ := hsum
    calc
      _ = (p : R)^2 * ((j : R) * ((k / p : ℕ) : R)) := by rw [hj, Nat.cast_mul]; dsimp [t]; ring
      _ = 0 := by rw [hp2, zero_mul]
  rw [Nat.cast_sum] at hzero
  simp only [Nat.cast_pow, hpow, Finset.sum_add_distrib, ← Finset.sum_mul] at hzero
  rw [← Nat.cast_sum, hz, add_zero] at hzero
  have hpz : (p : R) = 0 := by simpa using hzero
  have hd : p^2 ∣ p := (ZMod.natCast_eq_zero_iff _ _).1 hpz
  have hle := Nat.le_of_dvd hp.pos hd
  nlinarith [hp.one_lt]

lemma reflectOutside {H : Subgroup G} {a : G} (ha : a ∈ H)
    (hout : ∀ x : G, x ∉ H → x^2 = 1) {x : G} (hx : x ∉ H) :
    x*a*x⁻¹ = a⁻¹ := by
  have hax : a*x ∉ H := by
    intro h
    exact hx (by simpa using H.mul_mem (H.inv_mem ha) h)
  have hxx : x*x = 1 := by simpa [pow_two] using hout x hx
  have haxa : (a*x)*(a*x) = 1 := by simpa [pow_two] using hout (a*x) hax
  calc
    x*a*x⁻¹ = a⁻¹ * ((a*x)*(a*x)) * (x*x)⁻¹ := by group
    _ = a⁻¹ := by simp [hxx, haxa]

lemma singleCoset {H : Subgroup G} {a b : G} (ha : a ∈ H) (ha2 : a^2 ≠ 1)
    (hb : b ∉ H) (hout : ∀ x : G, x ∉ H → x^2 = 1) {x : G} (hx : x ∉ H) :
    b⁻¹*x ∈ H := by
  have hb' : b⁻¹ ∉ H := by simpa using hb
  have h₁ := reflectOutside ha hout hx
  have h₂ := reflectOutside ha hout hb'
  have hc : (b⁻¹*x)*a*(b⁻¹*x)⁻¹ = a := calc
    _ = b⁻¹ * (x*a*x⁻¹) * (b⁻¹)⁻¹ := by group
    _ = (b⁻¹ * a * (b⁻¹)⁻¹)⁻¹ := by rw [h₁]; group
    _ = _ := by rw [h₂, inv_inv]
  by_contra hn
  have h := hc.symm.trans (reflectOutside ha hout hn)
  apply ha2
  rw [pow_two]
  calc a*a = a*a⁻¹ := congrArg (a * ·) h
       _ = 1 := mul_inv_cancel a

lemma buildDihedral [Finite G] {a b : G} {m : ℕ} [NeZero m] (hm : orderOf a = m)
    (hb : b ∉ zpowers a) (hb2 : b^2 = 1) (hbconj : b*a*b⁻¹ = a⁻¹)
    (hcover : ∀ x : G, x ∉ zpowers a → b⁻¹*x ∈ zpowers a) :
    Nonempty (G ≃* DihedralGroup m) := by
  let F : ZMod m → G := fun i => a ^ i.val
  have Fcast (k : ℕ) : F (k : ZMod m) = a^k := by
    change a ^ (k : ZMod m).val = a^k
    rw [ZMod.val_natCast, ← hm, pow_mod_orderOf]
  have Fadd (i j : ZMod m) : F (i+j) = F i * F j := by
    conv_lhs => rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, ← Nat.cast_add]
    rw [Fcast, pow_add]
  have Fzero : F 0 = 1 := by simpa using Fcast 0
  have Fneg (i : ZMod m) : F (-i) = (F i)⁻¹ := by
    have h := Fadd (-i) i
    rw [neg_add_cancel, Fzero] at h
    exact eq_inv_of_mul_eq_one_left h.symm
  have Fmem (i : ZMod m) : F i ∈ zpowers a := npow_mem_zpowers _ _
  have Finj : Function.Injective F := by
    intro i j h
    apply ZMod.val_injective m
    have hv : a^i.val = a^j.val := h
    rw [pow_eq_pow_iff_modEq, hm] at hv
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt i), Nat.mod_eq_of_lt (ZMod.val_lt j)] using hv
  have Fconj (i : ZMod m) : b*F i*b⁻¹ = (F i)⁻¹ := by
    change (MulAut.conj b) (a^i.val) = (a^i.val)⁻¹
    rw [map_pow]
    change (b*a*b⁻¹)^i.val = (a^i.val)⁻¹
    rw [hbconj, inv_pow]
  have Fswap (i : ZMod m) : F i*b = b*F (-i) := by
    rw [Fneg, ← Fconj]
    have h : b*b = 1 := by simpa [pow_two] using hb2
    calc
      F i*b = 1 * F i * (b*b)⁻¹ * b := by simp [h]
      _ = b * (b * F i * b⁻¹) := by rw [← h] at *; group
  let f : DihedralGroup m → G := fun d => match d with
    | r i => F i
    | sr i => b * F i
  have hout (i : ZMod m) : b * F i ∉ zpowers a := by
    intro h
    exact hb (by simpa using (zpowers a).mul_mem h ((zpowers a).inv_mem (Fmem i)))
  have hbij : Function.Bijective f := by
    constructor
    · intro x y h
      cases x with
      | r i =>
        cases y with
        | r j => exact congrArg r (Finj h)
        | sr j =>
          change F i = b * F j at h
          exact False.elim (hout j (h ▸ Fmem i))
      | sr i =>
        cases y with
        | r j =>
          change b * F i = F j at h
          exact False.elim (hout i (h.symm ▸ Fmem j))
        | sr j => exact congrArg sr (Finj (mul_left_cancel h))
    · intro x
      by_cases hx : x ∈ zpowers a
      · obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr hx
        exact ⟨r (k : ZMod m), (Fcast k).trans hk⟩
      · obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hcover x hx)
        change a^k = b⁻¹*x at hk
        refine ⟨sr (k : ZMod m), ?_⟩
        change b * F (k : ZMod m) = x
        rw [Fcast, hk]
        group
  have hmul (x y : DihedralGroup m) : f (x*y) = f x*f y := by
    have hbb : b*b = 1 := by simpa [pow_two] using hb2
    cases x with
    | r i =>
      cases y with
      | r j => exact Fadd i j
      | sr j =>
        change b * F (j-i) = F i * (b * F j)
        rw [← mul_assoc, Fswap, mul_assoc, ← Fadd, sub_eq_add_neg, add_comm j]
    | sr i =>
      cases y with
      | r j =>
        change b * F (i+j) = (b * F i) * F j
        rw [Fadd, mul_assoc]
      | sr j =>
        change F (j-i) = (b * F i) * (b * F j)
        rw [mul_assoc b, ← mul_assoc (F i), Fswap]
        calc
          F (j-i) = F (-i) * F j := by rw [← Fadd, sub_eq_add_neg, add_comm j]
          _ = b * (b * F (-i) * F j) := by
            rw [← mul_assoc b (b * F (-i)), ← mul_assoc b b, hbb, one_mul]
  exact ⟨({ Equiv.ofBijective f hbij with map_mul' := hmul } : DihedralGroup m ≃* G).symm⟩

end OMA.S_mo_277367

open OMA.S_mo_277367 Subgroup
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_277367.main := by
  intro p G _ _ hp hpg hnc hcyc
  classical
  by_cases he : ∀ x : G, x ^ p = 1
  · exact Or.inl he
  push Not at he
  obtain ⟨a0, ha0⟩ := he
  obtain ⟨a, b, n, hH, hb, ha, hn, horder⟩ := startReduction p hp hpg hnc hcyc a0 ha0
  have hin : a ∈ hughesSubgroup G p := by rw [hH]; exact mem_zpowers a
  have hout (x : G) (hx : x ∉ hughesSubgroup G p) : x ^ p = 1 := by
    have ho : orderOf x = p := by
      by_contra hd
      exact hx (subset_closure hd)
    simpa only [ho] using pow_orderOf_eq_one x
  have hbp := hout b hb
  have hab : a*b ∉ hughesSubgroup G p := by
    intro h
    exact hb (by simpa using (hughesSubgroup G p).mul_mem ((hughesSubgroup G p).inv_mem hin) h)
  have htwo : p = 2 := by
    by_contra hne
    have hc := (hugNormal p : (hughesSubgroup G p).Normal).conj_mem a hin b
    rw [hH] at hc
    obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr hc
    change a^k = b*a*b⁻¹ at hk
    have h1 := conjugatePower hk.symm p
    rw [hbp, inv_one, one_mul, mul_one] at h1
    have hkp : k ^ p ≡ 1 [MOD orderOf a] := by
      rw [← pow_eq_pow_iff_modEq]
      simpa using h1.symm
    have hd : p^2 ∣ orderOf a := horder ▸ pow_dvd_pow p hn
    have hpdiv : p ∣ orderOf a := (show p ∣ p^2 by rw [pow_two]; exact dvd_mul_right _ _).trans hd
    have hs := productPower hk.symm p
    rw [hout _ hab, hbp, mul_one] at hs
    exact oddNorm hp hne (hkp.of_dvd hpdiv) (hd.trans (orderOf_dvd_of_pow_eq_one hs.symm))
  subst p
  refine Or.inr ⟨rfl, n, hn, ?_⟩
  letI : NeZero (2^n : ℕ) := ⟨by positivity⟩
  apply buildDihedral horder (hH ▸ hb) hbp (reflectOutside hin hout hb)
  intro x hx
  exact hH ▸ singleCoset hin ha hb hout (hH.symm ▸ hx)
