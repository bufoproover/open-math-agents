import OMAStatements.S_mo_219900

namespace OMA.S_mo_219900
open MonoidAlgebra Filter
open scoped Topology

section
variable {U K : Type*} [Group U] [Finite U] [CommRing K]
noncomputable def gsum (H : Subgroup U) : MonoidAlgebra K U :=
  letI := Fintype.ofFinite H
  ∑ a : H, MonoidAlgebra.of K U a.val

lemma gsum_left (H : Subgroup U) {a : U} (ha : a ∈ H) : of K U a * gsum H = gsum H := by
  letI := Fintype.ofFinite H
  change _ * (∑ b : H, of K U b.val) = ∑ b : H, of K U b.val
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft (⟨a,ha⟩ : H)) _ _ (fun b => (map_mul (of K U) a b.val).symm)

lemma gsum_right (H : Subgroup U) {a : U} (ha : a ∈ H) : gsum H * of K U a = gsum H := by
  letI := Fintype.ofFinite H
  change (∑ b : H, of K U b.val) * _ = ∑ b : H, of K U b.val
  rw [Finset.sum_mul]
  exact Fintype.sum_equiv (Equiv.mulRight (⟨a,ha⟩ : H)) _ _ (fun b => (map_mul (of K U) b.val a).symm)

lemma gsum_mul (H J : Subgroup U) (h : H ≤ J) :
    (gsum H : MonoidAlgebra K U) * gsum J = (Nat.card H : K) • gsum J := by
  letI := Fintype.ofFinite H
  change (∑ a : H, of K U a.val) * _ = _
  rw [Finset.sum_mul]
  trans ∑ _ : H, (gsum J : MonoidAlgebra K U)
  · exact Finset.sum_congr rfl (fun a _ => gsum_left J (h a.property))
  · simp [Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]

lemma commute_sum (H : Subgroup U) (s : U) (hs : s*s=1)
    (hc : ∀ a ∈ H, s * a * s ∈ H) : of K U s * gsum H = gsum H * of K U s := by
  letI := Fintype.ofFinite H
  let f : H → H := fun a => ⟨s * a.val * s, hc _ a.property⟩
  have hf : Function.Involutive f := by
    intro a
    apply Subtype.ext
    change s*(s*(a : U)*s)*s = a.val
    rw [← mul_assoc s (s*a.val) s, ← mul_assoc s s a.val, hs, one_mul, mul_assoc, hs, mul_one]
  let e : H ≃ H := ⟨f,f,hf,hf⟩
  change _ * (∑ a : H, of K U a.val) = (∑ a : H, of K U a.val) * _
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv e _ _ (fun a => ?_)
  change of K U s * of K U a.val = of K U (s * a.val * s) * of K U s
  rw [← map_mul, ← map_mul, mul_assoc (s * a.val), hs, mul_one]

lemma split_sum (B H : Subgroup U) (hHB : H ≤ B) (t : U) (ht : t ∈ B) (ht2 : t*t=1)
    (htH : t ∉ H) (hcover : ∀ a ∈ B, a ∈ H ∨ t * a ∈ H) :
    (gsum B = (1 + of K U t) * gsum H) ∧ Nat.card B = Nat.card H + Nat.card H := by
  letI := Fintype.ofFinite B
  letI := Fintype.ofFinite H
  let e : H ⊕ H ≃ B := Equiv.ofBijective (Sum.elim (fun a : H => (⟨a.val,hHB a.property⟩ : B))
    (fun a : H => ⟨t*a.val,B.mul_mem ht (hHB a.property)⟩)) (by
    constructor
    · intro a b hab
      have hh := congrArg Subtype.val hab
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (Subtype.ext hh)
        | inr b =>
          exfalso
          change a.val = t*b.val at hh
          exact htH (by simpa [hh, mul_assoc] using H.mul_mem a.property (H.inv_mem b.property))
      | inr a =>
        cases b with
        | inl b =>
          exfalso
          change t*a.val = b.val at hh
          exact htH (by simpa [← hh, mul_assoc] using H.mul_mem b.property (H.inv_mem a.property))
        | inr b => exact congrArg Sum.inr (Subtype.ext (mul_left_cancel hh))
    · intro b
      rcases hcover b.val b.property with hb | hb
      · exact ⟨Sum.inl ⟨b.val,hb⟩, Subtype.ext rfl⟩
      · refine ⟨Sum.inr ⟨t * b.val,hb⟩, Subtype.ext ?_⟩
        change t * (t*b.val) = b.val
        rw [← mul_assoc, ht2, one_mul])
  constructor
  · change (∑ a : B, of K U a.val) = (1 + of K U t) * (∑ a : H, of K U a.val)
    rw [add_mul, one_mul, Finset.mul_sum]
    have h := Fintype.sum_equiv e (Sum.elim (fun a : H => of K U a.val)
      (fun a : H => of K U t * of K U a.val)) (fun a => of K U a.val) (by
        intro x
        cases x with
        | inl a => rfl
        | inr a => exact (map_mul (of K U) t a.val).symm)
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using h.symm
  · simpa [Nat.card_eq_fintype_card] using (Fintype.card_congr e).symm

variable [IsDomain K] [CharZero K]

lemma cancel_smul {r : K} (hr : r ≠ 0) {a b : MonoidAlgebra K U} (h : r • a = r • b) : a = b := by
  ext g
  exact mul_left_cancel₀ hr (congrArg (fun z : MonoidAlgebra K U => z.coeff g) h)

lemma abs_recurrence (B H : Subgroup U) (hHB : H ≤ B) (s t v : U)
    (ht : t ∈ B) (ht2 : t*t=1) (hs2 : s*s=1) (hst : s*t*s=t*s*t)
    (htv : v⁻¹*t*v ∈ B) (hsH : ∀ a ∈ H, s * a * s ∈ H)
    (htH : t ∉ H) (hcover : ∀ a ∈ B, a ∈ H ∨ t * a ∈ H) (htconj : ∀ a ∈ H, t * a * t ∈ H)
    (A : MonoidAlgebra K U) (hAs : A * of K U s = -A) :
    (2 : K) • ((A * gsum B) * of K U (s * v) * gsum B) = -((A * gsum B) * of K U v * gsum B) := by
  let β : MonoidAlgebra K U := gsum B
  let η : MonoidAlgebra K U := gsum H
  let S := of K U s
  let T := of K U t
  let V := of K U v
  let P := β + S * β + T * S * β
  let Y := A * β
  obtain ⟨hB, hd⟩ := split_sum (K := K) B H hHB t ht ht2 htH hcover
  change β = (1+T)*η at hB
  have hB' : β = η * (1+T) := by
    rw [hB, add_mul, mul_add, one_mul, mul_one, commute_sum H t ht2 htconj]
  have hS2 : S*S=1 := by change of K U s * of K U s = 1; rw [← map_mul,hs2,map_one]
  have hst' : S*T*S=T*S*T := by simp only [S,T, ← map_mul, hst]
  have hβT : β*T=β := gsum_right B ht
  have hTβ : T*β=β := gsum_left B ht
  have hββ : β*β=(Nat.card B : K) • β := gsum_mul B B le_rfl
  have hηβ : η*β=(Nat.card H : K) • β := gsum_mul H B hHB
  have hSη : S*η=η*S := commute_sum H s hs2 hsH
  have hD : (S+T*S)*η=β*S := calc
    _ = (1+T)*(S*η) := by noncomm_ring
    _ = β*S := by rw [hSη, ← mul_assoc, ← hB]
  have hβSβ : β*S*β=(Nat.card H : K) • ((S+T*S)*β) := by
    rw [← hD, mul_assoc, hηβ, mul_smul_comm]
  have hSP : S*P=P := by
    dsimp only [P]
    rw [mul_add, mul_add, ← mul_assoc S S β, hS2, one_mul,
      ← mul_assoc S (T*S) β, ← mul_assoc S T S, hst', mul_assoc (T*S) T β, hTβ]
    abel
  have hβP : β*P=(Nat.card B : K) • P := by
    dsimp only [P]
    simp only [mul_add, ← mul_assoc, hβT, hββ, hβSβ, hd, Nat.cast_add, add_smul, smul_add, add_mul]
    abel
  have hAP : A*P = 0 := by
    have h : A*P = -(A*P) := calc
      A*P = A*(S*P) := by rw [hSP]
      _ = -(A*P) := by rw [← mul_assoc, hAs, neg_mul]
    apply cancel_smul (K := K) (two_ne_zero : (2 : K) ≠ 0)
    rw [two_smul, add_eq_zero_iff_eq_neg.mpr h, smul_zero]
  have hYP : Y*P=0 := by
    dsimp only [Y]
    rw [mul_assoc, hβP, mul_smul_comm, hAP, smul_zero]
  have hYβ : Y*β=(Nat.card B : K) • Y := by
    dsimp only [Y]
    rw [mul_assoc, hββ, mul_smul_comm]
  have hYT : Y*T=Y := by dsimp only [Y]; rw [mul_assoc,hβT]
  have hYS : (2 : K) • (Y*S*β) = -((Nat.card B : K) • Y) := by
    dsimp only [P] at hYP
    simp only [mul_add, ← mul_assoc, hYβ, hYT] at hYP
    rw [two_smul]
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = (Nat.card B : K) • Y + Y*S*β + Y*S*β := by abel
      _ = 0 := hYP
  have hTV : T*V*β=V*β := by
    change of K U t * of K U v * β = _
    have h : t*v=v*(v⁻¹*t*v) := by group
    rw [← map_mul, h, map_mul, mul_assoc, gsum_left B htv]
  have hmove : (S+T*S)*β*V*β = (2 : K) • (β*S*V*β) := calc
    _ = ((S+T*S)*η) * ((1+T)*V*β) := by
      nth_rw 1 [hB']; noncomm_ring
    _ = _ := by rw [hD, add_mul, one_mul, add_mul, hTV, ← two_smul K, mul_smul_comm]; congr 1; noncomm_ring
  have he : (2 : K) • (Y*S*β*V*β) = -((Nat.card B : K) • (Y*V*β)) := by
    rw [← smul_mul_assoc, ← smul_mul_assoc, hYS, neg_mul, neg_mul, smul_mul_assoc, smul_mul_assoc]
  have he' : (2 : K) • (Y*S*β*V*β) = (Nat.card B : K) • ((2 : K) • (Y*S*V*β)) := calc
    _ = Y*((S+T*S)*β*V*β) := by rw [two_smul]; simp only [add_mul,mul_add,← mul_assoc,hYT]
    _ = _ := by
      rw [hmove,mul_smul_comm, ← mul_assoc Y (β*S*V) β, ← mul_assoc Y (β*S) V, ← mul_assoc Y β S, hYβ]
      simp only [smul_mul_assoc]
      exact smul_comm _ _ _
  rw [he', ← smul_neg] at he
  have hh := cancel_smul (Nat.cast_ne_zero.mpr (Nat.card_pos (α := B)).ne') he
  simpa only [map_mul, mul_assoc, Y, S, V, β] using hh
end

abbrev W (n : ℕ) := Equiv.Perm (Fin n)
abbrev mat {n : ℕ} (g : G n) : Matrix (Fin n) (Fin n) (ZMod 2) := g.val
abbrev p {n : ℕ} : W n →* G n := (Matrix.permMatrixHom (n := Fin n) (R := ZMod 2)).toHomUnits
abbrev rev (n : ℕ) : W n := Fin.revPerm

def BT (n : ℕ) : Submonoid (G n) where
  carrier := {g | (mat g).IsUpperTriangular}
  one_mem' := by intro i j h; exact Matrix.one_apply_ne h.ne'
  mul_mem' := fun ha hb => ha.mul hb

def B (n : ℕ) : Subgroup (G n) := Subgroup.closure (BT n : Set (G n))

lemma B_eq (n : ℕ) : (B n).toSubmonoid = BT n := by
  rw [B, Subgroup.closure_toSubmonoid_of_finite, Submonoid.closure_eq]

lemma mem_B {n : ℕ} (g : G n) : g ∈ B n ↔ (mat g).IsUpperTriangular := by
  change g ∈ (B n).toSubmonoid ↔ _
  rw [B_eq]
  rfl

lemma diagonal_B {n : ℕ} {g : G n} (hg : g ∈ B n) (i : Fin n) : mat g i i = 1 := by
  have h := Matrix.det_of_isUpperTriangular ((mem_B g).mp hg)
  have hz : (mat g).det ≠ 0 := (Matrix.GeneralLinearGroup.det g).ne_zero
  have hh : mat g i i ≠ 0 := by
    intro hi
    apply hz
    rw [h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  revert hh
  generalize mat g i i = a
  revert a
  decide

lemma p_mul {n : ℕ} (w : W n) (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    (mat (p w) * M) i j = M (w.symm i) j := by
  change ((w⁻¹).permMatrix (ZMod 2) * M) i j = _
  simp [PEquiv.toMatrix_toPEquiv_mul]

lemma mul_p {n : ℕ} (w : W n) (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    (M * mat (p w)) i j = M i (w j) := by
  change (M * (w⁻¹).permMatrix (ZMod 2)) i j = _
  simp [PEquiv.mul_toMatrix_toPEquiv]
  rfl

lemma conj_p {n : ℕ} (w : W n) (a : G n) (i j : Fin n) :
    mat (p w * a * (p w)⁻¹) i j = mat a (w.symm i) (w.symm j) := by
  rw [← map_inv]
  change ((mat (p w) * mat a) * mat (p w⁻¹)) i j = _
  rw [mul_p, p_mul]
  rfl

lemma perm_tri {n : ℕ} (w v : W n) (a b : B n) (h : a.val * p w = p v * b.val) : w = v := by
  have hle (j : Fin n) : v.symm (w j) ≤ j := by
    have hh := congrArg (fun g : G n => mat g (w j) j) h
    change (mat a.val * mat (p w)) (w j) j = (mat (p v) * mat b.val) (w j) j at hh
    rw [mul_p, p_mul, diagonal_B a.property] at hh
    by_contra! hlt
    have hb := (mem_B b.val).mp b.property
    rw [hb hlt] at hh
    exact one_ne_zero hh
  have he : v⁻¹ * w = 1 := by
    apply Equiv.ext
    intro i
    change v.symm (w i) = i
    exact le_antisymm (hle i) (by
      by_contra! hi
      have hlt : ∑ j : Fin n, (v.symm (w j)).val < ∑ j : Fin n, j.val :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hi⟩
      have heq := Fintype.sum_equiv (v⁻¹ * w) (fun j => (v.symm (w j)).val) Fin.val (fun _ => rfl)
      omega)
  exact (inv_mul_eq_one.mp he).symm

lemma reverse_B {n : ℕ} (b : B n) (hb : p (rev n) * b.val * (p (rev n))⁻¹ ∈ B n) : b.val = 1 := by
  apply Units.ext
  ext i j
  change mat b.val i j = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j
  rcases lt_trichotomy i j with h | rfl | h
  · have ht : j.rev < i.rev := Fin.rev_lt_rev.mpr h
    have hh := (mem_B _).mp hb ht
    change mat (p (rev n) * b.val * (p (rev n))⁻¹) i.rev j.rev = 0 at hh
    rw [conj_p] at hh
    change mat b.val i.rev.rev j.rev.rev = 0 at hh
    simpa [Matrix.one_apply, h.ne] using hh
  · simpa using diagonal_B b.property i
  · exact ((mem_B _).mp b.property h).trans (Matrix.one_apply_ne h.ne').symm

abbrev tM {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.transvection i j 1
lemma tx_mat_sq {n : ℕ} {i j : Fin n} (h : i ≠ j) : tM i j * tM i j = 1 := by
  simpa only [show (1+1 : ZMod 2) = 0 by decide, Matrix.transvection_zero] using
    (Matrix.transvection_mul_transvection_same i j h (1 : ZMod 2) 1)
def tx {n : ℕ} (i j : Fin n) (h : i ≠ j) : G n := ⟨tM i j, tM i j, tx_mat_sq h, tx_mat_sq h⟩
abbrev ps {n : ℕ} (i j : Fin n) : G n := p (Equiv.swap i j)
lemma tx_sq {n : ℕ} {i j : Fin n} (h : i ≠ j) : tx i j h * tx i j h = 1 := Units.ext (tx_mat_sq h)
lemma ps_sq {n : ℕ} (i j : Fin n) : ps i j * ps i j = 1 := by
  rw [← map_mul, Equiv.swap_mul_self, map_one]

lemma tx_entry {n : ℕ} (i j a b : Fin n) :
    tM i j a b = (if a=b then 1 else 0) + (if a=i ∧ b=j then 1 else 0) := by
  change Matrix.transvection i j (1 : ZMod 2) a b = _
  rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases h : a=i <;> by_cases h' : b=j <;> simp_all [eq_comm]

lemma braid {n : ℕ} {i j : Fin n} (h : i ≠ j) : ps i j * tx i j h * ps i j = tx i j h * ps i j * tx i j h := by
  apply Units.ext
  ext a b
  change ((mat (ps i j) * tM i j) * mat (ps i j)) a b = ((tM i j * mat (ps i j)) * tM i j) a b
  rw [mul_p, p_mul, Equiv.symm_swap]
  by_cases hb : b = j
  · subst b
    rw [Matrix.mul_transvection_apply_same, mul_p, mul_p]
    simp only [Equiv.swap_apply_right, Equiv.swap_apply_left]
    rcases eq_or_ne a i with rfl | ha
    · simp [tx_entry, h, Ne.symm h, show (1+1 : ZMod 2) = 0 by decide]
    rcases eq_or_ne a j with rfl | ha'
    · simp [tx_entry, h, Ne.symm h]
    · simp [Equiv.swap_apply_of_ne_of_ne ha ha', tx_entry, ha, ha']
  · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hb, mul_p]
    by_cases hb' : b=i
    · rw [hb', Equiv.swap_apply_left]
      rcases eq_or_ne a i with rfl | ha
      · simp [tx_entry, h, Ne.symm h]
      rcases eq_or_ne a j with rfl | ha'
      · simp [tx_entry, h, Ne.symm h]
      · simp [Equiv.swap_apply_of_ne_of_ne ha ha', tx_entry, ha, ha']
    · have hs := Equiv.swap_apply_of_ne_of_ne hb' hb
      rw [hs, tx_entry, tx_entry]
      have hh : Equiv.swap i j a = b ↔ a=b := by
        constructor
        · intro e; exact (Equiv.swap i j).injective (e.trans hs.symm)
        · intro e; rw [e,hs]
      simp [hh,hb]

lemma tx_B {n : ℕ} {i j : Fin n} (hij : i < j) : tx i j hij.ne ∈ B n := by
  apply (mem_B _).mpr
  intro a b hab
  change b < a at hab
  change tM i j a b = 0
  rw [tx_entry, if_neg hab.ne']
  by_cases h : a=i ∧ b=j
  · rcases h with ⟨rfl,rfl⟩
    exact (lt_asymm hab hij).elim
  · simp [h]

lemma coord_mul {n : ℕ} {i j : Fin n} (hij : j.val = i.val+1) {a b : G n}
    (ha : a ∈ B n) (hb : b ∈ B n) : mat (a*b) i j = mat a i j + mat b i j := by
  classical
  have hi : i < j := by change i.val < j.val; omega
  change ((mat a) * (mat b)) i j = _
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset (Fin n)))]
  · rw [Finset.sum_insert (by simp [hi.ne]), Finset.sum_singleton, diagonal_B ha i, diagonal_B hb j]
    simp [add_comm]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have h : k < i ∨ j < k := by
      have h₁ : k.val ≠ i.val := fun eq => hk.1 (Fin.ext eq)
      have h₂ : k.val ≠ j.val := fun eq => hk.2 (Fin.ext eq)
      change k.val < i.val ∨ j.val < k.val
      omega
    rcases h with h | h
    · rw [(mem_B _).mp ha h, zero_mul]
    · rw [(mem_B _).mp hb h, mul_zero]

def H {n : ℕ} {i j : Fin n} (hij : j.val = i.val+1) : Subgroup (G n) where
  carrier := {a | a ∈ B n ∧ mat a i j = 0}
  one_mem' := ⟨(B n).one_mem, Matrix.one_apply_ne (fun eq => by rw [eq] at hij; omega)⟩
  mul_mem' := by
    intro a b ha hb
    change _ ∧ _ at ha hb ⊢
    exact ⟨(B n).mul_mem ha.1 hb.1, by rw [coord_mul hij ha.1 hb.1, ha.2, hb.2, add_zero]⟩
  inv_mem' := by
    intro a ha
    change a ∈ B n ∧ mat a i j = 0 at ha
    have hb := (B n).inv_mem ha.1
    refine ⟨hb,?_⟩
    have h := coord_mul hij ha.1 hb
    rw [mul_inv_cancel, ha.2, zero_add] at h
    exact h.symm.trans (Matrix.one_apply_ne (fun eq => by rw [eq] at hij; omega))

lemma conj_t {n : ℕ} {i j : Fin n} (hij : j.val = i.val+1) (h : i < j) (a : G n)
    (ha : a ∈ H hij) : tx i j h.ne * a * tx i j h.ne ∈ H hij := by
  obtain ⟨hB,h0⟩ := ha
  have ht := tx_B h
  refine ⟨(B n).mul_mem ((B n).mul_mem ht hB) ht,?_⟩
  rw [coord_mul hij ((B n).mul_mem ht hB) ht, coord_mul hij ht hB, h0, add_zero]
  change tM i j i j + tM i j i j = 0
  simpa [tx_entry,h.ne] using (show (1+1 : ZMod 2) = 0 by decide)

lemma swap_adj {n : ℕ} {i j a b : Fin n} (hij : j.val = i.val+1) (hab : a < b) :
    Equiv.swap i j a < Equiv.swap i j b ∨ a = i ∧ b = j := by
  have h : i < j := by change i.val < j.val; omega
  by_cases ai : a=i
  · subst a
    by_cases bj : b=j
    · exact Or.inr ⟨rfl,bj⟩
    · left
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.ne' bj]
      have hv : b.val ≠ j.val := fun e => bj (Fin.ext e)
      change i.val < b.val at hab
      change j.val < b.val
      omega
  · left
    by_cases aj : a=j
    · subst a
      have bi : b ≠ i := (h.trans hab).ne'
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne bi hab.ne']
      exact h.trans hab
    · rw [Equiv.swap_apply_of_ne_of_ne ai aj]
      by_cases bi : b=i
      · rw [bi, Equiv.swap_apply_left]
        exact (bi ▸ hab).trans h
      · by_cases bj : b=j
        · subst b
          rw [Equiv.swap_apply_right]
          have hv : a.val ≠ i.val := fun e => ai (Fin.ext e)
          change a.val < j.val at hab
          change a.val < i.val
          omega
        · rwa [Equiv.swap_apply_of_ne_of_ne bi bj]

lemma conj_s {n : ℕ} {i j : Fin n} (hij : j.val = i.val+1) (a : G n) (ha : a ∈ H hij) :
    ps i j * a * ps i j ∈ H hij := by
  have hi : i < j := by change i.val < j.val; omega
  obtain ⟨hB,h0⟩ := ha
  have he : (ps i j)⁻¹ = ps i j := inv_eq_of_mul_eq_one_left (ps_sq i j)
  have hv (k l : Fin n) : mat (ps i j * a * ps i j) k l = mat a (Equiv.swap i j k) (Equiv.swap i j l) := by
    simpa only [he, Equiv.symm_swap] using conj_p (Equiv.swap i j) a k l
  refine ⟨(mem_B _).mpr (fun k l hkl => ?_),?_⟩
  · change l < k at hkl
    rw [hv]
    rcases swap_adj hij hkl with h | ⟨hl,hk⟩
    · exact (mem_B _).mp hB h
    · simpa only [hl,hk,Equiv.swap_apply_left,Equiv.swap_apply_right] using h0
  · rw [hv, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact (mem_B _).mp hB hi

lemma cover_H {n : ℕ} {i j : Fin n} (hij : j.val = i.val+1) (h : i < j) (a : G n) (ha : a ∈ B n) :
    a ∈ H hij ∨ tx i j h.ne * a ∈ H hij := by
  rcases (show ∀ c : ZMod 2, c=0 ∨ c=1 by decide) (mat a i j) with h0 | h1
  · exact Or.inl ⟨ha,h0⟩
  · refine Or.inr ⟨(B n).mul_mem (tx_B h) ha,?_⟩
    rw [coord_mul hij (tx_B h) ha, h1]
    change tM i j i j + 1 = 0
    simp [tx_entry,h.ne,show (1+1 : ZMod 2) = 0 by decide]

lemma tx_conj_B {n : ℕ} {i j : Fin n} (h : i < j) (v : W n) (hv : v.symm i < v.symm j) :
    (p v)⁻¹ * tx i j h.ne * p v ∈ B n := by
  apply (mem_B _).mpr
  intro a b hab
  change b < a at hab
  have hc := conj_p v⁻¹ (tx i j h.ne) a b
  rw [map_inv,inv_inv] at hc
  rw [hc]
  change tM i j (v a) (v b) = 0
  rw [tx_entry, if_neg (fun eq => hab.ne' (v.injective eq)), zero_add]
  split_ifs with he
  · rcases he with ⟨h1,h2⟩
    rw [← h1, ← h2, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hv
    exact (lt_asymm hab hv).elim
  · rfl

lemma find_adjacent {n : ℕ} (w : W n) (hw : w ≠ 1) :
    ∃ i j : Fin n, j.val = i.val + 1 ∧ w.symm j < w.symm i := by
  cases n with
  | zero => exact (hw (Subsingleton.elim _ _)).elim
  | succ n =>
    by_contra! hn
    have hm : StrictMono w.symm := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact lt_of_le_of_ne (hn i.castSucc i.succ rfl) (fun h => by
        have hv := congrArg Fin.val (w.symm.injective h)
        simp at hv)
    apply hw
    apply Equiv.ext
    intro i
    exact w.symm.injective (by simpa using (congrFun hm.eq_id i).symm)

lemma find_ascent {n : ℕ} (w : W n) (hw : w ≠ rev n) :
    ∃ i j : Fin n, j.val = i.val + 1 ∧ w.symm i < w.symm j := by
  have h : w * rev n ≠ 1 := by
    intro e
    apply hw
    have he := eq_inv_of_mul_eq_one_left e
    have hr : (rev n)⁻¹ = rev n := by ext i; rfl
    exact he.trans hr
  obtain ⟨i,j,hij,hlt⟩ := find_adjacent (w * rev n) h
  refine ⟨i,j,hij,?_⟩
  change (w.symm j).rev < (w.symm i).rev at hlt
  exact Fin.rev_lt_rev.mp hlt

def measureW {n : ℕ} (w : W n) : ℕ := ∑ i : Fin n, (n - i.val) * (w.symm i).val

lemma swap_decreases {n : ℕ} (w : W n) {i j : Fin n}
    (hij : j.val = i.val + 1) (hlt : w.symm j < w.symm i) :
    measureW (Equiv.swap i j * w) < measureW w := by
  classical
  have hne : i ≠ j := by intro h; rw [h] at hij; omega
  let a : Fin n → ℕ := fun k => (n - k.val) * (w.symm k).val
  let b : Fin n → ℕ := fun k => (n - k.val) * (w.symm (Equiv.swap i j k)).val
  change ∑ k, b k < ∑ k, a k
  have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hj : j ∈ (Finset.univ.erase i : Finset (Fin n)) := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.sum_erase_add _ a hi, ← Finset.sum_erase_add _ b hi,
      ← Finset.sum_erase_add _ a hj, ← Finset.sum_erase_add _ b hj]
  have he : ∑ k ∈ (Finset.univ.erase i).erase j, b k = ∑ k ∈ (Finset.univ.erase i).erase j, a k := by
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hk₁,hk₂⟩ := Finset.mem_erase.mp hk
    simp [a, b, Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hk₂).1 hk₁]
  rw [he]
  simp only [a,b,Equiv.swap_apply_left,Equiv.swap_apply_right]
  have heq : n - i.val = (n - j.val) + 1 := by have := j.isLt; omega
  rw [heq, Nat.add_mul, Nat.add_mul]
  change (w.symm j).val < (w.symm i).val at hlt
  omega

lemma f2_diff {S : Type*} [Ring S] (a : S) : (-2 * a ^ 3 + 3 * a ^ 2) - a = (a ^ 2 - a) * (1 - 2*a) := by
  noncomm_ring

noncomputable def f2 {S : Type*} [Ring S] (a : S) : S := -2 * a ^ 3 + 3 * a ^ 2

lemma f2_err {S : Type*} [Ring S] (a : S) : (f2 a)^2 - f2 a = (a ^ 2 - a)^2 * (4*a^2-4*a-3) := by
  unfold f2
  noncomm_ring

lemma f2_one {S : Type*} [Ring S] (a : S) : f2 a - 1 = (a - 1)^2 * (-2*a-1) := by
  unfold f2
  noncomm_ring

variable [Fact (Nat.Prime 2)]
abbrev P2 := PadicInt 2
noncomputable abbrev δ {n : ℕ} := MonoidAlgebra.of P2 (G n)
noncomputable abbrev sg {n : ℕ} (w : W n) : P2 := (↑(Equiv.Perm.sign w) : ℤ)
noncomputable def A (n : ℕ) : R n := permutationSum n sg
noncomputable def Y (n : ℕ) : R n := A n * borelSum n
noncomputable def F {n : ℕ} (w : W n) : R n := Y n * δ (p w) * borelSum n
noncomputable def cF {n : ℕ} (w : W n) : P2 := (F w).coeff 1

lemma A_sum (n : ℕ) : A n = ∑ w : W n, single (p w) (sg w) := rfl

lemma beta_gsum (n : ℕ) : borelSum n = gsum (B n) := by
  classical
  unfold borelSum gsum
  exact Finset.sum_subtype _ (fun g => by simp [mem_B]) _

lemma sign_cases {n : ℕ} (w : W n) : sg w = 1 ∨ sg w = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign w) with h | h <;> simp [sg, h]

lemma anti {n : ℕ} {i j : Fin n} (hne : i ≠ j) : A n * δ (p (Equiv.swap i j)) = -A n := by
  classical
  rw [A_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j))
  intro w
  change single (p w) (sg w) * single (p (Equiv.swap i j)) 1 = -single (p (w * Equiv.swap i j)) (sg (w * Equiv.swap i j))
  rw [single_mul_single, mul_one, map_mul p, ← single_neg]
  simp [sg, map_mul, Equiv.Perm.sign_swap hne]

lemma x_diff (n : ℕ) : ∃ b : R n, x n - Y n = (2 : P2) • b := by
  classical
  change ∃ b : R n, (∑ w : W n, single (p w) (1 : P2)) * borelSum n - A n * borelSum n = _
  rw [A_sum, ← sub_mul, ← Finset.sum_sub_distrib]
  let z : W n → R n := fun w => if sg w = 1 then 0 else δ (p w)
  refine ⟨(∑ w, z w) * borelSum n, ?_⟩
  rw [← smul_mul_assoc, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  rcases sign_cases w with h | h
  · simp only [z,h,if_true,sub_self,smul_zero]
  · have hne : (-1 : P2) ≠ 1 := by norm_num
    simp only [z,h,if_neg hne, ← single_sub]
    ext g
    by_cases he : p w = g <;> simp [he, sub_eq_add_neg] <;> norm_num

lemma beta_coeff {n : ℕ} (g : G n) : (borelSum n).coeff g = (by classical exact if g ∈ B n then 1 else 0) := by
  classical
  letI := Fintype.ofFinite (B n)
  rw [beta_gsum]
  change (∑ b : B n, δ b.val).coeff g = _
  simp only [coeff_sum, Finsupp.finset_sum_apply]
  by_cases h : g ∈ B n
  · rw [if_pos h, Finset.sum_eq_single ⟨g,h⟩]
    · simp
    · intro b _ hb
      have he : b.val ≠ g := fun he => hb (Subtype.ext he)
      simp [he]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro b _
    have he : b.val ≠ g := by intro he; exact h (he ▸ b.property)
    simp [he]

lemma Y_coeff {n : ℕ} (g : G n) : (Y n).coeff g = (by classical exact ∑ w : W n, if (p w)⁻¹ * g ∈ B n then sg w else 0) := by
  classical
  rw [Y, A_sum, Finset.sum_mul, coeff_sum, Finsupp.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro w _
  rw [coeff_single_mul_apply, beta_coeff]
  split_ifs <;> simp

lemma Y_one (n : ℕ) : (Y n).coeff 1 = 1 := by
  classical
  rw [Y_coeff, Finset.sum_eq_single 1]
  · simp [sg, (B n).one_mem]
  · intro w _ hw
    rw [mul_one, if_neg]
    intro h
    have he := perm_tri 1 w ⟨1,(B n).one_mem⟩ ⟨(p w)⁻¹,h⟩
    exact hw (he (by simp)).symm
  · simp

lemma rev_one (n : ℕ) : cF (rev n) = sg (rev n)⁻¹ := by
  classical
  letI := Fintype.ofFinite (B n)
  unfold cF F
  nth_rw 1 [beta_gsum]
  change (Y n * δ (p (rev n)) * (∑ b : B n, δ b.val)).coeff 1 = _
  rw [Finset.mul_sum, coeff_sum, Finsupp.finset_sum_apply, Finset.sum_eq_single (1 : B n)]
  · simp only [δ, of_apply, coeff_mul_single_apply, one_mul, mul_one, Subgroup.coe_one, inv_one]
    rw [Y_coeff, Finset.sum_eq_single (rev n)⁻¹]
    · simp only [map_inv, inv_inv, mul_inv_cancel, (B n).one_mem, if_true]
    · intro w _ hw
      rw [if_neg]
      intro h
      have he := perm_tri (rev n)⁻¹ w ⟨1,(B n).one_mem⟩ ⟨(p w)⁻¹ * (p (rev n))⁻¹,h⟩
      exact hw (he (by simp [map_inv])).symm
    · simp
  · intro b _ hb
    simp only [δ, of_apply, coeff_mul_single_apply, one_mul, mul_one]
    rw [Y_coeff]
    apply Finset.sum_eq_zero
    intro w _
    rw [if_neg]
    intro h
    have hE := perm_tri (rev n)⁻¹ w (b⁻¹ : B n) ⟨(p w)⁻¹ * ((b.val)⁻¹ * (p (rev n))⁻¹),h⟩
    have he := hE (by simp [map_inv])
    rw [← he, map_inv, inv_inv, ← mul_assoc] at h
    have hb' := reverse_B b⁻¹ h
    exact hb (Subtype.ext (by simpa using hb'))
  · simp

lemma rec_F {n : ℕ} {i j : Fin n} (hij : j.val = i.val+1) (v : W n) (hv : v.symm i < v.symm j) :
    (2 : P2) • F (Equiv.swap i j * v) = -F v := by
  have hi : i < j := by change i.val < j.val; omega
  have htH : tx i j hi.ne ∉ H hij := by
    intro h
    have he : tM i j i j = 0 := h.2
    simp [tx_entry,hi.ne] at he
  simp only [F,Y,beta_gsum,map_mul p]
  have hh := abs_recurrence (B n) (H hij) (fun _ ha => ha.1) (ps i j) (tx i j hi.ne) (p v)
    (tx_B hi) (tx_sq hi.ne) (ps_sq i j) (braid hi.ne) (tx_conj_B hi v hv) (conj_s hij)
    htH (cover_H hij hi) (conj_t hij hi) (A n) (anti hi.ne)
  simpa only [map_mul p] using hh

lemma eigen_f {n : ℕ} (w : W n) : F w = cF w • Y n := by
  induction w using (measure (@measureW n)).wf.induction with
  | h w ih =>
    by_cases hw : w = 1
    · subst w
      have hc : F (1 : W n) = (Nat.card (B n) : P2) • Y n := by
        simp only [F, map_one, mul_one, Y, beta_gsum, mul_assoc, gsum_mul (B n) (B n) le_rfl, mul_smul_comm]
      have he := congrArg (fun z : R n => z.coeff 1) hc
      change cF (1 : W n) = (Nat.card (B n) : P2) * (Y n).coeff 1 at he
      rw [Y_one,mul_one] at he
      rwa [he]
    · obtain ⟨i,j,hij,hlt⟩ := find_adjacent w hw
      let v := Equiv.swap i j * w
      have hswap : Equiv.swap i j * v = w := by rw [show v = Equiv.swap i j * w by rfl, ← mul_assoc,Equiv.swap_mul_self,one_mul]
      have hv : v.symm i < v.symm j := by
        change w.symm (Equiv.swap i j i) < w.symm (Equiv.swap i j j)
        simpa using hlt
      have hr := rec_F hij v hv
      rw [hswap, ih v (swap_decreases w hij hlt), ← neg_smul] at hr
      have he := congrArg (fun z : R n => z.coeff 1) hr
      change 2 * cF w = -cF v * (Y n).coeff 1 at he
      rw [Y_one,mul_one] at he
      ext g
      apply mul_left_cancel₀ (two_ne_zero : (2 : P2) ≠ 0)
      have he' := congrArg (fun z : R n => z.coeff g) hr
      change 2 * (F w).coeff g = -cF v * (Y n).coeff g at he'
      change 2 * (F w).coeff g = 2 * (cF w * (Y n).coeff g)
      rw [he', ← mul_assoc, he]

lemma total_eigen (n : ℕ) : Y n * x n = (∑ w : W n, cF w) • Y n := by
  change Y n * ((∑ w : W n, δ (p w)) * borelSum n) = _
  rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
  exact Finset.sum_congr rfl (fun w _ => eigen_f w)

lemma total_odd (n : ℕ) : ∃ b : P2, (∑ w : W n, cF w) - 1 = 2*b := by
  classical
  have hF (w : W n) (hw : w ≠ rev n) : ∃ b : P2, cF w = 2*b := by
    obtain ⟨i,j,hij,hlt⟩ := find_ascent w hw
    have he := congrArg (fun z : R n => z.coeff 1) (rec_F hij w hlt)
    change 2 * cF (Equiv.swap i j * w) = -cF w at he
    exact ⟨-cF (Equiv.swap i j * w), by rw [mul_neg,he,neg_neg]⟩
  rw [← Finset.sum_erase_add _ cF (Finset.mem_univ (rev n))]
  have h (w : W n) (hw : w ∈ (Finset.univ : Finset (W n)).erase (rev n)) := hF w (Finset.mem_erase.mp hw).1
  choose b hb using h
  have hh : ∃ a : P2, (∑ w ∈ (Finset.univ : Finset (W n)).erase (rev n), cF w) = 2*a := by
    refine ⟨∑ w ∈ (Finset.univ.erase (rev n)).attach, b w.1 w.2, ?_⟩
    rw [Finset.mul_sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl (fun w _ => hb w.1 w.2)
  obtain ⟨a,ha⟩ := hh
  rw [ha,rev_one]
  rcases sign_cases (rev n)⁻¹ with h | h
  · exact ⟨a, by rw [h,add_sub_cancel_right]⟩
  · exact ⟨a-1,by rw [h]; ring⟩

lemma sq_scale {S : Type*} [Ring S] [Algebra P2 S] (k : ℕ) (a : S) :
    ((2 : P2)^k • a)^2 = (2 : P2)^(k+k) • a^2 := by
  rw [pow_two, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, pow_two]

lemma scales {S : Type*} [Ring S] [Algebra P2 S] (a : S) (ha : ∃ b : S, a^2-a = (2 : P2) • b) (k : ℕ) :
    ∃ b : S, (f2^[k] a)^2 - f2^[k] a = (2 : P2)^(k+1) • b := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih
    rw [Function.iterate_succ_apply', f2_err, hb, sq_scale, smul_mul_assoc]
    rw [show k+1+(k+1) = (k+1+1)+k by omega, pow_add, mul_smul]
    exact ⟨_, rfl⟩

lemma steps {S : Type*} [Ring S] [Algebra P2 S] (a : S) (ha : ∃ b : S, a^2-a = (2 : P2) • b) (k m : ℕ) :
    ∃ b : S, f2^[k+m] a - f2^[k] a = (2 : P2)^(k+1) • b := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨d,hd⟩ := scales a ha (k+m)
    rw [← sub_add_sub_cancel (f2^[k+(m+1)] a) (f2^[k+m] a) (f2^[k] a), hb]
    rw [show k+(m+1) = (k+m)+1 by omega, Function.iterate_succ_apply', f2, f2_diff, hd, smul_mul_assoc]
    rw [show k+m+1 = (k+1)+m by omega, pow_add, mul_smul, ← smul_add]
    exact ⟨_, rfl⟩

lemma norm_scale (k : ℕ) (a : P2) : ‖(2 : P2)^k * a‖ ≤ (1/2 : ℝ)^k := by
  rw [norm_mul, norm_pow, show ‖(2 : P2)‖ = (1/2 : ℝ) by simpa using (PadicInt.norm_p (p := 2))]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

lemma padic_limit {u : ℕ → P2} {a : P2} (h : ∀ k, ∃ t, u k - a = (2 : P2)^k*t) :
    Tendsto u atTop (𝓝 a) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have ht : Tendsto (fun k : ℕ => (1/2 : ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht ε hε
  refine ⟨N,fun k hk => ?_⟩
  obtain ⟨t,ht⟩ := h k
  rw [dist_eq_norm, ht]
  exact (norm_scale k t).trans_lt (by simpa [Real.dist_eq, abs_of_nonneg (show 0 ≤ (1/2 : ℝ)^k by positivity)] using hN k hk)

lemma scalar_limit (a : P2) (h : ∃ b, a - 1 = 2*b) : Tendsto (fun k : ℕ => f2^[k] a) atTop (𝓝 1) := by
  apply padic_limit
  intro k
  have hh (k : ℕ) : ∃ b, f2^[k] a - 1 = (2 : P2)^(k+1) * b := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      obtain ⟨b,hb⟩ := ih
      rw [Function.iterate_succ_apply', f2_one, hb, mul_pow, ← pow_mul,
          show (k+1)*2 = (k+1+1)+k by omega, pow_add]
      simp only [mul_assoc]
      exact ⟨_, rfl⟩
  obtain ⟨b,hb⟩ := hh k
  exact ⟨2*b, by simpa [pow_succ,mul_assoc] using hb⟩

lemma lim_coeff (n : ℕ) (h : ∃ b : R n, (x n)^2 - x n = (2 : P2) • b) (g : G n) :
    Tendsto (fun k : ℕ => (f2^[k] (x n)).coeff g) atTop (𝓝 ((lift n).coeff g)) := by
  have hc : CauchySeq (fun k : ℕ => (f2^[k] (x n)).coeff g) := by
    apply cauchySeq_of_le_tendsto_0' (fun k => (1/2 : ℝ)^(k+1))
    · intro k m hkm
      obtain ⟨b,hb⟩ := steps (x n) h k (m-k)
      rw [Nat.add_sub_of_le hkm] at hb
      rw [dist_comm,dist_eq_norm]
      have hh := congrArg (fun z : R n => z.coeff g) hb
      change (f2^[m] (x n)).coeff g - (f2^[k] (x n)).coeff g = (2 : P2)^(k+1) * b.coeff g at hh
      rw [hh]
      exact norm_scale _ _
    · simp only [pow_succ]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_const (1/2 : ℝ)
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hc
  have hl : (lift n).coeff g = a := by
    change limUnder atTop (fun k : ℕ => (f2^[k] (x n)).coeff g) = a
    exact ha.limUnder_eq
  rw [hl]
  exact ha

lemma mul_coeff_sum {n : ℕ} (a b : R n) (g : G n) :
    (a*b).coeff g = ∑ h ∈ a.coeff.support, a.coeff h * b.coeff (h⁻¹ * g) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single a]
  simp [Finsupp.sum, Finset.sum_mul]

lemma mul_lim {n : ℕ} (h : ∃ b : R n, (x n)^2 - x n = (2 : P2) • b) (a : R n) (g : G n) :
    Tendsto (fun k : ℕ => (a * f2^[k] (x n)).coeff g) atTop (𝓝 ((a * lift n).coeff g)) := by
  simp only [mul_coeff_sum]
  exact tendsto_finsetSum _ (fun i _ => (lim_coeff n h (i⁻¹ * g)).const_mul (a.coeff i))

lemma it_eigen {n : ℕ} (y : R n) (c : P2) (he : y * x n = c • y) (k : ℕ) :
    y * f2^[k] (x n) = f2^[k] c • y := by
  induction k with
  | zero => exact he
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    generalize f2^[k] (x n) = z at *
    generalize f2^[k] c = d at *
    have hs (m : ℕ) : y * z^m = d^m • y := by
      induction m with
      | zero => simp
      | succ m hm => rw [pow_succ, ← mul_assoc, hm, smul_mul_assoc, ih, smul_smul, pow_succ]
    unfold f2
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    have hh (r : P2) : y * algebraMap P2 (R n) r = r • y :=
      (Algebra.commutes r y).symm.trans (Algebra.smul_def r y).symm
    have h3 : y * (3 : R n) = (3 : P2) • y := by simpa only [map_ofNat] using hh 3
    have h2 : y * (-2 : R n) = (-2 : P2) • y := by simpa only [map_neg, map_ofNat] using hh (-2)
    rw [h2,h3,smul_mul_assoc,smul_mul_assoc,hs,hs,smul_smul,smul_smul,add_smul]

lemma finish_limit {n : ℕ} (y : R n) (c : P2) (he : y * x n = c • y)
    (hc : ∃ b, c - 1 = 2*b) (hx : ∃ b : R n, x n-y = (2 : P2) • b) : y * lift n = y := by
  obtain ⟨b,hb⟩ := hc
  obtain ⟨d,hd⟩ := hx
  have hh : ∃ t : R n, (x n)^2 - x n = (2 : P2) • t := by
    refine ⟨d*(x n-1)+b • y,?_⟩
    have h : (x n)^2-x n = (x n-y)*(x n-1)+(y*x n-y) := by noncomm_ring
    have hy : c • y - y = (c-1) • y := by rw [sub_smul,one_smul]
    rw [h,hd,he,hy,hb, mul_smul, smul_mul_assoc,smul_add]
  ext g
  exact tendsto_nhds_unique (mul_lim hh y g) (by
    simp only [it_eigen y c he]
    simpa using (scalar_limit c ⟨b,hb⟩).mul_const (y.coeff g))
end OMA.S_mo_219900

open OMA.S_mo_219900

theorem OMA.solution : type_of% @OMA.S_mo_219900.main := by
  intro inst n
  have h := finish_limit (Y n) (∑ w : W n, cF w) (total_eigen n) (total_odd n) (x_diff n)
  change (Ring.inverse (↑(q n) : P2) • Y n) * lift n = Ring.inverse (↑(q n) : P2) • Y n
  rw [smul_mul_assoc,h]
