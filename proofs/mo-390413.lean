import OMAStatements.S_mo_390413

namespace OMA.S_mo_390413

open Finset
open scoped Sym2

abbrev RefMatching (n : ℕ) := Finset (Sym2 (Fin n))

def flipPair {n : ℕ} : Sym2 (Fin n) → Sym2 (Fin n) := Sym2.map Fin.rev

def flipMatching {n : ℕ} (M : RefMatching n) : RefMatching n := M.image flipPair

def mirror {n : ℕ} (a : Fin n) : Sym2 (Fin n) := s(a, a.rev)

def mirrorMatching (n : ℕ) : RefMatching n := univ.image mirror

@[local simp] lemma flipPair_flipPair {n : ℕ} (p : Sym2 (Fin n)) :
    flipPair (flipPair p) = p := by
  induction p using Sym2.inductionOn with
  | _ a b => simp [flipPair]

@[local simp] lemma mem_flipMatching {n : ℕ} {p : Sym2 (Fin n)} {M : RefMatching n} :
    p ∈ flipMatching M ↔ flipPair p ∈ M := by
  simp only [flipMatching, mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa using hq
  · intro hp
    exact ⟨flipPair p, hp, flipPair_flipPair p⟩

lemma flipMatching_involutive {n : ℕ} : Function.Involutive (@flipMatching n) := by
  intro M
  ext p
  simp

lemma pairDiff_flip {n : ℕ} (p : Sym2 (Fin n)) : pairDiff n (flipPair p) = pairDiff n p := by
  induction p using Sym2.inductionOn with
  | _ a b =>
    change ((a.rev.val : ℤ) - b.rev.val).natAbs = ((a.val : ℤ) - b.val).natAbs
    have ha := a.isLt
    have hb := b.isLt
    simp only [Fin.val_rev]
    omega

lemma mem_flipPair {n : ℕ} (x : Fin n) (p : Sym2 (Fin n)) :
    x ∈ flipPair p ↔ x.rev ∈ p := by
  induction p using Sym2.inductionOn with
  | _ a b => simp only [flipPair, Sym2.map_mk, Sym2.mem_iff, Fin.rev_eq_iff]

lemma diag_flipPair {n : ℕ} (p : Sym2 (Fin n)) : (flipPair p).IsDiag ↔ p.IsDiag := by
  induction p using Sym2.inductionOn with
  | _ a b => simp [flipPair]

lemma flipMatching_valid {n : ℕ} {M : RefMatching n} (h : IsDistinctDiffPairing n M) :
    IsDistinctDiffPairing n (flipMatching M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hd
    exact h.1 _ (mem_flipMatching.mp hp) ((diag_flipPair p).mpr hd)
  · intro x
    obtain ⟨p, ⟨hp, hx⟩, hu⟩ := h.2.1 x.rev
    refine ⟨flipPair p, ⟨by simpa using hp, (mem_flipPair x p).mpr hx⟩, ?_⟩
    intro q hq
    have he := hu (flipPair q) ⟨mem_flipMatching.mp hq.1, by
      simpa using (mem_flipPair x (flipPair q)).mp (by simpa using hq.2)⟩
    simpa using congrArg flipPair he
  · intro p hp q hq hne hd
    apply h.2.2 (flipPair p) (mem_flipMatching.mp hp) (flipPair q) (mem_flipMatching.mp hq)
    · intro he
      apply hne
      simpa using congrArg flipPair he
    · simpa only [pairDiff_flip] using hd

lemma rev_not_self {m : ℕ} (a : Fin (2 * m)) : a.rev ≠ a := by
  intro h
  have hv := congrArg Fin.val h
  have ha := a.isLt
  simp only [Fin.val_rev] at hv
  omega

@[local simp] lemma mirror_rev {n : ℕ} (a : Fin n) : mirror a.rev = mirror a := by
  unfold mirror
  rw [Fin.rev_rev]
  exact Sym2.eq_swap

lemma mirror_mem {n : ℕ} (a : Fin n) : mirror a ∈ mirrorMatching n :=
  mem_image.mpr ⟨a, mem_univ a, rfl⟩

lemma mirror_eq_of_mem {n : ℕ} {x : Fin n} {p : Sym2 (Fin n)}
    (hp : p ∈ mirrorMatching n) (hx : x ∈ p) : p = mirror x := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp hp
  change x ∈ s(a, a.rev) at hx
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · rfl
  · exact (mirror_rev a).symm

lemma mirrorMatching_valid (m : ℕ) : IsDistinctDiffPairing (2 * m) (mirrorMatching (2 * m)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨a, _, rfl⟩ := mem_image.mp hp
    simpa [mirror] using (rev_not_self a).symm
  · intro a
    exact ⟨mirror a, ⟨mirror_mem a, Sym2.mem_mk_left _ _⟩,
      fun p hp => mirror_eq_of_mem hp.1 hp.2⟩
  · intro p hp q hq hne he
    obtain ⟨a, _, rfl⟩ := mem_image.mp hp
    obtain ⟨b, _, rfl⟩ := mem_image.mp hq
    apply hne
    change ((a.val : ℤ) - a.rev.val).natAbs = ((b.val : ℤ) - b.rev.val).natAbs at he
    have ha := a.isLt
    have hb := b.isLt
    have hv : a.val = b.val ∨ a.val = b.rev.val := by
      simp only [Fin.val_rev] at he ⊢
      omega
    rcases hv with hv | hv
    · rw [Fin.ext hv]
    · rw [Fin.ext hv, mirror_rev]

lemma mirror_of_flipPair_fixed {m : ℕ} (p : Sym2 (Fin (2 * m))) (h : flipPair p = p) :
    p ∈ mirrorMatching (2 * m) := by
  revert h
  induction p using Sym2.inductionOn with
  | _ a b =>
    intro h
    change s(a.rev, b.rev) = s(a, b) at h
    rcases Sym2.eq_iff.mp h with h | h
    · exact (rev_not_self a h.1).elim
    · rw [← h.1]
      exact mirror_mem a

lemma flipMatching_mirror (n : ℕ) : flipMatching (mirrorMatching n) = mirrorMatching n := by
  have h : ∀ p ∈ mirrorMatching n, flipPair p = p := by
    intro p hp
    obtain ⟨a, _, rfl⟩ := mem_image.mp hp
    change mirror a.rev = mirror a
    exact mirror_rev a
  ext p
  rw [mem_flipMatching]
  constructor
  · intro hp
    have he := h _ hp
    rw [flipPair_flipPair] at he
    rwa [he]
  · intro hp
    rwa [h _ hp]

lemma flipMatching_fixed {m : ℕ} {M : RefMatching (2 * m)}
    (h : IsDistinctDiffPairing (2 * m) M) :
    flipMatching M = M ↔ M = mirrorMatching (2 * m) := by
  constructor
  · intro he
    have hs : M ⊆ mirrorMatching (2 * m) := by
      intro p hp
      have hf : flipPair p ∈ M := by
        rw [← he, mem_flipMatching, flipPair_flipPair]
        exact hp
      apply mirror_of_flipPair_fixed
      by_contra hn
      exact h.2.2 _ hf _ hp hn (pairDiff_flip p)
    apply Subset.antisymm hs
    intro p hp
    obtain ⟨a, _, rfl⟩ := mem_image.mp hp
    obtain ⟨q, ⟨hq, ha⟩, _⟩ := h.2.1 a
    rwa [← mirror_eq_of_mem (hs hq) ha]
  · rintro rfl
    exact flipMatching_mirror _

end OMA.S_mo_390413

open OMA.S_mo_390413
open scoped Function

theorem OMA.solution : type_of% @OMA.S_mo_390413.main := by
  intro m
  classical
  let S := Finset.univ.filter (IsDistinctDiffPairing (2 * m))
  have hmem (M : RefMatching (2 * m)) : M ∈ S ↔ IsDistinctDiffPairing (2 * m) M := by
    simp [S]
  let f : (↑S : Type) → (↑S : Type) := fun M =>
    ⟨flipMatching M.val, (hmem _).mpr (flipMatching_valid ((hmem _).mp M.property))⟩
  have hf (M : (↑S : Type)) : f (f M) = M :=
    Subtype.ext (flipMatching_involutive M.val)
  let M₀ : (↑S : Type) := ⟨mirrorMatching (2 * m), (hmem _).mpr (mirrorMatching_valid m)⟩
  have hc : Fintype.card f.fixedPoints = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨M₀, Subtype.ext (flipMatching_mirror _)⟩, ?_⟩
    intro M
    apply Subtype.ext
    apply Subtype.ext
    exact (flipMatching_fixed ((hmem _).mp M.val.property)).mp
      (congrArg Subtype.val (Function.mem_fixedPoints_iff.mp M.property))
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hi : f^[2 ^ 1] = id := by
    funext M
    simpa only [pow_one, Function.iterate_succ_apply, Function.iterate_zero_apply, id_eq] using hf M
  have hm := Equiv.Perm.card_fixedPoints_modEq hi
  rw [hc, Fintype.card_coe] at hm
  exact Nat.odd_iff.mpr hm