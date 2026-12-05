import OMAStatements.S_mo_295285

namespace OMAOrbit
open OMA.S_mo_295285 Equiv

abbrev Point := Fin 5

def decode (m : ℕ) : Finset Point := Finset.univ.filter (fun i : Point => m.testBit i.val)

lemma mem_decode (m : ℕ) (i : Point) : i ∈ decode m ↔ m.testBit i.val = true := by
  unfold decode
  exact Finset.mem_filter_univ _

def next (a b : Point → Point) (m : ℕ) : ℕ :=
  Nat.ofBits (fun i : Point => m.testBit i.val || m.testBit (a i).val || m.testBit (b i).val)

def initial (i : Point) : ℕ := 2 ^ i.val

lemma mem_image_perm (a : Perm Point) (s : Finset Point) (i : Point) :
    i ∈ s.image a ↔ a.symm i ∈ s := by
  constructor
  · rintro h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    simpa
  · intro h
    exact Finset.mem_image.mpr ⟨a.symm i, h, a.apply_symm_apply i⟩

lemma decode_next (a b : Perm Point) (m : ℕ) :
    decode (next a.symm b.symm m) = step a b (decode m) := by
  ext i
  simp only [step, Finset.mem_union, mem_image_perm, mem_decode, next,
    Nat.testBit_ofBits_lt _ _ i.isLt, Bool.or_eq_true]

lemma decode_initial (i : Point) : decode (initial i) = {i} := by
  ext j
  simp [mem_decode, initial, Nat.testBit_two_pow, Fin.ext_iff, eq_comm]

lemma decode_iter (a b : Perm Point) (n : ℕ) (m : ℕ) :
    decode ((next a.symm b.symm)^[n] m) = (step a b)^[n] (decode m) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, ih, decode_next]

def fastReach (a b : Perm Point) (i : Point) : ℕ := (next a.symm b.symm)^[4] (initial i)

lemma decode_reach (a b : Perm Point) (i : Point) : decode (fastReach a b i) = reach a b i := by
  rw [fastReach, reach, decode_iter, decode_initial]

lemma fastReach_lt (a b : Perm Point) (i : Point) : fastReach a b i < 2 ^ 5 := by
  unfold fastReach
  rw [Function.iterate_succ_apply']
  exact Nat.ofBits_lt_two_pow _

lemma decode_inj {n m : ℕ} (hn : n < 2 ^ 5) (hm : m < 2 ^ 5) (h : decode n = decode m) : n = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 5
  · have e : (⟨i, hi⟩ : Point) ∈ decode n ↔ (⟨i, hi⟩ : Point) ∈ decode m := by rw [h]
    apply Bool.eq_iff_iff.mpr
    simpa only [mem_decode] using e
  · have hb : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hn.trans_le hb), Nat.testBit_lt_two_pow (hm.trans_le hb)]

def fastOrbits (a b : Perm Point) : ℕ := (Finset.univ.image (fastReach a b)).card

lemma count_orbits (a b : Perm Point) : numOrbits a b = fastOrbits a b := by
  unfold fastOrbits numOrbits
  rw [show reach a b = decode ∘ fastReach a b from funext (fun i => (decode_reach a b i).symm),
    ← Finset.image_image]
  exact Finset.card_image_of_injOn (by
    intro n hn m hm h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show n ∈ Finset.univ.image (fastReach a b) from hn)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (show m ∈ Finset.univ.image (fastReach a b) from hm)
    exact decode_inj (fastReach_lt a b i) (fastReach_lt a b j) h)

def perms : List (Perm Point) := permsOfList (List.finRange 5)

lemma perms_nodup : perms.Nodup := nodup_permsOfList (List.nodup_finRange _)

lemma perms_univ : perms.toFinset = Finset.univ := by
  ext s
  simp [perms, mem_permsOfList_iff]

def tally (p : Perm Point) (k : ℕ) (l : List (Perm Point)) : ℕ :=
  l.countP (fun s => fastOrbits s (s⁻¹ * p) == k)

lemma count_eq (p : Perm Point) (k : ℕ) : factCount p k = tally p k perms := by
  unfold factCount tally
  simp only [count_orbits]
  rw [← perms_univ, perms_nodup.card_eq_countP]
  rfl

def base : List (Perm Point) := permsOfList ([1, 2, 3, 4] : List Point)

def chunk (i : Point) : List (Perm Point) := base.map (fun s => swap 0 i * s)

lemma count_batches (p : Perm Point) (k : ℕ) : tally p k perms =
    tally p k base + (tally p k (chunk 1) + (tally p k (chunk 2) +
      (tally p k (chunk 3) + tally p k (chunk 4)))) := by
  rw [show perms = base ++ (chunk 1 ++ (chunk 2 ++ (chunk 3 ++ chunk 4))) from by
    change permsOfList (List.finRange 5) = _
    rw [show List.finRange 5 = ([0, 1, 2, 3, 4] : List Point) from rfl]
    simp only [permsOfList.eq_2, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl]
  simp only [tally, List.countP_append]

end OMAOrbit

open OMA.S_mo_295285 OMAOrbit

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem OMA.solution : type_of% @OMA.S_mo_295285.main := by
  intro r k
  rw [count_eq, count_batches]
  fin_cases r <;> fin_cases k
  all_goals
    conv_lhs =>
      congr
      · cbv
      · congr
        · cbv
        · congr
          · cbv
          · congr <;> cbv
    cbv
