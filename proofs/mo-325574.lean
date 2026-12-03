import OMAStatements.S_mo_325574

namespace OMA.Mo325574Counterexample

open OMA.S_mo_325574
universe u v

abbrev A := ULift.{v} (Multiplicative ℤ)
abbrev B := ULift.{u} (Multiplicative ℚ)
abbrev Gs : PNat → Type v := fun _ => A

lemma left_iso (n : PNat) (a : Gs.{v} n) : Isometry (fun x : Gs.{v} n => a * x) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  change dist (a.down.toAdd + x.down.toAdd) (a.down.toAdd + y.down.toAdd) =
    dist x.down.toAdd y.down.toAdd
  simp

lemma right_iso (n : PNat) (a : Gs.{v} n) : Isometry (fun x : Gs.{v} n => x * a) := by
  simpa [mul_comm] using left_iso n a

lemma close_eq {x y : A.{v}} (h : dist x y < 1) : x = y := by
  by_contra hxy
  have h' : x.down.toAdd ≠ y.down.toAdd := fun hh => hxy (ULift.ext _ _ hh)
  exact (not_le_of_gt h) (Int.pairwise_one_le_dist h')

lemma stable : UniformlyStable Gs.{v} B.{u} := by
  intro φ hφ
  obtain ⟨K, hK⟩ := hφ 1 zero_lt_one
  let ψ : ∀ n : PNat, B.{u} →* Gs.{v} n := fun n =>
    if h : K ≤ n then MonoidHom.mk' (φ n) (fun x y => close_eq (hK n h x y)) else 1
  refine ⟨ψ, fun ε hε => ⟨K, fun n hn x => ?_⟩⟩
  simpa [ψ, dif_pos hn] using hε

abbrev H := vanishingSubgroup Gs.{v}
abbrev Q := (∀ n : PNat, Gs.{v} n) ⧸ H.{v}
abbrev q : (∀ n : PNat, Gs.{v} n) →* Q.{v} := QuotientGroup.mk' H.{v}

def eventuallyOne : Subgroup (∀ n : PNat, Gs.{v} n) where
  carrier := {s | ∃ K : PNat, ∀ n ≥ K, s n = 1}
  one_mem' := ⟨1, fun _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨K, hK⟩ ⟨J, hJ⟩
    refine ⟨max K J, fun n hn => ?_⟩
    change a n * b n = 1
    rw [hK n ((le_max_left K J).trans hn), hJ n ((le_max_right K J).trans hn), mul_one]
  inv_mem' := by
    rintro a ⟨K, hK⟩
    refine ⟨K, fun n hn => ?_⟩
    change (a n)⁻¹ = 1
    rw [hK n hn, inv_one]

lemma mem_vanish (s : ∀ n : PNat, Gs.{v} n) : s ∈ H.{v} ↔ ∃ K : PNat, ∀ n ≥ K, s n = 1 := by
  constructor
  · intro hs
    apply (Subgroup.normalClosure_le_normal (N := eventuallyOne.{v}) ?_) hs
    intro t ht
    change ∀ ε : ℝ, 0 < ε → ∃ K : PNat, ∀ n ≥ K, dist (t n) 1 < ε at ht
    obtain ⟨K, hK⟩ := ht 1 zero_lt_one
    exact ⟨K, fun n hn => close_eq (hK n hn)⟩
  · rintro ⟨K, hK⟩
    apply Subgroup.subset_normalClosure
    intro ε hε
    exact ⟨K, fun n hn => by simpa [hK n hn] using hε⟩

def reps (x : B.{u}) (n : PNat) : Gs.{v} n :=
  ULift.up (Multiplicative.ofAdd ⌊((n : ℕ).factorial : ℚ) * x.down.toAdd⌋)

lemma rat_event (r : ℚ) (n : ℕ) (h : r.den ≤ n) :
    ∃ z : ℤ, (n.factorial : ℚ) * r = z := by
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (Rat.pos r) h
  refine ⟨(k : ℤ) * r.num, ?_⟩
  rw [hk, Nat.cast_mul, mul_comm (r.den : ℚ) (k : ℚ), mul_assoc, Rat.den_mul_eq_num]
  push_cast
  rfl

lemma reps_mul (x y : B.{u}) : q.{v} (reps x * reps y) = q.{v} (reps (x * y)) := by
  apply (QuotientGroup.mk'_eq_mk' H.{v}).2
  refine ⟨(reps x * reps y)⁻¹ * reps (x * y), (mem_vanish _).2 ?_, ?_⟩
  · let a := x.down.toAdd
    let b := y.down.toAdd
    refine ⟨⟨max a.den b.den, (Rat.pos a).trans_le (le_max_left _ _)⟩, fun n hn => ?_⟩
    have hn' : max a.den b.den ≤ (n : ℕ) := hn
    obtain ⟨i, hi⟩ := rat_event a n ((le_max_left _ _).trans hn')
    obtain ⟨j, hj⟩ := rat_event b n ((le_max_right _ _).trans hn')
    have hmul : (reps (x * y) n : Gs.{v} n) = reps x n * reps y n := by
      apply ULift.ext
      change ⌊((n : ℕ).factorial : ℚ) * (a + b)⌋ =
        ⌊((n : ℕ).factorial : ℚ) * a⌋ + ⌊((n : ℕ).factorial : ℚ) * b⌋
      simp only [mul_add, hi, hj, ← Int.cast_add, Int.floor_intCast]
    change (reps x n * reps y n)⁻¹ * reps (x * y) n = 1
    rw [hmul, inv_mul_cancel]
  · rw [← mul_assoc, mul_inv_cancel, one_mul]

def bad : B.{u} →* Q.{v} := MonoidHom.mk' (fun x => q (reps x)) (fun x y =>
  (reps_mul x y).symm.trans (map_mul q _ _))

abbrev witness : B.{u} := ULift.up (Multiplicative.ofAdd (1 : ℚ))

lemma bad_ne : bad.{u, v} witness ≠ 1 := by
  intro hb
  change q (reps witness) = 1 at hb
  have hm := (QuotientGroup.eq_one_iff (N := H.{v}) (reps (witness : B.{u}))).1 hb
  obtain ⟨K, hK⟩ := (mem_vanish _).1 hm
  have hz := congrArg (fun x : Gs.{v} K => x.down.toAdd) (hK K le_rfl)
  change ⌊((K : ℕ).factorial : ℚ) * 1⌋ = 0 at hz
  rw [mul_one, ← Int.cast_natCast, Int.floor_intCast] at hz
  exact (Nat.factorial_ne_zero _) (by exact_mod_cast hz)

lemma hom_zero (f : B.{u} →* A.{v}) (x : B.{u}) : f x = 1 := by
  let g : ℚ →+ ℤ := {
    toFun := fun r => (f (ULift.up (Multiplicative.ofAdd r))).down.toAdd
    map_zero' := congrArg (fun y : A.{v} => y.down.toAdd) (map_one f)
    map_add' := fun r s => congrArg (fun y : A.{v} => y.down.toAdd)
      (map_mul f (ULift.up (Multiplicative.ofAdd r)) (ULift.up (Multiplicative.ofAdd s))) }
  let r := x.down.toAdd
  apply ULift.ext
  change g r = 0
  by_contra h
  let m : ℤ := 2 * g r
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by dsimp [m]; omega)
  have he : m • (r / (m : ℚ)) = r := by
    rw [zsmul_eq_mul]
    field_simp
  have hh := map_zsmul g m (r / (m : ℚ))
  rw [he, zsmul_eq_mul] at hh
  have hh' : g r * 1 = g r * (2 * g (r / (m : ℚ))) := calc
    _ = g r := mul_one _
    _ = m * g (r / (m : ℚ)) := hh
    _ = _ := by dsimp only [m]; ring
  have := mul_left_cancel₀ h hh'
  omega

end OMA.Mo325574Counterexample

open OMA.Mo325574Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325574.main) := by
  intro h
  have liftAll := (h _ _ left_iso right_iso).mp stable
  let ev : (PNat → B) →* B := Pi.evalMonoidHom (fun _ : PNat => B) 1
  obtain ⟨L, hL⟩ := liftAll (bad.comp ev)
  let c : B →* (PNat → B) := MonoidHom.mk' (fun x _ => x) (fun _ _ => rfl)
  have hLw := DFunLike.congr_fun hL (c witness)
  apply bad_ne
  change q (L (c witness)) = bad witness at hLw
  rw [← hLw]
  have hz : L (c witness) = 1 := by
    funext n
    exact hom_zero ((Pi.evalMonoidHom _ n).comp (L.comp c)) witness
  rw [hz, map_one]
