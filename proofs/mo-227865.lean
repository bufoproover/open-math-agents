import OMAStatements.S_mo_227865

open scoped BigOperators

namespace OMA

lemma clearRationalDenominators (n : ℕ) (S : Finset (Fin n → ℚ)) :
    ∃ d : ℕ, 0 < d ∧ ∀ v ∈ S, ∀ i, ∃ z : ℤ, (z : ℝ) = (d : ℝ) * (v i : ℝ) := by
  classical
  let T := S.product (Finset.univ : Finset (Fin n))
  let f : (Fin n → ℚ) × Fin n → ℕ := fun p => (p.1 p.2).den
  refine ⟨∏ p ∈ T, f p, Finset.prod_pos (fun p _ => (p.1 p.2).den_pos), ?_⟩
  intro v hv i
  have hp : (v, i) ∈ T := Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem f hp
  refine ⟨(v i).num * (m : ℤ), ?_⟩
  change (↑((v i).num * (m : ℤ)) : ℝ) = (↑(∏ p ∈ T, f p) : ℝ) * (v i : ℝ)
  change (∏ p ∈ T, f p) = (v i).den * m at hm
  rw [hm, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, Rat.cast_def]
  have hden : ((v i).den : ℝ) ≠ 0 := by exact_mod_cast (v i).den_pos.ne'
  field_simp
  <;> ring

lemma rationalGeneratorsDiscrete (n : ℕ) (S : Finset (Fin n → ℚ)) :
    DiscreteTopology (AddSubgroup.closure
      ((fun v : Fin n → ℚ => fun i => (v i : ℝ)) '' (S : Set (Fin n → ℚ)))) := by
  obtain ⟨d, hd, hv⟩ := clearRationalDenominators n S
  let s := (fun v : Fin n → ℚ => fun i => (v i : ℝ)) '' (S : Set (Fin n → ℚ))
  let G := AddSubgroup.closure s
  have hG (x : Fin n → ℝ) (hx : x ∈ G) : ∀ i, ∃ z : ℤ, (z : ℝ) = (d : ℝ) * x i := by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v, h, rfl⟩ := hx
      exact hv v h
    | zero => intro i; exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      intro i
      obtain ⟨a, ha⟩ := hx i
      obtain ⟨b, hb⟩ := hy i
      exact ⟨a + b, by simp [ha, hb, mul_add]⟩
    | neg x _ hx =>
      intro i
      obtain ⟨a, ha⟩ := hx i
      exact ⟨-a, by simp [ha]⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  change DiscreteTopology G
  apply DiscreteTopology.of_forall_le_norm (r := 1 / (d : ℝ)) (by positivity)
  intro x hx
  by_contra! hn
  apply hx
  apply Subtype.ext
  funext i
  change (x : Fin n → ℝ) i = 0
  obtain ⟨z, hz⟩ := hG x x.property i
  have hi : ‖(x : Fin n → ℝ) i‖ ≤ ‖x‖ := norm_le_pi_norm (x : Fin n → ℝ) i
  have ha : |(x : Fin n → ℝ) i| < 1 / (d : ℝ) := by
    rw [← Real.norm_eq_abs]
    exact hi.trans_lt hn
  have hsmall : |(z : ℝ)| < 1 := by
    rw [hz, abs_mul, abs_of_pos hdR, mul_comm]
    exact (lt_div_iff₀ hdR).mp ha
  have hzsmall : |z| < 1 := by exact_mod_cast hsmall
  have hz0 : z = 0 := by have := abs_lt.mp hzsmall; omega
  rw [hz0, Int.cast_zero] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left hdR.ne'

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_227865.main := by
  refine ⟨?_, OMA.rationalGeneratorsDiscrete⟩
  intro a b h
  exact dense_addSubgroupClosure_pair_iff.mpr h
