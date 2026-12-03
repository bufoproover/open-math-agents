import OMAStatements.S_mo_207078

open OMA.S_mo_207078 Filter Set
open scoped Topology Matrix

namespace OMA

lemma mo_taylor {n : ℕ} {f : ℂ → Fin n → ℂ} {x : ℂ}
    (V : Submodule ℂ (Fin n → ℂ)) (hf : AnalyticAt ℂ f x)
    (hj : ∀ k, iteratedDeriv k f x ∈ V) : ∀ᶠ y in 𝓝 x, f y ∈ V := by
  obtain ⟨p, r, h⟩ := hf
  filter_upwards [Metric.eball_mem_nhds x h.r_pos] with y hy
  have hxy : y - x ∈ Metric.eball (0 : ℂ) r := by
    simpa [Metric.mem_eball, edist_dist, dist_eq_norm] using hy
  have hs := h.hasSum_iteratedFDeriv hxy
  rw [add_sub_cancel] at hs
  apply V.closed_of_finiteDimensional.mem_of_tendsto hs
  exact Eventually.of_forall fun s => V.sum_mem fun k _ => by
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
    exact V.smul_mem _ (V.smul_mem _ (hj k))

lemma mo_const {n : ℕ} {F : Filtration n} (hf : HasHolomorphicFrames F)
    (hc : ConnectionLowersBy F 0) (p : ℤ) (z u : UpperHalfPlane) : F z p = F u p := by
  have hl : IsLocallyConstant (fun z => F z p) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro a
    obtain ⟨r, k, s, hr, hsa, hsf⟩ := hf a p
    have ha : (a : ℂ) ∈ Metric.ball (a : ℂ) r := Metric.mem_ball_self hr
    have hjet (j : Fin k) (m : ℕ) : ∀ b : UpperHalfPlane,
        (b : ℂ) ∈ Metric.ball (a : ℂ) r → iteratedDeriv m (s j) (b : ℂ) ∈ F b p := by
      induction m with
      | zero =>
        intro b hb
        rw [iteratedDeriv_zero, ← (hsf b hb).2]
        exact Submodule.subset_span ⟨j, rfl⟩
      | succ m ih =>
        intro b hb
        rw [iteratedDeriv_succ]
        have hba : AnalyticAt ℂ (iteratedDeriv m (s j)) (b : ℂ) := by
          rw [iteratedDeriv_eq_iterate]
          exact AnalyticAt.iterated_deriv (hsa j _ hb) m
        obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball (b : ℂ) hb
        simpa only [sub_zero] using hc b p (iteratedDeriv m (s j))
          hba ⟨δ, hδ, fun c hc' => ih c (hsub hc')⟩
    have hh : ∀ᶠ b in 𝓝 (a : ℂ), ∀ j, s j b ∈ F a p :=
      Filter.eventually_all.2 fun j => mo_taylor (F a p) (hsa j _ ha) (fun m => hjet j m a ha)
    have hcont : Continuous (fun b : UpperHalfPlane => (b : ℂ)) := UpperHalfPlane.continuous_coe
    filter_upwards [hcont.continuousAt hh, hcont.continuousAt (Metric.ball_mem_nhds _ hr)] with b hb hbr
    have hle : F b p ≤ F a p := by
      rw [← (hsf b hbr).2]
      exact Submodule.span_le.2 (Set.range_subset_iff.2 hb)
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [← (hsf b hbr).2, ← (hsf a ha).2, finrank_span_eq_card (hsf b hbr).1,
      finrank_span_eq_card (hsf a ha).1]
  exact hl.apply_eq_of_preconnectedSpace z u

lemma mo_fiber {n : ℕ} {w : ℤ} {Q A : Matrix (Fin n) (Fin n) ℤ}
    (G : ℤ → Submodule ℂ (Fin n → ℂ)) (hg : IsPolarizedHodgeFiltration w Q G)
    (hq : A.transpose * Q * A = Q)
    (hp : ∀ p, (G p).map (Matrix.toLin' (complexMatrix A)) = G p)
    (hn : IsNilpotent (complexMatrix A - 1)) : A = 1 := by
  classical
  let e := Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)
  let L := e (complexMatrix A)
  let N := L - 1
  let B := Matrix.toBilin' (complexMatrix Q)
  have hpres (p : ℤ) {x : Fin n → ℂ} (hx : x ∈ G p) : L x ∈ G p := by
    rw [← hp p]
    exact Submodule.mem_map_of_mem hx
  have hstar (x : Fin n → ℂ) : star (L x) = L (star x) := by
    ext i
    change star ((complexMatrix A).mulVec x i) = (complexMatrix A).mulVec (star x) i
    simp [Matrix.mulVec, dotProduct, complexMatrix, star_sum, star_mul, mul_comm]
  have hqc : (complexMatrix A).transpose * complexMatrix Q * complexMatrix A = complexMatrix Q := by
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => (Int.castRingHom ℂ).mapMatrix M) hq
    rw [map_mul, map_mul] at hh
    exact hh
  have hB (x y : Fin n → ℂ) : B (L x) (L y) = B x y := by
    change Matrix.toBilin' (complexMatrix Q) ((complexMatrix A).mulVec x)
      ((complexMatrix A).mulVec y) = _
    simp only [B, Matrix.toBilin'_apply']
    rw [← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hqc, ← Matrix.dotProduct_mulVec]
  have hN (x : Fin n → ℂ) : N x = L x - x := rfl
  have hNpres (p : ℤ) {x : Fin n → ℂ} (hx : x ∈ G p) : N x ∈ G p := by
    rw [hN]
    exact (G p).sub_mem (hpres p hx) hx
  have hNstar (x : Fin n → ℂ) : star (N x) = N (star x) := by
    rw [hN, hN, star_sub, hstar]
  obtain ⟨hm, ⟨a, b, ha, hb⟩, hcomp, _, hpos⟩ := hg
  have pure_zero (p : ℤ) (k : ℕ) (x : Fin n → ℂ) (hx : x ∈ G p)
      (hs : star x ∈ G (w - p)) (hk : (N ^ k) x = 0) : N x = 0 := by
    induction k generalizing x with
    | zero =>
      have : x = 0 := by simpa using hk
      simp [this]
    | succ k ih =>
      have hn1 := hNpres p hx
      have hn2 : star (N x) ∈ G (w - p) := by rw [hNstar]; exact hNpres _ hs
      have hfix : N (N x) = 0 := ih (N x) hn1 hn2 (by simpa only [pow_succ, Module.End.mul_apply] using hk)
      have hfix' : L (star (N x)) = star (N x) := by
        have hfix'' : L (N x) = N x := sub_eq_zero.mp ((hN (N x)).symm.trans hfix)
        rw [← hstar, hfix'']
      have heq := hB x (star (N x))
      rw [hfix'] at heq
      have hz : B (N x) (star (N x)) = 0 := by
        nth_rw 1 [hN]
        rw [map_sub, LinearMap.sub_apply, heq, sub_self]
      by_contra hne
      have h := hpos p (N x) hn1 hn2 hne
      change 0 < (Complex.I ^ (p - (w - p)) * B (N x) (star (N x))).re at h
      simp [hz] at h
  have hnil : IsNilpotent N := by
    obtain ⟨k, hk⟩ := hn
    refine ⟨k, ?_⟩
    simpa only [map_pow, map_sub, map_one, map_zero, N, L] using congrArg e hk
  have hpure (p : ℤ) (x : Fin n → ℂ) (hx : x ∈ G p) (hs : star x ∈ G (w - p)) : N x = 0 := by
    obtain ⟨k, hk⟩ := hnil
    exact pure_zero p k x hx hs (by rw [hk]; rfl)
  have hstep (p : ℤ) (ih : G (p + 1) ≤ LinearMap.ker N) : G p ≤ LinearMap.ker N := by
    intro x hx
    have hc := (hcomp (p + 1)).sup_eq_top
    have hx' : x ∈ G (p + 1) ⊔ ((G (w - (p + 1) + 1)).comap
        (starLinearEquiv ℂ : (Fin n → ℂ) ≃ₛₗ[starRingEnd ℂ] (Fin n → ℂ)).toLinearMap) := by
      rw [hc]
      trivial
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx'
    have hv' : star v ∈ G (w - p) := by
      change star v ∈ G (w - (p + 1) + 1) at hv
      convert hv using 2 <;> omega
    have hvp : v ∈ G p := by
      have hvu := (G p).sub_mem hx (hm (show p ≤ p + 1 by omega) hu)
      rwa [← huv, add_sub_cancel_left] at hvu
    have hu0 := ih hu
    have hv0 := hpure p v hvp hv'
    change N x = 0
    rw [← huv, map_add, LinearMap.mem_ker.mp hu0, hv0, add_zero]
  have hall (k : ℕ) : G (b - k) ≤ LinearMap.ker N := by
    induction k with
    | zero => simp [hb]
    | succ k ih =>
      apply hstep
      convert ih using 2 <;> omega
  have hevery : ⊤ ≤ LinearMap.ker N := by
    rw [← ha]
    exact (hm (show b - ((b - a).toNat : ℤ) ≤ a by omega)).trans (hall (b - a).toNat)
  have hzero : N = 0 := by
    apply LinearMap.ext
    intro x
    exact LinearMap.mem_ker.mp (hevery (Submodule.mem_top (x := x)))
  have hA : complexMatrix A = 1 := e.injective (by simpa only [map_one] using sub_eq_zero.mp hzero)
  ext i j
  have hij := congrFun (congrFun hA i) j
  by_cases h : i = j
  · subst j
    simpa [complexMatrix, Matrix.one_apply] using hij
  · simpa [complexMatrix, Matrix.one_apply, h] using hij

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_207078.main := by
  intro n w T Q F h hc hn
  obtain ⟨_, _, hq, he, hg, hf, _⟩ := h
  let z : UpperHalfPlane := ⟨Complex.I, by simp⟩
  have ha : T.val = 1 := OMA.mo_fiber (F z) (hg z) hq (fun p => by
    rw [OMA.mo_const hf hc p z (deckShift z)]
    rw [← OMA.mo_const hf hc p z (deckShift z)]
    simpa only [OMA.mo_const hf hc p (deckShift z) z] using he z p) hn
  exact Units.ext ha
