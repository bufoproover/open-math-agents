import OMAStatements.S_mo_231789

open MvPolynomial
open OMA.S_mo_231789

namespace OMA.MO231789

variable {K : Type*} [Field K] {ι κ : Type*}

lemma hom_divide {q p : MvPolynomial ι K} {d : ℕ} (hq : q.IsHomogeneous 2)
    (hp : p.IsHomogeneous d) (hp0 : p ≠ 0) (hdvd : q ∣ p) :
    ∃ j, 2 + j = d ∧ ∃ g : MvPolynomial ι K, g.IsHomogeneous j ∧ p = q * g := by
  classical
  obtain ⟨g, hg⟩ := hdvd
  have h := congrArg (homogeneousComponent (σ := ι) (R := K) d) hg
  rw [homogeneousComponent_eq_self hp] at h
  have hs : p = ∑ i ∈ Finset.range (g.totalDegree + 1),
      homogeneousComponent d (q * homogeneousComponent i g) := by
    calc
      p = homogeneousComponent d (q * g) := h
      _ = homogeneousComponent d (q * ∑ i ∈ Finset.range (g.totalDegree + 1),
              homogeneousComponent i g) := by rw [sum_homogeneousComponent]
      _ = _ := by rw [Finset.mul_sum, map_sum]
  have ht (i : ℕ) : homogeneousComponent d (q * homogeneousComponent i g) =
      if d = 2 + i then q * homogeneousComponent i g else 0 :=
    homogeneousComponent_of_mem (hq.mul (homogeneousComponent_isHomogeneous i g))
  simp only [ht] at hs
  have hd : 2 ≤ d := by
    by_contra! hh
    apply hp0
    rw [hs]
    exact Finset.sum_eq_zero (fun i _ => if_neg (by omega))
  refine ⟨d - 2, by omega, homogeneousComponent (d - 2) g,
    homogeneousComponent_isHomogeneous _ _, ?_⟩
  rw [hs, Finset.sum_eq_single (d - 2)]
  · rw [if_pos (by omega)]
  · intro b _ hb
    exact if_neg (by omega)
  · intro hn
    have hh : g.totalDegree < d - 2 := by
      simp only [Finset.mem_range] at hn
      omega
    simp [homogeneousComponent_eq_zero _ _ hh]

lemma dvd_of_vanish [Finite ι] [IsAlgClosed K] {q p : MvPolynomial ι K}
    (hq : Prime q) (hv : ∀ x : ι → K, eval x q = 0 → eval x p = 0) : q ∣ p := by
  let I : Ideal (MvPolynomial ι K) := Ideal.span {q}
  let : I.IsPrime := Ideal.span_singleton_prime hq.ne_zero |>.2 hq
  have hp : p ∈ vanishingIdeal K (zeroLocus K I) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    have hq' : aeval x q = 0 := hx q (Ideal.subset_span (Set.mem_singleton q))
    exact hv x hq'
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at hp
  exact Ideal.mem_span_singleton.mp hp

lemma line_cancel [Infinite K] (q p : MvPolynomial ι K) (v w : ι → K)
    (hw : eval w q ≠ 0) (h : ∀ t : K, eval (v + t • (w - v)) (q * p) = 0) :
    eval v p = 0 := by
  let A := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : ι => Polynomial.C (v i) + Polynomial.X * Polynomial.C (w i - v i))
  have he (t : K) (f : MvPolynomial ι K) :
      Polynomial.eval t (A f) = eval (v + t • (w - v)) f := by
    change Polynomial.evalRingHom t (eval₂ Polynomial.C _ f) = _
    rw [eval₂_comp_left]
    have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
      ext c
      simp
    rw [hc]
    congr 1
    funext i
    simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hz : A (q * p) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    convert (Set.infinite_univ : (Set.univ : Set K).Infinite) using 1
    ext t
    exact ⟨fun _ => Set.mem_univ _, fun _ => (he t (q * p)).trans (h t)⟩
  have hn : A q ≠ 0 := by
    intro hh
    apply hw
    have ho := he 1 q
    simpa [hh] using ho.symm
  have hp : A p = 0 := (mul_eq_zero.mp ((map_mul A q p).symm.trans hz)).resolve_left hn
  simpa [hp] using (he 0 p).symm

lemma vanishing_descent [Finite ι] [IsAlgClosed K] (i : ι)
    (W : Set (ι → K)) {q : MvPolynomial ι K} (hq : q.IsHomogeneous 2) (hprime : Prime q)
    (hl : ∀ x ∈ W, ∃ y, eval y q ≠ 0 ∧ ∀ t : K, x + t • (y - x) ∈ W)
    (hc : ∀ (p : MvPolynomial ι K) (d : ℕ), p.IsHomogeneous d →
      (∀ x ∈ W, eval x p = 0) → ∀ x : ι → K, x ≠ 0 → eval x q = 0 → eval x p = 0)
    (p : MvPolynomial ι K) (d : ℕ) (hp : p.IsHomogeneous d)
    (hw : ∀ x ∈ W, eval x p = 0) : p = 0 := by
  induction d using Nat.strong_induction_on generalizing p with
  | h d ih =>
    by_contra hp0
    have hdiv : q ∣ X i * p := by
      apply dvd_of_vanish hprime
      intro x hxq
      by_cases hx : x = 0
      · subst x
        simp
      · rw [eval_mul, hc p d hp hw x hx hxq, mul_zero]
    have hnot : ¬ q ∣ X i := by
      intro hd
      obtain ⟨j, hj, _⟩ := hom_divide hq (isHomogeneous_X K i) (X_ne_zero i) hd
      omega
    obtain ⟨j, hj, g, hg, he⟩ := hom_divide hq hp hp0 ((hprime.dvd_mul.mp hdiv).resolve_left hnot)
    have hgW : ∀ x ∈ W, eval x g = 0 := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hl x hx
      apply line_cancel q g x y hy
      intro t
      rw [← he]
      exact hw _ (hxy t)
    have hz := ih j (by omega) g hg hgW
    exact hp0 (by rw [he, hz, mul_zero])

noncomputable def substLin [Fintype ι] (a : (ι → K) →ₗ[K] (κ → K)) :
    MvPolynomial κ K →ₐ[K] MvPolynomial ι K := by
  classical
  exact aeval (fun j : κ => ∑ i : ι, C (a (Pi.single i 1) j) * X i)

lemma eval_substLin [Fintype ι] (a : (ι → K) →ₗ[K] (κ → K))
    (x : ι → K) (p : MvPolynomial κ K) : eval x (substLin a p) = eval (a x) p := by
  classical
  change eval x (eval₂ (algebraMap K (MvPolynomial ι K)) _ p) = _
  rw [eval₂_comp_left]
  have hc : (eval x).comp (algebraMap K (MvPolynomial ι K)) = RingHom.id K := by
    ext c
    exact eval_C _
  rw [hc]
  congr 1
  funext j
  simp only [Function.comp_apply, map_sum, map_mul, eval_C, eval_X]
  have hx : (∑ i : ι, x i • Pi.single i (1 : K)) = x := by
    ext i
    simp [Pi.single_apply, Pi.smul_apply]
  conv_rhs => rw [← hx, map_sum]
  simp [mul_comm, Pi.smul_apply]

lemma hom_substLin [Fintype ι] (a : (ι → K) →ₗ[K] (κ → K))
    {p : MvPolynomial κ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    (substLin a p).IsHomogeneous d := by
  unfold substLin
  simpa only [one_mul] using hp.aeval _ (fun j => IsHomogeneous.sum _ _ 1
    (fun i _ => isHomogeneous_C_mul_X _ _))

lemma rep_mem (M : Submodule K (ι → K)) (p : Projectivization K (ι → K)) :
    p ∈ M.projectivization.carrier ↔ p.rep ∈ M := by
  have h := M.mk_mem_projectivization_iff p.rep_nonzero
  rw [Projectivization.mk_rep] at h
  exact h

lemma scale_eval {f : MvPolynomial ι K} {d : ℕ} (hf : f.IsHomogeneous d)
    (c : K) (v : ι → K) : eval (c • v) f = c ^ d * eval v f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hdeg := hf.degree_eq_sum_deg_support hs
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hdeg]
  ring

lemma eval_mk_iff {f : MvPolynomial ι K} {d : ℕ} (hf : f.IsHomogeneous d)
    (v : ι → K) (hv : v ≠ 0) : eval (Projectivization.mk K v hv).rep f = 0 ↔ eval v f = 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  change (c : K) • v = _ at hc
  rw [← hc, scale_eval hf, mul_eq_zero]
  simp [c.ne_zero]

end OMA.MO231789

open OMA.MO231789

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_231789.main := by
  classical
  intro K _ _ N L e q hq hqi S hS
  dsimp only
  intro _ hU
  let ι := Fin (Module.finrank K L)
  let κ := Fin (N + 1)
  letI : TopologicalSpace (Projectivization K (κ → K)) := projectiveZariski K κ
  let Q : Set (Projectivization K (κ → K)) := {p | ∃ h : p.rep ∈ L, eval (e ⟨p.rep, h⟩) q = 0}
  obtain ⟨U, _, hD, hLines⟩ := hU
  intro r hr f hf
  obtain ⟨d, hd⟩ := hS f hf
  let a : (ι → K) →ₗ[K] (κ → K) := L.subtype.comp e.symm.toLinearMap
  obtain ⟨b, hb⟩ := e.toLinearMap.exists_extend
  have hb' (v : κ → K) (hv : v ∈ L) : b v = e ⟨v, hv⟩ :=
    LinearMap.congr_fun hb ⟨v, hv⟩
  have ha (v : κ → K) (hv : v ∈ L) : a (e ⟨v, hv⟩) = v := by simp [a]
  have hab (x : ι → K) : b (a x) = x := by
    change b (e.symm x : κ → K) = x
    rw [hb' _ (e.symm x).property, LinearEquiv.apply_symm_apply]
  have ha0 (x : ι → K) (hx : x ≠ 0) : a x ≠ 0 := by
    intro hz
    apply hx
    rw [← hab x, hz, map_zero]
  let W : Set (ι → K) := {x | ∃ M : Submodule K (κ → K), M ≤ L ∧
    ¬ M.projectivization.carrier ⊆ Q ∧ M.projectivization.carrier ⊆ projectiveZeroLocus S ∧ a x ∈ M}
  have hW (x : ι → K) (hx : x ∈ W) :
      ∃ y, eval y q ≠ 0 ∧ ∀ t : K, x + t • (y - x) ∈ W := by
    obtain ⟨M, hML, hMQ, hMX, hxM⟩ := hx
    obtain ⟨p, hpM, hpQ⟩ := Set.not_subset.mp hMQ
    have hpM' := (rep_mem M p).1 hpM
    have hpL := hML hpM'
    let y := e ⟨p.rep, hpL⟩
    refine ⟨y, fun hz => hpQ ⟨hpL, hz⟩, ?_⟩
    intro t
    have hyM : a y ∈ M := by simpa only [y, ha] using hpM'
    refine ⟨M, hML, hMQ, hMX, ?_⟩
    rw [map_add, map_smul, map_sub]
    exact M.add_mem hxM (M.smul_mem t (M.sub_mem hyM hxM))
  have hF (x : ι → K) (hx : x ∈ W) : eval x (substLin a f) = 0 := by
    rw [eval_substLin]
    obtain ⟨M, _, hMQ, hMX, hxM⟩ := hx
    have hz (z : κ → K) (hzM : z ∈ M) (hz0 : z ≠ 0) : eval z f = 0 :=
      (eval_mk_iff hd z hz0).1 (hMX ((M.mk_mem_projectivization_iff hz0).2 hzM) f hf)
    by_cases h0 : a x = 0
    · obtain ⟨p, hpM, _⟩ := Set.not_subset.mp hMQ
      have hp := hz p.rep ((rep_mem M p).1 hpM) p.rep_nonzero
      rw [h0, ← zero_smul K p.rep, scale_eval hd, hp, mul_zero]
    · exact hz _ hxM h0
  have hCover (p : MvPolynomial ι K) (n : ℕ) (hn : p.IsHomogeneous n)
      (hp : ∀ x ∈ W, eval x p = 0) : ∀ x : ι → K, x ≠ 0 → eval x q = 0 → eval x p = 0 := by
    let g := substLin b p
    have hg := hom_substLin b hn
    have hcl : IsClosed (projectiveZeroLocus ({g} : Set (MvPolynomial κ K))) := by
      apply isOpen_compl_iff.mp
      exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨g, ⟨n, hg⟩, rfl⟩
    have hU' : U ⊆ Subtype.val ⁻¹' projectiveZeroLocus {g} := by
      intro s hs
      obtain ⟨hsl, _⟩ := s.property
      obtain ⟨M, _, hML, hsM, hMQ, hMX⟩ := hLines s hs
      have hxW : e ⟨s.val.rep, hsl⟩ ∈ W :=
        ⟨M, hML, hMQ, hMX, by rw [ha]; exact (rep_mem M s.val).1 hsM⟩
      intro g' hg'
      rw [Set.mem_singleton_iff.mp hg']
      change eval s.val.rep (substLin b p) = 0
      rw [eval_substLin, hb' _ hsl]
      exact hp _ hxW
    have hcl' : IsClosed (Subtype.val ⁻¹' projectiveZeroLocus {g} : Set ↥Q) :=
      hcl.preimage continuous_subtype_val
    have hAll (s : ↥Q) : s.val ∈ projectiveZeroLocus {g} :=
      closure_minimal hU' hcl' (hD s)
    intro x hx hqx
    let s := Projectivization.mk K (a x) (ha0 x hx)
    have hsQ : s ∈ Q := by
      have hLx : a x ∈ L := (e.symm x).property
      have hqsub : eval (a x) (substLin b q) = 0 := by rwa [eval_substLin, hab]
      have hrep : eval s.rep (substLin b q) = 0 :=
        (eval_mk_iff (hom_substLin b hq) (a x) (ha0 x hx)).2 hqsub
      have hLrep : s.rep ∈ L := (rep_mem L s).1 ((L.mk_mem_projectivization_iff (ha0 x hx)).2 hLx)
      exact ⟨hLrep, by simpa only [eval_substLin, hb' _ hLrep] using hrep⟩
    have hsv := hAll ⟨s, hsQ⟩ g (Set.mem_singleton g)
    have h := (eval_mk_iff hg (a x) (ha0 x hx)).1 hsv
    simpa only [eval_substLin, hab] using h
  have hrL := (rep_mem L r).1 hr
  let x := e ⟨r.rep, hrL⟩
  have hnx : x ≠ 0 := by
    intro hx
    apply r.rep_nonzero
    rw [← ha r.rep hrL]
    change a x = 0
    rw [hx, map_zero]
  have hi : ∃ i, x i ≠ 0 := by
    by_contra! hh
    exact hnx (funext hh)
  obtain ⟨i, _⟩ := hi
  have hzero := vanishing_descent i W hq hqi.prime hW hCover (substLin a f) d (hom_substLin a hd) hF
  have hv : eval x (substLin a f) = 0 := by rw [hzero, map_zero]
  rw [eval_substLin, show a x = r.rep from ha r.rep hrL] at hv
  exact hv
