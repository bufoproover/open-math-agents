import OMAStatements.S_mo_226221

open Function

namespace OMA

section
variable {R : Type*} [CommRing R]

lemma fixedCriterion_map_zero (θ : RingAut R) (P : Ideal R) :
    P.map (θ ^ (0 : ℕ)).toRingHom = P := by
  rw [pow_zero]
  exact Ideal.map_id P

lemma fixedCriterion_map_succ (θ : RingAut R) (P : Ideal R)
    (k : ℕ) : (P.map (θ ^ k).toRingHom).map θ.toRingHom =
      P.map (θ ^ (k + 1)).toRingHom := by
  rw [Ideal.map_map, pow_succ']
  rfl

lemma fixedCriterion_map_injective (θ : RingAut R) :
    Injective (Ideal.map θ.toRingHom : Ideal R → Ideal R) :=
  (Ideal.relIsoOfBijective θ.toRingHom θ.bijective).symm.injective

lemma fixedCriterion_invariantBelow [IsDomain R]
    (θ : RingAut R) (P : Ideal R) (hP : P ≠ ⊥) (n : ℕ) (hn : 0 < n)
    (h : P.map (θ ^ n).toRingHom = P) :
    ∃ J : Ideal R, J ≤ P ∧ J ≠ ⊥ ∧ J.map θ.toRingHom = J := by
  let f : ℕ → Ideal R := fun k => P.map (θ ^ k).toRingHom
  have hzero : f 0 = P := fixedCriterion_map_zero θ P
  have hnon (k : ℕ) : f k ≠ ⊥ := by
    intro hk
    have hbot : (⊥ : Ideal R).map (θ ^ k).toRingHom = ⊥ := Ideal.map_bot
    exact hP (fixedCriterion_map_injective (θ ^ k) (hk.trans hbot.symm))
  have hp (m : ℕ) : (Finset.range m).prod f ≠ ⊥ := by
    induction m with
    | zero => simp [Ideal.one_eq_top]
    | succ m ih =>
      rw [Finset.prod_range_succ]
      exact fun e => (Ideal.mul_eq_bot.mp e).elim ih (hnon m)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  refine ⟨(Finset.range (m + 1)).prod f, ?_, hp _, ?_⟩
  · calc
      (Finset.range (m + 1)).prod f = (Finset.range m).prod (fun k => f (k + 1)) * f 0 :=
        Finset.prod_range_succ' f m
      _ ≤ f 0 := Ideal.mul_le_right
      _ = P := hzero
  · let g : ℕ → Ideal R := fun k => f (k + 1)
    have hend : g m = P := h
    calc
      ((Finset.range (m + 1)).prod f).map θ.toRingHom =
          (Finset.range (m + 1)).prod (fun k => (f k).map θ.toRingHom) :=
        map_prod (Ideal.mapHom θ.toRingHom) f _
      _ = (Finset.range (m + 1)).prod g :=
        Finset.prod_congr rfl (fun k _ => fixedCriterion_map_succ θ P k)
      _ = (Finset.range m).prod g * g m := Finset.prod_range_succ g m
      _ = (Finset.range m).prod g * f 0 := congrArg _ (hend.trans hzero.symm)
      _ = (Finset.range (m + 1)).prod f := (Finset.prod_range_succ' f m).symm

lemma fixedCriterion_periodic [IsNoetherianRing R]
    (θ : RingAut R) (I : Ideal R) (hI : I.map θ.toRingHom = I)
    (P : Ideal R) (hP : P ∈ I.minimalPrimes) :
    ∃ n : ℕ, 0 < n ∧ P.map (θ ^ n).toRingHom = P := by
  have hset : I.minimalPrimes = Ideal.map θ.toRingHom '' I.minimalPrimes := by
    have he := Ideal.minimalPrimes_map_of_surjective (f := θ.toRingHom) θ.surjective I
    have hker : RingHom.ker θ.toRingHom = ⊥ := RingHom.ker_equiv θ
    simpa only [hI, hker, sup_bot_eq] using he
  have hm : Set.MapsTo (Ideal.map θ.toRingHom) I.minimalPrimes I.minimalPrimes := by
    intro Q hQ
    exact (congrArg (fun s : Set (Ideal R) => Q.map θ.toRingHom ∈ s) hset).mpr
      (Set.mem_image_of_mem _ hQ)
  let f : I.minimalPrimes → I.minimalPrimes := fun Q => ⟨Q.1.map θ.toRingHom, hm Q.2⟩
  have hf : Injective f := by
    intro Q Q' e
    apply Subtype.ext
    exact fixedCriterion_map_injective θ (congrArg Subtype.val e)
  let : Finite I.minimalPrimes := (Ideal.finite_minimalPrimes_of_isNoetherianRing R I).to_subtype
  let p : I.minimalPrimes := ⟨P, hP⟩
  have hiter (n : ℕ) : (f^[n] p).val = P.map (θ ^ n).toRingHom := by
    induction n with
    | zero => exact (fixedCriterion_map_zero θ P).symm
    | succ n ih =>
      rw [iterate_succ_apply']
      change ((f^[n] p).val.map θ.toRingHom) = _
      rw [ih, fixedCriterion_map_succ]
  obtain ⟨n, hn, he⟩ := mem_periodicPts.mp (hf.mem_periodicPts p)
  exact ⟨n, hn, (hiter n).symm.trans (congrArg Subtype.val he)⟩

lemma fixedCriterion_of_primes [IsDomain R] [IsNoetherianRing R]
    (θ : RingAut R) (I : Ideal R) (hI : I ≠ ⊥) (hi : I.map θ.toRingHom = I)
    (h : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ →
      (∃ n : ℕ, 0 < n ∧ P.map (θ ^ n).toRingHom = P) →
      ∃ r : R, r ∈ P ∧ r ≠ 0 ∧ θ r = r) :
    ∃ r : R, r ∈ I ∧ r ≠ 0 ∧ θ r = r := by
  classical
  by_contra bad
  let S : Submonoid R :=
    { carrier := {x | x ≠ 0 ∧ θ x = x}
      one_mem' := ⟨one_ne_zero, map_one θ⟩
      mul_mem' := fun ha hb => ⟨mul_ne_zero ha.1 hb.1, by rw [map_mul, ha.2, hb.2]⟩ }
  have hd : Disjoint (I : Set R) (S : Set R) :=
    Set.disjoint_left.mpr (fun _ hx hs => bad ⟨_, hx, hs.1, hs.2⟩)
  obtain ⟨Q, hQ, hIQ, disj⟩ := I.exists_le_prime_disjoint S hd
  let : Q.IsPrime := hQ
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le hIQ
  have hp0 : P ≠ ⊥ := fun e => hI (le_bot_iff.mp (e ▸ hP.1.2))
  obtain ⟨r, hr, h0, hf⟩ := h P hP.1.1 hp0 (fixedCriterion_periodic θ I hi P hP)
  exact Set.disjoint_left.mp disj (hPQ hr) (show r ∈ S from ⟨h0, hf⟩)

end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_226221.main := by
  intro R _ _ _
  constructor
  · intro h θ hθ P _ hP hn
    obtain ⟨n, hn, hp⟩ := hn
    obtain ⟨J, hJP, hJ, hj⟩ := OMA.fixedCriterion_invariantBelow θ P hP n hn hp
    obtain ⟨r, hr, h0, he⟩ := h θ hθ J hJ hj
    exact ⟨r, hJP hr, h0, he⟩
  · intro h θ hθ I hI hi
    exact OMA.fixedCriterion_of_primes θ I hI hi (h θ hθ)
