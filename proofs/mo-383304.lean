import OMAStatements.S_mo_383304

open OMA.S_mo_383304 Filter

lemma OMA.nullSequences_mem_iff_tail {G : Type} [AddCommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] (x : ℕ → ℕ → G) :
    x ∈ nullSequences G ↔ ∀ j, ∃ N : ℕ, ∀ n, N ≤ n → x n j = 0 := by
  change Tendsto x atTop (nhds (0 : ℕ → G)) ↔ _
  rw [tendsto_pi_nhds]
  simp only [Pi.zero_apply, nhds_discrete, tendsto_pure, eventually_atTop]

lemma OMA.finite_support_of_zero_tail {G : Type*} [Zero G] (f : ℕ → G)
    (h : ∃ N : ℕ, ∀ n, N ≤ n → f n = 0) : (Function.support f).Finite := by
  obtain ⟨N, hN⟩ := h
  apply (Finset.range N).finite_toSet.subset
  intro n hn
  change n ∈ Finset.range N
  exact Finset.mem_range.mpr (lt_of_not_ge (fun hle => hn (hN n hle)))

lemma OMA.finsupp_zero_tail {G : Type*} [Zero G] (f : ℕ →₀ G) :
    ∃ N : ℕ, ∀ n, N ≤ n → f n = 0 := by
  refine ⟨f.support.sup id + 1, fun n hn => ?_⟩
  by_contra h
  have hmem : n ∈ f.support := Finsupp.mem_support_iff.mpr h
  have hle : n ≤ f.support.sup id := Finset.le_sup (f := id) hmem
  omega

theorem OMA.solution : type_of% @OMA.S_mo_383304.main := by
  intro G _ _ _
  refine ⟨{
    toFun := fun x j => Finsupp.ofSupportFinite (fun n => x.val n j)
      (OMA.finite_support_of_zero_tail _ ((OMA.nullSequences_mem_iff_tail _).mp x.property j))
    invFun := fun f => ⟨fun n j => f j n,
      (OMA.nullSequences_mem_iff_tail _).mpr (fun j => OMA.finsupp_zero_tail (f j))⟩
    left_inv := ?_
    right_inv := ?_
    map_add' := ?_ }⟩
  · intro x
    apply Subtype.ext
    rfl
  · intro f
    funext j
    apply Finsupp.ext
    intro n
    rfl
  · intro x y
    funext j
    apply Finsupp.ext
    intro n
    rfl