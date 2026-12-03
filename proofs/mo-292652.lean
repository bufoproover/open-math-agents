import OMAStatements.S_mo_292652

open OMA.S_mo_292652 Set Filter Topology

universe u

namespace OMAMin

abbrev K := Equiv.Perm (Fin 3)
abbrev I := ULift.{u} ℕ

instance : TopologicalSpace K := ⊥
instance : DiscreteTopology K := ⟨rfl⟩

def tail : Subgroup (I.{u} → K) where
  carrier := {f | ∃ N : ℕ, ∀ i : I, N ≤ i.down → f i = 1}
  one_mem' := ⟨0, fun _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, fun k hk => by
      change a k * b k = 1
      rw [hm k (le_trans (le_max_left _ _) hk), hn k (le_trans (le_max_right _ _) hk), mul_one]⟩
  inv_mem' := by
    rintro a ⟨m, hm⟩
    exact ⟨m, fun k hk => by change (a k)⁻¹ = 1; rw [hm k hk, inv_one]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem finite_center : ∀ a : K, (∀ b : K, a * b = b * a) → a = 1 := by
  decide

def delta (n : I.{u}) (b : K) : tail.{u} :=
  ⟨fun i => if i = n then b else 1, ⟨n.down+1, fun i hi => if_neg (by rintro rfl; omega)⟩⟩

def ev (n : I.{u}) : tail.{u} →* K where
  toFun f := f.val n
  map_one' := rfl
  map_mul' _ _ := rfl

theorem ker_closed [TopologicalSpace tail.{u}] [T2Space tail.{u}] [SeparatelyContinuousMul tail.{u}]
    (n : I.{u}) : IsClosed {f : tail.{u} | ev n f = 1} := by
  have h (b : K) : IsClosed {f : tail.{u} | f * delta n b = delta n b * f} :=
    isClosed_eq (continuous_mul_const _) (continuous_const_mul _)
  convert isClosed_iInter h using 1
  ext f
  simp only [mem_ofPred_eq, mem_iInter]
  constructor
  · intro hf b
    apply Subtype.ext
    funext i
    change f.val i * (if i = n then b else 1) = (if i = n then b else 1) * f.val i
    by_cases hi : i = n
    · subst i
      change f.val n = 1 at hf
      simp [hf]
    · simp [hi]
  · intro hf
    apply finite_center
    intro b
    have hb := congrArg (ev n) (hf b)
    simpa [show ev n (delta n b) = b from if_pos rfl] using hb

theorem fiber_closed [TopologicalSpace tail.{u}] [T2Space tail.{u}] [SeparatelyContinuousMul tail.{u}]
    (n : I.{u}) (b : K) : IsClosed {f : tail.{u} | ev n f = b} := by
  convert (ker_closed n).preimage (continuous_mul_const ((delta n b)⁻¹)) using 1
  ext f
  simp only [mem_ofPred_eq, mem_preimage, map_mul, map_inv,
    show ev n (delta n b) = b from if_pos rfl, mul_inv_eq_one]

theorem ev_cont [TopologicalSpace tail.{u}] [T2Space tail.{u}] [SeparatelyContinuousMul tail.{u}]
    (n : I.{u}) : Continuous (ev n) := by
  classical
  apply continuous_iff_isClosed.mpr
  intro S _
  convert (S.toFinite.isClosed_biUnion fun b _ => fiber_closed n b) using 1
  ext f
  simp

theorem semi : IsSemiMinimal (inferInstance : TopologicalSpace tail.{u}) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro s hs ht hm
  let : TopologicalSpace tail.{u} := s
  let : T2Space tail.{u} := ht
  let : SeparatelyContinuousMul tail.{u} := hm
  have hc : Continuous (fun x : tail.{u} => x.val) := continuous_pi fun n => ev_cont n
  exact le_antisymm (continuous_iff_le_induced.mp hc) hs

def chop (b : K) (n : ℕ) : I.{u} → K := fun i => if i.down < n then b else 1

theorem not_compact : ¬ CompactSpace tail.{u} := by
  intro h
  let : CompactSpace tail.{u} := h
  let b : K := Equiv.swap 0 1
  have hb : b ≠ 1 := by decide
  let f : tail.{u} → (I.{u} → K) := Subtype.val
  have hc : Continuous f := continuous_subtype_val
  have hr : IsClosed (range f) := (isCompact_range hc).isClosed
  have ht : Tendsto (chop b) atTop (𝓝 (fun _ : I.{u} => b)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (i.down+1)] with n hn
    exact (if_pos (by omega) : chop b n i = b).symm
  have hm : (fun _ : I.{u} => b) ∈ range f := hr.mem_of_tendsto ht (Eventually.of_forall fun n =>
    ⟨⟨chop b n, ⟨n, fun i hi => if_neg (Nat.not_lt.mpr hi)⟩⟩, rfl⟩)
  obtain ⟨⟨g, N, hN⟩, hg⟩ := hm
  exact hb ((congrFun hg ⟨N⟩).symm.trans (hN ⟨N⟩ le_rfl))

end OMAMin

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292652.main) := by
  intro h
  exact OMAMin.not_compact (h.1 _ _ OMAMin.semi)
