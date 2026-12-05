import OMAStatements.S_mo_435674

namespace OMA.S_mo_435674

def omaHShear (k : ℤ) : Point ≃ₗ[ℤ] Point where
  toFun x := (x.1 + k * x.2, x.2)
  invFun x := (x.1 - k * x.2, x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by
    apply Prod.ext
    · simp; ring
    · rfl
  map_smul' r x := by
    apply Prod.ext
    · simp; ring
    · rfl

def omaVShear (k : ℤ) : Point ≃ₗ[ℤ] Point where
  toFun x := (x.1, x.2 + k * x.1)
  invFun x := (x.1, x.2 - k * x.1)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by
    apply Prod.ext
    · rfl
    · simp; ring
  map_smul' r x := by
    apply Prod.ext
    · rfl
    · simp; ring

def omaShear (k : ℤ) : Point ≃ₗ[ℤ] Point := (omaHShear k).trans (omaVShear k)

lemma omaShear_injective {x : Point} (hx : x ≠ 0) :
    Function.Injective (fun k : ℤ => omaShear k x) := by
  intro k l hkl
  by_cases h : x.2 = 0
  · have h1 : x.1 ≠ 0 := by
      intro e
      exact hx (Prod.ext e h)
    have e := congrArg Prod.snd hkl
    change x.2 + k * (x.1 + k * x.2) = x.2 + l * (x.1 + l * x.2) at e
    simp only [h, mul_zero, add_zero, zero_add] at e
    exact mul_right_cancel₀ h1 e
  · have e := congrArg Prod.fst hkl
    change x.1 + k * x.2 = x.1 + l * x.2 at e
    exact mul_right_cancel₀ h (add_left_cancel e)

lemma omaEscape (T : Finset Point) {a p : Point} (ha : a ∈ T) {F : Set Point}
    (hF : F.Finite) (hp : p ∉ F) :
    ∃ P : Finset Point, IsPiece T P ∧ p ∈ P ∧ Disjoint (P : Set Point) F := by
  let bad (x : Point) : Set ℤ := (fun k : ℤ => omaShear k (x - a) + p) ⁻¹' F
  have hbad (x : Point) : (bad x).Finite := by
    by_cases h : x = a
    · subst x
      have he : bad a = ∅ := by ext k; simp [bad, hp]
      rw [he]
      exact Set.finite_empty
    · apply hF.preimage
      exact ((add_left_injective p).comp (omaShear_injective (sub_ne_zero.mpr h))).injOn
  have hB : (⋃ x ∈ (T : Set Point), bad x).Finite :=
    T.finite_toSet.biUnion (fun x _ => hbad x)
  obtain ⟨k, hk⟩ := hB.exists_notMem
  let f (x : Point) := omaShear k x + (p - omaShear k a)
  have hf (x : Point) : f x = omaShear k (x - a) + p := by
    dsimp [f]
    rw [map_sub]
    abel
  refine ⟨T.image f, ⟨omaShear k, p - omaShear k a, rfl⟩, ?_, Set.disjoint_left.mpr ?_⟩
  · apply Finset.mem_image.mpr
    exact ⟨a, ha, by simp [hf]⟩
  · intro y hy hyF
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (show y ∈ T.image f from hy)
    apply hk
    refine Set.mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    change omaShear k (x - a) + p ∈ F
    rwa [← hf]

structure OmaPacking (T : Finset Point) where
  parts : Set (Finset Point)
  finite : parts.Finite
  allowed : ∀ P ∈ parts, IsPiece T P
  unique : ∀ ⦃P Q⦄, P ∈ parts → Q ∈ parts → ∀ ⦃x : Point⦄, x ∈ P → x ∈ Q → P = Q

def OmaPacking.cover {T : Finset Point} (s : OmaPacking T) : Set Point :=
  ⋃ P ∈ s.parts, (P : Set Point)

lemma omaPackingStep {T : Finset Point} {a : Point} (ha : a ∈ T)
    (s : OmaPacking T) (x : Point) :
    ∃ t : OmaPacking T, s.parts ⊆ t.parts ∧ x ∈ t.cover := by
  classical
  by_cases hx : x ∈ s.cover
  · exact ⟨s, fun _ h => h, hx⟩
  have hf : s.cover.Finite := s.finite.biUnion (fun P _ => P.finite_toSet)
  obtain ⟨P, hPT, hxP, hd⟩ := omaEscape T ha hf hx
  let t : OmaPacking T := {
    parts := insert P s.parts
    finite := s.finite.insert P
    allowed := by
      intro Q hQ
      rcases Set.mem_insert_iff.mp hQ with rfl | hQs
      · exact hPT
      · exact s.allowed Q hQs
    unique := by
      intro Q R hQ hR y hyQ hyR
      rcases Set.mem_insert_iff.mp hQ with hQe | hQs <;>
        rcases Set.mem_insert_iff.mp hR with hRe | hRs
      · exact hQe.trans hRe.symm
      · subst Q
        exact (Set.disjoint_left.mp hd hyQ (Set.mem_iUnion₂.mpr ⟨R, hRs, hyR⟩)).elim
      · subst R
        exact (Set.disjoint_left.mp hd hyR (Set.mem_iUnion₂.mpr ⟨Q, hQs, hyQ⟩)).elim
      · exact s.unique hQs hRs hyQ hyR }
  exact ⟨t, fun _ h => Set.mem_insert_of_mem _ h,
    Set.mem_iUnion₂.mpr ⟨P, Set.mem_insert _ _, hxP⟩⟩

lemma omaAllParquettable (T : Finset Point) (hT : T.Nonempty) : Parquettable T := by
  classical
  obtain ⟨a, ha⟩ := hT
  let enum (n : ℕ) : Point := (Encodable.decode n).getD default
  let base : OmaPacking T := ⟨∅, Set.finite_empty, by simp, by
    intro Q R hQ
    exact False.elim hQ⟩
  let seq (n : ℕ) : OmaPacking T :=
    Nat.rec base (fun i s => (omaPackingStep ha s (enum i)).choose) n
  have hm : Monotone (fun n => (seq n).parts) :=
    monotone_nat_of_le_succ (fun n => (omaPackingStep ha (seq n) (enum n)).choose_spec.1)
  refine ⟨⋃ n, (seq n).parts, ?_, ?_⟩
  · intro P hP
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hP
    exact (seq n).allowed P hn
  · intro x
    let i := Encodable.encode x
    have heq : enum i = x :=
      congrArg (fun o : Option Point => o.getD default) (Encodable.encodek x)
    have hc : enum i ∈ (seq (i+1)).cover :=
      (omaPackingStep ha (seq i) (enum i)).choose_spec.2
    rw [heq] at hc
    obtain ⟨P, hP, hxP⟩ := Set.mem_iUnion₂.mp hc
    refine ⟨P, ⟨Set.mem_iUnion.mpr ⟨i+1, hP⟩, hxP⟩, ?_⟩
    rintro Q ⟨hQ, hxQ⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hQ
    exact (seq (max j (i+1))).unique (hm (le_max_left _ _) hj)
      (hm (le_max_right _ _) hP) hxQ hxP

end OMA.S_mo_435674

theorem OMA.solution : type_of% @OMA.S_mo_435674.main := by
  refine ⟨fun _ => true, Computable.const true, ?_⟩
  intro input hInput
  have hT : input.toFinset.Nonempty := by
    cases input with
    | nil => exact (hInput rfl).elim
    | cons a l => exact ⟨a, by simp⟩
  exact ⟨fun _ => OMA.S_mo_435674.omaAllParquettable _ hT, fun _ => rfl⟩