import OMAStatements.S_mo_264320

namespace OMA.Gauss
open scoped BigOperators Sym2 Pointwise
open Finset OMA.S_mo_264320

variable {m : ℕ}

lemma vOne (x : ZMod m) : vertexImage 1 x = x := by
  rw [← DihedralGroup.r_zero]
  simp [vertexImage]

lemma vMul (g h : DihedralGroup m) (x : ZMod m) :
    vertexImage (g * h) x = vertexImage g (vertexImage h x) := by
  cases g <;> cases h <;> simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
    DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, vertexImage] <;> ring

def vEquiv (g : DihedralGroup m) : ZMod m ≃ ZMod m where
  toFun := vertexImage g
  invFun := vertexImage g⁻¹
  left_inv x := by rw [← vMul, inv_mul_cancel, vOne]
  right_inv x := by rw [← vMul, mul_inv_cancel, vOne]

instance : MulAction (DihedralGroup m) (Sym2 (ZMod m)) where
  smul g := Sym2.map (vertexImage g)
  one_smul e := by
    change Sym2.map (vertexImage 1) e = e
    simp [vOne]
  mul_smul g h e := by
    change Sym2.map (vertexImage (g * h)) e = Sym2.map (vertexImage g) (Sym2.map (vertexImage h) e)
    rw [Sym2.map_map]
    congr 1
    exact funext (vMul g h)

lemma adjImage (g : DihedralGroup m) (x y : ZMod m) :
    (chordGraph m).Adj (vertexImage g x) (vertexImage g y) ↔ (chordGraph m).Adj x y := by
  cases g with
  | r a => exact SimpleGraph.circulantGraph_adj_translate
  | sr a =>
    simp only [vertexImage, chordGraph, SimpleGraph.circulantGraph_adj, Set.mem_ofPred_eq,
      neg_inj, add_right_cancel_iff]
    rw [show -(x + a) - -(y + a) = y - x by ring,
      show -(y + a) - -(x + a) = x - y by ring, or_comm]

noncomputable def legal [Fintype (ZMod m)] : Finset (Sym2 (ZMod m)) := by
  classical
  letI : Fintype ↥((chordGraph m).edgeSet) := Fintype.ofFinite _
  exact (chordGraph m).edgeFinset

@[simp] lemma legal_pair [Fintype (ZMod m)] (x y : ZMod m) :
    s(x,y) ∈ legal ↔ (chordGraph m).Adj x y := by
  classical
  simp [legal]

lemma legal_smul [Fintype (ZMod m)] (g : DihedralGroup m) (e : Sym2 (ZMod m)) :
    g • e ∈ legal ↔ e ∈ legal := by
  induction e using Sym2.ind with
  | _ x y =>
    change s(vertexImage g x, vertexImage g y) ∈ legal ↔ s(x,y) ∈ legal
    simpa only [legal_pair] using adjImage g x y

section
variable {α : Type*}
def Good (E S : Finset (Sym2 α)) : Prop :=
  S ⊆ E ∧ ∀ x : α, ∃! e : Sym2 α, e ∈ S ∧ x ∈ e

lemma unique_edge_iff (S : Finset (Sym2 α)) (x : α) :
    (∃! e : Sym2 α, e ∈ S ∧ x ∈ e) ↔ ∃! y : α, s(x,y) ∈ S := by
  constructor
  · rintro ⟨e, ⟨he, hx⟩, hu⟩
    refine ⟨Sym2.Mem.other hx, ?_, fun y hy => ?_⟩
    · simpa only [Sym2.other_spec] using he
    · apply Sym2.congr_right.mp
      rw [Sym2.other_spec]
      exact hu _ ⟨hy, Sym2.mem_mk_left _ _⟩
  · rintro ⟨y, hy, hu⟩
    refine ⟨s(x,y), ⟨hy, Sym2.mem_mk_left _ _⟩, fun e ⟨he, hx⟩ => ?_⟩
    rw [← Sym2.other_spec hx]
    congr 1
    apply hu
    simpa only [Sym2.other_spec] using he
end

abbrev Match (m : ℕ) [Fintype (ZMod m)] := { S : Finset (Sym2 (ZMod m)) // Good legal S }

noncomputable def edges [Fintype (ZMod m)] (M : ChordMatching m) : Finset (Sym2 (ZMod m)) :=
  (Set.toFinite M.val.edgeSet).toFinset

@[simp] lemma edges_pair [Fintype (ZMod m)] (M : ChordMatching m) (x y : ZMod m) :
    s(x,y) ∈ edges M ↔ M.val.Adj x y := by
  simp [edges]

noncomputable def originalEquiv [Fintype (ZMod m)] : ChordMatching m ≃ Match m where
  toFun M := ⟨edges M, by
    constructor
    · intro e he
      induction e using Sym2.ind with
      | _ x y => exact (legal_pair x y).2 (M.val.adj_sub ((edges_pair M x y).1 he))
    · intro x
      rw [unique_edge_iff]
      simpa only [edges_pair] using SimpleGraph.Subgraph.isPerfectMatching_iff.mp M.property x⟩
  invFun S := ⟨{
    verts := Set.univ
    Adj := fun x y => s(x,y) ∈ S.val
    adj_sub := fun {x y} h => (legal_pair x y).1 (S.property.1 h)
    edge_vert := fun _ => Set.mem_univ _
    symm := ⟨fun x y h => by rwa [Sym2.eq_swap]⟩ }, by
      rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
      intro x
      exact (unique_edge_iff S.val x).1 (S.property.2 x)⟩
  left_inv M := by
    apply Subtype.ext
    apply SimpleGraph.Subgraph.ext M.property.2.verts_eq_univ.symm
    funext x y
    exact propext (edges_pair M x y)
  right_inv S := by
    apply Subtype.ext
    ext e
    induction e using Sym2.ind with
    | _ x y => exact edges_pair _ x y

lemma pair_smul_mem (g : DihedralGroup m) (S : Finset (Sym2 (ZMod m))) (x y : ZMod m) :
    s(vertexImage g x, vertexImage g y) ∈ g • S ↔ s(x,y) ∈ S := by
  change g • s(x,y) ∈ g • S ↔ s(x,y) ∈ S
  rw [smul_mem_smul_finset_iff]

lemma good_smul [Fintype (ZMod m)] (g : DihedralGroup m) {S : Finset (Sym2 (ZMod m))}
    (hS : Good legal S) : Good legal (g • S) := by
  constructor
  · intro e he
    obtain ⟨f, hf, rfl⟩ := mem_smul_finset.mp he
    exact (legal_smul g f).2 (hS.1 hf)
  · intro x
    obtain ⟨x, rfl⟩ := (vEquiv g).surjective x
    rw [unique_edge_iff]
    apply (vEquiv g).existsUnique_congr_right.mp
    obtain ⟨y, hy, hu⟩ := (unique_edge_iff S x).mp (hS.2 x)
    exact ⟨y, (pair_smul_mem g S x y).2 hy, fun z hz => hu z ((pair_smul_mem g S x z).1 hz)⟩

instance [Fintype (ZMod m)] : MulAction (DihedralGroup m) (Match m) where
  smul g S := ⟨g • S.val, good_smul g S.property⟩
  one_smul S := Subtype.ext (one_smul _ S.val)
  mul_smul g h S := Subtype.ext (mul_smul g h S.val)

lemma same_iff [Fintype (ZMod m)] (M N : ChordMatching m) :
    (∃ g : DihedralGroup m, ∀ x y, M.val.Adj x y ↔ N.val.Adj (vertexImage g x) (vertexImage g y)) ↔
    MulAction.orbitRel (DihedralGroup m) (Match m) (originalEquiv M) (originalEquiv N) := by
  have step (g : DihedralGroup m) :
      (∀ x y, M.val.Adj x y ↔ N.val.Adj (vertexImage g x) (vertexImage g y)) ↔
      g • originalEquiv M = originalEquiv N := by
    constructor
    · intro h
      apply Subtype.ext
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨x, rfl⟩ := (vEquiv g).surjective x
        obtain ⟨y, rfl⟩ := (vEquiv g).surjective y
        change s(vertexImage g x,vertexImage g y) ∈ g • edges M ↔ _ ∈ edges N
        rw [pair_smul_mem, edges_pair, edges_pair]
        exact h x y
    · intro h x y
      have hv := congrArg Subtype.val h
      change g • edges M = edges N at hv
      rw [← edges_pair, ← edges_pair, ← hv, pair_smul_mem]
  change (∃ g, _) ↔ ∃ g : DihedralGroup m, g • originalEquiv N = originalEquiv M
  constructor
  · rintro ⟨g,h⟩
    exact ⟨g⁻¹, by rw [← (step g).1 h, inv_smul_smul]⟩
  · rintro ⟨g,h⟩
    exact ⟨g⁻¹, (step _).2 (by rw [← h, inv_smul_smul])⟩

noncomputable def diagramEquiv [Fintype (ZMod m)] :
    Diagram m ≃ MulAction.orbitRel.Quotient (DihedralGroup m) (Match m) := by
  exact Quot.congr originalEquiv same_iff

section
variable {G α : Type*} [Group G] [Finite G] [MulAction G α] [DecidableEq α]

noncomputable def bundle (g : G) (x : α) : Finset α :=
  (range (orderOf g)).image (fun k : ℕ => g ^ k • x)

noncomputable def bundles (g : G) (E : Finset α) : Finset (Finset α) := E.image (bundle g)

lemma mem_bundle (g : G) (x y : α) : y ∈ bundle g x ↔ ∃ k : ℕ, g ^ k • x = y := by
  simp only [bundle, mem_image, mem_range]
  constructor
  · rintro ⟨k, -, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k % orderOf g, Nat.mod_lt _ (orderOf_pos g), by rwa [pow_mod_orderOf]⟩

lemma bundle_orbit (g : G) (x y : α) : y ∈ bundle g x ↔ y ∈ MulAction.orbit (Subgroup.zpowers g) x := by
  rw [mem_bundle, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨⟨g ^ k, ⟨(k : ℤ), by simp⟩⟩, rfl⟩
  · rintro ⟨⟨b, ⟨i, rfl⟩⟩, h⟩
    have hi : 0 ≤ i % (orderOf g : ℤ) := Int.emod_nonneg _ (by exact_mod_cast (orderOf_pos g).ne')
    refine ⟨(i % (orderOf g : ℤ)).toNat, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg hi, zpow_mod_orderOf]
    exact h

lemma bundle_self (g : G) (x : α) : x ∈ bundle g x :=
  (mem_bundle g x x).2 ⟨0, by simp⟩

lemma bundle_eq (g : G) {x y : α} (h : y ∈ bundle g x) : bundle g y = bundle g x := by
  ext z
  simp only [bundle_orbit] at h ⊢
  rw [MulAction.orbit_eq_iff.mpr h]

lemma bundle_invariant (g : G) (x y : α) : g • y ∈ bundle g x ↔ y ∈ bundle g x := by
  have h : bundle g (g • y) = bundle g y := bundle_eq g ((mem_bundle g y _).2 ⟨1, by simp⟩)
  constructor <;> intro hy
  · rw [← bundle_eq g hy, h]
    exact bundle_self g y
  · rw [← bundle_eq g hy, ← h]
    exact bundle_self g _

lemma bundles_nonempty {g : G} {E O : Finset α} (hO : O ∈ bundles g E) : O.Nonempty := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hO
  exact ⟨x, bundle_self g x⟩

lemma bundles_disj {g : G} {E : Finset α} {O P : Finset α}
    (hO : O ∈ bundles g E) (hP : P ∈ bundles g E) (hne : O ≠ P) : Disjoint O P := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hO
  obtain ⟨y, _, rfl⟩ := mem_image.mp hP
  exact disjoint_left.mpr (fun z hz hz' => hne ((bundle_eq g hz).symm.trans (bundle_eq g hz')))

lemma union_legal {g : G} {E : Finset α} (hE : ∀ e : α, g • e ∈ E ↔ e ∈ E)
    {T : Finset (Finset α)} (hT : T ⊆ bundles g E) : T.biUnion id ⊆ E := by
  intro e he
  obtain ⟨O, hO, heO⟩ := mem_biUnion.mp he
  obtain ⟨x, hx, rfl⟩ := mem_image.mp (hT hO)
  obtain ⟨k, rfl⟩ := (mem_bundle g x e).mp heO
  clear he heO
  induction k with
  | zero => simpa using hx
  | succ k ih => simpa only [pow_succ', mul_smul, hE] using ih

lemma union_fixed {g : G} {E : Finset α} {T : Finset (Finset α)}
    (hT : T ⊆ bundles g E) : g • T.biUnion id = T.biUnion id := by
  ext e
  obtain ⟨e, rfl⟩ : ∃ x : α, g • x = e := ⟨g⁻¹ • e, by simp⟩
  rw [smul_mem_smul_finset_iff]
  simp only [mem_biUnion, id_eq]
  apply exists_congr
  intro O
  apply and_congr_right
  intro hO
  obtain ⟨x, _, rfl⟩ := mem_image.mp (hT hO)
  exact (bundle_invariant g x e).symm

lemma union_left {g : G} {E : Finset α} {T : Finset (Finset α)} (hT : T ⊆ bundles g E) :
    (bundles g E).filter (· ⊆ T.biUnion id) = T := by
  classical
  ext O
  rw [mem_filter]
  constructor
  · rintro ⟨hO, hsub⟩
    obtain ⟨e, he⟩ := bundles_nonempty hO
    obtain ⟨P, hP, heP⟩ := mem_biUnion.mp (hsub he)
    by_cases h : O = P
    · rwa [h]
    · exact (disjoint_left.mp (bundles_disj hO (hT hP) h) he heP).elim
  · intro hO
    exact ⟨hT hO, fun e he => mem_biUnion.mpr ⟨O, hO, he⟩⟩

lemma union_right {g : G} {E S : Finset α} (hS : S ⊆ E) (hf : g • S = S) :
    ((bundles g E).filter (· ⊆ S)).biUnion id = S := by
  classical
  ext e
  constructor
  · rintro he
    obtain ⟨O, hO, heO⟩ := mem_biUnion.mp he
    exact (mem_filter.mp hO).2 heO
  · intro he
    refine mem_biUnion.mpr ⟨bundle g e, mem_filter.mpr ⟨mem_image.mpr ⟨e, hS he, rfl⟩, ?_⟩,
      bundle_self g e⟩
    intro y hy
    obtain ⟨k, rfl⟩ := (mem_bundle g e y).mp hy
    clear hy
    induction k with
    | zero => simpa using he
    | succ k ih => rw [pow_succ', mul_smul, ← hf, smul_mem_smul_finset_iff]; exact ih
end

section
open MvPolynomial
variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def expEdge (e : Sym2 α) : α →₀ ℕ :=
  ∑ v ∈ univ.filter (· ∈ e), Finsupp.single v 1

lemma expEdge_def (e : Sym2 α) : expEdge e = ∑ v ∈ univ.filter (· ∈ e), Finsupp.single v 1 := rfl

noncomputable def targetExp (α : Type*) [Fintype α] : α →₀ ℕ :=
  ∑ v : α, Finsupp.single v 1

lemma expEdge_apply (e : Sym2 α) (x : α) : expEdge e x = if x ∈ e then 1 else 0 := by
  simp [expEdge, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_ite_eq']

lemma target_apply (x : α) : targetExp α x = 1 := by
  simp [targetExp, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_ite_eq']

lemma exp_cover (S : Finset (Sym2 α)) :
    (∑ e ∈ S, expEdge e) = targetExp α ↔ ∀ x : α, ∃! e : Sym2 α, e ∈ S ∧ x ∈ e := by
  rw [Finsupp.ext_iff]
  apply forall_congr'
  intro x
  simp only [Finsupp.finsetSum_apply, expEdge_apply, target_apply, ← sum_filter,
    sum_const, smul_eq_mul, mul_one, card_eq_one_iff_existsUnique, mem_filter]

lemma coeff_count (B : Finset (Finset (Sym2 α))) (hB : ∀ O ∈ B, ∀ P ∈ B, O ≠ P → Disjoint O P) :
    coeff (targetExp α) (∏ O ∈ B, (1 + ∏ e ∈ O,
      ∏ v ∈ univ.filter (· ∈ e), (X v : MvPolynomial α ℕ))) =
      Nat.card { T : Finset (Finset (Sym2 α)) // T ⊆ B ∧ ∀ x : α,
        ∃! e : Sym2 α, e ∈ T.biUnion id ∧ x ∈ e } := by
  classical
  simp only [MvPolynomial.X, ← monomial_sum_one, ← expEdge_def, prod_one_add, coeff_sum, coeff_monomial]
  have h (T : Finset (Finset (Sym2 α))) (hT : T ∈ B.powerset) :
      (∑ O ∈ T, ∑ e ∈ O, expEdge e) = targetExp α ↔
        ∀ x : α, ∃! e : Sym2 α, e ∈ T.biUnion id ∧ x ∈ e := by
    rw [← sum_biUnion, exp_cover]
    · rfl
    · exact fun O hO P hP hne => hB O (mem_powerset.mp hT hO) P (mem_powerset.mp hT hP) hne
  rw [sum_congr rfl (fun T hT => if_congr (h T hT) rfl rfl), ← sum_filter]
  simp only [sum_const, smul_eq_mul, mul_one]
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (by simp [mem_powerset])
end

section
variable [Fintype (ZMod m)] [Finite (DihedralGroup m)]

noncomputable def unionEquiv (g : DihedralGroup m) :
    {T : Finset (Finset (Sym2 (ZMod m))) // T ⊆ bundles g legal ∧ ∀ x : ZMod m,
      ∃! e : Sym2 (ZMod m), e ∈ T.biUnion id ∧ x ∈ e} ≃ MulAction.fixedBy (Match m) g where
  toFun T := ⟨⟨T.val.biUnion id, union_legal (legal_smul g) T.property.1, T.property.2⟩,
    MulAction.mem_fixedBy.mpr (Subtype.ext (union_fixed T.property.1))⟩
  invFun S := by
    have hf := congrArg Subtype.val (MulAction.mem_fixedBy.mp S.property)
    change g • S.val.val = S.val.val at hf
    exact ⟨(bundles g legal).filter (· ⊆ S.val.val), filter_subset _ _,
      by rw [union_right S.val.property.1 hf]; exact S.val.property.2⟩
  left_inv T := Subtype.ext (union_left T.property.1)
  right_inv S := Subtype.ext (Subtype.ext (union_right S.val.property.1
    (congrArg Subtype.val (MulAction.mem_fixedBy.mp S.property))))

lemma fixed_count (g : DihedralGroup m) : fixedMatchingCoeff g = Nat.card (MulAction.fixedBy (Match m) g) := by
  classical
  unfold fixedMatchingCoeff
  have hb : chordOrbits g = bundles g legal := rfl
  rw [hb]
  exact (coeff_count (bundles g legal) (fun _ hO _ hP => bundles_disj hO hP)).trans
    (Nat.card_congr (unionEquiv g))
end

lemma burn {G X : Type*} [Group G] [Fintype G] [MulAction G X] [Finite X] :
    (∑ g : G, Nat.card (MulAction.fixedBy X g)) =
      Nat.card (MulAction.orbitRel.Quotient G X) * Fintype.card G := by
  classical
  letI : ∀ g : G, Fintype (MulAction.fixedBy X g) := fun _ => Fintype.ofFinite _
  letI : Fintype (MulAction.orbitRel.Quotient G X) := Fintype.ofFinite _
  simpa only [Nat.card_eq_fintype_card] using MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X

end OMA.Gauss

open OMA.S_mo_264320 OMA.Gauss
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_264320.main := by
  intro n hn
  letI : NeZero (2 * n) := ⟨by omega⟩
  letI : Fintype (ZMod (2 * n)) :=
    Fintype.ofEquiv (Fin (2 * n)) (ZMod.finEquiv (2 * n)).toEquiv
  letI : Fintype (DihedralGroup (2 * n)) :=
    Fintype.ofEquiv (ZMod (2 * n) ⊕ ZMod (2 * n)) DihedralGroup.equivSum.symm
  have hc : Fintype.card (DihedralGroup (2 * n)) = 4*n := by
    rw [Fintype.card_congr DihedralGroup.equivSum, Fintype.card_sum,
      ← Fintype.card_congr (ZMod.finEquiv (2*n)).toEquiv, Fintype.card_fin]
    omega
  change (Nat.card (Diagram (2*n)) : ℚ) = (↑(∑ g : DihedralGroup (2*n), fixedMatchingCoeff g) : ℚ) / _
  rw [eq_div_iff (by positivity : (4 * (n : ℚ)) ≠ 0)]
  haveI : Finite (Match (2*n)) := inferInstance
  rw [Nat.card_congr (diagramEquiv (m := 2*n)),
    show (∑ g : DihedralGroup (2*n), fixedMatchingCoeff g) =
      ∑ g : DihedralGroup (2*n), Nat.card (MulAction.fixedBy (Match (2*n)) g) from
        Finset.sum_congr rfl (fun g _ => fixed_count g),
    burn, hc]
  push_cast
  rfl
