import OMAStatements.S_mo_467765

namespace OMA.M467765

open Set TopologicalSpace
open OMA.S_mo_467765

universe u

abbrev I := ULift.{u} ℝ

inductive X where
  | v (a : I.{u})
  | w (a b : I.{u}) (n : ℕ)
  | p (a b : I.{u}) (n : ℕ) (s : Bool) (k : ℕ)

open X

def side (a b : I.{u}) (s : Bool) : I.{u} := if s then b else a

def R (x : X.{u}) (m : ℕ) (y : X.{u}) : Prop :=
  match x, y with
  | v a, v b => a = b
  | v a, p b c n s _ => a = side b c s ∧ m ≤ n
  | w a b n, w c d l => a = c ∧ b = d ∧ n = l
  | w a b n, p c d l _ k => a = c ∧ b = d ∧ n = l ∧ m ≤ k
  | p a b n s k, y => p a b n s k = y
  | _, _ => False

def N (x : X.{u}) (m : ℕ) : Set X.{u} := {y | R x m y}

@[simp] theorem mem_N {x y : X.{u}} {m : ℕ} : y ∈ N x m ↔ R x m y := Iff.rfl

theorem self_N (x : X.{u}) (m : ℕ) : x ∈ N x m := by
  cases x <;> simp [R]

theorem mono_N (x : X.{u}) {n m : ℕ} (h : n ≤ m) : N x m ⊆ N x n := by
  intro y hy
  cases x <;> cases y <;> simp [R] at hy ⊢ <;> grind

theorem inner_N {x y : X.{u}} {m : ℕ} (hy : y ∈ N x m) : N y m ⊆ N x m := by
  intro z hz
  cases x <;> cases y <;> cases z <;> simp [R] at hy hz ⊢ <;> grind

instance : TopologicalSpace X.{u} where
  IsOpen U := ∀ x ∈ U, ∃ m, N x m ⊆ U
  isOpen_univ := fun _ _ => ⟨0, subset_univ _⟩
  isOpen_inter := by
    intro U V hU hV x hx
    obtain ⟨m, hm⟩ := hU x hx.1
    obtain ⟨n, hn⟩ := hV x hx.2
    exact ⟨max m n, subset_inter ((mono_N x (le_max_left _ _)).trans hm)
      ((mono_N x (le_max_right _ _)).trans hn)⟩
  isOpen_sUnion := by
    intro S hS x hx
    obtain ⟨U, hUS, hxU⟩ := mem_sUnion.mp hx
    obtain ⟨m, hm⟩ := hS U hUS x hxU
    exact ⟨m, hm.trans (subset_sUnion_of_mem hUS)⟩

theorem open_N (x : X.{u}) (m : ℕ) : IsOpen (N x m) := by
  intro y hy
  exact ⟨m, inner_N hy⟩

theorem nhds_N (x : X.{u}) (m : ℕ) : N x m ∈ nhds x :=
  IsOpen.mem_nhds (open_N x m) (self_N x m)

theorem open_inner {U : Set X.{u}} (hU : IsOpen U) {x : X.{u}} (hx : x ∈ U) :
    ∃ m, N x m ⊆ U := hU x hx

def B : Set (Set X.{u}) := range (fun q : X.{u} × ℕ => N q.1 q.2)

theorem basis : IsTopologicalBasis B.{u} := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro U ⟨⟨x, m⟩, rfl⟩
    exact open_N x m
  · intro x U hx hU
    obtain ⟨m, hm⟩ := open_inner hU hx
    exact ⟨N x m, ⟨(x,m), rfl⟩, self_N x m, hm⟩

def cut : X.{u} → ℕ
  | v _ => 0
  | w _ _ n => n+1
  | p _ _ n _ k => max n k + 1

theorem haus : T2Space X.{u} := by
  constructor
  intro x y hxy
  refine ⟨N x (cut y), N y (cut x), open_N _ _, open_N _ _, self_N _ _, self_N _ _, ?_⟩
  apply Set.disjoint_left.mpr
  intro z hz hz'
  cases x <;> cases y <;> cases z <;> simp [R, cut] at hz hz' hxy <;> grind

theorem piece {ι : Type*} (f : ι → Set X.{u}) (x : X.{u}) (m : ℕ) (S : Set ι) (hS : S.Finite)
    (h : ∀ i z, z ∈ f i → z ∈ N x m → i ∈ S) :
    ∃ t ∈ nhds x, {i | ((f i) ∩ t).Nonempty}.Finite := by
  refine ⟨N x m, nhds_N x m, hS.subset ?_⟩
  rintro i ⟨z, h1, h2⟩
  exact h i z h1 h2

theorem lf_v (m : ℕ) : LocallyFinite (fun a : I.{u} => N (v a) m) := by
  intro x
  cases x with
  | v a =>
    apply piece _ _ 0 {a} (finite_singleton _)
    intro b z hb ha
    cases z <;> simp [R] at hb ha ⊢ <;> grind
  | w a b n =>
    apply piece _ _ 0 {a,b} ((finite_singleton _).insert _)
    intro c z hc hw
    cases z <;> simp [R] at hc hw ⊢
    rename_i e f l s k
    cases s <;> simp [side] at hc <;> grind
  | p a b n s k =>
    apply piece _ _ 0 {side a b s} (finite_singleton _)
    intro c z hc hp
    have hz : p a b n s k = z := by simpa [R] using hp
    subst z
    simpa [R] using (mem_N.mp hc).1

theorem lf_w (n m : ℕ) : LocallyFinite (fun a : I.{u} × I.{u} => N (w a.1 a.2 n) m) := by
  intro x
  cases x with
  | v a =>
    apply piece _ _ (n+1) ∅ finite_empty
    rintro ⟨b,c⟩ z hb ha
    cases z <;> simp [R] at hb ha ⊢ <;> grind
  | w a b l =>
    apply piece _ _ 0 {(a,b)} (finite_singleton _)
    rintro ⟨c,d⟩ z hc hw
    cases z <;> simp [R] at hc hw ⊢ <;> grind
  | p a b l s k =>
    apply piece _ _ 0 {(a,b)} (finite_singleton _)
    rintro ⟨c,d⟩ z hc hp
    have hz : p a b l s k = z := by simpa [R] using hp
    subst z
    simp [R] at hc ⊢
    exact ⟨hc.1, hc.2.1⟩

theorem lf_p (n k : ℕ) : LocallyFinite (fun a : I.{u} × I.{u} × Bool => N (p a.1 a.2.1 n a.2.2 k) 0) := by
  intro x
  cases x with
  | v a =>
    apply piece _ _ (n+1) ∅ finite_empty
    rintro ⟨b,c,s⟩ z hz ha
    have he : p b c n s k = z := by simpa [R] using hz
    subst z
    simp [R] at ha
  | w a b l =>
    apply piece _ _ (k+1) ∅ finite_empty
    rintro ⟨c,d,s⟩ z hz hw
    have he : p c d n s k = z := by simpa [R] using hz
    subst z
    simp [R] at hw
  | p a b l s j =>
    apply piece _ _ 0 {(a,b,s)} (finite_singleton _)
    rintro ⟨c,d,t⟩ z hz hp
    have he : p a b l s j = z := mem_N.mp hp
    have hf : p c d n t k = z := mem_N.mp hz
    have hh := hf.trans he.symm
    simp at hh ⊢
    exact ⟨hh.1, hh.2.1, hh.2.2.2.1⟩

abbrev J := ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))

def F : J → Set (Set X.{u})
  | .inl m => range (fun a : I.{u} => N (v a) m)
  | .inr (.inl nm) => range (fun a : I.{u} × I.{u} => N (w a.1 a.2 nm.1) nm.2)
  | .inr (.inr nk) => range (fun a : I.{u} × I.{u} × Bool => N (p a.1 a.2.1 nk.1 a.2.2 nk.2) 0)

theorem F_lf (j : J) : LocallyFinite (fun U : ↥(F.{u} j) => U.val) := by
  rcases j with m | ⟨n,m⟩ | ⟨n,k⟩
  · exact (lf_v m).on_range
  · exact (lf_w n m).on_range
  · exact (lf_p n k).on_range

theorem F_cover (U : Set X.{u}) (h : U ∈ B) : ∃ j, U ∈ F j := by
  rcases h with ⟨⟨x,m⟩, rfl⟩
  cases x with
  | v a => exact ⟨.inl m, a, rfl⟩
  | w a b n => exact ⟨.inr (.inl (n,m)), (a,b), rfl⟩
  | p a b n s k => exact ⟨.inr (.inr (n,k)), (a,b,s), rfl⟩

theorem lf : HasCountablePartition B.{u} (fun A => LocallyFinite (fun U : ↥A => U.val)) := by
  classical
  let g : B.{u} → J := fun U => (F_cover U.val U.property).choose
  let C : J → Set (Set X.{u}) := fun j => {U | ∃ hU : U ∈ B, g ⟨U,hU⟩ = j}
  have hInd : sSupIndep (range C) := by
    rintro A ⟨i, rfl⟩
    apply Set.disjoint_left.mpr
    intro U hU hV
    change U ∈ ⋃₀ (range C \ {C i}) at hV
    rcases mem_sUnion.mp hV with ⟨A, ⟨⟨j,rfl⟩, hj⟩, hV⟩
    rcases hU with ⟨hi, ei⟩
    rcases hV with ⟨hj', ej⟩
    have he : i = j := ei.symm.trans ej
    exact hj (Set.mem_singleton_iff.mpr (congrArg C he.symm))
  have hSup : sSup (range C) = B := by
    ext U
    change U ∈ ⋃₀ range C ↔ U ∈ B
    constructor
    · rintro h
      rcases mem_sUnion.mp h with ⟨A, ⟨j,rfl⟩, h⟩
      exact h.choose
    · intro h
      exact mem_sUnion.mpr ⟨C (g ⟨U,h⟩), mem_range_self _, ⟨h,rfl⟩⟩
  let D := Partition.removeBot (range C) hInd hSup
  have hD : ∀ A ∈ D.parts, A ∈ range C := by
    intro A hA
    exact ((Partition.mem_removeBot _ _ _).mp hA).1
  refine ⟨D, (countable_range C).mono hD, ?_⟩
  intro A hA
  rcases hD A hA with ⟨j,rfl⟩
  have hs : C j ⊆ F j := by
    rintro U ⟨hU, hj⟩
    rw [← hj]
    exact (F_cover U hU).choose_spec
  exact (F_lf j).comp_injective (g := fun U : ↥(C j) =>
    (⟨U.val, hs U.property⟩ : ↥(F j))) (fun _ _ h => Subtype.ext (congrArg (fun U : ↥(F j) => U.val) h))

theorem nod : ¬ ∃ B' : Set (Set X.{u}), IsTopologicalBasis B' ∧
    HasCountablePartition B' IsDiscreteFamily := by
  classical
  rintro ⟨B', hb, D, hD, hd⟩
  have hv (a : I.{u}) : ∃ U : Set X.{u}, ∃ A : ↥D.parts,
      U ∈ A.val ∧ v a ∈ U ∧ U ⊆ N (v a) 0 ∧ ∃ m, N (v a) m ⊆ U := by
    obtain ⟨U, hU, ha, hs⟩ := hb.mem_nhds_iff.mp (nhds_N (v a) 0)
    obtain ⟨A, hA, hUA⟩ := (Partition.mem_iff_exists (P := D)).mp hU
    exact ⟨U, ⟨A,hA⟩, hUA, ha, hs, open_inner (hb.isOpen hU) ha⟩
  choose U A hUA ha hs m hm using hv
  have hinj : Function.Injective A := by
    intro a b he
    by_contra hne
    let n := max (m a) (m b)
    obtain ⟨V, hV, hw, hsub⟩ := hd (A a).val (A a).property (w a b n)
    obtain ⟨k, hk⟩ := open_inner hV hw
    have hl : (U a ∩ V).Nonempty := by
      refine ⟨p a b n false k, hm a ?_, hk ?_⟩
      · simp [R, side, n]
      · simp [R]
    have hr : (U b ∩ V).Nonempty := by
      refine ⟨p a b n true k, hm b ?_, hk ?_⟩
      · simp [R, side, n]
      · simp [R]
    have hbA : U b ∈ (A a).val := he ▸ hUA b
    have hEq := hsub (show U a ∈ {T | T ∈ (A a).val ∧ (T ∩ V).Nonempty} from ⟨hUA a,hl⟩)
      (show U b ∈ {T | T ∈ (A a).val ∧ (T ∩ V).Nonempty} from ⟨hbA,hr⟩)
    have hxa : v a ∈ U b := hEq ▸ ha a
    have hba : b = a := mem_N.mp (hs b hxa)
    exact hne hba.symm
  let : Countable ↥D.parts := hD
  exact not_injective_uncountable_countable A hinj

end OMA.M467765

theorem OMA.solution : type_of% @OMA.S_mo_467765.main := by
  exact ⟨OMA.M467765.X, inferInstance, OMA.M467765.haus,
    ⟨OMA.M467765.B, OMA.M467765.basis, OMA.M467765.lf⟩, OMA.M467765.nod⟩