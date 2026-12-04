import OMAStatements.S_mo_277239
import Mathlib.Topology.Order.UpperLowerSetTopology

namespace OMA.StrictUnitExample

open scoped unitInterval

inductive Point
  | lowA | lowB | mid | highA | highB

open Point

def rank : Point → Nat
  | lowA | lowB => 0
  | mid => 1
  | highA | highB => 2

instance : Preorder Point where
  le a b := a = b ∨ rank a < rank b
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    change a = b ∨ rank a < rank b at hab
    change b = c ∨ rank b < rank c at hbc
    rcases hab with rfl | hab
    · exact hbc
    rcases hbc with rfl | hbc
    · exact Or.inr hab
    exact Or.inr (lt_trans hab hbc)

lemma point_le (a b : Point) : a ≤ b ↔ a = b ∨ rank a < rank b := Iff.rfl

instance pointTopology : TopologicalSpace Point := Topology.upperSet Point

instance : Topology.IsUpperSet Point := ⟨rfl⟩

def pushUp : Point → Point
  | lowA | lowB => mid
  | x => x

lemma pushUp_mono : Monotone pushUp := by
  intro a b hab
  cases a <;> cases b <;> simp_all [point_le, rank, pushUp]

lemma homotopic_le {f g : ContinuousMap Point Point} (h : ∀ x, f x ≤ g x) :
    f.Homotopic g := by
  classical
  let s : Set (I × Point) := Prod.fst ⁻¹' ({0} : Set I)
  have hs : IsClosed s := isClosed_singleton.preimage continuous_fst
  refine ⟨{ toFun := s.piecewise (fun p => f p.2) (fun p => g p.2)
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · exact hs.continuous_piecewise_of_specializes (f.continuous.comp continuous_snd)
      (g.continuous.comp continuous_snd) (fun p =>
        Topology.IsUpperSet.specializes_iff_le.mpr (h p.2))
  · intro x
    simp [s, Set.piecewise]
  · intro x
    simp [s, Set.piecewise]

lemma point_contractible : ContractibleSpace Point := by
  apply (contractible_iff_id_nullhomotopic Point).mpr
  let G : ContinuousMap Point Point :=
    ⟨pushUp, Topology.IsUpperSet.monotone_iff_continuous.mp pushUp_mono⟩
  refine ⟨mid, (homotopic_le (g := G) ?_).trans (homotopic_le ?_).symm⟩
  · intro x
    change x ≤ pushUp x
    cases x <;> simp [point_le, pushUp, rank]
  · intro x
    change mid ≤ pushUp x
    cases x <;> simp [point_le, pushUp, rank]

lemma continuous_mono (m : ContinuousMap (Point × Point) Point)
    {a b c d : Point} (ha : a ≤ c) (hb : b ≤ d) : m (a, b) ≤ m (c, d) := by
  have ha' : Specializes c a := Topology.IsUpperSet.specializes_iff_le.mpr ha
  have hb' : Specializes d b := Topology.IsUpperSet.specializes_iff_le.mpr hb
  exact Topology.IsUpperSet.specializes_iff_le.mp ((ha'.prod hb').map m.continuous)

lemma no_unit (m : ContinuousMap (Point × Point) Point) (e : Point)
    (hu : ∀ x, m (e, x) = x ∧ m (x, e) = x) : False := by
  have noUpper (ha : e ≤ highA) (hb : e ≤ highB) : False := by
    have hA : highA ≤ m (highA, highB) := by
      simpa only [(hu highA).2] using continuous_mono m (le_refl highA) hb
    have hB : highB ≤ m (highA, highB) := by
      simpa only [(hu highB).1] using continuous_mono m ha (le_refl highB)
    generalize m (highA, highB) = z at hA hB
    cases z <;> simp_all [point_le, rank]
  have noLower (ha : lowA ≤ e) (hb : lowB ≤ e) : False := by
    have hA : m (lowA, lowB) ≤ lowA := by
      simpa only [(hu lowA).2] using continuous_mono m (le_refl lowA) hb
    have hB : m (lowA, lowB) ≤ lowB := by
      simpa only [(hu lowB).1] using continuous_mono m ha (le_refl lowB)
    generalize m (lowA, lowB) = z at hA hB
    cases z <;> simp_all [point_le, rank]
  cases e
  case lowA => exact noUpper (by simp [point_le, rank]) (by simp [point_le, rank])
  case lowB => exact noUpper (by simp [point_le, rank]) (by simp [point_le, rank])
  case mid => exact noUpper (by simp [point_le, rank]) (by simp [point_le, rank])
  case highA => exact noLower (by simp [point_le, rank]) (by simp [point_le, rank])
  case highB => exact noLower (by simp [point_le, rank]) (by simp [point_le, rank])

end OMA.StrictUnitExample

theorem OMA.solution : type_of% @OMA.S_mo_277239.main := by
  refine ⟨StrictUnitExample.Point, StrictUnitExample.pointTopology,
    StrictUnitExample.point_contractible, ?_⟩
  rintro ⟨m, e, h⟩
  exact StrictUnitExample.no_unit m e h
