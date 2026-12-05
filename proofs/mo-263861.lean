import OMAStatements.S_mo_263861

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_263861

lemma measurable_pathLength_params {X : Type*} [MeasurableSpace X] (k : ℕ)
    {p q : X → Plane} {xs : X → (Fin k → Plane)}
    (hp : Measurable p) (hq : Measurable q) (hxs : Measurable xs) :
    Measurable (fun a => pathLength k (p a) (q a) (xs a)) := by
  induction k generalizing p with
  | zero => exact hp.dist hq
  | succ k ih =>
    have hfirst : Measurable (fun a => xs a 0) := (measurable_pi_apply 0).comp hxs
    have htail : Measurable (fun a (j : Fin k) => xs a j.succ) :=
      measurable_pi_lambda _ (fun j => (measurable_pi_apply j.succ).comp hxs)
    exact (hp.dist hfirst).add (ih hfirst htail)

end OMA.S_mo_263861

open OMA.S_mo_263861

theorem OMA.solution : type_of% @OMA.S_mo_263861.main := by
  constructor
  · intro p q L
    by_cases h : dist p q ≤ L
    · rw [if_pos h, hopVolume]
      change (volume : Measure (Fin 0 → Plane)) {xs | dist p q ≤ L} = 1
      rw [show {xs : Fin 0 → Plane | dist p q ≤ L} = univ by simp [h]]
      change Measure.pi (fun _ : Fin 0 => (volume : Measure Plane)) univ = 1
      rw [Measure.pi_univ]
      simp
    · simp [hopVolume, pathLength, h]
  · intro k p q L
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0
    have he : MeasurePreserving e.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0).symm e
    have hcons (a : Plane) (b : Fin k → Plane) : e.symm (a,b) = Fin.cons a b := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [e]
      · rw [← Fin.succAbove_zero]; simp [e]
    let S : Set (Fin (k + 1) → Plane) := {xs | pathLength (k + 1) p q xs ≤ L}
    have hS : MeasurableSet S := measurableSet_le
      (measurable_pathLength_params (k + 1) measurable_const measurable_const measurable_id)
      measurable_const
    change (volume : Measure (Fin (k + 1) → Plane)) S = _
    calc
      _ = (Measure.map e.symm volume) S := by rw [he.map_eq]
      _ = (volume : Measure (Plane × (Fin k → Plane))) (e.symm ⁻¹' S) :=
        Measure.map_apply he.measurable hS
      _ = _ := by
        rw [Measure.volume_eq_prod, Measure.prod_apply (he.measurable hS)]
        apply lintegral_congr
        intro a
        unfold hopVolume
        congr 1
        ext b
        change pathLength (k + 1) p q (e.symm (a,b)) ≤ L ↔ pathLength k a q b ≤ L - dist p a
        rw [hcons, pathLength]
        simp only [Fin.cons_zero, Fin.cons_succ]
        constructor <;> intro h <;> linarith only [h]
