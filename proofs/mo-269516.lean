import OMAStatements.S_mo_269516
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.Tactic.Ring

namespace OMA
open Polynomial S_mo_269516

lemma mo269516_nonzero : AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2) ≠ 0 := by
  intro h
  have hz : AdjoinRoot.mk P (X - C (X ^ 2)) = 0 := by
    simpa only [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C] using h
  have hd := natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp hz) (X_sub_C_ne_zero _)
  rw [natDegree_X_sub_C] at hd
  change (X ^ 2 - C (X ^ 4 + X) : (ℂ[X])[X]).natDegree ≤ 1 at hd
  rw [natDegree_X_pow_sub_C] at hd
  omega

lemma mo269516_relation : AdjoinRoot.root P ^ 2 = AdjoinRoot.of P X ^ 4 + AdjoinRoot.of P X := by
  have h := AdjoinRoot.eval₂_root P
  simp only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
  simpa only [P, map_add, map_pow] using h

set_option maxHeartbeats 1200000 in
lemma mo269516_ideal :
    Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)} =
      Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} := by
  let x : AdjoinRoot P := AdjoinRoot.of P X
  let w : AdjoinRoot P := AdjoinRoot.root P
  rw [map_pow]
  change Ideal.span {w - x ^ 2} = Ideal.span {x, w}
  have hxw : x = (w - x ^ 2) * (w + x ^ 2) := by
    calc
      x = w ^ 2 - x ^ 4 := by rw [show w ^ 2 = x ^ 4 + x from mo269516_relation]; ring
      _ = _ := by ring
  let I : Ideal (AdjoinRoot P) := Ideal.span {x, w}
  let J : Ideal (AdjoinRoot P) := Ideal.span {w - x ^ 2}
  change J = I
  apply le_antisymm
  · change Ideal.span {w - x ^ 2} ≤ I
    rw [Ideal.span_singleton_le_iff_mem]
    have hx : x ∈ I := Ideal.subset_span (by simp)
    have hw : w ∈ I := Ideal.subset_span (by simp)
    have hx2 : x ^ 2 ∈ I := by rw [pow_two]; exact Ideal.mul_mem_left I x hx
    exact Ideal.sub_mem I hw hx2
  · have hx : x ∈ J := Ideal.mem_span_singleton.mpr ⟨w + x ^ 2, hxw⟩
    have hx2 : x ^ 2 ∈ J := by rw [pow_two]; exact Ideal.mul_mem_left J x hx
    have hgen : w - x ^ 2 ∈ J := Ideal.subset_span (Set.mem_singleton _)
    have hw : w ∈ J := by
      simpa only [sub_add_cancel] using Ideal.add_mem J hgen hx2
    change Ideal.span {x, w} ≤ J
    rw [Ideal.span_insert, sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
    exact ⟨hx, hw⟩

set_option maxHeartbeats 1200000 in
lemma mo269516_primeIdeal : (Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P}).IsPrime := by
  let f : AdjoinRoot P →+* ℂ := AdjoinRoot.lift (evalRingHom 0) 0 (by
    simp only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    simp)
  have heq (p : (ℂ[X])[X]) : f (AdjoinRoot.mk P p) = eval (0 : ℂ) (eval (0 : ℂ[X]) p) := by
    change eval₂ (evalRingHom (0 : ℂ)) 0 p = _
    simpa only [map_zero, coe_evalRingHom] using
      (eval₂_at_apply (p := p) (evalRingHom (0 : ℂ)) (0 : ℂ[X]))
  have hk : RingHom.ker f = Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} := by
    apply le_antisymm
    · intro y hy
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
      have he : eval (0 : ℂ) (eval (0 : ℂ[X]) p) = 0 := (heq p).symm.trans (RingHom.mem_ker.mp hy)
      have hm : p ∈ Ideal.span {C X, (X : (ℂ[X])[X])} := by
        simpa only [map_zero, sub_zero] using
          (mem_span_C_X_sub_C_X_sub_C_iff_eval_eval_eq_zero (a := (0 : ℂ)) (b := 0)).mpr he
      have hmap := Ideal.mem_map_of_mem (AdjoinRoot.mk P) hm
      simpa only [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, AdjoinRoot.mk_X, AdjoinRoot.mk_C] using hmap
    · rw [Ideal.span_insert, sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
      exact ⟨RingHom.mem_ker.mpr (by simp [f]), RingHom.mem_ker.mpr (by simp [f])⟩
  rw [← hk]
  exact RingHom.ker_isPrime f

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_269516.main := by
  exact ⟨(Ideal.span_singleton_prime mo269516_nonzero).mp (mo269516_ideal.symm ▸ mo269516_primeIdeal), mo269516_ideal⟩
