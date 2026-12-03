import OMAStatements.S_mo_416647

open Finset
open OMA.S_mo_416647

namespace OMA.Mo416647Aux

abbrev Cell (k t : ℕ) := Fin k × (Fin k → Bool) × Fin t
abbrev Vert (k t : ℕ) := Fin 3 × Cell k t
abbrev Label (k : ℕ) := Fin 3 × Fin k × (Fin k → Bool)

def label {k t : ℕ} (x : Vert k t) : Label k := (x.1, x.2.1, x.2.2.1)

def across {k t : ℕ} (x y : Vert k t) : Prop :=
  x.1 ≠ 0 ∧ y.1 = 0 ∧ y.2.2.1 x.2.1 = (if x.1 = 1 then false else true)

def graph {n k t : ℕ} (e : Fin n ≃ Vert k t) : SimpleGraph (Fin n) where
  Adj x y := across (e x) (e y) ∨ across (e y) (e x)
  symm := ⟨fun {_ _} => Or.symm⟩
  loopless := ⟨fun _ h => (h.elim id id).1 (h.elim id id).2.1⟩

theorem density {n k t : ℕ} (e : Fin n ≃ Vert k t) :
    (1 / 9 : ℝ) * (n : ℝ)^2 ≤ (Nat.card ↥((graph e).edgeSet) : ℝ) := by
  classical
  let l : Cell k t × Cell k t → Fin n := fun z =>
    e.symm ((if z.2.2.1 z.1.1 then 2 else 1), z.1)
  let r : Cell k t × Cell k t → Fin n := fun z => e.symm (0, z.2)
  have ha (z) : (graph e).Adj (l z) (r z) := by
    change across (e (l z)) (e (r z)) ∨ across (e (r z)) (e (l z))
    left
    cases hz : z.2.2.1 z.1.1 <;> simp [l, r, across, hz]
  let f : Cell k t × Cell k t → ↥((graph e).edgeSet) := fun z =>
    ⟨s(l z, r z), (graph e).mem_edgeSet.mpr (ha z)⟩
  have hl (z) : (e (l z)).1 ≠ 0 := by
    dsimp [l]
    cases z.2.2.1 z.1.1 <;> simp
  have hr (z) : (e (r z)).1 = 0 := by simp [r]
  have hf : Function.Injective f := by
    intro x y h
    have hh : s(l x, r x) = s(l y, r y) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hh with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · apply Prod.ext
      · simpa [l] using congrArg (fun v => (e v).2) h₁
      · simpa [r] using congrArg (fun v => (e v).2) h₂
    · exact (hl x ((congrArg (fun v => (e v).1) h₁).trans (hr y))).elim
  have hc := Nat.card_le_card_of_injective f hf
  have he := Fintype.card_congr e
  change Fintype.card (Fin n) = Fintype.card (Fin 3 × Cell k t) at he
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at he
  rw [Nat.card_eq_fintype_card, Fintype.card_prod] at hc
  have hc' : (Fintype.card (Cell k t) : ℝ) * (Fintype.card (Cell k t) : ℝ) ≤
      (Nat.card ↥((graph e).edgeSet) : ℝ) := by exact_mod_cast hc
  have he' : (n : ℝ) = 3 * (Fintype.card (Cell k t) : ℝ) := by exact_mod_cast he
  rw [he']
  nlinarith

theorem prune {α σ : Type} [Fintype σ] [DecidableEq σ] (f : α → σ) (S : Finset α)
    (w : ℝ) (hw : 0 ≤ w) : ∃ T ⊆ S,
    (S.card : ℝ) ≤ (T.card : ℝ) + (Fintype.card σ : ℝ) * w ∧
    ∀ x ∈ T, w ≤ ((S.filter fun y => f y = f x).card : ℝ) := by
  classical
  let P : α → Prop := fun x => w ≤ ((S.filter fun y => f y = f x).card : ℝ)
  refine ⟨S.filter P, Finset.filter_subset _ _, ?_, fun x hx => (Finset.mem_filter.mp hx).2⟩
  let T := S.filter fun x => ¬P x
  have he : (S.filter P).card + T.card = S.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp)]
    exact congrArg Finset.card (Finset.filter_union_filter_not_eq _ _)
  suffices ht : (T.card : ℝ) ≤ (Fintype.card σ : ℝ) * w by
    rw [← he, Nat.cast_add]
    linarith
  have hsum : T.card = ∑ y : σ, (T.filter fun x => f x = y).card := by
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [hsum, Nat.cast_sum]
  calc
    _ ≤ ∑ _ : σ, w := by
      apply Finset.sum_le_sum
      intro y _
      by_cases hh : (T.filter fun x => f x = y).Nonempty
      · obtain ⟨x, hx'⟩ := hh
        have hxT : x ∈ T := (Finset.mem_filter.mp hx').1
        have hxy : f x = y := (Finset.mem_filter.mp hx').2
        have hxP : ¬P x := (Finset.mem_filter.mp (show x ∈ S.filter (fun z => ¬P z) from hxT)).2
        subst y
        have hsub : (T.filter fun z => f z = f x) ⊆ S.filter (fun z => f z = f x) := by
          intro z hz
          have h := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ h.1, h.2⟩
        have hle := Finset.card_le_card hsub
        exact (Nat.cast_le.mpr hle).trans (le_of_lt (lt_of_not_ge hxP))
      · simpa [Finset.not_nonempty_iff_eq_empty.mp hh] using hw
    _ = _ := by simp [nsmul_eq_mul]

theorem no_hole {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
    {p p₀ β x : ℝ} (J : Jumbled G A B p β) (hp : p₀ ≤ p) (hp₀ : 0 < p₀)
    (hx : 0 < x) (hb : β < p₀ * x) {U V : Finset (Fin n)} (hU : U ⊆ A) (hV : V ⊆ B)
    (hu : x ≤ (U.card : ℝ)) (hv : x ≤ (V.card : ℝ)) :
    ∃ u ∈ U, ∃ v ∈ V, G.Adj u v := by
  classical
  by_contra! hn
  unfold Jumbled at J
  specialize J U hU V hV
  have he : G.interedges U V = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨h₁, h₂, h₃⟩ := G.mem_interedges_iff.mp hz
    exact hn z.1 h₁ z.2 h₂ h₃
  have hpos := hp₀.trans_le hp
  have hmul : x*x ≤ (U.card : ℝ) * (V.card : ℝ) :=
    mul_le_mul hu hv hx.le (hx.le.trans hu)
  let s := Real.sqrt ((U.card : ℝ) * (V.card : ℝ))
  have hs : x ≤ s := by
    simpa [s, Real.sqrt_mul_self hx.le] using Real.sqrt_le_sqrt hmul
  have hsq : s ^ 2 = (U.card : ℝ) * (V.card : ℝ) := Real.sq_sqrt (by positivity)
  rw [he] at J
  simp only [Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg, mul_assoc p] at J
  have hh : p * s * s ≤ β * s := calc
    p * s * s = p * ((U.card : ℝ) * (V.card : ℝ)) := by rw [mul_assoc, ← pow_two, hsq]
    _ ≤ _ := (le_abs_self _).trans J
  have hle := le_of_mul_le_mul_right hh (hx.trans_le hs)
  exact (not_lt_of_ge ((mul_le_mul hp hs hx.le hpos.le).trans hle)) hb

theorem bit_capacity {n k t : ℕ} (e : Fin n ≃ Vert k t) (R : Finset (Fin k))
    (V : Finset (Fin n)) (b : Bool) (hV : ∀ y ∈ V, (e y).1 = 0)
    (hb : ∀ y ∈ V, ∀ i ∈ R, (e y).2.2.1 i = b) :
    (R.card + 1) * V.card ≤ Fintype.card (Cell k t) := by
  classical
  let flip (q : Option (Fin k)) (g : Fin k → Bool) (i : Fin k) : Bool :=
    if q = some i then !(g i) else g i
  let f : Option (↥R) × (↥V) → Cell k t := fun z =>
    ((e z.2).2.1, flip (z.1.map Subtype.val) (e z.2).2.2.1, (e z.2).2.2.2)
  have hf : Function.Injective f := by
    rintro ⟨qx, x⟩ ⟨qy, y⟩ h
    have hp := congrArg (fun v : Cell k t => v.2.1) h
    change flip (qx.map Subtype.val) (e x).2.2.1 =
      flip (qy.map Subtype.val) (e y).2.2.1 at hp
    have hq : qx = qy := by
      have aux (q₁ q₂ : Option (↥R)) (x₁ x₂ : ↥V)
          (h' : flip (q₁.map Subtype.val) (e x₁).2.2.1 =
            flip (q₂.map Subtype.val) (e x₂).2.2.1) (i : ↥R) (hq₁ : q₁ = some i) :
          q₂ = some i := by
        have he := congrFun h' (i : Fin k)
        rw [hq₁] at he
        have hh : q₂.map Subtype.val = some (i : Fin k) := by
          by_contra hn
          simp only [flip, Option.map_some, if_pos rfl, if_neg hn, hb _ x₁.2 _ i.2, hb _ x₂.2 _ i.2] at he
          cases b <;> contradiction
        cases q₂ with
        | none => simp at hh
        | some j => exact congrArg some (Subtype.ext (Option.some.inj hh))
      cases qx with
      | none =>
        cases qy with
        | none => rfl
        | some j => have hh := aux _ _ _ _ hp.symm j rfl; contradiction
      | some i => exact (aux _ _ _ _ hp i rfl).symm
    subst qy
    have hg : (e x).2.2.1 = (e y).2.2.1 := by
      funext i
      have hi := congrFun hp i
      by_cases hh : qx.map Subtype.val = some i
      · simp only [flip, if_pos hh] at hi
        simpa only [Bool.not_not] using congrArg Bool.not hi
      · simpa only [flip, if_neg hh] using hi
    have hi := congrArg (fun v : Cell k t => v.1) h
    have ht := congrArg (fun v : Cell k t => v.2.2) h
    refine Prod.ext rfl (Subtype.ext (e.injective ?_))
    exact Prod.ext ((hV _ x.2).trans (hV _ y.2).symm) (Prod.ext hi (Prod.ext hg ht))
  simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_coe] using
    Fintype.card_le_of_injective f hf

theorem concentration {n k t : ℕ} (e : Fin n ≃ Vert k t) (U : Finset (Fin n))
    (a : ℝ) (hU : 3 * (a * (n : ℝ)) ≤ (U.card : ℝ)) :
    ∃ i : Fin 3, ∃ W ⊆ U, a * (n : ℝ) ≤ (W.card : ℝ) ∧ ∀ x ∈ W, (e x).1 = i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := U) (t := (Finset.univ : Finset (Fin 3))) (f := fun x => (e x).1)
    (b := a * (n : ℝ)) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty
    (by simpa [nsmul_eq_mul] using hU)
  exact ⟨i, _, Finset.filter_subset _ _, hi, fun x hx => (Finset.mem_filter.mp hx).2⟩

theorem oriented {n k t : ℕ} (e : Fin n ≃ Vert k t) (U V : Finset (Fin n))
    (a : ℝ) (ha : 0 < a) (hn : 0 < n) (hk : 1 < 3 * a * a * (k : ℝ))
    (hu : a * (n : ℝ) ≤ (U.card : ℝ)) (hv : a * (n : ℝ) ≤ (V.card : ℝ))
    (i : Fin 3) (hU : ∀ x ∈ U, (e x).1 = i) (hV : ∀ y ∈ V, (e y).1 = 0)
    (hadj : ∀ x ∈ U, ∀ y ∈ V, (graph e).Adj x y) : False := by
  classical
  let R := U.image fun x => (e x).2.1
  let D := Fintype.card ((Fin k → Bool) × Fin t)
  have hcap : U.card ≤ R.card * D := by
    let f : ↥U → ↥R × ((Fin k → Bool) × Fin t) := fun x =>
      (⟨(e x).2.1, Finset.mem_image.mpr ⟨x, x.2, rfl⟩⟩, (e x).2.2)
    have hf : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      apply e.injective
      exact Prod.ext ((hU _ x.2).trans (hU _ y.2).symm)
        (Prod.ext (congrArg (fun z : ↥R × ((Fin k → Bool) × Fin t) => (z.1 : Fin k)) h)
          (congrArg (fun z : ↥R × ((Fin k → Bool) × Fin t) => z.2) h))
    simpa only [Fintype.card_coe, Fintype.card_prod, D] using Fintype.card_le_of_injective f hf
  have hbit : (R.card + 1) * V.card ≤ Fintype.card (Cell k t) := by
    apply bit_capacity e R V (if i = 1 then false else true) hV
    intro y hy r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    have hh := hadj x hx y hy
    change across (e x) (e y) ∨ across (e y) (e x) at hh
    rcases hh with hh | hh
    · simpa only [hU x hx] using hh.2.2
    · exact (hh.1 (hV y hy)).elim
  have he : n = 3 * Fintype.card (Cell k t) := by
    simpa only [Vert, Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr e
  have he₂ : Fintype.card (Cell k t) = k * D := by
    change Fintype.card (Fin k × ((Fin k → Bool) × Fin t)) = _
    rw [Fintype.card_prod, Fintype.card_fin]
  have hnr : (n : ℝ) = 3 * (k : ℝ) * (D : ℝ) := by
    have h' : n = 3 * k * D := by rw [he, he₂, mul_assoc]
    exact_mod_cast h'
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hD : 0 < (D : ℝ) := by
    by_contra! hh
    have h0 : (D : ℝ) = 0 := le_antisymm hh (Nat.cast_nonneg _)
    simp [h0] at hnr
    linarith
  have hR : 3 * a * (k : ℝ) ≤ (R.card : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hD
    have hc : (U.card : ℝ) ≤ (R.card : ℝ) * (D : ℝ) := by exact_mod_cast hcap
    calc
      _ = a * (n : ℝ) := by rw [hnr]; ring
      _ ≤ _ := hu.trans hc
  have hc : ((R.card : ℝ) + 1) * (V.card : ℝ) ≤ (n : ℝ) := by
    have hc' : (R.card + 1) * V.card ≤ n := by omega
    exact_mod_cast hc'
  have h := calc
    (n : ℝ) < (3 * a * a * (k : ℝ)) * (n : ℝ) := by simpa using mul_lt_mul_of_pos_right hk hnp
    _ = (3 * a * (k : ℝ)) * (a * (n : ℝ)) := by ring
    _ ≤ ((R.card : ℝ) + 1) * (V.card : ℝ) :=
      mul_le_mul (hR.trans (by linarith)) hv (by positivity) (by positivity)
    _ ≤ (n : ℝ) := hc
  exact (lt_irrefl _) h

theorem no_complete {n k t : ℕ} (e : Fin n ≃ Vert k t) (U V : Finset (Fin n))
    (a : ℝ) (ha : 0 < a) (hn : 0 < n) (hk : 1 < 3 * a * a * (k : ℝ))
    (hu : 3 * (a * (n : ℝ)) ≤ (U.card : ℝ)) (hv : 3 * (a * (n : ℝ)) ≤ (V.card : ℝ))
    (hadj : ∀ x ∈ U, ∀ y ∈ V, (graph e).Adj x y) : False := by
  obtain ⟨i, X, hXU, hX, hXi⟩ := concentration e U a hu
  obtain ⟨j, Y, hYV, hY, hYj⟩ := concentration e V a hv
  have hXY x (hx : x ∈ X) y (hy : y ∈ Y) := hadj x (hXU hx) y (hYV hy)
  have hp : 0 < a * (n : ℝ) := by positivity
  have hpos {S : Finset (Fin n)} (hS : a * (n : ℝ) ≤ (S.card : ℝ)) : S.Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast hp.trans_le hS)
  obtain ⟨x, hx⟩ := hpos hX
  obtain ⟨y, hy⟩ := hpos hY
  have hh := hXY x hx y hy
  change across (e x) (e y) ∨ across (e y) (e x) at hh
  rcases hh with hh | hh
  · exact oriented e X Y a ha hn hk hX hY i hXi
      (fun z hz => (hYj z hz).trans ((hYj y hy).symm.trans hh.2.1)) hXY
  · exact oriented e Y X a ha hn hk hY hX j hYj
      (fun z hz => (hXi z hz).trans ((hXi x hx).symm.trans hh.2.1))
      (fun z hz w hw => (hXY w hw z hz).symm)

end OMA.Mo416647Aux

open OMA.Mo416647Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416647.main) := by
  classical
  intro h
  have hlin : LinearSizeGuarantee := h true
  obtain ⟨c, C, ε, p₀, N, hc, hC, hε, hp₀, hN, H⟩ := hlin (1 / 9) (by norm_num)
  let a := c / 12
  have ha : 0 < a := by positivity
  obtain ⟨k, hk'⟩ := exists_nat_gt (1 / (3 * a * a))
  have hk : 1 < 3 * a * a * (k : ℝ) := by
    have hi := (div_lt_iff₀ (show 0 < 3 * a * a by positivity)).mp hk'
    simpa [mul_comm (k : ℝ)] using hi
  have hk₀ : 0 < k := by
    by_contra! hh
    have : k = 0 := by omega
    norm_num [this] at hk
  have : Nonempty (Fin k) := ⟨⟨0, hk₀⟩⟩
  let L := Fintype.card (Label k)
  have hL : 0 < (L : ℝ) := by exact_mod_cast Fintype.card_pos (α := Label k)
  let w := c / (4 * (L : ℝ))
  have hw : 0 < w := by positivity
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hε).eventually_gt_atTop (C / (p₀ * w)))
  obtain ⟨t, ht⟩ := exists_nat_gt (max M (N : ℝ))
  let n := Fintype.card (Vert k t)
  let e : Fin n ≃ Vert k t := (Fintype.equivFin (Vert k t)).symm
  let G := graph e
  have htn : t ≤ n := by
    let f : Fin t → Vert k t := fun j => (0, ⟨0, hk₀⟩, fun _ => false, j)
    have hf : Function.Injective f := fun _ _ hxy => congrArg (fun z : Vert k t => z.2.2.2) hxy
    simpa only [Fintype.card_fin, n] using Fintype.card_le_of_injective f hf
  have htn' : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast htn
  have hNn : N ≤ n := by
    exact_mod_cast ((le_max_right M (N : ℝ)).trans (ht.le.trans htn'))
  have hn : 0 < n := hN.trans_le hNn
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  have heps := hM (n : ℝ) ((le_max_left M (N : ℝ)).trans (ht.le.trans htn'))
  have hr : C * (n : ℝ) ^ (1 - ε) < p₀ * (w * (n : ℝ)) := by
    have hh := (div_lt_iff₀ (show 0 < p₀ * w by positivity)).mp heps
    have hm := mul_lt_mul_of_pos_right hh (Real.rpow_pos_of_pos hnp (1 - ε))
    calc
      _ < ((n : ℝ) ^ ε * (p₀ * w)) * (n : ℝ) ^ (1 - ε) := hm
      _ = (p₀ * w) * ((n : ℝ) ^ ε * (n : ℝ) ^ (1 - ε)) := by ring
      _ = _ := by rw [← Real.rpow_add hnp, show ε + (1 - ε) = 1 by ring, Real.rpow_one, mul_assoc]
  obtain ⟨m, β, hm, hβ, A, B, p, _, hAB, hsum, hp, hJ⟩ := H n hNn G (density e)
  have hβ' := hβ.trans_lt hr
  have hab : (A.card : ℝ) = (B.card : ℝ) := by exact_mod_cast hAB
  have hsum' : (A.card : ℝ) + (B.card : ℝ) = (m : ℝ) := by exact_mod_cast hsum
  let f : Fin n → Label k := fun x => label (e x)
  obtain ⟨U, _, hU, hu⟩ := prune f A (w * (n : ℝ)) (by positivity)
  obtain ⟨V, _, hV, hv⟩ := prune f B (w * (n : ℝ)) (by positivity)
  have hwc : (L : ℝ) * (w * (n : ℝ)) = (c * (n : ℝ)) / 4 := by
    dsimp only [w]
    field_simp [hL.ne']
  change (A.card : ℝ) ≤ (U.card : ℝ) + (L : ℝ) * (w * (n : ℝ)) at hU
  change (B.card : ℝ) ≤ (V.card : ℝ) + (L : ℝ) * (w * (n : ℝ)) at hV
  rw [hwc] at hU hV
  have ha3 : 3 * (a * (n : ℝ)) = c * (n : ℝ) / 4 := by dsimp only [a]; ring
  apply no_complete e U V a ha hn hk
  · rw [ha3]; linarith only [hU, hsum', hab, hm]
  · rw [ha3]; linarith only [hV, hsum', hab, hm]
  · intro x hx y hy
    obtain ⟨x', hx', y', hy', hadj⟩ := no_hole hJ hp hp₀ (by positivity) hβ'
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hu x hx) (hv y hy)
    have ex := (Finset.mem_filter.mp hx').2
    have ey := (Finset.mem_filter.mp hy').2
    change label (e x') = label (e x) at ex
    change label (e y') = label (e y) at ey
    have da (v u : Vert k t) : across v u ↔
        (label v).1 ≠ 0 ∧ (label u).1 = 0 ∧
          (label u).2.2 (label v).2.1 = (if (label v).1 = 1 then false else true) := Iff.rfl
    change across (e x') (e y') ∨ across (e y') (e x') at hadj
    change across (e x) (e y) ∨ across (e y) (e x)
    simpa only [da, ex, ey] using hadj
