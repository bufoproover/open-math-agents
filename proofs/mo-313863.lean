import OMAStatements.S_mo_313863

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators ENNReal

namespace OMA.S_mo_313863

abbrev W (E : Type) := E → Bool

noncomputable def edgeμ (E : Type) [Fintype E] (p : Set.Icc (0 : ℝ) 1) :
    @Measure (W E) (MeasurableSpace.pi (m := fun _ => (⊤ : MeasurableSpace Bool))) :=
  letI : MeasurableSpace Bool := ⊤
  Measure.pi (fun _ : E => bernoulliMeasure true false p)

instance edgeμ_prob (E : Type) [Fintype E] (p : Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (edgeμ E p) := by
  letI : MeasurableSpace Bool := ⊤
  unfold edgeμ
  infer_instance

theorem cylinder (E : Type) [Fintype E] (p : Set.Icc (0 : ℝ) 1) (s : Finset E) :
    (edgeμ E p).real {w | ∀ e ∈ s, w e = true} = (p : ℝ) ^ s.card := by
  classical
  letI : MeasurableSpace Bool := ⊤
  letI : MeasurableSingletonClass Bool := ⟨fun _ => trivial⟩
  have h : {w : W E | ∀ e ∈ s, w e = true} = (↑s : Set E).pi (fun _ => {true}) := by
    ext w
    rfl
  rw [h]
  unfold edgeμ Measure.real
  rw [Measure.pi_pi_finset]
  rw [Finset.prod_const, ENNReal.toReal_pow]
  rw [bernoulliMeasure_apply_of_mem_of_notMem p (MeasurableSet.singleton true) (by simp) (by simp)]
  rfl

set_option maxHeartbeats 400000 in
theorem moments {Ω I : Type} [Fintype Ω] [Fintype I] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : I → Set Ω) :
    let U := ⋃ i, A i
    μ.real U ≤ ∑ i, μ.real (A i) ∧
      (∑ i, μ.real (A i)) ^ 2 ≤ μ.real U * ∑ i, ∑ j, μ.real (A i ∩ A j) := by
  classical
  dsimp only
  have hsum (S : Set Ω) : ∑ ω ∈ Finset.univ.filter (· ∈ S), μ.real {ω} = μ.real S := by
    rw [sum_measureReal_singleton]
    congr 1
    ext ω
    simp
  let U := ⋃ i, A i
  let w (ω : Ω) : ℝ := μ.real {ω}
  let b (i : I) (ω : Ω) : ℝ := if ω ∈ A i then 1 else 0
  let z (ω : Ω) : ℝ := ∑ i, b i ω
  have hb (i : I) : (∑ ω, w ω * b i ω) = μ.real (A i) := by
    rw [← hsum (A i), Finset.sum_filter]
    congr 1
    funext ω
    by_cases h : ω ∈ A i <;> simp [b, h, w]
  have hbb (i j : I) : (∑ ω, w ω * (b i ω * b j ω)) = μ.real (A i ∩ A j) := by
    rw [← hsum (A i ∩ A j), Finset.sum_filter]
    congr 1
    funext ω
    by_cases hi : ω ∈ A i <;> by_cases hj : ω ∈ A j <;> simp [b, hi, hj, w]
  have hz (ω : Ω) (h : ω ∉ U) : z ω = 0 := by
    have hn (i : I) : ω ∉ A i := fun hi => h (Set.mem_iUnion.mpr ⟨i, hi⟩)
    simp [z, b, hn]
  have hf (f : Ω → ℝ) (h : ∀ ω ∉ U, f ω = 0) :
      (∑ ω ∈ Finset.univ.filter (· ∈ U), f ω) = ∑ ω, f ω := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hw : ω ∈ U <;> simp [hw, h]
  have h1 : (∑ ω ∈ Finset.univ.filter (· ∈ U), w ω * z ω) = ∑ i, μ.real (A i) := by
    rw [hf _ (fun ω h => by simp [hz ω h])]
    simp only [z, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hb]
  have hz2 (ω : Ω) : w ω * z ω ^ 2 = ∑ i, ∑ j, w ω * (b i ω * b j ω) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, z, pow_two]
  have h2 : (∑ ω ∈ Finset.univ.filter (· ∈ U), w ω * z ω ^ 2) =
      ∑ i, ∑ j, μ.real (A i ∩ A j) := by
    rw [hf _ (fun ω h => by simp [hz ω h])]
    simp only [hz2]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [hbb]
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (Finset.univ.filter (· ∈ U)) (r := fun ω => w ω * z ω)
    (f := w) (g := fun ω => w ω * z ω ^ 2)
    (fun ω _ => measureReal_nonneg) (fun ω _ => mul_nonneg measureReal_nonneg (sq_nonneg _))
    (fun ω _ => by ring_nf; rfl)
  rw [h1, h2, hsum U] at hc
  exact ⟨by simpa using (measureReal_biUnion_finset_le (μ := μ) Finset.univ A), hc⟩

theorem splice {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V] [Fintype Ω] [Fintype V]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass V]
    (μ : Measure Ω) (ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : V → Set Ω) (l u : ℝ) (hl : ∀ z, l ≤ μ.real (F z)) (hu : ∀ z, μ.real (F z) ≤ u) :
    l ≤ (μ.prod ν).real {ω | ω.1 ∈ F ω.2} ∧ (μ.prod ν).real {ω | ω.1 ∈ F ω.2} ≤ u := by
  classical
  let G (z : V) := F z ×ˢ ({z} : Set V)
  have he : {ω : Ω × V | ω.1 ∈ F ω.2} = ⋃ z ∈ (Finset.univ : Finset V), G z := by
    ext ω
    simp [G]
  have hd : (↑(Finset.univ : Finset V) : Set V).PairwiseDisjoint G := by
    intro a _ b _ hab
    refine Set.disjoint_left.mpr ?_
    intro ω ha hb
    have h1 : ω.2 = a := ha.2
    have h2 : ω.2 = b := hb.2
    exact hab (h1.symm.trans h2)
  have hw : ∑ z : V, ν.real {z} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ]
    simp [Measure.real]
  rw [he, measureReal_biUnion_finset hd (fun _ _ => (Set.toFinite _).measurableSet)]
  simp only [G, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  change l ≤ (∑ z, μ.real (F z) * ν.real {z}) ∧ _
  constructor
  · calc l = ∑ z : V, l * ν.real {z} := by rw [← Finset.mul_sum, hw, mul_one]
         _ ≤ _ := Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_right (hl z) measureReal_nonneg)
  · change (∑ z, μ.real (F z) * ν.real {z}) ≤ u
    calc _ ≤ ∑ z : V, u * ν.real {z} := Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_right (hu z) measureReal_nonneg)
         _ = u := by rw [← Finset.mul_sum, hw, mul_one]

abbrev Paths (k N : ℕ) := Fin k → Fin N

def vertex {k N : ℕ} (x y : Fin N) (a : Paths k N) (j : Fin (k+2)) : Fin N :=
  if h : j.val = 0 then x else if h' : j.val ≤ k then a ⟨j.val - 1, by omega⟩ else y

def link {k N : ℕ} (x y : Fin N) (a : Paths k N) (j : Fin (k+1)) : PermissibleEdge (k+2) N :=
  (j, vertex x y a ⟨j.val, by omega⟩, vertex x y a ⟨j.val+1, by omega⟩)

theorem vertex_mid {k N : ℕ} (x y : Fin N) (a : Paths k N) (i : Fin k) :
    vertex x y a ⟨i.val + 1, by omega⟩ = a i := by
  unfold vertex
  dsimp only
  rw [dif_neg (by omega), dif_pos (by omega)]
  congr 1

def links {k N : ℕ} (x y : Fin N) (a : Paths k N) : Finset (PermissibleEdge (k+2) N) :=
  Finset.univ.image (link x y a)

def overlap {k N : ℕ} (x y : Fin N) (a b : Paths k N) : Finset (Fin (k+1)) :=
  Finset.univ.filter (fun j => link x y a j = link x y b j)

theorem linkinj {k N : ℕ} (x y : Fin N) (a : Paths k N) : Function.Injective (link x y a) :=
  fun _ _ h => congrArg Prod.fst h

theorem links_card {k N : ℕ} (x y : Fin N) (a : Paths k N) : (links x y a).card = k+1 := by
  simp [links, Finset.card_image_of_injective _ (linkinj x y a)]

theorem link_union_card {k N : ℕ} (x y : Fin N) (a b : Paths k N) :
    (links x y a ∪ links x y b).card = 2*(k+1) - (overlap x y a b).card := by
  have he : links x y a ∩ links x y b = (overlap x y a b).image (link x y a) := by
    apply Finset.ext
    intro e
    simp only [Finset.mem_inter, links, Finset.mem_image, Finset.mem_univ, true_and, overlap, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, rfl⟩, j, h⟩
      have hij : j = i := congrArg Prod.fst h
      subst j
      exact ⟨i, h.symm, rfl⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨⟨i, rfl⟩, i, h.symm⟩
  have h := Finset.card_union_add_card_inter (links x y a) (links x y b)
  rw [he, Finset.card_image_of_injective _ (linkinj x y a), links_card, links_card] at h
  omega

theorem link_target {k N : ℕ} (x y : Fin N) (a b : Paths k N) (i : Fin k)
    (h : link x y a ⟨i.val, by omega⟩ = link x y b ⟨i.val, by omega⟩) : a i = b i := by
  simpa only [link, vertex_mid] using congrArg (fun e : PermissibleEdge (k+2) N => e.2.2) h

theorem link_source {k N : ℕ} (x y : Fin N) (a b : Paths k N) (i : Fin k)
    (h : link x y a ⟨i.val+1, by omega⟩ = link x y b ⟨i.val+1, by omega⟩) : a i = b i := by
  simpa only [link, vertex_mid] using congrArg (fun e : PermissibleEdge (k+2) N => e.2.1) h

theorem full_overlap {k N : ℕ} (x y : Fin N) (a : Paths k N) :
    Fintype.card {b : Paths k N // overlap x y a b = univ} ≤ 1 := by
  classical
  haveI : Subsingleton {b : Paths k N // overlap x y a b = univ} := ⟨by
    intro b c
    have he (d : {b : Paths k N // overlap x y a b = univ}) : a = d.val := by
      funext i
      apply link_target
      have ht : (⟨i.val, by omega⟩ : Fin (k+1)) ∈ overlap x y a d.val := by rw [d.property]; exact mem_univ _
      exact (mem_filter.mp ht).2
    exact Subtype.ext ((he b).symm.trans (he c))⟩
  simpa using Fintype.card_le_of_injective
    (fun _ : {b : Paths k N // overlap x y a b = univ} => ()) (fun b c _ => Subsingleton.elim b c)

set_option maxHeartbeats 400000 in
theorem proper_overlap {k N : ℕ} (x y : Fin N) (a : Paths k N) (T : Finset (Fin (k+1)))
    (hT : T ≠ univ) : Fintype.card {b : Paths k N // overlap x y a b = T} ≤ N ^ (k-T.card) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : Fin (k+1), m ∉ T := by
    by_contra! h
    exact hT (eq_univ_of_forall h)
  let f (j : T) : Fin k := if h : j.val.val < m.val then ⟨j.val.val, by omega⟩ else
    ⟨j.val.val - 1, by
      have hj := j.val.isLt
      have hne : j.val.val ≠ m.val := fun e => hm (Fin.ext e ▸ j.property)
      omega⟩
  have fv (j : T) : (f j).val = if j.val.val < m.val then j.val.val else j.val.val - 1 := by
    by_cases h : j.val.val < m.val
    · rw [if_pos h]
      dsimp only [f]
      rw [dif_pos h]
    · rw [if_neg h]
      dsimp only [f]
      rw [dif_neg h]
  have inj : Function.Injective f := by
    intro i j h
    have hi : i.val.val ≠ m.val := fun e => hm (Fin.ext e ▸ i.property)
    have hj : j.val.val ≠ m.val := fun e => hm (Fin.ext e ▸ j.property)
    have he : (f i).val = (f j).val := congrArg Fin.val h
    rw [fv i, fv j] at he
    apply Subtype.ext
    apply Fin.ext
    split_ifs at he <;> omega
  let S : Finset (Fin k) := Finset.univ.image f
  have hS : S.card = T.card := by simp [S, Finset.card_image_of_injective _ inj]
  have hf (b : {b : Paths k N // overlap x y a b = T}) (i : Fin k) (hi : i ∈ S) : a i = b.val i := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    have hj : j.val ∈ overlap x y a b.val := by rw [b.property]; exact j.property
    have he := (mem_filter.mp hj).2
    dsimp [f]
    split
    · exact link_target x y a b.val _ he
    · apply link_source x y a b.val
      have hne : j.val.val ≠ m.val := fun e => hm (Fin.ext e ▸ j.property)
      have hcast : (⟨j.val.val - 1 + 1, by omega⟩ : Fin (k+1)) = j.val := Fin.ext (by dsimp; omega)
      rwa [hcast]
  let g (b : {b : Paths k N // overlap x y a b = T}) (i : {i : Fin k // i ∉ S}) := b.val i.val
  have hg : Function.Injective g := by
    intro b c h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · exact (hf b i hi).symm.trans (hf c i hi)
    · exact congrFun h ⟨i, hi⟩
  have H := Fintype.card_le_of_injective g hg
  simpa [Fintype.card_fun, Fintype.card_subtype_compl, hS] using H

set_option maxHeartbeats 600000 in
theorem row_bound {k N : ℕ} (x y : Fin N) (a : Paths k N) (p : ℝ) (hp : 0 ≤ p)
    (h : 1 ≤ (N : ℝ)*p) :
    (∑ b : Paths k N, p^(2*(k+1)-(overlap x y a b).card)) ≤
      (N : ℝ)^k*p^(2*(k+1)) + p^(k+1) + (2 : ℝ)^(k+1)*((N : ℝ)^k*p^(2*(k+1))/((N : ℝ)*p)) := by
  classical
  let B := (N : ℝ)^k*p^(2*(k+1))
  let D := (N : ℝ)*p
  have hD : 0 < D := zero_lt_one.trans_le h
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let bound (T : Finset (Fin (k+1))) : ℝ :=
    (if T = ∅ then B else 0) + (if T = univ then p^(k+1) else 0) + B/D
  have hrow (T : Finset (Fin (k+1))) :
      (∑ b : {b : Paths k N // overlap x y a b = T}, p^(2*(k+1)-(overlap x y a b.val).card)) ≤ bound T := by
    have he : (∑ b : {b : Paths k N // overlap x y a b = T}, p^(2*(k+1)-(overlap x y a b.val).card)) =
        (Fintype.card {b : Paths k N // overlap x y a b = T} : ℝ) * p^(2*(k+1)-T.card) := by
      calc _ = ∑ _ : {b : Paths k N // overlap x y a b = T}, p^(2*(k+1)-T.card) := by
             apply Finset.sum_congr rfl
             intro b _
             rw [b.property]
           _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    rw [he]
    have hnon : 0 ≤ B/D := div_nonneg hB hD.le
    by_cases hu : T = univ
    · subst T
      have hf : (Fintype.card {b : Paths k N // overlap x y a b = univ} : ℝ) ≤ 1 := by exact_mod_cast full_overlap x y a
      have hc : 2*(k+1) - (univ : Finset (Fin (k+1))).card = k+1 := by simp; omega
      rw [hc]
      have hh := mul_le_mul_of_nonneg_right hf (pow_nonneg hp (k+1))
      have hne : (univ : Finset (Fin (k+1))) ≠ ∅ := Finset.univ_nonempty.ne_empty
      simp only [bound, hne, ↓reduceIte, zero_add]
      linarith
    · have hf : (Fintype.card {b : Paths k N // overlap x y a b = T} : ℝ) ≤ (N : ℝ)^(k-T.card) := by
        exact_mod_cast proper_overlap x y a T hu
      have hi := mul_le_mul_of_nonneg_right hf (pow_nonneg hp (2*(k+1)-T.card))
      by_cases hz : T = ∅
      · subst T
        simp only [card_empty, Nat.sub_zero] at hi ⊢
        simp only [bound, hu, ↓reduceIte, add_zero]
        change _ ≤ B + B/D
        exact hi.trans (le_add_of_nonneg_right hnon)
      · have hs : T.card ≤ k := by
          have hh := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ T, hu⟩)
          simp only [Finset.card_univ, Fintype.card_fin] at hh
          omega
        have ht : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
        have heq : (N : ℝ)^(k-T.card) * p^(2*(k+1)-T.card) * D^T.card = B := by
          dsimp [D, B]
          rw [mul_pow]
          calc _ = ((N : ℝ)^(k-T.card) * (N : ℝ)^T.card) * (p^(2*(k+1)-T.card)*p^T.card) := by ring
               _ = _ := by rw [← pow_add, ← pow_add, Nat.sub_add_cancel hs, Nat.sub_add_cancel (by omega : T.card ≤ 2*(k+1))]
        simp only [bound, hz, hu, ↓reduceIte, zero_add]
        refine hi.trans ((le_div_iff₀ hD).mpr ?_)
        calc _ ≤ (N : ℝ)^(k-T.card) * p^(2*(k+1)-T.card) * D^T.card :=
               mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ h ht) (by positivity)
             _ = _ := heq
  rw [← Fintype.sum_fiberwise (overlap x y a)]
  refine (Finset.sum_le_sum (fun T _ => hrow T)).trans ?_
  change (∑ T, bound T) ≤ B + p^(k+1) + (2 : ℝ)^(k+1)*(B/D)
  simp [bound, Finset.sum_add_distrib, Fintype.card_finset, nsmul_eq_mul]

def hit {k N : ℕ} (x y : Fin N) (a : Paths k N) : Set (W (PermissibleEdge (k+2) N)) :=
  {w | ∀ j, w (link x y a j) = true}

theorem hit_eq {k N : ℕ} (x y : Fin N) (a : Paths k N) :
    hit x y a = {w | ∀ e ∈ links x y a, w e = true} := by
  ext w
  change (∀ j, w (link x y a j) = true) ↔ (∀ e ∈ links x y a, w e = true)
  constructor
  · intro h e he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    exact h j
  · intro h j
    exact h _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)

theorem hit_prob {k N : ℕ} (x y : Fin N) (a : Paths k N) (p : Set.Icc (0 : ℝ) 1) :
    (edgeμ _ p).real (hit x y a) = (p : ℝ)^(k+1) := by
  rw [hit_eq, cylinder, links_card]

theorem hit_pair_prob {k N : ℕ} (x y : Fin N) (a b : Paths k N) (p : Set.Icc (0 : ℝ) 1) :
    (edgeμ _ p).real (hit x y a ∩ hit x y b) = (p : ℝ)^(2*(k+1)-(overlap x y a b).card) := by
  have he : hit x y a ∩ hit x y b = {w | ∀ e ∈ links x y a ∪ links x y b, w e = true} := by
    rw [hit_eq, hit_eq]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
    constructor
    · rintro ⟨ha, hb⟩ e (h | h)
      · exact ha _ h
      · exact hb _ h
    · exact fun h => ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩
  rw [he, cylinder, link_union_card]

theorem low_of_moments (m D C q v : ℝ) (hm : 0 < m) (hd : 0 < D) (hc : 0 ≤ C)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (h : m^2 ≤ q*v) (hv : v ≤ m^2*(1+C/D)+m) :
    1-C/D-1/m ≤ q := by
  have hlarge := h.trans (mul_le_mul_of_nonneg_left hv hq)
  have heq : q * (m^2*(1+C/D)+m) = q*(1+C/D+1/m)*m^2 := by
    field_simp [hm.ne']
  rw [heq] at hlarge
  have hbig : 1 ≤ q * (1+C/D+1/m) := by
    apply (le_of_mul_le_mul_right ?_ (sq_pos_of_pos hm))
    simpa only [one_mul] using hlarge
  have he := mul_le_mul_of_nonneg_right hq1 (show 0 ≤ C/D+1/m by positivity)
  nlinarith only [hbig, he]

set_option maxHeartbeats 600000 in
theorem fixed_bounds {k N : ℕ} (hN : 0 < N) (x y : Fin N) (p : Set.Icc (0 : ℝ) 1) :
    let q := (edgeμ _ p).real (⋃ a, hit (k := k) x y a)
    let m := (N : ℝ)^k * (p : ℝ)^(k+1)
    let D := (N : ℝ) * (p : ℝ)
    0 ≤ q ∧ q ≤ m ∧ q ≤ 1 ∧ (1 ≤ D → 1 - (2 : ℝ)^(k+1)/D - 1/m ≤ q) := by
  letI : MeasurableSpace Bool := ⊤
  letI : MeasurableSingletonClass Bool := ⟨fun _ => trivial⟩
  let μ := edgeμ (PermissibleEdge (k+2) N) p
  let q := μ.real (⋃ a, hit (k := k) x y a)
  let m := (N : ℝ)^k * (p : ℝ)^(k+1)
  let D := (N : ℝ) * (p : ℝ)
  let C := (2 : ℝ)^(k+1)
  change 0 ≤ q ∧ q ≤ m ∧ q ≤ 1 ∧ (1 ≤ D → 1-C/D-1/m ≤ q)
  have hq : 0 ≤ q := measureReal_nonneg
  have hq1 : q ≤ 1 := measureReal_le_one
  have H := moments μ (hit (k := k) x y)
  have hfirst : (∑ a : Paths k N, μ.real (hit x y a)) = m := by
    simp [μ, m, hit_prob, nsmul_eq_mul]
  dsimp only at H
  rw [hfirst] at H
  refine ⟨hq, H.1, hq1, fun h => ?_⟩
  have hD : 0 < D := zero_lt_one.trans_le h
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hp : 0 < (p : ℝ) := (mul_pos_iff_of_pos_left hn).mp hD
  have hm : 0 < m := by dsimp [m]; positivity
  apply low_of_moments m D C q _ hm hD (by dsimp [C]; positivity) hq hq1 H.2
  simp only [μ, hit_pair_prob]
  let B := (N : ℝ)^k * (p : ℝ)^(2*(k+1))
  calc _ ≤ ∑ _ : Paths k N, (B + (p : ℝ)^(k+1) + C*(B/D)) :=
           Finset.sum_le_sum (fun a _ => row_bound x y a _ p.property.1 h)
       _ = _ := by
           simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
           dsimp [m, B, C]
           rw [Nat.mul_comm 2 (k+1), pow_mul]
           simp only [div_eq_mul_inv]
           ring

theorem splice_paths (k N : ℕ) (hN : 0 < N) (p : Set.Icc (0 : ℝ) 1) (l u : ℝ)
    (h : ∀ x y : Fin N, l ≤ (edgeμ _ p).real (⋃ a, hit (k := k) x y a) ∧
                          (edgeμ _ p).real (⋃ a, hit (k := k) x y a) ≤ u) :
    l ≤ connectionProbability (k+2) N (by omega) p ∧ connectionProbability (k+2) N (by omega) p ≤ u := by
  letI : MeasurableSpace Bool := ⊤
  letI : MeasurableSpace (Fin N) := ⊤
  letI : MeasurableSingletonClass Bool := ⟨fun _ => trivial⟩
  letI : MeasurableSingletonClass (Fin N) := ⟨fun _ => trivial⟩
  let ν : Measure (Fin N) := uniformOn Set.univ
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  haveI : IsProbabilityMeasure ν := by
    dsimp [ν]
    exact isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  let F (z : Fin N × Fin N) := ⋃ a, hit (k := k) z.1 z.2 a
  have hb := splice (edgeμ (PermissibleEdge (k+2) N) p) (ν.prod ν) F l u
    (fun z => (h z.1 z.2).1) (fun z => (h z.1 z.2).2)
  have he : connectionProbability (k+2) N (by omega) p =
      ((edgeμ (PermissibleEdge (k+2) N) p).prod (ν.prod ν)).real {ω | ω.1 ∈ F ω.2} := by
    unfold connectionProbability
    change ((edgeμ (PermissibleEdge (k+2) N) p).prod (ν.prod ν)).real _ = _
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, F, Set.mem_iUnion, hit]
    constructor
    · rintro ⟨b, hx, hy, hpath⟩
      let a (i : Fin k) := b ⟨i.val+1, by omega⟩
      have hv (j : Fin (k+2)) : vertex ω.2.1 ω.2.2 a j = b j := by
        unfold vertex
        split
        · rename_i h0
          have he : j = ⟨0, by omega⟩ := Fin.ext h0
          rw [he]
          exact hx.symm
        · rename_i h0
          split
          · apply congrArg b
            apply Fin.ext
            dsimp [a]
            omega
          · rename_i hj
            have he : j = ⟨k+2-1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
            rw [he]
            exact hy.symm
      exact ⟨a, fun j => by simpa only [link, hv] using hpath j⟩
    · rintro ⟨a, ha⟩
      refine ⟨vertex ω.2.1 ω.2.2 a, ?_, ?_, ha⟩
      · simp [vertex]
      · unfold vertex
        have h₀ : k+2-1 ≠ 0 := by omega
        have h₁ : ¬ k+2-1 ≤ k := by omega
        rw [dif_neg h₀] <;> rw [dif_neg h₁]
  rwa [← he] at hb

theorem ratio_pow (k N : ℕ) (hN : 0 < N) (p : ℝ) :
    (p / threshold (k+2) N) ^ (k+1) = (N : ℝ)^k * p^(k+1) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have ht : threshold (k+2) N = (N : ℝ) ^ (-(k : ℝ) / ((k : ℝ)+1)) := by
    unfold threshold
    push_cast
    congr 1
    ring_nf
  rw [ht, div_eq_mul_inv, ← Real.rpow_neg hn.le, neg_div, neg_neg, mul_pow]
  have he : ((N : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1))) ^ (k+1) = (N : ℝ) ^ k := by
    rw [← Real.rpow_mul_natCast hn.le]
    rw [Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ hk, Real.rpow_natCast]
  rw [he, mul_comm]

theorem threshold_mul_ge (k N : ℕ) (hN : 0 < N) : 1 ≤ (N : ℝ) * threshold (k+2) N := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have ht : threshold (k+2) N = (N : ℝ) ^ (-(k : ℝ) / ((k : ℝ)+1)) := by
    unfold threshold
    push_cast
    congr 1
    ring_nf
  have hd : 0 < (k : ℝ) + 1 := by positivity
  have hh : -(1:ℝ) ≤ -(k:ℝ)/((k:ℝ)+1) := (le_div_iff₀ hd).2 (by linarith)
  calc 1 ≤ (N:ℝ) ^ (1 + (-(k:ℝ)/((k:ℝ)+1))) := Real.one_le_rpow hn (by linarith)
       _ = _ := by rw [Real.rpow_add (by linarith : 0 < (N:ℝ)), Real.rpow_one, ht]

theorem conclude (k : ℕ) (p : ℕ+ → Set.Icc (0 : ℝ) 1) (q : ℕ+ → ℝ)
    (h0 : ∀ N : ℕ+, 0 ≤ q N ∧ q N ≤ (N : ℕ)^k * (p N : ℝ)^(k+1))
    (h1 : ∀ N : ℕ+, q N ≤ 1)
    (h2 : ∀ N : ℕ+, 1 ≤ (N : ℕ) * (p N : ℝ) →
      1 - (2 : ℝ)^(k+1) / ((N : ℕ) * (p N : ℝ)) - 1 / ((N : ℕ)^k * (p N : ℝ)^(k+1)) ≤ q N) :
    let r := fun N : ℕ+ => (p N : ℝ) / threshold (k+2) N.val
    (Tendsto r atTop (𝓝 0) → Tendsto q atTop (𝓝 0)) ∧
      (Tendsto r atTop atTop → Tendsto q atTop (𝓝 1)) := by
  dsimp only
  let r := fun N : ℕ+ => (p N : ℝ) / threshold (k+2) N.val
  let m := fun N : ℕ+ => ((N : ℕ) : ℝ)^k * (p N : ℝ)^(k+1)
  let b := fun N : ℕ+ => ((N : ℕ) : ℝ) * (p N : ℝ)
  have hm : ∀ N, r N ^ (k+1) = m N := fun N => ratio_pow k N.val N.pos _
  have hb : ∀ N, r N ≤ b N := by
    intro N
    have ht : 0 < threshold (k+2) N.val := Real.rpow_pos_of_pos (by exact_mod_cast N.pos) _
    have hp : 0 ≤ (p N : ℝ) := (p N).property.1
    have hv := threshold_mul_ge k N.val N.pos
    apply (div_le_iff₀ ht).2
    calc (p N : ℝ) = (p N : ℝ) * 1 := by ring
         _ ≤ (p N : ℝ) * ((N.val : ℝ) * threshold (k+2) N.val) := mul_le_mul_of_nonneg_left hv hp
         _ = b N * threshold (k+2) N.val := by dsimp [b]; ring
  change (Tendsto r atTop (𝓝 0) → _) ∧ (Tendsto r atTop atTop → _)
  constructor
  · intro ht
    have hm0 : Tendsto m atTop (𝓝 0) := by simpa [hm] using ht.pow (k+1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm0
      (fun N => (h0 N).1) (fun N => (h0 N).2)
  · intro ht
    have hmt : Tendsto m atTop atTop := (tendsto_pow_atTop (by omega : k+1 ≠ 0)).comp ht |>.congr hm
    have hbt : Tendsto b atTop atTop := tendsto_atTop_mono hb ht
    have ha : Tendsto (fun N => (2 : ℝ)^(k+1) / b N) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hbt).const_mul ((2 : ℝ)^(k+1))
    have hc : Tendsto (fun N => 1 / m N) atTop (𝓝 0) := by
      simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp hmt
    have hl : Tendsto (fun N => 1 - (2 : ℝ)^(k+1) / b N - 1 / m N) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ha |>.sub hc
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    · filter_upwards [hbt.eventually_ge_atTop 1] with N hn
      exact h2 N hn
    · exact Eventually.of_forall h1

end OMA.S_mo_313863

open OMA.S_mo_313863

theorem OMA.solution : type_of% @OMA.S_mo_313863.main := by
  intro M hM p
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, M = k+2 := ⟨M-2, by omega⟩
  apply conclude k p
  · intro N
    exact splice_paths k N.val N.pos (p N) 0 _ (fun x y =>
      let h := fixed_bounds (k := k) N.pos x y (p N)
      ⟨h.1, h.2.1⟩)
  · intro N
    exact (splice_paths k N.val N.pos (p N) 0 1 (fun x y =>
      let h := fixed_bounds (k := k) N.pos x y (p N)
      ⟨h.1, h.2.2.1⟩)).2
  · intro N hd
    exact (splice_paths k N.val N.pos (p N) _ 1 (fun x y =>
      let h := fixed_bounds (k := k) N.pos x y (p N)
      ⟨h.2.2.2 hd, h.2.2.1⟩)).1
