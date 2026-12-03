import OMAStatements.S_mo_209676

open scoped BigOperators
open Finset OMA.S_mo_209676

namespace OMA.Cube
variable {α : Type*} [DecidableEq α]

def Sinks {R : Type*} (b : α → Finset α → R) : Prop :=
  ∀ (a t : Finset α), Disjoint a t → t.Nonempty →
    ∃ i ∈ t, ∀ j ∈ t, b j (insert i a) = b j a

def out (b : α → Finset α → Bool) (a s : Finset α) (i : α) : Bool :=
  (decide (i ∈ s)) ^^ b i (a ∪ s)

def hits (b : α → Finset α → Bool) (a t s : Finset α) (z : α → Bool) : ℤ := by
  classical
  exact if ∀ i ∈ t, out b a s i = z i then 1 else 0

def count (b : α → Finset α → Bool) (a t : Finset α) (z : α → Bool) : ℤ :=
  ∑ s ∈ t.powerset, hits b a t s z

lemma splitHits (b : α → Finset α → Bool) (a t s : Finset α) (z : α → Bool)
    (i : α) (hi : i ∉ t) :
    hits b a (insert i t) s z + hits b a (insert i t) s (Function.update z i (!z i)) =
    hits b a t s z := by
  classical
  have hh : (∀ j ∈ t, out b a s j = Function.update z i (!z i) j) ↔
      (∀ j ∈ t, out b a s j = z j) := by
    apply forall₂_congr
    intro j hj
    rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
  simp only [hits, Finset.forall_mem_insert, hh, Function.update_self]
  cases z i <;> cases out b a s i <;> simp

lemma shiftHits (b : α → Finset α → Bool) (a t s : Finset α) (z : α → Bool)
    (i : α) (hi : i ∉ t) : hits b a t (insert i s) z = hits b (insert i a) t s z := by
  classical
  have he : a ∪ insert i s = insert i a ∪ s := by ext j; simp
  apply if_congr
  · apply forall₂_congr
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [out, hji, he]
  · simp
  · simp

lemma splitCount (b : α → Finset α → Bool) (a t : Finset α) (z : α → Bool)
    (i : α) (hi : i ∉ t) :
    count b a (insert i t) z + count b a (insert i t) (Function.update z i (!z i)) =
    count b a t z + count b (insert i a) t z := by
  unfold count
  rw [← Finset.sum_add_distrib, Finset.sum_powerset_insert hi]
  simp only [splitHits b a t _ z i hi, shiftHits b a t _ z i hi]

lemma hit_le_count (b : α → Finset α → Bool) (a t s : Finset α) (z : α → Bool)
    (hs : s ⊆ t) : hits b a t s z ≤ count b a t z := by
  apply Finset.single_le_sum _ (Finset.mem_powerset.mpr hs)
  intro v hv
  unfold hits
  split <;> norm_num

lemma count_one (b : α → Finset α → Bool) (hb : Sinks b) (t a : Finset α)
    (ha : Disjoint a t) (z : α → Bool) : count b a t z = 1 := by
  classical
  induction t using Finset.strongInductionOn generalizing a z
  rename_i t ih
  by_cases ht : t.Nonempty
  · have pair (i) (hi : i ∈ t) (w : α → Bool) :
        count b a t w + count b a t (Function.update w i (!w i)) = 2 := by
      have he := Finset.erase_ssubset hi
      have h₀ : Disjoint a (t.erase i) := ha.mono_right (Finset.erase_subset _ _)
      have h₁ : Disjoint (insert i a) (t.erase i) := by
        rw [Finset.disjoint_insert_left]
        exact ⟨Finset.notMem_erase _ _, h₀⟩
      have hh := splitCount b a (t.erase i) w i (Finset.notMem_erase _ _)
      rw [Finset.insert_erase hi, ih _ he _ h₀, ih _ he _ h₁] at hh
      exact hh
    obtain ⟨i, hi, hb₀⟩ := hb a t ha ht
    let w := out b a ∅
    have h₀ : 1 ≤ count b a t w := by
      simpa [hits, w] using hit_le_count b a t ∅ w (Finset.empty_subset t)
    have h₁ : 1 ≤ count b a t (Function.update w i (!w i)) := by
      have hmatch : ∀ j ∈ t, out b a {i} j = Function.update w i (!w i) j := by
        intro j hj
        have he : a ∪ {i} = insert i a := by ext k; simp
        by_cases hji : j = i
        · subst j
          simp [out, w, he, hb₀ i hi]
        · simp [out, w, he, hb₀ j hj, hji]
      have hh := hit_le_count b a t {i} (Function.update w i (!w i))
        (Finset.singleton_subset_iff.mpr hi)
      unfold hits at hh
      rw [if_pos hmatch] at hh
      exact hh
    have hw : count b a t w = 1 := by linarith [pair i hi w]
    have reach (u : Finset α) (hu : u ⊆ t) :
        count b a t (fun j => if j ∈ u then z j else w j) = 1 := by
      induction u using Finset.induction_on with
      | empty => simpa using hw
      | @insert j v hj ihv =>
        have hjt := hu (Finset.mem_insert_self j v)
        have ihv := ihv (Finset.subset_insert j v |>.trans hu)
        by_cases hz : z j = w j
        · convert ihv using 2
          funext k
          by_cases hkj : k = j
          · subst k; simp [hj, hz]
          · simp [hkj]
        · have hh := pair j hjt (fun k => if k ∈ v then z k else w k)
          rw [ihv] at hh
          have he : Function.update (fun k => if k ∈ v then z k else w k) j
              (!(if j ∈ v then z j else w j)) = (fun k => if k ∈ insert j v then z k else w k) := by
            funext k
            by_cases hkj : k = j
            · subst k
              have hn : (!w j) = z j := Bool.not_eq.mpr (Ne.symm hz)
              simp only [Function.update_self, if_neg hj, Finset.mem_insert_self, if_true, hn]
            · simp [hkj]
          rw [he] at hh
          linarith
    have he := reach t (fun _ h => h)
    unfold count at he ⊢
    rw [← he]
    apply Finset.sum_congr rfl
    intro s hs
    simp only [hits]
    apply if_congr
    · exact forall₂_congr fun j hj => by simp [hj]
    · rfl
    · rfl
  · have he : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    simp [he, count, hits]

def bit {R : Type*} [Zero R] [One R] (b : Bool) : R := if b then 1 else 0

lemma sign_prod {R : Type*} [CommRing R] (s t : Finset α) (hs : s ⊆ t) :
    (∏ i ∈ t, if i ∈ s then (-1 : R) else 1) = (-1 : R) ^ s.card := by
  rw [← Finset.prod_subset hs (fun i _ hi => if_neg hi)]
  simp

lemma sign_convert {R : Type*} [CommRing R] {m n : ℕ} (hm : m ≤ n) :
    (-1 : R)^n * (-1 : R)^m = (-1 : R)^(n-m) := by
  conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add]
  rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

lemma bool_sum (b : α → Finset α → Bool) (t : Finset α) (ht : t.Nonempty)
    (hc : ∀ u : Finset α, count b ∅ u (fun _ => false) = 1) :
    ∑ s ∈ t.powerset, (-1 : ℤ) ^ (t.card - s.card) * ∏ i ∈ t, bit (b i s) = 0 := by
  classical
  let f (s : Finset α) (i : α) : ℤ := if i ∈ s then 0 else 1
  let g (s : Finset α) (i : α) : ℤ := if out b ∅ s i = false then 1 else 0
  have hg (s u : Finset α) : (∏ i ∈ u, g s i) = hits b ∅ u s (fun _ => false) := by
    by_cases h : ∀ i ∈ u, out b ∅ s i = false
    · simp only [hits, if_pos h]
      apply Finset.prod_eq_one
      intro i hi
      simp [g, h i hi]
    · obtain ⟨i, hi, hn⟩ : ∃ i ∈ u, out b ∅ s i ≠ false := by push Not at h; exact h
      rw [Finset.prod_eq_zero hi (show g s i = 0 by simp [g, hn])]
      exact (if_neg h).symm
  have hl (s : Finset α) (hs : s ∈ t.powerset) :
      (-1 : ℤ) ^ s.card * (∏ i ∈ t, bit (b i s)) = ∏ i ∈ t, (f s i - g s i) := by
    rw [← sign_prod s t (Finset.mem_powerset.mp hs), ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : i ∈ s <;> cases hb : b i s <;> simp [f, g, out, bit, h, hb]
  have inner (u : Finset α) (hu : u ∈ t.powerset) :
      (∑ s ∈ t.powerset, ((-1 : ℤ) ^ u.card * ∏ i ∈ t \ u, f s i) * ∏ i ∈ u, g s i) = (-1)^u.card := by
    rw [← Finset.sum_subset (Finset.powerset_mono.mpr (Finset.mem_powerset.mp hu))]
    · simp_rw [mul_assoc, ← Finset.mul_sum]
      have he : (∑ s ∈ u.powerset, (∏ i ∈ t \ u, f s i) * ∏ i ∈ u, g s i) = 1 := by
        rw [← hc u]
        apply Finset.sum_congr rfl
        intro s hs
        have hf : (∏ i ∈ t \ u, f s i) = 1 := by
          apply Finset.prod_eq_one
          intro i hi
          have hn : i ∉ s := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_powerset.mp hs h)
          simp [f, hn]
        rw [hf, one_mul, hg]
      rw [he, mul_one]
    · intro s hs hsu
      obtain ⟨i, hi, hniu⟩ : ∃ i ∈ s, i ∉ u := by simpa [Finset.subset_iff] using hsu
      have hit : i ∈ t \ u := Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hs hi, hniu⟩
      rw [Finset.prod_eq_zero hit (show f s i = 0 by simp [f, hi]), mul_zero, zero_mul]
  have hzero : (∑ s ∈ t.powerset, (-1 : ℤ) ^ s.card * ∏ i ∈ t, bit (b i s)) = 0 := by
    calc
      _ = ∑ s ∈ t.powerset, ∏ i ∈ t, (f s i - g s i) := Finset.sum_congr rfl hl
      _ = ∑ u ∈ t.powerset, (-1 : ℤ)^u.card := by
        simp_rw [Finset.prod_sub]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl inner
      _ = 0 := by
        obtain ⟨i, hi⟩ := ht
        rw [← Finset.insert_erase hi, Finset.sum_powerset_insert (Finset.notMem_erase _ _)]
        have he : (∑ s ∈ (t.erase i).powerset, (-1 : ℤ) ^ (insert i s).card) =
            -(∑ s ∈ (t.erase i).powerset, (-1 : ℤ) ^ s.card) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro s hs
          have hn : i ∉ s := fun h => Finset.notMem_erase i t (Finset.mem_powerset.mp hs h)
          rw [Finset.card_insert_of_notMem hn, pow_succ, mul_neg_one]
        rw [he, add_neg_cancel]
  calc
    _ = (-1 : ℤ)^t.card * (∑ s ∈ t.powerset, (-1 : ℤ)^s.card * ∏ i ∈ t, bit (b i s)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      rw [← mul_assoc, sign_convert (Finset.card_le_card (Finset.mem_powerset.mp hs))]
    _ = 0 := by rw [hzero, mul_zero]

lemma cube_univ [Fintype α] : (Finset.univ : Finset α).powerset = Finset.univ := by
  ext s
  simp

lemma bool_univ [Fintype α] [Nonempty α] (b : α → Finset α → Bool) (hb : Sinks b) :
    ∑ s : Finset α, (-1 : ℤ) ^ (Fintype.card α - s.card) * ∏ i : α, bit (b i s) = 0 := by
  have h := bool_sum b Finset.univ Finset.univ_nonempty
    (fun u => count_one b hb u ∅ (by simp) _)
  rwa [cube_univ, Finset.card_univ] at h

@[simp] lemma bit_cast (b : Bool) : ((bit b : ℤ) : ℝ) = bit b := by cases b <;> simp [bit]

lemma real_sum [Fintype α] [Nonempty α] (b : α → Finset α → ℝ) (hb : Sinks b) :
    ∑ s : Finset α, (-1 : ℝ) ^ (Fintype.card α - s.card) * ∏ i : α, b i s = 0 := by
  classical
  let v : Finset ℝ := (Finset.univ : Finset (α × Finset α)).image (fun p => b p.1 p.2)
  have hv (i : α) (s : Finset α) : b i s ∈ v := Finset.mem_image_of_mem _ (Finset.mem_univ (i,s))
  let c (p : α → ℝ) (i : α) (s : Finset α) : Bool := decide (b i s = p i)
  have cs (p : α → ℝ) : Sinks (c p) := by
    intro a t ha ht
    obtain ⟨i, hi, h⟩ := hb a t ha ht
    exact ⟨i, hi, fun j hj => by simp [c, h j hj]⟩
  have hc (p : α → ℝ) :
      (∑ s : Finset α, (-1 : ℝ) ^ (Fintype.card α - s.card) * ∏ i : α, bit (c p i s)) = 0 := by
    have hh := congrArg (Int.cast : ℤ → ℝ) (bool_univ (c p) (cs p))
    simpa using hh
  have hex (s : Finset α) : (∏ i : α, b i s) =
      ∑ p ∈ Fintype.piFinset (fun _ : α => v), (∏ i : α, p i) * ∏ i : α, bit (c p i s) := by
    simp_rw [← Finset.prod_mul_distrib]
    rw [Finset.sum_prod_piFinset v (fun i x => x * bit (decide (b i s = x)))]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.sum_eq_single_of_mem (b i s) (hv i s)]
    · simp [bit]
    · intro x hx hne
      simp [bit, Ne.symm hne]
  simp_rw [hex, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p hp
  simp_rw [mul_left_comm ((-1 : ℝ) ^ (_ - _)), ← Finset.mul_sum, hc, mul_zero]

lemma sink_rank {R : Type*} {b : α → Finset α → R} {β : Type*} [LinearOrder β]
    (hr : ∀ s, ∃ r : α → β, ∀ i j, b j (insert i s) ≠ b j s → r i < r j) : Sinks b := by
  intro a t ha ht
  obtain ⟨r, hr⟩ := hr a
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image t r ht
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hn
  exact (not_lt_of_ge (hmax j hj)) (hr i j hn)

lemma sinks_cycle (b : α → Finset α → ℝ)
    (hb : ∀ a i tail, (List.zipWith (fun j k => b k (insert j a) - b k a)
      (i :: tail) (tail ++ [i])).prod = 0) : Sinks b := by
  classical
  intro a t ha ht
  let v (i j : α) := b j (insert i a) - b j a
  let r (i j : α) := v i j ≠ 0
  have chain {i j : α} (h : Relation.TransGen r i j) : ∃ tail : List α,
      (List.zipWith v (i :: tail) (tail ++ [j])).prod ≠ 0 := by
    induction h using Relation.TransGen.head_induction_on with
    | single h => exact ⟨[], by simpa using h⟩
    | @head x y hxy hyj ih =>
      obtain ⟨tail, hh⟩ := ih
      exact ⟨y :: tail, by simpa only [List.cons_append, List.zipWith_cons_cons, List.prod_cons] using mul_ne_zero hxy hh⟩
  have irr (i : α) : ¬ Relation.TransGen r i i := by
    intro h
    obtain ⟨tail, hh⟩ := chain h
    exact hh (hb a i tail)
  let S (i : α) := t.filter (fun j => j = i ∨ Relation.TransGen r i j)
  obtain ⟨i, hi, hm⟩ := Finset.exists_min_image t (fun i => (S i).card) ht
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hn
  have hij : r i j := sub_ne_zero.mpr hn
  have hsub : S j ⊆ S i := by
    intro k hk
    obtain ⟨hkt, hk⟩ := Finset.mem_filter.mp hk
    apply Finset.mem_filter.mpr
    refine ⟨hkt, Or.inr ?_⟩
    rcases hk with rfl | hk
    · exact .single hij
    · exact hk.head hij
  have hnsub : ¬ S i ⊆ S j := by
    intro hh
    have hit : i ∈ S i := Finset.mem_filter.mpr ⟨hi, Or.inl rfl⟩
    rcases (Finset.mem_filter.mp (hh hit)).2 with he | he
    · exact irr i (.single (he ▸ hij))
    · exact irr i (he.head hij)
  have hlt := Finset.card_lt_card (ssubset_iff_subset_not_subset.mpr ⟨hsub, hnsub⟩)
  exact (not_lt_of_ge (hm j hj)) hlt

lemma omaAllFinite {β : Type*} [Fintype β] (p : β → Bool) :
    allFinite p = true ↔ ∀ a, p a = true := by
  classical
  simp [allFinite, Finset.filter_eq_empty_iff]

lemma symbolic (n : ℕ) [Nonempty (Fin n)] : symbolicCheck n = true := by
  classical
  unfold symbolicCheck
  rw [omaAllFinite]
  intro b
  dsimp only
  split
  · rename_i h
    have ranks (s : Finset (Fin n)) : ∃ r : Fin n → Fin n,
        ∀ i j, b j (insert i s) ≠ b j s → r i < r j := by
      simp [omaAllFinite] at h
      obtain ⟨_, hh⟩ := h
      have hx := hh s
      simp only [Bool.eq_false_iff, Ne, omaAllFinite] at hx
      push Not at hx
      obtain ⟨r, hr⟩ := hx
      refine ⟨r, ?_⟩
      simpa [omaAllFinite, or_iff_not_imp_left] using hr
    have hz := bool_univ b (sink_rank ranks)
    simp only [Fintype.card_fin, bit] at hz
    rw [hz]
    rfl
  · rfl

variable {Y : Type*}

def cp {M : Type*} [Monoid M] (F : α → M) (hF : ∀ i j, Commute (F i) (F j))
    (s : Finset α) : M := s.noncommProd F (fun i _ j _ _ => hF i j)

@[simp] lemma cp_empty {M : Type*} [Monoid M] (F : α → M) (hF : ∀ i j, Commute (F i) (F j)) :
    cp F hF ∅ = 1 := Finset.noncommProd_empty _ _

lemma cp_ins {M : Type*} [Monoid M] (F : α → M) (hF : ∀ i j, Commute (F i) (F j))
    (s : Finset α) (i : α) (hi : i ∉ s) : cp F hF (insert i s) = F i * cp F hF s :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ hi

def T (D : α → AddMonoid.End (Y → ℝ)) (i : α) : AddMonoid.End (Y → ℝ) := 1 + D i

lemma commuteT (D : α → AddMonoid.End (Y → ℝ)) (hD : ∀ i j, Commute (D i) (D j))
    (i j : α) : Commute (T D i) (T D j) := by
  have h := (Commute.one_left (D j)).add_left (hD i j)
  exact (Commute.one_right (T D i)).add_right h

abbrev trans (D : α → AddMonoid.End (Y → ℝ)) (hD : ∀ i j, Commute (D i) (D j)) := cp (T D) (commuteT D hD)

lemma commute_trans (D : α → AddMonoid.End (Y → ℝ)) (hD : ∀ i j, Commute (D i) (D j))
    (s : Finset α) (i : α) : Commute (D i) (trans D hD s) := by
  unfold trans cp
  apply Finset.noncommProd_commute
  intro j hj
  exact (Commute.one_right (D i)).add_right (hD i j)

lemma tmul (D : α → AddMonoid.End (Y → ℝ))
    (h : ∀ i g h, D i (g * h) = g * D i h + h * D i g + D i g * D i h)
    (i : α) (g k : Y → ℝ) : T D i (g * k) = T D i g * T D i k := by
  change g * k + D i (g*k) = (g + D i g) * (k + D i k)
  rw [h]
  ring

lemma trans_mul (D : α → AddMonoid.End (Y → ℝ)) (hD : ∀ i j, Commute (D i) (D j))
    (h : ∀ i g h, D i (g * h) = g * D i h + h * D i g + D i g * D i h)
    (s : Finset α) (g k : Y → ℝ) : trans D hD s (g * k) = trans D hD s g * trans D hD s k := by
  induction s using Finset.induction_on with
  | empty => simp [trans]
  | @insert i s hi ih =>
    simp only [trans, cp_ins _ _ _ _ hi]
    change T D i (trans D hD s (g*k)) = T D i (trans D hD s g) * T D i (trans D hD s k)
    rw [ih, tmul D h]

lemma trans_prod {ι : Type*} [DecidableEq ι] (D : α → AddMonoid.End (Y → ℝ))
    (hD : ∀ i j, Commute (D i) (D j))
    (h : ∀ i g h, D i (g * h) = g * D i h + h * D i g + D i g * D i h)
    (s : Finset α) (t : Finset ι) (ht : t.Nonempty) (f : ι → Y → ℝ) :
    trans D hD s (∏ i ∈ t, f i) = ∏ i ∈ t, trans D hD s (f i) := by
  refine Finset.Nonempty.cons_induction (motive := fun t _ => trans D hD s (∏ i ∈ t, f i) = ∏ i ∈ t, trans D hD s (f i)) ?_ ?_ ht
  · intro i; simp
  · intro i u hi hu ih
    rw [Finset.cons_eq_insert, Finset.prod_insert hi, Finset.prod_insert hi, trans_mul D hD h, ih]

lemma expand_end (D : α → AddMonoid.End (Y → ℝ)) (hD : ∀ i j, Commute (D i) (D j))
    (t : Finset α) (g : Y → ℝ) :
    cp D hD t g = ∑ s ∈ t.powerset, (-1 : ℤ) ^ (t.card - s.card) • trans D hD s g := by
  induction t using Finset.induction_on with
  | empty => simp [trans]
  | @insert i t hi ih =>
    rw [cp_ins D hD t i hi]
    change D i (cp D hD t g) = _
    rw [ih, map_sum, Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    have hst := Finset.mem_powerset.mp hs
    have his : i ∉ s := fun h => hi (hst h)
    have hc := Finset.card_le_card hst
    rw [map_zsmul, Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem his,
      show t.card + 1 - (s.card + 1) = t.card - s.card by omega,
      show t.card + 1 - s.card = (t.card - s.card) + 1 by omega,
      pow_succ, mul_neg_one, neg_smul]
    simp only [trans, cp_ins _ _ _ _ his]
    change (-1 : ℤ) ^ (t.card - s.card) • D i (trans D hD s g) =
      -((-1 : ℤ) ^ (t.card - s.card) • trans D hD s g) +
      (-1 : ℤ) ^ (t.card - s.card) • (trans D hD s g + D i (trans D hD s g))
    rw [smul_add, neg_add_cancel_left]

lemma list_end {n : ℕ} (D : Fin n → AddMonoid.End (Y → ℝ)) (hD : ∀ i j, Commute (D i) (D j)) :
    cp D hD Finset.univ = (List.ofFn D).prod := by
  have he : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  rw [← he]
  calc
    _ = (List.map D (List.finRange n)).prod := Finset.noncommProd_toFinset _ _ _ (List.nodup_finRange n)
    _ = _ := by simp [List.finRange, List.map_ofFn, Function.comp_def]

lemma zip_eval {ι : Type*} (G : (Y → ℝ) → (Y → ℝ)) (hm : ∀ g k, G (g * k) = G g * G k)
    (u : ι → ι → Y → ℝ) (y : Y) (l m : List ι) (h : l.length = m.length) (hl : l ≠ []) :
    (List.zipWith (fun i j => G (u i j) y) l m).prod = G (List.zipWith u l m).prod y := by
  induction l generalizing m with
  | nil => contradiction
  | cons i l ih =>
    cases m with
    | nil => simp at h
    | cons j m =>
      cases l with
      | nil => cases m <;> simp_all
      | cons k l =>
        rw [List.zipWith_cons_cons, List.zipWith_cons_cons, List.prod_cons, List.prod_cons,
          hm, ih m (by simpa using h) (by simp)]
        rfl

lemma zip_zero {ι : Type*} (u v : ι → ι → ℝ) (h : ∀ i j, u i j = 0 → v i j = 0)
    (l m : List ι) (hz : (List.zipWith u l m).prod = 0) : (List.zipWith v l m).prod = 0 := by
  induction l generalizing m with
  | nil => simp at hz
  | cons i l ih =>
    cases m with
    | nil => simp at hz
    | cons j m =>
      simp only [List.zipWith_cons_cons, List.prod_cons, mul_eq_zero] at hz ⊢
      exact hz.imp (h i j) (ih m)

lemma table_cyclic {n : ℕ} (D : Fin n → AddMonoid.End (Y → ℝ)) (f : Fin n → Y → ℝ)
    (hD : ∀ i j, Commute (D i) (D j))
    (hm : ∀ i g h, D i (g * h) = g * D i h + h * D i g + D i g * D i h)
    (hc : ∀ (i : Fin n) (tail : List (Fin n)),
      (List.zipWith (fun j k => D j (f k)) (i :: tail) (tail ++ [i])).prod = 0)
    (y : Y) (s : Finset (Fin n)) (i : Fin n) (tail : List (Fin n)) :
    (List.zipWith (fun j k => trans D hD (insert j s) (f k) y - trans D hD s (f k) y)
      (i :: tail) (tail ++ [i])).prod = 0 := by
  have hz := zip_eval (trans D hD s) (trans_mul D hD hm s)
    (fun j k => D j (f k)) y (i :: tail) (tail ++ [i]) (by simp) (by simp)
  rw [hc, map_zero] at hz
  apply zip_zero _ _ _ _ _ hz
  intro j k hjk
  by_cases hj : j ∈ s
  · rw [Finset.insert_eq_of_mem hj, sub_self]
  · have he := DFunLike.congr_fun (commute_trans D hD s j).eq (f k)
    change D j (trans D hD s (f k)) = trans D hD s (D j (f k)) at he
    simp only [trans, cp_ins _ _ _ _ hj]
    change trans D hD s (f k) y + D j (trans D hD s (f k)) y - trans D hD s (f k) y = 0
    rw [he, hjk, add_zero, sub_self]

end OMA.Cube

open OMA.Cube

theorem OMA.solution : type_of% @OMA.S_mo_209676.main := by
  classical
  intro n hn
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcheck := symbolic n
  refine ⟨hcheck, ⟨?_, fun _ => hcheck⟩⟩
  intro _ Y D f hd hD hm hc
  funext y
  have hs := sinks_cycle (fun j s => trans D hD s (f j) y) (table_cyclic D f hD hm hc y)
  rw [← list_end D hD, expand_end, cube_univ, Finset.card_univ]
  simp only [Finset.sum_apply, Pi.smul_apply, trans_prod D hD hm _ _ Finset.univ_nonempty,
    Finset.prod_apply, Pi.zero_apply]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  exact real_sum _ hs
