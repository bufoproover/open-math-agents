import OMAStatements.S_mo_426884

namespace OMA.S_mo_426884
open Finset PowerSeries
variable {α : Type} [DecidableEq α]

structure Good {α : Type} (s : Finset α) (T : Finset (Finset α)) : Prop where
  inside : ∀ A ∈ T, A.Nonempty ∧ A ⊆ s
  leaves : ∀ i ∈ s, ({i} : Finset α) ∈ T
  lam : ∀ A ∈ T, ∀ B ∈ T, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

noncomputable def tops {α : Type} (T : Finset (Finset α)) : Finset (Finset α) := by
  classical
  exact T.filter fun A => ¬ ∃ B ∈ T, A ⊂ B

noncomputable def below {α : Type} (T : Finset (Finset α)) (A : Finset α) : Finset (Finset α) := by
  classical
  exact T.filter fun B => B ⊂ A

noncomputable def wt {α : Type} (T : Finset (Finset α)) (A : Finset α) : CoeffRing :=
  if A.card = 1 then 1 else -a ((tops (below T A)).card - 1)

noncomputable def pw {α : Type} (T : Finset (Finset α)) : CoeffRing := T.prod (wt T)

@[simp] lemma mem_tops' {T : Finset (Finset α)} {A : Finset α} :
    A ∈ tops T ↔ A ∈ T ∧ ¬ ∃ B ∈ T, A ⊂ B := by
  classical
  simp [tops]

@[simp] lemma mem_below' {T : Finset (Finset α)} {A B : Finset α} :
    B ∈ below T A ↔ B ∈ T ∧ B ⊂ A := by
  classical
  simp [below]

lemma lies_in_top {T : Finset (Finset α)} {A : Finset α} (hA : A ∈ T) :
    ∃ B ∈ tops T, A ⊆ B := by
  classical
  obtain ⟨B, hB, hmax⟩ := exists_max_image (T.filter fun B => A ⊆ B) card
    (⟨A, mem_filter.mpr ⟨hA, Subset.rfl⟩⟩)
  obtain ⟨hBT, hAB⟩ := mem_filter.mp hB
  refine ⟨B, mem_tops'.mpr ⟨hBT, ?_⟩, hAB⟩
  rintro ⟨C, hCT, hBC⟩
  exact (Nat.not_lt_of_ge (hmax C (mem_filter.mpr ⟨hCT, hAB.trans hBC.le⟩))) (card_lt_card hBC)

lemma disj_top {s : Finset α} {T : Finset (Finset α)} (h : Good s T)
    {A B : Finset α} (hA : A ∈ tops T) (hB : B ∈ tops T) (hne : A ≠ B) : Disjoint A B := by
  have ha := mem_tops'.mp hA
  have hb := mem_tops'.mp hB
  rcases h.lam A ha.1 B hb.1 with hab | hba | hd
  · exact False.elim (ha.2 ⟨B, hb.1, lt_of_le_of_ne hab hne⟩)
  · exact False.elim (hb.2 ⟨A, ha.1, lt_of_le_of_ne hba hne.symm⟩)
  · exact hd

lemma top_cover {s : Finset α} {T : Finset (Finset α)} (h : Good s T)
    {i : α} (hi : i ∈ s) : ∃ B ∈ tops T, i ∈ B := by
  obtain ⟨B, hB, hinc⟩ := lies_in_top (h.leaves i hi)
  exact ⟨B, hB, hinc (mem_singleton_self i)⟩

lemma tops_card_sum {s : Finset α} {T : Finset (Finset α)} (h : Good s T) :
    s.card = (tops T).sum card := by
  classical
  have hu : (tops T).biUnion id = s := by
    ext i
    simp only [mem_biUnion, id_eq]
    exact ⟨fun ⟨A, hA, hi⟩ => (h.inside A (mem_tops'.mp hA).1).2 hi, top_cover h⟩
  rw [← hu, card_biUnion]
  · rfl
  · exact fun A hA B hB hn => disj_top h hA hB hn

lemma tops_bound {s : Finset α} {T : Finset (Finset α)} (h : Good s T) :
    (tops T).card ≤ s.card := by
  rw [tops_card_sum h]
  calc
    _ = ∑ A ∈ tops T, (1 : ℕ) := by simp
    _ ≤ _ := sum_le_sum fun A hA => card_pos.mpr (h.inside A (mem_tops'.mp hA).1).1

lemma no_tops {s : Finset α} {T : Finset (Finset α)} (h : Good s T) :
    (tops T).card = 0 ↔ s = ∅ := by
  constructor
  · intro hz
    apply card_eq_zero.mp
    rw [tops_card_sum h, card_eq_zero.mp hz, sum_empty]
  · intro hs
    have := tops_bound h
    simpa [hs] using this

lemma only_top {s : Finset α} {T : Finset (Finset α)} (h : Good s T) :
    (tops T).card = 1 ↔ s ∈ T := by
  classical
  constructor
  · intro hz
    obtain ⟨B, hB⟩ := card_eq_one.mp hz
    have hb : B ∈ tops T := by simp [hB]
    have hbs := (h.inside B (mem_tops'.mp hb).1).2
    have hc := tops_card_sum h
    rw [hB, sum_singleton] at hc
    have he := eq_of_subset_of_card_le hbs hc.le
    simpa [he] using (mem_tops'.mp hb).1
  · intro hs
    apply card_eq_one.mpr
    refine ⟨s, ?_⟩
    ext B
    simp only [mem_tops', mem_singleton]
    constructor
    · rintro ⟨hB, hn⟩
      exact not_ne_iff.mp (fun hne => hn ⟨s, hs, lt_of_le_of_ne (h.inside B hB).2 hne⟩)
    · rintro rfl
      exact ⟨hs, fun ⟨C, hC, hc⟩ => hc.not_ge (h.inside C hC).2⟩

noncomputable def families (s : Finset α) : Finset (Finset (Finset α)) := by
  classical
  exact s.powerset.powerset.filter (Good s)

@[simp] lemma mem_families {s : Finset α} {T : Finset (Finset α)} :
    T ∈ families s ↔ Good s T := by
  classical
  simp only [families, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨fun A hA => mem_powerset.mpr (h.inside A hA).2, h⟩⟩

noncomputable def fs (s : Finset α) (k : ℕ) : Finset (Finset (Finset α)) := by
  classical
  exact (families s).filter fun T => (tops T).card = k

@[simp] lemma mem_fs {s : Finset α} {k : ℕ} {T : Finset (Finset α)} :
    T ∈ fs s k ↔ Good s T ∧ (tops T).card = k := by
  classical
  simp [fs]

noncomputable def W (s : Finset α) (k : ℕ) : CoeffRing := (fs s k).sum pw

lemma W_large (s : Finset α) (k : ℕ) (hk : s.card < k) : W s k = 0 := by
  apply sum_eq_zero
  intro T hT
  obtain ⟨h, hc⟩ := mem_fs.mp hT
  have := tops_bound h
  omega

lemma W_zero (s : Finset α) : W s 0 = if s.card = 0 then 1 else 0 := by
  classical
  split_ifs with hs
  · have he := card_eq_zero.mp hs
    subst s
    have hf : fs (∅ : Finset α) 0 = {∅} := by
      ext T
      simp only [mem_fs, mem_singleton]
      constructor
      · rintro ⟨h, _⟩
        apply eq_empty_iff_forall_notMem.mpr
        intro A hA
        obtain ⟨i, hi⟩ := (h.inside A hA).1
        simpa using (h.inside A hA).2 hi
      · rintro rfl
        refine ⟨?_, by simp [tops]⟩
        constructor <;> simp
    simp [W, hf, pw]
  · apply sum_eq_zero
    intro T hT
    obtain ⟨h, hc⟩ := mem_fs.mp hT
    exact False.elim (hs (card_eq_zero.mpr ((no_tops h).mp hc)))

lemma W_one_one (s : Finset α) (hs : s.card = 1) : W s 1 = 1 := by
  classical
  obtain ⟨i, rfl⟩ := card_eq_one.mp hs
  have hf : fs ({i} : Finset α) 1 = {({({i} : Finset α)} : Finset (Finset α))} := by
    ext T
    simp only [mem_fs, mem_singleton]
    constructor
    · rintro ⟨h, _⟩
      ext A
      simp only [mem_singleton]
      constructor
      · intro hA
        obtain ⟨j, hj⟩ := (h.inside A hA).1
        have he : j = i := mem_singleton.mp ((h.inside A hA).2 hj)
        exact Subset.antisymm (h.inside A hA).2 (singleton_subset_iff.mpr (he ▸ hj))
      · rintro rfl
        exact h.leaves i (mem_singleton_self _)
    · rintro rfl
      have h : Good ({i} : Finset α) ({({i} : Finset α)} : Finset (Finset α)) := by
        constructor <;> simp
      exact ⟨h, (only_top h).mpr (mem_singleton_self _)⟩
  simp [W, hf, pw, wt]

lemma cross {s t : Finset α} {U V : Finset (Finset α)} (hu : Good s U) (hv : Good t V)
    (hd : Disjoint s t) {A B : Finset α} (ha : A ∈ U) (hb : B ∈ V) : Disjoint A B :=
  Disjoint.mono (hu.inside A ha).2 (hv.inside B hb).2 hd

lemma not_cross {s t : Finset α} {U V : Finset (Finset α)} (hu : Good s U) (hv : Good t V)
    (hd : Disjoint s t) {A B : Finset α} (ha : A ∈ U) (hb : B ∈ V) : ¬ A ⊆ B := by
  intro hab
  obtain ⟨i, hi⟩ := (hu.inside A ha).1
  exact disjoint_left.mp (cross hu hv hd ha hb) hi (hab hi)

lemma join_good {s t : Finset α} {U V : Finset (Finset α)} (hu : Good s U) (hv : Good t V)
    (hd : Disjoint s t) : Good (s ∪ t) (U ∪ V) := by
  constructor
  · intro A hA
    rcases mem_union.mp hA with h | h
    · exact ⟨(hu.inside A h).1, (hu.inside A h).2.trans subset_union_left⟩
    · exact ⟨(hv.inside A h).1, (hv.inside A h).2.trans subset_union_right⟩
  · intro i hi
    exact (mem_union.mp hi).imp (hu.leaves i) (hv.leaves i) |> mem_union.mpr
  · intro A hA B hB
    rcases mem_union.mp hA with ha | ha <;> rcases mem_union.mp hB with hb | hb
    · exact hu.lam A ha B hb
    · exact Or.inr (Or.inr (cross hu hv hd ha hb))
    · exact Or.inr (Or.inr (cross hv hu hd.symm ha hb))
    · exact hv.lam A ha B hb

lemma join_top_left {s t : Finset α} {U V : Finset (Finset α)} (hu : Good s U) (hv : Good t V)
    (hd : Disjoint s t) {A : Finset α} (ha : A ∈ tops U) : A ∈ tops (U ∪ V) := by
  obtain ⟨ha, hm⟩ := mem_tops'.mp ha
  refine mem_tops'.mpr ⟨mem_union_left _ ha, ?_⟩
  rintro ⟨B, hb, hlt⟩
  rcases mem_union.mp hb with hb | hb
  · exact hm ⟨B, hb, hlt⟩
  · exact not_cross hu hv hd ha hb hlt.le

lemma join_tops {s t : Finset α} {U V : Finset (Finset α)} (hu : Good s U) (hv : Good t V)
    (hd : Disjoint s t) : tops (U ∪ V) = tops U ∪ tops V := by
  ext A
  constructor
  · intro ha
    obtain ⟨hm, hn⟩ := mem_tops'.mp ha
    rcases mem_union.mp hm with h | h
    · exact mem_union_left _ (mem_tops'.mpr ⟨h, fun ⟨B, hb, hl⟩ => hn ⟨B, mem_union_left _ hb, hl⟩⟩)
    · exact mem_union_right _ (mem_tops'.mpr ⟨h, fun ⟨B, hb, hl⟩ => hn ⟨B, mem_union_right _ hb, hl⟩⟩)
  · intro h
    rcases mem_union.mp h with h | h
    · exact join_top_left hu hv hd h
    · simpa [union_comm V U] using join_top_left hv hu hd.symm h

lemma join_disj {s t : Finset α} {U V : Finset (Finset α)} (hu : Good s U) (hv : Good t V)
    (hd : Disjoint s t) : Disjoint U V := by
  exact disjoint_left.mpr fun A ha hb => not_cross hu hv hd ha hb Subset.rfl

lemma join_count {s t : Finset α} {U V : Finset (Finset α)} (hu : Good s U) (hv : Good t V)
    (hd : Disjoint s t) : (tops (U ∪ V)).card = (tops U).card + (tops V).card := by
  rw [join_tops hu hv hd, card_union_of_disjoint]
  exact (join_disj hu hv hd).mono (fun _ h => (mem_tops'.mp h).1) (fun _ h => (mem_tops'.mp h).1)

lemma join_wt_left {s t : Finset α} {U V : Finset (Finset α)} (hu : Good s U) (hv : Good t V)
    (hd : Disjoint s t) {A : Finset α} (ha : A ∈ U) : wt (U ∪ V) A = wt U A := by
  have he : below (U ∪ V) A = below U A := by
    ext B
    simp only [mem_below', mem_union]
    constructor
    · rintro ⟨hb | hb, hl⟩
      · exact ⟨hb, hl⟩
      · exact False.elim (not_cross hv hu hd.symm hb ha hl.le)
    · rintro ⟨hb, hl⟩
      exact ⟨Or.inl hb, hl⟩
  simp only [wt, he]

lemma join_pw {s t : Finset α} {U V : Finset (Finset α)} (hu : Good s U) (hv : Good t V)
    (hd : Disjoint s t) : pw (U ∪ V) = pw U * pw V := by
  rw [pw, prod_union (join_disj hu hv hd), pw, pw]
  congr 1
  · exact prod_congr rfl (fun A ha => join_wt_left hu hv hd ha)
  · exact prod_congr rfl (fun A ha => by simpa [union_comm V U] using join_wt_left hv hu hd.symm ha)

noncomputable def cut (T : Finset (Finset α)) (s : Finset α) : Finset (Finset α) := by
  classical
  exact T.filter fun A => A ⊆ s

@[simp] lemma mem_cut {T : Finset (Finset α)} {s A : Finset α} : A ∈ cut T s ↔ A ∈ T ∧ A ⊆ s := by
  classical
  simp [cut]

lemma cut_good {s t : Finset α} {T : Finset (Finset α)} (h : Good s T) (ht : t ⊆ s) :
    Good t (cut T t) := by
  constructor
  · intro A hA
    obtain ⟨hm, hsub⟩ := mem_cut.mp hA
    exact ⟨(h.inside A hm).1, hsub⟩
  · intro i hi
    exact mem_cut.mpr ⟨h.leaves i (ht hi), singleton_subset_iff.mpr hi⟩
  · intro A hA B hB
    exact h.lam A (mem_cut.mp hA).1 B (mem_cut.mp hB).1

lemma cut_split {s A : Finset α} {T : Finset (Finset α)} (h : Good s T) (ha : A ∈ tops T) :
    cut T A ∪ cut T (s \ A) = T := by
  ext B
  simp only [mem_union, mem_cut]
  refine ⟨fun h => h.elim And.left And.left, fun hb => ?_⟩
  obtain ⟨ha, hm⟩ := mem_tops'.mp ha
  rcases h.lam B hb A ha with hba | hab | hd
  · exact Or.inl ⟨hb, hba⟩
  · have he : A = B := by
      by_contra hn
      exact hm ⟨B, hb, lt_of_le_of_ne hab hn⟩
    exact Or.inl ⟨hb, he.ge⟩
  · exact Or.inr ⟨hb, fun i hi => mem_sdiff.mpr ⟨(h.inside B hb).2 hi, disjoint_left.mp hd hi⟩⟩

lemma cut_join_left {s t : Finset α} {U V : Finset (Finset α)} (hu : Good s U) (hv : Good t V)
    (hd : Disjoint s t) : cut (U ∪ V) s = U := by
  ext A
  simp only [mem_cut, mem_union]
  constructor
  · rintro ⟨ha | ha, hs⟩
    · exact ha
    · obtain ⟨i, hi⟩ := (hv.inside A ha).1
      exact False.elim (disjoint_left.mp hd (hs hi) ((hv.inside A ha).2 hi))
  · intro ha
    exact ⟨Or.inl ha, (hu.inside A ha).2⟩

set_option maxHeartbeats 2000000 in
lemma W_step (s : Finset α) (k : ℕ) :
    (k.succ : CoeffRing) * W s k.succ = ∑ A ∈ s.powerset, W A 1 * W (s \ A) k := by
  classical
  have hd (A : Finset α) : Disjoint A (s \ A) := by
    exact disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hj).2 hi
  have hf (T : Finset (Finset α)) (A : Finset α) (hT : T ∈ fs s k.succ) (hA : A ∈ tops T) :
      A ∈ s.powerset ∧ cut T A ∈ fs A 1 ∧ cut T (s \ A) ∈ fs (s \ A) k := by
    obtain ⟨h, hc⟩ := mem_fs.mp hT
    have ha := (mem_tops'.mp hA).1
    have ha' := (h.inside A ha).2
    have hu := cut_good h ha'
    have hv := cut_good h (sdiff_subset (s := s) (t := A))
    have h₁ := (only_top hu).mpr (mem_cut.mpr ⟨ha, Subset.rfl⟩)
    have h₂ := join_count hu hv (hd A)
    rw [cut_split h hA, hc, h₁] at h₂
    exact ⟨mem_powerset.mpr ha', mem_fs.mpr ⟨hu, h₁⟩, mem_fs.mpr ⟨hv, by omega⟩⟩
  have hg (A : Finset α) (U V : Finset (Finset α)) (ha : A ∈ s.powerset)
      (hu : U ∈ fs A 1) (hv : V ∈ fs (s \ A) k) : U ∪ V ∈ fs s k.succ ∧ A ∈ tops (U ∪ V) := by
    obtain ⟨hu, huc⟩ := mem_fs.mp hu
    obtain ⟨hv, hvc⟩ := mem_fs.mp hv
    have hA := (only_top hu).mp huc
    have ht : A ∈ tops U := mem_tops'.mpr ⟨hA, fun ⟨B, hb, hlt⟩ => hlt.not_ge (hu.inside B hb).2⟩
    have he : A ∪ (s \ A) = s := by rw [union_sdiff_of_subset (mem_powerset.mp ha)]
    refine ⟨mem_fs.mpr ⟨he ▸ join_good hu hv (hd A), ?_⟩, join_top_left hu hv (hd A) ht⟩
    rw [join_count hu hv (hd A), huc, hvc, Nat.add_comm]
  unfold W
  rw [mul_sum]
  calc
    _ = ∑ T ∈ fs s k.succ, ∑ _A ∈ tops T, pw T := by
      apply sum_congr rfl
      intro T hT
      simp [(mem_fs.mp hT).2, nsmul_eq_mul]
    _ = _ := by
      simp_rw [sum_mul, mul_sum]
      simp_rw [sum_sigma']
      refine sum_nbij' (fun x => ⟨x.2, ⟨cut x.1 x.2, cut x.1 (s \ x.2)⟩⟩)
        (fun y => ⟨y.2.1 ∪ y.2.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨ht, ha⟩ := mem_sigma.mp hx
        obtain ⟨h₁, h₂, h₃⟩ := hf x.1 x.2 ht ha
        exact mem_sigma.mpr ⟨h₁, mem_sigma.mpr ⟨h₂, h₃⟩⟩
      · intro y hy
        obtain ⟨ha, huv⟩ := mem_sigma.mp hy
        obtain ⟨hu, hv⟩ := mem_sigma.mp huv
        exact mem_sigma.mpr (hg y.1 y.2.1 y.2.2 ha hu hv)
      · rintro ⟨T, A⟩ hx
        obtain ⟨ht, ha⟩ := mem_sigma.mp hx
        simp [cut_split (mem_fs.mp ht).1 ha]
      · rintro ⟨A, ⟨U, V⟩⟩ hy
        obtain ⟨_, huv⟩ := mem_sigma.mp hy
        obtain ⟨hu, hv⟩ := mem_sigma.mp huv
        have h₁ := cut_join_left (mem_fs.mp hu).1 (mem_fs.mp hv).1 (hd A)
        have h₂ := cut_join_left (mem_fs.mp hv).1 (mem_fs.mp hu).1 (hd A).symm
        rw [union_comm V U] at h₂
        simp [h₁, h₂]
      · rintro ⟨T, A⟩ hx
        obtain ⟨ht, ha⟩ := mem_sigma.mp hx
        obtain ⟨_, hu, hv⟩ := hf T A ht ha
        have he := join_pw (mem_fs.mp hu).1 (mem_fs.mp hv).1 (hd A)
        rwa [cut_split (mem_fs.mp ht).1 ha] at he

set_option maxHeartbeats 2000000 in
lemma sum_degrees (s : Finset α) (K : Finset ℕ) (g : ℕ → CoeffRing) :
    (∑ k ∈ K, g k * W s k) =
      ∑ T ∈ (families s).filter (fun T => (tops T).card ∈ K), g (tops T).card * pw T := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun T => (tops T).card) (fun T hT => (mem_filter.mp hT).2)]
  apply sum_congr rfl
  intro k hk
  rw [W, mul_sum]
  refine sum_congr ?_ ?_
  · ext T
    simp only [mem_fs, mem_filter, mem_families]
    exact ⟨fun ⟨h, e⟩ => ⟨⟨h, e.symm ▸ hk⟩, e⟩, fun ⟨⟨h, _⟩, e⟩ => ⟨h, e⟩⟩
  · intro T ht
    exact congrArg (fun j => g j * pw T) (mem_filter.mp ht).2.symm

lemma add_top_good {s : Finset α} {T : Finset (Finset α)} (h : Good s T) (hs : s.Nonempty) :
    Good s (insert s T) := by
  constructor
  · intro A hA
    rcases mem_insert.mp hA with hA | hA
    · subst A; exact ⟨hs, Subset.rfl⟩
    · exact h.inside A hA
  · exact fun i hi => mem_insert_of_mem (h.leaves i hi)
  · intro A hA B hB
    rcases mem_insert.mp hA with hA | hA <;> rcases mem_insert.mp hB with hB | hB
    · subst A; subst B; exact Or.inl Subset.rfl
    · subst A; exact Or.inr (Or.inl (h.inside B hB).2)
    · subst B; exact Or.inl (h.inside A hA).2
    · exact h.lam A hA B hB

lemma del_top_good {s : Finset α} {T : Finset (Finset α)} (h : Good s T) (hs : 1 < s.card) :
    Good s (T.erase s) := by
  constructor
  · exact fun A hA => h.inside A (mem_of_mem_erase hA)
  · intro i hi
    exact mem_erase.mpr ⟨fun he => by rw [← he, card_singleton] at hs; omega, h.leaves i hi⟩
  · exact fun A hA B hB => h.lam A (mem_of_mem_erase hA) B (mem_of_mem_erase hB)

lemma add_top_pw {s : Finset α} {T : Finset (Finset α)} (h : Good s T) (hs : 1 < s.card) (hn : s ∉ T) :
    pw (insert s T) = (-a ((tops T).card - 1)) * pw T := by
  have he (A : Finset α) (ha : A ⊆ s) : below (insert s T) A = below T A := by
    ext B
    simp only [mem_below', mem_insert]
    constructor
    · rintro ⟨rfl | hm, hlt⟩
      · exact False.elim (hlt.not_ge ha)
      · exact ⟨hm, hlt⟩
    · exact fun ⟨hm, hlt⟩ => ⟨Or.inr hm, hlt⟩
  have he' : below T s = T := by
    ext B
    simp only [mem_below']
    exact ⟨And.left, fun hb => ⟨hb, lt_of_le_of_ne (h.inside B hb).2 (fun e => hn (e ▸ hb))⟩⟩
  rw [pw, prod_insert hn]
  have hwt : wt (insert s T) s = -a ((tops T).card - 1) := by
    simp [wt, he s Subset.rfl, he', show s.card ≠ 1 by omega]
  rw [hwt, pw]
  congr 1
  exact prod_congr rfl (fun A hA => by simp [wt, he A (h.inside A hA).2])

lemma W_rec_one (s : Finset α) (hs : 1 < s.card) :
    W s 1 = ∑ k ∈ (range (s.card + 1)).erase 1, (-a (k - 1)) * W s k := by
  classical
  rw [sum_degrees]
  have hf : (families s).filter (fun T => (tops T).card ∈ (range (s.card + 1)).erase 1) =
      (families s).filter (fun T => s ∉ T) := by
    ext T
    simp only [mem_filter, mem_families, mem_erase, mem_range]
    exact ⟨fun ⟨h, hn, _⟩ => ⟨h, fun ht => hn ((only_top h).mpr ht)⟩,
      fun ⟨h, hn⟩ => ⟨h, fun ht => hn ((only_top h).mp ht), Nat.lt_succ_of_le (tops_bound h)⟩⟩
  rw [hf, W]
  refine sum_nbij' (fun T => T.erase s) (fun T => insert s T) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨h, _⟩ := mem_fs.mp hT
    exact mem_filter.mpr ⟨mem_families.mpr (del_top_good h hs), notMem_erase _ _⟩
  · intro T hT
    obtain ⟨h, hn⟩ := mem_filter.mp hT
    have hi := add_top_good (mem_families.mp h) (card_pos.mp (by omega))
    exact mem_fs.mpr ⟨hi, (only_top hi).mpr (mem_insert_self _ _)⟩
  · intro T hT
    obtain ⟨h, hc⟩ := mem_fs.mp hT
    exact insert_erase ((only_top h).mp hc)
  · intro T hT
    exact erase_insert (mem_filter.mp hT).2
  · intro T hT
    obtain ⟨h, hc⟩ := mem_fs.mp hT
    have he := add_top_pw (del_top_good h hs) hs (notMem_erase s T)
    rwa [insert_erase ((only_top h).mp hc)] at he

noncomputable def r (n : ℕ) : CoeffRing := MvPolynomial.C ((n.factorial : ℚ)⁻¹)

@[simp] lemma r_zero : r 0 = 1 := by simp [r]
@[simp] lemma r_one : r 1 = 1 := by simp [r]

lemma step_r (k : ℕ) : (k.succ : CoeffRing) * r k.succ = r k := by
  have eqn : (k.succ : ℚ) * (k.succ.factorial : ℚ)⁻¹ = (k.factorial : ℚ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp
  simpa only [r, map_mul, map_natCast] using congrArg (MvPolynomial.C (σ := ℕ)) eqn

lemma cancel_nat (k : ℕ) (hk : k ≠ 0) {x y : CoeffRing}
    (h : (k : CoeffRing) * x = (k : CoeffRing) * y) : x = y := by
  apply mul_left_cancel₀ _ h
  exact_mod_cast hk

lemma input_one : coeff 1 inputSeries = 1 := by simp [inputSeries]

noncomputable def invInput : Invertible (coeff 1 inputSeries) := by rw [input_one]; exact invertibleOne

noncomputable def rev : PowerSeries CoeffRing := @substInv _ _ inputSeries invInput

@[simp] lemma rev_const : constantCoeff rev = 0 := by
  exact @constantCoeff_substInv _ _ inputSeries invInput

@[simp] lemma rev_one : coeff 1 rev = 1 := by
  letI := invInput
  change coeff 1 (substInv inputSeries) = _
  rw [coeff_one_substInv]
  apply invOf_eq_right_inv
  simp [input_one]

lemma rev_eq : inputSeries.subst rev = X := by
  exact @subst_substInv_right _ _ inputSeries (by simp [inputSeries]) invInput

lemma pow_vanish (k n : ℕ) (hk : n < k) : coeff n (rev ^ k) = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', coeff_mul]
    apply sum_eq_zero
    intro p hp
    have hp' : p.1 + p.2 = n := by simpa using hp
    by_cases h : p.1 = 0
    · simp [h, coeff_zero_eq_constantCoeff]
    · rw [ih p.2 (by omega), mul_zero]

lemma subst_sum (n : ℕ) (p : PowerSeries CoeffRing) : coeff n (p.subst rev) =
    ∑ k ∈ range (n + 1), coeff k p * coeff n (rev ^ k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' rev_const)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro i hi
  simp only [mem_coe, mem_range]
  by_contra! hn
  exact hi (by simp [pow_vanish i n (by omega)])

lemma coeff_input_succ (k : ℕ) : coeff (k + 2) inputSeries = r (k + 2) * a (k + 1) := by
  simp [inputSeries, r]

lemma coeff_refined (n : ℕ) : coeff n inverseRefinedSeries =
    ∑ k ∈ range (n + 1), (r k * a k) * coeff n (rev ^ k) := by
  change coeff n ((derivative CoeffRing inputSeries).subst rev) = _
  rw [subst_sum]
  apply sum_congr rfl
  intro k _
  rw [coeff_derivative]
  congr 1
  cases k with
  | zero => simp [input_one, a]
  | succ k =>
    rw [coeff_input_succ k, ← step_r (k + 1)]
    push_cast
    ring

lemma coeff_eq_rec (n : ℕ) (hn : 1 < n) : coeff n rev =
    ∑ k ∈ (range (n + 1)).erase 1, (-a (k - 1)) * (r k * coeff n (rev ^ k)) := by
  have he := subst_sum n inputSeries
  rw [rev_eq, coeff_X, if_neg (by omega : n ≠ 1)] at he
  rw [← sum_erase_add _ _ (show 1 ∈ range (n + 1) by simp; omega)] at he
  simp only [input_one, one_mul, pow_one] at he
  rw [eq_neg_of_add_eq_zero_right he.symm, ← sum_neg_distrib]
  apply sum_congr rfl
  intro k hk
  have hk' := (mem_erase.mp hk).1
  cases k with
  | zero => simp [inputSeries, coeff_one, show n ≠ 0 by omega]
  | succ k =>
    cases k with
    | zero => exact (hk' rfl).elim
    | succ k =>
      rw [coeff_input_succ k]
      simp only [Nat.add_sub_cancel, neg_mul]
      ring

lemma choose_factor (n j : ℕ) (hj : j ≤ n) :
    (n.choose j : CoeffRing) * j.factorial * (n - j).factorial = n.factorial := by
  have h := Nat.add_choose_mul_factorial_mul_factorial (n - j) j
  rw [Nat.sub_add_cancel hj, mul_right_comm] at h
  exact_mod_cast h

set_option maxHeartbeats 2000000 in
lemma normalize (s : Finset α) (k : ℕ) : W s k = (s.card.factorial : CoeffRing) * r k * coeff s.card (rev ^ k) := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s k with
  | h n ih =>
    subst n
    have hz : W s 0 = (s.card.factorial : CoeffRing) * r 0 * coeff s.card (rev ^ 0) := by
      rw [W_zero]
      by_cases h : s.card = 0 <;> simp [h, coeff_one]
    have hkstep (k : ℕ) (hk : 0 < k) :
        W s k.succ = (s.card.factorial : CoeffRing) * r k.succ * coeff s.card (rev ^ k.succ) := by
      apply cancel_nat k.succ (Nat.succ_ne_zero _)
      rw [W_step, pow_succ', coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i rev * coeff j (rev ^ k))]
      let F (j : ℕ) := ((j.factorial : CoeffRing) * coeff j rev) *
        (((s.card - j).factorial : CoeffRing) * r k * coeff (s.card - j) (rev ^ k))
      calc
        _ = ∑ A ∈ s.powerset, F A.card := by
          apply sum_congr rfl
          intro A hA
          have hsub := mem_powerset.mp hA
          have hd := card_sdiff_of_subset hsub
          by_cases h0 : A = ∅
          · subst A
            rw [W_large (∅ : Finset α) 1 (by simp), zero_mul]
            simp [F, coeff_zero_eq_constantCoeff]
          by_cases hs : A = s
          · subst A
            have hw : W (s \ s) k = 0 := W_large _ _ (by simpa using hk)
            rw [hw, mul_zero]
            simp [F, pow_vanish k 0 hk]
          have h₁ : A.card < s.card := card_lt_card (lt_of_le_of_ne hsub hs)
          have h₂ : (s \ A).card < s.card := by
            have hh := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
            omega
          rw [ih A.card h₁ A 1 rfl, ih (s \ A).card h₂ (s \ A) k rfl, hd]
          simp [F]
        _ = ∑ j ∈ range (s.card + 1), s.card.choose j • F j := sum_powerset_apply_card F
        _ = _ := by
          rw [mul_sum, mul_sum]
          apply sum_congr rfl
          intro j hj
          rw [nsmul_eq_mul]
          have hc := choose_factor s.card j (by simpa using (mem_range.mp hj))
          change (s.card.choose j : CoeffRing) * ((j.factorial * coeff j rev) *
            ((s.card - j).factorial * r k * coeff (s.card - j) (rev ^ k))) = _
          calc
            _ = ((s.card.choose j : CoeffRing) * j.factorial * (s.card - j).factorial) * r k *
                (coeff j rev * coeff (s.card - j) (rev ^ k)) := by ring
            _ = _ := by rw [hc, ← step_r k]; ring
    cases k with
    | zero => exact hz
    | succ k =>
      cases k with
      | succ k => exact hkstep k.succ (Nat.succ_pos _)
      | zero =>
        change W s 1 = (s.card.factorial : CoeffRing) * r 1 * coeff s.card (rev ^ (1 : ℕ))
        simp only [r_one, mul_one, pow_one]
        by_cases hs0 : s.card = 0
        · rw [W_large _ _ (by omega), hs0, coeff_zero_eq_constantCoeff, rev_const, mul_zero]
        by_cases hs1 : s.card = 1
        · simp [W_one_one s hs1, hs1]
        have hs : 1 < s.card := by omega
        rw [W_rec_one s hs, coeff_eq_rec s.card hs, mul_sum]
        apply sum_congr rfl
        intro k hk
        have hne := (mem_erase.mp hk).1
        cases k with
        | zero => simp [hz, hs0, coeff_one]
        | succ k => rw [hkstep k (by omega)]; ring

lemma families_univ (n : ℕ) : families (univ : Finset (Fin n)) = treeFamilies n := by
  classical
  ext T
  simp only [mem_families, treeFamilies, mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨fun A hA => (h.inside A hA).1, fun i => h.leaves i (mem_univ i), h.lam⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨fun A hA => ⟨h₁ A hA, subset_univ A⟩, fun i _ => h₂ i, h₃⟩⟩

lemma weight_eq {n : ℕ} (T : Tree n) : treeWeight T = a (tops T.val).card * pw T.val := by
  classical
  have h₁ : childClusters T none = tops T.val := by
    ext B
    simp [childClusters, tops]
  have h₂ (A : LeafSet n) : childClusters T (some A) = tops (below T.val A) := by
    ext B
    simp only [childClusters, mem_filter, mem_tops', mem_below']
    constructor
    · rintro ⟨hb, hlt, hn⟩
      exact ⟨⟨hb, hlt⟩, fun ⟨C, ⟨hc, hc'⟩, hh⟩ => hn ⟨C, hc, hc', hh⟩⟩
    · rintro ⟨⟨hb, hlt⟩, hn⟩
      exact ⟨hb, hlt, fun ⟨C, hc, hc', hh⟩ => hn ⟨C, ⟨hc, hc'⟩, hh⟩⟩
  simp only [treeWeight, vertexWeight, pw, h₁, h₂]
  rfl

end OMA.S_mo_426884

open Finset PowerSeries OMA.S_mo_426884 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_426884.main := by
  classical
  intro n
  let s : Finset (Fin n) := univ
  have hs : s.card = n := by simp [s]
  have hf : (families s).filter (fun T => (tops T).card ∈ range (n + 1)) = treeFamilies n := by
    have he : (families s).filter (fun T => (tops T).card ∈ range (n + 1)) = families s := by
      apply filter_eq_self.mpr
      intro T hT
      have hb := tops_bound (mem_families.mp hT)
      exact mem_range.mpr (by omega)
    rw [he, families_univ]
  have he := sum_degrees s (range (n + 1)) a
  rw [hf] at he
  calc
    _ = ∑ T ∈ treeFamilies n, a (tops T).card * pw T := by
      simp only [weight_eq]
      exact sum_attach (treeFamilies n) (fun T => a (tops T).card * pw T)
    _ = ∑ k ∈ range (n + 1), a k * W s k := he.symm
    _ = _ := by
      rw [coeff_refined, mul_sum]
      apply sum_congr rfl
      intro k _
      rw [OMA.S_mo_426884.normalize, hs]
      ring
