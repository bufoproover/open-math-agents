import OMAStatements.S_mo_284251

namespace OMA.S_mo_284251
open scoped BigOperators
open Classical Matrix

abbrev Family (n t : ℕ) := Equiv.Perm (Fin t) × (Fin t → Finset (Fin n))
abbrev Key (m n t : ℕ) := Lex (Fin (m + n + 2) × Lex (Fin t × Fin t))

def qb {n m : ℕ} (b : BlockIndex n m) : ℕ := b.1.val + b.2.val

def PathOK {n m : ℕ} (a b : BlockIndex n m) (S : Finset (Fin n)) : Prop :=
  b.1.val ≤ a.1.val ∧ a.1.val + S.card = qb b ∧ ∀ v ∈ S, v.val < a.2.val

def validF {n m t : ℕ} (a b : Fin t → BlockIndex n m) (x : Family n t) : Prop :=
  ∀ i, PathOK (a i) (b (x.1 i)) (x.2 i)

def weightF {n t : ℕ} (x : Family n t) : ℚ := ((Equiv.Perm.sign x.1 : ℤ) : ℚ)

lemma count_small {n j k : ℕ} (hj : j ≤ n) :
    ((Finset.univ.filter fun S : Finset (Fin n) => S.card = k ∧
      ∀ v ∈ S, v.val < j).card) = j.choose k := by
  classical
  let e : Fin j ↪ Fin n := ⟨Fin.castLE hj, fun _ _ h => Fin.ext (congrArg (fun z : Fin n => z.val) h)⟩
  let E : Finset (Fin j) ↪ Finset (Fin n) := ⟨Finset.map e, Finset.map_injective e⟩
  have hs : ((Finset.univ : Finset (Finset (Fin j))).filter (fun S => S.card = k)).map E =
      Finset.univ.filter (fun S => S.card = k ∧ ∀ v ∈ S, v.val < j) := by
    ext S
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    change (∃ T : Finset (Fin j), T.card = k ∧ T.map e = S) ↔ _
    constructor
    · rintro ⟨T, hT, rfl⟩
      refine ⟨by simpa using hT, ?_⟩
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
      exact i.isLt
    · rintro ⟨hS, hb⟩
      let T := (S.attach).image (fun v => (⟨v.val.val, hb v.val v.property⟩ : Fin j))
      have he : T.map e = S := by
        ext x
        simp only [T, Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨y, ⟨v, rfl⟩, rfl⟩
          exact v.property
        · intro hx
          exact ⟨⟨x.val, hb x hx⟩, ⟨⟨x, hx⟩, rfl⟩, Fin.ext rfl⟩
      exact ⟨T, by simpa using (congrArg Finset.card he).trans hS, he⟩
  rw [← hs, Finset.card_map, Finset.univ_filter_card_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma entry_sum {n m : ℕ} (a b : BlockIndex n m) :
    blockPascal n m a b = ∑ S : Finset (Fin n), if PathOK a b S then (1 : ℚ) else 0 := by
  classical
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold blockPascal PathOK qb
  simp only [Matrix.of_apply]
  split_ifs with h
  · have hj : a.2.val ≤ n := Nat.le_trans (Nat.le_of_lt_succ a.2.isLt) (Nat.sub_le _ _)
    have hc : (Finset.univ.filter fun S : Finset (Fin n) => b.1.val ≤ a.1.val ∧
        a.1.val + S.card = b.1.val + b.2.val ∧ ∀ v ∈ S, v.val < a.2.val) =
        (Finset.univ.filter fun S => S.card = b.2.val - (a.1.val - b.1.val) ∧ ∀ v ∈ S, v.val < a.2.val) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases h with ⟨h₁,h₂⟩
      constructor <;> intro hh
      · exact ⟨by omega, hh.2.2⟩
      · exact ⟨h₁, by omega, hh.2⟩
    have hf := count_small (k := b.2.val - (a.1.val - b.1.val)) hj
    exact_mod_cast (congrArg Finset.card hc).trans hf |>.symm
  · symm
    apply Nat.cast_eq_zero.mpr
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact h ⟨hS.1, by have := hS.2.1; omega⟩

lemma det_total {n m t : ℕ} (a b : Fin t → BlockIndex n m) :
    ((blockPascal n m).submatrix a b).det =
      ∑ x : Family n t, if validF a b x then weightF x else 0 := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply', Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro π _
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, entry_sum, Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : validF a b (π, S)
  · have hp : (∏ i : Fin t, if PathOK (a i) (b (π i)) (S i) then (1 : ℚ) else 0) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      exact if_pos (h i)
    rw [hp, mul_one, if_pos h]
    rfl
  · obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, PathOK (a i) (b (π i)) (S i) from h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero, if_neg h]

lemma cancel_selected {X K : Type*} [Fintype X] [Fintype K] [LinearOrder K]
    (V : X → Prop) (H : X → K → Prop) (W : X → ℚ) (T : K → X → X)
    (hs : ∀ x k, V x → H x k → V (T k x) ∧ T k (T k x) = x ∧
      W (T k x) = - W x ∧ ∀ l, k ≤ l → (H (T k x) l ↔ H x l)) :
    (∑ x, if V x then W x else 0) = ∑ x, if V x ∧ ¬ ∃ k, H x k then W x else 0 := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  let good := Finset.univ.filter (fun x => V x ∧ ¬ ∃ k, H x k)
  let bad := Finset.univ.filter (fun x => V x ∧ ∃ k, H x k)
  let allV := Finset.univ.filter V
  have hu : good ∪ bad = allV := by
    ext x
    simp only [good, bad, allV, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hd : Disjoint good bad := by
    apply Finset.disjoint_left.mpr
    intro x hg hb
    exact (Finset.mem_filter.mp hg).2.2 (Finset.mem_filter.mp hb).2.2
  have hb (x) (hx : x ∈ bad) : V x ∧ ∃ k, H x k := (Finset.mem_filter.mp hx).2
  let keys (x : X) := Finset.univ.filter (H x)
  have hk (x) (hx : x ∈ bad) : (keys x).Nonempty := by
    obtain ⟨k,hk⟩ := (hb x hx).2
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let pick (x : X) (hx : x ∈ bad) := (keys x).max' (hk x hx)
  have hp (x) (hx : x ∈ bad) : H x (pick x hx) :=
    (Finset.mem_filter.mp (Finset.max'_mem _ _)).2
  have hspec (x) (hx : x ∈ bad) := hs x (pick x hx) (hb x hx).1 (hp x hx)
  let flip (x : X) (hx : x ∈ bad) := T (pick x hx) x
  have hm (x) (hx : x ∈ bad) : flip x hx ∈ bad := by
    have h := hspec x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, pick x hx,
      (h.2.2.2 _ le_rfl).mpr (hp x hx)⟩
  have he (x) (hx : x ∈ bad) : pick (flip x hx) (hm x hx) = pick x hx := by
    apply le_antisymm
    · by_contra! hlt
      have hy := (hspec x hx).2.2.2 _ hlt.le |>.mp (hp (flip x hx) (hm x hx))
      exact hlt.not_ge (Finset.le_max' (keys x) _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩))
    · exact Finset.le_max' (keys (flip x hx)) _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hspec x hx).2.2.2 _ le_rfl |>.mpr (hp x hx)⟩)
  have hz : ∑ x ∈ bad, W x = 0 := by
    refine Finset.sum_involution flip ?_ ?_ hm ?_
    · intro x hx
      have h : W (flip x hx) = -W x := (hspec x hx).2.2.1
      rw [h, add_neg_cancel]
    · intro x hx hn hf
      have h : W (flip x hx) = -W x := (hspec x hx).2.2.1
      rw [hf] at h
      exact hn (by linarith)
    · intro x hx
      change T (pick (flip x hx) (hm x hx)) (flip x hx) = x
      rw [he x hx]
      exact (hspec x hx).2.1
  change ∑ x ∈ allV, W x = ∑ x ∈ good, W x
  rw [← hu, Finset.sum_union hd, hz, add_zero]

def ht {n : ℕ} (S : Finset (Fin n)) (u : ℕ) : ℕ :=
  (S.filter fun v => u ≤ v.val).card

def trace {n m : ℕ} (a b : BlockIndex n m) (S : Finset (Fin n)) (u : ℕ) : Option (ℕ × ℕ) :=
  if m < u then
    if u - (m + 1) ≤ a.2.val then some (a.1.val, ht S (u - (m + 1))) else none
  else if b.1.val ≤ u ∧ u ≤ a.1.val then some (qb b, 0) else none

lemma first_trace {n m : ℕ} {a b : BlockIndex n m} {S : Finset (Fin n)} {u : ℕ}
    {z : ℕ × ℕ} (hm : m < u) : trace a b S u = some z ↔
      u - (m + 1) ≤ a.2.val ∧ (a.1.val, ht S (u - (m + 1))) = z := by
  by_cases h : u - (m + 1) ≤ a.2.val <;> simp [trace, hm, h]

lemma chain_trace {n m : ℕ} {a b : BlockIndex n m} {S : Finset (Fin n)} {u : ℕ}
    {z : ℕ × ℕ} (hm : ¬ m < u) : trace a b S u = some z ↔
      (b.1.val ≤ u ∧ u ≤ a.1.val) ∧ (qb b, 0) = z := by
  by_cases h : b.1.val ≤ u ∧ u ≤ a.1.val <;> simp [trace, hm, h]

def mix {n : ℕ} (d : ℕ) (S T : Finset (Fin n)) : Finset (Fin n) :=
  S.filter (fun v => d ≤ v.val) ∪ T.filter (fun v => v.val < d)

lemma mem_mix {n d : ℕ} {v : Fin n} {S T : Finset (Fin n)} :
    v ∈ mix d S T ↔ (v ∈ S ∧ d ≤ v.val) ∨ (v ∈ T ∧ v.val < d) := by
  simp [mix]

lemma mix_mix {n : ℕ} (d : ℕ) (S T : Finset (Fin n)) :
    mix d (mix d S T) (mix d T S) = S := by
  ext v
  simp only [mem_mix]
  by_cases h : d ≤ v.val <;> simp [h, show v.val < d ↔ ¬ d ≤ v.val by omega]

lemma ht_mix {n d e : ℕ} (S T : Finset (Fin n)) (h : d ≤ e) :
    ht (mix d S T) e = ht S e := by
  unfold ht
  congr 1
  ext v
  simp only [Finset.mem_filter, mem_mix]
  constructor <;> intro hv
  · rcases hv with ⟨hv | hv, he⟩
    · exact ⟨hv.1, he⟩
    · omega
  · exact ⟨Or.inl ⟨hv.1, h.trans hv.2⟩, hv.2⟩

lemma card_mix {n d : ℕ} (S T : Finset (Fin n)) (h : ht S d = ht T d) :
    (mix d S T).card = T.card := by
  unfold mix ht at *
  rw [Finset.card_union_of_disjoint]
  · rw [h, ← Finset.card_union_of_disjoint]
    · congr 1
      ext v
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases he : d ≤ v.val <;> simp [he, show v.val < d ↔ ¬ d ≤ v.val by omega]
    · exact Finset.disjoint_left.mpr (fun v h₁ h₂ =>
        (Nat.not_lt_of_ge (Finset.mem_filter.mp h₁).2) (Finset.mem_filter.mp h₂).2)
  · exact Finset.disjoint_left.mpr (fun v h₁ h₂ =>
      (Nat.not_lt_of_ge (Finset.mem_filter.mp h₁).2) (Finset.mem_filter.mp h₂).2)

def newSet {n m : ℕ} (u : ℕ) (S T : Finset (Fin n)) : Finset (Fin n) :=
  if m < u then mix (u - (m + 1)) S T else S

lemma path_switch {n m : ℕ} {a a' b b' : BlockIndex n m} {S T : Finset (Fin n)}
    {u : ℕ} {z : ℕ × ℕ} (hS : PathOK a b S) (hT : PathOK a' b' T)
    (h₁ : trace a b S u = some z) (h₂ : trace a' b' T u = some z) :
    PathOK a b' (newSet (m := m) u S T) ∧
    ∀ v, u ≤ v → trace a b' (newSet (m := m) u S T) v = trace a b S v := by
  by_cases h : m < u
  · obtain ⟨hd, hS'⟩ := (first_trace h).mp h₁
    obtain ⟨_, hT'⟩ := (first_trace h).mp h₂
    have hr : a.1.val = a'.1.val := congrArg Prod.fst (hS'.trans hT'.symm)
    have hh := congrArg Prod.snd (hS'.trans hT'.symm)
    simp only [newSet, if_pos h]
    refine ⟨⟨by rw [hr]; exact hT.1, ?_, ?_⟩, ?_⟩
    · rw [card_mix S T hh, hr]
      exact hT.2.1
    · intro v hv
      rcases mem_mix.mp hv with hv | hv
      · exact hS.2.2 _ hv.1
      · omega
    · intro v hv
      have hm : m < v := by omega
      have he : u - (m + 1) ≤ v - (m + 1) := by omega
      simp [trace, hm, ht_mix S T he]
  · obtain ⟨⟨hbu, hua⟩, hS'⟩ := (chain_trace h).mp h₁
    obtain ⟨⟨hbu', _⟩, hT'⟩ := (chain_trace h).mp h₂
    have hq : qb b = qb b' := congrArg Prod.fst (hS'.trans hT'.symm)
    simp only [newSet, if_neg h]
    refine ⟨⟨hbu'.trans hua, hS.2.1.trans hq, hS.2.2⟩, ?_⟩
    intro v hv
    by_cases hm : m < v
    · simp [trace, hm]
    · simp [trace, hm, hbu.trans hv, hbu'.trans hv, hq]

def Hit {n m t : ℕ} (a b : Fin t → BlockIndex n m) (x : Family n t) (k : Key m n t) : Prop :=
  let u := (ofLex k).1.val
  let (i, l) := ofLex (ofLex k).2
  i ≠ l ∧ ∃ z, trace (a i) (b (x.1 i)) (x.2 i) u = some z ∧
    trace (a l) (b (x.1 l)) (x.2 l) u = some z

def Switch {n m t : ℕ} (k : Key m n t) (x : Family n t) : Family n t :=
  let u := (ofLex k).1.val
  let (i, l) := ofLex (ofLex k).2
  (x.1 * Equiv.swap i l, fun p => if p = i then newSet (m := m) u (x.2 i) (x.2 l)
    else if p = l then newSet (m := m) u (x.2 l) (x.2 i) else x.2 p)

lemma switch_at {n m t : ℕ} (a b : Fin t → BlockIndex n m) (x : Family n t)
    (k : Key m n t) (hv : validF a b x) (hk : Hit a b x k) :
    validF a b (Switch k x) ∧ Switch k (Switch k x) = x ∧
    weightF (Switch k x) = -weightF x ∧ ∀ l, k ≤ l → (Hit a b (Switch k x) l ↔ Hit a b x l) := by
  let u := (ofLex k).1.val
  let i := (ofLex (ofLex k).2).1
  let j := (ofLex (ofLex k).2).2
  change i ≠ j ∧ ∃ z, _ at hk
  obtain ⟨hij, z, hi, hj⟩ := hk
  have hs : Switch k x = (x.1 * Equiv.swap i j, fun p =>
      if p = i then newSet (m := m) u (x.2 i) (x.2 j)
      else if p = j then newSet (m := m) u (x.2 j) (x.2 i) else x.2 p) := rfl
  obtain ⟨hiV, hiP⟩ := path_switch (hv i) (hv j) hi hj
  obtain ⟨hjV, hjP⟩ := path_switch (hv j) (hv i) hj hi
  have hpre (p : Fin t) (v : ℕ) (h : u ≤ v) :
      trace (a p) (b ((Switch k x).1 p)) ((Switch k x).2 p) v =
      trace (a p) (b (x.1 p)) (x.2 p) v := by
    by_cases hp : p = i
    · subst p
      simpa [hs, Equiv.Perm.mul_apply] using hiP v h
    · by_cases hq : p = j
      · subst p
        simpa [hs, Equiv.Perm.mul_apply, hij.symm] using hjP v h
      · simp [hs, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp hq, hp, hq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    by_cases hp : p = i
    · subst p
      simpa [hs, Equiv.Perm.mul_apply] using hiV
    · by_cases hq : p = j
      · subst p
        simpa [hs, Equiv.Perm.mul_apply, hij.symm] using hjV
      · simpa [hs, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp hq, hp, hq] using hv p
  · have ht : ∀ S T : Finset (Fin n),
        newSet (m := m) u (newSet (m := m) u S T) (newSet (m := m) u T S) = S := by
      intro S T
      by_cases hh : m < u <;> simp [newSet, hh, mix_mix]
    apply Prod.ext
    · change (x.1 * Equiv.swap i j) * Equiv.swap i j = x.1
      simp [mul_assoc]
    · funext p
      have he : ∀ y : Family n t, Switch k y = (y.1 * Equiv.swap i j, fun p =>
        if p = i then newSet (m := m) u (y.2 i) (y.2 j)
        else if p = j then newSet (m := m) u (y.2 j) (y.2 i) else y.2 p) := fun _ => rfl
      rw [he (Switch k x), hs]
      by_cases hp : p = i
      · subst p
        simp [hij.symm, ht]
      · by_cases hq : p = j
        · subst p
          simp [hij.symm, ht]
        · simp [hp, hq]
  · simp [weightF, hs, Equiv.Perm.sign_swap hij]
  · intro l hl
    have hh : u ≤ (ofLex l).1.val := by
      have hh := (Prod.Lex.le_iff.mp hl)
      rcases hh with hh | ⟨hh, _⟩
      · exact (Fin.le_of_lt hh)
      · exact le_of_eq (congrArg Fin.val hh)
    change _ ∧ (∃ z, _ = some z ∧ _ = some z) ↔ _ ∧ (∃ z, _ = some z ∧ _ = some z)
    rw [hpre _ _ hh, hpre _ _ hh]

lemma good_iff {n m t : ℕ} (a b : Fin t → BlockIndex n m) (x : Family n t) :
    disjointPaths a (fun i => b (x.1 i)) x.2 ↔ validF a b x ∧ ¬ ∃ k, Hit a b x k := by
  constructor
  · rintro ⟨hV, hF, hC⟩
    refine ⟨hV, ?_⟩
    rintro ⟨k, hk⟩
    let u := (ofLex k).1
    let i := (ofLex (ofLex k).2).1
    let l := (ofLex (ofLex k).2).2
    change i ≠ l ∧ ∃ z, trace (a i) (b (x.1 i)) (x.2 i) u.val = some z ∧
      trace (a l) (b (x.1 l)) (x.2 l) u.val = some z at hk
    obtain ⟨hne, z, hi, hl⟩ := hk
    by_cases hm : m < u.val
    · let d : Fin (n + 1) := ⟨u.val - (m + 1), by have := u.isLt; omega⟩
      obtain ⟨hdi, hzi⟩ := (first_trace hm).mp hi
      obtain ⟨hdl, hzl⟩ := (first_trace hm).mp hl
      exact hF i l hne (congrArg Prod.fst (hzi.trans hzl.symm)) d hdi hdl
        (congrArg Prod.snd (hzi.trans hzl.symm))
    · obtain ⟨hdi, hzi⟩ := (chain_trace hm).mp hi
      obtain ⟨hdl, hzl⟩ := (chain_trace hm).mp hl
      have hq : qb (b (x.1 i)) = qb (b (x.1 l)) := congrArg Prod.fst (hzi.trans hzl.symm)
      rcases hC i l hne hq with h | h
      · exact (not_lt_of_ge (hdl.1.trans hdi.2)) h
      · exact (not_lt_of_ge (hdi.1.trans hdl.2)) h
  · rintro ⟨hV, hN⟩
    refine ⟨hV, ?_, ?_⟩
    · intro i l hne hr d hi hl hh
      let u : Fin (m + n + 2) := ⟨m + 1 + d.val, by have := d.isLt; omega⟩
      let k : Key m n t := toLex (u, toLex (i, l))
      have hm : m < u.val := by dsimp [u]; omega
      have hd : u.val - (m + 1) = d.val := by simp [u]
      apply hN
      refine ⟨k, hne, ((a i).1.val, ht (x.2 i) d.val), ?_, ?_⟩
      · apply (first_trace hm).mpr
        rw [hd]
        exact ⟨hi, rfl⟩
      · apply (first_trace hm).mpr
        rw [hd]
        exact ⟨hl, Prod.ext hr.symm hh.symm⟩
    · intro i l hne hq
      by_contra! h
      have hi := (hV i).1
      have hl := (hV l).1
      let u := max (b (x.1 i)).1.val (b (x.1 l)).1.val
      have hri : u ≤ (a i).1.val := max_le hi h.1
      have hrl : u ≤ (a l).1.val := max_le h.2 hl
      have hum : u ≤ m := hri.trans (Nat.le_of_lt_succ (a i).1.isLt)
      let k : Key m n t := toLex (⟨u, by omega⟩, toLex (i, l))
      apply hN
      have hm : ¬ m < u := Nat.not_lt_of_ge hum
      exact ⟨k, hne, (qb (b (x.1 i)), 0), (chain_trace hm).mpr ⟨⟨le_max_left _ _, hri⟩, rfl⟩,
        (chain_trace hm).mpr ⟨⟨le_max_right _ _, hrl⟩, congrArg (fun q => (q, 0)) hq.symm⟩⟩

lemma good_sum {n m t : ℕ} (a b : Fin t → BlockIndex n m) :
    (∑ x : Family n t, if validF a b x ∧ ¬ ∃ k, Hit a b x k then weightF x else 0) =
      (pathCount true a b : ℚ) := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [pathCount, if_true, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro π _
  calc
    _ = ∑ S : Fin t → Finset (Fin n),
        if disjointPaths a (fun i => b (π i)) S then ((Equiv.Perm.sign π : ℤ) : ℚ) else 0 := by
      apply Finset.sum_congr rfl
      intro S _
      rw [good_iff a b (π, S)]
      split_ifs <;> rfl
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma det_paths {n m t : ℕ} (a b : Fin t → BlockIndex n m) :
    ((blockPascal n m).submatrix a b).det = (pathCount true a b : ℚ) := by
  exact (det_total a b).trans ((cancel_selected (validF a b) (Hit a b) weightF Switch
    (switch_at a b)).trans (good_sum a b))

lemma aux_rows {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℚ) :
    ∃ f : Fin M.rank ↪ ι, (M.submatrix f id).rank = M.rank := by
  classical
  obtain ⟨α, f, hf, hspan, hind⟩ := exists_linearIndependent' ℚ M.row
  letI : Finite α := Finite.of_injective f hf
  letI : Fintype α := Fintype.ofFinite α
  let B : Matrix α κ ℚ := M.submatrix f id
  have hB : B.rank = M.rank := by
    rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
    exact congrArg (fun S : Submodule ℚ (κ → ℚ) => Module.finrank ℚ S) hspan
  have hcard : Fintype.card α = M.rank := (hind.rank_matrix (M := B)).symm.trans hB
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨e.toEmbedding.trans ⟨f, hf⟩, ?_⟩
  calc
    _ = (B.submatrix e (Equiv.refl κ)).rank := rfl
    _ = B.rank := Matrix.rank_submatrix B e (Equiv.refl κ)
    _ = _ := hB

lemma aux_minor {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℚ) :
    ∃ (f : Fin M.rank ↪ ι) (g : Fin M.rank ↪ κ), (M.submatrix f g).det ≠ 0 := by
  classical
  obtain ⟨f, hf⟩ := aux_rows M
  let B : Matrix (Fin M.rank) κ ℚ := M.submatrix f id
  have hB : Bᵀ.rank = M.rank := (Matrix.rank_transpose B).trans hf
  obtain ⟨g, hg⟩ := aux_rows Bᵀ
  let e : Fin M.rank ≃ Fin Bᵀ.rank := finCongr hB.symm
  refine ⟨f, e.toEmbedding.trans g, ?_⟩
  let D : Matrix (Fin M.rank) (Fin M.rank) ℚ := M.submatrix f (e.toEmbedding.trans g)
  have hD : D.rank = M.rank := by
    rw [← Matrix.rank_transpose D]
    calc
      _ = ((Bᵀ.submatrix g id).submatrix e (Equiv.refl _)).rank := rfl
      _ = _ := (Matrix.rank_submatrix _ e (Equiv.refl _)).trans (hg.trans hB)
  have hind : LinearIndependent ℚ D.row := by
    apply linearIndependent_iff_card_le_finrank_span.mpr
    change Fintype.card (Fin M.rank) ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range D.row))
    rw [← Matrix.rank_eq_finrank_span_row, hD, Fintype.card_fin]
  exact Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_row hind)

lemma count_unsigned {n m t : ℕ} (a b : Fin t → BlockIndex n m)
    (h : pathCount true a b ≠ 0) : pathCount false a b ≠ 0 := by
  classical
  intro hz
  let c (π : Equiv.Perm (Fin t)) : ℤ :=
    ((Finset.univ.filter (disjointPaths a (fun i => b (π i)))).card : ℤ)
  have hz' : ∑ π, c π = 0 := by
    simpa only [pathCount, Bool.false_eq_true, if_false, one_mul] using hz
  apply h
  unfold pathCount
  apply Finset.sum_eq_zero
  intro π hπ
  have H : c π = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => show 0 ≤ c j from Int.natCast_nonneg _)).mp hz' π hπ
  change (if true = true then (Equiv.Perm.sign π : ℤ) else 1) * c π = 0
  rw [H, mul_zero]

end OMA.S_mo_284251

open OMA.S_mo_284251

theorem OMA.solution : type_of% @OMA.S_mo_284251.main := by
  classical
  intro n m _ rows cols A
  obtain ⟨f, g, hfg⟩ := aux_minor A
  have hdet (t : ℕ) (f : Fin t ↪ ↥rows) (g : Fin t ↪ ↥cols) :
      (A.submatrix f g).det = (pathCount true (fun i => (f i).val) (fun i => (g i).val) : ℚ) := det_paths _ _
  have hn : pathCount true (fun i => (f i).val) (fun i => (g i).val) ≠ 0 := by
    intro hz
    exact hfg (by rw [hdet, hz, Int.cast_zero])
  have hr : A.rank ∈ Finset.range (min rows.card cols.card + 1) := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    exact le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
  have hle (s : Bool) (hs : pathCount s (fun i => (f i).val) (fun i => (g i).val) ≠ 0) :
      A.rank ≤ pathRank s rows cols := by
    unfold pathRank
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hr, f, g, hs⟩)
  refine ⟨le_antisymm (hle true hn) ?_, hle false (count_unsigned _ _ hn)⟩
  unfold pathRank
  apply Finset.sup_le
  intro t ht
  obtain ⟨_, f', g', hn'⟩ := Finset.mem_filter.mp ht
  have he : (A.submatrix f' g').det ≠ 0 := by
    rw [hdet]
    exact_mod_cast hn'
  have hfull := (Matrix.linearIndependent_rows_of_det_ne_zero he).rank_matrix
  change t ≤ A.rank
  rw [← Fintype.card_fin t, ← hfull]
  exact Matrix.rank_submatrix_le A f' g'