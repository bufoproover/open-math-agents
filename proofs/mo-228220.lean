import OMAStatements.S_mo_228220

namespace OMA.S_mo_228220

lemma strictFinCount (N B : ℕ) :
    Nat.card {a : Fin N → Fin B // StrictMono a} = Nat.choose B N := by
  classical
  let s := (Finset.univ : Finset (Fin B)).powersetCard N
  let F : {a : Fin N → Fin B // StrictMono a} → s := fun a =>
    ⟨Finset.univ.image a.val, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ a.property.injective, Finset.card_univ, Fintype.card_fin]⟩⟩
  have hf : Function.Bijective F := by
    constructor
    · intro a b h
      apply Subtype.ext
      have ha : (F a).val.card = N := (Finset.mem_powersetCard.mp (F a).property).2
      have h₁ := Finset.orderEmbOfFin_unique ha (f := a.val) (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) a.property
      have h₂ := Finset.orderEmbOfFin_unique ha (f := b.val) (fun i => by
        rw [h]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) b.property
      exact h₁.trans h₂.symm
    · intro b
      have hb := (Finset.mem_powersetCard.mp b.property).2
      refine ⟨⟨b.val.orderEmbOfFin hb, (b.val.orderEmbOfFin hb).strictMono⟩, Subtype.ext ?_⟩
      exact Finset.image_orderEmbOfFin_univ _ _
  rw [Nat.card_congr (Equiv.ofBijective F hf), Nat.card_eq_fintype_card, Fintype.card_coe]
  simp [s, Finset.card_powersetCard]

lemma shiftFinEquiv (n : ℕ) :
    Nonempty ({f : Fin (n + 1) → Fin (n + 1) // Monotone f} ≃
      {g : Fin (n + 1) → Fin (2 * n + 1) // StrictMono g}) := by
  let F : {f : Fin (n + 1) → Fin (n + 1) // Monotone f} →
      {g : Fin (n + 1) → Fin (2 * n + 1) // StrictMono g} := by
    intro f
    refine ⟨fun i => ⟨(f.val i).val + i.val, ?_⟩, ?_⟩
    · have := i.isLt
      have := (f.val i).isLt
      omega
    · intro i j hij
      have h : (f.val i).val ≤ (f.val j).val := f.property hij.le
      change i.val < j.val at hij
      change (f.val i).val + i.val < (f.val j).val + j.val
      omega
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩⟩
  · intro a b h
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hi := congrArg (fun g : {g : Fin (n + 1) → Fin (2 * n + 1) // StrictMono g} =>
      (g.val i).val) h
    change (a.val i).val + i.val = (b.val i).val + i.val at hi
    omega
  · intro g
    have hg (t : ℕ) (ht : t < n + 1) : t ≤ (g.val ⟨t, ht⟩).val := by
      induction t with
      | zero => exact Nat.zero_le _
      | succ t ih =>
        have ht' : t < n + 1 := by omega
        have hp : (⟨t, ht'⟩ : Fin (n + 1)) < ⟨t + 1, ht⟩ := Nat.lt_succ_self t
        have h := g.property hp
        change (g.val ⟨t, ht'⟩).val < (g.val ⟨t + 1, ht⟩).val at h
        have := ih ht'
        omega
    let b : Fin (n + 1) → ℕ := fun i => (g.val i).val - i.val
    have hb (i : Fin (n + 1)) : b i + i.val = (g.val i).val := by
      exact Nat.sub_add_cancel (hg i.val i.isLt)
    have hm : Monotone b := by
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      have h : (g.val i.castSucc).val < (g.val i.succ).val := g.property (Fin.castSucc_lt_succ)
      have hl := hb i.castSucc
      have hr := hb i.succ
      change b i.castSucc + i.val = _ at hl
      change b i.succ + (i.val + 1) = _ at hr
      omega
    have hlast : b (Fin.last n) < n + 1 := by
      have h := hb (Fin.last n)
      change b (Fin.last n) + n = _ at h
      have := (g.val (Fin.last n)).isLt
      omega
    refine ⟨⟨fun i => ⟨b i, (hm (Fin.le_last i)).trans_lt hlast⟩, ?_⟩, Subtype.ext ?_⟩
    · intro i j hij
      exact hm hij
    · funext i
      apply Fin.ext
      exact hb i

end OMA.S_mo_228220

theorem OMA.solution : type_of% @OMA.S_mo_228220.main := by
  intro n hn
  let s := (Finset.univ : Finset (Fin (n + 1) → Fin (n + 1))).filter
    (fun f => ∀ i j : Fin (n + 1), i ≤ j → f i ≤ f j)
  change s.card = _
  have es : s ≃ {f : Fin (n + 1) → Fin (n + 1) // Monotone f} :=
    { toFun := fun f => ⟨f.val, fun i j hij => (Finset.mem_filter.mp f.property).2 i j hij⟩
      invFun := fun f => ⟨f.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => f.property hij⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨e⟩ := OMA.S_mo_228220.shiftFinEquiv n
  calc
    s.card = Nat.card s := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = Nat.card {g : Fin (n + 1) → Fin (2 * n + 1) // StrictMono g} := Nat.card_congr (es.trans e)
    _ = (2 * n + 1).choose (n + 1) := OMA.S_mo_228220.strictFinCount _ _
    _ = (2 * n + 1).choose n := by
      have h := (Nat.choose_symm (n := 2 * n + 1) (k := n) (by omega))
      rwa [show 2 * n + 1 - n = n + 1 by omega] at h
