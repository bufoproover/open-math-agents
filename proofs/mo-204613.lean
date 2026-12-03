import OMAStatements.S_mo_204613
open Finset OMA.S_mo_204613
namespace OMAYoung
abbrev Pm (α : Type*) := Equiv.Perm α
abbrev GA (α : Type*) := MonoidAlgebra ℂ (Pm α)
noncomputable def wt {α : Type*} [Fintype α] [DecidableEq α] : Pm α →* ℂ :=
  (Int.castRingHom ℂ).toMonoidHom.comp ((Units.coeHom ℤ).comp Equiv.Perm.sign)
def stab {α : Type*} (f : α → ℕ) (s : Set α) : Subgroup (Pm α) where
  carrier := {w | (∀ i, f (w i) = f i) ∧ ∀ i ∉ s, w i = i}
  one_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨fun i => (ha (b i)).trans (hb i), fun i hi => show a (b i) = i by rw [hb' i hi, ha' i hi]⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨fun i => by simpa using (ha (a⁻¹ i)).symm,
      fun i hi => a.injective (by simpa using (ha' i hi).symm)⟩
lemma stab_mem {α : Type*} {f : α → ℕ} {s : Set α} {g : Pm α} :
    g ∈ stab f s ↔ (∀ i, f (g i) = f i) ∧ ∀ i ∉ s, g i = i := Iff.rfl
lemma stab_moves {α : Type*} {f : α → ℕ} {s : Set α} {g : Pm α} {a : α}
    (hg : g ∈ stab f s) (ha : a ∈ s) : g a ∈ s := by
  by_contra h
  have he : g a = a := g.injective ((stab_mem.mp hg).2 _ h)
  exact h (he.symm ▸ ha)
noncomputable def delta {α : Type*} (w : Pm α) : GA α := MonoidAlgebra.single w 1
lemma delta_mul {α : Type*} (g h : Pm α) : delta g * delta h = delta (g * h) := by
  simp [delta, MonoidAlgebra.single_mul_single]
@[simp] lemma delta_one {α : Type*} : delta (1 : Pm α) = 1 := rfl
@[simp] lemma delta_self {α : Type*} [DecidableEq α] (a : α) : delta (Equiv.swap a a) = 1 := by
  rw [Equiv.swap_self]; rfl
noncomputable def elts {α : Type*} [Fintype α] [DecidableEq α]
    (H : Subgroup (Pm α)) : Finset (Pm α) := by
  classical exact univ.filter (· ∈ H)
@[simp] lemma mem_elts {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (Pm α)} {g : Pm α} : g ∈ elts H ↔ g ∈ H := by
  classical simp [elts]
noncomputable def sy {α : Type*} [Fintype α] [DecidableEq α]
    (H : Subgroup (Pm α)) (χ : Pm α →* ℂ) : GA α := ∑ g ∈ elts H, χ g • delta g
lemma sy_right {α : Type*} [Fintype α] [DecidableEq α]
    (H : Subgroup (Pm α)) (χ : Pm α →* ℂ) {w : Pm α} (hw : w ∈ H) :
    sy H χ * delta w = χ w⁻¹ • sy H χ := by
  classical
  have hn : χ w ≠ 0 := (Group.isUnit w).map χ |>.ne_zero
  simp only [sy, sum_mul, smul_sum, smul_mul_assoc, delta_mul]
  refine sum_bij' (fun g _ => g * w) (fun g _ => g * w⁻¹) ?_ ?_ ?_ ?_ ?_
  · exact fun g hg => mem_elts.mpr (H.mul_mem (mem_elts.mp hg) hw)
  · exact fun g hg => mem_elts.mpr (H.mul_mem (mem_elts.mp hg) (H.inv_mem hw))
  · intros; simp
  · intros; simp
  · intro g hg; simp only [smul_smul, map_inv, map_mul]
    congr 1; field_simp
lemma sy_left {α : Type*} [Fintype α] [DecidableEq α]
    (H : Subgroup (Pm α)) (χ : Pm α →* ℂ) {w : Pm α} (hw : w ∈ H) :
    delta w * sy H χ = χ w⁻¹ • sy H χ := by
  classical
  have hn : χ w ≠ 0 := (Group.isUnit w).map χ |>.ne_zero
  simp only [sy, mul_sum, smul_sum, mul_smul_comm, delta_mul]
  refine sum_bij' (fun g _ => w * g) (fun g _ => w⁻¹ * g) ?_ ?_ ?_ ?_ ?_
  · exact fun g hg => mem_elts.mpr (H.mul_mem hw (mem_elts.mp hg))
  · exact fun g hg => mem_elts.mpr (H.mul_mem (H.inv_mem hw) (mem_elts.mp hg))
  · intros; simp
  · intros; simp
  · intro g hg; simp only [smul_smul, map_inv, map_mul]
    congr 1; field_simp
lemma sy_absorb {α : Type*} [Fintype α] [DecidableEq α]
    {K H : Subgroup (Pm α)} (hh : K ≤ H) :
    sy K 1 * sy H 1 = ((elts K).card : ℂ) • sy H 1 := by
  classical
  conv_lhs => rw [sy]; simp only [MonoidHom.one_apply, one_smul, sum_mul]
  calc
    _ = ∑ _g ∈ elts K, sy H 1 := by
      apply sum_congr rfl
      intro g hg
      simpa using sy_left H 1 (hh (mem_elts.mp hg))
    _ = _ := by rw [sum_const, Nat.cast_smul_eq_nsmul]
lemma swap_stab {α : Type*} [DecidableEq α] {f : α → ℕ} {s : Set α} {a b : α}
    (hf : f a = f b) (ha : a ∈ s) (hb : b ∈ s) : Equiv.swap a b ∈ stab f s := by
  refine ⟨?_, ?_⟩
  · intro i; by_cases h : i = a
    · subst i; simpa using hf.symm
    by_cases k : i = b
    · subst i; simpa using hf
    rw [Equiv.swap_apply_of_ne_of_ne h k]
  · intro i hi
    exact Equiv.swap_apply_of_ne_of_ne (fun e => hi (e ▸ ha)) (fun e => hi (e ▸ hb))
lemma wt_swap {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (h : a ≠ b) :
    wt (Equiv.swap a b) = -1 := by simp [wt, Equiv.Perm.sign_swap h]
@[simp] lemma wt_inv {α : Type*} [Fintype α] [DecidableEq α] (g : Pm α) : wt g⁻¹ = wt g := by
  change ((↑(Equiv.Perm.sign g⁻¹) : ℤ) : ℂ) = _
  rw [Equiv.Perm.sign_inv]; rfl
@[simp] lemma swap_inv {α : Type*} [DecidableEq α] (a b : α) :
    (Equiv.swap a b)⁻¹ = Equiv.swap a b := Equiv.symm_swap a b
@[simp] lemma swap_sq {α : Type*} [DecidableEq α] (a b : α) :
    Equiv.swap a b * Equiv.swap a b = 1 := by simpa only [swap_inv] using inv_mul_cancel (Equiv.swap a b)
lemma swap_mul_swap_mul {α : Type*} [DecidableEq α] (g : Pm α) (a b : α) :
    g * Equiv.swap a b = Equiv.swap (g a) (g b) * g := by
  ext i
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, g.apply_eq_iff_eq]
  split_ifs <;> simp_all
def fixAt {α : Type*} (H : Subgroup (Pm α)) (a : α) : Subgroup (Pm α) where
  carrier := {g | g ∈ H ∧ g a = a}
  one_mem' := ⟨H.one_mem, rfl⟩
  mul_mem' := fun ⟨hg, he⟩ ⟨hh, hf⟩ => ⟨H.mul_mem hg hh, by simp [Equiv.Perm.mul_apply, he, hf]⟩
  inv_mem' := by
    rintro g ⟨hg, he⟩
    exact ⟨H.inv_mem hg, g.injective (by simpa using he.symm)⟩
lemma fixAt_mem {α : Type*} {H : Subgroup (Pm α)} {a : α} {g : Pm α} :
    g ∈ fixAt H a ↔ g ∈ H ∧ g a = a := Iff.rfl
lemma split_sum {α : Type*} [Fintype α] [DecidableEq α] {M : Type*} [AddCommMonoid M]
    (H : Subgroup (Pm α)) (a : α) (s : Finset α)
    (hs : ∀ b ∈ s, Equiv.swap a b ∈ H) (ho : ∀ g ∈ H, g⁻¹ a ∈ s) (f : Pm α → M) :
    (∑ g ∈ elts H, f g) = ∑ g ∈ elts (fixAt H a), ∑ b ∈ s, f (g * Equiv.swap a b) := by
  classical
  rw [← sum_product (f := fun p : Pm α × α => f (p.1 * Equiv.swap a p.2))]
  refine sum_bij' (fun g _ => (g * Equiv.swap a (g⁻¹ a), g⁻¹ a))
    (fun p _ => p.1 * Equiv.swap a p.2) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    have h := mem_elts.mp hg
    exact mem_product.mpr ⟨mem_elts.mpr (fixAt_mem.mpr ⟨H.mul_mem h (hs _ (ho _ h)), by simp [Equiv.Perm.mul_apply]⟩), ho _ h⟩
  · intro p hp
    obtain ⟨hg, hb⟩ := mem_product.mp hp
    exact mem_elts.mpr (H.mul_mem (fixAt_mem.mp (mem_elts.mp hg)).1 (hs _ hb))
  · intros; simp [mul_assoc]
  · intro p hp
    have he := (fixAt_mem.mp (mem_elts.mp (mem_product.mp hp).1)).2
    have he' : p.1⁻¹ a = a := by simpa using (p.1.symm_apply_eq).2 he.symm
    simp [mul_inv_rev, Equiv.Perm.mul_apply, he']
  · intros; simp [mul_assoc]
lemma sy_split_right {α : Type*} [Fintype α] [DecidableEq α] (H : Subgroup (Pm α))
    (χ : Pm α →* ℂ) (a : α) (s : Finset α)
    (hs : ∀ b ∈ s, Equiv.swap a b ∈ H) (ho : ∀ g ∈ H, g⁻¹ a ∈ s) :
    sy H χ = sy (fixAt H a) χ * (∑ b ∈ s, χ (Equiv.swap a b) • delta (Equiv.swap a b)) := by
  conv_lhs => rw [sy, split_sum H a s hs ho]
  simp only [sy, sum_mul, smul_mul_assoc, mul_sum, smul_sum, mul_smul_comm, delta_mul, smul_smul, map_mul]
  rw [sum_comm]
  simp only [mul_comm]
lemma unsigned_split_left {α : Type*} [Fintype α] [DecidableEq α] (H : Subgroup (Pm α))
    (a : α) (s : Finset α)
    (hs : ∀ b ∈ s, Equiv.swap a b ∈ H) (ho : ∀ g ∈ H, g a ∈ s) :
    sy H 1 = (∑ b ∈ s, delta (Equiv.swap a b)) * sy (fixAt H a) 1 := by
  classical
  simp only [sy, MonoidHom.one_apply, one_smul, sum_mul, mul_sum, delta_mul]
  rw [sum_comm, ← sum_product (f := fun p : α × Pm α => delta (Equiv.swap a p.1 * p.2))]
  refine sum_bij' (fun g _ => (g a, Equiv.swap a (g a) * g))
    (fun p _ => Equiv.swap a p.1 * p.2) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    have h := mem_elts.mp hg
    exact mem_product.mpr ⟨ho _ h, mem_elts.mpr (fixAt_mem.mpr ⟨H.mul_mem (hs _ (ho _ h)) h, by simp [Equiv.Perm.mul_apply]⟩)⟩
  · intro p hp
    obtain ⟨hb, hg⟩ := mem_product.mp hp
    exact mem_elts.mpr (H.mul_mem (hs _ hb) (fixAt_mem.mp (mem_elts.mp hg)).1)
  · intro g hg; simp [← mul_assoc]
  · intro p hp
    have he := (fixAt_mem.mp (mem_elts.mp (mem_product.mp hp).2)).2
    simp [Equiv.Perm.mul_apply, he, ← mul_assoc]
  · intro g hg; simp [← mul_assoc]
lemma smul_cancel {α : Type*} {c : ℂ} (hc : c ≠ 0) {a b : GA α} (h : c • a = c • b) : a = b := by
  have h' : c • (a - b) = 0 := by simp [smul_sub,h]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_left hc)
lemma eq_zero_of_neg {α : Type*} {a : GA α} (h : -a = a) : a = 0 := by
  apply smul_cancel (c := (2:ℂ)) (by norm_num)
  rw [smul_zero,two_smul]
  simpa using (congrArg (fun z => z+a) h).symm
lemma cancel_char {α : Type*} [Fintype α] [DecidableEq α] {H K : Subgroup (Pm α)}
    {x u v : Pm α} (hu : u ∈ H) (hv : v ∈ K) (hs : wt u = -1) (hx : u * x = x * v) :
    sy H wt * delta x * sy K 1 = 0 := by
  have h1 := sy_right H wt hu
  have h2 := sy_left K 1 hv
  simp only [wt_inv, hs, neg_smul, one_smul, MonoidHom.one_apply] at h1 h2
  apply eq_zero_of_neg
  calc
    _ = sy H wt * delta (u * x) * sy K 1 := by rw [← delta_mul, ← mul_assoc, h1]; simp
    _ = _ := by rw [hx, ← delta_mul]; simp only [mul_assoc, h2]
lemma cancel_char' {α : Type*} [Fintype α] [DecidableEq α] {H K : Subgroup (Pm α)}
    {x u v : Pm α} (hu : u ∈ H) (hv : v ∈ K) (hs : wt v = -1) (hx : u * x = x * v) :
    sy H 1 * delta x * sy K wt = 0 := by
  have h1 := sy_right H 1 hu
  have h2 := sy_left K wt hv
  simp only [wt_inv, hs, neg_smul, one_smul, MonoidHom.one_apply] at h1 h2
  apply eq_zero_of_neg
  calc
    _ = sy H 1 * delta (x * v) * sy K wt := by rw [← delta_mul]; simp only [mul_assoc,h2,mul_neg]
    _ = _ := by rw [← hx, ← delta_mul, ← mul_assoc,h1]
lemma sy_empty {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℕ) :
    elts (stab f ∅) = {1} := by
  classical
  ext g
  simp only [mem_elts, mem_singleton,stab_mem, Set.mem_empty_iff_false, not_false_eq_true, true_implies]
  constructor
  · intro h; ext i; exact h.2 i
  · rintro rfl; exact ⟨fun _ => rfl,fun _ => rfl⟩

abbrev row {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) (a : Fin r) := (T.symm a).1.1
abbrev col {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) (a : Fin r) := (T.symm a).1.2
abbrev R {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) := stab (row T) Set.univ
abbrev C {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) := stab (col T) Set.univ
lemma coords_inj {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) {a b : Fin r}
    (hr : row T a = row T b) (hc : col T a = col T b) : a = b :=
  T.symm.injective (Subtype.ext (Prod.ext hr hc))
lemma diag_mem {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) (a : Fin r) :
    (row T a, col T a) ∈ D := (T.symm a).2
lemma diag_lift {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) {i j : ℕ}
    (h : (i,j) ∈ D) : ∃ a, row T a = i ∧ col T a = j := by
  refine ⟨T ⟨(i,j), h⟩, ?_, ?_⟩ <;> simp [row,col]

set_option maxHeartbeats 1500000 in
lemma garnir {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) (i : ℕ) (b : Fin r)
    (hb : i < row T b) :
    (∑ a ∈ univ.filter (fun a => row T a = i), delta (Equiv.swap b a)) * sy (R T) 1 * sy (C T) wt =
      -(sy (R T) 1 * sy (C T) wt) := by
  classical
  let s : Finset (Fin r) := univ.filter (fun a => row T a = i)
  have hbs : b ∉ s := by simp [s,ne_of_gt hb]
  let H : Subgroup (Pm (Fin r)) := stab (fun _ => 0) (↑(insert b s) : Set (Fin r))
  have hs : ∀ a ∈ insert b s, Equiv.swap b a ∈ H :=
    fun a ha => swap_stab rfl (mem_insert_self _ _) ha
  have ho : ∀ g ∈ H, g b ∈ insert b s := fun g hg => stab_moves hg (mem_insert_self _ _)
  have hle : fixAt H b ≤ R T := by
    intro g hg
    obtain ⟨hg,hfix⟩ := fixAt_mem.mp hg
    refine ⟨?_,by simp⟩
    intro j
    by_cases hj : j ∈ s
    · have hh := stab_moves hg (mem_insert_of_mem hj)
      rcases mem_insert.mp hh with h | h
      · have he := g.injective (h.trans hfix.symm)
        exact (hbs (he ▸ hj)).elim
      · exact ((mem_filter.mp h).2).trans ((mem_filter.mp hj).2).symm
    · by_cases he : j = b
      · subst j; rw [hfix]
      · rw [(stab_mem.mp hg).2 _ (by simp [he,hj])]
  have hz : sy H 1 * sy (R T) 1 * sy (C T) wt = 0 := by
    have hr : sy (R T) 1 = ∑ p ∈ elts (R T), delta p := by simp [sy]
    rw [hr,mul_sum,sum_mul]
    apply sum_eq_zero
    intro p hp
    have hh := (stab_mem.mp (mem_elts.mp hp)).1
    have hhp := (stab_mem.mp ((R T).inv_mem (mem_elts.mp hp))).1
    obtain ⟨y,hyr,hyc⟩ := diag_lift T (D.up_left_mem (show i ≤ row T (p⁻¹ b) by rw [hhp]; exact hb.le) le_rfl (diag_mem T (p⁻¹ b)))
    have hyne : p⁻¹ b ≠ y := by intro he; have := (hhp b).symm.trans ((congrArg (row T) he).trans hyr); omega
    have hyp : p y ∈ s := by simp [s,hh y,hyr]
    refine cancel_char' (hs _ (mem_insert_of_mem hyp)) (swap_stab hyc.symm (Set.mem_univ _) (Set.mem_univ _)) (wt_swap hyne) ?_
    simpa using (swap_mul_swap_mul p (p⁻¹ b) y).symm
  rw [unsigned_split_left H b (insert b s) hs ho, mul_assoc _ (sy (fixAt H b) 1), sy_absorb hle,
    mul_smul_comm, smul_mul_assoc] at hz
  have hne : ((elts (fixAt H b)).card : ℂ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨1,mem_elts.mpr ((fixAt H b).one_mem)⟩).ne'
  have hzero := smul_cancel hne (hz.trans (smul_zero _).symm)
  rw [sum_insert hbs,delta_self,add_mul,one_mul,add_mul,add_comm] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

def key {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) (a : Fin r) : ℕᵒᵈ ×ₗ ℕ :=
  toLex (OrderDual.toDual (row T a), col T a)
lemma key_lt {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) (a b : Fin r) :
    key T a < key T b ↔ row T b < row T a ∨ (row T a = row T b ∧ col T a < col T b) := by
  simp [key, Prod.Lex.lt_iff]
lemma key_inj {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) : Function.Injective (key T) := by
  intro a b h
  have hh := congrArg ofLex h
  exact coords_inj T (congrArg Prod.fst hh) (congrArg Prod.snd hh)
noncomputable def arm {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) (a : Fin r) : Finset (Fin r) := by
  classical exact univ.filter (fun b => row T b = row T a ∧ col T a ≤ col T b)
noncomputable def leg {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) (a : Fin r) : Finset (Fin r) := by
  classical exact univ.filter (fun b => col T b = col T a ∧ row T a < row T b)
@[simp] lemma mem_arm {r : ℕ} {D : YoungDiagram} {T : Cells D ≃ Fin r} {a b : Fin r} :
    b ∈ arm T a ↔ row T b = row T a ∧ col T a ≤ col T b := by classical simp [arm]
@[simp] lemma mem_leg {r : ℕ} {D : YoungDiagram} {T : Cells D ≃ Fin r} {a b : Fin r} :
    b ∈ leg T a ↔ col T b = col T a ∧ row T a < row T b := by classical simp [leg]
lemma arm_count {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) (a : Fin r) :
    (arm T a).card = D.rowLen (row T a) - col T a := by
  classical
  calc
    _ = (Ico (col T a) (D.rowLen (row T a))).card := by
      apply card_bij (fun b _ => col T b)
      · intro b hb
        obtain ⟨hr,hc⟩ := mem_arm.mp hb
        exact mem_Ico.mpr ⟨hc, hr ▸ YoungDiagram.mem_iff_lt_rowLen.mp (diag_mem T b)⟩
      · intro b hb c hc hh
        exact coords_inj T ((mem_arm.mp hb).1.trans (mem_arm.mp hc).1.symm) hh
      · intro j hj
        obtain ⟨b,hr,hc⟩ := diag_lift T (YoungDiagram.mem_iff_lt_rowLen.mpr (mem_Ico.mp hj).2)
        exact ⟨b,mem_arm.mpr ⟨hr,hc.symm ▸ (mem_Ico.mp hj).1⟩,hc⟩
    _ = _ := by simp
lemma leg_count {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) (a : Fin r) :
    (leg T a).card = D.colLen (col T a) - (row T a + 1) := by
  classical
  calc
    _ = (Ico (row T a + 1) (D.colLen (col T a))).card := by
      apply card_bij (fun b _ => row T b)
      · intro b hb
        obtain ⟨hc,hr⟩ := mem_leg.mp hb
        exact mem_Ico.mpr ⟨hr, hc ▸ YoungDiagram.mem_iff_lt_colLen.mp (diag_mem T b)⟩
      · intro b hb c hc hh
        exact coords_inj T hh ((mem_leg.mp hb).1.trans (mem_leg.mp hc).1.symm)
      · intro i hi
        obtain ⟨b,hr,hc⟩ := diag_lift T (YoungDiagram.mem_iff_lt_colLen.mpr (mem_Ico.mp hi).2)
        exact ⟨b,mem_leg.mpr ⟨hc,hr.symm ▸ (mem_Ico.mp hi).1⟩,hr⟩
    _ = _ := by simp
lemma hook_count {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) :
    (∏ a : Fin r, ((arm T a).card + (leg T a).card)) = hookProduct D := by
  classical
  unfold hookProduct
  refine prod_bij (fun a _ => (row T a,col T a)) ?_ ?_ ?_ ?_
  · intro a ha; exact (T.symm a).2
  · intro a ha b hb h; exact coords_inj T (congrArg Prod.fst h) (congrArg Prod.snd h)
  · rintro ⟨i,j⟩ h
    obtain ⟨b,hr,hc⟩ := diag_lift T h
    exact ⟨b,mem_univ _,Prod.ext hr hc⟩
  · intro a ha
    have hh := YoungDiagram.mem_iff_lt_rowLen.mp (diag_mem T a)
    rw [arm_count, leg_count]
    dsimp
    omega
noncomputable def pref {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) (a : Fin r) : Finset (Fin r) := by
  classical exact univ.filter (fun b => key T b < key T a)
@[simp] lemma mem_pref {r : ℕ} {D : YoungDiagram} {T : Cells D ≃ Fin r} {a b : Fin r} :
    b ∈ pref T a ↔ row T a < row T b ∨ (row T b = row T a ∧ col T b < col T a) := by
  classical simp [pref,key_lt]
lemma prefix_ind {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) (P : Finset (Fin r) → Prop)
    (h0 : P ∅) (hs : ∀ a, P (pref T a) → P (insert a (pref T a))) : P univ := by
  classical
  suffices H : ∀ s : Finset (Fin r), (∀ a ∈ s, ∀ b, key T b < key T a → b ∈ s) → P s by
    exact H _ (by simp)
  intro s
  induction s using Finset.induction_on_max_value (key T) with
  | empty => exact fun _ => h0
  | insert a s ha hmax ih =>
    intro H
    have he : s = pref T a := by
      ext b
      simp only [pref, mem_filter, mem_univ, true_and]
      constructor
      · intro hb
        exact lt_of_le_of_ne (hmax b hb) (fun h => ha ((key_inj T h) ▸ hb))
      · intro hb
        rcases mem_insert.mp (H a (mem_insert_self _ _) b hb) with h | h
        · subst b; exact (lt_irrefl _ hb).elim
        · exact h
    have hh : P s := ih (by
      intro b hb c hc
      have hca := hc.trans_le (hmax b hb)
      rw [he]; simp [pref,hca])
    rw [he] at hh ⊢
    exact hs _ hh

lemma col_step {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) (a : Fin r) :
    sy (stab (col T) (↑(insert a (pref T a)) : Set (Fin r))) wt =
    sy (stab (col T) (↑(pref T a) : Set (Fin r))) wt *
      (1 - ∑ b ∈ leg T a, delta (Equiv.swap a b)) := by
  classical
  let s := pref T a
  let H := stab (col T) (↑(insert a s) : Set (Fin r))
  have ha : a ∉ s := by simp [s]
  have hone : Equiv.swap a a = (1 : Pm (Fin r)) := Equiv.swap_self a
  have hs : ∀ b ∈ insert a (leg T a), Equiv.swap a b ∈ H := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · rw [hone]; exact H.one_mem
    · obtain ⟨hc,hr⟩ := mem_leg.mp hb
      exact swap_stab hc.symm (mem_insert_self _ _) (mem_insert_of_mem (mem_pref.mpr (Or.inl hr)))
  have ho : ∀ g ∈ H, g⁻¹ a ∈ insert a (leg T a) := by
    intro g hg
    have hx := stab_moves (H.inv_mem hg) (show a ∈ (↑(insert a s) : Set (Fin r)) from mem_insert_self _ _)
    rcases mem_insert.mp hx with h | h
    · exact mem_insert.mpr (Or.inl h)
    · have hc := (stab_mem.mp (H.inv_mem hg)).1 a
      have hr : row T a < row T (g⁻¹ a) := by rcases mem_pref.mp h with h | h; exact h; omega
      exact mem_insert_of_mem (mem_leg.mpr ⟨hc,hr⟩)
  have hf : fixAt H a = stab (col T) (↑s : Set (Fin r)) := by
    ext g
    simp only [fixAt_mem, H, stab_mem]
    constructor
    · rintro ⟨⟨hc,h⟩,ha'⟩
      refine ⟨hc,?_⟩
      intro b hb
      by_cases he : b = a
      · rwa [he]
      · exact h _ (fun hh => (mem_insert.mp hh).elim he hb)
    · rintro ⟨hc,h⟩
      exact ⟨⟨hc,fun b hb => h b (fun hs => hb (mem_insert_of_mem hs))⟩,h a ha⟩
  change sy H wt = _
  rw [sy_split_right H wt a (insert a (leg T a)) hs ho, hf, sum_insert (by simp)]
  have he : (∑ b ∈ leg T a, wt (Equiv.swap a b) • delta (Equiv.swap a b)) =
      -(∑ b ∈ leg T a, delta (Equiv.swap a b)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro b hb
    have hne : a ≠ b := by intro h; subst b; simp at hb
    simp [wt_swap hne]
  simp only [he,hone,map_one,delta_one,one_smul,sub_eq_add_neg,s]

lemma row_step {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) (a : Fin r) :
    (elts (stab (row T) (↑(pref T a) : Set (Fin r))ᶜ)).card =
      (arm T a).card * (elts (stab (row T) (↑(insert a (pref T a)) : Set (Fin r))ᶜ)).card := by
  classical
  let s := pref T a
  let H := stab (row T) (↑s : Set (Fin r))ᶜ
  have ha : a ∉ s := by simp [s]
  have ham (b : Fin r) (h : row T b = row T a) : b ∈ arm T a ↔ b ∉ s := by simp [h,s]
  have hs : ∀ b ∈ arm T a, Equiv.swap a b ∈ H := by
    intro b hb
    have h := (mem_arm.mp hb).1
    exact swap_stab h.symm ha ((ham b h).mp hb)
  have ho : ∀ g ∈ H, g⁻¹ a ∈ arm T a := by
    intro g hg
    exact (ham _ ((stab_mem.mp (H.inv_mem hg)).1 a)).mpr (stab_moves (H.inv_mem hg) ha)
  have hf : fixAt H a = stab (row T) (↑(insert a s) : Set (Fin r))ᶜ := by
    ext g
    simp only [fixAt_mem, H, stab_mem, Set.mem_compl_iff, not_not]
    constructor
    · rintro ⟨⟨hc,h⟩,ha'⟩
      exact ⟨hc,fun b hb => (mem_insert.mp hb).elim (fun he => he ▸ ha') (h b)⟩
    · rintro ⟨hc,h⟩
      exact ⟨⟨hc,fun b hb => h b (mem_insert_of_mem hb)⟩,h a (mem_insert_self _ _)⟩
  have hh := split_sum H a (arm T a) hs ho (fun _ => (1:ℕ))
  simpa [hf, mul_comm] using hh

lemma sy_commute {α : Type*} [Fintype α] [DecidableEq α] (H : Subgroup (Pm α))
    (χ : Pm α →* ℂ) (w : Pm α) (h : ∀ g ∈ H, w * g = g * w) :
    delta w * sy H χ = sy H χ * delta w := by
  simp only [sy,mul_sum,sum_mul,smul_mul_assoc,mul_smul_comm,delta_mul]
  exact sum_congr rfl (fun g hg => by rw [h g (mem_elts.mp hg)])

set_option maxHeartbeats 1200000 in
lemma hook_step {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) (a : Fin r) :
    ((arm T a).card : ℂ) • (sy (R T) 1 * sy (stab (col T) (↑(insert a (pref T a)) : Set (Fin r))) wt * sy (R T) 1 * sy (C T) wt) =
    (((arm T a).card + (leg T a).card : ℕ) : ℂ) • (sy (R T) 1 * sy (stab (col T) (↑(pref T a) : Set (Fin r))) wt * sy (R T) 1 * sy (C T) wt) := by
  classical
  let P := sy (R T) 1
  let N := sy (C T) wt
  let H := stab (col T) (↑(pref T a) : Set (Fin r))
  let B := sy H wt
  let A := P*B*P*N
  let F (b : Fin r) := P*B*delta (Equiv.swap a b)*P*N
  let u : ℂ := (arm T a).card
  let v : ℂ := (leg T a).card
  have he (b : Fin r) (hb : b ∈ leg T a) : u • F b = -A := by
    obtain ⟨hbc,hbr⟩ := mem_leg.mp hb
    let s := univ.filter (fun d => row T d = row T a)
    let G (d : Fin r) := P*B*delta (Equiv.swap b d)*P*N
    have hsum : (∑ d ∈ s, G d) = -A := by
      have h := congrArg (fun z => (P*B)*z) (garnir T (row T a) b hbr)
      simpa only [G,A,s,P,N,mul_neg,mul_assoc,mul_sum,sum_mul] using h
    have hterm : ∀ d ∈ s, G d = if col T a ≤ col T d then F b else 0 := by
      intro d hd
      have hdr := (mem_filter.mp hd).2
      by_cases hdc : col T a ≤ col T d
      · rw [if_pos hdc]
        let t := Equiv.swap a d
        have ht : t ∈ R T := swap_stab hdr.symm (Set.mem_univ _) (Set.mem_univ _)
        have htl : delta t * P = P := by simpa [P] using sy_left (R T) 1 ht
        have htr : P * delta t = P := by simpa [P] using sy_right (R T) 1 ht
        have hcomm : delta t * B = B * delta t := by
          apply sy_commute
          intro g hg
          have hfix := (stab_mem.mp hg).2
          have hfa : g a = a := hfix a (by simp)
          have hfd : g d = d := hfix d (by simp [hdr]; omega)
          simpa [t,hfa,hfd] using (swap_mul_swap_mul g a d).symm
        have htb : t b = b := Equiv.swap_apply_of_ne_of_ne
          (fun h => by rw [h] at hbr; exact (lt_irrefl _ hbr))
          (fun h => by rw [h,hdr] at hbr; exact (lt_irrefl _ hbr))
        have hmove : delta t * delta (Equiv.swap a b) = delta (Equiv.swap b d) * delta t := by
          simp only [delta_mul]; congr 1
          simpa [t,htb,Equiv.swap_comm b d] using swap_mul_swap_mul t a b
        calc
          G d = P*B*delta (Equiv.swap b d)*(delta t*P)*N := by rw [htl]
          _ = P*B*(delta t*delta (Equiv.swap a b))*P*N := by simp only [← mul_assoc,hmove]
          _ = (P*delta t)*B*delta (Equiv.swap a b)*P*N := by simp only [mul_assoc,hcomm]
          _ = F b := by rw [htr]
      · rw [if_neg hdc]
        obtain ⟨z,hzr,hzc⟩ := diag_lift T (D.up_left_mem le_rfl (show col T d ≤ col T b by omega) (diag_mem T b))
        have hds : d ∈ pref T a := mem_pref.mpr (Or.inr ⟨hdr,by omega⟩)
        have hzs : z ∈ pref T a := mem_pref.mpr (Or.inl (by omega))
        have hdz : d ≠ z := fun h => by rw [h,hzr] at hdr; omega
        have hbz : b ≠ z := fun h => by rw [← h,hbc] at hzc; omega
        have hz : B * delta (Equiv.swap b d) * P = 0 := by
          refine cancel_char (swap_stab hzc.symm hds hzs) (swap_stab hzr.symm (Set.mem_univ _) (Set.mem_univ _)) (wt_swap hdz) ?_
          simpa [Equiv.swap_apply_of_ne_of_ne hbz.symm hdz.symm] using
            (swap_mul_swap_mul (Equiv.swap b d) b z).symm
        have hz' := congrArg (fun w => P*w*N) hz
        simpa only [G,mul_assoc,mul_zero,zero_mul] using hz'
    rw [sum_congr rfl hterm, ← sum_filter] at hsum
    have hf : s.filter (fun d => col T a ≤ col T d) = arm T a := by ext d; simp [s,arm]
    rwa [hf,sum_const,← Nat.cast_smul_eq_nsmul ℂ] at hsum
  have hsum : u • (∑ b ∈ leg T a, F b) = -(v • A) := by
    rw [smul_sum, sum_congr rfl he, sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_neg]
  rw [col_step]
  have hex : P * (B * (1 - ∑ b ∈ leg T a, delta (Equiv.swap a b))) * P * N =
      A - ∑ b ∈ leg T a, F b := by
    simp only [A,F,mul_sub,sub_mul,mul_one,mul_sum,sum_mul,mul_assoc]
  change u • (P * (B * (1 - ∑ b ∈ leg T a, delta (Equiv.swap a b))) * P * N) = _
  rw [hex,smul_sub,hsum,Nat.cast_add,add_smul,sub_neg_eq_add]

set_option maxHeartbeats 1200000 in
lemma normalization {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) :
    (sy (R T) 1 * sy (C T) wt) * (sy (R T) 1 * sy (C T) wt) =
    (hookProduct D : ℂ) • (sy (R T) 1 * sy (C T) wt) := by
  classical
  let P := sy (R T) 1
  let N := sy (C T) wt
  let K (s : Finset (Fin r)) := stab (row T) (↑s : Set (Fin r))ᶜ
  let L (s : Finset (Fin r)) := stab (col T) (↑s : Set (Fin r))
  let hs (a : Fin r) := (arm T a).card + (leg T a).card
  have hh := prefix_ind T (fun s => P * sy (L s) wt * P * N =
      ((∏ a ∈ s, hs a) * (elts (K s)).card : ℕ) • (P*N)) (by
    have hk : K ∅ = R T := by simp [K]
    have hl : sy (L ∅) wt = 1 := by simp [L,sy,sy_empty]
    simp only [hl,hk,prod_empty,one_mul,mul_one,P]
    rw [sy_absorb le_rfl,smul_mul_assoc,Nat.cast_smul_eq_nsmul]) (by
    intro a ih
    have ha : a ∉ pref T a := by simp
    have hu : ((arm T a).card : ℂ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr ⟨a,mem_arm.mpr ⟨rfl,le_rfl⟩⟩).ne'
    apply smul_cancel hu
    change ((arm T a).card : ℂ) • (sy (R T) 1 * sy (L (insert a (pref T a))) wt * sy (R T) 1 * sy (C T) wt) = _
    rw [hook_step T a]
    change (hs a : ℂ) • (P * sy (L (pref T a)) wt * P * N) = _
    rw [ih,prod_insert ha]
    have hK : (elts (K (pref T a))).card = _ := row_step T a
    rw [hK]
    simp only [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,Nat.cast_mul]
    congr 1
    ring)
  have hk : K univ = stab (row T) ∅ := by simp [K]
  have hl : L univ = C T := by simp [L]
  rw [hk,hl,sy_empty,card_singleton,mul_one] at hh
  change _ = (hookProduct D : ℂ) • (P*N)
  rw [← hook_count T]
  simpa only [hs,P,N,mul_assoc,Nat.cast_smul_eq_nsmul] using hh

lemma paired {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) (x : Pm (Fin r))
    (hi : Function.Injective (fun a => (row T a, col T (x a)))) :
    ∀ a, (row T a, col T (x a)) ∈ D := by
  classical
  suffices h : ∀ k : ℕ, ∀ a, row T a = k → (row T a, col T (x a)) ∈ D by
    exact fun a => h _ a rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a ha
    by_contra hm
    let j := col T (x a)
    have hlt : ∀ b : Fin r, col T b = j → row T b < k := by
      intro b hb
      by_contra hn
      exact hm (D.up_left_mem (by omega : row T a ≤ row T b) hb.ge (diag_mem T b))
    have hex : ∀ b : Fin r, col T b = j → ∃ c, row T c = row T b ∧ col T (x c) = j := by
      intro b hb
      let f (c : {c : Fin r // row T c = row T b}) : {c : Fin r // row T c = row T b} :=
        ⟨T ⟨(row T c, col T (x c)), ih _ (hlt b hb) c c.2⟩, by simpa [row] using c.2⟩
      have hf : Function.Injective f := by
        intro u v huv
        exact Subtype.ext (hi (congrArg Subtype.val (T.injective (congrArg Subtype.val huv))))
      obtain ⟨c, hc⟩ := Finite.surjective_of_injective hf ⟨b,rfl⟩
      have he : (⟨(row T c, col T (x c)), ih _ (hlt b hb) c c.2⟩ : Cells D) = T.symm b := by
        apply T.injective
        simpa only [Equiv.apply_symm_apply] using (congrArg Subtype.val hc)
      have hcol := congrArg (fun z : Cells D => z.1.2) he
      exact ⟨c, c.2, hcol.trans hb⟩
    choose f hf using hex
    let g (b : {b : Fin r // col T b = j}) : {b : Fin r // col T b = j} :=
      ⟨x (f b b.2), (hf b b.2).2⟩
    have hg : Function.Injective g := by
      intro b c hbc
      have hfbc : f b b.2 = f c c.2 := x.injective (congrArg Subtype.val hbc)
      exact Subtype.ext (coords_inj T ((hf b b.2).1.symm.trans ((congrArg (row T) hfbc).trans (hf c c.2).1)) (b.2.trans c.2.symm))
    obtain ⟨b,hb⟩ := Finite.surjective_of_injective hg ⟨x a,rfl⟩
    have he : f b b.2 = a := x.injective (congrArg Subtype.val hb)
    have hh := (hf b b.2).1
    have hb' := hlt b b.2
    rw [he, ha] at hh
    omega

lemma factor {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) (x : Pm (Fin r))
    (hi : Function.Injective (fun a => (row T a, col T (x a)))) :
    ∃ p q : Pm (Fin r), p ∈ R T ∧ q ∈ C T ∧ x = q * p := by
  classical
  let f (a : Fin r) := T ⟨(row T a, col T (x a)), paired T x hi a⟩
  have hf : Function.Injective f := by
    intro a b h
    exact hi (congrArg Subtype.val (T.injective h))
  let p := Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
  have hr : ∀ a, row T (p a) = row T a := by intro a; change row T (f a) = _; simp [f,row]
  have hc : ∀ a, col T (p a) = col T (x a) := by intro a; change col T (f a) = _; simp [f,col]
  refine ⟨p,x*p⁻¹,⟨hr,by simp⟩,⟨?_,by simp⟩,by simp⟩
  intro a
  simpa [Equiv.Perm.mul_apply] using (hc (p⁻¹ a)).symm

lemma coord_eq {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) (f : ℕ × ℕ → ℕ) :
    coordinateStabilizer T f = elts (stab (fun a => f (T.symm a).1) Set.univ) := by
  classical
  ext g
  simp [coordinateStabilizer,stab_mem]
lemma sym_eq {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) :
    youngSymmetrizer T = sy (R T) 1 * sy (C T) wt := by
  classical
  unfold youngSymmetrizer
  rw [coord_eq,coord_eq]
  congr 1
  · simp [sy,delta]
  · simp only [sy,delta,MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
    rfl
noncomputable def mass {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) (x : Pm (Fin r)) : ℂ := by
  classical exact ∑ p ∈ elts (R T), ∑ q ∈ elts (C T), if p*q = x⁻¹ then wt q else 0
lemma scalar_eq {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) (x : Pm (Fin r)) :
    sandwichScalar T x = (hookProduct D : ℂ) * mass T x := by
  classical
  unfold sandwichScalar mass
  rw [coord_eq,coord_eq]
  rfl

lemma pq_inj {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) {p q u v : Pm (Fin r)}
    (hp : p ∈ R T) (hq : q ∈ C T) (hu : u ∈ R T) (hv : v ∈ C T)
    (he : p*q = u*v) : p=u ∧ q=v := by
  have hh : q=v := by
    apply Equiv.ext
    intro a
    apply coords_inj T
    · have := congrArg (fun g : Pm (Fin r) => row T (g a)) he
      simpa only [Equiv.Perm.mul_apply,(stab_mem.mp hp).1,(stab_mem.mp hu).1] using this
    · exact ((stab_mem.mp hq).1 a).trans ((stab_mem.mp hv).1 a).symm
  subst v
  exact ⟨mul_right_cancel he,rfl⟩
lemma mass_factor {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) {p q : Pm (Fin r)}
    (hp : p ∈ R T) (hq : q ∈ C T) : mass T (q*p) = wt q := by
  classical
  have hpm := mem_elts.mpr ((R T).inv_mem hp)
  have hqm := mem_elts.mpr ((C T).inv_mem hq)
  have huni (u) (hu : u ∈ elts (R T)) (v) (hv : v ∈ elts (C T)) (he : u*v = (q*p)⁻¹) : u=p⁻¹ ∧ v=q⁻¹ :=
    pq_inj T (mem_elts.mp hu) (mem_elts.mp hv) (mem_elts.mp hpm) (mem_elts.mp hqm) (by simpa [mul_inv_rev] using he)
  unfold mass
  rw [sum_eq_single p⁻¹]
  · rw [sum_eq_single q⁻¹]
    · simp [mul_inv_rev]
    · intro v hv hvne
      exact if_neg (fun he => hvne (huni _ hpm v hv he).2)
    · exact fun h => (h hqm).elim
  · intro u hu hune
    exact sum_eq_zero fun v hv => if_neg (fun he => hune (huni u hu v hv he).1)
  · exact fun h => (h hpm).elim

set_option maxHeartbeats 800000 in
lemma sandwich_mid {r : ℕ} {D : YoungDiagram} (T : Cells D ≃ Fin r) (x : Pm (Fin r)) :
    sy (C T) wt * delta x * sy (R T) 1 = mass T x • (sy (C T) wt * sy (R T) 1) := by
  classical
  by_cases hi : Function.Injective (fun a => (row T a, col T (x a)))
  · obtain ⟨p,q,hp,hq,rfl⟩ := factor T x hi
    have hL : delta p * sy (R T) 1 = sy (R T) 1 := by simpa using sy_left (R T) 1 hp
    rw [mass_factor T hp hq, ← delta_mul, ← mul_assoc, sy_right _ _ hq]
    simp only [smul_mul_assoc,mul_assoc,hL,wt_inv]
  · have hex : ∃ a b : Fin r, (row T a, col T (x a)) = (row T b, col T (x b)) ∧ a ≠ b := by
      by_contra h
      apply hi
      intro a b hab
      by_contra hn
      exact h ⟨a,b,hab,hn⟩
    obtain ⟨a,b,hab,hne⟩ := hex
    have hr' := congrArg (fun k : ℕ × ℕ => k.1) hab
    have hc' := congrArg (fun k : ℕ × ℕ => k.2) hab
    have hr : row T a = row T b := hr'
    have hc : col T (x a) = col T (x b) := hc'
    have hm : mass T x = 0 := by
      unfold mass
      refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => if_neg ?_
      intro he
      have he' : x = q⁻¹ * p⁻¹ := by rw [← mul_inv_rev,he,inv_inv]
      have hpp := (stab_mem.mp ((R T).inv_mem (mem_elts.mp hp))).1
      have hqq := (stab_mem.mp ((C T).inv_mem (mem_elts.mp hq))).1
      rw [he'] at hc
      simp only [Equiv.Perm.mul_apply,hqq] at hc
      exact hne (p⁻¹.injective (coords_inj T ((hpp a).trans (hr.trans (hpp b).symm)) hc))
    rw [hm,zero_smul]
    exact cancel_char (swap_stab hc (Set.mem_univ _) (Set.mem_univ _))
      (swap_stab hr (Set.mem_univ _) (Set.mem_univ _)) (wt_swap (fun h => hne (x.injective h)))
      (swap_mul_swap_mul x a b).symm
end OMAYoung
open OMAYoung

theorem OMA.solution : type_of% @OMA.S_mo_204613.main := by
  intro r D T hs x
  rw [sym_eq,scalar_eq]
  let P := sy (R T) 1
  let N := sy (C T) wt
  change (P*N)*delta x*(P*N) = ((hookProduct D.val : ℂ) * mass T x) • (P*N)
  calc
    _ = P * (N * delta x * P) * N := by simp only [mul_assoc]
    _ = mass T x • ((P*N)*(P*N)) := by
      rw [sandwich_mid T x]
      simp only [P,N,mul_smul_comm,smul_mul_assoc,mul_assoc]
    _ = _ := by rw [normalization T]; simp [P,N,smul_smul,mul_comm]
