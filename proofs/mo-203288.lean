import OMAStatements.S_mo_203288

namespace OMA.M203
open Set Function
open scoped BigOperators

theorem constantWeights {I : Type*} (s : Finset I) (c : ℚ) (hs : s.Nonempty) :
    ∑ _i ∈ s, c / s.card = c := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ (by exact_mod_cast (Finset.card_pos.mpr hs).ne')]

open Finset in
theorem finiteCount {P H : Type*} [Fintype P] [Fintype H] [Nonempty H] (R : P → H → Prop) [DecidableRel R]
    (h : ∀ p k, ¬ R p k → Fintype.card {q // R q k} ≤ Fintype.card {j // R p j})
    (hne : ∀ k, (∃ p, ¬ R p k) ∧ (∃ p, R p k)) : Fintype.card P ≤ Fintype.card H := by
  by_contra! hc
  let n := Fintype.card P
  let m := Fintype.card H
  let A (p : P) := Finset.univ.filter fun k => ¬ R p k
  let B (k : H) := Finset.univ.filter fun p => ¬ R p k
  let w (p : P) (k : H) : ℚ := if R p k then 0 else (m : ℚ) / (A p).card
  have col (k : H) : (n : ℚ) < ∑ p, w p k := by
    obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := hne k
    have hb : (B k).Nonempty := ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
    calc
      (n : ℚ) = ∑ p ∈ B k, (n : ℚ) / (B k).card := (constantWeights _ _ hb).symm
      _ < ∑ p ∈ B k, w p k := by
        apply sum_lt_sum_of_nonempty hb
        intro i hi
        have hir := (mem_filter.mp hi).2
        simp only [w, if_neg hir]
        have ap : (0 : ℚ) < (A i).card := by exact_mod_cast card_pos.mpr (show (A i).Nonempty from ⟨k, mem_filter.mpr ⟨mem_univ _, hir⟩⟩)
        have bp : (0 : ℚ) < (B k).card := by exact_mod_cast card_pos.mpr hb
        apply (div_lt_div_iff₀ bp ap).mpr
        let d := (Finset.univ.filter fun j => R i j).card
        let e := (Finset.univ.filter fun p => R p k).card
        have hd : d + (A i).card = m := by simpa only [card_univ] using card_filter_add_card_filter_not (s := (Finset.univ : Finset H)) (p := fun j => R i j)
        have he : e + (B k).card = n := by simpa only [card_univ] using card_filter_add_card_filter_not (s := (Finset.univ : Finset P)) (p := fun p => R p k)
        have hed : e ≤ d := by simpa only [Fintype.card_subtype] using h i k hir
        have ep : 0 < e := card_pos.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, hq⟩⟩
        have hnm : (m : ℚ) < n := by exact_mod_cast hc
        have hed' : (e : ℚ) ≤ d := by exact_mod_cast hed
        have ep' : (0 : ℚ) < e := by exact_mod_cast ep
        have hh := mul_lt_mul_of_pos_right hnm ep'
        have hhh := mul_le_mul_of_nonneg_left hed' (show (0 : ℚ) ≤ n by positivity)
        have hd' : (d : ℚ) + (A i).card = m := by exact_mod_cast hd
        have he' : (e : ℚ) + (B k).card = n := by exact_mod_cast he
        nlinarith only [hh, hhh, congrArg (fun x : ℚ => (n : ℚ) * x) hd', congrArg (fun x : ℚ => (m : ℚ) * x) he']
      _ = ∑ p, w p k := by
        rw [sum_filter]
        apply sum_congr rfl
        intro p _
        by_cases hr : R p k <;> simp [w, hr]
  have row (p : P) : ∑ k, w p k ≤ (m : ℚ) := by
    have he : ∑ k, w p k = ∑ k ∈ A p, (m : ℚ) / (A p).card := by
      rw [sum_filter]
      apply sum_congr rfl
      intro k _
      by_cases hr : R p k <;> simp [w, hr]
    rw [he]
    by_cases ha : (A p).Nonempty
    · rw [constantWeights _ _ ha]
    · rw [Finset.not_nonempty_iff_eq_empty.mp ha, sum_empty]
      positivity
  have hsum := sum_lt_sum_of_nonempty (show (Finset.univ : Finset H).Nonempty from univ_nonempty) (fun k _ => col k)
  rw [sum_comm] at hsum
  have hsum' := sum_le_sum (s := (Finset.univ : Finset P)) (fun p _ => row p)
  simp only [sum_const, card_univ, nsmul_eq_mul] at hsum hsum'
  exact (not_lt_of_ge hsum') (by simpa [m, n, mul_comm] using hsum)

theorem greedy {P H : Type*} [Countable P] (S : P → Set H) (hs : ∀ p, (S p).Infinite) :
    ∃ f : P ↪ H, ∀ p, f p ∈ S p := by
  obtain ⟨e, he⟩ := exists_injective_nat P
  let R (x y : P) := e x < e y
  have wf : WellFounded R := InvImage.wf e Nat.lt_wfRel.wf
  have hx (p : P) (f : ∀ q, R q p → H) : ∃ z ∈ S p, ∀ q h, z ≠ f q h := by
    let j : {q // R q p} → Fin (e p) := fun q => ⟨e q.val,q.property⟩
    have hj : Injective j := fun x y h => Subtype.ext (he (congrArg Fin.val h))
    letI : Finite {q // R q p} := Finite.of_injective j hj
    let F : {q // R q p} → H := fun q => f q.val q.property
    obtain ⟨z,hz,hz'⟩ := (hs p).exists_notMem_finite (finite_range F)
    exact ⟨z,hz,fun q h he' => hz' ⟨⟨q,h⟩,he'.symm⟩⟩
  let f : P → H := wf.fix (C := fun _ => H) (fun p f => (hx p f).choose)
  have hf (p : P) : f p ∈ S p ∧ ∀ q, R q p → f p ≠ f q := by
    have hf' : f p = (hx p (fun q _ => f q)).choose := WellFounded.fix_eq wf _ p
    rw [hf']
    exact (hx p _).choose_spec
  refine ⟨⟨f,?_⟩,fun p => (hf p).1⟩
  intro p q h
  rcases lt_trichotomy (e p) (e q) with hpq | hpq | hpq
  · exact ((hf q).2 p hpq h.symm).elim
  · exact he hpq
  · exact ((hf p).2 q hpq h).elim

theorem oneLow {P H : Type*} [Countable P] (S : P → Set H) (q : P) (h : (S q).Nonempty)
    (hs : ∀ p, p ≠ q → (S p).Infinite) : ∃ f : P ↪ H, ∀ p, f p ∈ S p := by
  classical
  obtain ⟨y, hy⟩ := h
  obtain ⟨f, hf⟩ := greedy (P := {p : P // p ≠ q}) (fun p => S p.val \ {y})
    (fun p => (hs p.val p.property).sdiff (finite_singleton y))
  let g (p : P) : H := if hp : p = q then y else f ⟨p,hp⟩
  refine ⟨⟨g,?_⟩,?_⟩
  · intro p z hh
    by_cases hp : p = q <;> by_cases hz : z = q
    · exact hp.trans hz.symm
    · have hno : f ⟨z,hz⟩ ≠ y := by simpa using (hf ⟨z,hz⟩).2
      exact (hno (by simpa [g,hp,hz] using hh.symm)).elim
    · have hno : f ⟨p,hp⟩ ≠ y := by simpa using (hf ⟨p,hp⟩).2
      exact (hno (by simpa [g,hp,hz] using hh)).elim
    · simpa [g,hp,hz] using hh
  · intro p
    by_cases hp : p = q
    · subst p
      simpa [g] using hy
    · simpa [g,hp] using (hf ⟨p,hp⟩).1

variable {L : Type*} [CompleteLattice L]

def U (t : L) : Set L := {p | IsAtom p ∧ p ≤ t}
def D (p : L) : Set L := {h | IsCoatom h ∧ p ≤ h}
def gen (E : Set L) (x : L) : Prop := ∃ S ⊆ E, sSup S = x
def gCov (E : Set L) (t : L) : Set L := {x | x ⋖ t ∧ gen E x}

theorem wfPair {r : ℕ} (hc : ∀ C : Set L, IsMaxChain (fun x y : L => x ≤ y) C →
    C.encard = ↑(r + 1 : ℕ)) : WellFounded ((· < ·) : L → L → Prop) ∧ WellFounded ((· > ·) : L → L → Prop) := by
  have aux (f : ℕ → L) (hf : Injective f) (hf' : IsChain (· ≤ ·) (range f)) : False := by
    obtain ⟨C, hC, hsub⟩ := hf'.exists_maxChain
    have hfin : C.Finite := encard_ne_top_iff.mp (by rw [hc C hC]; simp)
    exact (infinite_range_of_injective hf).not_finite (hfin.subset hsub)
  simp only [wellFounded_iff_isEmpty_descending_chain]
  constructor
  · refine ⟨fun ⟨f,hf⟩ => ?_⟩
    have hs : StrictAnti f := strictAnti_nat_of_succ_lt hf
    exact aux f hs.injective (by intro x hx y hy _; obtain ⟨i,rfl⟩ := hx; obtain ⟨j,rfl⟩ := hy; exact (le_total j i).imp (fun h => hs.antitone h) (fun h => hs.antitone h))
  · refine ⟨fun ⟨f,hf⟩ => ?_⟩
    have hs : StrictMono f := strictMono_nat_of_lt_succ hf
    exact aux f hs.injective (by intro x hx y hy _; obtain ⟨i,rfl⟩ := hx; obtain ⟨j,rfl⟩ := hy; exact (le_total i j).imp (fun h => hs.monotone h) (fun h => hs.monotone h))

theorem gFinite {E : Set L} (hE : E.Finite) (t : L) : (gCov E t).Finite := by
  apply (hE.powerset.image sSup).subset
  intro x hx
  obtain ⟨S,hS,rfl⟩ := hx.2
  exact ⟨S,hS,rfl⟩

theorem genSup {E : Set L} {x : L} (h : gen E x) : sSup (E ∩ Iic x) = x := by
  obtain ⟨S,hS,rfl⟩ := h
  exact le_antisymm (sSup_le fun a ha => ha.2) (sSup_le_sSup fun a ha => ⟨hS ha,le_sSup ha⟩)

theorem eqCover {x y z : L} (hy : x ⋖ y) (hz : x ⋖ z) (hle : y ≤ z) : y = z := by
  by_contra h
  exact hz.2 hy.1 (lt_of_le_of_ne hle h)

theorem pickGen {E : Set L} {x y : L} (hy : gen E y) (h : ¬ y ≤ x) : ∃ p ∈ E, p ≤ y ∧ ¬ p ≤ x := by
  obtain ⟨S,hS,rfl⟩ := hy
  by_contra! hn
  exact h (sSup_le fun p hp => hn p (hS hp) (le_sSup hp))

theorem genLift {E : Set L} {p y : L} (hy : gen E y) (hp : p ∈ E) : gen E (y ⊔ p) := by
  obtain ⟨S,hS,rfl⟩ := hy
  exact ⟨insert p S, insert_subset hp hS, by rw [sSup_insert, sup_comm]⟩

theorem genMono {S E : Set L} {x : L} (h : S ⊆ E) (hx : gen S x) : gen E x := by
  obtain ⟨T,hT,he⟩ := hx
  exact ⟨T,hT.trans h,he⟩

theorem atomNotLe {p q : L} (hp : IsAtom p) (hq : IsAtom q) (h : p ≠ q) : ¬ p ≤ q :=
  fun hl => h (eqCover hp.bot_covBy hq.bot_covBy hl)

variable [IsUpperModularLattice L]
theorem supCover {p x : L} (hp : IsAtom p) (h : ¬ p ≤ x) : x ⋖ x ⊔ p := by
  have he : x ⊓ p = ⊥ := hp.2 (x ⊓ p) (lt_of_le_of_ne inf_le_right (fun e => h (e ▸ inf_le_left)))
  exact CovBy.sup_of_inf_right (by rw [he]; exact hp.bot_covBy)

theorem liftCov {p x y t : L} (hp : IsAtom p) (hpt : p ≤ t) (hpx : ¬ p ≤ x) (hx : x ⋖ t) (hy : y ⋖ x) :
    (y ⊔ p) ⋖ t ∧ x ⊓ (y ⊔ p) = y := by
  have ht : x ⊔ p = t := eqCover (supCover hp hpx) hx (sup_le hx.1.le hpt)
  have hl := supCover hp (fun h => hpx (h.trans hy.1.le))
  have hh : ¬ x ≤ y ⊔ p := by
    intro h
    have he : y ⊔ p = t := le_antisymm (sup_le (hy.1.trans hx.1).le hpt) (ht ▸ sup_le h le_sup_right)
    exact hl.2 hy.1 (he ▸ hx.1)
  have hi : x ⊓ (y ⊔ p) = y := by
    by_contra hn
    exact hy.2 (lt_of_le_of_ne (le_inf hy.1.le le_sup_left) (Ne.symm hn)) (lt_of_le_of_ne inf_le_left (fun h => hh (h ▸ inf_le_right)))
  have haux : x ⊓ (y ⊔ p) ⋖ x := by rw [hi]; exact hy
  have hh' := haux.sup_of_inf_left
  rw [← sup_assoc, sup_eq_left.mpr hy.1.le, ht] at hh'
  exact ⟨hh', hi⟩

theorem genCount (wl : WellFounded ((· < ·) : L → L → Prop)) (wg : WellFounded ((· > ·) : L → L → Prop))
    (t : L) (E : Set L) (hE : E.Finite) (ha : ∀ p ∈ E, IsAtom p) (ht : sSup E = t) :
    Nat.card E ≤ Nat.card (gCov E t) := by
  classical
  induction t using wl.induction generalizing E with
  | h t ih =>
    letI := hE.fintype
    letI := (gFinite hE t).fintype
    simp only [Nat.card_eq_fintype_card]
    have hp (p : E) : p.val ≤ t := ht ▸ le_sSup p.property
    by_cases hN : Nonempty E
    swap
    · letI := not_nonempty_iff.mp hN
      simp
    obtain ⟨p⟩ := hN
    have htb : ⊥ < t := (ha p p.property).bot_lt.trans_le (hp p)
    have gb : gen E (⊥ : L) := ⟨∅, empty_subset _, sSup_empty⟩
    obtain ⟨x, ⟨hxt,hxg⟩,hx⟩ := wg.has_min {x | x < t ∧ gen E x} ⟨⊥,htb,gb⟩
    obtain ⟨q,hq,hqt,hqx⟩ := pickGen ⟨E, subset_rfl, ht⟩ (not_le_of_gt hxt)
    have hcov := supCover (ha q hq) hqx
    have hex : x ⊔ q = t := by
      by_contra hn
      exact hx _ ⟨lt_of_le_of_ne (sup_le hxt.le hqt) hn, genLift hxg hq⟩ hcov.1
    letI : Nonempty (gCov E t) := ⟨⟨x, hex ▸ hcov, hxg⟩⟩
    by_cases hta : IsAtom t
    · have he (p : E) : p.val = t := by
        by_contra hn
        exact (ha p p.property).ne_bot (hta.2 p (lt_of_le_of_ne (hp p) hn))
      let f : E → gCov E t := fun _ => ⟨⊥,hta.bot_covBy,gb⟩
      exact Fintype.card_le_of_injective f (fun p q _ => Subtype.ext ((he p).trans (he q).symm))
    let R (p : E) (k : gCov E t) := p.val ≤ k.val
    have hf : ∀ k : gCov E t, (∃ p : E, ¬ R p k) ∧ (∃ p : E, R p k) := by
      intro k
      obtain ⟨q,hq,_,hqn⟩ := pickGen ⟨E,subset_rfl,ht⟩ (not_le_of_gt k.property.1.1)
      refine ⟨⟨⟨q,hq⟩,hqn⟩,?_⟩
      have hnb : ⊥ < k.val := by
        apply bot_lt_iff_ne_bot.mpr
        intro he
        exact hta (bot_covBy_iff.mp (he ▸ k.property.1))
      obtain ⟨z,hz,hzk,_⟩ := pickGen k.property.2 (not_le_of_gt hnb)
      exact ⟨⟨z,hz⟩,hzk⟩
    apply finiteCount R _ hf
    intro p k hpk
    let S := E ∩ Iic k.val
    have hS : S.Finite := hE.subset inter_subset_left
    letI := hS.fintype
    letI := (gFinite hS k.val).fintype
    have hrec := ih k.val k.property.1.1 S hS (fun p hp => ha p hp.1) (genSup k.property.2)
    simp only [Nat.card_eq_fintype_card] at hrec
    let f : {q : E // R q k} → S := fun q => ⟨q.val.val,q.val.property,q.property⟩
    have hf' : Injective f := by
      intro x y h
      exact Subtype.ext (Subtype.ext (congrArg (fun v : S => v.val) h))
    let g : gCov S k.val → {j : gCov E t // R p j} := fun y =>
      ⟨⟨y.val ⊔ p.val, (liftCov (ha p p.property) (hp p) hpk k.property.1 y.property.1).1,
          genLift (genMono inter_subset_left y.property.2) p.property⟩, le_sup_right⟩
    have hg : Injective g := by
      intro y z he
      apply Subtype.ext
      have hh := congrArg (fun j : {j : gCov E t // R p j} => k.val ⊓ j.val.val) he
      change k.val ⊓ (y.val ⊔ p.val) = k.val ⊓ (z.val ⊔ p.val) at hh
      rwa [(liftCov (ha p p.property) (hp p) hpk k.property.1 y.property.1).2,
        (liftCov (ha p p.property) (hp p) hpk k.property.1 z.property.1).2] at hh
    exact (Fintype.card_le_of_injective f hf').trans (hrec.trans (Fintype.card_le_of_injective g hg))

theorem lineEq {q x l : L} (hq : IsAtom q) (hx : IsAtom x) (hne : x ≠ q)
    (hl : q ⋖ l) (hxl : x ≤ l) : q ⊔ x = l :=
  eqCover (supCover hx (atomNotLe hx hq hne)) hl (sup_le hl.1.le hxl)

theorem spansLine {q x y l : L} (hq : IsAtom q) (hl : q ⋖ l) (hx : x ∈ U l) (hy : y ∈ U l)
    (hne : x ≠ y) : x ⊔ y = l := by
  by_cases he : x = q
  · subst x
    exact lineEq hq hy.1 (Ne.symm hne) hl hy.2
  · have hc : x ⋖ l := by
      rw [← lineEq hq hx.1 he hl hx.2, sup_comm]
      exact supCover hq (atomNotLe hq hx.1 (Ne.symm he))
    exact eqCover (supCover hy.1 (atomNotLe hy.1 hx.1 hne.symm)) hc (sup_le hx.2 hy.2)

variable [IsAtomistic L]
theorem pickAtom {x y : L} (h : ¬ y ≤ x) : ∃ p, IsAtom p ∧ p ≤ y ∧ ¬ p ≤ x := by
  obtain ⟨p,hp,hpy,hpx⟩ := pickGen ⟨U y,subset_rfl,sSup_atoms_le_eq y⟩ h
  exact ⟨p,hp.1,hpy,hpx⟩

theorem separate (wf : WellFounded ((· > ·) : L → L → Prop)) {x p : L}
    (hp : IsAtom p) (hpx : ¬ p ≤ x) : ∃ y ∈ D x, ¬ p ≤ y := by
  obtain ⟨y, ⟨hxy, hpy⟩, hm⟩ := wf.has_min {y | x ≤ y ∧ ¬ p ≤ y} ⟨x, le_rfl,hpx⟩
  have hy (z : L) (hyz : y < z) : p ≤ z := by
    by_contra hn
    exact hm z ⟨hxy.trans hyz.le, hn⟩ hyz
  have hcov := supCover hp hpy
  have hst : y ⊔ p = ⊤ := by
    by_contra hne
    obtain ⟨q, hq, _, hqyp⟩ := pickAtom (x := y ⊔ p) (y := ⊤) (fun h => hne (top_unique h))
    have hqcov := supCover hq (fun h => hqyp (h.trans le_sup_left))
    have hps : y ⊔ p ≤ y ⊔ q := sup_le le_sup_left (hy _ hqcov.1)
    have heq := eqCover hcov hqcov hps
    exact hqyp (heq.symm ▸ le_sup_right)
  exact ⟨y, ⟨covBy_top_iff.mp (hst ▸ hcov), hxy⟩, hpy⟩

theorem finiteAbove (wg : WellFounded ((· > ·) : L → L → Prop)) {q : L}
    (hq : (D q).Finite) : (Ici q).Finite := by
  have he (x : L) : sInf (D x) = x := by
    apply le_antisymm _ (le_sInf fun h hh => hh.2)
    by_contra hn
    obtain ⟨p,hp,hpi,hpx⟩ := pickAtom hn
    obtain ⟨h,hh,hph⟩ := separate wg hp hpx
    exact hph (hpi.trans (sInf_le hh))
  apply (hq.powerset.image sInf).subset
  intro x hx
  exact ⟨D x, fun h hh => ⟨hh.1, hx.trans hh.2⟩, he x⟩

theorem infiniteAtoms [Infinite L] : (U (⊤ : L)).Infinite := by
  intro hfin
  have hh : (univ : Set L) ⊆ sSup '' 𝒫 (U (⊤ : L)) := by
    intro x _
    exact ⟨U x,fun p hp => ⟨hp.1,le_top⟩,sSup_atoms_le_eq x⟩
  exact infinite_univ ((hfin.powerset.image sSup).subset hh)

theorem infiniteDegree (wg : WellFounded ((· > ·) : L → L → Prop))
    {l p : L} (hl : (U l).Infinite) (hp : IsAtom p) (hpl : ¬ p ≤ l) : (D p).Infinite := by
  intro hfin
  have hi : InjOn (fun x => p ⊔ x) (U l) := by
    intro x hx y hy he
    change p ⊔ x = p ⊔ y at he
    by_contra hn
    have hxq : ¬ y ≤ x := atomNotLe hy.1 hx.1 (fun e => hn e.symm)
    have hxle : x ⊔ y ≤ p ⊔ x := sup_le le_sup_right (he ▸ le_sup_right)
    have hcov : x ⋖ p ⊔ x := by
      rw [sup_comm]; exact supCover hp (fun h => hpl (h.trans hx.2))
    have hh := eqCover (supCover hy.1 hxq) hcov hxle
    exact hpl ((show p ≤ x ⊔ y by rw [hh]; exact le_sup_left).trans (sup_le hx.2 hy.2))
  have hf : ((fun x => p ⊔ x) '' U l).Finite := (finiteAbove wg hfin).subset (by rintro _ ⟨x,hx,rfl⟩; exact le_sup_left)
  exact hl (hf.of_finite_image hi)

theorem largeLine [Infinite L] (wg : WellFounded ((· > ·) : L → L → Prop))
    {q : L} (hq : IsAtom q) (hfin : (D q).Finite) :
    (∀ p, IsAtom p → p ≠ q → (D p).Infinite) ∨
    ∃ l, q ⋖ l ∧ (U l).Infinite ∧ {p | IsAtom p ∧ ¬ p ≤ l}.Finite := by
  classical
  let T : Set L := {l | q ⋖ l}
  have hT : T.Finite := (finiteAbove wg hfin).subset (fun x hx => (show q ⋖ x from hx).1.le)
  have ha : ∃ l ∈ T, (U l).Infinite := by
    by_contra! h
    have hf := (hT.biUnion h).union (finite_singleton q)
    apply infiniteAtoms (L := L)
    apply hf.subset
    intro p hp
    by_cases he : p = q
    · exact Or.inr he
    · exact Or.inl (mem_iUnion₂.mpr ⟨q ⊔ p, supCover hp.1 (atomNotLe hp.1 hq he), hp.1, le_sup_right⟩)
  obtain ⟨l,hl,hli⟩ := ha
  by_cases hh : ∃ k ∈ T, k ≠ l ∧ (U k).Infinite
  · obtain ⟨k,hk,hkl,hki⟩ := hh
    left
    intro p hp hpq
    by_cases hpl : p ≤ l
    · exact infiniteDegree wg hki hp (fun hpk => hkl ((lineEq hq hp hpq hk hpk).symm.trans (lineEq hq hp hpq hl hpl)))
    · exact infiniteDegree wg hli hp hpl
  · push Not at hh
    right
    refine ⟨l,hl,hli,?_⟩
    have hF : (⋃ k ∈ T \ {l}, U k).Finite :=
      (hT.subset (sdiff_subset : T \ {l} ⊆ T)).biUnion (fun k hk => hh k hk.1 hk.2)
    apply hF.subset
    intro p hp
    have hpq : p ≠ q := fun h => hp.2 (h ▸ (show q ⋖ l from hl).1.le)
    exact mem_iUnion₂.mpr ⟨q ⊔ p, ⟨supCover hp.1 (atomNotLe hp.1 hq hpq),fun h => hp.2 ((show q ⊔ p = l from h) ▸ le_sup_right)⟩,hp.1,le_sup_right⟩

theorem finiteCase (wl : WellFounded ((· < ·) : L → L → Prop)) (wg : WellFounded ((· > ·) : L → L → Prop))
    {q l a : L} (hq : IsAtom q) (hl : q ⋖ l) (hli : (U l).Infinite) (ha : IsAtom a)
    (hO : {p | IsAtom p ∧ ¬ p ≤ l}.Finite)
    (m : {b : L // IsAtom b ∧ b ≠ a} ↪ {h : L // IsCoatom h}) (hm : ∀ b, b.val ≤ (m b).val)
    (hs : Surjective m) : False := by
  classical
  let O : Set L := {p | IsAtom p ∧ ¬ p ≤ l}
  obtain ⟨p,hp,hpq⟩ := hli.exists_notMem_finite (finite_singleton q)
  have hspan := lineEq hq hp.1 (show p ≠ q from hpq) hl hp.2
  let T : Set L := insert p (insert q O)
  have hT : T.Finite := (hO.insert q).insert p
  have ht (x : L) (hx : x ∈ T) : IsAtom x := by
    rcases mem_insert_iff.mp hx with rfl | hx
    · exact hp.1
    rcases mem_insert_iff.mp hx with rfl | hx
    · exact hq
    · exact hx.1
  let K : Set {h : L // IsCoatom h} := {h | gen T h.val}
  have hK : K.Finite := by
    apply ((hT.powerset.image sSup).preimage_embedding (Function.Embedding.subtype IsCoatom)).subset
    intro x hx
    obtain ⟨S, hS, he⟩ := hx
    exact ⟨S, hS, he⟩
  let E : Set L := insert a (T ∪ (Subtype.val '' (m ⁻¹' K)))
  have hE : E.Finite := (hT.union ((hK.preimage_embedding m).image Subtype.val)).insert a
  have hsub : T ⊆ E := fun x hx => Or.inr (Or.inl hx)
  have haE : a ∈ E := Or.inl rfl
  have hEa (x : L) (hx : x ∈ E) : IsAtom x := by
    rcases hx with rfl | hx
    · exact ha
    rcases hx with hx | ⟨b,_,rfl⟩
    · exact ht x hx
    · exact b.property.1
  have hlE : l ≤ sSup E := by
    rw [← hspan]
    exact sup_le (le_sSup (hsub (Or.inr (Or.inl rfl)))) (le_sSup (hsub (Or.inl rfl)))
  have htop : sSup E = ⊤ := by
    apply top_unique
    rw [← sSup_atoms_le_eq (⊤ : L)]
    apply sSup_le
    intro x hx
    by_cases hxl : x ≤ l
    · exact hxl.trans hlE
    · exact le_sSup (hsub (Or.inr (Or.inr ⟨hx.1,hxl⟩)))
  have hg (h : gCov E (⊤ : L)) : ∃ b, m b = ⟨h.val,covBy_top_iff.mp h.property.1⟩ ∧ b.val ∈ E := by
    obtain ⟨b,hb⟩ := hs ⟨h.val,covBy_top_iff.mp h.property.1⟩
    refine ⟨b,hb,?_⟩
    have hbh : b.val ≤ h.val := by simpa only [hb] using hm b
    have viaT (hh : gen T h.val) : b.val ∈ E := by
      refine Or.inr (Or.inr ⟨b, ?_, rfl⟩)
      change gen T (m b).val
      rwa [hb]
    obtain ⟨S,hS,hSh⟩ := h.property.2
    by_cases hlh : l ≤ h.val
    · apply viaT
      let V : Set L := insert p (insert q (S ∩ O))
      refine ⟨V,fun x hx => ?_, le_antisymm (sSup_le ?_) ?_⟩
      · rcases hx with he | he
        · exact Or.inl he
        rcases he with he | he
        · exact Or.inr (Or.inl he)
        · exact Or.inr (Or.inr he.2)
      · intro x hx
        rcases hx with rfl | hx
        · exact hp.2.trans hlh
        rcases hx with rfl | hx
        · exact hl.1.le.trans hlh
        · exact hSh ▸ le_sSup hx.1
      · rw [← hSh]
        apply sSup_le
        intro x hx
        by_cases hxl : x ≤ l
        · apply hxl.trans
          rw [← hspan]
          exact sup_le (le_sSup (show q ∈ V from Or.inr (Or.inl rfl))) (le_sSup (show p ∈ V from Or.inl rfl))
        · exact le_sSup (show x ∈ V from Or.inr (Or.inr ⟨hx,hEa x (hS hx),hxl⟩))
    · by_cases hout : S ⊆ O
      · exact viaT ⟨S, fun x hx => Or.inr (Or.inr (hout hx)), hSh⟩
      by_cases hbl : b.val ≤ l
      · obtain ⟨x,hx,hno⟩ := not_subset.mp hout
        have hxl : x ≤ l := by
          by_contra hn
          exact hno ⟨hEa x (hS hx), hn⟩
        have hxb : x = b.val := by
          by_contra hn
          apply hlh
          rw [← spansLine hq hl ⟨hEa x (hS hx),hxl⟩ ⟨b.property.1,hbl⟩ hn]
          exact sup_le (hSh ▸ le_sSup hx) hbh
        exact hxb ▸ hS hx
      · exact hsub (Or.inr (Or.inr ⟨b.property.1,hbl⟩))
  choose b hb hbe using hg
  let f : gCov E (⊤ : L) → (E \ {a} : Set L) := fun h => ⟨(b h).val,hbe h,(b h).property.2⟩
  have hfin : (E \ {a}).Finite := hE.subset sdiff_subset
  letI : Finite (E \ {a} : Set L) := hfin
  have hf : Injective f := by
    intro x y he
    have hbb : b x = b y := Subtype.ext (congrArg (fun v : (E \ {a} : Set L) => v.val) he)
    have hh := (hb x).symm.trans ((congrArg (fun z => m z) hbb).trans (hb y))
    exact Subtype.ext (congrArg (fun v : {h : L // IsCoatom h} => v.val) hh)
  have hss : E \ {a} ⊂ E := by
    refine ⟨sdiff_subset, fun h => ?_⟩
    exact (h haE).2 rfl
  have hlt : (E \ {a}).ncard < E.ncard := ncard_lt_ncard hss hE
  exact (not_lt_of_ge ((genCount wl wg ⊤ E hE hEa htop).trans (Nat.card_le_card_of_injective f hf))) hlt

end OMA.M203

open Set Function OMA.M203 in
theorem OMA.solution : type_of% @OMA.S_mo_203288.main := by
  classical
  intro L _ _ _ _ _ r hr hc A a B H hm hn
  obtain ⟨wl, wg⟩ := wfPair hc
  obtain ⟨m, hm⟩ := hm
  let S (p : A) : Set H := {h | p.val ≤ h.val}
  have hInf (p : A) (hp : (D p.val).Infinite) : (S p).Infinite := by
    intro hf
    apply hp
    apply (hf.image Subtype.val).subset
    intro h hh
    exact ⟨⟨h,hh.1⟩,hh.2,rfl⟩
  have finish (h : ∃ f : A ↪ H, ∀ p, f p ∈ S p) : False := by
    obtain ⟨f,hf⟩ := h
    let g : B ↪ H := ⟨fun b => f ⟨b.val,b.property.1⟩,
      fun x y h => Subtype.ext (congrArg (fun p : A => p.val) (f.injective h))⟩
    obtain ⟨b,hb⟩ := hn g (fun b => hf ⟨b.val,b.property.1⟩) (f a)
    exact b.property.2 (congrArg (fun p : A => p.val) (f.injective hb))
  by_cases hh : ∃ p : A, (D p.val).Finite
  · obtain ⟨q,hq⟩ := hh
    rcases largeLine wg q.property hq with hone | ⟨l,hl,hli,hO⟩
    · apply finish
      apply oneLow S q
      · obtain ⟨p,hp,hne⟩ := (infiniteAtoms (L := L)).exists_notMem_finite (finite_singleton q.val)
        obtain ⟨k,hk,_⟩ := separate wg hp.1 (atomNotLe hp.1 q.property (show p ≠ q.val from hne))
        exact ⟨⟨k,hk.1⟩,hk.2⟩
      · intro p hp
        exact hInf p (hone p.val p.property (fun h => hp (Subtype.ext h)))
    · exact finiteCase wl wg q.property hl hli a.property hO m hm (hn m hm)
  · apply finish
    exact greedy S (fun p => hInf p (fun h => hh ⟨p,h⟩))
