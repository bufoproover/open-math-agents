import OMAStatements.S_mo_324430

namespace OMA.W
open Filter
open scoped Topology
abbrev Wd (k : ℕ) := List (Fin k)
abbrev X (k : ℕ) := Fin k → Wd k
abbrev B (k : ℕ) := Fin k → List (Wd k)
def expand {k} (x : X k) (w : Wd k) : Wd k := w.flatMap x
def rep {k} (n : ℕ) (w : Wd k) : Wd k := (List.range n).flatMap (fun _ => w)
def sel (k j : ℕ) : B k := (@Encodable.decode (B k) Primcodable.toEncodable j).getD (fun _ => [])
lemma sel_surj (k) : Function.Surjective (sel k) := fun c => ⟨@Encodable.encode (B k) Primcodable.toEncodable c, by simp [sel]⟩
def step {k} (D : ℕ) (b : B k) (x : X k) : X k := fun i => x i ++ (b i).flatMap (fun w => rep D (expand x w))
def run (k D : ℕ) (t : ℕ) : X k := Nat.rec (motive := fun _ => X k) (fun i => [i]) (fun j v => step D (sel k j) v) t
def words (k p n : ℕ) (i : Fin k) := ((run k (p ^ n.factorial) n i).map (fun j => (j,true)))
section
open Primrec
lemma pr_expand (k) : Primrec₂ (@expand k) := list_flatMap snd (to₂ (fin_app.comp (fst.comp fst) snd))
lemma pr_rep (k) : Primrec₂ (@rep k) := list_flatMap (list_range.comp fst) (to₂ (snd.comp fst))
lemma pr_sel (k) : Primrec (sel k) := option_getD.comp Primrec.decode (const _)
lemma pr_step (k) : Primrec fun a : ℕ × B k × X k => step a.1 a.2.1 a.2.2 := by
  apply fin_curry.2
  apply list_append.comp (fin_app.comp (snd.comp (snd.comp fst)) snd)
  apply list_flatMap (fin_app.comp (fst.comp (snd.comp fst)) snd)
  exact (pr_rep k).comp (fst.comp (fst.comp fst)) ((pr_expand k).comp (snd.comp (snd.comp (fst.comp fst))) snd)
lemma pr_run (k) : Primrec₂ (run k) := nat_rec (const (fun i : Fin k => [i])) (to₂ ((pr_step k).comp (pair fst (pair ((pr_sel k).comp (fst.comp snd)) (snd.comp snd)))))
lemma pr_factorial : Primrec Nat.factorial := by
  have h : Primrec₂ (fun (i v : ℕ) => (i+1)*v) := nat_mul.comp (succ.comp fst) snd
  exact (nat_rec₁ 1 h).of_eq (fun n => by induction n <;> simp [Nat.factorial, *])
lemma pr_pow (p : ℕ) : Primrec (p ^ · : ℕ → ℕ) := by
  have h : Primrec₂ (fun (_ v : ℕ) => v*p) := nat_mul.comp snd (const p)
  exact (nat_rec₁ 1 h).of_eq (fun n => by induction n <;> simp [pow_succ, *])
lemma effective (k p : ℕ) : ∃ f : ℕ × ℕ → List (ℕ × Bool), Computable f ∧ ∀ (i : Fin k) (n : ℕ), f (i.val,n) = (words k p n i).map (fun a => (a.1.val,a.2)) := by
  let F (a : ℕ × ℕ) := (List.ofFn fun i : Fin k => (run k (p ^ a.2.factorial) a.2 i).map (fun j => (j.val,true)))[a.1]?.getD []
  refine ⟨F, Primrec.to_comp ?_, ?_⟩
  · apply option_getD.comp _ (const [])
    apply list_getElem?.comp _ fst
    apply list_ofFn
    intro i
    apply list_map (fin_app.comp ((pr_run k).comp ((pr_pow p).comp (pr_factorial.comp snd)) snd) (const i))
    exact pair (fin_val.comp snd) (const true)
  · intro i n; simp [F, words, List.map_map, Function.comp_def]
end

lemma pow_stable {M : Type} [Monoid M] [Finite M] (x : M) :
    ∃ N : ℕ, ∀ n ≥ N, x ^ n.factorial = x ^ N.factorial := by
  obtain ⟨a,b,hab,he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (fun n : ℕ => Set.mem_univ (x^n)) (Set.toFinite _)
  let d := b-a
  have hd : 0 < d := Nat.sub_pos_of_lt hab
  have hz : x ^ a * x ^ d = x ^ a := by rw [← pow_add, show a + d = b by dsimp[d]; omega]; exact he.symm
  have hmult (u : ℕ) : x ^ a * x ^ (d*u) = x ^ a := by
    induction u with
    | zero => simp
    | succ u ih => rw [Nat.mul_succ, pow_add, ← mul_assoc, ih, hz]
  let N := a+d+1
  have hN : a ≤ N.factorial := le_trans (by dsimp[N]; omega) (Nat.self_le_factorial N)
  refine ⟨N, fun n hn => ?_⟩
  have hdvd : d ∣ n.factorial - N.factorial := Nat.dvd_sub (Nat.dvd_factorial hd (by dsimp[N] at hn; omega)) (Nat.dvd_factorial hd (by dsimp[N]; omega))
  obtain ⟨u,hu⟩ := hdvd
  have hm : N.factorial ≤ n.factorial := Nat.factorial_le hn
  have hex : n.factorial = N.factorial-a + (a + d*u) := by omega
  rw [hex, pow_add, pow_add, hmult, ← pow_add, Nat.sub_add_cancel hN]
lemma stage_exp (G : Type) [Group G] [Finite G] (p : ℕ) : ∃ b : ℕ,
    (∀ᶠ n : ℕ in atTop, ∀ a : G, a ^ p ^ n.factorial = a ^ p ^ b) ∧
    ∀ a : G, (∃ s : ℕ, a ^ p^s = 1) → a ^ p^b = 1 := by
  let f : Function.End G := fun a => a ^ p
  haveI : Finite (Function.End G) := inferInstanceAs (Finite (G → G))
  obtain ⟨N,hN⟩ := pow_stable f
  have h (s : ℕ) (a : G) : (f^s) a = a ^ p^s := by
    induction s generalizing a with
    | zero => simp; rfl
    | succ s ih => rw [pow_succ]; change (f ^ s) (a^p) = _; rw [ih,←pow_mul,pow_succ']
  refine ⟨N.factorial, (eventually_ge_atTop N).mono (fun n hn a => by simpa only [h] using congrFun (hN n hn) a), ?_⟩
  rintro a ⟨s,hs⟩
  let n := max N s
  have hns : s ≤ n.factorial := (le_max_right N s).trans (Nat.self_le_factorial _)
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hns
  calc a ^ p ^ N.factorial = (f ^ N.factorial) a := (h _ _).symm
       _ = (f ^ n.factorial) a := congrFun (hN _ (le_max_left _ _)).symm a
       _ = 1 := by rw [h,hc,pow_add,pow_mul,hs,one_pow]

def pos {ι M : Type} [Monoid M] (x : ι → M) (w : List ι) := (w.map x).prod
def act {ι M : Type} [Monoid M] (D : ℕ) (c : ι → List (List ι)) (x : ι → M) (i : ι) := x i * ((c i).map (fun u => pos x u ^ D)).prod
lemma pos_append {ι M : Type} [Monoid M] (x : ι → M) (u v) : pos x (u ++ v) = pos x u * pos x v := by simp [pos]
section
variable {G : Type} [Group G] [Finite G] {ι : Type}
lemma reachable (x : ι → G) {a : G} (ha : a ∈ Subgroup.closure (Set.range x)) : ∃ w, pos x w = a := by
  induction ha using Subgroup.closure_induction with
  | mem a h => obtain ⟨i,rfl⟩ := h; exact ⟨[i], by simp [pos]⟩
  | one => exact ⟨[], rfl⟩
  | mul a b ha hb ia ib => obtain ⟨u,rfl⟩ := ia; obtain ⟨v,rfl⟩ := ib; exact ⟨u++v, pos_append x u v⟩
  | inv a ha ih =>
    obtain ⟨w,rfl⟩ := ih
    let a := pos x w
    have h (t : ℕ) : ∃ v, pos x v = a ^ t := by
      induction t with
      | zero => exact ⟨[], by simp [pos]⟩
      | succ t ih => obtain ⟨v,hv⟩ := ih; exact ⟨v++w, by rw [pos_append,hv,pow_succ]⟩
    obtain ⟨v,hv⟩ := h (orderOf a - 1)
    refine ⟨v, hv.trans ?_⟩
    apply mul_right_cancel (b := a)
    rw [inv_mul_cancel, ← pow_succ, Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one]
lemma repair {p : ℕ} [Fact p.Prime] (b : ℕ) (x : ι → G) (hx : Subgroup.closure (Set.range x) = ⊤) :
    ∃ (S : Sylow p G) (c : ι → List (List ι)), ∀ i, act (p^b) c x i ∈ S := by
  classical
  let V := fun a : G => a ^ p^b
  let K := Subgroup.closure (Set.range V)
  haveI : K.Normal := by
    constructor
    intro n hn g
    induction hn using Subgroup.closure_induction with
    | mem y hy => obtain ⟨a,rfl⟩ := hy; exact Subgroup.subset_closure ⟨g*a*g⁻¹, by simp [V, conj_pow]⟩
    | one => simpa using K.one_mem
    | mul a b ha hb ia ib => convert K.mul_mem ia ib using 1 <;> group
    | inv a ha ia => convert K.inv_mem ia using 1 <;> group
  let q := QuotientGroup.mk' K
  have hQ : IsPGroup p (G ⧸ K) := by
    rintro ⟨a⟩; refine ⟨b, ?_⟩; change q a ^ _ = 1; rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_closure ⟨a,rfl⟩)
  let S : Sylow p G := default
  have hs := (hQ.to_subgroup (⊤ : Subgroup (G ⧸ K))).le_sylow_of_normal (S.mapSurjective (QuotientGroup.mk'_surjective K))
  choose y hy he using fun i : ι => hs (show q (x i) ∈ (⊤ : Subgroup (G ⧸ K)) by trivial)
  have H (i : ι) : (x i)⁻¹ * y i ∈ K := by
    apply (QuotientGroup.eq_one_iff _).1
    change q ((x i)⁻¹ * y i) = 1
    rw [map_mul,map_inv,he i,inv_mul_cancel]
  choose l hl using fun i => reachable V (H i)
  choose w hw using fun a : G => reachable x (a := a) (by rw [hx]; trivial)
  refine ⟨S,fun i => (l i).map w,fun i => ?_⟩
  simp only [act,List.map_map,Function.comp_def,hw]; change x i * pos V (l i) ∈ S; simpa [hl] using hy i
lemma map_act {M L : Type} [Monoid M] [Monoid L] (f : M →* L) (D) (c : ι → List (List ι)) (x : ι → M) (i) : f (act D c x i) = act D c (f ∘ x) i := by simp [act,pos,map_list_prod,List.map_map,Function.comp_def]
lemma universal_repair (G : Type) [Group G] [Finite G] {k p : ℕ} [Fact p.Prime] (b : ℕ) :
    ∃ c : B k, ∀ x : Fin k → G, ∃ H : Subgroup G, IsPGroup p H ∧ ∀ i, act (p^b) c x i ∈ H := by
  let Z := Fin k → G
  let z : Fin k → Z → G := fun i x => x i
  let A := Subgroup.closure (Set.range z)
  let v : Fin k → A := fun i => ⟨z i, Subgroup.subset_closure ⟨i,rfl⟩⟩
  have hv : Subgroup.closure (Set.range v) = ⊤ := by
    apply Subgroup.map_injective A.subtype_injective
    rw [MonoidHom.map_closure]
    have him : A.subtype '' Set.range v = Set.range z := by ext; simp [v]
    rw [him]; exact A.subtype_range.symm.trans (MonoidHom.range_eq_map _)
  obtain ⟨S,c,h⟩ := repair (p := p) b v hv
  refine ⟨c, fun x => ?_⟩
  let f : A →* G := (Pi.evalMonoidHom _ x).comp A.subtype
  exact ⟨_, S.isPGroup'.map f, fun i => ⟨act (p^b) c v i,h i,map_act f _ _ _ _⟩⟩
end

section
variable {G : Type} [Group G] {k p : ℕ}
lemma pos_flatMap {ι J M : Type} [Monoid M] (x : ι → M) (v : J → List ι) (l : List J) : pos x (l.flatMap v) = pos (fun j => pos x (v j)) l := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.flatMap_cons,pos_append,ih]; rfl
lemma pos_rep (x : Fin k → G) (w) (n) : pos x (rep n w) = pos x w ^ n := by rw [rep,pos_flatMap]; simp [pos]
lemma pos_step (x : Fin k → G) (D c v i) : pos x (step D c v i) = act D c (fun j => pos x (v j)) i := by simp only [step,pos_append,pos_flatMap,pos_rep,expand]; rfl
lemma fixed_action (b : ℕ) (h : ∀ a : G, (∃ s : ℕ, a ^ p^s = 1) → a ^ p^b = 1) (x : Fin k → G) (H : Subgroup G) (hp : IsPGroup p H) (hx : ∀ i, x i ∈ H) (c : B k) : act (p^b) c x = x := by
  have hz (w : Wd k) : pos x w ^ p^b = 1 := by
    have hm : pos x w ∈ H := H.list_prod_mem (by simpa using fun i (_ : i ∈ w) => hx i)
    obtain ⟨s,hs⟩ := hp ⟨_,hm⟩
    exact h _ ⟨s, congrArg Subtype.val hs⟩
  funext i; simp [act,hz]
abbrev FS {k} (p : ℕ) (V : ℕ → Fin k → List (Fin k)) := ∀ (G : Type) [Group G] [Finite G] (x : Fin k → G), ∃ y : Fin k → G, (∀ᶠ n : ℕ in atTop, ∀ i, pos x (V n i) = y i) ∧ (∃ H : Subgroup G, IsPGroup p H ∧ ∀ i, y i ∈ H) ∧ (IsPGroup p G → y = x)
lemma finite_correct (k p) [Fact p.Prime] : FS p (fun n => run k (p^n.factorial) n) := by
  intro G _ _ x
  obtain ⟨b,hstab,hkill⟩ := stage_exp G p
  obtain ⟨c,hc⟩ := universal_repair G (k := k) (p := p) b
  obtain ⟨m,rfl⟩ := sel_surj k c
  let v (D j : ℕ) (i : Fin k) := pos x (run k D j i)
  have vs (D j) : v D (j+1) = act D (sel k j) (v D j) := funext (fun _ => pos_step _ _ _ _ _)
  obtain ⟨H,hH,hm⟩ := hc (v (p^b) m)
  rw [←vs] at hm
  let y := v (p^b) (m+1)
  have hconst (j) (hj : m+1 ≤ j) : v (p^b) j = y := by
    induction j,hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih => rw [vs,ih,fixed_action b hkill y H hH hm]
  refine ⟨y, ?_, ⟨H,hH,hm⟩, ?_⟩
  · filter_upwards [hstab,eventually_ge_atTop (m+1)] with n hn hm'
    have he (j) : v (p^n.factorial) j = v (p^b) j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [vs (p^n.factorial),vs (p^b),ih]; funext i; simp only [act,hn]
    exact congrFun ((he n).trans (hconst n hm'))
  · intro hG
    have hi (j) : v (p^b) j = x := by
      induction j with
      | zero => funext i; simp [v,run,pos]
      | succ j ih => rw [vs,ih,fixed_action b hkill x ⊤ (hG.to_subgroup _) (fun _ => trivial)]
    exact hi _
end

open OMA.S_mo_324430 ProfiniteGrp.ProfiniteCompletion CategoryTheory
abbrev A (k : ℕ) := GrpCat.of (FreeGroup (Fin k))
abbrev Coord (k : ℕ) := FiniteIndexNormalSubgroup (A k)
abbrev Q {k} (U : Coord k) := (diagram (A k)).obj U
def coord {k : ℕ} (U : Coord k) : FreeProfinite k →* Q U where
  toFun x := x.val U
  map_one' := rfl
  map_mul' _ _ := rfl
instance {k} (U : Coord k) : Finite (Q U) := inferInstanceAs (Finite ((A k) ⧸ U.toSubgroup))
instance {k} (U : Coord k) : DiscreteTopology (Q U) := ⟨rfl⟩
lemma cont_coord {k} (U : Coord k) : Continuous (coord U) := (continuous_apply U).comp continuous_subtype_val
lemma exists_limit {k : ℕ} (u : ℕ → FreeProfinite k) (h : ∀ U : Coord k, ∃ y, ∀ᶠ n in atTop, coord U (u n) = y) : ∃ w, Tendsto u atTop (𝓝 w) := by
  classical
  choose y hy using h
  have hc : Tendsto (fun n => (u n).val) atTop (𝓝 y) := tendsto_pi_nhds.2 (fun U => tendsto_const_nhds.congr' ((hy U).mono fun _ a => a.symm))
  have hclosed : IsClosed (Set.range (fun x : FreeProfinite k => x.val)) := (isCompact_range (continuous_subtype_val : Continuous (fun x : FreeProfinite k => x.val))).isClosed
  obtain ⟨w, rfl⟩ := hclosed.mem_of_tendsto hc (.of_forall fun n => ⟨u n,rfl⟩)
  exact ⟨w, tendsto_subtype_rng.2 hc⟩
abbrev LS {k} (p : ℕ) (x w : Fin k → FreeProfinite k) := ∀ (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G] (f : FreeProfinite k →* G), Continuous f → (∃ H : Subgroup G, IsPGroup p H ∧ ∀ i, f (w i) ∈ H) ∧ (IsPGroup p G → ∀ i, f (w i) = f (x i))
lemma pass_to_limit {k p} (V) (hs : FS p V) (x : Fin k → FreeProfinite k) : ∃ w : Fin k → FreeProfinite k, (∀ i, Tendsto (fun n => pos x (V n i)) atTop (𝓝 (w i))) ∧ LS p x w := by
  have functor {G : Type} [Group G] (f : FreeProfinite k →* G) (u) : f (pos x u) = pos (f ∘ x) u := by simp [pos,map_list_prod,List.map_map]
  have hconv (i : Fin k) : ∃ w, Tendsto (fun n => pos x (V n i)) atTop (𝓝 w) := by
    apply exists_limit; intro U
    obtain ⟨y,hy,_⟩ := hs (Q U) (coord U ∘ x)
    exact ⟨y i, hy.mono fun n hn => (functor _ _).trans (hn i)⟩
  choose w hw using hconv
  refine ⟨w,hw,?_⟩
  intro G _ _ _ _ f hf
  obtain ⟨y,hy,⟨H,hH,hm⟩,hpy⟩ := hs G (f ∘ x)
  have he (i : Fin k) : f (w i) = y i := tendsto_nhds_unique ((hf.tendsto _).comp (hw i)) (tendsto_const_nhds.congr' (hy.mono (fun n hn => ((functor _ _).trans (hn i)).symm)))
  refine ⟨⟨H,hH, fun i => he i ▸ hm i⟩, fun hp i => (he i).trans (congrFun (hpy hp) i)⟩
lemma lift_generator {k} (v : Fin k → FreeProfinite k) : ∃ T : FreeProfinite k →ₜ* FreeProfinite k, ∀ i, T (standardGenerator i) = v i := by
  let h : A k ⟶ GrpCat.of (FreeProfinite k) := GrpCat.ofHom (FreeGroup.lift v)
  let t := lift (G := A k) (P := FreeProfinite k) h
  refine ⟨t.hom, fun i => ?_⟩
  have he := lift_eta h
  exact (congrArg (fun u => (u : A k ⟶ GrpCat.of (FreeProfinite k)) (FreeGroup.of i)) he).trans FreeGroup.lift_apply_of
lemma gen_dense {k} (e : FreeProfinite k ≃ₜ* FreeProfinite k) : (Subgroup.closure (Set.range (fun i => e (standardGenerator i)))).topologicalClosure = ⊤ := by
  let s := Subgroup.closure (Set.range (fun i => e (standardGenerator i)))
  let f := e.toMonoidHom.comp (eta (A k)).hom
  have dd : DenseRange f := e.toHomeomorph.surjective.denseRange.comp (denseRange (A k)) e.continuous
  have hs : Set.range f ⊆ s := by
    rintro _ ⟨a,rfl⟩
    induction a using FreeGroup.induction_on
    · simp
    · rename_i i; exact Subgroup.subset_closure ⟨i,rfl⟩
    · rw [map_inv]; apply s.inv_mem; assumption
    · rw [map_mul]; apply s.mul_mem <;> assumption
  apply top_unique
  intro a _; exact closure_mono hs (dd a)
lemma gen_map {P G : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {ι : Type} (x : ι → P) (hd : (Subgroup.closure (Set.range x)).topologicalClosure = ⊤) (f : P →* G) (hf : Continuous f) : (Subgroup.closure (Set.range (fun i => f (x i)))).topologicalClosure = f.range := by
  have him : f '' (Set.range x) = Set.range (fun i => f (x i)) := by ext; simp
  rw [← him, ← MonoidHom.map_closure]
  let s := Subgroup.closure (Set.range x)
  apply le_antisymm
  · apply Subgroup.topologicalClosure_minimal _ _ (isCompact_range hf).isClosed
    rintro _ ⟨a,ha,rfl⟩; exact ⟨a,rfl⟩
  · rintro _ ⟨a,rfl⟩
    have hm : a ∈ s.topologicalClosure := by rw [show s.topologicalClosure = ⊤ from hd]; trivial
    exact mem_closure_image hf.continuousAt hm
lemma quot_equiv {P G : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [Group G] [TopologicalSpace G] [T2Space G] (f : P →* G) (hf : Continuous f) (S : Subgroup P) [S.Normal] (h : f.ker = S) : Nonempty (f.range ≃ₜ* (P ⧸ S)) := by
  subst S
  let e := QuotientGroup.quotientKerEquivRange f
  have hc : Continuous e := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (show Continuous f.rangeRestrict from hf.subtype_mk _)
  let v : (P ⧸ f.ker) ≃ₜ* f.range := { e with continuous_toFun := hc, continuous_invFun := (Continuous.homeoOfEquivCompactToT2 hc).continuous_invFun }
  exact ⟨v.symm⟩
abbrev good (P : ProfiniteGrp) (p : ℕ) := {U : Subgroup P // U.Normal ∧ IsOpen (U : Set P) ∧ ∃ a : ℕ, U.index = p^a}
lemma nk_eq (k p) : Subgroup.normalClosure (proPKernel (FreeProfinite k) p : Set (FreeProfinite k)) = proPKernel (FreeProfinite k) p := by
  haveI : (proPKernel (FreeProfinite k) p).Normal := Subgroup.normal_iInf_normal (fun i => i.property.1)
  exact Subgroup.normalClosure_eq_self _
instance {P p} (U : good P p) : U.1.Normal := U.property.1
lemma finq {P p} [hp : Fact p.Prime] (U : good P p) : Finite (P ⧸ U.1) := by
  obtain ⟨a,ha⟩ := U.property.2.2
  exact Nat.finite_of_card_ne_zero (ha.trans_ne (pow_ne_zero _ hp.out.ne_zero))
lemma projection_match {k p} {x y : FreeProfinite k} (h : ∀ U : good (FreeProfinite k) p, QuotientGroup.mk' U.1 x = QuotientGroup.mk' U.1 y) : projection k p x = projection k p y := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  rw [nk_eq]
  exact Subgroup.mem_iInf.mpr (fun U => QuotientGroup.eq_iff_div_mem.mp (h U))
lemma open_pker {P : ProfiniteGrp} {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G] {p} [Fact p.Prime] (f : P →* G) (hf : Continuous f) (h : IsPGroup p f.range) : proPKernel P p ≤ f.ker := by
  have ho : IsOpen (f.ker : Set P) := (isOpen_discrete ({1} : Set G)).preimage hf
  have hi : ∃ a : ℕ, f.ker.index = p^a := by rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]; exact h.exists_card_eq
  exact iInf_le (fun U : good P p => U.1) ⟨f.ker, inferInstance, ho, hi⟩
lemma equal_of_gen {P G : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [Group G] [TopologicalSpace G] [T2Space G] {ι : Type} (x : ι → P) (hd : (Subgroup.closure (Set.range x)).topologicalClosure = ⊤) (f g : P →* G) (hf : Continuous f) (hg : Continuous g) (h : ∀ i, f (x i) = g (x i)) : f = g := by
  have hle : Subgroup.closure (Set.range x) ≤ f.eqLocus g := (Subgroup.closure_le _).2 (by rintro _ ⟨i,rfl⟩; exact h i)
  have htop := Subgroup.topologicalClosure_minimal _ hle (show IsClosed (f.eqLocus g : Set P) from isClosed_eq hf hg)
  rw [hd] at htop
  ext a; exact htop (show a ∈ (⊤ : Subgroup P) by trivial)
lemma finish {k p} [Fact p.Prime] (e : FreeProfinite k ≃ₜ* FreeProfinite k) (w : Fin k → FreeProfinite k) (hw : LS p (fun i => e (standardGenerator i)) w) : (∀ i, projection k p (w i) = projection k p (e (standardGenerator i))) ∧ Nonempty (↥((Subgroup.closure (Set.range w)).topologicalClosure) ≃ₜ* FreeProP k p) := by
  let x := fun i => e (standardGenerator i)
  obtain ⟨L,hL⟩ := lift_generator w
  let T := L.toMonoidHom.comp e.symm.toMonoidHom
  have ht : Continuous T := L.continuous.comp e.symm.continuous
  have htx (i) : T (x i) = w i := by change L (e.symm (e (standardGenerator i))) = _; rw [e.symm_apply_apply,hL]
  have hd : (Subgroup.closure (Set.range x)).topologicalClosure = ⊤ := gen_dense e
  have hq (U : good (FreeProfinite k) p) (i) : QuotientGroup.mk' U.1 (w i) = QuotientGroup.mk' U.1 (x i) := by
    haveI : DiscreteTopology (FreeProfinite k ⧸ U.1) := QuotientGroup.discreteTopology_iff.2 U.property.2.1
    haveI := finq U
    obtain ⟨a,ha⟩ := U.property.2.2
    exact (hw _ (QuotientGroup.mk' U.1) QuotientGroup.continuous_mk).2 (IsPGroup.of_card ha) i
  refine ⟨fun i => projection_match fun U => hq U i, ?_⟩
  have hk : T.ker = proPKernel (FreeProfinite k) p := by
    apply le_antisymm
    · intro a ha; apply Subgroup.mem_iInf.2; intro U
      let q := QuotientGroup.mk' U.1
      haveI : DiscreteTopology (FreeProfinite k ⧸ U.1) := QuotientGroup.discreteTopology_iff.2 U.property.2.1
      have hh : Continuous q := QuotientGroup.continuous_mk
      have H := equal_of_gen x hd (q.comp T) q (hh.comp ht) hh (fun i => by simpa only [MonoidHom.comp_apply,htx] using hq U i)
      apply (QuotientGroup.eq_one_iff _).1
      change q a = 1
      rw [← DFunLike.congr_fun H a]; change q (T a) = 1; rw [show T a = 1 from ha,map_one]
    · intro a ha
      apply Subtype.ext; funext U
      let f := (coord U).comp T
      have hf : Continuous f := (cont_coord U).comp ht
      obtain ⟨H,hH,hm⟩ := (hw _ (coord U) (cont_coord U)).1
      have hr : f.range ≤ H := by
        rw [← gen_map x hd f hf]
        apply Subgroup.topologicalClosure_minimal _ _ (isClosed_discrete _)
        apply (Subgroup.closure_le _).2
        rintro _ ⟨i,rfl⟩; change coord U (T (x i)) ∈ H; rw [htx]; exact hm _
      exact open_pker f hf (hH.of_injective (Subgroup.inclusion hr) (Subgroup.inclusion_injective _)) ha
  have hr : (Subgroup.closure (Set.range w)).topologicalClosure = T.range := by simpa only [htx] using gen_map x hd T ht
  rw [hr]; exact quot_equiv T ht _ (hk.trans (nk_eq _ _).symm)
lemma eval_pos {k} (x : Fin k → FreeProfinite k) (u : List (Fin k)) : evalWord x (u.map (fun j => (j,true))) = (u.map x).prod := by simp [evalWord,List.map_map,Function.comp_def]
end OMA.W

open OMA.W OMA.S_mo_324430

theorem OMA.solution : type_of% @OMA.S_mo_324430.main := by
  intro k p hp e
  haveI : Fact p.Prime := ⟨hp⟩
  let x := fun i => e (standardGenerator i)
  obtain ⟨w,hw,hs⟩ := pass_to_limit _ (finite_correct k p) x
  obtain ⟨hq,hF⟩ := finish e w hs
  refine ⟨fun i n => words k p n i,w,effective k p,fun i => ?_,hq,k,hF⟩
  simp only [words,eval_pos]
  exact hw i