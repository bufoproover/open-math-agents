import OMAStatements.S_mo_453111

open scoped BigOperators
open Matrix
namespace OMA.S_mo_453111

section Blocks
variable {S : Type*} [DecidableEq S] [Fintype S] {K : Type*} [Field K]
variable {R C : S → Type*}

lemma sumMappedBlockRow {C' : S → Type*} [∀ s, Fintype (C' s)] {V : Type*} [Fintype V]
    (D : ∀ s, Matrix (R s) (C s) K) (e : V ≃ Sigma C') (f : ∀ s, C' s → C s)
    (r : Sigma R) (g : V → K) :
    (∑ i, Matrix.blockDiagonal' D r ⟨(e i).1,f _ (e i).2⟩ * g i) =
    ∑ j, D r.1 r.2 (f _ j) * g (e.symm ⟨r.1,j⟩) := by
  classical
  calc
    _ = ∑ i : Sigma C', Matrix.blockDiagonal' D r ⟨i.1,f _ i.2⟩ * g (e.symm i) := by
      simpa using e.sum_comp (fun i => Matrix.blockDiagonal' D r ⟨i.1,f _ i.2⟩ * g (e.symm i))
    _ = _ := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single r.1]
      · simp [Matrix.blockDiagonal'_apply]
      · intro s _ hs
        simp [Matrix.blockDiagonal'_apply, Ne.symm hs]
      · simp

lemma sumBlockRow [∀ s, Fintype (C s)] {V : Type*} [Fintype V]
    (D : ∀ s, Matrix (R s) (C s) K) (e : V ≃ Sigma C) (r : Sigma R) (g : V → K) :
    (∑ i, Matrix.blockDiagonal' D r (e i) * g i) =
    ∑ j, D r.1 r.2 j * g (e.symm ⟨r.1,j⟩) :=
  sumMappedBlockRow D e (fun _ j => j) r g

lemma sumBlockCol [∀ s, Fintype (R s)] {V : Type*} [Fintype V]
    (D : ∀ s, Matrix (R s) (C s) K) (e : V ≃ Sigma R) (c : Sigma C) (g : V → K) :
    (∑ i, g i * Matrix.blockDiagonal' D (e i) c) =
      ∑ j, g (e.symm ⟨c.1,j⟩) * D c.1 j c.2 := by
  simpa only [← Matrix.blockDiagonal'_transpose, Matrix.transpose_apply, mul_comm] using
    sumBlockRow (fun s => (D s).transpose) e c g

lemma fusionBlockRank [∀ s, Fintype (C s)] (D : ∀ s, Matrix (R s) (C s) K) :
    (Matrix.blockDiagonal' D).rank = ∑ s, (D s).rank := by
  classical
  have h (v : Sigma C → K) (s : S) (r : R s) :
      (Matrix.blockDiagonal' D).mulVecLin v ⟨s,r⟩ =
        (D s).mulVecLin (fun j => v ⟨s,j⟩) r :=
    sumBlockRow D (Equiv.refl _) ⟨s,r⟩ v
  let f : LinearMap.range (Matrix.blockDiagonal' D).mulVecLin →ₗ[K]
      (∀ s, LinearMap.range (D s).mulVecLin) :=
    { toFun := fun v s => ⟨fun r => v.1 ⟨s,r⟩, by
        obtain ⟨w,hw⟩ := v.2
        exact ⟨fun j => w ⟨s,j⟩, funext fun r => (h w s r).symm.trans (congrFun hw ⟨s,r⟩)⟩⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      apply Subtype.ext
      funext r
      rcases r with ⟨s,r⟩
      exact congrFun (congrArg Subtype.val (congrFun hab s)) r
    · intro v
      choose w hw using fun s => (v s).2
      let w' : Sigma C → K := fun j => w j.1 j.2
      refine ⟨⟨_, LinearMap.mem_range_self _ w'⟩, ?_⟩
      funext s
      apply Subtype.ext
      funext r
      exact (h w' s r).trans (congrFun (hw s) r)
  unfold Matrix.rank
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_pi_fintype]

end Blocks

section Order
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {N : I → I → I → ℕ} {u : I} {dual : I → I}

lemma fusionSumPos (h : IsFusionTable N u dual) (y w : I) : 0 < ∑ x, N x y w := by
  by_contra! hn
  have hh (x : I) : N x y w = 0 := by
    have := Finset.single_le_sum (f := fun i => N i y w) (fun i _ => Nat.zero_le _) (Finset.mem_univ x)
    omega
  have ha := h.1 w (dual y) y w
  have hb : (∑ q, N (dual y) y q * N w q w) ≥ 1 := by
    have he := h.2.2.2.2.2 (dual y) y
    rw [if_pos (h.2.2.2.1 y).symm] at he
    have hf : N w u w = 1 := by simp [h.2.2.1]
    have hh' := Finset.single_le_sum (f := fun q => N (dual y) y q * N w q w)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ u)
    simpa [he, hf] using hh'
  simp [hh] at ha
  omega

lemma fusionRankEq (h : IsFusionTable N u dual) (P : I → I → ℕ)
    (H : ∀ x y q, (∑ p, N x y p * P p q) ≤ ∑ s, P y s * N x s q) (x y q : I) :
    (∑ p, N x y p * P p q) = ∑ s, P y s * N x s q := by
  classical
  let L : Matrix I I ℕ := fun y q => ∑ x, N x y q
  let Q : Matrix I I ℕ := P
  let a (x y q : I) := ∑ p, N x y p * P p q
  let b (x y q : I) := ∑ s, P y s * N x s q
  have ha (y q : I) : (L * Q) y q = ∑ x, a x y q := by
    rw [Matrix.mul_apply]
    change (∑ p, (∑ x, N x y p) * P p q) = _
    simp only [Finset.sum_mul, a]
    exact Finset.sum_comm
  have hb (y q : I) : (Q * L) y q = ∑ x, b x y q := by
    rw [Matrix.mul_apply]
    change (∑ s, P y s * (∑ x, N x s q)) = _
    simp only [Finset.mul_sum, b]
    exact Finset.sum_comm
  have ht : Matrix.trace ((L * Q) * L) = Matrix.trace ((Q * L) * L) := by
    rw [Matrix.mul_assoc L Q L, Matrix.trace_mul_comm L (Q * L)]
  simp only [Matrix.trace, Matrix.diag] at ht
  simp_rw [Matrix.mul_apply (M := L * Q) (N := L),
    Matrix.mul_apply (M := Q * L) (N := L), ha, hb] at ht
  by_contra he
  have hlt : a x y q < b x y q := lt_of_le_of_ne (H x y q) he
  have hl (i j : I) : (∑ x, a x i j) * L j i ≤ (∑ x, b x i j) * L j i :=
    Nat.mul_le_mul_right _ (Finset.sum_le_sum fun x _ => H x i j)
  have hs : (∑ x, a x y q) < (∑ x, b x y q) :=
    Finset.sum_lt_sum (fun i _ => H i y q) ⟨x, Finset.mem_univ _, hlt⟩
  have hq := Nat.mul_lt_mul_of_pos_right hs (fusionSumPos h q y)
  have hy := Finset.sum_lt_sum (fun j _ => hl y j) ⟨q, Finset.mem_univ _, hq⟩
  have hh := Finset.sum_lt_sum
    (fun i _ => Finset.sum_le_sum fun j _ => hl i j) ⟨y, Finset.mem_univ _, hy⟩
  exact (ne_of_lt hh) ht

end Order

lemma invertOfRank {m n K : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Field K] (D : Matrix m n K) (hr : D.rank = Fintype.card n) (hc : Fintype.card m = Fintype.card n) :
    ∃ B : Matrix n m K, B * D = 1 ∧ D * B = 1 := by
  let f := Matrix.toLin' D
  have hfun : f = D.mulVecLin := by
    apply LinearMap.ext
    intro v
    exact Matrix.toLin'_apply D v
  have hr' : Module.finrank K f.range = Fintype.card n := by
    rw [hfun]
    exact hr
  have hk := LinearMap.finrank_range_add_finrank_ker f
  rw [hr', Module.finrank_pi] at hk
  have hin : Function.Injective f := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have hsur : Function.Surjective f := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (by rw [hr', Module.finrank_pi, hc]))
  let e := LinearEquiv.ofBijective f ⟨hin,hsur⟩
  refine ⟨LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩
  · have he : e.symm.toLinearMap.comp f = LinearMap.id := by
      apply LinearMap.ext
      intro v
      exact e.symm_apply_apply v
    simpa [LinearMap.toMatrix'_comp, f] using congrArg LinearMap.toMatrix' he
  · have he : f.comp e.symm.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro v
      exact e.apply_symm_apply v
    simpa [LinearMap.toMatrix'_comp, f] using congrArg LinearMap.toMatrix' he

section Entries
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
variable {N : I → I → I → ℕ} {u z t : I}

abbrev capRow (hu : ∀ x w, N x u w = if x = w then 1 else 0)
    (ht : N z t u = 1) (p : I) : RightPath N p z t p :=
  ⟨u, ⟨0, by omega⟩, ⟨0, by rw [hu]; simp⟩⟩

abbrev capMat (A : AssocMatrices N K) (hu : ∀ x w, N x u w = if x = w then 1 else 0)
    (ht : N z t u = 1) (p q : I) : Matrix (Fin (N q t p)) (Fin (N p z q)) K :=
  fun k j => A p z t p (capRow hu ht p) ⟨q,j,k⟩

abbrev edgeShortCol (x y z t w : I) : SplitPath N x y z t w ≃
    Σ s : (Σ p, Fin (N z t p)), LeftPath N x y s.1 w :=
  ⟨fun | ⟨p,q,i,j,k⟩ => ⟨⟨q,j⟩,⟨p,i,k⟩⟩,
    fun | ⟨⟨q,j⟩,⟨p,i,k⟩⟩ => ⟨p,q,i,j,k⟩,
    by rintro ⟨p,q,i,j,k⟩; rfl, by rintro ⟨⟨q,j⟩,⟨p,i,k⟩⟩; rfl⟩

abbrev lastCol (x y z t w : I) : MiddleRight N x y z t w ≃
    Σ s : (Σ p, Fin (N x p w)), LeftPath N y z t s.1 :=
  ⟨fun | ⟨p,q,i,j,k⟩ => ⟨⟨q,k⟩,⟨p,i,j⟩⟩,
    fun | ⟨⟨q,k⟩,⟨p,i,j⟩⟩ => ⟨p,q,i,j,k⟩,
    by rintro ⟨p,q,i,j,k⟩; rfl, by rintro ⟨⟨q,k⟩,⟨p,i,j⟩⟩; rfl⟩

abbrev firstRow (x y z t w : I) : MiddleLeft N x y z t w ≃
    Σ s : (Σ p, Fin (N p t w)), RightPath N x y z s.1 :=
  ⟨fun | ⟨p,q,i,j,k⟩ => ⟨⟨q,k⟩,⟨p,i,j⟩⟩,
    fun | ⟨⟨q,k⟩,⟨p,i,j⟩⟩ => ⟨p,q,i,j,k⟩,
    by rintro ⟨p,q,i,j,k⟩; rfl, by rintro ⟨⟨q,k⟩,⟨p,i,j⟩⟩; rfl⟩

abbrev pathGroup {F G : I → Type*} : (Σ s, F s × G s) ≃ (Σ s : Sigma F, G s.1) :=
  ⟨fun | ⟨s,a,b⟩ => ⟨⟨s,a⟩,b⟩, fun | ⟨⟨s,a⟩,b⟩ => ⟨s,a,b⟩,
    by rintro ⟨s,a,b⟩; rfl, by rintro ⟨⟨s,a⟩,b⟩; rfl⟩

abbrev pathGroupSwap {F G : I → Type*} : (Σ s, F s × G s) ≃ (Σ s : Sigma G, F s.1) :=
  ⟨fun | ⟨s,a,b⟩ => ⟨⟨s,b⟩,a⟩, fun | ⟨⟨s,b⟩,a⟩ => ⟨s,a,b⟩,
    by rintro ⟨s,a,b⟩; rfl, by rintro ⟨⟨s,a⟩,b⟩; rfl⟩

lemma capUnitCollapse {x y w : I} (A : AssocMatrices N K)
    (hu : ∀ x w, N x u w = if x = w then 1 else 0)
    (H : UnitNormalized u A) (l : Fin (N x y w)) (b : Fin (N y u y))
    (f : LeftPath N x y u w → K) :
    (∑ i, A x y u w ⟨y,b,l⟩ i * f i) = f ⟨w,l,⟨0,by rw [hu]; simp⟩⟩ := by
  classical
  let j : LeftPath N x y u w := ⟨w,l,⟨0,by rw [hu]; simp⟩⟩
  change _ = f j
  rw [Finset.sum_eq_single j]
  · simp [j, H.2.2]
  · rintro ⟨p,i,k⟩ _ hne
    have hw : p = w := by
      have hk : 0 < N p u w := Nat.zero_lt_of_lt k.isLt
      by_contra hc
      simp [hu, hc] at hk
    subst p
    have hi : i.val ≠ l.val := by
      intro he
      apply hne
      have hi : i = l := Fin.ext he
      subst i
      have hn : N w u w = 1 := by simp [hu]
      have hk : k.val = 0 := by have := k.isLt; omega
      have hk' : k = (⟨0,by rw [hu]; simp⟩ : Fin (N w u w)) := Fin.ext hk
      subst k
      rfl
    simp [H.2.2, Ne.symm hi]
  · simp

set_option maxHeartbeats 1000000 in
lemma capEntry (A : AssocMatrices N K) (hu : ∀ x w, N x u w = if x = w then 1 else 0)
    (ht : N z t u = 1) (H : UnitNormalized u A) (Hp : Pentagon A)
    (x y q w p : I) (l : Fin (N x y w)) (k : Fin (N q t w))
    (i : Fin (N x y p)) (j : Fin (N p z q)) :
    Matrix.blockDiagonal' (fun s : Σ p, Fin (N x y p) => capMat A hu ht s.1 q)
      ⟨⟨w,l⟩,k⟩ ⟨⟨p,i⟩,j⟩ =
    ∑ v : LeftPath N y z t y, capMat A hu ht y v.1 v.2.2 v.2.1 *
      ∑ b : Fin (N x v.1 q), A x v.1 t w ⟨y,v.2.2,l⟩ ⟨q,b,k⟩ *
        A x y z q ⟨v.1,v.2.1,b⟩ ⟨p,i,j⟩ := by
  let a : Fin (N z t u) := ⟨0,by omega⟩
  let b : Fin (N y u y) := ⟨0,by rw [hu]; simp⟩
  let row : FarRight N x y z t w := ⟨u,y,a,b,l⟩
  let col : FarLeft N x y z t w := ⟨p,q,i,j,k⟩
  let short (d : SplitPath N x y z t w) : K :=
    Matrix.blockDiagonal' (fun s : Σ p, Fin (N x y p) => A s.1 z t w)
      ⟨⟨d.1,d.2.2.1⟩,⟨d.2.1,d.2.2.2.1,d.2.2.2.2⟩⟩ ⟨⟨p,i⟩,⟨q,j,k⟩⟩
  let middle (d : MiddleRight N x y z t w) (e : MiddleLeft N x y z t w) : K :=
    Matrix.blockDiagonal' (fun s : Σ p, Fin (N y z p) => A x s.1 t w)
      ⟨⟨d.1,d.2.2.1⟩,⟨d.2.1,d.2.2.2.1,d.2.2.2.2⟩⟩
      ⟨⟨e.1,e.2.2.1⟩,⟨e.2.1,e.2.2.2.1,e.2.2.2.2⟩⟩
  let long (d : MiddleRight N x y z t w) : K :=
    ∑ e : MiddleLeft N x y z t w, middle d e *
      Matrix.blockDiagonal' (fun s : Σ q, Fin (N q t w) => A x y z s.1)
        (firstRow x y z t w e) ⟨⟨q,k⟩,⟨p,i,j⟩⟩
  have hp := congrFun (congrFun (Hp x y z t w) row) col
  simp only [Matrix.mul_apply] at hp
  change (∑ d, Matrix.blockDiagonal' (fun s : Σ p, Fin (N z t p) => A x y s.1 w)
    ⟨⟨u,a⟩,⟨y,b,l⟩⟩ (edgeShortCol x y z t w d) * short d) =
    (∑ d, Matrix.blockDiagonal' (fun s : Σ q, Fin (N x q w) => A y z t s.1)
      ⟨⟨y,l⟩,capRow hu ht y⟩ (lastCol x y z t w d) * long d) at hp
  rw [sumBlockRow, sumBlockRow, capUnitCollapse A hu H] at hp
  have sh (r s : Σ p, Fin (N x y p)) (k' : Fin (N q t r.1)) (j' : Fin (N s.1 z q)) :
      Matrix.blockDiagonal' (fun s : Σ p, Fin (N x y p) => A s.1 z t r.1)
        ⟨r,capRow hu ht r.1⟩ ⟨s,⟨q,j',k'⟩⟩ =
      Matrix.blockDiagonal' (fun s : Σ p, Fin (N x y p) => capMat A hu ht s.1 q)
        ⟨r,k'⟩ ⟨s,j'⟩ := by
    by_cases h : r = s
    · subst s
      simp only [Matrix.blockDiagonal'_apply_eq]
    · simp [Matrix.blockDiagonal'_apply, h]
  have hs : short ⟨w,u,l,a,⟨0,by rw [hu]; simp⟩⟩ =
      Matrix.blockDiagonal' (fun s : Σ p, Fin (N x y p) => capMat A hu ht s.1 q)
        ⟨⟨w,l⟩,k⟩ ⟨⟨p,i⟩,j⟩ :=
    sh ⟨w,l⟩ ⟨p,i⟩ k j
  refine hs.symm.trans (hp.trans ?_)
  apply Finset.sum_congr rfl
  rintro ⟨s,d,c⟩ _
  congr 1
  change long ⟨s,y,d,c,l⟩ = _
  unfold long
  rw [sumBlockCol]
  exact sumMappedBlockRow (fun s : Σ p, Fin (N y z p) => A x s.1 t w)
    (pathGroup (G := fun s => Fin (N x s q))) (fun _ b => ⟨q,b,k⟩)
    ⟨⟨s,d⟩,⟨y,c,l⟩⟩ (fun r => A x y z q r ⟨p,i,j⟩)

abbrev CapTarget (N : I → I → I → ℕ) (x y q t : I) :=
  Σ w : I, Fin (N x y w) × Fin (N q t w)

abbrev CapMid (N : I → I → I → ℕ) (x y q t : I) :=
  Σ s : (Σ p : I, Fin (N x p q)), Fin (N s.1 t y)

abbrev capL (E : ∀ p q, Matrix (Fin (N q t p)) (Fin (N p z q)) K) (x y q : I) :
    Matrix (CapTarget N x y q t) (LeftPath N x y z q) K :=
  (Matrix.blockDiagonal' (fun s : Σ p, Fin (N x y p) => E s.1 q)).submatrix
    pathGroup pathGroup

abbrev capD (E : ∀ p q, Matrix (Fin (N q t p)) (Fin (N p z q)) K) (x y q : I) :
    Matrix (CapMid N x y q t) (RightPath N x y z q) K :=
  (Matrix.blockDiagonal' (fun s : Σ p, Fin (N x p q) => E y s.1)).submatrix id pathGroupSwap

abbrev capM (A : AssocMatrices N K) (x y q t : I) :
    Matrix (CapTarget N x y q t) (CapMid N x y q t) K :=
  fun | ⟨w,l,k⟩, ⟨⟨s,b⟩,c⟩ => A x s t w ⟨y,c,l⟩ ⟨q,b,k⟩

set_option maxHeartbeats 1000000 in
lemma capFactor (A : AssocMatrices N K) (hu : ∀ x w, N x u w = if x = w then 1 else 0)
    (ht : N z t u = 1) (H : UnitNormalized u A) (Hp : Pentagon A) (x y q : I) :
    capL (capMat A hu ht) x y q =
      capM A x y q t * (capD (capMat A hu ht) x y q * A x y z q) := by
  let E := capMat A hu ht
  have hr (s : CapMid N x y q t) (col : LeftPath N x y z q) :
      (capD E x y q * A x y z q) s col =
        ∑ a : Fin (N y z s.1.1), E y s.1.1 s.2 a * A x y z q ⟨s.1.1,a,s.1.2⟩ col := by
    rw [Matrix.mul_apply]
    exact sumBlockRow (fun d : Σ p, Fin (N x p q) => E y d.1) pathGroupSwap s
      (fun r => A x y z q r col)
  ext ⟨w,l,k⟩ ⟨p,i,j⟩
  change (capL E x y q) ⟨w,l,k⟩ ⟨p,i,j⟩ = _
  have he : (capL E x y q) ⟨w,l,k⟩ ⟨p,i,j⟩ =
      ∑ v : LeftPath N y z t y, E y v.1 v.2.2 v.2.1 *
        ∑ b : Fin (N x v.1 q), A x v.1 t w ⟨y,v.2.2,l⟩ ⟨q,b,k⟩ *
          A x y z q ⟨v.1,v.2.1,b⟩ ⟨p,i,j⟩ := capEntry A hu ht H Hp x y q w p l k i j
  rw [he, Matrix.mul_apply]
  change _ = ∑ s, capM A x y q t ⟨w,l,k⟩ s * (capD E x y q * A x y z q) s ⟨p,i,j⟩
  simp_rw [hr]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, capM]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ a : Fin (N y z s), ∑ b : Fin (N x s q), ∑ c : Fin (N s t y),
        E y s c a * (A x s t w ⟨y,c,l⟩ ⟨q,b,k⟩ * A x y z q ⟨s,a,b⟩ ⟨p,i,j⟩) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro a _
      ring

lemma capBase (A : AssocMatrices N K) (hu : ∀ x w, N x u w = if x = w then 1 else 0)
    (hl : ∀ x w, N u x w = if x = w then 1 else 0)
    (ht : N z t u = 1) (H : UnitNormalized u A) (q : I) :
    (capMat A hu ht u q).rank = N u z q := by
  by_cases h : z = q
  · subst q
    have hn : N u z z = 1 := by simp [hl]
    let j : Fin (N u z z) := ⟨0,by omega⟩
    let k : Fin (N z t u) := ⟨0,by omega⟩
    have hm : (capMat A hu ht u z).submatrix (fun _ : Unit => k) (fun _ : Unit => j) = 1 := by
      ext r c
      cases r
      cases c
      change A u z t u (capRow hu ht u) ⟨z,j,k⟩ = _
      simp [H.1, capRow, k]
    have hle := (capMat A hu ht u z).rank_submatrix_le (fun _ : Unit => k) (fun _ : Unit => j)
    rw [hm, Matrix.rank_one, Fintype.card_unit] at hle
    have hr := (capMat A hu ht u z).rank_le_card_width
    rw [Fintype.card_fin] at hr
    omega
  · have hn : N u z q = 0 := by simp [hl, h]
    have hr := (capMat A hu ht u q).rank_le_card_width
    rw [Fintype.card_fin] at hr
    omega

set_option maxHeartbeats 1000000 in
lemma capLRank (E : ∀ p q, Matrix (Fin (N q t p)) (Fin (N p z q)) K) (x y q : I) :
    (capL E x y q).rank = ∑ p, N x y p * (E p q).rank := by
  let D := Matrix.blockDiagonal' (fun s : Σ p, Fin (N x y p) => E s.1 q)
  have h : (capL E x y q).rank = D.rank :=
    Matrix.rank_submatrix D (pathGroup (G := fun p => Fin (N q t p)))
      (pathGroup (G := fun p => Fin (N p z q)))
  rw [h]
  dsimp only [D]
  rw [fusionBlockRank, Fintype.sum_sigma]
  change (∑ p : I, ∑ _ : Fin (N x y p), (E p q).rank) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

set_option maxHeartbeats 1000000 in
lemma capDRank (E : ∀ p q, Matrix (Fin (N q t p)) (Fin (N p z q)) K) (x y q : I) :
    (capD E x y q).rank = ∑ p, (E y p).rank * N x p q := by
  let D := Matrix.blockDiagonal' (fun s : Σ p, Fin (N x p q) => E y s.1)
  have h : (capD E x y q).rank = D.rank :=
    Matrix.rank_submatrix D (Equiv.refl (CapMid N x y q t))
      (pathGroupSwap (F := fun p => Fin (N y z p)))
  rw [h]
  dsimp only [D]
  rw [fusionBlockRank, Fintype.sum_sigma]
  change (∑ p : I, ∑ _ : Fin (N x p q), (E y p).rank) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  exact Finset.sum_congr rfl fun p _ => Nat.mul_comm _ _

end Entries
end OMA.S_mo_453111

open OMA.S_mo_453111

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_453111.main := by
  intro I K _ _ _ _ N u dual A h H Hp x y z q
  let t := dual z
  have ht : N z t u = 1 := by simp [t, h.2.2.2.2.2]
  let E := capMat A h.2.2.1 ht
  let P (p q : I) := (E p q).rank
  have fac (x y q : I) : capL E x y q = capM A x y q t * (capD E x y q * A x y z q) :=
    capFactor A h.2.2.1 ht H Hp x y q
  have hle (x y q : I) : (∑ p, N x y p * P p q) ≤ ∑ s, P y s * N x s q := by
    rw [← capLRank E x y q, ← capDRank E x y q, fac]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
  have hbase (w : I) : P u w = N u z w := capBase A h.2.2.1 h.2.1 ht H w
  have hall (p q : I) : P p q = N p z q := by
    have hh := fusionRankEq h P hle p u q
    simp only [hbase, h.2.2.1, h.2.1, ite_mul, one_mul, zero_mul] at hh
    simpa [eq_comm] using hh
  have hl : Fintype.card (LeftPath N x y z q) = ∑ p, N x y p * N p z q := by
    simp [Fintype.card_sigma]
  have hr : Fintype.card (RightPath N x y z q) = ∑ p, N y z p * N x p q := by
    simp [Fintype.card_sigma]
  have hfull : (capL E x y q).rank = Fintype.card (LeftPath N x y z q) := by
    rw [capLRank, hl]
    change (∑ p, N x y p * P p q) = _
    simp only [hall]
  refine invertOfRank _ (le_antisymm (Matrix.rank_le_card_width _) ?_) ?_
  · rw [← hfull, fac]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [hl, hr, h.1]
