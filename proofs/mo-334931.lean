import OMAStatements.S_mo_334931

namespace CyclicWitness

open OMA.S_mo_334931

universe u

inductive Atom : Type u
  | unit
  | flex
  | tag
  | num (n : ℕ)

abbrev A := Set Atom

def adjacent (a b : Atom) : Prop :=
  (∃ n, a = .num n ∧ b = .num (n + 1)) ∨
  (∃ n, b = .num n ∧ a = .num (n + 1))

theorem adj_symm (a b : Atom) : adjacent a b ↔ adjacent b a := or_comm

def tri (a b c : Atom) : Prop :=
  (a = .unit ∧ b = c) ∨ (b = .unit ∧ a = c) ∨ (c = .unit ∧ a = b) ∨
  (a ≠ .unit ∧ b ≠ .unit ∧ c ≠ .unit ∧
    (a = .flex ∨ b = .flex ∨ c = .flex ∨
      (a = .tag ∧ adjacent b c) ∨ (b = .tag ∧ adjacent c a) ∨
      (c = .tag ∧ adjacent a b)))

theorem tri_swap (a b c : Atom) : tri a b c ↔ tri b a c := by
  unfold tri
  rw [← adj_symm b c, ← adj_symm c a, adj_symm b a]
  grind

theorem tri_rotate (a b c : Atom) : tri a b c ↔ tri b c a := by
  unfold tri
  grind

theorem tri_flip (a b c : Atom) : tri a b c ↔ tri a c b :=
  (tri_rotate a b c).trans ((tri_swap b c a).trans (tri_rotate a c b).symm)

@[simp] theorem tri_unit_left (a b : Atom) : tri .unit a b ↔ a = b := by
  unfold tri
  grind

@[simp] theorem tri_unit_mid (a b : Atom) : tri a .unit b ↔ a = b :=
  (tri_swap a .unit b).trans (tri_unit_left a b)

@[simp] theorem tri_unit_right (a b : Atom) : tri a b .unit ↔ a = b :=
  (tri_rotate .unit a b).symm.trans (tri_unit_left a b)

theorem tri_flex (a b : Atom) (ha : a ≠ .unit) (hb : b ≠ .unit) : tri a b .flex := by
  exact Or.inr (Or.inr (Or.inr ⟨ha, hb, by simp, Or.inr (Or.inr (Or.inl rfl))⟩))

theorem tri_assoc (a b c d : Atom) :
    (∃ e, tri a b e ∧ tri e c d) ↔ ∃ e, tri b c e ∧ tri a e d := by
  by_cases ha : a = .unit
  · subst a; simp
  by_cases hb : b = .unit
  · subst b; simp
  by_cases hc : c = .unit
  · subst c; simp
  by_cases hd : d = .unit
  · subst d; simpa using tri_rotate a b c
  exact iff_of_true
    ⟨.flex, tri_flex a b ha hb, (tri_rotate .flex c d).mpr (tri_flex c d hc hd)⟩
    ⟨.flex, tri_flex b c hb hc, (tri_flip a d .flex).mp (tri_flex a d ha hd)⟩

instance : Mul A := ⟨fun x y => {c | ∃ a ∈ x, ∃ b ∈ y, tri a b c}⟩
instance : One A := ⟨{.unit}⟩

@[simp] theorem mem_mul (x y : A) (c : Atom) :
    c ∈ x * y ↔ ∃ a ∈ x, ∃ b ∈ y, tri a b c := Iff.rfl

@[simp] theorem mem_one (a : Atom) : a ∈ (1 : A) ↔ a = .unit := Iff.rfl

theorem comm (x y : A) : x * y = y * x := by
  ext c
  simp only [mem_mul]
  constructor <;> rintro ⟨a, ha, b, hb, h⟩ <;> exact ⟨b, hb, a, ha, (tri_swap a b c).mp h⟩

instance : Monoid A where
  mul_assoc x y z := by
    ext d
    simp only [mem_mul]
    constructor
    · rintro ⟨e, ⟨a, ha, b, hb, hab⟩, c, hc, hed⟩
      obtain ⟨f, hbc, had⟩ := (tri_assoc a b c d).mp ⟨e, hab, hed⟩
      exact ⟨a, ha, f, ⟨b, hb, c, hc, hbc⟩, had⟩
    · rintro ⟨a, ha, e, ⟨b, hb, c, hc, hbc⟩, had⟩
      obtain ⟨f, hab, hfd⟩ := (tri_assoc a b c d).mpr ⟨e, hbc, had⟩
      exact ⟨f, ⟨a, ha, b, hb, hab⟩, c, hc, hfd⟩
  one_mul x := by ext c; simp [eq_comm]
  mul_one x := by ext c; simp [eq_comm]

instance : StarMul A where
  star := id
  star_involutive _ := rfl
  star_mul x y := comm x y

@[simp] theorem star_eq (x : A) : star x = x := rfl

theorem isRA : IsRelationAlgebra A := by
  refine ⟨by simp, ?_, ?_⟩
  · intro x y z
    ext c
    simp only [Set.sup_eq_union, Set.mem_union, mem_mul]
    aesop
  · intro x y
    rw [sup_eq_right]
    change x * (x * y)ᶜ ⊆ yᶜ
    rintro b ⟨a, ha, c, hc, ht⟩ hb
    exact hc ⟨a, ha, b, hb, (tri_flip a c b).mp ht⟩

theorem power_stable (x : A) : x ^ 4 = x ^ 5 := by
  classical
  by_cases h : ∃ a ∈ x, a ≠ Atom.unit
  · obtain ⟨a, ha, hne⟩ := h
    have h2 : Atom.flex ∈ x ^ 2 := by
      rw [pow_two]
      exact ⟨a, ha, a, ha, tri_flex a a hne hne⟩
    have h3 (c : Atom) (hc : c ≠ .unit) : c ∈ x ^ 3 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ]
      exact ⟨.flex, h2, a, ha, (tri_rotate .flex a c).mpr (tri_flex a c hne hc)⟩
    have full (y : A) (hy : ∀ c : Atom, c ≠ .unit → c ∈ y) : y * x = Set.univ := by
      ext c
      refine iff_of_true ?_ (Set.mem_univ _)
      by_cases hc : c = .unit
      · subst c
        exact ⟨a, hy a hne, a, ha, (tri_unit_right a a).mpr rfl⟩
      · exact ⟨.flex, hy _ (by simp), a, ha, (tri_rotate .flex a c).mpr (tri_flex a c hne hc)⟩
    have h4 : x ^ 4 = Set.univ := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ]
      exact full _ h3
    calc
      x ^ 4 = Set.univ := h4
      _ = x ^ 5 := by
        rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ, h4]
        exact (full _ (fun c _ => Set.mem_univ c)).symm
  · have honly (a : Atom) (ha : a ∈ x) : a = .unit := by
      by_contra hn
      exact h ⟨a, ha, hn⟩
    by_cases hu : Atom.unit ∈ x
    · have he : x = 1 := by
        ext a
        rw [mem_one]
        exact ⟨honly a, fun ha => ha.symm ▸ hu⟩
      simp [he]
    · have he : x = ∅ := by
        ext a
        refine iff_of_false ?_ (Set.notMem_empty a)
        intro ha
        exact hu (honly a ha ▸ ha)
      have hempty (y : A) : y * ∅ = ∅ := by ext c; simp
      have hp (k : ℕ) : (∅ : A) ^ (k + 1) = ∅ :=
        (pow_succ (∅ : A) k).trans (hempty _)
      rw [he]
      exact (hp 3).trans (hp 4).symm

theorem finite_powers {M : Type*} [Monoid M] (p : M) (h : p ^ 4 = p ^ 5) :
    (Set.range fun k : ℕ => p ^ k).Finite := by
  have hs (k : ℕ) (hk : 4 ≤ k) : p ^ k = p ^ 4 := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases he : k + 1 = 4
      · rw [he]
      · rw [pow_succ, ih (by omega)]
        exact (pow_succ p 4).symm.trans h.symm
  refine (Set.finite_range fun i : Fin 5 => p ^ (i : ℕ)).subset ?_
  rintro _ ⟨k, rfl⟩
  by_cases hk : k < 4
  · exact ⟨⟨k, by omega⟩, rfl⟩
  · exact ⟨⟨4, by omega⟩, (hs k (by omega)).symm⟩

def tag : A := {Atom.tag}

def nums : A := Set.range Atom.num

def ball (n : ℕ) : A := {a | ∃ k ≤ n, a = Atom.num k}

@[simp] theorem mem_ball (n k : ℕ) : Atom.num k ∈ ball n ↔ k ≤ n := by simp [ball]

@[simp] theorem tri_tag_num (k l : ℕ) :
    tri .tag (.num k) (.num l) ↔ (l = k + 1 ∨ k = l + 1) := by
  simp [tri, adjacent]

theorem ball_succ (n : ℕ) : ball (n + 1) = ball n ⊔ (tag * ball n ⊓ nums) := by
  ext a
  change (∃ k ≤ n + 1, a = Atom.num k) ↔
    (∃ k ≤ n, a = Atom.num k) ∨ (a ∈ tag * ball n ∧ a ∈ nums)
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases he : k ≤ n
    · exact Or.inl ⟨k, he, rfl⟩
    · apply Or.inr
      have hkn : k = n + 1 := by omega
      subst k
      exact ⟨⟨.tag, rfl, .num n, (mem_ball n n).mpr le_rfl,
        (tri_tag_num n (n + 1)).mpr (Or.inl rfl)⟩, ⟨n + 1, rfl⟩⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨hm, ⟨k, rfl⟩⟩)
    · exact ⟨k, by omega, rfl⟩
    · obtain ⟨a, ha, b, ⟨j, hj, rfl⟩, ht⟩ := (mem_mul _ _ _).mp hm
      change a = Atom.tag at ha
      subst a
      have hh := (tri_tag_num j k).mp ht
      exact ⟨k, by omega, rfl⟩

inductive Gen : A → Prop
  | tag : Gen CyclicWitness.tag
  | nums : Gen CyclicWitness.nums
  | zero : Gen (ball 0)
  | one : Gen 1
  | join {x y} : Gen x → Gen y → Gen (x ⊔ y)
  | compl {x} : Gen x → Gen xᶜ
  | mul {x y} : Gen x → Gen y → Gen (x * y)

theorem Gen.inf {x y : A} (hx : Gen x) (hy : Gen y) : Gen (x ⊓ y) := by
  simpa using (Gen.join hx.compl hy.compl).compl

theorem gen_ball (n : ℕ) : Gen (ball n) := by
  induction n with
  | zero => exact Gen.zero
  | succ n ih =>
    rw [ball_succ]
    exact ih.join ((Gen.tag.mul ih).inf Gen.nums)

def boolSub : BooleanSubalgebra A where
  carrier := {x | Gen x}
  supClosed' := by intro x hx y hy; exact Gen.join hx hy
  infClosed' := by intro x hx y hy; exact Gen.inf hx hy
  compl_mem' := Gen.compl
  bot_mem' := by simpa using (Gen.join Gen.one Gen.one.compl).compl

def monSub : Submonoid A where
  carrier := {x | Gen x}
  one_mem' := Gen.one
  mul_mem' := Gen.mul

abbrev B := ↥boolSub

instance : Monoid B := (inferInstance : Monoid ↥monSub)

instance : StarMul B where
  star := id
  star_involutive _ := rfl
  star_mul x y := Subtype.ext (comm (x : A) (y : A))

theorem sub_isRA : IsRelationAlgebra B := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro x y z
    exact Subtype.ext (isRA.2.1 (x : A) (y : A) (z : A))
  · intro x y
    exact Subtype.ext (isRA.2.2 (x : A) (y : A))

theorem sub_pow (x : B) (n : ℕ) : ((x ^ n : B) : A) = (x : A) ^ n := by
  induction n with
  | zero => simp only [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    change ((x ^ n : B) : A) * (x : A) = _
    rw [ih]

theorem sub_periodic (x : B) : (Set.range fun n : ℕ => x ^ n).Finite := by
  apply finite_powers
  apply Subtype.ext
  simpa only [sub_pow] using power_stable (x : A)

theorem sub_infinite : Infinite B := by
  let f : ℕ → B := fun n => ⟨ball n, gen_ball n⟩
  apply Infinite.of_injective f
  intro m n h
  have he : ball m = ball n := congrArg Subtype.val h
  apply le_antisymm
  · have hm : Atom.num m ∈ ball m := (mem_ball m m).mpr le_rfl
    exact (mem_ball n m).mp (he ▸ hm)
  · have hn : Atom.num n ∈ ball n := (mem_ball n n).mpr le_rfl
    exact (mem_ball m n).mp (he.symm ▸ hn)

def gens : Set B := {⟨tag, Gen.tag⟩, ⟨nums, Gen.nums⟩, ⟨ball 0, Gen.zero⟩}

theorem gens_finite : gens.Finite := by
  simp [gens]

theorem generates : relationClosure gens = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  apply Set.mem_sInter.mpr
  intro T hT
  rcases hT with ⟨hgen, hone, hjoin, hcompl, hmul, _⟩
  have aux (a : A) (ha : Gen a) : (⟨a, ha⟩ : B) ∈ T := by
    induction ha with
    | tag => exact hgen (by simp [gens])
    | nums => exact hgen (by simp [gens])
    | zero => exact hgen (by simp [gens])
    | one => exact hone
    | join hx hy ix iy => exact hjoin _ ix _ iy
    | compl hx ix => exact hcompl _ ix
    | mul hx hy ix iy => exact hmul _ ix _ iy
  exact aux x.val x.property

end CyclicWitness

theorem OMA.solution : type_of% @OMA.S_mo_334931.main := by
  open CyclicWitness in
  exact ⟨B, inferInstance, inferInstance, inferInstance, sub_isRA, sub_infinite,
    sub_periodic, gens, gens_finite, generates⟩
