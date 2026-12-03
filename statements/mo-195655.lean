import Mathlib

/-!
# LS paths construction

Source: https://mathoverflow.net/questions/195655
Credit: @bufoproover

Let W be the Weyl group of a simple Lie algebra, and let Wλ be the stabilizer
of a dominant weight λ. An LS path of shape λ consists of a strictly descending
sequence τ₀, …, τᵣ in the Bruhat order on W/Wλ and strictly increasing rational
breakpoints a₀, …, aᵣ₊₁ with a₀ = 0 and aᵣ₊₁ = 1. The number r may be zero.
For every i from 1 through r, put mᵢ = ℓ(τᵢ₋₁) − ℓ(τᵢ), where ℓ is the
length of the shortest coset representative. There must be a chain of exactly
mᵢ strictly descending steps from τᵢ₋₁ to τᵢ, each given by a positive-root
reflection. At each step, aᵢ times the pairing of the weight of the coset
before that step with the corresponding coroot must be an integer. The path
is standard on [v,w] when τ₀ ≤ w and v ≤ τᵣ.

For type A₄, take λ = 3α₁ + 6α₂ + 4α₃ + 2α₄, w = s₂s₁s₄s₃s₂, and v = s₂.
Determine all standard LS paths on [v,w] and give, for every such path, a
construction of a path vector or a standard monomial without using the
quantum-group construction of Littelmann.

The αᵢ are the simple roots eᵢ − eᵢ₊₁, and permutation products act rightmost
first. Thus λ has coordinates (3,3,−2,−2,−2) and is five times the second
fundamental weight. A coset is represented by the increasing pair of positions
with weight coordinate 3. Bruhat order on these pairs is componentwise, and
the length of the one-based pair (i,j) is i + j − 3. The positive root
eₚ − eᵩ, with p < q, acts by swapping p and q and sorting the pair; its
coroot pairing is the coordinate at p minus the coordinate at q. Lean uses
zero-based labels for the five positions and for the simple reflections.

The enumeration uses all weakly decreasing five-tuples of pairs (i,j) with
1 ≤ i ≤ 3, 3 ≤ j ≤ 5, and i < j in one-based indexing. Assign the entries
in order to the five consecutive intervals of length 1/5, and merge adjacent
equal entries, retaining exactly the interior breakpoints at which the pair
changes. For the standard-monomial alternative, multiply the five corresponding
Plücker coordinates, counting repetitions. A standard monomial here is this
ordered product with all indices in [v,w], nonzero in the homogeneous
coordinate ring of the Richardson variety in Gr(2,5) over ℂ. The ring is
presented by the Plücker relations and the coordinates outside [v,w].
-/

namespace OMA.S_mo_195655

open scoped BigOperators

abbrev Column := {p : Fin 5 × Fin 5 // p.1 < p.2}

def permuteColumn (s : Equiv.Perm (Fin 5)) (x : Column) : Column :=
  if h : s x.val.1 < s x.val.2 then
    ⟨(s x.val.1, s x.val.2), h⟩
  else
    ⟨(s x.val.2, s x.val.1),
      lt_of_le_of_ne (le_of_not_gt h)
        (fun e => (ne_of_lt x.property) (s.injective e.symm))⟩

def simpleReflection (i : Fin 4) : Equiv.Perm (Fin 5) :=
  Equiv.swap i.castSucc i.succ

def baseColumn : Column := ⟨(0, 1), by decide⟩

def lower : Column := permuteColumn (simpleReflection 1) baseColumn

def upper : Column :=
  permuteColumn
    (simpleReflection 1 * simpleReflection 0 * simpleReflection 3 *
      simpleReflection 2 * simpleReflection 1)
    baseColumn

def bruhatLength (x : Column) : ℕ :=
  x.val.1.val + x.val.2.val - 1

def weightCoord (x : Column) (p : Fin 5) : ℚ :=
  if p = x.val.1 ∨ p = x.val.2 then 3 else -2

def ReflectionChain (a : ℚ) (x y : Column) : Prop :=
  let m := bruhatLength x - bruhatLength y
  ∃ (c : Fin (m + 1) → Column) (β : Fin m → Column),
    c 0 = x ∧ c (Fin.last m) = y ∧
      ∀ j : Fin m,
        let xj := c j.castSucc
        let yj := c j.succ
        let p := (β j).val.1
        let q := (β j).val.2
        yj = permuteColumn (Equiv.swap p q) xj ∧ yj < xj ∧
          ∃ z : ℤ, a * (weightCoord xj p - weightCoord xj q) = (z : ℚ)

def StandardLS {r : ℕ} (τ : Fin (r + 1) → Column) (a : Fin (r + 2) → ℚ) : Prop :=
  StrictAnti τ ∧ StrictMono a ∧ a 0 = 0 ∧ a (Fin.last (r + 1)) = 1 ∧
    τ 0 ≤ upper ∧ lower ≤ τ (Fin.last r) ∧
    ∀ i : Fin r, ReflectionChain (a i.succ.castSucc) (τ i.castSucc) (τ i.succ)

def Admissible (t : Fin 5 → Column) : Prop :=
  Antitone t ∧ ∀ j : Fin 5, (t j).val.1 ≤ 2 ∧ 2 ≤ (t j).val.2

def Merges {r : ℕ} (t : Fin 5 → Column)
    (τ : Fin (r + 1) → Column) (a : Fin (r + 2) → ℚ) : Prop :=
  let changes := (List.finRange 4).filter (fun j => decide (t j.castSucc ≠ t j.succ))
  List.ofFn τ = (t 0 :: changes.map (fun j => t j.succ)) ∧
    List.ofFn a = (0 :: (changes.map (fun j => ((j.val : ℚ) + 1) / 5) ++ [1]))

noncomputable def pluckerVar (i j : Fin 5) (h : i < j) : MvPolynomial Column ℂ :=
  MvPolynomial.X ⟨(i, j), h⟩

noncomputable def richardsonIdeal : Ideal (MvPolynomial Column ℂ) :=
  Ideal.span
    ({f | ∃ (i j k l : Fin 5) (hij : i < j) (hjk : j < k) (hkl : k < l),
      f = pluckerVar i j hij * pluckerVar k l hkl -
          pluckerVar i k (lt_trans hij hjk) * pluckerVar j l (lt_trans hjk hkl) +
          pluckerVar i l (lt_trans hij (lt_trans hjk hkl)) * pluckerVar j k hjk} ∪
     {f | ∃ x : Column, x ∉ Set.Icc lower upper ∧ f = MvPolynomial.X x})

noncomputable def pathMonomial (t : Fin 5 → Column) :
    MvPolynomial Column ℂ ⧸ richardsonIdeal :=
  ∏ j : Fin 5, Ideal.Quotient.mk richardsonIdeal (MvPolynomial.X (t j))

theorem main :
    (∀ (r : ℕ) (τ : Fin (r + 1) → Column) (a : Fin (r + 2) → ℚ),
      StandardLS τ a ↔ ∃ t : Fin 5 → Column, Admissible t ∧ Merges t τ a) ∧
    (∀ t : Fin 5 → Column, Admissible t → pathMonomial t ≠ 0) := by
  sorry

end OMA.S_mo_195655
