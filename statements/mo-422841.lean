import Mathlib

/-!
# Brauer pairs associated to a normalizer subsystem in the fusion system of a block of a finite group

Source: https://mathoverflow.net/questions/422841
Credit: @bufoproover

Let G be a finite group, let k be an algebraically closed field of positive
characteristic p, let b be a block of kG, and let (P, e) be a maximal
(G, b)-Brauer pair. For every subgroup U of P, let e_U be the unique block of
kC_G(U) for which (U, e_U) lies below (P, e) in the Brauer-pair order. Write F
for the block fusion system associated with (P, e).

Let Q be a fully F-normalized subgroup of P and put H = N_G(Q, e_Q), the
stabilizer of the pair (Q, e_Q). Proposition 8.5.4 of Linckelmann, The Block
Theory of Finite Group Algebras, volume 2, identifies the normalizer subsystem
N_F(Q) with the block fusion system of (H, e_Q) associated with the maximal
Brauer pair (N_P(Q), e_{N_P(Q)}). A step in the proof asserts that for every
R ≤ N_P(Q), the pair (R, e_{QR}) is an (H, e_Q)-Brauer pair. The question
asks why e_{QR}, a block of kC_G(QR), is central in kC_H(R) under the natural
inclusion. The statement below is the affirmative centrality assertion.

All subgroups are represented inside G, and subgroup algebras are identified
with their images in kG by extending coefficients by zero. A block is a
nonzero primitive central idempotent. The Brauer map on fixed elements keeps
the coefficients on the centralizer and discards the others. The Brauer-pair
order is the reflexive transitive closure of normal containment: for a step
from (U, f) to (V, d), V normalizes U, fixes f, and Br_V(f) times d equals d.
The local block family is indexed only by subgroups of P, including the
trivial subgroup and P itself. Full normalization compares the orders of
the normalizers in P over the F-isomorphism class of Q, where the
isomorphisms are induced by conjugations taking each pair to the other.
Since R normalizes Q, the product QR is represented by the join Q ⊔ R.
Centrality means membership in kC_H(R) and commutation with every element
of that algebra.
-/

namespace OMA.S_mo_422841

variable {G : Type*} {k : Type*} [Group G] [Field k]

def algebraOn (s : Set G) : Set (MonoidAlgebra k G) :=
  {a | a.coeff ∈ Finsupp.supported k k s}

def centralIn (s : Set G) (a : MonoidAlgebra k G) : Prop :=
  a ∈ algebraOn s ∧ a ∈ Set.centralizer (algebraOn s)

def IsBlock (U : Subgroup G) (e : MonoidAlgebra k G) : Prop :=
  centralIn (U : Set G) e ∧ IsIdempotentElem e ∧ e ≠ 0 ∧
    ∀ f : MonoidAlgebra k G,
      centralIn (U : Set G) f → IsIdempotentElem f →
        f * e = f → f = 0 ∨ f = e

noncomputable def brauerProjection (U : Subgroup G) (a : MonoidAlgebra k G) :
    MonoidAlgebra k G := by
  classical
  exact MonoidAlgebra.ofCoeff
    (Finsupp.filter (fun x : G => x ∈ Subgroup.centralizer (U : Set G)) a.coeff)

noncomputable def conjugateAlgebra (g : G) (a : MonoidAlgebra k G) :
    MonoidAlgebra k G :=
  MonoidAlgebra.mapDomain (fun x : G => MulAut.conj g x) a

def pairNormalizer (U : Subgroup G) (e : MonoidAlgebra k G) : Set G :=
  {g | g ∈ Subgroup.normalizer (U : Set G) ∧ conjugateAlgebra g e = e}

def normalizerIn (P U : Subgroup G) : Subgroup G :=
  P ⊓ Subgroup.normalizer (U : Set G)

def IsBrauerPair (p : ℕ) (b : MonoidAlgebra k G)
    (x : Subgroup G × MonoidAlgebra k G) : Prop :=
  IsPGroup p ↥(x.1) ∧ IsBlock (Subgroup.centralizer (x.1 : Set G)) x.2 ∧
    brauerProjection x.1 b * x.2 = x.2

def BrauerPairLE (p : ℕ) (b : MonoidAlgebra k G)
    (x y : Subgroup G × MonoidAlgebra k G) : Prop :=
  Relation.ReflTransGen
    (fun u v : Subgroup G × MonoidAlgebra k G =>
      IsBrauerPair p b u ∧ IsBrauerPair p b v ∧ u.1 ≤ v.1 ∧
        (v.1 : Set G) ⊆ pairNormalizer u.1 u.2 ∧
        brauerProjection v.1 u.2 * v.2 = v.2)
    x y

def IsMaximalBrauerPair (p : ℕ) (b : MonoidAlgebra k G)
    (x : Subgroup G × MonoidAlgebra k G) : Prop :=
  IsBrauerPair p b x ∧
    ∀ y : Subgroup G × MonoidAlgebra k G,
      IsBrauerPair p b y → BrauerPairLE p b x y → y = x

theorem main :
    ∀ (G : Type*) (k : Type*) [Group G] [Finite G] [Field k] [IsAlgClosed k]
      (p : ℕ) [CharP k p], p.Prime →
    ∀ (b : MonoidAlgebra k G), IsBlock (⊤ : Subgroup G) b →
    ∀ (P : Subgroup G) (e : MonoidAlgebra k G), IsMaximalBrauerPair p b (P, e) →
    ∀ (eAt : ∀ U : Subgroup G, U ≤ P → MonoidAlgebra k G),
      (∀ (U : Subgroup G) (hU : U ≤ P),
        IsBrauerPair p b (U, eAt U hU) ∧ BrauerPairLE p b (U, eAt U hU) (P, e)) →
    ∀ (Q : Subgroup G) (hQ : Q ≤ P),
      (∀ (U : Subgroup G) (hU : U ≤ P) (g : G),
        Q.map (MulAut.conj g).toMonoidHom = U →
        conjugateAlgebra g (eAt Q hQ) = eAt U hU →
        Nat.card ↥(normalizerIn P U) ≤ Nat.card ↥(normalizerIn P Q)) →
    ∀ (R : Subgroup G) (hR : R ≤ normalizerIn P Q),
      let H := pairNormalizer Q (eAt Q hQ)
      let eQR := eAt (Q ⊔ R)
        (sup_le hQ (le_trans hR (show normalizerIn P Q ≤ P from inf_le_left)))
      centralIn (H ∩ (Subgroup.centralizer (R : Set G) : Set G)) eQR := by
  sorry

end OMA.S_mo_422841
