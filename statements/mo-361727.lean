import Mathlib

/-!
# Conjugacy classes in reductive group under adjoint action of parabolic subgroup

Source: https://mathoverflow.net/questions/361727
Credit: @bufoproover

Let G be a reductive group over a finite field k and let P be a parabolic subgroup
defined over k. What are the orbits of P(k) on all of G(k) by conjugation, not just
on P(k)? Which permutation representations of P(k) on a set Ω extend to
P(k)-equivariant maps of sets from G(k) to Sym(Ω)? On the target, P(k) acts by
conjugation through the given representation. The extension must agree with the
representation on P(k), but need not be a homomorphism. There is no restriction
on Ω.

Reductive is used in the connected sense. The algebraic groups are presented
inside a general linear group by their points over an algebraic closure of k,
cut out there by equations over k. A parabolic contains a Borel subgroup over
the algebraic closure, and it need not be proper. The groups used in the two
questions are their groups of k-rational points.

The orbit answer is a parametrization within each ordinary G(k)-conjugacy class.
For a representative x, the double coset P(k) g C_G(k)(x) labels the P(k)-orbit
of g x g⁻¹. The extension answer is that every permutation representation
admits such an extension.

The source asks in particular for GL₃ over the prime field, for every prime p,
with the (2,1)-parabolic stabilizing a two-dimensional subspace W. Its Levi
factor is GL₂ × GL₁; the second GL₂ in the displayed formula in the source is
read as GL₁. Here the orbits within the class of x are parametrized by the
orbits of the invertible maps commuting with x on the two-dimensional
subspaces of the three-dimensional space. The orbit of g⁻¹W labels the
parabolic conjugacy orbit of g x g⁻¹. This is the Grassmannian of planes in
the source. Coordinates are indexed by Fin n, starting at zero.
-/

namespace OMA.S_mo_361727

open scoped Pointwise

abbrev MatrixGL (n : ℕ) (k : Type*) [Field k] :=
  Matrix.GeneralLinearGroup (Fin n) k

def ZariskiClosedOver (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]
    {n : ℕ} (S : Set (MatrixGL n K)) : Prop :=
  ∃ I : Ideal (MvPolynomial (Fin n × Fin n) k),
    S = Set.preimage
      (fun (a : MatrixGL n K) (ij : Fin n × Fin n) => a.val ij.1 ij.2)
      (MvPolynomial.zeroLocus K I)

def ConnectedClosed {K : Type*} [Field K] {n : ℕ}
    (H : Subgroup (MatrixGL n K)) : Prop :=
  ZariskiClosedOver K (H : Set (MatrixGL n K)) ∧
    ∀ A B : Set (MatrixGL n K),
      ZariskiClosedOver K A → ZariskiClosedOver K B →
      (H : Set (MatrixGL n K)) ⊆ A ∪ B →
      (H : Set (MatrixGL n K)) ⊆ A ∨ (H : Set (MatrixGL n K)) ⊆ B

def ReductiveMatrixGroup {K : Type*} [Field K] {n : ℕ}
    (G : Subgroup (MatrixGL n K)) : Prop :=
  ConnectedClosed G ∧
    ∀ N : Subgroup (MatrixGL n K), N ≤ G → (N.subgroupOf G).Normal →
      ConnectedClosed N → (∀ a : N, IsNilpotent (a.val.val - 1)) → N = ⊥

def ParabolicIn {K : Type*} [Field K] {n : ℕ}
    (G P : Subgroup (MatrixGL n K)) : Prop :=
  P ≤ G ∧
    ∃ B : Subgroup (MatrixGL n K), B ≤ P ∧ ConnectedClosed B ∧ IsSolvable ↥B ∧
      ∀ D : Subgroup (MatrixGL n K), B ≤ D → D ≤ G →
        ConnectedClosed D → IsSolvable ↥D → D = B

noncomputable def matrixScalarExtension (n : ℕ) (k K : Type*)
    [Field k] [Field K] [Algebra k K] : MatrixGL n k →* MatrixGL n K := by
  let f : Matrix (Fin n) (Fin n) k →+* Matrix (Fin n) (Fin n) K := by
    first
    | exact RingHom.mapMatrix (algebraMap k K)
    | exact RingHom.mapMatrix (algebraMap k K) (Fin n)
    | exact RingHom.mapMatrix (Fin n) (algebraMap k K)
  exact Units.map f.toMonoidHom

abbrev adjointOrbit {G : Type*} [Group G] (P : Subgroup G) (x : G) : Set G :=
  MulAction.orbit (↥(P.map (ConjAct.toConjAct : G ≃* ConjAct G).toMonoidHom)) x

def OrbitsByDoubleCosets {G : Type*} [Group G] (P : Subgroup G) : Prop :=
  ∀ x : G,
    let d := fun g : G => DoubleCoset.doubleCoset g (P : Set G)
      (Subgroup.centralizer ({x} : Set G) : Set G)
    let o := fun g : G => adjointOrbit P (g * x * g⁻¹)
    ∃ e : ↥(Set.range d) ≃ ↥(Set.range o),
      ∀ g : G, (e ⟨d g, ⟨g, rfl⟩⟩).val = o g

def HasEquivariantExtension {G Ω : Type*} [Group G] {P : Subgroup G}
    (ρ : P →* Equiv.Perm Ω) : Prop :=
  ∃ f : G → Equiv.Perm Ω,
    (∀ a : P, f (a : G) = ρ a) ∧
    (∀ (a : P) (g : G),
      f ((a : G) * g * (a : G)⁻¹) = ρ a * f g * (ρ a)⁻¹)

abbrev LinearGL3 (k : Type*) [Field k] :=
  (Fin 3 → k) ≃ₗ[k] (Fin 3 → k)

def OrbitsByPlanes {k : Type*} [Field k] (W : Submodule k (Fin 3 → k)) : Prop :=
  let P := MulAction.stabilizer (LinearGL3 k) W
  ∀ x : LinearGL3 k,
    let C := Subgroup.centralizer ({x} : Set (LinearGL3 k))
    let s := Set.range (fun U : {U : Submodule k (Fin 3 → k) // Module.finrank k ↥U = 2} =>
      MulAction.orbit (↥C) U.val)
    let t := Set.range (fun g : LinearGL3 k => adjointOrbit P (g * x * g⁻¹))
    ∃ e : ↥s ≃ ↥t, ∀ g : LinearGL3 k, ∃ c : ↥s,
      c.val = MulAction.orbit (↥C) (g⁻¹ • W) ∧
        (e c).val = adjointOrbit P (g * x * g⁻¹)

theorem main :
    (∀ (k : Type*) [Field k] [Finite k] (n : ℕ)
        (G P : Subgroup (MatrixGL n (AlgebraicClosure k))),
      ZariskiClosedOver k (G : Set (MatrixGL n (AlgebraicClosure k))) →
      ZariskiClosedOver k (P : Set (MatrixGL n (AlgebraicClosure k))) →
      ReductiveMatrixGroup G → ParabolicIn G P →
      let j := matrixScalarExtension n k (AlgebraicClosure k)
      let Pk := (P.comap j).subgroupOf (G.comap j)
      OrbitsByDoubleCosets Pk ∧
        (∀ (Ω : Type*) (ρ : Pk →* Equiv.Perm Ω), HasEquivariantExtension ρ)) ∧
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (W : Submodule (ZMod p) (Fin 3 → ZMod p)),
      Module.finrank (ZMod p) ↥W = 2 →
      let P := MulAction.stabilizer (LinearGL3 (ZMod p)) W
      OrbitsByPlanes W ∧
        (∀ (Ω : Type*) (ρ : P →* Equiv.Perm Ω), HasEquivariantExtension ρ)) := by
  sorry

end OMA.S_mo_361727
