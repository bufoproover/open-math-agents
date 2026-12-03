import Mathlib

/-!
# Extending $G$-closed sets to permutation bases of a permutation $RG$-module

Source: https://mathoverflow.net/questions/431352
Credit: @bufoproover

Let $R$ be a commutative ring, with $\mathbb{Z}$ of particular interest and
fields also allowed. Let $G$ be a finite group and $M$ a finitely generated
permutation $RG$-module. If $B$ is an $R$-linearly independent subset of $M$
closed under the action of $G$, what conditions characterize when $B$ extends
to a permutation basis of $M$?

Write $N$ for the $R$-span of $B$. The criterion stated here is that the
inclusion $N \to M$ admits an $R$-linear retraction commuting with $G$ and
that $M/N$, with its induced $G$-action, has a permutation basis.

The source also asks for the analogous criterion for a $p$-permutation module
over a finite field of characteristic $p$. Fix a Sylow $p$-subgroup $P$ of $G$
on restriction to which $M$ is a permutation module. In this part, closure
of $B$ and extension to a permutation basis are both taken with respect to
$P$. The criterion stated here is that the inclusion of the span admits an
$R$-linear retraction commuting with $P$.

An $RG$-module is encoded by an $R$-linear representation of $G$. Since $G$
is finite, finite generation over $RG$ is equivalent to finite generation
over $R$. Bases are indexed by `Fin n`, with indices from $0$ to $n-1$ and
with $n=0$ allowed. A permutation basis is an $R$-basis whose range is stable
under every element of the acting group. An extension must contain the given
vectors themselves in that range. The quotient action is specified by requiring
the canonical quotient map to commute with the action.
-/

namespace OMA.S_mo_431352

variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]

def Stable (ρ : Representation R G M) (B : Set M) : Prop :=
  ∀ g : G, Set.MapsTo (fun x => ρ g x) B B

def ExtendsToPermutationBasis (ρ : Representation R G M) (B : Set M) : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) R M),
    B ⊆ Set.range ⇑b ∧ Stable ρ (Set.range ⇑b)

def HasEquivariantRetraction (ρ : Representation R G M) (N : Submodule R M) : Prop :=
  ∃ r : M →ₗ[R] ↥N,
    (∀ x : ↥N, r (x : M) = x) ∧
    (∀ (g : G) (x : M), (↑(r (ρ g x)) : M) = ρ g (↑(r x)))

def QuotientHasPermutationBasis (ρ : Representation R G M) (N : Submodule R M) : Prop :=
  ∃ τ : Representation R G (M ⧸ N),
    (∀ (g : G) (x : M), N.mkQ (ρ g x) = τ g (N.mkQ x)) ∧
    ExtendsToPermutationBasis τ ∅

theorem main :
    (∀ (R G M : Type*) [CommRing R] [Group G] [Finite G]
      [AddCommGroup M] [Module R M] [Module.Finite R M]
      (ρ : Representation R G M) (B : Set M),
      ExtendsToPermutationBasis ρ ∅ →
      LinearIndepOn R id B →
      Stable ρ B →
      (ExtendsToPermutationBasis ρ B ↔
        HasEquivariantRetraction ρ (Submodule.span R B) ∧
        QuotientHasPermutationBasis ρ (Submodule.span R B))) ∧
    (∀ (k G M : Type*) [Field k] [Finite k] [Group G] [Finite G]
      [AddCommGroup M] [Module k M] [Module.Finite k M]
      (p : ℕ) [Fact p.Prime] [CharP k p] (P : Sylow p G)
      (ρ : Representation k G M) (B : Set M),
      let σ := ρ.comp (Subgroup.subtype (P : Subgroup G))
      ExtendsToPermutationBasis σ ∅ →
      LinearIndepOn k id B →
      Stable σ B →
      (ExtendsToPermutationBasis σ B ↔
        HasEquivariantRetraction σ (Submodule.span k B))) := by
  sorry

end OMA.S_mo_431352
