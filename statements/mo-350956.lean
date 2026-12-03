import Mathlib

/-!
# Computations of Bredon homology of $S(1+\sigma)$ with Universal Coefficient S.S

Source: https://mathoverflow.net/questions/350956
Credit: @bufoproover

Let `Q` be cyclic of order two, let `σ` be its real sign representation, and
let `S = S(1 + σ)` be the unit sphere of the sum of the trivial and sign
representations. The separate factor `Σ₂` acts on `S` antipodally. Put
`G = Q × Σ₂`. The coefficient system denoted by underlined `𝔽₂` is covariant:
it takes value `𝔽₂` at every orbit, with identity maps on endomorphisms and
zero maps between distinct orbit levels, as in Sikora's thesis, Section 2.6.

The post gives the integer-graded Bredon homology as `𝔽₂ ⊕ 𝔽₂` in degree
zero and `𝔽₂` in degree one. It considers the homological universal
coefficient spectral sequence with `E²_{p,q}` equal to degree-`p` Tor over
the orbit category of the contravariant system `H_q(S^•; ℤ)` and the
covariant coefficient system above, abutting to Bredon homology in degree
`p + q`. The given degree-zero row has dimensions `2` for `p = 0`, `1` for
`p = 1`, and `p - 1` for `p > 1`. The degree-one row has dimension `p + 1`
for `p ≥ 0`; all other entries vanish.

The question is to identify the differentials. The expected answer is
that `d² : E²_{p,0} → E²_{p-2,1}` is an isomorphism for every `p ≥ 2`.
These are the only differentials with potentially nonzero source and
target. In `main`, `n` ranges over the natural numbers and `p = n + 2`.

The model uses the four axis vertices and the four open quadrant edges of
the circle, with each edge oriented from its first-axis vertex to its
second-axis vertex. An element `(a,b)` of `G`, with `Q` first, changes the
two coordinate signs by `b` and `a+b`, respectively, modulo two. Orbit
objects range over all subgroups `H`, with equivariant maps of coset sets
as arrows. Equivariant maps from `G/H` to a set of cells identify with
the cells fixed by `H`, and precomposition gives the contravariant maps.

The unnormalized two-sided bar construction uses the integral fixed-point
cellular chains and the indicated coefficient system. Its terms are
written over `𝔽₂` after tensoring. The fixed-point sets have free integral
homology, so taking vertical homology gives the reduction of the integral
homology. The second-page differential is specified by the bar zigzag:
if the horizontal boundary of `x` is the vertical boundary of `y`, the
class of `x` maps to the class of the horizontal boundary of `y`. The
linear isomorphism must realize this rule for every such pair of
representatives.
-/

namespace OMA.S_mo_350956

abbrev F := ZMod 2
abbrev G := F × F
abbrev Orbit := AddSubgroup G
abbrev Vertices := Sum F F

def orbitAct (H : Orbit) (g : G) (x : G ⧸ H) : G ⧸ H :=
  QuotientAddGroup.mk' H g + x

def vertexAct (g : G) : Vertices → Vertices
  | Sum.inl x => Sum.inl (g.2 + x)
  | Sum.inr y => Sum.inr (g.1 + g.2 + y)

def edgeAct (g e : G) : G :=
  g + e

abbrev EqMap {A B : Type} (u : G → A → A) (v : G → B → B) :=
  letI : VAdd G A := ⟨u⟩
  letI : VAdd G B := ⟨v⟩
  AddActionHom (id : G → G) A B

def mkEqMap {A B : Type} (u : G → A → A) (v : G → B → B)
    (f : A → B) (hf : ∀ a x, f (u a x) = v a (f x)) : EqMap u v := by
  letI : VAdd G A := ⟨u⟩
  letI : VAdd G B := ⟨v⟩
  exact (⟨f, hf⟩ : AddActionHom (id : G → G) A B)

def compose {A B C : Type} {u : G → A → A} {v : G → B → B}
    {w : G → C → C} (f : EqMap v w) (g : EqMap u v) : EqMap u w := by
  rcases f with ⟨f, hf⟩
  rcases g with ⟨g, hg⟩
  exact mkEqMap u w (fun x => f (g x)) (fun a x =>
    (congrArg f (hg a x)).trans (hf a (g x)))

def firstEndpoint : EqMap edgeAct vertexAct :=
  mkEqMap edgeAct vertexAct (fun e => Sum.inl e.2) (by intro g e; rfl)

def secondEndpoint : EqMap edgeAct vertexAct :=
  mkEqMap edgeAct vertexAct (fun e => Sum.inr (e.1 + e.2)) (by
    intro g e
    change (Sum.inr ((g.1 + e.1) + (g.2 + e.2)) : Vertices) =
      Sum.inr ((g.1 + g.2) + (e.1 + e.2))
    exact congrArg (fun t : F => (Sum.inr t : Vertices)) (by ac_rfl))

def Walk {A : Type} (u : G → A → A) : ℕ → Orbit → Type
  | 0, H => EqMap (orbitAct H) u
  | n + 1, H => Σ K : Orbit, EqMap (orbitAct H) (orbitAct K) × Walk u n K

abbrev BarGen {A : Type} (u : G → A → A) (n : ℕ) :=
  Σ H : Orbit, Walk u n H

abbrev Bar {A : Type} (u : G → A → A) (n : ℕ) :=
  BarGen u n →₀ F

def mapWalk {A B : Type} {u : G → A → A} {v : G → B → B} (f : EqMap u v) :
    (n : ℕ) → (H : Orbit) → Walk u n H → Walk v n H
  | 0, H, e => compose (u := orbitAct H) (v := u) (w := v) f e
  | n + 1, _, s => ⟨s.1, (s.2.1, mapWalk f n s.1 s.2.2)⟩

noncomputable def keptFaces {A : Type} (u : G → A → A) :
    (n : ℕ) → (H : Orbit) → Walk u (n + 1) H → (Walk u n H →₀ F)
  | 0, H, s =>
    Finsupp.single
      (compose (u := orbitAct H) (v := orbitAct s.1) (w := u) s.2.2 s.2.1) 1
  | n + 1, H, s =>
    let t := s.2.2
    Finsupp.single
      (⟨t.1, (compose (u := orbitAct H) (v := orbitAct s.1)
        (w := orbitAct t.1) t.2.1 s.2.1, t.2.2)⟩ : Walk u (n + 1) H) 1
      + Finsupp.mapDomain
          (fun r : Walk u n s.1 => (⟨s.1, (s.2.1, r)⟩ : Walk u (n + 1) H))
          (keptFaces u n s.1 t)

noncomputable def horizontal {A : Type} (u : G → A → A) (n : ℕ) :
    Bar u (n + 1) →ₗ[F] Bar u n := by
  classical
  exact Finsupp.linearCombination F (fun s : BarGen u (n + 1) =>
    Finsupp.mapDomain (fun r : Walk u n s.1 => (⟨s.1, r⟩ : BarGen u n))
      (keptFaces u n s.1 s.2)
    + (if s.1 = s.2.1 then
         Finsupp.single (⟨s.2.1, s.2.2.2⟩ : BarGen u n) 1
       else 0))

noncomputable def vertical (n : ℕ) : Bar edgeAct n →ₗ[F] Bar vertexAct n :=
  Finsupp.linearCombination F (fun s : BarGen edgeAct n =>
    Finsupp.single
      (⟨s.1, mapWalk (u := edgeAct) (v := vertexAct) firstEndpoint n s.1 s.2⟩ :
        BarGen vertexAct n) 1
    + Finsupp.single
      (⟨s.1, mapWalk (u := edgeAct) (v := vertexAct) secondEndpoint n s.1 s.2⟩ :
        BarGen vertexAct n) 1)

noncomputable def sourceCycles (n : ℕ) : Submodule F (Bar vertexAct (n + 2)) :=
  Submodule.comap (horizontal vertexAct (n + 1)) (LinearMap.range (vertical (n + 1)))

noncomputable def targetCycles : (n : ℕ) → Submodule F (Bar edgeAct n)
  | 0 => LinearMap.ker (vertical 0)
  | n + 1 => LinearMap.ker (vertical (n + 1)) ⊓ LinearMap.ker (horizontal edgeAct n)

noncomputable def sourceBoundaries (n : ℕ) : Submodule F ↥(sourceCycles n) :=
  Submodule.comap (sourceCycles n).subtype
    (LinearMap.range (horizontal vertexAct (n + 2)) ⊔ LinearMap.range (vertical (n + 2)))

noncomputable def targetBoundaries (n : ℕ) : Submodule F ↥(targetCycles n) :=
  Submodule.comap (targetCycles n).subtype
    (Submodule.map (horizontal edgeAct n) (LinearMap.ker (vertical (n + 1))))

def ZigzagIsIso {R : Type} [Ring R] {M N Y U V : Type}
    [gM : AddCommGroup M] [Module R M] [gN : AddCommGroup N] [Module R N]
    (P : Submodule R M) (Q : Submodule R N)
    (sourceBoundary : M → U) (verticalBoundary : Y → U)
    (horizontalBoundary : Y → V) (targetValue : N → V) : Prop :=
  ∃ d₂ : (M ⧸ P) ≃ₗ[R] (N ⧸ Q),
    ∀ (x : M) (y : Y), verticalBoundary y = sourceBoundary x →
      ∃ z : N, targetValue z = horizontalBoundary y ∧
        d₂ (P.mkQ x) = Q.mkQ z

theorem main :
    ∀ n : ℕ,
      ZigzagIsIso (R := F) (M := ↥(sourceCycles n)) (N := ↥(targetCycles n))
        (gM := by
          first
          | infer_instance
          | exact (inferInstance : AddCommGroup ↥((sourceCycles n).toAddSubgroup)))
        (gN := by
          first
          | infer_instance
          | exact (inferInstance : AddCommGroup ↥((targetCycles n).toAddSubgroup)))
        (sourceBoundaries n) (targetBoundaries n)
        (fun x => horizontal vertexAct (n + 1) x.1)
        (fun y => vertical (n + 1) y)
        (fun y => horizontal edgeAct n y)
        (fun z => z.1) := by
  sorry

end OMA.S_mo_350956
