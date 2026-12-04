import Mathlib

/-!
# normal form for some finite groups, extending the small groups library

Source: https://mathoverflow.net/questions/288477
Credit: @bufoproover

Find an algorithm, usable in freely available software such as GAP or Sage, that
takes a finite permutation group and returns either the special symbol `fail`
or a string that canonically identifies the group. Among inputs for which a
string is returned, the strings must agree exactly when the groups are
isomorphic as abstract groups, not merely conjugate as permutation groups.
There is no speed requirement.

The existing identifier from the Small Groups Library is supplied as a
computable canonical naming procedure, so no particular library release or
order cutoff is assumed. The new procedure must succeed wherever that
identifier succeeds, and also on every group isomorphic to a finite direct
product of symmetric and alternating groups, with either kind of factor
allowed at each degree. Degrees are arbitrary natural numbers. Single factors
are included, and the empty product denotes the trivial group. Other groups
may also receive a name.

An input consists of the degree `n` and a finite list of generators acting on
`Fin n`. Each generator is encoded by the list of its images in order from
`0` to `n - 1`. The empty generator list generates the trivial subgroup.
Correctness is required only on encodings of actual permutation lists.
The result `none` denotes `fail`; `some s` denotes the string `s`.
Computability is measured with strings encoded as lists of Unicode code points.
-/

namespace OMA.S_mo_288477

abbrev GroupInput := ℕ × List (List ℕ)

def encodeGenerators {n : ℕ} (gs : List (Equiv.Perm (Fin n))) : GroupInput :=
  (n, gs.map (fun g => List.ofFn (fun i : Fin n => (g i).val)))

noncomputable def generatedGroup {n : ℕ} (gs : List (Equiv.Perm (Fin n))) :
    Subgroup (Equiv.Perm (Fin n)) :=
  Subgroup.closure {g | g ∈ gs}

def IsComputableNaming (f : GroupInput → Option String) : Prop :=
  Computable (fun x => (f x).map (fun s => s.toList.map Char.toNat))

def IsCanonicalNaming (f : GroupInput → Option String) : Prop :=
  ∀ (m n : ℕ) (gs : List (Equiv.Perm (Fin m))) (hs : List (Equiv.Perm (Fin n)))
    (s t : String),
    f (encodeGenerators gs) = some s →
    f (encodeGenerators hs) = some t →
    (s = t ↔ Nonempty (↥(generatedGroup gs) ≃* ↥(generatedGroup hs)))

def IsSymAltProduct (G : Type) [Group G] : Prop :=
  ∃ (s a : ℕ) (d : Fin s → ℕ) (e : Fin a → ℕ),
    Nonempty
      (G ≃* (((i : Fin s) → Equiv.Perm (Fin (d i))) ×
        ((j : Fin a) → ↥(alternatingGroup (Fin (e j))))))

theorem main :
    ∀ smallGroupId : GroupInput → Option String,
      IsComputableNaming smallGroupId →
      IsCanonicalNaming smallGroupId →
      ∃ normalForm : GroupInput → Option String,
        IsComputableNaming normalForm ∧
        IsCanonicalNaming normalForm ∧
        ∀ (n : ℕ) (gs : List (Equiv.Perm (Fin n))),
          (smallGroupId (encodeGenerators gs) ≠ none ∨
            IsSymAltProduct (↥(generatedGroup gs))) →
          normalForm (encodeGenerators gs) ≠ none := by
  sorry

end OMA.S_mo_288477
