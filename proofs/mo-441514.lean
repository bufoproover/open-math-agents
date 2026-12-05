import OMAStatements.S_mo_441514

open OMA.S_mo_441514

namespace Reader441514

def P : Signature := ⟨Unit, fun _ => Bool⟩

def M : PolyMonad P where
  pure x := ⟨(), fun _ => x⟩
  bind a f := ⟨(), fun i => (f (a.2 i)).2 i⟩
  pure_bind := by
    intro X Y x f
    change (⟨(), (f x).2⟩ : P.Obj Y) = f x
    generalize f x = a
    rcases a with ⟨⟨⟩, g⟩
    rfl
  bind_pure := by
    rintro X ⟨⟨⟩, g⟩
    rfl
  bind_assoc := by intros; rfl
  bind_map := by
    rintro X Y ⟨⟨⟩, g⟩ f
    rfl

def beta (X : Type) (a : P.Obj X) : Term P X :=
  .node () (fun _ => .node () (fun i => .leaf (a.2 i)))

lemma quine : HasQuine M := by
  refine ⟨beta, ?_, ?_, ?_⟩
  · intro X Y f a
    rfl
  · rintro X ⟨⟨⟩, g⟩
    rfl
  · refine ⟨Bool, ⟨(), id⟩, ?_⟩
    intro h
    change Term.node (P := P) (X := Bool) () (fun _ => Term.node () (fun i => Term.leaf i)) =
      Term.node () (fun i => Term.leaf i) at h
    have hf : (fun _ : Bool => Term.node (P := P) () (fun i => Term.leaf i)) =
        (fun i : Bool => Term.leaf i) := eq_of_heq (Term.node.inj h).2
    have h' := congrFun hf false
    cases h'

lemma not_free : ¬ IsFree M := by
  rintro ⟨Q, e, hp, hb⟩
  let a : P.Obj Bool := ⟨(), id⟩
  have ha : ∀ b : Bool, a ≠ M.pure b := by
    intro b h
    have h0 := congrArg (fun v : P.Obj Bool => v.2 false) h
    have h1 := congrArg (fun v : P.Obj Bool => v.2 true) h
    change false = b at h0
    change true = b at h1
    cases h0.trans h1.symm
  have hs : ∀ x : Term Q Bool, e Bool a = x → False := by
    intro x hx
    cases x with
    | leaf b => exact ha b ((e Bool).injective (hx.trans (hp Bool b).symm))
    | node s args =>
      have h := hb Bool Unit a (fun _ => M.pure ())
      change e Unit (M.pure ()) = Term.subst (fun _ => e Unit (M.pure ())) (e Bool a) at h
      rw [hx, hp Unit ()] at h
      change Term.leaf () = Term.node s (fun i => Term.subst (fun _ : Bool => Term.leaf ()) (args i)) at h
      cases h
  exact hs _ rfl

end Reader441514

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441514.main) := by
  intro h
  exact Reader441514.not_free (h Reader441514.P Reader441514.M Reader441514.quine)
