import Klingon.Language

namespace Klingon.Language

/-- A transparent representation of lexical senses, scope and grammatical roles.
The first argument of a semantic relation is the head. -/
inductive Meaning where
  | sense (e : Entry)
  | morpheme (suffix : String) (scope : Meaning)
  | argumentFrame (frame : Frame) (pred : Meaning)
  | number (n : Nat) (ordinal : Bool)
  | particle (s : String)
  | relation (r : Rule) (head dependent : Meaning)
  | conjunction (a b : Meaning)
  | alternative (exclusive : Bool) (a b : Meaning)
  | conditional (premise conclusion : Meaning)
  deriving Repr

def scope (e : Entry) (suffixes : List String) :=
  suffixes.foldl (fun m s => Meaning.morpheme s m) (.sense e)

theorem outer_scope (e : Entry) (xs : List String) (x : String) :
    scope e (xs ++ [x]) = .morpheme x (scope e xs) := by simp [scope]

def Tree.hasConditional (t : Tree) := match t.cat with
  | .clause p => p.conditional
  | _ => false

def coordinate (link : String) (a b : Meaning) : Meaning :=
  match link with
  | "pagh" => .alternative true a b
  | "qoj" => .alternative false a b
  | _ => .conjunction a b

def atomMeaning (c : Cat) (a : Atom) : Meaning :=
  if let .numeral n ord := c then .number n ord else
  match a with
  | .lexical w =>
    let base := match c with
      | .clause p => Meaning.argumentFrame p.frame (.sense w.root)
      | _ => Meaning.sense w.root
    (w.vs ++ w.ns).foldl (fun m suffix => .morpheme suffix m) base
  | .numeric s => .particle s
  | .comma => .particle ","

/-- Bind an overt argument inside the scope of verbal operators. -/
def bindArgument (r : Rule) (arg : Meaning) : Meaning → Meaning
  | .morpheme suffix predicate => .morpheme suffix (bindArgument r arg predicate)
  | predicate => .relation r predicate arg

def Tree.meaning : Tree → Meaning
  | .leaf c a => atomMeaning c a
  | .branch c r left right =>
    let a := left.meaning
    let b := right.meaning
    match r with
    | .numberSum =>
      match c, left.cat, right.cat with
      | .numeral n ord, _, _ => .number n ord
      | _, .numeral x _, .numeral y _ => .number (x+y) false
      | _, .numeral x _, .power y => .number (x*y) false
      | _, _, _ => .relation r a b
    | .subject => bindArgument r b a
    | .object | .recipient | .sentenceObject | .want => bindArgument r a b
    | .connect => b
    | .sentenceConjunction => coordinate (right.tokens.headD "'ej") a b
    | .subordinateBefore =>
      if left.hasConditional then .conditional a b else .relation r b a
    | .subordinateAfter =>
      if right.hasConditional then .conditional b a else .relation r a b
    | _ =>
      if [.oblique, .topic, .adverbial, .purpose, .nounPurpose,
          .possess, .quantity].contains r then
        .relation r b a
      else .relation r a b

/-- The interpretation supplies lexical and contextual facts. Connectives have
fixed truth conditions. This does not assign truth values to real-world claims. -/
def Holds (interpret : Meaning → Prop) : Meaning → Prop
  | .conjunction a b => Holds interpret a ∧ Holds interpret b
  | .conditional a b => Holds interpret a → Holds interpret b
  | .alternative false a b => Holds interpret a ∨ Holds interpret b
  | .alternative true a b => (Holds interpret a ∨ Holds interpret b) ∧ ¬(Holds interpret a ∧ Holds interpret b)
  | .morpheme "be'" m => ¬Holds interpret m
  | m => interpret m

theorem negative_argument (i : Meaning → Prop) (r : Rule) (arg pred : Meaning) :
    Holds i (bindArgument r arg (.morpheme "be'" pred)) ↔ ¬Holds i (bindArgument r arg pred) := by
  rw [bindArgument, Holds]

theorem negative_verb (i : Meaning → Prop) (p : Pred) (w : Word) :
    Holds i (atomMeaning (.clause p) (.lexical {w with vs := ["be'"], ns := []})) ↔
      ¬Holds i (atomMeaning (.clause p) (.lexical {w with vs := [], ns := []})) := by
  simp [atomMeaning, Holds]

theorem consequence (i : Meaning → Prop) (a b : Meaning)
    (h : Holds i (.conditional a b)) (ha : Holds i a) : Holds i b := by
  rw [Holds] at h
  exact h ha

theorem pagh_excludes_both (i : Meaning → Prop) (a b : Meaning)
    (h : Holds i (coordinate "pagh" a b)) : ¬(Holds i a ∧ Holds i b) := by
  simp only [coordinate, Holds] at h
  exact h.2

end Klingon.Language
