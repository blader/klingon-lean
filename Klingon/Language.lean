import Klingon.Syntax

namespace Klingon.Language
open Chart

inductive Atom where
  | lexical (w : Word)
  | numeric (spelling : String)
  | comma
  deriving Repr, BEq

def Atom.tokens : Atom → Tokens
  | .lexical w => w.spell.splitOn " "
  | .numeric s => [s]
  | .comma => [","]

def Atom.cats : Atom → List Cat
  | .lexical w => categories w
  | .numeric s => Language.numeric s
  | .comma => [.pause]

/-- Only morphological analyses and numbers. Sentence examples never license a parse. -/
def atoms (xs : Tokens) : List Atom :=
  let s := String.intercalate " " xs
  let found := ((words s).filter fun w => !w.root.has "hyp").map Atom.lexical
  match xs with
  | [","] => [.comma]
  | [x] => .numeric x :: found
  | _ => found

inductive Tree where
  | leaf (cat : Cat) (form : Atom)
  | branch (cat : Cat) (rule : Rule) (left right : Tree)
  deriving Repr, BEq

def Tree.cat : Tree → Cat
  | .leaf c _ | .branch c .. => c

def Tree.tokens : Tree → Tokens
  | .leaf _ a => a.tokens
  | .branch _ _ l r => l.tokens ++ r.tokens

def Tree.uses (r : Rule) : Tree → Bool
  | .leaf .. => false
  | .branch _ k l t => k == r || l.uses r || t.uses r

def grammar : Grammar Tree where
  lex xs := (atoms xs).flatMap fun a =>
    if a.tokens = xs then a.cats.map (Tree.leaf · a) else []
  join l r := (combine l.cat r.cat).map fun (rule,c) => .branch c rule l r

/-- A well-formed tree can be constructed from the bottom up, without a chart. -/
inductive WellFormed : Tree → Prop where
  | leaf {a : Atom} {c} : a.tokens ≠ [] → a ∈ atoms a.tokens → c ∈ a.cats →
      WellFormed (.leaf c a)
  | branch {l r : Tree} {k c} : WellFormed l → WellFormed r →
      (k,c) ∈ combine l.cat r.cat → WellFormed (.branch c k l r)

theorem derivation {xs : Tokens} {t : Tree} (d : Derives grammar xs t) :
    WellFormed t ∧ t.tokens = xs := by
  induction d with
  | atom ne h =>
    simp only [grammar, List.mem_flatMap] at h
    obtain ⟨a,ha,ht⟩ := h
    split at ht
    next eq =>
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
      subst_vars
      exact ⟨.leaf ne ha hc, rfl⟩
    next => simp at ht
  | pair _ _ h il ir =>
    obtain ⟨⟨k,c⟩,hk,rfl⟩ := List.mem_map.mp h
    exact ⟨.branch il.1 ir.1 hk, by simp [Tree.tokens, il.2, ir.2]⟩

theorem WellFormed.generates {t : Tree} (h : WellFormed t) : Derives grammar t.tokens t := by
  induction h with
  | @leaf a c ne ha hc =>
    apply Derives.atom ne
    exact List.mem_flatMap.mpr ⟨a,ha, by simp [hc]⟩
  | @branch l r k c _ _ hk il ir =>
    exact .pair il ir (List.mem_map.mpr ⟨(k,c),hk,rfl⟩)

def parse (xs : Tokens) : List Tree :=
  (Chart.parse grammar xs).filter (·.cat.complete)

theorem parse_correct (xs : Tokens) (t : Tree) :
    t ∈ parse xs ↔ WellFormed t ∧ t.tokens = xs ∧ t.cat.complete = true := by
  rw [parse, List.mem_filter, Chart.correct]
  constructor
  · rintro ⟨h,c⟩
    exact ⟨(derivation h).1,(derivation h).2,c⟩
  · rintro ⟨h,rfl,c⟩
    exact ⟨h.generates,c⟩

theorem roundtrip {t : Tree} (h : WellFormed t) (complete : t.cat.complete = true) :
    t ∈ parse t.tokens := (parse_correct _ _).mpr ⟨h,rfl,complete⟩

def analyze (s : String) := parse (tokenize s)

def readDocument (s : String) := (utterances s).map parse

/-- A category-only interpretation for corpus checks. -/
def recognizer : Grammar Cat where
  lex xs := (atoms xs).flatMap fun a => if a.tokens = xs then a.cats else []
  join l r := (combine l r).map Prod.snd
  compact := Chart.unique
  preserves := Chart.mem_unique

def accepts (xs : Tokens) := (Chart.parse recognizer xs).any Cat.complete

theorem recognize_derivation {xs : Tokens} {t : Tree} (h : Derives grammar xs t) :
    Derives recognizer xs t.cat := by
  induction h with
  | atom ne ht =>
    refine Derives.atom ne ?_
    obtain ⟨a,ha,ht⟩ := List.mem_flatMap.mp ht
    apply List.mem_flatMap.mpr
    refine ⟨a, ha, ?_⟩
    split at ht
    next eq =>
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
      simpa [eq,Tree.cat] using hc
    next => simp at ht
  | pair _ _ h il ir =>
    obtain ⟨⟨k,c⟩,hk,rfl⟩ := List.mem_map.mp h
    exact .pair il ir (List.mem_map.mpr ⟨(k,c),hk,rfl⟩)

theorem reconstruct {xs : Tokens} {c : Cat} (h : Derives recognizer xs c) :
    ∃ t, Derives grammar xs t ∧ t.cat = c := by
  induction h with
  | atom ne hc =>
    obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp hc
    refine ⟨.leaf _ a, .atom ne ?_, rfl⟩
    refine List.mem_flatMap.mpr ⟨a,ha,?_⟩
    split at hc
    next eq => simp [eq,hc]
    next => simp at hc
  | pair _ _ h il ir =>
    obtain ⟨l,hl,rfl⟩ := il
    obtain ⟨r,hr,rfl⟩ := ir
    obtain ⟨⟨k,c⟩,hk,rfl⟩ := List.mem_map.mp h
    exact ⟨.branch c k l r, .pair hl hr (List.mem_map.mpr ⟨(k,c),hk,rfl⟩), rfl⟩

theorem accepts_iff (xs : Tokens) : accepts xs = true ↔ ∃ t, t ∈ parse xs := by
  simp only [accepts, List.any_eq_true, Chart.correct, parse, List.mem_filter]
  constructor
  · rintro ⟨c,h,ok⟩
    obtain ⟨t,ht,rfl⟩ := reconstruct h
    exact ⟨t,ht,ok⟩
  · rintro ⟨t,h,ok⟩
    exact ⟨t.cat, recognize_derivation h, ok⟩

/-- Klingon text that carries a proof that the grammar accepts it.
`native_decide` runs the compiled parser, so the proof trusts Lean's compiler. -/
structure Sentence where
  text : String
  ok : accepts (tokenize text) = true

end Klingon.Language
