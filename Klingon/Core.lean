import Klingon.Base

namespace Klingon.Core
open Person

inductive Noun where
  | klingon | warrior | child | ship | book | hand
  deriving DecidableEq, Repr

def Noun.stem : Noun → String
  | .klingon => "tlhIngan" | .warrior => "SuvwI'" | .child => "puq"
  | .ship => "Duj" | .book => "paq" | .hand => "ghop"

def Noun.plural : Noun → String
  | .klingon | .warrior | .child => "pu'"
  | .hand => "Du'"
  | .ship | .book => "mey"

inductive NP where
  | implicitArg (person : Person)
  | pronoun (person : Person)
  | thing (plural : Bool)
  | nominal (noun : Noun) (plural : Bool)
  deriving DecidableEq, Repr

def NP.person : NP → Person
  | .implicitArg p | .pronoun p => p
  | .thing pl | .nominal _ pl => if pl then thirdP else thirdS

def pronounWord : Person → String
  | firstS => "jIH" | firstP => "maH"
  | secondS => "SoH" | secondP => "tlhIH"
  | thirdS => "ghaH"
  | thirdP => "chaH"

def NP.words : NP → List String
  | .implicitArg _ => []
  | .pronoun p => [pronounWord p]
  | .thing pl => [if pl then "bIH" else "'oH"]
  | .nominal n pl => [n.stem ++ if pl then n.plural else ""]

inductive Verb where
  | sleep | run | see | hear | read | eat | know
  deriving DecidableEq, Repr

def Verb.stem : Verb → String
  | .sleep => "Qong" | .run => "qet" | .see => "legh" | .hear => "Qoy"
  | .read => "laD" | .eat => "Sop" | .know => "Sov"

/-- Object-capable roots also admit an unspecified object reading. -/
def Verb.accepts : Verb → Option NP → Bool
  | .sleep, some _ | .run, some _ => false
  | _, _ => true

inductive Aspect where
  | plain | perfective | accomplished | continuous | progressing
  deriving DecidableEq, Repr

def Aspect.ending : Aspect → String
  | .plain => "" | .perfective => "pu'" | .accomplished => "ta'"
  | .continuous => "taH" | .progressing => "lI'"

structure Inflection where
  negative : Bool
  able : Bool
  aspect : Aspect
  question : Bool
  deriving DecidableEq, Repr

/-- Only stem-scope negation. A single field per slot enforces order and uniqueness. -/
def Inflection.ending (f : Inflection) : String :=
  (if f.negative then "be'" else "") ++ (if f.able then "laH" else "") ++
  f.aspect.ending ++ (if f.question then "'a'" else "")

structure Clause where
  subject : NP
  verb : Verb
  object : Option NP
  infl : Inflection
  deriving DecidableEq, Repr

def objectWords (o : Option NP) := o.toList.flatMap NP.words

/-- The grammar as a relation, with no search order or vocabulary lists. -/
def Generates (c : Clause) (input : List String) : Prop :=
  c.verb.accepts c.object = true ∧ ∃ p,
    agreement c.subject.person (c.object.map NP.person) = some p ∧
    objectWords c.object ++ [p ++ c.verb.stem ++ c.infl.ending] ++ c.subject.words = input

def render (c : Clause) : Option (List String) := do
  guard (c.verb.accepts c.object)
  let p ← agreement c.subject.person (c.object.map NP.person)
  return objectWords c.object ++ [p ++ c.verb.stem ++ c.infl.ending] ++ c.subject.words

theorem render_correct (c : Clause) (xs : List String) :
    render c = some xs ↔ Generates c xs := by
  unfold render Generates
  cases h : c.verb.accepts c.object <;>
    cases e : agreement c.subject.person (c.object.map NP.person) <;>
    simp [guard, h, e, failure, Alternative.failure]

private def people := [firstS, firstP, secondS, secondP, thirdS, thirdP]
private def nouns : List Noun := [.klingon, .warrior, .child, .ship, .book, .hand]
private def verbs : List Verb := [.sleep, .run, .see, .hear, .read, .eat, .know]
private def aspects : List Aspect :=
  [.plain, .perfective, .accomplished, .continuous, .progressing]
private def bits := [false, true]

private def args : List NP :=
  people.map NP.implicitArg ++ people.map NP.pronoun ++ bits.map NP.thing ++
  nouns.flatMap fun n => bits.map (NP.nominal n)

private theorem allArgs (n : NP) : n ∈ args := by
  cases n with
  | implicitArg p | pronoun p => cases p <;> decide
  | thing b => cases b <;> decide
  | nominal a b => cases a <;> cases b <;> decide

private def forms : List Inflection :=
  bits.flatMap fun n => bits.flatMap fun a =>
  aspects.flatMap fun t => bits.map fun q => ⟨n,a,t,q⟩

private theorem allForms (f : Inflection) : f ∈ forms := by
  obtain ⟨n,a,t,q⟩ := f
  have hb (b : Bool) : b ∈ bits := by cases b <;> decide
  have ht : t ∈ aspects := by cases t <;> decide
  simp only [forms, List.mem_flatMap, List.mem_map]
  exact ⟨n, hb n, a, hb a, t, ht, q, hb q, rfl⟩

private theorem allVerbs (v : Verb) : v ∈ verbs := by cases v <;> decide

/-- Prune overt arguments absent from the input before enumerating verbs. -/
private def possible (xs : List String) :=
  args.filter fun n => n.words.all (fun w => decide (w ∈ xs))

private def candidates (xs : List String) : List Clause :=
  let ns := possible xs
  ns.flatMap fun s => (none :: ns.map some).flatMap fun o =>
  verbs.flatMap fun v => forms.map fun f => ⟨s,v,o,f⟩

def parse (xs : List String) : List Clause :=
  (candidates xs).filter fun c => decide (render c = some xs)

private theorem covered (c : Clause) (xs : List String) (h : Generates c xs) :
    c ∈ candidates xs := by
  obtain ⟨s,v,o,f⟩ := c
  obtain ⟨_,p,_,rfl⟩ := h
  simp only [candidates, List.mem_flatMap, List.mem_map]
  refine ⟨s, ?_, o, ?_, v, allVerbs v, f, allForms f, rfl⟩
  · simp [possible, allArgs]
    exact fun _ hx => .inr (.inr hx)
  · cases o with
    | none => exact List.mem_cons_self
    | some n =>
      simp [possible, allArgs, objectWords]
      exact fun _ hx => .inl hx

theorem parse_correct (c : Clause) (xs : List String) :
    c ∈ parse xs ↔ Generates c xs := by
  simp only [parse, List.mem_filter, decide_eq_true_eq, render_correct]
  exact ⟨And.right, fun h => ⟨covered c xs h, h⟩⟩

theorem roundtrip (c : Clause) (xs : List String) :
    render c = some xs → c ∈ parse xs :=
  (parse_correct c xs).mpr ∘ (render_correct c xs).mp

def analyze (line : String) : List Clause := parse (line.splitOn " ")

end Klingon.Core
