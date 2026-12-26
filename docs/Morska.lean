import Klingon

/-!
Run with `lake env lean --run docs/Morska.lean` after `lake build`.

The noun and pronoun are both spoken explicitly. The comparison applies
the modeled Morskan sound changes and leaves out stress, timing and context.
-/

namespace Morska
open Klingon Klingon.Language Klingon.Phonology Klingon.Chart Person

def spoken (xs : Tokens) := xs.map morskanForms

section
-- Allow the kernel to evaluate the syllabifier on the example words.
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem objects_merge :
    morskanForms "cha" = ["cha"] ∧ morskanForms "chaH" = ["cha"] := by
  decide

theorem beamed :
    spoken ["chaH", "vIjolpu'"] = spoken ["cha", "vIjolpu'"] ∧
    spoken ["chaH", "DIjolpu'"] ≠ spoken ["cha", "wIjolpu'"] := by
  decide

-- Both third-person columns have markers in every row, including zero.
theorem third_person_markers (s : Person) :
    (agreement s (some thirdS)).isSome ∧ (agreement s (some thirdP)).isSome := by
  cases s <;> decide

def report (s o : Person) (noun : String) :=
  spoken [noun, (agreement s (some o)).getD "" ++ "jolpu'"]

theorem same_report_iff (s : Person) :
    report s thirdS "cha" = report s thirdP "chaH" ↔
    s = firstS ∨ s = secondS ∨ s = secondP ∨ s = thirdS := by
  cases s <;> decide

end

/-- Hold the verb constant. Can the two objects take a common
imperative prefix and have the same pronunciation? -/
def sharedPrefix (who : Person) (younger : Bool) : Bool :=
  markers.any fun p =>
    (Frame.mk .imperative (some who) (some thirdS)).permits p younger &&
    (Frame.mk .imperative (some who) (some thirdP)).permits p younger

def overlap (who : Person) (regional younger : Bool) : Prop :=
  let sound := fun s => if regional then morskanForms s else [s]
  sound "cha" = sound "chaH" ∧ sharedPrefix who younger = true

private theorem shared_iff (who : Person) (h : who = secondS ∨ who = secondP)
    (young : Bool) : sharedPrefix who young = young := by
  rcases h with rfl | rfl <;> cases young <;> decide

theorem overlap_iff (who : Person) (h : who = secondS ∨ who = secondP)
    (regional young : Bool) :
    overlap who regional young ↔ regional = true ∧ young = true := by
  cases regional <;> simp [overlap, shared_iff who h, objects_merge.1, objects_merge.2]

-- Scan the tagged lexicon. Multiword entries retain word boundaries.
def plurals := entries.filter fun e => e.root && e.has "inhpl" && !e.has "hyp"
def pronouns := entries.filter fun e => e.root && e.has "pro" && (personal.lookup e.word).isSome
def pairs := plurals.flatMap fun n => pronouns.filterMap fun p =>
  if spoken (tokenize n.word) == spoken [p.word] then some (n.word, p.word) else none

#guard plurals.length == 24 && pronouns.length == 8
#guard (plurals ++ pronouns).all fun e =>
  (spoken (tokenize e.word)).all (fun xs => xs.length == 1)
#guard plurals.all fun e => match nounCats {pre := "", root := e} with
  | [.np n] => n.person == thirdS && n.kind == .collective
  | _ => false
#guard pairs == [("cha", "chaH")]
#guard personal.lookup "chaH" == some thirdP

-- Check that the parser actually binds the intended object, and that
-- generation recovers the spelling. A successful unrelated parse won't do.
def objectReading (root : String) (f : Frame) : Cat → Bool
  | .clause p => p.root == root && p.frame == f && p.obj.map Nom.person == f.obj
  | _ => false

def readsAs (xs : Tokens) (root : String) (f : Frame) : Bool :=
  (Language.parse xs).any fun t => objectReading root f t.cat

def intended (s o : Person) (noun : String) : Bool :=
  let f : Frame := ⟨.ordinary, some s, some o⟩
  let plan : Plan := .attach .object (.literal [noun]) (.verb "jol" ["pu'"] f)
  let expected := [noun, f.marker.getD "" ++ "jolpu'"]
  f.marker.isSome && plan.surfaces == [expected] &&
    readsAs expected "jol" f && (spoken expected).all (fun xs => xs.length == 1)

#guard people.all fun s => intended s thirdS "cha" && intended s thirdP "chaH"
#guard readsAs ["cha", "yIjol"] "jol" ⟨.imperative, some secondS, some thirdS⟩
#guard readsAs ["chaH", "tIjol"] "jol" ⟨.imperative, some secondS, some thirdP⟩
#guard (Language.parse ["chaH", "yIjol"]).isEmpty
#guard (Language.parse ["cha", "tIjol"]).isEmpty
#guard (Chart.parse markedGrammar ["chaH", "yIjol"]).any
  (objectReading "jol" ⟨.imperative, some secondS, some thirdP⟩)
#guard spoken ["cha", "yIjol"] == [["cha"], ["yIjol"]]
#guard spoken ["chaH", "yIjol"] == [["cha"], ["yIjol"]]
#guard spoken ["chaH", "tIjol"] == [["cha"], ["tIjol"]]

-- Independent control using legh, “see”.
#guard readsAs ["cha", "vIlegh"] "legh" ⟨.ordinary, some firstS, some thirdS⟩
#guard readsAs ["chaH", "vIlegh"] "legh" ⟨.ordinary, some firstS, some thirdP⟩
#guard readsAs ["cha", "wIlegh"] "legh" ⟨.ordinary, some firstP, some thirdS⟩
#guard readsAs ["chaH", "DIlegh"] "legh" ⟨.ordinary, some firstP, some thirdP⟩
#guard spoken ["cha", "vIlegh"] == spoken ["chaH", "vIlegh"]
#guard spoken ["cha", "wIlegh"] != spoken ["chaH", "DIlegh"]

-- Start with all distinct single-word noun spellings, including pronouns.
-- Group by sound before inspecting agreement. Keep all senses of each spelling.
def single (e : Entry) := e.root && !e.has "hyp" && !e.word.contains ' '
def noun (e : Entry) := single e && e.pos == "n"
def nouns := ((entries.filter noun).map (·.word)).eraseDups.mergeSort

def nounScan : List String × List (String × String) := Id.run do
  let mut seen : Std.HashMap String (List String) := {}
  let mut missed := []
  let mut pairs := []
  for word in nouns do
    let sounds := (morskanForms word).eraseDups
    if sounds.isEmpty then missed := word :: missed
    for sound in sounds do
      let prior := seen.getD sound []
      for other in prior do pairs := (other, word) :: pairs
      seen := seen.insert sound (word :: prior)
  return (missed.reverse, pairs.reverse.eraseDups)

def readings (word : String) : List Person :=
  (((lookup word).filter noun).flatMap fun e =>
    (categories {pre := "", root := e}).filterMap fun c =>
      match c with | .np n => some n.person | _ => none).eraseDups

def disjoint (pair : String × String) : Bool :=
  let a := readings pair.1
  let b := readings pair.2
  !a.isEmpty && !b.isEmpty && !a.any b.contains

#guard morskanForms "Qoy" == ["Hoy"] && morskanForms "QIH" == ["HI"]
#guard nouns.length == 2981 && nounScan.1.length == 13
#guard nounScan.2.length == 9
#guard nounScan.2.all fun (x,y) =>
  [x,y].all fun w => !(readings w).isEmpty && (readings w).all [thirdS,thirdP].contains
#guard nounScan.2.filter disjoint == [("cha", "chaH")]

-- Hold the other participant fixed. Does the ordinary verb prefix distinguish
-- a third-person singular participant from a third-person plural participant?
def distinguishesObjects (s : Person) := agreement s (some thirdS) != agreement s (some thirdP)
def distinguishesSubjects (o : Person) := agreement thirdS (some o) != agreement thirdP (some o)

theorem distinguishes_objects_iff (s : Person) :
    distinguishesObjects s = true ↔ s = firstP ∨ s = thirdP := by
  cases s <;> decide

theorem distinguishes_subjects_iff (o : Person) :
    distinguishesSubjects o = true ↔ o = secondS ∨ o = thirdS := by
  cases o <;> decide

theorem never_both (p : Person) :
    ¬(distinguishesObjects p = true ∧ distinguishesSubjects p = true) := by
  cases p <;> decide

-- Test the sound of each inflected verb, independently of the prefix proofs.
-- This tests forms, without assuming every noun makes sense with every verb.
def verbs := ((entries.filter fun e =>
  single e && e.pos == "v" && (e.has "t_c" || e.has "t")).map (·.word)).eraseDups

def verbSounds (s o : Person) (stem : String) :=
  (agreement s (some o)).toList.flatMap fun p => morskanForms (p ++ stem)

/-- All two-word pronunciations with the other participant supplied by the
prefix. The overt noun precedes the verb as object and follows it as subject. -/
def utterance (p : Person) (stem noun : String) (n : Person) (asSubject : Bool) :=
  let forms := if asSubject then verbSounds n p stem else verbSounds p n stem
  (morskanForms noun).flatMap fun w =>
    forms.map fun v => if asSubject then [v,w] else [w,v]

/-- For any fixed stem with pronounceable forms in both directions, some
direction has a genuine shared utterance. The witness cannot be an empty scan. -/
theorem shared_utterance (p : Person) (stem : String)
    (ho : verbSounds p thirdS stem ≠ []) (hs : verbSounds thirdS p stem ≠ []) :
    ∃ role words, words ∈ utterance p stem "cha" thirdS role ∧
                  words ∈ utterance p stem "chaH" thirdP role := by
  by_cases h : agreement p (some thirdS) = agreement p (some thirdP)
  · have eq : verbSounds p thirdS stem = verbSounds p thirdP stem := by
      simp only [verbSounds, h]
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ ho
    refine ⟨false, ["cha",v], ?_⟩
    simp [utterance, objects_merge.1, objects_merge.2, ← eq, hv]
  · have eq : agreement thirdS (some p) = agreement thirdP (some p) := by
      apply Decidable.byContradiction
      intro ne
      exact never_both p ⟨bne_iff_ne.mpr h, bne_iff_ne.mpr ne⟩
    have same : verbSounds thirdS p stem = verbSounds thirdP p stem := by
      simp only [verbSounds, eq]
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ hs
    refine ⟨true, [v,"cha"], ?_⟩
    simp [utterance, objects_merge.1, objects_merge.2, ← same, hv]

def checkStem (v : String) : Bool := people.all fun p =>
  let a := verbSounds p thirdS v
  let b := verbSounds p thirdP v
  let c := verbSounds thirdS p v
  let d := verbSounds thirdP p v
  [a,b,c,d].all (·.length == 1) &&
    ((a != b) == distinguishesObjects p) && ((c != d) == distinguishesSubjects p)

#guard verbs.length == 834
#guard verbs.all checkStem

-- Use the same verb in both directions. Check the two intended parses
-- explicitly, including which participant is overt and where it occurs.
def approach (s o : Person) (noun : String) (asSubject : Bool) : Tokens :=
  let verb := (agreement s (some o)).getD "" ++ "ghoS"
  if asSubject then [verb, noun] else [noun, verb]

def approaches (s o : Person) (noun : String) (asSubject : Bool) : Bool :=
  let f : Frame := ⟨.ordinary, some s, some o⟩
  let v := Plan.verb "ghoS" [] f
  let n := Plan.literal [noun]
  let plan := if asSubject then Plan.attach .subject v n else Plan.attach .object n v
  let expected := approach s o noun asSubject
  f.marker.isSome && plan.surfaces == [expected] &&
    (Language.parse expected).any fun t =>
      match t.cat with
      | .clause p => p.root == "ghoS" && p.frame == f &&
          if asSubject then p.subj.any (·.person == s) else p.obj.any (·.person == o)
      | _ => false

#guard people.all fun p =>
  approaches thirdS p "cha" true && approaches thirdP p "chaH" true &&
  approaches p thirdS "cha" false && approaches p thirdP "chaH" false
#guard spoken ["chaH", "DIghoS"] != spoken ["cha", "wIghoS"]
#guard spoken ["nughoS", "chaH"] == spoken ["nughoS", "cha"]
#guard spoken ["chaH", "DaghoS"] == spoken ["cha", "DaghoS"]
#guard spoken ["nIghoS", "chaH"] != spoken ["DughoS", "cha"]
#guard spoken ["lIghoS", "chaH"] == spoken ["lIghoS", "cha"]

def render : List (List String) → String
  | [[a], [b]] => a ++ " " ++ b
  | _ => "no unique reading"

end Morska

open Morska Klingon Klingon.Phonology Person

private def row (fields : List String) : IO Unit :=
  IO.println (String.join (fields.map fun s => s ++ String.mk (List.replicate (16 - s.length) ' '))).trim

def main : IO Unit := do
  IO.println s!"{nouns.length} noun spellings, {nouns.length - nounScan.1.length} pronounced, {nounScan.2.length} pairs"
  IO.println s!"No regular pronunciation: {String.intercalate ", " nounScan.1}"
  IO.println "\nWords           Sound           Agreement options"
  for (a,b) in nounScan.2 do
    row [a ++ " / " ++ b, String.intercalate ", " (morskanForms a),
         if disjoint (a,b) then "disjoint" else "overlap"]
  IO.println s!"\n{plurals.length} inherently plural entries × {pronouns.length} personal pronouns"
  for (n,p) in pairs do IO.println s!"{n} and {p} coincide"
  IO.println s!"{verbs.length} transitive verb stems checked in both directions"
  let persons := [(firstS, "I/me"), (firstP, "we/us"), (secondS, "you sg"),
                  (secondP, "you pl"), (thirdS, "3rd sg"), (thirdP, "they/them")]
  IO.println "\nBeam aboard"
  row ["Subject", "people", "torpedoes"]
  for (p,name) in persons do
    row [name, render (report p thirdP "chaH"), render (report p thirdS "cha")]
  IO.println "\n                Approaching them                Approached by them"
  row ["Participant", "people", "torpedoes", "people", "torpedoes"]
  for (p,name) in persons do
    row [name, render (spoken (approach p thirdP "chaH" false)),
         render (spoken (approach p thirdS "cha" false)),
         render (spoken (approach thirdP p "chaH" true)),
         render (spoken (approach thirdS p "cha" true))]
