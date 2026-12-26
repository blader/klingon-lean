import Klingon

/-!
Run with `lake env lean --run docs/Morska.lean` after `lake build`.

Both reports have explicit objects. The comparison is word by word under
the modeled Morskan sound changes. It leaves out stress, timing and context.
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
#guard plurals.all fun e => (nounCats {pre := "", root := e}) == [.np {person := thirdS}]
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

def render (s o : Person) (noun : String) : String :=
  match report s o noun with
  | [[n], [v]] => n ++ " " ++ v
  | _ => "no unique reading"

end Morska

open Morska Klingon Person

def main : IO Unit := do
  IO.println s!"{plurals.length} inherently plural entries × {pronouns.length} personal pronouns"
  for (n,p) in pairs do IO.println s!"{n} and {p} coincide"
  IO.println "\nSubject   People          Torpedoes"
  for (s, name) in [(firstS, "I     "), (firstP, "we    "), (secondS, "you sg"),
                    (secondP, "you pl"), (thirdS, "3rd sg"), (thirdP, "they  ")] do
    let a := render s thirdP "chaH"
    let b := render s thirdS "cha"
    IO.println s!"{name}    {a}{String.mk (List.replicate (16 - a.length) ' ')}{b}"
