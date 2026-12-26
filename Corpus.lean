import Klingon

open Klingon Klingon.Language

private def assess (line : String) : Reading :=
  let results := (utterances line).map classify
  if results.isEmpty || results.contains .unknown then .unknown
  else if results.contains .marked then .marked
  else if results.contains .phrase then .phrase
  else .sentence

def main : IO Unit := do
  let roots := entries.filter (·.root)
  let missing := roots.filter fun e =>
    !(words e.word).any (fun w => w.root == e && w.spell == e.word && !(categories w).isEmpty)
  IO.println s!"{roots.length - missing.length}/{roots.length} lexical entries analyzed under their own sense"
  for e in missing do IO.println s!"no lexical analysis  {e.word}"
  let isolated := roots.filter (!·.word.contains ' ')
  let irregular := isolated.filter fun e => (Phonology.scan e.word).isEmpty
  IO.println s!"{isolated.length - irregular.length}/{isolated.length} single-token entries with regular syllabification"
  IO.println s!"Irregular or punctuated entries  {irregular.map (·.word)}"
  let examples := entries.filter (·.pos == "sen")
  let mut results := []
  let mut holes := 0
  let mut plainSentences := 0
  let mut filled := 0
  for e in examples do
    let result := assess e.word
    results := result :: results
    let hole := e.has "tmpl" || (e.word.splitOn "...").length > 1 ||
      (utterances e.word).flatten.contains "X"
    if hole then holes := holes + 1
    if !hole && result == .sentence then plainSentences := plainSentences + 1
    let template := result == .unknown && checkTemplate e.word
    if template then filled := filled + 1
    if result != .sentence then
      IO.println s!"{e.origin}\t{if hole then "template/ellipsis" else "other"}\t{if template then "template" else reprStr result}\t{e.word}"
  for k in [Reading.sentence, .phrase, .marked, .unknown] do
    IO.println s!"{repr k}  {(results.filter (· == k)).length}/{examples.length}"
  IO.println s!"{holes} records tagged as templates or containing placeholders/ellipsis, included in total"
  IO.println s!"{plainSentences}/{examples.length - holes} records without template/ellipsis markers accepted as sentences"
  IO.println s!"{filled} of the unknowns recognized by the separate template grammar"
  if !missing.isEmpty then throw (IO.userError "Lexicon coverage regression")
