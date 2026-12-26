import Klingon

open Klingon Klingon.Language

def personName : Person → String
  | .firstS => "1sg" | .firstP => "1pl" | .secondS => "2sg" | .secondP => "2pl"
  | .thirdS => "3sg" | .thirdP => "3pl"

def label (x : String) := (x.splitOn ".").getLast?.getD x

def nounName (n : Nom) := s!"NP {personName n.person} {n.role}".trim

def catName : Cat → String
  | .np n => nounName n
  | .address n => s!"address {nounName n}"
  | .conjoined n link => s!"{nounName n} {link}"
  | .toast o s => s!"toast {nounName o}, {nounName s}"
  | .clause p =>
    let subj := (p.frame.subj.map personName).getD "indef"
    let obj := (p.frame.obj.map personName).getD "none"
    s!"{label (reprStr p.mode)} S={subj} O={obj}"
  | .numeral n ord => s!"{if ord then "ordinal" else "cardinal"} {n}"
  | c => (reprStr c).replace "Klingon.Language.Cat." ""

def gloss (w : Word) :=
  let pieces := (if w.pre == "" then [] else [w.pre]) ++ [w.root.word] ++ w.vs ++ w.ns
  s!"{String.intercalate "-" pieces}  {w.root.gloss}"

def explain (pad : String) : Tree → String
  | .leaf c (.lexical w) => s!"{pad}{catName c}  {gloss w}"
  | .leaf c a => s!"{pad}{catName c}  {String.join a.tokens}"
  | .branch c rule l r =>
    s!"{pad}{label (reprStr rule)} → {catName c}\n{explain (pad ++ "  ") l}\n{explain (pad ++ "  ") r}"

def main (args : List String) : IO Unit := do
  let arg := args.headD ""
  let option := arg.startsWith "--"
  let line := Phonology.romanize (normalize (String.intercalate " " (if option then args.drop 1 else args)))
  if line.isEmpty then
    IO.println "lake env lean --run Main.lean -- [--all|--check|--meaning|--word|--lookup|--sounds|--template|--context|--morska|--orders] \"tlhIngan Hol Dajatlh'a'?\""
    return
  if arg == "--template" then
    IO.println (if checkTemplate line then "template" else "no schematic reading")
    return
  if arg == "--lookup" then
    let rows := lookup line
    for e in rows do IO.println s!"{e.origin}  {e.pos} {String.intercalate "," e.tags}  {e.gloss}"
    if rows.isEmpty then IO.println "No dictionary entry."
    return
  if arg == "--word" then
    let ws := (words line).filter fun w => !(categories w).isEmpty
    for w in ws do IO.println (gloss w)
    for c in numeric line do IO.println (catName c)
    if ws.isEmpty && (numeric line).isEmpty then IO.println "No lexical reading."
    return
  if arg == "--sounds" then
    for word in (utterances line).flatten.filter (· != ",") do
      let readings := Phonology.scan word
      if readings.isEmpty then IO.println s!"{word}  no regular syllabification"
      for ss in readings do
        IO.println s!"{word}  {Phonology.ipa ss}  {Phonology.toPiqad ss.flatten}"
        for w in (words word).filter (fun w => !(categories w).isEmpty) do
          IO.println s!"  {gloss w}   stress (zero-based) {Phonology.stress w ss}"
    return
  if arg == "--context" then
    let mut previous := []
    for xs in utterances line do
      let linked := previous.flatMap (fun t => replies t xs)
      let readings := turns xs ++ linked
      IO.println s!"{String.intercalate " " xs}  {readings.length} readings, {linked.length} linked to prior context"
      for e in expressions xs do IO.println s!"  {e.tags}  {e.gloss}"
      previous := readings
    return
  if arg == "--morska" then
    for xs in utterances line do
      let sounds := xs.map fun x => (Phonology.morskanForms x).headD x
      IO.println s!"{String.intercalate " " sounds}  sentence={(Chart.parse morskanGrammar xs).any Cat.complete}"
    return
  if arg == "--orders" then
    for xs in utterances line do
      let os := orders xs
      if os.isEmpty then IO.println "No command reading."
      for c in os do IO.println (catName c)
    return
  if option && !["--all", "--check", "--meaning"].contains arg then
    throw (IO.userError s!"Unknown option {arg}")
  for xs in utterances line do
    let surface := String.intercalate " " xs
    if arg == "--check" then
      IO.println s!"{surface}  {label (reprStr (classify xs))}"
      continue
    let readings := parse xs
    if readings.isEmpty then
      IO.println s!"{surface}  no complete parse ({label (reprStr (classify xs))})"
      for c in Chart.parse recognizer xs do IO.println s!"  {catName c}"
      continue
    IO.println s!"{surface}  ({readings.length} readings)"
    for t in (if option then readings else readings.take 3) do
      if arg == "--meaning" then IO.println (repr t.meaning)
      else IO.println (explain "" t)
    if !option && readings.length > 3 then IO.println "Use --all for every reading."
