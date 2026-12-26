import Klingon

open Klingon Language

def main : IO Unit := do
  let lines := ((← IO.FS.readFile "data/examples.txt").splitOn "\n").filter (· != "")
  let mut strict := 0
  let mut phrases := 0
  let mut marked := 0
  for line in lines do
    let xs := (utterances line).map classify
    if xs.isEmpty || xs.contains .unknown then IO.println line
    else if xs.contains .marked then marked := marked + 1
    else if xs.contains .phrase then phrases := phrases + 1
    else strict := strict + 1
  IO.println s!"{lines.length} records, {strict} sentences, {phrases} phrases, {marked} marked, {lines.length - strict - phrases - marked} unresolved"
