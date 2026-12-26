import Klingon.Base

namespace Klingon

structure Entry where
  word : String
  pos : String
  tags : List String
  origin : String
  gloss : String
  deriving Repr, BEq

def Entry.has (e : Entry) (tag : String) := e.tags.contains tag

def loadEntry (line : String) : Option Entry := do
  let [word, label, origin, gloss] := line.splitOn "\t" | none
  let pos :: rest := label.splitOn ":" | none
  return ⟨word, pos, rest.flatMap (·.splitOn ","), origin, gloss⟩

def baseEntries := ((include_str "../data/lexicon.tsv").splitOn "\n").filterMap loadEntry

def additions := ((include_str "../data/additions.tsv").splitOn "\n").filterMap loadEntry

def entries := baseEntries ++ additions

abbrev Lexicon := Std.HashMap String (List Entry)

def indexEntries (es : List Entry) : Lexicon :=
  es.foldl (fun dict e => dict.insert e.word (e :: dict.getD e.word [])) {}

def dictionary := indexEntries entries

def lookup (word : String) : List Entry := dictionary.getD word []

def Entry.root (e : Entry) := !e.has "pref" && !e.has "suff" && e.pos != "sen"

def normalize (s : String) : String :=
  s.map fun c => if "’‘ʼ".toList.contains c then '\'' else c

/-- Keep comma pauses inside clauses. Hard stops delimit separate utterances. -/
def utterances (s : String) : List (List String) :=
  ((normalize s).split (fun c => ".!?;".toList.contains c)).filterMap fun line =>
    let parts := ((line.replace "," " , ").split (fun c => c.isWhitespace ||
      ":\"“”()".toList.contains c)).filter (· != "")
    if parts.isEmpty then none else some parts

/-- Single utterance API. Never fuse words across a sentence boundary. -/
def tokenize (s : String) : List String :=
  match utterances s with
  | [xs] => xs
  | _ => []

end Klingon
