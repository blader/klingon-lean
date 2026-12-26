import Klingon.Meaning
import Klingon.Usage
import Klingon.Pronunciation

namespace Klingon.Language
open Chart Person

/-- Nonliteral senses are annotations. They cannot feed the compositional parser. -/
def expressions (xs : Tokens) : List Entry :=
  entries.filter fun e =>
    e.pos == "sen" && (e.has "idiom" || e.has "prov" || e.has "archaic") &&
    utterances e.word == [xs]

theorem attested_only {xs : Tokens} {e : Entry} (h : e ∈ expressions xs) :
    e ∈ entries ∧ utterances e.word = [xs] ∧ e.root = false := by
  simp [expressions] at h
  rcases h with ⟨he,⟨hpos,_⟩,hs⟩
  exact ⟨he,hs,by simp [Entry.root,hpos]⟩

/-- In an order, recover candidates for the omitted imperative prefix.
Keep the actual surface apart from the hypothesized expansion. -/
def clippedLex (xs : Tokens) : List Cat := Id.run do
  let mut cs := recognizer.lex xs
  let [s] := xs | return cs
  for w in words s do
    if w.root.has "hyp" || w.root.pos != "v" || w.pre != "" || w.ns != [] then continue
    for f in frames do
      if f.voice != .imperative then continue
      if f.marker.isSome then
        if licensed f w.root w.vs then
          cs := .clause { frame := f, root := w.root.word, mode := .order,
                          aspect := w.vs.any verbSlots[6]!.contains } :: cs
  return cs

def order : Cat → Bool
  | .clause p => p.mode == .order
  | _ => false

def clippedGrammar : Grammar Cat := {recognizer with lex := clippedLex}

def orders (xs : Tokens) := (Chart.parse clippedGrammar xs).filter order

theorem order_iff (xs : Tokens) (c : Cat) :
    c ∈ orders xs ↔ Derives clippedGrammar xs c ∧ order c = true := by
  rw [orders,List.mem_filter,Chart.correct]

/-- Morskan copulas allow an unmarked nominal subject. Input is in
standard orthography so dialectal sound changes remain independent. -/
def morskanGrammar : Grammar Cat := {recognizer with
  join := fun a b =>
    match a,b with
    | .clause p, .np n =>
      if p.copula && n.role == "" then recognizer.join a (.np {n with role := "'e'"})
      else recognizer.join a b
    | _,_ => recognizer.join a b}

/-- A preceding utterance may supply the propositional object of the
following sentence. The stored reading must be licensed by the parser. -/
structure Turn where
  tokens : Tokens
  tree : Tree
  licensed : tree ∈ parse tokens

def turns (xs : Tokens) : List Turn := (parse xs).attach.map fun t => ⟨xs,t.val,t.property⟩

def replies (previous : Turn) (next : Tokens) : List Turn :=
  match next with
  | "'e'" :: _ | "net" :: _ =>
    (turns (previous.tokens ++ next)).filter fun reply =>
      match reply.tree with
      | .branch _ .sentenceObject (.branch _ .complementizer prior _) _ =>
        prior == previous.tree
      | _ => false
  | _ => []

theorem Turn.faithful (t : Turn) : WellFormed t.tree ∧ t.tree.tokens = t.tokens :=
  let h := (parse_correct _ _).mp t.licensed
  ⟨h.1,h.2.1⟩

end Klingon.Language
