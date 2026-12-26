import Klingon.Lexicon
import Klingon.Segmentation

namespace Klingon
open Person

def people := [firstS, firstP, secondS, secondP, thirdS, thirdP]

def Person.plural : Person → Bool
  | firstP | secondP | thirdP => true
  | _ => false

def personal : List (String × Person) :=
  [("jIH",firstS), ("maH",firstP), ("SoH",secondS), ("tlhIH",secondP),
   ("ghaH",thirdS), ("'oH",thirdS), ("chaH",thirdP), ("bIH",thirdP)]

inductive Voice where
  | ordinary | imperative | indefinite
  deriving Repr, DecidableEq, BEq

structure Frame where
  voice : Voice
  subj : Option Person
  obj : Option Person
  deriving Repr, DecidableEq, BEq

def command : Person → Option Person → Option String
  | secondS, none => some "yI"
  | secondP, none => some "pe"
  | secondS, some firstS | secondP, some firstS => some "HI"
  | secondS, some firstP | secondP, some firstP => some "gho"
  | secondS, some thirdS | secondP, some thirdS => some "yI"
  | secondS, some thirdP | secondP, some thirdP => some "tI"
  | _, _ => none

def impersonal : Option Person → String
  | none | some thirdS => ""
  | some firstS => "vI" | some firstP => "wI"
  | some secondS => "Da" | some secondP => "bo"
  | some thirdP => "lu"

def Frame.marker : Frame → Option String
  | ⟨.ordinary, some s, o⟩ => agreement s o
  | ⟨.imperative, some s, o⟩ => command s o
  | ⟨.indefinite, none, o⟩ => some (impersonal o)
  | _ => none

/-- KGT pp. 140–141. Some younger speakers also use yI- where the
standard imperative prefix is tI-. Only the marked recognizer opts in. -/
def Frame.permits (f : Frame) (p : String) (younger : Bool) : Bool :=
  f.marker == some p || (younger && p == "yI" && f.marker == some "tI")

private theorem tI_iff (f : Frame) :
    f.marker = some "tI" ↔ f.voice = .imperative ∧
      (f.subj = some secondS ∨ f.subj = some secondP) ∧ f.obj = some thirdP := by
  obtain ⟨v,s,o⟩ := f
  cases s with
  | none => cases v <;> cases o with
    | none => decide
    | some b => cases b <;> decide
  | some a =>
    cases o with
    | none => cases v <;> cases a <;> decide
    | some b => cases v <;> cases a <;> cases b <;> decide

theorem younger_difference (f : Frame) (p : String) :
    (f.permits p true = true ∧ f.permits p false = false) ↔
    p = "yI" ∧ f.voice = .imperative ∧
    (f.subj = some secondS ∨ f.subj = some secondP) ∧ f.obj = some thirdP := by
  rw [← tI_iff]
  simp only [Frame.permits, Bool.true_and, Bool.false_and, Bool.or_false,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨h,ne⟩
    exact h.resolve_left ne
  · rintro ⟨rfl,h⟩
    exact ⟨.inr ⟨rfl,h⟩,by simp [h]⟩

/-- With a singular third-person object, both usages allow exactly the
same prefixes, regardless of the number of people being addressed. -/
theorem singular_object (f : Frame) (p : String) (h : f.obj = some thirdS) :
    f.permits p true = f.permits p false := by
  have ht : f.marker ≠ some "tI" := by
    intro eq
    have ho := ((tI_iff f).mp eq).2.2
    simp [h] at ho
  simp [Frame.permits, ht]

def frames : List Frame :=
  (none :: people.map some).flatMap fun o =>
    ⟨.indefinite, none, o⟩ :: people.flatMap fun s =>
      [⟨.ordinary, some s, o⟩, ⟨.imperative, some s, o⟩]

def markers := (frames.filterMap Frame.marker).eraseDups

def nounSlots : List (List String) :=
  [["'a'", "Hom", "oy"], ["pu'", "Du'", "mey"], ["qoq", "Hey", "na'"],
   ["wIj", "wI'", "maj", "ma'", "lIj", "lI'", "raj", "ra'", "Daj", "chaj", "vam", "vetlh"],
   ["Daq", "vo'", "mo'", "vaD", "'e'"]]

def verbSlots : List (List String) :=
  [["'egh", "chuq"], ["nIS", "qang", "rup", "beH", "vIp"], ["choH", "qa'"],
   ["moH"], ["lu'", "laH"], ["chu'", "bej", "law'", "ba'"], ["pu'", "ta'", "taH", "lI'"],
   ["neS"], ["DI'", "chugh", "pa'", "vIS", "mo'", "bogh", "meH", "'a'", "jaj", "wI'", "ghach"]]

def rovers := ["be'", "Qo'", "Ha'", "qu'"]
def nonstandard := ["luH", "la'"]
def nounSuffixes := nounSlots.flatten
def verbSuffixes := verbSlots.flatten ++ rovers
def slot (slots : List (List String)) (x : String) :=
  slots.findIdx (·.contains x) + 1

def ordered (slots : List (List String)) (xs : List String) : Bool :=
  xs.all slots.flatten.contains &&
  decide (xs.Pairwise (fun a b => slot slots a < slot slots b))

theorem strict_slots {slots : List (List String)} {xs : List String}
    (h : ordered slots xs = true) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (lt : i < j) : slot slots xs[i] < slot slots xs[j] := by
  have h' := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2
  exact List.pairwise_iff_getElem.mp h' i j hi hj lt

def validVerb (xs : List String) : Bool :=
  let fixed := xs.filter (!rovers.contains ·)
  ordered verbSlots fixed &&
  (!xs.contains "jaj" || !xs.any ["pu'", "ta'", "lI'"].contains) &&
  (!xs.contains "Ha'" || (xs.head? == some "Ha'" && xs.count "Ha'" == 1)) &&
  (!xs.contains "Qo'" || ((xs.dropWhile (· != "Qo'")).drop 1).all (verbSlots[8]!.contains ·)) &&
  (!xs.contains "vIS" || xs.contains "taH") &&
  (xs.getLast? != some "ghach" || xs.length > 1) &&
  -- No rover follows a type 9 suffix.
  (fixed.all (!verbSlots[8]!.contains ·) || fixed.getLast? == xs.getLast?)

theorem while_continuous (xs : List String) (h : validVerb xs = true)
    (hw : "vIS" ∈ xs) : "taH" ∈ xs := by
  simp [validVerb, hw] at h
  exact h.1.1.2

-- The database labels chuD (a fellow group member) with an unqualified noun tag.
def speaking (e : Entry) := e.has "being" || e.has "name" || ["chuD","Dep","latlh","vay'","Hoch"].contains e.word || e.has "epithet"

/-- TKD 3.3.5: these are locative already and never take -Daq. The second pa' is
"there". The first is "room", which does take it. -/
def locative (e : Entry) := ["naDev", "Dat"].contains e.word || (e.word == "pa'" && e.has "2")

def validNoun (e : Entry) (xs : List String) : Bool :=
  ordered nounSlots xs &&
  (!xs.contains "Daq" || !locative e) &&
  (!xs.contains "pu'" || speaking e) &&
  (!xs.contains "Du'" || e.has "body" || e.word == "latlh") &&
  (!(xs.any ["wI'", "ma'", "lI'", "ra'"].contains) || speaking e) &&
  (!(e.has "plural" || e.has "inhpl") || !xs.any nounSlots[1]!.contains)

theorem body_plural (e : Entry) (xs : List String)
    (h : validNoun e xs = true) (hd : "Du'" ∈ xs) : e.has "body" = true ∨ e.word = "latlh" := by
  simp [validNoun, hd] at h
  exact h.1.1.2

/-- A verb that can describe a noun. The source tags HoQ as plain intransitive,
but HolQeD 12:3 says it goes wherever quv does and gives Duy HoQ. -/
def quality (e : Entry) := e.has "is" || (e.pos == "v" && e.word == "HoQ")

def transitive (e : Entry) := !(e.has "i" || e.has "i_c" || quality e)

/-- HolQeD 7:4 and KGT p. 157: the subjects are the things that match or collide. -/
def collective := ["nga'chuq", "nIb", "rap", "paw'"]

/-- -be' may not mean "don't", but it may negate what the listener is to bring about,
as in HIleghbe'moH, "make me not see" (Saarbrücken qepHom'a' 2017). -/
def commandable (xs : List String) : Bool :=
  !xs.contains "be'" || (xs.reverse.takeWhile (· != "be'")).contains "moH"

def licensed (f : Frame) (e : Entry) (xs : List String) : Bool :=
  (!collective.contains e.word || f.subj.any Person.plural || xs.contains "moH" || xs.contains "lu'") &&
  (xs.contains "lu'" == (f.voice == .indefinite)) &&
  -- A state is commanded as a change, with -moH (KGT p. 117) or -choH (KGT p. 20).
  -- yItaD, "don't move", is an idiom (KGT p. 117).
  (f.voice != .imperative || (commandable xs && !xs.any verbSlots[8]!.contains &&
    (!quality e || xs.contains "moH" || xs.contains "choH" || e.word == "taD"))) &&
  (e.word != "ghuS" || !xs.contains "rup") && -- TKD 4.2.2
  (!xs.contains "chuq" || (f.subj.any Person.plural && f.obj.isNone) ||
    (xs.contains "moH" && f.obj.any Person.plural)) &&
  (!xs.contains "'egh" || f.obj.isNone) &&
  (f.obj.isNone || transitive e || xs.contains "moH")

theorem reciprocal (f : Frame) (e : Entry) (xs : List String)
    (h : licensed f e xs = true) (hc : "chuq" ∈ xs) (plain : "moH" ∉ xs) :
    f.subj.any Person.plural = true ∧ f.obj = none := by
  simp [licensed, hc, plain] at h
  exact h.1.1.2

def cuts (s : String) : List (String × String) :=
  (List.range s.length).map fun i => (s.take (i+1), s.drop (i+1))

structure Word where
  pre : String
  root : Entry
  vs : List String := []
  ns : List String := []
  deriving Repr, BEq

def Word.spell (w : Word) : String :=
  w.pre ++ w.root.word ++ String.join w.vs ++ String.join w.ns

def Word.nominalized (w : Word) := w.vs.any ["wI'", "ghach"].contains

/-- Nouns that locate one thing relative to another. The second tlhop is a public area. -/
def area (e : Entry) := e.pos == "n" && !e.has "2" &&
  ["Dung", "bIng", "retlh", "tlhop", "'em", "joj"].contains e.word

/-- Outside standard speech: -mey on a body part is poetic (TKD 3.3.2), and
"my behind-area" for "behind me" belongs to the Sakrej region (KGT p. 24). -/
def Word.unusual (w : Word) : Bool :=
  (w.root.has "body" && w.ns.contains "mey") ||
  (area w.root && w.ns.any ["wIj","wI'","maj","ma'","lIj","lI'","raj","ra'","Daj","chaj"].contains)

private def verbWords (p : String) (e : Entry) (tail : String) : List Word := Id.run do
  let mut result := []
  for (v,n) in (("",tail) :: cuts tail) do
    if n != "" && p != "" then continue
    for vs in segment verbSuffixes v do
      if !validVerb vs then continue
      let derived := vs.any ["wI'", "ghach"].contains
      if derived && p != "" then continue
      if !derived && n != "" && !quality e then continue
      for ns in segment nounSuffixes n do
        if derived then
          if !ordered nounSlots ns || ns.contains "Du'" then continue
          if vs.contains "ghach" && ns.contains "pu'" then continue
        else if ns != [] && !(ns.length == 1 && ns.all nounSlots[4]!.contains) then continue
        result := {pre := p, root := e, vs, ns} :: result
  return result

def words (s : String) : List Word := Id.run do
  let mut out := []
  for p in markers do
    if !s.startsWith p then continue
    for (stem, tail) in cuts (s.drop p.length) do
      if p != "" && stem.contains ' ' then continue
      for e in lookup stem do
        if !e.root then continue
        if e.pos == "v" || (e.has "pro" && (personal.lookup stem).isSome && p == "") then
          out := verbWords p e tail ++ out
        if p != "" then continue
        if e.pos == "n" || e.has "epithet" || (e.pos == "ques" && ["nuq", "'Iv"].contains stem) then
          for ns in segment nounSuffixes tail do
            if validNoun e ns then out := {pre := "", root := e, ns} :: out
        else if e.pos != "v" && tail == "" then
          out := {pre := "", root := e} :: out
  return out.eraseDups

end Klingon
