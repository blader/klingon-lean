import Klingon.Chart
import Klingon.Morphology

namespace Klingon.Language
open Person Chart

structure Nom where
  person : Person
  role : String := ""
  wh : Bool := false
  pluralSuffix : Bool := false
  deriving Repr, DecidableEq, BEq

def Nom.argument (n : Nom) := n.role == "" || n.role == "'e'"

inductive Mode where
  | statement | question | wish | dependent | purpose | relative | order
  deriving Repr, DecidableEq, BEq

def Mode.free : Mode → Bool
  | .statement | .question | .wish | .order => true
  | _ => false

def modeOf (w : Word) (f : Frame) : Mode :=
  if f.voice == .imperative then .order else
  match w.vs.getLast? with
  | some "'a'" => .question
  | some "jaj" => .wish
  | some "meH" => .purpose
  | some "bogh" => .relative
  | some "DI'" | some "chugh" | some "pa'" | some "vIS" | some "mo'" => .dependent
  | _ => .statement

/-- A finite predicate also describes the arguments that may still be made overt. -/
structure Pred where
  frame : Frame
  root : String
  mode : Mode
  aspect : Bool := false
  conditional : Bool := false
  copula : Bool := false
  obj : Option Nom := none
  subj : Option Nom := none
  saturated : Bool := false
  deriving Repr, DecidableEq, BEq

def Pred.closed (p : Pred) := {p with saturated := true}

def Pred.bare (p : Pred) := !p.saturated && p.obj.isNone && p.subj.isNone

def Pred.speech (p : Pred) := ["jatlh", "ja'", "jang", "ghel", "tlhob"].contains p.root

def Pred.takes (p : Pred) (n : Nom) : Bool :=
  p.bare && !(p.mode == .question && n.wh) && (p.mode == .relative || n.argument || (p.copula && n.role == "Daq")) &&
  (p.copula || p.frame.obj == some n.person)

def Pred.subjectOK (p : Pred) (n : Nom) : Bool :=
  !p.saturated && p.subj.isNone && !(p.mode == .question && n.wh) && p.frame.subj == some n.person &&
  (if p.copula then n.role == "'e'" else p.mode == .relative || n.argument)

structure Scale where
  stem : String
  suffixes : List String
  deriving DecidableEq, Repr, BEq

def Scale.matches (x y : Scale) : Bool :=
  x.suffixes == y.suffixes &&
  ((x.stem == "law'" && y.stem == "puS") ||
    (["law'","puS"].contains x.stem &&
      (x.stem == y.stem || ["nIb","rap","pIm"].contains y.stem)))

inductive Cat where
  | np (n : Nom)
  | clause (p : Pred)
  | modifier (stem role : String)
  | adverb | finalAdv | focus | interjection | whAdverb | whCopula
  | pause | paused (p : Pred) | address (n : Nom)
  | coordinate | tagQuestion | accomplished | both | paired (p : Pred) | discourse (mode : Mode)
  | numeral (value : Nat) (ordinal : Bool)
  | timeUnit | countQuestion | interval | relativeTime | day | days | spanEnd
  | direction | distance | properName | follow | nextEvent (p : Pred)
  | minBound | maxBound | minDay | maxDay
  | nounLink (word : String) | sentenceLink (word : String)
  | connected (mode : Mode)
  | conjoined (lastArg : Nom) (link : String)
  | complement (indefinite : Bool) | previous (indefinite : Bool)
  | scale (scale : Scale) | degree (stem : String) (scale : Scale)
  | comparison (stem : String) (scale : Scale)
  | toast (obj subj : Nom)
  deriving Repr, DecidableEq, BEq

def Cat.complete : Cat → Bool
  | .clause p => p.mode.free
  | .interjection => true
  | .discourse m => m.free
  | _ => false

def nounRole (w : Word) := (w.ns.find? nounSlots[4]!.contains).getD ""

def nounCats (w : Word) : List Cat :=
  let e := w.root
  let role := nounRole w
  let persons :=
    if let some p := personal.lookup e.word then
      if e.has "pro" then [p] else [thirdS, thirdP]
    else if e.has "plural" || w.ns.any nounSlots[1]!.contains then [thirdP]
    else if e.has "inhpl" || e.has "name" || e.pos == "ques" then [thirdS]
    else [thirdS, thirdP] -- unmarked number
  persons.map fun p => .np ⟨p,role,e.pos == "ques",w.ns.any nounSlots[1]!.contains⟩

def verbCats (w : Word) (younger := false) : List Cat := Id.run do
  let e := w.root
  let mut cs := []
  if w.pre == "" && e.has "is" && w.vs.all ["be'", "qu'", "Ha'"].contains then
    cs := .modifier e.word (nounRole w) :: cs
  if w.ns != [] then return cs
  for f in frames do
    if f.permits w.pre younger && licensed f e w.vs then
      cs := .clause {frame := f, root := e.word, mode := modeOf w f,
                      aspect := w.vs.any verbSlots[6]!.contains, conditional := w.vs.contains "chugh"} :: cs
  return cs

def categories (w : Word) : List Cat := Id.run do
  let e := w.root
  let s := e.word
  if w.nominalized then return nounCats w
  if e.pos == "v" then
    let mut v := verbCats w
    if w.spell == "qar'a'" then v := .tagQuestion :: v
    if w.spell == "rIntaH" then v := .accomplished :: v
    if w.pre == "" && w.ns == [] && ["law'", "puS", "nIb", "rap", "pIm"].contains s &&
        w.vs.all ["be'", "law'", "bej", "ba'", "chu'", "qu'"].contains then
      return .scale ⟨s,w.vs⟩ :: v
    return v
  if e.has "pro" && ["'e'", "net"].contains s then
    return if w.ns == [] then [.complement (s == "net")] else []
  if e.pos == "n" || e.has "epithet" || ["nuq", "'Iv"].contains s then
    let mut cs := if w.vs == [] then nounCats w else []
    if e.has "epithet" && w.ns.isEmpty then cs := .interjection :: cs
    if ["jaj", "po", "ram", "pem", "DIS", "jar", "Hogh", "rep", "tup"].contains s &&
       w.ns.any ["vam", "vetlh"].contains then cs := .adverb :: cs
    if ["'uj","qelI'qam","loghqam","Daq"].contains s && (w.ns == [] || w.ns == ["mey"]) then
      cs := .distance :: cs
    if w.ns != [] then return cs
    if e.pos == "ques" then cs := .whCopula :: cs
    if e.has "pro" then
      if let some p := personal.lookup s then
        let f : Frame := ⟨.ordinary, some p, none⟩
        if !w.vs.any ["lu'", "'egh", "chuq"].contains then
          cs := .clause {frame := f, root := s, mode := modeOf w f, copula := true, conditional := w.vs.contains "chugh"} :: cs
    if ["chan","'ev","tIng"].contains s then cs := .direction :: cs
    if e.has "name" then cs := .properName :: cs
    if ["ret", "pIq"].contains s then cs := .relativeTime :: cs
    if ["tup","rep","lup","Hogh","DIS","jar","jaj","poH"].contains s then cs := .interval :: cs
    if ["DaSjaj","povjaj","ghItlhjaj","loghjaj","buqjaj","ghInjaj","lojmItjaj","jaj wa'"].contains s then
      cs := .day :: .adverb :: cs
    if s == "qubbID" then cs := .spanEnd :: cs
    if s == "rav" then cs := .minBound :: cs
    if s == "'aqroS" then cs := .maxBound :: cs
    if ["naDev","vogh", "'opleS", "'opHu'", "pa'", "Dat", "DaHjaj", "wa'Hu'", "wa'leS", "vaj", "ramvam",
        "jajvam", "po", "ram", "pem", "Hochlogh"].contains s then cs := .adverb :: cs
    if ["Hu'", "leS", "ben", "nem", "wen", "waQ", "rep", "tup", "jaj", "DIS", "jar", "Hogh"].contains s then cs := .timeUnit :: cs
    if ["Qapla'", "quv", "petaQ", "taHqeq", "toDSaH", "yIntagh"].contains s then
      cs := .interjection :: cs
    return cs
  if e.pos == "conj" then
    if s == "je" then return [.nounLink s, .focus, .both]
    if ["joq", "ghap"].contains s then return [.nounLink s]
    return [.sentenceLink s]
  if e.pos == "adv" then
    if ["vaj","ghIq"].contains s then return [.adverb,.follow]
    if s == "jay'" then return [.finalAdv]
    if ["neH","neHHa'"].contains s then return [.focus]
    return [.adverb]
  if e.pos == "ques" then return [if s == "'ar" then .countQuestion else .whAdverb]
  if e.pos == "excl" then return [.interjection]
  return []

def digits : List (String × Nat) :=
  [("pagh",0),("wa'",1),("cha'",2),("wej",3),("loS",4),("vagh",5),
   ("jav",6),("Soch",7),("chorgh",8),("Hut",9)]

def powers : List (String × Nat) :=
  [("",1),("maH",10),("vatlh",100),("SaD",1000),("SanID",1000),("netlh",10000),
   ("bIp",100000),("'uy'",1000000),("Saghan",1000000000)]

def factors : List (String × Nat) :=
  powers.flatMap fun (x,m) => powers.filterMap fun (y,n) =>
    if y == "" || (m > 1 && n > m) then some (x++y,m*n) else none

def numeric (s : String) : List Cat := Id.run do
  let mut cs := []
  if let some n := s.toNat? then
    return [.numeral n false,.np ⟨thirdS,"",false,false⟩]
  if s.contains '-' then
    let values := (s.splitOn "-DoD-").map (·.splitOn "-")
    if values.length ≤ 2 && values.all (fun group =>
        !group.isEmpty && group.all (fun d => (digits.lookup d).isSome)) then
      return [.coordinate]
  for (d,k) in digits do
    if !s.startsWith d then continue
    for ending in ["", "DIch", "logh", "Hu'", "leS", "ben", "nem", "wen", "waQ"] do
      if !s.endsWith ending then continue
      let stem := s.dropRight ending.length
      if !stem.startsWith d then continue
      if let some m := factors.lookup (stem.drop d.length) then
        if k == 0 && m != 1 then continue
        if ending == "" || ending == "DIch" then
          cs := .numeral (k*m) (ending != "") :: cs
        else cs := .adverb :: cs
  return cs

inductive Rule where
  | object | subject | relativeObject | relativeSubject | possess | adjective
  | nounConjunction | listEnd | listMember | sentenceConjunction | connect
  | adverbial | oblique | topic | focus | subordinateBefore | subordinateAfter
  | purpose | nounPurpose | complementizer | sentenceObject | want | quotation
  | quantity | ordinal | count | numberSum | time | comparative | standard | contrast
  | exclamation | toastArgs | toastWish | toastSubject | recipient | pronounQuestion
  | bearing | questionTag | absoluteCompletion | pause | sequence | vocative | discourseLink
  deriving Repr, DecidableEq, BEq

abbrev Productions := List (Rule × Cat)

/-- A marked head disambiguates the two possible readings of an OVS relative. -/
def project (r : Rule) (p : Pred) : Productions := Id.run do
  let mut out := [(r, Cat.clause p)]
  if p.mode != .relative then return out
  if let some n := p.obj then
    if !p.subj.any (·.role != "") then out := (.relativeObject, .np n) :: out
  if let some n := p.subj then
    if !p.obj.any (·.role != "") then out := (.relativeSubject, .np n) :: out
  return out

def joinedPerson (a b : Person) : Person :=
  if [firstS, firstP].contains a || [firstS, firstP].contains b then firstP
  else if [secondS, secondP].contains a || [secondS, secondP].contains b then secondP
  else thirdP

def combineClauses (a b : Pred) : Productions := Id.run do
  let mut out := []
  if a.mode == .dependent then out := (.subordinateBefore, Cat.clause b.closed) :: out
  if b.mode == .dependent then out := (.subordinateAfter, .clause a.closed) :: out
  if a.mode == .purpose then out := (.purpose, .clause b.closed) :: out
  if a.mode.free && b.root == "neH" && b.obj.isNone && b.frame.obj == some thirdS && !b.aspect then
    out := (.want, .clause b.closed) :: out
  if a.mode.free && b.mode.free then
    if a.speech then out := (.quotation, .clause a.closed) :: out
    if b.speech then out := (.quotation, .clause b.closed) :: out
  return out

/-- Prefix trick: an overt third-person theme and a first/second-person beneficiary. -/
def recipientOK (n : Nom) (p : Pred) :=
  p.bare && n.argument && [thirdS, thirdP].contains n.person &&
  p.frame.obj.any [firstS,firstP,secondS,secondP].contains &&
  ["nob", "jatlh", "ja'", "'ang", "ngeH", "ghItlh", "je'", "qem", "lab", "tlhob",
   "ghojmoH", "much", "chup", "lan", "Del", "chaw'"].contains p.root

def questionPred : Pred :=
  {frame := ⟨.ordinary, some thirdS, none⟩, root := "nuq/'Iv", mode := .question,
   copula := true, saturated := true}

def nextPlace (n : Nat) := (List.range n.repr.length).foldl (fun acc _ => acc * 10) 1

def combine (l r : Cat) : Productions := Id.run do
  match l, r with
  | .properName, .clause p =>
    if p.frame.subj.any [secondS,secondP].contains || p.frame.obj.any [secondS,secondP].contains then return [(.vocative,.clause p.closed)]
  | .np n, .direction =>
    if n.role == "" then return [(.oblique,.adverb)]
  | .numeral _ false, .distance => return [(.quantity,.adverb)]
  | .follow, .clause p =>
    if p.mode.free then return [(.adverbial,.nextEvent p)]
  | .clause p, .nextEvent q =>
    if p.mode.free then return [(.sequence,.clause q.closed)]
  | .adverb, .complement ind => return [(.adverbial,.complement ind)]
  | .address n, .np m =>
    if !n.argument && !m.argument then return [(.oblique,.adverb)]
  | .np n, .clause p =>
    let mut out := []
    if p.takes n then out := project .object {p with obj := some n}
    if p.speech && p.frame.obj.isNone && n.argument then
      out := (.quotation,.clause p.closed) :: out
    if recipientOK n p then out := project .recipient {p with obj := some n} ++ out
    if n.role == "Daq" && p.bare && p.frame.obj == some n.person &&
       ["ghoS", "jaH", "leng", "paw", "chegh", "bav"].contains p.root then
      out := project .object {p with obj := some n} ++ out
    if p.mode == .wish && p.bare && p.subjectOK n then
      out := (.toastSubject, .clause {p.closed with subj := some n}) :: out
    if n.role == "'e'" then out := (.topic, .clause p.closed) :: out
    if !n.argument then out := (.oblique, .clause p.closed) :: out
    return out
  | .np n, .whCopula | .whCopula, .np n =>
    if n.argument then return [(.pronounQuestion, .clause questionPred)]
  | .whAdverb, .clause p =>
    if p.mode != .question then return project .adverbial p.closed
  | .clause p, .tagQuestion =>
    if p.mode == .statement then return [(.questionTag, .clause {p.closed with mode := .question})]
  | .clause p, .accomplished =>
    if p.mode == .statement then return [(.absoluteCompletion, .clause p.closed)]
  | .clause p, .pause => return [(.pause, .paused p), (.pause, .clause p.closed)]
  | .np n, .pause => return [(.pause, .address n)]
  | .address n, .clause p =>
    if n.argument then return [(.vocative, .clause p.closed)]
  | .paused p, .np n =>
    if p.mode.free && n.argument then return [(.vocative, .clause p.closed)]
  | .paused a, .clause b =>
    if a.mode.free && b.mode.free then return [(.sequence, .clause b.closed)]
  | .clause p, .np n =>
    if p.mode == .purpose then return [(.nounPurpose, .np n)]
    if p.subjectOK n then return project .subject {p with subj := some n}
  | .clause a, .clause b => return combineClauses a b
  | .np a, .np b =>
    let mut out := []
    if a.role == "" then out := [(.possess, Cat.np b)]
    if a.argument && b.argument then out := (.toastArgs, .toast a b) :: out
    return out
  | .toast o s, .clause p =>
    if p.mode == .wish && p.takes o && p.subjectOK s then
      return [(.toastWish, .clause {p.closed with obj := some o, subj := some s})]
  | .np a, .modifier _ role =>
    if a.role == "" then return [(.adjective, .np {a with role})]
  | .np a, .nounLink link => return [(.listEnd, .conjoined a link)]
  | .np a, .conjoined b link =>
    if a.role == b.role then
      let n := {b with person := joinedPerson a.person b.person}
      let out := [(Rule.nounConjunction, Cat.np n), (.listMember, .conjoined n link)]
      return if link == "je" then out else (.nounConjunction, .np b) :: out
  | .sentenceLink _, .clause p =>
    return [(.connect, .connected p.mode), (.discourseLink, .discourse p.mode)]
  | .interjection, .pause => return [(.pause, .interjection)]
  | .adverb, .pause => return [(.pause, .adverb)]
  | .clause p, .connected m =>
    if p.mode == m || (p.mode.free && m.free) then return project .sentenceConjunction p.closed
  | .adverb, .clause p => return project .adverbial p.closed
  | .np n, .focus => return [(.focus, .np n)]
  | .clause p, .both => return [(.listEnd, .paired p)]
  | .clause p, .paired q =>
    if p.mode.free && q.mode.free then return [(.sentenceConjunction, .clause p.closed)]
  | .clause p, .focus => return [(.focus, .clause p)]
  | .clause p, .finalAdv => return [(.focus, .clause p.closed)]
  | .clause p, .complement ind =>
    if p.mode.free then return [(.complementizer, .previous ind)]
  | .previous ind, .clause p =>
    if p.obj.isNone && p.frame.obj == some thirdS && !p.aspect && !["neH","Da"].contains p.root &&
       (!ind || (p.frame.subj == some thirdS && p.subj.isNone)) then
      return [(.sentenceObject, .clause p.closed)]
  | .numeral k false, .np n =>
    if n.person == (if k == 1 then thirdS else thirdP) then return [(.quantity, .np n)]
  | .np n, .numeral _ true => return [(.ordinal, .np n)]
  | .np n, .coordinate => return [(.bearing, .np n)]
  | .np n, .countQuestion =>
    if !n.pluralSuffix then return [(.count, .np {n with wh := true})]
  | .numeral a false, .numeral b ord =>
    if b > 0 && a ≥ 10 && b < a && (a % nextPlace b) == 0 then return [(.numberSum, .numeral (a+b) ord)]
  | .interval, .relativeTime => return [(.time, .relativeTime)]
  | .numeral _ false, .relativeTime => return [(.time, .adverb)]
  | .minBound, .day => return [(.time, .minDay)]
  | .maxBound, .day => return [(.time, .maxDay)]
  | .minDay, .maxDay => return [(.time, .adverb)]
  | .day, .day => return [(.time, .days)]
  | .days, .nounLink "je" => return [(.time, .days)]
  | .days, .spanEnd => return [(.time, .adverb)]
  | .numeral _ false, .timeUnit => return [(.time, .adverb)]
  | .modifier s "", .scale more => return [(.comparative, .degree s more)]
  | .np n, .degree stem more =>
    if n.argument then return [(.standard, .comparison stem more)]
  | .comparison a x, .comparison b y =>
    if a == b && x.matches y then
      return [(.contrast, .clause {frame := ⟨.ordinary, some thirdS, none⟩,
                                     root := a, mode := .statement, saturated := true})]
  | .interjection, .clause p | .clause p, .interjection =>
    return [(.exclamation, .clause p.closed)]
  | _, _ => pure ()
  return []

end Klingon.Language
