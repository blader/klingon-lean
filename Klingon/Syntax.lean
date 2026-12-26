import Klingon.Chart
import Klingon.Morphology

namespace Klingon.Language
open Person Chart

inductive Kind where
  | noun | pronoun | number | area
  | collective -- inherently plural, with singular agreement (TKD 3.3.2)
  deriving Repr, DecidableEq, BEq

structure Nom where
  person : Person
  role : String := ""
  wh : Bool := false
  pluralSuffix : Bool := false
  kind : Kind := .noun
  /-- Whether it can use language. `none` if the word alone does not settle it. -/
  speaks : Option Bool := none
  counted : Bool := false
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
  tagged : Bool := false
  deriving Repr, DecidableEq, BEq

def Pred.closed (p : Pred) := {p with saturated := true}

def Pred.bare (p : Pred) := !p.saturated && !p.tagged && p.obj.isNone && p.subj.isNone

/-- Verbs that introduce exact words. HolQeD 7:4 gives jatlh and ja'. Power Klingon
also uses jang and tlhob. No source uses ghel. -/
def Pred.speech (p : Pred) := ["jatlh", "ja'", "jang", "tlhob"].contains p.root

/-- The object of jatlh is the speech itself, so with a quotation the prefix shows
no object, or the hearer (Okrand, startrek.klingon, June 1997). -/
def Pred.quotes (p : Pred) := p.speech &&
  !(p.root == "jatlh" && p.frame.obj.any [thirdS, thirdP].contains)

/-- ghaH and chaH stand for beings that can speak, 'oH and bIH for everything else. -/
def Pred.refersTo (p : Pred) (n : Nom) : Bool :=
  match n.speaks with
  | some true => !["'oH", "bIH"].contains p.root
  | some false => !["ghaH", "chaH"].contains p.root
  | none => true

def Pred.takes (p : Pred) (n : Nom) : Bool :=
  p.bare && !(p.mode == .question && n.wh) && (p.mode == .relative || n.argument || (p.copula && n.role == "Daq")) &&
  -- TKD 3.3.2: a noun with a plural suffix needs a plural pronoun.
  (if p.copula then n.role == "Daq" || !n.pluralSuffix || p.frame.subj.any Person.plural
   else p.frame.obj == some n.person)

def Pred.subjectOK (p : Pred) (n : Nom) : Bool :=
  !p.saturated && p.subj.isNone && !(p.mode == .question && n.wh) && p.frame.subj == some n.person &&
  (if p.copula then n.role == "'e'" && p.refersTo n else p.mode == .relative || n.argument)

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
  | adverb | finalAdv | focus | also | interjection | whAdverb | whCopula
  | pause | paused (p : Pred) | address (n : Nom)
  | coordinate | tagQuestion | accomplished | both | paired (p : Pred) | discourse (mode : Mode)
  | numeral (value : Nat) (ordinal : Bool) | power (value : Nat)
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

def nounKind (e : Entry) : Kind :=
  if e.has "pro" then .pronoun else if e.has "num" then .number
  else if area e || ["chan","'ev","tIng"].contains e.word then .area
  else if e.has "inhpl" then .collective else .noun

def canSpeak (w : Word) : Option Bool :=
  let e := w.root
  if e.has "pro" then some (!["'oH","bIH"].contains e.word)
  else if e.has "being" || e.has "epithet" then some true
  else if w.nominalized || speaking e || e.has "num" || e.has "slang" || e.pos == "ques" then none
  else some false

def nounCats (w : Word) : List Cat :=
  let e := w.root
  let role := nounRole w
  let persons :=
    if let some p := personal.lookup e.word then
      if e.has "pro" then [p] else [thirdS, thirdP]
    else if e.has "plural" || w.ns.any nounSlots[1]!.contains then [thirdP]
    else if e.has "inhpl" || e.has "name" || e.pos == "ques" then [thirdS]
    else [thirdS, thirdP] -- unmarked number
  persons.map fun p => .np {
    person := p, role, wh := e.pos == "ques", pluralSuffix := w.ns.any nounSlots[1]!.contains,
    kind := nounKind e, speaks := canSpeak w}

def verbCats (w : Word) (younger := false) : List Cat := Id.run do
  let e := w.root
  let mut cs := []
  if w.pre == "" && quality e && w.vs.all ["be'", "qu'", "Ha'"].contains then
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
    let mut cs := if w.vs == [] && !w.unusual then nounCats w else []
    -- SoSoy jIghung, "Mommy, I'm hungry" (KGT p. 199).
    if nounRole w == "" && (w.ns.contains "oy" || ["SoSoy","vavoy"].contains s) then
      cs := .address {person := thirdS, speaks := some true} :: cs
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
    -- "The first Klingon ships seen" is wa'DIch tlhIngan Dujmey luleghlu'pu'bogh
    -- (SkyBox card S15). As an ordinal wa'DIch would follow the noun.
    if s == "wa'DIch" then cs := .adverb :: cs
    if ["Hu'", "leS", "ben", "nem", "wen", "waQ", "rep", "tup", "jaj", "DIS", "jar", "Hogh"].contains s then cs := .timeUnit :: cs
    if ["Qapla'", "quv", "petaQ", "taHqeq", "toDSaH", "yIntagh"].contains s then
      cs := .interjection :: cs
    return cs
  if e.pos == "conj" then
    if s == "je" then return [.nounLink s, .both]
    if ["joq", "ghap"].contains s then return [.nounLink s]
    return [.sentenceLink s]
  if e.pos == "adv" then
    if ["vaj","ghIq"].contains s then return [.adverb,.follow]
    if s == "jay'" then return [.finalAdv]
    if s == "je" then return [.also]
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

/-- TKD 5.2: a number can stand alone as a noun. -/
def numberNoun (n : Nat) : List Cat :=
  (if n == 1 then [thirdS] else [thirdS, thirdP]).map fun p => .np {person := p, kind := .number}

def numeric (s : String) : List Cat := Id.run do
  let mut cs := []
  if let some n := s.toNat? then
    return .numeral n false :: numberNoun n
  -- HolQeD 8:4 writes vagh SanID as two words.
  if let some n := powers.lookup s then if n ≥ 100 then cs := [.power n]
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
          if ending == "" && (lookup s).isEmpty then cs := numberNoun (k*m) ++ cs
        else
          cs := .adverb :: cs
          -- Like wa'Hu', these are nouns too: wejHu' po, "morning three days ago".
          if ending != "logh" && (lookup s).isEmpty then cs := .np {person := thirdS} :: cs
  return cs

inductive Rule where
  | object | subject | relativeObject | relativeSubject | possess | adjective
  | nounConjunction | listEnd | listMember | sentenceConjunction | connect
  | adverbial | oblique | topic | focus | subordinateBefore | subordinateAfter
  | purpose | nounPurpose | complementizer | sentenceObject | want | quotation
  | quantity | ordinal | numbering | count | numberSum | time | comparative | standard | contrast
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

/-- Two coordinated nouns act as one plural. -/
def joined (a b : Nom) : Nom := {b with
  person := joinedPerson a.person b.person
  kind := if a.kind == b.kind then b.kind
    else if a.kind == .pronoun || b.kind == .pronoun then .pronoun else .noun
  speaks := if a.speaks == b.speaks then b.speaks else none}

def combineClauses (a b : Pred) : Productions := Id.run do
  let mut out := []
  if a.mode == .dependent then out := (.subordinateBefore, Cat.clause b.closed) :: out
  if b.mode == .dependent then out := (.subordinateAfter, .clause a.closed) :: out
  if a.mode == .purpose then out := (.purpose, .clause b.closed) :: out
  if a.mode.free && b.root == "neH" && b.obj.isNone && b.frame.obj == some thirdS && !b.aspect then
    out := (.want, .clause b.closed) :: out
  if a.mode.free && b.mode.free then
    if a.quotes then out := (.quotation, .clause a.closed) :: out
    if b.quotes then out := (.quotation, .clause b.closed) :: out
  return out

/-- Prefix trick: an overt third-person theme and a first/second-person beneficiary. -/
def recipientOK (n : Nom) (p : Pred) :=
  p.bare && n.argument && [thirdS, thirdP].contains n.person &&
  p.frame.obj.any [firstS,firstP,secondS,secondP].contains &&
  ["nob", "jatlh", "ja'", "'ang", "ngeH", "ghItlh", "je'", "qem", "lab", "tlhob",
   "ghojmoH", "much", "chup", "lan", "Del", "chaw'", "Suq"].contains p.root

def questionPred : Pred :=
  {frame := ⟨.ordinary, some thirdS, none⟩, root := "nuq/'Iv", mode := .question,
   copula := true, saturated := true}

def compared (quality : String) : Cat :=
  .clause {frame := ⟨.ordinary, some thirdS, none⟩, root := quality, mode := .statement,
           saturated := true}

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
    -- loDnal HIghoS, "husband, come here" (KGT p. 199). The prefix already supplies
    -- the object, so the noun can only be the person addressed.
    if p.mode == .order && p.bare && n.role == "" && n.kind == .noun && n.speaks == some true &&
       p.frame.obj.any [firstS,firstP].contains &&
       p.frame.subj == some (if n.person == thirdP then secondP else secondS) then
      out := (.vocative, .clause p.closed) :: out
    return out
  | .np n, .whCopula | .whCopula, .np n =>
    if n.argument then return [(.pronounQuestion, .clause questionPred)]
  | .whAdverb, .clause p =>
    if p.mode != .question then return project .adverbial p.closed
  | .clause p, .tagQuestion =>
    -- TKD 6.4: the subject may come before or after qar'a'.
    if p.mode == .statement then
      return [(.questionTag, .clause {p with mode := .question, tagged := true})]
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
    if a.role == "" then
      if b.kind == .number then
        -- TKD 5.2: DuS wa', "tube number 1", but wa' DuS, "one tube".
        if a.kind == .noun then out := [(.numbering, Cat.np {a with role := b.role})]
      -- TKD 5.1: pronouns do not possess, except to locate, as in jIH 'em, "behind me".
      else if a.kind != .number && b.kind != .pronoun && (a.kind != .pronoun || b.kind == .area) then
        out := [(.possess, Cat.np b)]
    if a.argument && b.argument then out := (.toastArgs, .toast a b) :: out
    return out
  | .toast o s, .clause p =>
    if p.mode == .wish && p.takes o && p.subjectOK s then
      return [(.toastWish, .clause {p.closed with obj := some o, subj := some s})]
  | .np a, .modifier _ role =>
    -- SaD law' nuvpu', "thousands of people" (paq'batlh), can count a noun.
    if a.role == "" then
      let kind := if a.kind == .number then .noun else a.kind
      return [(.adjective, .np {a with role, kind})]
  | .np a, .nounLink link => return [(.listEnd, .conjoined a link)]
  | .np a, .conjoined b link =>
    if a.role == b.role then
      let n := joined a b
      let out := [(Rule.nounConjunction, Cat.np n), (.listMember, .conjoined n link)]
      return if link == "je" then out else (.nounConjunction, .np b) :: out
  | .sentenceLink _, .clause p =>
    return [(.connect, .connected p.mode), (.discourseLink, .discourse p.mode)]
  | .interjection, .pause => return [(.pause, .interjection)]
  -- lu' qaH, "yes, sir" (TKD 5.6). luq, joHwI' has the pause.
  | .interjection, .np n =>
    if n.role == "" && n.kind == .noun && n.speaks != some false then
      return [(.vocative, .interjection)]
  | .adverb, .pause => return [(.pause, .adverb)]
  | .clause p, .connected m =>
    if p.mode == m || (p.mode.free && m.free) then return project .sentenceConjunction p.closed
  | .adverb, .clause p => return project .adverbial p.closed
  | .np n, .focus => return [(.focus, .np n)]
  | .clause p, .both => return [(.listEnd, .paired p)]
  | .clause p, .paired q =>
    if p.mode.free && q.mode.free then return [(.sentenceConjunction, .clause p.closed)]
  | .clause p, .focus | .clause p, .also => return [(.focus, .clause p)]
  | .clause p, .finalAdv => return [(.focus, .clause p.closed)]
  | .clause p, .complement ind =>
    if p.mode.free then return [(.complementizer, .previous ind)]
  | .previous ind, .clause p =>
    if p.obj.isNone && p.frame.obj == some thirdS && !p.aspect && !["neH","Da","jatlh","ja'"].contains p.root &&
       (!ind || (p.frame.subj == some thirdS && p.subj.isNone)) then
      return [(.sentenceObject, .clause p.closed)]
  | .numeral k false, .np n =>
    if n.kind != .number && !n.counted && n.person == (if k == 1 || n.kind == .collective then thirdS else thirdP) then
      return [(.quantity, .np {n with counted := true})]
  | .np n, .numeral _ true => return [(.ordinal, .np n)]
  | .np n, .coordinate => return [(.bearing, .np n)]
  | .np n, .countQuestion =>
    if !n.pluralSuffix then return [(.count, .np {n with wh := true})]
  | .numeral a false, .numeral b ord =>
    if b > 0 && a ≥ 10 && b < a && (a % nextPlace b) == 0 then
      let total := Cat.numeral (a+b) ord
      return (total :: if ord then [] else numberNoun (a+b)).map (Rule.numberSum, ·)
  | .numeral a false, .power b =>
    if 1 ≤ a && a ≤ 9 then
      return (Cat.numeral (a*b) false :: numberNoun (a*b)).map (Rule.numberSum, ·)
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
    if a == b && x.matches y then return [(.contrast, compared a)]
  | .interjection, .clause p | .clause p, .interjection =>
    return [(.exclamation, .clause p.closed)]
  | _, _ => pure ()
  return []

end Klingon.Language
