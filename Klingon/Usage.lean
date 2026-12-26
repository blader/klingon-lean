import Klingon.Language

namespace Klingon.Language
open Chart Person

/-- Distinguish a sentence, an isolated constituent, a reading requiring
a marked construction, and an entry with no compositional analysis. -/
inductive Reading where
  | sentence | phrase | marked | unknown
  deriving Repr, BEq

def Cat.phrase : Cat → Bool
  | .np _ | .numeral .. | .adverb | .whAdverb | .whCopula | .coordinate => true
  | .clause p => !p.mode.free
  | _ => false

-- Fragments can be uttered in isolation. These combinations never become
-- arguments of a standard clause, and are not in the sentence grammar.
inductive Fragment where
  | constituent (c : Cat)
  | series
  deriving DecidableEq

def Fragment.canStand : Fragment → Bool
  | .series => true
  | .constituent c => c.phrase

def fragmentGrammar : Grammar Fragment where
  lex xs := (recognizer.lex xs).map .constituent
  join l r := Id.run do
    match l,r with
    | .constituent a, .constituent b =>
      let mut cs := (recognizer.join a b).map Fragment.constituent
      match a,b with
      | .sentenceLink _, .np n => if !n.argument then cs := .series :: cs
      | .clause p, .connected m =>
        if p.mode.free && m == .dependent then cs := .series :: cs
      | .adverb, .np n => if !n.argument then cs := .series :: cs
      | .np _, .nounLink "je" => cs := .series :: cs -- latlh je, "and so on"
      | .numeral .., .numeral .. => cs := .series :: cs -- digits read out one by one
      | .address _, .np _ | .interjection, .np _ | .np _, .interjection => cs := .series :: cs
      | .complement _, .clause p =>
        -- Prior discourse can supply the referent of a sentence pronoun.
        if p.frame.obj == some thirdS && p.obj.isNone && !p.aspect then cs := .series :: cs
      | .np x, .np y =>
        if !x.argument || !y.argument then cs := .series :: cs
      | _, _ => pure ()
      return cs
    | .series, .constituent (.numeral ..) | .series, .constituent (.np _) | .constituent (.np _), .series => return [.series]
    | _, _ => return []
  compact := unique
  preserves := mem_unique

/-- KGT pp. 178–180: in play, opposites can replace law' and puS. Where one is
valued more, only it can go first. -/
def opposites : List (String × String) :=
  [("HoS","puj"), ("pIv","rop"), ("Daj","qetlh"), ("Qatlh","ngeD"),
   ("jen","'eS"), ("'eS","jen"), ("ghegh","Hab"), ("Hab","ghegh")]

/-- Additional readings for plural yI-, omitted lu-, shortened stative commands, older
-vIS, -ghach on a bare verb, regional and poetic noun suffixes, relative clauses with no
head noun, playful comparatives and the two informal indefinite-ability portmanteaux.
Never used by the standard parse or its correctness theorem. -/
def variantLex (xs : Tokens) : List Cat := Id.run do
  let mut cs := recognizer.lex xs
  let [s] := xs | return cs
  for w in words ("lu" ++ s) do
    if w.pre != "lu" || w.root.has "hyp" then continue
    for c in categories w do
      if let .clause _ := c then cs := c :: cs
  -- The source marks adjectival use of lIb as uncertain. Keep it out of
  -- ordinary attributive readings while allowing it in this register.
  if s == "lIb" then cs := .modifier s "" :: cs
  if opposites.any (·.1 == s) || opposites.any (·.2 == s) then cs := .scale ⟨s,[]⟩ :: cs
  for w in words s do
    if w.root.has "hyp" then continue
    if w.unusual then cs := nounCats w ++ cs
    -- Dajatlhbogh, "what you say", in the 1996 CD-ROM game Star Trek: Klingon.
    for c in categories w do
      if let .clause p := c then
        if p.mode == .relative then
          if let some person := p.frame.obj then cs := .np {person} :: cs
    if w.root.pos == "v" && w.pre == "yI" then
      cs := verbCats w (younger := true) ++ cs
    if quality w.root && ["yI","pe"].contains w.pre && w.ns.isEmpty &&
        (w.vs == [] || w.vs == ["Qo'"]) then
      let expanded := {w with vs := ["'egh", "moH"] ++ w.vs}
      cs := verbCats expanded ++ cs
  if s.endsWith "vIS" && !s.endsWith "taHvIS" then
    for w in words (s.dropRight 3 ++ "taHvIS") do
      if !w.root.has "hyp" && w.vs == ["taH","vIS"] then cs := verbCats w ++ cs
  -- HolQeD 3:3: belghach is understood, but sounds like "pleasureness".
  if (s.splitOn "ghach").length == 2 then
    for w in words (s.replace "ghach" "taHghach") do
      if !w.root.has "hyp" && w.vs == ["taH","ghach"] then cs := nounCats w ++ cs
  for ending in nonstandard do
    if (s.splitOn ending).length != 2 then continue
    for w in words (s.replace ending "lu'") do
      if !w.root.has "hyp" && w.vs.contains "lu'" then cs := categories w ++ cs
  return cs

/-- "To be" without -'e' on the subject, regular in Morska (KGT p. 23). -/
def bareSubject (l r : Cat) : List Cat :=
  match l, r with
  | .clause p, .np n =>
    if p.copula && n.role == "" then recognizer.join l (.np {n with role := "'e'"}) else []
  | _, _ => []

private def variantJoin (l r : Cat) : List Cat :=
  let ordinary := bareSubject l r ++ recognizer.join l r
  match l,r with
  | .clause p, .comparison stem more =>
    if p.mode == .dependent then .comparison stem more :: ordinary else ordinary
  | .np a, .conjoined b "je" =>
    -- Casual mixed second/third-person coordination can govern third person.
    if [secondS, secondP].contains a.person && [thirdS,thirdP].contains b.person &&
        a.role == b.role then .np {b with person := thirdP} :: ordinary else ordinary
  | .comparison a x, .comparison b y =>
    if a == b && opposites.contains (x.stem, y.stem) then compared a :: ordinary else ordinary
  | .previous false, .clause p =>
    -- TKD 6.2.5 bars 'e' with verbs of saying. Asked in HolQeD 7:4 whether it could
    -- mark reported speech, Okrand said "It could."
    if p.speech && p.obj.isNone && p.frame.obj == some thirdS && !p.aspect then
      .clause p.closed :: ordinary else ordinary
  | .conjoined a link, .np b =>
    -- KGT p. 139: younger speakers, and some rituals, put the conjunction before
    -- the last noun.
    if a.role == b.role then .np (if link == "je" then joined a b else b) :: ordinary else ordinary
  | _, _ => ordinary

def markedGrammar : Grammar Cat := {recognizer with lex := variantLex, join := variantJoin}

def classify (xs : Tokens) : Reading :=
  if accepts xs then .sentence
  else if (Chart.parse fragmentGrammar xs).any Fragment.canStand then .phrase
  else if (Chart.parse markedGrammar xs).any (fun c => c.complete || c.phrase) then .marked
  else .unknown

/-- A schematic noun or quality can fill a slot in a teaching template.
Repeated X in the comparative denotes the same unknown quality. -/
def templateGrammar : Chart.Grammar Cat := {recognizer with
  lex := fun xs => match xs with
    | [s] =>
      let ordinary := recognizer.lex xs
      let gaps := [Person.thirdS,Person.thirdP]
      let clause (v : Voice) (subj obj : Option Person) : Cat :=
        .clause {frame := ⟨v,subj,obj⟩, root := s, mode := .statement}
      if ["A","B"].contains s then [.np {person := thirdS}]
      else if s == "X" then clause .ordinary (some thirdS) none ::
        .modifier "X" "" :: gaps.map (fun p => .np {person := p})
      else if s == "Y" then [clause .ordinary (some thirdS) (some thirdS)]
      else if s == "Y-lu'" then [clause .indefinite none (some thirdS)]
      else if s.startsWith "..." then
        let role := (s.drop 3).dropWhile (· == '-')
        if role == "" || nounSlots[4]!.contains role then
          gaps.map fun p => .np {person := p, role}
        else []
      else ordinary
    | _ => recognizer.lex xs}

def checkTemplate (s : String) : Bool :=
  let xs := (normalize s).split (fun c => c.isWhitespace || "!?,".toList.contains c)
  let xs := xs.filter (· != "") |>.map fun x =>
    if x.endsWith "." && !x.endsWith "..." then x.dropRight 1 else x
  xs.any (fun x => ["X","A","B","Y","Y-lu'"].contains x || x.startsWith "...") &&
    (Chart.parse templateGrammar xs).any (fun c => c.complete || c.phrase)

end Klingon.Language
