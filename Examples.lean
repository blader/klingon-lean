import Klingon

open Klingon Person

namespace Klingon.Tests
open Language

-- The dictionary is the independent inventory for this check.
#guard baseEntries.length == 6531
#guard (additions.filter (·.origin == "kli26")).length == 54
#guard entries.all fun e => (lookup e.word).contains e
#guard (entries.filter (·.root)).length == 5878 + additions.length
#guard (entries.filter (·.pos == "sen")).length == 558

private def affixNames (pos tag : String) :=
  (entries.filter fun e => e.pos == pos && e.has tag).map (·.word)

private def sameInventory (a b : List String) :=
  a.length == b.length && a.all b.contains && b.all a.contains

#guard sameInventory (affixNames "v" "pref") (markers.map fun p => if p == "" then "0" else p ++ "-")
#guard sameInventory (affixNames "n" "suff") ((nounSuffixes ++ ["DIch","logh"]).map ("-" ++ ·))
#guard sameInventory (affixNames "v" "suff") ((verbSuffixes ++ nonstandard).map ("-" ++ ·))
#guard nounSlots.length == 5 && verbSlots.length == 9 && rovers.length == 4
#guard nounSuffixes.all fun x => ordered nounSlots [x]
#guard verbSuffixes.all fun x =>
  let xs := if x == "vIS" then ["taH",x] else if x == "ghach" then ["taH",x] else [x]
  validVerb xs && (segment verbSuffixes (String.join xs)).contains xs
#guard nonstandard.all fun x => !validVerb [x]
#guard (nounSlots ++ verbSlots).all fun slot =>
  slot.all fun a => slot.all fun b => !ordered [slot] [a,b]
#guard ordered nounSlots ["Hom","pu'","Hey","wI'","vaD"]
#guard validVerb ["'egh","nIS","choH","moH","laH","chu'","pu'","neS","'a'"]
#guard !validVerb ["lu'","laH"]
#guard !validVerb ["vIS"]
#guard !validVerb ["ghach"]
#guard !validVerb ["qu'","Ha'"]
#guard !validVerb ["Qo'","neS"]
#guard !validVerb ["'a'","be'"]

private def has (r : Rule) (s : String) := (Language.analyze s).any (·.uses r)
private def good (s : String) := Language.accepts (tokenize s)

private def predicates (s : String) : List Pred :=
  (Language.analyze s).filterMap fun t => match t.cat with
    | .clause p => some p
    | _ => none

-- Subject and object agreement disambiguate unmarked nouns, but vI-
-- deliberately leaves two readings even with no overt arguments.
#guard (Language.analyze "vIlegh").length == 2
#guard (predicates "vIlegh").any (·.frame == ⟨.ordinary, some firstS, some thirdS⟩)
#guard (predicates "vIlegh").any (·.frame == ⟨.ordinary, some firstS, some thirdP⟩)
#guard (predicates "Duj lulegh SuvwI'pu'").any (·.frame == ⟨.ordinary, some thirdP, some thirdS⟩)
#guard (predicates "Duj legh SuvwI'pu'").any (·.frame == ⟨.ordinary, some thirdP, some thirdP⟩)
#guard (predicates "paqmey DIlaDpu''a'").any fun p =>
  p.frame == ⟨.ordinary, some firstP, some thirdP⟩ && p.mode == .question && p.aspect
#guard (Language.analyze "jIQongbe'").any fun t => match t.meaning with
  | .morpheme "be'" (.argumentFrame f (.sense e)) =>
    f == ⟨.ordinary, some firstS, none⟩ && e.word == "Qong"
  | _ => false
#guard (predicates "SoH qalegh jIH").any fun p =>
  p.subj.any (·.person == firstS) && p.obj.any (·.person == secondS)
#guard (predicates "ghopDu' vIlegh").any (·.frame.obj == some thirdP)
#guard (predicates "bIqetlaHtaH'a'").any fun p =>
  p.mode == .question && p.aspect && p.frame.subj == some secondS
#guard !good "SuvwI'pu' lulegh Duj"
#guard !good "bIqettaHlaH"
#guard has .object "Duj lulegh SuvwI'pu'"
#guard has .subject "Duj lulegh SuvwI'pu'"
#guard good "Duj legh SuvwI'pu'" -- Duj can be an unmarked plural
#guard has .possess "tlhIngan Hol Dajatlh'a'?"
#guard has .relativeSubject "Qongbogh puq vIlegh"
#guard has .relativeObject "paq vIlaDtaHbogh nej mara"
#guard has .relativeObject "paq'e' ghajbogh be' vIlaD"
#guard has .subordinateBefore "bIghungchugh yISop"
#guard has .subordinateAfter "jIlaD bIQongtaHvIS"
#guard has .subordinateBefore "bIghoSDI' jImej"
#guard has .subordinateBefore "jIHeghpa' jISop"
#guard has .subordinateBefore "qaqIHmo' jIquv"
#guard has .purpose "jIghojmeH paq vIlaD"
#guard has .nounPurpose "ghojmeH paq vIlaD"
#guard has .sentenceObject "qaghwIj DaSoppu' 'e' vISov"
#guard has .sentenceObject "Sop net Sov"
#guard has .want "bIjatlh vIneH"
#guard has .sentenceObject "jIQongchugh jIleS 'e' vISov"
#guard has .sentenceObject "jISop 'e' DaSov 'e' vISov"
#guard has .quotation "jIQong jatlh puq"
#guard has .nounConjunction "puq vav je vIlegh"
#guard has .sentenceConjunction "jIqet 'ej bIQong"
#guard has .sentenceConjunction "jIqet qoj bIQong"
#guard has .sentenceConjunction "jIqet pagh bIQong"
#guard has .contrast "Dujvam tIn law' Dujvetlh tIn puS"
#guard has .oblique "puqvaD paq vInob"
#guard has .recipient "paq qanob"
#guard has .adjective "Duj tInDaq jIQong"
#guard has .pronounQuestion "ponglIj nuq?"
#guard has .questionTag "bIQong qar'a'?"
#guard has .absoluteCompletion "paq vIlaD rIntaH"
#guard has .toastWish "wo' ghawran DevtaHjaj"
#guard has .toastSubject "reH tlhInganpu' taHjaj"
#guard has .quantity "cha'maH loS puqpu' vIlegh"
#guard has .ordinal "paq cha'DIch vIlaD"
#guard has .count "paq 'ar DalaD?"
#guard has .sequence "jIqet, bIQong"
#guard (readDocument "jIQong. bIqet!").map List.length == [1,1]
#guard (Chart.parse recognizer ["cha'maH","loSDIch"]).contains (.numeral 24 true)
#guard (numeric "vaghbIp").contains (.numeral 500000 false)
#guard (numeric "wa'logh").contains .adverb
#guard ["jIlegh'egh","maja'chuq","puqpu' tIlegh","naDev puqpu' lutu'lu'",
  "Qapla'","tlhIngan jIH","loD ghaH yaS'e'","yIQongQo'","bIqetlaHtaH’a’",
  "jIQongbe'chu'pu'neS'a'","bIghung'a'?","jIleghlaHbe'","jIleghbe'laH",
  "nuqDaq 'oH puchpa''e'?","ghojmoHwI'pu' vIlegh","quvHa'ghach vIyaj"].all good

-- Negative controls. A positive corpus alone cannot detect overgeneration.
#guard ["","jiQong","Duj vIQong","jIQongtaHpu'","jIQong'a'taH","jIQongQo'taH",
  "jIQonglu'","jIQongchugh","jIQongmeH","jIQongbogh","jIQongvIS jIqet",
  "jIleghchuq","vIlegh'egh","jIleghlaHlu'","ghoppu' vIlegh","yIQongbe'",
  "DujwIjmey vIlegh","puqpu' yIlegh","jIQong 'e' vISovpu'","jIQong 'e' vIneH",
  "nuq Dalegh'a'","tlhInganpu' lulegh yaS","qetbe'Ha'","jIQong jISop"].all (!good ·)

open Phonology
#guard alphabet.length == 26
#guard romanize (toPiqad alphabet) == String.join alphabet
#guard (scan "tlhIngan").map ipa == ["t͡ɬɪ.ŋɑn"]
#guard (scan "targh").length == 1
#guard (scan "may'").length == 1
#guard (scan "paw'").length == 1
#guard (scan "tlhgh").isEmpty
#guard (Language.analyze "jIQongchugh jIleS").any fun t =>
  match t.meaning with | .conditional .. => true | _ => false

private def sighting : Plan :=
  .attach .subject
    (.attach .object (.noun "Duj" [] .thirdS)
      (.verb "legh" [] ⟨.ordinary,some thirdP,some thirdS⟩))
    (.noun "SuvwI'" ["pu'"] .thirdP)

#guard sighting.surfaces == [["Duj","lulegh","SuvwI'pu'"]]
example {t : Tree} (h : t ∈ sighting.sentences) : t ∈ Language.parse t.tokens :=
  generated_parses h

private def whileSleeping : Plan :=
  .attach .subordinateBefore
    (.verb "Qong" ["taH","vIS"] ⟨.ordinary,some .secondS,none⟩)
    (.attach .object (.noun "paq" ["mey"] .thirdP)
      (.verb "laD" [] ⟨.ordinary,some .firstP,some .thirdP⟩))

#guard whileSleeping.surfaces == [["bIQongtaHvIS","paqmey","DIlaD"]]
#guard (Plan.verb "Qong" ["vIS"] ⟨.ordinary,some .firstS,none⟩).generate.isEmpty
#guard (Plan.verb "legh" ["chuq"] ⟨.ordinary,some .firstS,none⟩).generate.isEmpty
#guard classify ["yIpIv"] == .marked
#guard classify ["puq","tIn"] == .phrase
#guard classify ["jIQong"] == .sentence
#guard !good "lojmItmey yISam" && good "lojmItmey tISam"
#guard !good "nImbuS wej maghoS" && good "nImbuS wej wIghoS"
#guard !good "yIyoH" && good "yIyoH'eghmoH"
#guard checkTemplate "... X law' ... X puS"
#guard checkTemplate "X neH yughmoH"
#guard checkTemplate "...-Daq qaDor."
#guard checkTemplate "nuqDaq 'oH ...'e'?"
#guard !good "... X law' ... X puS"
#guard !good "X neH yughmoH"
#guard additions.length == 163
#guard (entries.filter (·.root)).all fun e =>
  (words e.word).any fun w => w.root == e && w.spell == e.word && !(Language.categories w).isEmpty
#guard good "jIwIn" && good "bIpenchoHtaH" && good "yabQeD vIghoj"
#guard good "tlhIngan Da" && !good "jIQong 'e' Da"
#guard (Language.analyze "jIqet 'ej bISop").any fun t =>
  match t.meaning with | .conjunction .. => true | _ => false
#guard !good "jIQong. bIqet."
#guard good "nItlhDu' vIvechchuqmoH"
#guard !good "nItlhDu' vIvechchuq"
#guard !good "puqpu' 'ar DIlegh"
#guard good "puq 'ar DIlegh"
#guard good "cha' tup ret jIQuch"
#guard good "cha' rep pIq jIghoS"
#guard good "DaSjaj buqjaj je qubbID maghom"
#guard good "rav DaSjaj 'aqroS buqjaj maleng"
#guard good "Duj tIn law' paq tIn nIb"
#guard good "Duj tIn law' paq tIn rap"
#guard good "Duj tIn law' paq tIn pIm"
#guard good "Duj tIn law'be' paq tIn puSbe'"
#guard good "Duj tIn law'law' paq tIn puSlaw'"
#guard good "Duj tIn puS paq tIn puS"
#guard good "Duj tIn law' paq tIn law'"
#guard Phonology.morskanForms "tlhIngan" == ["ghlIngan"]
#guard Phonology.morskanForms "batlh" == ["bats"]
#guard Phonology.morskanForms "HaH" == ["ha"]
#guard (Chart.parse morskanGrammar ["tlhIngan","ghaH","yaS"]).any Cat.complete
#guard (orders ["Qong"]).length == 2
#guard (orders ["paqmey","laD"]).any fun c =>
  match c with | .clause p => p.frame.obj == some thirdP | _ => false
#guard (orders ["vIlegh"]).isEmpty
#guard (orders ["Qongbe'"]).isEmpty
#guard (expressions ["ghIj","qet","jaghmeyjaj"]).any (·.has "archaic")
#guard (expressions ["cha'","DoSmey","DIqIp"]).any (·.has "idiom")
#guard (turns ["bISop"]).any fun t => !(replies t ["'e'","vISov"]).isEmpty
#guard (turns ["bISop"]).all fun t => (replies t ["'e'","vISovpu'"]).isEmpty
#guard (Language.analyze "paq vIlaDbe' jIH").any fun t => match t.meaning with
  | .morpheme "be'" (.relation .subject (.relation .object ..) _) => true
  | _ => false
#guard good "vogh jIQong"
#guard good "manga'chuq" && !good "jInga'chuq"
#guard validVerb ["taH","jaj"] && !validVerb ["ta'","jaj"]
#guard !good "roS" || (Language.analyze "roS").all fun t =>
  match t with | .leaf _ (.lexical w) => !w.root.has "hyp" | _ => true
#guard (lookup "DIj").any (·.has "hyp")
#guard (atoms ["DIj"]).all fun a => match a with
  | .lexical w => !w.root.has "hyp"
  | _ => true
#guard good "Deppu' vIlegh" && good "Depmey vIlegh"
#guard good "latlhDu' vIlegh"
#guard good "QongtaHjaj puq"
#guard good "jIqet vaj jIDoy'"
#guard !good "puqpu' 'ar vIlegh"
#guard good "wej Daqmey yIHeD"
#guard checkTemplate "X 'e' Y-lu'"
#guard checkTemplate "X net Y"
#guard checkTemplate "B Sa A"
#guard !good "X net Y"

-- The Klingon Way p. 186 and Klingon for the Galactic Traveler pp. 140–141.
#guard classify (tokenize "lojmIt yISam.") == .sentence
#guard classify (tokenize "lojmItmey yISam.") == .marked
#guard classify (tokenize "lojmItmey tISam.") == .sentence
#guard classify (tokenize "yIvoq 'ach lojmItmey yISam.") == .marked
#guard classify (tokenize "yIvoq 'ach lojmItmey tISam.") == .sentence
#guard classify (tokenize "jaghpu' yIHIv!") == .marked
#guard classify (tokenize "jaghpu' tIHIv!") == .sentence
#guard classify (tokenize "jagh yIHIv!") == .sentence
#guard classify (tokenize "lojmItmey yIQong!") == .unknown

/-! Forms that Marc Okrand's texts rule in or out, by source. Each line is his own
example or a short sentence built to the rule he states there. TKD is The Klingon
Dictionary and KGT is Klingon for the Galactic Traveler. Numbers are sections in TKD,
pages in KGT and issues of HolQeD. -/

private def attested : List (String × List String) := [
  ("TKD 3.3.2", ["yaSpu' maH", "yaS maH", "puqmey vIlegh", "cha yIghuS"]),
  ("TKD 3.3.5", ["pa'Daq jIHtaH", "DujDaq ghoStaH"]),
  ("TKD 4.2.1", ["yIja''egh"]),
  ("TKD 4.2.5", ["Daqawlu'", "wIqIplu'", "naDev puqpu' lutu'lu'", "Soplu'"]),
  ("TKD 4.4", ["wa'maH yIHmey lI'be' vIlegh", "Dujmey tInqu' vIlegh"]),
  ("TKD 6.2.3", ["qIppu'bogh yaS vIlegh", "yaS qIppu'bogh puq vIlegh"]),
  ("TKD 6.4", ["nuqDaq So'taH yaS"]),
  ("TKD addendum 6.4", ["De' Sov qar'a' HoD", "De' Sov HoD qar'a'"]),
  ("KGT p. 34", ["qarDaSnganpu' HIvpu' qar'a' tlhInganpu'"]),
  ("KGT p. 20", ["yIjotchoH"]),
  ("TKD phrase list", ["yItamchoH"]),
  ("KGT p. 117", ["yItuj'eghmoH", "yItaD", "petaD", "yItaD'eghmoH"]),
  ("qep'a' 24 (2017)", ["HIleghbe'moH"]),
  ("TKD 5.2", ["mulegh cha'", "wa' yIHoH", "cha'maH loS vIlegh", "mulegh wa'maH cha'",
    "DuS wa' yIchu'", "DuS wa'maH cha' yIchu'", "vaghSanID wejvatlh loSmaH Soch puq vIlegh"]),
  ("HolQeD 8.4", ["vagh SanID ben buDbe' wamwI'pu'", "'evwIj vIlegh", "jIH chan vIlegh"]),
  ("startrek.klingon, June 1997", ["wejHu' po jIQong", "DaHjaj po jIQong", "jajvam po jIQong",
    "tlhIngan jIH jIjatlh", "jatlh tlhIngan jIH", "tlhIngan Hol bIjatlh", "tIqwIj Sa'angnIS"]),
  ("TKD 5.4", ["qama' vIqIppu' neH"]),
  ("TKD 5.6", ["torgh HIghoS", "lu' qaH"]),
  ("KGT p. 196", ["luq joHwI'"]),
  ("Star Trek III", ["luq, joHwI'"]),
  ("KGT p. 199", ["loDnal HIghoS", "parmaqqay HIghoS", "SoSoy jIghung"]),
  ("TKD addendum 6.7", ["HaqwI''e' DaH yISam"]),
  ("TKD addendum 6.8", ["yaSvaD taj nobpu' qama'", "chaHvaD Soj qem yaS"]),
  ("TKD 6.2.5", ["qaja'pu' HIqaghQo'", "HIqaghQo' qaja'pu'"]),
  ("Hallmark", ["nob SaSuqpu'"]),
  ("KGT p. 24", ["jIH 'em vIlegh", "chaH bIng vIlegh"]),
  ("HolQeD 7.4", ["bIQtIqDaq jIjaH", "bIQtIqDaq vIjaH", "bIQtIq vIjaH", "pa'Daq vI'el",
    "DujDaq vIpaw", "nIb HIvje'vam HIvje'vetlh je", "SoHDaq Sum raS"]),
  ("HolQeD 12.3", ["Duy HoQ vIlegh", "SuvwI' HoQ vIlegh"]),
  ("TKD 6.3", ["puqpu' chaH qama'pu''e'", "pa'DajDaq ghaHtaH la''e'"]),
  ("KGT p. 152", ["Ho' ghaH HoD'e'"]),
  ("KGT p. 178", ["paghlogh jegh tlhIngan SuvwI'", "Hochlogh no' yIquvmoH"]),
  ("KGT p. 177", ["pIpyuS pach HochDIch DaSoppu'"]),
  ("TKD 6.2.4", ["ja'chuqmeH rojHom neH jagh la'"]),
  ("Conversational Klingon", ["naDevvo' yIghoS"])]

private def ruledOut : List (String × List String) := [
  ("TKD 3.3.2", ["puqpu' SoH", "tlhonmey vIlegh", "qammey vIlegh", "Dujpu' vIlegh",
    "ray'mey vIlegh", "cha tIghuS", "yaSpu' SoH"]),
  ("TKD 3.3.4", ["DujwI' vIlegh"]),
  ("TKD 3.3.5", ["naDevDaq jIHtaH", "DatDaq jIHtaH"]),
  ("TKD 3.4", ["mulegh jaghvaD puq"]),
  ("TKD 4.1.1", ["SoH vIlegh"]),
  ("KGT p. 170", ["DuHIv SuvwI'pu'"]),
  ("TKD 4.2.1", ["jIqIpchuq", "vIqIp'egh"]),
  ("TKD 4.2.2", ["cha yIghuSrup"]),
  ("KGT p. 180", ["maSopbejnIS"]),
  ("KGT p. 181", ["maSoprupnIS", "jagh jonlaHlu'"]),
  ("TKD 4.2.5", ["jIleghlu'", "maleghlu'", "qaleghlu'", "muleghlu'", "yaS vIleghlu'"]),
  ("TKD 4.2.9", ["SutlhvIS maHIv"]),
  ("TKD addendum 4.2.9", ["jaghpu'lI' DaghIjpu'jaj"]),
  ("TKD 4.3", ["yIja'be'", "choja'Qo'vIp", "jIQongtaHHa'"]),
  ("TKD 4.4", ["vengDaq tIn vIlegh", "veng tInpu' vIlegh", "Dujmey tInchoH vIlegh"]),
  ("KGT p. 163", ["He Qom vIghoS"]),
  ("TKD 5.1", ["SoH Duj vIlegh", "mughIj SoH ghop", "Dujmey chaH nuHmey'e'",
    "puqpu' bIH qama'pu''e'"]),
  ("TKD 5.2", ["wa' puqpu' vIlegh", "cha'maH wa'maH puq vIlegh"]),
  ("TKD 6.2.3", ["yaS qIppu' puq vIlegh"]),
  ("TKD 5.3", ["je DeS 'uS vIlegh", "DeS 'uS 'ej vIlegh", "jIQong ghap bIQong"]),
  ("KGT p. 139", ["DeS je 'uS vIlegh"]),
  ("TKD addendum 6.7", ["yaS bong vIHoHpu'"]),
  ("TKD 5.4", ["yaS vIHoHpu' bong"]),
  ("TKD addendum 5.4", ["jay' qaStaH nuq"]),
  ("TKD 6.1", ["vIleghpu' pa'Daq", "yaSpu' yIHoH"]),
  ("TKD 6.2.4", ["maleng maQuchmeH"]),
  ("TKD 6.2.5", ["qama'pu' DIHoH 'e' DISov", "jIQong 'e' vISovpu'", "qama'pu' DIHoH net vISov",
    "jIQong 'e' vIneH", "qalegh vIneHpu'", "jIQong 'e' qaja'pu'", "jIQong 'e' vIjatlh"]),
  ("HolQeD 7.4", ["jIQong vIghel", "raS vISum", "bIQtIq jIjaH", "yuQ jIleng", "jIpaw'", "bInIb"]),
  ("TKD 6.3", ["tlhIngan ghaH qama'"]),
  ("TKD 6.4", ["nuq Dalegh'a'", "Haw'pu' yaSpu' 'ar", "Haw'pu' ghorgh yaS"]),
  ("KGT p. 117", ["yItuj"]),
  ("KGT p. 24", ["'emwIj vIlegh", "bIngchaj vIlegh", "retlhwIjDaq yIba'"]),
  ("HolQeD 3.3", ["tlhutlhghach vIlegh"]),
  ("startrek.klingon, June 1997", ["jIghung vIjatlh"]),
  ("TKD addendum 6.8", ["taj SoHvaD nobpu' qama'"]),
  ("qep'a' 24 (2017)", ["yIleghbe'moHbe'"])]

#guard attested.all fun (_, lines) => lines.all good
#guard ruledOut.all fun (_, lines) => lines.all (!good ·)

-- Each of these is acceptable only through a homonym. puS is "be few" and "sight a gun",
-- jIH is "I" and "viewing screen", and cha'DIch is "second" and a duelist's second.
#guard ["la' jaq law' yaS puS", "la' jaq law' yaS tIn puS", "la' jaq puS yaS jaq law'"].all
  fun s => good s && !has .contrast s
#guard (Language.analyze "jIH Dalegh").all fun t => match t.cat with
  | .clause p => p.obj.any (·.kind == .noun)
  | _ => false
#guard good "cha'DIch meb vIlegh" && !has .ordinal "cha'DIch meb vIlegh"

-- Understood, but poetic, regional, playful or otherwise nonstandard.
#guard ["tlhonmey vIlegh", "'emwIj vIlegh", "retlhwIjDaq yIba'", "Dajatlhbogh vIyajlaHbe'",
  "tlhutlhghach vIlegh", "jIQong 'e' vIjatlh", "wa' romuluSngan HIv tlhInganpu'",
  "'etlh je taj vIlegh", "tlhIngan ghaH qama'", "tlhInganpu' ghap romuluSnganpu' vIlegh"].all
  fun s => classify (tokenize s) == .marked

-- KGT pp. 178-180: opposites in place of law' and puS. When one opposite is valued
-- more, the order is fixed.
private def playful (s : String) :=
  !has .contrast s && (Chart.parse markedGrammar (tokenize s)).any Cat.complete
#guard ["tlhIngan yoH HoS verengan yoH puj", "tlhIngan yoH HoS Hoch yoH puj",
  "tlhIngan yoH pIv verengan yoH rop", "tlhIngan yoH Daj verengan yoH qetlh",
  "tlhIngan yoH jen verengan yoH 'eS", "tlhIngan yoH 'eS verengan yoH jen",
  "tlhIngan yoH ghegh verengan yoH Hab", "tlhIngan yoH Hab verengan yoH ghegh",
  "tlhIngan yoH Qatlh verengan yoH ngeD"].all playful
#guard !playful "tlhIngan yoH puj verengan yoH HoS" && !playful "tlhIngan yoH HoS verengan tIn puj"

-- Numbers. The value survives into the meaning.
#guard (Chart.parse recognizer (tokenize "vagh SanID")).contains (.numeral 5000 false)
#guard (Language.analyze "cha'maH loS vIlegh").any fun t => match t.meaning with
  | .argumentFrame .. => false
  | m => (reprStr m).splitOn "Meaning.number 24" |>.length |> (· > 1)
#guard has .numbering "DuS wa'maH cha' yIchu'" && has .quantity "cha' DuS tIchu'"
#guard good "SaD law' nuvpu' vIlegh" && good "vaghmaH QaS yInob"
#guard ["latlh je", "wejHu' po", "jabbI'ID pItlh"].all fun s => classify (tokenize s) == .phrase

-- TKD 1.2: "No words in Klingon have ow or uw."
#guard ["bow","tuw","bow'","tuw'"].all fun s => (scan s).isEmpty
#guard ["baw","tIw","may'","bargh"].all fun s => (scan s).length == 1
end Klingon.Tests
