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
end Klingon.Tests
