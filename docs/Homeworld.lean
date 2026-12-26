import Klingon

/-!
Run with `lake env lean docs/Homeworld.lean` after `lake build`. No output means every check passed.

In April 2010 a radio telescope sent Qo'noS, the Klingon homeworld, an invitation
to an opera. The text is from Marc Okrand's recording of it:
https://klingonska.org/canon/mtk.html

Klingon for the Galactic Traveler, p. 23: Morskan does not put -'e' on the
subject of "to be". Standard Klingon requires it.
-/

namespace Homeworld
open Klingon Klingon.Language

/-- error: tactic 'native_decide' evaluated that the proposition
  accepts (tokenize "'u' 'oH ghe'naQ pong") = true
is false -/
#guard_msgs in
example : Sentence := ⟨"'u' 'oH ghe'naQ pong", by native_decide⟩

example : Sentence := ⟨"'u' 'oH ghe'naQ pong'e'", by native_decide⟩

def morskan (text : String) : Bool :=
  (Chart.parse morskanGrammar (tokenize text)).any Cat.complete

/-- Lines that need Morskan grammar, each with the standard version. -/
def missingSuffix : List (String × String) :=
  [("'u' 'oH ghe'naQ pong", "'u' 'oH ghe'naQ pong'e'"),
   ("yuQmajDaq may' ghe'naQ wa'DIch wIQoybogh 'oH 'u'",
    "yuQmajDaq may' ghe'naQ wa'DIch wIQoybogh 'oH 'u''e'"),
   ("Dujvetlh 'oH nuq", "Dujvetlh 'oH nuq'e'"),    -- the Morska officer, Star Trek VI
   ("tlhIngan ghaH wa'", "tlhIngan ghaH wa''e'")]  -- Okrand's notes for Star Trek V, HolQeD 8:4

#guard missingSuffix.all fun (line, fixed) =>
  !accepts (tokenize line) && morskan line && accepts (tokenize fixed)

/-- Every other sentence in the message, with Okrand's name spelled in Klingon.
The greeting, "Klingons of Kronos, sons and daughters of Kahless", is a noun phrase. -/
def rest : List String :=
  ["tera'vo' SarI'", "marq 'oqranD jIH", "De' potlh vIlab",
   "may' ghe'naQ lumuchrup tera'nganpu'", "ghorgh lumuch",
   "poH tuj bI'reS nungbogh wa' jaj qeylIS DIS chorghvatlh loSmaH jav qaStaHvIS",
   "ghe'naQ Daqvo' QInvam wIlab",
   "wanI'vam Dun luleghlaHmeH tlhIngan SuvwI' Duypu' bongeH 'e' lutul tera'nganpu'",
   "qeylIS wIquvmoHtaHvIS chetlhej wIneH", "qa' wIje'meH maSuv", "Qapla'"]

#guard rest.all fun line => accepts (tokenize line)
#guard classify (tokenize "Qo'noS tlhInganpu', qeylIS puqloDpu' puqbe'pu' je") == .phrase

end Homeworld
