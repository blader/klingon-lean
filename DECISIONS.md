# Unresolved questions and modeling decisions

A parser decision answers “what should the program do?” It does not settle a disputed fact about Klingon. The [KLI grammarian syllabus](https://www.kli.org/activities/klcp/pab-pin-grammarian/) explicitly includes unsettled matters. The proofs below apply to the encoded grammar. Speaker judgments supply separate evidence.

I give a specific attestation priority over a broad rule for that construction. I keep uncertain extensions out of the regular grammar where there is a narrower supported reading. Where the evidence supports several readings, the parser keeps them. When a choice would require inventing a fact, the decision is to leave that fact unspecified.

[Outstanding examples and individual dispositions](OUTSTANDING.md) · [Grammar and audit results](REFERENCE.md)

## Scope of the review

[review.tsv](data/review.tsv) identifies 183 hits in the English notes, editorial notes and definitions of the pinned source. The [importer](data/import.py) contains the search pattern and reproduces the evidence index. Each number below refers to a hit, including repeated words in the same sentence. The TSV gives the XML file, base lexicon row, headword, field, offset and matched term. Find the corresponding XML in the [source snapshot](https://github.com/De7vID/klingon-assistant-data/tree/62007fec5d29cb13d9189cb2a406287c131bcf56). This is an audit of identifiable questions. The search cannot find every implicit disagreement or every question in sources outside that snapshot.

“Implemented” means a grammar or lookup behavior. “Interpretation” records a recommended reading for a person or semantic model. “Open” means a specific ambiguity or missing rule remains. A recommendation does not impose a semantic filter on the parser.

## Grammar and usage

| IDs | Question | Decision and grounds |
|---|---|---|
| 1 | How does the three-stage roar expression attach to the verb? | Open. Retain the idiom as a whole. No general rule for sequences of intensifying nouns follows from it. |
| 2,15,39,46,159,160 | Which plural follows a sex, creature, or generic referent? | Implemented. Permit speech-capable and general plurals for the ambiguous nouns. Permit body-part agreement for latlh when it stands for body parts. Ordinary body terms require the body tag for -Du'. |
| 16,153 | Is De'chel an independent adverb? | Implemented. Its attested function and dictionary label justify adverbial use. Keep the unabbreviated construction too. |
| 26 | What does ghuS imply without an object? | Interpretation. Supply torpedoes only as a defeasible contextual default. The parser leaves the object implicit. |
| 29,32,51,52 | Does a reporting verb take the quotation as a direct object? Does ja' take the addressee? Can maq omit 'e'? | Implemented in part. Allow direct quotation with jatlh, ja', jang and tlhob, and ordinary argument agreement for a stated addressee. With jatlh the prefix never agrees with the quotation. Do not require lu- solely because there is a quotation. Keep maq outside the exception until the isolated example is clarified. |
| 33 | Which participant is included by postverbal je? | Open. Preserve focus without assigning it uniquely to subject or object. Context selects the reading. |
| 35,36,37 | Does jolbogh change who is transported? | Retain ordinary argument direction. The translation alone cannot license a new passive rule. |
| 40,43,47,66,77,114,115,118 | Can leD, lIb, lol, natlh, pet, tew or tIr modify a noun? | Implemented. Use the individual sense's quality tag, including the slang quality sense of natlh. Keep untagged lIb available only in the marked analysis. No general conversion of intransitives to adjectives. |
| 44 | Who initiated sharing with lIn? | Interpretation. Leave initiative unspecified. Argument position alone does not settle it. |
| 48,61,116,117,119,120,151,152 | Can singulars be reconstructed for collective forms, rails or holodeck maneuvers? | Do not infer new lexical senses by stripping a plural or dividing a compound. Keep recorded collective agreement and retain independent homonyms. |
| 49 | Is lo'laH a lexical quality or lo' plus ability? | Keep both decompositions where licensed. The lexical adjective and the productive ability reading need different analyses. |
| 50 | Is missing lu- regular? | Implemented. Require it under the regular paradigm. Try omission in the marked grammar. |
| 57,62,144,145 | Are fins, detached shells and membranes body parts? | Follow the body tag for the recorded anatomical sense. Context may require a different sense for equipment or material. No inference that every membrane takes -Du'. |
| 63,126,127,128 | What parts of speech are nan and vItHay'? | Use the source verb and noun labels respectively. Do not infer an independent noun Hay' from a compound. |
| 73 | Does nga'chuq describe a single participant? | Require a plural subject for the uncaused reading, following the later clarification. Do not treat its lexical ending as proof that every similar stem is productively reciprocal. |
| 76 | Does pagh permit an underspecified alternative? | Use exclusive disjunction for the sentence connective and inclusive disjunction for qoj. Uncertainty about which alternative holds is separate. |
| 79,80 | Does pIH describe the suspicious person or the target of suspicion? | Prefer the experiencer for the quality sense. Keep the separate transitive expectation sense. Semantic roles beyond the frame remain open. |
| 89 | Is qu' literal or slang? | Retain both lexical readings. A bare spelling does not decide register. |
| 91,96,101,102,130,131,134 | How do Qeq, reS, SoD, voQ and vov select arguments? | Use ordinary reciprocal syntax for Qeq and avoid inferring new targets. Prefer a spell with reS and a person with vov. Keep SoD transitive per its entry and voQ intransitive. The two preferences are interpretations, not enforced object classes. |
| 93,94,88,150 | Where do range markers go and does the whole interval count? | Implemented for days. Paired rav and 'aqroS introduce bounds. A pair followed by qubbID denotes the stretch. A standalone minimum may follow a noun. The general measure grammar remains incomplete. |
| 108,109 | Is tagh transitive? | Allow both frames. When there is no initiating agent the process can be the subject. |
| 124,20,65 | Does tlhuch exhaust a supply or tire a person? | Keep the general gloss. Avoid identifying it with either narrower predicate without context. |
| 129 | Does vogh require -Daq? | The later confirmation recorded in the entry permits bare locative use. Allow it as a sentence adjunct. |
| 148 | Is 'an a single verb? | Preserve the homonyms distinguished by the later source. Do not force one derivation on both. |
| 161 | Is negated first-person -vIp taboo? | Allow it grammatically. Speaker etiquette is a separate judgment. |
| 162 | Does -lu' imply a particular hidden person? | No. Use an indefinite frame and its own agreement table. |
| 163 | May -jaj follow aspect? | Allow attested -taHjaj. Reject other type 7 plus -jaj combinations in the regular rule pending evidence. Do not infer social appropriateness of a toast. |
| 164,165 | Does -Ha' always mean a logical opposite? Can attributive verbs take more than -qu'? | Preserve undoing or faulty performance as a scoped operator. Permit attested -Ha', -be' and -qu' on attributive qualities. |

## Lexical and contextual interpretation

| IDs | Question | Decision and remaining uncertainty |
|---|---|---|
| 3,17,56,83 | What do bIreQ, DIlyum, may and geometrical puj designate? | Preserve the recorded labels. The nature of bregit, mineral identification, sense of fair and exact geometrical property remain open. |
| 5,7,28,38 | Does context select a challenge, emergency compound, vessel or location? | Yes. Keep the fight and verbal-contest readings, retain compound order, and do not identify a dark vessel or engine-control station solely by spelling. |
| 8 | How broad is mathematical chav? | Keep the attested mathematical use without inferring every technical use of “function”. |
| 9,100 | Can cheb or SIr'eq be converted to SI units exactly? | No exact conversion asserted. The physical interpretation and calibration are insufficiently specified. |
| 18,42,55,147 | What are the neutral term behind DIngwI', regions of ley' and mavje', and technical name behind 'alwI'? | Unknown. Retain register information and avoid inventing names or locations. |
| 21,22,23 | Do digital marks count as ghItlh? | Preserve the broad marking and drawing senses. Do not require ink or assume every digital representation counts as writing. |
| 30,31,138,139,140,141,142,143 | How do jaw and joH, or yejHaD and yej'an, differ? | Keep separate entries. Size is a tendency for the organizations, not a threshold. Shared syllables do not establish a common root. |
| 58,59,64,103,158 | Must panels be square, comics have several panels, posts bear weight, or furniture have drawers installed? | No such requirements in the model. The notes explicitly allow contextual variation. |
| 68,75,155,156 | Are quantity, time or status unknown to the dictionary? | These entries themselves express underspecification. Leave the quantity, temporal direction or status as a variable. |
| 74 | Does ngIp entail taking the car away? | No extra entailment without contextual evidence. |
| 82,98,110 | Can an animal be an athlete, what size selects Sawqe', and is an air corridor taw or He? | Keep the recorded athlete class. No sharp size cutoff. Prefer He for an abstract course and leave the air-corridor distinction open. |
| 85,125 | Is qa' the best translation in every spiritual context? Is the toe wish a blessing? | Use the recorded spirit sense and retain the wish. A more precise equivalent and the intended social force remain unconfirmed. |
| 104,135,136,137 | Does an idiomatic group, row or jury require a special interpretation? | Prefer the documented collective sense. Use wIyqap if typical row count is unknown. Context can disambiguate a jury from other decision makers. |
| 173,174 | How broad is meyvaQ? | Retain the general recorded gloss without specifying a unique object. |

## History, source attribution and false positives

| IDs | Question | Decision |
|---|---|---|
| 4,6,11,13,14,25,34,53,69,72,87,95,122,132 | Are proposed origins for bIS'ub, borgh, choljaH, Daqturaq, gho''ong, jejSIp, marvargh, nughI', qelpIngan, qey'Hav, rayQeD, tlhIn and voQSIp established? | No. Preserve the full lexical forms. Do not create a morpheme, place name or borrowing direction from resemblance. |
| 10,70,81,182 | Who supplied the chel example, num material, pIqaD convention and yIghoSDo' expression? | Preserve the recorded source distinctions. Treat ConScript as an encoding convention. Avoid claims of personal approval or origin. |
| 24,54,60,67,90,97,105,106,107,133,157,166,167 | Should inconsistent spelling, a translation choice, naming puzzle or possible pun change grammar? | No. Keep source spellings. The origins of the ghIv variant, March translation, mIStaq, neghvar, Qa'Hom, rom'IS, Suto'vo'qor, vorcha', 'ul gho, qo'qo and tanje'rIn remain historical questions. |
| 27,78,84,111,168,169,170,171,172,175,176,177,178,179,180,181,183 | May an unattested component be used independently? | No productive root by inference. Exclude entries tagged hyp from regular lexical parsing while retaining lookup. This covers possible HomHap, roS and qav analyses, the opaque tawI'yan construction and the indexed bound elements. Independently attested homonyms remain available. |
| 12,41,45,86,92,99,146,149,154 | Do palm orientation, pivot, actual door, head returning upright, vocal content, printing, farming, storeys or pipe contents define a new restriction? | No. “Whether” introduces explicitly allowed variation or a contextual preference in these notes. |
| 19,71,112,113,121,123 | Does “contradict”, “debate” or “speculative” indicate a disagreement? | No. These hits occur in lexical meanings or a publisher description. |

## Decisions for utterances

The ordinary corpus, the fragment recognizer, the marked grammar and templates have different success conditions. The [audit](Corpus.lean) always tries the ordinary grammar first. It reports a less specific classification separately. The separate [additional audit](Extra.lean) uses the examples field of lexical entries. It tests whole records, including passages and notation. An unrecognized record may contain several good sentences.

| Question | Decision |
|---|---|
| Does the old formula ghIj qet jaghmeyjaj establish a productive rule that puts -jaj on a noun? | No. Return the attested archaic meaning in --context. No modern derivation. The source explicitly identifies it as archaic. |
| Does lojmItmey yISam have a reading despite the editorial correction? | Yes, in the marked register. [KGT pp. 140–141, quoted in the KLI archive](https://www.kli.org/tlhIngan-Hol/2002/September/msg00414.html) describes some younger speakers extending yI- to third-person plural objects. The standard imperative keeps tI-. The theorem [younger_difference](Klingon/Morphology.lean#L66-L74) pins down the affected frames. |
| Does nImbuS wej maghoS override agreement? | No. The source flags the prefix. Keep wIghoS as the standard correction. |
| Should an X or ellipsis be a valid noun in text? | Only the template checker may supply missing categories. It handles the comparative, X neH yughmoH, a missing locative, and an omitted topic. Ordinary punctuation stripping can still leave a grammatical fragment. |
| Are incomplete phrases or nonstandard readings proof of sentence recognition? | No. Preserve their distinct result classes, even when an utterance works conversationally. |
| Should register relax every construction? | No. Track omitted lu-, informal indefinite ability, stative commands, archaic -vIS, mixed-person coordination, a conjunction before the last noun, regional and poetic noun suffixes, -ghach on a bare verb, relative clauses with no head noun, playful comparatives, bare subjects of “to be” and 'e' with a verb of saying separately. These analyses do not assert speaker approval. |
| Are all forms of clipped speech recoverable? | No. Restore possible imperative frames only where a verb survives. A bare object such as a target requires context to infer the missing action. |
| Does Morskan pronunciation determine a unique standard spelling? | No. Final H deletion is many-to-one. Compute forward spellings. Allow unmarked subjects of copulas on standard-spelled input. Other dialect changes require separate evidence. |
| Can an idiom be translated by composing its words? | Display attested idiom, proverb and archaic senses alongside literal parses. Exact lookup is not a proof of productive syntax or an inference about paraphrases. |
| What does a sentence pronoun refer to across a stop? | Try the immediately preceding complete reading. Preserve its actual tree in the combined analysis. Do not guess a distant antecedent. |
| How should negation scope over subject and object? | Put agreement and bound arguments inside verbal operators. Interpret outer -be' as logical negation. Keep lexical modality, causation, evidence and aspect sensitive to the supplied interpretation. |
| Are location, ability to speak, animacy and verb selection derivable from spelling? | No. Respect sense tags and explicit exceptions. Do not infer real-world facts from a syntactic reading. New names need lexical evidence. |
| Do spelling collisions force one gloss? | No. The generator deduplicates surfaces separately. A lexical sense, a productive derivative, and a name can share a spelling. |
| Does formal correctness imply all Klingon speakers agree? | No. The parser, generator and sound analyzer quantify over the encoded rules. The source makes no exhaustive claim about every acceptable expression, dialect, utterance context or interpretation. |

## Rulings from Okrand's texts

These come from *The Klingon Dictionary* (TKD), *Klingon for the Galactic Traveler* (KGT), HolQeD interviews and newsgroup posts, read in the [Klingonska Akademien archive](https://klingonska.org/canon/). [Examples.lean](Examples.lean) tests each one.

| Question | Decision | Source |
|---|---|---|
| How is a state commanded? | With -moH or -choH. Allow yItaD and petaD, “don't move”, as idioms. Bare commands such as yIpIv stay marked. | KGT pp. 20, 117 |
| Can -be' appear in a command? | Only inside a cause, as in HIleghbe'moH. It never means “don't”. | TKD 4.3, qep'a' 24 (2017) |
| Can ghuS take -rup? | No. | TKD 4.2.2 |
| Which nouns refuse -Daq? | naDev, Dat and pa' “there”. pa' “room” takes it. | TKD 3.3.5 |
| Can body parts take -mey? | Marked. TKD says poets do it. | TKD 3.3.2 |
| Can location nouns take possessive suffixes? | Marked for 'em, bIng, Dung, retlh, tlhop and joj, since only the Sakrej region does it. The compass nouns take them everywhere. | KGT p. 24, HolQeD 8:4 |
| Can a pronoun possess a noun? | Only to locate something, as in jIH 'em, “behind me”. | TKD 5.1, KGT p. 24 |
| Which pronouns fit which nouns in “to be”? | ghaH and chaH for beings that can speak, 'oH and bIH for the rest. A noun with a plural suffix needs a plural pronoun. Names and nouns the dictionary leaves unclear fit both. | TKD 3.3.2, 5.1 |
| Do numbers act as nouns? | Yes, including multiword numbers. After a noun they label it: DuS wa', “tube number 1”. A noun is counted once. | TKD 5.2 |
| Which verbs need a plural subject? | nIb, rap, paw' and nga'chuq. Okrand thought quq did too, but *paq'batlh* uses it with a singular, so it is not enforced. | HolQeD 7:4 |
| Which verbs introduce a quotation? | jatlh, ja', jang and tlhob. Exclude ghel. | TKD 6.2.5, HolQeD 7:4, *Power Klingon* |
| Can 'e' stand for reported speech? | Marked. TKD bars it with verbs of saying. Asked about indirect quotation, Okrand said “It could.” | TKD 6.2.5, HolQeD 7:4 |
| Where does qar'a' go? | Before or after the subject. | TKD addendum 6.4, KGT p. 34 |
| Can HoQ describe a noun? | Yes, against the dictionary's plain intransitive tag. | HolQeD 12:3 |
| Can wa'DIch precede what it describes? | As an adverb, “first”. As an ordinal it follows the noun. | SkyBox card S15 |
| Can a relative clause stand without a noun? | Marked. One attested case, Dajatlhbogh. | *Star Trek: Klingon* (1996) |
| Can other opposites replace law' and puS? | Marked. When one opposite is valued more, it must come first. | KGT pp. 178–180 |
| Can a syllable end in ow or uw? | No. | TKD 1.2 |

Open questions the texts did not settle:

- TKD only suspects that -oy takes a glottal stop after a vowel, so the parser does not require one.
- No source found says whether two quality verbs can describe one noun. The parser allows it.
- HIleghbe'moH is the only example given of a command with -be'. Limiting the pattern to -moH is an inference.
- 'urISva' (a ship in *Star Trek VI*) and navHablI' (“fax”, in HolQeD 5:2) are not in the dictionary snapshot and were not added.

## Additional example investigations

Numbers in this table are **line numbers in [examples.txt](data/examples.txt)**, independent of the source-hit IDs above. Each row records the ambiguous part, rather than asserting the whole passage is invalid. This includes earlier misses even when a later rule now handles them.

| Lines | Question | Decision |
|---|---|---|
| 1,52,177 | Should English card labels be Klingon words? | No. GO, Chance, Community Chest and MONOPOLY require explicitly licensed foreign names or a quotation analysis. Do not turn unknown spellings into unrestricted nouns. |
| 22,30,286,544 | Can discourse-initial conjunctions, adverbs and fragments stand alone? | Keep oblique fragments and dependent continuations in phrase analysis. Do not supply an unexpressed main predicate. |
| 42,72,73,255,572 | Can a day, the span of two days or a measured offset act as an adjunct? | Yes. Add day names, optional je in day spans, unspecified future days, and ret and pIq after measured intervals. |
| 198,628 | Do identical, equal or qualified comparisons use the bare inequality formula? | Permit matching suffixes on both scales. Allow repeated scales, rap and nIb for equality and pIm for unequal qualities. Keep the two quality stems identical. |
| 265 | Where does neHHa' attach? | Allow postposed focus, parallel to neH. |
| 355,488,713 | Can a generic noun or an epithet denote a participant? | Yes. Permit the language-user plural on latlh and inflection of an epithet used as a noun. |
| 418 | Who is plural in a causative reciprocal? | The affected participants can be the plural object. Preserve the no-object requirement in the theorem only for noncausative reciprocals. |
| 51,191,217,218 | Are A, B, X and Y actual roots in rhyme and complement formulas? | No. These are metalanguage. The template checker gives A and B nominal roles, X a nominal, quality or clause reading, and Y a predicate frame with a propositional object. Bare juxtaposition after Sachuq still lacks an explicit coordination marker. |
| 78 | Does a compass noun following a location need another locative? | Allow the three basic directions after a bare reference noun as an adjunct. |
| 107,347 | Do aspect-marked matrix verbs in sentence-object examples overturn the usual restriction? | Retain the conservative restriction. The evidence includes -taH and -ta' on matrix predicates. A general exemption would also admit the negative controls. The exact distribution remains open. |
| 127 | Can maq introduce a bare clause? | Do not infer a general rule from one ambiguous report. See source hits 51–52. |
| 145,168,501,512 | Can a second clause begin with ghIq or vaj without 'ej? | Yes. Parse consecutive clauses with these adverbial signals. Do not turn the adverb itself into a conjunction. |
| 153,451,570,626 | Do poetic juxtapositions, a comparison by emphasis or consecutive predicates license arbitrary bare concatenation? | No. Preserve individual clauses. The poetic grouping, line breaks and inferred links remain open without a general grammar of the construction. |
| 196,438 | Should a hyphen between labels and values be a syntactic operator? | No. These are captions or price displays. Retain their notation and avoid inferring verbal predication. |
| 215,277,316,539,604 | How are names, quotations and vocatives distinguished? | Allow a known name beside a second-person predicate and a comma-delimited address. Without a comma, allow common-noun address only for endearments and before a command with a first-person object. Unfamiliar DI'qar and the nickname jIm remain ambiguous. Preserve the existing verb sense of jIm. |
| 221,670 | Can numerals be written using decimal digits? | Recognize decimal numerals. Do not infer a missing beneficiary or monetary unit in a price caption. A following numeral is not automatically an indirect object. |
| 325,573 | Are slashes and parenthesized suffixes pronounced? | No. These record alternatives. Read vIlo' and vItuQ separately and treat -mey as optional in the printed example. The parser does not silently expand all editorial markup. |
| 351 | Can -Ha' follow -rup? | Keep -Ha' immediately after the stem. The problematic example alone is insufficient to generalize the order. |
| 360 | Can adjacent locatives separated by a comma belong together? | Yes. Permit two oblique constituents to form an adjunct. |
| 550 | Is a nested conditional with wa' and an implicit argument unambiguous? | No. Duration, scope, numeral placement and the zero-marked predicate require a full derivation. Do not force a reading from the translation. |
| 561 | Is the named principle pIj tay'taH Doch pIm a proposition or a quoted object? | Keep the attestation. Do not let arbitrary finite clauses act as nominal objects of num without a marker. |
| 597,598,680 | Should dates, spacecraft designations, foreign names and spelling variants be normalized automatically? | Preserve the source. Gregorian date syntax, embedded letters and numbers, Apollo and Columbia with suffixes, and DISpoH versus DIS poH need explicit orthographic treatment. |
| 615 | Can words before jatlh be quoted instead of agreeing with it? | Yes. An overt nominal before a speech predicate with a no-object prefix gets a quotation analysis. |
| 650 | Can the adverbial precede 'e'? | Yes. Allow adverbial plus sentence pronoun to attach as a complement marker. |
| 689 | Does wej Daqmey count objects or measure movement? | Allow numbered units as a measure adjunct. HeD stays intransitive. |
| 714 | How should the comma list, ro'qegh'Iwachab and lungIl combine? | Do not infer a new spelling or treat a bare list as ordinary coordinated arguments solely to obtain a parse. Keep the unresolved passage. |

## Pronunciation exceptions

| Question | Decision |
|---|---|
| Do chatlh!, chay'?, povjaj! and yIghoSDo'! have an illegal sound? | Trailing punctuation is metadata in normal reading. Keep it in the raw lexical audit. |
| Do pIqarD, qIrq, chIvay'bruqen, Sarbruqen, Saturn and vIranq establish new native codas or onsets? | Preserve the loan spellings. Their pronunciations need name-specific evidence. Do not generalize the clusters to native roots. |
| Do paq'batlh, paq'jachchu, paq'yav, paq'raD, paq'QIH, QIch'lut and tIq'ghob establish a productive glottal linker? | Retain the recorded forms. The regular syllable grammar does not assign an invented vowel or boundary. |
| Does HghHghHgh require vowel-free syllables? | Treat the laugh as an expressive vocalization and leave the native syllable rule unchanged. |
