# Grammar, proofs and corpus results

[Project overview](README.md) · [Modeling decisions](DECISIONS.md) · [Outstanding examples](OUTSTANDING.md)

## Try it

With [Elan](https://github.com/leanprover/elan) installed, run these commands
to build the project and parse your first sentence.

```sh
git clone https://github.com/blader/klingon-lean.git
cd klingon-lean
lake build
lake env lean --run Main.lean "bIQongtaHvIS paqmey DIlaD"
```

`bIQongtaHvIS paqmey DIlaD` means “While you sleep, we read books.”
The first verb has a second-person singular subject. Its continuous suffix
`-taH` licenses `-vIS`. The main verb agrees with a first-person plural
subject and the overt plural object `paqmey`.

## Explore the grammar

```sh
lake env lean --run Main.lean -- --word "bIQongtaHvIS"
lake env lean --run Main.lean -- --lookup "paq"
lake env lean --run Main.lean -- --sounds "tlhIngan Hol"
lake env lean --run Main.lean -- --meaning "bIghungchugh yISop"
lake env lean --run Main.lean -- --template "... X law' ... X puS"
lake env lean --run Main.lean -- --check "jIQong. bIQongtaHvIS. yIpIv!"
lake env lean --run Main.lean -- --orders "paqmey laD"
lake env lean --run Main.lean -- --morska "tlhIngan ghaH yaS"
lake env lean --run Main.lean -- --context "bISop. 'e' vISov."
lake env lean --run Corpus.lean
lake env lean --run Extra.lean
```

The project uses Lean 4.19.0 and its standard library. The build needs no
network after toolchain installation. The interpreter runs the CLI directly.
Keep the extra `--` before options to pass them through Lean.

The default view shows up to three trees per sentence. Use `--all` for every
reading. Use `--check` for long texts. It preserves grammatical categories
while discarding duplicate derivations, which can be exponentially numerous.
Case matters. The CLI accepts straight or curly apostrophes and ConScript
pIqaD letters. A suitable font is needed to display the latter.

## Construct a sentence

```lean
import Klingon
open Klingon.Language

def examplePlan : Plan :=
  .attach .subordinateBefore
    (.verb "Qong" ["taH","vIS"] ⟨.ordinary,some .secondS,none⟩)
    (.attach .object (.noun "paq" ["mey"] .thirdP)
      (.verb "laD" [] ⟨.ordinary,some .firstP,some .thirdP⟩))

#eval examplePlan.surfaces
-- [["bIQongtaHvIS", "paqmey", "DIlaD"]]
```

`Plan.sentences` preserves distinct analyses of the same surface.
`Plan.literal` supplies an arbitrary constituent. `Plan.attach` combines
constituents recursively. A plan with incompatible features yields no trees.

## What the proofs cover

| Module | Checked result |
| --- | --- |
| [Segmentation](Klingon/Segmentation.lean) | For any inventory of nonempty strings, the segmenter returns precisely the inventory sequences spelling the input. |
| [Phonology](Klingon/Phonology.lean) | [scan_iff](Klingon/Pronunciation.lean) characterizes all and only regular syllabifications of the input characters, including ambiguous segmentations. The module also computes IPA, default stress and pIqaD. |
| [Agreement](Klingon/Base.lean) and [morphology](Klingon/Morphology.lean) | Ordinary `lu-` marks exactly third-person plural acting on third-person singular. Fixed suffix slots strictly increase. The regular rules entail continuous aspect for `-vIS`, a plural subject and no direct object for noncausative `-chuq`, and either a body tag or generic `latlh` for nominal `-Du'`. |
| [Chart](Klingon/Chart.lean) | For any grammar of nonempty lexical spans and binary rules, chart membership is equivalent to an inductive derivation. Caching and category deduplication preserve membership. There is no fixed sentence-length or nesting limit. |
| [Language](Klingon/Language.lean) | `parse_correct` characterizes every returned tree by well-formedness, exact token yield and complete category. `accepts_iff` equates the category recognizer with existence of a full tree. |
| [Generation](Klingon/Generate.lean) | Every generated tree is well formed. Every generated complete sentence parses back to the same tree. Conversely, the generator reconstructs every accepted tree from its lexical spans and rule names, preserving the original analysis among possible alternatives. |
| [Meaning](Klingon/Meaning.lean) | Composition preserves suffix scope. Roles retain lexical senses and agreement. Conjunction, inclusive and exclusive alternatives, conditionals and direct negation have truth conditions relative to an interpretation. |

[Context](Klingon/Context.lean) derives possible imperative frames for clipped
commands, handles the Morskan copula, annotates recorded idioms and checks
the previous parse tree for sentence-pronoun replies. Negative suffixes scope
over the grammatical frame and overt arguments. The truth of the resulting
predicate depends on the interpretation.

[Syntax](Klingon/Syntax.lean) implements object–verb–subject order, omitted
arguments and unmarked plurals, attributive verbs, possessive phrases,
noun and sentence coordination, address, numbers, time expressions, verbal pronouns,
topic and oblique marking, questions, wishes, toasts, indirect objects,
comparatives, quotations, relative heads, purpose clauses, conditionals,
temporal and causal clauses, and sentence objects with `'e'`, `net` and
`neH`. [Usage](Klingon/Usage.lean) separates phrases, marked variants
and schematic teaching templates from regular sentences.

[Examples](Examples.lean) checks parsing and generation on the same grammar.
For example, `Duj` can be singular or plural. The tests verify which
object number the verb licenses in each of two sentences and build
the singular reading from a generation plan.

## Audit

The [base data](data/lexicon.tsv) contains every row of the pinned
[boQwI' snapshot](https://github.com/De7vID/klingon-assistant-data/tree/62007fec5d29cb13d9189cb2a406287c131bcf56).
Its 6,531 records comprise 5,878 lexical entries, 95 affix records and
558 sentences or phrases. The data includes extra, hypothetical, regional,
slang and teaching entries. Their source labels and tags are retained. The lexical audit includes all 32 hypothetical records. The regular parser filters them out, keeping independently attested homonyms.

The [supplement](data/additions.tsv) adds 163 entries, including all 54
distinct headwords found under qepHom 2026 in the
[KLI index](https://www.kli.org/about-klingon/new-klingon-words/).
Of those, 35 add a new spelling and part-of-speech combination and 19
supply a further sense or usage. Earlier additions include compounds,
alternative spellings and names. Glosses are short and grammatical tags
are modeling decisions. See [data provenance](data/NOTICE). To regenerate
the base TSV, [additional examples](data/examples.txt) and [source evidence](data/review.tsv), run `python3 data/import.py` from this directory.
The importer verifies the archive digest before writing.

| Measurement | Result |
| --- | ---: |
| Lexical entries recovered under their own sense | 6,041 / 6,041 |
| Single-token lexical records with regular syllabification | 4,872 / 4,890 |
| Prefix records, including zero | 29 / 29 |
| Noun suffix records, including two numeral endings | 28 / 28 |
| Verb suffix records, including four rovers and two informal contractions | 38 / 38 |

The 26 ordinary noun suffixes occupy five classes. The 32 fixed verb
suffixes occupy nine. The four rovers are checked separately.
`-luH` and `-la'` are confined to the marked recognizer.

[Corpus](Corpus.lean) checks all 558 sentence records without admitting
sentence entries as lexical rules. A record with multiple utterances gets
the least complete result across its utterances.

| Result | Records |
| --- | ---: |
| Complete sentence readings | 523 |
| Isolated phrases or dependent clauses | 19 |
| Marked constructions | 10 |
| Schematic readings only | 4 |
| Unresolved by the grammar | 2 |

Twenty records contain template tags, placeholders or ellipses. Excluding
those leaves 512 complete parses among 538 records. The corpus informed
development. These are recognition counts, not held-out accuracy. A parse
can have the wrong sense or attachment. The 18 syllabification exceptions
are printed by the audit and include proper names, special spellings,
punctuated exclamations and archaic forms.

The two outstanding records are traceable to the source. Its notes describe
[ghIj qet jaghmeyjaj](https://github.com/De7vID/klingon-assistant-data/blob/62007fec5d29cb13d9189cb2a406287c131bcf56/mem-04-gh.xml)
as archaic, and flag [maghoS](https://github.com/De7vID/klingon-assistant-data/blob/62007fec5d29cb13d9189cb2a406287c131bcf56/mem-27-extra.xml)
as an agreement error in the Nimbus III example. The test suite checks the
corrected form `wIghoS`.

The 10 marked readings include a command with plural `yI-`. The dictionary
[flags the command](https://github.com/De7vID/klingon-assistant-data/blob/62007fec5d29cb13d9189cb2a406287c131bcf56/mem-20-y.xml#L6164-L6207)
as an error under standard agreement. The [2002 KLI discussion](https://www.kli.org/tlhIngan-Hol/2002/September/msg00414.html)
quotes Marc Okrand's description of this variation among younger speakers.
[younger_difference](Klingon/Morphology.lean#L66-L74) characterizes the exact
change to prefix licensing. The [singular case](Klingon/Morphology.lean#L79-L87)
proves both settings permit exactly the same prefixes when the grammatical
object is third-person singular. The optional rule runs in the marked
recognizer. The analyzer makes no inference about a speaker’s age.

## Additional evidence

[Extra.lean](Extra.lean) evaluates 733 distinct strings marked as sentences in
the example fields after removing exact duplicates of the base sentence rows.
These include passages, untranslated names, captions, algebraic templates
and editorial variants. Record-level deduplication does not imply that every
individual clause is new. These examples informed development.

| Additional record classification | Count |
| --- | ---: |
| Complete sentence readings | 616 |
| Phrases | 84 |
| Marked usage | 3 |
| Outside those grammars | 30 |

Three of the 30 have a separate schematic reading with `--template`.
[Outstanding cases](OUTSTANDING.md) links every record to the source and
the decision. [DECISIONS.md](DECISIONS.md) covers all 183 indexed source
matches in 48 groups plus the modeling and corpus questions. The 174
executable checks in Examples.lean run with `lake build`.

## Checked against Okrand's texts

A corpus of good sentences cannot show what the grammar wrongly accepts.
[Examples](Examples.lean) also holds 76 sentences that Marc Okrand's
books, interviews and posts allow and 75 that they rule out, each with its
source. The grammar agrees with all 151. The list was used to correct the
grammar, so it is a regression test and not an estimate of accuracy.
[DECISIONS.md](DECISIONS.md#rulings-from-okrands-texts) explains the choices.

## Limits of the formalization

The theorems quantify over the encoded rules. They cannot establish that
those rules coincide with every judgment a Klingon speaker would make.
The lexical relation uses executable dictionary lookup and morphology.
Segmentation has an independent completeness proof. Linguistic correctness
of lexical tags, valency, and all affix interactions remains empirical.

Coverage of dialects, archaic and clipped speech, productive coinages,
idioms, prosodic variation and discourse is partial. Recipient verbs and
several time expressions use explicit lexical lists. Some compounds are
stored as whole units. The semantic interpretation leaves lexical facts,
reference, tense inferred from context and many grammatical relations to
the caller. The model can both overgenerate and undergenerate.

## References

- [Klingonska Akademien pronunciation and stress](https://klingonska.org/dict/intro.html), [prefix tables](https://klingonska.org/dict/tables.html) and [suffix guide](https://klingonska.org/dict/suffix.html)
- Klingon Language Institute lessons on [word order](https://www.kli.org/duolingo/express-an-action/), [agreement in commands](https://www.kli.org/duolingo/give-commands/), [recipients](https://www.kli.org/duolingo/indicate-recipients/), [questions](https://www.kli.org/duolingo/ask-questions/) and [numbers](https://www.kli.org/duolingo/use-numbers/)
- Klingon Language Institute lessons on [relative clauses](https://www.kli.org/duolingo/use-relative-clauses/) and [sentence objects](https://www.kli.org/duolingo/say-what-you-know/)
- [ConScript pIqaD encoding](https://writingsystems.info/scrlang/unicode/piqd-unicode/)
- [Morskan sound changes and grammar](https://klingonska.org/piqad/) and [clipped commands](https://www.kli.org/tlhIngan-Hol/2006/December/msg00097.html)
- [Comparisons](https://www.kli.org/duolingo/make-comparisons/) and [time expressions](https://klingonska.org/ref/time.html)
