# Klingon in Lean 4

A formally verified Klingon parser and sentence generator with [6,041 lexical entries](REFERENCE.md#audit). Written with Codex.

## A message to the Klingon homeworld

In April 2010, a [radio telescope in the Netherlands](https://web.archive.org/web/2012/http://www.u-theopera.org/official-invitation-sent-to-qo%E2%80%99nos) beamed an invitation to the Klingon homeworld. A Klingon opera was opening in The Hague that September. Marc Okrand, who created the language, translated the invitation and [recorded it](https://klingonska.org/canon/mtk.html).

One line says “The name of the opera is *’u’*.”

```lean
example : Sentence := ⟨"'u' 'oH ghe'naQ pong", by native_decide⟩
```

```text
error: tactic 'native_decide' evaluated that the proposition
  accepts (tokenize "'u' 'oH ghe'naQ pong") = true
is false
```

The next line, “*’u’* will be the first authentic battle opera performed on our planet,” fails the same way.

Standard Klingon marks the subject of “to be” with `-'e'`. Both lines leave it off. With the suffix, both compile.

```lean
example : Sentence := ⟨"'u' 'oH ghe'naQ pong'e'", by native_decide⟩
```

Both lines are grammatical as they stand in Morskan, a regional dialect that doesn’t use `-'e'` there (*Klingon for the Galactic Traveler*, p. 23). On the next page, Okrand says some speakers of the standard dialect “criticize speakers of the Morskan dialect for sloppiness.” He adds, “The critics are wrong.”

The parser was run on 2,674 distinct lines from an [archive of Okrand’s Klingon](https://klingonska.org/canon/) and the dictionary’s examples. Only two others fail the standard grammar and pass the Morskan one. One is `Dujvetlh 'oH nuq`, “What ship is that?” The officer at the Morska listening post says it in [*Star Trek VI*](https://klingonska.org/canon/1991-12-03-st6.txt).

A member of the Klingon mailing list [noticed the missing suffix](https://www.kli.org/tlhIngan-Hol/2010/July/msg00071.html) in July 2010. The [German Klingon wiki](https://klingon.wiki/De/NachrichtNachKronos) says Okrand left it off by accident, under time pressure.

[docs/Homeworld.lean](docs/Homeworld.lean) checks the whole message. Every other sentence in it compiles, with Okrand’s name spelled `marq 'oqranD`. The comparison covers grammar, not pronunciation.

## Your mother has a smooth forehead

`Hab SoSlI' Quch` is a [classic Klingon insult](https://github.com/De7vID/klingon-assistant-data/blob/62007fec5d29cb13d9189cb2a406287c131bcf56/mem-05-H.xml#L98). Klingons have ridged foreheads.

The parser finds a second reading.

| | `Hab` | `SoSlI'` | `Quch` |
| --- | --- | --- | --- |
| Your mother has a smooth forehead! | is smooth | your mother’s | forehead |
| Your happy mother is smooth. | is smooth | your mother | happy |

[`Quch`](https://github.com/De7vID/klingon-assistant-data/blob/62007fec5d29cb13d9189cb2a406287c131bcf56/mem-13-Q.xml#L8941) is a noun, “forehead,” and a verb, “be happy.” A noun in that position is something your mother has, and a verb describes her. Both are ordinary Klingon grammar.

Lean proves there is no third reading.

```lean
theorem no_third_reading (t : Tree) (wf : WellFormed t) (words : t.tokens = line)
    (full : t.cat.complete = true) : insult t = true ∨ compliment t = true
```

The proof counts “mother” and “mothers” as one reading, since Klingon doesn’t have to mark plurals. It covers the dictionary and grammar in this repository.

Worf has the same problem. His line “I am not a merry man,” `loD Quch jIHbe'` (*The Klingon Way*, p. 206), can also mean “I am not a man’s forehead.”

The code is in [docs/Mother.lean](docs/Mother.lean).

## Live long and prosper

```lean
example : Sentence := ⟨"yIn nI' yISIQ 'ej yIchep", by native_decide⟩
```

```text
error: tactic 'native_decide' evaluated that the proposition
  accepts (tokenize "yIn nI' yISIQ 'ej yIchep") = true
is false
```

That is the official Klingon for “Live long and prosper.” Okrand translated it for the [*Radio Times* in August 1996](https://klingonska.org/canon/1996-08-rt.txt).

The problem is the last word. In Klingon, a command to *be* something generally needs extra suffixes. You tell someone to make themselves prosperous, with `-'egh` (“oneself”) and `-moH` (“cause”). Okrand published [that rule](https://klingonska.org/dict/suffix.html) in 1997, on page 117 of *Klingon for the Galactic Traveler*. He also tells people to *become* something, with `-choH`, as in `yIjotchoH`, “Calm down!” (p. 20). `yIchep` has neither.

This version compiles.

```lean
example : Sentence := ⟨"yIn nI' yISIQ 'ej yIchep'eghmoH", by native_decide⟩
```

The Klingon Language Institute’s [lesson on commands](https://www.kli.org/duolingo/give-commands/) says leaving the suffixes off “would be incorrect and sound unusual.” It adds, “This is Klingon, not Vulcan!”

### Okrand’s other exceptions

| Command | Meaning | Source |
| --- | --- | --- |
| `yItuHQo'` | Don’t be ashamed | *The Klingon Way*, p. 24 |
| `yIyoH` | Be brave | *The Klingon Way*, p. 212 |
| `yI'Il` | Be sincere (given as a slip for `yI'el`, “Enter”) | *Galactic Traveler*, p. 189 |
| `yIHoj` | Be cautious | *Galactic Traveler*, p. 193 |
| `yIpIv` | Be healthy, get well | [Letter, March 1998](https://github.com/De7vID/klingon-assistant-data/blob/62007fec5d29cb13d9189cb2a406287c131bcf56/mem-20-y.xml#L5181) |

The book that states the rule breaks it twice. The only two commands in it that use both suffixes are the examples on page 117.

Okrand wrote that the suffixes are “generally” used, so these may be exceptions he would defend. The [dictionary](https://github.com/De7vID/klingon-assistant-data/blob/62007fec5d29cb13d9189cb2a406287c131bcf56/mem-16-t.xml#L365) already lists “Live long and prosper” and three of the lines above as violations. The two from *Galactic Traveler* turned up when the word analyzer was run over an [archive of Okrand’s published Klingon](https://klingonska.org/canon/).

[docs/Prosper.lean](docs/Prosper.lean) checks that the parser rejects all six lines and accepts each one once the suffixes are added. It also proves that in the regular grammar, every command built on a state verb contains `-moH` or `-choH`. The one exception is `yItaD`, “Don’t move!”, literally “be frozen,” which Okrand calls idiomatic (p. 117).

## Reproduce the results

With [Elan](https://github.com/leanprover/elan) installed, run the following. The project pins Lean 4.19.0 and uses only the standard library.

```sh
git clone https://github.com/blader/klingon-lean.git
cd klingon-lean
lake build
lake env lean docs/Homeworld.lean
lake env lean docs/Mother.lean
lake env lean docs/Prosper.lean
```

No output from the last three commands means every check passed. `native_decide` runs the compiled parser, so those checks trust Lean’s compiler as well as its kernel.

## More examples

<details>
<summary>Beaming up torpedoes in the Morskan dialect</summary>

### Who came aboard?

In Klingon, `cha` means “torpedoes.” The pronoun `chaH` means “they” or “them” and is reserved for [beings capable of language](https://www.kli.org/duolingo/say-when-an-event-was/). In the [Morskan dialect](https://klingonska.org/piqad/), speakers drop the final `H`.

A Morskan transporter operator says `cha vIjolpu'`. The model predicts two possible readings.

- `chaH vIjolpu'` means “I beamed them aboard.”
- `cha vIjolpu'` means “I beamed the torpedoes aboard.”

Change *I* to *we* and the ambiguity disappears.

![Predicted Morskan pronunciation. The two reports with “I” sound identical. With “we,” the people get cha DIjolpu' and the torpedoes get cha wIjolpu'.](docs/morska.png)

Klingon verb prefixes encode information about both the subject and the object. The word for torpedoes [takes singular agreement](https://www.kli.org/tlhIngan-Hol/2000/November/msg00201.html), however many are on board.

With *I* as the subject, the prefix `vI-` works for either object. With *we*, the operator [has to choose](https://www.kli.org/duolingo/use-prefixes/) between `DI-` for the people and `wI-` for the torpedoes.

### Nine pairs, one exception

A [Lean search](docs/Morska.lean#L114-L148) grouped 2,968 single-word noun and pronoun spellings by their predicted Morskan pronunciation. Nine pairs sounded alike.

In eight pairs, the two words can take the same grammatical number. For instance, `ghu` (“baby”) and `ghuH` (“alert”) can both be singular.

**Only `cha` and `chaH` force different numbers.** Whenever the verb distinguishes singular from plural, it also tells you which word you heard.

<details>
<summary>All nine pairs</summary>

| Without final `H` | With final `H` | Morskan pronunciation |
| --- | --- | --- |
| `cha` torpedoes | `chaH` they, them | `cha` |
| `ghu` baby | `ghuH` alert | `ghu` |
| `He` route | `HeH` edge | `he` |
| `Hu` zoo | `HuH` slime | `hu` |
| `jo` resources | `joH` lord, lady | `jo` |
| `po` morning | `poH` period of time | `po` |
| `QI` bridge | `QIH` damage | `HI` |
| `tI` vegetation | `tIH` ray | `tI` |
| `ya` tactical officer | `yaH` duty station | `ya` |

The table gives one gloss per spelling. The search includes all eligible noun senses. In Morskan, syllable-initial `H` becomes `h`, and syllable-initial `Q` becomes `H`.

</details>

### Which way are the torpedoes going?

Keep the verb [`ghoS` (“approach”)](https://www.kli.org/tlhIngan-Hol/2004/January/msg00295.html) fixed. “We approach them” and “We approach the torpedoes” sound different. Reverse the direction and “They approach us” sounds exactly like “The torpedoes approach us.”

With *you* instead of *we*, the pattern flips.

| Sentence | People | Torpedoes | Distinct? |
| --- | --- | --- | --- |
| We approach … | `cha DIghoS` | `cha wIghoS` | Yes |
| … approach us | `nughoS cha` | `nughoS cha` | No |
| You approach … | `cha DaghoS` | `cha DaghoS` | No |
| … approach you | `nIghoS cha` | `DughoS cha` | Yes |

*You* means one person here. Address the whole crew and the last row [merges again](docs/Morska.lean#L234-L241).

Under [standard agreement](https://klingonska.org/dict/tables.html), the verb tells you what’s being approached only if the subject is *we* or *they*. It tells you what’s approaching only if the object is *you* (singular) or *him/her/it*.

**No choice of person and number works in both directions.**

```lean
theorem never_both (p : Person) :
    ¬(distinguishesObjects p = true ∧ distinguishesSubjects p = true) := by
  cases p <;> decide
```

The [proof](docs/Morska.lean#L150-L165) checks all six possibilities for the other participant. It uses only the agreement rules. A [second theorem](docs/Morska.lean#L175-L202) shows that for any verb stem the model can pronounce in both directions, at least one direction has a shared pronunciation.

The [dictionary test](docs/Morska.lean#L204-L213) checked the pattern on 834 transitive verb stems. All 834 passed.

### Beam them up

Standard Klingon gives a transporter operator two distinct orders, `chaH tIjol` for people and `cha yIjol` for torpedoes. Even after the `H` disappears, the [verb](https://www.kli.org/tlhIngan-Hol/2007/November/msg00247.html) still distinguishes them.

Some younger Klingons also use `yI-` for plural objects. In [*Klingon for the Galactic Traveler*, pp. 140–141](https://www.kli.org/tlhIngan-Hol/2002/September/msg00414.html), Marc Okrand explains that an inherently plural noun still tells the listener there’s more than one. His example is `cha`.

If a speaker combines [both features](docs/Morska.lean#L44-L62), either order can come out as `cha yIjol`. Okrand’s point about the plural still holds. The uncertainty is about what to beam aboard.

### Reproduce the Morskan results

```sh
lake env lean --run docs/Morska.lean
```

This checks the proofs and prints all nine pairs and the full set of sentence comparisons.

<details>
<summary>How the examples were found and what the results cover</summary>

A Python search for spellings differing by a final `H` first turned up `cha` and `chaH`. The Lean search starts with the full set of 2,981 distinct single-word spellings tagged as nouns, including pronouns and excluding hypothetical entries. It groups them by sound before checking grammatical number. Thirteen spellings fall outside the regular syllable rules. The program lists them.

The examples are predictions from combining published rules. They keep the noun or pronoun explicit, use ordinary agreement for statements, and compare sound sequences without stress or conversational context. The command example assumes that a speaker uses both the regional pronunciation and the younger speakers’ prefix. Whether a listener would actually misunderstand the order is a question for speakers.

The verb scan uses single-word entries tagged `t` or `t_c`, with duplicates and hypothetical entries removed. It checks pronunciation after prefixing. The [parser and generator checks](docs/Morska.lean#L215-L241) also verify the intended roles in the approach examples.

</details>

</details>

<details>
<summary>Support for younger Klingons</summary>

```lean
def Frame.permits (f : Frame) (p : String) (younger : Bool) : Bool :=
  f.marker == some p || (younger && p == "yI" && f.marker == some "tI")
```

> yIvoq 'ach lojmItmey yISam.
>
> Trust, but locate the doors.
>
> Marc Okrand, *The Klingon Way*, p. 186

The [dictionary](https://github.com/De7vID/klingon-assistant-data/blob/62007fec5d29cb13d9189cb2a406287c131bcf56/mem-20-y.xml#L6164-L6207) flags `yISam` as an error. The object, `lojmItmey` (doors), is plural. Standard Klingon requires `tISam`.

For a single door, [the speaker’s age is provably irrelevant](Klingon/Morphology.lean#L79-L87).

![Both settings accept lojmIt yISam, “Locate the door.” Only younger = true accepts lojmItmey yISam, “Locate the doors.”](docs/doors.png)

```sh
lake env lean --run Main.lean -- --check "lojmIt yISam. lojmItmey yISam. lojmItmey tISam."
```

```text
lojmIt yISam  sentence
lojmItmey yISam  marked
lojmItmey tISam  sentence
```

`marked` means the sentence requires a variant rule. The other two follow standard Klingon grammar.

</details>

<details>
<summary>Object agreement and unmarked plurals</summary>

![Duj lulegh SuvwI'pu' means the warriors see the ship. Duj legh SuvwI'pu' means the warriors see the ships.](docs/ships.png)

The noun `Duj` can mean “ship” or “ships.” When the subject is plural, as it is here, the [prefix `lu-`](Klingon/Base.lean#L38-L44) on the verb marks a singular object.

```sh
lake env lean --run Main.lean "Duj lulegh SuvwI'pu'. Duj legh SuvwI'pu'."
```

The parser can look up `SuvwI'` (“warrior”) directly or derive it from `Suv` (“fight”) and `-wI'` (“one who does”).

</details>

<details>
<summary>Crossing your fingers</summary>

The [textbook rule for `-chuq`](https://klingonska.org/dict/suffix.html) (“each other”) requires a plural subject and no object. In 2021, [Okrand accepted](https://lists.kli.org/archives/list/tlhingan-hol%40lists.kli.org/thread/4L4J6OOP7WZBEEKCWQL6BGUBD5KRSN3U/) `nItlhDu' vIvechchuqmoH`, “I cross my fingers.”

The speaker is singular. The fingers are the object. With the [causative suffix `-moH`](Klingon/Morphology.lean#L173-L190), the sentence literally means “I cause the fingers to cross each other.”

</details>

## Proofs

[Parsing](Klingon/Language.lean#L86-L96) returns exactly the trees licensed by the grammar. [Generation](Klingon/Generate.lean#L73-L97) can recover each tree from its words and rule names, even when the sentence has several readings.

[CLI reference](REFERENCE.md#explore-the-grammar) · [Lean examples](Examples.lean) · [Corpus results](REFERENCE.md#audit) · [Grammar decisions](DECISIONS.md) · [Unresolved examples](OUTSTANDING.md)
