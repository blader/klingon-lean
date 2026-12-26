# Klingon in Lean 4

A formally verified Klingon parser and sentence generator with [6,041 lexical entries](REFERENCE.md#audit). Written with Codex.

## Who came aboard?

In Klingon, `cha` means “torpedoes.” The pronoun `chaH` means “they” or “them” and is reserved for [beings capable of language](https://www.kli.org/duolingo/say-when-an-event-was/). In the [Morskan dialect](https://klingonska.org/piqad/), speakers drop the final `H`.

A Morskan transporter operator says `cha vIjolpu'`. The model predicts two possible readings.

- `chaH vIjolpu'` means “I beamed them aboard.”
- `cha vIjolpu'` means “I beamed the torpedoes aboard.”

Change *I* to *we* and the ambiguity disappears.

![Predicted Morskan pronunciation. The two reports with “I” sound identical. With “we,” the people get cha DIjolpu' and the torpedoes get cha wIjolpu'.](docs/morska.png)

Klingon verb prefixes encode information about both the subject and the object. The word for torpedoes [takes singular agreement](https://www.kli.org/tlhIngan-Hol/2000/November/msg00201.html), however many are on board.

With *I* as the subject, the prefix `vI-` works for either object. With *we*, the operator [has to choose](https://www.kli.org/duolingo/use-prefixes/) between `DI-` for the people and `wI-` for the torpedoes.

## Nine pairs, one exception

A [Lean search](docs/Morska.lean#L112-L146) grouped 2,968 single-word noun and pronoun spellings by their predicted Morskan pronunciation. Nine pairs sounded alike.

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

## Which way are the torpedoes going?

Keep the verb [`ghoS` (“approach”)](https://www.kli.org/tlhIngan-Hol/2004/January/msg00295.html) fixed. “We approach them” and “We approach the torpedoes” sound different. Reverse the direction and “They approach us” sounds exactly like “The torpedoes approach us.”

With *you* instead of *we*, the pattern flips.

| Sentence | People | Torpedoes | Distinct? |
| --- | --- | --- | --- |
| We approach … | `cha DIghoS` | `cha wIghoS` | Yes |
| … approach us | `nughoS cha` | `nughoS cha` | No |
| You approach … | `cha DaghoS` | `cha DaghoS` | No |
| … approach you | `nIghoS cha` | `DughoS cha` | Yes |

*You* means one person here. Address the whole crew and the last row [merges again](docs/Morska.lean#L232-L239).

Under [standard agreement](https://klingonska.org/dict/tables.html), the verb tells you what’s being approached only if the subject is *we* or *they*. It tells you what’s approaching only if the object is *you* (singular) or *him/her/it*.

**No choice of person and number works in both directions.**

```lean
theorem never_both (p : Person) :
    ¬(distinguishesObjects p = true ∧ distinguishesSubjects p = true) := by
  cases p <;> decide
```

The [proof](docs/Morska.lean#L148-L163) checks all six possibilities for the other participant. It uses only the agreement rules. A [second theorem](docs/Morska.lean#L173-L200) shows that for any verb stem the model can pronounce in both directions, at least one direction has a shared pronunciation.

The [dictionary test](docs/Morska.lean#L202-L211) checked the pattern on 834 transitive verb stems. All 834 passed.

## Beam them up

Standard Klingon gives a transporter operator two distinct orders, `chaH tIjol` for people and `cha yIjol` for torpedoes. Even after the `H` disappears, the [verb](https://www.kli.org/tlhIngan-Hol/2007/November/msg00247.html) still distinguishes them.

Some younger Klingons also use `yI-` for plural objects. In [*Klingon for the Galactic Traveler*, pp. 140–141](https://www.kli.org/tlhIngan-Hol/2002/September/msg00414.html), Marc Okrand explains that an inherently plural noun still tells the listener there’s more than one. His example is `cha`.

If a speaker combines [both features](docs/Morska.lean#L44-L62), either order can come out as `cha yIjol`. Okrand’s point about the plural still holds. The uncertainty is about what to beam aboard.

## Reproduce the results

With [Elan](https://github.com/leanprover/elan) installed, run the following. The project pins Lean 4.19.0 and uses only the standard library.

```sh
git clone https://github.com/blader/klingon-lean.git
cd klingon-lean
lake build
lake env lean --run docs/Morska.lean
```

The last command checks the proofs and prints all nine pairs and the full set of sentence comparisons.

<details>
<summary>How the examples were found and what the results cover</summary>

A Python search for spellings differing by a final `H` first turned up `cha` and `chaH`. The Lean search starts with the full set of 2,981 distinct single-word spellings tagged as nouns, including pronouns and excluding hypothetical entries. It groups them by sound before checking grammatical number. Thirteen spellings fall outside the regular syllable rules. The program lists them.

The examples are predictions from combining published rules. They keep the noun or pronoun explicit, use ordinary agreement for statements, and compare sound sequences without stress or conversational context. The command example assumes that a speaker uses both the regional pronunciation and the younger speakers’ prefix. Whether a listener would actually misunderstand the order is a question for speakers.

The verb scan uses single-word entries tagged `t` or `t_c`, with duplicates and hypothetical entries removed. It checks pronunciation after prefixing. The [parser and generator checks](docs/Morska.lean#L213-L239) also verify the intended roles in the approach examples.

</details>

## More examples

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

The speaker is singular. The fingers are the object. With the [causative suffix `-moH`](Klingon/Morphology.lean#L156-L170), the sentence literally means “I cause the fingers to cross each other.”

</details>

## Proofs

[Parsing](Klingon/Language.lean#L86-L96) returns exactly the trees licensed by the grammar. [Generation](Klingon/Generate.lean#L71-L95) can recover each tree from its words and rule names, even when the sentence has several readings.

[CLI reference](REFERENCE.md#explore-the-grammar) · [Lean examples](Examples.lean) · [Corpus results](REFERENCE.md#audit) · [Grammar decisions](DECISIONS.md) · [Unresolved examples](OUTSTANDING.md)
