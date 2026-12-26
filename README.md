# Klingon in Lean 4

A formally verified Klingon parser and sentence generator with [6,041 lexical entries](REFERENCE.md#audit). Written with Codex.

The [Morskan pronunciation rules](Klingon/Pronunciation.lean#L53-L71) predict that “I beamed them aboard” and “I beamed the torpedoes aboard” sound identical.

Change *I* to *we* and they sound different.

![Morskan pronunciation. Both first-person singular reports sound like cha vIjolpu'. With “we,” the people get DIjolpu' and the torpedoes get wIjolpu'.](docs/morska.png)

`chaH` means [“them”](https://www.kli.org/duolingo/say-when-an-event-was/) when referring to people. `cha` means [“torpedoes”](https://www.kli.org/tlhIngan-Hol/2000/November/msg00201.html). Morskan [drops the final H](https://klingonska.org/piqad/).

However many torpedoes are on board, `cha` takes singular agreement. With *I* as the subject, the verb prefix [`vI-` covers both singular and plural objects](Klingon/Base.lean#L22-L26). With *we*, people get `DI-` and torpedoes get `wI-`.

```lean
theorem beamed :
    spoken ["chaH", "vIjolpu'"] = spoken ["cha", "vIjolpu'"] ∧
    spoken ["chaH", "DIjolpu'"] ≠ spoken ["cha", "wIjolpu'"] := by
  decide
```

Of the [192 pairings](docs/Morska.lean#L64-L76) between the lexicon’s 24 inherently plural entries and eight personal pronouns, only `cha` and `chaH` match. The [proof](docs/Morska.lean#L20-L40) assumes the pronoun is spoken aloud and leaves out stress and context.

## Beam them up

The standard [transporter](https://www.kli.org/tlhIngan-Hol/2007/November/msg00247.html) commands are `chaH tIjol` for people and `cha yIjol` for torpedoes. Even on Morska, the first syllable of the verb distinguishes them.

Some younger Klingons also use `yI-` for plural objects. In [*Klingon for the Galactic Traveler*, pp. 140–141](https://www.kli.org/tlhIngan-Hol/2002/September/msg00414.html), Marc Okrand explains that an inherently plural noun still tells the listener there’s more than one. His example is `cha`.

```lean
def Frame.permits (f : Frame) (p : String) (younger : Bool) : Bool :=
  f.marker == some p || (younger && p == "yI" && f.marker == some "tI")
```

For a speaker who combines [that usage with the Morskan accent](docs/Morska.lean#L44-L62), “Beam them up” and “Beam up the torpedoes” can both come out as `cha yIjol`. Either way, there’s more than one.

## Reproduce the result

Requires [Elan](https://github.com/leanprover/elan). The project pins Lean 4.19.0 and uses only the standard library.

```sh
git clone https://github.com/blader/klingon-lean.git
cd klingon-lean
lake build
lake env lean --run docs/Morska.lean
```

The last command checks the proofs and prints all six subject forms. The [same effect](docs/Morska.lean#L104-L110) occurs with `legh` (“see”).

## More examples

<details>
<summary>Support for younger Klingons</summary>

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
