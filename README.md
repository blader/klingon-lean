# Klingon in Lean 4

A formally verified Klingon parser and sentence generator with [6,041 lexical entries](REFERENCE.md#audit). Written with Codex.

## Support for younger Klingons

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

In *Klingon for the Galactic Traveler*, [pp. 140–141](https://www.kli.org/tlhIngan-Hol/2002/September/msg00414.html), Okrand records this exact usage among younger Klingons.

For a single door, [the speaker’s age is provably irrelevant](Klingon/Morphology.lean#L79-L87).

![Both settings accept lojmIt yISam, “Locate the door.” Only younger = true accepts lojmItmey yISam, “Locate the doors.”](docs/doors.png)

## Usage

Requires [Elan](https://github.com/leanprover/elan). The project pins Lean 4.19.0 and uses only the standard library.

```sh
git clone https://github.com/blader/klingon-lean.git
cd klingon-lean
lake build
lake env lean --run Main.lean -- --check "lojmIt yISam. lojmItmey yISam. lojmItmey tISam."
```

```text
lojmIt yISam  sentence
lojmItmey yISam  marked
lojmItmey tISam  sentence
```

`marked` means the sentence requires a variant rule. The other two follow standard Klingon grammar.

## Object agreement

![Duj lulegh SuvwI'pu' means the warriors see the ship. Duj legh SuvwI'pu' means the warriors see the ships.](docs/ships.png)

The noun `Duj` can mean “ship” or “ships.” When the subject is plural, as it is here, the [prefix `lu-`](Klingon/Base.lean#L38-L44) on the verb marks a singular object.

```sh
lake env lean --run Main.lean "Duj lulegh SuvwI'pu'. Duj legh SuvwI'pu'."
```

The parser can look up `SuvwI'` (“warrior”) directly or derive it from `Suv` (“fight”) and `-wI'` (“one who does”).

## Proofs

[Parsing](Klingon/Language.lean#L86-L96) returns exactly the trees licensed by the grammar. [Generation](Klingon/Generate.lean#L71-L95) can recover each tree from its words and rule names, even when the sentence has several readings.

[CLI reference](REFERENCE.md#explore-the-grammar) · [Lean examples](Examples.lean) · [Corpus results](REFERENCE.md#audit) · [Grammar decisions](DECISIONS.md) · [Unresolved examples](OUTSTANDING.md)
