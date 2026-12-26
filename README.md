# Klingon in Lean 4

I asked Codex to formalize Klingon in Lean.

We ended up adding [support for younger Klingons](Klingon/Morphology.lean#L48-L51).

```lean
def Frame.permits (f : Frame) (p : String) (younger : Bool) : Bool :=
  f.marker == some p || (younger && p == "yI" && f.marker == some "tI")
```

This came up because of a line on page 186 of *The Klingon Way*, by Marc Okrand, the linguist who invented Klingon.

> yIvoq 'ach lojmItmey yISam.
>
> Trust, but locate the doors.

The parser rejected it. The [dictionary editor](https://github.com/De7vID/klingon-assistant-data/blob/62007fec5d29cb13d9189cb2a406287c131bcf56/mem-20-y.xml#L6164-L6207) agreed. There’s more than one door, so the last word should be `tISam`.

In September 2002, someone on the [Klingon mailing list](https://www.kli.org/tlhIngan-Hol/2002/September/msg00414.html) asked about this exact sentence. The reply pointed to pages 140–141 of *Klingon for the Galactic Traveler*, also by Marc Okrand. Some younger Klingons use `yI-` for plural objects. Their elders consider it a mistake.

We now have a [machine-checked proof](Klingon/Morphology.lean#L79-L87) that if there’s only one door, the age of the Klingon is irrelevant.

![The yI- command to locate one door works in both settings. With plural lojmItmey, the same prefix is accepted only when younger is true.](docs/doors.png)

## Try it

With [Elan](https://github.com/leanprover/elan) installed, run this in a terminal.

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

`sentence` means the standard grammar accepts it. `marked` means it takes a variant rule. You can send one person or a whole crew to look for the doors. [That part makes no difference.](Klingon/Morphology.lean#L66-L77)

## How many ships do you see?

![One ship for Duj lulegh SuvwI'pu', meaning the warriors see the ship. Three ships for Duj legh SuvwI'pu', meaning the warriors see the ships. Only the verb changes.](docs/ships.png)

The noun `Duj` stays exactly the same. Take two letters off the verb and you get a fleet.

Klingon lets you leave the plural ending off a noun. With a plural subject like “the warriors,” [`lu-` on the verb](Klingon/Base.lean#L38-L44) tells you they see one ship. In standard Klingon, dropping the prefix here means they see more than one.

```sh
lake env lean --run Main.lean "Duj lulegh SuvwI'pu'. Duj legh SuvwI'pu'."
```

Watch the object change from `O=3sg` to `O=3pl`. You’ll also see two ways to get a warrior. The dictionary lists `SuvwI'` as a noun. The grammar can build it from `Suv` (“fight”) and `-wI'` (“one who does”).

## What Lean checks

The [parser](Klingon/Language.lean#L86-L96) finds every reading allowed by the grammar, and every reading it returns satisfies the grammar. Take any parse tree, throw away the internal categories and keep just the words and rule names. Lean proves the [generator can reconstruct the original tree](Klingon/Generate.lean#L71-L95), even when the sentence is ambiguous.

Whether the grammar gets Klingon right is an empirical question. The project has 6,041 lexical entries and [executable checks](Examples.lean) for everything from consonant clusters to indirect objects. The [audits](REFERENCE.md#audit) cover 1,291 dictionary and example records, including passages, idioms and fragments. Those examples helped shape the grammar.

[Explore the CLI and proofs](REFERENCE.md) · [Read the grammar decisions](DECISIONS.md) · [Inspect unresolved examples](OUTSTANDING.md)

If you know a sentence this accepts for the wrong reason, [send the sentence, the intended reading and a source](https://github.com/blader/klingon-lean/issues/new). Page numbers are especially useful.
