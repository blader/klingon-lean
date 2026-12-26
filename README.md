# Klingon in Lean 4

I asked Codex to formalize Klingon in Lean. It came back with a parser and a machine-checked proof that the parser was sound and complete.

Here’s [every noun it knew](Klingon/Core.lean#L6-L8).

```lean
inductive Noun where
  | klingon | warrior | child | ship | book | hand
```

The proof was correct. I’d let the same AI write the parser **and decide what counted as Klingon**.

I kept that version. This repo now contains two verified parsers that disagree about a sentence made entirely of words they both know.

## How many ships do you see?

![One ship for Duj lulegh SuvwI'pu', meaning the warriors see the ship. Three ships for Duj legh SuvwI'pu', meaning the warriors see the ships. Only the verb changes.](docs/ships.png)

Take two letters off the **verb** and you get a fleet. The noun `Duj` stays exactly the same.

Klingon lets you leave the plural ending off a noun. In standard Klingon, with a plural subject like “the warriors,” [`lu-` tells you](Klingon/Base.lean#L37-L44) they see one ship. With no prefix, they see more than one.

The [first grammar](Klingon/Core.lean#L36-L40) required an explicit plural ending. The [current grammar](Klingon/Syntax.lean#L100-L108) lets the verb settle the question. Both of these checks [pass in the same build](Examples.lean#L256-L258).

```lean
import Klingon
open Klingon

#guard  (Core.analyze     "Duj legh SuvwI'pu'").isEmpty
#guard !(Language.analyze "Duj legh SuvwI'pu'").isEmpty
```

Here’s the [original theorem](Klingon/Core.lean#L158-L161).

```lean
theorem parse_correct (c : Clause) (xs : List String) :
    c ∈ parse xs ↔ Generates c xs := by
  simp only [parse, List.mem_filter, decide_eq_true_eq, render_correct]
  exact ⟨And.right, fun h => ⟨covered c xs h, h⟩⟩
```

Read `↔` as “if and only if.” The parser finds every reading the grammar allows, and every reading it finds is legal under that grammar.

The word “Klingon” in my prompt became [four lines of Lean called `Generates`](Klingon/Core.lean#L85-L88). That’s where I should have started the code review.

## How old is the Klingon?

One of the sentences the new parser rejected appears on page 186 of *The Klingon Way*, by Marc Okrand, the linguist who invented Klingon.

> yIvoq 'ach lojmItmey yISam.
>
> Trust, but locate the doors.

The [dictionary’s editorial note](https://github.com/De7vID/klingon-assistant-data/blob/62007fec5d29cb13d9189cb2a406287c131bcf56/mem-20-y.xml#L6164-L6207) calls it a grammatical error. There’s more than one door, so `yISam` should be `tISam`.

Somebody asked [the exact same question on a mailing list in 2002](https://www.kli.org/tlhIngan-Hol/2002/September/msg00414.html). The reply cites pages 140–141 of another book by Okrand, *Klingon for the Galactic Traveler*. Some younger Klingons use `yI-` for plural objects too, and their elders consider it a mistake.

So now there’s a [machine-checked theorem about a Klingon generation gap](Klingon/Morphology.lean#L66-L74). It proves exactly which commands the extra rule admits. The standard parser still rejects the line.

## Try it

With [Elan](https://github.com/leanprover/elan) installed, run this from a terminal. The project uses Lean 4.19.0 and its standard library.

```sh
git clone https://github.com/blader/klingon-lean.git
cd klingon-lean
lake build
lake env lean --run Main.lean -- --check "yIvoq 'ach lojmItmey yISam. yIvoq 'ach lojmItmey tISam."
```

```text
yIvoq 'ach lojmItmey yISam  marked
yIvoq 'ach lojmItmey tISam  sentence
```

`marked` means a variant rule was needed. `sentence` means the standard grammar accepted it. To inspect the ships, run both sentences and watch the object change from `O=3sg` to `O=3pl`.

```sh
lake env lean --run Main.lean "Duj lulegh SuvwI'pu'. Duj legh SuvwI'pu'."
```

## What’s verified?

The [current parser](Klingon/Language.lean#L86-L96) is sound and complete relative to its grammar. Given any accepted tree, the [generator](Klingon/Generate.lean#L71-L97) can reconstruct it from the words and rule names. Ambiguity survives the round trip.

Whether we got Klingon right is still an empirical question. The project has 6,041 lexical entries and 161 executable checks. We’ve tried it on [1,291 dictionary and example records](REFERENCE.md#audit), including fragments, idioms and passages. Those examples informed the grammar, so the counts measure coverage on familiar material.

[Run the audits](REFERENCE.md) · [Read the decisions](DECISIONS.md) · [Inspect unresolved examples](OUTSTANDING.md)

The bug I’d most like to see is a sentence the parser **accepts for the wrong reason**. [Open an issue](https://github.com/blader/klingon-lean/issues/new) with the sentence, the reading we missed and a source if you have one.
