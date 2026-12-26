import Klingon

/-!
Run with `lake env lean docs/Prosper.lean` after `lake build`. No output means every check passed.

Klingon for the Galactic Traveler, p. 117: a command built on a verb that
describes a state generally takes -'egh (oneself) and -moH (cause). Okrand also
commands a change of state with -choH, as in yIjotchoH, "Calm down!" (p. 20).
-/

namespace Prosper
open Klingon Klingon.Language

/-- Klingon text that carries a proof that the grammar accepts it.
`native_decide` runs the compiled parser, so the proof trusts Lean's compiler. -/
structure Sentence where
  text : String
  ok : accepts (tokenize text) = true

/-- error: tactic 'native_decide' evaluated that the proposition
  accepts (tokenize "yIn nI' yISIQ 'ej yIchep") = true
is false -/
#guard_msgs in
example : Sentence := ⟨"yIn nI' yISIQ 'ej yIchep", by native_decide⟩

example : Sentence := ⟨"yIn nI' yISIQ 'ej yIchep'eghmoH", by native_decide⟩

/-- In the regular grammar a command on a state verb, for any addressee and any
other suffixes, contains -moH (cause) or -choH (become). The exception is `yItaD`,
"don't move!", which Klingon for the Galactic Traveler p. 117 calls an idiom. -/
theorem state_command (f : Frame) (e : Entry) (xs : List String)
    (h : licensed f e xs = true) (command : f.voice = .imperative)
    (state : quality e = true) : "moH" ∈ xs ∨ "choH" ∈ xs ∨ e.word = "taD" := by
  simp [licensed, command, state] at h
  simpa [or_assoc] using (h.1.1.1.1.2.resolve_left (by decide)).2

/-- Published lines that tell someone to be something, each with the same line
after the rule is applied. -/
def published : List (String × String) :=
  [("yIn nI' yISIQ 'ej yIchep",      "yIn nI' yISIQ 'ej yIchep'eghmoH"),      -- Radio Times, August 1996
   ("Dujeychugh jagh nIv yItuHQo'",  "Dujeychugh jagh nIv yItuH'eghmoHQo'"),  -- The Klingon Way, p. 24
   ("QaghmeylIj tIchID, yIyoH",      "QaghmeylIj tIchID, yIyoH'eghmoH"),      -- The Klingon Way, p. 212
   ("yIHoj",                         "yIHoj'eghmoH"),                         -- Galactic Traveler, p. 193
   ("yI'Il",                         "yI'Il'eghmoH"),                         -- Galactic Traveler, p. 189
   ("yIpIv",                         "yIpIv'eghmoH")]                         -- Okrand, letter, March 1998, quoted in the dictionary

#guard published.all fun (line, fixed) =>
  !accepts (tokenize line) && accepts (tokenize fixed)

-- The first clause alone is fine. The fault is in "prosper".
#guard accepts (tokenize "yIn nI' yISIQ")
#guard !accepts (tokenize "yIchep")
-- "Become prosperous" and "make yourself prosperous" are both fine.
#guard accepts (tokenize "yIchepchoH") && accepts (tokenize "yIchep'eghmoH")

end Prosper
