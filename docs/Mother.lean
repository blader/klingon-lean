import Klingon

/-!
Run with `lake env lean docs/Mother.lean` after `lake build`. No output means every check passed.

`Hab SoSlI' Quch` is a stock insult, "Your mother has a smooth forehead!"
`Quch` is a noun, "forehead", and a verb, "be happy".
-/

namespace Mother
open Klingon Klingon.Language

def line : Chart.Tokens := ["Hab", "SoSlI'", "Quch"]

/-- The tree is a single word with this spelling and dictionary gloss. -/
def isWord (spelling gloss : String) : Tree → Bool
  | .leaf _ (.lexical w) => w.spell == spelling && w.root.gloss == gloss
  | _ => false

/-- "Your mother's forehead is smooth." -/
def insult : Tree → Bool
  | .branch _ .subject hab (.branch _ .possess mother forehead) =>
    isWord "Hab" "be smooth" hab && isWord "SoSlI'" "mother" mother &&
    isWord "Quch" "forehead" forehead
  | _ => false

/-- "Your happy mother is smooth." -/
def compliment : Tree → Bool
  | .branch _ .subject hab (.branch _ .adjective mother happy) =>
    isWord "Hab" "be smooth" hab && isWord "SoSlI'" "mother" mother &&
    isWord "Quch" "be happy" happy
  | _ => false

theorem both : (Language.parse line).any insult ∧ (Language.parse line).any compliment := by
  native_decide

/-- Every complete tree the grammar allows for these words is one of the two.
`parse_correct` covers all trees. `native_decide` checks the parser's finite list. -/
theorem no_third_reading (t : Tree) (wf : WellFormed t) (words : t.tokens = line)
    (full : t.cat.complete = true) : insult t = true ∨ compliment t = true := by
  have all : (Language.parse line).all (fun t => insult t || compliment t) = true := by
    native_decide
  simpa using List.all_eq_true.mp all t ((parse_correct line t).mpr ⟨wf, words, full⟩)

/-- Worf, "I am not a merry man", with `Quch` read as the given sense. -/
def worf (rule : Rule) (sense : String) : Tree → Bool
  | .branch _ .object (.branch _ r man quch) me =>
    r == rule && isWord "loD" "male, man" man && isWord "Quch" sense quch &&
    isWord "jIHbe'" "I, me" me
  | _ => false

def worfs := Language.parse ["loD", "Quch", "jIHbe'"]
#guard worfs.any (worf .adjective "be happy")   -- I am not a merry man.
#guard worfs.any (worf .possess "forehead")     -- I am not a man's forehead.

end Mother
