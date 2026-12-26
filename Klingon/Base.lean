import Std

/-! Person, number and portmanteau verb prefixes. -/
namespace Klingon

inductive Person where
  | firstS | firstP | secondS | secondP | thirdS | thirdP
  deriving DecidableEq, Repr

open Person

/-- Outer none means there is no ordinary prefix for this pair.
    Some "" is grammatical zero marking. The inner none means no object. -/
def agreement : Person → Option Person → Option String
  | firstS, none => some "jI"
  | firstP, none => some "ma"
  | secondS, none => some "bI"
  | secondP, none => some "Su"
  | thirdS, none | thirdP, none => some ""
  | firstS, some secondS => some "qa"
  | firstS, some secondP => some "Sa"
  | firstS, some thirdS | firstS, some thirdP => some "vI"
  | firstP, some secondS => some "pI"
  | firstP, some secondP => some "re"
  | firstP, some thirdS => some "wI"
  | firstP, some thirdP => some "DI"
  | secondS, some firstS => some "cho"
  | secondS, some firstP => some "ju"
  | secondS, some thirdS | secondS, some thirdP => some "Da"
  | secondP, some firstS => some "tu"
  | secondP, some firstP => some "che"
  | secondP, some thirdS | secondP, some thirdP => some "bo"
  | thirdS, some firstS | thirdP, some firstS => some "mu"
  | thirdS, some firstP | thirdP, some firstP => some "nu"
  | thirdS, some secondS => some "Du"
  | thirdP, some secondS => some "nI"
  | thirdS, some secondP | thirdP, some secondP => some "lI"
  | thirdP, some thirdS => some "lu"
  | thirdS, some _ | thirdP, some thirdP => some ""
  | _, _ => none

theorem lu_iff (s o : Person) :
    agreement s (some o) = some "lu" ↔ s = thirdP ∧ o = thirdS := by
  cases s <;> cases o <;> decide

/-- First-person singular vI- leaves the third-person object's number open. -/
theorem vI_iff (s o : Person) :
    agreement s (some o) = some "vI" ↔ s = firstS ∧ (o = thirdS ∨ o = thirdP) := by
  cases s <;> cases o <;> decide

end Klingon
