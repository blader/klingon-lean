import Std

namespace Klingon

/-- All ways to spell a character sequence using a supplied inventory of morphemes. -/
def chunks (alphabet : List String) : Nat → List Char → List (List String)
  | 0, text => if text = [] then [[]] else []
  | n+1, text =>
    if text = [] then [[]] else
    alphabet.flatMap fun x =>
      if x.data.isPrefixOf text then
        (chunks alphabet n (text.drop x.data.length)).map (x :: ·)
      else []

def segment (alphabet : List String) (s : String) :=
  chunks alphabet s.data.length s.data

private theorem chunks_iff (alphabet : List String) (nz : ∀ x ∈ alphabet, x.data ≠ [])
    (n : Nat) (text : List Char) (h : text.length ≤ n) (parts : List String) :
    parts ∈ chunks alphabet n text ↔
      (∀ x ∈ parts, x ∈ alphabet) ∧ parts.flatMap String.data = text := by
  have base (m : Nat) (xs : List String) : xs ∈ chunks alphabet m [] ↔
      (∀ x ∈ xs, x ∈ alphabet) ∧ xs.flatMap String.data = [] := by
    have base : chunks alphabet m [] = [[]] := by cases m <;> rfl
    rw [base]
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.mem_singleton, List.cons_ne_nil, List.flatMap_cons]
      exact iff_of_false id (fun a => List.append_ne_nil_of_left_ne_nil
        (nz x (a.1 x List.mem_cons_self)) _ a.2)
  induction n generalizing text parts with
  | zero => rw [List.eq_nil_of_length_eq_zero (show text.length = 0 by omega)]; exact base _ _
  | succ n ih =>
    by_cases ne : text = []
    · subst text; exact base _ _
    · rw [chunks, if_neg ne]
      constructor
      · intro hm
        obtain ⟨x,hx,hs⟩ := List.mem_flatMap.mp hm
        split at hs
        next hp =>
          obtain ⟨r,rfl⟩ := List.isPrefixOf_iff_prefix.mp hp
          rw [List.drop_left] at hs
          obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hs
          have pos := List.length_pos_iff.mpr (nz x hx)
          rw [List.length_append] at h
          obtain ⟨members,spelling⟩ := (ih r (by omega) xs).mp hxs
          simp [hx, spelling]
          exact members
        next => simp at hs
      · rintro ⟨members,rfl⟩
        cases parts with
        | nil => exact False.elim (ne rfl)
        | cons x xs =>
          have hx := members x List.mem_cons_self
          have pos := List.length_pos_iff.mpr (nz x hx)
          rw [List.flatMap_cons, List.length_append] at h
          refine List.mem_flatMap.mpr ⟨x,hx,?_⟩
          rw [List.flatMap_cons, if_pos (List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)),
            List.drop_left]
          exact List.mem_map.mpr ⟨xs, (ih _ (by omega) xs).mpr
            ⟨fun y hy => members y (List.mem_cons_of_mem _ hy),rfl⟩, rfl⟩

theorem segment_correct (alphabet : List String) (nz : ∀ x ∈ alphabet, x.data ≠ [])
    (s : String) (parts : List String) :
    parts ∈ segment alphabet s ↔
      (∀ x ∈ parts, x ∈ alphabet) ∧ parts.flatMap String.data = s.data :=
  chunks_iff alphabet nz _ _ (Nat.le_refl _) parts

end Klingon
