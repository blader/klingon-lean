import Klingon.Phonology

namespace Klingon.Phonology

private theorem coda_length (xs : List String) (h : xs ∈ codas) :
    xs.length ∈ [0,1,2] := by
  simp only [codas, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ((rfl | ⟨c,_,rfl⟩) | rfl | rfl | rfl) <;> simp

theorem syllables_complete (ss : List (List String))
    (valid : ∀ a ∈ ss, validSyllable a = true) (fuel : Nat)
    (enough : ss.flatten.length ≤ fuel) :
    ss ∈ syllables fuel ss.flatten := by
  induction ss generalizing fuel with
  | nil => cases fuel <;> simp [syllables]
  | cons syll tail ih =>
    obtain ⟨ok,other⟩ := List.forall_mem_cons.mp valid
    match syll with
    | [] | [_] => simp [validSyllable] at ok
    | c :: v :: rest =>
      have bound := coda_length rest (by
        simp [validSyllable] at ok
        exact ok.1.2)
      simp only [List.flatten_cons, List.length_append, List.length_cons] at enough
      cases fuel with
      | zero => omega
      | succ n =>
        simp only [List.flatten_cons, List.cons_append, syllables]
        refine List.mem_flatMap.mpr ⟨rest.length,bound,?_⟩
        dsimp only
        rw [List.take_left, List.drop_left]
        simp [ok,ih other n (by omega)]

/-- Character-level equivalence for the regular phonotactics, independent of
the lexicon. Every segmentation into legal syllables occurs in the output. -/
theorem scan_iff (s : String) (ss : List (List String)) :
    ss ∈ scan s ↔
    ((∀ x ∈ ss.flatten, x ∈ alphabet) ∧ ss.flatten.flatMap String.data = s.data) ∧
    ∀ a ∈ ss, validSyllable a = true := by
  have nz : ∀ x ∈ alphabet, x.data ≠ [] := by
    have h : alphabet.all (fun x => !x.data.isEmpty) = true := by decide
    simpa using h
  rw [scan,List.mem_flatMap]
  constructor
  · rintro ⟨xs,hx,hs⟩
    obtain ⟨eq,ok⟩ := syllables_sound _ _ _ hs
    subst xs
    exact ⟨(segment_correct _ nz _ _).mp hx,ok⟩
  · rintro ⟨hx,ok⟩
    exact ⟨ss.flatten,(segment_correct _ nz _ _).mpr hx,syllables_complete ss ok _ (Nat.le_refl _)⟩

/-- Roman rendering of the Morskan onset and coda correspondences. -/
def morskan : List String → String
  | c :: v :: tail =>
    let start := match c with
      | "Q" => "H"
      | "H" => "h"
      | "tlh" => "ghl"
      | _ => c
    let ending := match tail with
      | ["H"] => ""
      | ["tlh"] => "ts"
      | _ => String.join tail
    start ++ v ++ ending
  | xs => String.join xs

def morskanForms (word : String) :=
  (scan word).map fun ss => String.join (ss.map morskan)

theorem morskan_merger (c v : String) :
    morskan [c,v,"H"] = morskan [c,v] := by rfl

end Klingon.Phonology
