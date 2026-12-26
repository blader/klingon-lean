import Klingon.Morphology

namespace Klingon.Phonology

/-- Conventional alphabetic order also indexes the ConScript private-use letters. -/
def letters : List (String × String) :=
  [("a","ɑ"),("b","b"),("ch","t͡ʃ"),("D","ɖ"),("e","ɛ"),("gh","ɣ"),
   ("H","x"),("I","ɪ"),("j","d͡ʒ"),("l","l"),("m","m"),("n","n"),
   ("ng","ŋ"),("o","o"),("p","pʰ"),("q","qʰ"),("Q","q͡χ"),("r","r"),
   ("S","ʂ"),("t","tʰ"),("tlh","t͡ɬ"),("u","u"),("v","v"),("w","w"),
   ("y","j"),("'","ʔ")]

def alphabet := letters.map Prod.fst
def vowels := ["a","e","I","o","u"]
def consonants := alphabet.filter (!vowels.contains ·)
def codas := [[]] ++ consonants.map (fun c => [c]) ++ [["w","'"],["y","'"],["r","gh"]]

/-- TKD 1.2: no Klingon word has ow or uw. -/
def clash (v : String) (coda : List String) := ["o","u"].contains v && coda.head? == some "w"

def validSyllable : List String → Bool
  | c :: v :: rest => consonants.contains c && vowels.contains v && codas.contains rest && !clash v rest
  | _ => false

/-- The onset and nucleus consume two letters even for an open syllable. -/
def syllables : Nat → List String → List (List (List String))
  | _, [] => [[]]
  | 0, _ => []
  | _+1, [_] => []
  | n+1, c :: v :: rest =>
    [0,1,2].flatMap fun k =>
      let syll := c :: v :: rest.take k
      if k ≤ rest.length && validSyllable syll then
        (syllables n (rest.drop k)).map (syll :: ·)
      else []

theorem syllables_sound (n : Nat) (s : List String) (ss : List (List String))
    (h : ss ∈ syllables n s) : ss.flatten = s ∧ ∀ a ∈ ss, validSyllable a = true := by
  induction n generalizing s ss with
  | zero =>
    cases s with
    | nil => simp [syllables] at h; simp [h]
    | cons => simp [syllables] at h
  | succ n ih =>
    match s with
    | [] => simp [syllables] at h; simp [h]
    | [_] => simp [syllables] at h
    | c :: v :: rest =>
      rw [syllables] at h
      obtain ⟨k,_,h⟩ := List.mem_flatMap.mp h
      dsimp only at h
      split at h
      next cond =>
        obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp h
        obtain ⟨spells,ok⟩ := ih _ tail ht
        constructor
        · simp [spells]
        · exact List.forall_mem_cons.mpr ⟨(Bool.and_eq_true _ _ |>.mp cond).2,ok⟩
      next => simp at h

def scan (s : String) := (segment alphabet s).flatMap fun xs => syllables xs.length xs

def ipa (ss : List (List String)) : String :=
  String.intercalate "." (ss.map fun syll => String.join
    (syll.map fun c => (letters.lookup c).getD "?"))

def toPiqad (xs : List String) : String :=
  String.mk (xs.map fun x => Char.ofNat (0xF8D0 + alphabet.idxOf x))

def romanize (s : String) := String.join (s.toList.map fun c =>
  if 0xF8D0 ≤ c.toNat && c.toNat < 0xF8D0 + alphabet.length then
    alphabet[c.toNat - 0xF8D0]!
  else String.singleton c)

/-- Default stress, zero-based. Suffix emphasis can override these choices. -/
def stress (w : Word) (ss : List (List String)) : List Nat :=
  let indices := List.range ss.length
  let glottal := indices.filter fun i => ss[i]!.getLast? == some "'"
  let stemEnd := ((w.pre ++ w.root.word).toList.filter fun c =>
    vowels.contains (String.singleton c)).length - 1
  if w.root.pos == "n" || w.nominalized then
    if glottal != [] then glottal else [stemEnd]
  else stemEnd :: glottal.filter (· > stemEnd + 1)

end Klingon.Phonology
