import Std

/-! A chart parser with a proof for arbitrary lexical and binary rules.
Each lexical span is nonempty. Every binary step strictly increases length. -/
namespace Klingon.Chart

abbrev Tokens := List String

variable {α : Type}
structure Grammar (α : Type) where
  lex : Tokens → List α
  join : α → α → List α
  compact : List α → List α := id
  preserves : ∀ xs a, a ∈ compact xs ↔ a ∈ xs := by intros; rfl

def unique [DecidableEq α] : List α → List α
  | [] => []
  | a :: rest =>
    let tail := unique rest
    if a ∈ tail then tail else a :: tail

theorem mem_unique [DecidableEq α] (xs : List α) (a : α) :
    a ∈ unique xs ↔ a ∈ xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [unique]
    by_cases h : b ∈ unique bs
    · rw [if_pos h, List.mem_cons]
      exact ⟨fun m => .inr (ih.mp m), fun m => m.elim (fun e => e.symm ▸ h) ih.mpr⟩
    · rw [if_neg h, List.mem_cons, List.mem_cons, ih]

inductive Derives (g : Grammar α) : Tokens → α → Prop where
  | atom {xs a} : xs ≠ [] → a ∈ g.lex xs → Derives g xs a
  | pair {l r a b c} : Derives g l a → Derives g r b →
      c ∈ g.join a b → Derives g (l ++ r) c

theorem Derives.pos {g : Grammar α} {xs a} (h : Derives g xs a) : 0 < xs.length := by
  induction h with
  | atom ne _ => exact List.length_pos_iff.mpr ne
  | pair _ _ _ ih _ => rw [List.length_append]; omega

-- Caching changes the cost of looking up spans, never the result.
-- A concrete table forces eager construction once per width in compiled Lean.
private structure Table (α : Type) where
  rows : List (Tokens × List α)
  fallback : Tokens → List α

private def Table.get (t : Table α) (xs : Tokens) : List α :=
  match t.rows.lookup xs with
  | some v => v
  | none => t.fallback xs

private def memo (keys : List Tokens) (f : Tokens → List α) : Table α :=
  ⟨keys.map (fun k => (k, f k)), f⟩

private theorem memo_eq (keys : List Tokens) (f : Tokens → List α) :
    (memo keys f).get = f := by
  funext xs
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    by_cases eq : xs = k
    · subst k; simp [memo, Table.get, List.lookup]
    · simp [memo, Table.get, List.lookup, show (xs == k) = false from beq_eq_false_iff_ne.mpr eq] at ih ⊢
      exact ih

private def step (g : Grammar α) (prev : Tokens → List α) (xs : Tokens) : List α :=
  g.lex xs ++ (List.range xs.length).flatMap fun i =>
    if i = 0 then [] else
    (prev (xs.take i)).flatMap fun a =>
    (prev (xs.drop i)).flatMap fun b => g.join a b

private def build (g : Grammar α) (input : Tokens) : Nat → Table α
  | 0 => ⟨[],fun _ => []⟩
  | n + 1 =>
    let prev := (build g input n).get
    let keys := (List.range (input.length - n)).map fun i => (input.drop i).take (n+1)
    memo keys fun xs => if xs.length ≤ n then prev xs else g.compact (step g prev xs)

private theorem invariant (g : Grammar α) (input : Tokens) (n : Nat)
    (xs : Tokens) (a : α) (h : xs.length ≤ n) :
    a ∈ (build g input n).get xs ↔ Derives g xs a := by
  induction n generalizing xs a with
  | zero =>
    constructor
    · simp [build, Table.get, List.lookup]
    · intro d; have := d.pos; omega
  | succ n ih =>
    rw [build, memo_eq]
    by_cases small : xs.length ≤ n
    · rw [if_pos small]; exact ih xs a small
    rw [if_neg small, g.preserves]
    simp only [step, List.mem_append, List.mem_flatMap, List.mem_range]
    constructor
    · rintro (ha | ⟨i,hi,ha⟩)
      · exact .atom (List.length_pos_iff.mp (by omega)) ha
      by_cases z : i = 0
      · simp [z] at ha
      rw [if_neg z] at ha
      simp only [List.mem_flatMap] at ha
      obtain ⟨b,hb,c,hc,hbc⟩ := ha
      have dl := (ih _ b (by rw [List.length_take]; omega)).mp hb
      have dr := (ih _ c (by rw [List.length_drop]; omega)).mp hc
      simpa using Derives.pair dl dr hbc
    · intro d
      cases d with
      | atom _ ha => exact Or.inl ha
      | @pair l r b c _ dl dr hbc =>
        have hl := dl.pos
        have hr := dr.pos
        rw [List.length_append] at h
        refine Or.inr ⟨l.length, by rw [List.length_append]; omega, ?_⟩
        rw [if_neg (by omega), List.take_left, List.drop_left]
        simp only [List.mem_flatMap]
        exact ⟨b, (ih _ _ (by omega)).mpr dl, c, (ih _ _ (by omega)).mpr dr, hbc⟩

def parse (g : Grammar α) (xs : Tokens) := (build g xs xs.length).get xs

theorem correct (g : Grammar α) (xs : Tokens) (a : α) :
    a ∈ parse g xs ↔ Derives g xs a :=
  invariant g xs xs.length xs a (Nat.le_refl _)

end Klingon.Chart
