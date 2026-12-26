import Klingon.Language

namespace Klingon.Language

/-- A plan names stems and grammatical features. An inflection that is not
licensed for the selected entry yields no trees. Use `attach` recursively. -/
inductive Plan where
  | noun (stem : String) (suffixes : List String) (person : Person)
  | verb (stem : String) (suffixes : List String) (frame : Frame)
  | literal (tokens : Chart.Tokens)
  | attach (rule : Rule) (left right : Plan)

private def Plan.pickWord (w : Word) (c : Cat) : Tree → Bool
  | .leaf cat (.lexical form) => w == form && c == cat
  | _ => false

private def leaves (xs : Chart.Tokens) :=
  if xs.isEmpty then [] else grammar.lex xs

def Plan.generate : Plan → List Tree
  | .literal xs => leaves xs
  | .noun stem endings person =>
    (lookup stem).flatMap fun e =>
      let w : Word := {pre := "", root := e, ns := endings}
      (leaves (Atom.lexical w).tokens).filter fun t =>
        match t.cat with
        | .np n => n.person == person && pickWord w t.cat t
        | _ => false
  | .verb stem endings frame =>
    frame.marker.toList.flatMap fun p =>
      (lookup stem).flatMap fun e =>
        let w : Word := {pre := p, root := e, vs := endings}
        (leaves (Atom.lexical w).tokens).filter fun t =>
          match t.cat with
          | .clause predicate => predicate.frame == frame && pickWord w t.cat t
          | _ => false
  | .attach rule a b =>
    a.generate.flatMap fun l => b.generate.flatMap fun r =>
      (grammar.join l r).filter fun t =>
        match t with
        | .branch _ k .. => decide (rule = k)
        | _ => false

private theorem leaf_ok {t : Tree} {xs : Chart.Tokens} (h : t ∈ leaves xs) :
    WellFormed t := by
  unfold leaves at h
  split at h
  · simp at h
  next ne => exact (derivation (.atom (by simpa using ne) h)).1

theorem generated {p : Plan} {t : Tree} (h : t ∈ p.generate) : WellFormed t := by
  induction p generalizing t with
  | literal xs => exact leaf_ok h
  | noun s ns n =>
    obtain ⟨e,_,hm⟩ := List.mem_flatMap.mp h
    exact leaf_ok (List.mem_filter.mp hm).1
  | verb s vs f =>
    obtain ⟨p,_,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hm
    exact leaf_ok (List.mem_filter.mp he).1
  | attach k a b ha hb =>
    obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨r,hr,ht⟩ := List.mem_flatMap.mp hm
    exact (derivation (.pair (ha hl).generates (hb hr).generates (List.mem_filter.mp ht).1)).1

def Plan.sentences (p : Plan) := p.generate.filter (·.cat.complete)

def Plan.surfaces (p : Plan) := (p.sentences.map Tree.tokens).eraseDups

theorem generated_parses {p : Plan} {t : Tree} (h : t ∈ p.sentences) :
    t ∈ parse t.tokens :=
  roundtrip (generated (List.mem_filter.mp h).1) (List.mem_filter.mp h).2

/-- Rebuild a plan using only the lexical spans and binary rule names.
Neither the internal categories nor any completed tree are saved. -/
def Tree.plan : Tree → Plan
  | .leaf _ a => .literal a.tokens
  | .branch _ k l r => .attach k l.plan r.plan

theorem regenerate {t : Tree} (h : WellFormed t) : t ∈ t.plan.generate := by
  induction h with
  | @leaf a c ne ha hc =>
    simp only [Tree.plan,Plan.generate,leaves, List.isEmpty_iff, ne, if_false]
    exact List.mem_flatMap.mpr ⟨a,ha,by simp [hc]⟩
  | @branch l r k c _ _ hk hl hr =>
    simp only [Tree.plan,Plan.generate]
    exact List.mem_flatMap.mpr ⟨l,hl,List.mem_flatMap.mpr ⟨r,hr,
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(k,c),hk,rfl⟩,by simp⟩⟩⟩

theorem parse_generate_iff (xs : Chart.Tokens) (t : Tree) :
    t ∈ parse xs ↔ t.tokens = xs ∧ t ∈ t.plan.sentences := by
  constructor
  · intro h
    obtain ⟨wf,eq,ok⟩ := (parse_correct xs t).mp h
    exact ⟨eq,List.mem_filter.mpr ⟨regenerate wf,ok⟩⟩
  · rintro ⟨rfl,h⟩
    exact generated_parses h

end Klingon.Language
