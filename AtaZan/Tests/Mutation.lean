import AtaZan.K95
/-!
# Does the replay notice?

A checker that accepts everything also accepts the truth. So every edit in the history of every
1995 article, in Russian and in Kazakh, is spoiled one at a time in each of five ways, and the
kernel runs `History.ok` on the spoiled history.

* `drop`: leave the edit out
* `shift`: make the same cut one byte further on
* `typo`: change one byte of the words it removes
* `twice`: make the edit twice
* `swap`: swap it with the next edit, when that one is on another day

A spoiled history that `History.ok` still accepts would be a survivor. There are none.
-/
namespace AtaZan.Tests

inductive Mutation where
  | drop | shift | typo | twice | swap
  deriving DecidableEq, Repr

def Mutation.all : List Mutation := [.drop, .shift, .typo, .twice, .swap]

def flip (t : Text) : Text := ⟨t.len, if t.code % 2 = 0 then t.code + 1 else t.code - 1⟩

def Mutation.apply : Mutation → List Edit → Nat → Option (List Edit)
  | .drop, es, k => if k < es.length then some (es.eraseIdx k) else none
  | .shift, es, k => match es[k]? with
    | some ⟨a, d, .splice i o n⟩ => some (es.set k ⟨a, d, .splice (i + 1) o n⟩)
    | _ => none
  | .typo, es, k => match es[k]? with
    | some ⟨a, d, .splice i o n⟩ => if o.len = 0 then none else some (es.set k ⟨a, d, .splice i (flip o) n⟩)
    | _ => none
  | .twice, es, k => match es[k]? with
    | some e => some (es.take (k + 1) ++ e :: es.drop (k + 1))
    | none => none
  | .swap, es, k => match es[k]?, es[k + 1]? with
    | some e, some f => if e.day = f.day then none else some (es.take k ++ f :: e :: es.drop (k + 2))
    | _, _ => none

def mutants (m : Mutation) (h : History) : List History :=
  (List.range h.edits.length).filterMap fun k => (m.apply h.edits k).map fun es => { h with edits := es }

def histories (as : List Article) : List History := as.flatMap fun a => [a.ru, a.kk]

def tally (as : List Article) (m : Mutation) : Nat × Nat :=
  (histories as).foldl (fun acc h => let ms := mutants m h; (acc.1 + ms.length, acc.2 + (ms.filter (!·.ok)).length)) (0, 0)

/-- The histories hold 891 edits, and every mutant is rejected: 891 drops, 881 shifts, 662 typos, 891 doublings and 138 swaps, 3,463 in all. -/
theorem every_mutant_rejected :
    Mutation.all.map (tally K95.all) = [(891, 891), (881, 881), (662, 662), (891, 891), (138, 138)] := by
  decide +kernel

end AtaZan.Tests
