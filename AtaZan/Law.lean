import Lean
import AtaZan.Text
/-!
# Articles and their histories

An article holds a history in each official language: the earliest text we hold,
dated edits, and the text of the last redaction. `History.ok` runs the edits and
asks whether they lead from the earliest text to the last. Each edit must find the
exact words it removes at the byte where it claims to find them.

Days are numbers written yyyymmdd, so 7 October 1998 is `19981007`.
-/
open Lean Elab Term Meta Command

namespace AtaZan

abbrev Day := Nat

/-- 1 July 2026: the 1995 Constitution loses force and the 2026 Constitution takes effect. -/
def changeover : Day := 20260701
def now : Day := 20261210

inductive Op where
  | create (new : Text)
  | splice (pos : Nat) (old new : Text)
  | omit
  deriving Repr, DecidableEq

structure Edit where
  act : String
  day : Day
  op : Op
  deriving Repr

def Op.run : Op → Option Text → Option (Option Text)
  | .create new, none => bif Nat.blt new.code (256 ^ new.len) then some (some new) else none
  | .splice i old new, some t =>
    bif t.has i old && Nat.blt new.code (256 ^ new.len) then some (some (t.splice i old.len new)) else none
  | .omit, some _ => some none
  | _, _ => none

/-- An accepted splice really replaces `old` by `new` and touches nothing else. -/
theorem Op.run_splice {i : Nat} {old new t u : Text} (h : (Op.splice i old new).run (some t) = some (some u)) :
    (t.bytes.drop i).take old.len = old.bytes ∧
    u.bytes = t.bytes.take i ++ new.bytes ++ t.bytes.drop (i + old.len) := by
  cases hb : (t.has i old && Nat.blt new.code (256 ^ new.len)) with
  | false => simp [Op.run, hb] at h
  | true =>
    simp only [Op.run, hb, Bool.cond_true, Option.some.injEq] at h
    rw [Bool.and_eq_true] at hb
    subst h
    refine ⟨Text.has_sound hb.1, Text.splice_bytes ?_ (Nat.le_of_ble_eq_true hb.2)⟩
    have h1 := hb.1
    simp only [Text.has, Bool.and_eq_true] at h1
    exact Nat.le_of_ble_eq_true h1.1

def replay : List Edit → Day → Option Text → Option (Option Text)
  | [], _, t => some t
  | e :: es, d, t => bif Nat.ble d e.day then (match e.op.run t with | some u => replay es e.day u | none => none) else none

/-- One language's text of one article through time. Before `since` we hold no text in this
language; from `till` the article is no longer law. -/
structure History where
  since : Day
  till : Day
  start : Option Text
  edits : List Edit
  last : Option Text

def sameText : Option Text → Option Text → Bool
  | none, none => true
  | some a, some b => Nat.beq a.len b.len && Nat.beq a.code b.code
  | _, _ => false

theorem sameText_eq {a b : Option Text} (h : sameText a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [sameText]
  rename_i a b
  cases a; cases b
  simp_all

namespace History

def ok (h : History) : Bool :=
  match replay h.edits 0 h.start with
  | some t => sameText t h.last
  | none => false

theorem ok_sound {h : History} (hok : h.ok = true) : replay h.edits 0 h.start = some h.last := by
  unfold ok at hok
  split at hok
  · rename_i t ht; rw [ht, sameText_eq hok]
  · cases hok

def upTo (h : History) (d : Day) : List Edit := h.edits.filter (fun e => Nat.ble e.day d)

/-- The words on a given day; `none` if there were none, or none in this language that we hold. -/
def on (h : History) (d : Day) : Option Text :=
  bif Nat.blt d h.since || Nat.ble h.till d then none else (replay (h.upTo d) 0 h.start).getD none

def speaks (h : History) (d : Day) (q : Text) : Bool := match h.on d with
  | some t => t.contains q
  | none => false

theorem on_settled {h : History} {d : Day} (hok : h.ok = true) (hs : h.since ≤ d) (hu : d < h.till)
    (hd : ∀ e ∈ h.edits, e.day ≤ d) : h.on d = h.last := by
  have : h.upTo d = h.edits := by
    unfold upTo; rw [List.filter_eq_self]
    intro e he; exact Nat.ble_eq_true_of_le (hd e he)
  have h1 : Nat.blt d h.since = false := by
    cases hb : Nat.blt d h.since
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true (show Nat.ble (d + 1) h.since = true from hb)) (Nat.not_le.mpr (Nat.lt_succ_of_le hs))
  have h2 : Nat.ble h.till d = false := by
    cases hb : Nat.ble h.till d
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le.mpr hu)
  unfold on; rw [h1, h2, this, ok_sound hok]; rfl

end History

structure Article where
  id : String
  part : String
  ru : History
  kk : History

namespace Article
def ok (a : Article) : Bool := a.ru.ok && a.kk.ok
def on (a : Article) (d : Day) : Option Text := a.ru.on d
def speaks (a : Article) (d : Day) (q : Text) : Bool := a.ru.speaks d q
def text (a : Article) (d : Day) : Text := (a.ru.on d).getD Text.empty
end Article

/-! ## Writing text in source files -/

partial def encodeBytes (b : ByteArray) (lo hi : Nat) : Nat :=
  if hi ≤ lo then 0
  else if hi = lo + 1 then (b.get! lo).toNat
  else
    let mid := (lo + hi) / 2
    encodeBytes b lo mid + (encodeBytes b mid hi) <<< (8 * (mid - lo))

partial def decodeBytes (n c : Nat) (out : ByteArray) : ByteArray :=
  if n = 0 then out
  else if n = 1 then out.push (UInt8.ofNat c)
  else
    let h := n / 2
    decodeBytes (n - h) (c >>> (8 * h)) (decodeBytes h (c % (1 <<< (8 * h))) out)

def Text.words (t : Text) : String := (String.fromUTF8? (decodeBytes t.len t.code .empty)).getD "(not utf-8)"

instance : ToString Text := ⟨Text.words⟩

def mkText (s : String) : Text := let b := s.toUTF8; ⟨b.size, encodeBytes b 0 b.size⟩

elab:max "law!" s:str : term => do
  let t := mkText s.getString
  return mkApp2 (mkConst ``Text.mk) (mkNatLit t.len) (mkNatLit t.code)

/-! ## Quotations that cannot be wrong

    cite eternal : K95.a91 at 20180101 says "не могут быть изменены"

is a theorem that those words stood in the Russian text of the article on that day. If they
did not, the file does not compile. `citeKk` does the same for the Kazakh text. -/

def Says (h : History) (d : Day) (q : Text) : Prop := ∃ t i, h.on d = some t ∧ t.has i q = true

def saysAt (h : History) (d : Day) (i : Nat) (q : Text) : Bool := match h.on d with
  | some t => t.has i q
  | none => false

theorem says_of_at {h : History} {d : Day} {i : Nat} {q : Text} (hs : saysAt h d i q = true) : Says h d q := by
  unfold saysAt at hs
  split at hs
  · rename_i t ht; exact ⟨t, i, ht, hs⟩
  · cases hs

theorem Says.bytes {h : History} {d : Day} {q : Text} (hs : Says h d q) :
    ∃ t i, h.on d = some t ∧ (t.bytes.drop i).take q.len = q.bytes := by
  obtain ⟨t, i, h1, h2⟩ := hs
  exact ⟨t, i, h1, Text.has_sound h2⟩

def findBytes (hay needle : ByteArray) : Option Nat := Id.run do
  if needle.size > hay.size then return none
  for i in [0:hay.size - needle.size + 1] do
    let mut ok := true
    for j in [0:needle.size] do
      if hay.get! (i + j) != needle.get! j then ok := false; break
    if ok then return some i
  return none

unsafe def evalOnUnsafe (h d : Expr) : MetaM (Option String) := do
  let e ← mkAppM ``Option.map #[mkConst ``Text.words, ← mkAppM ``History.on #[h, d]]
  evalExpr (Option String) (← mkAppM ``Option #[mkConst ``String]) e

@[implemented_by evalOnUnsafe] opaque evalOn (h d : Expr) : MetaM (Option String)

def citeCore (doc : Option (TSyntax ``Parser.Command.docComment)) (n : Ident) (h : Term) (d : TSyntax `term) (q : Syntax) (qs : String) : CommandElabM Unit := do
  let pos ← liftTermElabM do
    let he ← elabTermEnsuringType h (mkConst ``History)
    let de ← elabTermEnsuringType d (mkConst ``Nat)
    synthesizeSyntheticMVarsNoPostponing
    let some w ← evalOn (← instantiateMVars he) (← instantiateMVars de) | throwErrorAt h "there is no text on that day"
    let some i := findBytes w.toUTF8 qs.toUTF8 | throwErrorAt q "these words are not there on that day. It reads:\n{w}"
    return i
  let i := Syntax.mkNumLit (toString pos)
  let s := Syntax.mkStrLit qs
  elabCommand (← `($[$doc]? theorem $n : Says $h $d (law!$s) := says_of_at (i := $i) (by decide +kernel)))

syntax (name := citeCmd) (docComment)? "cite " ident " : " term:max " at " term:max " says " str : command
syntax (name := citeKkCmd) (docComment)? "citeKk " ident " : " term:max " at " term:max " says " str : command

elab_rules : command
  | `($[$doc:docComment]? cite $n : $a at $d says $q) => do
    citeCore doc n (← `(Article.ru $a)) d q q.getString
  | `($[$doc:docComment]? citeKk $n : $a at $d says $q) => do
    citeCore doc n (← `(Article.kk $a)) d q q.getString

end AtaZan
