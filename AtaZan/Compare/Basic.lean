import AtaZan.K95
import AtaZan.K26
/-!
# Checks for comparing texts

The record types that `tools/compare.py` writes out and the Bool checks the kernel runs on them.
-/
namespace AtaZan.Compare

/-- 30 June 2026, the last day of the 1995 Constitution. -/
def lastDay : Day := 20260630

/-- Words that stand in a 2026 article on 1 July 2026 and in a 1995 article on 30 June 2026. -/
structure Kept where
  new : History
  at_ : Nat
  old : History
  oldAt : Nat
  quote : Text

def Kept.ok (k : Kept) : Bool := saysAt k.new changeover k.at_ k.quote && saysAt k.old lastDay k.oldAt k.quote

theorem Kept.sound {k : Kept} (h : k.ok = true) : Says k.new changeover k.quote ∧ Says k.old lastDay k.quote := by
  simp only [Kept.ok, Bool.and_eq_true] at h
  exact ⟨says_of_at h.1, says_of_at h.2⟩

/-- Words in the Russian and in the Kazakh text of one article on the same day. -/
structure Pair where
  ru : History
  kk : History
  day : Day
  ruAt : Nat
  ruWords : Text
  kkAt : Nat
  kkWords : Text

def Pair.ok (p : Pair) : Bool := saysAt p.ru p.day p.ruAt p.ruWords && saysAt p.kk p.day p.kkAt p.kkWords

def nl : Text := law!"\n"

/-- A line of `t` begins at byte `i` with `q`. -/
def lineAt (t : Text) (i : Nat) (q : Text) : Bool := (Nat.beq i 0 || t.has (i - 1) nl) && t.has i q

def isDigit (c : Nat) : Bool := Nat.ble 48 c && Nat.ble c 57

/-- After a run of digits and dashes comes a dot. -/
def dotAfter : List Nat → Bool
  | c :: cs => bif isDigit c || Nat.beq c 45 then dotAfter cs else Nat.beq c 46
  | [] => false

/-- Some line after the first begins with a paragraph number such as `3.` or `3-1.`. -/
def paraBreak : List Nat → Bool
  | c :: cs => (Nat.beq c 10 && (match cs with | d :: ds => isDigit d && dotAfter ds | [] => false)) || paraBreak cs
  | [] => false

/-- A cross-reference and where it lands. The words stand in `src` at byte `at_` on `day`, and the
cited article `dst` has text that day. `para` is the line that begins with the cited paragraph's
number, `line` the line of the cited sub-paragraph or part. When both are given, `line` comes after
`para` and no line between them begins with a paragraph number. -/
structure Hit where
  src : History
  day : Day
  at_ : Nat
  words : Text
  dst : History
  para : Option (Nat × Text)
  line : Option (Nat × Text)

def lands (t : Text) : Option (Nat × Text) → Option (Nat × Text) → Bool
  | none, none => true
  | some (p, a), none => lineAt t p a
  | none, some (i, c) => lineAt t i c
  | some (p, a), some (i, c) => lineAt t p a && lineAt t i c && Nat.blt p i && !paraBreak (t.slice p (i - p)).bytes

def Hit.ok (h : Hit) : Bool := saysAt h.src h.day h.at_ h.words && match h.dst.on h.day with
  | some t => lands t h.para h.line
  | none => false

theorem Hit.sound {h : Hit} (hh : h.ok = true) :
    Says h.src h.day h.words ∧ ∃ t, h.dst.on h.day = some t ∧ lands t h.para h.line = true := by
  unfold Hit.ok at hh
  rw [Bool.and_eq_true] at hh
  refine ⟨says_of_at hh.1, ?_⟩
  have h2 := hh.2
  split at h2
  · rename_i t ht; exact ⟨t, ht, h2⟩
  · cases h2

end AtaZan.Compare
