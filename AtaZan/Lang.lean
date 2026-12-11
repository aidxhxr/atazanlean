import AtaZan.K26
/-!
# Amending the 2026 Constitution

    bill ThirtyFive "The President may be elected from the age of thirty-five" where
      in a43 replace "не моложе сорока лет" with "не моложе тридцати пяти лет"
      in a43 kk replace "қырық жасқа толған" with "отыз бес жасқа толған"

A clause changes one article in one official language: Russian, or Kazakh when it says `kk`.
It works on the text as the clauses before it left it. Its words must stand there exactly once,
or, with `within "…"`, at least once after words that stand there exactly once; otherwise the bill
does not compile and the error shows the article. The clauses are `replace "…" with "…"`,
`after "…" insert "…"`, `strike "…"`, `add "…"` (at the end), `substitute "…"` (the whole text),
and `strike a51`, which takes an article out of both texts.

The bill becomes a namespace. Inside `ThirtyFive`, `a43` is article 43 with the bill's edits
added to its history and a proof that they fit, and `all` is the Constitution as amended.
`bill B "…" on A where` amends the Constitution as bill `A` leaves it.

`test name : t` proves the yes-or-no question `t` about the Constitution as it stands and keeps it.
`#test B` asks every test again inside `B` and lists those that no longer hold; the kernel answers.
`#lint B` reports what the text says about the bill: the referendum of article 92, the check of
the Constitutional Court under article 93, whether the Russian and Kazakh texts still agree, and
references left pointing at nothing. The lint reads words, so it tells you where to look.
-/
open Lean Elab Command Meta Term

namespace AtaZan

def History.reads (h : History) (q : Text) : Bool := match h.last with
  | some t => t.contains q
  | none => false

def History.readsWithin (h : History) (a b q : Text) : Bool := match h.last with
  | some t => t.contains a && (t.between a b).contains q
  | none => false

def History.lacksWithin (h : History) (a b q : Text) : Bool := match h.last with
  | some t => t.contains a && !(t.between a b).contains q
  | none => false

def History.amend (h : History) (es : List Edit) (t : Option Text) : History :=
  { h with edits := h.edits ++ es, last := t }

def patch (base news : List Article) : List Article :=
  base.map fun a => (news.find? (·.id == a.id)).getD a

abbrev Words := List (String × Option String × Option String)

def Article.words (a : Article) : String × Option String × Option String :=
  (a.id, a.ru.last.map Text.words, a.kk.last.map Text.words)

def wordsOf (as : List Article) : Words := as.map Article.words

namespace Lang

structure Bill where
  name : Name
  title : String
  base : Option Name
  clauses : Nat
  changed : Array Name
  deriving Inhabited

structure Test where
  name : Name
  doc : String
  stx : Syntax
  deriving Inhabited

initialize bills : SimplePersistentEnvExtension Bill (Array Bill) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun xs => xs.foldl (· ++ ·) #[] }

initialize tests : SimplePersistentEnvExtension Test (Array Test) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun xs => xs.foldl (· ++ ·) #[] }

unsafe def evalWordsUnsafe (e : Expr) : MetaM Words := do
  evalExpr Words (mkConst ``Words) e

@[implemented_by evalWordsUnsafe] opaque evalWords (e : Expr) : MetaM Words

/-! ## Words -/

def occurrences (t q : String) (lo : Nat) : Array Nat := Id.run do
  let h := t.toUTF8
  let n := q.toUTF8
  let mut out := #[]
  if n.size == 0 || h.size < n.size then return out
  for i in [lo:h.size + 1 - n.size] do
    let mut ok := true
    for j in [0:n.size] do
      if h.get! (i + j) != n.get! j then
        ok := false
        break
    if ok then out := out.push i
  return out

def cut (t : String) (i n : Nat) (new : String) : String :=
  let b := t.toUTF8
  (String.fromUTF8? (b.extract 0 i ++ new.toUTF8 ++ b.extract (i + n) b.size)).getD t

def has (s q : String) : Bool := !(occurrences s q 0).isEmpty

def trim (s : String) : String :=
  String.ofList ((s.toList.dropWhile (· == ' ')).reverse.dropWhile (· == ' ')).reverse

def afterWord (s w : String) : Option String :=
  match occurrences s w 0 with
  | #[] => none
  | xs => let b := s.toUTF8; String.fromUTF8? (b.extract (xs[0]! + w.utf8ByteSize) b.size)

def lower (c : Char) : Char :=
  if 0x410 ≤ c.toNat ∧ c.toNat ≤ 0x42F then Char.ofNat (c.toNat + 0x20)
  else if 0x400 ≤ c.toNat ∧ c.toNat ≤ 0x40F then Char.ofNat (c.toNat + 0x50)
  else c.toLower

def isLetter (c : Char) : Bool := c.isAlpha || decide (0x400 ≤ c.toNat ∧ c.toNat ≤ 0x4FF)

def tokens (s : String) : Array String :=
  ((s.replace "\n" " ").splitOn " ").filter (· ≠ "") |>.toArray

def lowWords (s : String) : Array String :=
  tokens (String.ofList (s.toList.map fun c => if isLetter c then lower c else ' '))

def stem (w : String) : String := String.ofList (w.toList.take (max 4 (w.length - 4)))

def mentions (text matter : String) : Bool :=
  let ws := lowWords text
  let ms := (lowWords matter).map stem
  !ms.isEmpty && (List.range ws.size).any fun j =>
    (List.range ms.size).all fun i => (ws.getD (j + i) "").startsWith ms[i]!

/-! ## Paragraphs and references -/

def paraKey (l : String) : Option Nat :=
  let cs := l.toList
  let ds := cs.takeWhile Char.isDigit
  if !ds.isEmpty && (cs.drop ds.length).take 2 == ['.', ' '] then (String.ofList ds).toNat? else none

def paras (s : String) : Array (Nat × String) := Id.run do
  let mut out : Array (Nat × String) := #[]
  for l in s.splitOn "\n" do
    if l == "" then continue
    match paraKey l with
    | some n => out := out.push (n, l)
    | none =>
      if out.isEmpty then out := out.push (0, l)
      else out := out.modify (out.size - 1) fun (k, p) => (k, p ++ "\n" ++ l)
  return out

def para? (s : String) (n : Nat) : Option String := ((paras s).find? (·.1 == n)).map (·.2)

def body (p : String) : String :=
  match paraKey p with
  | some n => String.ofList (p.toList.drop ((toString n).length + 2))
  | none => p

def place (a : String) (n : Nat) : String := if n == 0 then a else s!"{a}({n})"

def named (a : String) (n : Nat) : String := s!"art {place a n}"

def sentences (p : String) : List String := ((body p).replace "\n" ". ").splitOn ". "

def changedParas (a b : Option String) : Array Nat :=
  let pa := (a.map paras).getD #[]
  let pb := (b.map paras).getD #[]
  let keys := (pa.map (·.1) ++ pb.map (·.1)).foldl (fun acc k => if acc.contains k then acc else acc.push k) #[]
  keys.filter fun k => ((pa.find? (·.1 == k)).map (·.2)) != ((pb.find? (·.1 == k)).map (·.2))

structure Ref where
  art : String
  para : Option Nat
  item : Option Nat
  quote : String
  deriving BEq, Inhabited

def stripEnd (w : String) : String :=
  String.ofList (w.toList.reverse.dropWhile (fun c => c == ',' || c == '.' || c == ';' || c == ':')).reverse

def num? (w : String) : Option String :=
  let w := stripEnd w
  match w.toList with
  | c :: cs => if c.isDigit && cs.all (fun c => c.isDigit || c == '-') then some w else none
  | [] => none

def nat? (w : String) : Option Nat := (num? w).bind String.toNat?

def item? (w : String) : Option Nat :=
  let cs := (stripEnd w).toList
  if cs.length ≥ 2 && cs.getLast? == some ')' then (String.ofList cs.dropLast).toNat? else none

partial def collect {α} (f : String → Option α) (ws : Array String) (j : Nat) (acc : Array α := #[]) : Array α × Nat :=
  match f (ws.getD j "") with
  | some x => collect f ws (j + 1) (acc.push x)
  | none =>
    if !acc.isEmpty && (ws.getD j "" == "и" || ws.getD j "" == "және") && (f (ws.getD (j + 1) "")).isSome then
      collect f ws (j + 1) acc
    else (acc, j)

def target (self : String) (ws : Array String) (j : Nat) : String × Nat :=
  if ws.getD j "" == "настоящей" && (ws.getD (j + 1) "").startsWith "стать" then (self, j + 2)
  else if (ws.getD j "").startsWith "стать" then
    match num? (ws.getD (j + 1) "") with
    | some m => (m, j + 2)
    | none => (self, j)
  else (self, j)

def quoteOf (ws : Array String) (i j : Nat) : String := stripEnd (" ".intercalate (ws.extract i j).toList)

partial def refsRu (self s : String) : Array Ref := Id.run do
  let ws := tokens s
  let mut out := #[]
  let mut i := 0
  while i < ws.size do
    let w := ws[i]!
    if w.startsWith "подпункт" then
      let (items, j) := collect item? ws (i + 1)
      let (ps, j) := if (ws.getD j "").startsWith "пункт" then collect nat? ws (j + 1) else (#[], j)
      let (a, j) := target self ws j
      for m in items do out := out.push ⟨a, ps[0]?, some m, quoteOf ws i j⟩
      i := max j (i + 1)
    else if w.startsWith "пункт" then
      let (ps, j) := collect nat? ws (i + 1)
      let (a, j) := target self ws j
      for n in ps do out := out.push ⟨a, some n, none, quoteOf ws i j⟩
      i := max j (i + 1)
    else if w.startsWith "стать" then
      let (as, j) := collect num? ws (i + 1)
      for a in as do out := out.push ⟨a, none, none, quoteOf ws i j⟩
      i := max j (i + 1)
    else i := i + 1
  return out

def kkNum? (stems : List String) (w : String) : Option String :=
  let cs := w.toList
  let ds := cs.takeWhile Char.isDigit
  match cs.drop ds.length with
  | '-' :: rest => if !ds.isEmpty && stems.any (fun st => (String.ofList rest).startsWith st) then some (String.ofList ds) else none
  | _ => none

partial def kkTail (ws : Array String) (j : Nat) : Array Nat × Array Nat × Nat := Id.run do
  let mut k := j
  let mut pre : Array Nat := #[]
  while (nat? (ws.getD k "")).isSome || ws.getD k "" == "және" do
    if let some n := nat? (ws.getD k "") then pre := pre.push n
    k := k + 1
  let mut ps : Array Nat := #[]
  let mut j := j
  if let some n := (kkNum? ["тармақ", "тармағ"] (ws.getD k "")).bind String.toNat? then
    ps := pre.push n
    j := k + 1
  let (items, e) := collect item? ws j
  if !items.isEmpty && (ws.getD e "").startsWith "тармақша" then return (ps, items, e + 1)
  return (ps, #[], j)

partial def refsKk (self s : String) : Array Ref := Id.run do
  let ws := tokens s
  let mut out := #[]
  let mut i := 0
  while i < ws.size do
    let w := ws[i]!
    let own := w == "баптың" && i > 0 && (ws[i - 1]! == "осы" || ws[i - 1]! == "Осы")
    match kkNum? ["бап", "баб"] w, own with
    | some a, _ =>
      let mut k := i
      while k > 0 && ((num? ws[k - 1]!).isSome || (ws[k - 1]! == "және" && k > 1 && (num? ws[k - 2]!).isSome)) do k := k - 1
      let arts := ((ws.extract k i).filterMap num?).push a
      let (ps, items, j) := kkTail ws (i + 1)
      for b in arts do
        if ps.isEmpty && items.isEmpty then out := out.push ⟨b, none, none, quoteOf ws k j⟩
        if ps.isEmpty then
          for m in items do out := out.push ⟨b, none, some m, quoteOf ws k j⟩
        for p in ps do
          if items.isEmpty then out := out.push ⟨b, some p, none, quoteOf ws k j⟩
          for m in items do out := out.push ⟨b, some p, some m, quoteOf ws k j⟩
      i := max j (i + 1)
    | none, true =>
      let (ps, items, j) := kkTail ws (i + 1)
      for p in ps do
        if items.isEmpty then out := out.push ⟨self, some p, none, quoteOf ws (i - 1) j⟩
        for m in items do out := out.push ⟨self, some p, some m, quoteOf ws (i - 1) j⟩
      i := max j (i + 1)
    | none, false => i := i + 1
  return out

def textOf (cs : Words) (kk : Bool) (a : String) : Option String :=
  (cs.find? (·.1 == a)).bind fun x => if kk then x.2.2 else x.2.1

def missing (cs : Words) (kk : Bool) (r : Ref) : Option String :=
  match textOf cs kk r.art with
  | none => some s!"art {r.art} will not be there"
  | some t =>
    match (match r.para with | some n => para? t n | none => some t) with
    | none => some s!"art {r.art} will have no paragraph {r.para.getD 0}"
    | some p =>
      match r.item with
      | some m => if (p.splitOn "\n").any (·.startsWith s!"{m}) ") then none else some s!"art {r.art} will have no item {m})"
      | none => none

def broken (cs : Words) : Array (String × Bool × Ref × String) := Id.run do
  let mut out := #[]
  for (id, ru, kk) in cs do
    if let some t := ru then
      for r in refsRu id t do
        if let some why := missing cs false r then out := out.push (id, false, r, why)
    if let some t := kk then
      for r in refsKk id t do
        if let some why := missing cs true r then out := out.push (id, true, r, why)
  return out

/-! ## The lint -/

def lang (kk : Bool) : String := if kk then "Kazakh" else "Russian"

def referendum (old : Words) : Array String :=
  match textOf old false "92" with
  | none => #["Referendum (art 92): article 92 is not there, so the text does not say how it is amended."]
  | some t => Id.run do
    let mut out := #[]
    let p1 := (para? t 1).getD ""
    out := out.push (if has p1 "референдум" then "Referendum (art 92): only a nationwide referendum can make this change."
      else s!"Referendum (art 92): «{body p1}»")
    if let some w := afterWord p1 "проводимым " then out := out.push s!"  called «{stripEnd w}» (92(1))"
    for (n, label) in [(2, "valid if"), (3, "adopted if")] do
      if let some p := para? t n then
        out := out.push (match afterWord p "если " with
          | some w => s!"  {label} «{stripEnd w}» (92({n}))"
          | none => s!"  «{body p}» (92({n}))")
    for (id, ru, _) in old do
      if id != "92" && id != "93" then
        if let some s := ru then
          for (n, p) in paras s do
            if has p "изменения и дополнения в Конституцию" then out := out.push s!"  also «{body p}» ({place id n})"
    return out

def changes (old new : Words) : Array (String × Nat) := Id.run do
  let mut out := #[]
  for (id, ru, kk) in new do
    let (r0, k0) := ((old.find? (·.1 == id)).map (·.2)).getD (none, none)
    for n in changedParas r0 ru ++ changedParas k0 kk do
      unless out.contains (id, n) do out := out.push (id, n)
  return out

def court (old new : Words) : Array String := Id.run do
  let some t93 := textOf old false "93" | return #["Court (art 93): no check. Article 93 is not there."]
  let guards := (refsRu "93" t93).filterMap fun r => r.para.map (r.art, ·)
  let mut kept : Array (String × Nat × String) := #[]
  let mut matters : Array (String × String) := #[]
  let mut live : Array String := #[]
  let mut notes : Array String := #[]
  for (a, n) in guards do
    let g := named a n
    match (textOf old false a).bind (para? · n) with
    | none => notes := notes.push s!"  art 93 names {g}, which is not there, so it guards nothing"
    | some p =>
      if !has p "неизменн" then notes := notes.push s!"  {g} no longer makes anything unchangeable"
      else
        live := live.push g
        let ps := (refsRu a p).filterMap fun r => r.para.map (r.art, ·)
        if ps.isEmpty then
          let list := ((body ((p.splitOn "неизменн").headD "")).replace "Республики Казахстан" "").splitOn ", "
          for m in list.map trim do
            if m != "" then matters := matters.push (m, g)
        else
          for (b, k) in ps do kept := kept.push (b, k, g)
  let mut refuse : Array String := #[]
  for (a, n) in changes old new do
    if guards.contains (a, n) || a == "93" then
      notes := notes.push s!"  {named a n} itself changes; no provision makes it unchangeable"
    else
      for (b, k, g) in kept do
        if a == b && n == k then refuse := refuse.push s!"  {named a n} changes, and {g} makes it unchangeable"
      let s0 := sentences (((textOf old false a).bind (para? · n)).getD "")
      let s1 := sentences (((textOf new false a).bind (para? · n)).getD "")
      let texts := if s0 == s1 then s0 else s0.filter (!s1.contains ·) ++ s1.filter (!s0.contains ·)
      for (m, g) in matters do
        if texts.any (mentions · m) then refuse := refuse.push s!"  {named a n} changes, and it speaks of «{m}», which {g} makes unchangeable"
  if refuse.isEmpty then
    let verdict := if live.isEmpty then "nothing that art 93 names still makes anything unchangeable."
      else s!"checked against {" and ".intercalate live.toList}, the bill changes nothing {if live.size == 1 then "it makes" else "they make"} unchangeable."
    return #[s!"Court (art 93): passes; {verdict}"] ++ notes
  else
    return #["Court (art 93): refused. The Constitutional Court must find against the bill, so it cannot go to a referendum:"] ++ refuse ++ notes

def languages (old new : Words) : Array String := Id.run do
  let mut both : Array String := #[]
  let mut odd : Array String := #[]
  for (id, ru, kk) in new do
    let (r0, k0) := ((old.find? (·.1 == id)).map (·.2)).getD (none, none)
    let rs := changedParas r0 ru
    let ks := changedParas k0 kk
    for n in rs do
      if ks.contains n then both := both.push (named id n) else odd := odd.push s!"  {named id n} changes in Russian only"
    for n in ks do
      unless rs.contains n do odd := odd.push s!"  {named id n} changes in Kazakh only"
  if odd.isEmpty && both.isEmpty then return #["Languages: the bill changes no text."]
  if odd.isEmpty then
    return #[s!"Languages: in step; {", ".intercalate both.toList} change{if both.size == 1 then "s" else ""} in both texts."]
  return #["Languages: out of step. The two official texts no longer agree:"] ++ odd

def references (old new : Words) : Array String :=
  let before := broken old
  let after := (broken new).filter fun (id, kk, r, _) => !before.any fun (id', kk', r', _) => id == id' && kk == kk' && r == r'
  if after.isEmpty then #["References: none left dangling."]
  else #[s!"References: {after.size} left dangling."] ++ after.map fun (id, kk, r, why) => s!"  art {id} ({lang kk}) «{r.quote}»: {why}"

def lint (b : Bill) (old new : Words) : String :=
  let on := match b.base with
    | some n => s!"the Constitution as {n.componentsRev.headD n} leaves it"
    | none => "the 2026 Constitution"
  let head := s!"{b.title}\n{b.clauses} clause{if b.clauses == 1 then " fits" else "s fit"} {on}."
  "\n".intercalate (head :: (referendum old ++ court old new ++ languages old new ++ references old new).toList)

/-! ## Commands -/

declare_syntax_cat amendClause (behavior := both)
syntax amendKk := &"kk"
syntax "in " ident (amendKk)? (&" within " str)? &" replace " str &" with " str : amendClause
syntax "in " ident (amendKk)? (&" within " str)? &" after " str &" insert " str : amendClause
syntax "in " ident (amendKk)? (&" within " str)? &" strike " str : amendClause
syntax "in " ident (amendKk)? &" add " str : amendClause
syntax "in " ident (amendKk)? &" substitute " str : amendClause
syntax &"strike " ident : amendClause
syntax (name := billCmd) (docComment)? "bill " ident str (&" on " ident)? " where" (ppLine amendClause)+ : command

structure Draft where
  key : Name
  base : Name
  id : String
  ru : Option String
  kk : Option String
  ruOps : Array Term := #[]
  kkOps : Array Term := #[]
  deriving Inhabited

def findBill (b : Ident) : CommandElabM Bill := do
  let some r := (bills.getState (← getEnv)).toList.reverse.find? (fun r => r.name == b.getId || b.getId.isSuffixOf r.name)
    | throwErrorAt b "there is no bill called {b.getId}"
  return r

inductive Change where
  | replace (w : Option (TSyntax `str)) (x : TSyntax `str) (y : String)
  | after (w : Option (TSyntax `str)) (x : TSyntax `str) (y : String)
  | add (y : String)
  | whole (y : String)

def locate (d : Draft) (kk : Bool) (t : String) (w : Option (TSyntax `str)) (q : TSyntax `str) : CommandElabM Nat := do
  let mut lo := 0
  let place := s!"the {lang kk} text of article {d.id}"
  if let some w := w then
    match occurrences t w.getString 0 with
    | #[i] => lo := i
    | #[] => throwErrorAt w "these words are not in {place}. It reads:\n{t}"
    | xs => throwErrorAt w "these words stand {xs.size} times in {place}. It reads:\n{t}"
  match occurrences t q.getString lo with
  | #[] => throwErrorAt q "these words are not in {place}{if w.isSome then " after the words in `within`" else ""}. It reads:\n{t}"
  | xs =>
    if xs.size > 1 && w.isNone then throwErrorAt q "these words stand {xs.size} times in {place}; say which with `within`. It reads:\n{t}"
    return xs[0]!

def applyChange (act : String) (d : Draft) (kk : Bool) (a : Ident) (c : Change) : CommandElabM Draft := do
  let some t := (if kk then d.kk else d.ru) | throwErrorAt a "the {lang kk} text of article {d.id} is not there"
  let (i, n, y) ← match c with
    | .replace w x y => do pure ((← locate d kk t w x), x.getString.utf8ByteSize, y)
    | .after w x y => do pure ((← locate d kk t w x) + x.getString.utf8ByteSize, 0, y)
    | .add y => pure (t.utf8ByteSize, 0, y)
    | .whole y => pure (0, t.utf8ByteSize, y)
  let old := String.fromUTF8? (t.toUTF8.extract i (i + n)) |>.getD ""
  let op ← `(AtaZan.Edit.mk $(quote act) AtaZan.now (AtaZan.Op.splice $(quote i) (law! $(Syntax.mkStrLit old)) (law! $(Syntax.mkStrLit y))))
  let t' := cut t i n y
  return if kk then { d with kk := some t', kkOps := d.kkOps.push op } else { d with ru := some t', ruOps := d.ruOps.push op }

elab_rules : command
  | `($[$doc:docComment]? bill $b $title $[on $base]? where $cs*) => do
    let baseBill ← base.mapM findBill
    let act := b.getId.toString
    let mut drafts : Array Draft := #[]
    for c in cs do
      let (a, kk, change) ← match c with
        | `(amendClause| strike $a:ident) => pure (a, false, none)
        | `(amendClause| in $a $[$k:amendKk]? $[within $w]? replace $x with $y) => pure (a, k.isSome, some (Change.replace w x y.getString))
        | `(amendClause| in $a $[$k:amendKk]? $[within $w]? after $x insert $y) => pure (a, k.isSome, some (Change.after w x y.getString))
        | `(amendClause| in $a $[$k:amendKk]? $[within $w]? strike $x) => pure (a, k.isSome, some (Change.replace w x ""))
        | `(amendClause| in $a $[$k:amendKk]? add $y) => pure (a, k.isSome, some (Change.add y.getString))
        | `(amendClause| in $a $[$k:amendKk]? substitute $y) => pure (a, k.isSome, some (Change.whole y.getString))
        | _ => throwUnsupportedSyntax
      let key := a.getId
      let idx ← match drafts.findIdx? (·.key == key) with
        | some i => pure i
        | none => do
          let env ← getEnv
          let baseName :=
            match baseBill with
            | some bb => if env.contains (bb.name ++ key) then bb.name ++ key else `AtaZan ++ key
            | none => `AtaZan ++ key
          unless env.contains baseName do throwErrorAt a "there is no article {key}"
          let ws ← liftTermElabM do evalWords (← mkAppM ``wordsOf #[← mkListLit (mkConst ``Article) [mkConst baseName]])
          let some (id, ru, kk) := ws.head? | throwErrorAt a "there is no article {key}"
          drafts := drafts.push { key, base := baseName, id, ru, kk }
          pure (drafts.size - 1)
      let d := drafts[idx]!
      match change with
      | none =>
        if d.ru.isNone && d.kk.isNone then throwErrorAt a "article {d.id} is not there"
        let op ← `(AtaZan.Edit.mk $(quote act) AtaZan.now AtaZan.Op.omit)
        drafts := drafts.set! idx { d with ru := none, kk := none, ruOps := d.ruOps.push op, kkOps := d.kkOps.push op }
      | some ch => drafts := drafts.set! idx (← applyChange act d kk a ch)
    let full := (← getCurrNamespace) ++ b.getId
    elabCommand (← `(namespace $b))
    let lastTerm (s : Option String) : CommandElabM Term := match s with
      | some s => `(some (law! $(Syntax.mkStrLit s)))
      | none => `(none)
    for d in drafts do
      let src := mkIdent (`_root_ ++ d.base)
      let ru ← if d.ruOps.isEmpty then `(AtaZan.Article.ru $src)
        else `(AtaZan.History.amend (AtaZan.Article.ru $src) [$(d.ruOps),*] $(← lastTerm d.ru))
      let kk ← if d.kkOps.isEmpty then `(AtaZan.Article.kk $src)
        else `(AtaZan.History.amend (AtaZan.Article.kk $src) [$(d.kkOps),*] $(← lastTerm d.kk))
      elabCommand (← `(def $(mkIdent d.key) : AtaZan.Article := { $src with ru := $ru, kk := $kk }))
      elabCommand (← `(theorem $(mkIdent (d.key.appendAfter "_ok")) : AtaZan.Article.ok $(mkIdent d.key) = true := by decide +kernel))
    let own := drafts.map (·.key)
    let inherited := ((baseBill.map (·.changed)).getD #[]).filter (!own.contains ·)
    for k in inherited do
      if let some bb := baseBill then
        elabCommand (← `(def $(mkIdent k) : AtaZan.Article := $(mkIdent (`_root_ ++ bb.name ++ k))))
    let baseAll := mkIdent (`_root_ ++ ((baseBill.map (·.name ++ `all)).getD `AtaZan.all))
    let ids : Array Term := own.map fun k => mkIdent k
    elabCommand (← `($[$doc:docComment]? def $(mkIdent `all) : List AtaZan.Article := AtaZan.patch $baseAll [$ids,*]))
    elabCommand (← `(end $b))
    let parent := baseBill.map Bill.name
    let record : Bill := ⟨full, title.getString, parent, cs.size, own ++ inherited⟩
    modifyEnv (bills.addEntry · record)

syntax (name := testCmd) docComment &"test " ident " : " term : command

elab_rules : command
  | `($doc:docComment test $n : $t) => do
    elabCommand (← `($doc:docComment theorem $n : ($t : Bool) = true := by decide +kernel))
    let d ← getDocStringText doc
    modifyEnv (tests.addEntry · { name := (← getCurrNamespace) ++ n.getId, doc := trim (d.replace "\n" " "), stx := t })

def askKernel (e : Expr) : MetaM Bool := do
  let r ← ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
  if r.isConstOf ``Bool.true then return true
  if r.isConstOf ``Bool.false then return false
  throwError "the kernel could not answer: {r}"

elab "#test " b:ident : command => do
  let r ← findBill b
  let ts := tests.getState (← getEnv)
  let mut fell := #[]
  for t in ts do
    let ok ← liftTermElabM <| withTheReader Core.Context
        (fun c => { c with currNamespace := r.name, openDecls := .simple `AtaZan [] :: c.openDecls }) do
      let e ← elabTermEnsuringType t.stx (mkConst ``Bool)
      synthesizeSyntheticMVarsNoPostponing
      askKernel (← instantiateMVars e)
    unless ok do fell := fell.push t
  let lines := fell.toList.map fun t => s!"  {t.name.componentsRev.headD t.name}: {t.doc}"
  logInfo m!"{"\n".intercalate (s!"{r.title}\n{ts.size} tests: {ts.size - fell.size} still hold, {fell.size} no longer {if fell.size == 1 then "does" else "do"}" :: lines)}"

elab "#lint " b:ident : command => do
  let r ← findBill b
  let baseAll := (r.base.map (· ++ `all)).getD ``AtaZan.all
  let (old, new) ← liftTermElabM do
    return (← evalWords (← mkAppM ``wordsOf #[mkConst baseAll]), ← evalWords (← mkAppM ``wordsOf #[mkConst (r.name ++ `all)]))
  logInfo m!"{lint r old new}"

end Lang
end AtaZan
