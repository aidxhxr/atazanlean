import AtaZan.Model.Basic
/-!
# The President's term and the limit on re-election

A `Rule` holds what each redaction says about the President: the length of a term, how often
one person may be elected, whether the First President was exempt, and the age limits.
`Rule.fits` looks for the words of those numbers in the text, so a rule that drifts from the
text does not compile. A `Career` lists, for each regular election in turn, whether the person
won it; the theorems bound how long a career each rule allows.

The second half models the "four words" of 2026 art 43(1), "в соответствии с Конституцией",
as two readings of which past elections count.
-/
namespace AtaZan.Model
open AtaZan

inductive Cap where
  | inARow (n : Nat)
  | atAll (n : Nat)
  deriving DecidableEq, Repr

structure Rule where
  years : Nat
  cap : Cap
  firstExempt : Bool
  minAge : Nat
  maxAge : Option Nat
  deriving DecidableEq, Repr

def ruTerm : Nat → Text
  | 5 => law!"пять"
  | 7 => law!"семь"
  | _ => law!"?"

def ruAge : Nat → Text
  | 35 => law!"тридцати пяти"
  | 40 => law!"сорока"
  | 65 => law!"шестидесяти пяти"
  | _ => law!"?"

def ruCap : Cap → Text
  | .inARow 2 => law!"более двух раз подряд"
  | .atAll 1 => law!"более одного раза"
  | _ => law!"?"

def kkTerm : Nat → Text
  | 5 => law!"бес жыл мерзімге"
  | 7 => law!"жеті жыл мерзімге"
  | _ => law!"?"

def kkAge : Nat → Text
  | 40 => law!"қырық жасқа толған"
  | _ => law!"?"

def kkCap : Cap → Text
  | .inARow 2 => law!"адам қатарынан екі реттен артық"
  | .atAll 1 => law!"адам бір реттен артық"
  | _ => law!"?"

/-- The Russian text states this rule: `term` holds the term and ages, `limit` the limit on
re-election, and `who` is how the limit names the office. -/
def Rule.fits (r : Rule) (who : Text) (term limit : Option Text) : Bool :=
  reads term (law!"сроком на " ++ ruTerm r.years ++ law!" лет") &&
  reads term (law!"не моложе " ++ ruAge r.minAge ++ law!" лет") &&
  (match r.maxAge with
   | some m => reads term (law!"не старше " ++ ruAge m ++ law!" лет")
   | none => !reads term (law!"не старше")) &&
  reads limit (who ++ ruCap r.cap) &&
  r.firstExempt == reads limit (law!"не распространяется на Первого Президента")

/-- The Kazakh text states the same rule. -/
def Rule.fitsKk (r : Rule) (term limit : Option Text) : Bool :=
  reads term (kkTerm r.years) && reads term (kkAge r.minAge) && reads limit (kkCap r.cap) &&
  r.firstExempt == reads limit (law!"Тұңғыш Президентіне қолданылмайды")

def r1995 : Rule := ⟨5, .inARow 2, false, 35, some 65⟩
def r1998 : Rule := ⟨7, .inARow 2, false, 40, none⟩
def r2007 : Rule := ⟨5, .inARow 2, true, 40, none⟩
def r2022a : Rule := ⟨5, .inARow 2, false, 40, none⟩
def r2022b : Rule := ⟨7, .atAll 1, false, 40, none⟩
def r2026 : Rule := ⟨7, .atAll 1, false, 40, none⟩

/-- The rule of the 1995 Constitution in force on a day. -/
def rule95 (d : Nat) : Rule :=
  if d < 19981007 then r1995
  else if d < 20070521 then r1998
  else if d < 20220608 then r2007
  else if d < 20220917 then r2022a
  else r2022b

theorem rule95_redaction (d : Nat) : rule95 (redaction d) = rule95 d := by
  unfold rule95 redaction
  (repeat' split) <;> first | rfl | (exfalso; omega)

def who95 : Text := law!"лицо не может быть избрано Президентом Республики "

/-- On every day from 30 August 1995 to 30 June 2026, the Russian text of art 41 and 42 states
`rule95` of that day. -/
theorem rule95_fits {d : Nat} (h1 : 19950830 ≤ d) (h2 : d < 20260701) :
    (rule95 d).fits who95 (K95.a41.ru.on d) (K95.a42.ru.on d) = true := by
  refine k95_every_day (fun d => (rule95 d).fits who95 (K95.a41.ru.on d) (K95.a42.ru.on d)) ?_ ?_ h1 h2
  · intro d h1 h2
    rw [on_redaction (h := K95.a41.ru) (by decide +kernel) h1 h2,
      on_redaction (h := K95.a42.ru) (by decide +kernel) h1 h2, rule95_redaction d]
  · decide +kernel

/-- From 7 October 1998, when we first hold the Kazakh text, it states the same rule every day. -/
theorem rule95_fitsKk {d : Nat} (h1 : 19981007 ≤ d) (h2 : d < 20260701) :
    (rule95 d).fitsKk (K95.a41.kk.on d) (K95.a42.kk.on d) = true := by
  have h0 : 19950830 ≤ d := Nat.le_trans (by decide) h1
  have := k95_every_day
    (fun d => redaction d == 19950830 || (rule95 d).fitsKk (K95.a41.kk.on d) (K95.a42.kk.on d))
    (by
      intro d h1 h2
      rw [on_redaction (h := K95.a41.kk) (by decide +kernel) h1 h2,
        on_redaction (h := K95.a42.kk) (by decide +kernel) h1 h2, rule95_redaction d,
        redaction_redaction d])
    (by decide +kernel) h0 h2
  have hr : (redaction d == 19950830) = false := by
    unfold redaction
    (repeat' split) <;> first | rfl | (exfalso; omega)
  simpa [hr] using this

def who26 : Text := law!"лицо не может быть в соответствии с Конституцией избрано Президентом Республики Казахстан "

/-- Art 43 of the 2026 Constitution states `r2026`, in Russian and in Kazakh. -/
theorem r2026_fits : r2026.fits who26 (a43.ru.on now) (a43.ru.on now) = true ∧
    r2026.fitsKk (a43.kk.on now) (a43.kk.on now) = true := by decide +kernel

/-! ## Careers -/

abbrev Career := List Bool

def okRun (n : Nat) : Nat → Career → Bool
  | _, [] => true
  | k, true :: c => Nat.ble (k + 1) n && okRun n (k + 1) c
  | _, false :: c => okRun n 0 c

def Cap.allows : Cap → Career → Bool
  | .inARow n, c => okRun n 0 c
  | .atAll n, c => Nat.ble (c.count true) n

/-- Whether the rule lets a person win these elections; `first` marks the First President. -/
def Rule.allows (r : Rule) (first : Bool) (c : Career) : Bool := (r.firstExempt && first) || r.cap.allows c

/-- Years in office: one full term for each election won. -/
def Rule.served (r : Rule) (c : Career) : Nat := r.years * c.count true

/-- Regular elections a person can stand in between the lowest and the highest age. -/
def Rule.window (r : Rule) : Option Nat := r.maxAge.map fun m => (m - r.minAge) / r.years + 1

theorem okRun_replicate (n : Nat) : ∀ m k, k + m ≤ n → okRun n k (List.replicate m true) = true
  | 0, _, _ => rfl
  | m + 1, k, h => by
    simp only [List.replicate_succ, okRun, Bool.and_eq_true, Nat.ble_eq]
    exact ⟨by omega, okRun_replicate n m (k + 1) (by omega)⟩

theorem okRun_overflow (n : Nat) (rest : Career) : ∀ m k, n < k + m + 1 →
    okRun n k (List.replicate (m + 1) true ++ rest) = false
  | 0, k, h => by simp [okRun, Nat.ble_eq]; omega
  | m + 1, k, h => by
    rw [List.replicate_succ, List.cons_append, okRun, okRun_overflow n rest m (k + 1) (by omega),
      Bool.and_false]

theorem okRun_infix (n : Nat) (rest : Career) : ∀ (pre : Career) k,
    okRun n k (pre ++ List.replicate (n + 1) true ++ rest) = false
  | [], k => by rw [List.nil_append]; exact okRun_overflow n rest n k (by omega)
  | true :: pre, k => by
    rw [List.cons_append, List.cons_append, okRun, okRun_infix n rest pre (k + 1), Bool.and_false]
  | false :: pre, k => by rw [List.cons_append, List.cons_append, okRun]; exact okRun_infix n rest pre 0

/-- Under "not more than n times in a row" a person may win n regular elections in a row. -/
theorem inARow_allows (n : Nat) : (Cap.inARow n).allows (List.replicate n true) = true :=
  okRun_replicate n n 0 (by omega)

/-- Under "not more than n times in a row" no career has n + 1 wins in a row. -/
theorem inARow_forbids (n : Nat) (pre rest : Career) :
    (Cap.inARow n).allows (pre ++ List.replicate (n + 1) true ++ rest) = false :=
  okRun_infix n rest pre 0

/-- Longest unbroken time in office, in years, for anyone but an exempt First President: 10
(1995), 14 (1998), 10 (2007), 10 (June 2022), 7 (September 2022 and 2026). -/
theorem unbroken :
    r1995.years * 2 = 10 ∧ r1998.years * 2 = 14 ∧ r2007.years * 2 = 10 ∧ r2022a.years * 2 = 10 ∧
    r2022b.years * 1 = 7 ∧ r2026.years * 1 = 7 := by decide

def twoOn : Nat → Career
  | 0 => []
  | m + 1 => true :: true :: false :: twoOn m

theorem okRun_twoOn : ∀ m, okRun 2 0 (twoOn m) = true
  | 0 => rfl
  | m + 1 => by simp only [twoOn, okRun]; exact okRun_twoOn m

theorem count_twoOn : ∀ m, (twoOn m).count true = 2 * m
  | 0 => rfl
  | m + 1 => by simp [twoOn, count_twoOn m]; omega

/-- From 1998 to September 2022 the text set no upper age, so "twice in a row" set no limit on a
lifetime: win twice, sit one out, and repeat. -/
theorem no_lifetime_limit (r : Rule) (hr : r = r1998 ∨ r = r2007 ∨ r = r2022a) (m : Nat) :
    ∃ c, r.allows false c = true ∧ m ≤ r.served c := by
  refine ⟨twoOn m, ?_, ?_⟩
  · rcases hr with rfl | rfl | rfl <;> simp [Rule.allows, Cap.allows, okRun_twoOn, r1998, r2007, r2022a]
  · rcases hr with rfl | rfl | rfl <;> simp only [Rule.served, count_twoOn, r1998, r2007, r2022a] <;> omega

theorem okRun_two_count : ∀ (c : Career) k, k ≤ 2 → okRun 2 k c = true →
    3 * c.count true + k ≤ 2 * c.length + 2
  | [], k, hk, _ => by simp; omega
  | true :: c, k, hk, h => by
    simp only [okRun, Bool.and_eq_true, Nat.ble_eq] at h
    have := okRun_two_count c (k + 1) h.1 h.2
    simp; omega
  | false :: c, k, hk, h => by
    simp only [okRun] at h
    have := okRun_two_count c 0 (by omega) h
    simp; omega

/-- Under the original 1995 text a candidate had to be 35 to 65, so with an election every five
years one could stand at most 7 times, and win at most 5: 25 years in office. -/
theorem lifetime1995 : r1995.window = some 7 ∧
    (∀ c, c.length ≤ 7 → r1995.allows false c = true → r1995.served c ≤ 25) ∧
    r1995.allows false [true, true, false, true, true, false, true] = true ∧
    r1995.served [true, true, false, true, true, false, true] = 25 := by
  refine ⟨rfl, fun c hc h => ?_, rfl, rfl⟩
  simp only [Rule.allows, r1995, Bool.false_and, Bool.false_or, Cap.allows] at h
  have := okRun_two_count c 0 (by omega) h
  simp only [Rule.served, r1995]; omega

/-- Once only: from September 2022 (1995 text) and in 2026, at most one term in a lifetime. -/
theorem once_only (r : Rule) (hr : r = r2022b ∨ r = r2026) (c : Career) (h : r.allows false c = true) :
    r.served c ≤ 7 := by
  rcases hr with rfl | rfl <;>
  · simp only [Rule.allows, r2022b, r2026, Bool.false_and, Bool.false_or, Cap.allows, Nat.ble_eq] at h
    simp only [Rule.served, r2022b, r2026]; omega

theorem rule95_first {d : Nat} (h1 : 20070521 ≤ d) (h2 : d < 20220608) : rule95 d = r2007 := by
  unfold rule95; (repeat' split) <;> first | rfl | (exfalso; omega)

/-- From 21 May 2007 to 7 June 2022 the text exempted the First President on every day, so the
limit allowed the First President any career. -/
theorem first_exempt {d : Nat} (h1 : 20070521 ≤ d) (h2 : d < 20220608) :
    reads (K95.a42.ru.on d) (law!"не распространяется на Первого Президента") = true ∧
    ∀ c, (rule95 d).allows true c = true := by
  have hf := rule95_fits (Nat.le_trans (by decide) h1) (Nat.lt_trans h2 (by decide))
  rw [rule95_first h1 h2] at hf ⊢
  refine ⟨?_, fun c => by simp [Rule.allows, r2007]⟩
  simp only [Rule.fits, Bool.and_eq_true, beq_iff_eq] at hf
  exact hf.2.symm

/-- Anyone else was held to two in a row on those days. -/
theorem others_held {d : Nat} (h1 : 20070521 ≤ d) (h2 : d < 20220608) :
    (rule95 d).allows false [true, true, true] = false := by
  rw [rule95_first h1 h2]; rfl

/-- The exemption is gone from 8 June 2022, in both languages. -/
theorem exemption_gone : reads (K95.a42.ru.on 20220608) (law!"Первого Президента") = false ∧
    reads (K95.a42.kk.on 20220608) (law!"Тұңғыш Президент") = false := by decide +kernel

cite exemption2007 : K95.a42 at 20070521 says "Настоящее ограничение не распространяется на Первого Президента Республики Казахстан."
citeKk exemption2007Kk : K95.a42 at 20070521 says "Бұл шектеу Қазақстан Республикасының Тұңғыш Президентіне қолданылмайды."
cite sevenYears2005 : K95.a94_1 at 20070521 says "применяется к лицу, которое будет избрано Президентом Республики по итогам президентских выборов, проведенных в связи с истечением семилетнего срока полномочий Президента Республики, избранного на выборах 4 декабря 2005 года"

/-! ## The four words -/

cite once2022 : K95.a42 at 20220917 says "5. Одно и то же лицо не может быть избрано Президентом Республики более одного раза."
cite after2022 : K95.a94_2 at 20220917 says "Положение пункта 5 статьи 42 Конституции применяется к лицам, избранным Президентом Республики по итогам президентских выборов, проведенных после вступления в силу данной нормы Конституции."
cite onceUnchangeable : K95.a91 at 20220917 says "положения о том, что Президент Республики избирается сроком на семь лет и одно и то же лицо не может быть избрано Президентом Республики более одного раза, являются неизменными"
cite fourWords : a43 at now says "Одно и то же лицо не может быть в соответствии с Конституцией избрано Президентом Республики Казахстан более одного раза."
citeKk fourWordsKk : a43 at now says "Конституцияға сәйкес бір адам бір реттен артық Қазақстан Республикасының Президенті болып сайлана алмайды."
cite unchangeable43 : a43 at now says "5. Положения пункта 1 настоящей статьи неизменны."
cite beforeEnd : a43 at now says "Очередные выборы Президента Республики Казахстан проводятся не позднее двух месяцев до окончания срока его полномочий"
cite judgesOnce : a72 at now says "Одно и то же лицо не может быть назначено в соответствии с Конституцией судьей Конституционного Суда более одного раза."
cite courtChairOnce : a72 at now says "Одно и то же лицо не может быть назначено в соответствии с Конституцией Председателем Конституционного Суда более одного раза."
cite supremeChairOnce : a83 at now says "Одно и то же лицо не может быть назначено в соответствии с Конституцией Председателем Верховного Суда более одного раза."
cite prosecutorOnce : a84 at now says "Одно и то же лицо не может быть назначено в соответствии с Конституцией Генеральным Прокурором более одного раза."
citeKk judgesOnceKk : a72 at now says "Конституцияға сәйкес бір адам бір реттен артық Конституциялық Сот судьясы болып тағайындалмайды."
citeKk courtChairOnceKk : a72 at now says "Конституцияға сәйкес бір адам бір реттен артық Конституциялық Сот Төрағасы болып тағайындалмайды."
citeKk supremeChairOnceKk : a83 at now says "Конституцияға сәйкес бір адам бір реттен артық Жоғарғы Сот Төрағасы болып тағайындалмайды."
citeKk prosecutorOnceKk : a84 at now says "Конституцияға сәйкес бір адам бір реттен артық Бас Прокурор болып тағайындалмайды."
cite named1995 : a95 at now says "избранные (назначенные) в соответствии с Конституцией Республики Казахстан от 30 августа 1995 года, сохраняют свои полномочия"

/-- Only one article of the 2026 text mentions the 1995 Constitution: art 95, which names it in
full as "Конституцией Республики Казахстан от 30 августа 1995 года". -/
theorem only95 : (AtaZan.all.filter fun a => reads (a.ru.on now) (law!"1995")).length = 1 ∧
    reads (a95.ru.on now) (law!"1995") = true := by decide +kernel

inductive Charter where
  | k95
  | k26
  deriving DecidableEq, Repr

structure Election where
  day : Nat
  under : Charter
  deriving DecidableEq, Repr

/-- Art 94-2 (1995, from 17 September 2022): only elections held after that day count. -/
def counts95 (e : Election) : Bool := e.under == .k95 && Nat.blt 20220917 e.day

inductive Reading where
  /-- Every past election counts. -/
  | every
  /-- Only elections under the 2026 Constitution count: the Court's reading in its normative
  resolution No. 89-НП of 7 July 2026. -/
  | court
  deriving DecidableEq, Repr

def Reading.counts : Reading → Election → Bool
  | .every, _ => true
  | .court, e => e.under == .k26

/-- May a person who won the elections `past` be elected at `e`? -/
def may (r : Reading) (past : List Election) (e : Election) : Bool :=
  match e.under with
  | .k95 => (past.filter counts95).isEmpty
  | .k26 => (past.filter r.counts).isEmpty

/-- Under the 1995 text in force from 17 September 2022, a person elected once in an election
held after that day can never be elected again. -/
theorem k95_never_again (r : Reading) (past : List Election) (e : Election) (he : e ∈ past)
    (hc : counts95 e = true) (d : Nat) : may r past ⟨d, .k95⟩ = false := by
  have hm : e ∈ past.filter counts95 := List.mem_filter.mpr ⟨he, hc⟩
  unfold may
  cases hf : past.filter counts95 with
  | nil => rw [hf] at hm; cases hm
  | cons x xs => rfl

/-- If every past election counts, a person elected under the 1995 Constitution may not be
elected under the 2026 one. -/
theorem every_bars (past : List Election) (h : past ≠ []) (d : Nat) :
    may .every past ⟨d, .k26⟩ = false := by
  cases past with
  | nil => exact absurd rfl h
  | cons e es =>
    show (List.filter (Reading.counts .every) (e :: es)).isEmpty = false
    rw [List.filter_cons_of_pos rfl]
    rfl

/-- On the Court's reading, a person elected only under the 1995 Constitution may be elected
once more under the 2026 one. -/
theorem court_once_more (past : List Election) (h : ∀ e ∈ past, e.under = .k95) (d : Nat) :
    may .court past ⟨d, .k26⟩ = true := by
  have hf : past.filter Reading.court.counts = [] :=
    List.filter_eq_nil_iff.mpr fun e he => by simp [Reading.counts, h e he]
  simp [may, hf]

/-- On either reading, once elected under the 2026 Constitution, never again under it. -/
theorem k26_once (r : Reading) (past : List Election) (d d' : Nat) :
    may r (⟨d, .k26⟩ :: past) ⟨d', .k26⟩ = false := by
  show (List.filter r.counts (⟨d, .k26⟩ :: past)).isEmpty = false
  rw [List.filter_cons_of_pos (by cases r <;> rfl)]
  rfl

/-- The elections a person wins who stands whenever allowed and always wins; oldest first. -/
def wins (r : Reading) (past : List Election) : List Election → List Election
  | [] => past
  | e :: es => bif may r past e then wins r (e :: past) es else wins r past es

/-- The length of the term won at an election, from the text it was held under. -/
def termOf (e : Election) : Nat := match e.under with
  | .k95 => r2022b.years
  | .k26 => r2026.years

/-- The day a person who took office on day `s` leaves it, serving every term won in full and
back to back. Days are yyyymmdd, so a year is 10000. -/
def leaves (r : Reading) (s : Nat) (es : List Election) : Nat :=
  s + 10000 * ((wins r [] es).map termOf).sum

/-- A person elected under the 1995 text who took office on day `s` in 2022, and who stands at
every regular election and wins it, leaves office in 2036 on the Court's reading
and in 2029 if every election counts. `d2` and `d3` are the days of the next two elections,
held under the 2026 Constitution. -/
theorem until2036 (d1 d2 d3 s : Nat) (hs1 : 20220101 ≤ s) (hs2 : s ≤ 20221231) :
    20360101 ≤ leaves .court s [⟨d1, .k95⟩, ⟨d2, .k26⟩, ⟨d3, .k26⟩] ∧
    leaves .court s [⟨d1, .k95⟩, ⟨d2, .k26⟩, ⟨d3, .k26⟩] ≤ 20361231 ∧
    20290101 ≤ leaves .every s [⟨d1, .k95⟩, ⟨d2, .k26⟩, ⟨d3, .k26⟩] ∧
    leaves .every s [⟨d1, .k95⟩, ⟨d2, .k26⟩, ⟨d3, .k26⟩] ≤ 20291231 := by
  simp [leaves, wins, may, Reading.counts, termOf, r2022b, r2026]
  omega

end AtaZan.Model
