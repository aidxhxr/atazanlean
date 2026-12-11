import AtaZan.Model.Basic
/-!
# The 2026 deadlines

Art 95 of the 2026 Constitution sets deadlines counted in months: from 1 July 2026, the day it
took effect, and from the opening of the Kurultai's first session.

The rule used here: a period of `n` months from day `d` ends on the day with the same number `n`
months later; if that month is too short, on its last day. So one month from 1 July is
1 August, and one month from 31 January is 28 February. Counted the other way, ending the day
before, every last day below would move one day earlier.
-/
namespace AtaZan.Model
open AtaZan

def year (d : Nat) : Nat := d / 10000
def month (d : Nat) : Nat := d / 100 % 100
def dayOf (d : Nat) : Nat := d % 100

def leap (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

def monthLength (y m : Nat) : Nat :=
  if m = 2 then (if leap y then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30
  else 31

def valid (d : Nat) : Bool :=
  1 ≤ month d && month d ≤ 12 && 1 ≤ dayOf d && dayOf d ≤ monthLength (year d) (month d)

def addMonths (d n : Nat) : Nat :=
  let k := year d * 12 + (month d - 1) + n
  k / 12 * 10000 + (k % 12 + 1) * 100 + min (dayOf d) (monthLength (k / 12) (k % 12 + 1))

def nextDay (d : Nat) : Nat :=
  if dayOf d < monthLength (year d) (month d) then d + 1
  else if month d < 12 then year d * 10000 + (month d + 1) * 100 + 1
  else (year d + 1) * 10000 + 101

def addDays (d : Nat) : Nat → Nat
  | 0 => d
  | n + 1 => addDays (nextDay d) n

theorem monthLength_bounds (y m : Nat) : 28 ≤ monthLength y m ∧ monthLength y m ≤ 31 := by
  unfold monthLength
  (repeat' split) <;> omega

/-- Adding months to a real date gives a real date. -/
theorem addMonths_valid (d n : Nat) (h : valid d = true) : valid (addMonths d n) = true := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have hb := monthLength_bounds ((year d * 12 + (month d - 1) + n) / 12)
    ((year d * 12 + (month d - 1) + n) % 12 + 1)
  have hm := Nat.mod_lt (year d * 12 + (month d - 1) + n) (show 12 > 0 by decide)
  simp only [addMonths]
  generalize (year d * 12 + (month d - 1) + n) = k at hb hm
  generalize hl : monthLength (k / 12) (k % 12 + 1) = l at hb
  have hmin1 : 1 ≤ min (dayOf d) l := Nat.le_min.mpr ⟨h.1.2, by omega⟩
  have hmin2 : min (dayOf d) l ≤ l := Nat.min_le_right _ _
  have hy : year (k / 12 * 10000 + (k % 12 + 1) * 100 + min (dayOf d) l) = k / 12 := by
    unfold year; omega
  have hmo : month (k / 12 * 10000 + (k % 12 + 1) * 100 + min (dayOf d) l) = k % 12 + 1 := by
    unfold month; omega
  have hd : dayOf (k / 12 * 10000 + (k % 12 + 1) * 100 + min (dayOf d) l) = min (dayOf d) l := by
    unfold dayOf; omega
  rw [hy, hmo, hd, hl]
  omega

/-- The rule is not additive: two months from 31 January is 31 March, but one month and then
one more is 28 March. -/
theorem not_additive : addMonths 20260131 2 = 20260331 ∧ addMonths (addMonths 20260131 1) 1 = 20260328 ∧
    addMonths 20251231 2 = 20260228 := by decide +kernel

def digit (n : Nat) : Text := ⟨1, 48 + n % 10⟩

def numeral : Nat → Nat → Text
  | 0, _ => Text.empty
  | f + 1, n => if n < 10 then digit n else numeral f (n / 10) ++ digit n

def monthRu : Nat → Text
  | 1 => law!"января" | 2 => law!"февраля" | 3 => law!"марта" | 4 => law!"апреля"
  | 5 => law!"мая" | 6 => law!"июня" | 7 => law!"июля" | 8 => law!"августа"
  | 9 => law!"сентября" | 10 => law!"октября" | 11 => law!"ноября" | 12 => law!"декабря"
  | _ => law!"?"

/-- A day written as the Russian text writes it, "1 июля 2026 года". -/
def dateRu (d : Nat) : Text :=
  numeral 2 (dayOf d) ++ law!" " ++ monthRu (month d) ++ law!" " ++ numeral 4 (year d) ++ law!" года"

/-- Art 94(1) and 95(1) give 1 July 2026, the day `changeover`, as the day the 2026
Constitution took effect and the old Parliament lost its powers. -/
theorem changeover_written : dateRu changeover = law!"1 июля 2026 года" ∧
    reads (a94.ru.on now) (law!"вступает в силу с " ++ dateRu changeover) = true ∧
    reads (a95.ru.on now) (law!"прекращает свои полномочия с " ++ dateRu changeover) = true := by
  decide +kernel

cite elections : a95 at now says "Выборы в Курултай должны быть объявлены Президентом Республики Казахстан в течение месяца и проведены в течение двух месяцев со дня вступления Конституции в силу."
citeKk electionsKk : a95 at now says "Конституция күшіне енген күннен бастап бір ай ішінде Қазақстан Республикасының Президенті Құрылтай сайлауын жариялауға тиіс және ол екі ай ішінде өткізілуге тиіс."
cite vicePresident : a95 at now says "2. В течение двух месяцев со дня открытия первой сессии Курултая первого созыва Президент Республики Казахстан должен назначить Вице-Президента с согласия Курултая."
cite constitutionalCourt : a95 at now says "3. Председатель и судьи Конституционного Суда должны быть назначены в течение двух месяцев со дня открытия первой сессии Курултая первого созыва."
cite electionBodies : a95 at now says "4. Председатели и члены Центральной избирательной комиссии, Высшей аудиторской палаты должны быть назначены в течение двух месяцев со дня открытия первой сессии Курултая первого созыва."
cite topOfficials : a95 at now says "5. Председатель Верховного Суда, Председатель Национального Банка, Генеральный Прокурор, Председатель Комитета национальной безопасности, Председатель Высшего Судебного Совета, Уполномоченный по правам человека должны быть назначены в течение двух месяцев со дня вступления Конституции в силу."
cite firstSession : a58 at now says "2. Первая сессия Курултая созывается Президентом Республики Казахстан не позднее тридцати дней со дня опубликования итогов выборов."

/-- Last lawful days counted from 1 July 2026: the Kurultai elections had to be called by
1 August 2026 and held by 1 September 2026, and the six officials of art 95(5) appointed by
1 September 2026. -/
theorem from_changeover : addMonths changeover 1 = 20260801 ∧ addMonths changeover 2 = 20260901 ∧
    dateRu (addMonths changeover 2) = law!"1 сентября 2026 года" := by decide +kernel

/-- The last day to convene the first session, if the results are published on day `p`. -/
def sessionBy (p : Nat) : Nat := addDays p 30

/-- The last day to appoint the Vice-President, the Constitutional Court and the two election
and audit bodies, if the first session opens on day `s`. -/
def appointBy (s : Nat) : Nat := addMonths s 2

/-- If the election results were published on any day of September 2026, the first session had to
open in October 2026 and the appointments of art 95(2)-(4) fell due in December 2026 at the
latest: 30 days after 1 September is 1 October, and two months after that is 1 December. -/
theorem september_chain : (List.range 30).all (fun i =>
      let s := sessionBy (20260901 + i)
      year s == 2026 && month s == 10 && year (appointBy s) == 2026 && month (appointBy s) == 12) = true ∧
    sessionBy 20260901 = 20261001 ∧ appointBy 20261001 = 20261201 := by decide +kernel

end AtaZan.Model
