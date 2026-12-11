import AtaZan.Model.Basic
/-!
# Seats

The 1995 Parliament had two chambers. The Senate had two deputies from each region (oblast, city
of republican significance and the capital) and some appointed by the President; the Mazhilis
had a fixed number of seats. The number of regions is set by law, not by the Constitution, so it
is a parameter here. The 2026 Kurultai has one chamber of 145 deputies.

Numbers stand in the text as words, "ста семи"; `Seats.fits` looks for the words of each number.
-/
namespace AtaZan.Model
open AtaZan

structure Seats where
  /-- Senators from each region. -/
  perRegion : Nat
  /-- Senators appointed by the President. -/
  appointed : Nat
  /-- Of these, appointed on the proposal of the Assembly of People of Kazakhstan. -/
  onAssembly : Nat
  mazhilis : Nat
  /-- Mazhilis deputies elected by the Assembly of People of Kazakhstan. -/
  byAssembly : Nat
  deriving DecidableEq, Repr

/-- Number words as they stand at the start of a sentence. -/
def ruNom : Nat → Text
  | 5 => law!"пять"
  | 7 => law!"Семь"
  | 9 => law!"Девять"
  | 10 => law!"Десять"
  | 15 => law!"Пятнадцать"
  | _ => law!"?"

/-- Number words after "из" and "по". -/
def ruGen : Nat → Text
  | 2 => law!"два"
  | 67 => law!"шестидесяти семи"
  | 77 => law!"семидесяти семи"
  | 98 => law!"девяноста восьми"
  | 107 => law!"ста семи"
  | 145 => law!"ста сорока пяти"
  | _ => law!"?"

/-- Art 50 and 51 of the 1995 Constitution state these seats. -/
def Seats.fits (s : Seats) (t50 t51 : Option Text) : Bool :=
  reads t50 (law!"по " ++ ruGen s.perRegion ++ law!" человека от каждой области") &&
  reads t50 (ruNom s.appointed ++ law!" депутатов Сената назначаются Президентом Республики") &&
  (bif s.onAssembly == 0 then !reads t50 (law!"Ассамбле")
   else reads t50 (law!", " ++ ruNom s.onAssembly ++ law!" из которых – по предложению Ассамблеи народа Казахстана")) &&
  reads t50 (law!"Мажилис состоит из " ++ ruGen s.mazhilis ++ law!" депутатов") &&
  (bif s.byAssembly == 0 then !reads t51 (law!"Ассамбле")
   else reads t51 (ruNom s.byAssembly ++ law!" депутатов Мажилиса избираются Ассамблеей народа Казахстана") &&
     reads t51 (law!"Избрание " ++ ruGen (s.mazhilis - s.byAssembly) ++ law!" депутатов Мажилиса"))

def s1995 : Seats := ⟨2, 7, 0, 67, 0⟩
def s1998 : Seats := ⟨2, 7, 0, 77, 0⟩
def s2007 : Seats := ⟨2, 15, 0, 107, 9⟩
def s2023 : Seats := ⟨2, 10, 5, 98, 0⟩

/-- The seats of the 1995 Constitution on a day. -/
def seats95 (d : Nat) : Seats :=
  if d < 19981007 then s1995
  else if d < 20070521 then s1998
  else if d < 20230101 then s2007
  else s2023

theorem seats95_redaction (d : Nat) : seats95 (redaction d) = seats95 d := by
  unfold seats95 redaction
  (repeat' split) <;> first | rfl | (exfalso; omega)

/-- On every day from 30 August 1995 to 30 June 2026, art 50 and 51 state `seats95` of that day. -/
theorem seats95_fits {d : Nat} (h1 : 19950830 ≤ d) (h2 : d < 20260701) :
    (seats95 d).fits (K95.a50.ru.on d) (K95.a51.ru.on d) = true := by
  refine k95_every_day (fun d => (seats95 d).fits (K95.a50.ru.on d) (K95.a51.ru.on d)) ?_ ?_ h1 h2
  · intro d h1 h2
    rw [on_redaction (h := K95.a50.ru) (by decide +kernel) h1 h2,
      on_redaction (h := K95.a51.ru) (by decide +kernel) h1 h2, seats95_redaction d]
  · decide +kernel

def Seats.senate (s : Seats) (regions : Nat) : Nat := s.perRegion * regions + s.appointed

def Seats.total (s : Seats) (regions : Nat) : Nat := s.senate regions + s.mazhilis

/-- Seats in both chambers with `r` regions: 2r + 74 (1995), 2r + 84 (1998), 2r + 122 (2007),
2r + 108 (2023). -/
theorem totals (r : Nat) : s1995.total r = 2 * r + 74 ∧ s1998.total r = 2 * r + 84 ∧
    s2007.total r = 2 * r + 122 ∧ s2023.total r = 2 * r + 108 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Seats.total, Seats.senate, s1995, s1998, s2007, s2023] <;> omega

/-- From 2007 to 2022 the Assembly elected 9 of the 107 Mazhilis deputies, more than 8 and less
than 9 in a hundred; from 2023 it proposed 5 of the 10 appointed senators and elected no deputy. -/
theorem assembly : s2007.byAssembly = 9 ∧ s2007.mazhilis = 107 ∧
    8 * 107 < 100 * 9 ∧ 100 * 9 < 9 * 107 ∧
    s2023.onAssembly * 2 = s2023.appointed ∧ s2023.byAssembly = 0 := by decide

/-- The 2026 Kurultai is smaller than the two chambers of 2023 together whenever there are more
than 18 regions, and larger when there are 18 or fewer. -/
theorem kurultai_vs_2023 (r : Nat) : (145 < s2023.total r ↔ 18 < r) ∧ (s2023.total r < 145 ↔ r ≤ 18) := by
  have e : s2023.total r = 2 * r + 108 := by simp [Seats.total, Seats.senate, s2023]
  rw [e]
  exact ⟨⟨fun h => by omega, fun h => by omega⟩, ⟨fun h => by omega, fun h => by omega⟩⟩

cite senate1995 : K95.a50 at 19950830 says "Семь депутатов Сената назначаются Президентом Республики на срок полномочий Парламента."
cite mazhilis1998 : K95.a50 at 19981007 says "Десять депутатов избираются на основе партийных списков по системе пропорционального представительства"
citeKk senate2007Kk : K95.a50 at 20070521 says "Сенаттың он бес депутатын Республика Президенті тағайындайды."
citeKk mazhilis2007Kk : K95.a50 at 20070521 says "жүз жеті депутаттан тұрады."
citeKk assembly2007Kk : K95.a51 at 20070521 says "Мәжілістің тоғыз депутатын Қазақстан халқы Ассамблеясы сайлайды."
citeKk senate2023Kk : K95.a50 at 20230101 says "Сенаттың он депутатын, оның ішінде бесеуін Қазақстан халқы Ассамблеясының ұсынысы бойынша Республика Президенті тағайындайды."
citeKk mazhilis2023Kk : K95.a50 at 20230101 says "тоқсан сегіз депутаттан тұрады."

/-! ## The Kurultai -/

def kurultai : Nat := 145

cite kurultaiSeats : a53 at now says "1. Курултай состоит из ста сорока пяти депутатов, избираемых в порядке, установленном конституционным законом, по системе пропорционального представительства по территории единого общенационального избирательного округа."
citeKk kurultaiSeatsKk : a53 at now says "бір жүз қырық бес депутаттан тұрады."
cite constitutionalLaws : a61 at now says "Конституционные законы принимаются по вопросам, предусмотренным Конституцией Республики Казахстан, большинством не менее двух третей голосов от общего числа депутатов Курултая."
cite veto : a56 at now says "большинством в три четверти голосов от общего числа депутатов, а по законам или статьям закона большинством в две трети голосов от общего числа депутатов преодолеет возражения Президента"
cite noConfidence : a56 at now says "по инициативе не менее одной пятой от общего числа депутатов Курултая вправе большинством голосов от общего числа депутатов Курултая выразить вотум недоверия Правительству"
cite councilAdvises : a70 at now says "1. Қазақстан Халық Кеңесі (Народный Совет Казахстана) – высший консультативный орган"

/-- `ruGen kurultai` is the number word in art 53(1). -/
theorem kurultai_word : reads (a53.ru.on now) (law!"из " ++ ruGen kurultai ++ law!" депутатов") = true := by
  decide +kernel

/-- The fewest votes out of `n` that make at least `a / b` of all deputies. -/
def atLeast (a b n : Nat) : Nat := (a * n + b - 1) / b

/-- Out of 145: two thirds is 97 votes, three quarters 109, one fifth 29; a majority of all
deputies is 73. -/
theorem thresholds :
    atLeast 2 3 kurultai = 97 ∧ 3 * 97 ≥ 2 * 145 ∧ 3 * 96 < 2 * 145 ∧
    atLeast 3 4 kurultai = 109 ∧ 4 * 109 ≥ 3 * 145 ∧ 4 * 108 < 3 * 145 ∧
    atLeast 1 5 kurultai = 29 ∧ 5 * 29 ≥ 145 ∧ 5 * 28 < 145 ∧
    2 * 73 > kurultai ∧ 2 * 72 ≤ kurultai := by decide

end AtaZan.Model
