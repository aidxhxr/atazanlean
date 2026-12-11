import AtaZan.Model.Basic
/-!
# The capital

Art 2(3) of the 1995 Constitution left the place of the capital to a law. From 21 May 2007 it
named Астана, from 23 March 2019 Нур-Султан, and from 17 September 2022 Астана again. The 2026
Constitution names Астана in art 2(4). In Kazakh even the noun for "capital" changed with the
name: "елорда" beside Астана, "астана" beside Нұр-Сұлтан.
-/
namespace AtaZan.Model
open AtaZan

inductive City where
  | astana
  | nurSultan
  deriving DecidableEq, Repr

def City.ru : City → Text
  | .astana => law!"Астана"
  | .nurSultan => law!"Нур-Султан"

/-- The city and the Kazakh noun for "capital" that stands beside it. -/
def City.kk : City → Text
  | .astana => law!"елордасы Астана"
  | .nurSultan => law!"астанасы Нұр-Сұлтан"

/-- The capital named in 1995 art 2(3) on a day; `none` while the text left it to a law. -/
def capital95 (d : Nat) : Option City :=
  if d < 20070521 then none
  else if d < 20190323 then some .astana
  else if d < 20220917 then some .nurSultan
  else some .astana

theorem capital95_redaction (d : Nat) : capital95 (redaction d) = capital95 d := by
  unfold capital95 redaction
  (repeat' split) <;> first | rfl | (exfalso; omega)

/-- Paragraph 3 of art 2 names this capital, or leaves it to a law. -/
def capitalFits : Option City → Text → Bool
  | none, t => t.contains (law!"местонахождение и статус ее столицы определяются законом") &&
      !t.contains (law!"Столицей")
  | some c, t => t.contains (law!"Столицей Казахстана является город " ++ c.ru ++ law!".")

def capitalFitsKk : Option City → Text → Bool
  | none, t => t.contains (law!"астанасының орналасатын жері мен мәртебесі заңмен белгіленеді") &&
      !t.contains (law!"қаласы болып табылады")
  | some c, t => t.contains (law!"Қазақстанның " ++ c.kk ++ law!" қаласы болып табылады.")

/-- On every day from 30 August 1995 to 30 June 2026, art 2(3) in Russian names `capital95`. -/
theorem capital95_fits {d : Nat} (h1 : 19950830 ≤ d) (h2 : d < 20260701) :
    capitalFits (capital95 d) (line (K95.a2.ru.on d) (law!"\n3. ")) = true := by
  refine k95_every_day (fun d => capitalFits (capital95 d) (line (K95.a2.ru.on d) (law!"\n3. ")))
    ?_ ?_ h1 h2
  · intro d h1 h2
    rw [on_redaction (h := K95.a2.ru) (by decide +kernel) h1 h2, capital95_redaction d]
  · decide +kernel

/-- From 7 October 1998 the Kazakh text names the same capital every day. -/
theorem capital95_fitsKk {d : Nat} (h1 : 19981007 ≤ d) (h2 : d < 20260701) :
    capitalFitsKk (capital95 d) (line (K95.a2.kk.on d) (law!"\n3. ")) = true := by
  have h0 : 19950830 ≤ d := Nat.le_trans (by decide) h1
  have := k95_every_day (fun d => redaction d == 19950830 ||
      capitalFitsKk (capital95 d) (line (K95.a2.kk.on d) (law!"\n3. ")))
    (by
      intro d h1 h2
      rw [on_redaction (h := K95.a2.kk) (by decide +kernel) h1 h2, capital95_redaction d,
        redaction_redaction d])
    (by decide +kernel) h0 h2
  have hr : (redaction d == 19950830) = false := by
    unfold redaction
    (repeat' split) <;> first | rfl | (exfalso; omega)
  simpa [hr] using this

/-- The 2022 amendment put back word for word the 2017 paragraphs 3 and 3-1 of art 2, in both
languages; the 2019 text differed in both. -/
theorem astana_restored :
    line (K95.a2.ru.on 20220917) (law!"\n3. ") = line (K95.a2.ru.on 20170310) (law!"\n3. ") ∧
    line (K95.a2.ru.on 20220917) (law!"\n3-1. ") = line (K95.a2.ru.on 20170310) (law!"\n3-1. ") ∧
    line (K95.a2.kk.on 20220917) (law!"\n3. ") = line (K95.a2.kk.on 20170310) (law!"\n3. ") ∧
    line (K95.a2.kk.on 20220917) (law!"\n3-1. ") = line (K95.a2.kk.on 20170310) (law!"\n3-1. ") ∧
    line (K95.a2.ru.on 20190323) (law!"\n3. ") ≠ line (K95.a2.ru.on 20170310) (law!"\n3. ") ∧
    line (K95.a2.kk.on 20190323) (law!"\n3. ") ≠ line (K95.a2.kk.on 20170310) (law!"\n3. ") := by
  decide +kernel

cite lawDecides : K95.a2 at 19950830 says "3. Административно-территориальное устройство Республики, местонахождение и статус ее столицы определяются законом."
cite astana2007 : K95.a2 at 20070521 says "Столицей Казахстана является город Астана."
cite nurSultan2019 : K95.a2 at 20190323 says "Столицей Казахстана является город Нур-Султан."
citeKk nurSultan2019Kk : K95.a2 at 20190323 says "Қазақстанның астанасы Нұр-Сұлтан қаласы болып табылады."
cite astana2022 : K95.a2 at 20220917 says "Столицей Казахстана является город Астана."
citeKk astana2022Kk : K95.a2 at 20220917 says "Қазақстанның елордасы Астана қаласы болып табылады."
cite astana2026 : a2 at now says "4. Столица Республики Казахстан – город Астана."
citeKk astana2026Kk : a2 at now says "4. Қазақстан Республикасының елордасы – Астана қаласы."

end AtaZan.Model
