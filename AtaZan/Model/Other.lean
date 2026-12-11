import AtaZan.Model.Basic
/-!
# Life and land

Two changes made by the referendum of 5 June 2022, in force from 8 June 2022, and carried into
the 2026 Constitution: the death penalty, allowed by 1995 art 15(2), became forbidden; and land
and natural resources, "in state ownership" under 1995 art 6(3), came to "belong to the people".
-/
namespace AtaZan.Model
open AtaZan

/-- On every day from 30 August 1995 to 7 June 2022 art 15(2) let a law set the death penalty,
and on every day from 8 June 2022 to 30 June 2026 it did not. -/
theorem death_allowed {d : Nat} (h1 : 19950830 ≤ d) (h2 : d < 20260701) :
    reads (K95.a15.ru.on d) (law!"Смертная казнь устанавливается законом") = decide (d < 20220608) :=
  k95_until (by decide +kernel) (by decide) (by decide +kernel) h1 h2

/-- And from 8 June 2022 it said the death penalty is forbidden. -/
theorem death_forbidden {d : Nat} (h1 : 19950830 ≤ d) (h2 : d < 20260701) :
    reads (K95.a15.ru.on d) (law!"Смертная казнь запрещается.") = decide (20220608 ≤ d) :=
  k95_from (by decide +kernel) (by decide) (by decide +kernel) h1 h2

cite death1995 : K95.a15 at 19950830 says "Смертная казнь устанавливается законом как исключительная мера наказания за особо тяжкие преступления с предоставлением приговоренному права ходатайствовать о помиловании."
cite death2007 : K95.a15 at 20070521 says "Смертная казнь устанавливается законом как исключительная мера наказания за террористические преступления, сопряженные с гибелью людей, а также за особо тяжкие преступления, совершенные в военное время"
cite death2022 : K95.a15 at 20220608 says "2. Никто не вправе произвольно лишать человека жизни. Смертная казнь запрещается."
citeKk death2022Kk : K95.a15 at 20220608 says "Өлім жазасына тыйым салынады."
cite death2026 : a17 at now says "3. Смертная казнь запрещена."
citeKk death2026Kk : a17 at now says "3. Өлім жазасына тыйым салынған."

/-- On every day before 8 June 2022 art 6(3) put land and natural resources in state ownership,
and on no day after. -/
theorem land_state {d : Nat} (h1 : 19950830 ≤ d) (h2 : d < 20260701) :
    reads (K95.a6.ru.on d) (law!"находятся в государственной собственности") = decide (d < 20220608) :=
  k95_until (by decide +kernel) (by decide) (by decide +kernel) h1 h2

cite land1995 : K95.a6 at 19950830 says "3. Земля и ее недра, воды, растительный и животный мир, другие природные ресурсы находятся в государственной собственности."
cite land2022 : K95.a6 at 20220608 says "принадлежат народу. От имени народа право собственности осуществляет государство."
citeKk land2022Kk : K95.a6 at 20220608 says "халыққа тиесілі. Халық атынан меншік құқығын мемлекет жүзеге асырады."

/-- The 2026 art 8(3) on land repeats word for word, in Russian, the 1995 art 6(3) as the 2022
referendum left it; the Kazakh texts differ by one word, "сондай-ақ". -/
theorem land_carried : line (a8.ru.on now) (law!"\n3. ") = line (K95.a6.ru.on 20220608) (law!"\n3. ") ∧
    line (a8.kk.on now) (law!"\n3. ") ≠ line (K95.a6.kk.on 20220608) (law!"\n3. ") ∧
    reads (K95.a6.kk.on 20220608) (law!"Жер, сондай-ақ заңда") = true ∧
    reads (a8.kk.on now) (law!"Жер заңда") = true := by decide +kernel

end AtaZan.Model
