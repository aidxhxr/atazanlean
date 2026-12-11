import AtaZan.Compare.KeptRu
import AtaZan.Compare.KeptKk
import AtaZan.Compare.Refs
/-!
# The two constitutions and the two languages, compared

`tools/compare.py` reads `data/history.json`, writes its findings to `data/compare.json`, and writes
every claim it can check as a record in `AtaZan/Compare/`. This file collects what the kernel proved.

* What the 2026 Constitution kept: each run of five or more words that a 2026 article shares,
  letter for letter, with the 1995 text on its last day stands in both (`kept_sound`).
* Russian and Kazakh: in every redaction from 1998 and in 2026 an article exists in one language
  exactly when it exists in the other (`same_articles`). The one structural difference the
  comparison found is proved in `split0`.
* Cross-references: every reference in the Russian text of every redaction lands on an
  article, paragraph or sub-paragraph that is there that day (`hits_sound`). One reference kept its
  number after the provision it named had moved (`drift_ok`).
-/
namespace AtaZan.Compare

/-- Each run the 2026 Constitution kept from the 1995 one stands in its 2026 article on 1 July 2026
and in its 1995 article on 30 June 2026. -/
theorem kept_sound : ∀ k ∈ keptRu ++ keptKk, Says k.new changeover k.quote ∧ Says k.old lastDay k.quote := by
  intro k hk
  refine Kept.sound (List.all_eq_true.mp ?_ k hk)
  rw [List.all_append, keptRu_ok, keptKk_ok]; rfl

/-- Each cross-reference stands in the citing article, and the article it cites has text that day
with the cited paragraph and sub-paragraph where the record says. -/
theorem hits_sound : ∀ h ∈ hits, Says h.src h.day h.words ∧ ∃ t, h.dst.on h.day = some t ∧ lands t h.para h.line = true :=
  fun h hh => Hit.sound (List.all_eq_true.mp hits_ok h hh)

/-- The redaction days of the 1995 Constitution from which adilet holds both languages. -/
def days95 : List Day := [19981007, 20070521, 20110202, 20170310, 20190323, 20220608, 20220917, 20230101]

def bothOrNeither (d : Day) (a : Article) : Bool := (a.ru.on d).isSome == (a.kk.on d).isSome

/-- On every redaction day from 7 October 1998, and on 1 July 2026, each article has a Russian text
exactly when it has a Kazakh one. -/
theorem same_articles : (days95.all fun d => K95.all.all (bothOrNeither d)) && AtaZan.all.all (bothOrNeither changeover) = true := by
  decide +kernel

end AtaZan.Compare
