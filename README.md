<p align="center"><a href="https://atazan.aidxhxr.com"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/hero-dark.gif"><img src="docs/hero-light.gif" alt="Every word of Kazakhstan's Constitution as a coloured mark, replayed from 1995 to 2026. Words in the neutral shade date from 1995, each colour is a later law, and red is new in 2026." width="100%"></picture></a></p>

<h1 align="center">Ата Заң in Lean</h1>

<p align="center"><b>Kazakhstan's Constitution, and every law that amended it, as code a computer can check.</b><br>
The 1995 text in all nine of its redactions and the 2026 text that replaced it, in Russian and Kazakh, written in Lean 4.</p>

<p align="center">
<a href="https://atazan.aidxhxr.com"><img alt="Site" src="https://img.shields.io/badge/site-atazan.aidxhxr.com-47a0ee?style=flat-square"></a>
<img alt="Lean 4.36" src="https://img.shields.io/badge/Lean-4.36-8f66e5?style=flat-square">
<img alt="318 theorems, tests and citations, 0 sorry" src="https://img.shields.io/badge/theorems%2C%20tests%2C%20citations-318%2C%200%20sorry-1fa88a?style=flat-square">
<img alt="3,463 of 3,463 broken edits rejected" src="https://img.shields.io/badge/broken%20edits%20rejected-3%2C463%20of%203%2C463-cc921b?style=flat-square">
<a href="https://github.com/aidxhxr/atazanlean/stargazers"><img alt="GitHub stars" src="https://img.shields.io/github/stars/aidxhxr/atazanlean?style=flat-square&color=e24d4a"></a>
</p>

<p align="center">
<a href="https://atazan.aidxhxr.com">Play it from 1995 to 2026</a> ·
<a href="https://atazan.aidxhxr.com/#findings">Read the findings</a> ·
<a href="https://atazan.aidxhxr.com/#write">Write an amendment</a> ·
<a href="https://atazan.aidxhxr.com/#explore">Read any article on any day</a> ·
<a href="#build">Use the Lean</a>
</p>

---

*The picture above is the whole Constitution, one mark per word, in reading order. Each word has the colour of the law that wrote it. Click it to open the site, where you can play it, point at any word to read it, and click through to the article.*

The texts come from [adilet.zan.kz](https://adilet.zan.kz), the state register of legal acts. Every amendment is replayed letter by letter from the 1995 original, and every change is looked up in the act that made it. Quotations, rules and claims about the text compile only if the quoted words stand in that article on that day.

Kazakhstan has two official languages, a text that was rewritten in place nine times, and a brand new constitution in 2026. All of it is here.

## Contents

- [What the checks found](#what-the-checks-found)
- [The text in four charts](#the-text-in-four-charts)
- [In numbers](#in-numbers)
- [How it works](#how-it-works)
- [The site](#the-site)
- [Build](#build)
- [Limits](#limits)

## What the checks found

**The four words.** From 17 September 2022 the 1995 Constitution let one person be elected President only once, and listed that rule among the things that may never change. The 2026 Constitution keeps the rule but adds "в соответствии с Конституцией" (in accordance with the Constitution). On 7 July 2026 the Constitutional Court read those words to mean that only elections under the 2026 Constitution count. `Model/Terms.lean` models both readings. Under the 1995 text a person elected in 2022 can never be elected again. On the Court's reading they can be elected once more, so serving full seven-year terms back to back they could hold office until 2036 instead of 2029 (`until2036`).

**The unchangeable clause does not protect itself.** In 2026, article 43(5) makes 43(1), the one-term rule, unchangeable. Nothing makes 43(5) unchangeable. `Frame.survives_iff` proves in general that a provision survives every chain of lawful amendments exactly when it sits in a set of provisions that protect each other. `two_steps` applies this to the real text: one referendum can strike 43(5), and a second can then change 43(1). The same thing written as amendments in the bill language passes the court check in two steps and is refused in one.

**A referendum removed words the Constitution called unchangeable.** From 2017 article 91(2) protected the First President's status and founding principles. On 8 June 2022 the law adopted at the June referendum took those words out of articles 42, 46 and 91, and rewrote 91(2) itself (`status_removed`).

**The First President was exempt from the term limit from 2007 to 2022.** On every day from 21 May 2007 to 7 June 2022, article 42(5) held others to two terms in a row and exempted the First President (`first_exempt`, `others_held`).

**A cross-reference pointed at the wrong place for ten years.** From 2007 to 2017, article 45(2) said the President issues laws "in the case provided for in subparagraph 4) of article 53". The 2007 amendment had renumbered article 53, and 53(4) was now about war and peace. The clause it meant had moved to 53(3). The Kazakh text had the same error (`drift_ok`).

**Russian and Kazakh agree almost everywhere.** Across every article on every redaction day, the numbers, paragraph labels and cross-references of the two texts match. The one difference is article 3(3), which Kazakh splits into two lines from 1998 to 2026.

**Some changes are in no amending act.** 23 of the 445 Russian edits are not found in any amending act. 17 of those change only punctuation, spacing or case. The other 6 change words: five swap a letter or two, and one adds "на них" to article 59. For example, article 91's "выносится" became "вносится" in 1998 and changed back in 2011.

## The text in four charts

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/words-dark.svg">
  <img src="docs/words-light.svg" alt="Words of the 1995 Constitution by the act that wrote them, on each redaction day" width="100%">
</picture>

Most of the 1995 Constitution's text stayed as it was first written. By 2023 the original still supplies 7,301 of 9,834 words. The 2007 law and the June 2022 referendum wrote most of the rest.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/edits-dark.svg">
  <img src="docs/edits-light.svg" alt="Words inserted and removed by each amending act" width="100%">
</picture>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/kept-dark.svg">
  <img src="docs/kept-light.svg" alt="Share of the 2026 Constitution carried over from the 1995 text, by section" width="100%">
</picture>

60% of the 2026 Russian text is carried over word for word from 1995, but only 30% of the Kazakh text, which was reworded far more. Section VI, on the new Қазақстан Халық Кеңесі, is almost all new.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/powers-dark.svg">
  <img src="docs/powers-light.svg" alt="Number of the President's powers on each redaction day of the 1995 Constitution" width="100%">
</picture>

The 2026 text gives the President 78 powers by the same count. The 2026 text was split into rules in a separate pass, though, so compare counts within one constitution.

### Presidential terms

| From | Term | Limit | Age | First President |
|---|---|---|---|---|
| 30 Aug 1995 | 5 years | 2 in a row | 35 to 65 | |
| 7 Oct 1998 | 7 years | 2 in a row | 40 and up | |
| 21 May 2007 | 5 years | 2 in a row | 40 and up | exempt |
| 8 Jun 2022 | 5 years | 2 in a row | 40 and up | exemption removed |
| 17 Sep 2022 | 7 years | once | 40 and up | |
| 1 Jul 2026 | 7 years | once, "in accordance with the Constitution" | 40 and up | |

`rule95_fits` proves that on every day from 30 August 1995 to 30 June 2026 the text of articles 41 and 42 states that day's row. `rule95_fitsKk` proves the same for the Kazakh text.

## In numbers

| | |
|---|---|
| Articles | 198 (102 in the 1995 text, 96 in 2026) |
| Redactions of the 1995 text | 9, from 30 Aug 1995 to 1 Jan 2023 |
| Edits replayed | 445 in Russian, 446 in Kazakh |
| Theorems, citations, tests and bills | 318 written in the source: 196 theorems, 69 citations, 48 tests, 5 bills |
| Theorems the audit checks | 1,134, which adds the lemmas Lean generates for them. All use only Lean's standard axioms |
| Quotations of inserted words proved in both article and act | 817 |
| Rules read and checked against the text | 1,392 |
| Tests of the 2026 text | 48 |
| Broken edits the checker must reject | 3,463 of 3,463 rejected |

No `sorry`, no `native_decide`, no axioms of our own. `Audit.lean` walks every theorem in the library and checks its axioms.

## How it works

**Text as numbers.** Each text is a natural number: its UTF-8 bytes in base 256. Searching and splicing are arithmetic, so the kernel can evaluate them, and `Text.lean` proves they behave as text editing.

**Articles as histories.** Each 1995 article is its first text plus a list of dated edits (insert, replace, delete), each tagged with its act. `History.ok` replays the edits and checks the result equals the last redaction. Each section has one theorem proving all its articles replay, in both languages.

```lean
def a42 : Article where
  id := "42"
  part := "III"
  ru := ⟨19950830, 20260701,
    some law!"1. Президент Республики Казахстан вступает в должность с момента принесения народу ...",
    [⟨"1998", 19981007, .splice 1057 law!" избрания" law!", предусмотренном статьей 48 Конституции, лицом, принявшим на себя полномочия"⟩,
      ⟨"1998", 19981007, .splice 1219 law!"на внеочередных выборах" law!"Республики Казахстан,"⟩,
      ...
```

**Edits checked against their acts.** The edits come from comparing redactions word by word, so they are only as good as that comparison. Each edit is looked up in the amending act that made it: the inserted words, or the restated paragraph, or the deleted words, or a deletion by number. In Russian, 398 edits are found word for word in their own act, 10 are deletions the act orders by number, 13 are found in a different act, one is the removal of article 84, which the 2007 act also orders by number, and 23 are not found. `Passages.lean` proves 817 of these lookups in Lean, across both languages, each one showing the words both in the article on that day and in the act.

**Quoting the law.** `cite` fails to compile unless the words are in the article on that day:

```lean
cite exemption2007 : K95.a42 at 20070521 says "Настоящее ограничение не распространяется на Первого Президента Республики Казахстан."
cite once2022 : K95.a42 at 20220917 says "5. Одно и то же лицо не может быть избрано Президентом Республики более одного раза."
```

**Writing amendments.** `Lang.lean` adds a small language for amending the 2026 text. A bill names the words it changes. It fails if those words are not there, or stand there more than once. `#lint` checks the bill against the Constitution's own amendment rules: the referendum (article 92), the Court's review of protected provisions (article 93), Russian and Kazakh kept in step, and references left dangling. `#test` reruns the 48 tests of the 2026 text.

```lean
bill StrikeFive "Article 43(5), which makes article 43(1) unchangeable, is struck out" where
  in a43 strike "5. Положения пункта 1 настоящей статьи неизменны.\n"
  in a43 kk strike "5. Осы баптың 1-тармағының ережелері өзгермейді.\n"

bill TwoTerms "The President may be elected twice" on StrikeFive where
  in a43 replace "более одного раза" with "более двух раз"
  in a43 kk replace "бір реттен артық" with "екі реттен артық"
```

`#lint StrikeFive` passes, because nothing protects 43(5). `#lint TwoTerms` passes, because 43(5) is gone. The same change made in one bill is refused: "art 43(1) changes, and art 43(5) makes it unchangeable".

**Testing the checker.** `Tests/Mutation.lean` breaks every edit in five ways: drops it, shifts it by a byte, corrupts a byte, applies it twice, or swaps it with the next edit. That makes 3,463 broken histories. One theorem proves the checker rejects every one of them.

## The site

The site is at [atazan.aidxhxr.com](https://atazan.aidxhxr.com). `site/` builds it as one static page from the data. At the top is the whole text as a picture you can play from 1995 to 2026. Below it are the findings with their figures and quotations, how the checks work, any article on any day in Russian, Kazakh or English (English is adilet's unofficial translation), an editor where you change a 2026 article and watch the tests and the Lean bill update, and every theorem by file.

<a href="https://atazan.aidxhxr.com/#art-k95-42@20220917"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/site-article-dark.png"><img src="docs/site-article-light.png" alt="Article 42 of the 1995 Constitution on 17 September 2022, with a slider for the date and words underlined in the colour of the law that wrote them" width="49%"></picture></a> <a href="https://atazan.aidxhxr.com/#write"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/site-write-dark.png"><img src="docs/site-write-light.png" alt="Editing article 43 of the 2026 Constitution, with its tests beside it" width="49%"></picture></a>

```sh
python3 site/build.py                 # writes site/dist
python3 -m http.server -d site/dist   # serves it on localhost:8000
python3 tools/shots.py                # redraws the pictures in this file from the built site
```

## Build

Lean 4.36.0 with no dependencies beyond core Lean.

```sh
lake build
lake env lean Audit.lean
```

The data pipeline is plain Python, and the fetched sources are kept in `data/raw` with hashes in `data/MANIFEST.json`.

```sh
python3 tools/fetch.py     # constitutions, amending acts and Court rulings from adilet
python3 tools/parse.py     # each redaction split into articles, footnotes removed
python3 tools/build.py     # edits between redactions, each looked up in its act
python3 tools/gen.py       # the Lean files for both constitutions and the acts
python3 tools/rules.py     # rules read from the text, checked in Lean
python3 tools/compare.py   # 1995 against 2026, Russian against Kazakh, references
python3 tools/charter.py   # tests of the 2026 text
python3 tools/charts.py    # the charts in this file
```

| Path | What it holds |
|---|---|
| `AtaZan/Text.lean`, `Law.lean` | text as numbers, article histories, `cite`, `law!` |
| `AtaZan/K95`, `K26`, `Acts.lean` | both constitutions and the seven amending acts, generated |
| `AtaZan/Passages.lean` | inserted words proved in both article and act |
| `AtaZan/Model` | terms, unchangeable clauses, the capital, Parliament, deadlines, death penalty, land |
| `AtaZan/Rules` | 1,392 rules: who may, must or may not do what |
| `AtaZan/Compare` | carried-over text, Russian against Kazakh, cross-references |
| `AtaZan/Lang.lean`, `Bills`, `Charter.lean` | the bill language, example bills, tests of the 2026 text |
| `AtaZan/Tests/Mutation.lean` | the checker rejects every broken edit |

## Limits

- The edits come from comparing redactions, not from parsing the acts' instructions. The acts are used to check them.
- The 1,392 rules in `data/rules` were read from the text with a language model's help. Lean checks every quote, but not the reading.
- Lean proves that quoted words stand in the text. Which office a rule belongs to, what kind of rule it is, and how a finding reads the law are readings, not proofs.
- The Court's ruling of 7 July 2026 is not in Lean as text. Its quote is checked against the source by script, and the model encodes the Court's reading as one of two options.
- The text is as adilet publishes it. Footnotes are removed, and text adilet shows as deferred is kept.
