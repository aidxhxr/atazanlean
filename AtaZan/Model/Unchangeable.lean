import AtaZan.Model.Basic
/-!
# What may never change

Art 91(2) of the 1995 Constitution listed what may not be changed, and the list itself changed
three times. The 2026 Constitution puts such words in art 2(7) and 43(5), and art 93 has the
Constitutional Court check every amendment against them.

The second half is a model of amendment. A provision survives every chain of amendments that
each respect the protections in force at the time if and only if it lies in a set of
provisions each of which is declared unchangeable by a provision of the same set. In 2026 no
provision declares 2(7), 43(5) or 93 unchangeable, so 43(1) can be changed in two steps.
-/
namespace AtaZan.Model
open AtaZan

inductive Guard where
  | unitarity
  | territory
  | government
  | independence
  | principles
  | founder
  | founderStatus
  | sevenYears
  | onceOnly
  deriving DecidableEq, Repr

def Guard.list : List Guard :=
  [.unitarity, .territory, .government, .independence, .principles, .founder, .founderStatus,
   .sevenYears, .onceOnly]

def Guard.ru : Guard → Text
  | .unitarity => law!"унитарность"
  | .territory => law!"территориальная целостность"
  | .government => law!"правления"
  | .independence => law!"независимость государства"
  | .principles => law!"основополагающие принципы деятельности Республики"
  | .founder => law!"заложенные Основателем независимого Казахстана, Первым Президентом Республики Казахстан – Елбасы"
  | .founderStatus => law!"и его статус"
  | .sevenYears => law!"Президент Республики избирается сроком на семь лет"
  | .onceOnly => law!"одно и то же лицо не может быть избрано Президентом Республики более одного раза"

def Guard.kk : Guard → Text
  | .unitarity => law!"біртұтастығ"
  | .territory => law!"аумақтық тұтастығ"
  | .government => law!"басқару нысан"
  | .independence => law!"мемлекеттің тәуелсіздігі"
  | .principles => law!"Республика қызметінің түбегейлі принциптері"
  | .founder => law!"Негізін салушы"
  | .founderStatus => law!"Елбасының мәртебесі"
  | .sevenYears => law!"жеті жыл мерзімге сайланады"
  | .onceOnly => law!"бір адам бір реттен артық Республика Президенті болып сайлана алмайды"

/-- What 1995 art 91(2) protected on a day. -/
def guarded95 (d : Nat) : List Guard :=
  if d < 20170310 then [.unitarity, .territory, .government]
  else if d < 20220608 then
    [.independence, .unitarity, .territory, .government, .principles, .founder, .founderStatus]
  else if d < 20220917 then [.independence, .unitarity, .territory, .government, .principles]
  else [.independence, .unitarity, .territory, .government, .principles, .sevenYears, .onceOnly]

theorem guarded95_redaction (d : Nat) : guarded95 (redaction d) = guarded95 d := by
  unfold guarded95 redaction
  (repeat' split) <;> first | rfl | (exfalso; omega)

/-- Paragraph 2 says exactly these things may not change. -/
def Guard.fits (gs : List Guard) (word : Guard → Text) (unchangeable : Text) (clause : Text) : Bool :=
  clause.contains unchangeable && Guard.list.all fun g => clause.contains (word g) == gs.contains g

/-- On every day from 30 August 1995 to 30 June 2026, the Russian text of art 91(2) protects
exactly `guarded95` of that day. -/
theorem guarded95_fits {d : Nat} (h1 : 19950830 ≤ d) (h2 : d < 20260701) :
    Guard.fits (guarded95 d) Guard.ru (law!"измен") (line (K95.a91.ru.on d) (law!"\n2. ")) = true := by
  refine k95_every_day (fun d => Guard.fits (guarded95 d) Guard.ru (law!"измен")
    (line (K95.a91.ru.on d) (law!"\n2. "))) ?_ ?_ h1 h2
  · intro d h1 h2
    rw [on_redaction (h := K95.a91.ru) (by decide +kernel) h1 h2, guarded95_redaction d]
  · decide +kernel

/-- From 7 October 1998 the Kazakh text protects the same things every day. -/
theorem guarded95_fitsKk {d : Nat} (h1 : 19981007 ≤ d) (h2 : d < 20260701) :
    Guard.fits (guarded95 d) Guard.kk (law!"өзгер") (line (K95.a91.kk.on d) (law!"\n2. ")) = true := by
  have h0 : 19950830 ≤ d := Nat.le_trans (by decide) h1
  have := k95_every_day (fun d => redaction d == 19950830 ||
      Guard.fits (guarded95 d) Guard.kk (law!"өзгер") (line (K95.a91.kk.on d) (law!"\n2. ")))
    (by
      intro d h1 h2
      rw [on_redaction (h := K95.a91.kk) (by decide +kernel) h1 h2, guarded95_redaction d,
        redaction_redaction d])
    (by decide +kernel) h0 h2
  have hr : (redaction d == 19950830) = false := by
    unfold redaction
    (repeat' split) <;> first | rfl | (exfalso; omega)
  simpa [hr] using this

cite eternal1995 : K95.a91 at 19950830 says "2. Установленные Конституцией унитарность и территориальная целостность государства, форма правления Республики не могут быть изменены."
cite statusUnchangeable : K95.a91 at 20220607 says "основополагающие принципы деятельности Республики, заложенные Основателем независимого Казахстана, Первым Президентом Республики Казахстан – Елбасы, и его статус являются неизменными."
citeKk statusUnchangeableKk : K95.a91 at 20220607 says "Қазақстан Республикасының Тұңғыш Президенті – Елбасының мәртебесі өзгермейді."
cite statusRule : K95.a46 at 20220607 says "4. Статус и полномочия Первого Президента Казахстана определяются Конституцией Республики и конституционным законом."
citeKk statusRuleKk : K95.a46 at 20220607 says "4. Қазақстанның Тұңғыш Президентінің мәртебесі мен өкілеттігі Республика Конституциясымен және конституциялық заңмен айқындалады."
cite exemptionRule : K95.a42 at 20220607 says "Настоящее ограничение не распространяется на Первого Президента Республики Казахстан."
cite courtCheck1995 : K95.a91 at 20230101 says "3. Изменения и дополнения в Конституцию Республики выносятся на республиканский референдум или на рассмотрение Парламента Республики при наличии заключения Конституционного Суда об их соответствии требованиям, установленным пунктом 2 настоящей статьи."

/-- On 8 June 2022 the words on the First President's status were gone from art 42, 46 and 91, in
both languages, though the day before art 91(2) called that status unchangeable. -/
theorem status_removed :
    reads (K95.a46.ru.on 20220608) (law!"Первого Президента") = false ∧
    reads (K95.a42.ru.on 20220608) (law!"Первого Президента") = false ∧
    reads (K95.a91.ru.on 20220608) (law!"Елбасы") = false ∧
    reads (K95.a46.kk.on 20220608) (law!"Тұңғыш") = false ∧
    reads (K95.a42.kk.on 20220608) (law!"Тұңғыш") = false ∧
    reads (K95.a91.kk.on 20220608) (law!"Елбасы") = false := by decide +kernel

/-- Every change to those three articles on 8 June 2022 came from the act of the 5 June 2022
referendum, which rewrote art 91(2) and removed the words it protected at once. -/
theorem removed_by_2022a :
    [K95.a42, K95.a46, K95.a91].all (fun a => [a.ru, a.kk].all fun h =>
      (h.edits.filter fun e => e.day == 20220608).all fun e => e.act == "2022a") = true ∧
    (K95.a91.ru.edits.filter fun e => e.day == 20220608).length = 2 := by decide +kernel

cite eternal2026 : a2 at now says "7. Суверенитет, Независимость, унитарность, территориальная целостность, форма правления Республики Казахстан неизменны."
citeKk eternal2026Kk : a2 at now says "7. Қазақстан Республикасының Егемендігі, Тәуелсіздігі, унитарлығы, аумақтық тұтастығы мен басқару үлгісі өзгермейді."
cite eternal43 : a43 at now says "5. Положения пункта 1 настоящей статьи неизменны."
citeKk eternal43Kk : a43 at now says "5. Осы баптың 1-тармағының ережелері өзгермейді."
cite byReferendum : a92 at now says "Изменения и дополнения в Конституцию Республики Казахстан вносятся всенародным референдумом"
cite courtCheck : a93 at now says "Изменения и дополнения в Конституцию Республики Казахстан выносятся на всенародный референдум при наличии заключения Конституционного Суда об их соответствии требованиям пункта 7 статьи 2 и пункта 5 статьи 43 Конституции."

/-- In the whole 2026 text the word "неизменн" stands in two articles only: art 2 and art 43. -/
theorem two_clauses : (AtaZan.all.filter fun a => reads (a.ru.on now) (law!"неизменн")).length = 2 ∧
    reads (a2.ru.on now) (law!"неизменн") = true ∧ reads (a43.ru.on now) (law!"неизменн") = true := by
  decide +kernel

/-! ## A model of amendment -/

/-- Provisions `P` with contents `V`. `names v p` says that content `v` declares provision `p`
unchangeable; `other v` is a content that differs from `v` and declares nothing. -/
structure Frame (P V : Type) where
  provisions : List P
  complete : ∀ p, p ∈ provisions
  names : V → P → Bool
  other : V → V
  other_ne : ∀ v, other v ≠ v
  other_names : ∀ v p, names (other v) p = false

namespace Frame
variable {P V : Type} (F : Frame P V)

def guarded (t : P → V) (p : P) : Bool := F.provisions.any fun g => F.names (t g) p

/-- An amendment that leaves every protected provision as it was. -/
def Lawful (t u : P → V) : Prop := ∀ p, F.guarded t p = true → u p = t p

inductive Reach : (P → V) → (P → V) → Prop
  | refl (t : P → V) : Reach t t
  | step {t u w : P → V} : F.Lawful t u → Reach u w → Reach t w

def Survives (t : P → V) (p : P) : Prop := ∀ u, F.Reach t u → u p = t p

/-- Every provision in `S` is declared unchangeable by a provision in `S`. -/
def Closed (t : P → V) (S : P → Bool) : Prop :=
  ∀ p, S p = true → ∃ g, S g = true ∧ F.names (t g) p = true

theorem Reach.snoc {t u w : P → V} (h : F.Reach t u) (hl : F.Lawful u w) : F.Reach t w := by
  induction h with
  | refl t => exact .step hl (.refl w)
  | step h1 _ ih => exact .step h1 (ih hl)

theorem survives_of_closed {t : P → V} {S : P → Bool} {p : P} (hS : F.Closed t S) (hp : S p = true) :
    F.Survives t p := by
  intro u hu
  suffices h : ∀ t' u, F.Reach t' u → (∀ q, S q = true → t' q = t q) → ∀ q, S q = true → u q = t q from
    h t u hu (fun _ _ => rfl) p hp
  intro t' u h
  induction h with
  | refl => exact fun h => h
  | @step a b _ hl _ ih =>
    intro ha
    apply ih
    intro q hq
    obtain ⟨g, hg, hn⟩ := hS q hq
    have hgd : F.guarded a q = true := List.any_eq_true.mpr ⟨g, F.complete g, by rw [ha g hg]; exact hn⟩
    rw [hl q hgd]; exact ha q hq

/-- Provisions still standing after `k` rounds in which every unprotected provision is cut. -/
def kept (t : P → V) : Nat → P → Bool
  | 0 => fun _ => true
  | k + 1 => fun q => kept t k q && F.provisions.any fun g => kept t k g && F.names (t g) q

def peeled (t : P → V) : Nat → P → V
  | 0 => t
  | k + 1 => fun q => bif F.guarded (peeled t k) q then peeled t k q else F.other (t q)

theorem peeled_eq (t : P → V) : ∀ k q, F.peeled t k q = bif F.kept t k q then t q else F.other (t q)
  | 0, _ => rfl
  | k + 1, q => by
    have hg : F.guarded (F.peeled t k) q = F.provisions.any fun g => F.kept t k g && F.names (t g) q := by
      unfold guarded
      congr 1
      funext g
      rw [peeled_eq t k g]
      cases F.kept t k g <;> simp [F.other_names]
    simp only [peeled, kept, hg, peeled_eq t k q]
    cases F.kept t k q <;> simp

theorem reach_peeled (t : P → V) : ∀ k, F.Reach t (F.peeled t k)
  | 0 => .refl t
  | k + 1 => Reach.snoc F (reach_peeled t k) fun q hq => by simp [peeled, hq]

theorem filter_le {l : List P} {f g : P → Bool} (h : ∀ x, f x = true → g x = true) :
    (l.filter f).length ≤ (l.filter g).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hf : f a <;> cases hg : g a
    · simpa [List.filter_cons, hf, hg] using ih
    · simp [hf, hg]; omega
    · exact absurd (h a hf) (by simp [hg])
    · simpa [List.filter_cons, hf, hg] using ih

theorem filter_lt {l : List P} {f g : P → Bool} (h : ∀ x, f x = true → g x = true) {x : P}
    (hx : x ∈ l) (hg : g x = true) (hf : f x = false) : (l.filter f).length < (l.filter g).length := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hle := filter_le (l := l) h
      simp [hf, hg]; omega
    · have hlt := ih hx'
      cases hfa : f a <;> cases hga : g a
      · simpa [List.filter_cons, hfa, hga] using hlt
      · simp [hfa, hga]; omega
      · exact absurd (h a hfa) (by simp [hga])
      · simp [hfa, hga]; omega

def Stable (t : P → V) (k : Nat) : Prop := ∀ q, F.kept t (k + 1) q = F.kept t k q

theorem stable_succ {t : P → V} {j : Nat} (hs : F.Stable t j) : F.Stable t (j + 1) := by
  have e : F.kept t (j + 1) = F.kept t j := funext hs
  intro q
  show (F.kept t (j + 1) q && F.provisions.any fun g => F.kept t (j + 1) g && F.names (t g) q) =
    (F.kept t j q && F.provisions.any fun g => F.kept t j g && F.names (t g) q)
  rw [e]

theorem stable_le {t : P → V} {j : Nat} (hs : F.Stable t j) : ∀ m, j ≤ m → F.Stable t m
  | 0, h => by rw [Nat.le_zero.mp h] at hs; exact hs
  | m + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact F.stable_succ (stable_le hs m (Nat.le_of_lt_succ h))
    · rw [← h]; exact hs

theorem stable_or_shrinks (t : P → V) : ∀ k, (∃ j, j < k ∧ F.Stable t j) ∨
    (F.provisions.filter (F.kept t k)).length + k ≤ F.provisions.length
  | 0 => Or.inr (by simp only [kept, Nat.add_zero]; exact List.length_filter_le _ _)
  | k + 1 => by
    rcases stable_or_shrinks t k with ⟨j, hj, hs⟩ | hc
    · exact Or.inl ⟨j, Nat.lt_succ_of_lt hj, hs⟩
    · cases hb : F.provisions.all fun q => F.kept t (k + 1) q == F.kept t k q with
      | true =>
        refine Or.inl ⟨k, Nat.lt_succ_self k, fun q => ?_⟩
        have := List.all_eq_true.mp hb q (F.complete q)
        simpa using this
      | false =>
        obtain ⟨q, hq, hne⟩ := List.all_eq_false.mp hb
        have hmono : ∀ x, F.kept t (k + 1) x = true → F.kept t k x = true := fun x hx => by
          simp only [kept, Bool.and_eq_true] at hx; exact hx.1
        have hk : F.kept t k q = true ∧ F.kept t (k + 1) q = false := by
          cases h1 : F.kept t (k + 1) q
          · cases h2 : F.kept t k q
            · rw [h1, h2] at hne; exact absurd rfl hne
            · exact ⟨rfl, rfl⟩
          · rw [h1, hmono q h1] at hne; exact absurd rfl hne
        have := filter_lt hmono hq hk.1 hk.2
        exact Or.inr (by omega)

theorem stable_at_length (t : P → V) : F.Stable t F.provisions.length := by
  rcases F.stable_or_shrinks t (F.provisions.length + 1) with ⟨j, hj, hs⟩ | hc
  · exact F.stable_le hs _ (Nat.le_of_lt_succ hj)
  · omega

/-- A provision survives every chain of amendments that each leave the provisions protected at
the time unchanged if and only if it belongs to a set of provisions that are each declared
unchangeable by a provision of the same set. -/
theorem survives_iff (t : P → V) (p : P) : F.Survives t p ↔ ∃ S, F.Closed t S ∧ S p = true := by
  constructor
  · intro hs
    refine ⟨F.kept t F.provisions.length, fun q hq => ?_, ?_⟩
    · have h := F.stable_at_length t q
      rw [hq] at h
      simp only [kept, hq, Bool.true_and] at h
      obtain ⟨g, _, hg⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true] at hg
      exact ⟨g, hg.1, hg.2⟩
    · have h := hs _ (F.reach_peeled t F.provisions.length)
      rw [peeled_eq] at h
      cases hk : F.kept t F.provisions.length p
      · rw [hk] at h; exact absurd h (F.other_ne (t p))
      · rfl
  · rintro ⟨S, hS, hp⟩
    exact F.survives_of_closed hS hp

/-- If only `g` declares `p` unchangeable and nothing declares `g` unchangeable, `p` can be changed. -/
theorem falls (t : P → V) (p g : P) (hp : ∀ h, F.names (t h) p = true → h = g)
    (hg : ∀ h, F.names (t h) g = false) : ¬ F.Survives t p := by
  rw [survives_iff]
  rintro ⟨S, hS, hSp⟩
  obtain ⟨g', hg', hn⟩ := hS p hSp
  rw [hp g' hn] at hg'
  obtain ⟨h, _, hn'⟩ := hS g hg'
  rw [hg h] at hn'
  cases hn'

end Frame

/-! ## The 2026 text in the model -/

inductive Prov where
  | p2_1
  | p2_2
  | p2_7
  | p43_1
  | p43_5
  | p93
  deriving DecidableEq, Repr

/-- How a clause would refer to each provision. -/
def Prov.ref : Prov → Text
  | .p2_1 => law!"унитарность"
  | .p2_2 => law!"территориальная целостность"
  | .p2_7 => law!"пункта 7"
  | .p43_1 => law!"пункта 1"
  | .p43_5 => law!"пункта 5"
  | .p93 => law!"статьи 93"

/-- A content declares a provision unchangeable if it says "неизменн" and refers to it. -/
def protects (v : Text) (p : Prov) : Bool := v.contains (law!"неизменн") && v.contains p.ref

def blankOf (v : Text) : Text := bif Nat.beq v.len 0 then law!"-" else Text.empty

def frame26 : Frame Prov Text where
  provisions := [.p2_1, .p2_2, .p2_7, .p43_1, .p43_5, .p93]
  complete := by intro p; cases p <;> simp
  names := protects
  other := blankOf
  other_ne := by
    intro v h
    have hl := congrArg Text.len h
    unfold blankOf at hl
    cases hv : Nat.beq v.len 0
    · rw [hv] at hl
      have : v.len ≠ 0 := by intro h0; rw [h0] at hv; cases hv
      exact this hl.symm
    · rw [hv, Nat.eq_of_beq_eq_true hv] at hl
      exact absurd hl (by decide)
  other_names := by
    intro v p
    unfold blankOf
    cases Nat.beq v.len 0 <;> cases p <;> decide +kernel

/-- The 2026 text of each provision. -/
def text26 : Prov → Text
  | .p2_1 => (a2.text now).between (law!"1. ") (law!"\n")
  | .p2_2 => line (a2.ru.on now) (law!"\n2. ")
  | .p2_7 => line (a2.ru.on now) (law!"\n7. ")
  | .p43_1 => (a43.text now).between (law!"1. ") (law!"\n2. ")
  | .p43_5 => line (a43.ru.on now) (law!"\n5. ")
  | .p93 => a93.text now

/-- In 2026 the protected provisions are 2(1), 2(2) and 43(1); 2(7), 43(5) and 93 are not. -/
theorem guarded26 : [Prov.p2_1, .p2_2, .p2_7, .p43_1, .p43_5, .p93].map (frame26.guarded text26) =
    [true, true, false, true, false, false] := by decide +kernel

/-- In 2026, art 43(1) does not survive every chain of lawful amendments. -/
theorem p43_1_falls : ¬ frame26.Survives text26 .p43_1 :=
  frame26.falls text26 .p43_1 .p43_5 (fun h hn => by cases h <;> first | rfl | (revert hn; decide +kernel))
    (fun h => by cases h <;> decide +kernel)

def step1 (q : Prov) : Text := if q = .p43_5 then Text.empty else text26 q

def step2 (v : Text) (q : Prov) : Text := if q = .p43_1 then v else step1 q

/-- The two steps: a first referendum deletes 43(5); a second may then put any words in 43(1). -/
theorem two_steps (v : Text) : frame26.Lawful text26 step1 ∧ frame26.Lawful step1 (step2 v) := by
  constructor
  · intro q hq
    cases q
    case p43_5 => exact absurd hq (by decide +kernel)
    all_goals exact ite_eq_right (by decide)
  · intro q hq
    cases q
    case p43_1 => exact absurd hq (by decide +kernel)
    all_goals exact ite_eq_right (by decide)

def para5 : Text := law!"5. Положения пункта 1 настоящей статьи неизменны.\n"

def without5 : Text :=
  match (a43.text now).find? para5 with
  | some i => (a43.text now).splice i para5.len Text.empty
  | none => a43.text now

/-- Deleting paragraph 5 from the real art 43 leaves paragraph 1 word for word as it was, and
leaves no "неизменн" in the article. -/
theorem delete5 : (a43.text now).contains para5 = true ∧
    without5.between (law!"1. ") (law!"\n2. ") = text26 .p43_1 ∧
    without5.contains (law!"неизменн") = false := by decide +kernel

end AtaZan.Model
