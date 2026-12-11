import AtaZan.K95
import AtaZan.K26
/-!
# Shared tools for the models

The 1995 Constitution changed on nine days only. `redaction d` is the day on which the
redaction in force on day `d` began, and `on_redaction` proves that every article reads on
`d` exactly as it read on that day. A fact checked on the nine days holds on every day.
-/
namespace AtaZan.Model
open AtaZan

scoped instance : Append Text := ⟨Text.append⟩

/-- Whether these words stand in a text that may be missing. -/
def reads : Option Text → Text → Bool
  | some t, q => t.contains q
  | none, _ => false

/-- The line that starts with `head`, without `head`. -/
def line (t : Option Text) (head : Text) : Text := (t.getD Text.empty).between head (law!"\n")

def k95Days : List Nat :=
  [19950830, 19981007, 20070521, 20110202, 20170310, 20190323, 20220608, 20220917, 20230101]

def redaction (d : Nat) : Nat :=
  if d < 19981007 then 19950830
  else if d < 20070521 then 19981007
  else if d < 20110202 then 20070521
  else if d < 20170310 then 20110202
  else if d < 20190323 then 20170310
  else if d < 20220608 then 20190323
  else if d < 20220917 then 20220608
  else if d < 20230101 then 20220917
  else 20230101

theorem redaction_mem (d : Nat) : redaction d ∈ k95Days := by
  unfold redaction k95Days
  (repeat' split) <;> simp

theorem redaction_le {d : Nat} (h : 19950830 ≤ d) : redaction d ≤ d := by
  unfold redaction
  (repeat' split) <;> omega

theorem le_redaction {d x : Nat} (hx : x ∈ k95Days) (h : x ≤ d) : x ≤ redaction d := by
  simp only [k95Days, List.mem_cons, List.not_mem_nil, or_false] at hx
  unfold redaction
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (repeat' split) <;> omega

/-- A history of the 1995 Constitution that starts in 1995 (Russian) or 1998 (Kazakh), ends on
1 July 2026, and changes only on the nine days. -/
def Settled (h : History) : Bool :=
  (h.since == 19950830 || h.since == 19981007) && h.till == 20260701 &&
  h.edits.all (fun e => decide (e.day ∈ k95Days))

/-- Every article of the 1995 Constitution, in both languages, changed only on the nine days. -/
theorem k95_settled : K95.all.all (fun a => Settled a.ru && Settled a.kk) = true := by decide +kernel

/-- On any day the 1995 Constitution was in force, an article reads as it did when the
redaction in force began. -/
theorem on_redaction {h : History} (hs : Settled h = true) {d : Nat} (h1 : 19950830 ≤ d)
    (h2 : d < 20260701) : h.on d = h.on (redaction d) := by
  simp only [Settled, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hs
  obtain ⟨⟨hsince, htill⟩, hed⟩ := hs
  have hr : redaction d ≤ d := redaction_le h1
  have hu : h.upTo d = h.upTo (redaction d) := by
    unfold History.upTo
    apply List.filter_congr
    intro e he
    have hk := @le_redaction d e.day (hed e he)
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.ble_eq]
    exact ⟨hk, fun h3 => Nat.le_trans h3 hr⟩
  have hc : (Nat.blt d h.since || Nat.ble h.till d) =
      (Nat.blt (redaction d) h.since || Nat.ble h.till (redaction d)) := by
    have hm : h.since ∈ k95Days := by
      rcases hsince with h3 | h3 <;> rw [h3] <;> simp [k95Days]
    have hk := @le_redaction d h.since hm
    rw [htill]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq]
    constructor
    · rintro (h3 | h3)
      · exact Or.inl (Nat.lt_of_le_of_lt hr h3)
      · exact absurd h3 (Nat.not_le.mpr h2)
    · rintro (h3 | h3)
      · exact Or.inl (Nat.lt_of_not_le fun h4 => Nat.not_le.mpr h3 (hk h4))
      · exact absurd (Nat.le_trans h3 hr) (Nat.not_le.mpr h2)
  unfold History.on
  rw [hu, hc]

theorem redaction_redaction (d : Nat) : redaction (redaction d) = redaction d := by
  have h := redaction_mem d
  generalize redaction d = x at h ⊢
  simp only [k95Days, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- A check that sees the 1995 text only as it stood when the redaction in force began holds on
every day if it holds on the nine days. -/
theorem k95_every_day (P : Nat → Bool)
    (hP : ∀ d, 19950830 ≤ d → d < 20260701 → P d = P (redaction d))
    (hall : k95Days.all P = true) {d : Nat} (h1 : 19950830 ≤ d) (h2 : d < 20260701) : P d = true := by
  rw [hP d h1 h2]
  exact List.all_eq_true.mp hall _ (redaction_mem d)

theorem redaction_lt_iff {d x : Nat} (hx : x ∈ k95Days) (h : 19950830 ≤ d) : redaction d < x ↔ d < x :=
  ⟨fun h1 => Nat.lt_of_not_le fun h2 => Nat.not_le.mpr h1 (le_redaction hx h2),
   fun h1 => Nat.lt_of_le_of_lt (redaction_le h) h1⟩

/-- Words that stand in a 1995 article on the nine days exactly when the day is before `x` stand
there on every day exactly when the day is before `x`. -/
theorem k95_until {h : History} (hs : Settled h = true) {x : Nat} (hx : x ∈ k95Days) {q : Text}
    (hall : k95Days.all (fun r => reads (h.on r) q == decide (r < x)) = true) {d : Nat}
    (h1 : 19950830 ≤ d) (h2 : d < 20260701) : reads (h.on d) q = decide (d < x) := by
  have := k95_every_day (fun d => reads (h.on d) q == decide (d < x)) (fun d h1 h2 => by
    rw [on_redaction hs h1 h2, decide_eq_decide.mpr (redaction_lt_iff hx h1)]) hall h1 h2
  simpa using this

/-- The same for words that stand exactly from day `x` on. -/
theorem k95_from {h : History} (hs : Settled h = true) {x : Nat} (hx : x ∈ k95Days) {q : Text}
    (hall : k95Days.all (fun r => reads (h.on r) q == decide (x ≤ r)) = true) {d : Nat}
    (h1 : 19950830 ≤ d) (h2 : d < 20260701) : reads (h.on d) q = decide (x ≤ d) := by
  have e : ∀ d, decide (x ≤ d) = !decide (d < x) := fun d => by
    cases h : decide (d < x) <;> simp_all <;> omega
  have := k95_every_day (fun d => reads (h.on d) q == decide (x ≤ d)) (fun d h1 h2 => by
    rw [on_redaction hs h1 h2, e d, e (redaction d), decide_eq_decide.mpr (redaction_lt_iff hx h1)]) hall h1 h2
  simpa using this

end AtaZan.Model
