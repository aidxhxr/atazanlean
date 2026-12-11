import AtaZan.Law
/-!
# Who may, must, or must not do what

A rule names an office or group, says whether the text lets it act, makes it act, or forbids it,
and quotes the Russian words that say so. `stands` lists each redaction day on which those words
stand in the article, with the byte where they start. `Rule.ok` checks every day it lists.
-/
namespace AtaZan

inductive Holder where
  | president | firstPresident | vicePresident | parliament | senate | mazhilis | kurultai
  | government | primeMinister | constitutionalCouncil | constitutionalCourt | supremeCourt | courts
  | prosecutor | humanRightsCommissioner | peoplesCouncil | assemblyOfPeople | electionCommission
  | auditBody | nationalBank | maslikhats | akims | localSelfGovernment | everyone | citizens | state | other
  deriving Repr, DecidableEq

inductive Modality where
  | may | must | mustNot
  deriving Repr, DecidableEq

inductive Kind where
  | power | duty | right | limit
  deriving Repr, DecidableEq

structure Rule where
  article : Article
  holder : Holder
  modality : Modality
  kind : Kind
  action : String
  quote : Text
  stands : List (Day × Nat)
  context : Option Text
  contextAt : List (Day × Nat)

/-- Every listed day has the quote at its byte; a rule with context words has them on the same days. -/
def Rule.ok (r : Rule) : Bool :=
  r.stands.all (fun p => saysAt r.article.ru p.1 p.2 r.quote) &&
  match r.context with
  | none => r.contextAt.isEmpty
  | some c => decide (r.contextAt.map (·.1) = r.stands.map (·.1)) && r.contextAt.all fun p => saysAt r.article.ru p.1 p.2 c

/-- The rule's words stand on that day. -/
def Rule.on (r : Rule) (d : Day) : Bool := r.stands.any (·.1 == d)

/-- If a rule checks, its quote stands in the Russian text on every day it lists. -/
theorem Rule.says {r : Rule} (h : r.ok = true) {d i : Nat} (m : (d, i) ∈ r.stands) :
    Says r.article.ru d r.quote := by
  simp only [Rule.ok, Bool.and_eq_true, List.all_eq_true] at h
  exact says_of_at (h.1 (d, i) m)

/-- If a rule checks, its context words stand on every day it lists too. -/
theorem Rule.context_says {r : Rule} (h : r.ok = true) {c : Text} (hc : r.context = some c) {d i : Nat}
    (m : (d, i) ∈ r.stands) : Says r.article.ru d c := by
  simp only [Rule.ok, hc, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, e, hall⟩ := h
  obtain ⟨p, hp, hd⟩ := List.mem_map.mp (e ▸ List.mem_map.mpr ⟨(d, i), m, rfl⟩ : d ∈ r.contextAt.map (·.1))
  exact hd ▸ says_of_at (hall p hp)

/-- If every rule in a list checks, every quote stands on every day its rule lists. -/
theorem Rule.all_say {rs : List Rule} (h : rs.all Rule.ok = true) :
    ∀ r ∈ rs, ∀ p ∈ r.stands, Says r.article.ru p.1 r.quote :=
  fun r hr _ hp => Rule.says (List.all_eq_true.mp h r hr) hp

end AtaZan
