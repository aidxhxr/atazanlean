/-!
# Text as a number

A provision is stored as one natural number: its UTF-8 bytes read in base 256,
first byte least significant. The kernel does arithmetic on numbers of any size,
so cutting words out of an article or checking a quotation is a division and a
comparison. The theorems here prove that this arithmetic is text editing.
-/

namespace AtaZan

def enc : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * enc bs

def dec : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, c => c % 256 :: dec n (c / 256)

@[simp] theorem dec_length : ∀ n c, (dec n c).length = n
  | 0, _ => rfl
  | n + 1, c => by simp [dec, dec_length n]

theorem dec_enc : ∀ bs : List Nat, (∀ b ∈ bs, b < 256) → dec bs.length (enc bs) = bs
  | [], _ => rfl
  | b :: bs, h => by
    have hb : b < 256 := h b (by simp)
    have ih := dec_enc bs (fun x hx => h x (by simp [hx]))
    have h1 : (b + 256 * enc bs) % 256 = b := by omega
    have h2 : (b + 256 * enc bs) / 256 = enc bs := by omega
    simp only [List.length_cons, enc, dec, h1, h2, ih]

theorem dec_append : ∀ m n c, dec (m + n) c = dec m c ++ dec n (c / 256 ^ m)
  | 0, n, c => by simp [dec]
  | m + 1, n, c => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [dec, List.cons_append]
    rw [dec_append m n (c / 256), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (256 ^ m) 256]

theorem dec_add_mul : ∀ n c d, dec n (c + 256 ^ n * d) = dec n c
  | 0, _, _ => rfl
  | n + 1, c, d => by
    have e : c + 256 ^ (n + 1) * d = c + 256 * (256 ^ n * d) := by
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mul_assoc]
    have h1 : (c + 256 * (256 ^ n * d)) % 256 = c % 256 := by omega
    have h2 : (c + 256 * (256 ^ n * d)) / 256 = c / 256 + 256 ^ n * d := by omega
    rw [e]; simp only [dec]; rw [h1, h2, dec_add_mul n]

theorem dec_mod (n c : Nat) : dec n (c % 256 ^ n) = dec n c := by
  have h := dec_add_mul n (c % 256 ^ n) (c / 256 ^ n)
  rw [Nat.mod_add_div] at h
  exact h.symm

structure Text where
  len : Nat
  code : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Text

def bytes (t : Text) : List Nat := dec t.len t.code

def Wf (t : Text) : Prop := t.code < 256 ^ t.len

instance (t : Text) : Decidable t.Wf := inferInstanceAs (Decidable (_ < _))

def empty : Text := ⟨0, 0⟩

def slice (t : Text) (i n : Nat) : Text := ⟨n, t.code / 256 ^ i % 256 ^ n⟩

def splice (t : Text) (i n : Nat) (new : Text) : Text :=
  ⟨i + (new.len + (t.len - (i + n))),
   t.code % 256 ^ i + 256 ^ i * (new.code + 256 ^ new.len * (t.code / 256 ^ (i + n)))⟩

def append (a b : Text) : Text := ⟨a.len + b.len, a.code + 256 ^ a.len * b.code⟩

theorem slice_bytes {t : Text} {i n : Nat} (h : i + n ≤ t.len) :
    (t.slice i n).bytes = (t.bytes.drop i).take n := by
  obtain ⟨k, hk⟩ : ∃ k, t.len = i + (n + k) := ⟨t.len - (i + n), by omega⟩
  simp only [slice, bytes, dec_mod]
  rw [hk, dec_append, dec_append n k]
  simp

/-- The arithmetic of `splice` is text editing: what stood before position `i` and after
the cut is untouched, and `new` stands between. -/
theorem splice_bytes {t new : Text} {i n : Nat} (h : i + n ≤ t.len) (hn : new.Wf) :
    (t.splice i n new).bytes = t.bytes.take i ++ new.bytes ++ t.bytes.drop (i + n) := by
  obtain ⟨k, hk⟩ : ∃ k, t.len = (i + n) + k := ⟨t.len - (i + n), by omega⟩
  have hp : 0 < 256 ^ i := Nat.pow_pos (by decide)
  have hq : 0 < 256 ^ new.len := Nat.pow_pos (by decide)
  have hr : t.len - (i + n) = k := by omega
  simp only [splice, bytes, hr]
  rw [dec_append i, dec_add_mul, dec_mod]
  have e1 : (t.code % 256 ^ i + 256 ^ i * (new.code + 256 ^ new.len * (t.code / 256 ^ (i + n)))) / 256 ^ i
      = new.code + 256 ^ new.len * (t.code / 256 ^ (i + n)) := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), Nat.zero_add]
  rw [e1, dec_append new.len k, dec_add_mul]
  have e2 : (new.code + 256 ^ new.len * (t.code / 256 ^ (i + n))) / 256 ^ new.len = t.code / 256 ^ (i + n) := by
    rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hn, Nat.zero_add]
  rw [e2, hk, dec_append (i + n) k, dec_append i n]
  have hl : (dec i t.code ++ dec n (t.code / 256 ^ i)).length = i + n := by simp
  rw [List.take_append_of_le_length (by simp), List.take_append_of_le_length (by simp),
    List.take_of_length_le (by simp), ← List.append_assoc, ← hl, List.drop_left]

/-- `q` stands in `t` at byte `i`. -/
def has (t : Text) (i : Nat) (q : Text) : Bool :=
  Nat.ble (i + q.len) t.len && Nat.beq (t.code / 256 ^ i % 256 ^ q.len) q.code

theorem has_sound {t q : Text} {i : Nat} (h : t.has i q = true) : (t.bytes.drop i).take q.len = q.bytes := by
  simp only [has, Bool.and_eq_true] at h
  rw [← slice_bytes (Nat.le_of_ble_eq_true h.1)]
  simp only [slice, bytes, Nat.eq_of_beq_eq_true h.2]

/-- Scan from byte `i`, shifting the number one byte at a time. -/
def findGo (q : Text) (m : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | k + 1, i, c => bif Nat.beq (c % m) q.code then some i else findGo q m k (i + 1) (c / 256)

def find? (t q : Text) : Option Nat :=
  bif Nat.blt t.len q.len then none else findGo q (256 ^ q.len) (t.len - q.len + 1) 0 t.code

def contains (t q : Text) : Bool := (t.find? q).isSome

theorem findGo_spec (t q : Text) (m : Nat) (hm : m = 256 ^ q.len) :
    ∀ k i c, c = t.code / 256 ^ i → i + k ≤ t.len - q.len + 1 → q.len ≤ t.len →
    ∀ j, findGo q m k i c = some j → t.has j q = true := by
  intro k
  induction k with
  | zero => intro i c _ _ _ j h; simp [findGo] at h
  | succ k ih =>
    intro i c hc hk hl j h
    simp only [findGo] at h
    cases hb : Nat.beq (c % m) q.code with
    | true =>
      simp only [hb, Bool.cond_true, Option.some.injEq] at h
      subst h
      simp only [has, Bool.and_eq_true]
      refine ⟨Nat.ble_eq_true_of_le (by omega), ?_⟩
      rw [← hc, ← hm]; exact hb
    | false =>
      simp only [hb, Bool.cond_false] at h
      refine ih (i + 1) (c / 256) ?_ (by omega) hl j h
      rw [hc, Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem find_sound {t q : Text} {j : Nat} (h : t.find? q = some j) : t.has j q = true := by
  unfold find? at h
  cases hb : Nat.blt t.len q.len with
  | true => simp [hb] at h
  | false =>
    simp only [hb, Bool.cond_false] at h
    have hl : q.len ≤ t.len := by
      rcases Nat.lt_or_ge t.len q.len with hlt | hge
      · have : Nat.blt t.len q.len = true := by simp [Nat.blt_eq, hlt]
        rw [this] at hb; cases hb
      · exact hge
    exact findGo_spec t q _ rfl _ 0 t.code (by simp) (by omega) hl j h

theorem contains_sound {t q : Text} (h : t.contains q = true) : ∃ j, (t.bytes.drop j).take q.len = q.bytes := by
  unfold contains at h
  cases hf : t.find? q with
  | none => simp [hf] at h
  | some j => exact ⟨j, has_sound (find_sound hf)⟩

/-- The part of `t` after the first `a` and before the next `b`. -/
def between (t a b : Text) : Text :=
  match t.find? a with
  | none => empty
  | some i =>
    let s := i + a.len
    let rest := t.slice s (t.len - s)
    match rest.find? b with
    | none => rest
    | some j => rest.slice 0 j

end Text
end AtaZan
