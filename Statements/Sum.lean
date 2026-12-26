module
public import Statements.Formula
@[expose] public section
namespace PowersGF
open Series
open Automaton (Constraint)
open Classical

noncomputable def letter (A : Nat → Prop) (f : Seq) (d : Nat) : Seq :=
  if A d then f else zero

noncomputable def Y (A : Nat → Prop) (f : Seq) : Seq := allParts (letter A f)

noncomputable def Q (D : List Nat) (f : Seq) : Seq :=
  minus f (Y (fun d => d ∈ D) f)

noncomputable def step (D : List Nat) (E : Nat → Prop) (h d : Nat) :=
  if d ∈ D then h else if E d then h-1 else 0

def accept (h : Nat) : Prop := 0 < h

noncomputable def F (D : List Nat) (E : Nat → Prop) (h : Nat) : Seq :=
  Series.count (step D E) accept h

variable {D : List Nat} {E : Nat → Prop}

theorem transfer {cs : List Constraint} {h : Nat} (disj : ∀ d, E d → d ∉ D)
    (recog : ∀ w, (∀ d ∈ w, 0 < d) → (Realize.avoids cs w ↔ Realize.language D E h w)) :
    Enumeration.counts cs = F D E h := by sorry
theorem recurrence (disj : ∀ d, E d → d ∉ D) (h : Nat) :
    Q D (F D E (h+1)) = plus delta (Y E (F D E h)) := by sorry
noncomputable def truncate (A : Nat → Prop) (m : Nat) (f : Seq) : Seq :=
  pieces (letter A f) m

theorem commute (A B : Nat → Prop) (f : Seq) : Y A (Y B f) = Y B (Y A f) := by sorry
theorem injective (D : List Nat) : Function.Injective (Q D) := by sorry
def power (P : Seq → Seq) : Nat → Seq → Seq
  | 0, f => f
  | n+1, f => P (power P n f)

noncomputable def term (D : List Nat) (E : Nat → Prop) (j : Nat) :=
  minus (F D E (j+1)) (F D E j)

theorem fraction (disj : ∀ d, E d → d ∉ D) (j : Nat) (f : Seq) :
    f = term D E j ↔ power (Q D) (j+1) f = power (Y E) j delta := by sorry
def sum (t : Nat → Seq) : Nat → Seq
  | 0 => zero
  | h+1 => plus (sum t h) (t h)

theorem formula {cs : List Constraint} {h : Nat}
    (disj : ∀ d, E d → d ∉ D)
    (recog : ∀ w, (∀ d ∈ w, 0 < d) → (Realize.avoids cs w ↔ Realize.language D E h w))
    (f : Seq) :
    f = Enumeration.counts cs ↔
      ∃ t : Nat → Seq, (∀ j, power (Q D) (j+1) (t j) = power (Y E) j delta) ∧
        f = sum t h := by sorry
theorem realization {N : Nat} (hd : Spectrum.Data D N) (hc : Spectrum.Normalized D N) :
    ∃ E : Nat → Prop, Realize.admissible D N E ∧
      ∀ h, 0 < h → ∃ cs : List Constraint, Realize.legal cs N ∧ Loops.Effective cs ∧
        (∀ A : List Nat, (∀ d ∈ A, 0 < d) → (Alphabet.Safe cs A ↔ A ⊆ D)) ∧
        ∀ f : Seq, f = Enumeration.counts cs ↔
          ∃ t : Nat → Seq, (∀ j, power (Q D) (j+1) (t j) = power (Y E) j delta) ∧
            f = sum t h := by sorry
end PowersGF
