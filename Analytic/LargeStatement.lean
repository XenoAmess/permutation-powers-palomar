module
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace IntervalSieve
open Finset

def points (N R a : ℕ) := (range N).filter (fun i => i%R = a%R)

abbrev Test := ℕ × Finset ℕ

def good : List Test → ℕ → Prop
  | [], _ => True
  | (p,B)::l, R => 0 < p ∧ R.Coprime p ∧ (∀ b ∈ B, b < p) ∧ good l (R*p) ∧ good l R

def wt : List Test → ℕ
  | [] => 0
  | (_,B)::l => B.card + wt l

def freq (d : Test) : ℝ := d.2.card / (d.1 : ℝ)

def hit (i : ℕ) (d : Test) : ℝ := if i%d.1 ∈ d.2 then 1 else 0

def cut (f : Test → ℝ) : List Test → ℕ → ℝ
  | [], _ => 1
  | _::_, 0 => 1
  | d::l, s+1 => cut f l (s+1) - f d * cut f l s

def total (N R a : ℕ) (l : List Test) (s : ℕ) : ℝ :=
  ∑ i ∈ points N R a, cut (hit i) l s

def main (N R : ℕ) (l : List Test) (s : ℕ) : ℝ :=
  (N : ℝ) / R * cut freq l s

def join {R p : ℕ} (cp : R.Coprime p) (a b : ℕ) :=
  (Nat.chineseRemainder cp a b).val

def V (f : Test → ℝ) : List Test → ℝ
  | [] => 1
  | d::l => (1 - f d) * V f l

def mass : List Test → ℝ
  | [] => 0
  | d::l => freq d + mass l

def valid (f : Test → ℝ) (l : List Test) := ∀ d ∈ l, 0 ≤ f d ∧ f d ≤ 1

def Safe (l : List Test) (i : ℕ) := ∀ d ∈ l, i % d.1 ∉ d.2

open Classical in
noncomputable def count (N R a : ℕ) (l : List Test) := ((points N R a).filter (Safe l)).card

end IntervalSieve

namespace LargeClasses
open IntervalSieve Finset

def thin (l : List Test) (R : ℕ) := l.filter (fun d => decide (R.Coprime d.1))

def removed (R : ℕ) : List Test → ℕ
  | [] => 1
  | d::l => if R.Coprime d.1 then removed R l else d.1 * removed R l

theorem dvd {l : List Test} (pr : ∀ d ∈ l, Nat.Prime d.1)
    (pw : l.Pairwise fun x y => x.1.Coprime y.1) (R : ℕ) :
    removed R l ∣ R := by sorry
theorem prod_bound {l : List Test} (big : ∀ d ∈ l, 4 ≤ d.1)
    (half : ∀ d ∈ l, freq d ≤ 1/2) (R : ℕ) :
    (V freq (thin l R))^2 ≤ removed R l * (V freq l)^2 := by sorry
theorem thin_budget (l : List Test) (R : ℕ) :
    wt (thin l R) ≤ wt l ∧ mass (thin l R) ≤ mass l := by sorry
theorem cost {l : List Test} {R s m : ℕ} {L : ℝ} (hm : 0 < m) (size : 16*m^2 < R)
    (pr : ∀ d ∈ l, Nat.Prime d.1 ∧ 4 ≤ d.1 ∧ ∀ b ∈ d.2, b < d.1)
    (pw : l.Pairwise fun x y => x.1.Coprime y.1)
    (half : ∀ d ∈ l, freq d ≤ 1/2)
    (budget : wt l ≤ m) (sum : mass l ≤ L) (depth : 10 * (L+1) ≤ s)
    (N a : ℕ) :
    (count N R a l : ℝ) ≤ 9*(N:ℝ)*V freq l/(32*m) + ((m : ℝ)+1)^s := by sorry
theorem margin {l : List Test} {s m : ℕ} {L : ℝ}
    (hm : 0 < m) (half : ∀ d ∈ l, freq d ≤ 1/2)
    (sum : mass l ≤ L) (depth : 10*(L+1) ≤ s) :
    ((m:ℝ)+1)*((m:ℝ)+1)^s <
    19/32 * ((m:ℝ)+1)^(2*s+5) * V freq l := by sorry
open Classical in
def lost (N : ℕ) (l : List Test) : List (ℕ × ℕ) → Finset ℕ
  | [] => ∅
  | (R,a)::w => (points N R a).filter (Safe l) ∪ lost N l w

theorem mem_lost {N i : ℕ} {l : List Test} {w : List (ℕ × ℕ)} :
    i ∈ lost N l w ↔ i < N ∧ Safe l i ∧ ∃ d ∈ w, i%d.1 = d.2%d.1 := by sorry
theorem union_bound {l : List Test} {N : ℕ} {w : List (ℕ × ℕ)} {u : ℝ}
    (h : ∀ d ∈ w, (count N d.1 d.2 l : ℝ) ≤ u) :
    ((lost N l w).card : ℝ) ≤ w.length * u := by sorry
theorem survivor {l : List Test} {s m : ℕ} {L : ℝ}
    (hm : 0 < m)
    (pr : ∀ d ∈ l, Nat.Prime d.1 ∧ 4 ≤ d.1 ∧ ∀ b ∈ d.2, b < d.1)
    (pw : l.Pairwise fun x y => x.1.Coprime y.1)
    (half : ∀ d ∈ l, freq d ≤ 1/2)
    (budget : wt l ≤ m) (sum : mass l ≤ L) (depth : 10 * (L+1) ≤ s)
    {w : List (ℕ × ℕ)} (num : w.length ≤ m) (big : ∀ d ∈ w, 16*m^2 < d.1) :
    ∃ i, i < (m+1)^(2*s+5) ∧ Safe l i ∧ ∀ d ∈ w, i%d.1 ≠ d.2%d.1 := by sorry
end LargeClasses
