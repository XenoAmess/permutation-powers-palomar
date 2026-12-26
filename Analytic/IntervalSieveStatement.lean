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

theorem exact_count {R : ℕ} (hr : 0 < R) (N a : ℕ) :
    R * (points N R a).card + N%R = N + (if a%R < N%R then R else 0) := by sorry
theorem rounding {R : ℕ} (hr : 0 < R) (N a : ℕ) :
    |((points N R a).card : ℝ) - N / (R : ℝ)| ≤ 1 := by sorry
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

theorem split_class {R p : ℕ} (cp : R.Coprime p) (N a b : ℕ) (hb : b < p) :
    (points N R a).filter (fun i => i%p = b) = points N (R*p) (join cp a b) := by sorry
theorem expand {R p : ℕ} {B : Finset ℕ} (cp : R.Coprime p) (small : ∀ b ∈ B, b < p)
    (N a : ℕ) (l : List Test) (s : ℕ) :
    total N R a ((p,B)::l) (s+1) =
      total N R a l (s+1) - ∑ b ∈ B, total N (R*p) (join cp a b) l s := by sorry
theorem expand_main (N R p : ℕ) (B : Finset ℕ) (l : List Test) (s : ℕ) :
    main N R ((p,B)::l) (s+1) =
      main N R l (s+1) - ∑ _b ∈ B, main N (R*p) l s := by sorry
theorem estimate {l : List Test} {R : ℕ} (h : good l R) (hr : 0 < R)
    (N a s : ℕ) : |total N R a l s - main N R l s| ≤ ((wt l : ℝ)+1)^s := by sorry
def V (f : Test → ℝ) : List Test → ℝ
  | [] => 1
  | d::l => (1 - f d) * V f l

def mass : List Test → ℝ
  | [] => 0
  | d::l => freq d + mass l

def valid (f : Test → ℝ) (l : List Test) := ∀ d ∈ l, 0 ≤ f d ∧ f d ≤ 1

theorem product_bounds {f : Test → ℝ} {l} (h : valid f l) : 0 ≤ V f l ∧ V f l ≤ 1 := by sorry
theorem alternating {f : Test → ℝ} {l} (h : valid f l) (s : ℕ) :
    (s%2=0 → V f l ≤ cut f l s) ∧ (s%2=1 → cut f l s ≤ V f l) := by sorry
theorem mass_nonneg (l : List Test) : 0 ≤ mass l := by sorry
theorem adjacent (l : List Test) (s : ℕ) :
    |cut freq l (s+1) - cut freq l s| * 2^(s+1) ≤ Real.exp (2 * mass l) := by sorry
theorem lower {l : List Test} (half : ∀ d ∈ l, freq d ≤ 1/2) :
    Real.exp (-2*mass l) ≤ V freq l := by sorry
theorem narrow {l : List Test} {s : ℕ} (half : ∀ d ∈ l, freq d ≤ 1/2)
    (deep : 10 * (mass l + 1) ≤ (s:ℝ) + 1) :
    |cut freq l (s+1) - cut freq l s| ≤ V freq l / 8 := by sorry
def Safe (l : List Test) (i : ℕ) := ∀ d ∈ l, i % d.1 ∉ d.2

open Classical in
noncomputable def count (N R a : ℕ) (l : List Test) := ((points N R a).filter (Safe l)).card

open Classical in
theorem indicator (i : ℕ) (l : List Test) :
    V (hit i) l = if Safe l i then 1 else 0 := by sorry
theorem pointwise (N R a : ℕ) (l : List Test) (s : ℕ) :
    (s%2=0 → (count N R a l : ℝ) ≤ total N R a l s) ∧
    (s%2=1 → total N R a l s ≤ (count N R a l : ℝ)) := by sorry
theorem sieve {l : List Test} {R s : ℕ} (h : good l R) (hr : 0 < R)
    (half : ∀ d ∈ l, freq d ≤ 1/2) (deep : 10 * (mass l + 1) ≤ (s:ℝ) + 1)
    (N a : ℕ) :
    7/8 * (N / (R:ℝ)) * V freq l - ((wt l : ℝ)+1)^(s+1) ≤ count N R a l ∧
    (count N R a l : ℝ) ≤ 9/8 * (N / (R:ℝ)) * V freq l + ((wt l : ℝ)+1)^(s+1) := by sorry
theorem admissible {l : List Test} {R : ℕ}
    (pr : ∀ d ∈ l, 0 < d.1 ∧ ∀ b ∈ d.2, b < d.1)
    (co : ∀ d ∈ l, R.Coprime d.1)
    (pw : l.Pairwise fun x y => x.1.Coprime y.1) : good l R := by sorry
theorem uniform {l : List Test} {R s m : ℕ} {L : ℝ}
    (hr : 0 < R) (pr : ∀ d ∈ l, 0 < d.1 ∧ ∀ b ∈ d.2, b < d.1)
    (co : ∀ d ∈ l, R.Coprime d.1)
    (pw : l.Pairwise fun x y => x.1.Coprime y.1)
    (half : ∀ d ∈ l, freq d ≤ 1/2)
    (budget : wt l ≤ m) (sum : mass l ≤ L) (depth : 10 * (L+1) ≤ s)
    (N a : ℕ) :
    7/8 * (N / (R:ℝ)) * V freq l - ((m : ℝ)+1)^s ≤ count N R a l ∧
    (count N R a l : ℝ) ≤ 9/8 * (N / (R:ℝ)) * V freq l + ((m : ℝ)+1)^s := by sorry
end IntervalSieve
