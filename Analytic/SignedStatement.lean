module
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorization.Basic
@[expose] public section
noncomputable section
namespace ArithmeticWindow
abbrev Piece := ℕ × List ℕ

def Success (xs : List Piece) (y : ℕ) := ∀ b ∈ xs, ∀ a ∈ b.2, y%b.1 ≠ a%b.1

def size (xs : List Piece) := (xs.map fun b => b.2.length+1).sum

def centered (b : Piece) := 0 < b.1 ∧
  ∀ a ∈ b.2, a < b.1 ∧ (a ≤ b.2.length ∨ b.1-a ≤ b.2.length)

end ArithmeticWindow
namespace SignedWindow
open ArithmeticWindow Finset

abbrev Rule := ℕ × ℕ × Finset ℤ

def legal (b : Rule) := 0 < b.1 ∧ 0 < b.2.1 ∧ b.2.2.card ≤ b.2.1 ∧
  ∀ z ∈ b.2.2, -(b.2.1 : ℤ) < z ∧ z < (b.2.1 : ℤ)

def passes (l : List Rule) (e : ℕ) :=
  ∀ b ∈ l, ∀ z ∈ b.2.2, (e:ℤ) % b.1 ≠ z % b.1

def residue (d : ℕ) (z : ℤ) := (z % (d:ℤ)).toNat

def pad (k : ℕ) (xs : List ℕ) := xs ++ match xs with
    | [] => []
    | a::_ => List.replicate (k-xs.length) a

def packet (b : Rule) : Piece :=
  (b.1, pad b.2.1 (b.2.2.toList.map (residue b.1)))

theorem reduce {d k : ℕ} {z : ℤ} (hd : 0 < d) (lo : -(k:ℤ) < z) (hi : z < k) :
    residue d z < d ∧ (residue d z ≤ k ∨ d - residue d z ≤ k) ∧
    ∀ e : ℕ, e%d = residue d z%d ↔ (e:ℤ) % d = z % d := by sorry
theorem packet_spec {b : Rule} (h : legal b) :
    centered (packet b) ∧ (packet b).2.length+1 ≤ 2*b.2.1 ∧
      ∀ y, (∀ a ∈ (packet b).2, y % (packet b).1 ≠ a % (packet b).1) ↔
        ∀ z ∈ b.2.2, (y:ℤ) % b.1 ≠ z % b.1 := by sorry
theorem pack {l : List Rule} (h : ∀ b ∈ l, legal b) :
    (∀ v ∈ l.map packet, centered v) ∧
    size (l.map packet) ≤ 2*(l.map fun b => b.2.1).sum ∧
    ∀ e, Success (l.map packet) e ↔ passes l e := by sorry
theorem first {m A B j : ℕ} {l : List Rule} (hm : 256 ≤ m) (hb : 0 < B)
    (h : ∀ b ∈ l, legal b) (len : (l.map fun b => b.2.1).sum ≤ m) (hit : passes l (A+B*j)) :
    ∃ i : ℕ, (i:ℝ) < Real.exp (1400*√((m:ℝ)*Real.log m)) ∧ passes l (A+B*i) := by sorry
end SignedWindow
