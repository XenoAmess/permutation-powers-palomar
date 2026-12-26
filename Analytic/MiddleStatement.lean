module
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorization.Basic
@[expose] public section
section
namespace Landau
def order : List Nat → Nat
  | [] => 1
  | d :: l => Nat.lcm d (order l)
def Achieved (n a : Nat) := ∃ l : List Nat, (∀ d ∈ l, 2 ≤ d) ∧ @List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat _)) l ≤ n ∧ order l = a
theorem maximum (n : Nat) : ∃ a, Achieved n a ∧ ∀ b, Achieved n b → b ≤ a := by sorry
noncomputable def g (n : Nat) := Classical.choose (maximum n)
end Landau
end
noncomputable section
namespace PrimeBudget
open Real
def K (m : ℕ) := ⌈√((m:ℝ)*log m)⌉₊
end PrimeBudget
namespace Middle
open Finset

def pieces (n : ℕ) := n.primesLE.toList.map (fun p => p^(Nat.log p n))

theorem costs (n : ℕ) :
    (∀ d ∈ pieces n, 2 ≤ d) ∧ (pieces n).sum ≤ n.primeCounting*n := by sorry
theorem divides_order {n d : ℕ} (pos : 0 < d)
    (bound : ∀ p : ℕ, p.Prime → d.factorization p ≤ Nat.log p n) :
    d ∣ Landau.order (pieces n) := by sorry
theorem lcm (n t : ℕ) :
    Landau.order (pieces n) ∣ t ↔ ∀ d, 0 < d → d ≤ n → d ∣ t := by sorry
theorem divides {n k : ℕ} (le : k ≤ n) :
    n.choose k ∣ Landau.order (pieces n) := by sorry
theorem lower {n m : ℕ} (room : n.primeCounting*n ≤ m) :
    2^n ≤ (n+1)*Landau.g m := by sorry
theorem dyadic (n : ℕ) :
    (∏ p ∈ (n+n).primesLE \ n.primesLE,p) ∣ (n+n).choose n ∧ (n+n).choose n ≤ 4^n := by sorry
open Real in
theorem at_scale {m : ℕ} (hm : 2^56 ≤ m) :
    let n := PrimeBudget.K m / 16
    n.primeCounting*n ≤ m ∧ 2^n ≤ (n+1)*Landau.g m := by sorry
end Middle
