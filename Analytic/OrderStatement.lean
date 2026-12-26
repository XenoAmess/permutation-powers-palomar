module
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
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
namespace Iterated
open Real
def X (m : ℕ) := √((m:ℝ)*log m)
end Iterated
namespace Inputs
open Real Iterated Filter Topology
def OrderLaw :=
  Tendsto (fun u : ℕ => log (Landau.g u)/X u) atTop (𝓝 1)

end Inputs
namespace OrderCost
open Finset Landau

def part (a p : ℕ) := if a.factorization p = 0 then 0 else p ^ a.factorization p
def cost (a : ℕ) := ∑ p ∈ a.primeFactors, part a p

theorem part_eq {a p : ℕ} (hp : p ∈ a.primeFactors) :
    part a p = p ^ a.factorization p := by sorry
theorem part_ge {a p : ℕ} (hp : p ∈ a.primeFactors) : 2 ≤ part a p := by sorry
theorem prod_part {a : ℕ} (ha : a ≠ 0) :
    ∏ p ∈ a.primeFactors, part a p = a := by sorry
theorem cost_one : cost 1 = 0 := by sorry
theorem cost_eq {a : ℕ} {s : Finset ℕ} (hs : a.primeFactors ⊆ s) :
    cost a = ∑ p ∈ s, part a p := by sorry
theorem cost_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    cost (a.lcm b) ≤ cost a + cost b := by sorry
theorem sum_le_product {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ p ∈ s, 2 ≤ f p) :
    ∑ p ∈ s, f p ≤ ∏ p ∈ s, f p := by sorry
theorem cost_le {a : ℕ} (ha : a ≠ 0) : cost a ≤ a := by sorry
theorem bound {l : List ℕ} (h : ∀ a ∈ l, 2 ≤ a) : cost (order l) ≤ l.sum := by sorry
theorem cost_g (n : ℕ) : cost (g n) ≤ n := by sorry
theorem le_g_of_cost {a n : ℕ} (ha : a ≠ 0) (hc : cost a ≤ n) : a ≤ g n := by sorry
theorem maximum (n : ℕ) : IsGreatest {a : ℕ | 0 < a ∧ cost a ≤ n} (g n) := by sorry
end OrderCost
namespace PrimeMass
open Finset Real Filter Topology Chebyshev

def mass (n : ℕ) : ℝ := ∑ p ∈ n.primesLE, (p:ℝ)
def weighted (n : ℕ) : ℝ := ∑ p ∈ n.primesLE, (p:ℝ) * log p

theorem partial_sum (n : ℕ) :
    weighted n = n * theta n - ∑ i ∈ range n, theta i := by sorry
theorem error_limit :
    Tendsto (fun n : ℕ => ((∑ i ∈ range n, theta i) - ∑ i ∈ range n, (i:ℝ)) / (n:ℝ)^2)
      atTop (𝓝 0) := by sorry
theorem triangle (n : ℕ) :
    (∑ i ∈ range n, (i:ℝ)) * 2 = n * ((n:ℝ)-1) := by sorry
theorem weighted_limit : Tendsto (fun n : ℕ => weighted n/(n:ℝ)^2) atTop (𝓝 (1/2)) := by sorry
theorem estimate {n : ℕ} (hn : 0 < n) :
    weighted n ≤ mass n * log n ∧
    mass n * log n ≤ weighted n + n.primeCounting * (n:ℝ) := by sorry
theorem count_small : Tendsto (fun n : ℕ => (n.primeCounting:ℝ)/n) atTop (𝓝 0) := by sorry
theorem limit : Tendsto (fun n : ℕ => mass n * log n / (n:ℝ)^2) atTop (𝓝 (1/2)) := by sorry
end PrimeMass
namespace OrderBounds
open Finset Landau OrderCost PrimeMass Chebyshev Real

theorem lower {n m : ℕ} (h : mass n ≤ m) : theta n ≤ log (g m) := by sorry
theorem decreasing {x y : ℝ} (hx : 0 < x) (h : 1 ≤ log x) (xy : x ≤ y) :
    log y * x ≤ log x * y := by sorry
theorem entry {a p n m : ℕ} (hn : 2 ≤ log n) (hpos : 0 < n) (hnm : n ≤ m)
    (hc : cost a ≤ m) (hp : p.Prime) :
    log (part a p) ≤ log n / n * (part a p : ℝ) +
      (if p ≤ n then log p - log n / n * (p:ℝ) else 0) +
      (if p*p ≤ n then 2 * log m else 0) := by sorry
theorem upper {n m : ℕ} (hn : 2 ≤ log n) (hpos : 0 < n) (hnm : n ≤ m) :
    log (g m) ≤ theta n + log n / n * (m - mass n) + (Nat.sqrt n:ℝ) * (2 * log m) := by sorry
end OrderBounds
namespace CutOrder
open Real Inputs Iterated Filter Topology PrimeMass OrderBounds Chebyshev

def cut (c : ℝ) (m : ℕ) := ⌊c*X m⌋₊

theorem grows {c : ℝ} (hc : 0 < c) : Tendsto (cut c) atTop atTop := by sorry
theorem positive {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m in atTop, 0 < (cut c m:ℝ) ∧ 0 < X m ∧ 0 < log m ∧ 0 < (m:ℝ) ∧
      0 < log (cut c m) := by sorry
theorem ratio {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m => (cut c m:ℝ)/X m) atTop (𝓝 c) := by sorry
theorem logratio_cut {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m => log (cut c m)/log m) atTop (𝓝 (1/2)) := by sorry
theorem main_cut {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m => theta (cut c m)/X m) atTop (𝓝 c) := by sorry
theorem price {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m => mass (cut c m)/m) atTop (𝓝 (c^2)) := by sorry
theorem below {b : ℝ} (hb : b < 1) :
    ∀ᶠ m in atTop, b < log (Landau.g m)/X m := by sorry
theorem small_error :
    Tendsto (fun m => (Nat.sqrt (cut 1 m):ℝ) * (2 * log m) / X m) atTop (𝓝 0) := by sorry
theorem remainder :
    Tendsto (fun m => log (cut 1 m)/(cut 1 m:ℝ) * (m - mass (cut 1 m)) / X m)
      atTop (𝓝 0) := by sorry
theorem above {b : ℝ} (hb : 1 < b) :
    ∀ᶠ m in atTop, log (Landau.g m)/X m < b := by sorry
theorem law : OrderLaw := by sorry
end CutOrder
