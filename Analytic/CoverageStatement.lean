/-
Adapted from lefttosolve2/open-math-agents (Apache-2.0).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Source: https://github.com/lefttosolve2/open-math-agents/blob/b8874927eda292dcb6dfefe1f74c44821ac5c4b3/reductions/Erdos687.erdos_687.variants.fgkmt.R2.lean
Changes: module header, import and declaration names, direct full-coverage
target in place of the statement about the maximum from FormalConjectures.
Compatibility updates for Mathlib v4.37.1.
-/
module
public import Mathlib

@[expose] public def Green46.IsCoveredByResidues (x y : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, Nat.Prime p ∧ m ≡ a p [MOD p]

@[expose] public def FullCover : Prop := ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in Filter.atTop,
  ∃ k : ℕ, b * ((n:ℝ) * Real.log n * Real.log (Real.log (Real.log n)) /
    Real.log (Real.log n)) ≤ k ∧ Green46.IsCoveredByResidues n k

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
section
namespace Model
def join (d : Nat) (p q : Nat → Nat) (i : Nat) := if i < d then p i else d + q (i-d)
def rot (d e i : Nat) := (i + e) % d
def blocks (e : Nat) : List Nat → Nat → Nat
  | [] => id
  | d :: ds => join d (rot d e) (blocks e ds)
def power (p : Nat → Nat) : Nat → Nat → Nat
  | 0, i => i
  | e + 1, i => p (power p e i)
def Emb (m : Nat) (p : Nat → Nat) (n : Nat) (q : Nat → Nat) : Prop := ∃ f : Nat → Nat, (∀ i, i < m → f i < n) ∧ (∀ i j, i < j → j < m → f i < f j) ∧ (∀ i j, i < m → j < m → (p i < p j ↔ q (f i) < q (f j)))
end Model
end
namespace Boundary
def Permutes (n : Nat) (p : Nat → Nat) : Prop := (∀ i, i < n → p i < n) ∧ (∀ i j, i < n → j < n → p i = p j → i = j) ∧ (∀ j, j < n → ∃ i, i < n ∧ p i = j)
def Avoids312 (n : Nat) (p : Nat → Nat) : Prop := ¬ ∃ a b c, a < b ∧ b < c ∧ c < n ∧ p b < p c ∧ p c < p a
def HeightAtLeastThree (n : Nat) (p : Nat → Nat) : Prop := ∃ a b c, a < b ∧ b < c ∧ c < n ∧ p c < p b ∧ p b < p a
end Boundary
section
open Model
namespace Delay
def Bound (m t : Nat) : Prop := ∀ (n : Nat) (q p : Nat → Nat), Boundary.Permutes m q → Boundary.Permutes n p → Boundary.Avoids312 n p → ¬ Boundary.HeightAtLeastThree n p → (∃ e, 0 < e ∧ Emb m q n (power p e)) → ∃ e, 0 < e ∧ e ≤ t ∧ Emb m q n (power p e)
theorem minimum (m : Nat) : ∃ t, Bound m t ∧ ∀ s, Bound m s → t ≤ s := by sorry
noncomputable def H (m : Nat) := Classical.choose (minimum m)
end Delay
end
namespace Transfer
def Prime (p : Nat) := 1 < p ∧ ∀ d, ¬ p ∣ d → d.Coprime p
end Transfer
namespace Primorial
open Transfer Classical

noncomputable def primes (x : Nat) : List Nat :=
  (List.range (x+1)).filter (fun p => decide (Transfer.Prime p))

noncomputable def P (x : Nat) := @List.prod Nat instMulNat (@One.ofOfNat1 Nat (instOfNatNat _)) (primes x)

def Gap (x y : Nat) : Prop :=
  ∃ b, 0 < b ∧ ∀ j, j < y → ¬ Nat.Coprime (b+j) (P x)

def Cover (x y : Nat) : Prop :=
  ∃ r : Nat → Nat, ∀ j, j < y → ∃ p, p ≤ x ∧ Transfer.Prime p ∧ p ∣ r p + j

def Window (x t : Nat) := ∀ b, 0 < b → ∃ j, j < t ∧ (b+j).Coprime (P x)

theorem least (x : Nat) :
    ∃ t, Window x t ∧ ∀ u, Window x u → t ≤ u := by sorry
noncomputable def J (x : Nat) := Classical.choose (least x)
noncomputable def Y (x : Nat) := J x - 1

end Primorial
noncomputable section
namespace Benefit

def D (ℓ : ℕ → ℝ) (N : ℕ) (ρ : ℝ) (t : ℕ) :=
  ℓ t - ℓ N - ρ * Real.log ((t : ℝ) / N)

end Benefit
namespace Iterated
open Real Filter Topology

def X (m : ℕ) := √((m:ℝ)*log m)
def x (m : ℕ) := ⌊X m/4⌋₊
def L (y : ℝ) := log (log y)
def M (y : ℝ) := log (L y)
def scale (y : ℝ) := y * log y * M y / L y
def target (m : ℕ) := X m * log m * M m / L m

end Iterated
namespace Gain
open Iterated Primorial Filter Real Topology
open Landau (g)

def r (m : ℕ) := (primes (x m)).length
def n (m : ℕ) := m - 2*r m

def Coverage := ∃ a : ℝ, 0 < a ∧ ∀ᶠ u : ℕ in atTop,
  ∃ k : ℕ, a * scale u ≤ k ∧ Cover u k

def Estimates :=
  Tendsto (fun m => log (P (x m)) / X m) atTop (𝓝 (1/4)) ∧
  Tendsto (fun m => r m * log m / X m) atTop (𝓝 (1/2)) ∧
  Tendsto (fun m => log (g (n m)) / X m) atTop (𝓝 1)

def Local := ∃ C : ℝ, ∀ᶠ t : ℕ in atTop, ∃ (cost : ℕ → ℝ) (N : ℕ) (ρ : ℝ),
  0 < N ∧ 0 < ρ ∧ cost 1 = 0 ∧ (∀ j : ℕ, cost (g j) ≤ j) ∧
  (∀ j : ℕ, 0 < j → 0 ≤ Benefit.D cost N ρ j) ∧
  Benefit.D cost N ρ (g t) + t - cost (g t) ≤ C * ρ

end Gain
namespace Inputs
open Real Gain Primorial Iterated Filter Topology

def PNT :=
  Tendsto (fun u : ℕ => log (P u)/(u:ℝ)) atTop (𝓝 1) ∧
  Tendsto (fun u : ℕ => ((primes u).length:ℝ)*log u/u) atTop (𝓝 1)

def OrderLaw :=
  Tendsto (fun u : ℕ => log (Landau.g u)/X u) atTop (𝓝 1)

end Inputs
namespace PrimeInputs
open Real Primorial Inputs Iterated Gain Filter Topology

def Covered :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ u : ℕ in atTop, ∃ k : ℕ, b * scale u ≤ k ∧
    ∃ a : ℕ → ℕ, ∀ i : ℕ, 1 ≤ i → i ≤ k → ∃ p ∈ u.primesLE, i % p = a p % p

end PrimeInputs
namespace FullCoverage
open Real Gain PrimeInputs Iterated Primorial Inputs Filter Topology

theorem verified : FullCover := by sorry
theorem covered : Covered := by sorry
theorem reduction (law : OrderLaw) (loc : Gain.Local) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ᶠ m in atTop, 0 < target m ∧
      b * target m ≤ Y (x m) ∧ c * Y (x m) < (Delay.H m:ℝ)/Landau.g m := by sorry
end FullCoverage
