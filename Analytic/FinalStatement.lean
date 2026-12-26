module
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Topology.Order.IntermediateValue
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
namespace OrderCost
open Finset Landau

def part (a p : ℕ) := if a.factorization p = 0 then 0 else p ^ a.factorization p
def cost (a : ℕ) := ∑ p ∈ a.primeFactors, part a p

end OrderCost
namespace Champion
open Finset Real OrderCost Landau Filter Topology

def score (r : ℝ) (j : ℕ) := r*log j - cost j

def good (t : ℕ) := (Icc 1 (g t)).filter (fun i => cost i ≤ t)

def Cross (t k : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ (∀ i ∈ good t, score r i ≤ score r k) ∧
    ∃ i ∈ good t, score r i = score r k

def Best (r : ℝ) (a : ℕ) : Prop := 0 < a ∧ ∀ j : ℕ, 0 < j → score r j ≤ score r a

end Champion
namespace Crossing
open OrderCost Champion Real Landau
def ell (a : ℕ) : ℝ := cost a

def Bound (t : ℕ) : Prop :=
  ∃ (a : ℕ) (r : ℝ), 0 < a ∧ 0 < r ∧ cost a ≤ t ∧ Best r a ∧
    (∀ j : ℕ, 0 < j → 0 ≤ Benefit.D ell a r j) ∧
    Benefit.D ell a r (g t) + t - ell (g t) ≤ 33*r

end Crossing
namespace Consequences
open Real Landau OrderCost Primorial Gain Inputs Iterated Filter Topology Crossing

theorem estimates : Estimates := by sorry
theorem combined :
    Tendsto (fun m => log ((P (x m)*(n m)^(r m):ℕ):ℝ) / X m) atTop (𝓝 (3/4)) := by sorry
theorem finite_gain : ∀ᶠ m in atTop,
    m = n m + 2*r m ∧ P (x m)*(n m)^(r m) ≤ g (n m) ∧
    g (n m)*Y (x m) < Delay.H m := by sorry
theorem rho_size {t : ℕ} {ρ : ℝ} (p : 0 < (t:ℝ)) (q : 0 < log t) (rp : 0 < ρ)
    (u : (t:ℝ) ≤ ρ * (log (g t)+33)) (v : log (g t)+33 ≤ 2 * X t) :
    √((t:ℝ)/log t) ≤ 2*ρ := by sorry
theorem comparisons (h : ∀ᶠ n in atTop, Bound n) :
    ∀ᶠ m in atTop, ∃ a : ℕ, ∃ ρ : ℝ, 0 < a ∧ 0 < ρ ∧
      (∀ j : ℕ, 0 < j → 0 ≤ Benefit.D ell a ρ j) ∧
      Benefit.D ell a ρ (g (n m)) + n m - ell (g (n m)) ≤ 33*ρ ∧
      (n m:ℝ) ≤ ρ * (log (g (n m)) + 33) ∧
      log ((g m:ℝ)/g (n m)) ≤ 33+((m:ℝ) - n m)/ρ ∧
      √((n m:ℝ)/log (n m)) ≤ 2*ρ ∧ (m:ℝ) - n m ≤ 8*ρ ∧
      (g m:ℝ) ≤ exp 41 * g (n m) := by sorry
end Consequences
namespace JacobsthalGain
open Real Landau OrderCost Primorial Gain Inputs Iterated Filter Topology Crossing

theorem exact_cost : ∀ᶠ n in atTop, Bound n := by sorry
theorem uniform_local : Gain.Local := by sorry
theorem nearby : ∀ᶠ m in atTop, ∃ a : ℕ, ∃ ρ : ℝ, 0 < a ∧ 0 < ρ ∧
      (∀ j : ℕ, 0 < j → 0 ≤ Benefit.D ell a ρ j) ∧
      Benefit.D ell a ρ (g (n m)) + n m - ell (g (n m)) ≤ 33*ρ ∧
      (n m:ℝ) ≤ ρ * (log (g (n m)) + 33) ∧
      log ((g m:ℝ)/g (n m)) ≤ 33+((m:ℝ) - n m)/ρ ∧
      √((n m:ℝ)/log (n m)) ≤ 2*ρ ∧ (m:ℝ) - n m ≤ 8*ρ ∧
      (g m:ℝ) ≤ exp 41 * g (n m) := by sorry
theorem intervals :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ u : ℕ in atTop, b * scale u ≤ Y u := by sorry
theorem corollary :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ᶠ m in atTop, 0 < target m ∧
      b * target m ≤ Y (x m) ∧ c * Y (x m) < (Delay.H m:ℝ)/g m := by sorry
end JacobsthalGain
