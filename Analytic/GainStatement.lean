module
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

theorem large : Tendsto X atTop atTop := by sorry
theorem arg : Tendsto x atTop atTop := by sorry
theorem size : ∀ᶠ m in atTop, 8 ≤ X m ∧ 1024 ≤ (m:ℝ) ∧ 1 ≤ log m ∧ log m ≤ m ∧
    0 < (x m:ℝ) ∧ X m/8 ≤ x m ∧ (x m:ℝ) ≤ m ∧ (m:ℝ) ≤ (x m:ℝ)^4 := by sorry
theorem logs : ∀ᶠ m in atTop,
    0 < L (x m) ∧ L (x m) ≤ L m ∧ 0 < M (x m) ∧ 0 < M m ∧
    log m ≤ 4 * log (x m) ∧ M m ≤ 2 * M (x m) := by sorry
theorem substitute : ∀ᶠ m in atTop, 0 < target m ∧ target m ≤ 64*scale (x m) := by sorry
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

theorem positive (u : ℕ) : 0 < P u := by sorry
theorem sharp (cover : Coverage) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ m in atTop, b * target m ≤ Y (x m) := by sorry
theorem basic (est : Estimates) :
    ∀ᶠ m in atTop, 0 < n m ∧ m = n m + 2*r m ∧ m ≤ 2*n m ∧
      ((m:ℝ) - n m)*log m ≤ 2*X m ∧ P (x m)*(n m)^(r m) ≤ g (n m) := by sorry
theorem growth (est : Estimates) : Tendsto n atTop atTop := by sorry
theorem first (est : Estimates) (loc : Local) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ m in atTop, b * Y (x m) < (Delay.H m : ℝ) / g m := by sorry
theorem conclusion (est : Estimates) (loc : Local) (cover : Coverage) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ᶠ m in atTop,
      0 < target m ∧ b * target m ≤ Y (x m) ∧
      c * Y (x m) < (Delay.H m:ℝ) / g m := by sorry
end Gain
namespace Inputs
open Real Gain Primorial Iterated Filter Topology

def PNT :=
  Tendsto (fun u : ℕ => log (P u)/(u:ℝ)) atTop (𝓝 1) ∧
  Tendsto (fun u : ℕ => ((primes u).length:ℝ)*log u/u) atTop (𝓝 1)

def OrderLaw :=
  Tendsto (fun u : ℕ => log (Landau.g u)/X u) atTop (𝓝 1)

theorem floor_ratio : Tendsto (fun m => (x m:ℝ)/X m) atTop (𝓝 (1/4)) := by sorry
theorem log_m : Tendsto (fun m : ℕ => log m) atTop atTop := by sorry
theorem logratio {f g : ℕ → ℝ} {c : ℝ} (p : 0 < c)
    (a : ∀ᶠ m in atTop, 0 < f m ∧ 0 < g m) (b : Tendsto (fun m => f m/g m) atTop (𝓝 c)) :
    Tendsto (fun m => (log (f m)-log (g m))/log m) atTop (𝓝 0) := by sorry
theorem log_x : Tendsto (fun m => log (x m)/log m) atTop (𝓝 (1/2)) := by sorry
theorem prime_product (pnt : PNT) :
    Tendsto (fun m => log (P (x m)) / X m) atTop (𝓝 (1/4)) := by sorry
theorem prime_count (pnt : PNT) :
    Tendsto (fun m => r m * log m / X m) atTop (𝓝 (1/2)) := by sorry
theorem small : Tendsto (fun m : ℕ => X m/(m:ℝ)) atTop (𝓝 0) := by sorry
theorem fewer : Tendsto (fun m => (n m:ℝ)/m) atTop (𝓝 1) := by sorry
theorem shifted : Tendsto n atTop atTop := by sorry
theorem shifted_log : Tendsto (fun m => log (n m)/log m) atTop (𝓝 1) := by sorry
theorem shifted_scale : Tendsto (fun m => X (n m)/X m) atTop (𝓝 1) := by sorry
theorem order (law : OrderLaw) : Tendsto (fun m => log (Landau.g (n m))/X m) atTop (𝓝 1) := by sorry
theorem transfer (pnt : PNT) (law : OrderLaw) (loc : Local) (c : Coverage) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ᶠ m in atTop, 0 < target m ∧
      b * target m ≤ Y (x m) ∧ c * Y (x m) < (Delay.H m:ℝ)/Landau.g m := by sorry
end Inputs
namespace PrimeInputs
open Real Primorial Inputs Iterated Gain Filter Topology

theorem prime (d : ℕ) : Transfer.Prime d ↔ d.Prime := by sorry
theorem primes_eq (u : ℕ) : (primes u).toFinset = u.primesLE := by sorry
theorem theta (u : ℕ) : log (P u) = Chebyshev.theta u := by sorry
theorem number (u : ℕ) : (primes u).length = u.primeCounting := by sorry
theorem pnt (a : Tendsto (fun u : ℕ => Chebyshev.theta u/u) atTop (𝓝 1))
    (b : Tendsto (fun u : ℕ => (u.primeCounting:ℝ) * log u/u) atTop (𝓝 1)) : PNT := by sorry
theorem run (u k : ℕ) (h : ∃ a : ℕ → ℕ, ∀ i : ℕ, 1 ≤ i → i ≤ k →
    ∃ p ∈ u.primesLE, i % p = a p % p) : Cover u k := by sorry
def Covered :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ u : ℕ in atTop, ∃ k : ℕ, b * scale u ≤ k ∧
    ∃ a : ℕ → ℕ, ∀ i : ℕ, 1 ≤ i → i ≤ k → ∃ p ∈ u.primesLE, i % p = a p % p

theorem full (a : Tendsto (fun u : ℕ => Chebyshev.theta u/u) atTop (𝓝 1))
    (b : Tendsto (fun u : ℕ => (u.primeCounting:ℝ) * log u/u) atTop (𝓝 1))
    (law : OrderLaw) (loc : Local) (c : Covered) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ᶠ m in atTop, 0 < target m ∧
      b * target m ≤ Y (x m) ∧ c * Y (x m) < (Delay.H m:ℝ)/Landau.g m := by sorry
end PrimeInputs
