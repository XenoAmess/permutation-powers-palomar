module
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
noncomputable section
namespace WindowEstimate
open Model

def AP (m t : ℕ) : Prop :=
  ∀ (n : ℕ) (σ p : ℕ → ℕ), Boundary.Permutes m σ →
    Boundary.Permutes n p → Boundary.Avoids312 n p → ¬ Boundary.HeightAtLeastThree n p →
    ∀ A B : ℕ, 0 < A → 0 < B →
    (∃ j, Emb m σ n (power p (A+B*j))) →
    ∃ i, i < t ∧ Emb m σ n (power p (A+B*i))

theorem least (m : ℕ) : ∃ t, AP m t ∧ ∀ v, AP m v → t ≤ v := by sorry
def HAP (m : ℕ) := Classical.choose (least m)

theorem comparison (m : ℕ) :
    Landau.g m ≤ Delay.H m ∧ Delay.H m ≤ HAP m := by sorry
theorem upper {m : ℕ} (hm : 256 ≤ m) :
    HAP m ≤ ⌈Real.exp (700 * √((m:ℝ)*Real.log m))⌉₊ := by sorry
open Real Finset

theorem primorial {m n : ℕ} (room : n.primeCounting*n ≤ m) :
    Chebyshev.theta n ≤ Real.log (Landau.g m) := by sorry
theorem theta {n : ℕ} (hn : 64^4 ≤ n) : (n:ℝ)/4 ≤ Chebyshev.theta n := by sorry
theorem lower {m : ℕ} (hm : 2^56 ≤ m) :
    √((m:ℝ)*log m)/64 ≤ log (Landau.g m) := by sorry
theorem logarithms {m : ℕ} (hm : 2^56 ≤ m) :
    √((m:ℝ)*log m)/64 ≤ log (Delay.H m) ∧
    log (Delay.H m) ≤ log (HAP m) ∧
    log (HAP m) ≤ 701 * √((m:ℝ)*log m) := by sorry
end WindowEstimate
