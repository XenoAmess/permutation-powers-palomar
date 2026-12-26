module
public import Mathlib
@[expose] public section
noncomputable section
theorem PrimeError.bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      |Chebyshev.psi x - x| ≤ C * x / Real.log x ^ (45 : ℕ) := by sorry
namespace ShortPrimes
open Finset Chebyshev Filter Real Topology

def ErrorBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
    |Chebyshev.psi x - x| ≤ C * x / Real.log x ^ (45 : ℕ)

def gap (x : ℝ) := x/(log x)^4

def Supply : Prop := ∀ᶠ x : ℝ in atTop, ∃ s t : Finset ℕ,
  200 * log x ≤ s.card ∧ 200 * log x ≤ t.card ∧
  (∀ p ∈ s, Nat.Prime p ∧ x < p ∧ (p:ℝ) ≤ x + gap x) ∧
  (∀ p ∈ t, Nat.Prime p ∧ x - 2 * gap x < p ∧ (p:ℝ) < x)

theorem slow (k : ℝ) (n : ℕ) :
    ∀ᶠ x : ℝ in atTop, k * log x ^ n ≤ √x := by sorry
theorem theta_estimate (h : ErrorBound) :
    ∀ᶠ x : ℝ in atTop, |theta x - x| ≤ x/log x ^ 6 := by sorry
theorem uniform (h : ErrorBound) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x/2 ≤ y → y ≤ 2*x →
      |theta y-y| ≤ gap x/4 := by sorry
theorem interval {x a b : ℝ} (hx : 4 ≤ x) (hl : 2 ≤ log x)
    (hz : 800 * log x ^ 6 ≤ x)
    (h : ∀ y : ℝ, x/2 ≤ y → y ≤ 2*x → |theta y-y| ≤ gap x/4)
    (pa : x/2 ≤ a) (pb : b ≤ 2*x) (len : b-a = gap x) :
    ∃ s : Finset ℕ, 200*log x ≤ s.card ∧ ∀ p ∈ s, Nat.Prime p ∧ a < p ∧ (p:ℝ) ≤ b := by sorry
theorem supply (h : ErrorBound) : Supply := by sorry
end ShortPrimes
namespace ShortLive

theorem stock : ShortPrimes.Supply := by sorry
end ShortLive
