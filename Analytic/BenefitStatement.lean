module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace Benefit

def D (ℓ : ℕ → ℝ) (N : ℕ) (ρ : ℝ) (t : ℕ) :=
  ℓ t - ℓ N - ρ * Real.log ((t : ℝ) / N)

theorem compare {ℓ : ℕ → ℝ} {N a b : ℕ} {ρ C n m : ℝ}
    (Npos : 0 < N) (ap : 0 < a) (bp : 0 < b) (rp : 0 < ρ)
    (one : ℓ 1 = 0) (bound : ℓ b ≤ m)
    (lower : ∀ t, 0 < t → 0 ≤ D ℓ N ρ t)
    (upper : D ℓ N ρ a + n - ℓ a ≤ C*ρ) :
    n ≤ ρ * (Real.log a + C) ∧
    Real.log ((b : ℝ)/a) ≤ C + (m-n)/ρ := by sorry
theorem factor {a b : ℕ} {ρ C K n m : ℝ}
    (ap : 0 < a) (bp : 0 < b) (rp : 0 < ρ) (np : 0 < n) (nm : n ≤ m)
    (c₁ : n ≤ ρ * (Real.log a + C))
    (c₂ : Real.log ((b : ℝ)/a) ≤ C + (m-n)/ρ)
    (small : (m-n) * (Real.log a + C) ≤ K * n) :
    (b : ℝ) ≤ Real.exp (C + K) * a := by sorry
theorem room {P n r a : ℕ} {X : ℝ}
    (pp : 0 < P) (np : 0 < n) (ap : 0 < a)
    (prod : 16 * Real.log P ≤ 5*X)
    (count : 16 * r * Real.log n ≤ 9*X)
    (landau : 7*X ≤ 8 * Real.log a) : P * n^r ≤ a := by sorry
theorem small_step {X L n m S : ℝ}
    (xp : 0 < X) (lp : 0 < L) (eq : X^2 = m*L)
    (half : m ≤ 2*n) (nm : n ≤ m)
    (step : (m-n)*L ≤ 2*X) (size : S ≤ 2*X) :
    (m-n)*S ≤ 8*n := by sorry
theorem ratio {a b y H : ℕ} {C : ℝ}
    (bp : 0 < b)
    (comp : (b : ℝ) ≤ Real.exp C * a)
    (gain : a*y < H) :
    Real.exp (-C) * y < (H : ℝ)/b := by sorry
end Benefit
