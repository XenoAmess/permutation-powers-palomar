module
public import Consequences
public import ShortLive
public import FullCoverage
@[expose] public section
noncomputable section
namespace JacobsthalGain
open Real Landau OrderCost Primorial Gain Inputs Iterated Filter Topology Crossing

theorem exact_cost : ∀ᶠ n in atTop, Bound n := by
  exact exact_bound (Available.stock ShortLive.stock)

theorem uniform_local : Gain.Local := by
  exact Available.comparison ShortLive.stock

theorem nearby : ∀ᶠ m in atTop, ∃ a : ℕ, ∃ ρ : ℝ, 0 < a ∧ 0 < ρ ∧
      (∀ j : ℕ, 0 < j → 0 ≤ Benefit.D ell a ρ j) ∧
      Benefit.D ell a ρ (g (n m)) + n m - ell (g (n m)) ≤ 33*ρ ∧
      (n m:ℝ) ≤ ρ * (log (g (n m)) + 33) ∧
      log ((g m:ℝ)/g (n m)) ≤ 33+((m:ℝ) - n m)/ρ ∧
      √((n m:ℝ)/log (n m)) ≤ 2*ρ ∧ (m:ℝ) - n m ≤ 8*ρ ∧
      (g m:ℝ) ≤ exp 41 * g (n m) := by
  exact Consequences.comparisons exact_cost

theorem intervals :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ u : ℕ in atTop, b * scale u ≤ Y u := by
  obtain ⟨b,bp,c⟩ := FullCoverage.covered
  refine ⟨b,bp,c.mono ?_⟩
  rintro u ⟨k,h,v⟩
  have g := (Primorial.translate u k).mp (PrimeInputs.run u k v)
  exact h.trans (by exact_mod_cast ((longest u).2.2 k).mp g)

theorem corollary :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ᶠ m in atTop, 0 < target m ∧
      b * target m ≤ Y (x m) ∧ c * Y (x m) < (Delay.H m:ℝ)/g m := by
  exact FullCoverage.reduction CutOrder.law uniform_local
end JacobsthalGain
