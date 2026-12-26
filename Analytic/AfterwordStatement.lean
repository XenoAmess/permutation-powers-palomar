module
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
@[expose] public section
noncomputable section
namespace Iterated
open Real Filter Topology

def X (m : ℕ) := √((m:ℝ)*log m)
def x (m : ℕ) := ⌊X m/4⌋₊
def L (y : ℝ) := log (log y)
def M (y : ℝ) := log (L y)
def scale (y : ℝ) := y * log y * M y / L y
def target (m : ℕ) := X m * log m * M m / L m

end Iterated
namespace Afterword
open Real Iterated Filter Topology

theorem bounds : ∀ᶠ m in atTop, X m ≤ target m ∧ target m ≤ (m:ℝ)^2 := by sorry
theorem unbounded : Tendsto target atTop atTop := by sorry
theorem logarithmic : Tendsto (fun m => log (target m) / X m) atTop (𝓝 0) := by sorry
end Afterword
