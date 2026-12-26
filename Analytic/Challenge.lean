module
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MixedPole

def q (z : ℝ) := 1 - (z + z ^ 2 + z ^ 5)
def exc (z : ℝ) := z ^ 3 + z ^ 9 + z ^ 10

theorem root : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ q r = 0 := by sorry

theorem simple {r : ℝ} (hr : 0 < r) (hz : q r = 0) : meromorphicOrderAt q r = 1 := by sorry

theorem double {r : ℝ} (hr : 0 < r) (hz : q r = 0) :
    meromorphicOrderAt (fun z => 1 / q z + exc z / q z ^ 2) r = ((-2:ℤ) : WithTop ℤ) := by sorry

theorem example_C4 :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1 - (r + r^2 + r^5) = 0 ∧
      meromorphicOrderAt (fun z : ℝ =>
        1 / (1 - (z + z^2 + z^5)) + (z^3 + z^9 + z^10) / (1 - (z + z^2 + z^5))^2)
        r = ((-2 : ℤ) : WithTop ℤ) := by sorry

end MixedPole
