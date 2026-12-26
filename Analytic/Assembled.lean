module
public import PrimeInputs
public import Mathlib.NumberTheory.LSeries.WeakPNT
@[expose] public section
noncomputable section
namespace Assembled
open Real Gain PrimeInputs Iterated Primorial Inputs Filter Topology

theorem theta :
    Tendsto (fun u : ℕ => Chebyshev.theta u/u) atTop (𝓝 1) :=
  Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop

theorem count :
    Tendsto (fun u : ℕ => (u.primeCounting:ℝ) * log u/u) atTop (𝓝 1) := by
  have h := Asymptotics.isEquivalent_iff_tendsto_one (u:=fun y : ℝ => (Nat.primeCounting ⌊y⌋₊ : ℝ))
    (show ∀ᶠ y : ℝ in atTop, y / log y ≠ 0 by
      filter_upwards [eventually_gt_atTop 1] with y hy
      exact div_ne_zero (by linarith) (log_pos hy).ne')
  have g := (h.mp Nat.isEquivalent_primeCounting).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [Function.comp_def,Pi.div_apply,Nat.floor_natCast,div_div_eq_mul_div] using g

theorem prime_number : PNT := pnt theta count

theorem corollary_reduction (law : OrderLaw) (loc : Local) (c : Covered) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ᶠ m in atTop, 0 < target m ∧
      b * target m ≤ Y (x m) ∧ c * Y (x m) < (Delay.H m:ℝ)/Landau.g m :=
  full theta count law loc c
end Assembled
