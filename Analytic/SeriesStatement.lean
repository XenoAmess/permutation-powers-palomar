module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
noncomputable section

namespace Rates

def L (D : Finset ℕ) (x : ℝ) := ∑ d ∈ D, x^d

def Q (D : Finset ℕ) (x : ℝ) := 1 - L D x

end Rates
namespace RealizePole
open Rates
open Classical

def termsJ (D : Finset ℕ) (J : ℝ → ℝ) (h : ℕ) : ℝ → ℝ :=
  ∑ j ∈ Finset.range h, J^j / (Q D)^(j+1)

theorem orderJ {D : Finset ℕ} {J : ℝ → ℝ} (one : 1 ∈ D) {r : ℝ} (hr : 0 < r)
    (a : AnalyticAt ℝ J r) (v : 0 < J r)
    (e : L D r = 1) {h : ℕ} (hh : 0 < h) :
    meromorphicOrderAt (termsJ D J h) r = (↑(-(h:ℤ)) : WithTop ℤ) := by sorry
def allowed (D : Finset ℕ) (E : ℕ → Prop) : Prop :=
  (∃ d, E d) ∧ (∀ d, E d → 0 < d ∧ d ∉ D) ∧
    ((∀ d, E d ↔ 0 < d ∧ d ∉ D) ∨ ∃ N, ∀ d, E d → d ≤ N)

def coeff (E : ℕ → Prop) (x : ℝ) (i : ℕ) : ℝ := if E i then x^i else 0

theorem analytic {D : Finset ℕ} {E : ℕ → Prop}
    (pos : ∀ d ∈ D, 0 < d) (he : allowed D E) :
    ∃ J : ℝ → ℝ, ∀ x : ℝ, 0 < x → x < 1 →
      HasSum (coeff E x) (J x) ∧ AnalyticAt ℝ J x := by sorry
theorem all_orders {D : Finset ℕ} {E : ℕ → Prop}
    (one : 1 ∈ D) (pos : ∀ d ∈ D, 0 < d) (card : 2 ≤ D.card) (he : allowed D E) :
    ∃ (r : ℝ) (J : ℝ → ℝ), 0 < r ∧ r < 1 ∧ L D r = 1 ∧
      (∀ x, 0 < x → x < 1 → HasSum (coeff E x) (J x) ∧ AnalyticAt ℝ J x) ∧
      0 < J r ∧ ∀ h : ℕ, 0 < h →
        meromorphicOrderAt (termsJ D J h) r = (↑(-(h:ℤ)) : WithTop ℤ) := by sorry
end RealizePole
