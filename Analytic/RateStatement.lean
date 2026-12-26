module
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

def terms (D E : Finset ℕ) (h : ℕ) : ℝ → ℝ :=
  ∑ j ∈ Finset.range h, (L E)^j / (Q D)^(j+1)


theorem increasing {D : Finset ℕ} (one : 1 ∈ D) {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    L D x < L D y := by sorry
theorem root {D : Finset ℕ} (one : 1 ∈ D) (pos : ∀ d ∈ D, 0 < d) (card : 2 ≤ D.card) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ L D r = 1 ∧ ∀ s : ℝ, 0 < s → L D s = 1 → s = r := by sorry
theorem strict {D E : Finset ℕ} (sub : D ⊂ E)
    {r s : ℝ} (hr : 0 < r) (a : L D r = 1) (b : L E s = 1) : s < r := by sorry
theorem disk {D : Finset ℕ} (one : 1 ∈ D) {r : ℝ} (val : L D r ≤ 1)
    {z : ℂ} (small : ‖z‖ ≤ r) (hz : (∑ d ∈ D, z^d) = 1) : z = (r:ℂ) := by sorry
theorem simple {D : Finset ℕ} (one : 1 ∈ D) {r : ℝ} (hr : 0 < r) (e : L D r = 1) :
    meromorphicOrderAt (Q D) r = 1 := by sorry
theorem order {D E : Finset ℕ} (one : 1 ∈ D) (ne : E.Nonempty) {r : ℝ} (hr : 0 < r)
    (e : L D r = 1) {h : ℕ} (hh : 0 < h) :
    meromorphicOrderAt (terms D E h) r = (↑(-(h:ℤ)) : WithTop ℤ) := by sorry
end Rates
